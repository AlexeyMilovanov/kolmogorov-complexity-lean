/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowRun
public import KolmogorovFrontier.KeyAgreementHardness.ShadowSampler
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
-- Needs the bodies of `shadowParams` and the shadow transcript construction.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- Needs the bodies of the shadow real and ideal experiment constructions.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowRun
-- Needs the body of the shadow sampler law.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowSampler
-- Needs the body of `Cslib.Crypto.glBits`.
import all KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
import KolmogorovFrontier.KeyAgreementConverse.Replay
import KolmogorovFrontier.InteractiveKC.Promise
public import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.Shared.TimeBoundedLifts
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.Rows
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# The Goldreich–Levin distinguisher and the shadow experiments

A verifier for the promise problem gives a distinguisher between the Goldreich–Levin bits of the key
and uniform bits: it builds the shadow instance from its view and runs the verifier. The real and
the ideal shadow experiments describe the instance it builds in the two cases.

## Main definitions

* `Cslib.Kolmogorov.shadowDistCoins`, `Cslib.Kolmogorov.shadowDistinguisher`: the distinguisher and
  its number of coins.
* `Cslib.Kolmogorov.ShadowOutcome`, `Cslib.Kolmogorov.shadowExperiment`,
  `Cslib.Kolmogorov.shadowRealExperiment`, `Cslib.Kolmogorov.shadowIdealExperiment`: the outcomes
  and the real and ideal experiments.

## Main results

* `Cslib.Kolmogorov.computableInPolyTime_shadowDistinguisher`: the distinguisher is polynomial-time
  computable.
* `Cslib.Kolmogorov.glHybridLaw_shadowDistinguisher`: the last (resp. first) Goldreich–Levin hybrid
  of the distinguisher is the real (resp. ideal) shadow experiment followed by one run of the
  verifier.
* `Cslib.Kolmogorov.map_shadowExperiment_eq_samplerLaw`: the transcript marginal of the shadow
  experiment is the law of the sampler.
* `Cslib.Kolmogorov.shadowExperiment_inst_of_accepted`: every accepted outcome is a triple `(πt, zt,
  zt)` with `|πt| = |zt| = n`.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Theorem 5.1 and
  Lemma 5.3.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Theorem 1.4.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-! ### The distinguisher and the experiments -/

/-- The number of coins of the distinguisher: the guessed lengths, the seeds and digests, and the
coins of the verifier on length `5 n + 2`. -/
def shadowDistCoins (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ)
    (p_amp : Polynomial ℕ) (n : ℕ) : ℕ :=
  let sp := shadowParams P m C_N n
  (Nat.log 2 sp.sA + 1) + (Nat.log 2 sp.sB + 1) + sp.sA ^ 2 + sp.sA + sp.sB ^ 2 + sp.sB +
    p_amp.eval (5 * n + 2)

/-- The Goldreich–Levin distinguisher at length `n`: from the view `(π, masks, z)` and its coins
it builds the shadow transcript `πt` and the padded bits `zt = z.take ℓ ++ 0^(n - ℓ)` and runs the
verifier on `(πt, zt, zt)` (rejecting if a guessed length is out of range). -/
def shadowDistinguisher (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ)
    (_p_amp : Polynomial ℕ) (V_amp : Triple × List Bool → Bool) (n : ℕ)
    (inp : (List Bool × List (List Bool) × List Bool) × List Bool) : Bool :=
  let sp := shadowParams P m C_N n
  let π := inp.1.1
  let masks := inp.1.2.1
  let z := inp.1.2.2
  let coins := inp.2
  let αBits := coins.take (Nat.log 2 sp.sA + 1)
  let c₁ := coins.drop (Nat.log 2 sp.sA + 1)
  let βBits := c₁.take (Nat.log 2 sp.sB + 1)
  let c₂ := c₁.drop (Nat.log 2 sp.sB + 1)
  let h := c₂.take (sp.sA ^ 2)
  let c₃ := c₂.drop (sp.sA ^ 2)
  let wRaw := c₃.take sp.sA
  let c₄ := c₃.drop sp.sA
  let g := c₄.take (sp.sB ^ 2)
  let c₅ := c₄.drop (sp.sB ^ 2)
  let vRaw := c₅.take sp.sB
  let coinsV := c₅.drop sp.sB
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  if sp.sA < α ∨ sp.sB < β then false else
    let πt := buildShadowTranscript sp h (wRaw.take α) masks.flatten g (vRaw.take β) π
    let zt := z.take sp.ℓ ++ List.replicate (n - sp.ℓ) false
    V_amp ((πt, zt, zt), coinsV)

/-- The distinguisher's preliminary computation parses its coins and forms the verifier query
and the verifier's remaining coins. -/
private theorem computableInPolyTime_shadowDistinguisher_prepare
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (m C_N : ℕ) (hm : 1 ≤ m) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
        let sp := shadowParams P m C_N q.1
        let π := q.2.1.1
        let masks := q.2.1.2.1
        let z := q.2.1.2.2
        let coins := q.2.2
        let αBits := coins.take (Nat.log 2 sp.sA + 1)
        let c₁ := coins.drop (Nat.log 2 sp.sA + 1)
        let βBits := c₁.take (Nat.log 2 sp.sB + 1)
        let c₂ := c₁.drop (Nat.log 2 sp.sB + 1)
        let h := c₂.take (sp.sA ^ 2)
        let c₃ := c₂.drop (sp.sA ^ 2)
        let wRaw := c₃.take sp.sA
        let c₄ := c₃.drop sp.sA
        let g := c₄.take (sp.sB ^ 2)
        let c₅ := c₄.drop (sp.sB ^ 2)
        let vRaw := c₅.take sp.sB
        let coinsV := c₅.drop sp.sB
        let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
        let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
        let πt := buildShadowTranscript sp h (wRaw.take α) masks.flatten g (vRaw.take β) π
        let zt := z.take sp.ℓ ++ List.replicate (q.1 - sp.ℓ) false
        (decide (sp.sA < α ∨ sp.sB < β), ((πt, zt, zt), coinsV)))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
              Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple
          Turing.MultiTapeTM.encBits)) := by
  let encView := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
  let encViewCoins := Turing.MultiTapeTM.encProd encView Turing.MultiTapeTM.encBits
  let encQ := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encViewCoins
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.1)
      encQ Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary encViewCoins
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2)
      encQ encViewCoins :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary encViewCoins
  have hview : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.1)
      encQ encView :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst encView Turing.MultiTapeTM.encBits).comp hrest
  have hcoins : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.2)
      encQ Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd encView Turing.MultiTapeTM.encBits).comp hrest
  have hπ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.1.1)
      encQ Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)).comp hview
  have hviewTail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.1.2)
      encQ (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)).comp hview
  have hmasks : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.1.2.1)
      encQ (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits).comp
      hviewTail
  have hz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.1.2.2)
      encQ Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits).comp
      hviewTail
  let par := fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
    shadowParams P m C_N q.1
  let sA := fun q => (par q).sA
  let sB := fun q => (par q).sB
  let ell := fun q => (par q).ℓ
  let maxBlock := fun q => (par q).M
  let pairPad := fun q => (par q).padPairs
  let bitPad := fun q => (par q).padBit
  let masks := fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
    q.2.1.2.1
  let z := fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
    q.2.1.2.2
  let π := fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
    q.2.1.1
  have hsA : Turing.MultiTapeTM.ComputableInPolyTime sA encQ Turing.MultiTapeTM.encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sA) (by simp)).comp hn
  have hsB : Turing.MultiTapeTM.ComputableInPolyTime sB encQ Turing.MultiTapeTM.encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sB) (by simp)).comp hn
  have hell : Turing.MultiTapeTM.ComputableInPolyTime ell encQ Turing.MultiTapeTM.encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.ℓ) (by simp)).comp hn
  have hmaxBlock : Turing.MultiTapeTM.ComputableInPolyTime maxBlock encQ
      Turing.MultiTapeTM.encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.M) (by simp)).comp hn
  have hpairPad : Turing.MultiTapeTM.ComputableInPolyTime pairPad encQ
      Turing.MultiTapeTM.encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.padPairs) (by simp)).comp hn
  have hbitPad : Turing.MultiTapeTM.ComputableInPolyTime bitPad encQ
      Turing.MultiTapeTM.encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.padBit) (by simp)).comp hn
  have hlogA := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hsA
  have hlogB := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hsB
  have hone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => 1)
      encQ Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 1
  let alphaLen := fun q => Nat.log 2 (sA q) + 1
  let betaLen := fun q => Nat.log 2 (sB q) + 1
  have halphaLen : Turing.MultiTapeTM.ComputableInPolyTime alphaLen encQ
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogA hone
  have hbetaLen : Turing.MultiTapeTM.ComputableInPolyTime betaLen encQ
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogB hone
  let coins := fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => q.2.2
  let alphaBits := fun q => (coins q).take (alphaLen q)
  let c₁ := fun q => (coins q).drop (alphaLen q)
  let betaBits := fun q => (c₁ q).take (betaLen q)
  let c₂ := fun q => (c₁ q).drop (betaLen q)
  let c₃ := fun q => (c₂ q).drop (sA q ^ 2)
  let c₄ := fun q => (c₃ q).drop (sA q)
  let c₅ := fun q => (c₄ q).drop (sB q ^ 2)
  let seedA := fun q => (c₂ q).take (sA q ^ 2)
  let rawA := fun q => (c₃ q).take (sA q)
  let seedB := fun q => (c₄ q).take (sB q ^ 2)
  let rawB := fun q => (c₅ q).take (sB q)
  let coinsV := fun q => (c₅ q).drop (sB q)
  have hαBits := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hcoins halphaLen
  have hc₁ := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hcoins halphaLen
  have hβBits := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc₁ hbetaLen
  have hc₂ := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc₁ hbetaLen
  have hsA2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsA
  have hseedA := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc₂ hsA2
  have hc₃ := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc₂ hsA2
  have hrawA := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc₃ hsA
  have hc₄ := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc₃ hsA
  have hsB2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsB
  have hseedB := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc₄ hsB2
  have hc₅ := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc₄ hsB2
  have hrawB := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc₅ hsB
  have hcoinsV := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc₅ hsB
  have hcapA := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsA hone
  have hcapB := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsB hone
  let alpha := fun q => Cslib.BitString.boundedBinaryValue (sA q + 1) (alphaBits q)
  let beta := fun q => Cslib.BitString.boundedBinaryValue (sB q + 1) (betaBits q)
  have halpha :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcapA hαBits
  have hbeta := Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcapB hβBits
  let wordA := fun q => (rawA q).take (alpha q)
  let wordB := fun q => (rawB q).take (beta q)
  have hwordA := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hrawA halpha
  have hwordB := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hrawB hbeta
  have hltA := Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hsA.prod halpha)
  have hltB := Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hsB.prod hbeta)
  have hboolOr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun b : Bool × Bool => b.1 || b.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool := Turing.MultiTapeTM.ComputableInPolyTime.of_finite _
  have hguard0 := hboolOr.comp (hltA.prod hltB)
  have hguard : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q => decide (sA q < alpha q ∨ sB q < beta q)) encQ Turing.MultiTapeTM.encBool :=
    hguard0.of_enc_eq (by
      intro q
      dsimp [alpha, beta, alphaBits, betaBits, c₁, coins]
      simp)
  have hflat := Turing.MultiTapeTM.ComputableInPolyTime.bitsFlatten hmasks
  have hwpadA := computableInPolyTime_wpad.comp (hsA.prod hwordA)
  have hblockA0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hseedA hwpadA
  have hblockA := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hblockA0 hflat
  have hblockAlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hblockA
  have hblockApadN := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hmaxBlock hblockAlen
  have hblockApad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hblockApadN
  have hpaddedA := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hblockA hblockApad
  have hwpadB := computableInPolyTime_wpad.comp (hsB.prod hwordB)
  have hblockB0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hseedB hwpadB
  have hblockBlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hblockB0
  have hblockBpadN := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hmaxBlock hblockBlen
  have hblockBpad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hblockBpadN
  have hpaddedB := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hblockB0 hblockBpad
  have hinter := computableInPolyTime_interleave.comp (hpaddedA.prod hpaddedB)
  have htwo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) => 2)
      encQ Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 2
  have htwoPadPairs := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' htwo hpairPad
  have hpairPadBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp htwoPadPairs
  have htrans0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hinter hpairPadBits
  have htrans1 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend htrans0 hπ
  have hbitPadBits := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hbitPad
  have htrans := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend htrans1 hbitPadBits
  have htransBuilt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q => buildShadowTranscript (par q) (seedA q) (wordA q) (masks q).flatten
        (seedB q) (wordB q) (π q)) encQ Turing.MultiTapeTM.encBits := by
    exact htrans.of_enc_eq (by
      intro q
      dsimp [buildShadowTranscript])
  let zt := fun q => (z q).take (ell q) ++ List.replicate (q.1 - ell q) false
  have hztake := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hz hell
  have hztpadN := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hn hell
  have hztpad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hztpadN
  have hzt := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hztake hztpad
  have htriple := htransBuilt.prod (hzt.prod hzt)
  have hquery := htriple.prod hcoinsV
  have hout := hguard.prod hquery
  exact hout.of_enc_eq (by intro q; rfl)

/-- For a polynomial-time protocol and verifier, the coin length (in unary) and the distinguisher
(with `n` in unary) are polynomial-time computable. -/
theorem computableInPolyTime_shadowDistinguisher {P : Cslib.Crypto.MachineProtocol}
    (hP : P.IsPoly) (m C_N : ℕ) (hm : 1 ≤ m) (p_amp : Polynomial ℕ)
    {V_amp : Triple × List Bool → Bool}
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V_amp
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (shadowDistCoins P m C_N p_amp)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
        shadowDistinguisher P m C_N p_amp V_amp q.1 q.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
              Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool := by
  constructor
  · have hsA : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n => (shadowParams P m C_N n).sA)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sA) (by simp)
    have hsB : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n => (shadowParams P m C_N n).sB)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sB) (by simp)
    have hlogA := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hsA
    have hlogB := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hsB
    have hone : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 1)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const 1
    have hfive : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 5)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const 5
    have htwo : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => 2)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const 2
    have hlogA1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogA hone
    have hlogB1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogB hone
    have hboth := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogA1 hlogB1
    have hsA2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsA
    have hsB2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsB
    have hfour := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hboth hsA2
    have hfive' := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hfour hsA
    have hsix := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hfive' hsB2
    have hseven := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsix hsB
    have h5n := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      hfive (Turing.MultiTapeTM.ComputableInPolyTime.id'
        (encIn := Turing.MultiTapeTM.encUnary))
    have h5n2 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' h5n htwo
    have hpoly := (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval p_amp).comp h5n2
    have hcoins := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hseven hpoly
    exact hcoins.of_enc_eq (by intro n; rfl)
  · have hprep := computableInPolyTime_shadowDistinguisher_prepare hP m C_N hm
    have hcond : Turing.MultiTapeTM.ComputableInPolyTime
        (fun x : Bool × (Cslib.Kolmogorov.Triple × List Bool) => x.1)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
          (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple
            Turing.MultiTapeTM.encBits)) Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBool
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
    have harg : Turing.MultiTapeTM.ComputableInPolyTime
        (fun x : Bool × (Cslib.Kolmogorov.Triple × List Bool) => x.2)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
          (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple
            Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits) :=
      Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBool
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
    have hpost : Turing.MultiTapeTM.ComputableInPolyTime
        (fun x : Bool × (Cslib.Kolmogorov.Triple × List Bool) =>
          if x.1 then false else V_amp x.2)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
          (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple
            Turing.MultiTapeTM.encBits)) Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.ite' hcond
        (Turing.MultiTapeTM.ComputableInPolyTime.const false)
        (hV.comp harg)
    exact (hpost.comp hprep).of_enc_eq (by
      intro q
      simp [Function.comp_apply, shadowDistinguisher])

/-- An outcome of the shadow experiment: whether the guessed lengths are in range, and the
instance. -/
structure ShadowOutcome where
  accepted : Bool
  inst : Triple

/-- The shadow experiment at length `n`: run `P`, draw masks, uniform bits, guessed lengths,
seeds and digests, and output the shadow instance `(πt, zt, zt)` where `zt` is the padded
Goldreich–Levin bits of Alice's key (`real`) or uniform bits (not `real`). -/
noncomputable def shadowExperiment (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ)
    (real : Bool) : PMF ShadowOutcome := do
  let sp := shadowParams P m C_N n
  let o ← P.toKeyExchange.execute sp.κ
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let u ← Cslib.BitString.uniformList sp.ℓ
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  let z := if real then
      Cslib.Crypto.glBits o.aliceKey (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat)
    else u
  let zt := z ++ List.replicate (n - sp.ℓ) false
  pure ⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
    (buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) o.transcript, zt, zt)⟩

/-- The real shadow experiment (Goldreich–Levin bits of the key). -/
noncomputable abbrev shadowRealExperiment (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) :
    PMF ShadowOutcome :=
  shadowExperiment P m C_N n true

/-- The ideal shadow experiment (uniform bits). -/
noncomputable abbrev shadowIdealExperiment (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) :
    PMF ShadowOutcome :=
  shadowExperiment P m C_N n false

/-! The intermediate law records the constructed outcome and the verifier's last coin block.
It separates the sampling correspondence from the final application of `V_amp`. -/

/-- The raw law records the parsed shadow outcome and the verifier's remaining coins before
evaluating the verifier. -/
private noncomputable def glHybridLaw_shadowDistinguisher_rawLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    PMF (ShadowOutcome × List Bool) := do
  let sp := shadowParams P m C_N n
  let yx ← ((P.toKeyExchange.execute sp.κ).map fun o => (o.transcript, o.aliceKey))
  let masks ← Cslib.Crypto.uniformMasks sp.ℓ sp.keyL
  let uSuff ← Cslib.BitString.uniformList (sp.ℓ - if real then sp.ℓ else 0)
  let coins ← Cslib.BitString.uniformList (shadowDistCoins P m C_N p_amp n)
  let αBits := coins.take (Nat.log 2 sp.sA + 1)
  let c₁ := coins.drop (Nat.log 2 sp.sA + 1)
  let βBits := c₁.take (Nat.log 2 sp.sB + 1)
  let c₂ := c₁.drop (Nat.log 2 sp.sB + 1)
  let h := c₂.take (sp.sA ^ 2)
  let c₃ := c₂.drop (sp.sA ^ 2)
  let wRaw := c₃.take sp.sA
  let c₄ := c₃.drop sp.sA
  let g := c₄.take (sp.sB ^ 2)
  let c₅ := c₄.drop (sp.sB ^ 2)
  let vRaw := c₅.take sp.sB
  let coinsV := c₅.drop sp.sB
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  let z := Cslib.Crypto.glBits yx.2 (masks.take (if real then sp.ℓ else 0)) ++ uSuff
  let πt := buildShadowTranscript sp h (wRaw.take α) masks.flatten g (vRaw.take β) yx.1
  let zt := z.take sp.ℓ ++ List.replicate (n - sp.ℓ) false
  pure (⟨(! decide (sp.sA < α)) && (! decide (sp.sB < β)), (πt, zt, zt)⟩, coinsV)

/-- The hybrid law is the verifier postprocessing of the raw outcome-and-coin law. -/
private theorem glHybridLaw_shadowDistinguisher_factorThroughRawLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (V_amp : Triple × List Bool → Bool) (n : ℕ) (real : Bool) :
    Cslib.Crypto.glHybridLaw (shadowDistinguisher P m C_N p_amp V_amp n)
        ((P.toKeyExchange.execute (shadowParams P m C_N n).κ).map
          fun o => (o.transcript, o.aliceKey))
        (shadowParams P m C_N n).keyL (shadowParams P m C_N n).ℓ
        (shadowDistCoins P m C_N p_amp n)
        (if real then (shadowParams P m C_N n).ℓ else 0) =
      (glHybridLaw_shadowDistinguisher_rawLaw P m C_N p_amp n real).map
        fun p => if p.1.accepted then V_amp (p.1.inst, p.2) else false := by
  classical
  unfold Cslib.Crypto.glHybridLaw
  simp [glHybridLaw_shadowDistinguisher_rawLaw,
    shadowDistinguisher, shadowDistCoins, Cslib.Crypto.uniformMasks,
    Function.comp_def, PMF.map_bind, Bool.and_assoc]

/-- The split law samples the view and coin blocks separately before forming the raw outcome. -/
private noncomputable def glHybridLaw_shadowDistinguisher_splitLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    PMF (ShadowOutcome × List Bool) := do
  let sp := shadowParams P m C_N n
  let yx ← ((P.toKeyExchange.execute sp.κ).map fun o => (o.transcript, o.aliceKey))
  let masks ← Cslib.Crypto.uniformMasks sp.ℓ sp.keyL
  let uSuff ← Cslib.BitString.uniformList (sp.ℓ - if real then sp.ℓ else 0)
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let coinsV ← Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  let z := Cslib.Crypto.glBits yx.2 (masks.take (if real then sp.ℓ else 0)) ++ uSuff
  let πt := buildShadowTranscript sp h (wRaw.take α) masks.flatten g (vRaw.take β) yx.1
  let zt := z.take sp.ℓ ++ List.replicate (n - sp.ℓ) false
  pure (⟨(! decide (sp.sA < α)) && (! decide (sp.sB < β)), (πt, zt, zt)⟩, coinsV)

/-- Splitting a uniform tape into two take/drop blocks gives independent uniform blocks. -/
private theorem uniformListMapSplitTakeDrop
    {α : Type*} (n₁ n₂ : ℕ) (f : List Bool → List Bool → α) :
    (Cslib.BitString.uniformList (n₁ + n₂)).map
        (fun tape => f (tape.take n₁) (tape.drop n₁)) =
      (Cslib.BitString.uniformList n₁).bind fun s₁ =>
        (Cslib.BitString.uniformList n₂).map (f s₁) := by
  simp only [PMF.map, Function.comp_def]
  exact Cslib.BitString.uniformList_bind_split n₁ n₂
    (fun s₁ s₂ => PMF.pure (f s₁ s₂))

/-- Splitting a uniform tape along a finite take/drop parser gives independent uniform blocks. -/
private theorem uniformListMapSplitParser
    {α : Type*} (a b h w g v c : ℕ)
    (F : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → α) :
    (Cslib.BitString.uniformList (a + b + h + w + g + v + c)).map (fun tape =>
      F (tape.take a) ((tape.drop a).take b)
        (((tape.drop a).drop b).take h)
        ((((tape.drop a).drop b).drop h).take w)
        (((((tape.drop a).drop b).drop h).drop w).take g)
        ((((((tape.drop a).drop b).drop h).drop w).drop g).take v)
        (((((((tape.drop a).drop b).drop h).drop w).drop g).drop v))) =
      (Cslib.BitString.uniformList a).bind fun A =>
        (Cslib.BitString.uniformList b).bind fun B =>
          (Cslib.BitString.uniformList h).bind fun H =>
            (Cslib.BitString.uniformList w).bind fun W =>
              (Cslib.BitString.uniformList g).bind fun G =>
                (Cslib.BitString.uniformList v).bind fun V =>
                  (Cslib.BitString.uniformList c).map fun C => F A B H W G V C := by
  rw [show a + b + h + w + g + v + c =
      a + (b + (h + (w + (g + (v + c))))) by omega,
    uniformListMapSplitTakeDrop
      a (b + (h + (w + (g + (v + c)))))
      (fun A rest => F A (rest.take b) ((rest.drop b).take h)
        (((rest.drop b).drop h).take w)
        ((((rest.drop b).drop h).drop w).take g)
        (((((rest.drop b).drop h).drop w).drop g).take v)
        ((((((rest.drop b).drop h).drop w).drop g).drop v)))]
  congr 1 with A : 1
  rw [uniformListMapSplitTakeDrop
      b (h + (w + (g + (v + c))))
      (fun B rest => F A B (rest.take h) ((rest.drop h).take w)
        (((rest.drop h).drop w).take g)
        ((((rest.drop h).drop w).drop g).take v)
        (((((rest.drop h).drop w).drop g).drop v)))]
  congr 1 with B : 1
  rw [uniformListMapSplitTakeDrop
      h (w + (g + (v + c)))
      (fun H rest => F A B H (rest.take w) ((rest.drop w).take g)
        (((rest.drop w).drop g).take v) ((((rest.drop w).drop g).drop v)))]
  congr 1 with H : 1
  rw [uniformListMapSplitTakeDrop
      w (g + (v + c))
      (fun W rest => F A B H W (rest.take g) ((rest.drop g).take v)
        (((rest.drop g).drop v)))]
  congr 1 with W : 1
  rw [uniformListMapSplitTakeDrop
      g (v + c)
      (fun G rest => F A B H W G (rest.take v) (rest.drop v))]
  congr 1 with G : 1
  rw [uniformListMapSplitTakeDrop
    v c (fun V C => F A B H W G V C)]

/-- Splitting the distinguisher's uniform tape into parsed blocks gives the split law. -/
private theorem glHybridLaw_shadowDistinguisher_coinTapeSplit
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    glHybridLaw_shadowDistinguisher_rawLaw P m C_N p_amp n real =
      glHybridLaw_shadowDistinguisher_splitLaw P m C_N p_amp n real := by
  classical
  unfold glHybridLaw_shadowDistinguisher_rawLaw
    glHybridLaw_shadowDistinguisher_splitLaw
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro yx _
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro masks _
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro uSuff _
  simp only [shadowDistCoins]
  let sp := shadowParams P m C_N n
  let a := Nat.log 2 sp.sA + 1
  let b := Nat.log 2 sp.sB + 1
  let h := sp.sA ^ 2
  let w := sp.sA
  let g := sp.sB ^ 2
  let v := sp.sB
  let c := p_amp.eval (5 * n + 2)
  let F : List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → ShadowOutcome × List Bool := fun αBits βBits hBits wRaw gBits vRaw coinsV =>
    let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
    let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
    (⟨(! decide (sp.sA < α)) && (! decide (sp.sB < β)),
      (buildShadowTranscript sp hBits (wRaw.take α) masks.flatten gBits
        (vRaw.take β) yx.1,
        (Cslib.Crypto.glBits yx.2 (masks.take (if real then sp.ℓ else 0)) ++ uSuff).take
          sp.ℓ ++ List.replicate (n - sp.ℓ) false,
        (Cslib.Crypto.glBits yx.2 (masks.take (if real then sp.ℓ else 0)) ++ uSuff).take
          sp.ℓ ++ List.replicate (n - sp.ℓ) false)⟩,
      coinsV)
  change
    (Cslib.BitString.uniformList (a + b + h + w + g + v + c)).map (fun tape =>
      F (tape.take a) ((tape.drop a).take b)
        (((tape.drop a).drop b).take h)
        ((((tape.drop a).drop b).drop h).take w)
        (((((tape.drop a).drop b).drop h).drop w).take g)
        ((((((tape.drop a).drop b).drop h).drop w).drop g).take v)
        (((((((tape.drop a).drop b).drop h).drop w).drop g).drop v))) =
      (Cslib.BitString.uniformList a).bind fun A =>
        (Cslib.BitString.uniformList b).bind fun B =>
          (Cslib.BitString.uniformList h).bind fun H =>
            (Cslib.BitString.uniformList w).bind fun W =>
              (Cslib.BitString.uniformList g).bind fun G =>
                (Cslib.BitString.uniformList v).bind fun V =>
                  (Cslib.BitString.uniformList c).map fun C => F A B H W G V C
  simpa only [F] using
    uniformListMapSplitParser
      a b h w g v c F

private structure ShadowDistinguisherBlocks where
  yx : List Bool × List Bool
  masksFlat : List Bool
  u : List Bool
  αBits : List Bool
  βBits : List Bool
  h : List Bool
  wRaw : List Bool
  g : List Bool
  vRaw : List Bool
  coinsV : List Bool

private noncomputable def shadowDistinguisherBlocksLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ) (n : ℕ) :
    PMF ShadowDistinguisherBlocks := do
  let sp := shadowParams P m C_N n
  let yx ← ((P.toKeyExchange.execute sp.κ).map fun o => (o.transcript, o.aliceKey))
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let u ← Cslib.BitString.uniformList sp.ℓ
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let coinsV ← Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))
  pure ⟨yx, masksFlat, u, αBits, βBits, h, wRaw, g, vRaw, coinsV⟩

private def shadowDistinguisherRawPostprocess
    (sp : ShadowParams) (n : ℕ) (real : Bool)
    (b : ShadowDistinguisherBlocks) :
    ShadowOutcome × List Bool :=
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) b.αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) b.βBits
  let masks := Cslib.BitString.listRows sp.ℓ sp.keyL b.masksFlat
  let z := Cslib.Crypto.glBits b.yx.2 (masks.take (if real then sp.ℓ else 0)) ++
    (if real then [] else b.u)
  let πt := buildShadowTranscript sp b.h (b.wRaw.take α) masks.flatten b.g (b.vRaw.take β) b.yx.1
  let zt := z.take sp.ℓ ++ List.replicate (n - sp.ℓ) false
  (⟨(! decide (sp.sA < α)) && (! decide (sp.sB < β)), (πt, zt, zt)⟩, b.coinsV)

private def shadowDistinguisherExperimentPostprocess
    (sp : ShadowParams) (n : ℕ) (real : Bool)
    (b : ShadowDistinguisherBlocks) :
    ShadowOutcome × List Bool :=
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) b.αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) b.βBits
  let masks := Cslib.BitString.listRows sp.ℓ sp.keyL b.masksFlat
  let z := if real then Cslib.Crypto.glBits b.yx.2 masks else b.u
  let zt := z ++ List.replicate (n - sp.ℓ) false
  (⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
    (buildShadowTranscript sp b.h (b.wRaw.take α) b.masksFlat b.g (b.vRaw.take β) b.yx.1,
      zt, zt)⟩, b.coinsV)

/-- In the real branch, changing the unused suffix field does not change the raw output. -/
private theorem
shadowDistinguisherRawPostprocess_uIrrel
    (sp : ShadowParams) (n : ℕ)
    (b : ShadowDistinguisherBlocks) :
    shadowDistinguisherRawPostprocess
        sp n true b =
      shadowDistinguisherRawPostprocess
        sp n true { b with u := [] } := by
  simp [shadowDistinguisherRawPostprocess]

/-- The split sampler uses one flat mask tape and a canonical uniform suffix tape. -/
private theorem shadowDistinguisherSplitLaw_eq_rawPostprocess
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    glHybridLaw_shadowDistinguisher_splitLaw P m C_N p_amp n real =
      (shadowDistinguisherBlocksLaw P m C_N p_amp n).map
        (shadowDistinguisherRawPostprocess
          (shadowParams P m C_N n) n real) := by
  classical
  cases real with
  | false =>
      simp [glHybridLaw_shadowDistinguisher_splitLaw,
      shadowDistinguisherBlocksLaw,
      shadowDistinguisherRawPostprocess,
      Cslib.Crypto.uniformMasks,
      PMF.bind_map, PMF.map_bind,
      Function.comp_def]
  | true =>
      simp [glHybridLaw_shadowDistinguisher_splitLaw,
        shadowDistinguisherBlocksLaw,
shadowDistinguisherRawPostprocess_uIrrel,
        Cslib.Crypto.uniformMasks,
        PMF.bind_map, PMF.map_bind,
        Function.comp_def]
      simp [shadowDistinguisherRawPostprocess]

/-- The shadow experiment followed by fresh verifier coins is the canonical block sampler. -/
private theorem shadowDistinguisherExperimentLaw_eq_postprocess
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    ((shadowExperiment P m C_N n real).bind (fun out =>
        (Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map (fun r => (out, r)))) =
      (shadowDistinguisherBlocksLaw P m C_N p_amp n).map
        (shadowDistinguisherExperimentPostprocess
          (shadowParams P m C_N n) n real) := by
  classical
  let sp := shadowParams P m C_N n
  change ((P.toKeyExchange.execute sp.κ).bind (fun o => _)).bind _ = _
  simp [shadowDistinguisherBlocksLaw,
    shadowDistinguisherExperimentPostprocess,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, sp]

/-- The raw and experiment postprocessings agree when the mask and suffix tapes have their sampled
lengths. -/
private theorem shadowDistinguisherPostprocess_eq_of_lengths
    (sp : ShadowParams) (n : ℕ) (real : Bool)
    (b : ShadowDistinguisherBlocks)
    (hmask : b.masksFlat.length = sp.ℓ * sp.keyL) (hu : b.u.length = sp.ℓ) :
    shadowDistinguisherRawPostprocess sp n real b =
      shadowDistinguisherExperimentPostprocess
        sp n real b := by
  have hmasksLen :
      (Cslib.BitString.listRows sp.ℓ sp.keyL b.masksFlat).length = sp.ℓ := by
    simp
  have hmasksFlat :
      (Cslib.BitString.listRows sp.ℓ sp.keyL b.masksFlat).flatten = b.masksFlat :=
    Cslib.BitString.flatten_listRows_of_length hmask
  have hflag (α β : ℕ) :
      (! decide (sp.sA < α) && ! decide (sp.sB < β)) = decide (α ≤ sp.sA ∧ β ≤ sp.sB) := by
    simp only [← decide_not, Bool.decide_and]
    simp only [Nat.not_lt]
  have htakeMasks : (Cslib.BitString.listRows sp.ℓ sp.keyL b.masksFlat).take sp.ℓ =
      Cslib.BitString.listRows sp.ℓ sp.keyL b.masksFlat :=
    List.take_of_length_le (by rw [hmasksLen])
  have htakeU : b.u.take sp.ℓ = b.u :=
    List.take_of_length_le (by rw [hu])
  cases real <;>
    simp [shadowDistinguisherRawPostprocess,
      shadowDistinguisherExperimentPostprocess,
      hmasksFlat, htakeMasks, htakeU, hflag, Cslib.Crypto.glBits]

/-- On the canonical sampler's support, the mask and suffix tapes have their requested lengths. -/
private theorem shadowDistinguisherBlockLengths_of_mem_support
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) {b : ShadowDistinguisherBlocks}
    (hb : b ∈
      (shadowDistinguisherBlocksLaw
        P m C_N p_amp n).support) :
    b.masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL ∧
      b.u.length = (shadowParams P m C_N n).ℓ := by
  classical
  simp only [shadowDistinguisherBlocksLaw,
    Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  rcases hb with ⟨yx, hyx, masksFlat, hmasks, u, hu, αBits, hα, βBits, hβ,
    h, hh, wRaw, hwRaw, g, hg, vRaw, hvRaw, coinsV, hcoins, rfl⟩
  exact ⟨Cslib.BitString.length_of_mem_support_uniformList hmasks,
    Cslib.BitString.length_of_mem_support_uniformList hu⟩

/-- The split-block sampler equals `shadowExperiment` followed by an independent verifier coin run.
-/
private theorem glHybridLaw_shadowDistinguisher_splitLaw_eq_shadowExperiment
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    glHybridLaw_shadowDistinguisher_splitLaw P m C_N p_amp n real =
      (shadowExperiment P m C_N n real).bind fun out =>
        (Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map fun r => (out, r) := by
  classical
  rw [shadowDistinguisherSplitLaw_eq_rawPostprocess,
    shadowDistinguisherExperimentLaw_eq_postprocess]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro b hb
  obtain ⟨hmask, hu⟩ :=
    shadowDistinguisherBlockLengths_of_mem_support
      P m C_N p_amp n hb
  exact shadowDistinguisherPostprocess_eq_of_lengths
    (shadowParams P m C_N n) n real b hmask hu

/-- The raw outcome-and-coin law equals the shadow experiment followed by fresh verifier coins. -/
private theorem glHybridLaw_shadowDistinguisher_rawLaw_eq_shadowExperiment
    (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ) (p_amp : Polynomial ℕ)
    (n : ℕ) (real : Bool) :
    glHybridLaw_shadowDistinguisher_rawLaw P m C_N p_amp n real =
      (shadowExperiment P m C_N n real).bind fun out =>
        (Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map fun r => (out, r) := by
  rw [glHybridLaw_shadowDistinguisher_coinTapeSplit,
    glHybridLaw_shadowDistinguisher_splitLaw_eq_shadowExperiment]

/-- Verifier postprocessing can be moved through the bind, discarding coins on rejected outcomes. -/
private theorem verifierPostprocess_bind
    (μ : PMF ShadowOutcome) (coinLen : ℕ) (V_amp : Triple × List Bool → Bool) :
    ((μ.bind fun out =>
        (Cslib.BitString.uniformList coinLen).map fun r => (out, r)).map
      fun p => if p.1.accepted then V_amp (p.1.inst, p.2) else false) =
      μ.bind fun out =>
        if out.accepted then
          (Cslib.BitString.uniformList coinLen).map fun r => V_amp (out.inst, r)
        else PMF.pure false := by
  classical
  rw [PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro out hout
  cases h : out.accepted with
  | false => simp [h, PMF.map, Function.comp_def]
  | true => simp [h, PMF.map, Function.comp_def]

/-- Coupling: the last (resp. first) Goldreich–Levin hybrid of the distinguisher is the real
(resp. ideal) shadow experiment followed by one run of the verifier on fresh coins on accepted
outcomes (and `false` on rejected ones). -/
theorem glHybridLaw_shadowDistinguisher (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ)
    (p_amp : Polynomial ℕ) (V_amp : Triple × List Bool → Bool) (n : ℕ) (real : Bool) :
    Cslib.Crypto.glHybridLaw (shadowDistinguisher P m C_N p_amp V_amp n)
        ((P.toKeyExchange.execute (shadowParams P m C_N n).κ).map
          fun o => (o.transcript, o.aliceKey))
        (shadowParams P m C_N n).keyL (shadowParams P m C_N n).ℓ
        (shadowDistCoins P m C_N p_amp n)
        (if real then (shadowParams P m C_N n).ℓ else 0) =
      (shadowExperiment P m C_N n real).bind fun out =>
        if out.accepted then
          (Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map fun r => V_amp (out.inst, r)
        else PMF.pure false := by
  rw [glHybridLaw_shadowDistinguisher_factorThroughRawLaw,
    glHybridLaw_shadowDistinguisher_rawLaw_eq_shadowExperiment]
  exact verifierPostprocess_bind
    (shadowExperiment P m C_N n real) (p_amp.eval (5 * n + 2)) V_amp

/-- The six independent post-protocol blocks sampled by the shadow-transcript sampler. -/
private noncomputable def map_shadowExperiment_eq_samplerLaw_coinBlocks
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) :
    PMF (List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) := do
  let sp := shadowParams P m C_N n
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  pure (αBits, βBits, h, wRaw, g, vRaw)

/-- Turn one protocol outcome and the sampled shadow blocks into a transcript, using `[]` for an
out-of-range guessed length. -/
private def map_shadowExperiment_eq_samplerLaw_postprocess (sp : ShadowParams)
    (π : List Bool) (masksFlat : List Bool)
    (aux : List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) :
    List Bool :=
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) aux.1
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) aux.2.1
  if α ≤ sp.sA ∧ β ≤ sp.sB then
    buildShadowTranscript sp aux.2.2.1 (aux.2.2.2.1.take α) masksFlat aux.2.2.2.2.1
      (aux.2.2.2.2.2.take β) π
  else []

/-- The transcript law obtained by drawing the protocol outcome, the mask block, and then the six
auxiliary blocks used by the shadow transcript. -/
private noncomputable def map_shadowExperiment_eq_samplerLaw_blockLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) : PMF (List Bool) := do
  let sp := shadowParams P m C_N n
  let o ← P.toKeyExchange.execute sp.κ
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let aux ← map_shadowExperiment_eq_samplerLaw_coinBlocks P m C_N n
  pure (map_shadowExperiment_eq_samplerLaw_postprocess sp o.transcript masksFlat aux)

/-- The experiment transcript law is the explicit law of the independent shadow blocks. -/
private theorem shadowExperiment_map_eq_blockLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (real : Bool) :
    (shadowExperiment P m C_N n real).map
        (fun out => if out.accepted then out.inst.1 else []) =
      map_shadowExperiment_eq_samplerLaw_blockLaw P m C_N n := by
  classical
  simp [shadowExperiment, map_shadowExperiment_eq_samplerLaw_blockLaw,
    map_shadowExperiment_eq_samplerLaw_coinBlocks, map_shadowExperiment_eq_samplerLaw_postprocess,
    PMF.map, PMF.bind_const, Function.comp_def]

/-- The transcript law after parsing a sampler tape into the protocol coins and six shadow blocks,
before identifying the clocked run with the protocol execution. -/
private noncomputable def map_shadowExperiment_eq_samplerLaw_parsedLaw
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P m C_N n : ℕ) : PMF (List Bool) := do
  let sp := shadowParams P m C_N n
  let rA ← Cslib.BitString.uniformList sp.sA
  let rB ← Cslib.BitString.uniformList sp.sB
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  let π := ((Cslib.Kolmogorov.jointRunFor P.alice
    ((Cslib.Kolmogorov.sdNat sp.κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
    P.bob ((Cslib.Kolmogorov.sdNat sp.κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
    (sp.κ ^ D_P + C_P)).getD ([], [], [])).1
  pure (if α ≤ sp.sA ∧ β ≤ sp.sB then
    buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) π else [])

/-- Splitting one block from a uniform tape commutes with mapping a parser that factors through
that block and the remaining suffix. -/
private theorem uniformListMapSplitMap
    {α : Type*} (first second : ℕ)
    (f : List Bool → α) (g : List Bool → List Bool → α)
    (h : ∀ tape, f tape = g (tape.take first) (tape.drop first)) :
    (Cslib.BitString.uniformList (first + second)).map f =
      (Cslib.BitString.uniformList first).bind fun front =>
        (Cslib.BitString.uniformList second).map (g front) := by
  calc
    (Cslib.BitString.uniformList (first + second)).map f =
        (Cslib.BitString.uniformList (first + second)).bind
          (fun tape => PMF.pure (g (tape.take first) (tape.drop first))) := by
      rw [← PMF.bind_pure_comp]
      congr 1
      funext tape
      simp [h]
    _ = (Cslib.BitString.uniformList first).bind fun front =>
          (Cslib.BitString.uniformList second).map (g front) := by
      rw [Cslib.BitString.uniformList_bind_split first second
        (fun front rest => PMF.pure (g front rest))]
      apply congrArg (PMF.bind (Cslib.BitString.uniformList first))
      funext front
      change (Cslib.BitString.uniformList second).bind (PMF.pure ∘ g front) = _
      exact PMF.bind_pure_comp (g front) (Cslib.BitString.uniformList second)

/-- Splitting the uniform sampler tape into protocol coins and shadow blocks gives the parsed
law. -/
private theorem samplerLaw_eq_parsedLaw
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (m C_N n : ℕ) :
    samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
        (shadowSamplerCoins P m C_N) n =
      map_shadowExperiment_eq_samplerLaw_parsedLaw P D_P C_P m C_N n := by
  classical
  let sp := shadowParams P m C_N n
  let lA := sp.sA
  let lB := sp.sB
  let lα := Nat.log 2 sp.sA + 1
  let lβ := Nat.log 2 sp.sB + 1
  let lh := sp.sA ^ 2
  let lw := sp.sA
  let lg := sp.sB ^ 2
  let lv := sp.sB
  let lm := sp.ℓ * sp.keyL
  let t8 := lm
  let t7 := lv + t8
  let t6 := lg + t7
  let t5 := lw + t6
  let t4 := lh + t5
  let t3 := lβ + t4
  let t2 := lα + t3
  let t1 := lB + t2
  let total := lA + t1
  have hcoin : shadowSamplerCoins P m C_N n = total := by
    simp [shadowSamplerCoins, sp, lA, lB, lα, lβ, lh, lw, lg, lv, lm, t8, t7, t6, t5,
      t4, t3, t2, t1, total, Nat.add_assoc]
  let output := fun (rA rB αBits βBits h wRaw g vRaw masksFlat : List Bool) =>
    let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
    let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
    let π := ((Cslib.Kolmogorov.jointRunFor P.alice
      ((Cslib.Kolmogorov.sdNat sp.κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat sp.κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (sp.κ ^ D_P + C_P)).getD ([], [], [])).1
    if α ≤ sp.sA ∧ β ≤ sp.sB then
      buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) π else []
  let f8 := fun (rA rB αBits βBits h wRaw g vRaw masksFlat : List Bool) =>
    output rA rB αBits βBits h wRaw g vRaw masksFlat
  let f7 := fun (rA rB αBits βBits h wRaw g rest : List Bool) =>
    f8 rA rB αBits βBits h wRaw g (rest.take lv) (rest.drop lv)
  let f6 := fun (rA rB αBits βBits h wRaw rest : List Bool) =>
    f7 rA rB αBits βBits h wRaw (rest.take lg) (rest.drop lg)
  let f5 := fun (rA rB αBits βBits h rest : List Bool) =>
    f6 rA rB αBits βBits h (rest.take lw) (rest.drop lw)
  let f4 := fun (rA rB αBits βBits rest : List Bool) =>
    f5 rA rB αBits βBits (rest.take lh) (rest.drop lh)
  let f3 := fun (rA rB αBits rest : List Bool) =>
    f4 rA rB αBits (rest.take lβ) (rest.drop lβ)
  let f2 := fun (rA rB rest : List Bool) =>
    f3 rA rB (rest.take lα) (rest.drop lα)
  let f1 := fun (rA rest : List Bool) =>
    f2 rA (rest.take lB) (rest.drop lB)
  let f0 := fun (tape : List Bool) => f1 (tape.take lA) (tape.drop lA)
  rw [samplerLaw, hcoin]
  have hs1 : (Cslib.BitString.uniformList total).map f0 =
      (Cslib.BitString.uniformList lA).bind fun rA =>
        (Cslib.BitString.uniformList t1).map (f1 rA) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs2 (rA : List Bool) :
      (Cslib.BitString.uniformList t1).map (f1 rA) =
        (Cslib.BitString.uniformList lB).bind fun rB =>
          (Cslib.BitString.uniformList t2).map (f2 rA rB) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs3 (rA rB : List Bool) :
      (Cslib.BitString.uniformList t2).map (f2 rA rB) =
        (Cslib.BitString.uniformList lα).bind fun αBits =>
          (Cslib.BitString.uniformList t3).map (f3 rA rB αBits) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs4 (rA rB αBits : List Bool) :
      (Cslib.BitString.uniformList t3).map (f3 rA rB αBits) =
        (Cslib.BitString.uniformList lβ).bind fun βBits =>
          (Cslib.BitString.uniformList t4).map (f4 rA rB αBits βBits) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs5 (rA rB αBits βBits : List Bool) :
      (Cslib.BitString.uniformList t4).map (f4 rA rB αBits βBits) =
        (Cslib.BitString.uniformList lh).bind fun h =>
          (Cslib.BitString.uniformList t5).map (f5 rA rB αBits βBits h) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs6 (rA rB αBits βBits h : List Bool) :
      (Cslib.BitString.uniformList t5).map (f5 rA rB αBits βBits h) =
        (Cslib.BitString.uniformList lw).bind fun wRaw =>
          (Cslib.BitString.uniformList t6).map (f6 rA rB αBits βBits h wRaw) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs7 (rA rB αBits βBits h wRaw : List Bool) :
      (Cslib.BitString.uniformList t6).map (f6 rA rB αBits βBits h wRaw) =
        (Cslib.BitString.uniformList lg).bind fun g =>
          (Cslib.BitString.uniformList t7).map (f7 rA rB αBits βBits h wRaw g) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  have hs8 (rA rB αBits βBits h wRaw g : List Bool) :
      (Cslib.BitString.uniformList t7).map (f7 rA rB αBits βBits h wRaw g) =
        (Cslib.BitString.uniformList lv).bind fun vRaw =>
          (Cslib.BitString.uniformList lm).map (f8 rA rB αBits βBits h wRaw g vRaw) := by
    apply uniformListMapSplitMap
    intro tape
    rfl
  change (Cslib.BitString.uniformList total).map f0 =
    map_shadowExperiment_eq_samplerLaw_parsedLaw P D_P C_P m C_N n
  rw [hs1]
  simp_rw [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  simp only [map_shadowExperiment_eq_samplerLaw_parsedLaw]
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lA))
  funext rA
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lB))
  funext rB
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lα))
  funext αBits
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lβ))
  funext βBits
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lh))
  funext h
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lw))
  funext wRaw
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lg))
  funext g
  apply congrArg (PMF.bind (Cslib.BitString.uniformList lv))
  funext vRaw
  change (Cslib.BitString.uniformList lm).map (f8 rA rB αBits βBits h wRaw g vRaw) =
    (Cslib.BitString.uniformList lm).bind fun masksFlat => PMF.pure
      (output rA rB αBits βBits h wRaw g vRaw masksFlat)
  exact (PMF.bind_pure_comp (output rA rB αBits βBits h wRaw g vRaw)
    (Cslib.BitString.uniformList lm)).symm

/-- Reprove the clocked transcript identity directly from the protocol's completion field. -/
private theorem protocolClockedTranscript_eq_outcome
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P κ : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) (rA rB : List Bool)
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    ((Cslib.Kolmogorov.jointRunFor P.alice
      ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (κ ^ D_P + C_P)).getD ([], [], [])).1 = (P.outcome κ rA rB).1 := by
  have hcomplete := P.completes κ rA rB hA hB
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hcomplete
  have hOutcome : P.outcome κ rA rB = o := by
    unfold Cslib.Crypto.MachineProtocol.outcome
    rw [ho]
    rfl
  have hrun : Cslib.Kolmogorov.jointRunFor P.alice
      ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (P.time κ) = some (P.outcome κ rA rB) := by
    rw [hOutcome]
    exact ho
  have hrun' := Cslib.Kolmogorov.jointRunFor_mono (hT κ) hrun
  rw [List.map_append, List.map_append] at hrun'
  rw [List.map_append, List.map_append]
  rw [hrun']
  rfl

/-- Package the six independent auxiliary blocks before binding the independent mask block. -/
private theorem packShadowBlocks
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (π : List Bool) :
    ((map_shadowExperiment_eq_samplerLaw_coinBlocks P m C_N n).bind fun aux =>
      (Cslib.BitString.uniformList
        ((shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL)).bind fun masksFlat =>
        PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess
          (shadowParams P m C_N n) π masksFlat aux)) =
    ((do
      let αBits ← Cslib.BitString.uniformList
        (Nat.log 2 (shadowParams P m C_N n).sA + 1)
      let βBits ← Cslib.BitString.uniformList
        (Nat.log 2 (shadowParams P m C_N n).sB + 1)
      let h ← Cslib.BitString.uniformList ((shadowParams P m C_N n).sA ^ 2)
      let wRaw ← Cslib.BitString.uniformList (shadowParams P m C_N n).sA
      let g ← Cslib.BitString.uniformList ((shadowParams P m C_N n).sB ^ 2)
      let vRaw ← Cslib.BitString.uniformList (shadowParams P m C_N n).sB
      let masksFlat ← Cslib.BitString.uniformList
        ((shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL)
      pure (map_shadowExperiment_eq_samplerLaw_postprocess
        (shadowParams P m C_N n) π masksFlat (αBits, βBits, h, wRaw, g, vRaw)))) := by
  classical
  let sp := shadowParams P m C_N n
  change
    PMF.bind
      (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)) fun αBits =>
        PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)) fun βBits =>
          PMF.bind (Cslib.BitString.uniformList (sp.sA ^ 2)) fun h =>
            PMF.bind (Cslib.BitString.uniformList sp.sA) fun wRaw =>
              PMF.bind (Cslib.BitString.uniformList (sp.sB ^ 2)) fun g =>
                PMF.bind (Cslib.BitString.uniformList sp.sB) fun vRaw =>
                  PMF.pure (αBits, βBits, h, wRaw, g, vRaw))
      (fun aux => (Cslib.BitString.uniformList (sp.ℓ * sp.keyL)).bind fun masksFlat =>
        PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp π masksFlat aux)) =
    PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)) fun αBits =>
      PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)) fun βBits =>
        PMF.bind (Cslib.BitString.uniformList (sp.sA ^ 2)) fun h =>
          PMF.bind (Cslib.BitString.uniformList sp.sA) fun wRaw =>
            PMF.bind (Cslib.BitString.uniformList (sp.sB ^ 2)) fun g =>
              PMF.bind (Cslib.BitString.uniformList sp.sB) fun vRaw =>
                PMF.bind (Cslib.BitString.uniformList (sp.ℓ * sp.keyL)) fun masksFlat =>
                  PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp π masksFlat
                    (αBits, βBits, h, wRaw, g, vRaw))
  simp only [PMF.bind_bind, PMF.pure_bind]

/-- Replacing the parsed clocked run by protocol execution and commuting independent blocks
identifies the parsed law with the experiment block law. -/
private theorem parsedLaw_eq_blockLaw
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) (m C_N n : ℕ) :
    map_shadowExperiment_eq_samplerLaw_parsedLaw P D_P C_P m C_N n =
      map_shadowExperiment_eq_samplerLaw_blockLaw P m C_N n := by
  classical
  let sp := shadowParams P m C_N n
  let μA := Cslib.BitString.uniformList sp.sA
  let μB := Cslib.BitString.uniformList sp.sB
  let μMask := Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let μAux := map_shadowExperiment_eq_samplerLaw_coinBlocks P m C_N n
  have hclock :
      map_shadowExperiment_eq_samplerLaw_parsedLaw P D_P C_P m C_N n =
        μA.bind fun rA => μB.bind fun rB =>
          μAux.bind fun aux => μMask.bind fun masksFlat =>
            PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp
              (P.outcome sp.κ rA rB).1 masksFlat aux) := by
    simp only [map_shadowExperiment_eq_samplerLaw_parsedLaw,
      map_shadowExperiment_eq_samplerLaw_coinBlocks,
      map_shadowExperiment_eq_samplerLaw_postprocess, μAux]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rA hrA => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rB hrB => ?_
    have hA := Cslib.BitString.length_of_mem_support_uniformList hrA
    have hB := Cslib.BitString.length_of_mem_support_uniformList hrB
    rw [protocolClockedTranscript_eq_outcome
      (κ := (shadowParams P m C_N n).κ) hT rA rB hA hB]
    exact (packShadowBlocks
      P m C_N n (P.outcome (shadowParams P m C_N n).κ rA rB).1).symm
  have hcomm :
      (μA.bind fun rA => μB.bind fun rB =>
        μAux.bind fun aux => μMask.bind fun masksFlat =>
          PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp
            (P.outcome sp.κ rA rB).1 masksFlat aux)) =
      (μA.bind fun rA => μB.bind fun rB =>
        μMask.bind fun masksFlat => μAux.bind fun aux =>
          PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp
            (P.outcome sp.κ rA rB).1 masksFlat aux)) := by
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rA _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rB _ => ?_
    exact PMF.bind_comm μAux μMask fun aux masksFlat =>
      PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp
        (P.outcome sp.κ rA rB).1 masksFlat aux)
  have hblock :
      map_shadowExperiment_eq_samplerLaw_blockLaw P m C_N n =
        μA.bind fun rA => μB.bind fun rB =>
          μMask.bind fun masksFlat => μAux.bind fun aux =>
            PMF.pure (map_shadowExperiment_eq_samplerLaw_postprocess sp
              (P.outcome sp.κ rA rB).1 masksFlat aux) := by
    dsimp only [sp]
    simp [map_shadowExperiment_eq_samplerLaw_blockLaw,
      map_shadowExperiment_eq_samplerLaw_coinBlocks,
      map_shadowExperiment_eq_samplerLaw_postprocess,
      Cslib.Crypto.MachineProtocol.toKeyExchange, PMF.bind_bind, PMF.pure_bind,
      μA, μB, μMask, μAux, shadowParams]
    dsimp [sp]
    rfl
  exact hclock.trans (hcomm.trans hblock.symm)

/-- The transcript marginal of the shadow experiment (with `[]` on rejection) is the law of the
shadow-transcript sampler. -/
theorem map_shadowExperiment_eq_samplerLaw {P : Cslib.Crypto.MachineProtocol}
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) (m C_N n : ℕ) (real : Bool) :
    (shadowExperiment P m C_N n real).map
        (fun out => if out.accepted then out.inst.1 else []) =
      samplerLaw (shadowTranscriptSampler P D_P C_P m C_N) (shadowSamplerCoins P m C_N) n := by
  rw [shadowExperiment_map_eq_blockLaw,
    samplerLaw_eq_parsedLaw,
    parsedLaw_eq_blockLaw hT]

/-- For a fixed-length protocol and a length `n` with the length identity, every accepted
outcome is a triple `(πt, zt, zt)` with `|πt| = |zt| = n`, of encoded length `5 n + 2`. -/
theorem shadowExperiment_inst_of_accepted {P : Cslib.Crypto.MachineProtocol}
    (hfix : P.FixedLength) {m C_N n : ℕ} (real : Bool)
    (hlen : 2 * (shadowParams P m C_N n).M + 2 * (shadowParams P m C_N n).padPairs +
      (shadowParams P m C_N n).msgL + (shadowParams P m C_N n).padBit = n ∧
      (shadowParams P m C_N n).ℓ ≤ n)
    {out : ShadowOutcome} (hout : out ∈ (shadowExperiment P m C_N n real).support)
    (hacc : out.accepted = true) :
    out.inst.1.length = n ∧ out.inst.2.1 = out.inst.2.2 ∧ out.inst.2.1.length = n ∧
      (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 := by
  classical
  let sp := shadowParams P m C_N n
  change out ∈ (PMF.bind (P.toKeyExchange.execute sp.κ) (fun o => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨o, ho, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.ℓ * sp.keyL))
    (fun masksFlat => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨masksFlat, hmf, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.ℓ)
    (fun u => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨u, hu, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1))
    (fun αBits => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨αBits, hαBits, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1))
    (fun βBits => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨βBits, hβBits, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.sA ^ 2))
    (fun h => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨h, hh, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.sA)
    (fun wRaw => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨wRaw, hwRaw, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.sB ^ 2))
    (fun g => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨g, hg, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.sB)
    (fun vRaw => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨vRaw, hvRaw, hout⟩
  change out ∈ (PMF.pure _).support at hout
  rw [PMF.mem_support_pure_iff] at hout
  cases hout
  have hmfLen := Cslib.BitString.length_of_mem_support_uniformList hmf
  have huLen := Cslib.BitString.length_of_mem_support_uniformList hu
  have hαLen := Cslib.BitString.length_of_mem_support_uniformList hαBits
  have hβLen := Cslib.BitString.length_of_mem_support_uniformList hβBits
  have hhLen := Cslib.BitString.length_of_mem_support_uniformList hh
  have hwLen := Cslib.BitString.length_of_mem_support_uniformList hwRaw
  have hgLen := Cslib.BitString.length_of_mem_support_uniformList hg
  have hvLen := Cslib.BitString.length_of_mem_support_uniformList hvRaw
  change o ∈ (PMF.bind (Cslib.BitString.uniformList (P.coinsA sp.κ))
    (fun rA => _)).support at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨rA, hra, ho⟩
  change o ∈ (PMF.bind (Cslib.BitString.uniformList (P.coinsB sp.κ))
    (fun rB => _)).support at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨rB, hrb, ho⟩
  change o ∈ (PMF.pure _).support at ho
  rw [PMF.mem_support_pure_iff] at ho
  have hraLen := Cslib.BitString.length_of_mem_support_uniformList hra
  have hrbLen := Cslib.BitString.length_of_mem_support_uniformList hrb
  cases ho
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  have hab : α ≤ sp.sA ∧ β ≤ sp.sB := by
    change decide (α ≤ sp.sA ∧ β ≤ sp.sB) = true at hacc
    exact of_decide_eq_true hacc
  have hπ : (P.outcome sp.κ rA rB).1.length = sp.msgL := by
    change (P.outcome sp.κ rA rB).1.length = P.msgLen sp.κ
    exact P.length_transcript_outcome_eq_msgLen hfix hraLen hrbLen
  have hlen' : 2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n := by
    simpa [sp] using hlen.1
  have hℓn : sp.ℓ ≤ n := by
    simpa [sp] using hlen.2
  have hwTake : (wRaw.take α).length ≤ sp.sA := by
    exact (List.length_take_le _ _).trans hab.1
  have hvTake : (vRaw.take β).length ≤ sp.sB := by
    exact (List.length_take_le _ _).trans hab.2
  let blockA := h ++ wpad sp.sA (wRaw.take α) ++ masksFlat
  let blockB := g ++ wpad sp.sB (vRaw.take β)
  have hblockA : blockA.length = sp.lenA := by
    simp only [blockA, List.length_append, length_wpad hwTake, hhLen, hmfLen]
    simp [sp, shadowParams, pow_two]
  have hblockB : blockB.length = sp.lenB := by
    simp only [blockB, List.length_append, length_wpad hvTake, hgLen]
    simp [sp, shadowParams, pow_two]
  have hleA : sp.lenA ≤ sp.M := by
    change sp.lenA ≤ max sp.lenA sp.lenB
    exact Nat.le_max_left _ _
  have hleB : sp.lenB ≤ sp.M := by
    change sp.lenB ≤ max sp.lenA sp.lenB
    exact Nat.le_max_right _ _
  let paddedA := blockA ++ List.replicate (sp.M - blockA.length) false
  let paddedB := blockB ++ List.replicate (sp.M - blockB.length) false
  have hpaddedA : paddedA.length = sp.M := by
    simp only [paddedA, List.length_append, List.length_replicate, hblockA]
    omega
  have hpaddedB : paddedB.length = sp.M := by
    simp only [paddedB, List.length_append, List.length_replicate, hblockB]
    omega
  have hinter : (interleave paddedA paddedB).length = 2 * sp.M := by
    calc
      _ = 2 * paddedA.length := length_interleave (by rw [hpaddedA, hpaddedB])
      _ = 2 * sp.M := by rw [hpaddedA]
  have hπt : (buildShadowTranscript sp h (wRaw.take α) masksFlat g
      (vRaw.take β) (P.outcome sp.κ rA rB).1).length = n := by
    change ((interleave paddedA paddedB ++ List.replicate (2 * sp.padPairs) false) ++
      (P.outcome sp.κ rA rB).1 ++ List.replicate sp.padBit false).length = n
    simp only [List.length_append, List.length_replicate]
    rw [hinter, hπ]
    omega
  let zt := (if real then Cslib.Crypto.glBits (P.outcome sp.κ rA rB).2.1
      (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) else u) ++
    List.replicate (n - sp.ℓ) false
  have hzt : zt.length = n := by
    have hz : (if real then Cslib.Crypto.glBits (P.outcome sp.κ rA rB).2.1
        (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) else u).length = sp.ℓ := by
      cases real <;> simp [Cslib.Crypto.glBits, huLen]
    simp only [zt, List.length_append, List.length_replicate, hz]
    omega
  change (buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β)
      (P.outcome sp.κ rA rB).1).length = n ∧
    zt = zt ∧ zt.length = n ∧
    (Cslib.Crypto.encBitsTriple
      (buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β)
        (P.outcome sp.κ rA rB).1, zt, zt)).length = 5 * n + 2
  refine ⟨hπt, rfl, hzt, ?_⟩
  simp [Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.length_delimit, hπt, hzt]
  omega

end Cslib.Kolmogorov
