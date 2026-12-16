/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- needs the bodies of `shadowParams` and its private rescale bounds.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowRun
public import KolmogorovFrontier.KeyAgreementHardness.ShadowPrograms
public import KolmogorovFrontier.KeyAgreementHardness.ShadowSampler
public import KolmogorovFrontier.KeyAgreementHardness.ShadowDistinguisher
public import KolmogorovFrontier.KeyAgreementHardness.ShadowGood
-- needs the body of `ShadowGood` in the key-guesser soundness proofs.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowGood
public import KolmogorovFrontier.KeyAgreementHardness.ShadowAdvantage
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
-- needs the bodies of `rescale` and `sampleRescaleFiber` for reduction proofs.
import all KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.KeyAgreementConverse.Replay
import KolmogorovFrontier.InteractiveKC.Promise
public import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.Shared.TimeBoundedLifts
import CslibFrontier.Probability.PMF.Bind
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
# Key agreement implies hardness of interactive Kolmogorov complexity problems

From a fixed-length polynomial-time key-agreement protocol `P` the hardness proof builds, for each
length `n`, a *shadow protocol* whose transcript has length `n`: first both parties publish a hash
seed, a padded hash of their coins at a guessed length, and (Alice) the Goldreich–Levin masks; then
padding; then a run of `P`; both parties output the inner products of the key of `P` with the masks,
padded to length `n`. The shadow transcript together with the Goldreich–Levin bits of the real key
is a yes-instance of `RIKtP` with noticeable probability (the two short programs of the shadow
parties witness small interactive complexity), while together with uniform bits it is a no-instance
with overwhelming probability (the transcript is close to incompressible). A bounded-error algorithm
deciding the promise problem on infinitely many lengths therefore distinguishes the Goldreich–Levin
bits from uniform bits, and the multi-bit Goldreich–Levin guesser breaks the security of `P`. The
same construction with keys padded by `0`, `1` or `2` more zeros handles the pair problem `CIPair`
at every length.

The shadow protocol, the resource bounds and the programs of its parties, the sampler, the
distinguisher and its advantage are in the files `ShadowProtocol`, `ShadowAlice`, `ShadowBob`,
`ShadowRun`, `ShadowPrograms`, `ShadowSampler`, `ShadowDistinguisher`, `ShadowGood` and
`ShadowAdvantage` of this directory; this file contains the key guesser and the hardness theorems.

## Main definitions

* `Cslib.Kolmogorov.shadowKeyGuesser`, `Cslib.Kolmogorov.shadowGuessPoly`: the key guesser and its
  inverse success bound.
* `Cslib.Kolmogorov.pairOfTriple`, `Cslib.Kolmogorov.pairVerifier`: the pair instance of a triple
  and the triple verifier of a pair verifier.

## Main results

* `Cslib.Kolmogorov.RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_keyAgreementExists`,
  `Cslib.Kolmogorov.RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_log`: hardness of `RIKtP`.
* `Cslib.Kolmogorov.CIPair.not_mem_ioPromiseBPP_of_keyAgreementExists`,
  `Cslib.Kolmogorov.CIPair.not_mem_intervalIoPromiseBPP_of_keyAgreementExists`: hardness of
  `CIPair`.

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

/-! ### The key guesser -/

/-- The fiber-averaging key guesser: on `(κ, π)` with `κ` a power of two, draw `n` from the
fiber of `κ` and run the Goldreich–Levin guesser of the distinguisher at length `n` with
precision parameter `10 RA RB`; otherwise guess the empty word. -/
noncomputable def shadowKeyGuesser (P : Cslib.Crypto.MachineProtocol) (m C_N : ℕ)
    (p_amp : Polynomial ℕ) (V_amp : Triple × List Bool → Bool) :
    Cslib.Crypto.KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool) :=
  fun κ π =>
    if κ = 2 ^ Nat.log 2 κ then do
      let n ← sampleRescaleFiber m κ
      let sp := shadowParams P m C_N n
      Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n)
        (shadowDistCoins P m C_N p_amp n) sp.keyL sp.ℓ (10 * sp.RA * sp.RB) π
    else pure []

/-- For a polynomial-time protocol and verifier, the key guesser is probabilistic
polynomial-time. -/
theorem isPPT_shadowKeyGuesser {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly)
    (m C_N : ℕ) (hm : 1 ≤ m) (p_amp : Polynomial ℕ)
    {V_amp : Triple × List Bool → Bool}
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V_amp
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool) :
    (shadowKeyGuesser P m C_N p_amp V_amp).IsPPT
      Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encBits
  have hcondition : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : ℕ × List Bool => decide (input.1 = 2 ^ Nat.log 2 input.1))
      encInput Turing.MultiTapeTM.encBool := by
    have hκ : Turing.MultiTapeTM.ComputableInPolyTime
        (fun input : ℕ × List Bool => input.1) encInput Turing.MultiTapeTM.encUnary := by
      fun_prop
    have hpow : Turing.MultiTapeTM.ComputableInPolyTime
        (fun input : ℕ × List Bool => 2 ^ Nat.log 2 input.1)
        encInput Turing.MultiTapeTM.encUnary := by
      simpa [rescale, Function.comp_def] using
        (computableInPolyTime_rescale 1 (by omega)).comp hκ
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hκ hpow
  let encPair := Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encUnary
  let viewEnc := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)) Turing.MultiTapeTM.encBits
  let dist : ((ℕ × List Bool) × ℕ) →
      ((List Bool × List (List Bool) × List Bool) × List Bool) → Bool :=
    fun a v => shadowDistinguisher P m C_N p_amp V_amp a.2 v
  let coinLen : ((ℕ × List Bool) × ℕ) → ℕ :=
    fun a => shadowDistCoins P m C_N p_amp a.2
  let keyLen : ((ℕ × List Bool) × ℕ) → ℕ :=
    fun a => (shadowParams P m C_N a.2).keyL
  let ell : ((ℕ × List Bool) × ℕ) → ℕ :=
    fun a => (shadowParams P m C_N a.2).ℓ
  let p₀ : ((ℕ × List Bool) × ℕ) → ℕ := fun a =>
    10 * (shadowParams P m C_N a.2).RA * (shadowParams P m C_N a.2).RB
  let y : ((ℕ × List Bool) × ℕ) → List Bool := fun a => a.1.2
  have hshadow := computableInPolyTime_shadowDistinguisher hP m C_N hm p_amp hV
  have hsampleInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : (ℕ × List Bool) × ℕ => a.2) encPair Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hviewArg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) ×
          ((List Bool × List (List Bool) × List Bool) × List Bool) =>
        (q.1.2, q.2))
      (Turing.MultiTapeTM.encProd encPair viewEnc)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary viewEnc) := by
    fun_prop
  have hdist : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) ×
          ((List Bool × List (List Bool) × List Bool) × List Bool) =>
        dist q.1 q.2)
      (Turing.MultiTapeTM.encProd encPair viewEnc) Turing.MultiTapeTM.encBool := by
    exact hshadow.2.comp hviewArg
  have hcoin : Turing.MultiTapeTM.ComputableInPolyTime coinLen encPair
      Turing.MultiTapeTM.encUnary := by
    exact hshadow.1.comp hsampleInput
  have hkey : Turing.MultiTapeTM.ComputableInPolyTime keyLen encPair
      Turing.MultiTapeTM.encUnary := by
    have hkey' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n => (shadowParams P m C_N n).keyL)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      computableInPolyTime_shadowParams hP m C_N hm
        (f := ShadowParams.keyL) (by simp)
    exact hkey'.comp hsampleInput
  have hell : Turing.MultiTapeTM.ComputableInPolyTime ell encPair
      Turing.MultiTapeTM.encUnary := by
    have hell' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n => (shadowParams P m C_N n).ℓ)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      computableInPolyTime_shadowParams hP m C_N hm
        (f := ShadowParams.ℓ) (by simp)
    exact hell'.comp hsampleInput
  have hp₀ : Turing.MultiTapeTM.ComputableInPolyTime p₀ encPair
      Turing.MultiTapeTM.encUnary := by
    have hRA' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n => (shadowParams P m C_N n).RA)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      computableInPolyTime_shadowParams hP m C_N hm
        (f := ShadowParams.RA) (by simp)
    have hRB' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n => (shadowParams P m C_N n).RB)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      computableInPolyTime_shadowParams hP m C_N hm
        (f := ShadowParams.RB) (by simp)
    have hRA := hRA'.comp hsampleInput
    have hRB := hRB'.comp hsampleInput
    fun_prop
  have hy : Turing.MultiTapeTM.ComputableInPolyTime y encPair
      Turing.MultiTapeTM.encBits := by
    fun_prop
  have hgl : Cslib.Probability.IsPPTOn encPair Turing.MultiTapeTM.encBits
      (fun a => Cslib.Crypto.glGuess (dist a) (coinLen a) (keyLen a) (ell a) (p₀ a) (y a)) :=
    Cslib.Crypto.isPPTOn_glGuess hdist hcoin hkey hell hp₀ hy
  have hbranch : Cslib.Probability.IsPPTOn encInput Turing.MultiTapeTM.encBits
      (fun input => do
        let n ← sampleRescaleFiber m input.1
        Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n)
          (shadowDistCoins P m C_N p_amp n) (shadowParams P m C_N n).keyL
          (shadowParams P m C_N n).ℓ
          (10 * (shadowParams P m C_N n).RA * (shadowParams P m C_N n).RB) input.2) := by
    refine Cslib.Probability.IsPPTOn.bind_with
      ((isPPTOn_sampleRescaleFiber m hm).preprocess
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)) ?_
    simpa [dist, coinLen, keyLen, ell, p₀, y, encPair] using hgl
  have hno : Cslib.Probability.IsPPTOn encInput Turing.MultiTapeTM.encBits
      (fun _ : ℕ × List Bool => pure ([] : List Bool)) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  unfold Cslib.Crypto.KeyExchange.KeyGuesser.IsPPT
  change Cslib.Probability.IsPPTOn encInput Turing.MultiTapeTM.encBits
    (fun input => (id : List Bool → List Bool) <$>
      shadowKeyGuesser P m C_N p_amp V_amp input.1 input.2)
  simpa only [shadowKeyGuesser, id_map] using
    Cslib.Probability.IsPPTOn.ite hcondition hbranch hno

/-- The explicit inverse success bound of the key guesser at security parameter `κ`. -/
def shadowGuessPoly (m C_N D₃ κ : ℕ) : ℕ :=
  let L := (C_N + 3) * (m * (κ + 1) + 1)
  let B := κ ^ D₃ + D₃
  let R := 40 * (κ ^ D₃ + D₃ + 1) ^ 2
  2 ^ (m + 1) * (κ + 1) ^ m * (2 * (2 * κ + 2) ^ m) ^ (C_N + 3) *
    (8 * L ^ 2 * R * (256 * B * L ^ 4 * R ^ 4 + 2))

/-- The inverse success bound is positive. -/
theorem shadowGuessPoly_pos (m C_N D₃ κ : ℕ) : 0 < shadowGuessPoly m C_N D₃ κ := by
  unfold shadowGuessPoly; positivity

/-- The inverse success bound is polynomially bounded in `κ`. -/
theorem polynomiallyBounded_shadowGuessPoly (m C_N D₃ : ℕ) :
    Cslib.PolynomiallyBounded (shadowGuessPoly m C_N D₃) := by
  unfold shadowGuessPoly
  dsimp only
  fun_prop

/- The key guesser's success probability follows from averaging over the rescale fiber and the
Goldreich–Levin success bound. -/

/-- The key guesser's success probability is at least the contribution from any fixed
rescale-fiber length. -/
private theorem shadow_key_guesser_succ_ge_of_fiber_contribution
    {P : Cslib.Crypto.MachineProtocol} {m C_N : ℕ}
    (p_amp : Polynomial ℕ) (V_amp : Triple × List Bool → Bool) {n : ℕ} :
    let sp := shadowParams P m C_N n
    let κ := rescale m n
    let μ := (P.toKeyExchange.execute κ).map (fun o => (o.transcript, o.aliceKey))
    let G := μ.bind fun yx =>
      (Cslib.ProbComp.eval
        (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n)
          (shadowDistCoins P m C_N p_amp n) sp.keyL sp.ℓ
          (10 * sp.RA * sp.RB) yx.1)).map (fun g => decide (g = yx.2))
    (Cslib.ProbComp.eval (sampleRescaleFiber m κ) n).toReal * (G true).toReal ≤
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.anonKEGame (shadowKeyGuesser P m C_N p_amp V_amp) κ) : ℝ) := by
  classical
  let sp := shadowParams P m C_N n
  let κ := rescale m n
  let μ := (P.toKeyExchange.execute κ).map (fun o => (o.transcript, o.aliceKey))
  let F : ℕ → Cslib.Crypto.Game := fun n' =>
    μ.bind fun yx =>
      (Cslib.ProbComp.eval
        (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n')
          (shadowDistCoins P m C_N p_amp n') (shadowParams P m C_N n').keyL
          (shadowParams P m C_N n').ℓ
          (10 * (shadowParams P m C_N n').RA * (shadowParams P m C_N n').RB) yx.1)).map
        (fun g => decide (g = yx.2))
  have hκ : κ = 2 ^ Nat.log 2 κ := by
    dsimp [κ, rescale]
    rw [Nat.log_pow Nat.one_lt_two]
  have hgame : P.toKeyExchange.anonKEGame
        (shadowKeyGuesser P m C_N p_amp V_amp) κ =
      (Cslib.ProbComp.eval (sampleRescaleFiber m κ)).bind F := by
    simp only [Cslib.Crypto.KeyExchange.anonKEGame, Cslib.Crypto.Game.withSetup]
    simp only [shadowKeyGuesser, ite_eq_left hκ, Cslib.ProbComp.eval_bind,
      Cslib.ProbComp.eval_pure]
    change PMF.bind (P.toKeyExchange.execute κ) (fun o =>
      PMF.bind (PMF.bind (Cslib.ProbComp.eval (sampleRescaleFiber m κ))
        (fun a => Cslib.ProbComp.eval
          (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp a)
            (shadowDistCoins P m C_N p_amp a) (shadowParams P m C_N a).keyL
            (shadowParams P m C_N a).ℓ (10 * (shadowParams P m C_N a).RA *
              (shadowParams P m C_N a).RB) o.transcript)))
        (fun g => PMF.pure (decide (g = o.aliceKey)))) =
      PMF.bind (Cslib.ProbComp.eval (sampleRescaleFiber m κ)) F
    conv_lhs =>
      arg 2
      ext o
      rw [PMF.bind_bind]
    conv_lhs =>
      arg 2
      ext o
      arg 2
      ext a
      change (Cslib.ProbComp.eval
        (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp a)
          (shadowDistCoins P m C_N p_amp a) (shadowParams P m C_N a).keyL
          (shadowParams P m C_N a).ℓ (10 * (shadowParams P m C_N a).RA *
            (shadowParams P m C_N a).RB) o.transcript)).map
        (fun g => decide (g = o.aliceKey))
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind (Cslib.ProbComp.eval (sampleRescaleFiber m κ)))
    funext a
    dsimp [F, μ]
    rw [PMF.bind_map]
    rfl
  let ρ := Cslib.ProbComp.eval (sampleRescaleFiber m κ)
  let G := μ.bind fun yx =>
    (Cslib.ProbComp.eval
      (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n)
        (shadowDistCoins P m C_N p_amp n) sp.keyL sp.ℓ
        (10 * sp.RA * sp.RB) yx.1)).map (fun g => decide (g = yx.2))
  have hmass : ρ n * (G true) ≤
      (P.toKeyExchange.anonKEGame (shadowKeyGuesser P m C_N p_amp V_amp) κ) true := by
    calc
      ρ n * (G true) = ρ n * (F n true) := by simp [G, F, μ, sp]
      _ ≤ ∑' a, ρ a * F a true := le_tsum (fun a => ρ a * F a true) n
      _ = (ρ.bind F) true := (PMF.bind_apply ρ F true).symm
      _ = (P.toKeyExchange.anonKEGame
        (shadowKeyGuesser P m C_N p_amp V_amp) κ) true := by rw [← hgame]
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hmass
  rw [ENNReal.toReal_mul] at hreal
  simpa [ρ, G, F, μ, sp, κ, Cslib.Crypto.Game.succProbability,
    ENNReal.coe_toNNReal_eq_toReal] using hreal

/-- A positive length has inverse-polynomial mass under uniform sampling from its rescale fiber. -/
private theorem sample_rescale_fiber_mass_ge {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    let κ := rescale m n
    (1 / ((2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m)) ≤
      (Cslib.ProbComp.eval (sampleRescaleFiber m κ) n).toReal := by
  let κ := rescale m n
  let j := Nat.log 2 n / m
  dsimp only
  have hfiber : fiberLo m j ≤ n ∧ n < fiberHi m j :=
    (mem_rescaleFiber_iff hm).2 ⟨hn, rfl⟩
  have hκ : κ = 2 ^ j := by
    exact rescale_of_mem_fiber hm hfiber.1 hfiber.2
  have hκ' : rescale m n = 2 ^ j := by simpa [κ] using hκ
  rw [hκ']
  have hbase := le_eval_sampleRescaleFiber hm hfiber.1 hfiber.2
  have hden :
      (2 : ℝ) ^ (m + 1) * ((2 ^ j : ℕ) : ℝ) ^ m ≤
        (2 : ℝ) ^ (m + 1) * (((2 ^ j + 1 : ℕ) : ℝ) ^ m) := by
    gcongr; omega
  have hdenPos : 0 < (2 : ℝ) ^ (m + 1) * ((2 ^ j : ℕ) : ℝ) ^ m := by positivity
  exact (one_div_le_one_div_of_le hdenPos hden).trans hbase

/-- The Goldreich–Levin advantage lower-bounds the key guesser's success probability. -/
private theorem shadow_key_guesser_gl_success_ge
    {P : Cslib.Crypto.MachineProtocol} (hfix : P.FixedLength)
    {m C_N : ℕ} {p_amp : Polynomial ℕ} {V_amp : Triple × List Bool → Bool} {n : ℕ}
    (_hm : 1 ≤ m) (hn : 1 ≤ n)
    (hadv : let sp := shadowParams P m C_N n
      1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
        Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
          sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n)) :
    let sp := shadowParams P m C_N n
    let μ := (P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey))
    let G := μ.bind fun yx =>
      (Cslib.ProbComp.eval
        (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n)
          (shadowDistCoins P m C_N p_amp n) sp.keyL sp.ℓ
          (10 * sp.RA * sp.RB) yx.1)).map (fun g => decide (g = yx.2))
    ((2 : ℝ)⁻¹ ^ sp.ℓ /
      (8 * (sp.ℓ : ℝ) ^ 2 * (10 * sp.RA * sp.RB : ℕ) *
        (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (10 * sp.RA * sp.RB : ℕ) ^ 4 + 2))) ≤
      (G true).toReal := by
  classical
  let sp := shadowParams P m C_N n
  let μ := (P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey))
  let p₀ := 10 * sp.RA * sp.RB
  have hkey : ∀ yx ∈ μ.support, yx.2.length = sp.keyL := by
    intro yx hyx
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hyx
    have hexe := ho
    change o ∈ (PMF.bind (Cslib.BitString.uniformList (P.coinsA sp.κ)) (fun rA =>
      PMF.bind (Cslib.BitString.uniformList (P.coinsB sp.κ)) (fun rB =>
        PMF.pure (α := Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
          ⟨(P.outcome sp.κ rA rB).1, (P.outcome sp.κ rA rB).2.1,
            (P.outcome sp.κ rA rB).2.2⟩))).support at hexe
    rw [PMF.mem_support_bind_iff] at hexe
    rcases hexe with ⟨rA, hrA, ho⟩
    rw [PMF.mem_support_bind_iff] at ho
    rcases ho with ⟨rB, hrB, ho⟩
    rw [PMF.mem_support_pure_iff] at ho
    cases ho
    have hlen := P.length_aliceKey_outcome_eq_keyLen hfix
      (Cslib.BitString.length_of_mem_support_uniformList hrA)
      (Cslib.BitString.length_of_mem_support_uniformList hrB)
    simpa [sp, shadowParams] using hlen
  have hℓ : 0 < sp.ℓ := by
    change 0 < (C_N + 3) * n.size
    exact Nat.mul_pos (by omega) (Nat.size_pos.mpr (by omega))
  have hRA : 0 < sp.RA := by
    simpa only [sp, shadowParams] using Cslib.Probability.dyadicSize_pos _
  have hRB : 0 < sp.RB := by
    simpa only [sp, shadowParams] using Cslib.Probability.dyadicSize_pos _
  have hp₀ : 0 < p₀ := by dsimp [p₀]; positivity
  have hadv' : 1 / (p₀ : ℝ) ≤
      Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
        μ sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n) := by
    simpa [p₀, sp, μ, mul_assoc] using hadv
  have hgl := Cslib.Crypto.glGuess_success_ge hkey hℓ hp₀ hadv'
  simpa [μ, p₀] using hgl

/-- The key guesser's success probability combines the fiber mass and Goldreich–Levin bound. -/
private theorem shadow_key_guesser_probability_ge_of_gl_advantage
    {P : Cslib.Crypto.MachineProtocol} (hfix : P.FixedLength)
    {m C_N : ℕ}
    (hm : 1 ≤ m) {p_amp : Polynomial ℕ} {V_amp : Triple × List Bool → Bool} {n : ℕ}
    (hn : 1 ≤ n)
    (hadv : let sp := shadowParams P m C_N n
      1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
        Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
          sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n)) :
    let sp := shadowParams P m C_N n
    let κ := rescale m n
    let p₀ := 10 * sp.RA * sp.RB
    (1 / ((2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m)) *
      ((2 : ℝ)⁻¹ ^ sp.ℓ /
        (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
          (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2))) ≤
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.anonKEGame (shadowKeyGuesser P m C_N p_amp V_amp) κ) : ℝ) := by
  let sp := shadowParams P m C_N n
  let κ := rescale m n
  let p₀ := 10 * sp.RA * sp.RB
  let μ := (P.toKeyExchange.execute κ).map (fun o => (o.transcript, o.aliceKey))
  let G := μ.bind fun yx =>
    (Cslib.ProbComp.eval
      (Cslib.Crypto.glGuess (shadowDistinguisher P m C_N p_amp V_amp n)
        (shadowDistCoins P m C_N p_amp n) sp.keyL sp.ℓ p₀ yx.1)).map
      (fun g => decide (g = yx.2))
  have hgame := shadow_key_guesser_succ_ge_of_fiber_contribution p_amp V_amp
    (P := P) (m := m) (C_N := C_N) (n := n)
  have hfiber := sample_rescale_fiber_mass_ge hm hn
  have hgl := shadow_key_guesser_gl_success_ge hfix hm hn hadv
  have hprod := mul_le_mul hfiber hgl (by positivity) (by positivity)
  simpa only [] using hprod.trans hgame

/-- The explicit success denominator is bounded by the polynomial `shadowGuessPoly`. -/
private theorem shadow_guess_poly_inverse_le_probability_bound
    {P : Cslib.Crypto.MachineProtocol} {D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    let sp := shadowParams P m C_N n
    let κ := rescale m n
    let p₀ := 10 * sp.RA * sp.RB
    1 / (shadowGuessPoly m C_N D₃ κ : ℝ) ≤
      (1 / ((2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m)) *
        ((2 : ℝ)⁻¹ ^ sp.ℓ /
          (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
            (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2))) := by
  let sp := shadowParams P m C_N n
  let κ := rescale m n
  let p₀ := 10 * sp.RA * sp.RB
  let j := Nat.log 2 n / m
  let L := (C_N + 3) * (m * (κ + 1) + 1)
  let B := κ ^ D₃ + D₃
  let R := 40 * (B + 1) ^ 2
  let A := 2 * (2 * κ + 2) ^ m
  have hfiber : fiberLo m j ≤ n ∧ n < fiberHi m j :=
    (mem_rescaleFiber_iff hm).2 ⟨hn, rfl⟩
  have hκ : κ = 2 ^ j := by
    exact rescale_of_mem_fiber hm hfiber.1 hfiber.2
  have hsize : n.size ≤ m * (j + 1) := by
    apply Nat.size_le.2
    simpa [fiberHi, j] using hfiber.2
  have hjκ : j ≤ κ := by
    rw [hκ]
    exact (Nat.lt_two_pow_self (n := j)).le
  have hsize' : n.size ≤ m * (κ + 1) := by
    calc
      n.size ≤ m * (j + 1) := hsize
      _ ≤ m * (κ + 1) := Nat.mul_le_mul_left m (Nat.add_le_add_right hjκ 1)
  have hℓNat : sp.ℓ ≤ L := by
    dsimp [L]
    calc
      sp.ℓ = (C_N + 3) * n.size := by simp [sp, shadowParams]
      _ ≤ (C_N + 3) * (m * (κ + 1)) := Nat.mul_le_mul_left _ hsize'
      _ ≤ (C_N + 3) * (m * (κ + 1) + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hsum := hbnd κ
  have hcoinA : P.coinsA κ ≤ B := by dsimp [B]; omega
  have hcoinB : P.coinsB κ ≤ B := by dsimp [B]; omega
  have hkey : sp.keyL ≤ B := by
    change P.keyLen κ ≤ B
    dsimp [B]
    omega
  have hRA : sp.RA ≤ 2 * (B + 1) := by
    change Cslib.Probability.dyadicSize (P.coinsA κ) ≤ 2 * (B + 1)
    calc
      _ ≤ 2 * (P.coinsA κ + 1) := Cslib.Probability.dyadicSize_le _
      _ ≤ 2 * (B + 1) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hcoinA 1)
  have hRB : sp.RB ≤ 2 * (B + 1) := by
    change Cslib.Probability.dyadicSize (P.coinsB κ) ≤ 2 * (B + 1)
    calc
      _ ≤ 2 * (P.coinsB κ + 1) := Cslib.Probability.dyadicSize_le _
      _ ≤ 2 * (B + 1) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hcoinB 1)
  have hp₀ : p₀ ≤ R := by
    dsimp [p₀, R]
    calc
      10 * sp.RA * sp.RB ≤ 10 * (2 * (B + 1)) * (2 * (B + 1)) := by gcongr
      _ = 40 * (B + 1) ^ 2 := by ring
  have hrescale := rescale_pow_le hm hn
  have hsizePow : 2 ^ n.size ≤ 2 * n := by
    rw [Nat.size_eq_log_two_add_one (by omega : n ≠ 0), pow_add, pow_one]
    calc
      2 ^ Nat.log 2 n * 2 = 2 * 2 ^ Nat.log 2 n := Nat.mul_comm _ _
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hpowN : 2 * n ≤ A := by
    dsimp [A]
    calc
      2 * n ≤ 2 * (2 * κ) ^ m := Nat.mul_le_mul_left 2 hrescale.2.le
      _ ≤ 2 * (2 * κ + 2) ^ m :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) m)
  have hpowℓ : 2 ^ sp.ℓ ≤ A ^ (C_N + 3) := by
    have hbase : 2 ^ n.size ≤ A := hsizePow.trans hpowN
    have hbasePow := Nat.pow_le_pow_left hbase (C_N + 3)
    have hℓeq : sp.ℓ = (C_N + 3) * n.size := by simp [sp, shadowParams]
    rw [hℓeq]
    calc
      2 ^ ((C_N + 3) * n.size) = 2 ^ (n.size * (C_N + 3)) := by
        congr 1
        exact Nat.mul_comm _ _
      _ = (2 ^ n.size) ^ (C_N + 3) := by rw [← pow_mul]
      _ ≤ A ^ (C_N + 3) := hbasePow
  have hGLNat : 8 * sp.ℓ ^ 2 * p₀ *
      (256 * sp.keyL * sp.ℓ ^ 4 * p₀ ^ 4 + 2) ≤
      8 * L ^ 2 * R * (256 * B * L ^ 4 * R ^ 4 + 2) := by
    dsimp [L, R, B]
    gcongr
  have hdenNat :
      2 ^ (m + 1) * (κ + 1) ^ m * 2 ^ sp.ℓ *
        (8 * sp.ℓ ^ 2 * p₀ * (256 * sp.keyL * sp.ℓ ^ 4 * p₀ ^ 4 + 2)) ≤
      shadowGuessPoly m C_N D₃ κ := by
    rw [shadowGuessPoly]
    dsimp [A, L, R, B]
    gcongr
  have hdenR :
      (2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m * (2 : ℝ) ^ sp.ℓ *
        (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
          (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2)) ≤
      (shadowGuessPoly m C_N D₃ κ : ℝ) := by
    exact_mod_cast hdenNat
  have hℓpos : 0 < sp.ℓ := by
    rw [show sp.ℓ = (C_N + 3) * n.size by simp [sp, shadowParams]]
    exact Nat.mul_pos (by omega) (Nat.size_pos.mpr (by omega))
  have hRApos : 0 < sp.RA := by
    change 0 < Cslib.Probability.dyadicSize (P.coinsA κ)
    exact Cslib.Probability.dyadicSize_pos _
  have hRBpos : 0 < sp.RB := by
    change 0 < Cslib.Probability.dyadicSize (P.coinsB κ)
    exact Cslib.Probability.dyadicSize_pos _
  have hp₀pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hdenPos : 0 <
      (2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m * (2 : ℝ) ^ sp.ℓ *
        (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
          (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2)) := by
    positivity
  have hinv := one_div_le_one_div_of_le hdenPos hdenR
  have hrewrite :
      (1 / ((2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m)) *
          ((2 : ℝ)⁻¹ ^ sp.ℓ /
            (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
              (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2))) =
        1 / ((2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m * (2 : ℝ) ^ sp.ℓ *
          (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
            (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2))) := by
    field_simp
    rw [← mul_pow]
    norm_num
  change 1 / (shadowGuessPoly m C_N D₃ κ : ℝ) ≤
    (1 / ((2 : ℝ) ^ (m + 1) * ((κ + 1 : ℕ) : ℝ) ^ m)) *
      ((2 : ℝ)⁻¹ ^ sp.ℓ /
        (8 * (sp.ℓ : ℝ) ^ 2 * (p₀ : ℝ) *
          (256 * (sp.keyL : ℝ) * (sp.ℓ : ℝ) ^ 4 * (p₀ : ℝ) ^ 4 + 2)))
  rw [hrewrite]
  exact hinv

/-- At a length `n ≥ 1` where the distinguisher has advantage at least `1 / (10 RA RB)`, the key
guesser wins the key-guessing game at `κ = rescale m n` with probability at least
`1 / shadowGuessPoly m C_N D₃ κ`. -/
theorem shadowKeyGuesser_succ_ge {P : Cslib.Crypto.MachineProtocol} (hfix : P.FixedLength)
    {D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 1 ≤ m) {p_amp : Polynomial ℕ} {V_amp : Triple × List Bool → Bool} {n : ℕ}
    (hn : 1 ≤ n)
    (hadv : let sp := shadowParams P m C_N n
      1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
        Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
          sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n)) :
    1 / (shadowGuessPoly m C_N D₃ (rescale m n) : ℝ) ≤
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.anonKEGame (shadowKeyGuesser P m C_N p_amp V_amp) (rescale m n)) : ℝ) := by
  have hprob := shadow_key_guesser_probability_ge_of_gl_advantage
    (P := P) hfix (m := m) (C_N := C_N)
    hm (p_amp := p_amp) (V_amp := V_amp) hn hadv
  have hparam := shadow_guess_poly_inverse_le_probability_bound
    (P := P) (D₃ := D₃) (m := m) (C_N := C_N) hbnd hm hn
  simpa only [] using hparam.trans hprob

/-- If the distinguisher has advantage at least `1 / (10 RA RB)` for infinitely many `n`, then
the protocol is not secure against polynomial-time key guessers. -/
theorem not_anonKESecure_of_frequently_glAdvantage
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 1 ≤ m) {p_amp : Polynomial ℕ} {V_amp : Triple × List Bool → Bool}
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V_amp
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool)
    (hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
        Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
          sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n)) :
    ¬ P.toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
        (fun _ => Turing.MultiTapeTM.encBits) := by
  intro hsec
  let A := shadowKeyGuesser P m C_N p_amp V_amp
  have hA : A.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits) := by
    exact isPPT_shadowKeyGuesser hP m C_N hm p_amp hV
  have hNeg : Cslib.Crypto.Negligible
      (fun κ => Cslib.Crypto.Game.succProbability (P.toKeyExchange.anonKEGame A κ)) := by
    exact hsec A hA
  have hpoly : Cslib.PolynomiallyBounded
      (fun κ => 2 * shadowGuessPoly m C_N D₃ κ) := by
    exact (Cslib.PolynomiallyBounded.const 2).mul
      (polynomiallyBounded_shadowGuessPoly m C_N D₃)
  have hpos : ∀ κ, 0 < 2 * shadowGuessPoly m C_N D₃ κ := by
    intro κ
    exact Nat.mul_pos (by decide) (shadowGuessPoly_pos m C_N D₃ κ)
  have hsmall : ∀ᶠ κ : ℕ in Filter.atTop,
      (Cslib.Crypto.Game.succProbability (P.toKeyExchange.anonKEGame A κ) : ℝ) ≤
        1 / ((2 * shadowGuessPoly m C_N D₃ κ : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using
      (Cslib.Crypto.negligible_iff_eventually_le_inv_polynomial.mp hNeg
        (fun κ => 2 * shadowGuessPoly m C_N D₃ κ) hpoly hpos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hsmall
  let N := max 1 ((2 * K) ^ m)
  obtain ⟨n, hnN, hadv⟩ := Filter.frequently_atTop.mp hfreq N
  have hn : 1 ≤ n := by
    exact (Nat.le_max_left 1 ((2 * K) ^ m)).trans hnN
  have hpowLower : (2 * K) ^ m ≤ n := by
    exact (Nat.le_max_right 1 ((2 * K) ^ m)).trans hnN
  let κ := rescale m n
  have hres := rescale_pow_le hm hn
  have hκlarge : K ≤ κ := by
    have hpowStrict : (2 * K) ^ m < (2 * κ) ^ m := by
      exact lt_of_le_of_lt hpowLower (by simpa [κ] using hres.2)
    by_contra hnot
    have hκK : κ ≤ K := by omega
    have hpowMono : (2 * κ) ^ m ≤ (2 * K) ^ m :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hκK) m
    omega
  have hsmallκ := hK κ hκlarge
  have hsuccess :
      1 / (shadowGuessPoly m C_N D₃ κ : ℝ) ≤
        (Cslib.Crypto.Game.succProbability
          (P.toKeyExchange.anonKEGame A κ) : ℝ) := by
    simpa [κ] using shadowKeyGuesser_succ_ge hfix hbnd hm hn hadv
  have hQpos : 0 < (shadowGuessPoly m C_N D₃ (rescale m n) : ℝ) := by
    exact_mod_cast shadowGuessPoly_pos m C_N D₃ κ
  have hstrict :
      1 / (2 * (shadowGuessPoly m C_N D₃ κ : ℝ)) <
        1 / (shadowGuessPoly m C_N D₃ κ : ℝ) := by
    apply one_div_lt_one_div_of_lt hQpos
    nlinarith
  have hsmallκ' :
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.anonKEGame A κ) : ℝ) ≤
        1 / (2 * (shadowGuessPoly m C_N D₃ κ : ℝ)) := by
    push_cast at hsmallκ ⊢
    exact hsmallκ
  linarith

/-! ### Hardness of `RIKtP` -/

/-- `RIKtP` restricted to `QDelta` is not in `IoPromiseBPP` if a polynomial-time fixed-length
protocol with eventual disagreement at most `1 / 80` is secure against key guessers, for time
bounds `t n ≥ n ^ (1 + ε)`, thresholds `σY, σN ≥ (2 + η) log₂ n`, and `σN = O(log n)`. -/
theorem RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_fixedLength
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    (hdis : ∀ᶠ κ : ℕ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 80)
    (hsec : P.toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits))
    {t σY σN Δ : ℕ → ℕ}
    (ht : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n)
    (hY : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σY n)
    (hN : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σN n)
    (hNup : ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C * Nat.log 2 n) :
    (RIKtP t σY σN).restrict (QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  intro hBPP
  obtain ⟨D_P, C_P, hT⟩ :=
    Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  obtain ⟨dA, dB, D₂, D₃, c_hdr, hbnd, _hdescs⟩ :=
    exists_shadowPartyDescs hP hfix D_P C_P hT
  obtain ⟨ε, hε, ht'⟩ := ht
  obtain ⟨η₁, hη₁, hY'⟩ := hY
  obtain ⟨η₂, hη₂, hN'⟩ := hN
  obtain ⟨C_N, hNup'⟩ := hNup
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  have hY'' : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 n ≤ σY n := by
    filter_upwards [hY', Filter.eventually_ge_atTop (1 : ℕ)] with n hY'n hn
    have hlog : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
    calc
      (2 + η) * Real.logb 2 n ≤ (2 + η₁) * Real.logb 2 n := by
        apply mul_le_mul_of_nonneg_right _ hlog
        dsimp [η]
        linarith [min_le_left η₁ η₂]
      _ ≤ σY n := hY'n
  have hN'' : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 n ≤ σN n := by
    filter_upwards [hN', Filter.eventually_ge_atTop (1 : ℕ)] with n hN'n hn
    have hlog : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
    calc
      (2 + η) * Real.logb 2 n ≤ (2 + η₂) * Real.logb 2 n := by
        apply mul_le_mul_of_nonneg_right _ hlog
        dsimp [η]
        linarith [min_le_right η₁ η₂]
      _ ≤ σN n := hN'n
  obtain ⟨m₀, hreal₀⟩ := shadowReal_yes_prob_ge (t := t) (σY := σY)
    (σN := σN) (Δ := Δ) hP hfix hdis hT hε hη ht' hY'' hN'' C_N
  let m := max m₀ (2 * D₃ + 2)
  have hm₀ : m₀ ≤ m := le_max_left _ _
  have hm : 2 * D₃ + 2 ≤ m := le_max_right _ _
  have hreal := hreal₀ m hm₀
  have hideal := shadowIdeal_not_no_prob_le (t := t) (σY := σY)
    (σN := σN) (Δ := Δ) hP hfix hT hbnd hm hNup'
  obtain ⟨p_amp, V_amp, hV, hslice⟩ :=
    Cslib.Complexity.exists_amplified_slice_solver_of_mem_ioPromiseBPP hBPP
  have hfreq := glAdvantage_shadowDistinguisher_frequently_ge hP hfix hbnd
    (by omega : 2 * D₃ + 1 ≤ m) hreal hideal hslice
  exact (not_anonKESecure_of_frequently_glAdvantage hP hfix hbnd
    (by omega : 1 ≤ m) hV hfreq) hsec

/-- If key agreement exists, then `RIKtP` restricted to `QDelta` is not in `IoPromiseBPP`, for
time bounds `t n ≥ n ^ (1 + ε)`, thresholds `σY, σN ≥ (2 + η) log₂ n`, and
`σN = O(log n)`. -/
theorem RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_keyAgreementExists
    (hKA : Cslib.Crypto.KeyAgreementExists) {t σY σN Δ : ℕ → ℕ}
    (ht : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n)
    (hY : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σY n)
    (hN : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σN n)
    (hNup : ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C * Nat.log 2 n) :
    (RIKtP t σY σN).restrict (QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  obtain ⟨P, hP, hfix, hNeg, hsec⟩ :=
    Cslib.Crypto.KeyAgreementExists.exists_fixedLength hKA
  have hdis : ∀ᶠ κ : ℕ in Filter.atTop,
      P.toKeyExchange.disagreement κ ≤ 1 / 80 := by
    obtain ⟨N, hN⟩ :=
      (Cslib.Crypto.negligible_iff
        (fun κ : ℕ => (P.toKeyExchange.disagreement κ).toNNReal)).mp hNeg
        (0 : ℕ) (1 / 80 : NNReal) (show (0 : NNReal) < (1 / 80 : NNReal) by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with κ hκ
    have hsmall : (P.toKeyExchange.disagreement κ).toNNReal < (1 / 80 : NNReal) := by
      simpa using hN κ (le_trans (Nat.le_max_left N 1) hκ)
    have hle1 : P.toKeyExchange.disagreement κ ≤ 1 := by
      unfold Cslib.Crypto.KeyExchange.disagreement
      calc
        (P.toKeyExchange.execute κ).toOuterMeasure
            {o | o.aliceKey ≠ o.bobKey} ≤
            (P.toKeyExchange.execute κ).toOuterMeasure Set.univ :=
          (P.toKeyExchange.execute κ).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 :=
          (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    have htop : P.toKeyExchange.disagreement κ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    calc
      P.toKeyExchange.disagreement κ =
          (P.toKeyExchange.disagreement κ).toNNReal :=
        (ENNReal.coe_toNNReal htop).symm
      _ ≤ (1 / 80 : NNReal) := by exact_mod_cast hsmall.le
      _ = 1 / 80 := by norm_num
  exact RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_fixedLength hP hfix
    hdis hsec ht hY hN hNup

/-- Negligible disagreement is eventually at most `1 / 80`. -/
theorem eventually_disagreement_le_of_negligible {P : Cslib.Crypto.MachineProtocol}
    (hNeg : Cslib.Crypto.Negligible (fun κ => (P.toKeyExchange.disagreement κ).toNNReal)) :
    ∀ᶠ κ : ℕ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 80 := by
  obtain ⟨N, hN⟩ :=
    (Cslib.Crypto.negligible_iff
      (fun κ : ℕ => (P.toKeyExchange.disagreement κ).toNNReal)).mp hNeg
      (0 : ℕ) (1 / 80 : NNReal) (show (0 : NNReal) < (1 / 80 : NNReal) by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with κ hκ
  have hsmall : (P.toKeyExchange.disagreement κ).toNNReal < (1 / 80 : NNReal) := by
    simpa using hN κ ((Nat.le_max_left N 1).trans hκ)
  have hle1 : P.toKeyExchange.disagreement κ ≤ 1 := by
    unfold Cslib.Crypto.KeyExchange.disagreement
    calc
      (P.toKeyExchange.execute κ).toOuterMeasure
          {o | o.aliceKey ≠ o.bobKey} ≤
        (P.toKeyExchange.execute κ).toOuterMeasure Set.univ :=
        (P.toKeyExchange.execute κ).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  have htop : P.toKeyExchange.disagreement κ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  calc
    P.toKeyExchange.disagreement κ =
        (P.toKeyExchange.disagreement κ).toNNReal :=
      (ENNReal.coe_toNNReal htop).symm
    _ ≤ (1 / 80 : NNReal) := by exact_mod_cast hsmall.le
    _ = 1 / 80 := by norm_num

/-- If key agreement exists, then for all `c1, c2 > 2` and `t n ≥ n ^ (1 + ε)`,
`RIKtP t (c1 log n) (c2 log n)` restricted to `QDelta` is not in `IoPromiseBPP`. -/
theorem RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_log
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t Δ : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n) :
    (RIKtP t (logThreshold c1) (logThreshold c2)).restrict (QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  have hη1 : 0 < (c1 - 2) / 2 := by linarith
  have hη2 : 0 < (c2 - 2) / 2 := by linarith
  have hY : ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 n ≤ logThreshold c1 n := by
    refine ⟨(c1 - 2) / 2, hη1, ?_⟩
    exact eventually_real_le_logThreshold (c := c1)
      (c' := 2 + (c1 - 2) / 2) (by linarith)
  have hN : ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 n ≤ logThreshold c2 n := by
    refine ⟨(c2 - 2) / 2, hη2, ?_⟩
    exact eventually_real_le_logThreshold (c := c2)
      (c' := 2 + (c2 - 2) / 2) (by linarith)
  obtain ⟨C, hNup⟩ := exists_logThreshold_le_mul_natLog c2
  exact RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_keyAgreementExists hKA
    ⟨ε, hε, ht⟩ hY hN ⟨C, hNup⟩

/-- The same problem is not in `IntervalIoPromiseBPP`. -/
theorem RIKtP.restrict_QDelta_not_mem_intervalIoPromiseBPP_log
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t Δ : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n) :
    (RIKtP t (logThreshold c1) (logThreshold c2)).restrict (QDelta t Δ) ∉
      Cslib.Complexity.IntervalIoPromiseBPP Cslib.Crypto.encBitsTriple := by
  intro hInt
  have hne : ∃ᶠ m_enc : ℕ in Filter.atTop,
      (((RIKtP t (logThreshold c1) (logThreshold c2)).restrict (QDelta t Δ)).restrict
        (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m_enc)).promise.Nonempty := by
    obtain ⟨P, hP, hfix, hNeg, _hsec⟩ :=
      Cslib.Crypto.KeyAgreementExists.exists_fixedLength hKA
    have hdis := eventually_disagreement_le_of_negligible hNeg
    obtain ⟨D_P, C_P, hT⟩ :=
      Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
    let η := min ((c1 - 2) / 2) ((c2 - 2) / 2)
    have hη : 0 < η := by
      dsimp [η]
      exact lt_min (by linarith) (by linarith)
    have hη1 : 2 + η < c1 := by
      dsimp [η]
      linarith [min_le_left ((c1 - 2) / 2) ((c2 - 2) / 2)]
    have hη2 : 2 + η < c2 := by
      dsimp [η]
      linarith [min_le_right ((c1 - 2) / 2) ((c2 - 2) / 2)]
    have hY : ∀ᶠ n : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 n ≤ logThreshold c1 n :=
      eventually_real_le_logThreshold (c := c1) (c' := 2 + η) hη1
    have hN : ∀ᶠ n : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 n ≤ logThreshold c2 n :=
      eventually_real_le_logThreshold (c := c2) (c' := 2 + η) hη2
    obtain ⟨m₀, hmass⟩ := shadowReal_yes_prob_ge (t := t)
      (σY := logThreshold c1) (σN := logThreshold c2) (Δ := Δ)
      hP hfix hdis hT hε hη ht hY hN 0
    have hmass' := hmass m₀ le_rfl
    obtain ⟨N, hNmass⟩ := Filter.eventually_atTop.1 hmass'
    apply Filter.frequently_atTop.2
    intro M
    let n := max M N
    have hprob := hNmass n (le_max_right M N)
    let sp := shadowParams P m₀ 0 n
    let S : Set ShadowOutcome := {out | out.accepted ∧
      (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 ∧
      out.inst ∈ ((RIKtP t (logThreshold c1) (logThreshold c2)).restrict
        (QDelta t Δ)).yes}
    have hprob' : 1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal := by
      simpa [sp, S] using hprob
    have hRA : (0 : ℝ) < (sp.RA : ℝ) := by
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
    have hRB : (0 : ℝ) < (sp.RB : ℝ) := by
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
    have hpos : 0 < 1 / (8 * (sp.RA : ℝ) * sp.RB) := by positivity
    have houter : 0 < ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal :=
      lt_of_lt_of_le hpos hprob'
    have hmeasure : (shadowRealExperiment P m₀ 0 n).toOuterMeasure S ≠ 0 := by
      intro hz
      rw [hz] at houter
      simp at houter
    have hsex : ∃ out : ShadowOutcome, out ∈ S := by
      by_contra hnone
      have hdisjoint : Disjoint (shadowRealExperiment P m₀ 0 n).support S :=
        Set.disjoint_left.2 (by
          intro out houtSupport houtS
          exact hnone ⟨out, houtS⟩)
      exact hmeasure
        ((PMF.toOuterMeasure_apply_eq_zero_iff (shadowRealExperiment P m₀ 0 n) S).2 hdisjoint)
    obtain ⟨out, hout⟩ := hsex
    rcases hout with ⟨_hacc, hlen, hi⟩
    refine ⟨5 * n + 2, by omega, ?_⟩
    refine ⟨out.inst, Or.inl ?_⟩
    exact ⟨hi, by simpa [Cslib.Complexity.lengthSlice] using hlen⟩
  have hio := Cslib.Complexity.mem_ioPromiseBPP_of_mem_intervalIoPromiseBPP hne hInt
  exact RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_log hKA hc1 hc2 hε ht hio

/-- Key agreement produces a yes-instance of the zero-`QDelta` restriction at every sufficiently
large encoded length of the form `5 * n + 2`. -/
private theorem riktp_yes_length_slice_eventually
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ i : Triple,
      i ∈ ((RIKtP t (logThreshold c1) (logThreshold c2)).restrict
        (QDelta t (fun _ => 0))).yes ∧
      (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2 := by
  obtain ⟨P, hP, hfix, hNeg, _hsec⟩ :=
    Cslib.Crypto.KeyAgreementExists.exists_fixedLength hKA
  have hdis := eventually_disagreement_le_of_negligible hNeg
  obtain ⟨D_P, C_P, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  let η := min ((c1 - 2) / 2) ((c2 - 2) / 2)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by linarith) (by linarith)
  have hY : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 n ≤ logThreshold c1 n :=
    eventually_real_le_logThreshold (c := c1) (c' := 2 + η) (by
      have hη₁ : η ≤ (c1 - 2) / 2 := min_le_left _ _
      linarith)
  have hN : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 n ≤ logThreshold c2 n :=
    eventually_real_le_logThreshold (c := c2) (c' := 2 + η) (by
      have hη₂ : η ≤ (c2 - 2) / 2 := min_le_right _ _
      linarith)
  obtain ⟨m₀, hprob⟩ := shadowReal_yes_prob_ge
    (t := t) (σY := logThreshold c1) (σN := logThreshold c2) (Δ := fun _ => 0)
    hP hfix hdis hT hε hη ht hY hN 0
  have hprob := hprob m₀ le_rfl
  filter_upwards [hprob] with n hprob
  let sp := shadowParams P m₀ 0 n
  let S : Set ShadowOutcome := {out | out.accepted ∧
    (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 ∧
    out.inst ∈ ((RIKtP t (logThreshold c1) (logThreshold c2)).restrict
      (QDelta t (fun _ => 0))).yes}
  change 1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
    ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal at hprob
  have hRA : (0 : ℝ) < (sp.RA : ℝ) := by
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
  have hRB : (0 : ℝ) < (sp.RB : ℝ) := by
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
  have hpos : 0 < 1 / (8 * (sp.RA : ℝ) * sp.RB) := by positivity
  have houter : 0 < ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal :=
    lt_of_lt_of_le hpos hprob
  have hmeasure : (shadowRealExperiment P m₀ 0 n).toOuterMeasure S ≠ 0 := by
    intro hz
    rw [hz] at houter
    simp at houter
  have hex : ∃ out : ShadowOutcome,
      out ∈ (shadowRealExperiment P m₀ 0 n).support ∧ out ∈ S := by
    by_contra hnone
    have hdisj : Disjoint (shadowRealExperiment P m₀ 0 n).support S :=
      Set.disjoint_left.2 (by
        intro out houtSupport houtS
        exact hnone ⟨out, houtSupport, houtS⟩)
    exact hmeasure
      ((PMF.toOuterMeasure_apply_eq_zero_iff (shadowRealExperiment P m₀ 0 n) S).2 hdisj)
  obtain ⟨out, _houtSupport, houtS⟩ := hex
  exact ⟨out.inst, houtS.2.2, houtS.2.1⟩

/-- The unrestricted problem `RIKtP t (c1 log n) (c2 log n)` is not in `IoPromiseBPP`. -/
theorem RIKtP.not_mem_ioPromiseBPP_log
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n) :
    RIKtP t (logThreshold c1) (logThreshold c2) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  intro hQ
  let Q := RIKtP t (logThreshold c1) (logThreshold c2)
  let Q' := Q.restrict (QDelta t (fun _ => 0))
  have hQ'not : Q' ∉ Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
    exact RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_log hKA hc1 hc2 hε ht
      (Δ := fun _ => 0)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (riktp_yes_length_slice_eventually hKA hc1 hc2 hε ht)
  have hshape {a : Triple} (ha : a ∈ Q.promise) :
      a.1.length = a.2.1.length ∧ a.2.1.length = a.2.2.length := by
    change a ∈ (rikYesRaw t (logThreshold c1) \ rikNoRaw (logThreshold c2)) ∪
      rikNoRaw (logThreshold c2) at ha
    rcases ha with ha | ha
    · change a ∈ rikYesRaw t (logThreshold c1) \ rikNoRaw (logThreshold c2) at ha
      rcases ha with ⟨ha, _⟩
      simp only [rikYesRaw, Set.mem_ofPred_eq] at ha
      exact ⟨ha.1, ha.2.1⟩
    · change a ∈ rikNoRaw (logThreshold c2) at ha
      simp only [rikNoRaw, Set.mem_ofPred_eq] at ha
      exact ⟨ha.1, ha.2.1⟩
  have hsliceTransfer {m : ℕ} (hm : 5 * N + 2 ≤ m)
      (hne : (Q.restrict
        (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).promise.Nonempty) :
      (Q'.restrict
        (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).promise.Nonempty := by
    rcases hne with ⟨a, ha⟩
    have ha' : a ∈ (Q.restrict (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).yes ∨
        a ∈ (Q.restrict (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).no := by
      simpa only [Cslib.Complexity.PromiseProblem.promise, Set.mem_union] using ha
    have hlen : (Cslib.Crypto.encBitsTriple a).length = m := by
      rcases ha' with hy | hn
      · change a ∈ Q.yes ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m at hy
        exact hy.2
      · change a ∈ Q.no ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m at hn
        exact hn.2
    have haQ : a ∈ Q.promise := by
      change a ∈ Q.yes ∪ Q.no
      rcases ha' with hy | hn
      · exact Or.inl hy.1
      · exact Or.inr hn.1
    obtain ⟨h1, h2⟩ := hshape haQ
    have henc : (Cslib.Crypto.encBitsTriple a).length = 5 * a.1.length + 2 := by
      simp only [Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.length_encProd,
        Turing.MultiTapeTM.encBits_apply, h1, h2]
      omega
    have hNk : N ≤ a.1.length := by omega
    obtain ⟨i, hi, hilen⟩ := hN a.1.length hNk
    have hIm : (Cslib.Crypto.encBitsTriple i).length = m := by omega
    refine ⟨i, ?_⟩
    change i ∈ (Q'.restrict (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).yes ∨
      i ∈ (Q'.restrict (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).no
    rw [Cslib.Complexity.PromiseProblem.yes_restrict,
      Cslib.Complexity.PromiseProblem.no_restrict]
    exact Or.inl ⟨hi, hIm⟩
  have hQ'mem : Q' ∈ Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
    rcases hQ with ⟨p, V, hV, hfreq⟩
    refine ⟨p, V, hV, ?_⟩
    refine (hfreq.and_eventually (Filter.eventually_atTop.2
      ⟨5 * N + 2, fun _ hm => hm⟩)).mono ?_
    intro m hm
    rcases hm with ⟨⟨hne, hsolve⟩, hm⟩
    refine ⟨hsliceTransfer hm hne, ?_⟩
    intro a
    constructor
    · intro ha
      apply (hsolve a).1
      rw [Cslib.Complexity.PromiseProblem.yes_restrict]
      have ha' : a ∈ Q'.yes ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m := by
        simpa only [Cslib.Complexity.PromiseProblem.yes_restrict] using ha
      rcases ha' with ⟨haQ', haSlice⟩
      change a ∈ Q.yes ∩ QDelta t (fun _ => 0) at haQ'
      exact ⟨haQ'.1, haSlice⟩
    · intro ha
      apply (hsolve a).2
      rw [Cslib.Complexity.PromiseProblem.no_restrict]
      have ha' : a ∈ Q'.no ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m := by
        simpa only [Cslib.Complexity.PromiseProblem.no_restrict] using ha
      rcases ha' with ⟨haQ', haSlice⟩
      change a ∈ Q.no ∩ QDelta t (fun _ => 0) at haQ'
      exact ⟨haQ'.1, haSlice⟩
  exact hQ'not hQ'mem

/-- Eventually every slice of encoded length `5 n + 2` of `RIKtP` restricted to `QDelta`
contains a yes-instance. -/
theorem RIKtP.eventually_yes_slice_nonempty_log
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n) (Δ : ℕ → ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ i : Triple,
      i ∈ ((RIKtP t (logThreshold c1) (logThreshold c2)).restrict (QDelta t Δ)).yes ∧
      (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2 := by
  obtain ⟨P, hP, hfix, hNeg, _⟩ :=
    Cslib.Crypto.KeyAgreementExists.exists_fixedLength hKA
  have hdis := eventually_disagreement_le_of_negligible hNeg
  obtain ⟨D_P, C_P, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  have hη₁ : 0 < (c1 - 2) / 2 := by linarith
  have hη₂ : 0 < (c2 - 2) / 2 := by linarith
  let η := min ((c1 - 2) / 2) ((c2 - 2) / 2)
  have hη : 0 < η := lt_min hη₁ hη₂
  have hY : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 n ≤ logThreshold c1 n := by
    apply eventually_real_le_logThreshold
    have hηle : η ≤ (c1 - 2) / 2 := min_le_left _ _
    dsimp [η]
    linarith
  have hN : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 n ≤ logThreshold c2 n := by
    apply eventually_real_le_logThreshold
    have hηle : η ≤ (c2 - 2) / 2 := min_le_right _ _
    dsimp [η]
    linarith
  obtain ⟨m₀, hyes⟩ :=
    shadowReal_yes_prob_ge hP hfix hdis hT hε hη ht hY hN 0
  have hmass := hyes m₀ le_rfl
  filter_upwards [hmass] with n hn
  let sp := shadowParams P m₀ 0 n
  let S : Set ShadowOutcome := {out | out.accepted ∧
    (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 ∧
    out.inst ∈ ((RIKtP t (logThreshold c1) (logThreshold c2)).restrict (QDelta t Δ)).yes}
  change 1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
    ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal at hn
  have hRA : (0 : ℝ) < (sp.RA : ℝ) := by
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
  have hRB : (0 : ℝ) < (sp.RB : ℝ) := by
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
  have hpos : 0 < 1 / (8 * (sp.RA : ℝ) * sp.RB) := by positivity
  have houter : 0 < ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal :=
    lt_of_lt_of_le hpos hn
  have hmeasure : (shadowRealExperiment P m₀ 0 n).toOuterMeasure S ≠ 0 := by
    intro hz
    rw [hz] at houter
    simp at houter
  have hsex : ∃ out : ShadowOutcome, out ∈ S := by
    by_contra hnone
    have hdisj : Disjoint (shadowRealExperiment P m₀ 0 n).support S :=
      Set.disjoint_left.2 (by
        intro out houtSupport houtS
        exact hnone ⟨out, houtS⟩)
    exact hmeasure
      ((PMF.toOuterMeasure_apply_eq_zero_iff (shadowRealExperiment P m₀ 0 n) S).2 hdisj)
  obtain ⟨out, houtS⟩ := hsex
  rcases houtS with ⟨_, hlen, hi⟩
  exact ⟨out.inst, hi, hlen⟩

/-! ### Hardness of `CIPair` -/

/-- If `σY k + |sdNat (2 k)| + C < σN k` eventually for every `C`, then the yes- and no-conditions
of `CIPair` are disjoint on all pairs of large enough total length. -/
theorem ciYesRaw_disjoint_ciNoRaw_eventually {t σY σN : ℕ → ℕ}
    (hgap : ∀ C : ℕ, ∀ᶠ k : ℕ in Filter.atTop,
      σY k + (sdNat (2 * k)).length + C < σN k) :
    ∃ K₀ : ℕ, Disjoint
      {p : List Bool × List Bool | K₀ ≤ p.1.length + p.2.length ∧ p ∈ ciYesRaw t σY}
      (ciNoRaw σN) := by
  obtain ⟨C₀, hcompress⟩ := exists_plain_encProd_interactive_le
  let C₁ := 2 * copyOverhead + 2
  have hgapEventually := (hgap C₀).and (hgap C₁)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 hgapEventually
  refine ⟨K₀, Set.disjoint_left.2 ?_⟩
  intro p hp hno
  rcases hp with ⟨hlarge, hy⟩
  let k := p.1.length + p.2.length
  have hgapAt := hK₀ k hlarge
  change interactivePair t p.1 p.2 ≤
    plain p.1 + (σY (p.1.length + p.2.length) : ℕ∞) at hy
  change plain p.1 + (σN (p.1.length + p.2.length) : ℕ∞) ≤
    plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits p)
    at hno
  have hsmall : interactiveAt (t k) p.1 p.2 p.2 ≤
      ((plainNat p.1 + σY k : ℕ) : ℕ∞) := by
    simpa only [interactivePair, k, ← natCast_plainNat, ← Nat.cast_add] using hy
  obtain ⟨pA, pB, hrun, hprog⟩ :=
    (interactiveAt_le_natCast_iff (t := t k) (π := p.1) (x := p.2) (y := p.2)
      (k := plainNat p.1 + σY k)).mp hsmall
  have hno' : ((plainNat p.1 + σN k : ℕ) : ℕ∞) ≤
      plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (p.1, p.2)) := by
    simpa only [k, ← natCast_plainNat, ← Nat.cast_add] using hno
  by_cases hcase : plainNat p.1 + σY k ≤ 2 * k
  · have hA : pA.length ≤ 2 * k := by omega
    have hsd : (sdNat pA.length).length ≤ (sdNat (2 * k)).length := by
      rw [length_sdNat, length_sdNat]
      have hsize := Nat.size_le_size hA
      have hsize' := Nat.size_le_size hsize
      omega
    have hprog' : pA.length + pB.length + (sdNat pA.length).length + C₀ ≤
        plainNat p.1 + σY k + (sdNat (2 * k)).length + C₀ := by omega
    have hcomp := hcompress (t k) pA pB (p.1, p.2, p.2) hrun
    have hcomp' : plain
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (p.1, p.2)) ≤
        ((plainNat p.1 + σY k + (sdNat (2 * k)).length + C₀ : ℕ) : ℕ∞) :=
      hcomp.trans (by exact_mod_cast hprog')
    have hnatlt : plainNat p.1 + σY k + (sdNat (2 * k)).length + C₀ <
        plainNat p.1 + σN k := by omega
    have hlt : plain
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (p.1, p.2)) < ((plainNat p.1 + σN k : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hcomp' (by exact_mod_cast hnatlt)
    exact (not_lt_of_ge hno' hlt)
  · have hgap' : σY k + 2 * copyOverhead + 2 < σN k := by
      dsimp [C₁] at hgapAt
      omega
    have hlen :
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (p.1, p.2)).length = 2 * p.1.length + 1 + p.2.length := by
      simp only [length_encProd, encBits_apply]
    have hlen' :
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (p.1, p.2)).length + copyOverhead ≤ 2 * k + 1 + copyOverhead := by
      rw [hlen]
      dsimp [k]
      omega
    have hcomp : plain
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (p.1, p.2)) ≤ ((2 * k + 1 + copyOverhead : ℕ) : ℕ∞) := by
      exact (plain_le_length_add _).trans (by exact_mod_cast hlen')
    have hnatlt : 2 * k + 1 + copyOverhead < plainNat p.1 + σN k := by omega
    have hlt : plain
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (p.1, p.2)) < ((plainNat p.1 + σN k : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hcomp (by exact_mod_cast hnatlt)
    exact (not_lt_of_ge hno' hlt)

/-- The pair instance of a triple: the transcript and the first output padded by `d` zeros. -/
def pairOfTriple (d : ℕ) (i : Triple) : List Bool × List Bool :=
  (i.1, i.2.1 ++ List.replicate d false)

/-- The encoded length of a pair instance. -/
theorem length_encProd_pairOfTriple (d : ℕ) (i : Triple) :
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
      (pairOfTriple d i)).length = 2 * i.1.length + 1 + i.2.1.length + d := by
  simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encBits_apply,
    pairOfTriple, List.length_append, List.length_replicate]
  omega

/-- The triple verifier of a pair verifier `V`: it runs `V` on the pair instance with the first
`p (3 |π| + 1 + d)` coins. -/
def pairVerifier (V : (List Bool × List Bool) × List Bool → Bool) (p : Polynomial ℕ) (d : ℕ)
    (q : Triple × List Bool) : Bool :=
  V (pairOfTriple d q.1, q.2.take (p.eval (3 * q.1.1.length + 1 + d)))

/-- The triple verifier of a polynomial-time pair verifier is polynomial-time. -/
theorem computableInPolyTime_pairVerifier {V : (List Bool × List Bool) × List Bool → Bool}
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool)
    (p : Polynomial ℕ) (d : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (pairVerifier V p d)
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  have hpre : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Triple × List Bool =>
        (pairOfTriple d q.1,
          q.2.take (p.eval (3 * q.1.1.length + 1 + d))))
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits) := by
    have hπ : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Triple × List Bool => q.1.1)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hz : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Triple × List Bool => q.1.2.1)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hpad : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : Triple × List Bool => List.replicate d false)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hpair : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Triple × List Bool => pairOfTriple d q.1)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
      change Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Triple × List Bool => (q.1.1, q.1.2.1 ++ List.replicate d false))
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      exact hπ.prod (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hz hpad)
    have hcount : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Triple × List Bool => p.eval (3 * q.1.1.length + 1 + d))
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := by fun_prop
    have hcoins : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Triple × List Bool =>
          q.2.take (p.eval (3 * q.1.1.length + 1 + d)))
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput (by fun_prop) hcount
    exact hpair.prod hcoins
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun q : Triple × List Bool =>
      V (pairOfTriple d q.1,
        q.2.take (p.eval (3 * q.1.1.length + 1 + d))))
    (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBool
  exact hV.comp hpre

/-- On `p (5 n + 2)` uniform coins, the triple verifier errs with the same probability as the
pair verifier on `p (3 n + 1 + d)` coins. -/
theorem pairVerifier_err_eq (V : (List Bool × List Bool) × List Bool → Bool)
    (p : Polynomial ℕ) {d n : ℕ} (hd : d ≤ 2) (hn : 1 ≤ n) {i : Triple}
    (hi : i.1.length = n) (b : Bool) :
    (((Cslib.BitString.uniformList (p.eval (5 * n + 2))).map
        fun r => pairVerifier V p d (i, r)) b).toReal =
      ((Finset.univ.filter fun r : Fin (p.eval (3 * n + 1 + d)) → Bool =>
        V (pairOfTriple d i, List.ofFn r) = b).card : ℝ) / 2 ^ (p.eval (3 * n + 1 + d)) := by
  have hidx : 3 * n + 1 + d ≤ 5 * n + 2 := by omega
  have hlen : p.eval (3 * n + 1 + d) ≤ p.eval (5 * n + 2) :=
    p.eval_mono hidx
  let L := p.eval (3 * n + 1 + d)
  let L' := p.eval (5 * n + 2)
  have hLaw :
      (Cslib.BitString.uniformList L').map (fun r => pairVerifier V p d (i, r)) =
        (Cslib.BitString.uniformList L).map (fun u => V (pairOfTriple d i, u)) := by
    have hfun : (fun r => pairVerifier V p d (i, r)) =
        (fun r => V (pairOfTriple d i, r.take L)) := by
      funext r
      simp only [pairVerifier, hi, L]
    rw [hfun]
    calc
      (Cslib.BitString.uniformList L').map (fun r => V (pairOfTriple d i, r.take L)) =
          ((Cslib.BitString.uniformList L').map (List.take L)).map
            (fun u => V (pairOfTriple d i, u)) := by
        rw [PMF.map_comp]
        rfl
      _ = (Cslib.BitString.uniformList L).map (fun u => V (pairOfTriple d i, u)) := by
        rw [Cslib.BitString.uniformList_take hlen]
  change ((((Cslib.BitString.uniformList L').map
      (fun r => pairVerifier V p d (i, r))) b).toReal) = _
  rw [hLaw, Cslib.BitString.uniformList_map_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  rfl

/-- The triple `(π, z, z)` is no harder to describe than its pair instance, up to a constant. -/
theorem exists_plain_encBitsTriple_le_pair (d : ℕ) :
    ∃ c : ℕ, ∀ π z : List Bool,
      plain (Cslib.Crypto.encBitsTriple (π, z, z)) ≤
        plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (pairOfTriple d (π, z, z))) + (c : ℕ∞) := by
  let g (y : List Bool) : List Bool :=
    let x := Cslib.Encoding.dropDelimited y
    Cslib.Crypto.encBitsTriple
      (Cslib.Encoding.undelimit y,
        x.take (x.length - d), x.take (x.length - d))
  have hgPoly : Turing.MultiTapeTM.ComputableInPolyTime g
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [g]
    fun_prop
  have hg : Computable g := hgPoly.isComputable.computable_bits
  have hG : Computable (fun p : List Bool × List Bool => g p.1) :=
    hg.comp Computable.fst
  obtain ⟨c₀, hc₀⟩ :=
    exists_plain_le_plain_add_of_computable
      (G := fun p : List Bool × List Bool => g p.1) hG
  refine ⟨(sdNat 0).length + c₀, ?_⟩
  intro π z
  let y := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
    (pairOfTriple d (π, z, z))
  have heval : g y = Cslib.Crypto.encBitsTriple (π, z, z) := by
    dsimp [g, y, pairOfTriple]
    simp only [Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append]
    have hlen : (z ++ List.replicate d false).length - d = z.length := by
      simp
    rw [hlen]
    rw [List.take_append_of_le_length (by simp)]
    simp
  have h := hc₀ y []
  change plain (g y) ≤
    plain y + (([].length + (sdNat [].length).length + c₀ : ℕ) : ℕ∞) at h
  rw [heval] at h
  simpa [y, Nat.add_assoc] using h

/-- The rescaled shadow-party clock fits the superlinear time bound for a sufficiently large root
exponent. -/
private theorem shadow_clock_le_time_bound
    {D₂ : ℕ} {t : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ (1 + ε) ≤ t k) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d ≤ 2, ∀ᶠ n : ℕ in Filter.atTop,
      n * (rescale m n) ^ D₂ ≤ t (2 * n + d) := by
  let m₀ := max 1 ⌈(D₂ : ℝ) / ε⌉₊
  refine ⟨m₀, ?_⟩
  intro m hm d hd
  have hmPos : 1 ≤ m := (le_max_left 1 _).trans hm
  have hmCeil : ⌈(D₂ : ℝ) / ε⌉₊ ≤ m := (le_max_right 1 _).trans hm
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hExponent : (D₂ : ℝ) / (m : ℝ) ≤ ε := by
    apply (div_le_iff₀ hmReal).2
    have hceil : (D₂ : ℝ) / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmCeil)
    have hmul := mul_le_mul_of_nonneg_right hceil hε.le
    have heq : (D₂ : ℝ) = ((D₂ : ℝ) / ε) * ε := by field_simp
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn2 : n ≤ 2 * n + d := by omega
  have htn := hN (2 * n + d) (by omega)
  have hrescale : (rescale m n) ^ m ≤ n := by
    change (2 ^ (Nat.log 2 n / m)) ^ m ≤ n
    calc
      (2 ^ (Nat.log 2 n / m)) ^ m = 2 ^ (m * (Nat.log 2 n / m)) := by
        rw [← pow_mul]
        exact congrArg (fun k : ℕ => 2 ^ k) (Nat.mul_comm _ _)
      _ ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le (Nat.log 2 n) m)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hrescaleReal : ((rescale m n : ℕ) : ℝ) ^ m ≤ (n : ℝ) := by
    exact_mod_cast hrescale
  have hrescaleRpow : ((rescale m n : ℕ) : ℝ) ^ (m : ℝ) ≤ (n : ℝ) := by
    simpa only [Real.rpow_natCast] using hrescaleReal
  have hκnonneg : (0 : ℝ) ≤ (rescale m n : ℕ) := Nat.cast_nonneg _
  have hκpowEq : ((rescale m n : ℕ) : ℝ) ^ D₂ =
      (((rescale m n : ℕ) : ℝ) ^ (m : ℝ)) ^ ((D₂ : ℝ) / (m : ℝ)) := by
    have hmne : (m : ℝ) ≠ 0 := by positivity
    have hexp : (D₂ : ℝ) / (m : ℝ) * (m : ℝ) = (D₂ : ℝ) := by
      field_simp
    calc
      _ = ((rescale m n : ℕ) : ℝ) ^ (D₂ : ℝ) := by
        rw [Real.rpow_natCast]
      _ = ((rescale m n : ℕ) : ℝ) ^
          ((D₂ : ℝ) / (m : ℝ) * (m : ℝ)) := by rw [hexp]
      _ = (((rescale m n : ℕ) : ℝ) ^ ((D₂ : ℝ) / (m : ℝ))) ^ (m : ℝ) :=
        Real.rpow_mul hκnonneg _ _
      _ = (((rescale m n : ℕ) : ℝ) ^ (m : ℝ)) ^ ((D₂ : ℝ) / (m : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_pow_comm hκnonneg, ← Real.rpow_natCast]
  have hκpow : ((rescale m n : ℕ) : ℝ) ^ D₂ ≤ (n : ℝ) ^ ε := by
    calc
      _ = (((rescale m n : ℕ) : ℝ) ^ (m : ℝ)) ^ ((D₂ : ℝ) / (m : ℝ)) := hκpowEq
      _ ≤ (n : ℝ) ^ ((D₂ : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hrescaleRpow (by positivity)
      _ ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hExponent
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmul : (n : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (1 + ε) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ε := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hnPos]
  have hreal : (n : ℝ) * ((rescale m n : ℕ) : ℝ) ^ D₂ ≤ (n : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hκpow (by positivity)
      _ = (n : ℝ) ^ (1 + ε) := hmul
  have hpowle : (n : ℝ) ^ (1 + ε) ≤ ((2 * n + d : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn2) (by linarith)
  have hcast : ((n * (rescale m n) ^ D₂ : ℕ) : ℝ) ≤ t (2 * n + d) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hreal.trans (hpowle.trans htn)
  exact_mod_cast hcast

-- The logarithmic eventual estimates require more reduction fuel than the default.
set_option maxHeartbeats 1600000 in
-- The logarithmic eventual estimates require more reduction fuel than the default.
/-- The self-delimiting descriptions of the protocol parameters contribute an arbitrarily small
logarithmic rate for a sufficiently large root exponent. -/
private lemma shadow_parameters_log_overhead
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {η : ℝ} (hη : 0 < η) (C_N c_hdr : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d ≤ 2, ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr : ℕ) : ℝ) ≤
        (2 + η) * Real.logb 2 n := by
  obtain ⟨mSeed, hmSeed⟩ := exists_nat_gt (24 * ((D₃ + 1 : ℕ) : ℝ) / η)
  let m₀ := max 1 mSeed
  refine ⟨m₀, ?_⟩
  intro m hm d hd
  have hmPos : 0 < m := by omega
  have hmSeedLe : mSeed ≤ m := le_trans (le_max_right 1 mSeed) hm
  have hmReal : 24 * ((D₃ + 1 : ℕ) : ℝ) / η < (m : ℝ) :=
    lt_of_lt_of_le hmSeed (by exact_mod_cast hmSeedLe)
  have hmRate : 6 * ((D₃ + 1 : ℕ) : ℝ) / (m : ℝ) ≤ η / 4 := by
    apply (div_le_iff₀ (by exact_mod_cast hmPos)).2
    have hmul := (div_lt_iff₀ hη).1 hmReal
    nlinarith
  have hsdnEvent := eventually_length_sdNat_le_logb 1 (by omega)
    (ε := η / 8) (by linarith) 0
  have hqEvent : ∀ᶠ n : ℕ in Filter.atTop, m ≤ Nat.log 2 n :=
    (Nat.tendsto_log_atTop (b := 2) (by decide)).eventually_ge_atTop m
  let K : ℕ := 14 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
    2 * (sdNat 2).length + c_hdr
  have hlogTendsto : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hlargeEvent := hlogTendsto.eventually_ge_atTop ((K : ℝ) / (η / 2))
  filter_upwards [hqEvent, hsdnEvent, hlargeEvent] with n hqEvent hsdn hlarge
  let sp := shadowParams P m C_N n
  have hnPos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    simp at hqEvent
    omega
  have hlogNonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
  have hq : 1 ≤ Nat.log 2 n / m :=
    (Nat.le_div_iff_mul_le hmPos).2 (by simpa using hqEvent)
  have hκ : sp.κ = 2 ^ (Nat.log 2 n / m) := by
    simp [sp, shadowParams, rescale]
  have hκge : 2 ≤ sp.κ := by
    rw [hκ]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Nat.log 2 n / m) := Nat.pow_le_pow_right (by decide) hq
  have hDpow : D₃ ≤ sp.κ ^ D₃ := by
    calc
      D₃ ≤ 2 ^ D₃ := (Nat.lt_two_pow_self).le
      _ ≤ sp.κ ^ D₃ := Nat.pow_le_pow_left hκge D₃
  have hfields := hbnd sp.κ
  have hsA : sp.sA ≤ sp.κ ^ D₃ + D₃ := by
    dsimp [sp, shadowParams] at hfields ⊢
    omega
  have hsB : sp.sB ≤ sp.κ ^ D₃ + D₃ := by
    dsimp [sp, shadowParams] at hfields ⊢
    omega
  have hpowBound : sp.κ ^ D₃ + D₃ ≤ sp.κ ^ (D₃ + 1) := by
    calc
      sp.κ ^ D₃ + D₃ ≤ sp.κ ^ D₃ + sp.κ ^ D₃ := Nat.add_le_add_left hDpow _
      _ = 2 * sp.κ ^ D₃ := by omega
      _ ≤ sp.κ * sp.κ ^ D₃ := Nat.mul_le_mul_right _ hκge
      _ = sp.κ ^ D₃ * sp.κ := by ac_rfl
      _ = sp.κ ^ (D₃ + 1) := by rw [pow_succ]
  have hpowEq : sp.κ ^ (D₃ + 1) =
      2 ^ ((Nat.log 2 n / m) * (D₃ + 1)) := by
    rw [hκ, ← pow_mul]
  have hsizeA : sp.sA.size ≤ (Nat.log 2 n / m) * (D₃ + 1) + 1 := by
    calc
      sp.sA.size ≤ (sp.κ ^ (D₃ + 1)).size := Nat.size_le_size (hsA.trans hpowBound)
      _ = (Nat.log 2 n / m) * (D₃ + 1) + 1 := by rw [hpowEq, Nat.size_pow]
  have hsizeB : sp.sB.size ≤ (Nat.log 2 n / m) * (D₃ + 1) + 1 := by
    calc
      sp.sB.size ≤ (sp.κ ^ (D₃ + 1)).size := Nat.size_le_size (hsB.trans hpowBound)
      _ = (Nat.log 2 n / m) * (D₃ + 1) + 1 := by rw [hpowEq, Nat.size_pow]
  have hlenOfSize (s : ℕ) (hs : s.size ≤ (Nat.log 2 n / m) * (D₃ + 1) + 1) :
      (sdNat s).length ≤ 3 * ((Nat.log 2 n / m) * (D₃ + 1)) + 4 := by
    rw [length_sdNat]
    have hss : s.size.size ≤ s.size := Nat.size_le_self _
    omega
  have hlenA := hlenOfSize sp.sA hsizeA
  have hlenB := hlenOfSize sp.sB hsizeB
  have hparamNat : (sdNat sp.sA).length + (sdNat sp.sB).length ≤
      6 * ((Nat.log 2 n / m) * (D₃ + 1)) + 8 := by
    calc
      _ ≤ (3 * ((Nat.log 2 n / m) * (D₃ + 1)) + 4) +
          (3 * ((Nat.log 2 n / m) * (D₃ + 1)) + 4) := Nat.add_le_add hlenA hlenB
      _ = 6 * ((Nat.log 2 n / m) * (D₃ + 1)) + 8 := by omega
  have hqmul : (Nat.log 2 n / m) * m ≤ Nat.log 2 n := Nat.div_mul_le_self _ _
  have hqmulReal : ((Nat.log 2 n / m : ℕ) : ℝ) * (m : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast hqmul
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
  have hmRealPos : 0 < (m : ℝ) := by exact_mod_cast hmPos
  have hqReal : ((Nat.log 2 n / m : ℕ) : ℝ) ≤ Real.logb 2 n / (m : ℝ) := by
    apply (le_div_iff₀ hmRealPos).2
    exact le_trans hqmulReal hnatlog
  have hparamReal : ((sdNat sp.sA).length + (sdNat sp.sB).length : ℝ) ≤
      η / 4 * Real.logb 2 n + 8 := by
    have hparamCast : ((sdNat sp.sA).length + (sdNat sp.sB).length : ℝ) ≤
        6 * (((Nat.log 2 n / m : ℕ) : ℝ) * ((D₃ + 1 : ℕ) : ℝ)) + 8 := by
      exact_mod_cast hparamNat
    calc
      ((sdNat sp.sA).length + (sdNat sp.sB).length : ℝ) ≤
          6 * (((Nat.log 2 n / m : ℕ) : ℝ) * ((D₃ + 1 : ℕ) : ℝ)) + 8 := hparamCast
      _ ≤ 6 * ((D₃ + 1 : ℕ) : ℝ) *
            (Real.logb 2 n / (m : ℝ)) + 8 := by
        have hqD : ((Nat.log 2 n / m : ℕ) : ℝ) * ((D₃ + 1 : ℕ) : ℝ) ≤
            ((D₃ + 1 : ℕ) : ℝ) * (Real.logb 2 n / (m : ℝ)) := by
          calc
            _ = ((D₃ + 1 : ℕ) : ℝ) * ((Nat.log 2 n / m : ℕ) : ℝ) := by ring
            _ ≤ ((D₃ + 1 : ℕ) : ℝ) * (Real.logb 2 n / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hqReal (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hqD (by norm_num : (0 : ℝ) ≤ 6)
        linarith
      _ ≤ η / 4 * Real.logb 2 n + 8 := by
        have hmul := mul_le_mul_of_nonneg_right hmRate hlogNonneg
        have heq : (6 * ((D₃ + 1 : ℕ) : ℝ) / (m : ℝ)) * Real.logb 2 n =
            6 * ((D₃ + 1 : ℕ) : ℝ) * (Real.logb 2 n / (m : ℝ)) := by
          field_simp
        rw [← heq]
        linarith
  have hsdn : ((sdNat n).length : ℝ) ≤ (1 + η / 8) * Real.logb 2 n := by
    simpa [Nat.one_mul] using hsdn
  have hdlen : (sdNat d).length ≤ (sdNat 2).length := length_sdNat_mono hd
  have hdlenR : ((sdNat d).length : ℝ) ≤ (sdNat 2).length := by exact_mod_cast hdlen
  have hconstant : (K : ℝ) ≤ η / 2 * Real.logb 2 n := by
    have hmul := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ η / 2)
    have heq : η / 2 * ((K : ℝ) / (η / 2)) = K := by field_simp
    rw [heq] at hmul
    exact hmul
  have htotal :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr : ℕ) : ℝ) ≤
        (2 + η / 2) * Real.logb 2 n + K := by
    push_cast [K]
    nlinarith [hsdn, hparamReal, hdlenR]
  calc
    ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
      2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr : ℕ) : ℝ)
        ≤ (2 + η / 2) * Real.logb 2 n + K := htotal
    _ ≤ (2 + η) * Real.logb 2 n := by
      nlinarith [hconstant, hlogNonneg]

/-- The protocol description length, `ShadowGood` plain complexity, and YES threshold bound the
compiled programs by the padded pair's YES budget. -/
private theorem pair_shadow_yes_program_length_le_budget
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {σY : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hY : ∀ᶠ k : ℕ in Filter.atTop, (2 + η) * Real.logb 2 k ≤ σY k)
    (C_N c_hdr : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d ≤ 2, ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ∀ out : ShadowOutcome,
        ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain out.inst.1 →
        out.inst.1.length = n →
        ∀ L : ℕ,
          L ≤ sp.N₀ + 2 * (sdNat n).length + (sdNat sp.sA).length +
            (sdNat sp.sB).length + 2 * (sdNat m).length +
            2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr →
          L ≤ plainNat out.inst.1 + σY (2 * n + d) := by
  obtain ⟨mLen, hOverhead⟩ :=
    shadow_parameters_log_overhead
      hbnd hη C_N c_hdr
  obtain ⟨K, hYat⟩ := Filter.eventually_atTop.1 hY
  refine ⟨mLen, ?_⟩
  intro m hm d hd
  filter_upwards [hOverhead m hm d hd, Filter.eventually_ge_atTop (max 1 K)]
    with n hover hn
  intro sp out hplain houtlen L hL
  have hplainNat : sp.N₀ ≤ plainNat out.inst.1 + 6 := by
    have hplain' : sp.N₀ - 6 ≤ plainNat out.inst.1 := by
      have hplainCast : ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ (plainNat out.inst.1 : ℕ∞) := by
        simpa only [← natCast_plainNat] using hplain
      exact_mod_cast hplainCast
    omega
  have hbudgetReal :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr : ℕ) : ℝ) ≤
        (σY (2 * n + d) : ℝ) := by
    have hnPos : 0 < n := by omega
    have hYpairRaw := hYat (2 * n + d) (by omega)
    have hlogMono : Real.logb 2 (n : ℝ) ≤
        Real.logb 2 ((2 * n + d : ℕ) : ℝ) := by
      apply Real.logb_le_logb_of_le one_lt_two
      · exact_mod_cast hnPos
      · exact_mod_cast (show n ≤ 2 * n + d by omega)
    calc
      _ ≤ (2 + η) * Real.logb 2 n := hover
      _ ≤ (2 + η) * Real.logb 2 ((2 * n + d : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlogMono (by linarith)
      _ ≤ (σY (2 * n + d) : ℝ) := hYpairRaw
  have hbudgetNat :
      6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr ≤
        σY (2 * n + d) := by
    exact_mod_cast hbudgetReal
  have hL' : L ≤ plainNat out.inst.1 +
      (6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr) := by
    omega
  omega

/-- Programs whose run produces the padded pair within its time budget witness the raw YES
inequality. -/
private theorem pair_raw_yes_of_run_and_program_budget
    {t σY : ℕ → ℕ} {π x pA pB : List Bool}
    (hrun : interactiveRunFor pA pB (t (π.length + x.length)) = some (π, x, x))
    (hprog : pA.length + pB.length ≤ plainNat π + σY (π.length + x.length)) :
    (π, x) ∈ ciYesRaw t σY := by
  change interactivePair t π x ≤ plain π + (σY (π.length + x.length) : ℕ∞)
  have hIK := (interactiveAt_le_natCast_iff (t := t (π.length + x.length))
    (π := π) (x := x) (y := x) (k := pA.length + pB.length)).2
      ⟨pA, pB, hrun, le_rfl⟩
  have hprog' : ((pA.length + pB.length : ℕ) : ℕ∞) ≤
      ((plainNat π + σY (π.length + x.length) : ℕ) : ℕ∞) := by
    exact_mod_cast hprog
  have hIK' : interactiveAt (t (π.length + x.length)) π x x ≤
      ((plainNat π + σY (π.length + x.length) : ℕ) : ℕ∞) := hIK.trans hprog'
  simpa only [interactivePair, ← natCast_plainNat, ← Nat.cast_add] using hIK'

/-- On supported good outcomes, the compiled shadow-party run and the logarithmic YES threshold
imply the raw YES inequality for the padded pair instance. -/
private theorem pair_shadow_yes_raw_probability
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {t σY : ℕ → ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ht : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ (1 + ε) ≤ t k)
    (hY : ∀ᶠ k : ℕ in Filter.atTop, (2 + η) * Real.logb 2 k ≤ σY k)
    (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d ≤ 2, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ out : ShadowOutcome,
        out ∈ (shadowRealExperiment P m C_N n).support →
        ShadowGood P m C_N n out →
      pairOfTriple d out.inst ∈ ciYesRaw t σY := by
  obtain ⟨dA, dB, D₂, D₃, c_hdr, hbnd, hrun⟩ :=
    exists_shadowPartyDescs hP hfix D_P C_P hT
  obtain ⟨mTime, htime⟩ := shadow_clock_le_time_bound
    (D₂ := D₂) hε ht
  obtain ⟨mLen, hlenBudget⟩ := pair_shadow_yes_program_length_le_budget
    (P := P) (D₃ := D₃) hbnd hη hY C_N c_hdr
  refine ⟨max (2 * D₃ + 1) (max mTime mLen), ?_⟩
  intro m hm d hd
  have hmD₃ : 2 * D₃ + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmTime : mTime ≤ m := le_trans (le_max_left mTime mLen) (le_trans
    (le_max_right (2 * D₃ + 1) (max mTime mLen)) hm)
  have hmLen : mLen ≤ m := le_trans (le_max_right mTime mLen) (le_trans
    (le_max_right (2 * D₃ + 1) (max mTime mLen)) hm)
  have hparams := shadowParams_length_eq (P := P) (D₃ := D₃) (C₃ := D₃)
    (m := m) (C_N := C_N) hP hmD₃ hbnd
  filter_upwards [hparams, hrun m C_N d hmD₃ hd,
    htime m hmTime d hd, hlenBudget m hmLen d hd] with n hparams hr hclock hbudget
  intro out houtSupport houtGood
  have houtGood' := houtGood
  rcases houtGood with ⟨haccepted, hplain, hwitness⟩
  obtain ⟨hπlen, heqAccepted, hzlen, _⟩ :=
    shadowExperiment_inst_of_accepted hfix true hparams houtSupport haccepted
  rcases hwitness with ⟨π, a', b', α, β, h, g, masksFlat,
    ha, hb, hα, hβ, hh, hg, hmf, hkeys, hinst⟩
  let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
    (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat)
  let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
    (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
  have hcompile := hr ha hb hα hβ hh hg hmf
  have hbudgetClock : n * (shadowParams P m C_N n).κ ^ D₂ ≤ t (2 * n + d) := by
    simpa only [shadowParams] using hclock
  obtain ⟨hRun, hprog, _⟩ := hcompile (t (2 * n + d)) hbudgetClock
  have hprogBudget := hbudget out hplain hπlen (pA.length + pB.length) hprog
  let x := (pairOfTriple d out.inst).2
  have hxlen : x.length = n + d := by
    simp [x, pairOfTriple, hzlen]
  have hsum : out.inst.1.length + x.length = 2 * n + d := by
    rw [hπlen, hxlen]
    omega
  have hrunPair : interactiveRunFor pA pB
      (t (out.inst.1.length + x.length)) = some
        (out.inst.1, x, x) := by
    rw [hsum]
    have htrans : out.inst.1 = buildShadowTranscript (shadowParams P m C_N n)
        h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π := by
      simp only [hinst]
    have hkeyA : (P.outcome (shadowParams P m C_N n).κ (List.ofFn a')
        (List.ofFn b')).2.1 = (P.outcome (shadowParams P m C_N n).κ
        (List.ofFn a') (List.ofFn b')).2.2 := hkeys
    have houtA : out.inst.2.1 =
        Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          List.replicate (n - (shadowParams P m C_N n).ℓ) false := by
      simp only [hinst]
    have houtB : out.inst.2.2 =
        Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          List.replicate (n - (shadowParams P m C_N n).ℓ) false := by
      simp only [hinst]
    have hx : x = Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
        (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          List.replicate (n - (shadowParams P m C_N n).ℓ + d) false := by
      dsimp [x, pairOfTriple]
      rw [houtA]
      rw [List.append_assoc, ← List.replicate_add]
    have hRun' : interactiveRunFor pA pB (t (2 * n + d)) = some
        (out.inst.1, x, x) := by
      calc
        _ = some (buildShadowTranscript (shadowParams P m C_N n) h
            (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
            (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
            Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
              (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
                (shadowParams P m C_N n).keyL masksFlat) ++
              List.replicate (n - (shadowParams P m C_N n).ℓ + d) false,
            Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
              (List.ofFn a') (List.ofFn b')).2.2
              (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
                (shadowParams P m C_N n).keyL masksFlat) ++
              List.replicate (n - (shadowParams P m C_N n).ℓ + d) false) := hRun
        _ = some (out.inst.1, x, x) := by
          simp only [htrans, hx, hkeyA.symm, List.replicate_add]
    exact hRun'
  have hprogBudget' : pA.length + pB.length ≤
      plainNat out.inst.1 + σY (out.inst.1.length + x.length) := by
    simpa only [hsum] using hprogBudget
  have hraw := pair_raw_yes_of_run_and_program_budget
    hrunPair hprogBudget'
  simpa [x, pairOfTriple] using hraw

/-- A good outcome determines the compiled shadow-party run and its description-length bounds. -/
private theorem shadow_run_length_bound
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    (C_N : ℕ) :
    ∃ (D₂ D₃ c_hdr : ℕ),
      (∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) ∧
      ∀ (m d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 → ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ out, ShadowGood P m C_N n out →
          ∃ pA pB : List Bool,
            interactiveRunFor pA pB (n * sp.κ ^ D₂) =
              some (out.inst.1, (pairOfTriple d out.inst).2, (pairOfTriple d out.inst).2) ∧
            pA.length + pB.length ≤
              sp.N₀ + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
                2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr ∧
            pA.length ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
              3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
              (sdNat d).length := by
  obtain ⟨dA, dB, D₂, D₃, c_hdr, hbnd, hrun⟩ :=
    exists_shadowPartyDescs hP hfix D_P C_P hT
  refine ⟨D₂, D₃, c_hdr, hbnd, ?_⟩
  intro m d hm hd
  filter_upwards [hrun m C_N d hm hd] with n hrun
  intro sp out houtGood
  rcases houtGood with
    ⟨_, _, ⟨π, a', b', α, β, h, g, masksFlat, ha, hb, hα, hβ, hh, hg, hmf, hkey, houtInst⟩⟩
  let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
    (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++ masksFlat)
  let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
    (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
  have hbudget : n * (shadowParams P m C_N n).κ ^ D₂ ≤ n * sp.κ ^ D₂ := by rfl
  have hr := hrun ha hb hα hβ hh hg hmf (n * sp.κ ^ D₂) hbudget
  refine ⟨pA, pB, ?_, hr.2.1, hr.2.2⟩
  rw [houtInst]
  have hrRun := hr.1
  rw [List.replicate_add] at hrRun
  have hbits := congrArg (fun k => Cslib.Crypto.glBits k
    (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
      (shadowParams P m C_N n).keyL masksFlat) ++
    (List.replicate (n - (shadowParams P m C_N n).ℓ) false ++ List.replicate d false)) hkey
  calc
    _ = some (buildShadowTranscript (shadowParams P m C_N n) h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
        Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          (List.replicate (n - (shadowParams P m C_N n).ℓ) false ++ List.replicate d false),
        Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.2
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          (List.replicate (n - (shadowParams P m C_N n).ℓ) false ++ List.replicate d false)) := by
      exact hrRun
    _ = some (buildShadowTranscript (shadowParams P m C_N n) h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
        Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          (List.replicate (n - (shadowParams P m C_N n).ℓ) false ++ List.replicate d false),
        Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++
          (List.replicate (n - (shadowParams P m C_N n).ℓ) false ++ List.replicate d false)) := by
      apply congrArg some
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact hbits.symm
    _ = some (buildShadowTranscript (shadowParams P m C_N n) h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
        (pairOfTriple d
          (buildShadowTranscript (shadowParams P m C_N n) h
            (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
            (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
            Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
              (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
                (shadowParams P m C_N n).keyL masksFlat) ++
              List.replicate (n - (shadowParams P m C_N n).ℓ) false,
            Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
              (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
                (shadowParams P m C_N n).keyL masksFlat) ++
              List.replicate (n - (shadowParams P m C_N n).ℓ) false)).2,
        (pairOfTriple d
          (buildShadowTranscript (shadowParams P m C_N n) h
            (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
            (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
            Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
              (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
                (shadowParams P m C_N n).keyL masksFlat) ++
              List.replicate (n - (shadowParams P m C_N n).ℓ) false,
            Cslib.Crypto.glBits (P.outcome (shadowParams P m C_N n).κ
              (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
                (shadowParams P m C_N n).keyL masksFlat) ++
              List.replicate (n - (shadowParams P m C_N n).ℓ) false)).2) := by
      simp only [pairOfTriple, List.append_assoc]

/-- The two shadow coin-length descriptions have vanishing logarithmic rate as the root exponent
grows. -/
private theorem shadow_coin_codes_log_overhead
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ} (C_N : ℕ)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {η : ℝ} (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m →
      ∀ᶠ n : ℕ in Filter.atTop,
        (((sdNat (shadowParams P m C_N n).sA).length +
          (sdNat (shadowParams P m C_N n).sB).length : ℕ) : ℝ) ≤
          η / 6 * Real.logb 2 n := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((72 * (D₃ : ℝ)) / η)
  refine ⟨max (2 * D₃ + 1) M, ?_⟩
  intro m hm hmD₃
  have hmM : M ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 0 < m := by omega
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hcoeff : (6 * (D₃ : ℝ)) / (m : ℝ) ≤ η / 12 := by
    apply (div_le_iff₀ hmreal).2
    have hM' : (72 * (D₃ : ℝ)) / η < (m : ℝ) := by
      exact lt_of_lt_of_le hM (by exact_mod_cast hmM)
    have hmul : 72 * (D₃ : ℝ) < (m : ℝ) * η := (div_lt_iff₀ hη).1 hM'
    nlinarith [hmul]
  have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  let C : ℕ := 6 * D₃ + 6 * D₃.size + 14
  have htail := hlog.eventually_ge_atTop ((C : ℝ) / (η / 12))
  filter_upwards [htail] with n hn
  let sp := shadowParams P m C_N n
  let q := Nat.log 2 n / m
  have hκsize : sp.κ.size = q + 1 := by
    simp [sp, q, shadowParams, rescale, Nat.size_pow]
  have hcoinA : sp.sA ≤ sp.κ ^ D₃ + D₃ := by
    have h := hbnd sp.κ
    dsimp [sp, shadowParams] at h ⊢
    omega
  have hcoinB : sp.sB ≤ sp.κ ^ D₃ + D₃ := by
    have h := hbnd sp.κ
    dsimp [sp, shadowParams] at h ⊢
    omega
  have hpowSize : (sp.κ ^ D₃).size ≤ D₃ * (q + 1) + 1 := by
    have hp := Nat.size_pow_le sp.κ D₃
    rw [hκsize] at hp
    exact hp
  have haddA := Nat.size_add_le_max (sp.κ ^ D₃) D₃
  have hsumSize :
      max (sp.κ ^ D₃).size D₃.size ≤ D₃ * (q + 1) + 1 + D₃.size := by
    apply max_le
    · omega
    · omega
  have hsizeA : sp.sA.size ≤ D₃ * (q + 1) + D₃.size + 2 := by
    calc
      sp.sA.size ≤ (sp.κ ^ D₃ + D₃).size := Nat.size_le_size hcoinA
      _ ≤ max (sp.κ ^ D₃).size D₃.size + 1 := haddA
      _ ≤ D₃ * (q + 1) + D₃.size + 2 := by omega
  have hsizeB : sp.sB.size ≤ D₃ * (q + 1) + D₃.size + 2 := by
    calc
      sp.sB.size ≤ (sp.κ ^ D₃ + D₃).size := Nat.size_le_size hcoinB
      _ ≤ max (sp.κ ^ D₃).size D₃.size + 1 := haddA
      _ ≤ D₃ * (q + 1) + D₃.size + 2 := by omega
  have hlenSd (x : ℕ) : (sdNat x).length ≤ 3 * x.size + 1 := by
    rw [length_sdNat]
    have hs := Nat.size_le_self x.size
    omega
  have hcodeA : (sdNat sp.sA).length ≤ 3 * (D₃ * (q + 1) + D₃.size + 2) + 1 :=
    (hlenSd sp.sA).trans (by omega)
  have hcodeB : (sdNat sp.sB).length ≤ 3 * (D₃ * (q + 1) + D₃.size + 2) + 1 :=
    (hlenSd sp.sB).trans (by omega)
  have hcodeSum : (sdNat sp.sA).length + (sdNat sp.sB).length ≤
      6 * D₃ * q + C := by
    dsimp [C]
    nlinarith [hcodeA, hcodeB]
  have hqmul : q * m ≤ Nat.log 2 n := by
    exact Nat.div_mul_le_self _ _
  have hqlog : (q : ℝ) ≤ Real.logb 2 (n : ℝ) / (m : ℝ) := by
    apply (le_div_iff₀ hmreal).2
    have hqmul' : (q : ℝ) * (m : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      exact_mod_cast hqmul
    have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.natLog_le_logb n 2
    exact le_trans hqmul' hnatlog
  have hlogNonneg : 0 ≤ Real.logb 2 (n : ℝ) := by
    have hη12 : 0 < η / 12 := by positivity
    have hCnonneg : 0 ≤ (C : ℝ) := by positivity
    have hthreshold : 0 ≤ (C : ℝ) / (η / 12) := div_nonneg hCnonneg hη12.le
    linarith
  have hvariable : (6 * (D₃ : ℝ)) * (q : ℝ) ≤ η / 12 * Real.logb 2 (n : ℝ) := by
    calc
      (6 * (D₃ : ℝ)) * (q : ℝ) ≤
          (6 * (D₃ : ℝ)) * (Real.logb 2 (n : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hqlog (by positivity)
      _ = ((6 * (D₃ : ℝ)) / (m : ℝ)) * Real.logb 2 (n : ℝ) := by ring
      _ ≤ η / 12 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hlogNonneg
  have hconstant : (C : ℝ) ≤ η / 12 * Real.logb 2 (n : ℝ) := by
    have hη12 : 0 < η / 12 := by positivity
    calc
      (C : ℝ) = η / 12 * ((C : ℝ) / (η / 12)) := by field_simp [hη12.ne']
      _ ≤ η / 12 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn hη12.le
  have hcodeReal :
      (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
        (6 * (D₃ : ℝ)) * (q : ℝ) + C := by
    exact_mod_cast hcodeSum
  have hfinal :
      (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
        η / 6 * Real.logb 2 (n : ℝ) := by
    calc
      _ ≤ (6 * (D₃ : ℝ)) * (q : ℝ) + C := hcodeReal
      _ ≤ η / 12 * Real.logb 2 (n : ℝ) + η / 12 * Real.logb 2 (n : ℝ) :=
        add_le_add hvariable hconstant
      _ = η / 6 * Real.logb 2 (n : ℝ) := by ring
  simpa [sp] using hfinal

-- The polynomial size estimates need additional reduction fuel for their arithmetic bounds.
set_option maxHeartbeats 1000000 in
-- The polynomial size estimates need additional reduction fuel for their arithmetic bounds.
/-- The Alice-program length bound implies that its self-delimiting length code has vanishing
logarithmic rate. -/
private theorem shadow_alice_code_log_overhead
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ} (C_N c_hdr : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m →
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ pA_len : ℕ,
          pA_len ≤ (C_N + 3) * (n.size + 1) *
              ((shadowParams P m C_N n).κ ^ D₃ + D₃ + 1) ^ 2 +
            3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
            (sdNat 2).length →
          (((sdNat pA_len).length : ℝ)) ≤ η / 6 * Real.logb 2 n := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((36 * (2 * (D₃ : ℝ) + 1)) / η)
  refine ⟨max (2 * D₃ + 1) M, ?_⟩
  intro m hm hmD₃
  have hmM : M ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 0 < m := by omega
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hcoeff : (3 * (2 * (D₃ : ℝ) + 1)) / (m : ℝ) ≤ η / 12 := by
    apply (div_le_iff₀ hmreal).2
    have hM' : (36 * (2 * (D₃ : ℝ) + 1)) / η < (m : ℝ) := by
      exact lt_of_lt_of_le hM (by exact_mod_cast hmM)
    have hmul : 36 * (2 * (D₃ : ℝ) + 1) < (m : ℝ) * η :=
      (div_lt_iff₀ hη).1 hM'
    nlinarith [hmul]
  have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  let A := C_N + 3
  let H := c_hdr + (sdNat m).length + (sdNat C_N).length + (sdNat 2).length
  let R := 9 + 3 + H
  let B := 1 + R
  let K := B.size + A.size + m.size + 2 * D₃ + 2 * D₃.size + 9
  have hη12 : 0 < η / 12 := by positivity
  have htail := hlog.eventually_ge_atTop (max 1 ((3 * K + 1 : ℕ) / (η / 12)))
  filter_upwards [htail] with n hnlog
  let sp := shadowParams P m C_N n
  let q := Nat.log 2 n / m
  let Z := n.size + 1
  let X := sp.κ ^ D₃ + D₃ + 1
  let Y := A * Z * X ^ 2
  intro pA_len hpA
  have hκsize : sp.κ.size = q + 1 := by
    simp [sp, q, shadowParams, rescale, Nat.size_pow]
  have hloglt : Nat.log 2 n < m * (q + 1) := by
    simpa [q, Nat.mul_comm] using
      (Nat.div_lt_iff_lt_mul hmpos).1 (Nat.lt_succ_self q)
  have hlogadd : Nat.log 2 n + 2 ≤ m * (q + 2) := by
    have hstep : m * (q + 1) + 1 ≤ m * (q + 2) := by
      calc
        m * (q + 1) + 1 ≤ m * (q + 1) + m := Nat.add_le_add_left (by omega) _
        _ = m * (q + 2) := by ring
    omega
  have hZbound : n.size + 1 ≤ m * (q + 2) := by
    have hs := Nat.size_le_log_two_add_one n
    omega
  have hZsize : Z.size ≤ m.size + q + 2 := by
    calc
      Z.size ≤ (m * (q + 2)).size := Nat.size_le_size hZbound
      _ ≤ m.size + (q + 2).size := Nat.size_mul_le _ _
      _ ≤ m.size + q + 2 := by
        have hqsize := Nat.size_le_self (q + 2)
        omega
  have hpowSize : (sp.κ ^ D₃).size ≤ D₃ * (q + 1) + 1 := by
    have hp := Nat.size_pow_le sp.κ D₃
    rw [hκsize] at hp
    exact hp
  have hpowPlus : (sp.κ ^ D₃ + D₃).size ≤ D₃ * (q + 1) + D₃.size + 2 := by
    calc
      (sp.κ ^ D₃ + D₃).size ≤ max (sp.κ ^ D₃).size D₃.size + 1 :=
        Nat.size_add_le_max _ _
      _ ≤ D₃ * (q + 1) + D₃.size + 2 := by
        have hmax : max (sp.κ ^ D₃).size D₃.size ≤
            D₃ * (q + 1) + 1 + D₃.size := by
          apply max_le
          · omega
          · omega
        omega
  have hXsize : X.size ≤ D₃ * (q + 1) + D₃.size + 3 := by
    dsimp [X]
    calc
      (sp.κ ^ D₃ + D₃ + 1).size ≤ max (sp.κ ^ D₃ + D₃).size 1 + 1 :=
        Nat.size_add_le_max _ _
      _ ≤ D₃ * (q + 1) + D₃.size + 3 := by
        have hmax : max (sp.κ ^ D₃ + D₃).size 1 ≤
            D₃ * (q + 1) + D₃.size + 2 := by
          apply max_le
          · exact hpowPlus
          · omega
        omega
  have hZleY : Z ≤ Y := by
    have hA : 1 ≤ A := by dsimp [A]; omega
    have hX : 1 ≤ X := by dsimp [X]; omega
    have hXsq : 1 ≤ X ^ 2 := by
      have h := Nat.mul_le_mul hX hX
      simpa [pow_two] using h
    have hAX : 1 ≤ A * X ^ 2 := by
      have h := Nat.mul_le_mul_left A hXsq
      calc
        1 ≤ A := hA
        _ ≤ A * X ^ 2 := by simpa using h
    calc
      Z = Z * 1 := by simp
      _ ≤ Z * (A * X ^ 2) := Nat.mul_le_mul_left Z hAX
      _ = Y := by dsimp [Y]; ring
  have hZ : 1 ≤ Z := by dsimp [Z]; omega
  have hYone : 1 ≤ Y := hZ.trans hZleY
  have hZleY' : n.size ≤ Y := by
    have hz : n.size ≤ Z := by dsimp [Z]; omega
    exact hz.trans hZleY
  have hrest : 9 * n.size + 3 + H ≤ R * Y := by
    have h9 := Nat.mul_le_mul_left 9 hZleY'
    have hfix : 3 + H ≤ (3 + H) * Y := by
      have h := Nat.mul_le_mul_left (3 + H) hYone
      simpa using h
    calc
      9 * n.size + 3 + H = 9 * n.size + (3 + H) := by omega
      _ ≤ 9 * Y + (3 + H) * Y := Nat.add_le_add h9 hfix
      _ = R * Y := by dsimp [R]; ring
  have hlenSd (x : ℕ) : (sdNat x).length ≤ 3 * x.size + 1 := by
    rw [length_sdNat]
    have hs := Nat.size_le_self x.size
    omega
  have hsdN : (sdNat n).length ≤ 3 * n.size + 1 := hlenSd n
  have hpA_sp : pA_len ≤
      (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
        3 * (sdNat n).length + c_hdr + (sdNat m).length +
        (sdNat C_N).length + (sdNat 2).length := by
    simpa only [sp] using hpA
  have hpA' : pA_len ≤ Y + (9 * n.size + 3 + H) := by
    dsimp [Y, A, Z, X, H] at hpA_sp ⊢
    omega
  have hprog : pA_len ≤ B * Y := by
    calc
      pA_len ≤ Y + (9 * n.size + 3 + H) := hpA'
      _ ≤ Y + R * Y := Nat.add_le_add_left hrest Y
      _ = B * Y := by dsimp [B]; ring
  have hsizeY : Y.size ≤ A.size + Z.size + (X ^ 2).size := by
    dsimp [Y]
    calc
      (A * Z * X ^ 2).size ≤ (A * Z).size + (X ^ 2).size := Nat.size_mul_le _ _
      _ ≤ A.size + Z.size + (X ^ 2).size := by
        exact Nat.add_le_add_right (Nat.size_mul_le A Z) _
  have hsizeProg : pA_len.size ≤ B.size + A.size + Z.size + 2 * X.size + 1 := by
    calc
      pA_len.size ≤ (B * Y).size := Nat.size_le_size hprog
      _ ≤ B.size + Y.size := Nat.size_mul_le _ _
      _ ≤ B.size + A.size + Z.size + (X ^ 2).size := by omega
      _ ≤ B.size + A.size + Z.size + 2 * X.size + 1 := by
        have h := Nat.size_pow_le X 2
        omega
  have hsizeProg' : pA_len.size ≤ (2 * D₃ + 1) * q + K := by
    dsimp [K]
    nlinarith [hsizeProg, hZsize, hXsize]
  have hcodeNat : (sdNat pA_len).length ≤ 3 * (2 * D₃ + 1) * q + (3 * K + 1) := by
    have h := hlenSd pA_len
    dsimp [K] at hsizeProg' ⊢
    nlinarith [h, hsizeProg']
  have hqmul : q * m ≤ Nat.log 2 n := Nat.div_mul_le_self _ _
  have hqlog : (q : ℝ) ≤ Real.logb 2 (n : ℝ) / (m : ℝ) := by
    apply (le_div_iff₀ hmreal).2
    have hqmul' : (q : ℝ) * (m : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      exact_mod_cast hqmul
    exact hqmul'.trans (Real.natLog_le_logb n 2)
  have hvariable :
      (3 * (2 * (D₃ : ℝ) + 1)) * (q : ℝ) ≤ η / 12 * Real.logb 2 (n : ℝ) := by
    have hlogNonneg : 0 ≤ Real.logb 2 (n : ℝ) := by
      have h := le_trans (le_max_left 1 ((3 * K + 1 : ℕ) / (η / 12))) hnlog
      linarith
    calc
      (3 * (2 * (D₃ : ℝ) + 1)) * (q : ℝ) ≤
          (3 * (2 * (D₃ : ℝ) + 1)) * (Real.logb 2 (n : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hqlog (by positivity)
      _ = ((3 * (2 * (D₃ : ℝ) + 1)) / (m : ℝ)) * Real.logb 2 (n : ℝ) := by ring
      _ ≤ η / 12 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hlogNonneg
  have hcodeReal : ((sdNat pA_len).length : ℝ) ≤
      (3 * (2 * (D₃ : ℝ) + 1)) * (q : ℝ) + (3 * K + 1 : ℕ) := by
    exact_mod_cast hcodeNat
  have hconst : (3 * K + 1 : ℕ) ≤ η / 12 * Real.logb 2 (n : ℝ) := by
    have hthreshold : ((3 * K + 1 : ℕ) : ℝ) / (η / 12) ≤ Real.logb 2 (n : ℝ) :=
      le_trans (le_max_right 1 ((3 * K + 1 : ℕ) / (η / 12))) hnlog
    calc
      ((3 * K + 1 : ℕ) : ℝ) = η / 12 * (((3 * K + 1 : ℕ) : ℝ) / (η / 12)) :=
        by field_simp [hη12.ne']
      _ ≤ η / 12 * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hthreshold hη12.le
  have hfinal : ((sdNat pA_len).length : ℝ) ≤ η / 6 * Real.logb 2 (n : ℝ) := by
    calc
      _ ≤ (3 * (2 * (D₃ : ℝ) + 1)) * (q : ℝ) + (3 * K + 1 : ℕ) := hcodeReal
      _ ≤ η / 12 * Real.logb 2 (n : ℝ) + η / 12 * Real.logb 2 (n : ℝ) :=
        add_le_add hvariable hconst
      _ = η / 6 * Real.logb 2 (n : ℝ) := by ring
  simpa [sp] using hfinal

/-- Fixed header fields have negligible description length compared with the logarithm of the
input length. -/
private theorem shadow_header_codes_log_overhead
    (C_N c_hdr c_enc : ℕ) {η : ℝ} (hη : 0 < η) (m d : ℕ) (_hd : d ≤ 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (((6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
        2 * (sdNat d).length + c_hdr + c_enc : ℕ) : ℝ)) ≤ η / 6 * Real.logb 2 n := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hconst :
      ∀ᶠ n : ℕ in Filter.atTop,
        ((6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
          2 * (sdNat d).length + c_hdr + c_enc : ℕ) : ℝ) / (η / 6) ≤
            Real.logb 2 (n : ℝ) :=
    hlog.eventually_ge_atTop _
  filter_upwards [hconst] with n hn
  have hη6 : 0 < η / 6 := by positivity
  have h := mul_le_mul_of_nonneg_left hn hη6.le
  calc
    ((6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
      2 * (sdNat d).length + c_hdr + c_enc : ℕ) : ℝ) =
        η / 6 * (((6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
          2 * (sdNat d).length + c_hdr + c_enc : ℕ) : ℝ) / (η / 6)) := by
            field_simp [hη6.ne']
    _ ≤ η / 6 * Real.logb 2 (n : ℝ) := h

/-- The non-input parts of the self-delimiting descriptions have arbitrarily small logarithmic
rate for a sufficiently large root exponent. -/
private theorem shadow_programs_log_overhead
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ} (C_N c_hdr c_enc : ℕ)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {η : ℝ} (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m → ∀ d, d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ pA_len : ℕ,
          pA_len ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
            3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
            (sdNat d).length →
          (((6 + (sdNat sp.sA).length + (sdNat sp.sB).length +
            2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length +
            c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ)) ≤
            η / 2 * Real.logb 2 n := by
  obtain ⟨mCoin, hCoin⟩ :=
    shadow_coin_codes_log_overhead
      (P := P) (D₃ := D₃) C_N hbnd hη
  obtain ⟨mAlice, hAlice⟩ :=
    shadow_alice_code_log_overhead
      (P := P) (D₃ := D₃) C_N c_hdr hη
  refine ⟨max mCoin mAlice, ?_⟩
  intro m hm hmD₃ d hd
  have hmCoin : mCoin ≤ m := le_trans (le_max_left _ _) hm
  have hmAlice : mAlice ≤ m := le_trans (le_max_right _ _) hm
  filter_upwards [hCoin m hmCoin hmD₃, hAlice m hmAlice hmD₃,
    shadow_header_codes_log_overhead
      C_N c_hdr c_enc hη m d hd] with n hcoin halice hfixed
  intro sp pA_len hpA
  have hdcode : (sdNat d).length ≤ (sdNat 2).length := by
    rw [length_sdNat, length_sdNat]
    have hsize : d.size ≤ (2 : ℕ).size := Nat.size_le_size (by omega)
    have hsizeSize : d.size.size ≤ ((2 : ℕ).size).size := Nat.size_le_size hsize
    omega
  have hpA' : pA_len ≤
      (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
        3 * (sdNat n).length + c_hdr + (sdNat m).length +
        (sdNat C_N).length + (sdNat 2).length := by omega
  have halice' := halice pA_len (by simpa [sp] using hpA')
  have hcoin' :
      (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
        η / 6 * Real.logb 2 n := by simpa [sp] using hcoin
  have hfixed' :
      ((6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
        2 * (sdNat d).length + c_hdr + c_enc : ℕ) : ℝ) ≤
        η / 6 * Real.logb 2 n := by simpa using hfixed
  calc
    ((6 + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length +
        c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ) =
      (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) +
        ((sdNat pA_len).length : ℝ) +
        ((6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
          2 * (sdNat d).length + c_hdr + c_enc : ℕ) : ℝ) := by
            push_cast
            ring
    _ ≤ η / 6 * Real.logb 2 n + η / 6 * Real.logb 2 n +
        η / 6 * Real.logb 2 n := add_le_add (add_le_add hcoin' halice') hfixed'
    _ = η / 2 * Real.logb 2 n := by ring

/-- The description overhead estimate and eventual lower bound on the raw NO threshold imply the
stated transcript length bound. -/
private theorem shadow_transcript_log_budget
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ} (C_N c_hdr c_enc : ℕ)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {σN : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hN : ∀ᶠ k : ℕ in Filter.atTop, (2 + η) * Real.logb 2 k ≤ σN k) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m → ∀ d, d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ pA_len : ℕ,
          pA_len ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
            3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
            (sdNat d).length →
          6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
              2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length +
              c_hdr + (sdNat pA_len).length + c_enc < σN (2 * n + d) := by
  obtain ⟨mOver, hOver⟩ :=
    shadow_programs_log_overhead
      (P := P) (D₃ := D₃) C_N c_hdr c_enc hbnd hη
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hN
  refine ⟨max mOver (2 * D₃ + 1), ?_⟩
  intro m hm hmD₃ d hd
  have hmOver : mOver ≤ m := le_trans (le_max_left _ _) hm
  filter_upwards [hOver m hmOver hmD₃ d hd,
    eventually_length_sdNat_le_logb 1 (by omega) (ε := η / 4) (by linarith) 0,
    Filter.eventually_ge_atTop (max 1 K)] with n hover hsdn hn
  intro sp pA_len hpA
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hKpair : K ≤ 2 * n + d := by omega
  have hNpair := hK (2 * n + d) hKpair
  have hNpair' : (2 + η) * Real.logb 2 (2 * n + d) ≤ (σN (2 * n + d) : ℝ) := by
    norm_num at hNpair
    exact hNpair
  have hsdn' : ((sdNat n).length : ℝ) ≤
      (1 + η / 4) * Real.logb 2 n := by
    simpa only [one_mul, Nat.add_zero] using hsdn
  have hlogNonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hn1)
  have htotal :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length +
        c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ) ≤
        (2 + η) * Real.logb 2 n := by
    have hover' := hover pA_len hpA
    push_cast at hover' hsdn'
    push_cast
    nlinarith [hlogNonneg]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpairPos : (0 : ℝ) < 2 * n + d := by positivity
  have hpairGreater : (n : ℝ) < 2 * n + d := by exact_mod_cast (by omega : n < 2 * n + d)
  have hlogStrict : Real.logb 2 n < Real.logb 2 (2 * n + d) :=
    Real.logb_lt_logb one_lt_two hnpos hpairGreater
  have hcoeff : 0 < 2 + η := by linarith
  have htotalLt :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length +
        c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ) < (σN (2 * n + d) : ℝ) := by
    calc
      _ ≤ (2 + η) * Real.logb 2 n := htotal
      _ < (2 + η) * Real.logb 2 (2 * n + d) := mul_lt_mul_of_pos_left hlogStrict hcoeff
      _ ≤ (σN (2 * n + d) : ℝ) := hNpair'
  exact_mod_cast htotalLt

/-- The description bound for the shadow-party run makes the padded pair fail the raw NO
inequality on supported good outcomes. -/
private theorem pair_shadow_no_probability
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {t σN : ℕ → ℕ} {ε η : ℝ} (_hε : 0 < ε) (hη : 0 < η)
    (_ht : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ (1 + ε) ≤ t k)
    (hN : ∀ᶠ k : ℕ in Filter.atTop, (2 + η) * Real.logb 2 k ≤ σN k)
    (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d ≤ 2, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ out : ShadowOutcome,
        out ∈ (shadowRealExperiment P m C_N n).support →
        ShadowGood P m C_N n out →
        pairOfTriple d out.inst ∉ ciNoRaw σN := by
  obtain ⟨D₂, D₃, c_hdr, hbnd, hrun⟩ :=
    shadow_run_length_bound hP hfix hT C_N
  obtain ⟨c_enc, hcompress⟩ := exists_plain_encProd_interactive_le
  obtain ⟨mBudget, hbudget⟩ :=
    shadow_transcript_log_budget
      (P := P) (D₃ := D₃) C_N c_hdr c_enc hbnd hη hN
  refine ⟨max (2 * D₃ + 1) mBudget, ?_⟩
  intro m hm d hd
  have hmD₃ : 2 * D₃ + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmBudget : mBudget ≤ m := le_trans (le_max_right _ _) hm
  filter_upwards [hrun m d hmD₃ hd,
    hbudget m hmBudget hmD₃ d hd,
    shadowParams_length_eq (P := P) (D₃ := D₃) (C₃ := D₃)
      (m := m) (C_N := C_N) hP hmD₃ hbnd] with n hrun hbudget hparams
  intro out houtSupport houtGood
  have houtGood' := houtGood
  rcases houtGood with ⟨haccepted, hplain, _⟩
  obtain ⟨pA, pB, hrunOut, hproglen, hpA⟩ := hrun out houtGood'
  obtain ⟨hπlen, _, hzlen, _⟩ :=
    shadowExperiment_inst_of_accepted hfix true hparams houtSupport haccepted
  let pair := pairOfTriple d out.inst
  have hpairlen : pair.1.length + pair.2.length = 2 * n + d := by
    simp only [pair, pairOfTriple, List.length_append, List.length_replicate]
    rw [hπlen, hzlen]
    omega
  have hplainNat : (shadowParams P m C_N n).N₀ ≤ plainNat out.inst.1 + 6 := by
    have hplain' : (shadowParams P m C_N n).N₀ - 6 ≤ plainNat out.inst.1 := by
      have hplainCast :
          (((shadowParams P m C_N n).N₀ - 6 : ℕ) : ℕ∞) ≤
            (plainNat out.inst.1 : ℕ∞) := by
        simpa only [← natCast_plainNat] using hplain
      exact_mod_cast hplainCast
    omega
  have hcomp := hcompress (n * (shadowParams P m C_N n).κ ^ D₂) pA pB
    (out.inst.1, pair.2, pair.2) hrunOut
  have hbudget' := hbudget pA.length hpA
  have hcost : pA.length + pB.length + (sdNat pA.length).length + c_enc <
      plainNat out.inst.1 + σN (2 * n + d) := by
    omega
  have hcostCast :
      ((pA.length + pB.length + (sdNat pA.length).length + c_enc : ℕ) : ℕ∞) <
        ((plainNat out.inst.1 + σN (2 * n + d) : ℕ) : ℕ∞) := by
    exact_mod_cast hcost
  have hstrict : plain
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits pair) <
        plain out.inst.1 + (σN (2 * n + d) : ℕ∞) := by
    calc
      _ ≤ ((pA.length + pB.length + (sdNat pA.length).length + c_enc : ℕ) : ℕ∞) := by
        simpa [pair, pairOfTriple] using hcomp
      _ < ((plainNat out.inst.1 + σN (2 * n + d) : ℕ) : ℕ∞) := hcostCast
      _ = plain out.inst.1 + (σN (2 * n + d) : ℕ∞) := by
        simp only [Nat.cast_add, natCast_plainNat]
  intro hno
  change plain (pairOfTriple d out.inst).1 +
      (σN ((pairOfTriple d out.inst).1.length + (pairOfTriple d out.inst).2.length) : ℕ∞) ≤
      plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits (pairOfTriple d out.inst)) at hno
  have hno' : plain pair.1 + (σN (2 * n + d) : ℕ∞) ≤
      plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits pair) := by
    simpa [pair, hpairlen] using hno
  have hplainPair : plain pair.1 = plain out.inst.1 := by rfl
  rw [hplainPair] at hno'
  exact (not_le_of_gt hstrict) hno'

/-- Real YES bound for `CIPair`: for every large enough root exponent `m` and pad `d ≤ 2`,
eventually the real experiment puts mass at least `1 / (8 RA RB)` on accepted instances of
lengths `n` whose pair instance is a yes-instance of `CIPair`. -/
theorem pairShadow_yes_prob_ge {P : Cslib.Crypto.MachineProtocol}
    (hP : P.IsPoly) (hfix : P.FixedLength)
    (hdis : ∀ᶠ κ : ℕ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 80)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {t σY σN : ℕ → ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ht : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ (1 + ε) ≤ t k)
    (hY : ∀ᶠ k : ℕ in Filter.atTop, (2 + η) * Real.logb 2 k ≤ σY k)
    (hN : ∀ᶠ k : ℕ in Filter.atTop, (2 + η) * Real.logb 2 k ≤ σN k)
    (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ d ≤ 2, ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m C_N n).toOuterMeasure
          {out | out.accepted ∧ out.inst.1.length = n ∧ out.inst.2.1.length = n ∧
            out.inst.2.2 = out.inst.2.1 ∧
            pairOfTriple d out.inst ∈ (CIPair t σY σN).yes}).toReal := by
  obtain ⟨mY, hYpair⟩ :=
    pair_shadow_yes_raw_probability hP hfix hT hε hη ht hY C_N
  obtain ⟨mN, hNpair⟩ :=
    pair_shadow_no_probability hP hfix hT hε hη ht hN C_N
  obtain ⟨D₃, hbnd⟩ := exists_shadowPartyDescs_protocolLengthBound hP
  refine ⟨max (2 * D₃ + 1) (max mY mN), ?_⟩
  intro m hm d hd
  have hmD₃ : 2 * D₃ + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmInner : max mY mN ≤ m := le_trans (le_max_right _ _) hm
  have hmY : mY ≤ m := le_trans (le_max_left _ _) hmInner
  have hmN : mN ≤ m := le_trans (le_max_right _ _) hmInner
  have hlen := shadowParams_length_eq (P := P) (D₃ := D₃) (C₃ := D₃)
    (m := m) (C_N := C_N) hP hmD₃ hbnd
  have hmpos : 1 ≤ m := by omega
  have hprob := shadowReal_good_prob_ge (P := P) (m := m) hdis hT hmpos C_N
  filter_upwards [hYpair m hmY d hd, hNpair m hmN d hd, hlen, hprob] with n hy hn hparams hgood
  let μ := shadowRealExperiment P m C_N n
  let G : Set ShadowOutcome := {out | ShadowGood P m C_N n out}
  let S : Set ShadowOutcome := {out | out.accepted ∧ out.inst.1.length = n ∧
    out.inst.2.1.length = n ∧ out.inst.2.2 = out.inst.2.1 ∧
    pairOfTriple d out.inst ∈ (CIPair t σY σN).yes}
  change 1 / (8 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) ≤
    (μ.toOuterMeasure G).toReal at hgood
  have hsubset : G ∩ μ.support ⊆ S := by
    rintro out ⟨houtGood, houtSupport⟩
    have houtGood' := houtGood
    rcases houtGood with ⟨haccepted, _, _⟩
    obtain ⟨hπ, heq, hz, _⟩ :=
      shadowExperiment_inst_of_accepted hfix true hparams houtSupport haccepted
    have hrawY := hy out houtSupport houtGood'
    have hrawN := hn out houtSupport houtGood'
    refine ⟨haccepted, hπ, hz, heq.symm, ?_⟩
    change pairOfTriple d out.inst ∈ ciYesRaw t σY \ ciNoRaw σN
    exact ⟨hrawY, hrawN⟩
  have hmeasure : μ.toOuterMeasure G ≤ μ.toOuterMeasure S :=
    PMF.toOuterMeasure_mono μ hsubset
  have hfinite : μ.toOuterMeasure S ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure.mono (Set.subset_univ S)).trans
        ((PMF.toOuterMeasure_apply_eq_one_iff μ Set.univ).2
          (Set.subset_univ μ.support)).le)
  exact le_trans hgood (ENNReal.toReal_mono hfinite hmeasure)

/-- The pair threshold at length `2 * n + d` and fixed description overhead fit within one extra
coefficient of `Nat.log 2 n`. -/
private theorem pair_shadow_threshold_log_bound
    {C_N d c : ℕ} {σN : ℕ → ℕ} (hd : d ≤ 2)
    (hNup : ∀ᶠ k : ℕ in Filter.atTop, σN k ≤ C_N * Nat.log 2 k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      σN (2 * n + d) + c ≤ (C_N + 1) * Nat.log 2 n := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hNup
  filter_upwards [Filter.eventually_ge_atTop (max 1 (max K (2 ^ (2 * C_N + c))))]
    with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hKn : K ≤ 2 * n + d := by omega
  have hNpair := hK (2 * n + d) hKn
  have hpow : 2 ^ (2 * C_N + c) ≤ n :=
    (le_max_right K _).trans ((le_max_right 1 _).trans hn)
  have hlogn : 2 * C_N + c ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hpow
  have hnPow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hargle : 2 * n + d ≤ 4 * n := by omega
  have hargPow : 2 * n + d < 2 ^ (Nat.log 2 n + 3) := by
    calc
      2 * n + d ≤ 4 * n := hargle
      _ < 4 * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul_of_pos_left hnPow (by omega)
      _ = 2 ^ (Nat.log 2 n + 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
  have hlogpair : Nat.log 2 (2 * n + d) ≤ Nat.log 2 n + 2 := by
    apply Nat.le_of_lt_succ
    exact Nat.log_lt_of_lt_pow (by omega) hargPow
  have hNpair' : σN (2 * n + d) ≤ C_N * (Nat.log 2 n + 2) :=
    hNpair.trans (Nat.mul_le_mul_left C_N hlogpair)
  calc
    σN (2 * n + d) + c ≤ C_N * (Nat.log 2 n + 2) + c := Nat.add_le_add_right hNpair' _
    _ = C_N * Nat.log 2 n + (2 * C_N + c) := by rw [Nat.mul_add]; omega
    _ ≤ C_N * Nat.log 2 n + Nat.log 2 n := Nat.add_le_add_left hlogn _
    _ = (C_N + 1) * Nat.log 2 n := by rw [Nat.add_mul]; simp

/-- On the ideal experiment's support, acceptance gives a length-`n` triple `(π, z, z)`. If its
padded pair is outside the pair NO set, compression transfers the complexity bound to the
corresponding restricted `RIKtP` NO set. -/
private theorem pair_shadow_no_implies_restricted_riktp_no
    {P : Cslib.Crypto.MachineProtocol} (hfix : P.FixedLength)
    {m C_N n d c : ℕ} {t σY σN : ℕ → ℕ}
    (hc : ∀ π z : List Bool,
      plain (Cslib.Crypto.encBitsTriple (π, z, z)) ≤
        plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (pairOfTriple d (π, z, z))) + (c : ℕ∞))
    (hlen : 2 * (shadowParams P m (C_N + 1) n).M +
        2 * (shadowParams P m (C_N + 1) n).padPairs +
        (shadowParams P m (C_N + 1) n).msgL +
        (shadowParams P m (C_N + 1) n).padBit = n ∧
      (shadowParams P m (C_N + 1) n).ℓ ≤ n)
    {out : ShadowOutcome}
    (hsupp : out ∈ (shadowIdealExperiment P m (C_N + 1) n).support)
    (hacc : out.accepted = true)
    (hnot : pairOfTriple d out.inst ∉ (CIPair t σY σN).no) :
    out.inst ∉ ((RIKtP t σY (fun k => σN (2 * k + d) + c)).restrict
      (QDelta t (fun _ => 0))).no := by
  obtain ⟨hπlen, hxy, hzlen, _⟩ :=
    shadowExperiment_inst_of_accepted (P := P) hfix false hlen
      (by simpa [shadowIdealExperiment] using hsupp) hacc
  let π := out.inst.1
  let z := out.inst.2.1
  have hπlen' : π.length = n := hπlen
  have hzlen' : z.length = n := hzlen
  have hinst : out.inst = (π, z, z) := by
    change out.inst = (out.inst.1, out.inst.2.1, out.inst.2.1)
    exact Prod.ext rfl (Prod.ext rfl hxy.symm)
  have hidx : (pairOfTriple d out.inst).1.length +
      (pairOfTriple d out.inst).2.length = 2 * n + d := by
    rw [hinst]
    simp only [pairOfTriple, List.length_append, List.length_replicate]
    rw [hπlen', hzlen']
    omega
  change pairOfTriple d out.inst ∉ ciNoRaw σN at hnot
  change ¬ (plain (pairOfTriple d out.inst).1 +
    (σN ((pairOfTriple d out.inst).1.length + (pairOfTriple d out.inst).2.length) : ℕ∞) ≤
      plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (pairOfTriple d out.inst))) at hnot
  have hpairlt0 := lt_of_not_ge hnot
  rw [hidx] at hpairlt0
  have hpairlt :
      plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (pairOfTriple d out.inst)) < plain π + (σN (2 * n + d) : ℕ∞) := by
    simpa [hinst, pairOfTriple] using hpairlt0
  have hcomp : plain (Cslib.Crypto.encBitsTriple out.inst) ≤
      plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (pairOfTriple d out.inst)) + (c : ℕ∞) := by
    simpa [hinst] using hc π z
  have htriplelt : plain (Cslib.Crypto.encBitsTriple out.inst) <
      plain π + ((σN (2 * n + d) + c : ℕ) : ℕ∞) := by
    calc
      plain (Cslib.Crypto.encBitsTriple out.inst) ≤
          plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (pairOfTriple d out.inst)) + (c : ℕ∞) := hcomp
      _ < (plain π + (σN (2 * n + d) : ℕ∞)) + (c : ℕ∞) :=
        (ENat.add_lt_add_iff_right (by simp)).2 hpairlt
      _ = plain π + ((σN (2 * n + d) + c : ℕ) : ℕ∞) := by
        simp only [Nat.cast_add]
        exact add_assoc _ _ _
  have hnotRaw : out.inst ∉ rikNoRaw (fun k => σN (2 * k + d) + c) := by
    intro hraw
    change out.inst.1.length = out.inst.2.1.length ∧
      out.inst.2.1.length = out.inst.2.2.length ∧
      plain out.inst.1 +
        ((fun k => σN (2 * k + d) + c) out.inst.1.length : ℕ∞) ≤
          plain (Cslib.Crypto.encBitsTriple out.inst) at hraw
    have hcomplex := hraw.2.2
    have hcomplex' : plain π + ((σN (2 * n + d) + c : ℕ) : ℕ∞) ≤
        plain (Cslib.Crypto.encBitsTriple out.inst) := by
      simpa [π, hπlen] using hcomplex
    exact (not_lt_of_ge hcomplex') htriplelt
  change out.inst ∉ (rikNoRaw (fun k => σN (2 * k + d) + c) ∩
    QDelta t (fun _ => 0))
  intro hmem
  exact hnotRaw hmem.1

/-- Ideal NO bound for `CIPair`: with Goldreich–Levin length computed from `C_N + 1`, eventually
the ideal experiment puts mass at most `1 / (128 RA RB)` on accepted instances whose pair
instance is not a no-instance of `CIPair`. -/
theorem pairShadow_not_no_prob_le {P : Cslib.Crypto.MachineProtocol}
    (hP : P.IsPoly) (hfix : P.FixedLength) {D_P C_P D₃ m C_N : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 2 ≤ m) {t σY σN : ℕ → ℕ}
    (hNup : ∀ᶠ k : ℕ in Filter.atTop, σN k ≤ C_N * Nat.log 2 k) {d : ℕ} (hd : d ≤ 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m (C_N + 1) n
      ((shadowIdealExperiment P m (C_N + 1) n).toOuterMeasure
        {out | out.accepted ∧ pairOfTriple d out.inst ∉ (CIPair t σY σN).no}).toReal ≤
        1 / (128 * (sp.RA : ℝ) * sp.RB) := by
  obtain ⟨c, hc⟩ := exists_plain_encBitsTriple_le_pair d
  let σN' : ℕ → ℕ := fun k => σN (2 * k + d) + c
  have hNup' : ∀ᶠ n : ℕ in Filter.atTop,
      σN' n ≤ (C_N + 1) * Nat.log 2 n := by
    simpa [σN'] using
      (pair_shadow_threshold_log_bound (C_N := C_N) (d := d) (c := c) hd hNup)
  have hideal := shadowIdeal_not_no_prob_le (P := P) hP hfix hT hbnd hm
    (C_N := C_N + 1) (t := t) (σY := σY) (σN := σN') (Δ := fun _ => 0) hNup'
  have hm' : 2 * D₃ + 1 ≤ m := by omega
  have hlen := shadowParams_length_eq (P := P) (C_N := C_N + 1) hP hm' hbnd
  filter_upwards [hNup', hideal, hlen] with n hNup_n hideal_n hlen_n
  let μ := shadowIdealExperiment P m (C_N + 1) n
  let pairEvent : Set ShadowOutcome :=
    {out | out.accepted ∧ pairOfTriple d out.inst ∉ (CIPair t σY σN).no}
  let rikEvent : Set ShadowOutcome :=
    {out | out.accepted ∧ out.inst ∉
      ((RIKtP t σY σN').restrict (QDelta t (fun _ => 0))).no}
  have hsubset : pairEvent ∩ μ.support ⊆ rikEvent := by
    rintro out ⟨⟨hacc, hnot⟩, hsupp⟩
    refine ⟨hacc, ?_⟩
    exact pair_shadow_no_implies_restricted_riktp_no hfix hc hlen_n
      hsupp hacc hnot
  have hbound : (μ.toOuterMeasure rikEvent).toReal ≤
      1 / (128 * ((shadowParams P m (C_N + 1) n).RA : ℝ) *
        (shadowParams P m (C_N + 1) n).RB) := by
    simpa [μ, rikEvent, σN'] using hideal_n
  have htop : μ.toOuterMeasure rikEvent ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans
        (((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le))
  change (μ.toOuterMeasure pairEvent).toReal ≤
    1 / (128 * ((shadowParams P m (C_N + 1) n).RA : ℝ) *
      (shadowParams P m (C_N + 1) n).RB)
  calc
    (μ.toOuterMeasure pairEvent).toReal =
        (μ.toOuterMeasure (pairEvent ∩ μ.support)).toReal := by
          rw [PMF.toOuterMeasure_apply_inter_support]
    _ ≤ (μ.toOuterMeasure rikEvent).toReal := by
      exact ENNReal.toReal_mono htop (μ.toOuterMeasure.mono hsubset)
    _ ≤ _ := hbound

/-- The amplified-solver error is eventually below the shadow advantage scale. -/
private theorem amplified_error_le_shadow_advantage
    {P : Cslib.Crypto.MachineProtocol} {D₃ m C_N d : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 2 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ)⁻¹ ^ (3 * n + 1 + d) ≤
        1 / (144 * ((shadowParams P m (C_N + 1) n).RA : ℝ) *
          (shadowParams P m (C_N + 1) n).RB) := by
  filter_upwards [Filter.eventually_atTop.2
    ⟨max 12 (D₃ + 1), fun _ hn => hn⟩] with n hn
  have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hn
  have hnD : D₃ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : 1 ≤ n := by omega
  let sp := shadowParams P m (C_N + 1) n
  have hκpos : 1 ≤ sp.κ := by
    change 1 ≤ 2 ^ (Nat.log 2 n / m)
    exact Nat.one_le_pow' _ _
  have hκm : sp.κ ^ m ≤ n := by
    change (rescale m n) ^ m ≤ n
    exact (rescale_pow_le (by omega) hnpos).1
  have hκD : sp.κ ^ D₃ ≤ n := by
    calc
      sp.κ ^ D₃ ≤ sp.κ ^ m :=
        pow_le_pow_right' hκpos (by omega)
      _ ≤ n := hκm
  have hsum := hbnd sp.κ
  have hA : P.coinsA sp.κ ≤ n + D₃ := by omega
  have hB : P.coinsB sp.κ ≤ n + D₃ := by omega
  have hRA : sp.RA ≤ 2 * (n + D₃ + 1) := by
    change Cslib.Probability.dyadicSize (P.coinsA sp.κ) ≤ _
    calc
      _ ≤ 2 * (P.coinsA sp.κ + 1) := Cslib.Probability.dyadicSize_le _
      _ ≤ 2 * (n + D₃ + 1) := Nat.mul_le_mul_left 2 (by omega)
  have hRB : sp.RB ≤ 2 * (n + D₃ + 1) := by
    change Cslib.Probability.dyadicSize (P.coinsB sp.κ) ≤ _
    calc
      _ ≤ 2 * (P.coinsB sp.κ + 1) := Cslib.Probability.dyadicSize_le _
      _ ≤ 2 * (n + D₃ + 1) := Nat.mul_le_mul_left 2 (by omega)
  have hRAn : sp.RA ≤ 4 * n := by omega
  have hRBn : sp.RB ≤ 4 * n := by omega
  have hprod : sp.RA * sp.RB ≤ 16 * n ^ 2 := by
    calc
      sp.RA * sp.RB ≤ (4 * n) * (4 * n) := Nat.mul_le_mul hRAn hRBn
      _ = 16 * n ^ 2 := by ring
  have hRApos : 0 < sp.RA := by
    change 0 < Cslib.Probability.dyadicSize (P.coinsA sp.κ)
    exact Nat.zero_lt_of_lt (Cslib.Probability.lt_dyadicSize _)
  have hRBpos : 0 < sp.RB := by
    change 0 < Cslib.Probability.dyadicSize (P.coinsB sp.κ)
    exact Nat.zero_lt_of_lt (Cslib.Probability.lt_dyadicSize _)
  have hsquare : n ^ 2 ≤ 2 ^ (2 * n) := by
    have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul n
    omega
  have h2304 : 2304 ≤ 2 ^ n := by
    calc
      2304 ≤ 2 ^ 12 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right' (by norm_num) hn12
  have hpowNat : 2304 * n ^ 2 ≤ 2 ^ (3 * n) := by
    calc
      2304 * n ^ 2 ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul h2304 hsquare
      _ = 2 ^ (3 * n) := by rw [← pow_add]; congr 1; omega
  have hprodCast : (sp.RA : ℝ) * (sp.RB : ℝ) ≤ 16 * (n : ℝ) ^ 2 := by
    exact_mod_cast hprod
  have hden : 144 * (sp.RA : ℝ) * (sp.RB : ℝ) ≤ 2304 * (n : ℝ) ^ 2 := by
    calc
      144 * (sp.RA : ℝ) * (sp.RB : ℝ) =
          144 * ((sp.RA : ℝ) * (sp.RB : ℝ)) := by ring
      _ ≤ 144 * (16 * (n : ℝ) ^ 2) := by gcongr
      _ = 2304 * (n : ℝ) ^ 2 := by ring
  have hpowCast : 2304 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast hpowNat
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < 2304 * (n : ℝ) ^ 2) hpowCast
  have hdenPos : 0 < 144 * (sp.RA : ℝ) * (sp.RB : ℝ) := by positivity
  have hinv' := one_div_le_one_div_of_le hdenPos hden
  have hbase : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
  have htail : (2 : ℝ)⁻¹ ^ (1 + d) ≤ 1 :=
    pow_le_one₀ (by positivity) hbase
  have hdecay : (2 : ℝ)⁻¹ ^ (3 * n + 1 + d) ≤ (2 : ℝ)⁻¹ ^ (3 * n) := by
    rw [show 3 * n + 1 + d = 3 * n + (1 + d) by omega, pow_add]
    calc
      (2 : ℝ)⁻¹ ^ (3 * n) * (2 : ℝ)⁻¹ ^ (1 + d) ≤
          (2 : ℝ)⁻¹ ^ (3 * n) * 1 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (3 * n) := by ring
  calc
    (2 : ℝ)⁻¹ ^ (3 * n + 1 + d) ≤ (2 : ℝ)⁻¹ ^ (3 * n) := hdecay
    _ = 1 / (2 : ℝ) ^ (3 * n) := by simp
    _ ≤ 1 / (2304 * (n : ℝ) ^ 2) := hinv
    _ ≤ 1 / (144 * (sp.RA : ℝ) * (sp.RB : ℝ)) := hinv'

/-- One residue class modulo three contains infinitely many of the good encoded lengths. -/
private theorem exists_frequently_fixed_residue_mod_three
    {G : ℕ → Prop} (hG : ∃ᶠ ms : ℕ in Filter.atTop, G ms) :
    ∃ d : ℕ, d ≤ 2 ∧ ∃ᶠ ms : ℕ in Filter.atTop, G ms ∧ (ms - 1) % 3 = d := by
  have hcases : ∀ ms : ℕ, (ms - 1) % 3 = 0 ∨ (ms - 1) % 3 = 1 ∨
      (ms - 1) % 3 = 2 := by
    intro ms
    have hmod : (ms - 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega
  have hfreq : ∃ᶠ ms : ℕ in Filter.atTop,
      (G ms ∧ (ms - 1) % 3 = 0) ∨
        ((G ms ∧ (ms - 1) % 3 = 1) ∨ (G ms ∧ (ms - 1) % 3 = 2)) :=
    hG.mono fun ms hms => by
      rcases hcases ms with h | h | h
      · exact Or.inl ⟨hms, h⟩
      · exact Or.inr (Or.inl ⟨hms, h⟩)
      · exact Or.inr (Or.inr ⟨hms, h⟩)
  rcases (Filter.frequently_or_distrib.mp hfreq) with h0 | h12
  · exact ⟨0, by omega, h0⟩
  · rcases (Filter.frequently_or_distrib.mp h12) with h1 | h2
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩

/-- A frequent good pair slice, the real YES and ideal NO estimates, and the length-dependent
error bound give a frequent Goldreich–Levin distinguisher advantage. The fixed-length hypothesis
ensures that every accepted outcome has the shape `(π, z, z)` with `|π| = |z| = n`. -/
private theorem frequent_slice_gives_gl_advantage
    {P : Cslib.Crypto.MachineProtocol} (hfix : P.FixedLength) {m C_N : ℕ}
    {t σY σN : ℕ → ℕ} {p_amp : Polynomial ℕ}
    {V : (List Bool × List Bool) × List Bool → Bool} {d : ℕ}
    (hd : d ≤ 2)
    (hreal : ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m (C_N + 1) n
      1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m (C_N + 1) n).toOuterMeasure
          {out | out.accepted ∧ out.inst.1.length = n ∧ out.inst.2.1.length = n ∧
            out.inst.2.2 = out.inst.2.1 ∧
            pairOfTriple d out.inst ∈ (CIPair t σY σN).yes}).toReal)
    (hideal : ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m (C_N + 1) n
      ((shadowIdealExperiment P m (C_N + 1) n).toOuterMeasure
        {out | out.accepted ∧ pairOfTriple d out.inst ∉ (CIPair t σY σN).no}).toReal ≤
          1 / (128 * (sp.RA : ℝ) * sp.RB))
    (hlen : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (shadowParams P m (C_N + 1) n).M +
          2 * (shadowParams P m (C_N + 1) n).padPairs +
          (shadowParams P m (C_N + 1) n).msgL +
          (shadowParams P m (C_N + 1) n).padBit = n ∧
        (shadowParams P m (C_N + 1) n).ℓ ≤ n)
    (hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ)⁻¹ ^ (3 * n + 1 + d) ≤
        1 / (144 * ((shadowParams P m (C_N + 1) n).RA : ℝ) *
          (shadowParams P m (C_N + 1) n).RB))
    (hslice : ∃ᶠ ms : ℕ in Filter.atTop,
      (((CIPair t σY σN).restrict
          (Cslib.Complexity.lengthSlice
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              Turing.MultiTapeTM.encBits) ms)).promise.Nonempty ∧
        (∀ a : List Bool × List Bool,
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits a).length = ms →
            (a ∈ (CIPair t σY σN).yes →
              (((Finset.univ.filter fun r : Fin (p_amp.eval ms) → Bool =>
                V (a, List.ofFn r) = false).card : ℝ) / 2 ^ (p_amp.eval ms)) ≤
                (2 : ℝ)⁻¹ ^ ms) ∧
            (a ∈ (CIPair t σY σN).no →
              (((Finset.univ.filter fun r : Fin (p_amp.eval ms) → Bool =>
                V (a, List.ofFn r) = true).card : ℝ) / 2 ^ (p_amp.eval ms)) ≤
                (2 : ℝ)⁻¹ ^ ms))) ∧ (ms - 1) % 3 = d) :
    ∃ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m (C_N + 1) n
      1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
        Cslib.Crypto.glAdvantage
          (shadowDistinguisher P m (C_N + 1) p_amp (pairVerifier V p_amp d) n)
          ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
          sp.keyL sp.ℓ (shadowDistCoins P m (C_N + 1) p_amp n) := by
  -- frequent good `n` with `ms = 3 n + 1 + d`
  have hfn : ∃ᶠ n : ℕ in Filter.atTop,
      (∀ a : List Bool × List Bool,
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits a).length = 3 * n + 1 + d →
            (a ∈ (CIPair t σY σN).yes →
              (((Finset.univ.filter fun r : Fin (p_amp.eval (3 * n + 1 + d)) → Bool =>
                V (a, List.ofFn r) = false).card : ℝ) / 2 ^ (p_amp.eval (3 * n + 1 + d))) ≤
                (2 : ℝ)⁻¹ ^ (3 * n + 1 + d)) ∧
            (a ∈ (CIPair t σY σN).no →
              (((Finset.univ.filter fun r : Fin (p_amp.eval (3 * n + 1 + d)) → Bool =>
                V (a, List.ofFn r) = true).card : ℝ) / 2 ^ (p_amp.eval (3 * n + 1 + d))) ≤
                (2 : ℝ)⁻¹ ^ (3 * n + 1 + d))) := by
    rw [Filter.frequently_atTop] at hslice ⊢
    intro N
    obtain ⟨ms, hms, ⟨_, hgood⟩, hmod⟩ := hslice (3 * N + 1)
    refine ⟨(ms - 1) / 3, by omega, ?_⟩
    have : ms = 3 * ((ms - 1) / 3) + 1 + d := by omega
    rw [← this]
    exact hgood
  have hall := hfn.and_eventually (hreal.and (hideal.and (hlen.and (hsmall.and
    (Filter.eventually_ge_atTop 1)))))
  refine hall.mono ?_
  rintro n ⟨hgood, hr, hi, hl, hs, hn1⟩
  have hnone : ∀ (real : Bool) {out : ShadowOutcome},
      out ∈ (shadowExperiment P m (C_N + 1) n real).support → out.accepted = true →
        out.inst.1.length = n ∧ out.inst.2.1 = out.inst.2.2 ∧ out.inst.2.1.length = n :=
    fun real out ho ha => by
      obtain ⟨h1, h2, h3, _⟩ := shadowExperiment_inst_of_accepted hfix real hl ho ha
      exact ⟨h1, h2, h3⟩
  refine glAdvantage_shadowDistinguisher_ge_of_bounds (P := P) (m := m) (C_N := C_N + 1)
    (n := n) (p_amp := p_amp) (V_amp := pairVerifier V p_amp d)
    (Yset := {i : Triple | i.1.length = n ∧ i.2.1.length = n ∧ i.2.2 = i.2.1 ∧
      pairOfTriple d i ∈ (CIPair t σY σN).yes})
    (Nset := {i : Triple | i.1.length = n ∧ i.2.1.length = n ∧ i.2.2 = i.2.1 ∧
      pairOfTriple d i ∈ (CIPair t σY σN).no})
    (e := (2 : ℝ)⁻¹ ^ (3 * n + 1 + d)) ?_ ?_ ?_ ?_ (by positivity) hs
  · exact hr
  · refine le_trans (ENNReal.toReal_mono ?_ ?_) hi
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (((shadowIdealExperiment P m (C_N + 1) n).toOuterMeasure.mono (Set.subset_univ _)).trans
          (((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le))
    · apply PMF.toOuterMeasure_mono
      rintro out ⟨⟨hacc, hnot⟩, hsupp⟩
      obtain ⟨h1, h2, h3⟩ := hnone false hsupp hacc
      refine ⟨hacc, fun hno => hnot ⟨h1, h3, h2.symm, hno⟩⟩
  · intro i hiY
    obtain ⟨h1, h2, h3, h4⟩ := hiY
    rw [pairVerifier_err_eq V p_amp hd hn1 h1 false]
    refine (hgood _ ?_).1 h4 |>.trans_eq ?_
    · rw [length_encProd_pairOfTriple]; omega
    · rfl
  · intro i hiN
    obtain ⟨h1, h2, h3, h4⟩ := hiN
    rw [pairVerifier_err_eq V p_amp hd hn1 h1 true]
    refine (hgood _ ?_).2 h4 |>.trans_eq ?_
    · rw [length_encProd_pairOfTriple]; omega
    · rfl

/-- If key agreement exists, then `CIPair` is not in `IoPromiseBPP`, for time bounds
`t m ≥ m ^ (1 + ε)`, thresholds `σY, σN ≥ (2 + η) log₂ m`, and `σN = O(log m)`. -/
theorem CIPair.not_mem_ioPromiseBPP_of_keyAgreementExists
    (hKA : Cslib.Crypto.KeyAgreementExists) {t σY σN : ℕ → ℕ}
    (ht : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (1 + ε) ≤ t m)
    (hY : ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in Filter.atTop, (2 + η) * Real.logb 2 m ≤ σY m)
    (hN : ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in Filter.atTop, (2 + η) * Real.logb 2 m ≤ σN m)
    (hNup : ∃ C : ℕ, ∀ᶠ m : ℕ in Filter.atTop, σN m ≤ C * Nat.log 2 m) :
    CIPair t σY σN ∉
      Cslib.Complexity.IoPromiseBPP
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  intro hBPP
  obtain ⟨P, hP, hfix, hNeg, hSec⟩ :=
    Cslib.Crypto.KeyAgreementExists.exists_fixedLength hKA
  have hdis := eventually_disagreement_le_of_negligible hNeg
  obtain ⟨D_P, C_P, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  obtain ⟨_, _, _, D₃, _, hbnd, _⟩ := exists_shadowPartyDescs hP hfix D_P C_P hT
  obtain ⟨ε, hε, ht⟩ := ht
  obtain ⟨ηY, hηY, hY⟩ := hY
  obtain ⟨ηN, hηN, hN⟩ := hN
  obtain ⟨C_N, hNup⟩ := hNup
  let η := min ηY ηN
  have hη : 0 < η := lt_min hηY hηN
  have hηY' : η ≤ ηY := min_le_left _ _
  have hηN' : η ≤ ηN := min_le_right _ _
  have hlog : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ Real.logb 2 k := by
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun k hk => by
      exact Real.logb_nonneg (b := (2 : ℝ)) (x := (k : ℝ))
        (by norm_num) (by exact_mod_cast hk)⟩] with k hk
    exact hk
  have hYη : ∀ᶠ k : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 k ≤ σY k := by
    filter_upwards [hY, hlog] with k hy hklog
    calc
      (2 + η) * Real.logb 2 k ≤ (2 + ηY) * Real.logb 2 k :=
        mul_le_mul_of_nonneg_right (by linarith [hηY']) hklog
      _ ≤ σY k := hy
  have hNη : ∀ᶠ k : ℕ in Filter.atTop,
      (2 + η) * Real.logb 2 k ≤ σN k := by
    filter_upwards [hN, hlog] with k hn hklog
    calc
      (2 + η) * Real.logb 2 k ≤ (2 + ηN) * Real.logb 2 k :=
        mul_le_mul_of_nonneg_right (by linarith [hηN']) hklog
      _ ≤ σN k := hn
  obtain ⟨m₀, hyes⟩ :=
    pairShadow_yes_prob_ge hP hfix hdis hT hε hη ht hYη hNη (C_N + 1)
  let m := max m₀ (2 * D₃ + 2)
  have hm₀ : m₀ ≤ m := by dsimp [m]; exact le_max_left _ _
  have hm : 2 * D₃ + 2 ≤ m := by dsimp [m]; exact le_max_right _ _
  have hm' : 2 * D₃ + 1 ≤ m := by omega
  have hmpos : 1 ≤ m := by omega
  obtain ⟨p_amp, V, hV, hslice⟩ :=
    Cslib.Complexity.exists_amplified_slice_solver_of_mem_ioPromiseBPP hBPP
  obtain ⟨d, hd, hslice_d⟩ :=
    exists_frequently_fixed_residue_mod_three hslice
  have hreal := hyes m hm₀ d hd
  have hideal := pairShadow_not_no_prob_le (t := t) (σY := σY) (σN := σN)
    hP hfix hT hbnd hm hNup hd
  have hlen := shadowParams_length_eq (C_N := C_N + 1) hP hm' hbnd
  have hsmall :=
    amplified_error_le_shadow_advantage
      (C_N := C_N) (d := d) hbnd hm
  have hfreq :=
    frequent_slice_gives_gl_advantage
      hfix hd hreal hideal hlen hsmall hslice_d
  have hVt := computableInPolyTime_pairVerifier hV p_amp d
  exact (not_anonKESecure_of_frequently_glAdvantage hP hfix hbnd hmpos hVt hfreq) hSec

/-- If key agreement exists, then for all `c1, c2 > 2`, `CIPair t (c1 log m) (c2 log m)` is not
in `IoPromiseBPP`. -/
theorem CIPair.not_mem_ioPromiseBPP_log
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t : ℕ → ℕ}
    (ht : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (1 + ε) ≤ t m) :
    CIPair t (logThreshold c1) (logThreshold c2) ∉
      Cslib.Complexity.IoPromiseBPP
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  apply CIPair.not_mem_ioPromiseBPP_of_keyAgreementExists hKA
  · exact ⟨ε, hε, ht⟩
  · refine ⟨(c1 - 2) / 2, ?_, ?_⟩
    · linarith
    · apply eventually_real_le_logThreshold
      linarith
  · refine ⟨(c2 - 2) / 2, ?_, ?_⟩
    · linarith
    · apply eventually_real_le_logThreshold
      linarith
  · exact exists_logThreshold_le_mul_natLog c2

/-- If key agreement exists, then `CIPair` is not in `IntervalIoPromiseBPP`, under the same
hypotheses. -/
theorem CIPair.not_mem_intervalIoPromiseBPP_of_keyAgreementExists
    (hKA : Cslib.Crypto.KeyAgreementExists) {t σY σN : ℕ → ℕ}
    (ht : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (1 + ε) ≤ t m)
    (hY : ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in Filter.atTop, (2 + η) * Real.logb 2 m ≤ σY m)
    (hN : ∃ η : ℝ, 0 < η ∧ ∀ᶠ m : ℕ in Filter.atTop, (2 + η) * Real.logb 2 m ≤ σN m)
    (hNup : ∃ C : ℕ, ∀ᶠ m : ℕ in Filter.atTop, σN m ≤ C * Nat.log 2 m) :
    CIPair t σY σN ∉
      Cslib.Complexity.IntervalIoPromiseBPP
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  intro hInt
  have hne : ∃ᶠ m_enc : ℕ in Filter.atTop,
      ((CIPair t σY σN).restrict
        (Cslib.Complexity.lengthSlice
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          m_enc)).promise.Nonempty := by
    obtain ⟨P, hP, hfix, hNeg, _hsec⟩ :=
      Cslib.Crypto.KeyAgreementExists.exists_fixedLength hKA
    have hdis := eventually_disagreement_le_of_negligible hNeg
    obtain ⟨D_P, C_P, hT⟩ :=
      Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
    obtain ⟨ε, hε, ht'⟩ := ht
    obtain ⟨ηY, hηY, hY'⟩ := hY
    obtain ⟨ηN, hηN, hN'⟩ := hN
    let η := min ηY ηN
    have hη : 0 < η := lt_min hηY hηN
    have hlog : ∀ᶠ k : ℕ in Filter.atTop, 0 ≤ Real.logb 2 k := by
      filter_upwards [Filter.eventually_atTop.2 ⟨1, fun k hk => by
        exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
          (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))⟩] with k hk
      exact hk
    have hYη : ∀ᶠ k : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 k ≤ σY k := by
      filter_upwards [hlog, hY'] with k hklog hkY
      calc
        (2 + η) * Real.logb 2 k ≤ (2 + ηY) * Real.logb 2 k :=
          mul_le_mul_of_nonneg_right (by dsimp [η]; linarith [min_le_left ηY ηN]) hklog
        _ ≤ σY k := hkY
    have hNη : ∀ᶠ k : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 k ≤ σN k := by
      filter_upwards [hlog, hN'] with k hklog hkN
      calc
        (2 + η) * Real.logb 2 k ≤ (2 + ηN) * Real.logb 2 k :=
          mul_le_mul_of_nonneg_right (by dsimp [η]; linarith [min_le_right ηY ηN]) hklog
        _ ≤ σN k := hkN
    obtain ⟨m₀, hyes⟩ :=
      pairShadow_yes_prob_ge hP hfix hdis hT hε hη ht' hYη hNη 0
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hyes m₀ le_rfl 0 (by omega))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hyes m₀ le_rfl 1 (by omega))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hyes m₀ le_rfl 2 (by omega))
    let N := max (max N₀ N₁) N₂
    have hyesAll : ∀ n ≥ N, ∀ d ≤ 2,
        let sp := shadowParams P m₀ 0 n
        1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
          ((shadowRealExperiment P m₀ 0 n).toOuterMeasure
            {out | out.accepted ∧ out.inst.1.length = n ∧ out.inst.2.1.length = n ∧
              out.inst.2.2 = out.inst.2.1 ∧ pairOfTriple d out.inst ∈
                (CIPair t σY σN).yes}).toReal := by
      intro n hn d hd
      have hn₀ : N₀ ≤ n := le_trans (by dsimp [N]; omega) hn
      have hn₁ : N₁ ≤ n := le_trans (by dsimp [N]; omega) hn
      have hn₂ : N₂ ≤ n := le_trans (by dsimp [N]; omega) hn
      have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd' with rfl | rfl | rfl
      · exact hN₀ n hn₀
      · exact hN₁ n hn₁
      · exact hN₂ n hn₂
    have hEventually : ∀ᶠ m_enc : ℕ in Filter.atTop,
        ((CIPair t σY σN).restrict
          (Cslib.Complexity.lengthSlice
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
            m_enc)).promise.Nonempty := by
      filter_upwards [Filter.eventually_atTop.2
        ⟨3 * N + 1, fun m_enc hm_enc => by
          let n := (m_enc - 1) / 3
          let d := (m_enc - 1) % 3
          have hn : N ≤ n := by dsimp [n]; omega
          have hd : d ≤ 2 := by dsimp [d]; omega
          have hmd : m_enc = 3 * n + 1 + d := by dsimp [n, d]; omega
          let sp := shadowParams P m₀ 0 n
          let S : Set ShadowOutcome := {out | out.accepted ∧ out.inst.1.length = n ∧
            out.inst.2.1.length = n ∧ out.inst.2.2 = out.inst.2.1 ∧
            pairOfTriple d out.inst ∈ (CIPair t σY σN).yes}
          have hmass := hyesAll n hn d hd
          change 1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
            ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal at hmass
          have hRA : (0 : ℝ) < (sp.RA : ℝ) := by
            exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
          have hRB : (0 : ℝ) < (sp.RB : ℝ) := by
            exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
          have hpos : 0 < 1 / (8 * (sp.RA : ℝ) * sp.RB) := by positivity
          have houter : 0 < ((shadowRealExperiment P m₀ 0 n).toOuterMeasure S).toReal :=
            lt_of_lt_of_le hpos hmass
          have hmeasure : (shadowRealExperiment P m₀ 0 n).toOuterMeasure S ≠ 0 := by
            intro hz
            rw [hz] at houter
            simp at houter
          have hsex : ∃ out : ShadowOutcome, out ∈ S := by
            by_contra hnone
            have hdis : Disjoint (shadowRealExperiment P m₀ 0 n).support S :=
              Set.disjoint_left.2 (by
                intro out houtSupport houtS
                exact hnone ⟨out, houtS⟩)
            exact hmeasure
              ((PMF.toOuterMeasure_apply_eq_zero_iff (shadowRealExperiment P m₀ 0 n) S).2 hdis)
          obtain ⟨out, houtS⟩ := hsex
          rcases houtS with ⟨_hacc, hπ, hz, _heq, hyes⟩
          have hpairLen :
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
                (pairOfTriple d out.inst)).length = m_enc := by
            rw [length_encProd_pairOfTriple, hπ, hz]
            omega
          change ∃ p : List Bool × List Bool,
            p ∈ ((CIPair t σY σN).yes ∩
                Cslib.Complexity.lengthSlice
                  (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
                    Turing.MultiTapeTM.encBits) m_enc) ∪
              ((CIPair t σY σN).no ∩
                Cslib.Complexity.lengthSlice
                  (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
                    Turing.MultiTapeTM.encBits) m_enc)
          refine ⟨pairOfTriple d out.inst, Or.inl ⟨hyes, ?_⟩⟩
          simpa [Cslib.Complexity.lengthSlice] using hpairLen⟩] with m_enc hm_enc
      exact hm_enc
    exact hEventually.frequently
  have hio := Cslib.Complexity.mem_ioPromiseBPP_of_mem_intervalIoPromiseBPP hne hInt
  exact CIPair.not_mem_ioPromiseBPP_of_keyAgreementExists hKA ht hY hN hNup hio

/-- If key agreement exists, then for all `c1, c2 > 2`, `CIPair t (c1 log m) (c2 log m)` is not
in `IntervalIoPromiseBPP`. -/
theorem CIPair.not_mem_intervalIoPromiseBPP_log
    (hKA : Cslib.Crypto.KeyAgreementExists) {c1 c2 ε : ℝ}
    (hc1 : 2 < c1) (hc2 : 2 < c2) (hε : 0 < ε) {t : ℕ → ℕ}
    (ht : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (1 + ε) ≤ t m) :
    CIPair t (logThreshold c1) (logThreshold c2) ∉
      Cslib.Complexity.IntervalIoPromiseBPP
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  have hη1 : 0 < (c1 - 2) / 2 := by linarith
  have hη2 : 0 < (c2 - 2) / 2 := by linarith
  have hY : ∃ η : ℝ, 0 < η ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 m ≤ logThreshold c1 m := by
    refine ⟨(c1 - 2) / 2, hη1, ?_⟩
    exact eventually_real_le_logThreshold (c := c1)
      (c' := 2 + (c1 - 2) / 2) (by linarith)
  have hN : ∃ η : ℝ, 0 < η ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        (2 + η) * Real.logb 2 m ≤ logThreshold c2 m := by
    refine ⟨(c2 - 2) / 2, hη2, ?_⟩
    exact eventually_real_le_logThreshold (c := c2)
      (c' := 2 + (c2 - 2) / 2) (by linarith)
  obtain ⟨C, hNup⟩ := exists_logThreshold_le_mul_natLog c2
  exact CIPair.not_mem_intervalIoPromiseBPP_of_keyAgreementExists hKA
    ⟨ε, hε, ht⟩ hY hN ⟨C, hNup⟩

end Cslib.Kolmogorov
