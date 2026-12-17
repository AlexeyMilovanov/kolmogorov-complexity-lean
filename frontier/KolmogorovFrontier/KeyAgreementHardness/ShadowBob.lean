/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowAlice
-- Needs private `shadowBobInit` and `shadowBobTransition` definitions from this module.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- Needs private `shadowAliceInit` and `computableInO_shadowAlice_initial` declarations.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowAlice
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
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
# Resource bounds of the shadow Bob

The shadow Bob of a polynomial-time key-agreement protocol is computable within the same explicit
resource bounds as the shadow Alice: his initial state from the framed input, and each of his
activations from the input and the current state.

## Main results

* `Cslib.Kolmogorov.computableInO_shadowBob`: the resource bounds of the shadow Bob.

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

/-- The Bob-specific final state, using the original input and Alice's parsed security
    parameters. -/
private def shadowBobPostprocessMap
    (P : Cslib.Crypto.MachineProtocol) (_D_P _C_P : ℕ)
    (z : List Bool × ShadowState) : ShadowState :=
  let w := z.1
  let s := z.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let β := dβ.1.foldr Nat.bit 0
  let rest := dβ.2
  let κ := s.κ
  let sB := P.coinsB κ
  let g := rest.take (sB ^ 2)
  let b := (rest.drop (sB ^ 2)).take sB
  { nBin := s.nBin, κ := κ,
    ownBlock := g ++ wpad sB (Cslib.BitString.LinearHash.wordHash (min β sB) g b),
    masksBuf := [], phase := 0, ctr := 0,
    innerPs := ⟨Turing.MultiTapeTM.Universal.init P.bob, [], 0⟩, innerOut := none }

-- Five nested self-delimiting decoders make record-field normalization reduction-heavy.
set_option maxHeartbeats 1600000 in
-- Nested decoder reduction in the input-state equality exceeds the default heartbeat budget.
/-- The postprocessing that forms Bob's coin slice, hash block, and inner-party state is
polynomial-time computable. -/
private theorem computableInPolyTime_shadowBobPostprocess
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (shadowBobPostprocessMap P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState) encShadowState := by
  have hW : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ShadowState => z.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ShadowState => z.2.κ)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ShadowState => z.2.nBin)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Cslib.Encoding.encNat := by
    fun_prop
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime Cslib.Kolmogorov.decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  let tailDecode : List Bool → List Bool := fun w =>
    (Cslib.Kolmogorov.decodeSelfDelimiting w).2
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime tailDecode
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa [tailDecode, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hDecode
  have hTail2 := hTail.comp hTail
  have hTail3 := hTail.comp hTail2
  have hTail4 := hTail.comp hTail3
  let dβ : List Bool → List Bool × List Bool := fun w =>
    Cslib.Kolmogorov.decodeSelfDelimiting
      (tailDecode (tailDecode (tailDecode (tailDecode w))))
  have hDβ : Turing.MultiTapeTM.ComputableInPolyTime (fun z : List Bool × ShadowState => dβ z.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [dβ, Function.comp_def] using hDecode.comp (hTail4.comp hW)
  let betaBits : List Bool × ShadowState → List Bool := fun z => (dβ z.1).1
  have hBetaBits : Turing.MultiTapeTM.ComputableInPolyTime betaBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits := by
    simpa [betaBits, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hDβ
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ShadowState => (dβ z.1).2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hDβ
  let β : List Bool × ShadowState → ℕ := Turing.MultiTapeTM.ofBits ∘ betaBits
  let sB : List Bool × ShadowState → ℕ := fun z => P.coinsB z.2.κ
  let ρ : List Bool × ShadowState → List Bool := fun z => (dβ z.1).2
  let g : List Bool × ShadowState → List Bool := fun z => (ρ z).take ((sB z) ^ 2)
  let b : List Bool × ShadowState → List Bool := fun z => ((ρ z).drop ((sB z) ^ 2)).take (sB z)
  have hBeta : Turing.MultiTapeTM.ComputableInPolyTime β
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Cslib.Encoding.encNat :=
    (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
      Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self).comp hBetaBits
  have hsB : Turing.MultiTapeTM.ComputableInPolyTime sB
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encUnary := by
    simpa [sB, Function.comp_def] using hP.2.2.comp hκ
  have hCap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ShadowState => min (β z) (sB z))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encUnary := by
    simpa only [Nat.min_comm] using
      Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hsB hBeta
  have hsBSq : Turing.MultiTapeTM.ComputableInPolyTime (fun z => (sB z) ^ 2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encUnary := by
    have hmul := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hsB.prod hsB)
    simpa [pow_two, Function.comp_def] using hmul
  have hg : Turing.MultiTapeTM.ComputableInPolyTime g
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits := by
    simpa [g, ρ, sB, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hsBSq
  have hTailRest : Turing.MultiTapeTM.ComputableInPolyTime (fun z => (ρ z).drop ((sB z) ^ 2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits := by
    simpa [ρ, sB, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hsBSq
  have hb : Turing.MultiTapeTM.ComputableInPolyTime b
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits := by
    simpa [b, ρ, sB, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hTailRest hsB
  let hash : List Bool × ShadowState → List Bool := fun z =>
    Cslib.BitString.LinearHash.wordHash (min (β z) (sB z)) (g z) (b z)
  have hHash : Turing.MultiTapeTM.ComputableInPolyTime hash
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits :=
    Cslib.BitString.LinearHash.computableInPolyTime_wordHash hCap hg hb
  let hashInput : List Bool × ShadowState → ℕ × List Bool := fun z => (sB z, hash z)
  have hHashInput : Turing.MultiTapeTM.ComputableInPolyTime hashInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun z => (sB z, hash z))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    exact hsB.prod hHash
  let padded : List Bool × ShadowState → List Bool :=
    (fun p : ℕ × List Bool => wpad p.1 p.2) ∘ hashInput
  have hPadded : Turing.MultiTapeTM.ComputableInPolyTime padded
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits :=
    Cslib.Kolmogorov.computableInPolyTime_wpad.comp hHashInput
  let block : List Bool × ShadowState → List Bool := fun z => g z ++ padded z
  have hBlock : Turing.MultiTapeTM.ComputableInPolyTime block
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun z => g z ++ padded z)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      Turing.MultiTapeTM.encBits
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hg hPadded
  let out : List Bool × ShadowState → ShadowState := fun z =>
    { nBin := z.2.nBin, κ := z.2.κ, ownBlock := block z,
      masksBuf := [], phase := 0, ctr := 0,
      innerPs := ⟨Turing.MultiTapeTM.Universal.init P.bob, [], 0⟩, innerOut := none }
  have hOut : Turing.MultiTapeTM.ComputableInPolyTime out
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState) encShadowState := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun z : List Bool × ShadowState =>
      { nBin := z.2.nBin, κ := z.2.κ, ownBlock := block z,
        masksBuf := [], phase := 0, ctr := 0,
        innerPs := ⟨Turing.MultiTapeTM.Universal.init P.bob, [], 0⟩, innerOut := none })
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState) encShadowState
    simp only [Turing.MultiTapeTM.Universal.init]
    fun_prop
  have hMapEq (z : List Bool × ShadowState) :
      shadowBobPostprocessMap P D_P C_P z = out z := by
    cases z with
    | mk w s =>
      cases s
      dsimp [shadowBobPostprocessMap, out, block,
        padded, hashInput, hash, β, betaBits, dβ, tailDecode, ρ, g, b, sB]
      rfl
  unfold shadowBobPostprocessMap
  simp only [Turing.MultiTapeTM.Universal.init]
  exact hOut.of_enc_eq (fun z => congrArg encShadowState (hMapEq z))

/-- Composing a polynomial-time function with an `ComputableInOWithOutput` function preserves a
polynomial resource bound on any input family with a polynomial resource bound. -/
private theorem computableInO_comp_of_polyTime
    {α β γ ι : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {f : β → γ} {g : α → β} {T S : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encMid encOut)
    (hg : Turing.MultiTapeTM.ComputableInOWithOutput g encIn encMid T S)
    (family : ι → α) (μ : ι → ℕ) (p : Polynomial ℕ)
    (hBound : ∀ i, T (family i) + S (family i) ≤ p.eval (μ i)) :
    ∃ (q : Polynomial ℕ) (TF SF : α → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput (f ∘ g) encIn encOut TF SF ∧
      ∀ i, TF (family i) + SF (family i) ≤ q.eval (μ i) := by
  obtain ⟨d, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c, hlen⟩ := hg.length_le
  let q := p + Polynomial.C 2 *
    (Polynomial.C (c + 1) * (p + 1)) ^ d
  let TF : α → ℕ := fun a => T a + ((encMid (g a)).length + 1) ^ d
  let SF : α → ℕ := fun a => S a + ((encMid (g a)).length + 1) ^ d
  have hcomp : Turing.MultiTapeTM.ComputableInOWithOutput (f ∘ g) encIn encOut TF SF := by
    simpa [TF, SF] using hdeg.inO.comp hg
  refine ⟨q, TF, SF, hcomp, ?_⟩
  intro i
  have hPBound := hBound i
  have hS : S (family i) ≤ p.eval (μ i) := by omega
  have hmid : (encMid (g (family i))).length ≤ c * (S (family i) + 1) := hlen _
  have hmid' : (encMid (g (family i))).length + 1 ≤
      (c + 1) * (p.eval (μ i) + 1) := by
    calc
      _ ≤ c * (S (family i) + 1) + 1 := Nat.add_le_add_right hmid 1
      _ ≤ c * (p.eval (μ i) + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left c (by omega)) 1
      _ ≤ c * (p.eval (μ i) + 1) + (p.eval (μ i) + 1) := by omega
      _ = (c + 1) * (p.eval (μ i) + 1) := by rw [Nat.add_mul, Nat.one_mul]
  have hpow := Nat.pow_le_pow_left hmid' d
  dsimp [TF, SF]
  rw [show q.eval (μ i) = p.eval (μ i) +
      2 * ((c + 1) * (p.eval (μ i) + 1)) ^ d by
        simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_one]]
  omega

/-- Applying Bob's postprocessor to Alice's initializer state yields Bob's initializer state. -/
private theorem shadowBobPostprocess_eq_init
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (w : List Bool) :
    shadowBobPostprocessMap P D_P C_P
        (w, shadowAliceInit P D_P C_P w) = shadowBobInit P D_P C_P w := by
  simp [shadowBobPostprocessMap, shadowAliceInit, shadowBobInit,
    Cslib.Kolmogorov.PartyDesc.toPartyStep]

/-- The shadow Bob initializer is computable within a polynomial resource bound in its input
length and unary security parameter. -/
private theorem computableInO_shadowBob_init
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qInit : Polynomial ℕ),
      ∃ TI SI, Turing.MultiTapeTM.ComputableInOWithOutput (shadowBobInit P D_P C_P)
        Turing.MultiTapeTM.encBits encShadowState TI SI ∧
        ∀ (m C_N d n : ℕ) (r : List Bool),
          TI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) +
              SI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) ≤
            qInit.eval (rescale m n + C_N +
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length) := by
  obtain ⟨qAlice, TI, SI, hAlice, hAliceBound⟩ :=
    computableInO_shadowAlice_initial hP D_P C_P
  let g : List Bool → List Bool × ShadowState := fun w =>
    (w, shadowAliceInit P D_P C_P w)
  let family : ℕ × ℕ × ℕ × ℕ × List Bool → List Bool := fun x =>
    sdNat x.1 ++ sdNat x.2.1 ++ sdNat x.2.2.1 ++ sdNat x.2.2.2.1 ++ x.2.2.2.2
  let μ : ℕ × ℕ × ℕ × ℕ × List Bool → ℕ := fun x =>
    rescale x.1 x.2.2.2.1 + x.2.1 +
      (sdNat x.1 ++ sdNat x.2.1 ++ sdNat x.2.2.1 ++ sdNat x.2.2.2.1 ++ x.2.2.2.2).length
  have hG : Turing.MultiTapeTM.ComputableInOWithOutput g Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encShadowState)
      (fun w => w.length + TI w) (fun w => w.length + SI w) := by
    simpa [g] using (Turing.MultiTapeTM.ComputableInOWithOutput.id'.prod hAlice)
  have hGBound (x : ℕ × ℕ × ℕ × ℕ × List Bool) :
      (family x).length + TI (family x) + ((family x).length + SI (family x)) ≤
        (Polynomial.C 2 * Polynomial.X + qAlice).eval (μ x) := by
    have hlen : (family x).length ≤ μ x := by
      dsimp [μ, family]
      omega
    have hA := hAliceBound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
    dsimp [family, μ] at hA ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hA ⊢
    omega
  obtain ⟨qInit, TF, SF, hComp, hCompBound⟩ :=
    computableInO_comp_of_polyTime
      (computableInPolyTime_shadowBobPostprocess hP D_P C_P)
      hG family μ (Polynomial.C 2 * Polynomial.X + qAlice)
      hGBound
  refine ⟨qInit, TF, SF, ?_, ?_⟩
  · have hEq : (fun w =>
        shadowBobPostprocessMap P D_P C_P
          (w, shadowAliceInit P D_P C_P w)) = shadowBobInit P D_P C_P := by
      funext w
      exact shadowBobPostprocess_eq_init P D_P C_P w
    simpa [g, Function.comp_def, hEq] using hComp
  · intro m C_N d n r
    exact hCompBound (m, C_N, d, n, r)

/-! The activation is factored at its only super-polynomial operation: writing the final zero
padding.  The core carries a flag recording whether a halt came from `finish`; an inner `.stuck`
is converted to `.halt []` without padding, as in `shadowBobStep`. -/

/-- The phase and protocol computation for one shadow-Bob activation, before writing the
length-dependent zero suffix of a `finish` output. The Boolean records whether that suffix must be
added; an inner stuck action is represented separately by `.halt []` with the flag false. -/
private def shadowBobTransitionCore
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    ShadowState × (PartyAct × Bool) :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let _d := dd.1.foldr Nat.bit 0
  let rest := dβ.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let b := (rest.drop (sB ^ 2)).take sB
  let T := κ ^ D_P + C_P
  let PB := P.bob.toPartyStep ((sdNat κ ++ b).map Turing.MultiTapeTM.Universal.eBit) T
  let finish : List Bool → PartyAct × Bool := fun k =>
    (.halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL s.masksBuf)), true)
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf }, (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let evIn := if counted then ev else none
    if ctr < msgL ∧ ctr % 2 = 1 then
      let r := PB.step s₂.innerPs evIn
      match r.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := r.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := r.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := r.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (PB.replay s₂.innerPs (evIn :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (PB.replay s₂.innerPs (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? |>.getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- Add the prescribed zero suffix to a core action marked as a `finish`, using the state length
and the decoded `C_N,d` input fields. -/
private def shadowBobPaddingPostprocess
    (inp : (List Bool × (ShadowState × Option Bool)) ×
      (ShadowState × (PartyAct × Bool))) : ShadowState × PartyAct :=
  let w := inp.1.1
  let s₀ := inp.1.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let C_N := dc.1.foldr Nat.bit 0
  let d := dd.1.foldr Nat.bit 0
  let n := s₀.nBin
  let (s, (act, shouldPad)) := inp.2
  let padding := if shouldPad then List.replicate (s₀.nBin - (C_N + 3) * n.size + d) false else []
  (s, match act with
    | .send b => .send b
    | .halt out => .halt (out ++ padding)
    | .stuck => .stuck)

private abbrev shadowBob_trans_core_Data :=
  (List Bool × (ShadowState × Option Bool)) ×
    ((PartyState × PartyAct) × ((PartyState × PartyAct) ×
      (List PartyAct × List PartyAct)))

private abbrev shadowBob_trans_core_encData :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
    (Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList encPartyAct)
          (Turing.MultiTapeTM.encList encPartyAct))))

private def shadowBobPrepareInnerData
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    shadowBob_trans_core_Data :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let rest := dβ.2
  let κ := s.κ
  let sB := P.coinsB κ
  let b := (rest.drop (sB ^ 2)).take sB
  let T := κ ^ D_P + C_P
  let PB := P.bob.toPartyStep ((sdNat κ ++ b).map Turing.MultiTapeTM.Universal.eBit) T
  (inp, (PB.step s.innerPs ev,
    (PB.step s.innerPs none,
      (PB.replay s.innerPs (ev :: List.replicate T none),
        PB.replay s.innerPs (List.replicate (T + 1) none)))))

private def shadowBob_trans_core_assemble
    (P : Cslib.Crypto.MachineProtocol) (_D_P _C_P : ℕ)
    (z : shadowBob_trans_core_Data) :
    ShadowState × (PartyAct × Bool) :=
  let inp := z.1
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let stepEv := z.2.1
  let stepNone := z.2.2.1
  let replayEv := z.2.2.2.1
  let replayNone := z.2.2.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let _dd := decodeSelfDelimiting dc.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  let finish : List Bool → PartyAct × Bool := fun k =>
    (.halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL s.masksBuf)), true)
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf },
      (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 1 then
      match stepResult.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (replayResult.findSome? PartyAct.haltOut?).getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (replayNone.findSome? PartyAct.haltOut?).getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- The phase controller for the shadow-Bob activation, with a raw key in each marked finish
action. The following GL stage replaces that key by its mask inner products. -/
private def shadowBob_trans_core_assemble_raw
    (P : Cslib.Crypto.MachineProtocol) (_D_P _C_P : ℕ)
    (z : shadowBob_trans_core_Data) :
    ShadowState × (PartyAct × Bool) :=
  let inp := z.1
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let stepEv := z.2.1
  let stepNone := z.2.2.1
  let replayEv := z.2.2.2.1
  let replayNone := z.2.2.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let _dd := decodeSelfDelimiting dc.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  let finish : List Bool → PartyAct × Bool := fun k => (.halt k, true)
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf },
      (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 1 then
      match stepResult.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (replayResult.findSome? PartyAct.haltOut?).getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (replayNone.findSome? PartyAct.haltOut?).getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- Apply the deferred GL output to a raw shadow-Bob controller result. -/
private def shadowBob_trans_core_assemble_glue
    (P : Cslib.Crypto.MachineProtocol)
    (p : shadowBob_trans_core_Data ×
      (ShadowState × (PartyAct × Bool))) : ShadowState × (PartyAct × Bool) :=
  let z := p.1
  let inp := z.1
  let w := inp.1
  let s := inp.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let keyL := P.keyLen s.κ
  let ℓ := (C_N + 3) * n.size
  match p.2.2.1, p.2.2.2 with
  | .halt k, true =>
      (p.2.1, (.halt (Cslib.Crypto.glBits k
        (Cslib.BitString.listRows ℓ keyL s.masksBuf)), true))
  | _, _ => p.2

/-- Charge an assembler input by the shadow-Bob state, the decoded threshold, and the input word. -/
private def shadowBob_trans_core_assemble_charge
    (z : shadowBob_trans_core_Data) : ℕ :=
  let inp := z.1
  let w := inp.1
  let s := inp.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  s.κ + dc.1.foldr Nat.bit 0 + w.length + (encShadowState s).length

private abbrev
    shadowBob_trans_core_assemble_control_Params
    :=
  ℕ × (ℕ × (ℕ × (ℕ × ℕ)))

private abbrev
shadowBob_trans_core_assemble_control_encParams
  :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)))

private abbrev
shadowBob_trans_core_assemble_control_encControlInput
  :=
  Turing.MultiTapeTM.encProd
    shadowBob_trans_core_encData
  shadowBob_trans_core_assemble_control_encParams

private def
shadowBob_trans_core_assemble_control_parameters
    (P : Cslib.Crypto.MachineProtocol)
    (z : shadowBob_trans_core_Data) :
    shadowBob_trans_core_assemble_control_Params
    :=
  let w := z.1.1
  let s := z.1.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  (dc.1.foldr Nat.bit 0,
    (P.coinsA s.κ, (P.coinsB s.κ, (P.msgLen s.κ, P.keyLen s.κ))))

private def
    shadowBob_trans_core_assemble_control_core
    (p : shadowBob_trans_core_Data ×
      shadowBob_trans_core_assemble_control_Params) :
    ShadowState × (PartyAct × Bool) :=
  let z := p.1
  let C_N := p.2.1
  let sA := p.2.2.1
  let sB := p.2.2.2.1
  let msgL := p.2.2.2.2.1
  let keyL := p.2.2.2.2.2
  let inp := z.1
  let s := inp.2.1
  let ev := inp.2.2
  let stepEv := z.2.1
  let stepNone := z.2.2.1
  let replayEv := z.2.2.2.1
  let replayNone := z.2.2.2.2
  let n := s.nBin
  let _κ := s.κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  let finish : List Bool → PartyAct × Bool := fun k => (.halt k, true)
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf },
      (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 1 then
      match stepResult.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (replayResult.findSome? PartyAct.haltOut?).getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (replayNone.findSome? PartyAct.haltOut?).getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/--
Decode the charged threshold and compute the four polynomial-time protocol parameters.
-/
private theorem
shadowBob_trans_core_assemble_control_parametersOfInput
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (qParameters : Polynomial ℕ),
      ∃ TParameters SParameters,
        Turing.MultiTapeTM.ComputableInOWithOutput
          (shadowBob_trans_core_assemble_control_parameters
            P)
          shadowBob_trans_core_encData
          shadowBob_trans_core_assemble_control_encParams
          TParameters SParameters ∧
        ∀ z, TParameters z + SParameters z ≤
          qParameters.eval
            (shadowBob_trans_core_assemble_charge z +
              (shadowBob_trans_core_encData z).length) := by
  let encData := shadowBob_trans_core_encData
  let encParams :=
    shadowBob_trans_core_assemble_control_encParams
  let params :=
    shadowBob_trans_core_assemble_control_parameters
      P
  let w : shadowBob_trans_core_Data → List Bool := fun
      z => z.1.1
  let κ : shadowBob_trans_core_Data → ℕ := fun z => z.1.2.1.κ
  let tailDecode : List Bool → List Bool := fun a => (decodeSelfDelimiting a).2
  let d₂ : shadowBob_trans_core_Data →
      List Bool × List Bool := fun z => decodeSelfDelimiting (tailDecode (w z))
  have hW : Turing.MultiTapeTM.ComputableInPolyTime w encData Turing.MultiTapeTM.encBits := by
    fun_prop
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime κ encData Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_decodeSelfDelimiting
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime tailDecode
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa [tailDecode, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDecode
  have hD₂ : Turing.MultiTapeTM.ComputableInPolyTime d₂ encData
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [d₂, Function.comp_def] using hDecode.comp (hTail.comp hW)
  have hCBits : Turing.MultiTapeTM.ComputableInPolyTime (fun z => (d₂ z).1)
      encData Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂
  have hCN : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => Turing.MultiTapeTM.ofBits ((d₂ z).1)) encData Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hCBits
  have hA : Turing.MultiTapeTM.ComputableInPolyTime (fun z => P.coinsA (κ z))
      encData Turing.MultiTapeTM.encUnary := hP.2.1.comp hκ
  have hB : Turing.MultiTapeTM.ComputableInPolyTime (fun z => P.coinsB (κ z))
      encData Turing.MultiTapeTM.encUnary := hP.2.2.comp hκ
  have hMsg : Turing.MultiTapeTM.ComputableInPolyTime (fun z => P.msgLen (κ z))
      encData Turing.MultiTapeTM.encUnary :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_msgLen hP).comp hκ
  have hKey : Turing.MultiTapeTM.ComputableInPolyTime (fun z => P.keyLen (κ z))
      encData Turing.MultiTapeTM.encUnary :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_keyLen hP).comp hκ
  have hParams : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => (Turing.MultiTapeTM.ofBits ((d₂ z).1),
        (P.coinsA (κ z), (P.coinsB (κ z), (P.msgLen (κ z), P.keyLen (κ z))))))
      encData encParams := by
    exact hCN.prod (hA.prod (hB.prod (hMsg.prod hKey)))
  have hParamsEq : (fun z => (Turing.MultiTapeTM.ofBits ((d₂ z).1),
        (P.coinsA (κ z), (P.coinsB (κ z), (P.msgLen (κ z), P.keyLen (κ z)))))) = params := by
    funext z
    rfl
  rw [hParamsEq] at hParams
  obtain ⟨dParameters, _, hDegree⟩ := hParams.exists_degree
  let TParameters : _ → ℕ := fun z => ((encData z).length + 1) ^ dParameters
  let SParameters : _ → ℕ := fun z => ((encData z).length + 1) ^ dParameters
  let qParameters := Polynomial.C 2 * (Polynomial.X + 1) ^ dParameters
  have hInO : Turing.MultiTapeTM.ComputableInOWithOutput params encData encParams
      TParameters SParameters := by
    simpa [TParameters, Function.comp_def] using hDegree.inO
  refine ⟨qParameters, TParameters, SParameters, hInO, ?_⟩
  intro z
  let x := shadowBob_trans_core_assemble_charge z +
    (encData z).length
  have hEval : qParameters.eval x = 2 * (x + 1) ^ dParameters := by
    simp [qParameters, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
  rw [hEval]
  dsimp [TParameters, SParameters, x]
  have hx : (encData z).length ≤ x := by dsimp [x]; omega
  have hpow : ((encData z).length + 1) ^ dParameters ≤ (x + 1) ^ dParameters :=
    Nat.pow_le_pow_left (by omega) dParameters
  have hpow' : ((encData z).length + 1) ^ dParameters ≤
      (shadowBob_trans_core_assemble_charge z +
        (encData z).length + 1) ^ dParameters := by
    simpa [x] using hpow
  omega

/-- The derived binary scalars of the shadow-Bob controller: `msgL`, `M`, `padBit`, `padPairs`,
`lo = sA * sA + (sA + 1)` and `ℓ * keyL`. -/
private abbrev
shadowBob_trans_core_assemble_control_kernel_Derived
  :=
  ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))

/-- All derived scalars are encoded in binary. -/
private abbrev
shadowBob_trans_core_assemble_control_kernel_encDerived
  :=
  Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
    (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
      (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
        (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
          (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat Cslib.Encoding.encNat))))

/-- The derived scalars `(msgL, M, padBit, padPairs, lo, ℓ * keyL)` of a controller input. -/
private def
shadowBob_trans_core_assemble_control_kernel_derived
    (p : shadowBob_trans_core_Data ×
      shadowBob_trans_core_assemble_control_Params) :
    shadowBob_trans_core_assemble_control_kernel_Derived :=
  let C_N := p.2.1
  let sA := p.2.2.1
  let sB := p.2.2.2.1
  let msgL := p.2.2.2.2.1
  let keyL := p.2.2.2.2.2
  let n := p.1.1.2.1.nBin
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  (msgL, (M, (padBit, (padPairs, (sA * sA + (sA + 1), ℓ * keyL)))))

/--
The derived binary scalars are computed in polynomial time by binary arithmetic on the supplied
scalars (`C_N` in binary, `sA, sB, msgL, keyL` in unary) and the binary length `n` of the state.
-/
private theorem
shadowBob_trans_core_assemble_control_kernel_derivedInput :
    Turing.MultiTapeTM.ComputableInPolyTime
      shadowBob_trans_core_assemble_control_kernel_derived
      shadowBob_trans_core_assemble_control_encControlInput
      shadowBob_trans_core_assemble_control_kernel_encDerived := by
  let encIn :=
    shadowBob_trans_core_assemble_control_encControlInput
  have hCN : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_Params =>
        p.2.1) encIn Cslib.Encoding.encNat := by
    dsimp [encIn]
    fun_prop
  have hsA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_Params =>
        p.2.2.1) encIn Turing.MultiTapeTM.encUnary := by
    dsimp [encIn]
    fun_prop
  have hsB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_Params =>
        p.2.2.2.1) encIn Turing.MultiTapeTM.encUnary := by
    dsimp [encIn]
    fun_prop
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_Params =>
        p.2.2.2.2.1) encIn Turing.MultiTapeTM.encUnary := by
    dsimp [encIn]
    fun_prop
  have hkey : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_Params =>
        p.2.2.2.2.2) encIn Turing.MultiTapeTM.encUnary := by
    dsimp [encIn]
    fun_prop
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_Params =>
        p.1.1.2.1.nBin) encIn Cslib.Encoding.encNat := by
    dsimp [encIn]
    fun_prop
  let sABin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hsA
  let sBBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hsB
  let msgBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hmsg
  let keyBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hkey
  let nSizeBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp hn)
  let cPlus3 := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' hCN
    (Turing.MultiTapeTM.ComputableInPolyTime.const 3)
  let ell := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' cPlus3 nSizeBin
  let sASq := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' sABin sABin
  let sAPlus1 := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sABin
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  let lenAHead := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sASq sAPlus1
  let ellKey := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' ell keyBin
  let lenA := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' lenAHead ellKey
  let sBSq := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' sBBin sBBin
  let sBPlus1 := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sBBin
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  let lenB := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sBSq sBPlus1
  let M := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_le' lenA lenB) lenB lenA
  let nMinusMsg := Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' hn msgBin
  let padBit := Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' nMinusMsg
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  let nMinusMsgBit := Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' nMinusMsg padBit
  let half := Turing.MultiTapeTM.ComputableInPolyTime.binary_div' nMinusMsgBit
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  let padPairs := Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' half M
  have hOut := msgBin.prod (M.prod (padBit.prod (padPairs.prod (lenAHead.prod ellKey))))
  exact hOut.of_enc_eq
    (g := shadowBob_trans_core_assemble_control_kernel_derived)
    (fun _ => rfl)

/-- The controller context: the normalized state `s₂`, the counter after the optional count of the
current event, the selected step result and the selected replay trace. -/
private abbrev shadowBob_trans_core_assemble_control_kernel_Ctx :=
  ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))

/-- The encoding of the controller context (the counter in binary). -/
private abbrev shadowBob_trans_core_assemble_control_kernel_encCtx :=
  Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct)))

/--
From the data and the derived binary scalars `(msgL, M, padBit, padPairs, lo, ℓ * keyL)`, compute
the phase advances `s₁, s₂` (binary comparisons with `M` and `padPairs`, resets of the unary phase
and binary counter), the counted flag of the current event, the counter after counting it, and the
step result and replay trace selected by the counted flag.
-/
private theorem shadowBob_trans_core_assemble_control_kernel_prepareContext :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        let inp := q.1.1
        let s := inp.2.1
        let ev := inp.2.2
        let stepEv := q.1.2.1
        let stepNone := q.1.2.2.1
        let replayEv := q.1.2.2.2.1
        let replayNone := q.1.2.2.2.2
        let msgL := q.2.1
        let M := q.2.2.1
        let padPairs := q.2.2.2.2.1
        let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
        let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
        let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
        let ctr := if counted then s₂.ctr + 1 else s₂.ctr
        let stepResult := if counted then stepEv else stepNone
        let replayResult := if counted then replayEv else replayNone
        (s₂, (ctr, (stepResult, replayResult))))
      (Turing.MultiTapeTM.encProd
        shadowBob_trans_core_encData
        shadowBob_trans_core_assemble_control_kernel_encDerived)
      shadowBob_trans_core_assemble_control_kernel_encCtx := by
  let encQ := Turing.MultiTapeTM.encProd
    shadowBob_trans_core_encData
    shadowBob_trans_core_assemble_control_kernel_encDerived
  have hAdvance : ∀ (s : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_kernel_Derived →
        ShadowState)
      (bound : shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_kernel_Derived → ℕ)
      (ph ph' : ℕ),
      Turing.MultiTapeTM.ComputableInPolyTime s encQ encShadowState →
      Turing.MultiTapeTM.ComputableInPolyTime bound encQ Cslib.Encoding.encNat →
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun q => if (s q).phase = ph ∧ bound q ≤ (s q).ctr then
          ({ s q with phase := ph', ctr := 0 } : ShadowState) else s q) encQ encShadowState := by
    intro s bound ph ph' hs hb
    have hphase : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (s q).phase) encQ
        Turing.MultiTapeTM.encUnary := by
      fun_prop
    have hctr : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (s q).ctr) encQ
        Cslib.Encoding.encNat := by
      fun_prop
    have hreset : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q => ({ s q with phase := ph', ctr := 0 } : ShadowState)) encQ encShadowState := by
      fun_prop
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite_decide
      (Turing.MultiTapeTM.ComputableInPolyTime.decide_and
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hphase
          (Turing.MultiTapeTM.ComputableInPolyTime.const ph))
        (Turing.MultiTapeTM.ComputableInPolyTime.binary_le' hb hctr))
      hreset hs
  have hs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.1.1.2.1) encQ encShadowState := by
    dsimp [encQ]
    fun_prop
  have hM : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.2.2.1) encQ Cslib.Encoding.encNat := by
    dsimp [encQ]
    fun_prop
  have hPP : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.2.2.2.2.1) encQ Cslib.Encoding.encNat := by
    dsimp [encQ]
    fun_prop
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.2.1) encQ Cslib.Encoding.encNat := by
    dsimp [encQ]
    fun_prop
  have hev : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.1.1.2.2) encQ (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
    dsimp [encQ]
    fun_prop
  have hStepEv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.1.2.1) encQ (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    dsimp [encQ]
    fun_prop
  have hStepNone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.1.2.2.1) encQ (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    dsimp [encQ]
    fun_prop
  have hReplayEv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.1.2.2.2.1) encQ (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encQ]
    fun_prop
  have hReplayNone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived =>
        q.1.2.2.2.2) encQ (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encQ]
    fun_prop
  have hs₁ := hAdvance _ _ 0 1 hs hM
  have hs₂ := hAdvance _ _ 1 2 hs₁ hPP
  have hctrProj : Turing.MultiTapeTM.ComputableInPolyTime (fun s : ShadowState => s.ctr)
      encShadowState Cslib.Encoding.encNat := by
    fun_prop
  have hctr₂ := hctrProj.comp hs₂
  have hcountedL := Turing.MultiTapeTM.ComputableInPolyTime.decide_and
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' hctr₂ hmsg)
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hctr₂
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0))
  have hcounted := Turing.MultiTapeTM.ComputableInPolyTime.bool_and' hcountedL
    (Turing.MultiTapeTM.ComputableInPolyTime.optionIsSome hev)
  have hctrOut := Turing.MultiTapeTM.ComputableInPolyTime.ite hcounted
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_add' hctr₂
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)) hctr₂
  have hstep := Turing.MultiTapeTM.ComputableInPolyTime.ite hcounted hStepEv hStepNone
  have hreplay := Turing.MultiTapeTM.ComputableInPolyTime.ite hcounted hReplayEv hReplayNone
  have hOut := hs₂.prod (hctrOut.prod (hstep.prod hreplay))
  exact hOut.of_enc_eq (fun _ => rfl)

/--
The phase-0 branch: increment the binary counter `j = s₂.ctr`, append the current event bit
(`ev.getD false`) to `masksBuf` exactly when `lo ≤ j < lo + ℓ * keyL`, and send the own-block
bit `ownBlock.getD j false` (the binary index `j` may exceed the block length).
-/
private theorem shadowBob_trans_core_assemble_control_kernel_phase0 :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        let ev := z.1.1.1.2.2
        let lo := z.1.2.2.2.2.2.1
        let ellKey := z.1.2.2.2.2.2.2
        let s₂ := z.2.1
        let j := s₂.ctr
        let buf := if lo ≤ j ∧ j < lo + ellKey then s₂.masksBuf ++ [ev.getD false]
          else s₂.masksBuf
        (({ s₂ with ctr := j + 1, masksBuf := buf } : ShadowState),
          ((PartyAct.send (s₂.ownBlock.getD j false) : PartyAct), false)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          shadowBob_trans_core_assemble_control_kernel_encDerived)
        shadowBob_trans_core_assemble_control_kernel_encCtx)
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  let encWork := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd
      shadowBob_trans_core_encData
      shadowBob_trans_core_assemble_control_kernel_encDerived)
    shadowBob_trans_core_assemble_control_kernel_encCtx
  have hState : ∀ buf : (shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_kernel_Derived) ×
        shadowBob_trans_core_assemble_control_kernel_Ctx →
        List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime buf encWork Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (shadowBob_trans_core_Data ×
            shadowBob_trans_core_assemble_control_kernel_Derived) ×
            shadowBob_trans_core_assemble_control_kernel_Ctx =>
          ({ z.2.1 with ctr := z.2.1.ctr + 1, masksBuf := buf z } : ShadowState))
        encWork encShadowState := by
    intro buf hbuf
    dsimp [encWork]
    fun_prop
  have hj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.1.ctr) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hlo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.1.2.2.2.2.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hek : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.1.2.2.2.2.2.2) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hev : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.1.1.1.2.2) encWork (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
    dsimp [encWork]
    fun_prop
  have hmasks : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.1.masksBuf) encWork Turing.MultiTapeTM.encBits := by
    dsimp [encWork]
    fun_prop
  have hblock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.1.ownBlock) encWork Turing.MultiTapeTM.encBits := by
    dsimp [encWork]
    fun_prop
  have hevBit := Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hev
    (Turing.MultiTapeTM.ComputableInPolyTime.const false)
  have hsingle := Turing.MultiTapeTM.ComputableInPolyTime.bitsCons hevBit
    (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool))
  have happ := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hmasks hsingle
  have hcond := Turing.MultiTapeTM.ComputableInPolyTime.decide_and
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_le' hlo hj)
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' hj
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_add' hlo hek))
  have hbuf := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hcond happ hmasks
  have hlen := (Turing.MultiTapeTM.ComputableInPolyTime.length Turing.MultiTapeTM.encBool).comp
    hblock
  have hidx := Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hlen hj
  have hget := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hblock hidx false
  have hgetEq : ∀ (l : List Bool) (j : ℕ), l.getD j false = l.getD (min l.length j) false := by
    intro l j
    rcases le_total l.length j with h | h
    · rw [min_eq_left h]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    · rw [min_eq_right h]
  have hbit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.1.ownBlock.getD z.2.1.ctr false) encWork Turing.MultiTapeTM.encBool :=
    hget.of_enc_eq (fun z => congrArg (fun b : Bool => Turing.MultiTapeTM.encBool b)
      (hgetEq z.2.1.ownBlock z.2.1.ctr))
  have hsend := computableInPolyTime_partyActSend hbit
  have hOut := (hState _ hbuf).prod
    (hsend.prod (Turing.MultiTapeTM.ComputableInPolyTime.const
      (encOut := Turing.MultiTapeTM.encBool) false))
  exact hOut.of_enc_eq (fun _ => rfl)

/--
The phase-1 branch: increment the binary counter and send a padding `0`.
-/
private theorem shadowBob_trans_core_assemble_control_kernel_phase1 :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        let s₂ := z.2.1
        (({ s₂ with ctr := s₂.ctr + 1 } : ShadowState), ((PartyAct.send false : PartyAct), false)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          shadowBob_trans_core_assemble_control_kernel_encDerived)
        shadowBob_trans_core_assemble_control_kernel_encCtx)
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  fun_prop

/--
The phase-2 branch: dispatch on the counter `ctr` against `msgL` and its parity, forward the
selected step result (case analysis on its action), or finish with the first halt output of the
selected replay trace (storing it and sending a `0` when `padBit = 1`), or of `replayNone`.
-/
private theorem shadowBob_trans_core_assemble_control_kernel_phase2 :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        let replayNone := z.1.1.2.2.2.2
        let msgL := z.1.2.1
        let padBit := z.1.2.2.2.1
        let s₂ := z.2.1
        let ctr := z.2.2.1
        let stepResult := z.2.2.2.1
        let replayResult := z.2.2.2.2
        if ctr < msgL ∧ ctr % 2 = 1 then
          match stepResult.2 with
          | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b', false))
          | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt k, true))
          | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
        else if ctr = msgL ∧ msgL % 2 = 1 then
          let k := (replayResult.findSome? PartyAct.haltOut?).getD []
          if padBit = 1 then
            ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
          else ({ s₂ with ctr := ctr }, (.halt k, true))
        else
          let k := (replayNone.findSome? PartyAct.haltOut?).getD []
          ({ s₂ with ctr := ctr }, (.halt k, true)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          shadowBob_trans_core_assemble_control_kernel_encDerived)
        shadowBob_trans_core_assemble_control_kernel_encCtx)
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  let encWork := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd
      shadowBob_trans_core_encData
      shadowBob_trans_core_assemble_control_kernel_encDerived)
    shadowBob_trans_core_assemble_control_kernel_encCtx
  have hctr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.1.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hpad : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.1.2.2.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hact : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.2.2.1.2) encWork encPartyAct := by
    dsimp [encWork]
    fun_prop
  have hReplayRes : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.2.2.2) encWork (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encWork]
    fun_prop
  have hReplayNone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.1.1.2.2.2.2) encWork (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encWork]
    fun_prop
  have hSendState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx) × Bool =>
        ({ p.1.2.1 with ctr := p.1.2.2.1 + 1, innerPs := p.1.2.2.2.1.1 } : ShadowState))
      (Turing.MultiTapeTM.encProd encWork Turing.MultiTapeTM.encBool) encShadowState := by
    dsimp [encWork]
    fun_prop
  have hSend := hSendState.prod
    ((computableInPolyTime_partyActSend
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encWork Turing.MultiTapeTM.encBool)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) false))
  have hHaltState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx) ×
          List Bool =>
        ({ p.1.2.1 with ctr := p.1.2.2.1, innerPs := p.1.2.2.2.1.1 } : ShadowState))
      (Turing.MultiTapeTM.encProd encWork Turing.MultiTapeTM.encBits) encShadowState := by
    dsimp [encWork]
    fun_prop
  have hHalt := hHaltState.prod
    ((computableInPolyTime_partyActHalt
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encWork Turing.MultiTapeTM.encBits)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) true))
  have hStuckState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        ({ z.2.1 with ctr := z.2.2.1, innerPs := z.2.2.2.1.1 } : ShadowState)) encWork
            encShadowState := by
    dsimp [encWork]
    fun_prop
  have hStuck := hStuckState.prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const
      (encOut := Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
      ((PartyAct.halt [] : PartyAct), false))
  have hElim := computableInPolyTime_partyActElim hact hSend hHalt hStuck
  have hCtrState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        ({ z.2.1 with ctr := z.2.2.1 } : ShadowState)) encWork encShadowState := by
    dsimp [encWork]
    fun_prop
  have hk1 := computableInPolyTime_firstHalt.comp hReplayRes
  have hk2 := computableInPolyTime_firstHalt.comp hReplayNone
  have hPadState : ∀ k : (shadowBob_trans_core_Data ×
        shadowBob_trans_core_assemble_control_kernel_Derived) ×
        shadowBob_trans_core_assemble_control_kernel_Ctx →
        List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime k encWork Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (shadowBob_trans_core_Data ×
            shadowBob_trans_core_assemble_control_kernel_Derived) ×
            shadowBob_trans_core_assemble_control_kernel_Ctx =>
          ({ z.2.1 with phase := 3, ctr := z.2.2.1, innerOut := some (k z) } : ShadowState))
        encWork encShadowState := by
    intro k hk
    dsimp [encWork]
    fun_prop
  have hBranchPad := (hPadState _ hk1).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const
      (encOut := Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
      ((PartyAct.send false : PartyAct), false))
  have hBranchNoPad := hCtrState.prod ((computableInPolyTime_partyActHalt hk1).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) true))
  have hBranchElse := hCtrState.prod ((computableInPolyTime_partyActHalt hk2).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) true))
  have hc1 := Turing.MultiTapeTM.ComputableInPolyTime.decide_and
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' hctr hmsg)
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hctr
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hc2 := Turing.MultiTapeTM.ComputableInPolyTime.decide_and
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hctr hmsg)
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hmsg
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hc3 := Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hpad
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hAll := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc1 hElim
    (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc2
      (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc3 hBranchPad hBranchNoPad)
      hBranchElse)
  exact hAll.of_enc_eq (fun _ => rfl)

/--
In the phases beyond `2`, keep the state and finish with the stored inner output.
-/
private theorem shadowBob_trans_core_assemble_control_kernel_otherPhase :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        let s₂ := z.2.1
        (s₂, ((PartyAct.halt (s₂.innerOut.getD []) : PartyAct), true)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          shadowBob_trans_core_assemble_control_kernel_encDerived)
        shadowBob_trans_core_assemble_control_kernel_encCtx)
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  fun_prop

/--
The finite phase controller, mask append, replay selection and raw-key finish logic run in
polynomial resources once their scalar protocol parameters have been supplied.
-/
private theorem shadowBob_trans_core_assemble_control_kernel :
    ∃ (qKernel : Polynomial ℕ),
      ∃ TKernel SKernel,
        Turing.MultiTapeTM.ComputableInOWithOutput
          shadowBob_trans_core_assemble_control_core
          shadowBob_trans_core_assemble_control_encControlInput
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
          TKernel SKernel ∧
        ∀ p, TKernel p + SKernel p ≤
          qKernel.eval
            (shadowBob_trans_core_assemble_control_encControlInput p).length := by
  let encData := shadowBob_trans_core_encData
  let encParams :=
    shadowBob_trans_core_assemble_control_encParams
  let encIn :=
    shadowBob_trans_core_assemble_control_encControlInput
  let encDerived :=
    shadowBob_trans_core_assemble_control_kernel_encDerived
  let encCtx :=
    shadowBob_trans_core_assemble_control_kernel_encCtx
  let encQ := Turing.MultiTapeTM.encProd encData encDerived
  let encWork := Turing.MultiTapeTM.encProd encQ encCtx
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  have hQ := (Turing.MultiTapeTM.ComputableInPolyTime.fst encData encParams).prod
    shadowBob_trans_core_assemble_control_kernel_derivedInput
  have hPack := (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := encQ)).prod
    shadowBob_trans_core_assemble_control_kernel_prepareContext
  have hPhase : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (shadowBob_trans_core_Data ×
          shadowBob_trans_core_assemble_control_kernel_Derived) ×
          shadowBob_trans_core_assemble_control_kernel_Ctx =>
        z.2.1.phase) encWork Turing.MultiTapeTM.encUnary := by
    dsimp [encWork, encQ, encData, encDerived, encCtx]
    fun_prop
  have hTest0 := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hPhase
    (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have hTest1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hPhase
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hTest2 := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hPhase
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have h23 := hTest2.ite_decide
    shadowBob_trans_core_assemble_control_kernel_phase2
    shadowBob_trans_core_assemble_control_kernel_otherPhase
  have h123 := hTest1.ite_decide
    shadowBob_trans_core_assemble_control_kernel_phase1
    h23
  have h0123 := hTest0.ite_decide
    shadowBob_trans_core_assemble_control_kernel_phase0
    h123
  have hAll := h0123.comp (hPack.comp hQ)
  have hCore : Turing.MultiTapeTM.ComputableInPolyTime
      shadowBob_trans_core_assemble_control_core
      encIn encOut := by
    apply hAll.of_enc_eq
    intro p
    rfl
  obtain ⟨d, _, hDegree⟩ := hCore.exists_degree
  refine ⟨Polynomial.C 2 * (Polynomial.X + 1) ^ d, _, _, hDegree.inO, ?_⟩
  intro p
  have hEval : (Polynomial.C 2 * (Polynomial.X + 1) ^ d : Polynomial ℕ).eval (encIn p).length =
      2 * ((encIn p).length + 1) ^ d := by
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow]
  change ((encIn p).length + 1) ^ d + ((encIn p).length + 1) ^ d ≤
    (Polynomial.C 2 * (Polynomial.X + 1) ^ d : Polynomial ℕ).eval (encIn p).length
  rw [hEval]
  omega

/--
Factoring the raw controller through the explicit scalar-parameter package is definitionally
    exact.
-/
private theorem shadowBob_trans_core_assemble_control_factorization
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ z,
      shadowBob_trans_core_assemble_raw P D_P C_P z =
        shadowBob_trans_core_assemble_control_core
          (z, shadowBob_trans_core_assemble_control_parameters P z) := by
  intro z
  rfl

/--
Compile the phase
controller, mask collection, replay choices, and raw-key finish branches. The controller's
resources are polynomial in the charged input fields and the complete supplied-result encoding.
-/
private theorem
    shadowBob_trans_core_assemble_control
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qControl : Polynomial ℕ),
      ∃ TControl SControl, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowBob_trans_core_assemble_raw
          P D_P C_P)
        shadowBob_trans_core_encData
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        TControl SControl ∧
      ∀ z, TControl z + SControl z ≤
        qControl.eval
          (shadowBob_trans_core_assemble_charge z +
            (shadowBob_trans_core_encData z).length) := by
  obtain ⟨qParameters, TParameters, SParameters, hParameters, hParametersBound⟩ :=
    shadowBob_trans_core_assemble_control_parametersOfInput
      hP
  obtain ⟨qKernel, TKernel, SKernel, hKernel, hKernelBound⟩ :=
    shadowBob_trans_core_assemble_control_kernel
  let encData := shadowBob_trans_core_encData
  let encParams := shadowBob_trans_core_assemble_control_encParams
  let encControlInput := shadowBob_trans_core_assemble_control_encControlInput
  let params := shadowBob_trans_core_assemble_control_parameters P
  let raw := shadowBob_trans_core_assemble_raw P
      D_P C_P
  let core :=
      shadowBob_trans_core_assemble_control_core
  let TPrep : _ → ℕ := fun z => (encData z).length + TParameters z
  let SPrep : _ → ℕ := fun z => (encData z).length + SParameters z
  let TControl : _ → ℕ := fun z => TPrep z + TKernel (z, params z)
  let SControl : _ → ℕ := fun z => SPrep z + SKernel (z, params z)
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z => (z, params z)) encData encControlInput
      TPrep SPrep := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := encData)).prod hParameters
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (core ∘ fun z => (z, params z))
      encData
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
      TControl SControl := by
    simpa [Function.comp_def, TControl, SControl, TPrep, SPrep, core, params, encData,
      encControlInput] using
      hKernel.comp hPair
  have hEq : core ∘ (fun z => (z, params z)) = raw := by
    funext z
    exact (shadowBob_trans_core_assemble_control_factorization
      D_P C_P z).symm
  rw [hEq] at hComp
  obtain ⟨cPair, hLenPair⟩ := hPair.length_le
  let qPair := Polynomial.C 2 * Polynomial.X + qParameters
  let qArg := Polynomial.C cPair * (qPair + 1)
  let qControl := qPair + qKernel.comp qArg
  refine ⟨qControl, TControl, SControl, hComp, ?_⟩
  intro z
  let x := shadowBob_trans_core_assemble_charge z +
    (encData z).length
  let mid := (z, params z)
  have hParametersAt : TParameters z + SParameters z ≤ qParameters.eval x := by
    simpa [x, encData] using hParametersBound z
  have hData : (encData z).length ≤ x := by dsimp [x]; omega
  have hEval : qPair.eval x = 2 * x + qParameters.eval x := by
    simp [qPair, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X]
  have hPrepTotal : TPrep z + SPrep z ≤ qPair.eval x := by
    rw [hEval]
    dsimp [TPrep, SPrep]
    omega
  have hPairAt : TControl z + SControl z ≤
      qPair.eval x + TKernel mid + SKernel mid := by
    dsimp [TControl, SControl, mid]
    omega
  have hSpacePair : SPrep z ≤ qPair.eval x := by
    have := hParametersAt
    omega
  have hArgEval : qArg.eval x = cPair * (qPair.eval x + 1) := by
    simp [qArg, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one]
  have hMidBound : (encControlInput mid).length ≤ qArg.eval x := by
    rw [hArgEval]
    calc
      _ ≤ cPair * (SPrep z + 1) := by
        simpa [mid, SPrep, encControlInput, encData] using hLenPair z
      _ ≤ cPair * (qPair.eval x + 1) := Nat.mul_le_mul_left cPair (by omega)
  have hKernelAt : TKernel mid + SKernel mid ≤
      (qKernel.comp qArg).eval x := by
    rw [Polynomial.eval_comp]
    exact (hKernelBound mid).trans (Polynomial.monotone_eval qKernel hMidBound)
  have hEval : qControl.eval x = qPair.eval x + (qKernel.comp qArg).eval x := by
    simp [qControl, Polynomial.eval_add]
  calc
    _ ≤ qPair.eval x + (qKernel.comp qArg).eval x := by omega
    _ = qControl.eval x := hEval.symm

/--
Build the
Goldreich-Levin output from a selected raw key and Bob's stored mask buffer. Its cost is
polynomial in the charged activation input and the complete supplied-result encoding.
-/
private def
    shadowBob_trans_core_assemble_glue_rows
    (P : Cslib.Crypto.MachineProtocol)
    (p : shadowBob_trans_core_Data ×
      (ShadowState × (PartyAct × Bool))) : List (List Bool) :=
  let z := p.1
  let w := z.1.1
  let s := z.1.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let C_N := dc.1.foldr Nat.bit 0
  Cslib.BitString.listRows ((C_N + 3) * s.nBin.size) (P.keyLen s.κ) s.masksBuf

private def shadowBob_trans_core_assemble_glue_rows_parse
    (p : shadowBob_trans_core_Data ×
      (ShadowState × (PartyAct × Bool))) : ℕ × ShadowState :=
  let z := p.1
  let w := z.1.1
  let s := z.1.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  (dc.1.foldr Nat.bit 0, s)

private def shadowBob_trans_core_assemble_glue_rows_fromParsed
    (P : Cslib.Crypto.MachineProtocol)
    (p : ℕ × ShadowState) : List (List Bool) :=
  Cslib.BitString.listRows ((p.1 + 3) * p.2.nBin.size) (P.keyLen p.2.κ) p.2.masksBuf

/--
Decode the threshold into a unary field alongside the shadow state, paying for the possibly large
unary threshold in the stated charge.
-/
private theorem shadowBob_trans_core_assemble_glue_rows_parseProof :
    ∃ (qParse : Polynomial ℕ),
      ∃ TParse SParse, Turing.MultiTapeTM.ComputableInOWithOutput
        shadowBob_trans_core_assemble_glue_rows_parse
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encShadowState)
        TParse SParse ∧
      ∀ p, TParse p + SParse p ≤ qParse.eval
        (shadowBob_trans_core_assemble_charge p.1 +
          (Turing.MultiTapeTM.encProd
            shadowBob_trans_core_encData
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length) := by
  let encData := shadowBob_trans_core_encData
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encInput := Turing.MultiTapeTM.encProd encData encOut
  let encBinary := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat encShadowState
  let encParsed := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encShadowState
  let α := shadowBob_trans_core_Data ×
    (ShadowState × (PartyAct × Bool))
  let w : α → List Bool := fun p => p.1.1.1
  let state : α → ShadowState := fun p => p.1.1.2.1
  let d₁ : α → List Bool × List Bool := fun p => decodeSelfDelimiting (w p)
  let d₂ : α → List Bool × List Bool := fun p => decodeSelfDelimiting (d₁ p).2
  let parseBin : α → ℕ × ShadowState := fun p => (Turing.MultiTapeTM.ofBits ((d₂ p).1), state p)
  let parse :=
    shadowBob_trans_core_assemble_glue_rows_parse
  have hW : Turing.MultiTapeTM.ComputableInPolyTime w encInput Turing.MultiTapeTM.encBits := by
    fun_prop
  have hState : Turing.MultiTapeTM.ComputableInPolyTime state encInput encShadowState := by
    fun_prop
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_decodeSelfDelimiting
  have hD₁ : Turing.MultiTapeTM.ComputableInPolyTime d₁ encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [d₁, Function.comp_def] using hDecode.comp hW
  have hD₂ : Turing.MultiTapeTM.ComputableInPolyTime d₂ encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [d₂, Function.comp_def] using hDecode.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₁)
  have hCBits : Turing.MultiTapeTM.ComputableInPolyTime (fun p => (d₂ p).1)
      encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => Turing.MultiTapeTM.ofBits ((d₂ p).1)) encInput Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hCBits
  have hBinary : Turing.MultiTapeTM.ComputableInPolyTime parseBin encInput encBinary := by
    simpa [parseBin, encBinary] using hValue.prod hState
  have hParseEq (p : α) : parse p = parseBin p := by
    rfl
  have hParsePoly : Turing.MultiTapeTM.ComputableInPolyTime parse encInput encBinary := by
    apply hBinary.of_enc_eq
    intro p
    exact congrArg encBinary (hParseEq p).symm
  obtain ⟨dBin, _, hBinDegree⟩ := hParsePoly.exists_degree
  have hBinO := hBinDegree.inO
  obtain ⟨cBin, hBinLength⟩ := hBinO.length_le
  let binCost : _ → ℕ := fun p => ((encInput p).length + 1) ^ dBin
  let convCost : ℕ × ShadowState → ℕ := fun z =>
    ((encBinary z).length + z.1) + (encBinary z).length
  let TParse : _ → ℕ := fun p => binCost p + convCost (parse p)
  let SParse : _ → ℕ := fun p => binCost p + convCost (parse p)
  have hFirstBin : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × ShadowState => z.1) encBinary Turing.MultiTapeTM.encNat
      (fun z => (encBinary z).length) (fun z => (encBinary z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fst Turing.MultiTapeTM.encNat encShadowState
  have hFirstUnary : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × ShadowState => z.1) encBinary Turing.MultiTapeTM.encUnary
      (fun z => (encBinary z).length + z.1) (fun z => (encBinary z).length + z.1) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hFirstBin
  have hTail : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × ShadowState => z.2) encBinary encShadowState
      (fun z => (encBinary z).length) (fun z => (encBinary z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.snd Turing.MultiTapeTM.encNat encShadowState
  have hConvert : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × ShadowState => z) encBinary encParsed convCost convCost := by
    have hPair := hFirstUnary.prod hTail
    exact hPair.of_enc_eq fun z => by cases z with | mk a b => rfl
  have hParseBinO : Turing.MultiTapeTM.ComputableInOWithOutput parse encInput encParsed
      TParse SParse := by
    simpa [TParse, SParse, binCost, convCost, Function.comp_def, Nat.add_assoc] using
      hConvert.comp hBinO
  have hParseCert : Turing.MultiTapeTM.ComputableInOWithOutput parse encInput encParsed
      TParse SParse := hParseBinO
  refine ⟨Polynomial.C (4 + 8 * cBin) * (Polynomial.X + 1) ^ (dBin + 1),
    TParse, SParse, hParseCert, ?_⟩
  intro p
  let x := shadowBob_trans_core_assemble_charge p.1 +
    (encInput p).length
  let z := parse p
  have hInput : (encInput p).length ≤ x := by dsimp [x]; omega
  have hThreshold : z.1 ≤ x := by
    dsimp [z, parse, w, d₁, d₂, state, x,
      shadowBob_trans_core_assemble_glue_rows_parse,
      shadowBob_trans_core_assemble_charge]
    omega
  have hPow : binCost p ≤ (x + 1) ^ dBin := by
    dsimp [binCost]
    exact Nat.pow_le_pow_left (by omega) dBin
  have hPowPlus : binCost p + 1 ≤ 2 * (x + 1) ^ (dBin + 1) := by
    have hBase : 1 ≤ (x + 1) ^ (dBin + 1) := Nat.one_le_pow _ _ (by omega)
    have hBin : binCost p ≤ (x + 1) ^ (dBin + 1) := by
      calc
        binCost p ≤ (x + 1) ^ dBin := hPow
        _ ≤ (x + 1) ^ (dBin + 1) := by
          exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hR : x ≤ (x + 1) ^ (dBin + 1) := by
    calc
      x ≤ x + 1 := Nat.le_succ x
      _ = (x + 1) ^ 1 := by simp
      _ ≤ (x + 1) ^ (dBin + 1) := by
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hOut : (encBinary z).length ≤ cBin * (binCost p + 1) := by
    simpa [z, binCost] using hBinLength p
  have hConv : convCost z ≤ x + 2 * (cBin * (binCost p + 1)) := by
    dsimp [convCost]
    have hNat : z.1 ≤ x := hThreshold
    omega
  have hConv' : convCost z ≤ x + 4 * cBin * (x + 1) ^ (dBin + 1) := by
    calc
      convCost z ≤ x + 2 * (cBin * (binCost p + 1)) := hConv
      _ ≤ x + 2 * (cBin * (2 * (x + 1) ^ (dBin + 1))) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_left cBin hPowPlus)) x
      _ = x + 4 * cBin * (x + 1) ^ (dBin + 1) := by ring
  have hBound : TParse p + SParse p ≤
      (4 + 8 * cBin) * (x + 1) ^ (dBin + 1) := by
    have hBinBound : binCost p ≤ (x + 1) ^ (dBin + 1) := by
      calc
        binCost p ≤ (x + 1) ^ dBin := hPow
        _ ≤ (x + 1) ^ (dBin + 1) := by
          exact Nat.pow_le_pow_right (by omega) (by omega)
    have hConvBound : convCost (parse p) ≤
        (1 + 4 * cBin) * (x + 1) ^ (dBin + 1) := by
      calc
        convCost (parse p) ≤ x + 4 * cBin * (x + 1) ^ (dBin + 1) := by
          simpa [z] using hConv'
        _ ≤ (x + 1) ^ (dBin + 1) + 4 * cBin * (x + 1) ^ (dBin + 1) :=
          Nat.add_le_add_right hR _
        _ = (1 + 4 * cBin) * (x + 1) ^ (dBin + 1) := by ring
    calc
      TParse p + SParse p = 2 * (binCost p + convCost (parse p)) := by
        dsimp [TParse, SParse]
        omega
      _ ≤ 2 * ((x + 1) ^ (dBin + 1) +
          (1 + 4 * cBin) * (x + 1) ^ (dBin + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add hBinBound hConvBound)
      _ = (4 + 8 * cBin) * (x + 1) ^ (dBin + 1) := by ring
  have hEval : (Polynomial.C (4 + 8 * cBin) * (Polynomial.X + 1) ^ (dBin + 1)).eval x =
      (4 + 8 * cBin) * (x + 1) ^ (dBin + 1) := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc
    TParse p + SParse p ≤ (4 + 8 * cBin) * (x + 1) ^ (dBin + 1) := hBound
    _ = (Polynomial.C (4 + 8 * cBin) * (Polynomial.X + 1) ^ (dBin + 1)).eval x := hEval.symm
    _ = _ := by rfl

/--
Compute Bob's key width and row count from the unary threshold and shadow state, then emit the
stored mask rows within a polynomial in the parsed encoding length.
-/
private theorem shadowBob_trans_core_assemble_glue_rows_fromParsedProof
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (qRows : Polynomial ℕ),
      ∃ TRows SRows, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowBob_trans_core_assemble_glue_rows_fromParsed
          P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encShadowState)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) TRows SRows ∧
      ∀ p, TRows p + SRows p ≤ qRows.eval
        ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encShadowState p).length) := by
  let encParsed := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encShadowState
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let parsed : ℕ × ShadowState → ℕ := fun p => p.1
  let state : ℕ × ShadowState → ShadowState := fun p => p.2
  let keyL : ℕ × ShadowState → ℕ := fun p => P.keyLen (state p).κ
  let rowCount : ℕ × ShadowState → ℕ := fun p => (parsed p + 3) * (state p).nBin.size
  let masks : ℕ × ShadowState → List Bool := fun p => (state p).masksBuf
  have hParsed : Turing.MultiTapeTM.ComputableInPolyTime parsed encParsed
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun p => (state p).κ) encParsed
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hKey : Turing.MultiTapeTM.ComputableInPolyTime keyL encParsed
      Turing.MultiTapeTM.encUnary :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_keyLen hP).comp hκ
  have hNBin : Turing.MultiTapeTM.ComputableInPolyTime (fun p => (state p).nBin)
      encParsed Turing.MultiTapeTM.encNat := by
    fun_prop
  have hNSize : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => (state p).nBin.size) encParsed Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp hNBin
  have hRows : Turing.MultiTapeTM.ComputableInPolyTime
      (shadowBob_trans_core_assemble_glue_rows_fromParsed
        P) encParsed encRows := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => Cslib.BitString.listRows (rowCount p) (keyL p) (masks p)) encParsed encRows
    have hRowCount : Turing.MultiTapeTM.ComputableInPolyTime rowCount encParsed
        Turing.MultiTapeTM.encUnary := by
      dsimp [rowCount, parsed, state]
      exact (hParsed.unary_add' (Turing.MultiTapeTM.ComputableInPolyTime.const 3)).unary_mul'
        hNSize
    have hMasks : Turing.MultiTapeTM.ComputableInPolyTime masks encParsed
        Turing.MultiTapeTM.encBits := by
      fun_prop
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsRowsWithInput hRowCount hKey hMasks
  obtain ⟨T, S, hT, hS, hComp⟩ := hRows.exists_computableInO
  obtain ⟨cT, dT, hTBound⟩ := hT.exists_le
  obtain ⟨cS, dS, hSBound⟩ := hS.exists_le
  let qRows := Polynomial.C cT * (Polynomial.X + 1) ^ dT +
    Polynomial.C cS * (Polynomial.X + 1) ^ dS
  refine ⟨qRows, T, S, hComp, ?_⟩
  intro p
  have hTime := hTBound p
  have hSpace := hSBound p
  calc
    T p + S p ≤ cT * ((encParsed p).length + 1) ^ dT +
        cS * ((encParsed p).length + 1) ^ dS := Nat.add_le_add hTime hSpace
    _ = qRows.eval ((encParsed p).length) := by
      simp [qRows, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]

/--
Construct Bob's Goldreich-Levin mask rows from the activation's decoded threshold and stored
mask buffer. The resource bound is polynomial in the charged activation measure and the complete
encoding of the supplied raw result.
-/
private theorem
    shadowBob_trans_core_assemble_glue_rowsAll
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (qRows : Polynomial ℕ),
      ∃ TRows SRows, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowBob_trans_core_assemble_glue_rows
          P)
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) TRows SRows ∧
      ∀ p, TRows p + SRows p ≤ qRows.eval
        (shadowBob_trans_core_assemble_charge p.1 +
          (Turing.MultiTapeTM.encProd
            shadowBob_trans_core_encData
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length) := by
  obtain ⟨qParse, TParse, SParse, hParse, hParseBound⟩ :=
    shadowBob_trans_core_assemble_glue_rows_parseProof
  obtain ⟨qRows, TRows, SRows, hRows, hRowsBound⟩ :=
    shadowBob_trans_core_assemble_glue_rows_fromParsedProof
      hP
  let encData := shadowBob_trans_core_encData
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encInput := Turing.MultiTapeTM.encProd encData encOut
  let encParsed := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encShadowState
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let parse :=
    shadowBob_trans_core_assemble_glue_rows_parse
  let rowsFromParsed :=
    shadowBob_trans_core_assemble_glue_rows_fromParsed P
  let rows :=
      shadowBob_trans_core_assemble_glue_rows P
  let T : _ → ℕ := fun p => TParse p + TRows (parse p)
  let S : _ → ℕ := fun p => SParse p + SRows (parse p)
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (rowsFromParsed ∘ parse)
      encInput encRows T S := by
    simpa [T, S, Function.comp_def, encInput, encParsed, encRows, parse, rowsFromParsed] using
      hRows.comp hParse
  have hEq : (fun p => rowsFromParsed (parse p)) = rows := by
    funext p
    simp [rowsFromParsed, parse, rows,
      shadowBob_trans_core_assemble_glue_rows_parse,
      shadowBob_trans_core_assemble_glue_rows_fromParsed,
      shadowBob_trans_core_assemble_glue_rows]
  have hCert : Turing.MultiTapeTM.ComputableInOWithOutput rows encInput encRows T S := by
    apply hComp.of_enc_eq
    intro p
    exact congrArg encRows (congrFun hEq p).symm
  obtain ⟨cParsed, hParsedLength⟩ := hParse.length_le
  let qArg : Polynomial ℕ := Polynomial.C cParsed * (qParse + 1)
  let qResult : Polynomial ℕ := qParse + qRows.comp qArg
  refine ⟨qResult, T, S, hCert, ?_⟩
  intro p
  let x := shadowBob_trans_core_assemble_charge p.1 +
    (encInput p).length
  let mid := parse p
  have hParseAt : TParse p + SParse p ≤ qParse.eval x := by
    exact hParseBound p
  have hSpace : SParse p ≤ qParse.eval x := by omega
  have hMidLength : (encParsed mid).length ≤ cParsed * (qParse.eval x + 1) := by
    calc
      _ ≤ cParsed * (SParse p + 1) := hParsedLength p
      _ ≤ cParsed * (qParse.eval x + 1) :=
        Nat.mul_le_mul_left cParsed (by omega)
  have hArgEval : qArg.eval x = cParsed * (qParse.eval x + 1) := by
    simp [qArg, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one]
  have hMidArg : (encParsed mid).length ≤ qArg.eval x := by
    rw [hArgEval]
    exact hMidLength
  have hRowsAt : TRows mid + SRows mid ≤ qRows.eval (encParsed mid).length := by
    simpa [mid, encParsed] using hRowsBound mid
  have hRows' : TRows mid + SRows mid ≤ (qRows.comp qArg).eval x := by
    rw [Polynomial.eval_comp]
    exact hRowsAt.trans (Polynomial.monotone_eval qRows hMidArg)
  have hRowsOnInput : TRows (parse p) + SRows (parse p) ≤
      (qRows.comp qArg).eval x := by
    simpa [mid] using hRows'
  have hEval : qResult.eval x = qParse.eval x + (qRows.comp qArg).eval x := by
    simp [qResult, Polynomial.eval_add]
  dsimp [T, S]
  calc
    TParse p + TRows (parse p) + (SParse p + SRows (parse p)) ≤
        qParse.eval x + (qRows.comp qArg).eval x := by omega
    _ = qResult.eval x := hEval.symm

private theorem
    shadowBob_trans_core_assemble_glueProof
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (qGlue : Polynomial ℕ),
      ∃ TGlue SGlue, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowBob_trans_core_assemble_glue P)
        (Turing.MultiTapeTM.encProd
          shadowBob_trans_core_encData
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        TGlue SGlue ∧
      ∀ p, TGlue p + SGlue p ≤
        qGlue.eval
          (shadowBob_trans_core_assemble_charge p.1 +
            (Turing.MultiTapeTM.encProd
              shadowBob_trans_core_encData
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
                    p).length) := by
  obtain ⟨qRows, TRows, SRows, hRows, hRowsBound⟩ :=
    shadowBob_trans_core_assemble_glue_rowsAll
      hP
  let encData := shadowBob_trans_core_encData
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encInput := Turing.MultiTapeTM.encProd encData encOut
  let rows :=
      shadowBob_trans_core_assemble_glue_rows P
  let apply := shadowAliceActGlueApply
  let pairRows := fun p : shadowBob_trans_core_Data ×
      (ShadowState × (PartyAct × Bool)) => (rows p, p.2)
  let TPair := fun p => TRows p + (encInput p).length
  let SPair := fun p => SRows p + (encInput p).length
  let qPair := qRows + Polynomial.C 2 * Polynomial.X
  have hSnd : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd encInput encOut
      (fun p => (encInput p).length) (fun p => (encInput p).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.snd encData encOut
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput pairRows encInput
      (Turing.MultiTapeTM.encProd encRows encOut) TPair SPair := by
    simpa [pairRows, TPair, SPair, rows, encInput, encData, encOut, encRows] using
      hRows.prod hSnd
  have hApply : Turing.MultiTapeTM.ComputableInPolyTime apply
      (Turing.MultiTapeTM.encProd encRows encOut) encOut := by
    simpa [apply, encRows, encOut] using
      shadowAliceActGlueApply_computableInPolyTime
  let measure := fun p : shadowBob_trans_core_Data ×
      (ShadowState × (PartyAct × Bool)) =>
    shadowBob_trans_core_assemble_charge p.1 +
      (encInput p).length
  have hPairBound : ∀ p, TPair p + SPair p ≤ qPair.eval (measure p) := by
    intro p
    have hRowsBoundAt : TRows p + SRows p ≤ qRows.eval (measure p) := by
      exact hRowsBound p
    have hInput : (encInput p).length ≤ measure p := by
      dsimp [measure]
      omega
    have hEval : qPair.eval (measure p) = qRows.eval (measure p) + 2 * measure p := by
      simp [qPair, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
    dsimp [TPair, SPair]
    rw [hEval]
    omega
  obtain ⟨qGlue, TGlue, SGlue, hComp, hBound⟩ :=
    computableInO_compose_computableInPolyTime
      hApply hPair (fun p => p) measure qPair hPairBound
  have hEq : apply ∘ pairRows =
      shadowBob_trans_core_assemble_glue P := by
    funext p
    rcases p with ⟨z, ⟨s, ⟨act, marked⟩⟩⟩
    cases act <;> cases marked <;>
      simp [apply, pairRows, rows,
        shadowAliceActGlueApply,
        shadowBob_trans_core_assemble_glue_rows,
        shadowBob_trans_core_assemble_glue]
  rw [hEq] at hComp
  refine ⟨qGlue, TGlue, SGlue, hComp, ?_⟩
  intro p
  change TGlue p + SGlue p ≤ qGlue.eval (measure p)
  exact hBound p

/-- The shared phase-controller body of the assembler, parametrised by the output map `G` applied
to the key in each finish action. -/
private def shadowBob_trans_core_assemble_factorization_core
    (G : List Bool → List Bool) (s₂ : ShadowState) (ev : Option Bool)
    (sA ℓ keyL msgL padBit ctr : ℕ) (stepResult : PartyState × PartyAct)
    (replayResult replayNone : List PartyAct) : ShadowState × (PartyAct × Bool) :=
  let finish : List Bool → PartyAct × Bool := fun k => (.halt (G k), true)
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf },
      (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 1 then
      match stepResult.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (replayResult.findSome? PartyAct.haltOut?).getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (replayNone.findSome? PartyAct.haltOut?).getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- Applying `G` inside the finish actions equals applying it afterwards to the raw result. -/
private theorem shadowBob_trans_core_assemble_factorization_core_eq
    (G : List Bool → List Bool) (s₂ : ShadowState) (ev : Option Bool)
    (sA ℓ keyL msgL padBit ctr : ℕ) (stepResult : PartyState × PartyAct)
    (replayResult replayNone : List PartyAct) :
    shadowBob_trans_core_assemble_factorization_core
        G s₂ ev sA ℓ keyL msgL padBit ctr stepResult replayResult replayNone =
      (match
        (shadowBob_trans_core_assemble_factorization_core
          (fun k => k) s₂ ev sA ℓ keyL msgL padBit ctr stepResult replayResult replayNone).2.1,
        (shadowBob_trans_core_assemble_factorization_core
          (fun k => k) s₂ ev sA ℓ keyL msgL padBit ctr stepResult replayResult replayNone).2.2 with
      | .halt k, true =>
          ((shadowBob_trans_core_assemble_factorization_core
            (fun k => k) s₂ ev sA ℓ keyL msgL padBit ctr stepResult replayResult replayNone).1,
            (.halt (G k), true))
      | _, _ =>
          (shadowBob_trans_core_assemble_factorization_core
            (fun k => k) s₂ ev sA ℓ keyL msgL padBit ctr stepResult replayResult replayNone)) := by
  unfold shadowBob_trans_core_assemble_factorization_core
  dsimp only
  by_cases h0 : s₂.phase = 0
  · simp [h0]
  by_cases h1 : s₂.phase = 1
  · simp [h1]
  by_cases h2 : s₂.phase = 2
  · simp only [h2, ite_true]
    by_cases c1 : ctr < msgL ∧ ctr % 2 = 1
    · simp only [c1]
      rcases stepResult with ⟨ps, act⟩
      cases act <;> simp
    · by_cases c2 : ctr = msgL ∧ msgL % 2 = 1
      · simp only [c2]
        by_cases hp : padBit = 1 <;> simp [hp]
      · simp [c1, c2]
  · simp [h0, h1, h2]

/--
The original
assembler is the raw controller followed by the deferred GL output.
-/
private theorem
    shadowBob_trans_core_assemble_factorization
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ z,
      shadowBob_trans_core_assemble P D_P C_P z =
        shadowBob_trans_core_assemble_glue P
          (z, shadowBob_trans_core_assemble_raw
            P D_P C_P z) := by
  intro z
  rcases z with ⟨inp, extra⟩
  rcases inp with ⟨w, s, ev⟩
  rcases extra with ⟨stepEv, stepNone, replayEv, replayNone⟩
  unfold shadowBob_trans_core_assemble
    shadowBob_trans_core_assemble_raw
    shadowBob_trans_core_assemble_glue
  dsimp only
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  exact shadowBob_trans_core_assemble_factorization_core_eq
    (fun k => Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL s.masksBuf))
    s₂ ev sA ℓ keyL msgL padBit ctr stepResult replayResult replayNone


private abbrev
    shadowBob_trans_core_innerProtocol_Par :=
  PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool)))

private abbrev
    shadowBob_trans_core_innerProtocol_EncPar :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd ePartyState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))

private abbrev
    shadowBob_trans_core_innerProtocol_ActPair :=
  (PartyState × PartyAct) × (PartyState × PartyAct)

private abbrev
    shadowBob_trans_core_innerProtocol_ReplayPair :=
  List PartyAct × List PartyAct

private abbrev
    shadowBob_trans_core_innerProtocol_RunData :=
  (PartyState × PartyAct) ×
    ((PartyState × PartyAct) × (List PartyAct × List PartyAct))

private abbrev
    shadowBob_trans_core_innerProtocol_EncRunData :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
    (Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct)))

private def
    shadowBob_trans_core_innerProtocol_parameters
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    shadowBob_trans_core_innerProtocol_Par :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let rest := dβ.2
  let κ := s.κ
  let sB := P.coinsB κ
  let b := (rest.drop (sB ^ 2)).take sB
  let T := κ ^ D_P + C_P
  (P.bob, (T, ((sdNat κ ++ b).map Turing.MultiTapeTM.Universal.eBit,
    (s.innerPs, ev))))

private def
    shadowBob_trans_core_innerProtocol_activations
    (p : shadowBob_trans_core_innerProtocol_Par) :
    shadowBob_trans_core_innerProtocol_ActPair :=
  let PB := p.1.toPartyStep p.2.2.1 p.2.1
  (PB.step p.2.2.2.1 p.2.2.2.2,
    PB.step p.2.2.2.1 none)

private def shadowBob_trans_core_innerProtocol_replays
    (p : shadowBob_trans_core_innerProtocol_Par) :
    shadowBob_trans_core_innerProtocol_ReplayPair :=
  let PB := p.1.toPartyStep p.2.2.1 p.2.1
  (PB.replay p.2.2.2.1 (p.2.2.2.2 :: List.replicate p.2.1 none),
    PB.replay p.2.2.2.1 (List.replicate (p.2.1 + 1) none))

private def
    shadowBob_trans_core_innerProtocol_innerRuns
    (p : shadowBob_trans_core_innerProtocol_Par) :
    shadowBob_trans_core_innerProtocol_RunData := by
  let a :=
      shadowBob_trans_core_innerProtocol_activations p
  let r := shadowBob_trans_core_innerProtocol_replays p
  exact (a.1, (a.2, r))

/--
Decode the
framed input, compute Bob's coin slice and unary activation budget, and package the generic
party-step parameters.
-/
private theorem shadowBob_trans_core_innerProtocol_parameterSetup
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (shadowBob_trans_core_innerProtocol_parameters P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      shadowBob_trans_core_innerProtocol_EncPar := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let κ : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => inp.2.1.κ
  let tailDecode : List Bool → List Bool := fun w => (decodeSelfDelimiting w).2
  let dβ : List Bool → List Bool × List Bool := fun w =>
    decodeSelfDelimiting (tailDecode (tailDecode (tailDecode (tailDecode w))))
  let rest : List Bool × (ShadowState × Option Bool) → List Bool := fun inp => dβ inp.1 |>.2
  let sB : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => P.coinsB (κ inp)
  let b : List Bool × (ShadowState × Option Bool) → List Bool := fun inp =>
    (rest inp).drop ((sB inp) ^ 2) |>.take (sB inp)
  let T : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => (κ inp) ^ D_P + C_P
  let x : List Bool × (ShadowState × Option Bool) → List ℕ := fun inp =>
    (sdNat (κ inp) ++ b inp).map Turing.MultiTapeTM.Universal.eBit
  have hW : Turing.MultiTapeTM.ComputableInPolyTime (fun inp : List Bool ×
      (ShadowState × Option Bool) => inp.1) encInput Turing.MultiTapeTM.encBits := by
    dsimp [encInput]
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime κ encInput Turing.MultiTapeTM.encUnary := by
    dsimp [κ, encInput]
    fun_prop
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_decodeSelfDelimiting
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime tailDecode
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa [tailDecode, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDecode
  have hTail4 := hTail.comp (hTail.comp (hTail.comp hTail))
  have hDβ : Turing.MultiTapeTM.ComputableInPolyTime (fun inp : List Bool ×
      (ShadowState × Option Bool) => dβ inp.1) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [dβ, Function.comp_def] using hDecode.comp (hTail4.comp hW)
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest encInput
      Turing.MultiTapeTM.encBits := by
    simpa [rest, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDβ
  have hsB : Turing.MultiTapeTM.ComputableInPolyTime sB encInput Turing.MultiTapeTM.encUnary := by
    simpa [sB, κ, Function.comp_def] using hP.2.2.comp hκ
  have hsBSq : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => (sB inp) ^ 2)
      encInput Turing.MultiTapeTM.encUnary := by
    simpa [pow_two, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsB
  have hDrop : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => (rest inp).drop ((sB inp) ^ 2))
      encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hsBSq
  have hb : Turing.MultiTapeTM.ComputableInPolyTime b encInput Turing.MultiTapeTM.encBits := by
    simpa [b, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hDrop hsB
  have hsd : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => sdNat (κ inp))
      encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using computableInPolyTime_sdNat_unary.comp hκ
  have hPrefix : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => sdNat (κ inp) ++ b inp)
      encInput Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hsd hb
  have hx : Turing.MultiTapeTM.ComputableInPolyTime x encInput
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    simpa [x, Function.comp_def] using
      Turing.MultiTapeTM.Universal.computableInPolyTime_map_eBit.comp hPrefix
  have hTpow : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => (κ inp) ^ D_P)
      encInput Turing.MultiTapeTM.encUnary := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D_P).comp hκ
  have hT : Turing.MultiTapeTM.ComputableInPolyTime T encInput Turing.MultiTapeTM.encUnary := by
    simpa [T, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hTpow
        (Turing.MultiTapeTM.ComputableInPolyTime.const C_P)
  have hPS : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => inp.2.1.innerPs)
      encInput ePartyState := by
    dsimp [encInput]
    fun_prop
  have hEv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => inp.2.2)
      encInput (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
    dsimp [encInput]
    fun_prop
  have hBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) =>
        (P.bob, (T inp, (x inp, (inp.2.1.innerPs, inp.2.2)))))
      encInput
          shadowBob_trans_core_innerProtocol_EncPar :=
          by
    dsimp [shadowBob_trans_core_innerProtocol_EncPar]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.const P.bob).prod
      (hT.prod (hx.prod (hPS.prod hEv)))
  apply hBody.of_enc_eq
  intro inp
  cases inp with
  | mk w se =>
    cases se with
    | mk s ev =>
      simp [shadowBob_trans_core_innerProtocol_parameters,
        tailDecode, dβ, rest, sB, b, T, x, κ]

/--
Compile the
    two Bob activations
from the uniform party-step algorithm, including its arbitrary-state input contract.
-/
private theorem shadowBob_trans_core_innerProtocol_activationsProof
    : Turing.MultiTapeTM.ComputableInPolyTime
      shadowBob_trans_core_innerProtocol_activations
      shadowBob_trans_core_innerProtocol_EncPar
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)) := by
  let argNone :
      shadowBob_trans_core_innerProtocol_Par →
      shadowBob_trans_core_innerProtocol_Par :=
          fun p =>
    (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, none))))
  have hStep := computableInPolyTime_toPartyStep_step_uniform
  have hNoneArg : Turing.MultiTapeTM.ComputableInPolyTime argNone
      shadowBob_trans_core_innerProtocol_EncPar
      shadowBob_trans_core_innerProtocol_EncPar := by
    dsimp [argNone,
        shadowBob_trans_core_innerProtocol_EncPar]
    fun_prop
  have hFirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p :
          shadowBob_trans_core_innerProtocol_Par =>
        (p.1.toPartyStep p.2.2.1 p.2.1).step p.2.2.2.1 p.2.2.2.2)
      shadowBob_trans_core_innerProtocol_EncPar
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    simpa [shadowBob_trans_core_innerProtocol_EncPar]
        using hStep
  have hSecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p :
          shadowBob_trans_core_innerProtocol_Par =>
        (p.1.toPartyStep p.2.2.1 p.2.1).step p.2.2.2.1 none)
      shadowBob_trans_core_innerProtocol_EncPar
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    simpa [argNone, Function.comp_def] using hFirst.comp hNoneArg
  have hPair := hFirst.prod hSecond
  apply hPair.of_enc_eq
  intro p
  rfl

private abbrev shadowBob_trans_core_innerProtocol_replays_Input :=
  PartyDesc × (ℕ × (List ℕ × (PartyState × List (Option Bool))))

private abbrev shadowBob_trans_core_innerProtocol_replays_Par :=
  PartyDesc × (ℕ × (List ℕ × PartyState))

private abbrev shadowBob_trans_core_innerProtocol_replays_Acc :=
  PartyState × List PartyAct

private abbrev shadowBob_trans_core_innerProtocol_replays_EncInput :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd ePartyState
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))))

private abbrev shadowBob_trans_core_innerProtocol_replays_EncPar :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        ePartyState))

private abbrev shadowBob_trans_core_innerProtocol_replays_EncAcc :=
  Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)

private def shadowBob_trans_core_innerProtocol_replays_parameter
    (inp : shadowBob_trans_core_innerProtocol_replays_Input) :
    shadowBob_trans_core_innerProtocol_replays_Par :=
  (inp.1, (inp.2.1, (inp.2.2.1, inp.2.2.2.1)))

private def shadowBob_trans_core_innerProtocol_replays_events
    (inp : shadowBob_trans_core_innerProtocol_replays_Input) : List (Option Bool) :=
  inp.2.2.2.2

private def shadowBob_trans_core_innerProtocol_replays_initial
    (p : shadowBob_trans_core_innerProtocol_replays_Par) :
    shadowBob_trans_core_innerProtocol_replays_Acc :=
  (p.2.2.2, [])

private def shadowBob_trans_core_innerProtocol_replays_rstep
    (p : shadowBob_trans_core_innerProtocol_replays_Par)
    (acc : shadowBob_trans_core_innerProtocol_replays_Acc) (ev : Option Bool) :
    shadowBob_trans_core_innerProtocol_replays_Acc :=
  let (s', a) := (PartyDesc.toPartyStep p.1 p.2.2.1 p.2.1).step acc.1 ev
  (s', acc.2 ++ [a])

/--
The accumulator fold records exactly the actions of `PartyStep.replay`.
-/
private theorem shadowBob_trans_core_innerProtocol_replays_fold
    (P : PartyStep PartyState) (s : PartyState) (acts : List PartyAct)
    (evs : List (Option Bool)) :
    (evs.foldl (fun (acc : PartyState × List PartyAct) ev =>
      let (s', a) := P.step acc.1 ev
      (s', acc.2 ++ [a])) (s, acts)).2 = acts ++ P.replay s evs := by
  induction evs generalizing s acts with
  | nil => simp [PartyStep.replay]
  | cons ev evs ih =>
      simp [List.foldl_cons, PartyStep.replay, ih, List.append_assoc]

private def shadowBob_trans_core_innerProtocol_replays_prefixAcc
    (inp : shadowBob_trans_core_innerProtocol_replays_Input) (consumed : List (Option Bool)) :
    shadowBob_trans_core_innerProtocol_replays_Acc :=
  consumed.foldl
    (shadowBob_trans_core_innerProtocol_replays_rstep
      (shadowBob_trans_core_innerProtocol_replays_parameter inp))
    (shadowBob_trans_core_innerProtocol_replays_initial
      (shadowBob_trans_core_innerProtocol_replays_parameter inp))

private def shadowBob_trans_core_innerProtocol_replays_prefixInv
    (inp : shadowBob_trans_core_innerProtocol_replays_Input) (consumed : List (Option Bool))
    (acc : shadowBob_trans_core_innerProtocol_replays_Acc) : Prop :=
  let p := shadowBob_trans_core_innerProtocol_replays_parameter inp
  let s₀ := (shadowBob_trans_core_innerProtocol_replays_initial p).1
  acc.1.used ≤ max s₀.used p.2.1 ∧
  (ePartyState acc.1).length ≤ (ePartyState s₀).length +
    acc.1.used * partyGrowth p.1 + 32 * consumed.length ∧
  acc.1.out.length ≤ s₀.out.length + acc.1.used ∧
  acc.2.length = consumed.length ∧
  ∀ a ∈ acc.2, (encPartyAct a).length ≤ s₀.out.length + acc.1.used + 3

/-- One activation preserves the replay-fold invariant and appends one bounded action. -/
private lemma shadowBob_trans_core_innerProtocol_replays_invariant_step
    (inp : shadowBob_trans_core_innerProtocol_replays_Input) (consumed : List (Option Bool))
    (acc : shadowBob_trans_core_innerProtocol_replays_Acc) (ev : Option Bool)
    (hinv : shadowBob_trans_core_innerProtocol_replays_prefixInv inp consumed acc) :
    shadowBob_trans_core_innerProtocol_replays_prefixInv inp (consumed ++ [ev])
      (shadowBob_trans_core_innerProtocol_replays_rstep
        (shadowBob_trans_core_innerProtocol_replays_parameter inp) acc ev) := by
  let p := shadowBob_trans_core_innerProtocol_replays_parameter inp
  let s := acc.1
  let acts := acc.2
  let s₀ := (shadowBob_trans_core_innerProtocol_replays_initial p).1
  have hinv' : s.used ≤ max s₀.used p.2.1 ∧
      (ePartyState s).length ≤ (ePartyState s₀).length +
          s.used * partyGrowth p.1 + 32 * consumed.length ∧
      s.out.length ≤ s₀.out.length + s.used ∧ acts.length = consumed.length ∧
      ∀ a ∈ acts, (encPartyAct a).length ≤ s₀.out.length + s.used + 3 := by
    simpa [shadowBob_trans_core_innerProtocol_replays_prefixInv, p, s, acts, s₀] using hinv
  rcases hinv' with ⟨hused, hsize, hout, hactsLen, hacts⟩
  let resumed : PartyState :=
    { s with cfg := { s.cfg with state := some (resumeState ev) } }
  let s' : PartyState := partyRun p.1 p.2.2.1 (p.2.1 - s.used) resumed
  let a : PartyAct := match s'.cfg.state with
    | none => .halt (s'.out.map (· != 0))
    | some 1 => .send false
    | some 2 => .send true
    | some _ => .stuck
  have hrunUsed := used_partyRun_le p.1 p.2.2.1 (p.2.1 - s.used) resumed
  have husedMono : s.used ≤ s'.used := by
    simpa [s', resumed] using hrunUsed.1
  have hused' : s'.used ≤ max s₀.used p.2.1 := by
    have h : s'.used ≤ s.used + (p.2.1 - s.used) := by
      simpa [s', resumed] using hrunUsed.2
    omega
  have hrunOut := length_out_partyRun_le p.1 p.2.2.1 (p.2.1 - s.used) resumed
  have hout' : s'.out.length ≤ s₀.out.length + s'.used := by
    have hrun : s'.out.length ≤ s.out.length + (s'.used - s.used) := by
      simpa [s', resumed] using hrunOut
    omega
  have hresumeSize : (ePartyState resumed).length ≤ (ePartyState s).length + 24 := by
    have hr : (encOption encUnary (some (resumeState ev))).length ≤ 6 := by
      simp only [encOption_some, encUnary_apply, List.length_cons, List.length_replicate]
      have hv : resumeState ev ≤ 5 := by
        cases ev with
        | none => simp [resumeState]
        | some b => cases b <;> simp [resumeState]
      omega
    cases hacc : acc.1 with
    | mk cfg out used =>
      cases hcfg : cfg with
      | mk state inputPos workTapes =>
        simp only [s, hacc, hcfg, resumed, ePartyState_apply, ePartyStateFields,
          Turing.MultiTapeTM.Universal.eCfg_apply,
          Turing.MultiTapeTM.Universal.eCfgFields,
          Turing.MultiTapeTM.Universal.eSym, length_encProd, encOption_some,
          encUnary_apply, List.length_cons, List.length_replicate] at hr ⊢
        omega
  have hrunSize := length_ePartyState_partyRun_le p.1 p.2.2.1
    (p.2.1 - s.used) resumed
  have hsize' : (ePartyState s').length ≤
      (ePartyState s₀).length +
        s'.used * partyGrowth p.1 + 32 * (consumed ++ [ev]).length := by
    have hrun : (ePartyState s').length ≤
        (ePartyState resumed).length + (s'.used - s.used) * partyGrowth p.1 := by
      simpa [s', resumed] using hrunSize
    have hmul : s.used * partyGrowth p.1 +
        (s'.used - s.used) * partyGrowth p.1 = s'.used * partyGrowth p.1 := by
      rw [← Nat.add_mul]
      congr 1
      omega
    calc
      (ePartyState s').length ≤ (ePartyState resumed).length +
          (s'.used - s.used) * partyGrowth p.1 := hrun
      _ ≤ (ePartyState s).length + 24 +
          (s'.used - s.used) * partyGrowth p.1 := by
        exact Nat.add_le_add_right hresumeSize _
      _ ≤ (ePartyState s₀).length +
          s'.used * partyGrowth p.1 + 32 * (consumed ++ [ev]).length := by
        rw [List.length_append, List.length_singleton]
        omega
  have hnewAct : (encPartyAct a).length ≤ s₀.out.length + s'.used + 3 := by
    dsimp [a]
    cases hstate : s'.cfg.state with
    | none =>
      simp [encPartyAct, encPartyActFun, List.length_map]
      omega
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [encPartyAct, encPartyActFun]
      · by_cases hq2 : q = 2
        · subst q
          simp [encPartyAct, encPartyActFun]
        · simp [encPartyAct, encPartyActFun]
  have hresult :
      shadowBob_trans_core_innerProtocol_replays_prefixInv inp (consumed ++ [ev])
        (s', acts ++ [a]) := by
    simp only [shadowBob_trans_core_innerProtocol_replays_prefixInv]
    refine ⟨hused', hsize', hout', ?_, ?_⟩
    · simp [hactsLen]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hacts b hb).trans (Nat.add_le_add_right (Nat.add_le_add_left husedMono _) 3)
      · simp only [List.mem_singleton] at hb
        subst b
        exact hnewAct
  have hrstep :
      shadowBob_trans_core_innerProtocol_replays_rstep p acc ev = (s', acts ++ [a]) := by
    cases hstate : s'.cfg.state with
    | none =>
      simp [shadowBob_trans_core_innerProtocol_replays_rstep, p, s, acts, a, s',
        resumed, PartyDesc.toPartyStep, hstate]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [shadowBob_trans_core_innerProtocol_replays_rstep, p, s, acts, a, s',
          resumed, PartyDesc.toPartyStep, hstate]
      · by_cases hq2 : q = 2
        · subst q
          simp [shadowBob_trans_core_innerProtocol_replays_rstep, p, s, acts, a, s',
            resumed, PartyDesc.toPartyStep, hstate]
        · simp [shadowBob_trans_core_innerProtocol_replays_rstep, p, s, acts, a, s',
            resumed, PartyDesc.toPartyStep, hstate]
  rw [show shadowBob_trans_core_innerProtocol_replays_rstep
      (shadowBob_trans_core_innerProtocol_replays_parameter inp) acc ev = (s', acts ++ [a])
    by simpa [p] using hrstep]
  exact hresult

/--
Every prefix fold satisfies the used-counter, state-size, output-size, and action-size
invariant.
-/
private theorem shadowBob_trans_core_innerProtocol_replays_prefix_invariant :
    ∀ inp consumed, consumed <+: shadowBob_trans_core_innerProtocol_replays_events inp →
      shadowBob_trans_core_innerProtocol_replays_prefixInv inp consumed
        (shadowBob_trans_core_innerProtocol_replays_prefixAcc inp consumed) := by
  intro inp consumed
  induction consumed using List.reverseRecOn generalizing inp with
  | nil =>
      intro hprefix
      simp [shadowBob_trans_core_innerProtocol_replays_prefixInv,
        shadowBob_trans_core_innerProtocol_replays_prefixAcc,
        shadowBob_trans_core_innerProtocol_replays_initial,
        shadowBob_trans_core_innerProtocol_replays_parameter]
  | append_singleton consumed ev ih =>
      intro hprefix
      have hshort : consumed <+: shadowBob_trans_core_innerProtocol_replays_events inp :=
        (List.prefix_append _ _).trans hprefix
      have hinv := ih inp hshort
      have hfold :
          shadowBob_trans_core_innerProtocol_replays_prefixAcc inp (consumed ++ [ev]) =
            shadowBob_trans_core_innerProtocol_replays_rstep
              (shadowBob_trans_core_innerProtocol_replays_parameter inp)
              (shadowBob_trans_core_innerProtocol_replays_prefixAcc inp consumed) ev := by
        simp [shadowBob_trans_core_innerProtocol_replays_prefixAcc, List.foldl_append]
      rw [hfold]
      exact shadowBob_trans_core_innerProtocol_replays_invariant_step inp consumed _ ev hinv

/--
The prefix invariant bounds the encoded state and action accumulator by a fixed polynomial in the
encoded replay input size.
-/
private theorem shadowBob_trans_core_innerProtocol_replays_prefix_size
    (inp : shadowBob_trans_core_innerProtocol_replays_Input) (consumed : List (Option Bool))
    (hprefix : consumed <+: shadowBob_trans_core_innerProtocol_replays_events inp)
    (hinv : shadowBob_trans_core_innerProtocol_replays_prefixInv inp consumed
      (shadowBob_trans_core_innerProtocol_replays_prefixAcc inp consumed)) :
    (shadowBob_trans_core_innerProtocol_replays_EncAcc
      (shadowBob_trans_core_innerProtocol_replays_prefixAcc inp consumed)).length ≤
      2 * ((shadowBob_trans_core_innerProtocol_replays_EncInput inp).length +
        (shadowBob_trans_core_innerProtocol_replays_EncInput inp).length *
          (16 * ((shadowBob_trans_core_innerProtocol_replays_EncInput inp).length + 4) ^ 2) +
        32 * (shadowBob_trans_core_innerProtocol_replays_EncInput inp).length) + 1 +
      (shadowBob_trans_core_innerProtocol_replays_EncInput inp).length *
        (2 * (2 * (shadowBob_trans_core_innerProtocol_replays_EncInput inp).length + 3) + 1) := by
  let n := (shadowBob_trans_core_innerProtocol_replays_EncInput inp).length
  let p := shadowBob_trans_core_innerProtocol_replays_parameter inp
  let acc := shadowBob_trans_core_innerProtocol_replays_prefixAcc inp consumed
  have hn : n = 2 * (Turing.MultiTapeTM.Universal.eDesc inp.1).length + 1 +
      (2 * inp.2.1 + 1 +
        (2 * (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary inp.2.2.1).length + 1 +
          (2 * (ePartyState inp.2.2.2.1).length + 1 +
            (Turing.MultiTapeTM.encList
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
              inp.2.2.2.2).length))) := by
    simp only [n, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  have hdesc : Turing.MultiTapeTM.Universal.descLen p.1 ≤ n := by
    change (Turing.MultiTapeTM.Universal.eDesc inp.1).length ≤ n
    omega
  have hbudget : p.2.1 ≤ n := by
    change inp.2.1 ≤ n
    omega
  have hevents : consumed.length ≤ n := by
    have h₁ := hprefix.length_le
    have h₂ := Turing.MultiTapeTM.length_le_length_encList
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
      inp.2.2.2.2
    change consumed.length ≤ inp.2.2.2.2.length at h₁
    omega
  have hps :
      (shadowBob_trans_core_innerProtocol_replays_initial p).1.used ≤
        (ePartyState (shadowBob_trans_core_innerProtocol_replays_initial p).1).length ∧
      (shadowBob_trans_core_innerProtocol_replays_initial p).1.out.length ≤
        (ePartyState (shadowBob_trans_core_innerProtocol_replays_initial p).1).length := by
    have h₁ := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encUnary
      (shadowBob_trans_core_innerProtocol_replays_initial p).1.out
    simp only [ePartyState_apply, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
    omega
  have hps' :
      (ePartyState (shadowBob_trans_core_innerProtocol_replays_initial p).1).length ≤ n := by
    change (ePartyState inp.2.2.2.1).length ≤ n
    omega
  have hused : acc.1.used ≤ n := by
    have h := hinv.1
    change acc.1.used ≤ max (shadowBob_trans_core_innerProtocol_replays_initial p).1.used
      p.2.1 at h
    omega
  have hgrowth : partyGrowth p.1 ≤ 16 * (n + 4) ^ 2 := by
    dsimp [partyGrowth]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
  have hterm : acc.1.used * partyGrowth p.1 ≤ n * (16 * (n + 4) ^ 2) := by
    calc
      acc.1.used * partyGrowth p.1 ≤ n * partyGrowth p.1 :=
        Nat.mul_le_mul_right _ hused
      _ ≤ n * (16 * (n + 4) ^ 2) := Nat.mul_le_mul_left _ hgrowth
  have hlenState : (ePartyState acc.1).length ≤
      n + n * (16 * (n + 4) ^ 2) + 32 * n := by
    have hInvState := hinv.2.1
    change (ePartyState acc.1).length ≤
      (ePartyState (shadowBob_trans_core_innerProtocol_replays_initial p).1).length +
        acc.1.used * partyGrowth p.1 + 32 * consumed.length at hInvState
    have hcons' : 32 * consumed.length ≤ 32 * n := Nat.mul_le_mul_left 32 hevents
    omega
  have hlenActions : acc.2.length ≤ n := by
    have this := hinv.2.2.2.1
    change acc.2.length = consumed.length at this
    omega
  have hencActions :
      (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
        n * (2 * (2 * n + 3) + 1) := by
    apply (Turing.MultiTapeTM.length_encList_le encPartyAct acc.2
      (b := 2 * n + 3) ?_).trans
    · exact Nat.mul_le_mul_right _ hlenActions
    · intro a ha
      have h := hinv.2.2.2.2 a ha
      change (encPartyAct a).length ≤
        (shadowBob_trans_core_innerProtocol_replays_initial p).1.out.length + acc.1.used + 3 at h
      omega
  have hfinal :
      2 * (ePartyState acc.1).length + 1 +
        (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
      2 * (n + n * (16 * (n + 4) ^ 2) + 32 * n) + 1 +
        n * (2 * (2 * n + 3) + 1) := by
    omega
  simpa [n, shadowBob_trans_core_innerProtocol_replays_EncAcc,
    Turing.MultiTapeTM.length_encProd] using hfinal

/--
The replay `(d, t, x, ps, evs) ↦ (d.toPartyStep x t).replay ps evs` from an arbitrary party
state is computable in polynomial time.
-/
private theorem shadowBob_trans_core_innerProtocol_replays_singleReplay :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input =>
        (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).replay inp.2.2.2.1 inp.2.2.2.2)
      shadowBob_trans_core_innerProtocol_replays_EncInput
      (Turing.MultiTapeTM.encList encPartyAct) := by
  let encInput := shadowBob_trans_core_innerProtocol_replays_EncInput
  let encPar := shadowBob_trans_core_innerProtocol_replays_EncPar
  let encAcc := shadowBob_trans_core_innerProtocol_replays_EncAcc
  let encEvent := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool
  let encEvents := Turing.MultiTapeTM.encList encEvent
  let encListNat := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let parameter := shadowBob_trans_core_innerProtocol_replays_parameter
  let events := shadowBob_trans_core_innerProtocol_replays_events
  let initial := shadowBob_trans_core_innerProtocol_replays_initial
  let rstep := shadowBob_trans_core_innerProtocol_replays_rstep
  let prefixAcc := shadowBob_trans_core_innerProtocol_replays_prefixAcc
  let prefixInv := shadowBob_trans_core_innerProtocol_replays_prefixInv
  have hdesc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.1) encInput
      Turing.MultiTapeTM.Universal.eDesc := by
    dsimp [encInput, shadowBob_trans_core_innerProtocol_replays_EncInput]
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.2) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat
          (Turing.MultiTapeTM.encProd ePartyState encEvents))) := by
    dsimp [encInput, shadowBob_trans_core_innerProtocol_replays_EncInput,
      encEvents, encEvent, encListNat]
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hbudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.2.1) encInput
      Turing.MultiTapeTM.encUnary := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat
          (Turing.MultiTapeTM.encProd ePartyState encEvents))).comp hrest
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.2.2) encInput
      (Turing.MultiTapeTM.encProd encListNat
        (Turing.MultiTapeTM.encProd ePartyState encEvents)) := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat
          (Turing.MultiTapeTM.encProd ePartyState encEvents))).comp hrest
  have hinput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.2.2.1)
      encInput encListNat := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encListNat
        (Turing.MultiTapeTM.encProd ePartyState encEvents)).comp htail
  have htail2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.2.2.2)
      encInput
      (Turing.MultiTapeTM.encProd ePartyState encEvents) := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encListNat
        (Turing.MultiTapeTM.encProd ePartyState encEvents)).comp htail
  have hstate0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input => inp.2.2.2.1)
      encInput ePartyState := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst ePartyState encEvents).comp htail2
  have hevents : Turing.MultiTapeTM.ComputableInPolyTime events encInput encEvents := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState encEvents).comp htail2
  have hparameter : Turing.MultiTapeTM.ComputableInPolyTime parameter encInput encPar := by
    dsimp [parameter, shadowBob_trans_core_innerProtocol_replays_parameter,
      encPar, shadowBob_trans_core_innerProtocol_replays_EncPar]
    exact hdesc.prod (hbudget.prod (hinput.prod hstate0))
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => initial (parameter inp)) encInput encAcc := by
    dsimp [initial, parameter, shadowBob_trans_core_innerProtocol_replays_initial,
      shadowBob_trans_core_innerProtocol_replays_parameter, encAcc,
      shadowBob_trans_core_innerProtocol_replays_EncAcc]
    exact hstate0.prod (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List PartyAct))
  let encStepInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encPar encAcc) encEvent
  have htoStepInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((shadowBob_trans_core_innerProtocol_replays_Par ×
        shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) =>
        (z.1.1.1, (z.1.1.2.1, (z.1.1.2.2.1, (z.1.2.1, z.2)))))
      encStepInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd encListNat
            (Turing.MultiTapeTM.encProd ePartyState encEvent)))) := by
    dsimp [encStepInput, encPar, encAcc, encEvent, encListNat,
      shadowBob_trans_core_innerProtocol_replays_EncPar,
      shadowBob_trans_core_innerProtocol_replays_EncAcc]
    fun_prop
  have hstepBase := computableInPolyTime_toPartyStep_step_uniform.comp htoStepInput
  have hnewState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((shadowBob_trans_core_innerProtocol_replays_Par ×
        shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) =>
        ((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2.1 z.1.1.2.1).step z.1.2.1 z.2).1)
      encStepInput ePartyState := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst ePartyState encPartyAct).comp hstepBase
  have hnewAct : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((shadowBob_trans_core_innerProtocol_replays_Par ×
        shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) =>
        ((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2.1 z.1.1.2.1).step z.1.2.1 z.2).2)
      encStepInput encPartyAct := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState encPartyAct).comp hstepBase
  have holdActs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((shadowBob_trans_core_innerProtocol_replays_Par ×
        shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) => z.1.2.2)
      encStepInput (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encStepInput, encPar, encAcc, encEvent, encListNat,
      shadowBob_trans_core_innerProtocol_replays_EncPar,
      shadowBob_trans_core_innerProtocol_replays_EncAcc]
    fun_prop
  have hnewActList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((shadowBob_trans_core_innerProtocol_replays_Par ×
        shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) =>
        [((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2.1 z.1.1.2.1).step z.1.2.1 z.2).2])
      encStepInput (Turing.MultiTapeTM.encList encPartyAct) := by
    have hempty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ((shadowBob_trans_core_innerProtocol_replays_Par ×
          shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) =>
          ([] : List PartyAct))
        encStepInput (Turing.MultiTapeTM.encList encPartyAct) :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    have hpair := hnewAct.prod hempty
    have hcons := (Turing.MultiTapeTM.ComputableInPolyTime.cons encPartyAct).comp hpair
    simpa [Function.comp_def] using hcons
  have happend := Turing.MultiTapeTM.ComputableInPolyTime.listAppend' holdActs hnewActList
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((shadowBob_trans_core_innerProtocol_replays_Par ×
        shadowBob_trans_core_innerProtocol_replays_Acc) × Option Bool) =>
        rstep z.1.1 z.1.2 z.2)
      encStepInput encAcc := by
    dsimp [rstep, shadowBob_trans_core_innerProtocol_replays_rstep,
      encStepInput, encAcc, shadowBob_trans_core_innerProtocol_replays_EncAcc]
    exact hnewState.prod happend
  let q : ℕ → ℕ := fun n =>
    2 * (n + n * (16 * (n + 4) ^ 2) + 32 * n) + 1 + n * (2 * (2 * n + 3) + 1)
  have hpoly : Turing.MultiTapeTM.PolyBounded
      (fun inp : shadowBob_trans_core_innerProtocol_replays_Input =>
        (shadowBob_trans_core_innerProtocol_replays_EncInput inp).length)
      (fun inp => q ((shadowBob_trans_core_innerProtocol_replays_EncInput inp).length)) := by
    apply Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded
    fun_prop
  have hprefixInv := shadowBob_trans_core_innerProtocol_replays_prefix_invariant
  let invariant := fun inp consumed state =>
    state = prefixAcc inp consumed ∧ prefixInv inp consumed state
  have hbase : ∀ inp, invariant inp [] (initial (parameter inp)) := by
    intro inp
    constructor
    · simp [prefixAcc, initial, parameter, shadowBob_trans_core_innerProtocol_replays_prefixAcc]
    · exact hprefixInv inp []
        (by simp [shadowBob_trans_core_innerProtocol_replays_events])
  have hpreserve : ∀ inp consumed state value,
      consumed ++ [value] <+: events inp → invariant inp consumed state →
        invariant inp (consumed ++ [value]) (rstep (parameter inp) state value) := by
    intro inp consumed state value hp hi
    have hacc : rstep (parameter inp) (prefixAcc inp consumed) value =
        prefixAcc inp (consumed ++ [value]) := by
      simp [prefixAcc, List.foldl_append, rstep, parameter,
        shadowBob_trans_core_innerProtocol_replays_prefixAcc,
        shadowBob_trans_core_innerProtocol_replays_rstep]
    refine ⟨?_, ?_⟩
    · rw [hi.1]
      exact hacc
    · rw [hi.1]
      rw [hacc]
      exact hprefixInv inp (consumed ++ [value]) hp
  have hbound : ∀ inp consumed state, consumed <+: events inp → invariant inp consumed state →
      (encAcc state).length ≤ q ((encInput inp).length) := by
    intro inp consumed state hp hi
    have hInv := hi.2
    rw [hi.1] at hInv
    rw [hi.1]
    simpa [q, encInput, encAcc] using
      shadowBob_trans_core_innerProtocol_replays_prefix_size inp consumed hp hInv
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := parameter) (list := events) (init := fun inp => initial (parameter inp))
    (step := rstep) hparameter hevents hinit hstep invariant hbase hpreserve
    hpoly hbound
  have hfoldActs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => ((events inp).foldl (rstep (parameter inp)) (initial (parameter inp))).2)
      encInput (Turing.MultiTapeTM.encList encPartyAct) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState
      (Turing.MultiTapeTM.encList encPartyAct)).comp hfold.1
  apply hfoldActs.of_enc_eq
  intro inp
  dsimp [encInput, shadowBob_trans_core_innerProtocol_replays_EncInput,
    events, parameter, initial, rstep,
    shadowBob_trans_core_innerProtocol_replays_events,
    shadowBob_trans_core_innerProtocol_replays_parameter,
    shadowBob_trans_core_innerProtocol_replays_initial,
    shadowBob_trans_core_innerProtocol_replays_rstep]
  exact congrArg (Turing.MultiTapeTM.encList encPartyAct)
    (shadowBob_trans_core_innerProtocol_replays_fold
      (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1)
      inp.2.2.2.1 [] inp.2.2.2.2).symm

/--
Compute
    both replay traces from
an arbitrary supplied Bob state, with their event lists bounded by the unary activation budget.
-/
private theorem
    shadowBob_trans_core_innerProtocol_replayBound
    : Turing.MultiTapeTM.ComputableInPolyTime
      shadowBob_trans_core_innerProtocol_replays
      shadowBob_trans_core_innerProtocol_EncPar
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct)) := by
  let encEvent := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool
  let encEvents := Turing.MultiTapeTM.encList encEvent
  let encListNat := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let firstInput :
      shadowBob_trans_core_innerProtocol_Par →
      shadowBob_trans_core_innerProtocol_replays_Input :=
    fun p => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1,
      p.2.2.2.2 :: List.replicate p.2.1 none))))
  let secondInput :
      shadowBob_trans_core_innerProtocol_Par →
      shadowBob_trans_core_innerProtocol_replays_Input :=
    fun p => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1,
      List.replicate (p.2.1 + 1) none))))
  have hFirstInput : Turing.MultiTapeTM.ComputableInPolyTime firstInput
      shadowBob_trans_core_innerProtocol_EncPar
      shadowBob_trans_core_innerProtocol_replays_EncInput := by
    dsimp [firstInput, encEvent, encEvents, encListNat,
      shadowBob_trans_core_innerProtocol_replays_EncInput,
      shadowBob_trans_core_innerProtocol_EncPar]
    fun_prop
  have hSecondInput : Turing.MultiTapeTM.ComputableInPolyTime secondInput
      shadowBob_trans_core_innerProtocol_EncPar
      shadowBob_trans_core_innerProtocol_replays_EncInput := by
    dsimp [secondInput, encEvent, encEvents, encListNat,
      shadowBob_trans_core_innerProtocol_replays_EncInput,
      shadowBob_trans_core_innerProtocol_EncPar]
    fun_prop
  have hSingle :=
    shadowBob_trans_core_innerProtocol_replays_singleReplay
  have hFirst := hSingle.comp hFirstInput
  have hSecond := hSingle.comp hSecondInput
  have hPair := hFirst.prod hSecond
  apply hPair.of_enc_eq
  intro p
  rfl

/--
Compute the two possible
inner-Bob activations and the two replay traces, before the outer phase controller selects a
result. The ordinary parameter decoding and Bob simulations are polynomial in the framed input
measure.
-/
private theorem shadowBob_trans_core_innerProtocol
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qPrep : Polynomial ℕ),
      ∃ TPrep SPrep, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowBobPrepareInnerData P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        shadowBob_trans_core_encData TPrep SPrep ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TPrep (w, (s, ev)) + SPrep (w, (s, ev)) ≤
          qPrep.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encPar :=
      shadowBob_trans_core_innerProtocol_EncPar
  let encArg := Turing.MultiTapeTM.encProd encInput encPar
  let encActs := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
    (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
  let encReplays := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encList encPartyAct)
    (Turing.MultiTapeTM.encList encPartyAct)
  let encRaw := Turing.MultiTapeTM.encProd encActs encReplays
  let encRuns :=
      shadowBob_trans_core_innerProtocol_EncRunData
  let encOut := shadowBob_trans_core_encData
  let setup := fun inp =>
    (inp, shadowBob_trans_core_innerProtocol_parameters
        P D_P C_P inp)
  let repack := fun z :
      shadowBob_trans_core_innerProtocol_ActPair ×
      shadowBob_trans_core_innerProtocol_ReplayPair =>
    (z.1.1, (z.1.2, z.2))
  let simulation := fun z : (List Bool × (ShadowState × Option Bool)) ×
      shadowBob_trans_core_innerProtocol_Par =>
    (z.1, shadowBob_trans_core_innerProtocol_innerRuns
        z.2)
  have hActs :=
    shadowBob_trans_core_innerProtocol_activationsProof
  have hReplays :=
    shadowBob_trans_core_innerProtocol_replayBound
  have hRuns : Turing.MultiTapeTM.ComputableInPolyTime
      shadowBob_trans_core_innerProtocol_innerRuns
          encPar encRuns := by
    have hRepack : Turing.MultiTapeTM.ComputableInPolyTime repack encRaw encRuns := by
      dsimp [repack, encRaw, encActs, encReplays, encRuns,
        shadowBob_trans_core_innerProtocol_EncRunData]
      fun_prop
    apply (hRepack.comp (hActs.prod hReplays)).of_enc_eq
    intro p
    rfl
  have hSim : Turing.MultiTapeTM.ComputableInPolyTime simulation encArg encOut := by
    have hSnd : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (List Bool × (ShadowState × Option Bool)) ×
          shadowBob_trans_core_innerProtocol_Par
              => z.2)
        encArg encPar := by
      dsimp [encArg]
      exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
    have hResult := hRuns.comp hSnd
    have hFst : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (List Bool × (ShadowState × Option Bool)) ×
          shadowBob_trans_core_innerProtocol_Par
              => z.1)
        encArg encInput := by
      dsimp [encArg]
      exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    dsimp [simulation, encOut,
      shadowBob_trans_core_encData,
      shadowBob_trans_core_innerProtocol_EncRunData]
    exact hFst.prod hResult
  have hSetup : Turing.MultiTapeTM.ComputableInPolyTime setup encInput encArg := by
    dsimp [setup, encArg]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.id').prod
      (shadowBob_trans_core_innerProtocol_parameterSetup
        hP D_P C_P)
  have hPrepare : Turing.MultiTapeTM.ComputableInPolyTime
      (shadowBobPrepareInnerData P D_P C_P)
      encInput encOut := by
    apply (hSim.comp hSetup).of_enc_eq
    intro inp
    rfl
  obtain ⟨TPrep, SPrep, hT, hS, hComp⟩ := hPrepare.exists_computableInO
  obtain ⟨cT, dT, hTbound⟩ := hT.exists_le
  obtain ⟨cS, dS, hSbound⟩ := hS.exists_le
  let d₀ := max dT dS
  let c₀ := (cT + cS) * 8 ^ d₀
  let qPrep := Polynomial.C c₀ * (Polynomial.X + Polynomial.C 1) ^ d₀
  refine ⟨qPrep, TPrep, SPrep, hComp, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let a := (w, (s, ev))
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hEvent := Turing.MultiTapeTM.length_encOption_encBool_le ev
  have hInputLength : (encInput a).length + 1 ≤ 8 * (x + 1) := by
    simp only [a, encInput, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encBits_apply]
    omega
  let L := (encInput a).length + 1
  have hL : 1 ≤ L := by simp [L]
  have hdT : dT ≤ d₀ := Nat.le_max_left _ _
  have hdS : dS ≤ d₀ := Nat.le_max_right _ _
  have hPowT : L ^ dT ≤ (8 * (x + 1)) ^ d₀ := by
    calc
      L ^ dT ≤ L ^ d₀ := Nat.pow_le_pow_right hL hdT
      _ ≤ (8 * (x + 1)) ^ d₀ := Nat.pow_le_pow_left hInputLength d₀
  have hPowS : L ^ dS ≤ (8 * (x + 1)) ^ d₀ := by
    calc
      L ^ dS ≤ L ^ d₀ := Nat.pow_le_pow_right hL hdS
      _ ≤ (8 * (x + 1)) ^ d₀ := Nat.pow_le_pow_left hInputLength d₀
  have hTime : TPrep a ≤ cT * (8 * (x + 1)) ^ d₀ := by
    calc
      TPrep a ≤ cT * L ^ dT := hTbound a
      _ ≤ cT * (8 * (x + 1)) ^ d₀ := Nat.mul_le_mul_left cT hPowT
  have hSpace : SPrep a ≤ cS * (8 * (x + 1)) ^ d₀ := by
    calc
      SPrep a ≤ cS * L ^ dS := hSbound a
      _ ≤ cS * (8 * (x + 1)) ^ d₀ := Nat.mul_le_mul_left cS hPowS
  have hTotal : TPrep a + SPrep a ≤ c₀ * (x + 1) ^ d₀ := by
    calc
      TPrep a + SPrep a ≤
          cT * (8 * (x + 1)) ^ d₀ + cS * (8 * (x + 1)) ^ d₀ :=
        Nat.add_le_add hTime hSpace
      _ = c₀ * (x + 1) ^ d₀ := by
        simp [c₀, Nat.mul_pow, Nat.add_mul, Nat.mul_assoc]
  change TPrep a + SPrep a ≤ qPrep.eval x
  simpa [qPrep, c₀, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] using hTotal

/--
Assemble the phase updates,
Bob's mask collection, replay choices, and GL output from the precomputed inner-party results.
Its cost is polynomial in the charged input measure and the supplied result encoding length.
-/
private theorem shadowBob_trans_core_assembleProof
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qAssemble : Polynomial ℕ),
      ∃ TAssemble SAssemble, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowBob_trans_core_assemble P D_P C_P)
        shadowBob_trans_core_encData
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        TAssemble SAssemble ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool)
          (z : shadowBob_trans_core_Data),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let x := s.κ + C_N + w.length + (encShadowState s).length
        z.1 = (w, (s, ev)) →
          TAssemble z + SAssemble z ≤
            qAssemble.eval
              (x + (shadowBob_trans_core_encData
                  z).length) := by
  obtain ⟨qControl, TControl, SControl, hControl, hControlBound⟩ :=
    shadowBob_trans_core_assemble_control
      hP D_P C_P
  obtain ⟨qGlue, TGlue, SGlue, hGlue, hGlueBound⟩ :=
    shadowBob_trans_core_assemble_glueProof hP
  let raw := shadowBob_trans_core_assemble_raw
    P D_P C_P
  let glue := shadowBob_trans_core_assemble_glue P
  let encData := shadowBob_trans_core_encData
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let pairRaw := fun z : shadowBob_trans_core_Data =>
    (z, raw z)
  let TAssemble := fun z => (encData z).length + TControl z + TGlue (pairRaw z)
  let SAssemble := fun z => (encData z).length + SControl z + SGlue (pairRaw z)
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput pairRaw encData
      (Turing.MultiTapeTM.encProd encData encOut)
      (fun z => (encData z).length + TControl z)
      (fun z => (encData z).length + SControl z) := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := encData)).prod hControl
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (glue ∘ pairRaw) encData encOut
      TAssemble SAssemble := by
    simpa [Function.comp_def, TAssemble, SAssemble, pairRaw, glue, encData, encOut] using
      hGlue.comp hPair
  have hEq : glue ∘ pairRaw =
      shadowBob_trans_core_assemble P D_P C_P := by
    funext z
    exact (shadowBob_trans_core_assemble_factorization
      D_P C_P z).symm
  rw [hEq] at hComp
  obtain ⟨cControl, hLenControl⟩ := hControl.length_le
  let qArg := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 +
    Polynomial.C cControl * (qControl + 1)
  let qPair := Polynomial.C 10 * Polynomial.X + Polynomial.C 10 + qControl
  let qAssemble := qPair + qGlue.comp qArg
  refine ⟨qAssemble, TAssemble, SAssemble, hComp, ?_⟩
  intro m C_N d n r s ev z
  change z.1 = (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r, (s, ev)) →
    TAssemble z + SAssemble z ≤ qAssemble.eval
      (s.κ + C_N +
        (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length +
        (encShadowState s).length + (encData z).length)
  intro hz
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let inp := (w, (s, ev))
  let x := s.κ + C_N + w.length + (encShadowState s).length
  let y := x + (encData z).length
  have hCharge :
      shadowBob_trans_core_assemble_charge z = x := by
    dsimp [shadowBob_trans_core_assemble_charge]
    rw [hz]
    simp [x, w, sdNat, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits]
  have hControlB : TControl z + SControl z ≤ qControl.eval y := by
    simpa [hCharge, y, encData] using hControlBound z
  have hSpace : SControl z ≤ qControl.eval y := by omega
  have hRawLen : (encOut (raw z)).length ≤
      cControl * (qControl.eval y + 1) := by
    calc
      _ ≤ cControl * (SControl z + 1) := hLenControl z
      _ ≤ cControl * (qControl.eval y + 1) :=
        Nat.mul_le_mul_left cControl (Nat.add_le_add_right hSpace 1)
  have hPairArg :
      x + (Turing.MultiTapeTM.encProd encData encOut (pairRaw z)).length ≤ qArg.eval y := by
    have hLen := Turing.MultiTapeTM.length_encProd encData encOut (pairRaw z)
    have hEval : qArg.eval y = 4 * y + 2 + cControl * (qControl.eval y + 1) := by
      simp [qArg, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one]
    rw [hLen]
    simp only [pairRaw]
    have hdata : (encData z).length ≤ y := by dsimp [y]; omega
    have hx : x ≤ y := by dsimp [y]; omega
    nlinarith
  have hPairBound : (encData z).length + TControl z + TGlue (pairRaw z) +
      ((encData z).length + SControl z + SGlue (pairRaw z)) ≤ qAssemble.eval y := by
    have hGlueAt : TGlue (pairRaw z) + SGlue (pairRaw z) ≤
        (qGlue.comp qArg).eval y := by
      rw [Polynomial.eval_comp]
      have hGlueB := hGlueBound (pairRaw z)
      have hChargePair :
          shadowBob_trans_core_assemble_charge z +
            (Turing.MultiTapeTM.encProd encData encOut (pairRaw z)).length ≤ qArg.eval y := by
        rw [hCharge]
        exact hPairArg
      exact hGlueB.trans (Polynomial.eval_mono qGlue hChargePair)
    have hPairBase : (encData z).length + TControl z +
        ((encData z).length + SControl z) ≤ qPair.eval y := by
      have hEval : qPair.eval y = 10 * y + 10 + qControl.eval y := by
          simp [qPair, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X]
      rw [hEval]
      have hdata : (encData z).length ≤ y := by dsimp [y]; omega
      omega
    have hEval : qAssemble.eval y = qPair.eval y + (qGlue.comp qArg).eval y := by
      simp [qAssemble, Polynomial.eval_add]
    rw [hEval]
    omega
  simpa only [TAssemble, SAssemble, y] using hPairBound

/-- The controller state after the phase and counter updates. -/
private def shadowBob_trans_core_factorization_ctrl
    (P : Cslib.Crypto.MachineProtocol) (w : List Bool) (s : ShadowState) : ShadowState :=
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁

/-- The core body with the controller state `s₂` kept abstract. -/
private def shadowBob_trans_core_factorization_coreFrom
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (w : List Bool) (s : ShadowState)
    (ev : Option Bool) (s₂ : ShadowState) : ShadowState × (PartyAct × Bool) :=
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let rest := dβ.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let padBit := (n - msgL) % 2
  let b := (rest.drop (sB ^ 2)).take sB
  let T := κ ^ D_P + C_P
  let PB := P.bob.toPartyStep ((sdNat κ ++ b).map Turing.MultiTapeTM.Universal.eBit) T
  let finish : List Bool → PartyAct × Bool := fun k =>
    (.halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL s.masksBuf)), true)
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf }, (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let evIn := if counted then ev else none
    if ctr < msgL ∧ ctr % 2 = 1 then
      let r := PB.step s₂.innerPs evIn
      match r.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := r.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := r.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := r.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (PB.replay s₂.innerPs (evIn :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (PB.replay s₂.innerPs (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? |>.getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- The assembled body with the controller state `s₂` and the four prepared results kept
abstract. -/
private def
    shadowBob_trans_core_factorization_assembleFrom
    (P : Cslib.Crypto.MachineProtocol) (w : List Bool) (s : ShadowState)
    (ev : Option Bool) (stepEv stepNone : PartyState × PartyAct)
    (replayEv replayNone : List PartyAct) (s₂ : ShadowState) :
    ShadowState × (PartyAct × Bool) :=
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let padBit := (n - msgL) % 2
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  let finish : List Bool → PartyAct × Bool := fun k =>
    (.halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL s.masksBuf)), true)
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf },
      (.send (s₂.ownBlock.getD j false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 1 then
      match stepResult.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b', false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (replayResult.findSome? PartyAct.haltOut?).getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (replayNone.findSome? PartyAct.haltOut?).getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/--
The controller
state keeps the inner party state.
-/
private theorem
    shadowBob_trans_core_factorization_ctrlInner
    (P : Cslib.Crypto.MachineProtocol) (w : List Bool) (s : ShadowState) :
    (shadowBob_trans_core_factorization_ctrl
      P w s).innerPs = s.innerPs := by
  unfold shadowBob_trans_core_factorization_ctrl
  dsimp only
  split_ifs <;> rfl

/--
For any
controller state `s₂` with the same inner party state as `s`, the two dispatches agree.
-/
private theorem
    shadowBob_trans_core_factorization_dispatch
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (w : List Bool) (s : ShadowState)
    (ev : Option Bool) (s₂ : ShadowState) (h : s₂.innerPs = s.innerPs) :
    shadowBob_trans_core_factorization_assembleFrom
        P w s ev
        ((P.bob.toPartyStep ((sdNat s.κ ++
          (((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
            (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2.drop
              (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ))).map
            Turing.MultiTapeTM.Universal.eBit) (s.κ ^ D_P + C_P)).step s.innerPs ev)
        ((P.bob.toPartyStep ((sdNat s.κ ++
          (((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
            (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2.drop
              (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ))).map
            Turing.MultiTapeTM.Universal.eBit) (s.κ ^ D_P + C_P)).step s.innerPs none)
        ((P.bob.toPartyStep ((sdNat s.κ ++
          (((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
            (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2.drop
              (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ))).map
            Turing.MultiTapeTM.Universal.eBit) (s.κ ^ D_P + C_P)).replay s.innerPs
              (ev :: List.replicate (s.κ ^ D_P + C_P) none))
        ((P.bob.toPartyStep ((sdNat s.κ ++
          (((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
            (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2.drop
              (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ))).map
            Turing.MultiTapeTM.Universal.eBit) (s.κ ^ D_P + C_P)).replay s.innerPs
              (List.replicate (s.κ ^ D_P + C_P + 1) none))
        s₂ =
      shadowBob_trans_core_factorization_coreFrom
        P D_P C_P w s ev s₂ := by
  unfold
      shadowBob_trans_core_factorization_assembleFrom
    shadowBob_trans_core_factorization_coreFrom
  dsimp only
  rw [h]
  split_ifs <;> rfl

/--
Identify the composition of the
inner-protocol preparation and outer-controller assembly with the specified unpadded core
function.
-/
private theorem shadowBob_trans_core_factorization
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (a : List Bool × (ShadowState × Option Bool)) :
    shadowBob_trans_core_assemble P D_P C_P
        (shadowBobPrepareInnerData P D_P C_P a) =
      shadowBobTransitionCore P D_P C_P a := by
  obtain ⟨w, s, ev⟩ := a
  have h1 : shadowBob_trans_core_assemble P D_P C_P
        (shadowBobPrepareInnerData P D_P C_P
          (w, s, ev)) =
      shadowBob_trans_core_factorization_assembleFrom
        P w s ev _ _ _ _
        (shadowBob_trans_core_factorization_ctrl
          P w s) := rfl
  have h2 : shadowBobTransitionCore P D_P C_P (w, s, ev) =
      shadowBob_trans_core_factorization_coreFrom
        P D_P C_P w s ev
        (shadowBob_trans_core_factorization_ctrl
          P w s) := rfl
  rw [h1, h2]
  exact
      shadowBob_trans_core_factorization_dispatch
    P D_P C_P w s ev _
    (shadowBob_trans_core_factorization_ctrlInner
      P w s)

/--
Compile all
phase updates, mask collection, inner Bob activations and replay, and the GL output before the
final length-dependent zero padding is written.
-/
private theorem shadowBob_trans_core
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qCore : Polynomial ℕ),
      ∃ TF₀ SF₀, Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowBobTransitionCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TF₀ SF₀ ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TF₀ (w, (s, ev)) + SF₀ (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  obtain ⟨qPrep, TPrep, SPrep, hPrepComp, hPrepBound⟩ :=
    shadowBob_trans_core_innerProtocol hP D_P C_P
  obtain ⟨qAssemble, TAssemble, SAssemble, hAssembleComp, hAssembleBound⟩ :=
    shadowBob_trans_core_assembleProof hP D_P C_P
  let prep := shadowBobPrepareInnerData P D_P C_P
  let assemble := shadowBob_trans_core_assemble P D_P C_P
  let TF₀ : List Bool × (ShadowState × Option Bool) → ℕ := fun a =>
    TPrep a + TAssemble (prep a)
  let SF₀ : List Bool × (ShadowState × Option Bool) → ℕ := fun a =>
    SPrep a + SAssemble (prep a)
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (assemble ∘ prep)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TF₀ SF₀ := by
    simpa [Function.comp_def, TF₀, SF₀, prep, assemble] using hAssembleComp.comp hPrepComp
  obtain ⟨cPrep, hLenPrep⟩ := hPrepComp.length_le
  let qArg := Polynomial.X + Polynomial.C (cPrep + 1) * (qPrep + 1)
  let qCore := qPrep + qAssemble.comp qArg
  refine ⟨qCore, TF₀, SF₀, ?_, ?_⟩
  · apply hComp.of_enc_eq (g := shadowBobTransitionCore P D_P C_P)
    intro a
    change (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        (shadowBobTransitionCore P D_P C_P a) =
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        (assemble (prep a))
    exact congrArg
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
      (shadowBob_trans_core_factorization
        D_P C_P a).symm
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    let a := (w, (s, ev))
    let x := s.κ + C_N + w.length + (encShadowState s).length
    have hPbound' : TPrep a + SPrep a ≤ qPrep.eval x := hPrepBound m C_N d n r s ev
    have hSPrep : SPrep a ≤ qPrep.eval x := by omega
    let p := prep a
    have hMid : (shadowBob_trans_core_encData p).length ≤
        cPrep * (SPrep a + 1) := hLenPrep a
    have hMidPlus :
        x + (shadowBob_trans_core_encData p).length ≤
          qArg.eval x := by
      have hLenPlus :
          (shadowBob_trans_core_encData p).length + 1 ≤
            (cPrep + 1) * (qPrep.eval x + 1) := by
        calc
          _ ≤ cPrep * (SPrep a + 1) + 1 := Nat.add_le_add_right hMid 1
          _ ≤ cPrep * (qPrep.eval x + 1) + 1 := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left cPrep
              (Nat.add_le_add_right hSPrep 1)) 1
          _ ≤ (cPrep + 1) * (qPrep.eval x + 1) := by nlinarith
      calc
        x + (shadowBob_trans_core_encData p).length ≤
            x + (cPrep + 1) * (qPrep.eval x + 1) := by omega
        _ = qArg.eval x := by
          simp [qArg, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_one]
    have hpInput : p.1 = (w, (s, ev)) := rfl
    have hAssembleAtPrep : TAssemble p + SAssemble p ≤
        qAssemble.eval
          (x + (shadowBob_trans_core_encData p).length) :=
      hAssembleBound m C_N d n r s ev p hpInput
    have hAssemble' : TAssemble p + SAssemble p ≤
        (qAssemble.comp qArg).eval x := by
      rw [Polynomial.eval_comp]
      exact hAssembleAtPrep.trans (Polynomial.eval_mono qAssemble hMidPlus)
    change TPrep a + TAssemble p + (SPrep a + SAssemble p) ≤ qCore.eval x
    calc
      TPrep a + TAssemble p + (SPrep a + SAssemble p) ≤
          qPrep.eval x + (qAssemble.comp qArg).eval x := by omega
      _ = qCore.eval x := by simp [qCore, Polynomial.eval_add]

private abbrev shadowBob_trans_paddingStandalone_Input :=
  ((List Bool × (ShadowState × Option Bool)) ×
    (ShadowState × (PartyAct × Bool)))

private abbrev shadowBob_trans_paddingStandalone_Parsed :=
  ((ℕ × (ℕ × ℕ)) × (ShadowState × (PartyAct × Bool)))

private abbrev shadowBob_trans_paddingStandalone_WithSuffix :=
  ((ShadowState × PartyAct) × List Bool)

private def shadowBob_trans_paddingStandalone_parse
    (z : shadowBob_trans_paddingStandalone_Input) :
    shadowBob_trans_paddingStandalone_Parsed :=
  let w := z.1.1
  let s₀ := z.1.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  ((s₀.nBin, (dc.1.foldr Nat.bit 0, dd.1.foldr Nat.bit 0)), z.2)

private def shadowBob_trans_paddingStandalone_makeSuffix
    (p : shadowBob_trans_paddingStandalone_Parsed) :
    shadowBob_trans_paddingStandalone_WithSuffix :=
  let n := p.1.1
  let C_N := p.1.2.1
  let d := p.1.2.2
  let (sOut, (act, shouldPad)) := p.2
  let L := n - (C_N + 3) * n.size + d
  let zeros := match act with
    | .halt _ => if shouldPad then List.replicate L false else []
    | _ => []
  ((sOut, act), zeros)

private def shadowBob_trans_paddingStandalone_appendSuffix
    (p : shadowBob_trans_paddingStandalone_WithSuffix) :
    ShadowState × PartyAct :=
  let (sOut, act) := p.1
  (sOut, match act with
    | .send b => .send b
    | .halt out => .halt (out ++ p.2)
    | .stuck => .stuck)

/--
Decode the two relevant self-delimited header fields and preserve the output state and action, with
polynomial cost in the complete encoded input size.
-/
private theorem
    shadowBob_trans_paddingStandalone_parseHeader :
    ∃ (k c : ℕ) (T S :
        shadowBob_trans_paddingStandalone_Input → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowBob_trans_paddingStandalone_parse
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))) T S ∧
      ∀ z, T z + S z ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) z).length +
                1) ^ k := by
  let inputType := shadowBob_trans_paddingStandalone_Input
  let encLeft := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encRight := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encInput := Turing.MultiTapeTM.encProd encLeft encRight
  let encPairBits := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    Turing.MultiTapeTM.encBits
  let encNumbers := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
  let encParsed := Turing.MultiTapeTM.encProd encNumbers encRight
  let w : inputType → List Bool := fun z => z.1.1
  let stateN : inputType → ℕ := fun z => z.1.2.1.nBin
  let d₁ : inputType → List Bool × List Bool := fun z => decodeSelfDelimiting (w z)
  let tail₁ : inputType → List Bool := fun z => (d₁ z).2
  let d₂ : inputType → List Bool × List Bool := fun z => decodeSelfDelimiting (tail₁ z)
  let tail₂ : inputType → List Bool := fun z => (d₂ z).2
  let d₃ : inputType → List Bool × List Bool := fun z => decodeSelfDelimiting (tail₂ z)
  let bits₂ : inputType → List Bool := fun z => (d₂ z).1
  let bits₃ : inputType → List Bool := fun z => (d₃ z).1
  let value₂ : inputType → ℕ := fun z => Turing.MultiTapeTM.ofBits (bits₂ z)
  let value₃ : inputType → ℕ := fun z => Turing.MultiTapeTM.ofBits (bits₃ z)
  have hW : Turing.MultiTapeTM.ComputableInPolyTime w encInput
      Turing.MultiTapeTM.encBits := by
    dsimp [w, encInput, encLeft, encRight]
    fun_prop
  have hDec : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits encPairBits := by
    simpa [encPairBits] using computableInPolyTime_decodeSelfDelimiting
  have hD₁ : Turing.MultiTapeTM.ComputableInPolyTime d₁ encInput encPairBits := by
    simpa only [d₁, Function.comp_def] using hDec.comp hW
  have hTail₁ : Turing.MultiTapeTM.ComputableInPolyTime tail₁ encInput
      Turing.MultiTapeTM.encBits := by
    simpa only [tail₁, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₁
  have hD₂ : Turing.MultiTapeTM.ComputableInPolyTime d₂ encInput encPairBits := by
    simpa only [d₂, Function.comp_def] using hDec.comp hTail₁
  have hTail₂ : Turing.MultiTapeTM.ComputableInPolyTime tail₂ encInput
      Turing.MultiTapeTM.encBits := by
    simpa only [tail₂, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂
  have hD₃ : Turing.MultiTapeTM.ComputableInPolyTime d₃ encInput encPairBits := by
    simpa only [d₃, Function.comp_def] using hDec.comp hTail₂
  have hBits₂ : Turing.MultiTapeTM.ComputableInPolyTime bits₂ encInput
      Turing.MultiTapeTM.encBits := by
    simpa only [bits₂, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂
  have hBits₃ : Turing.MultiTapeTM.ComputableInPolyTime bits₃ encInput
      Turing.MultiTapeTM.encBits := by
    simpa only [bits₃, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₃
  have hValue₂ : Turing.MultiTapeTM.ComputableInPolyTime value₂ encInput
      Turing.MultiTapeTM.encNat := by
    simpa only [value₂, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hBits₂
  have hValue₃ : Turing.MultiTapeTM.ComputableInPolyTime value₃ encInput
      Turing.MultiTapeTM.encNat := by
    simpa only [value₃, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hBits₃
  have hStateN : Turing.MultiTapeTM.ComputableInPolyTime stateN encInput
      Turing.MultiTapeTM.encNat := by
    dsimp [stateN, encInput, encLeft, encRight]
    fun_prop
  have hY : Turing.MultiTapeTM.ComputableInPolyTime (fun z : inputType => z.2)
      encInput encRight := by
    dsimp [encInput, encLeft, encRight]
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hParsed : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : inputType => ((stateN z, (value₂ z, value₃ z)), z.2)) encInput encParsed := by
    dsimp [encParsed, encNumbers]
    exact (hStateN.prod (hValue₂.prod hValue₃)).prod hY
  have hParse : Turing.MultiTapeTM.ComputableInPolyTime
      shadowBob_trans_paddingStandalone_parse
      encInput encParsed := by
    apply hParsed.of_enc_eq
    intro z
    rfl
  obtain ⟨T, S, hT, hS, hO⟩ :=
    Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO hParse
  obtain ⟨c, k, hBound⟩ := Turing.MultiTapeTM.PolyBounded.exists_le (hT.add hS)
  exact ⟨k, c, T, S, hO, hBound⟩

/--
Compute the binary padding amount and produce its zero suffix only for a halt, charging a
polynomial overhead in the parsed input size and a linear factor in `n + d + 1`.
-/
private theorem shadowBob_trans_paddingStandalone_makeSuffix_binaryAmount :
    ∃ (k c : ℕ) (T S :
        shadowBob_trans_paddingStandalone_Parsed → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun p => p.1.1 - (p.1.2.1 + 3) * p.1.1.size + p.1.2.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        Turing.MultiTapeTM.encNat T S ∧
      ∀ p, T p + S p ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length +
                1) ^ k := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : shadowBob_trans_paddingStandalone_Parsed =>
        p.1.1 - (p.1.2.1 + 3) * p.1.1.size + p.1.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
      Turing.MultiTapeTM.encNat := by
    fun_prop
  obtain ⟨k, _, hdeg⟩ := h.exists_degree
  let B := fun p : shadowBob_trans_paddingStandalone_Parsed =>
    ((Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length + 1) ^ k
  refine ⟨k, 2, B, B, ?_, ?_⟩
  · simpa [B] using hdeg.inO
  · intro p
    simp only [B]
    omega

/--
Turn an already computed binary padding amount into zero bits, charging linearly for the amount
only in the halt branch.
-/
private theorem shadowBob_trans_paddingStandalone_makeSuffix_emitZeros :
    ∃ (k c : ℕ) (T S :
        shadowBob_trans_paddingStandalone_Parsed × ℕ → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun q => match q.1.2.2.1 with
          | .halt _ => if q.1.2.2.2 then List.replicate q.2 false else []
          | _ => [])
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encNat)
        Turing.MultiTapeTM.encBits T S ∧
      ∀ q, T q + S q ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encNat q).length + 1) ^ k *
        (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := by
  let Parsed := shadowBob_trans_paddingStandalone_Parsed
  let encParsed := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encInput := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encNat
  let rawIsHalt : List Bool → Bool := fun w => !w.getD 0 true && w.getD 1 false
  let isHalt : PartyAct → Bool
    | .halt _ => true
    | _ => false
  let active : Parsed × ℕ → ℕ := fun q =>
    if isHalt q.1.2.2.1 && q.1.2.2.2 then q.2 else 0
  let emit : Parsed × ℕ → List Bool := fun q =>
    match q.1.2.2.1 with
    | .halt _ => if q.1.2.2.2 then List.replicate q.2 false else []
    | _ => []
  let factor : Parsed × ℕ → ℕ := fun q =>
    match q.1.2.2.1 with
    | .halt _ => q.2 + 1
    | _ => 1
  have hRaw : Turing.MultiTapeTM.ComputableInPolyTime rawIsHalt
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool := by
    dsimp [rawIsHalt]
    fun_prop
  have hEncode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : PartyAct => encPartyAct a) encPartyAct Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.id' :
      Turing.MultiTapeTM.ComputableInPolyTime id encPartyAct encPartyAct).of_enc_eq
        (encD := Turing.MultiTapeTM.encBits) (g := fun a => encPartyAct a)
        (by intro a; rfl)
  have hRawHalt := hRaw.comp hEncode
  have hIsHalt : Turing.MultiTapeTM.ComputableInPolyTime isHalt
      encPartyAct Turing.MultiTapeTM.encBool := by
    refine hRawHalt.of_enc_eq (g := isHalt) ?_
    intro a
    cases a <;> simp [isHalt, rawIsHalt, encPartyAct, encPartyActFun]
  have hAction : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => q.1.2.2.1) encInput encPartyAct := by
    dsimp [Parsed, encInput, encParsed]
    fun_prop
  have hHalt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => isHalt q.1.2.2.1) encInput Turing.MultiTapeTM.encBool := by
    simpa [Function.comp_def] using hIsHalt.comp hAction
  have hFlag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => q.1.2.2.2) encInput Turing.MultiTapeTM.encBool := by
    dsimp [Parsed, encInput, encParsed]
    fun_prop
  have hHaltFlag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => (isHalt q.1.2.2.1, q.1.2.2.2)) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool) :=
    hHalt.prod hFlag
  have hAnd : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Bool × Bool => p.1 && p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool := by
    fun_prop
  have hCondition : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => isHalt q.1.2.2.1 && q.1.2.2.2)
      encInput Turing.MultiTapeTM.encBool := by
    simpa [Function.comp_def] using hAnd.comp hHaltFlag
  have hAmount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => q.2) encInput Turing.MultiTapeTM.encNat := by
    dsimp [encInput, encParsed]
    fun_prop
  have hActive : Turing.MultiTapeTM.ComputableInPolyTime active encInput
      Turing.MultiTapeTM.encNat := by
    dsimp [active]
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite' hCondition hAmount
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  obtain ⟨TG, SG, hTG, hSG, hGate⟩ := hActive.exists_computableInO
  have hUnary : Turing.MultiTapeTM.ComputableInOWithOutput active encInput
      Turing.MultiTapeTM.encUnary (fun q => TG q + active q) (fun q => SG q + active q) := by
    simpa only [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hGate)
  have hZerosDegree : Turing.MultiTapeTM.ComputableInDegree
      (fun n : ℕ => List.replicate n false) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits 1 1 := by
    let τ := Turing.MultiTapeTM.Internal.WordMachines.mapT (fun _ => false)
    have hrun (n : ℕ) : τ.run τ.q₀ (Turing.MultiTapeTM.encUnary n) =
        List.replicate n false := by
      change (Turing.MultiTapeTM.Internal.WordMachines.mapT (fun _ => false)).run ()
        (List.replicate n true) = List.replicate n false
      rw [Turing.MultiTapeTM.Internal.WordMachines.mapT_run]
      simp
    exact Turing.MultiTapeTM.ComputableInDegree.of_transducer τ fun n => (hrun n).symm
  have hZeros : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun n : ℕ => List.replicate n false) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits (fun n => (Turing.MultiTapeTM.encUnary n).length)
      (fun n => (Turing.MultiTapeTM.encUnary n).length) := hZerosDegree.inO_one
  have hComposite := hZeros.comp_linear hUnary
  have hOutputEq : ∀ q, List.replicate (active q) false = emit q := by
    intro q
    rcases q with ⟨p, L⟩
    rcases p with ⟨nd, sa⟩
    rcases nd with ⟨n, Cd⟩
    rcases Cd with ⟨C, d⟩
    rcases sa with ⟨s, ab⟩
    rcases ab with ⟨act, b⟩
    cases act <;> cases b <;> simp [active, emit, isHalt]
  let T : Parsed × ℕ → ℕ := fun q => TG q + active q
  let S : Parsed × ℕ → ℕ := fun q => SG q + active q
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput emit encInput
      Turing.MultiTapeTM.encBits T S := by
    refine hComposite.of_enc_eq (g := emit) ?_
    intro q
    exact congrArg Turing.MultiTapeTM.encBits (hOutputEq q).symm
  let N : Parsed × ℕ → ℕ := fun q => (encInput q).length + 1
  have hPolySum : Turing.MultiTapeTM.PolyBounded (fun q => (encInput q).length)
      (fun q => TG q + SG q) := hTG.add hSG
  obtain ⟨c₀, k₀, hGateBound⟩ := Turing.MultiTapeTM.PolyBounded.exists_le hPolySum
  refine ⟨k₀, c₀ + 2, T, S, ?_, ?_⟩
  · simpa [emit, encInput, encParsed] using hMachine
  · intro q
    have hN : 1 ≤ N q := by dsimp [N]; omega
    have hPow : 1 ≤ N q ^ k₀ := Nat.one_le_pow _ _ hN
    have hFactor : 1 ≤ factor q := by
      dsimp [factor]
      cases q.1.2.2.1 <;> simp
    have hActiveFactor : active q ≤ factor q := by
      rcases q with ⟨p, L⟩
      rcases p with ⟨nd, sa⟩
      rcases nd with ⟨n, Cd⟩
      rcases Cd with ⟨C, d⟩
      rcases sa with ⟨s, ab⟩
      rcases ab with ⟨act, b⟩
      cases act <;> cases b <;> simp [active, factor, isHalt]
    have hGateAt : TG q + SG q ≤ c₀ * N q ^ k₀ := by
      simpa [N] using hGateBound q
    have hMain : T q + S q ≤ c₀ * N q ^ k₀ + 2 * active q := by
      dsimp [T, S]
      omega
    have hActiveBound : active q ≤ N q ^ k₀ * factor q := by
      calc
        active q ≤ factor q := hActiveFactor
        _ ≤ N q ^ k₀ * factor q := by
          have h := Nat.mul_le_mul_right (factor q) hPow
          simpa using h
    have hPolyBound : c₀ * N q ^ k₀ ≤ c₀ * N q ^ k₀ * factor q := by
      have h := Nat.mul_le_mul_left (N q ^ k₀) hFactor
      have h' := Nat.mul_le_mul_left c₀ h
      simpa [Nat.mul_assoc] using h'
    have hEmitBound : 2 * active q ≤ 2 * N q ^ k₀ * factor q := by
      calc
        2 * active q ≤ 2 * (N q ^ k₀ * factor q) :=
          Nat.mul_le_mul_left 2 hActiveBound
        _ = 2 * N q ^ k₀ * factor q := by rw [Nat.mul_assoc]
    calc
      T q + S q ≤ c₀ * N q ^ k₀ + 2 * active q := hMain
      _ ≤ c₀ * N q ^ k₀ * factor q + 2 * N q ^ k₀ * factor q :=
        Nat.add_le_add hPolyBound hEmitBound
      _ = (c₀ + 2) * N q ^ k₀ * factor q := by ring
      _ = (c₀ + 2) *
          ((Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
                (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
            Turing.MultiTapeTM.encNat q).length + 1) ^ k₀ *
          (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := by
            simp [N, factor, encInput, encParsed]

/--
Copy the output state and action beside the computed zero suffix in linear resources.
-/
private theorem shadowBob_trans_paddingStandalone_makeSuffix_packageOutput :
    ∃ (c : ℕ) (T S :
        shadowBob_trans_paddingStandalone_Parsed × List
            Bool → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun q => ((q.1.2.1, q.1.2.2.1), q.2))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits) T S ∧
      ∀ q, T q + S q ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encBits q).length + 1) := by
  let encA := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
  let encB := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encParsed := Turing.MultiTapeTM.encProd encA encB
  let encPayload := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encBits
  let L : shadowBob_trans_paddingStandalone_Parsed ×
      List Bool → ℕ :=
    fun q => (encPayload q).length
  let T := fun q => L q + L q + L q
  let S := fun q => L q + L q + L q
  have hInput : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst encPayload encParsed L L := by
    simpa [encPayload, encParsed, encA, encB, L] using
      Turing.MultiTapeTM.ComputableInOWithOutput.fst encParsed Turing.MultiTapeTM.encBits
  have hState : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun q : shadowBob_trans_paddingStandalone_Parsed
          × List Bool =>
        q.1.2.1) encPayload encShadowState L L := by
    simpa [Function.comp_def, encPayload, encParsed, encA, encB, L] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.fst encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)).comp_linear
        ((Turing.MultiTapeTM.ComputableInOWithOutput.snd encA encB).comp_linear hInput)
  have hAct : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun q : shadowBob_trans_paddingStandalone_Parsed
          × List Bool =>
        q.1.2.2.1) encPayload encPartyAct L L := by
    simpa [Function.comp_def, encPayload, encParsed, encA, encB, L] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.fst encPartyAct
        Turing.MultiTapeTM.encBool).comp_linear
        ((Turing.MultiTapeTM.ComputableInOWithOutput.snd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)).comp_linear
          ((Turing.MultiTapeTM.ComputableInOWithOutput.snd encA encB).comp_linear hInput))
  have hBits : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd encPayload
      Turing.MultiTapeTM.encBits L L := by
    simpa [encPayload, encParsed, encA, encB, L] using
      Turing.MultiTapeTM.ComputableInOWithOutput.snd encParsed Turing.MultiTapeTM.encBits
  have hOutput : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun q : shadowBob_trans_paddingStandalone_Parsed
          × List Bool =>
        ((q.1.2.1, q.1.2.2.1), q.2)) encPayload
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
        Turing.MultiTapeTM.encBits) T S := by
    simpa [Function.comp_def, T, S, encPayload, encParsed, encA, encB, L] using
      hState.prod hAct |>.prod hBits
  refine ⟨6, T, S, ?_, ?_⟩
  · simpa [encPayload, encParsed, encA, encB] using hOutput
  · intro q
    dsimp [T, S, L, encPayload, encParsed, encA, encB]
    omega

set_option maxHeartbeats 1600000 in
-- The suffix proof normalizes nested encodings and exceeds the default heartbeat budget.
private theorem
    shadowBob_trans_paddingStandalone_makeSuffixProof :
    ∃ (k c : ℕ) (T S :
        shadowBob_trans_paddingStandalone_Parsed → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowBob_trans_paddingStandalone_makeSuffix
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits) T S ∧
      ∀ p, T p + S p ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length +
                1) ^ k *
        (match p.2.2.1 with
          | .halt _ => p.1.1 + p.1.2.2 + 1
          | _ => 1) := by
  obtain ⟨k₁, c₁, T₁, S₁, h₁, h₁Bound⟩ :=
    shadowBob_trans_paddingStandalone_makeSuffix_binaryAmount
  obtain ⟨k₂, c₂, T₂, S₂, h₂, h₂Bound⟩ :=
    shadowBob_trans_paddingStandalone_makeSuffix_emitZeros
  obtain ⟨c₃, T₃, S₃, h₃, h₃Bound⟩ :=
    shadowBob_trans_paddingStandalone_makeSuffix_packageOutput
  let encParsed := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encAmount := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encNat
  let encPayload := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encBits
  let encSuffix := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let amount := fun p :
      shadowBob_trans_paddingStandalone_Parsed =>
    p.1.1 - (p.1.2.1 + 3) * p.1.1.size + p.1.2.2
  let emit := fun q :
      shadowBob_trans_paddingStandalone_Parsed × ℕ =>
    match q.1.2.2.1 with
    | .halt _ => if q.1.2.2.2 then List.replicate q.2 false else []
    | _ => []
  let package := fun q :
      shadowBob_trans_paddingStandalone_Parsed × List Bool =>
    ((q.1.2.1, q.1.2.2.1), q.2)
  let TA := fun p => (encParsed p).length + T₁ p
  let SA := fun p => (encParsed p).length + S₁ p
  let TE := fun p => TA p + T₂ (p, amount p)
  let SE := fun p => SA p + S₂ (p, amount p)
  let TP := fun p => (encParsed p).length + TE p
  let SP := fun p => (encParsed p).length + SE p
  let T := fun p => TP p + T₃ (p, emit (p, amount p))
  let S := fun p => SP p + S₃ (p, emit (p, amount p))
  let hid := Turing.MultiTapeTM.ComputableInOWithOutput.of_eq
    (f := id) (encIn := encParsed) (encMid := encParsed) (fun _ => rfl)
  have hAmountPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p => (p, amount p)) encParsed encAmount TA SA := by
    simpa [amount, TA, SA] using hid.prod h₁
  have hEmitComp : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p => emit (p, amount p)) encParsed Turing.MultiTapeTM.encBits TE SE := by
    simpa [Function.comp_def, amount, emit, TA, SA, TE, SE] using h₂.comp hAmountPair
  have hPayloadPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p => (p, emit (p, amount p))) encParsed encPayload TP SP := by
    simpa [amount, emit, TA, SA, TE, SE, TP, SP] using hid.prod hEmitComp
  have hCompose : Turing.MultiTapeTM.ComputableInOWithOutput
      (package ∘ (fun p => (p, emit (p, amount p)))) encParsed encSuffix T S := by
    simpa [Function.comp_def, amount, emit, package, TA, SA, TE, SE, TP, SP, T, S,
      Nat.add_assoc] using h₃.comp hPayloadPair
  have hEq : ∀ p, package (p, emit (p, amount p)) =
      shadowBob_trans_paddingStandalone_makeSuffix p := by
    intro p
    rcases p with ⟨⟨n, ⟨C_N, d⟩⟩, ⟨sOut, ⟨act, shouldPad⟩⟩⟩
    cases act <;> rfl
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowBob_trans_paddingStandalone_makeSuffix
      encParsed encSuffix T S :=
    hCompose.of_enc_eq (fun p => (congrArg encSuffix (hEq p)).symm)
  obtain ⟨cLA, hLA⟩ := hAmountPair.length_le
  obtain ⟨cLP, hLP⟩ := hPayloadPair.length_le
  let N := fun p => (encParsed p).length + 1
  let f := fun p : shadowBob_trans_paddingStandalone_Parsed =>
    match p.2.2.1 with
    | .halt _ => p.1.1 + p.1.2.2 + 1
    | _ => 1
  let e₂ := (k₁ + 1) * k₂
  let k := k₁ + e₂ + 1
  let A := cLA * (c₁ + 2) + 1
  let B := c₁ + c₂ * A ^ k₂ + 3
  let c := 4 + c₁ + c₂ * A ^ k₂ + c₃ * (cLP * B + 1)
  refine ⟨k, c, T, S, hMachine, ?_⟩
  intro p
  let q := (p, amount p)
  let r := (p, emit q)
  let Q := N p ^ k * f p
  have hN : 1 ≤ N p := by dsimp [N]; omega
  have hf : 1 ≤ f p := by
    dsimp [f]
    cases p.2.2.1 <;> simp
  have h1Cost : T₁ p + S₁ p ≤ c₁ * N p ^ k₁ := by
    simpa [N, encParsed] using h₁Bound p
  have hS₁ : S₁ p ≤ c₁ * N p ^ k₁ := by omega
  have hExpA : 1 ≤ k₁ + 1 := by omega
  have hExpA' : k₁ ≤ k₁ + 1 := by omega
  have hNExpA : N p ≤ N p ^ (k₁ + 1) := by
    calc
      N p = N p ^ 1 := by simp
      _ ≤ N p ^ (k₁ + 1) := Nat.pow_le_pow_right (by omega : 0 < N p) hExpA
  have hNExpA' : N p ^ k₁ ≤ N p ^ (k₁ + 1) := by
    exact Nat.pow_le_pow_right (by omega : 0 < N p) hExpA'
  have hOneExpA : 1 ≤ N p ^ (k₁ + 1) := by
    exact Nat.one_le_pow _ _ (by omega)
  have hSpaceA : SA p + 1 ≤ (c₁ + 2) * N p ^ (k₁ + 1) := by
    dsimp [SA]
    have hlen : (encParsed p).length ≤ N p := by dsimp [N]; omega
    nlinarith
  have hAmountLength : (encAmount q).length + 1 ≤ A * N p ^ (k₁ + 1) := by
    have hlen := hLA p
    have hlen' : (encAmount q).length ≤ cLA * (SA p + 1) := by
      simpa only [q, amount] using hlen
    calc
      _ ≤ cLA * (SA p + 1) + 1 := by omega
      _ ≤ cLA * ((c₁ + 2) * N p ^ (k₁ + 1)) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cLA hSpaceA) 1
      _ ≤ A * N p ^ (k₁ + 1) := by
        dsimp [A]
        nlinarith [hOneExpA]
  have hAmountSmall : amount p ≤ p.1.1 + p.1.2.2 := by
    dsimp [amount]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  have hFactor :
      (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) ≤ f p := by
    dsimp [q, f]
    cases hact : p.2.2.1 <;> simp_all
  have h2Cost : T₂ q + S₂ q ≤ c₂ * A ^ k₂ * N p ^ e₂ * f p := by
    calc
      _ ≤ c₂ * ((encAmount q).length + 1) ^ k₂ *
          (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := h₂Bound q
      _ ≤ c₂ * (A * N p ^ (k₁ + 1)) ^ k₂ *
          (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := by
        exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hAmountLength k₂))
      _ ≤ c₂ * (A * N p ^ (k₁ + 1)) ^ k₂ * f p :=
        Nat.mul_le_mul_left _ hFactor
      _ = c₂ * A ^ k₂ * N p ^ e₂ * f p := by
        rw [mul_pow, pow_mul]
        ring
  have hExpK : 1 ≤ k := by dsimp [k, e₂]; omega
  have hExpK₁ : k₁ ≤ k := by dsimp [k, e₂]; omega
  have hExpK₂ : e₂ ≤ k := by dsimp [k, e₂]; omega
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      1 ≤ N p ^ k := Nat.one_le_pow _ _ (by omega)
      _ ≤ N p ^ k * f p := Nat.le_mul_of_pos_right _ (by omega : 0 < f p)
  have hNQ : N p ≤ Q := by
    dsimp [Q]
    calc
      N p = N p ^ 1 := by simp
      _ ≤ N p ^ k := Nat.pow_le_pow_right (by omega : 0 < N p) hExpK
      _ ≤ N p ^ k * f p := Nat.le_mul_of_pos_right _ (by omega : 0 < f p)
  have hN₁Q : N p ^ k₁ ≤ Q := by
    dsimp [Q]
    calc
      N p ^ k₁ ≤ N p ^ k := Nat.pow_le_pow_right (by omega : 0 < N p) hExpK₁
      _ ≤ N p ^ k * f p := Nat.le_mul_of_pos_right _ (by omega : 0 < f p)
  have hN₂Q : N p ^ e₂ * f p ≤ Q := by
    dsimp [Q]
    exact Nat.mul_le_mul_right (f p)
      (Nat.pow_le_pow_right (by omega : 0 < N p) hExpK₂)
  have h2Scaled : T₂ q + S₂ q ≤ c₂ * A ^ k₂ * Q := by
    calc
      T₂ q + S₂ q ≤ c₂ * A ^ k₂ * (N p ^ e₂ * f p) := by
        simpa [Nat.mul_assoc] using h2Cost
      _ ≤ c₂ * A ^ k₂ * Q := Nat.mul_le_mul_left (c₂ * A ^ k₂) hN₂Q
  have hSpaceP : SP p + 1 ≤ B * Q := by
    have hS₂ : S₂ q ≤ c₂ * A ^ k₂ * Q := by omega
    dsimp [SP, SE, SA, B]
    have hlen : (encParsed p).length ≤ N p := by dsimp [N]; omega
    have hS₁Q : S₁ p ≤ c₁ * Q := by
      exact hS₁.trans (Nat.mul_le_mul_left c₁ hN₁Q)
    nlinarith [hNQ, hQ, hS₁Q, hS₂]
  have hPayloadLength : (encPayload r).length + 1 ≤ (cLP * B + 1) * Q := by
    have hlen := hLP p
    have hlen' : (encPayload r).length ≤ cLP * (SP p + 1) := by
      simpa only [r] using hlen
    calc
      _ ≤ cLP * (SP p + 1) + 1 := by omega
      _ ≤ cLP * (B * Q) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cLP hSpaceP) 1
      _ ≤ (cLP * B + 1) * Q := by
        dsimp [B]
        nlinarith [hQ]
  have h3Cost : T₃ r + S₃ r ≤ c₃ * (cLP * B + 1) * Q := by
    calc
      _ ≤ c₃ * ((encPayload r).length + 1) := h₃Bound r
      _ ≤ c₃ * ((cLP * B + 1) * Q) :=
        Nat.mul_le_mul_left c₃ hPayloadLength
      _ = c₃ * (cLP * B + 1) * Q := by ring
  have hAll : T p + S p ≤ 4 * (encParsed p).length +
      (T₁ p + S₁ p) + (T₂ q + S₂ q) + (T₃ r + S₃ r) := by
    simp only [T, S, TP, SP, TE, SE, TA, SA, q, r]
    omega
  have h1Scaled : T₁ p + S₁ p ≤ c₁ * Q :=
    h1Cost.trans (Nat.mul_le_mul_left c₁ hN₁Q)
  calc
    T p + S p ≤ 4 * (encParsed p).length +
        (T₁ p + S₁ p) + (T₂ q + S₂ q) + (T₃ r + S₃ r) := hAll
    _ ≤ 4 * Q + c₁ * Q + c₂ * A ^ k₂ * Q +
        c₃ * (cLP * B + 1) * Q := by
      have hlenQ : (encParsed p).length ≤ Q := by
        calc
          (encParsed p).length ≤ N p := by dsimp [N]; omega
          _ ≤ Q := hNQ
      nlinarith [h1Scaled, h2Scaled, h3Cost, hlenQ]
    _ = c * Q := by
      dsimp [c, B]
      ring
    _ = c * N p ^ k * f p := by
      simp [Q, N, f, Nat.mul_assoc]

/--
Copy the output state and action, appending an already computed suffix only to a halt output, in
linear time and space in the encoded input.
-/
private theorem
    shadowBob_trans_paddingStandalone_appendSuffixProof :
    ∃ (c : ℕ) (T S :
        shadowBob_trans_paddingStandalone_WithSuffix → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowBob_trans_paddingStandalone_appendSuffix
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) T S ∧
      ∀ p, T p + S p ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits p).length + 1) := by
  let encInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let L : shadowBob_trans_paddingStandalone_WithSuffix → ℕ :=
    fun p => (encInput p).length
  let rawEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  let rawLen : List Bool × List Bool → ℕ := fun p => (rawEnc p).length
  let rawAppendSuffix : (List Bool × List Bool) → List Bool := fun p =>
    if p.1.headD false then p.1
    else if p.1.tail.headD false then false :: true :: (p.1.drop 2 ++ p.2)
    else p.1
  let appendAct : PartyAct × List Bool → PartyAct := fun p =>
    match p.1 with
    | .send b => .send b
    | .halt out => .halt (out ++ p.2)
    | .stuck => .stuck
  let toRaw : PartyAct × List Bool → List Bool × List Bool :=
    fun p => (encPartyAct p.1, p.2)
  have hfst : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    simpa [rawEnc, rawLen] using
      Turing.MultiTapeTM.ComputableInOWithOutput.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hsnd : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    simpa [rawEnc, rawLen] using
      Turing.MultiTapeTM.ComputableInOWithOutput.snd
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hheadF : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => w.headD false) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBool (fun w => w.length) (fun w => w.length) :=
    Turing.MultiTapeTM.Internal.DecoderWords.bool_degree.inO_one
  have htail : Turing.MultiTapeTM.ComputableInOWithOutput List.tail Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits (fun w => w.length) (fun w => w.length) :=
    Turing.MultiTapeTM.Internal.DecoderWords.tail_degree.inO_one
  have hfirst : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.headD false) rawEnc
      Turing.MultiTapeTM.encBool rawLen rawLen := by
    simpa [rawEnc, rawLen, Function.comp_def] using hheadF.comp_linear hfst
  have htailCode : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.tail) rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    simpa [rawEnc, rawLen, Function.comp_def] using htail.comp_linear hfst
  have hsecond : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.tail.headD false) rawEnc
      Turing.MultiTapeTM.encBool rawLen rawLen := by
    simpa [rawEnc, rawLen, Function.comp_def] using hheadF.comp_linear htailCode
  have hdrop : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.drop 2) rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    have h := htail.comp_linear htailCode
    exact h.of_enc_eq (encC := Turing.MultiTapeTM.encBits)
      (g := fun p => p.1.drop 2) (by
        intro p
        rcases p with ⟨w, s⟩
        cases w <;> simp [List.drop])
  have hjoined : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.drop 2 ++ p.2) rawEnc
      Turing.MultiTapeTM.encBits (fun p => rawLen p + rawLen p)
      (fun p => rawLen p + rawLen p) :=
    hdrop.append hsnd (fun _ => rfl)
  have hprefix : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun _ : List Bool × List Bool => ([false, true] : List Bool))
      rawEnc Turing.MultiTapeTM.encBits rawLen rawLen :=
    Turing.MultiTapeTM.ComputableInOWithOutput.const [false, true]
  have hprepend : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => [false, true] ++ (p.1.drop 2 ++ p.2))
      rawEnc Turing.MultiTapeTM.encBits
      (fun p => rawLen p + (rawLen p + rawLen p))
      (fun p => rawLen p + (rawLen p + rawLen p)) :=
    hprefix.append hjoined (fun _ => rfl)
  have hinner := Turing.MultiTapeTM.ComputableInOWithOutput.ite hsecond hprepend hfst
  have hall := Turing.MultiTapeTM.ComputableInOWithOutput.ite hfirst hfst hinner
  have hRaw0 := hall.of_enc_eq (encC := Turing.MultiTapeTM.encBits)
    (g := rawAppendSuffix) (by intro p; rfl)
  have hRaw : Turing.MultiTapeTM.ComputableInOWithOutput
      rawAppendSuffix rawEnc Turing.MultiTapeTM.encBits
      (fun p => 5 * rawLen p) (fun p => 5 * rawLen p) := by
    apply hRaw0.mono_le
    · intro p
      split_ifs <;> omega
    · intro p
      split_ifs <;> omega
  have hRawPull : Turing.MultiTapeTM.ComputableInOWithOutput (rawAppendSuffix ∘ toRaw)
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun p => 5 * (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits p).length)
      (fun p => 5 * (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits
          p).length) := by
    simpa [rawEnc, rawLen, toRaw, Function.comp_def, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply] using
      hRaw.of_encIn_eq (encD := Turing.MultiTapeTM.encProd encPartyAct
        Turing.MultiTapeTM.encBits) (g := toRaw) (by
          intro p
          simp [toRaw, rawEnc, Turing.MultiTapeTM.encProd_apply,
            Turing.MultiTapeTM.encBits_apply])
  have hAction0 := hRawPull.of_enc_eq (encC := encPartyAct) (g := appendAct) (by
    intro p
    rcases p with ⟨act, suff⟩
    cases act <;> simp [appendAct, rawAppendSuffix, toRaw, encPartyAct, encPartyActFun,
      List.drop])
  have hAction : Turing.MultiTapeTM.ComputableInOWithOutput appendAct
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits) encPartyAct
      (fun p => 5 * (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits p).length)
      (fun p => 5 * (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits
          p).length) := by
    simpa [toRaw, Function.comp_def, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply] using hAction0
  have hFirstPair : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst encInput
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct) L L := by
    simpa [encInput, L] using
      Turing.MultiTapeTM.ComputableInOWithOutput.fst
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  have hState : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : shadowBob_trans_paddingStandalone_WithSuffix =>
        p.1.1) encInput encShadowState L L := by
    simpa [Function.comp_def, encInput, L] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.fst encShadowState encPartyAct).comp_linear
        hFirstPair
  have hAct : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : shadowBob_trans_paddingStandalone_WithSuffix =>
        p.1.2) encInput encPartyAct L L := by
    simpa [Function.comp_def, encInput, L] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.snd encShadowState encPartyAct).comp_linear
        hFirstPair
  have hSuffix : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd encInput
      Turing.MultiTapeTM.encBits L L := by
    simpa [encInput, L] using
      Turing.MultiTapeTM.ComputableInOWithOutput.snd
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  have hActPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : shadowBob_trans_paddingStandalone_WithSuffix =>
        (p.1.2, p.2)) encInput
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits)
      (fun p => L p + L p) (fun p => L p + L p) :=
    hAct.prod hSuffix
  let cost := fun p => L p + ((L p + L p) +
    5 * (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits
      (p.1.2, p.2)).length)
  have hTotal : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : shadowBob_trans_paddingStandalone_WithSuffix =>
        (p.1.1, appendAct (p.1.2, p.2))) encInput
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct) cost cost := by
    simpa [cost, Function.comp_def] using hState.prod (hAction.comp hActPair)
  have hMidLen (p :
      shadowBob_trans_paddingStandalone_WithSuffix) :
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits
        (p.1.2, p.2)).length ≤ L p := by
    simp only [L, encInput, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encBits_apply]
    omega
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowBob_trans_paddingStandalone_appendSuffix
      encInput (Turing.MultiTapeTM.encProd encShadowState encPartyAct) cost cost :=
    hTotal.of_enc_eq (encC := Turing.MultiTapeTM.encProd encShadowState encPartyAct)
      (g := shadowBob_trans_paddingStandalone_appendSuffix)
      (by intro p; rfl)
  refine ⟨16, cost, cost, hMachine, ?_⟩
  intro p
  dsimp [cost]
  have hmid := hMidLen p
  dsimp [L, encInput] at hmid ⊢
  omega

/--
Compute the padding postprocessor uniformly, with a polynomial overhead in its encoded input size
and a linear charge for writing the halt-only zero suffix.
-/
private theorem shadowBob_trans_paddingStandalone
    : ∃ (k c : ℕ) (TF SF :
        ((List Bool × (ShadowState × Option Bool)) ×
          (ShadowState × (PartyAct × Bool))) → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowBobPaddingPostprocess
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool)
        (sOut : ShadowState) (act : PartyAct) (shouldPad : Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let z := ((w, (s, ev)), (sOut, (act, shouldPad)))
        TF z + SF z ≤ c *
          ((Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) z).length +
                  1) ^ k *
          (match (shadowBobPaddingPostprocess z).2 with
            | .halt _ => s.nBin + d + 1
            | _ => 1) := by
  obtain ⟨k₁, c₁, T₁, S₁, h₁, h₁Bound⟩ :=
    shadowBob_trans_paddingStandalone_parseHeader
  obtain ⟨k₂, c₂, T₂, S₂, h₂, h₂Bound⟩ :=
    shadowBob_trans_paddingStandalone_makeSuffixProof
  obtain ⟨c₃, T₃, S₃, h₃, h₃Bound⟩ :=
    shadowBob_trans_paddingStandalone_appendSuffixProof
  let parse := shadowBob_trans_paddingStandalone_parse
  let makeSuffix :=
    shadowBob_trans_paddingStandalone_makeSuffix
  let appendSuffix :=
    shadowBob_trans_paddingStandalone_appendSuffix
  let encInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) )
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
    )
  let encParsed := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encSuffix := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let encOut := Turing.MultiTapeTM.encProd encShadowState encPartyAct
  let T := fun z => T₁ z + T₂ (parse z) + T₃ (makeSuffix (parse z))
  let S := fun z => S₁ z + S₂ (parse z) + S₃ (makeSuffix (parse z))
  have hCompose : Turing.MultiTapeTM.ComputableInOWithOutput
      (appendSuffix ∘ makeSuffix ∘ parse) encInput encOut T S := by
    simpa [Function.comp_def, T, S, parse, makeSuffix, appendSuffix, Nat.add_assoc] using
      h₃.comp (h₂.comp h₁)
  have hEq : ∀ z, (appendSuffix ∘ makeSuffix ∘ parse) z =
      shadowBobPaddingPostprocess z := by
    intro z
    rcases z with ⟨⟨w, ⟨s₀, ev⟩⟩, ⟨sOut, ⟨act, shouldPad⟩⟩⟩
    cases act <;> rfl
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowBobPaddingPostprocess encInput encOut T S :=
    hCompose.of_enc_eq (fun z => (congrArg encOut (hEq z)).symm)
  obtain ⟨cL, hL⟩ := h₁.length_le
  obtain ⟨cL₂, hL₂⟩ := h₂.length_le
  let A := cL * c₁ + cL + 1
  let k := k₁ * (k₂ + 1) + 1
  let c := c₁ + c₂ * A ^ k₂ +
    c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ + 1
  refine ⟨k, c, T, S, hMachine, ?_⟩
  intro m C_N d n r s ev sOut act shouldPad
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let z := ((w, (s, ev)), (sOut, (act, shouldPad)))
  let p := parse z
  let f := match (shadowBobPaddingPostprocess z).2 with
    | .halt _ => s.nBin + d + 1
    | _ => 1
  let N := (encInput z).length + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hParseCost : T₁ z + S₁ z ≤ c₁ * N ^ k₁ := by
    simpa only [N] using h₁Bound z
  have hParseOut : (encParsed p).length + 1 ≤ A * N ^ k₁ := by
    have hspace : S₁ z ≤ c₁ * N ^ k₁ := by omega
    have hlen : (encParsed p).length ≤ cL * (S₁ z + 1) := by
      change (encParsed (parse z)).length ≤ cL * (S₁ z + 1)
      exact hL z
    have hspace' : S₁ z + 1 ≤ c₁ * N ^ k₁ + 1 := Nat.add_le_add_right hspace 1
    have hmul := Nat.mul_le_mul_left cL hspace'
    have hpow : 1 ≤ N ^ k₁ := Nat.one_le_pow k₁ N (by omega)
    calc
      _ ≤ cL * (S₁ z + 1) + 1 := Nat.add_le_add_right hlen 1
      _ ≤ cL * (c₁ * N ^ k₁ + 1) + 1 := Nat.add_le_add_right hmul 1
      _ ≤ A * N ^ k₁ := by dsimp [A]; nlinarith
  have hpBound : T₂ p + S₂ p ≤ c₂ *
      ((encParsed p).length + 1) ^ k₂ * f := by
    have h0 := h₂Bound p
    have hfield : p.1.1 = s.nBin ∧ p.1.2.2 = d := by
      simp [p, parse, shadowBob_trans_paddingStandalone_parse,
        z, w, sdNat, decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
    have hF : (match p.2.2.1 with
        | .halt _ => p.1.1 + p.1.2.2 + 1
        | _ => 1) = f := by
      rw [hfield.1, hfield.2]
      change (match act with
        | .halt _ => s.nBin + d + 1
        | _ => 1) = f
      cases act <;> rfl
    rw [hF] at h0
    exact h0
  have hf : 1 ≤ f := by
    dsimp [f]
    cases (shadowBobPaddingPostprocess z).2 <;> simp
  have hSuffixOut : (encSuffix (makeSuffix p)).length + 1 ≤
      (cL₂ * c₂ + cL₂ + 2) * (A * N ^ k₁) ^ k₂ * f := by
    have hspace : S₂ p ≤ c₂ * ((encParsed p).length + 1) ^ k₂ * f := by
      have : T₂ p + S₂ p ≤ c₂ * ((encParsed p).length + 1) ^ k₂ * f := hpBound
      omega
    have hlen := hL₂ p
    have hNpow : 1 ≤ ((encParsed p).length + 1) ^ k₂ := by
      exact Nat.one_le_pow k₂ ((encParsed p).length + 1) (by omega)
    calc
      _ ≤ cL₂ * (S₂ p + 1) + 1 := Nat.add_le_add_right hlen 1
      _ ≤ cL₂ * (c₂ * ((encParsed p).length + 1) ^ k₂ * f + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cL₂ (Nat.add_le_add_right hspace 1)) 1
      _ ≤ (cL₂ * c₂ + cL₂ + 2) * ((encParsed p).length + 1) ^ k₂ * f := by
        have hprod : 1 ≤ ((encParsed p).length + 1) ^ k₂ * f := by
          calc
            1 ≤ ((encParsed p).length + 1) ^ k₂ := hNpow
            _ ≤ ((encParsed p).length + 1) ^ k₂ * f :=
              Nat.le_mul_of_pos_right _ (by omega : 0 < f)
        nlinarith [hprod]
      _ ≤ (cL₂ * c₂ + cL₂ + 2) * (A * N ^ k₁) ^ k₂ * f := by
        exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hParseOut k₂))
  have hParseScaled : T₁ z + S₁ z ≤ c₁ * N ^ k * f := by
    have hexp : k₁ ≤ k := by
      dsimp [k]
      calc
        k₁ = k₁ * 1 := by omega
        _ ≤ k₁ * (k₂ + 1) := Nat.mul_le_mul_left k₁ (by omega)
        _ ≤ k₁ * (k₂ + 1) + 1 := Nat.le_add_right _ _
    have hp : N ^ k₁ ≤ N ^ k :=
      Nat.pow_le_pow_right (by omega : 0 < N) hexp
    calc
      _ ≤ c₁ * N ^ k₁ := hParseCost
      _ ≤ c₁ * N ^ k₁ * f := Nat.le_mul_of_pos_right _ (by omega : 0 < f)
      _ ≤ c₁ * N ^ k * f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
  have hTailExp : k₁ * k₂ ≤ k := by
    dsimp [k]
    calc
      k₁ * k₂ ≤ k₁ * (k₂ + 1) := Nat.mul_le_mul_left k₁ (by omega)
      _ ≤ k₁ * (k₂ + 1) + 1 := Nat.le_add_right _ _
  have hPostCost : T₃ (makeSuffix p) + S₃ (makeSuffix p) ≤
      c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ *
        N ^ k * f := by
    have h := h₃Bound (makeSuffix p)
    have hPow : (A * N ^ k₁) ^ k₂ = A ^ k₂ * N ^ (k₁ * k₂) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    calc
      _ ≤ c₃ * ((encSuffix (makeSuffix p)).length + 1) := h
      _ ≤ c₃ * ((cL₂ * c₂ + cL₂ + 2) *
          (A * N ^ k₁) ^ k₂ * f) := Nat.mul_le_mul_left c₃ hSuffixOut
      _ ≤ c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ *
          N ^ k * f := by
        have hNpow := Nat.pow_le_pow_right (by omega : 0 < N) hTailExp
        calc
          _ = (c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ (k₁ * k₂)) * f := by
            rw [hPow]
            ring
          _ ≤ (c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k) * f :=
            Nat.mul_le_mul_right f
              (Nat.mul_le_mul_left _ hNpow)
          _ = c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k * f := by ring
  have hp2'' : T₂ p + S₂ p ≤ c₂ * A ^ k₂ * N ^ k * f := by
    calc
      _ ≤ c₂ * ((encParsed p).length + 1) ^ k₂ * f := hpBound
      _ ≤ c₂ * (A * N ^ k₁) ^ k₂ * f := by
        exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hParseOut k₂))
      _ = c₂ * A ^ k₂ * N ^ (k₁ * k₂) * f := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
        ring
      _ ≤ c₂ * A ^ k₂ * N ^ k * f := by
        have hPowN := Nat.pow_le_pow_right (by omega : 0 < N) hTailExp
        exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left (c₂ * A ^ k₂) hPowN)
  have hAll : T z + S z ≤ c * N ^ k * f := by
    have hsum : T z + S z =
        (T₁ z + S₁ z) + (T₂ p + S₂ p) + (T₃ (makeSuffix p) + S₃ (makeSuffix p)) := by
      change (T₁ z + T₂ p + T₃ (makeSuffix p)) + (S₁ z + S₂ p + S₃ (makeSuffix p)) = _
      omega
    have hc : c * N ^ k * f =
        c₁ * N ^ k * f + c₂ * A ^ k₂ * N ^ k * f +
          c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k * f + N ^ k * f := by
      simp only [c]
      ring
    rw [hsum, hc]
    have : 0 ≤ N ^ k * f := Nat.zero_le _
    omega
  exact hAll

/--
Compute the
halt-only zero padding from the input header and bound its cost using the core's polynomial output
length.
-/
private theorem shadowBob_trans_padding
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (qCore : Polynomial ℕ) (TF₀ SF₀ :
      (List Bool × (ShadowState × Option Bool)) → ℕ)
    (hCore : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowBobTransitionCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TF₀ SF₀)
    (hCoreBound : ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState)
        (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TF₀ (w, (s, ev)) + SF₀ (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length)) :
    ∃ (qPad : Polynomial ℕ),
      ∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput
        shadowBobPaddingPostprocess
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let a := (w, (s, ev))
        let v := shadowBobTransitionCore P D_P C_P a
        let x := s.κ + C_N + w.length + (encShadowState s).length
        TF ((a, v)) + SF ((a, v)) ≤ qPad.eval x *
          (match (shadowBobPaddingPostprocess (a, v)).2 with
            | .halt _ => s.nBin + d + 1
            | _ => 1) := by
  obtain ⟨kPad, cPad, TF, SF, hPad, hPadCost⟩ :=
    shadowBob_trans_paddingStandalone
  obtain ⟨cCore, _hCoreMachine, hCoreLength⟩ := hCore
  let qSize : Polynomial ℕ :=
    Polynomial.C 10 * (Polynomial.X + 1) + Polynomial.C cCore * (qCore + 1)
  let qPad : Polynomial ℕ := Polynomial.C cPad * qSize ^ kPad
  refine ⟨qPad, TF, SF, hPad, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let a := (w, (s, ev))
  let v := shadowBobTransitionCore P D_P C_P a
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hHeaderLen :
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) a).length ≤
        2 * x + 4 := by
    have hOpt : (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length ≤ 2 := by
      cases ev <;> simp [Turing.MultiTapeTM.encSilentOption]
    have hWS : w.length + (encShadowState s).length ≤ x := by
      dsimp [x]
      omega
    simp only [Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encBits_apply]
    nlinarith
  have hCoreAt : TF₀ a + SF₀ a ≤ qCore.eval x := by
    simpa [a, w, x] using hCoreBound m C_N d n r s ev
  have hSpace : SF₀ a ≤ qCore.eval x := by omega
  have hCoreOutLen :
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool) v).length ≤
        cCore * (qCore.eval x + 1) := by
    calc
      _ ≤ cCore * (SF₀ a + 1) := hCoreLength a
      _ ≤ cCore * (qCore.eval x + 1) :=
        Nat.mul_le_mul_left cCore (Nat.add_le_add_right hSpace 1)
  have hPairLen :
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        (a, v)).length + 1 ≤ qSize.eval x := by
    rw [Turing.MultiTapeTM.length_encProd]
    simp only
    have hOuter :
        2 * (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) a).length + 2 ≤
          10 * (x + 1) := by omega
    have hPoly : qSize.eval x =
        10 * (x + 1) + cCore * (qCore.eval x + 1) := by
      simp [qSize, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
    calc
      _ ≤ 10 * (x + 1) + cCore * (qCore.eval x + 1) := by
        have hBoth := Nat.add_le_add hOuter hCoreOutLen
        omega
      _ = qSize.eval x := hPoly.symm
  have hCost : TF (a, v) + SF (a, v) ≤
      cPad *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
          (a, v)).length + 1) ^ kPad *
        (match (shadowBobPaddingPostprocess (a, v)).2 with
          | .halt _ => s.nBin + d + 1
          | _ => 1) := by
    have hv : (v.1, (v.2.1, v.2.2)) = v := by
      cases v with
      | mk sOut rest =>
        cases rest
        rfl
    simpa only [a, hv] using hPadCost m C_N d n r s ev v.1 v.2.1 v.2.2
  have hPow :
      ((Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        ((w, (s, ev)), v)).length + 1) ^ kPad ≤ qSize.eval x ^ kPad :=
    Nat.pow_le_pow_left hPairLen kPad
  have hFactorPos :
      1 ≤ (match (shadowBobPaddingPostprocess
          ((w, (s, ev)), v)).2 with
        | .halt _ => s.nBin + d + 1
        | _ => 1) := by
    cases (shadowBobPaddingPostprocess
      ((w, (s, ev)), v)).2 <;> simp
  calc
    TF ((w, (s, ev)), v) + SF ((w, (s, ev)), v) ≤
        cPad * (qSize.eval x ^ kPad) *
          (match (shadowBobPaddingPostprocess
              ((w, (s, ev)), v)).2 with
            | .halt _ => s.nBin + d + 1
            | _ => 1) := by
      calc
        _ ≤ cPad *
            ((Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
                (Turing.MultiTapeTM.encProd encShadowState
                  (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
              ((w, (s, ev)), v)).length + 1) ^ kPad *
            (match (shadowBobPaddingPostprocess
                ((w, (s, ev)), v)).2 with
              | .halt _ => s.nBin + d + 1
              | _ => 1) := by
          simpa [a] using hCost
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPow)
    _ = qPad.eval x *
        (match (shadowBobPaddingPostprocess
            ((w, (s, ev)), v)).2 with
          | .halt _ => s.nBin + d + 1
          | _ => 1) := by
      simp [qPad, qSize, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X]

/--
Compose the
resource-bounded unpadded activation with its halt-padding postprocessor and combine their
    bounds.
-/
private theorem shadowBob_trans_compose
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (qCore : Polynomial ℕ) (TF₀ SF₀ :
      (List Bool × (ShadowState × Option Bool)) → ℕ)
    (hCore : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowBobTransitionCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TF₀ SF₀)
    (hCoreBound : ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState)
        (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TF₀ (w, (s, ev)) + SF₀ (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length))
    (qPad : Polynomial ℕ) (TF SF :
      ((List Bool × (ShadowState × Option Bool)) ×
        (ShadowState × (PartyAct × Bool))) → ℕ)
    (hPad : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowBobPaddingPostprocess
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF)
    (hPadBound : ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState)
        (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let a := (w, (s, ev))
        let v := shadowBobTransitionCore P D_P C_P a
        let x := s.κ + C_N + w.length + (encShadowState s).length
        TF ((a, v)) + SF ((a, v)) ≤ qPad.eval x *
          (match (shadowBobPaddingPostprocess (a, v)).2 with
            | .halt _ => s.nBin + d + 1
            | _ => 1))
    (hFactor : ∀ a, shadowBobStep P D_P C_P a =
      shadowBobPaddingPostprocess
        (a, shadowBobTransitionCore P D_P C_P a)) :
    ∃ (qAct : Polynomial ℕ),
      ∃ TF' SF', Turing.MultiTapeTM.ComputableInOWithOutput (shadowBobStep P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF' SF' ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TF' (w, (s, ev)) + SF' (w, (s, ev)) ≤
            qAct.eval (s.κ + C_N + w.length + (encShadowState s).length) *
              (match (shadowBobStep P D_P C_P (w, (s, ev))).2 with
                | .halt _ => s.nBin + d + 1
                | _ => 1) := by
  let encA := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encV := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let core := shadowBobTransitionCore P D_P C_P
  let pad := shadowBobPaddingPostprocess
  let qAct := Polynomial.C 4 * Polynomial.X + Polynomial.C 8 + qCore + qPad
  let TF' := fun a => (encA a).length + TF₀ a + TF (a, core a)
  let SF' := fun a => (encA a).length + SF₀ a + SF (a, core a)
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput (fun a => (a, core a)) encA
      (Turing.MultiTapeTM.encProd encA encV)
      (fun a => (encA a).length + TF₀ a) (fun a => (encA a).length + SF₀ a) := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := encA)).prod hCore
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (fun a => pad (a, core a)) encA
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
      (fun a => (encA a).length + TF₀ a + TF (a, core a))
      (fun a => (encA a).length + SF₀ a + SF (a, core a)) := by
    simpa only [Function.comp_def, Nat.add_assoc] using hPad.comp hPair
  refine ⟨qAct, TF', SF', ?_, ?_⟩
  · exact hComp.of_enc_eq (fun a =>
      congrArg (Turing.MultiTapeTM.encProd encShadowState encPartyAct) (hFactor a))
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    let a := (w, (s, ev))
    let v := core a
    let x := s.κ + C_N + w.length + (encShadowState s).length
    let f := match (shadowBobStep P D_P C_P a).2 with
      | .halt _ => s.nBin + d + 1
      | _ => 1
    have hCoreAt : TF₀ a + SF₀ a ≤ qCore.eval x := by
      simpa [w, a, x] using hCoreBound m C_N d n r s ev
    have hPadAt0 := hPadBound m C_N d n r s ev
    dsimp only at hPadAt0
    have hPadAt : TF (a, v) + SF (a, v) ≤ qPad.eval x * f := by
      rw [← hFactor a] at hPadAt0
      simpa [w, a, v, x, f] using hPadAt0
    have hFactorPos : 1 ≤ f := by
      cases hstep : (shadowBobStep P D_P C_P a).2 <;> simp [f, hstep]
    have hEncExact : (encA a).length ≤
        2 * w.length + 2 * (encShadowState s).length + 4 := by
      simp only [encA, a, Turing.MultiTapeTM.length_encProd,
        Turing.MultiTapeTM.encBits_apply]
      cases ev <;> simp [Turing.MultiTapeTM.encSilentOption, Cslib.Encoding.encBool] <;> omega
    have hEnc : (encA a).length ≤ 2 * x + 4 := by
      dsimp [x] at *
      omega
    have hEncScaled : 2 * (encA a).length ≤ (4 * x + 8) * f := by
      calc
        2 * (encA a).length ≤ 4 * x + 8 := by omega
        _ ≤ (4 * x + 8) * f :=
          Nat.le_mul_of_pos_right _ (by omega : 0 < f)
    have hCoreScaled : qCore.eval x ≤ qCore.eval x * f :=
      Nat.le_mul_of_pos_right _ (by omega : 0 < f)
    have hAggregate :
        2 * (encA a).length + qCore.eval x + qPad.eval x * f ≤
          ((4 * x + 8) + qCore.eval x + qPad.eval x) * f := by
      calc
        _ ≤ (4 * x + 8) * f + qCore.eval x * f + qPad.eval x * f := by
          exact Nat.add_le_add (Nat.add_le_add hEncScaled hCoreScaled) le_rfl
        _ = ((4 * x + 8) + qCore.eval x + qPad.eval x) * f := by ring
    have hPoly :
        ((4 * x + 8) + qCore.eval x + qPad.eval x) = qAct.eval x := by
      simp only [qAct, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    have hCost : TF' (w, (s, ev)) + SF' (w, (s, ev)) =
        2 * (encA a).length + (TF₀ a + SF₀ a) + (TF (a, v) + SF (a, v)) := by
      simp only [TF', SF', a, v]
      omega
    calc
      TF' (w, (s, ev)) + SF' (w, (s, ev)) =
          2 * (encA a).length + (TF₀ a + SF₀ a) + (TF (a, v) + SF (a, v)) := hCost
      _ ≤ 2 * (encA a).length + qCore.eval x + qPad.eval x * f := by omega
      _ ≤ qAct.eval x * f := by rw [← hPoly]; exact hAggregate

/--
Replacing each
unpadded `finish` action by its GL bits followed by the prescribed zeros recovers the source
activation, while the inner `.stuck` branch remains the unpadded `.halt []`.
-/
private theorem shadowBob_trans_factorization
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ a, shadowBobStep P D_P C_P a =
      shadowBobPaddingPostprocess
        (a, shadowBobTransitionCore P D_P C_P a) := by
  rintro ⟨w, s, ev⟩
  unfold shadowBobStep shadowBobTransitionCore shadowBobPaddingPostprocess
  extract_lets w1 s1 ev1 dm dc dd dn dβ C_N d rest n κ sA sB msgL keyL ℓ M padBit padPairs b T PB
    fin s₁ s₂ j lo buf counted ctr evIn r k1 k2 fin2 w3 s3 dm3 dc3 dd3 C_N3 d3 n3
  by_cases h0 : s₂.phase = 0
  · simp only [ite_eq_left h0]
  by_cases h1 : s₂.phase = 1
  · simp only [ite_eq_right h0, ite_eq_left h1]
  by_cases h2 : s₂.phase = 2
  · by_cases hc : ctr < msgL ∧ ctr % 2 = 1
    · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left hc]
      cases r.2 <;> rfl
    by_cases hc2 : ctr = msgL ∧ msgL % 2 = 1
    · by_cases hp : padBit = 1
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
          ite_eq_right hc, ite_eq_left hc2, ite_eq_left hp]
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
          ite_eq_right hc, ite_eq_left hc2, ite_eq_right hp]; rfl
    · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
        ite_eq_right hc, ite_eq_right hc2]; rfl
  · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; rfl

/--
Certify the activation machine and
the polynomial cost bound, including the output-length factor on a halt.
-/
private theorem shadowBob_transition
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qAct : Polynomial ℕ),
      ∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput (shadowBobStep P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TF (w, (s, ev)) + SF (w, (s, ev)) ≤
            qAct.eval (s.κ + C_N + w.length + (encShadowState s).length) *
              (match (shadowBobStep P D_P C_P (w, (s, ev))).2 with
                | .halt _ => s.nBin + d + 1
                | _ => 1) := by
  have hCore :=
    shadowBob_trans_core hP D_P C_P
  obtain ⟨qCore, TF₀, SF₀, hCore, hCoreBound⟩ := hCore
  obtain ⟨qPad, TF, SF, hPad, hPadBound⟩ :=
    shadowBob_trans_padding D_P C_P
      qCore TF₀ SF₀ hCore hCoreBound
  exact shadowBob_trans_compose D_P C_P
    qCore TF₀ SF₀ hCore hCoreBound
    qPad TF SF hPad hPadBound
    (shadowBob_trans_factorization D_P C_P)

private theorem ifProd_snd_eq_if_snd
    {α β : Type} {p : Prop} [Decidable p] (x y : α × β) :
    (if p then x else y).2 = if p then x.2 else y.2 := by
  split_ifs <;> rfl

private theorem if_ne_stuck_of_ne_stuck
    {p : Prop} [Decidable p] (x y : PartyAct)
    (hx : x ≠ .stuck) (hy : y ≠ .stuck) : (if p then x else y) ≠ .stuck := by
  split_ifs <;> assumption

private theorem send_ne_stuck
    (b : Bool) : PartyAct.send b ≠ PartyAct.stuck := by
  intro h
  cases h

private theorem shadowBobInnerAction_ne_stuck
    {α σ : Type} (r : α × PartyAct)
    (onSend : Bool → σ) (onHalt : List Bool → σ) (onStuck : σ)
    (finish : List Bool → PartyAct) (hfinish : ∀ k, finish k ≠ PartyAct.stuck) :
    (match r.2 with
      | .send b => (onSend b, PartyAct.send b)
      | .halt k => (onHalt k, finish k)
      | .stuck => (onStuck, PartyAct.halt [])).2 ≠ PartyAct.stuck := by
  cases r.2 <;> simp [hfinish]

/-- Every shadow Bob activation returns a send or halt action; a stuck inner-protocol activation
is mapped to a halt. -/
private theorem shadowBobStep_ne_stuck
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ w s ev, (shadowBobStep P D_P C_P (w, (s, ev))).2 ≠ .stuck := by
  intro w s ev
  simp only [shadowBobStep, ifProd_snd_eq_if_snd]
  apply if_ne_stuck_of_ne_stuck
  · exact send_ne_stuck _
  · apply if_ne_stuck_of_ne_stuck
    · exact send_ne_stuck _
    · apply if_ne_stuck_of_ne_stuck
      · apply if_ne_stuck_of_ne_stuck
        · apply shadowBobInnerAction_ne_stuck
          intro k
          simp
        · apply if_ne_stuck_of_ne_stuck
          · apply if_ne_stuck_of_ne_stuck
            · exact send_ne_stuck _
            · simp
          · simp
      · simp

/-- Resource bounds of the shadow Bob (as `computableInO_shadowAlice`). -/
theorem computableInO_shadowBob {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly)
    (D_P C_P : ℕ) :
    ∃ (qStep : Polynomial ℕ),
      (∃ TI SI, Turing.MultiTapeTM.ComputableInOWithOutput (shadowBobInit P D_P C_P)
        Turing.MultiTapeTM.encBits encShadowState TI SI ∧
        ∀ (m C_N d n : ℕ) (r : List Bool),
          TI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) +
              SI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) ≤
            qStep.eval (rescale m n + C_N +
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length)) ∧
      (∀ w s ev, (shadowBobStep P D_P C_P (w, (s, ev))).2 ≠ .stuck) ∧
      (∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput (shadowBobStep P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TF (w, (s, ev)) + SF (w, (s, ev)) ≤
            qStep.eval (s.κ + C_N + w.length + (encShadowState s).length) *
              (match (shadowBobStep P D_P C_P (w, (s, ev))).2 with
                | .halt _ => s.nBin + d + 1
                | _ => 1)) := by
  obtain ⟨qInit, TI, SI, hInit, hInitBound⟩ :=
    computableInO_shadowBob_init hP D_P C_P
  obtain ⟨qAct, TF, SF, hAct, hActBound⟩ :=
    shadowBob_transition hP D_P C_P
  have hNoStuck := shadowBobStep_ne_stuck (P := P) D_P C_P
  let qStep := qInit + qAct
  refine ⟨qStep, ⟨TI, SI, hInit, ?_⟩, hNoStuck, ⟨TF, SF, hAct, ?_⟩⟩
  · intro m C_N d n r
    let x := rescale m n + C_N +
      (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length
    have hEval : qInit.eval x ≤ qStep.eval x := by
      dsimp [qStep]
      rw [Polynomial.eval_add]
      omega
    calc
      TI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) +
          SI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) ≤ qInit.eval x :=
        hInitBound m C_N d n r
      _ ≤ qStep.eval x := hEval
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    let factor := match (shadowBobStep P D_P C_P (w, (s, ev))).2 with
      | .halt _ => s.nBin + d + 1
      | _ => 1
    let x := s.κ + C_N + w.length + (encShadowState s).length
    have hEval : qAct.eval x ≤ qStep.eval x := by
      dsimp [qStep]
      rw [Polynomial.eval_add]
      omega
    have hFactor : 1 ≤ factor := by
      dsimp [factor]
      cases (shadowBobStep P D_P C_P (w, (s, ev))).2 <;> simp
    calc
      TF (w, (s, ev)) + SF (w, (s, ev)) ≤ qAct.eval x * factor := by
        simpa [w, x, factor] using hActBound m C_N d n r s ev
      _ ≤ qStep.eval x * factor := Nat.mul_le_mul_right factor hEval

end Cslib.Kolmogorov
