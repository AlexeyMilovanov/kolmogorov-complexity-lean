/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Selector.KeyTests
public import KolmogorovFrontier.RandomStringsOracle.Succinct.LexMax
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.Enum
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Computability.Probabilistic.Fold
import KolmogorovFrontier.RandomStringsOracle.PCP.FlatRound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-!
# The first variable at which two keys differ

Two proofs read through keys, each close to a multilinear polynomial, are compared on subcubes of
the Boolean cube: some coordinates are fixed to Boolean values and the others are free. An
identity test evaluates both proofs, by amplified evaluation, at points of the subcube whose free
coordinates are drawn at random from fair coins fixed in advance; it refuses as soon as one
evaluation is refused, and reports a difference as soon as two values differ. Descending along the
order `≺` of the variables, first through the four tags and then through the remaining
coordinates from the most significant one, these tests find the first variable at which the two
polynomials differ (Hirahara, *Identifying an honest `EXP^NP` oracle among many*, CCC 2015,
Claim 4.9).

## Main definitions

* `Cslib.Complexity.MIP.SubcubeOutcomeOK`, `Cslib.Complexity.MIP.subcubePoint`,
  `Cslib.Complexity.MIP.SubcubeTester`.
* `Cslib.Complexity.MIP.DiffOutcomeOK`, `Cslib.Complexity.MIP.DifferenceFinder`.

## Main results

* `Cslib.Complexity.MIP.card_filter_eval_subcubePoint_eq_le`: one random point of a subcube.
* `Cslib.Complexity.MIP.PointEvaluator.exists_subcubeTester`: identity tests on subcubes.
* `Cslib.Complexity.MIP.SubcubeTester.exists_differenceFinder`: the first difference.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString MvPolynomial Probability Turing.MultiTapeTM
open Cslib.Encoding (encNat encList encSum)

variable {q : Polynomial ℕ}

/-- The outcome of an identity test of two proofs on a subcube is correct for the polynomials
`A₀` and `A₁`: a refusal `inl b` is reported only if the correction procedure is not exact for
`A_b` on the proof `π_b`, and an answer `inr d` says whether `A₀` and `A₁` differ at some Boolean
point of the subcube in which every coordinate `j` with `fix.getD j none = some v` is `v`. -/
def SubcubeOutcomeOK {L p : ℕ} (π₀ π₁ : List Bool → Bool) (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (fix : List (Option Bool)) : Bool ⊕ Bool → Prop
  | .inl b => ¬ExactCorrection (if b then π₁ else π₀) (if b then A₁ else A₀)
  | .inr d => (d = true ↔ ∃ u : BitString L,
      (∀ (j : Fin L) (v : Bool), fix.getD j none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁)

/-- The point of `(ZMod p) ^ L` read from a word of coins for the subcube `fix`: a fixed
coordinate is its Boolean value, and a free coordinate `j` is the number written, most
significant bit first, in the `j`-th block of `w` coins, modulo `p`. -/
def subcubePoint (p L w : ℕ) (fix : List (Option Bool)) (e : List Bool) : Fin L → ZMod p :=
  fun j => match fix.getD j none with
    | some v => bitVal (ZMod p) v
    | none => (BitString.binaryValue ((e.drop (j * w)).take w) : ZMod p)

private def card_filter_eval_subcubePoint_eq_le_coinVector {L p : ℕ}
    (e : BitString (L * (L.size + p.size + 11))) : Fin L → ZMod p :=
  fun j => (BitString.binaryValue
    (((List.ofFn e).drop (j.val * (L.size + p.size + 11))).take
      (L.size + p.size + 11)) : ZMod p)

private def card_filter_eval_subcubePoint_eq_le_idealVector {L p : ℕ}
    (fix : List (Option Bool)) (z : Fin L → ZMod p) : Fin L → ZMod p :=
  fun j => match fix.getD j none with
    | some v => bitVal (ZMod p) v
    | none => z j

open Classical in
/-- Lemma used in the proof of `card_filter_eval_subcubePoint_eq_le`: after fixing the
coordinates specified by `fix`, the nonzero multilinear difference has at most `L/p` zeros on a
uniform field point. -/
private theorem card_filter_eval_subcubePoint_eq_le_idealCount
    {L p : ℕ} [Fact p.Prime] {A₀ A₁ : MvPolynomial (Fin L) (ZMod p)}
    (h₀ : A₀ ∈ restrictDegree (Fin L) (ZMod p) 1)
    (h₁ : A₁ ∈ restrictDegree (Fin L) (ZMod p) 1)
    (fix : List (Option Bool))
    (hdiff : ∃ u : BitString L, (∀ (j : Fin L) (v : Bool),
      fix.getD j none = some v → u j = v) ∧
      eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) :
    (Finset.univ.filter fun z : Fin L → ZMod p =>
      eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₀ =
        eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₁).card * p ≤
      L * p ^ L := by
  classical
  let g : Fin L → MvPolynomial (Fin L) (ZMod p) := fun j =>
    match fix.getD j none with
    | some v => C (bitVal (ZMod p) v)
    | none => X j
  let Q : MvPolynomial (Fin L) (ZMod p) := aeval g (A₀ - A₁)
  have hA₀deg : A₀.totalDegree ≤ L := by
    have hdeg : ∀ i, A₀.degreeOf i ≤ 1 := by
      intro i
      rw [MvPolynomial.degreeOf_le_iff]
      intro s hs
      exact (MvPolynomial.mem_restrictDegree (Fin L) A₀ 1).mp h₀ s hs i
    simpa using MvPolynomial.totalDegree_le_card_of_degreeOf_le_one hdeg
  have hA₁deg : A₁.totalDegree ≤ L := by
    have hdeg : ∀ i, A₁.degreeOf i ≤ 1 := by
      intro i
      rw [MvPolynomial.degreeOf_le_iff]
      intro s hs
      exact (MvPolynomial.mem_restrictDegree (Fin L) A₁ 1).mp h₁ s hs i
    simpa using MvPolynomial.totalDegree_le_card_of_degreeOf_le_one hdeg
  have hDiffdeg : (A₀ - A₁).totalDegree ≤ L := by
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hA₀deg hA₁deg)
  have hQdeg : Q.totalDegree ≤ L := by
    dsimp [Q]
    refine (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (g := g) ?_ _).trans hDiffdeg
    intro i
    dsimp [g]
    cases fix.getD i none <;> simp
  have hEval (z : Fin L → ZMod p) :
      eval z Q = eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₀ -
        eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₁ := by
    dsimp [Q]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
    have hcomp : (eval z).comp
        (algebraMap (ZMod p) (MvPolynomial (Fin L) (ZMod p))) = RingHom.id (ZMod p) := by
      ext a
      simp
    have hvars : (fun s => eval z (g s)) =
        card_filter_eval_subcubePoint_eq_le_idealVector fix z := by
      funext s
      change eval z (match fix.getD s none with
        | some v => C (bitVal (ZMod p) v)
        | none => X s) = match fix.getD s none with
          | some v => bitVal (ZMod p) v
          | none => z s
      cases fix.getD s none <;> simp
    rw [hcomp, hvars]
    simp [MvPolynomial.eval₂_id]
  obtain ⟨u, hu, hne⟩ := hdiff
  have hfixed : card_filter_eval_subcubePoint_eq_le_idealVector fix
      (bitPoint (R := ZMod p) u) = bitPoint (R := ZMod p) u := by
    funext j
    change (match fix.getD (↑j) none with
      | some v => bitVal (ZMod p) v
      | none => bitPoint (R := ZMod p) u j) = bitPoint (R := ZMod p) u j
    cases hfix : fix.getD (↑j) none with
    | none => rfl
    | some v =>
      have huv := hu j v hfix
      rw [← huv]
  have hQne : Q ≠ 0 := by
    intro hQzero
    have hzero : eval (bitPoint u) Q = 0 := by simp [hQzero]
    rw [hEval, hfixed] at hzero
    exact hne (sub_eq_zero.mp hzero)
  have hCount :
      (Finset.univ.filter fun z : Fin L → ZMod p =>
        eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₀ =
          eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₁).card =
      (Finset.univ.filter fun z : Fin L → ZMod p => eval z Q = 0).card := by
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hEval]
    exact sub_eq_zero.symm
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hQne hQdeg
  rw [← hCount] at hsz
  simpa only [ZMod.card] using hsz

open Classical in
/-- Lemma used in the proof of `card_filter_eval_subcubePoint_eq_le`: the blockwise residue
map from fair coins is within `2⁻¹¹` of a uniform vector, so it transfers every event with this
additive error. -/
private theorem card_filter_eval_subcubePoint_eq_le_coinDistribution
    {L p : ℕ} [Fact p.Prime] (P : (Fin L → ZMod p) → Prop) :
    ((Finset.univ.filter fun e : BitString (L * (L.size + p.size + 11)) =>
      P (card_filter_eval_subcubePoint_eq_le_coinVector e)).card : ℝ) /
        (2 : ℝ) ^ (L * (L.size + p.size + 11)) ≤
      ((Finset.univ.filter fun z : Fin L → ZMod p => P z).card : ℝ) / (p : ℝ) ^ L +
        1 / (2 : ℝ) ^ 11 := by
  classical
  let w := L.size + p.size + 11
  let N := L * w
  let decode : List ℕ → Fin L → ZMod p := fun xs j => (xs.getD j.val 0 : ZMod p)
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let : NeZero p := ⟨Nat.ne_of_gt hp0⟩
  let : Nonempty (Fin L → ZMod p) := ⟨fun _ => 0⟩
  let : Nonempty (BitString N) := ⟨fun _ => false⟩
  have hdecode (e : BitString (L * (L.size + p.size + 11))) :
      decode (modIndexBlocks L w p 0 (List.ofFn e)) =
        card_filter_eval_subcubePoint_eq_le_coinVector e := by
    funext j
    simp [decode, w, modIndexBlocks, modIndexOf,
      card_filter_eval_subcubePoint_eq_le_coinVector,
      Nat.min_eq_right (Nat.mod_lt _ hp0).le, ZMod.natCast_mod]
  have hcoin :
      (PMF.uniformOfFintype (BitString N)).map
          card_filter_eval_subcubePoint_eq_le_coinVector =
        (ProbComp.eval (OracleComp.replicate L (ProbComp.sampleModIndex w p))).map decode := by
    rw [eval_replicate_sampleModIndex, PMF.map_comp]
    congr 1
    funext e
    exact (hdecode e).symm
  let encode : (Fin L → ZMod p) → List ℕ := fun z => List.ofFn fun j => (z j).val
  have hideal : PMF.uniformOfFintype (Fin L → ZMod p) =
      ((PMF.uniformOfFintype (Fin L → ZMod p)).map encode).map decode := by
    calc
      PMF.uniformOfFintype (Fin L → ZMod p) =
          PMF.map id (PMF.uniformOfFintype (Fin L → ZMod p)) := (PMF.map_id _).symm
      _ = PMF.map (decode ∘ encode) (PMF.uniformOfFintype (Fin L → ZMod p)) := by
        congr 1
        funext z
        funext j
        simp [decode, encode]
      _ = ((PMF.uniformOfFintype (Fin L → ZMod p)).map encode).map decode := by
        rw [PMF.map_comp]
  have hclose := ProbComp.closeTo_replicate_sampleModIndex_precision L p 11
  have hcloseVec : CloseTo
      ((PMF.uniformOfFintype (BitString N)).map
        card_filter_eval_subcubePoint_eq_le_coinVector)
      (PMF.uniformOfFintype (Fin L → ZMod p)) (1 / (2 : ENNReal) ^ 11) := by
    rw [hcoin, hideal]
    exact hclose.symm.map decode
  have hprobENN := hcloseVec {z | P z}
  have hprob :
      ((((PMF.uniformOfFintype (BitString N)).map
        card_filter_eval_subcubePoint_eq_le_coinVector).toOuterMeasure {z | P z}).toReal) ≤
      (((PMF.uniformOfFintype (Fin L → ZMod p)).toOuterMeasure {z | P z}).toReal) +
        1 / (2 : ℝ) ^ 11 := by
    ennreal_to_real at hprobENN
    exact hprobENN
  have hcoinCard :
      ((Finset.univ.filter fun e : BitString N =>
        P (card_filter_eval_subcubePoint_eq_le_coinVector e)).card : ℝ) =
      (Fintype.card (BitString N) : ℝ) *
        (((PMF.uniformOfFintype (BitString N)).map
          card_filter_eval_subcubePoint_eq_le_coinVector).toOuterMeasure {z | P z}).toReal := by
    rw [PMF.toOuterMeasure_map_apply]
    change _ = (Fintype.card (BitString N) : ℝ) *
      ((PMF.uniformOfFintype (BitString N)).toOuterMeasure
        {e : BitString N | P (card_filter_eval_subcubePoint_eq_le_coinVector e)}).toReal
    exact Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
      (fun e : BitString N => P (card_filter_eval_subcubePoint_eq_le_coinVector e))
  have hidealCard :
      ((Finset.univ.filter fun z : Fin L → ZMod p => P z).card : ℝ) =
      (Fintype.card (Fin L → ZMod p) : ℝ) *
        ((PMF.uniformOfFintype (Fin L → ZMod p)).toOuterMeasure {z | P z}).toReal :=
    Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype P
  have hcoinTypeCard : (Fintype.card (BitString N) : ℝ) = (2 : ℝ) ^ N := by
    simp [BitString]
  have hidealTypeCard :
      (Fintype.card (Fin L → ZMod p) : ℝ) = (p : ℝ) ^ L := by
    simp
  have hcoinFrac :
      ((Finset.univ.filter fun e : BitString N =>
        P (card_filter_eval_subcubePoint_eq_le_coinVector e)).card : ℝ) / (2 : ℝ) ^ N =
      (((PMF.uniformOfFintype (BitString N)).map
        card_filter_eval_subcubePoint_eq_le_coinVector).toOuterMeasure {z | P z}).toReal := by
    rw [hcoinCard, hcoinTypeCard]
    field_simp
  have hidealFrac :
      ((Finset.univ.filter fun z : Fin L → ZMod p => P z).card : ℝ) / (p : ℝ) ^ L =
      ((PMF.uniformOfFintype (Fin L → ZMod p)).toOuterMeasure {z | P z}).toReal := by
    rw [hidealCard, hidealTypeCard]
    field_simp
  calc
    _ = (((PMF.uniformOfFintype (BitString N)).map
        card_filter_eval_subcubePoint_eq_le_coinVector).toOuterMeasure {z | P z}).toReal :=
      hcoinFrac
    _ ≤ (((PMF.uniformOfFintype (Fin L → ZMod p)).toOuterMeasure {z | P z}).toReal) +
        1 / (2 : ℝ) ^ 11 := hprob
    _ = _ := by rw [← hidealFrac]

open Classical in
/-- Identity testing at one point of a subcube. If two multilinear polynomials over `ZMod p`, with
`1000 (L + 1) ^ 3 < p`, differ at a Boolean point of the subcube `fix`, they agree at the point
read from coins in blocks of `L.size + p.size + 11` bits on at most a `1 / 1000` fraction of the
coins: the free coordinates are within `2 ^ (-11)` of uniform, and the nonzero difference with the
fixed coordinates substituted has total degree at most `L`. -/
theorem card_filter_eval_subcubePoint_eq_le {L p : ℕ} [Fact p.Prime]
    (hp : 1000 * (L + 1) ^ 3 < p) {A₀ A₁ : MvPolynomial (Fin L) (ZMod p)}
    (h₀ : A₀ ∈ restrictDegree (Fin L) (ZMod p) 1) (h₁ : A₁ ∈ restrictDegree (Fin L) (ZMod p) 1)
    (fix : List (Option Bool))
    (hdiff : ∃ u : BitString L, (∀ (j : Fin L) (v : Bool), fix.getD j none = some v → u j = v) ∧
      eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) :
    1000 * (Finset.univ.filter fun e : BitString (L * (L.size + p.size + 11)) =>
      eval (subcubePoint p L (L.size + p.size + 11) fix (List.ofFn e)) A₀ =
        eval (subcubePoint p L (L.size + p.size + 11) fix (List.ofFn e)) A₁).card ≤
      2 ^ (L * (L.size + p.size + 11)) := by
  classical
  let w := L.size + p.size + 11
  let N := L * w
  let C := (Finset.univ.filter fun e : BitString N =>
    eval (subcubePoint p L w fix (List.ofFn e)) A₀ =
      eval (subcubePoint p L w fix (List.ofFn e)) A₁).card
  let I := (Finset.univ.filter fun z : Fin L → ZMod p =>
    eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₀ =
      eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₁).card
  have hI : I * p ≤ L * p ^ L := by
    dsimp [I]
    exact card_filter_eval_subcubePoint_eq_le_idealCount h₀ h₁ fix hdiff
  have hsamp : (C : ℝ) / (2 : ℝ) ^ N ≤
      (I : ℝ) / (p : ℝ) ^ L + 1 / (2 : ℝ) ^ 11 := by
    dsimp [C, I, N, w]
    let P : (Fin L → ZMod p) → Prop := fun z =>
      eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₀ =
        eval (card_filter_eval_subcubePoint_eq_le_idealVector fix z) A₁
    have hvec (e : BitString (L * (L.size + p.size + 11))) :
        subcubePoint p L (L.size + p.size + 11) fix (List.ofFn e) =
          card_filter_eval_subcubePoint_eq_le_idealVector fix
            (card_filter_eval_subcubePoint_eq_le_coinVector e) := by
      funext j
      simp [subcubePoint, card_filter_eval_subcubePoint_eq_le_coinVector,
        card_filter_eval_subcubePoint_eq_le_idealVector]
    have hcard :
        (Finset.univ.filter fun e : BitString (L * (L.size + p.size + 11)) =>
          eval (subcubePoint p L (L.size + p.size + 11) fix (List.ofFn e)) A₀ =
            eval (subcubePoint p L (L.size + p.size + 11) fix (List.ofFn e)) A₁).card =
        (Finset.univ.filter fun e : BitString (L * (L.size + p.size + 11)) =>
          P (card_filter_eval_subcubePoint_eq_le_coinVector e)).card := by
      congr 1
    have h := card_filter_eval_subcubePoint_eq_le_coinDistribution (P := P)
    simpa only [hcard, P] using h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp0
  have hIreal : (I : ℝ) * (p : ℝ) ≤ (L : ℝ) * (p : ℝ) ^ L := by
    exact_mod_cast hI
  have hideal : (I : ℝ) / (p : ℝ) ^ L ≤ (L : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hpr L) hpr]
    exact hIreal
  have hhp : (1000 : ℝ) * ((L : ℝ) + 1) ^ 3 < (p : ℝ) := by
    exact_mod_cast hp
  have hcube : 2 * (L : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
    have hL3 : 0 ≤ (L : ℝ) ^ 3 := pow_nonneg hL0 _
    nlinarith
  have h2000 : (2000 : ℝ) * (L : ℝ) < (p : ℝ) := by
    calc
      (2000 : ℝ) * (L : ℝ) ≤ 1000 * ((L : ℝ) + 1) ^ 3 := by nlinarith
      _ < (p : ℝ) := hhp
  have hfrac : (1000 : ℝ) * (L : ℝ) / (p : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hpr]
    nlinarith
  have hsamplingConstant : (1000 : ℝ) * (1 / (2 : ℝ) ^ 11) < 1 / 2 := by
    norm_num
  have hprob : (1000 : ℝ) * ((C : ℝ) / (2 : ℝ) ^ N) < 1 := by
    calc
      (1000 : ℝ) * ((C : ℝ) / (2 : ℝ) ^ N) ≤
          (1000 : ℝ) * ((I : ℝ) / (p : ℝ) ^ L + 1 / (2 : ℝ) ^ 11) :=
        mul_le_mul_of_nonneg_left hsamp (by norm_num)
      _ ≤ (1000 : ℝ) * ((L : ℝ) / (p : ℝ) + 1 / (2 : ℝ) ^ 11) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hideal le_rfl) (by norm_num)
      _ = (1000 : ℝ) * (L : ℝ) / (p : ℝ) +
          (1000 : ℝ) * (1 / (2 : ℝ) ^ 11) := by ring
      _ < (1 / 2 : ℝ) + 1 / 2 := add_lt_add hfrac hsamplingConstant
      _ = 1 := by norm_num
  have hCreal : ((1000 * C : ℕ) : ℝ) / (2 : ℝ) ^ N < 1 := by
    calc
      ((1000 * C : ℕ) : ℝ) / (2 : ℝ) ^ N =
          (1000 : ℝ) * ((C : ℝ) / (2 : ℝ) ^ N) := by push_cast; ring
      _ < 1 := hprob
  have hCnat : 1000 * C < 2 ^ N := by
    have hlt : ((1000 * C : ℕ) : ℝ) < (2 : ℝ) ^ N := by
      have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mp hCreal
      simpa using h
    exact_mod_cast hlt
  simpa [C, N, w] using Nat.le_of_lt hCnat

open Classical in
/-- An identity tester on subcubes: a nonadaptive procedure on an instance `x`, an error exponent
`s` (in unary), two keys, a subcube given by the list `fix` of fixed coordinates, and a word of
`coins (x, s)` random bits. If the proofs of both keys are close to multilinear polynomials, its
outcome is correct for them except on at most a `2 ^ (-s)` fraction of the coins. -/
structure SubcubeTester (P : Packing q) where
  /-- The number of random bits, on an instance and an error exponent. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The procedure, on `((x, s, c₀, c₁, fix), random bits)`. -/
  proc : NonadaptiveProc
    (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits (encProd encBits
      (encList (encOption encBool)))))) encBits) (encSum encBool encBool)
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- Correctness with error `2 ^ (-s)`. -/
  correct : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound →
    ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
      Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
      2 ^ s * (Finset.univ.filter fun ρ : BitString (coins (x, s)) =>
        ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
          (proc.run B ((x, s, c₀, c₁, fix), List.ofFn ρ))).card ≤ 2 ^ coins (x, s)

/-- The point and evaluator coin blocks allocated for a subcube test. Each point gets a
polynomial-time computable reserved block; the sampler uses its `L * (L.size + p.size + 11)`
prefix and ignores any remaining padding before the evaluator blocks. -/
private def exists_subcubeTester_coins {P : Packing q} (E : PointEvaluator P)
    (xs : Succinct3CNFInstance × ℕ) : ℕ :=
  let x := xs.1
  let s := xs.2
  let r := s + (s + 1).size + 2
  (s + 1) * (x.labelBits * (x.labelBits.size + x.fieldBound.size + 13) +
    2 * E.coins (x, r))

/-- Stop at the first refusal or unequal pair of evaluator outputs. -/
private def exists_subcubeTester_combine : List (Option ℕ × Option ℕ) → Bool ⊕ Bool
  | [] => .inr false
  | (none, _) :: _ => .inl false
  | (some _, none) :: _ => .inl true
  | (some a, some b) :: rest =>
    if a = b then exists_subcubeTester_combine rest else .inr true

/-- The specified sequential test on the independently allocated blocks of random bits. -/
private noncomputable def exists_subcubeTester_spec {P : Packing q} (E : PointEvaluator P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (fix : List (Option Bool)) (p : ℕ)
    (ρ : BitString (exists_subcubeTester_coins E (x, s))) : Bool ⊕ Bool :=
  let L := x.labelBits
  let r := s + (s + 1).size + 2
  let w := L.size + p.size + 11
  let pointCoins := L * w
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockCoins := pointReserve + 2 * evalCoins
  let randomBits := List.ofFn ρ
  let outcomes := (List.range (s + 1)).map fun i =>
    let z := subcubePoint p L w fix ((randomBits.drop (i * blockCoins)).take pointCoins)
    let e₀ := (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins
    let e₁ := (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins
    (E.proc.run B ((x, r, c₀, List.ofFn fun j => (z j).val), e₀),
      E.proc.run B ((x, r, c₁, List.ofFn fun j => (z j).val), e₁))
  exists_subcubeTester_combine outcomes

/-- Lemma used in the proof of `exists_subcubeTester`: the prescribed number of random bits
is computable in polynomial time. -/
private theorem exists_subcubeTester_coins_polyTime {P : Packing q} (E : PointEvaluator P) :
    ComputableInPolyTime (exists_subcubeTester_coins E)
      (encProd encSuccinct3CNF encUnary) encUnary := by
  have hx : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.1)
      (encProd encSuccinct3CNF encUnary) encSuccinct3CNF :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.2)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hL : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.1.labelBits)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hFieldBound : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.1.fieldBound)
      (encProd encSuccinct3CNF encUnary) encUnary := by fun_prop
  have hsPlus : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.2 + 1)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)
  have hsPlusSize : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => (xs.2 + 1).size)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hsPlus)
  have hEvalExponent : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.2 + (xs.2 + 1).size + 2)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    (ComputableInPolyTime.unary_add' hs hsPlusSize).unary_add'
      (ComputableInPolyTime.const 2)
  have hEvalCoins : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => E.coins (xs.1, xs.2 + (xs.2 + 1).size + 2))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    E.coins_polyTime.comp (hx.prod hEvalExponent)
  have hLBinary : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.1.labelBits)
      (encProd encSuccinct3CNF encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hL
  have hLSize : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.1.labelBits.size)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp hLBinary
  have hFieldBoundBinary : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.1.fieldBound)
      (encProd encSuccinct3CNF encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hFieldBound
  have hFieldBoundSize : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.1.fieldBound.size)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp hFieldBoundBinary
  have hPointWidth : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ =>
        xs.1.labelBits.size + xs.1.fieldBound.size + 13)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    (ComputableInPolyTime.unary_add' hLSize hFieldBoundSize).unary_add'
      (ComputableInPolyTime.const 13)
  have hPointBits : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ =>
        xs.1.labelBits * (xs.1.labelBits.size + xs.1.fieldBound.size + 13))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' hL hPointWidth
  have hEvalBits : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ =>
        2 * E.coins (xs.1, xs.2 + (xs.2 + 1).size + 2))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hEvalCoins
  have hBlock : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ =>
        xs.1.labelBits * (xs.1.labelBits.size + xs.1.fieldBound.size + 13) +
          2 * E.coins (xs.1, xs.2 + (xs.2 + 1).size + 2))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hPointBits hEvalBits
  change ComputableInPolyTime
    (fun xs : Succinct3CNFInstance × ℕ =>
      (xs.2 + 1) * (xs.1.labelBits *
        (xs.1.labelBits.size + xs.1.fieldBound.size + 13) +
        2 * E.coins (xs.1, xs.2 + (xs.2 + 1).size + 2)))
    (encProd encSuccinct3CNF encUnary) encUnary
  exact ComputableInPolyTime.unary_mul' hsPlus hBlock

/-- Lemma used in the proof of `exists_subcubeTester`: realize the specified block layout
as a nonadaptive process. -/
private abbrev subcubeProcess_input :=
  (Succinct3CNFInstance × (ℕ × (List Bool × (List Bool × List (Option Bool))))) × List Bool

private abbrev subcubeProcess_inputEnc :
    subcubeProcess_input ↪ List Bool :=
  encProd
    (encProd encSuccinct3CNF
      (encProd encUnary (encProd encBits (encProd encBits (encList (encOption encBool))))))
    encBits

private abbrev subcubeProcess_evalInput :=
  (Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool

private abbrev subcubeProcess_evalInputEnc :
    subcubeProcess_evalInput ↪ List Bool :=
  encProd
    (encProd encSuccinct3CNF (encProd encUnary (encProd encBits (encList encUnary)))) encBits

private abbrev subcubeProcess_stage :=
  subcubeProcess_input × (ℕ × ℕ)

private abbrev subcubeProcess_stageEnc :
    subcubeProcess_stage ↪ List Bool :=
  encProd subcubeProcess_inputEnc (encProd encUnary encUnary)

private def subcubeProcess_evalItems {P : Packing q}
    (E : PointEvaluator P) : subcubeProcess_stage →
      List subcubeProcess_evalInput := fun st =>
  let input := st.1
  let x := input.1.1
  let s := input.1.2.1
  let c₀ := input.1.2.2.1
  let c₁ := input.1.2.2.2.1
  let fix := input.1.2.2.2.2
  let randomBits := input.2
  let p := st.2.1
  let prime := max p 1
  let i := st.2.2
  let L := x.labelBits
  let r := s + (s + 1).size + 2
  let w := L.size + p.size + 11
  let pointCoins := L * w
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockCoins := pointReserve + 2 * evalCoins
  let point := List.ofFn fun j : Fin L =>
    (subcubePoint prime L w fix ((randomBits.drop (i * blockCoins)).take pointCoins) j).val
  let e₀ := (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins
  let e₁ := (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins
  [((x, (r, (c₀, point))), e₀), ((x, (r, (c₁, point))), e₁)]

/-- Lemma used in the proof of `exists_subcubeTester_process`: prepare the two
evaluator inputs for one stage, including the sampled subcube point and the two reserved coin
blocks. The modulus is raised to `max p 1` so the computation stays bounded at a zero input;
the actual stage modulus `bertrandPrime x.fieldBound` is positive. -/
private theorem subcubeProcess_evalItems_polyTime {P : Packing q}
    (E : PointEvaluator P) :
    ComputableInPolyTime (subcubeProcess_evalItems E)
      subcubeProcess_stageEnc
      (encList subcubeProcess_evalInputEnc) := by
  let Stage := subcubeProcess_stage
  let encStage := subcubeProcess_stageEnc
  let EvalInput := subcubeProcess_evalInput
  let encEvalInput := subcubeProcess_evalInputEnc
  let x (st : Stage) := st.1.1.1
  let s (st : Stage) := st.1.1.2.1
  let c₀ (st : Stage) := st.1.1.2.2.1
  let c₁ (st : Stage) := st.1.1.2.2.2.1
  let fix (st : Stage) := st.1.1.2.2.2.2
  let randomBits (st : Stage) := st.1.2
  let p (st : Stage) := st.2.1
  let i (st : Stage) := st.2.2
  let L (st : Stage) := (x st).labelBits
  let r (st : Stage) := s st + (s st + 1).size + 2
  let w (st : Stage) := (L st).size + (p st).size + 11
  let pointCoins (st : Stage) := L st * w st
  let pointReserve (st : Stage) := L st * ((L st).size + (x st).fieldBound.size + 13)
  let evalCoins (st : Stage) := E.coins (x st, r st)
  let blockCoins (st : Stage) := pointReserve st + 2 * evalCoins st
  let prime (st : Stage) := max (p st) 1
  have hX : ComputableInPolyTime x encStage encSuccinct3CNF := by
    dsimp [x, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hS : ComputableInPolyTime s encStage encUnary := by
    dsimp [s, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hC₀ : ComputableInPolyTime c₀ encStage encBits := by
    dsimp [c₀, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hC₁ : ComputableInPolyTime c₁ encStage encBits := by
    dsimp [c₁, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hFix : ComputableInPolyTime fix encStage (encList (encOption encBool)) := by
    dsimp [fix, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hRandom : ComputableInPolyTime randomBits encStage encBits := by
    dsimp [randomBits, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hP : ComputableInPolyTime p encStage encUnary := by
    dsimp [p, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hI : ComputableInPolyTime i encStage encUnary := by
    dsimp [i, Stage, encStage, subcubeProcess_stage,
      subcubeProcess_stageEnc,
      subcubeProcess_input,
      subcubeProcess_inputEnc]
    fun_prop
  have hL : ComputableInPolyTime L encStage encUnary := by
    exact (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hX
  have hFieldBound : ComputableInPolyTime (fun st : Stage => (x st).fieldBound)
      encStage encUnary := by fun_prop
  have hSPlus : ComputableInPolyTime (fun st : Stage => s st + 1) encStage encUnary :=
    hS.unary_add' (ComputableInPolyTime.const 1)
  have hSPlusSize : ComputableInPolyTime (fun st : Stage => (s st + 1).size)
      encStage encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hSPlus)
  have hR : ComputableInPolyTime r encStage encUnary := by
    exact (hS.unary_add' hSPlusSize).unary_add' (ComputableInPolyTime.const 2)
  have hEvalCoins : ComputableInPolyTime evalCoins encStage encUnary :=
    E.coins_polyTime.comp (hX.prod hR)
  have hPrime : ComputableInPolyTime prime encStage encUnary :=
    ComputableInPolyTime.unary_max' hP (ComputableInPolyTime.const 1)
  have hLSize : ComputableInPolyTime (fun st : Stage => (L st).size) encStage encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hL)
  have hPSize : ComputableInPolyTime (fun st : Stage => (p st).size) encStage encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hP)
  have hWidth : ComputableInPolyTime w encStage encUnary := by
    exact (hLSize.unary_add' hPSize).unary_add' (ComputableInPolyTime.const 11)
  have hPointCoins : ComputableInPolyTime pointCoins encStage encUnary :=
    hL.unary_mul' hWidth
  have hFieldBoundSize : ComputableInPolyTime
      (fun st : Stage => ((x st).fieldBound).size) encStage encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hFieldBound)
  have hPointReserve : ComputableInPolyTime pointReserve encStage encUnary := by
    exact hL.unary_mul' ((hLSize.unary_add' hFieldBoundSize).unary_add'
      (ComputableInPolyTime.const 13))
  have hBlockCoins : ComputableInPolyTime blockCoins encStage encUnary := by
    exact hPointReserve.unary_add'
      ((ComputableInPolyTime.const 2).unary_mul' hEvalCoins)
  have hOffset : ComputableInPolyTime (fun st : Stage => i st * blockCoins st)
      encStage encUnary := hI.unary_mul' hBlockCoins
  have hE₀Offset : ComputableInPolyTime
      (fun st : Stage => i st * blockCoins st + pointReserve st) encStage encUnary :=
    hOffset.unary_add' hPointReserve
  have hE₁Offset : ComputableInPolyTime
      (fun st : Stage => i st * blockCoins st + pointReserve st + evalCoins st)
      encStage encUnary := (hOffset.unary_add' hPointReserve).unary_add' hEvalCoins
  have hPointBits : ComputableInPolyTime
      (fun st : Stage => ((randomBits st).drop (i st * blockCoins st)).take (pointCoins st))
      encStage encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hRandom hOffset) hPointCoins
  have hE₀ : ComputableInPolyTime
      (fun st : Stage => (((randomBits st).drop
        (i st * blockCoins st + pointReserve st)).take (evalCoins st)))
      encStage encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hRandom hE₀Offset) hEvalCoins
  have hE₁ : ComputableInPolyTime
      (fun st : Stage => ((randomBits st).drop
        (i st * blockCoins st + pointReserve st + evalCoins st)).take (evalCoins st))
      encStage encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hRandom hE₁Offset) hEvalCoins
  let pointSlice (z : Stage × ℕ) : List Bool :=
    List.take (w z.1) (List.drop (z.2 * w z.1)
      (List.take (pointCoins z.1)
        (List.drop (i z.1 * blockCoins z.1) (randomBits z.1))))
  let coord (z : Stage × ℕ) : ℕ :=
    let st := z.1
    let j := z.2
    let fixed := (fix st).getD j none
    if fixed.isNone then
      BitString.binaryValue (pointSlice (st, j)) % prime st
    else
      (fixed.getD false).toNat % prime st
  let indexInputEnc := encProd encStage encUnary
  have hStageAt : ComputableInPolyTime Prod.fst indexInputEnc encStage :=
    ComputableInPolyTime.fst _ _
  have hIndexAt : ComputableInPolyTime Prod.snd indexInputEnc encUnary :=
    ComputableInPolyTime.snd _ _
  have hFixAt : ComputableInPolyTime (fun z : Stage × ℕ => fix z.1)
      indexInputEnc (encList (encOption encBool)) := hFix.comp hStageAt
  have hFixEntry : ComputableInPolyTime (fun z : Stage × ℕ => (fix z.1).getD z.2 none)
      indexInputEnc (encOption encBool) :=
    ComputableInPolyTime.listGetDWithInput hFixAt hIndexAt none
  have hFixNone : ComputableInPolyTime
      (fun z : Stage × ℕ => ((fix z.1).getD z.2 none).isNone)
      indexInputEnc encBool := ComputableInPolyTime.optionIsNone hFixEntry
  have hFixedBool : ComputableInPolyTime
      (fun z : Stage × ℕ => ((fix z.1).getD z.2 none).getD false)
      indexInputEnc encBool := by
    exact (ComputableInPolyTime.optionGetD encBool).comp
      (hFixEntry.prod (ComputableInPolyTime.const false))
  have hFixedValue : ComputableInPolyTime
      (fun z : Stage × ℕ => (((fix z.1).getD z.2 none).getD false).toNat)
      indexInputEnc encUnary := ComputableInPolyTime.bool_toUnary.comp hFixedBool
  have hPrimeAt : ComputableInPolyTime (fun z : Stage × ℕ => prime z.1)
      indexInputEnc encUnary := hPrime.comp hStageAt
  have hFixedResidue : ComputableInPolyTime
      (fun z : Stage × ℕ => (((fix z.1).getD z.2 none).getD false).toNat % prime z.1)
      indexInputEnc encUnary := hFixedValue.unary_mod' hPrimeAt
  have hRandomAt : ComputableInPolyTime (fun z : Stage × ℕ => randomBits z.1)
      indexInputEnc encBits := hRandom.comp hStageAt
  have hOffsetAt : ComputableInPolyTime (fun z : Stage × ℕ => i z.1 * blockCoins z.1)
      indexInputEnc encUnary := hOffset.comp hStageAt
  have hWidthAt : ComputableInPolyTime (fun z : Stage × ℕ => w z.1)
      indexInputEnc encUnary := hWidth.comp hStageAt
  have hPointCoinsAt : ComputableInPolyTime (fun z : Stage × ℕ => pointCoins z.1)
      indexInputEnc encUnary := hPointCoins.comp hStageAt
  have hPrimeUnaryAt : ComputableInPolyTime (fun z : Stage × ℕ => prime z.1)
      indexInputEnc encUnary := hPrime.comp hStageAt
  have hWithinOffset : ComputableInPolyTime (fun z : Stage × ℕ => z.2 * w z.1)
      indexInputEnc encUnary := hIndexAt.unary_mul' hWidthAt
  have hPointPrefix : ComputableInPolyTime
      (fun z : Stage × ℕ => List.take (pointCoins z.1)
        (List.drop (i z.1 * blockCoins z.1) (randomBits z.1)))
      indexInputEnc encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hRandomAt hOffsetAt) hPointCoinsAt
  have hFreeBits : ComputableInPolyTime
      pointSlice
      indexInputEnc encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hPointPrefix hWithinOffset) hWidthAt
  have hFreeBinary : ComputableInPolyTime
      (fun z : Stage × ℕ => BitString.binaryValue (pointSlice z))
      indexInputEnc encNat := ComputableInPolyTime.bitsBinaryValue.comp hFreeBits
  have hPrimeBinary : ComputableInPolyTime (fun z : Stage × ℕ => prime z.1)
      indexInputEnc encNat := ComputableInPolyTime.unary_to_binary.comp hPrimeUnaryAt
  have hFreeMod : ComputableInPolyTime
      (fun z : Stage × ℕ => BitString.binaryValue (pointSlice z) % prime z.1)
      indexInputEnc encNat := ComputableInPolyTime.binary_mod' hFreeBinary hPrimeBinary
  have hFreeResidue : ComputableInPolyTime
      (fun z : Stage × ℕ => min (prime z.1)
        (BitString.binaryValue (pointSlice z) % prime z.1))
      indexInputEnc encUnary :=
    ComputableInPolyTime.binary_min_unary' hPrimeUnaryAt hFreeMod
  have hFreeResidue' : ComputableInPolyTime
      (fun z : Stage × ℕ => BitString.binaryValue (pointSlice z) % prime z.1)
      indexInputEnc encUnary :=
    hFreeResidue.of_enc_eq fun z => by
      exact congrArg encUnary
        ((Nat.min_eq_right (Nat.mod_lt _ (by simp [prime])).le).symm)
  have hCoord : ComputableInPolyTime coord indexInputEnc encUnary := by
    dsimp only [coord]
    exact ComputableInPolyTime.ite' hFixNone hFreeResidue' hFixedResidue
  have hIndices : ComputableInPolyTime (fun st : Stage => List.range (L st))
      encStage (encList encUnary) := ComputableInPolyTime.range.comp hL
  have hPointMap : ComputableInPolyTime
      (fun st : Stage => (List.range (L st)).map fun j => coord (st, j))
      encStage (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hIndices hCoord
  let point (st : Stage) : List ℕ := List.ofFn fun j : Fin (L st) =>
    (subcubePoint (prime st) (L st) (w st) (fix st)
      (((randomBits st).drop (i st * blockCoins st)).take (pointCoins st)) j).val
  have hPointEq (st : Stage) : point st = (List.range (L st)).map (fun j => coord (st, j)) := by
    apply List.ext_getElem
    · simp [point]
    intro j hj₁ hj₂
    simp only [point, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    dsimp only [coord]
    cases hfixed : (fix st).getD j none with
    | none =>
      have hfixed' : (fix st)[j]?.getD none = none := by
        simpa only [List.getD_eq_getElem?_getD] using hfixed
      simp [hfixed', pointSlice, subcubePoint, ZMod.val_natCast]
    | some b =>
      have hfixed' : (fix st)[j]?.getD none = some b := by
        simpa only [List.getD_eq_getElem?_getD] using hfixed
      cases b
      · simp [hfixed', subcubePoint, bitVal]
      · simp only [subcubePoint, List.getD_eq_getElem?_getD, hfixed', bitVal, ↓reduceIte,
          Option.isNone_some, Bool.false_eq_true, Option.getD_some, Bool.toNat_true]
        change (ZMod.val (1 : ZMod (prime st))) = 1 % prime st
        rw [← Nat.cast_one]
        exact ZMod.val_natCast (prime st) 1
  have hPoint : ComputableInPolyTime point encStage (encList encUnary) :=
    hPointMap.of_enc_eq fun st => congrArg (encList encUnary) (hPointEq st)
  let evalInput₀ (st : Stage) : EvalInput :=
    ((x st, (r st, (c₀ st, point st))),
      ((randomBits st).drop (i st * blockCoins st + pointReserve st)).take (evalCoins st))
  let evalInput₁ (st : Stage) : EvalInput :=
    ((x st, (r st, (c₁ st, point st))),
      (((randomBits st).drop
        (i st * blockCoins st + pointReserve st + evalCoins st)).take (evalCoins st)))
  have hEvalInput₀ : ComputableInPolyTime evalInput₀ encStage encEvalInput := by
    dsimp only [evalInput₀, EvalInput, encEvalInput,
      subcubeProcess_evalInput,
      subcubeProcess_evalInputEnc]
    exact hX.prod (hR.prod (hC₀.prod hPoint)) |>.prod hE₀
  have hEvalInput₁ : ComputableInPolyTime evalInput₁ encStage encEvalInput := by
    dsimp only [evalInput₁, EvalInput, encEvalInput,
      subcubeProcess_evalInput,
      subcubeProcess_evalInputEnc]
    exact hX.prod (hR.prod (hC₁.prod hPoint)) |>.prod hE₁
  have hItems : ComputableInPolyTime (fun st : Stage => [evalInput₀ st, evalInput₁ st])
      encStage (encList encEvalInput) := by
    exact hEvalInput₀.cons' (hEvalInput₁.cons' (ComputableInPolyTime.const []))
  have hItemsEq : (fun st : Stage => [evalInput₀ st, evalInput₁ st]) =
      subcubeProcess_evalItems E := by
    funext st
    rfl
  exact hItems.of_enc_eq fun st => congrArg (encList encEvalInput) (congrFun hItemsEq st)

private theorem exists_subcubeTester_process {P : Packing q} (E : PointEvaluator P) :
    ∃ proc : NonadaptiveProc
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits (encProd encBits
          (encList (encOption encBool)))))) encBits) (encSum encBool encBool),
      ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
        (fix : List (Option Bool)),
        ∀ ρ : BitString (exists_subcubeTester_coins E (x, s)),
          proc.run B ((x, s, c₀, c₁, fix), List.ofFn ρ) =
            exists_subcubeTester_spec E B x s c₀ c₁ fix (bertrandPrime x.fieldBound) ρ := by
  classical
  let Input := subcubeProcess_input
  let encInput := subcubeProcess_inputEnc
  let EvalInput := subcubeProcess_evalInput
  let encEvalInput := subcubeProcess_evalInputEnc
  let Stage := subcubeProcess_stage
  let encStage := subcubeProcess_stageEnc
  let encPair := encProd (encOption encUnary) (encOption encUnary)
  let evalItems := subcubeProcess_evalItems E
  have hevalItems : ComputableInPolyTime evalItems encStage (encList encEvalInput) :=
    subcubeProcess_evalItems_polyTime E
  obtain ⟨evalProc, hevalProc⟩ :=
    NonadaptiveProc.exists_map (P := E.proc) (items := evalItems) hevalItems
  let pairAnswers : List (Option ℕ) → (Option ℕ × Option ℕ) := fun answers =>
    (answers.getD 0 none, answers.getD 1 none)
  have hpairAnswers : ComputableInPolyTime pairAnswers
      (encList (encOption encUnary)) encPair := by
    dsimp only [pairAnswers, encPair]
    fun_prop
  obtain ⟨pairProc, hpairProc⟩ := evalProc.exists_map_with
    (hpairAnswers.comp (ComputableInPolyTime.snd encStage (encList (encOption encUnary))))
  have hpairRun (B : Set (List Bool)) (st : Stage) :
      pairProc.run B st =
        let input := st.1
        let x := input.1.1
        let s := input.1.2.1
        let c₀ := input.1.2.2.1
        let c₁ := input.1.2.2.2.1
        let fix := input.1.2.2.2.2
        let randomBits := input.2
        let prime := st.2.1
        let i := st.2.2
        let L := x.labelBits
        let r := s + (s + 1).size + 2
        let w := L.size + prime.size + 11
        let pointCoins := L * w
        let pointReserve := L * (L.size + x.fieldBound.size + 13)
        let evalCoins := E.coins (x, r)
        let blockCoins := pointReserve + 2 * evalCoins
        let point := List.ofFn fun j : Fin L =>
          (subcubePoint (max prime 1) L w fix
            ((randomBits.drop (i * blockCoins)).take pointCoins) j).val
        (E.proc.run B ((x, (r, (c₀, point))),
          (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins),
          E.proc.run B ((x, (r, (c₁, point))),
          (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins)) := by
    rw [hpairProc B st, hevalProc B st]
    simp [pairAnswers, evalItems, subcubeProcess_evalItems]
  let stageItems : Input → List Stage := fun input =>
    (List.range (input.1.2.1 + 1)).map fun i =>
      (input, (bertrandPrime input.1.1.fieldBound, i))
  have hstageItems : ComputableInPolyTime stageItems encInput (encList encStage) := by
    dsimp only [stageItems, Stage, Input]
    have hcount : ComputableInPolyTime (fun input : Input => input.1.2.1 + 1)
        encInput encUnary := by fun_prop
    have hrange := ComputableInPolyTime.range.comp hcount
    have hprime : ComputableInPolyTime
        (fun p : subcubeProcess_input × ℕ =>
          bertrandPrime p.1.1.1.fieldBound)
        (encProd encInput encUnary) encUnary := by
      apply ComputableInPolyTime.unary_bertrandPrime
      fun_prop
    have hentry : ComputableInPolyTime
        (fun p : subcubeProcess_input × ℕ =>
          (p.1, (bertrandPrime p.1.1.1.fieldBound, p.2)))
        (encProd encInput encUnary) encStage := by
      exact (ComputableInPolyTime.fst encInput encUnary).prod
        (hprime.prod (ComputableInPolyTime.snd encInput encUnary))
    exact ComputableInPolyTime.mapWithInput hrange hentry
  obtain ⟨stagesProc, hstagesProc⟩ :=
    NonadaptiveProc.exists_map (P := pairProc) (items := stageItems) hstageItems
  let isTrigger : (Option ℕ × Option ℕ) → Bool := fun pair =>
    pair.1.isNone || pair.2.isNone || decide (pair.1.getD 0 ≠ pair.2.getD 0)
  let triggerOutcome : (Option ℕ × Option ℕ) → Bool ⊕ Bool := fun pair =>
    if pair.1.isNone then .inl false else
    if pair.2.isNone then .inl true else
    .inr (decide (pair.1.getD 0 ≠ pair.2.getD 0))
  let combineFast : List (Option ℕ × Option ℕ) → Bool ⊕ Bool := fun pairs =>
    match pairs.find? isTrigger with
    | none => .inr false
    | some pair => triggerOutcome pair
  have hleft : ComputableInPolyTime (fun pair : Option ℕ × Option ℕ => pair.1)
      encPair (encOption encUnary) := ComputableInPolyTime.fst _ _
  have hright : ComputableInPolyTime (fun pair : Option ℕ × Option ℕ => pair.2)
      encPair (encOption encUnary) := ComputableInPolyTime.snd _ _
  have hleftNone : ComputableInPolyTime (fun pair : Option ℕ × Option ℕ => pair.1.isNone)
      encPair encBool := ComputableInPolyTime.optionIsNone hleft
  have hrightNone : ComputableInPolyTime (fun pair : Option ℕ × Option ℕ => pair.2.isNone)
      encPair encBool := ComputableInPolyTime.optionIsNone hright
  have hleftValue : ComputableInPolyTime (fun pair : Option ℕ × Option ℕ => pair.1.getD 0)
      encPair encUnary := by
    exact (ComputableInPolyTime.optionGetD encUnary).comp
      (hleft.prod (ComputableInPolyTime.const (encIn := encPair) 0))
  have hrightValue : ComputableInPolyTime (fun pair : Option ℕ × Option ℕ => pair.2.getD 0)
      encPair encUnary := by
    exact (ComputableInPolyTime.optionGetD encUnary).comp
      (hright.prod (ComputableInPolyTime.const (encIn := encPair) 0))
  have hvaluesDiffer : ComputableInPolyTime
      (fun pair : Option ℕ × Option ℕ => decide (pair.1.getD 0 ≠ pair.2.getD 0))
      encPair encBool := ComputableInPolyTime.decide_ne hleftValue hrightValue
  have htrigger : ComputableInPolyTime isTrigger encPair encBool := by
    dsimp only [isTrigger]
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or' hleftNone hrightNone) hvaluesDiffer
  have hrightOutcome : ComputableInPolyTime
      (fun pair : Option ℕ × Option ℕ =>
        if pair.2.isNone then (Sum.inl true : Bool ⊕ Bool)
        else Sum.inr (decide (pair.1.getD 0 ≠ pair.2.getD 0)))
      encPair (encSum encBool encBool) := by
    exact ComputableInPolyTime.ite' hrightNone
      (ComputableInPolyTime.const (encIn := encPair) (Sum.inl true))
      ((ComputableInPolyTime.sumInr encBool encBool).comp hvaluesDiffer)
  have htriggerOutcome : ComputableInPolyTime triggerOutcome encPair
      (encSum encBool encBool) := by
    dsimp only [triggerOutcome]
    exact ComputableInPolyTime.ite' hleftNone
      (ComputableInPolyTime.const (encIn := encPair) (Sum.inl false)) hrightOutcome
  have hfind : ComputableInPolyTime (fun pairs : List (Option ℕ × Option ℕ) =>
      pairs.find? isTrigger) (encList encPair) (encOption encPair) := by
    exact ComputableInPolyTime.findWithInput
      (list := fun pairs : List (Option ℕ × Option ℕ) => pairs)
      (ComputableInPolyTime.id' (encIn := encList encPair))
      (htrigger.comp (ComputableInPolyTime.snd (encList encPair) encPair))
  have hcombineFast : ComputableInPolyTime combineFast (encList encPair)
      (encSum encBool encBool) := by
    have hfallback : ComputableInPolyTime
        (fun _ : List (Option ℕ × Option ℕ) => (Sum.inr false : Bool ⊕ Bool))
        (encList encPair) (encSum encBool encBool) :=
      ComputableInPolyTime.const (encIn := encList encPair) (Sum.inr false)
    have hbody : ComputableInPolyTime
        (fun p : List (Option ℕ × Option ℕ) × (Option ℕ × Option ℕ) =>
          triggerOutcome p.2)
        (encProd (encList encPair) encPair) (encSum encBool encBool) :=
      htriggerOutcome.comp (ComputableInPolyTime.snd (encList encPair) encPair)
    have h := ComputableInPolyTime.optionElimWithInput
      (value := fun pairs : List (Option ℕ × Option ℕ) => pairs.find? isTrigger)
      (fallback := fun _ => (Sum.inr false : Bool ⊕ Bool))
      (body := fun _ pair => triggerOutcome pair) hfind hfallback hbody
    exact h.of_enc_eq (fun pairs => by
      dsimp only [combineFast]
      cases pairs.find? isTrigger <;> rfl)
  have hcombineEq (pairs : List (Option ℕ × Option ℕ)) :
      combineFast pairs = exists_subcubeTester_combine pairs := by
    induction pairs with
    | nil => rfl
    | cons pair pairs ih =>
      rcases pair with ⟨a, b⟩
      cases a with
      | none => simp [combineFast, isTrigger, triggerOutcome, exists_subcubeTester_combine]
      | some a =>
        cases b with
        | none => simp [combineFast, isTrigger, triggerOutcome, exists_subcubeTester_combine]
        | some b =>
          by_cases hab : a = b
          · subst b
            have hnot : ¬isTrigger (some a, some a) = true := by simp [isTrigger]
            simp only [combineFast, List.find?_cons_of_neg hnot,
              exists_subcubeTester_combine]
            exact ih
          · have hyes : isTrigger (some a, some b) = true := by simp [isTrigger, hab]
            simp [combineFast, hyes, triggerOutcome, exists_subcubeTester_combine, hab]
  have hcombine : ComputableInPolyTime
      (fun p : Input × List (Option ℕ × Option ℕ) => combineFast p.2)
      (encProd encInput (encList encPair)) (encSum encBool encBool) := by
    exact hcombineFast.comp (ComputableInPolyTime.snd encInput (encList encPair))
  obtain ⟨proc, hproc⟩ := stagesProc.exists_map_with hcombine
  refine ⟨proc, ?_⟩
  intro B x s c₀ c₁ fix ρ
  have hprimeOne : 1 ≤ bertrandPrime x.fieldBound := by
    have hprime := (bertrandPrime_spec x.fieldBound_pos.ne').1
    exact le_trans (by decide : 1 ≤ 2) hprime.two_le
  let input : Input := ((x, (s, (c₀, (c₁, fix)))), List.ofFn ρ)
  have hstage (prime i : ℕ) :
      pairProc.run B (input, (prime, i)) =
        let r := s + (s + 1).size + 2
        let w := x.labelBits.size + prime.size + 11
        let pointCoins := x.labelBits * w
        let pointReserve := x.labelBits * (x.labelBits.size + x.fieldBound.size + 13)
        let evalCoins := E.coins (x, r)
        let blockCoins := pointReserve + 2 * evalCoins
        let point := List.ofFn fun j : Fin x.labelBits =>
          (subcubePoint (max prime 1) x.labelBits w fix
            (((List.ofFn ρ).drop (i * blockCoins)).take pointCoins) j).val
        (E.proc.run B ((x, (r, (c₀, point))),
          ((List.ofFn ρ).drop (i * blockCoins + pointReserve)).take evalCoins),
          E.proc.run B ((x, (r, (c₁, point))),
          ((List.ofFn ρ).drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins)) := by
    simpa [input] using hpairRun B (input, (prime, i))
  rw [hproc B input, hstagesProc B input, hcombineEq]
  unfold exists_subcubeTester_spec
  simp only [stageItems, input, List.map_map, Function.comp_def]
  apply congrArg exists_subcubeTester_combine
  apply List.map_congr_left
  intro i hi
  have hstage' := hstage (bertrandPrime x.fieldBound) i
  rw [Nat.max_eq_left hprimeOne] at hstage'
  exact hstage'



/-! The following private data view records the point and both evaluator answers for each round;
the three proof steps use it to separate deterministic correctness from the two sampling errors. -/

/-- The point and the two evaluator outputs in each round of the specified test. -/
private noncomputable def subcubeTester_roundData {P : Packing q}
    (E : PointEvaluator P) (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
    (c₀ c₁ : List Bool) (fix : List (Option Bool)) (p : ℕ)
    (ρ : BitString (exists_subcubeTester_coins E (x, s))) :
    List ((Fin x.labelBits → ZMod p) × (Option ℕ × Option ℕ)) :=
  let L := x.labelBits
  let r := s + (s + 1).size + 2
  let w := L.size + p.size + 11
  let pointCoins := L * w
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockCoins := pointReserve + 2 * evalCoins
  let randomBits := List.ofFn ρ
  (List.range (s + 1)).map fun i =>
    let z := subcubePoint p L w fix ((randomBits.drop (i * blockCoins)).take pointCoins)
    let e₀ := (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins
    let e₁ := (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins
    (z, (E.proc.run B ((x, r, c₀, List.ofFn fun j => (z j).val), e₀),
      E.proc.run B ((x, r, c₁, List.ofFn fun j => (z j).val), e₁)))

/-- Some evaluator call returns a value different from its polynomial's value. -/
private def subcubeTester_wrongEvaluator {L p : ℕ}
    (rounds : List ((Fin L → ZMod p) × (Option ℕ × Option ℕ)))
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p)) : Prop :=
  ∃ d ∈ rounds,
    (∃ v, d.2.1 = some v ∧ v ≠ (eval d.1 A₀).val) ∨
      (∃ v, d.2.2 = some v ∧ v ≠ (eval d.1 A₁).val)

/-- All sampled points are agreement points of the two polynomials. -/
private def subcubeTester_allAgree {L p : ℕ}
    (rounds : List ((Fin L → ZMod p) × (Option ℕ × Option ℕ)))
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p)) : Prop :=
  ∀ d ∈ rounds, eval d.1 A₀ = eval d.1 A₁

/-- Lemma used in the proof of
`subcubeTester_deterministic`: a coin slice whose endpoint is
within a finite bit list can be represented by a bit string of the same length. -/
private theorem subcubeTester_deterministic_coinSlice
    {N start width : ℕ} (bits : List Bool) (hbits : bits.length = N)
    (hbound : start + width ≤ N) :
    ∃ e : BitString width, List.ofFn e = (bits.drop start).take width := by
  have hdrop : width ≤ (bits.drop start).length := by
    simp only [List.length_drop, hbits]
    omega
  let slice := (bits.drop start).take width
  have hslice : slice.length = width := by
    dsimp [slice]
    simp only [List.length_take, Nat.min_eq_left hdrop]
  let e : BitString width := fun j => slice.get (Fin.cast hslice.symm j)
  refine ⟨e, ?_⟩
  dsimp only [e]
  exact (List.ofFn_congr hslice (List.get slice)).symm.trans (List.ofFn_get slice)

/-- Lemma used in the proof of
`subcubeTester_deterministic`: if the combined test refuses for
the first evaluator, the round list contains a refusal by that evaluator. -/
private theorem subcubeTester_deterministic_combineRefuseFalse
    (outcomes : List (Option ℕ × Option ℕ))
    (hresult : exists_subcubeTester_combine outcomes = .inl false) :
    ∃ pair ∈ outcomes, pair.1 = none := by
  induction outcomes with
  | nil => simp [exists_subcubeTester_combine] at hresult
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    cases a with
    | none => exact ⟨(none, b), by simp, rfl⟩
    | some a =>
      cases b with
      | none => simp [exists_subcubeTester_combine] at hresult
      | some b =>
        by_cases hab : a = b
        · subst b
          have hrest : exists_subcubeTester_combine rest = .inl false := by
            simpa [exists_subcubeTester_combine] using hresult
          obtain ⟨pair, hpair, hnone⟩ := ih hrest
          exact ⟨pair, List.mem_cons_of_mem _ hpair, hnone⟩
        · simp [exists_subcubeTester_combine, hab] at hresult

/-- Lemma used in the proof of
`subcubeTester_deterministic`: if the combined test refuses for
the second evaluator, the round list contains a successful first answer and a refusal second. -/
private theorem subcubeTester_deterministic_combineRefuseTrue
    (outcomes : List (Option ℕ × Option ℕ))
    (hresult : exists_subcubeTester_combine outcomes = .inl true) :
    ∃ pair ∈ outcomes, ∃ a, pair.1 = some a ∧ pair.2 = none := by
  induction outcomes with
  | nil => simp [exists_subcubeTester_combine] at hresult
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    cases a with
    | none => simp [exists_subcubeTester_combine] at hresult
    | some a =>
      cases b with
      | none => exact ⟨(some a, none), by simp, a, rfl, rfl⟩
      | some b =>
        by_cases hab : a = b
        · subst b
          have hrest : exists_subcubeTester_combine rest = .inl true := by
            simpa [exists_subcubeTester_combine] using hresult
          obtain ⟨pair, hpair, c, hsome, hnone⟩ := ih hrest
          exact ⟨pair, List.mem_cons_of_mem _ hpair, c, hsome, hnone⟩
        · simp [exists_subcubeTester_combine, hab] at hresult

/-- Lemma used in the proof of
`subcubeTester_deterministic`: exact correction makes the
specified test unable to refuse. The exact evaluator guarantee applies to each of the two
evaluator coin slices in every round. -/
private theorem subcubeTester_deterministic_noRefusal
    {P : Packing q} (E : PointEvaluator P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime]
    (hp : p = bertrandPrime x.fieldBound)
    (A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p))
    (ρ : BitString (exists_subcubeTester_coins E (x, s)))
    (hbad : ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
      (exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ))
    (b : Bool)
    (hresult : exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ = .inl b) : False := by
  classical
  let rounds := subcubeTester_roundData E B x s c₀ c₁ fix p ρ
  let outcomes := rounds.map Prod.snd
  have hspec : exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ =
      exists_subcubeTester_combine outcomes := by
    dsimp only [exists_subcubeTester_spec, rounds, outcomes,
      subcubeTester_roundData]
    simp only [List.map_map, Function.comp_def]
  rw [hresult] at hbad
  have hexact : ExactCorrection (if b then keyProof P B x c₁ else keyProof P B x c₀)
      (if b then A₁ else A₀) := by
    simpa [SubcubeOutcomeOK] using hbad
  have hcombine : exists_subcubeTester_combine outcomes = .inl b := by
    rw [← hspec, hresult]
  let L := x.labelBits
  let r := s + (s + 1).size + 2
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockCoins := pointReserve + 2 * evalCoins
  let bits := List.ofFn ρ
  have hbits : bits.length = (s + 1) * blockCoins := by
    change (List.ofFn ρ).length = (s + 1) * blockCoins
    simp only [List.length_ofFn]
    simp [exists_subcubeTester_coins, blockCoins, pointReserve, evalCoins, r, L]
  have hcoinSlice (i : ℕ) (hi : i < s + 1) (offset : ℕ)
      (hoffset : offset + evalCoins ≤ blockCoins) :
      ∃ e : BitString evalCoins,
        List.ofFn e = (bits.drop (i * blockCoins + offset)).take evalCoins := by
    have hnext : i + 1 ≤ s + 1 := Nat.succ_le_of_lt hi
    have hmul := Nat.mul_le_mul_right blockCoins hnext
    have hbound : i * blockCoins + offset + evalCoins ≤ (s + 1) * blockCoins := by
      calc
        i * blockCoins + offset + evalCoins ≤ i * blockCoins + blockCoins := by omega
        _ = (i + 1) * blockCoins := by simp [Nat.add_mul]
        _ ≤ (s + 1) * blockCoins := hmul
    exact subcubeTester_deterministic_coinSlice
      bits hbits hbound
  cases b with
  | false =>
    have hExact₀ : ExactCorrection (keyProof P B x c₀) A₀ := by simpa using hexact
    obtain ⟨pair, hpair, hnone⟩ :=
      subcubeTester_deterministic_combineRefuseFalse
        outcomes (by simp only [hcombine])
    rcases List.mem_map.mp hpair with ⟨d, hd, hpair⟩
    have hnone' : d.2.1 = none := by rw [hpair]; exact hnone
    have hd' : d ∈ (List.range (s + 1)).map (fun i =>
        let w := L.size + p.size + 11
        let pointCoins := L * w
        let blockCoins := pointReserve + 2 * evalCoins
        let randomBits := bits
        let z := subcubePoint p L w fix
          ((randomBits.drop (i * blockCoins)).take pointCoins)
        (z, (E.proc.run B ((x, r, c₀, List.ofFn fun j => (z j).val),
            (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins),
          E.proc.run B ((x, r, c₁, List.ofFn fun j => (z j).val),
            (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins)))) := by
      simpa only [rounds, subcubeTester_roundData, L, r,
        pointReserve, evalCoins, blockCoins, bits] using hd
    rcases List.mem_map.mp hd' with ⟨i, hi, hEq⟩
    rw [← hEq] at hnone'
    dsimp only at hnone'
    obtain ⟨e, he⟩ := hcoinSlice i (List.mem_range.mp hi) pointReserve (by
      dsimp [blockCoins, pointReserve]
      omega)
    rw [← he] at hnone'
    let z := subcubePoint p L (L.size + p.size + 11) fix
      ((bits.drop (i * blockCoins)).take (L * (L.size + p.size + 11)))
    have hrun := E.exact B x r c₀ p hp A₀ hExact₀ z e
    dsimp only [z, L] at hrun
    dsimp only [bits, L, pointReserve, evalCoins] at hnone'
    rw [hrun] at hnone'
    cases hnone'
  | true =>
    have hExact₁ : ExactCorrection (keyProof P B x c₁) A₁ := by simpa using hexact
    obtain ⟨pair, hpair, a, hsome, hnone⟩ :=
      subcubeTester_deterministic_combineRefuseTrue
        outcomes (by simp only [hcombine])
    rcases List.mem_map.mp hpair with ⟨d, hd, hpair⟩
    have hsome' : d.2.1 = some a := by rw [hpair]; exact hsome
    have hnone' : d.2.2 = none := by rw [hpair]; exact hnone
    have hd' : d ∈ (List.range (s + 1)).map (fun i =>
        let w := L.size + p.size + 11
        let pointCoins := L * w
        let blockCoins := pointReserve + 2 * evalCoins
        let randomBits := bits
        let z := subcubePoint p L w fix
          ((randomBits.drop (i * blockCoins)).take pointCoins)
        (z, (E.proc.run B ((x, r, c₀, List.ofFn fun j => (z j).val),
            (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins),
          E.proc.run B ((x, r, c₁, List.ofFn fun j => (z j).val),
            (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins)))) := by
      simpa only [rounds, subcubeTester_roundData, L, r,
        pointReserve, evalCoins, blockCoins, bits] using hd
    rcases List.mem_map.mp hd' with ⟨i, hi, hEq⟩
    rw [← hEq] at hnone'
    dsimp only at hnone'
    obtain ⟨e, he⟩ := hcoinSlice i (List.mem_range.mp hi)
      (pointReserve + evalCoins) (by
        dsimp [blockCoins, pointReserve]
        omega)
    have he' : List.ofFn e =
        (bits.drop (i * blockCoins + pointReserve + evalCoins)).take evalCoins := by
      simpa only [Nat.add_assoc] using he
    rw [← he'] at hnone'
    let z := subcubePoint p L (L.size + p.size + 11) fix
      ((bits.drop (i * blockCoins)).take (L * (L.size + p.size + 11)))
    have hrun := E.exact B x r c₁ p hp A₁ hExact₁ z e
    dsimp only [z, L] at hrun
    dsimp only [bits, L, pointReserve, evalCoins] at hnone'
    rw [hrun] at hnone'
    cases hnone'

/-- Lemma used in the proof of
`subcubeTester_deterministic`: multilinear polynomials that agree
at every Boolean point satisfying `fix` agree at every field point satisfying the same fixed
coordinates. -/
private theorem subcubeTester_deterministic_subcubeAgreement
    {L p : ℕ} (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (h₀ : A₀ ∈ restrictDegree (Fin L) (ZMod p) 1)
    (h₁ : A₁ ∈ restrictDegree (Fin L) (ZMod p) 1)
    (fix : List (Option Bool))
    (hAgree : ∀ u : BitString L,
      (∀ (j : Fin L) (v : Bool), fix.getD j.val none = some v → u j = v) →
        eval (bitPoint u) A₀ = eval (bitPoint u) A₁)
    (z : Fin L → ZMod p)
    (hz : ∀ (j : Fin L) (v : Bool), fix.getD j.val none = some v →
      z j = bitVal (ZMod p) v) :
    eval z A₀ = eval z A₁ := by
  rw [eq_multilinearExtension_of_mem_restrictDegree h₀,
    eq_multilinearExtension_of_mem_restrictDegree h₁,
    eval_multilinearExtension_eq_sum, eval_multilinearExtension_eq_sum]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hrespects : ∀ (j : Fin L) (v : Bool),
      fix.getD j.val none = some v → u j = v
  · rw [hAgree u hrespects]
  · push Not at hrespects
    obtain ⟨j, v, hj, hne⟩ := hrespects
    have hzero : eval z (indicatorPoly u : MvPolynomial (Fin L) (ZMod p)) = 0 := by
      rw [eval_indicatorPoly_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [hz j v hj]
      cases huj : u j <;> cases hv : v <;> simp_all [bitVal]
    simp [hzero]

/-- Lemma used in the proof of
`subcubeTester_deterministic`: a false result means every round
returned two equal successful values. -/
private theorem subcubeTester_deterministic_combineFalse
    (outcomes : List (Option ℕ × Option ℕ))
    (hresult : exists_subcubeTester_combine outcomes = .inr false) :
    ∀ d ∈ outcomes, ∃ a b, d.1 = some a ∧ d.2 = some b ∧ a = b := by
  induction outcomes with
  | nil =>
    intro d hd
    simp at hd
  | cons pair rest ih =>
    rcases pair with ⟨oa, ob⟩
    cases oa with
    | none => simp [exists_subcubeTester_combine] at hresult
    | some a =>
      cases ob with
      | none => simp [exists_subcubeTester_combine] at hresult
      | some b =>
        by_cases hab : a = b
        · subst b
          have hrest : exists_subcubeTester_combine rest = .inr false := by
            simpa [exists_subcubeTester_combine] using hresult
          intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact ⟨a, a, rfl, rfl, rfl⟩
          · exact ih hrest d hd
        · simp [exists_subcubeTester_combine, hab] at hresult

/-- Lemma used in the proof of
`subcubeTester_deterministic`: a true result includes a round with
two unequal successful evaluator answers. -/
private theorem subcubeTester_deterministic_combineTrue
    (outcomes : List (Option ℕ × Option ℕ))
    (hresult : exists_subcubeTester_combine outcomes = .inr true) :
    ∃ d ∈ outcomes, ∃ a b, d.1 = some a ∧ d.2 = some b ∧ a ≠ b := by
  induction outcomes with
  | nil => simp [exists_subcubeTester_combine] at hresult
  | cons pair rest ih =>
    rcases pair with ⟨oa, ob⟩
    cases oa with
    | none => simp [exists_subcubeTester_combine] at hresult
    | some a =>
      cases ob with
      | none => simp [exists_subcubeTester_combine] at hresult
      | some b =>
        by_cases hab : a = b
        · subst b
          have hrest : exists_subcubeTester_combine rest = .inr true := by
            simpa [exists_subcubeTester_combine] using hresult
          obtain ⟨d, hd, c, e, hdc, hde, hne⟩ := ih hrest
          exact ⟨d, List.mem_cons_of_mem _ hd, c, e, hdc, hde, hne⟩
        · exact ⟨(some a, some b), List.mem_cons_self, a, b, rfl, rfl, hab⟩

/-- Lemma used in the proof of `exists_subcubeTester_correctness`: if the combined
test is incorrect, either an evaluator returned a wrong value, or a genuine Boolean difference
was missed at every sampled point. This isolates the deterministic behavior of the test. -/
private theorem subcubeTester_deterministic
    {P : Packing q} (E : PointEvaluator P) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
      (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime],
      (hp : p = bertrandPrime x.fieldBound) →
      ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
        Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
        ∀ ρ : BitString (exists_subcubeTester_coins E (x, s)),
          ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
              (exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ) →
            subcubeTester_wrongEvaluator
                (subcubeTester_roundData E B x s c₀ c₁ fix p ρ)
                A₀ A₁ ∨
              (∃ u : BitString x.labelBits,
                (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) ∧
                  eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) ∧
                subcubeTester_allAgree
                  (subcubeTester_roundData E B x s c₀ c₁ fix p ρ)
                  A₀ A₁ := by
  classical
  intro B x s c₀ c₁ fix p _ hp A₀ A₁ h₀ h₁ ρ hbad
  let rounds := subcubeTester_roundData E B x s c₀ c₁ fix p ρ
  let outcomes := rounds.map Prod.snd
  have hspec : exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ =
      exists_subcubeTester_combine outcomes := by
    dsimp only [exists_subcubeTester_spec, rounds, outcomes,
      subcubeTester_roundData]
    simp only [List.map_map, Function.comp_def]
  change subcubeTester_wrongEvaluator rounds A₀ A₁ ∨
    (∃ u : BitString x.labelBits,
      (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) ∧
      subcubeTester_allAgree rounds A₀ A₁
  cases hresult : exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ with
  | inl b =>
    exact False.elim <|
      subcubeTester_deterministic_noRefusal
        E B x s c₀ c₁ fix p hp A₀ A₁ ρ hbad b hresult
  | inr d =>
    cases d with
    | false =>
      rw [hresult] at hbad
      have hdiff : ∃ u : BitString x.labelBits,
          (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) ∧
            eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := by
        simpa [SubcubeOutcomeOK] using hbad
      have hcombine : exists_subcubeTester_combine outcomes = .inr false := by
        rw [← hspec, hresult]
      by_cases hwrong : subcubeTester_wrongEvaluator rounds A₀ A₁
      · exact Or.inl hwrong
      · have hprime : p.Prime := Fact.out
        have hp0 : 0 < p := hprime.pos
        let : NeZero p := ⟨Nat.ne_of_gt hp0⟩
        refine Or.inr ⟨hdiff, ?_⟩
        intro d hd
        have hdout : d.2 ∈ outcomes := by
          exact List.mem_map.mpr ⟨d, hd, rfl⟩
        obtain ⟨a, b, ha, hb, hab⟩ :=
          subcubeTester_deterministic_combineFalse
            outcomes hcombine d.2 hdout
        have ha' : a = (eval d.1 A₀).val := by
          by_contra hne
          exact hwrong ⟨d, hd, Or.inl ⟨a, ha, hne⟩⟩
        have hb' : b = (eval d.1 A₁).val := by
          by_contra hne
          exact hwrong ⟨d, hd, Or.inr ⟨b, hb, hne⟩⟩
        apply (ZMod.val_injective p)
        calc
          (eval d.1 A₀).val = a := ha'.symm
          _ = b := hab
          _ = (eval d.1 A₁).val := hb'
    | true =>
      rw [hresult] at hbad
      have hnoDiff : ¬∃ u : BitString x.labelBits,
          (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) ∧
            eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := by
        simpa [SubcubeOutcomeOK] using hbad
      have hboolAgree : ∀ u : BitString x.labelBits,
          (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) →
            eval (bitPoint u) A₀ = eval (bitPoint u) A₁ := by
        intro u hu
        by_contra hne
        exact hnoDiff ⟨u, hu, hne⟩
      have hallAgree :
          subcubeTester_allAgree rounds A₀ A₁ := by
        intro d hd
        apply subcubeTester_deterministic_subcubeAgreement
          A₀ A₁ h₀.1 h₁.1 fix hboolAgree d.1
        intro j v hj
        have hd' : d ∈ (List.range (s + 1)).map (fun i =>
            let L := x.labelBits
            let r := s + (s + 1).size + 2
            let w := L.size + p.size + 11
            let pointCoins := L * w
            let pointReserve := L * (L.size + x.fieldBound.size + 13)
            let evalCoins := E.coins (x, r)
            let blockCoins := pointReserve + 2 * evalCoins
            let randomBits := List.ofFn ρ
            let z := subcubePoint p L w fix
              ((randomBits.drop (i * blockCoins)).take pointCoins)
            (z, (E.proc.run B ((x, r, c₀, List.ofFn fun j => (z j).val),
                (randomBits.drop (i * blockCoins + pointReserve)).take evalCoins),
              E.proc.run B ((x, r, c₁, List.ofFn fun j => (z j).val),
                (randomBits.drop (i * blockCoins + pointReserve + evalCoins)).take
                  evalCoins)))) := by
          simpa only [rounds, subcubeTester_roundData] using hd
        rcases List.mem_map.mp hd' with ⟨i, hi, hEq⟩
        rw [← hEq]
        dsimp only
        simp only [subcubePoint, hj]
      have hcombine : exists_subcubeTester_combine outcomes = .inr true := by
        rw [← hspec, hresult]
      obtain ⟨d, hdout, a, b, ha, hb, hab⟩ :=
        subcubeTester_deterministic_combineTrue
          outcomes hcombine
      rcases List.mem_map.mp hdout with ⟨round, hround, hroundOut⟩
      by_cases hwrong :
          subcubeTester_wrongEvaluator rounds A₀ A₁
      · exact Or.inl hwrong
      · have haRound : round.2.1 = some a := by
          rw [hroundOut]
          exact ha
        have hbRound : round.2.2 = some b := by
          rw [hroundOut]
          exact hb
        have haCorrect : a = (eval round.1 A₀).val := by
          by_contra hne
          exact hwrong ⟨round, hround, Or.inl ⟨a, haRound, hne⟩⟩
        have hbCorrect : b = (eval round.1 A₁).val := by
          by_contra hne
          exact hwrong ⟨round, hround, Or.inr ⟨b, hbRound, hne⟩⟩
        have hevalVals : (eval round.1 A₀).val = (eval round.1 A₁).val :=
          congrArg ZMod.val (hallAgree round hround)
        have hnotEq : (eval round.1 A₀).val ≠ (eval round.1 A₁).val := by
          intro heq
          apply hab
          calc
            a = (eval round.1 A₀).val := haCorrect
            _ = (eval round.1 A₁).val := heq
            _ = b := hbCorrect.symm
        exact (hnotEq hevalVals).elim

private def subcubeTester_evaluatorError_badAt
    {P : Packing q} (E : PointEvaluator P) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (fix : List (Option Bool)) (p : ℕ) (i : Fin (s + 1)) (b : Bool)
    (ρ : BitString (exists_subcubeTester_coins E (x, s)))
    (A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p)) : Prop :=
  let r := s + (s + 1).size + 2
  let L := x.labelBits
  let w := L.size + p.size + 11
  let pointCoins := L * w
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockCoins := pointReserve + 2 * evalCoins
  let z := subcubePoint p L w fix
    (((List.ofFn ρ).drop (i.val * blockCoins)).take pointCoins)
  ∃ v, E.proc.run B ((x, r, (if b then c₁ else c₀),
      List.ofFn fun j => (z j).val),
      ((List.ofFn ρ).drop (i.val * blockCoins + pointReserve +
        (if b then evalCoins else 0))).take evalCoins) = some v ∧
    v ≠ (eval z (if b then A₁ else A₀)).val

open Classical in
/-- Lemma used in the proof of
`subcubeTester_evaluatorError`: for one fixed round and one side,
the evaluator's wrong returned values occupy at most a `2 ^ (-r)` fraction of all tapes. The
point is determined by the reserved prefix before the selected evaluator slice, so `E.near` applies
after the other coin bits are fixed. -/
private theorem subcubeTester_evaluatorError_singleBlock
    {P : Packing q} (E : PointEvaluator P) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
      (c₀ c₁ : List Bool) (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime],
      (hp : p = bertrandPrime x.fieldBound) →
      ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
        Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
        ∀ i : Fin (s + 1), ∀ b : Bool,
          2 ^ (s + (s + 1).size + 2) *
            (Finset.univ.filter fun ρ : BitString (exists_subcubeTester_coins E (x, s)) =>
              subcubeTester_evaluatorError_badAt
                E B x s c₀ c₁ fix p i b ρ A₀ A₁).card ≤
            2 ^ exists_subcubeTester_coins E (x, s) := by
  intro B x s c₀ c₁ fix p _ hp A₀ A₁ h₀ h₁ i b
  let L := x.labelBits
  let r := s + (s + 1).size + 2
  let w := L.size + p.size + 11
  let pointCoins := L * w
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockCoins := pointReserve + 2 * evalCoins
  let start := i.val * blockCoins
  let offset := start + pointReserve + (if b then evalCoins else 0)
  let M := offset + evalCoins
  let N := exists_subcubeTester_coins E (x, s)
  let badSlice : List Bool → List Bool → Prop := fun pre slice =>
    let z := subcubePoint p L w fix ((pre.drop start).take pointCoins)
    ∃ v, E.proc.run B ((x, r, (if b then c₁ else c₀),
        List.ofFn fun j => (z j).val), slice) = some v ∧
      v ≠ (eval z (if b then A₁ else A₀)).val
  let badPrefix : List Bool → Prop := fun bits =>
    badSlice (bits.take offset) (bits.drop offset)
  have hpBound : p ≤ 2 * x.fieldBound := by
    rw [hp]
    exact (bertrandPrime_spec x.fieldBound_pos.ne').2.2
  have hdoubleSize : (2 * x.fieldBound).size ≤ x.fieldBound.size + 1 := by
    apply Nat.size_le.mpr
    calc
      2 * x.fieldBound < 2 * 2 ^ x.fieldBound.size :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self x.fieldBound) (by omega)
      _ = 2 ^ (x.fieldBound.size + 1) := by rw [Nat.pow_succ]; omega
  have hpSize : p.size ≤ x.fieldBound.size + 1 :=
    (Nat.size_le_size hpBound).trans hdoubleSize
  have hpoint : pointCoins ≤ pointReserve := by
    dsimp [pointCoins, pointReserve, w, L]
    exact Nat.mul_le_mul_left x.labelBits (by omega)
  have hpointStart : start + pointCoins ≤ offset := by
    calc
      start + pointCoins ≤ start + pointReserve := Nat.add_le_add_left hpoint _
      _ ≤ offset := by dsimp [offset]; omega
  have hpointTail : pointCoins ≤ offset - start := by omega
  have hoffsetM : offset ≤ M := by dsimp [M]; omega
  have hoffsetEnd : offset + evalCoins ≤ start + blockCoins := by
    cases b <;> dsimp [offset, blockCoins] <;> omega
  have hblockEnd : start + blockCoins ≤ (i.val + 1) * blockCoins := by
    dsimp [start]
    rw [Nat.succ_mul]
  have hiEnd : (i.val + 1) * blockCoins ≤ (s + 1) * blockCoins :=
    Nat.mul_le_mul_right blockCoins (Nat.succ_le_of_lt i.isLt)
  have hcoins : (s + 1) * blockCoins = N := by
    dsimp [N, blockCoins, pointReserve, evalCoins, L, r,
      exists_subcubeTester_coins]
  have hMN : M ≤ N := by
    dsimp [M]
    exact le_trans hoffsetEnd (hblockEnd.trans (hiEnd.trans_eq hcoins))
  have hpointSlice (bits : List Bool) :
      (((bits.take M).take offset).drop start).take pointCoins =
        (bits.drop start).take pointCoins := by
    calc
      _ = ((bits.take offset).drop start).take pointCoins := by
        rw [List.take_take, Nat.min_eq_left hoffsetM]
      _ = ((bits.drop start).take (offset - start)).take pointCoins := by
        rw [List.drop_take]
      _ = (bits.drop start).take pointCoins := by
        rw [List.take_take, Nat.min_eq_left hpointTail]
  have hslice (bits : List Bool) :
      ((bits.take M).drop offset) = (bits.drop offset).take evalCoins := by
    calc
      _ = ((bits.drop offset).take (M - offset)) := by rw [List.drop_take]
      _ = (bits.drop offset).take evalCoins := by
        congr 1
        dsimp [M]
        omega
  have hbad (ρ : BitString N) :
      subcubeTester_evaluatorError_badAt
          E B x s c₀ c₁ fix p i b ρ A₀ A₁ ↔
        badPrefix ((List.ofFn ρ).take M) := by
    dsimp only [subcubeTester_evaluatorError_badAt,
      badPrefix, badSlice]
    rw [hpointSlice (List.ofFn ρ), hslice (List.ofFn ρ)]
  have hprefixCount :
      (Finset.univ.filter fun ρ : BitString M => badPrefix (List.ofFn ρ)).card =
        ∑ u : BitString offset,
          (Finset.univ.filter fun e : BitString evalCoins =>
            badSlice (List.ofFn u) (List.ofFn e)).card := by
    simpa only [badPrefix, M] using
      (BitString.card_filter_ofFn_add offset evalCoins badSlice)
  have hnear (u : BitString offset) :
      2 ^ r * (Finset.univ.filter fun e : BitString evalCoins =>
        badSlice (List.ofFn u) (List.ofFn e)).card ≤ 2 ^ evalCoins := by
    let z := subcubePoint p L w fix ((List.ofFn u).drop start |>.take pointCoins)
    have hNear : Near (keyProof P B x (if b then c₁ else c₀))
        (if b then A₁ else A₀) := by
      cases b <;> assumption
    simpa [badSlice, z] using
      (E.near B x r (if b then c₁ else c₀) p hp (if b then A₁ else A₀) hNear z)
  have hsum :
      (∑ u : BitString offset, 2 ^ r *
        (Finset.univ.filter fun e : BitString evalCoins =>
          badSlice (List.ofFn u) (List.ofFn e)).card) ≤
        ∑ u : BitString offset, 2 ^ evalCoins := by
    exact Finset.sum_le_sum fun u _ => hnear u
  have hprefixBound :
      2 ^ r * (Finset.univ.filter fun ρ : BitString M =>
        badPrefix (List.ofFn ρ)).card ≤ 2 ^ M := by
    rw [hprefixCount]
    calc
      _ = ∑ u : BitString offset, 2 ^ r *
          (Finset.univ.filter fun e : BitString evalCoins =>
            badSlice (List.ofFn u) (List.ofFn e)).card := by rw [Finset.mul_sum]
      _ ≤ ∑ u : BitString offset, 2 ^ evalCoins := hsum
      _ = 2 ^ offset * 2 ^ evalCoins := by simp
      _ = 2 ^ (offset + evalCoins) := by rw [← Nat.pow_add]
      _ = 2 ^ M := by rfl
  have hcount :
      (Finset.univ.filter fun ρ : BitString N =>
        subcubeTester_evaluatorError_badAt
          E B x s c₀ c₁ fix p i b ρ A₀ A₁).card =
        2 ^ (N - M) * (Finset.univ.filter fun ρ : BitString M =>
          badPrefix (List.ofFn ρ)).card := by
    calc
      _ = (Finset.univ.filter fun ρ : BitString N =>
          badPrefix ((List.ofFn ρ).take M)).card := by
        congr 1
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbad ρ
      _ = 2 ^ (N - M) * (Finset.univ.filter fun ρ : BitString M =>
          badPrefix (List.ofFn ρ)).card := by
        exact BitString.card_filter_take hMN badPrefix
  calc
    _ = 2 ^ r * (2 ^ (N - M) *
        (Finset.univ.filter fun ρ : BitString M => badPrefix (List.ofFn ρ)).card) := by
      rw [hcount]
    _ = 2 ^ (N - M) * (2 ^ r *
        (Finset.univ.filter fun ρ : BitString M => badPrefix (List.ofFn ρ)).card) := by ring
    _ ≤ 2 ^ (N - M) * 2 ^ M := Nat.mul_le_mul_left _ hprefixBound
    _ = 2 ^ N := by
      rw [← Nat.pow_add]
      congr 1
      omega

open Classical in
/-- Lemma used in the proof of `exists_subcubeTester_correctness`: bound the union of
wrong returned values across the `2 (s + 1)` independent evaluator blocks. -/
private theorem subcubeTester_evaluatorError
    {P : Packing q} (E : PointEvaluator P) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
      (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime],
      (hp : p = bertrandPrime x.fieldBound) →
      ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
        Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
        2 ^ s * (Finset.univ.filter fun ρ : BitString (exists_subcubeTester_coins E (x, s)) =>
          subcubeTester_wrongEvaluator
            (subcubeTester_roundData E B x s c₀ c₁ fix p ρ)
            A₀ A₁).card ≤ 2 ^ exists_subcubeTester_coins E (x, s) / 2 := by
  intro B x s c₀ c₁ fix p _ hp A₀ A₁ h₀ h₁
  let N := exists_subcubeTester_coins E (x, s)
  let r := s + (s + 1).size + 2
  let event : Fin (s + 1) × Bool → Finset (BitString N) := fun j =>
    Finset.univ.filter fun ρ =>
      subcubeTester_evaluatorError_badAt
        E B x s c₀ c₁ fix p j.1 j.2 ρ A₀ A₁
  let badSet : Finset (BitString N) := Finset.univ.filter fun ρ =>
    subcubeTester_wrongEvaluator
      (subcubeTester_roundData E B x s c₀ c₁ fix p ρ) A₀ A₁
  let badUnion := Finset.univ.biUnion event
  have hcover : badSet ⊆ badUnion := by
    intro ρ hρ
    have hbad := (Finset.mem_filter.mp hρ).2
    rcases hbad with ⟨d, hd, he | he⟩
    · rw [subcubeTester_roundData] at hd
      rcases List.mem_map.mp hd with ⟨k, hk, hkd⟩
      have hk' : k < s + 1 := by simpa using hk
      let i : Fin (s + 1) := ⟨k, hk'⟩
      rcases he with ⟨v, hrun, hwrong⟩
      have hbadAt :
          subcubeTester_evaluatorError_badAt
            E B x s c₀ c₁ fix p i false ρ A₀ A₁ := by
        rw [← hkd] at hrun hwrong
        simpa [subcubeTester_evaluatorError_badAt, i] using
          ⟨v, hrun, hwrong⟩
      exact Finset.mem_biUnion.mpr ⟨(i, false), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadAt⟩⟩
    · rcases he with ⟨v, hrun, hwrong⟩
      rw [subcubeTester_roundData] at hd
      rcases List.mem_map.mp hd with ⟨k, hk, hkd⟩
      have hk' : k < s + 1 := by simpa using hk
      let i : Fin (s + 1) := ⟨k, hk'⟩
      have hbadAt :
          subcubeTester_evaluatorError_badAt
            E B x s c₀ c₁ fix p i true ρ A₀ A₁ := by
        rw [← hkd] at hrun hwrong
        simpa [subcubeTester_evaluatorError_badAt, i] using
          ⟨v, hrun, hwrong⟩
      exact Finset.mem_biUnion.mpr ⟨(i, true), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadAt⟩⟩
  have hunion : badUnion.card ≤ ∑ j ∈ Finset.univ, (event j).card := by
    exact Finset.card_biUnion_le
  have hsum : (∑ j : Fin (s + 1) × Bool, 2 ^ r * (event j).card) ≤
      ∑ j : Fin (s + 1) × Bool, 2 ^ N := by
    apply Finset.sum_le_sum
    intro j hj
    simpa only [N, r, event] using
      (subcubeTester_evaluatorError_singleBlock
        E B x s c₀ c₁ fix p hp A₀ A₁ h₀ h₁ j.1 j.2)
  have hscaled : 2 ^ r * badSet.card ≤ (2 * (s + 1)) * 2 ^ N := by
    calc
      2 ^ r * badSet.card ≤ 2 ^ r * badUnion.card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
      _ ≤ 2 ^ r * (∑ j ∈ Finset.univ, (event j).card) :=
        Nat.mul_le_mul_left _ hunion
      _ = ∑ j : Fin (s + 1) × Bool, 2 ^ r * (event j).card := by
        simp [Finset.mul_sum]
      _ ≤ ∑ j : Fin (s + 1) × Bool, 2 ^ N := hsum
      _ = (2 * (s + 1)) * 2 ^ N := by
        simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Nat.mul_comm, Nat.mul_assoc]
  have hsize : s + 1 < 2 ^ (s + 1).size := Nat.lt_size_self _
  have hslots : 2 * (s + 1) ≤ 2 ^ ((s + 1).size + 1) := by
    calc
      2 * (s + 1) ≤ 2 * 2 ^ (s + 1).size := Nat.mul_le_mul_left 2 hsize.le
      _ = 2 ^ ((s + 1).size + 1) := by rw [Nat.pow_succ]; omega
  have hr : r = (s + 1) + ((s + 1).size + 1) := by
    dsimp [r]
    omega
  have hcancel : (2 ^ (s + 1) * badSet.card) * 2 ^ ((s + 1).size + 1) ≤
      2 ^ N * 2 ^ ((s + 1).size + 1) := by
    calc
      (2 ^ (s + 1) * badSet.card) * 2 ^ ((s + 1).size + 1) =
          2 ^ r * badSet.card := by
        calc
          _ = 2 ^ (s + 1) * 2 ^ ((s + 1).size + 1) * badSet.card := by ac_rfl
          _ = 2 ^ ((s + 1) + ((s + 1).size + 1)) * badSet.card := by
            rw [← Nat.pow_add]
          _ = 2 ^ r * badSet.card := by rw [hr]
      _ ≤ (2 * (s + 1)) * 2 ^ N := hscaled
      _ ≤ 2 ^ ((s + 1).size + 1) * 2 ^ N :=
        Nat.mul_le_mul_right _ hslots
      _ = 2 ^ N * 2 ^ ((s + 1).size + 1) := Nat.mul_comm _ _
  have hstrong : 2 ^ (s + 1) * badSet.card ≤ 2 ^ N :=
    Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos (by decide : 0 < 2))
  have hdiv : 2 ^ s * badSet.card ≤ 2 ^ N / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hstrong
  change 2 ^ s * badSet.card ≤ 2 ^ N / 2
  exact hdiv

open Classical in
/-- Lemma used in the proof of `exists_subcubeTester_correctness`: use the one-point
subcube bound on independent point blocks to bound the chance that every sample is an agreement
point, assuming the polynomials differ at a Boolean point of the subcube. -/
private theorem subcubeTester_sampleError
    {P : Packing q} (E : PointEvaluator P) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
      (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime],
      (hp : p = bertrandPrime x.fieldBound) →
      ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
        Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
        (∃ u : BitString x.labelBits,
          (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) ∧
            eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) →
        2 ^ s * (Finset.univ.filter fun ρ : BitString (exists_subcubeTester_coins E (x, s)) =>
          subcubeTester_allAgree
            (subcubeTester_roundData E B x s c₀ c₁ fix p ρ)
            A₀ A₁).card ≤ 2 ^ exists_subcubeTester_coins E (x, s) / 2 := by
  classical
  intro B x s c₀ c₁ fix p _ hp A₀ A₁ h₀ h₁ hdiff
  let L := x.labelBits
  let r := s + (s + 1).size + 2
  let w := L.size + p.size + 11
  let pointLength := L * w
  let pointReserve := L * (L.size + x.fieldBound.size + 13)
  let evalCoins := E.coins (x, r)
  let blockLength := pointReserve + 2 * evalCoins
  have hfieldLower : x.fieldBound < p := by
    calc
      x.fieldBound < bertrandPrime x.fieldBound :=
        (bertrandPrime_spec x.fieldBound_pos.ne').2.1
      _ = p := hp.symm
  have hlabelBound : 1000 * (L + 1) ^ 3 ≤ x.fieldBound := by
    dsimp [L, Succinct3CNFInstance.fieldBound]
    omega
  have hpLarge : 1000 * (L + 1) ^ 3 < p := hlabelBound.trans_lt hfieldLower
  have hpUpper : p ≤ 2 * x.fieldBound := by
    rw [hp]
    exact (bertrandPrime_spec x.fieldBound_pos.ne').2.2
  have hpSize : p.size ≤ x.fieldBound.size + 1 := by
    apply Nat.size_le.2
    calc
      p ≤ 2 * x.fieldBound := hpUpper
      _ < 2 * 2 ^ x.fieldBound.size :=
        (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 (Nat.lt_size_self x.fieldBound)
      _ = 2 ^ (x.fieldBound.size + 1) := by rw [pow_succ]; ring
  have hwordWidth : w ≤ L.size + x.fieldBound.size + 13 := by
    dsimp [w, L]
    omega
  have hpointReserve : pointLength ≤ pointReserve := by
    dsimp [pointLength, pointReserve]
    exact Nat.mul_le_mul_left _ hwordWidth
  have hpointPrefix : pointLength ≤ blockLength := by
    dsimp [blockLength]
    omega
  let pointGood : List Bool → Prop := fun e =>
    eval (subcubePoint p L w fix e) A₀ = eval (subcubePoint p L w fix e) A₁
  have hpointCount :
      1000 * (Finset.univ.filter fun e : BitString pointLength =>
        pointGood (List.ofFn e)).card ≤ 2 ^ pointLength := by
    simpa only [pointGood, pointLength, w, L] using
      (card_filter_eval_subcubePoint_eq_le (L := x.labelBits) hpLarge h₀.1 h₁.1 fix hdiff)
  let blockGood : BitString blockLength → Prop := fun e =>
    pointGood ((List.ofFn e).take pointLength)
  have hprefixCount :
      (Finset.univ.filter blockGood).card =
        2 ^ (blockLength - pointLength) *
          (Finset.univ.filter fun e : BitString pointLength =>
            pointGood (List.ofFn e)).card := by
    simpa only [blockGood] using
      (BitString.card_filter_take (k := pointLength) (K := blockLength) hpointPrefix pointGood)
  have hblockCount : 1000 * (Finset.univ.filter blockGood).card ≤ 2 ^ blockLength := by
    rw [hprefixCount]
    calc
      1000 * (2 ^ (blockLength - pointLength) *
          (Finset.univ.filter fun e : BitString pointLength =>
            pointGood (List.ofFn e)).card) =
          2 ^ (blockLength - pointLength) *
            (1000 * (Finset.univ.filter fun e : BitString pointLength =>
              pointGood (List.ofFn e)).card) := by ring
      _ ≤ 2 ^ (blockLength - pointLength) * 2 ^ pointLength :=
        Nat.mul_le_mul_left _ hpointCount
      _ = 2 ^ blockLength := by
        rw [← pow_add, Nat.sub_add_cancel hpointPrefix]
  have hblockHalf : 2 * (Finset.univ.filter blockGood).card ≤ 2 ^ blockLength := by
    omega
  have hcoinLength : exists_subcubeTester_coins E (x, s) = (s + 1) * blockLength := by
    rfl
  let allGoodSet : Finset (BitString (exists_subcubeTester_coins E (x, s))) :=
    Finset.univ.filter fun ρ => ∀ i : Fin (s + 1), blockGood (block ρ i)
  have hblocks : 2 ^ (s + 1) * allGoodSet.card ≤
      2 ^ exists_subcubeTester_coins E (x, s) := by
    calc
      2 ^ (s + 1) * allGoodSet.card ≤ 2 ^ ((s + 1) * blockLength) := by
        change 2 ^ (s + 1) *
          (Finset.univ.filter fun ρ : BitString ((s + 1) * blockLength) =>
            ∀ i : Fin (s + 1), blockGood (block ρ i)).card ≤ _
        exact BitString.two_pow_mul_card_filter_forall_block_le
          (k := s + 1) (m := blockLength) blockGood hblockHalf
      _ = 2 ^ exists_subcubeTester_coins E (x, s) := by rw [← hcoinLength]
  have hallGoodBound : 2 ^ s * allGoodSet.card ≤
      2 ^ exists_subcubeTester_coins E (x, s) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    calc
      (2 ^ s * allGoodSet.card) * 2 = 2 ^ (s + 1) * allGoodSet.card := by
        rw [pow_succ]
        ring
      _ ≤ 2 ^ exists_subcubeTester_coins E (x, s) := hblocks
  let sampleSet : Finset (BitString (exists_subcubeTester_coins E (x, s))) :=
    Finset.univ.filter fun ρ =>
      subcubeTester_allAgree
        (subcubeTester_roundData E B x s c₀ c₁ fix p ρ) A₀ A₁
  have hsubset : sampleSet ⊆ allGoodSet := by
    intro ρ hρ
    have hall := (Finset.mem_filter.mp hρ).2
    change ∀ d ∈ subcubeTester_roundData
        E B x s c₀ c₁ fix p ρ, eval d.1 A₀ = eval d.1 A₁ at hall
    simp only [allGoodSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have hfull :
        ((List.ofFn ρ).drop (i.val * blockLength)).take blockLength =
          List.ofFn (block ρ i) := by
      exact BitString.listBlock_ofFn ρ i
    have hslice :
        ((List.ofFn ρ).drop (i.val * blockLength)).take pointLength =
          (List.ofFn (block ρ i)).take pointLength := by
      calc
        _ = (((List.ofFn ρ).drop (i.val * blockLength)).take blockLength).take pointLength := by
          rw [List.take_take, Nat.min_eq_left hpointPrefix]
        _ = _ := by rw [hfull]
    let rounds := subcubeTester_roundData E B x s c₀ c₁ fix p ρ
    have hi : i.val < rounds.length := by
      simp [rounds, subcubeTester_roundData]
      omega
    have hround := hall rounds[i.val] (List.get_mem rounds ⟨i.val, hi⟩)
    have hround' :
        eval (subcubePoint p L w fix
          (((List.ofFn ρ).drop (i.val * blockLength)).take pointLength)) A₀ =
        eval (subcubePoint p L w fix
          (((List.ofFn ρ).drop (i.val * blockLength)).take pointLength)) A₁ := by
      simpa only [rounds, subcubeTester_roundData,
        List.getElem_map, List.getElem_range] using hround
    dsimp [blockGood, pointGood]
    rw [← hslice]
    exact hround'
  have hcard := Finset.card_le_card hsubset
  calc
    2 ^ s * sampleSet.card ≤ 2 ^ s * allGoodSet.card := Nat.mul_le_mul_left _ hcard
    _ ≤ 2 ^ exists_subcubeTester_coins E (x, s) / 2 := hallGoodBound

/-- Lemma used in the proof of `exists_subcubeTester_correctness`: combine the two
disjoint error sources by a finite union bound. -/
private theorem subcubeTester_unionBound
    {N s : ℕ} (bad bad₀ bad₁ : Finset (BitString N))
    (hbad : bad ⊆ bad₀ ∪ bad₁)
    (h₀ : 2 ^ s * bad₀.card ≤ 2 ^ N / 2)
    (h₁ : 2 ^ s * bad₁.card ≤ 2 ^ N / 2) :
    2 ^ s * bad.card ≤ 2 ^ N := by
  have hcard : bad.card ≤ bad₀.card + bad₁.card :=
    (Finset.card_le_card hbad).trans (Finset.card_union_le bad₀ bad₁)
  calc
    2 ^ s * bad.card ≤ 2 ^ s * (bad₀.card + bad₁.card) := Nat.mul_le_mul_left _ hcard
    _ = 2 ^ s * bad₀.card + 2 ^ s * bad₁.card := Nat.mul_add _ _ _
    _ ≤ 2 ^ N / 2 + 2 ^ N / 2 := Nat.add_le_add h₀ h₁
    _ ≤ 2 ^ N := by omega

open Classical in
/-- Lemma used in the proof of `exists_subcubeTester`: bound the error probability of the
specified independent sample and evaluation experiment. -/
private theorem exists_subcubeTester_correctness {P : Packing q}
    (E : PointEvaluator P) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
      (fix : List (Option Bool)) (p : ℕ) [Fact p.Prime],
      (hp : p = bertrandPrime x.fieldBound) →
      ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
        Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
        2 ^ s * (Finset.univ.filter fun ρ : BitString (exists_subcubeTester_coins E (x, s)) =>
          ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
            (exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ)).card ≤
          2 ^ exists_subcubeTester_coins E (x, s) := by
  intro B x s c₀ c₁ fix p _ hp A₀ A₁ h₀ h₁
  let N := exists_subcubeTester_coins E (x, s)
  let badEval : BitString N → Prop := fun ρ =>
    subcubeTester_wrongEvaluator
      (subcubeTester_roundData E B x s c₀ c₁ fix p ρ) A₀ A₁
  let allAgree : BitString N → Prop := fun ρ =>
    subcubeTester_allAgree
      (subcubeTester_roundData E B x s c₀ c₁ fix p ρ) A₀ A₁
  let badSet : Finset (BitString N) :=
    Finset.univ.filter fun ρ =>
      ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
        (exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ)
  let evalSet : Finset (BitString N) := Finset.univ.filter badEval
  let sampleSet : Finset (BitString N) := Finset.univ.filter allAgree
  have hdet := subcubeTester_deterministic
    E B x s c₀ c₁ fix p hp A₀ A₁ h₀ h₁
  have heval := subcubeTester_evaluatorError
    E B x s c₀ c₁ fix p hp A₀ A₁ h₀ h₁
  have heval' : 2 ^ s * evalSet.card ≤ 2 ^ N / 2 := by
    simpa only [evalSet, badEval, N] using heval
  by_cases hdiff : ∃ u : BitString x.labelBits,
      (∀ (j : Fin x.labelBits) (v : Bool), fix.getD j none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁
  · have hsample := subcubeTester_sampleError
      E B x s c₀ c₁ fix p hp A₀ A₁ h₀ h₁ hdiff
    have hsample' : 2 ^ s * sampleSet.card ≤ 2 ^ N / 2 := by
      simpa only [sampleSet, allAgree, N] using hsample
    have hsubset : badSet ⊆ evalSet ∪ sampleSet := by
      intro ρ hρ
      have hbad : ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
          (exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ) :=
        (Finset.mem_filter.mp hρ).2
      rcases hdet ρ hbad with he | ⟨_, hs⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    have hbound := subcubeTester_unionBound
      badSet evalSet sampleSet hsubset heval' hsample'
    change 2 ^ s * badSet.card ≤ 2 ^ N
    exact hbound
  · have hsubset : badSet ⊆ evalSet := by
      intro ρ hρ
      have hbad : ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ fix
          (exists_subcubeTester_spec E B x s c₀ c₁ fix p ρ) :=
        (Finset.mem_filter.mp hρ).2
      rcases hdet ρ hbad with he | ⟨hdiff', _⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      · exact (hdiff hdiff').elim
    have hcard := Finset.card_le_card hsubset
    have hbound : 2 ^ s * badSet.card ≤ 2 ^ N := by
      calc
        2 ^ s * badSet.card ≤ 2 ^ s * evalSet.card := Nat.mul_le_mul_left _ hcard
        _ ≤ 2 ^ N / 2 := heval'
        _ ≤ 2 ^ N := Nat.div_le_self _ _
    change 2 ^ s * badSet.card ≤ 2 ^ N
    exact hbound

/-- Node 7.5 (identity test on a subcube). Draw `s + 1` points of the subcube by `subcubePoint`
on separate blocks of `L (L.size + p.size + 11)` coins, evaluate both proofs at each point with
the error exponent `s + (s + 1).size + 2`, refuse for the first refused evaluation, and report a
difference if two values differ. Multilinear polynomials that agree on the Boolean points of the
subcube agree on the whole subcube, and otherwise a random point separates them except with
probability at most `1 / 1000` (`card_filter_eval_subcubePoint_eq_le`). -/
theorem PointEvaluator.exists_subcubeTester {P : Packing q} (E : PointEvaluator P) :
    Nonempty (SubcubeTester P) := by
  classical
  obtain ⟨proc, hproc⟩ := exists_subcubeTester_process E
  refine ⟨{
    coins := exists_subcubeTester_coins E
    proc := proc
    coins_polyTime := exists_subcubeTester_coins_polyTime E
    correct := ?_
  }⟩
  intro B x s c₀ c₁ fix p hprime hp A₀ A₁ h₀ h₁
  have hrun := hproc B x s c₀ c₁ fix
  rw [← hp] at hrun
  simpa only [hrun] using
    (exists_subcubeTester_correctness E B x s c₀ c₁ fix p hp A₀ A₁ h₀ h₁)

/-- The outcome of the first-difference search is correct for the polynomials `A₀` and `A₁`: a
refusal `inl b` is reported only if the correction procedure is not exact for `A_b` on `π_b`; the
answer `inr none` only if `A₀ = A₁`; and the answer `inr (some lab)` only if the variable with
the label `lab` is the first variable, in the order `≺`, at which `A₀` and `A₁` differ. -/
def DiffOutcomeOK {L p : ℕ} (π₀ π₁ : List Bool → Bool) (A₀ A₁ : MvPolynomial (Fin L) (ZMod p)) :
    Bool ⊕ Option ℕ → Prop
  | .inl b => ¬ExactCorrection (if b then π₁ else π₀) (if b then A₁ else A₀)
  | .inr none => A₀ = A₁
  | .inr (some lab) =>
    eval (bitPoint (varOfLabel L lab)) A₀ ≠ eval (bitPoint (varOfLabel L lab)) A₁ ∧
      ∀ u : BitString L, VarLT u (varOfLabel L lab) → eval (bitPoint u) A₀ = eval (bitPoint u) A₁

open Classical in
/-- A first-difference finder: a deterministic polynomial-time oracle program on an instance
`x`, an error exponent `s` (in unary), two keys and a word of `coins (x, s)` random bits. If the
instance has a positive number of label bits and the proofs of both keys are close to multilinear
polynomials, its outcome is correct for them except on at most a `2 ^ (-s)` fraction of the
coins. -/
structure DifferenceFinder (P : Packing q) where
  /-- The number of random bits, on an instance and an error exponent. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The oracle program, on `((x, s, c₀, c₁), random bits)`. -/
  program : (Succinct3CNFInstance × ℕ × List Bool × List Bool) × List Bool →
    WordQueryComp Unit (Bool ⊕ Option ℕ)
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- The program is a deterministic polynomial-time oracle program. -/
  program_polyTime : IsOraclePPTOn
    (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
    (encSum encBool (encOption encNat))
    (fun i => OracleComp.interpret ProbOracleComp.query (program i))
  /-- Correctness with error `2 ^ (-s)`. -/
  correct : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound → 0 < x.labelBits →
    ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
      Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
      2 ^ s * (Finset.univ.filter fun ρ : BitString (coins (x, s)) =>
        ¬DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁
          (OracleComp.interpret (m := Id) (languageOracle B)
            (program ((x, s, c₀, c₁), List.ofFn ρ)))).card ≤ 2 ^ coins (x, s)

private def exists_differenceFinder_tagFix (L t : ℕ) : List (Option Bool) :=
  List.ofFn fun i : Fin L => if i.val < 2 then some (t.testBit i.val) else none

private def exists_differenceFinder_searchTrace {L : ℕ}
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    (Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool)) := Id.run do
  let mut stage := 0
  let mut trace := []
  for t in [1, 2, 3, 0].filter (fun t => t < 2 ^ L) do
    let fix := exists_differenceFinder_tagFix L t
    let answer := test stage fix
    trace := trace ++ [(fix, answer)]
    match answer with
    | .inl b => return (.inl b, trace)
    | .inr false => stage := stage + 1
    | .inr true =>
      let mut fix := exists_differenceFinder_tagFix L t
      for j in (List.range L).reverse.filter (fun j => 2 ≤ j) do
        let nextFix := fix.set j (some false)
        let answer := test stage nextFix
        trace := trace ++ [(nextFix, answer)]
        match answer with
        | .inl b => return (.inl b, trace)
        | .inr d =>
          fix := fix.set j (some (!d))
          stage := stage + 1
      return (.inr (some (Nat.ofBits fun j : Fin L => fix.getD j.val none == some true)), trace)
  return (.inr none, trace)

private def exists_differenceFinder_search {L : ℕ}
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) : Bool ⊕ Option ℕ :=
  (exists_differenceFinder_searchTrace (L := L) test).1

private def exists_differenceFinder_coins {q : Polynomial ℕ} {P : Packing q}
    (T : SubcubeTester P) : Succinct3CNFInstance × ℕ → ℕ := fun xs =>
  (xs.1.labelBits + 2) * T.coins (xs.1, xs.2 + (xs.1.labelBits + 2).size)

private noncomputable def exists_differenceFinder_test {q : Polynomial ℕ} {P : Packing q}
    (T : SubcubeTester P) (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
    (c₀ c₁ : List Bool) (ρ : BitString (exists_differenceFinder_coins T (x, s)))
    (stage : ℕ) (fix : List (Option Bool)) : Bool ⊕ Bool :=
  T.proc.run B ((x, s + (x.labelBits + 2).size, c₀, c₁, fix),
    ((List.ofFn ρ).drop
      (stage * T.coins (x, s + (x.labelBits + 2).size))).take
      (T.coins (x, s + (x.labelBits + 2).size)))

private def exists_differenceFinder_pathBad {L p : ℕ} (π₀ π₁ : List Bool → Bool)
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) : Prop :=
  ∃ e ∈ (exists_differenceFinder_searchTrace (L := L) test).2,
    ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1 e.2

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: the oracle
program for one subcube test, chosen from `NonadaptiveProc.exists_program`. -/
private noncomputable def differenceFinder_testProgramChoice
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P) :=
  Classical.choose (NonadaptiveProc.exists_program T.proc)

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: turn the
nonadaptive subcube test into one polynomial-time oracle program, with its exact semantics. -/
private theorem differenceFinder_testProgram
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P) :
    IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i)) ∧
    ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_testProgramChoice T i) =
          T.proc.run B i := by
  exact Classical.choose_spec (NonadaptiveProc.exists_program T.proc)

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: the bounded
tag and coordinate search, with one query program call at each visited stage. -/
private noncomputable def differenceFinder_compiledProgram
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P) :
    (Succinct3CNFInstance × ℕ × List Bool × List Bool) × List Bool →
      WordQueryComp Unit (Bool ⊕ Option ℕ) := fun i => do
  let (x, s, c₀, c₁) := i.1
  let ρ := i.2
  let r := s + (x.labelBits + 2).size
  let m := T.coins (x, r)
  let mut stage := 0
  let mut refusal : Option Bool := none
  let mut chosenTag : Option ℕ := none
  for t in [1, 2, 3, 0].filter (fun t => t < 2 ^ x.labelBits) do
    if refusal.isNone && chosenTag.isNone then
      let fix := exists_differenceFinder_tagFix x.labelBits t
      let coins := (ρ.drop (stage * m)).take m
      let answer ← differenceFinder_testProgramChoice T
        ((x, r, c₀, c₁, fix), coins)
      match answer with
      | .inl b => refusal := some b
      | .inr false => stage := stage + 1
      | .inr true => chosenTag := some t
  match refusal with
  | some b => pure (.inl b)
  | none =>
    match chosenTag with
    | none => pure (.inr none)
    | some t => do
      let mut fix := exists_differenceFinder_tagFix x.labelBits t
      let mut coordRefusal : Option Bool := none
      for j in (List.range x.labelBits).reverse.filter (fun j => 2 ≤ j) do
        if coordRefusal.isNone then
          let nextFix := fix.set j (some false)
          let coins := (ρ.drop (stage * m)).take m
          let answer ← differenceFinder_testProgramChoice T
            ((x, r, c₀, c₁, nextFix), coins)
          match answer with
          | .inl b => coordRefusal := some b
          | .inr d =>
            fix := fix.set j (some (!d))
            stage := stage + 1
      match coordRefusal with
      | some b => pure (.inl b)
      | none =>
        pure (.inr (some (Nat.ofBits fun j : Fin x.labelBits =>
          fix.getD j.val none == some true)))

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: certify the
bounded program assembled from polynomial-time subcube-test calls as polynomial time. -/
private abbrev compiledPPT_Input :=
  (Succinct3CNFInstance × ℕ × List Bool × List Bool) × List Bool

private abbrev compiledPPT_TagState :=
  ℕ × (Option Bool × Option ℕ)

private noncomputable def compiledPPT_tagPhase
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input) :
    WordQueryComp Unit compiledPPT_TagState := do
  let (x, s, c₀, c₁) := i.1
  let ρ := i.2
  let r := s + (x.labelBits + 2).size
  let m := T.coins (x, r)
  let mut stage := 0
  let mut refusal : Option Bool := none
  let mut chosenTag : Option ℕ := none
  for t in [1, 2, 3, 0].filter (fun t => t < 2 ^ x.labelBits) do
    if refusal.isNone && chosenTag.isNone then
      let fix := exists_differenceFinder_tagFix x.labelBits t
      let coins := (ρ.drop (stage * m)).take m
      let answer ← differenceFinder_testProgramChoice T
        ((x, r, c₀, c₁, fix), coins)
      match answer with
      | .inl b => refusal := some b
      | .inr false => stage := stage + 1
      | .inr true => chosenTag := some t
  pure (stage, refusal, chosenTag)

private noncomputable def compiledPPT_coordinatePhase
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (p : compiledPPT_Input ×
      compiledPPT_TagState) :
    WordQueryComp Unit (Bool ⊕ Option ℕ) := do
  let i := p.1
  let (x, s, c₀, c₁) := i.1
  let ρ := i.2
  let (stage, refusal, chosenTag) := p.2
  let r := s + (x.labelBits + 2).size
  let m := T.coins (x, r)
  match refusal with
  | some b => pure (.inl b)
  | none =>
    match chosenTag with
    | none => pure (.inr none)
    | some t => do
      let mut fix := exists_differenceFinder_tagFix x.labelBits t
      let mut coordRefusal : Option Bool := none
      let mut stage := stage
      for j in (List.range x.labelBits).reverse.filter (fun j => 2 ≤ j) do
        if coordRefusal.isNone then
          let nextFix := fix.set j (some false)
          let coins := (ρ.drop (stage * m)).take m
          let answer ← differenceFinder_testProgramChoice T
            ((x, r, c₀, c₁, nextFix), coins)
          match answer with
          | .inl b => coordRefusal := some b
          | .inr d =>
            fix := fix.set j (some (!d))
            stage := stage + 1
      match coordRefusal with
      | some b => pure (.inl b)
      | none =>
        pure (.inr (some (Nat.ofBits fun j : Fin x.labelBits =>
          fix.getD j.val none == some true)))

private noncomputable def compiledPPT_phasedProgram
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input) :
    WordQueryComp Unit (Bool ⊕ Option ℕ) := do
  let state ← compiledPPT_tagPhase T i
  compiledPPT_coordinatePhase T (i, state)

private abbrev tagPhase_StateEnc :=
  encProd encUnary (encProd (encOption encBool) (encOption encNat))

private def tagPhase_tags
    (i : compiledPPT_Input) : List ℕ :=
  [1, 2, 3, 0].filter (fun t => t < 2 ^ i.1.1.labelBits)

private noncomputable def tagPhase_singleTestStep
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (p : (compiledPPT_Input ×
      compiledPPT_TagState) × ℕ) :
    FunctionOracleComp Unit compiledPPT_TagState := do
  let i := p.1.1
  let (stage, refusal, chosenTag) := p.1.2
  let t := p.2
  let (x, s, c₀, c₁) := i.1
  let ρ := i.2
  let r := s + (x.labelBits + 2).size
  let m := T.coins (x, r)
  if refusal.isNone && chosenTag.isNone && t < 4 then
    let fix := exists_differenceFinder_tagFix x.labelBits t
    let coins := (ρ.drop (stage * m)).take m
    let answer ← OracleComp.interpret ProbOracleComp.query
      (differenceFinder_testProgramChoice T
        ((x, r, c₀, c₁, fix), coins))
    match answer with
    | .inl b => pure (stage, some b, chosenTag)
    | .inr false => pure (stage + 1, refusal, chosenTag)
    | .inr true => pure (stage, refusal, some t)
  else
    pure (stage, refusal, chosenTag)

private noncomputable def tagPhase_foldProgram
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input) :
    FunctionOracleComp Unit compiledPPT_TagState :=
  id <$> ((fun p => p.2) <$> (tagPhase_tags i).foldlM
    (fun p t => (fun state => (p.1, state)) <$>
      tagPhase_singleTestStep T
        (p, t))
    (i, (0, none, none)))

/-- Lemma used in the proof of `isOraclePPTOn_compiledPPT_tagPhase`:
certify one guarded subcube-test call, including the preparation of its instance, fixing pattern,
and coin block. -/
private theorem tagPhase_singleCallPPT
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i))) :
    IsOraclePPTOn
      (encProd
        (encProd
          (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
          tagPhase_StateEnc)
        encNat)
      tagPhase_StateEnc
      (tagPhase_singleTestStep T) := by
  classical
  let inputEnc := encProd
    (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits
  let stateEnc :=
    tagPhase_StateEnc
  let fullInputEnc := encProd (encProd inputEnc stateEnc) encNat
  have hx : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.1.1.1) fullInputEnc encSuccinct3CNF := by
    dsimp [fullInputEnc, inputEnc]
    fun_prop
  have hs : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.1.1.2.1) fullInputEnc encUnary := by
    dsimp [fullInputEnc, inputEnc]
    fun_prop
  have hc0 : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.1.1.2.2.1) fullInputEnc encBits := by
    dsimp [fullInputEnc, inputEnc]
    fun_prop
  have hc1 : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.1.1.2.2.2) fullInputEnc encBits := by
    dsimp [fullInputEnc, inputEnc]
    fun_prop
  have hrho : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.1.2) fullInputEnc encBits := by
    dsimp [fullInputEnc, inputEnc]
    fun_prop
  have hstage : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.2.1) fullInputEnc encUnary := by
    dsimp [fullInputEnc, inputEnc, stateEnc,
      tagPhase_StateEnc]
    fun_prop
  have ht : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.2) fullInputEnc encNat := by
    dsimp [fullInputEnc, inputEnc]
    fun_prop
  have hL := (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hL2 := hL.unary_add' (ComputableInPolyTime.const 2)
  have hsz := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hL2)
  have hr := hs.unary_add' hsz
  have hm := T.coins_polyTime.comp (hx.prod hr)
  have hrange := ComputableInPolyTime.range.comp hL
  have hbit : ComputableInPolyTime
      (fun z : ℕ × ℕ => if z.2 < 2 then some (z.1.testBit z.2) else none)
      (encProd encNat encUnary) (encOption encBool) := by
    polytime
  have htagFix : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        exists_differenceFinder_tagFix p.1.1.1.1.labelBits p.2)
      fullInputEnc (encList (encOption encBool)) := by
    have hmap := ComputableInPolyTime.mapWith hbit ht hrange
    convert hmap using 1
    funext p
    apply List.ext_getElem
    · simp [exists_differenceFinder_tagFix]
    · intro k h1 h2
      simp [exists_differenceFinder_tagFix]
  have hmul := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.unary_to_binary.comp hstage).prod
      (ComputableInPolyTime.unary_to_binary.comp hm))
  have hlen := ComputableInPolyTime.length_bits.comp hrho
  have hoff := ComputableInPolyTime.binary_min_unary' hlen hmul
  have hcoins := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hrho hoff) hm
  have hprepare : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        (((p.1.1.1.1,
            p.1.1.1.2.1 + (p.1.1.1.1.labelBits + 2).size,
            p.1.1.1.2.2.1,
            p.1.1.1.2.2.2,
            exists_differenceFinder_tagFix p.1.1.1.1.labelBits p.2),
          (p.1.1.2.drop (p.1.2.1 * T.coins
            (p.1.1.1.1, p.1.1.1.2.1 + (p.1.1.1.1.labelBits + 2).size))).take
            (T.coins (p.1.1.1.1,
              p.1.1.1.2.1 + (p.1.1.1.1.labelBits + 2).size))) :
          (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool))
      fullInputEnc
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits) := by
    have key := (hx.prod (hr.prod (hc0.prod (hc1.prod htagFix)))).prod hcoins
    convert key using 2 with p
    have hdrop : ∀ (l : List Bool) (n : ℕ), l.drop n = l.drop (min l.length n) := by
      intro l n
      by_cases h : n ≤ l.length
      · rw [Nat.min_eq_right h]
      · rw [Nat.min_eq_left (by omega), List.drop_of_length_le (by omega),
          List.drop_length]
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    rw [← hdrop]
  have hcondition : ComputableInPolyTime
      (fun p : (compiledPPT_Input ×
          compiledPPT_TagState) × ℕ =>
        p.1.2.2.1.isNone && p.1.2.2.2.isNone && decide (p.2 < 4))
      fullInputEnc encBool := by
    dsimp [fullInputEnc, inputEnc, stateEnc,
      tagPhase_StateEnc]
    polytime
  have hupdate : ComputableInPolyTime
      (fun z : ((compiledPPT_Input ×
          compiledPPT_TagState) × ℕ) ×
          (Bool ⊕ Bool) =>
        match z.2 with
        | .inl b => (z.1.1.2.1, some b, z.1.1.2.2.2)
        | .inr false => (z.1.1.2.1 + 1, z.1.1.2.2.1, z.1.1.2.2.2)
        | .inr true => (z.1.1.2.1, z.1.1.2.2.1, some z.1.2))
      (encProd fullInputEnc (encSum encBool encBool)) stateEnc := by
    have hleft : ComputableInPolyTime
        (fun z : (((compiledPPT_Input ×
            compiledPPT_TagState) × ℕ) × Bool) =>
          (z.1.1.2.1, some z.2, z.1.1.2.2.2))
        (encProd fullInputEnc encBool) stateEnc := by
      dsimp [stateEnc,
        tagPhase_StateEnc]
      polytime
    have hright : ComputableInPolyTime
        (fun z : (((compiledPPT_Input ×
            compiledPPT_TagState) × ℕ) × Bool) =>
          if z.2 then (z.1.1.2.1, z.1.1.2.2.1, some z.1.2)
          else (z.1.1.2.1 + 1, z.1.1.2.2.1, z.1.1.2.2.2))
        (encProd fullInputEnc encBool) stateEnc := by
      have hcond : ComputableInPolyTime (fun z => z.2)
          (encProd fullInputEnc encBool) encBool := by
        fun_prop
      have hy : ComputableInPolyTime
          (fun z : (((compiledPPT_Input ×
              compiledPPT_TagState) × ℕ) × Bool) =>
            (z.1.1.2.1, z.1.1.2.2.1, some z.1.2))
          (encProd fullInputEnc encBool) stateEnc := by
        dsimp [stateEnc,
          tagPhase_StateEnc]
        polytime
      have hn : ComputableInPolyTime
          (fun z : (((compiledPPT_Input ×
              compiledPPT_TagState) × ℕ) × Bool) =>
            (z.1.1.2.1 + 1, z.1.1.2.2.1, z.1.1.2.2.2))
          (encProd fullInputEnc encBool) stateEnc := by
        dsimp [stateEnc,
          tagPhase_StateEnc]
        polytime
      exact hcond.ite hy hn
    have hupdate' := ComputableInPolyTime.sumElimSnd
      (α := Bool) (β := Bool)
      (γ := (compiledPPT_Input ×
        compiledPPT_TagState) × ℕ)
      (δ := compiledPPT_TagState)
      (ea := encBool) (eb := encBool) (eg := fullInputEnc) (ed := stateEnc)
      (left := fun p b => (p.1.2.1, some b, p.1.2.2.2))
      (right := fun p d => if d then (p.1.2.1, p.1.2.2.1, some p.2)
        else (p.1.2.1 + 1, p.1.2.2.1, p.1.2.2.2)) hleft hright
    convert hupdate' using 1
    funext z
    cases z.2 with
    | inl b => rfl
    | inr d => cases d <;> rfl
  have hcall := htest.preprocess hprepare
  have hyes := hcall.map_with (f := fun p answer =>
      match answer with
      | .inl b => (p.1.2.1, some b, p.1.2.2.2)
      | .inr false => (p.1.2.1 + 1, p.1.2.2.1, p.1.2.2.2)
      | .inr true => (p.1.2.1, p.1.2.2.1, some p.2)) hupdate
  have hno : IsOraclePPTOn (Operation := Unit) fullInputEnc stateEnc
      (fun p => pure p.1.2) := by
    have hstate : ComputableInPolyTime
        (fun p : (compiledPPT_Input ×
            compiledPPT_TagState) × ℕ =>
          p.1.2) fullInputEnc stateEnc := by
      dsimp [fullInputEnc, inputEnc]
      fun_prop
    exact hstate.isOraclePPTOn
  have h := IsOraclePPTOn.cond hcondition hyes hno
  convert h using 2 with p
  unfold tagPhase_singleTestStep
  split_ifs with hguard
  · simp only [hguard, ↓reduceIte, map_eq_bind_pure_comp]
    congr 1
    funext answer
    cases answer with
    | inl b => rfl
    | inr d => cases d <;> rfl
  · simp [hguard]

/-- Lemma used in the proof of `tagPhase_stateGrowth`:
unfolding the guarded transition shows that support contains only its four possible outputs. -/
private theorem tagPhase_stateGrowth_guardedTransitions
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (p : (compiledPPT_Input ×
      compiledPPT_TagState) × ℕ)
    (state : compiledPPT_TagState)
    (hrefusal : p.1.2.2.1 = none) (htag : p.1.2.2.2 = none) (ht : p.2 < 4)
    (hstate : state ∈ OracleComp.support
      (tagPhase_singleTestStep T p)) :
    state = (p.1.2.1, (some false, none)) ∨
      state = (p.1.2.1, (some true, none)) ∨
      state = (p.1.2.1 + 1, (none, none)) ∨
      state = (p.1.2.1, (none, some p.2)) := by
  simp [tagPhase_singleTestStep,
    hrefusal, htag, ht] at hstate
  aesop

/-- Lemma used in the proof of `isOraclePPTOn_compiledPPT_tagPhase`:
one guarded transition grows the unary stage and its bounded optional tag by at most a constant. -/
private theorem tagPhase_stateGrowth
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (p : (compiledPPT_Input ×
      compiledPPT_TagState) × ℕ)
    (state : compiledPPT_TagState)
    (hstate : state ∈ OracleComp.support
      (tagPhase_singleTestStep T p)) :
    (tagPhase_StateEnc state).length ≤
      (tagPhase_StateEnc p.1.2).length + 8 := by
  classical
  rcases p with ⟨⟨i, ⟨stage, ⟨refusal, chosenTag⟩⟩⟩, t⟩
  cases refusal with
  | some b =>
    simp [tagPhase_singleTestStep]
      at hstate
    subst state
    simp [tagPhase_StateEnc,
      encUnary_apply, List.length_replicate]
  | none =>
    cases chosenTag with
    | some oldTag =>
      simp [tagPhase_singleTestStep]
        at hstate
      subst state
      simp [tagPhase_StateEnc,
        encUnary_apply, List.length_replicate]
    | none =>
      by_cases ht : t < 4
      · have htrans :=
          tagPhase_stateGrowth_guardedTransitions
            T ((i, (stage, (none, none))), t) state rfl rfl ht hstate
        have htagBits : t.bits.length ≤ 2 := by
          calc
            t.bits.length = Nat.size t := by simp [Nat.size_eq_bits_len]
            _ ≤ Nat.size 3 := Nat.size_le_size (by omega)
            _ = 2 := by decide
        cases htrans with
        | inl h =>
          cases h
          simp [tagPhase_StateEnc,
            encUnary_apply, List.length_replicate, encBool_apply]
        | inr h =>
          cases h with
          | inl h =>
            cases h
            simp [tagPhase_StateEnc,
              encUnary_apply, List.length_replicate, encBool_apply]
          | inr h =>
            cases h with
            | inl h =>
              cases h
              simp [tagPhase_StateEnc,
                encUnary_apply, List.length_replicate]
              omega
            | inr h =>
              cases h
              simp [tagPhase_StateEnc,
                encUnary_apply, List.length_replicate]
              omega
      · simp [tagPhase_singleTestStep,
          ht] at hstate
        subst state
        simp [tagPhase_StateEnc,
          encUnary_apply, List.length_replicate]

/-- Lemma used in the proof of `isOraclePPTOn_compiledPPT_tagPhase`:
the fixed four-item fold has polynomial time and constant state growth when each individual call
is polynomial time. -/
private theorem tagPhase_foldPPT
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i))) :
    IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
      (encProd encNat (encProd (encOption encBool) (encOption encNat)))
      (tagPhase_foldProgram T) := by
  let inputEnc :=
    encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits
  let stateEnc :=
    tagPhase_StateEnc
  let accEnc := encProd inputEnc stateEnc
  let tags := tagPhase_tags
  have htags : ComputableInPolyTime tags inputEnc (encList encNat) := by
    dsimp [tags, tagPhase_tags]
    apply ComputableInPolyTime.filterWithInput
      (list := fun _ : compiledPPT_Input =>
        [1, 2, 3, 0])
    · exact ComputableInPolyTime.const ([1, 2, 3, 0] : List ℕ)
    · fun_prop
  let initial : compiledPPT_Input →
      compiledPPT_Input ×
        compiledPPT_TagState :=
    fun i => (i, (0, none, none))
  have hinitial : ComputableInPolyTime initial inputEnc accEnc := by
    dsimp [initial, accEnc, inputEnc]
    fun_prop
  let step :
      (compiledPPT_Input ×
        compiledPPT_TagState) → ℕ →
        FunctionOracleComp Unit
          (compiledPPT_Input ×
            compiledPPT_TagState) :=
    fun acc t => (fun state => (acc.1, state)) <$>
      tagPhase_singleTestStep T
        (acc, t)
  have hstep : IsOraclePPTOn (encProd accEnc encNat) accEnc (Function.uncurry step) := by
    have hsingle :=
      tagPhase_singleCallPPT
        T htest
    dsimp [step]
    exact hsingle.map_with (f := fun p state => (p.1.1, state)) (by fun_prop)
  have hgrowth : ∀ acc t, ∀ next ∈ OracleComp.support (step acc t),
      (accEnc next).length ≤ (accEnc acc).length + 8 := by
    intro acc t next hnext
    obtain ⟨state, hstate, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hstate :=
      tagPhase_stateGrowth
        T (acc, t) state hstate
    simp only [accEnc, length_encProd]
    have hstate' : (stateEnc state).length ≤ (stateEnc acc.2).length + 8 := by
      simpa only [stateEnc, tagPhase_StateEnc] using hstate
    omega
  have hloop := IsOraclePPTOn.foldlM_of_bounded_growth (fallback := 0)
    (list := tags) (initial := initial) (step := step)
    htags hinitial hstep (growth := 8) hgrowth
  have hstate := hloop.map (ComputableInPolyTime.snd inputEnc stateEnc)
  have hreencode : ComputableInPolyTime
      id
      stateEnc (encProd encNat (encProd (encOption encBool) (encOption encNat))) := by
    dsimp [stateEnc]
    change ComputableInPolyTime
      (fun state : compiledPPT_TagState =>
        (state.1, state.2))
      (encProd encUnary (encProd (encOption encBool) (encOption encNat)))
      (encProd encNat (encProd (encOption encBool) (encOption encNat)))
    exact
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.fst encUnary
          (encProd (encOption encBool) (encOption encNat)))).prod
        (ComputableInPolyTime.snd encUnary
          (encProd (encOption encBool) (encOption encNat)))
  have hfinal := hstate.map hreencode
  change IsOraclePPTOn inputEnc
    (encProd encNat (encProd (encOption encBool) (encOption encNat)))
    (fun i => id <$> ((fun p => p.2) <$>
      (tagPhase_tags i).foldlM
        (fun p t => (fun state => (p.1, state)) <$>
          tagPhase_singleTestStep T
            (p, t))
        (i, (0, none, none)))) at hfinal
  exact hfinal

/-- Lemma used in the proof of `isOraclePPTOn_compiledPPT_tagPhase`:
the fixed for-loop has the same state as the fold over the filtered tag list. -/
private theorem tagPhase_foldSemantics
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input) :
    OracleComp.interpret ProbOracleComp.query
      (compiledPPT_tagPhase T i) =
      tagPhase_foldProgram T i := by
  classical
  let body := fun (t : ℕ)
      (st : compiledPPT_TagState) =>
    if (st.2.1.isNone && st.2.2.isNone) = true then do
      let answer ← differenceFinder_testProgramChoice T
        ((i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size,
          i.1.2.2.1, i.1.2.2.2,
          exists_differenceFinder_tagFix i.1.1.labelBits t),
          List.take (T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))
            (List.drop (st.1 * T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size)) i.2))
      match answer with
      | .inl b => pure (ForInStep.yield (st.1, some b, st.2.2))
      | .inr false => pure (ForInStep.yield (st.1 + 1, st.2.1, st.2.2))
      | .inr true => pure (ForInStep.yield (st.1, st.2.1, some t))
    else pure (ForInStep.yield st)
  have hbody (t : ℕ)
      (st : compiledPPT_TagState)
      (ht : t < 4) :
      OracleComp.interpret ProbOracleComp.query (body t st) =
        (fun state => ForInStep.yield state) <$>
          tagPhase_singleTestStep
            T ((i, st), t) := by
    cases st with
    | mk stage state =>
      cases state with
      | mk refusal chosen =>
        cases refusal <;> cases chosen <;>
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Prod.mk.eta, and_self,
            ↓reduceIte, OracleComp.interpret_bind, tagPhase_singleTestStep, Option.isNone_none,
            Bool.and_self, ht, decide_true, map_eq_bind_pure_comp, bind_assoc, body,
            reduceCtorEq, and_false, OracleComp.interpret_pure, Option.isNone_some,
            Bool.and_false, Bool.and_true, Bool.false_eq_true, pure_bind, Function.comp_apply,
            and_true]
        congr 1
        funext answer
        cases answer with
        | inl b => simp [OracleComp.interpret_pure]
        | inr b => cases b <;> simp [OracleComp.interpret_pure]
  have hfor : ∀ (l : List ℕ), (∀ t ∈ l, t < 4) →
      ∀ st : compiledPPT_TagState,
      OracleComp.interpret ProbOracleComp.query (forIn l st body) =
        Prod.snd <$> l.foldlM
          (fun p t => (fun state => (p.1, state)) <$>
            tagPhase_singleTestStep
              T (p, t)) (i, st) := by
    intro l
    induction l with
    | nil =>
      intro _ st
      simp [OracleComp.interpret_pure]
    | cons t l ih =>
      intro hsmall st
      have ht : t < 4 := hsmall t (by simp)
      have htail : ∀ u ∈ l, u < 4 := by
        intro u hu
        exact hsmall u (by simp [hu])
      rw [List.forIn_cons, List.foldlM_cons]
      simp only [OracleComp.interpret_bind, hbody t st ht, map_bind, bind_map_left]
      congr 1
      funext state
      exact ih htail state
  unfold compiledPPT_tagPhase
    tagPhase_foldProgram
    tagPhase_tags
  simp only [OracleComp.interpret_bind, OracleComp.interpret_pure]
  have hsmall : ∀ t ∈ [1, 2, 3, 0].filter (fun t => t < 2 ^ i.1.1.labelBits), t < 4 := by
    intro t ht
    have hmem : t ∈ [1, 2, 3, 0] := (List.mem_filter.mp ht).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> omega
  rw [hfor _ hsmall (0, none, none)]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  congr 1

/-- Lemma used in the proof of `isOraclePPTOn_compiledProgram`:
certify the fixed four-tag scan, including its polynomial-time preparation of each test call. -/
private theorem isOraclePPTOn_compiledPPT_tagPhase
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i))) :
    IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
      (encProd encNat (encProd (encOption encBool) (encOption encNat)))
      (fun i => OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (compiledPPT_tagPhase T i)) := by
  apply (tagPhase_foldPPT
    T htest).congr
  intro i State oracle s
  rw [tagPhase_foldSemantics]

private abbrev coordinatePhase_InputEnc :
    compiledPPT_Input ↪ List Bool :=
  encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits

/-- The accumulator of the coordinate loop: the (constant) input, the current fixing, the
refusal, and the stage counter. -/
private abbrev coordinatePhase_Acc :=
  compiledPPT_Input ×
    (List (Option Bool) × (Option Bool × ℕ))

private abbrev coordinatePhase_AccEnc :
    coordinatePhase_Acc ↪
      List Bool :=
  encProd coordinatePhase_InputEnc
    (encProd (encList (encOption encBool)) (encProd (encOption encBool) encNat))

/-- One iteration of the coordinate loop at coordinate `j`. -/
private noncomputable def coordinatePhase_loopStep
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (acc : coordinatePhase_Acc)
    (j : ℕ) :
    WordQueryComp Unit
      coordinatePhase_Acc :=
  if acc.2.2.1.isNone then do
    let answer ← differenceFinder_testProgramChoice T
      ((acc.1.1.1, acc.1.1.2.1 + (acc.1.1.1.labelBits + 2).size, acc.1.1.2.2.1, acc.1.1.2.2.2,
        acc.2.1.set j (some false)),
        (acc.1.2.drop (acc.2.2.2 * T.coins
          (acc.1.1.1, acc.1.1.2.1 + (acc.1.1.1.labelBits + 2).size))).take
          (T.coins (acc.1.1.1, acc.1.1.2.1 + (acc.1.1.1.labelBits + 2).size)))
    pure (match answer with
      | .inl b => (acc.1, acc.2.1, some b, acc.2.2.2)
      | .inr d => (acc.1, acc.2.1.set j (some (!d)), acc.2.2.1, acc.2.2.2 + 1))
  else pure acc

/-- The coordinate loop, started on stage `p.2.1` and tag `p.2.2`, as a fold. -/
private noncomputable def coordinatePhase_loopProgram
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (p : compiledPPT_Input × (ℕ × ℕ)) :
    WordQueryComp Unit (Bool ⊕ Option ℕ) :=
  (fun acc : coordinatePhase_Acc =>
    match acc.2.2.1 with
    | some b => (Sum.inl b : Bool ⊕ Option ℕ)
    | none => Sum.inr (some (Nat.ofBits fun j : Fin acc.1.1.1.labelBits =>
        acc.2.1.getD j.val none == some true))) <$>
  (((List.range p.1.1.1.labelBits).reverse).filter (fun j => 2 ≤ j)).foldlM
    (coordinatePhase_loopStep T)
    (p.1, exists_differenceFinder_tagFix p.1.1.1.labelBits p.2.2, none, p.2.1)

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: after a tag
`t` is chosen and no refusal happened, the coordinate phase is the fold of the loop step over the
coordinates `L - 1, ..., 2`, followed by reading the refusal or the packed bits. -/
private theorem coordinatePhase_loopEquation
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input) (stage t : ℕ) :
    compiledPPT_coordinatePhase T
        (i, (stage, none, some t)) =
      coordinatePhase_loopProgram
        T (i, (stage, t)) := by
  simp only [compiledPPT_coordinatePhase,
    coordinatePhase_loopProgram]
  have key : ∀ (l : List ℕ) (S : List (Option Bool) × Option Bool × ℕ),
      (fun S' => (i, S')) <$> (forIn l S fun j __s =>
        if __s.2.1.isNone = true then do
          let answer ←
            differenceFinder_testProgramChoice T
              ((i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size, i.1.2.2.1, i.1.2.2.2,
                __s.1.set j (some false)),
                List.take (T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))
                  (List.drop (__s.2.2 * T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))
                    i.2))
          match answer with
            | Sum.inl b => pure (ForInStep.yield (__s.1, some b, __s.2.2))
            | Sum.inr d => pure (ForInStep.yield (__s.1.set j (some !d), __s.2.1, __s.2.2 + 1))
        else pure (ForInStep.yield (__s.1, __s.2.1, __s.2.2))) =
      l.foldlM
        (coordinatePhase_loopStep
          T) (i, S) := by
    intro l
    induction l with
    | nil => intro S; simp
    | cons j l ih =>
      intro S
      rw [List.forIn_cons, List.foldlM_cons]
      simp only [coordinatePhase_loopStep]
      by_cases hS : S.2.1.isNone = true
      · simp only [hS, ↓reduceIte, bind_assoc, map_bind]
        congr 1
        funext answer
        cases answer with
        | inl b => simp only [pure_bind]; exact ih _
        | inr d => simp only [pure_bind]; exact ih _
      · simp only [hS]
        exact ih _
  rw [← key]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
  refine congrArg (Bind.bind (m := WordQueryComp Unit) _) ?_
  funext S
  rcases S with ⟨_, r, _⟩
  cases r <;> simp

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: the input of
one subcube-test call of the loop step (the fixing with coordinate `j` set to `some false`, and the
coin block `ρ[stage * m, (stage + 1) * m)` for `m = T.coins (x, s + (L + 2).size)`) is
polynomial-time computable from the accumulator and `j`. The binary `stage * m` may be huge, so
the drop offset is clamped to `ρ.length`. -/
private theorem coordinatePhase_prepare
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P) :
    ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        (((pr.1.1.1.1, pr.1.1.1.2.1 + (pr.1.1.1.1.labelBits + 2).size, pr.1.1.1.2.2.1,
          pr.1.1.1.2.2.2, pr.1.2.1.set pr.2 (some false)),
          (pr.1.1.2.drop (pr.1.2.2.2 * T.coins
            (pr.1.1.1.1, pr.1.1.1.2.1 + (pr.1.1.1.1.labelBits + 2).size))).take
            (T.coins (pr.1.1.1.1, pr.1.1.1.2.1 + (pr.1.1.1.1.labelBits + 2).size))) :
          (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool))
      (encProd
        coordinatePhase_AccEnc
        encUnary)
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits) := by
  classical
  let E := encProd
    coordinatePhase_AccEnc
    encUnary
  have hx : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.1.1.1) E encSuccinct3CNF := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hs : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.1.1.2.1) E encUnary := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hc0 : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.1.1.2.2.1) E encBits := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hc1 : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.1.1.2.2.2) E encBits := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hrho : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.1.2) E encBits := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hfix : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.2.1) E (encList (encOption encBool)) := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hstage : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.2.2.2) E encNat := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hj : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.2) E encUnary := by
    dsimp [E, coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hL := (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hL2 := hL.unary_add' (ComputableInPolyTime.const 2)
  have hsz := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hL2)
  have hs' := hs.unary_add' hsz
  have hm := T.coins_polyTime.comp (hx.prod hs')
  have hSet : ComputableInPolyTime
      (fun z : List (Option Bool) × ℕ × Option Bool => z.1.set z.2.1 z.2.2)
      (encProd (encList (encOption encBool)) (encProd encUnary (encOption encBool)))
      (encList (encOption encBool)) :=
    ComputableInPolyTime.listSetWithInput _ (by fun_prop) (by fun_prop) (by fun_prop)
  have hfix' := hSet.comp (hfix.prod (hj.prod (ComputableInPolyTime.const (some false))))
  have hmul := ComputableInPolyTime.binary_mul.comp
    (hstage.prod (ComputableInPolyTime.unary_to_binary.comp hm))
  have hlen := ComputableInPolyTime.length_bits.comp hrho
  have hoff := ComputableInPolyTime.binary_min_unary' hlen hmul
  have hcoins := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hrho hoff) hm
  have key := (hx.prod (hs'.prod (hc0.prod (hc1.prod hfix')))).prod hcoins
  convert key using 2 with pr
  have hdrop : ∀ (l : List Bool) (n : ℕ), l.drop n = l.drop (min l.length n) := by
    intro l n
    by_cases h : n ≤ l.length
    · rw [Nat.min_eq_right h]
    · rw [Nat.min_eq_left (by omega), List.drop_of_length_le (by omega),
        List.drop_length]
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [← hdrop]

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: the pure
accumulator update after a test answer (`inl b` records the refusal `some b`; `inr d` sets
coordinate `j` to `some (!d)` and increments the stage) is polynomial-time computable. -/
private theorem coordinatePhase_update :
    ComputableInPolyTime
      (fun z : (coordinatePhase_Acc × ℕ) ×
          (Bool ⊕ Bool) =>
        (match z.2 with
          | .inl b => (z.1.1.1, z.1.1.2.1, some b, z.1.1.2.2.2)
          | .inr d => (z.1.1.1, z.1.1.2.1.set z.1.2 (some (!d)), z.1.1.2.2.1, z.1.1.2.2.2 + 1) :
          coordinatePhase_Acc))
      (encProd
        (encProd
          coordinatePhase_AccEnc
          encUnary)
        (encSum encBool encBool))
      coordinatePhase_AccEnc := by
  dsimp [coordinatePhase_AccEnc,
    coordinatePhase_InputEnc]
  have key := ComputableInPolyTime.sumElimWithInput
    (eg := encProd (encProd
      (encProd (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits)))
        encBits)
        (encProd (encList (encOption encBool)) (encProd (encOption encBool) encNat)))
      encUnary) (encSum encBool encBool))
    (value := fun z : (coordinatePhase_Acc × ℕ) ×
          (Bool ⊕ Bool) => z.2)
    (left := fun z b => (z.1.1.1, z.1.1.2.1, some b, z.1.1.2.2.2))
    (right := fun z d => (z.1.1.1, z.1.1.2.1.set z.1.2 (some (!d)), z.1.1.2.2.1,
      z.1.1.2.2.2 + 1))
    (ComputableInPolyTime.snd _ _) (by polytime) (by
      have hSet : ComputableInPolyTime
          (fun z : List (Option Bool) × ℕ × Option Bool => z.1.set z.2.1 z.2.2)
          (encProd (encList (encOption encBool)) (encProd encUnary (encOption encBool)))
          (encList (encOption encBool)) :=
        ComputableInPolyTime.listSetWithInput _ (by fun_prop) (by fun_prop) (by fun_prop)
      fun_prop)
  convert key using 2 with z
  rcases z with ⟨_, _ | _⟩ <;> rfl

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: the loop
step is a strict oracle PPT program on (accumulator, coordinate), given the test certificate. -/
private theorem coordinatePhase_stepPPT
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i))) :
    IsOraclePPTOn
      (encProd
        coordinatePhase_AccEnc
        encUnary)
      coordinatePhase_AccEnc
      (fun pr => OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (coordinatePhase_loopStep
          T pr.1 pr.2)) := by
  classical
  have hcond : ComputableInPolyTime
      (fun pr : coordinatePhase_Acc × ℕ =>
        pr.1.2.2.1.isNone)
      (encProd
        coordinatePhase_AccEnc
        encUnary) encBool := by
    dsimp [coordinatePhase_AccEnc]
    fun_prop
  have hprep :=
    coordinatePhase_prepare
      T
  have hupd :=
    coordinatePhase_update
  have hyes := (htest.preprocess hprep).map_with
    (f := fun pr answer => match answer with
      | .inl b => (pr.1.1, pr.1.2.1, some b, pr.1.2.2.2)
      | .inr d => (pr.1.1, pr.1.2.1.set pr.2 (some (!d)), pr.1.2.2.1, pr.1.2.2.2 + 1))
    hupd
  have hno : IsOraclePPTOn (Operation := Unit)
      (encProd
        coordinatePhase_AccEnc
        encUnary)
      coordinatePhase_AccEnc
      (fun pr => pure pr.1) :=
    (ComputableInPolyTime.fst _ _).isOraclePPTOn
  have h := IsOraclePPTOn.cond hcond hyes hno
  convert h using 2 with pr
  unfold coordinatePhase_loopStep
  split_ifs with hc
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, map_eq_bind_pure_comp]
    congr 1
  · simp only [OracleComp.interpret_pure]

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: one loop
step grows the encoded accumulator by at most a constant. -/
private theorem coordinatePhase_growth
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P) :
    ∃ growth : ℕ, ∀ (acc : coordinatePhase_Acc)
      (j : ℕ),
      ∀ next ∈ OracleComp.support (OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (coordinatePhase_loopStep
          T acc j)),
      (coordinatePhase_AccEnc
        next).length ≤
      (coordinatePhase_AccEnc
        acc).length + growth := by
  have henc : ∀ v : Option Bool, (encOption encBool v).length ≤ 2 := by
    intro v; cases v <;> simp [encOption]
  have hset0 : ∀ (l : List (Option Bool)) (j : ℕ) (v : Option Bool),
      ((l.set j v).flatMap (fun a => delimit (encOption encBool a))).length ≤
        (l.flatMap (fun a => delimit (encOption encBool a))).length + 5 := by
    intro l
    induction l with
    | nil => intro j v; simp
    | cons a l ih =>
      intro j v
      cases j with
      | zero =>
        have := henc v
        simp [List.flatMap_cons, Cslib.Encoding.length_delimit]
        omega
      | succ j =>
        have := ih j v
        simp [List.flatMap_cons, Cslib.Encoding.length_delimit] at *
        omega
  have hset : ∀ (l : List (Option Bool)) (j : ℕ) (v : Option Bool),
      (encList (encOption encBool) (l.set j v)).length ≤
        (encList (encOption encBool) l).length + 5 :=
    fun l j v => hset0 l j v
  have hnat : ∀ n : ℕ, (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
    intro n
    change (n + 1).bits.length ≤ n.bits.length + 1
    have e1 := Nat.size_eq_bits_len n
    have e2 := Nat.size_eq_bits_len (n + 1)
    have h3 : (n + 1).size ≤ n.size + 1 := by
      refine Nat.size_le.2 ?_
      have h4 := Nat.lt_size_self n
      have h5 : 0 < 2 ^ n.size := by positivity
      rw [pow_succ]
      omega
    omega
  refine ⟨40, ?_⟩
  intro acc j next hnext
  rcases acc with ⟨i, fix, ref, stage⟩
  unfold coordinatePhase_loopStep at hnext
  by_cases h : ref.isNone = true
  · obtain rfl : ref = none := by simpa using h
    simp only [h, ite_true, OracleComp.interpret_bind, OracleComp.interpret_pure] at hnext
    simp only [bind_pure_comp, OracleComp.mem_supportWith_map_iff, Sum.exists,
        Bool.exists_bool, Bool.not_false, Bool.not_true] at hnext
    have hn1 := hnat stage
    have hs1 := hset fix j (some true)
    have hs2 := hset fix j (some false)
    rcases hnext with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;>
      simp [coordinatePhase_AccEnc,
        encOption] at * <;> omega
  · simp only [h] at hnext
    simp only [Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_pure,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hnext
    subst hnext
    omega

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: the list of
coordinates `L - 1, ..., 2` is polynomial-time computable (its length is at most `L ≤ |x|`). -/
private theorem coordinatePhase_list :
    ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        (((List.range p.1.1.1.labelBits).reverse).filter (fun j => 2 ≤ j)))
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat))
      (encList encUnary) := by
  have hx : ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        p.1.1.1)
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat)) encSuccinct3CNF := by
    dsimp [coordinatePhase_InputEnc]
    fun_prop
  have hL := (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hrange := ComputableInPolyTime.range.comp hL
  have hrev := (ComputableInPolyTime.listReverse encUnary).comp hrange
  have htest : ComputableInPolyTime (fun j : ℕ => decide (2 ≤ j)) encUnary encBool := by
    polytime
  exact (ComputableInPolyTime.filter htest).comp hrev

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: the initial
fixing `tagFix L t` (a list of length `L = x.labelBits`, with `some (t.testBit k)` at `k < 2`
and `none` elsewhere) is polynomial-time computable from the input and the tag `t`. -/
private theorem coordinatePhase_tagFix :
    ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        exists_differenceFinder_tagFix p.1.1.1.labelBits p.2.2)
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat))
      (encList (encOption encBool)) := by
  have hx : ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        p.1.1.1)
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat)) encSuccinct3CNF := by
    dsimp [coordinatePhase_InputEnc]
    fun_prop
  have hL := (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hrange := ComputableInPolyTime.range.comp hL
  have ht : ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        p.2.2)
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat)) encNat := by
    dsimp [coordinatePhase_InputEnc]
    fun_prop
  have hf : ComputableInPolyTime
      (fun z : ℕ × ℕ => if z.2 < 2 then some (z.1.testBit z.2) else none)
      (encProd encNat encUnary) (encOption encBool) := by
    polytime
  have hmap := ComputableInPolyTime.mapWith hf ht hrange
  convert hmap using 1
  funext p
  apply List.ext_getElem
  · simp [exists_differenceFinder_tagFix]
  · intro k h1 h2
    simp [exists_differenceFinder_tagFix]

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: the list of
coordinates `L - 1, ..., 2` and the initial accumulator are polynomial-time computable from the
input, the stage and the tag. -/
private theorem coordinatePhase_listAndInitial :
    ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        (((List.range p.1.1.1.labelBits).reverse).filter (fun j => 2 ≤ j)))
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat))
      (encList encUnary) ∧
    ComputableInPolyTime
      (fun p : compiledPPT_Input × (ℕ × ℕ) =>
        ((p.1, exists_differenceFinder_tagFix p.1.1.1.labelBits p.2.2, none, p.2.1) :
          coordinatePhase_Acc))
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat))
      coordinatePhase_AccEnc := by
  refine ⟨coordinatePhase_list,
    ?_⟩
  have htag :=
    coordinatePhase_tagFix
  polytime

/-- Lemma used in the proof of
`isOraclePPTOn_compiledPPT_coordinatePhase`: reading the
final accumulator (refusal, or the packed bits of the fixing) is polynomial-time computable. -/
private theorem coordinatePhase_readout :
    ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        match acc.2.2.1 with
        | some b => (Sum.inl b : Bool ⊕ Option ℕ)
        | none => Sum.inr (some (Nat.ofBits fun j : Fin acc.1.1.1.labelBits =>
            acc.2.1.getD j.val none == some true)))
      coordinatePhase_AccEnc
      (encSum encBool (encOption encNat)) := by
  classical
  have hx : ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        acc.1.1.1)
      coordinatePhase_AccEnc
      encSuccinct3CNF := by
    dsimp [coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hL := (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hfix : ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        acc.2.1)
      coordinatePhase_AccEnc
      (encList (encOption encBool)) := by
    dsimp [coordinatePhase_AccEnc,
      coordinatePhase_InputEnc]
    fun_prop
  have hread : ComputableInPolyTime
      (fun p : coordinatePhase_Acc × ℕ =>
        (fun acc j => acc.2.1.getD j none == some true) p.1 p.2)
      (encProd coordinatePhase_AccEnc
        encUnary) encBool := by
    have hget := ComputableInPolyTime.listGetDWithInput
      (hfix.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _) none
    have htest : ComputableInPolyTime (fun x : Option Bool => x == some true)
        (encOption encBool) encBool := by
      polytime
    exact htest.comp hget
  have hrange := ComputableInPolyTime.range.comp hL
  have hmap := ComputableInPolyTime.mapToBitsWithInput
    (f := fun acc j => acc.2.1.getD j none == some true) hrange hread
  have hbits : ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        List.ofFn (fun j : Fin acc.1.1.1.labelBits =>
          acc.2.1.getD j.val none == some true))
      coordinatePhase_AccEnc
      encBits := by
    have heq (acc : coordinatePhase_Acc) :
        List.ofFn (fun j : Fin acc.1.1.1.labelBits => acc.2.1.getD j.val none == some true) =
          (List.range acc.1.1.1.labelBits).map
            (fun j => acc.2.1.getD j none == some true) := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simpa only [Function.comp_def, heq] using hmap
  have hnat := ComputableInPolyTime.bitsToNat.comp hbits
  have hnatEq {n : ℕ} (f : Fin n → Bool) :
      Turing.MultiTapeTM.ofBits (List.ofFn f) = Nat.ofBits f := by
    rw [Turing.MultiTapeTM.ofBits_ofFn, Cslib.BitString.val_equivFin_eq_ofBits]
  have hnat' : ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        Nat.ofBits (fun j : Fin acc.1.1.1.labelBits =>
          acc.2.1.getD j.val none == some true))
      coordinatePhase_AccEnc
      encNat := hnat.of_enc_eq fun acc => congrArg encNat (hnatEq _).symm
  have hsome : ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        some (Nat.ofBits (fun j : Fin acc.1.1.1.labelBits =>
          acc.2.1.getD j.val none == some true)))
      coordinatePhase_AccEnc
      (encOption encNat) :=
    (ComputableInPolyTime.optionSome encNat).comp hnat'
  have hright : ComputableInPolyTime
      (fun acc : coordinatePhase_Acc =>
        (Sum.inr (some (Nat.ofBits (fun j : Fin acc.1.1.1.labelBits =>
          acc.2.1.getD j.val none == some true)) : Option ℕ) : Bool ⊕ Option ℕ))
      coordinatePhase_AccEnc
      (encSum encBool (encOption encNat)) :=
    (ComputableInPolyTime.sumInr encBool (encOption encNat)).comp hsome
  have hbody : ComputableInPolyTime
      (fun p : coordinatePhase_Acc × Bool =>
        (Sum.inl p.2 : Bool ⊕ Option ℕ))
      (encProd coordinatePhase_AccEnc
        encBool) (encSum encBool (encOption encNat)) :=
    (ComputableInPolyTime.sumInl encBool (encOption encNat)).comp
      (ComputableInPolyTime.snd _ _)
  refine (ComputableInPolyTime.optionElimWithInput
    (encC := encSum encBool (encOption encNat))
    (value := fun acc : coordinatePhase_Acc =>
      acc.2.2.1)
    (fallback := fun acc => Sum.inr (some (Nat.ofBits (fun j : Fin acc.1.1.1.labelBits =>
      acc.2.1.getD j.val none == some true))))
    (body := fun _ b => Sum.inl b)
    (by
      dsimp [coordinatePhase_AccEnc,
        coordinatePhase_InputEnc]
      fun_prop)
    hright hbody).of_enc_eq ?_
  intro acc
  cases acc.2.2.1 <;> rfl

/-- Lemma used in the proof of `isOraclePPTOn_compiledProgram`:
certify the coordinate descent, whose number of tests is bounded by the label width. -/
private theorem isOraclePPTOn_compiledPPT_coordinatePhase
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat))))
      (encSum encBool (encOption encNat))
      (fun p => OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (compiledPPT_coordinatePhase T p)) := by
  classical
  have hloop : IsOraclePPTOn
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat))
      (encSum encBool (encOption encNat))
      (fun p => OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (coordinatePhase_loopProgram
          T p)) := by
    obtain ⟨growth, hgrowth⟩ :=
      coordinatePhase_growth
        T
    obtain ⟨hlist, hinit⟩ :=
      coordinatePhase_listAndInitial
    have hfold := IsOraclePPTOn.foldlM_of_bounded_growth (Operation := Unit) (element := encUnary)
      0 hlist hinit
      (step := fun acc j => OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (coordinatePhase_loopStep
          T acc j))
      (coordinatePhase_stepPPT
        T htest)
      (growth := growth) hgrowth
    have hmap := hfold.map
      coordinatePhase_readout
    have hfoldM : ∀ (l : List ℕ)
        (a : coordinatePhase_Acc),
        OracleComp.interpret
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
          (l.foldlM
            (coordinatePhase_loopStep
              T) a) =
        l.foldlM (fun acc j => OracleComp.interpret
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
          (coordinatePhase_loopStep
            T acc j)) a := by
      intro l
      induction l with
      | nil => intro a; simp [OracleComp.interpret_pure]
      | cons j l ih =>
        intro a
        simp [List.foldlM_cons, OracleComp.interpret_bind, ih]
    convert hmap using 2 with p
    simp only [coordinatePhase_loopProgram,
      OracleComp.interpret_map, hfoldM]
  have hprepare : ComputableInPolyTime
      (fun p : compiledPPT_Input ×
        compiledPPT_TagState =>
        (p.1, (p.2.1, p.2.2.2.getD 0)))
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat))))
      (encProd
        coordinatePhase_InputEnc
        (encProd encNat encNat)) := by
    fun_prop
  have hchosen' := hloop.preprocess hprepare
  have hcond : ComputableInPolyTime
      (fun p : compiledPPT_Input ×
        compiledPPT_TagState =>
        p.2.2.1.isNone && p.2.2.2.isSome)
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat)))) encBool := by
    fun_prop
  have hdefault : ComputableInPolyTime
      (fun p : compiledPPT_Input ×
        compiledPPT_TagState =>
        (p.2.2.1).elim (.inr none) (fun b => .inl b))
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat))))
      (encSum encBool (encOption encNat)) := by
    refine ComputableInPolyTime.optionElimWithInput (encB := encBool)
      (encC := encSum encBool (encOption encNat))
      (value := fun p : compiledPPT_Input ×
        compiledPPT_TagState => p.2.2.1)
      (fallback := fun _ => Sum.inr none) (body := fun _ b => Sum.inl b) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · fun_prop
  have hrefuse : IsOraclePPTOn (Operation := Unit)
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat))))
      (encSum encBool (encOption encNat))
      (fun p => pure ((p.2.2.1).elim (.inr none) (fun b => .inl b))) :=
    hdefault.isOraclePPTOn
  have h := IsOraclePPTOn.cond hcond hchosen' hrefuse
  apply h.congr
  intro p State oracle s
  rcases p with ⟨i, stage, refusal, chosenTag⟩
  cases refusal <;> cases chosenTag <;>
    simp [compiledPPT_coordinatePhase,
      OracleComp.interpret_pure,
      ← coordinatePhase_loopEquation,
      compiledPPT_coordinatePhase]

/-- Lemma used in the proof of `isOraclePPTOn_compiledProgram`:
compose the tag scan and coordinate descent certificates. -/
private theorem compiledPPT_composePhases
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htag : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
      (encProd encNat (encProd (encOption encBool) (encOption encNat)))
      (fun i => OracleComp.interpret ProbOracleComp.query
        (compiledPPT_tagPhase T i)))
    (hcoordinate : IsOraclePPTOn
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat))))
      (encSum encBool (encOption encNat))
      (fun p => OracleComp.interpret ProbOracleComp.query
        (compiledPPT_coordinatePhase T p))) :
    IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
      (encSum encBool (encOption encNat))
      (fun i => OracleComp.interpret
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool))
        (compiledPPT_phasedProgram T i)) := by
  have hcoordinate' : IsOraclePPTOn
      (encProd
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd encNat (encProd (encOption encBool) (encOption encNat))))
      (encSum encBool (encOption encNat))
      (fun p => OracleComp.interpret ProbOracleComp.query
        (compiledPPT_coordinatePhase T
          (p.1, p.2))) := by
    simpa using hcoordinate
  have h := IsOraclePPTOn.bind_with (second := fun i state =>
      OracleComp.interpret ProbOracleComp.query
        (compiledPPT_coordinatePhase T
          (i, state))) htag hcoordinate'
  apply h.congr
  intro i State oracle s
  simp [compiledPPT_phasedProgram,
    OracleComp.interpret_bind]

/-- Lemma used in the proof of
`compiledPPT_phaseEquality`: after a tag
has been selected, the coordinate loop gives the same program when its loop state is reordered
from `(stage, fix, refusal)` to `(fix, refusal, stage)`. -/
private theorem phaseEquality_coordinateLoopStateReordering
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input)
    (stage t : ℕ) :
    (do
      let state ← forIn
        (((List.range i.1.1.labelBits).reverse).filter (fun j => 2 ≤ j))
        (stage, exists_differenceFinder_tagFix i.1.1.labelBits t, none)
        (fun j state => if state.2.2 = none then do
          let answer ← differenceFinder_testProgramChoice T
            ((i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size, i.1.2.2.1,
              i.1.2.2.2, state.2.1.set j (some false)),
              (i.2.drop (state.1 * T.coins
                (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))).take
                (T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size)))
          match answer with
          | .inl b => pure (ForInStep.yield (state.1, state.2.1, some b))
          | .inr d => pure (ForInStep.yield
              (state.1 + 1, state.2.1.set j (some (!d)), state.2.2))
        else pure (ForInStep.yield state))
      match state.2.2 with
      | some b => pure (Sum.inl b : Bool ⊕ Option ℕ)
      | none => pure (Sum.inr (some (Nat.ofBits fun j : Fin i.1.1.labelBits =>
          state.2.1.getD j.val none == some true)))) =
    (do
      let state ← forIn
        (((List.range i.1.1.labelBits).reverse).filter (fun j => 2 ≤ j))
        (exists_differenceFinder_tagFix i.1.1.labelBits t, none, stage)
        (fun j state => if state.2.1 = none then do
          let answer ← differenceFinder_testProgramChoice T
            ((i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size, i.1.2.2.1,
              i.1.2.2.2, state.1.set j (some false)),
              (i.2.drop (state.2.2 * T.coins
                (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))).take
                (T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size)))
          match answer with
          | .inl b => pure (ForInStep.yield (state.1, some b, state.2.2))
          | .inr d => pure (ForInStep.yield
              (state.1.set j (some (!d)), state.2.1, state.2.2 + 1))
        else pure (ForInStep.yield state))
      match state.2.1 with
      | some b => pure (Sum.inl b : Bool ⊕ Option ℕ)
      | none => pure (Sum.inr (some (Nat.ofBits fun j : Fin i.1.1.labelBits =>
          state.1.getD j.val none == some true)))) := by
  classical
  let step₁ := fun (j : ℕ) (state : ℕ × List (Option Bool) × Option Bool) =>
    if state.2.2 = none then do
      let answer ← differenceFinder_testProgramChoice T
        ((i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size, i.1.2.2.1,
          i.1.2.2.2, state.2.1.set j (some false)),
          (i.2.drop (state.1 * T.coins
            (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))).take
            (T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size)))
      match answer with
      | .inl b => pure (ForInStep.yield (state.1, state.2.1, some b))
      | .inr d => pure (ForInStep.yield
          (state.1 + 1, state.2.1.set j (some (!d)), state.2.2))
    else pure (ForInStep.yield state)
  let step₂ := fun (j : ℕ) (state : List (Option Bool) × Option Bool × ℕ) =>
    if state.2.1 = none then do
      let answer ← differenceFinder_testProgramChoice T
        ((i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size, i.1.2.2.1,
          i.1.2.2.2, state.1.set j (some false)),
          (i.2.drop (state.2.2 * T.coins
            (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size))).take
            (T.coins (i.1.1, i.1.2.1 + (i.1.1.labelBits + 2).size)))
      match answer with
      | .inl b => pure (ForInStep.yield (state.1, some b, state.2.2))
      | .inr d => pure (ForInStep.yield
          (state.1.set j (some (!d)), state.2.1, state.2.2 + 1))
    else pure (ForInStep.yield state)
  let finish₁ : ℕ × List (Option Bool) × Option Bool →
      WordQueryComp Unit (Bool ⊕ Option ℕ) := fun state =>
    match state.2.2 with
    | some b => pure (Sum.inl b : Bool ⊕ Option ℕ)
    | none => pure (Sum.inr (some (Nat.ofBits fun j : Fin i.1.1.labelBits =>
        state.2.1.getD j.val none == some true)))
  let finish₂ : List (Option Bool) × Option Bool × ℕ →
      WordQueryComp Unit (Bool ⊕ Option ℕ) := fun state =>
    match state.2.1 with
    | some b => pure (Sum.inl b : Bool ⊕ Option ℕ)
    | none => pure (Sum.inr (some (Nat.ofBits fun j : Fin i.1.1.labelBits =>
        state.1.getD j.val none == some true)))
  let run₁ := fun (l : List ℕ) (stage : ℕ) (fix : List (Option Bool))
      (refusal : Option Bool) => do
    let state ← forIn l (stage, fix, refusal) step₁
    finish₁ state
  let run₂ := fun (l : List ℕ) (stage : ℕ) (fix : List (Option Bool))
      (refusal : Option Bool) => do
    let state ← forIn l (fix, refusal, stage) step₂
    finish₂ state
  have h : ∀ (l : List ℕ) (stage : ℕ) (fix : List (Option Bool))
      (refusal : Option Bool),
      run₁ l stage fix refusal = run₂ l stage fix refusal := by
    intro l
    induction l with
    | nil =>
      intro stage fix refusal
      simp [run₁, run₂, finish₁, finish₂]
    | cons j l ih =>
      intro stage fix refusal
      by_cases hr : refusal = none
      · subst refusal
        simp only [run₁, run₂, List.forIn_cons]
        simp only [step₁, step₂, ite_eq_left rfl, bind_assoc]
        congr 1
        funext answer
        cases answer with
        | inl b =>
          simpa [run₁, run₂, step₁, step₂] using (ih stage fix (some b))
        | inr d =>
          simpa [run₁, run₂, step₁, step₂] using
            (ih (stage + 1) (fix.set j (some (!d))) none)
      · cases refusal with
        | none => contradiction
        | some b =>
          simpa [run₁, run₂, step₁, step₂] using (ih stage fix (some b))
  simpa [run₁, run₂, step₁, step₂, finish₁, finish₂] using
    h (((List.range i.1.1.labelBits).reverse).filter (fun j => 2 ≤ j)) stage
      (exists_differenceFinder_tagFix i.1.1.labelBits t) none

/-- Lemma used in the proof of `isOraclePPTOn_compiledProgram`:
the two phase programs are the tag and coordinate blocks of the compiled program. -/
private theorem compiledPPT_phaseEquality
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (i : compiledPPT_Input) :
    differenceFinder_compiledProgram T i =
      compiledPPT_phasedProgram T i := by
  classical
  simp only [differenceFinder_compiledProgram, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Prod.mk.eta, List.filter_reverse, List.getD_eq_getElem?_getD, compiledPPT_phasedProgram,
    compiledPPT_tagPhase, bind_pure, compiledPPT_coordinatePhase]
  congr 1
  funext state
  rcases state with ⟨stage, refusal, chosenTag⟩
  cases refusal with
  | some b => simp
  | none =>
    cases chosenTag with
    | none => simp
    | some t =>
      simpa using
        phaseEquality_coordinateLoopStateReordering
          T i stage t

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: certify the
bounded program assembled from polynomial-time subcube-test calls as polynomial time. -/
private theorem isOraclePPTOn_compiledProgram
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encProd encBits (encList (encOption encBool)))))) encBits)
      (encSum encBool encBool)
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_testProgramChoice T i))) :
    IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits encBits))) encBits)
      (encSum encBool (encOption encNat))
      (fun i => OracleComp.interpret ProbOracleComp.query
        (differenceFinder_compiledProgram T i)) := by
  have h := compiledPPT_composePhases T
    (isOraclePPTOn_compiledPPT_tagPhase T htest)
    (isOraclePPTOn_compiledPPT_coordinatePhase T htest)
  apply h.congr
  intro i State oracle s
  rw [← compiledPPT_phaseEquality T i]

/-- The deterministic control flow of the compiled first-difference program after each test has
returned its answer. -/
private def compiledSemantics_pureSearch
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) : Bool ⊕ Option ℕ := Id.run do
  let mut stage := 0
  let mut refusal : Option Bool := none
  let mut chosenTag : Option ℕ := none
  for t in [1, 2, 3, 0].filter (fun t => t < 2 ^ L) do
    if refusal.isNone && chosenTag.isNone then
      let answer := test stage (exists_differenceFinder_tagFix L t)
      match answer with
      | .inl b => refusal := some b
      | .inr false => stage := stage + 1
      | .inr true => chosenTag := some t
  match refusal with
  | some b => return .inl b
  | none =>
    match chosenTag with
    | none => return .inr none
    | some t => do
      let mut fix := exists_differenceFinder_tagFix L t
      let mut coordRefusal : Option Bool := none
      for j in (List.range L).reverse.filter (fun j => 2 ≤ j) do
        if coordRefusal.isNone then
          let answer := test stage (fix.set j (some false))
          match answer with
          | .inl b => coordRefusal := some b
          | .inr d =>
            fix := fix.set j (some (!d))
            stage := stage + 1
      match coordRefusal with
      | some b => return .inl b
      | none => return .inr (some (Nat.ofBits fun j : Fin L =>
          fix.getD j.val none == some true))

/-- Lemma used in the proof of `compiledSemantics_interpretTests`:
interpret the four-tag scan, with each compiled test call replaced by its fixed coin-slice test. -/
private theorem interpretTests_tagLoop
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_testProgramChoice T i) =
          T.proc.run B i)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
    (c₀ c₁ : List Bool)
    (ρ : BitString (exists_differenceFinder_coins T (x, s))) :
    OracleComp.interpret (m := Id) (languageOracle B)
      (forIn ([1, 2, 3, 0].filter (fun t => t < 2 ^ x.labelBits))
        (0, none, none) fun t st =>
          if st.2.1.isNone && st.2.2.isNone then do
            let answer ← differenceFinder_testProgramChoice T
              ((x, s + (x.labelBits + 2).size, c₀, c₁,
                exists_differenceFinder_tagFix x.labelBits t),
                ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
                  (T.coins (x, s + (x.labelBits + 2).size)))
            match answer with
            | .inl b => pure (.yield (st.1, some b, st.2.2))
            | .inr false => pure (.yield (st.1 + 1, st.2))
            | .inr true => pure (.yield (st.1, st.2.1, some t))
          else pure (.yield st)) =
      forIn ([1, 2, 3, 0].filter (fun t => t < 2 ^ x.labelBits))
        (0, none, none) fun t st =>
          if st.2.1.isNone && st.2.2.isNone then
            match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
                (exists_differenceFinder_tagFix x.labelBits t) with
            | .inl b => pure (.yield (st.1, some b, st.2.2))
            | .inr false => pure (.yield (st.1 + 1, st.2))
            | .inr true => pure (.yield (st.1, st.2.1, some t))
          else pure (.yield st) := by
  classical
  let compiledStep (t : ℕ) (st : ℕ × Option Bool × Option ℕ) :
      WordQueryComp Unit (ForInStep (ℕ × Option Bool × Option ℕ)) :=
    if st.2.1.isNone && st.2.2.isNone then do
      let answer ← differenceFinder_testProgramChoice T
        ((x, s + (x.labelBits + 2).size, c₀, c₁,
          exists_differenceFinder_tagFix x.labelBits t),
          ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
            (T.coins (x, s + (x.labelBits + 2).size)))
      match answer with
      | .inl b => pure (.yield (st.1, some b, st.2.2))
      | .inr false => pure (.yield (st.1 + 1, st.2))
      | .inr true => pure (.yield (st.1, st.2.1, some t))
    else pure (.yield st)
  let pureStep (t : ℕ) (st : ℕ × Option Bool × Option ℕ) :
      Id (ForInStep (ℕ × Option Bool × Option ℕ)) :=
    if st.2.1.isNone && st.2.2.isNone then
      match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
          (exists_differenceFinder_tagFix x.labelBits t) with
      | .inl b => pure (.yield (st.1, some b, st.2.2))
      | .inr false => pure (.yield (st.1 + 1, st.2))
      | .inr true => pure (.yield (st.1, st.2.1, some t))
    else pure (.yield st)
  have hbody (t : ℕ) (st : ℕ × Option Bool × Option ℕ) :
      OracleComp.interpret (m := Id) (languageOracle B) (compiledStep t st) = pureStep t st := by
    dsimp only [compiledStep, pureStep]
    by_cases hst : st.2.1.isNone && st.2.2.isNone
    · simp only [hst, ite_eq_left, OracleComp.interpret_bind]
      rw [htest B ((x, s + (x.labelBits + 2).size, c₀, c₁,
        exists_differenceFinder_tagFix x.labelBits t),
        ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
          (T.coins (x, s + (x.labelBits + 2).size)))]
      dsimp only [exists_differenceFinder_test]
      change Id.run _ = Id.run _
      cases ha : T.proc.run B
          ((x, s + (x.labelBits + 2).size, c₀, c₁,
            exists_differenceFinder_tagFix x.labelBits t),
            ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
              (T.coins (x, s + (x.labelBits + 2).size))) with
      | inl b =>
        simp only [Id.run]
        rfl
      | inr b =>
        cases b <;>
          (simp only [Id.run]; rfl)
    · simp [hst, OracleComp.interpret_pure]
  have hloop : ∀ (l : List ℕ) (st : ℕ × Option Bool × Option ℕ),
      OracleComp.interpret (m := Id) (languageOracle B)
        (forIn l st (compiledStep)) = forIn l st (pureStep) := by
    intro l
    induction l with
    | nil =>
      intro st
      simp only [List.forIn_nil, OracleComp.interpret_pure]
    | cons t l ih =>
      intro st
      simp only [List.forIn_cons, OracleComp.interpret_bind]
      rw [hbody t st]
      apply congrArg (fun k : ForInStep (ℕ × Option Bool × Option ℕ) →
          Id (ℕ × Option Bool × Option ℕ) => pureStep t st >>= k)
      funext answer
      cases answer with
      | done st' => simp only [OracleComp.interpret_pure]
      | yield st' => exact ih st'
  simpa only [compiledStep, pureStep] using
    hloop ([1, 2, 3, 0].filter (fun t => t < 2 ^ x.labelBits)) (0, none, none)

/-- Lemma used in the proof of `interpretTests_coordinateLoop`:
interpret one coordinate-test call and update its state using the fixed coin-slice test. -/
private theorem interpretTests_coordinateLoop_interpretBody
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_testProgramChoice T i) =
          T.proc.run B i)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
    (c₀ c₁ : List Bool)
    (ρ : BitString (exists_differenceFinder_coins T (x, s)))
    (j : ℕ) (st : ℕ × List (Option Bool) × Option Bool) :
    OracleComp.interpret (m := Id) (languageOracle B)
      (if st.2.2.isNone then do
        let answer ← differenceFinder_testProgramChoice T
          ((x, s + (x.labelBits + 2).size, c₀, c₁, st.2.1.set j (some false)),
            ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
              (T.coins (x, s + (x.labelBits + 2).size)))
        match answer with
        | .inl b => pure (ForInStep.yield (st.1, st.2.1, some b))
        | .inr d => pure (ForInStep.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
      else pure (ForInStep.yield st)) =
      if st.2.2.isNone then
        match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
            (st.2.1.set j (some false)) with
        | .inl b => pure (ForInStep.yield (st.1, st.2.1, some b))
        | .inr d => pure (ForInStep.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
      else pure (ForInStep.yield st) := by
  classical
  by_cases hst : st.2.2.isNone
  · simp only [hst, ite_eq_left, OracleComp.interpret_bind]
    rw [htest B ((x, s + (x.labelBits + 2).size, c₀, c₁,
      st.2.1.set j (some false)),
      ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
        (T.coins (x, s + (x.labelBits + 2).size)))]
    dsimp only [exists_differenceFinder_test]
    change Id.run _ = Id.run _
    cases ha : T.proc.run B
        ((x, s + (x.labelBits + 2).size, c₀, c₁,
          st.2.1.set j (some false)),
          ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
            (T.coins (x, s + (x.labelBits + 2).size))) with
    | inl b =>
      simp only [Id.run]
      rfl
    | inr d =>
      simp only [Id.run]
      rfl
  · simp [hst, OracleComp.interpret_pure]

/-- Lemma used in the proof of `interpretTests_coordinateLoop`:
interpret a `forIn` by interpreting each step and preserving its `ForInStep` control flow. -/
private theorem interpretTests_coordinateLoop_forIn
    {ι α β : Type} {spec : ι → Type}
    (oracle : (q : ι) → Id (spec q)) (js : List α) (init : β)
    (f : α → β → OracleComp spec (ForInStep β))
    (g : α → β → Id (ForInStep β))
    (hbody : ∀ a b, OracleComp.interpret (m := Id) oracle (f a b) = g a b) :
    OracleComp.interpret (m := Id) oracle (forIn js init f) = forIn js init g := by
  induction js generalizing init with
  | nil =>
      simp only [List.forIn_nil, OracleComp.interpret_pure]
  | cons a js ih =>
      simp only [List.forIn_cons, OracleComp.interpret_bind]
      rw [hbody a init]
      apply congrArg (fun k : ForInStep β → Id β => g a init >>= k)
      funext step
      cases step with
      | done b => simp only [OracleComp.interpret_pure]
      | yield b => exact ih b

/-- Lemma used in the proof of `compiledSemantics_interpretTests`:
interpret the coordinate scan inside the chosen tag, with each compiled test call replaced by its
fixed coin-slice test. -/
private theorem interpretTests_coordinateLoop
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_testProgramChoice T i) =
          T.proc.run B i)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
    (c₀ c₁ : List Bool)
    (ρ : BitString (exists_differenceFinder_coins T (x, s)))
    (stage t : ℕ) :
    OracleComp.interpret (m := Id) (languageOracle B) (do
      let coordState ← forIn ((List.range x.labelBits).reverse.filter (fun j => 2 ≤ j))
        (stage, exists_differenceFinder_tagFix x.labelBits t, none) fun j st =>
          if st.2.2.isNone then do
            let answer ← differenceFinder_testProgramChoice T
              ((x, s + (x.labelBits + 2).size, c₀, c₁, st.2.1.set j (some false)),
                ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
                  (T.coins (x, s + (x.labelBits + 2).size)))
            match answer with
            | .inl b => pure (.yield (st.1, st.2.1, some b))
            | .inr d => pure (.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
          else pure (.yield st)
      match coordState.2.2 with
      | some b => pure (Sum.inl b)
      | none => pure (Sum.inr (some (Nat.ofBits fun j : Fin x.labelBits =>
          coordState.2.1.getD j.val none == some true)))) = (do
      let coordState ← forIn ((List.range x.labelBits).reverse.filter (fun j => 2 ≤ j))
        (stage, exists_differenceFinder_tagFix x.labelBits t, none) fun j st =>
          if st.2.2.isNone then
            match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
                (st.2.1.set j (some false)) with
            | .inl b => pure (.yield (st.1, st.2.1, some b))
            | .inr d => pure (.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
          else pure (.yield st)
      match coordState.2.2 with
      | some b => pure (Sum.inl b)
      | none => pure (Sum.inr (some (Nat.ofBits fun j : Fin x.labelBits =>
          coordState.2.1.getD j.val none == some true)))) := by
  classical
  have hbody (j : ℕ) (st : ℕ × List (Option Bool) × Option Bool) :
      OracleComp.interpret (m := Id) (languageOracle B)
        (if st.2.2.isNone then do
          let answer ← differenceFinder_testProgramChoice T
            ((x, s + (x.labelBits + 2).size, c₀, c₁, st.2.1.set j (some false)),
              ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
                (T.coins (x, s + (x.labelBits + 2).size)))
          match answer with
          | .inl b => pure (ForInStep.yield (st.1, st.2.1, some b))
          | .inr d => pure (ForInStep.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
        else pure (ForInStep.yield st)) =
      if st.2.2.isNone then
        match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
            (st.2.1.set j (some false)) with
        | .inl b => pure (ForInStep.yield (st.1, st.2.1, some b))
        | .inr d => pure (ForInStep.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
      else pure (ForInStep.yield st) := by
    exact interpretTests_coordinateLoop_interpretBody
      T htest B x s c₀ c₁ ρ j st
  have hloop := interpretTests_coordinateLoop_forIn
    (languageOracle B) ((List.range x.labelBits).reverse.filter (fun j => 2 ≤ j))
    (stage, exists_differenceFinder_tagFix x.labelBits t, none)
    (fun j st => if st.2.2.isNone then do
      let answer ← differenceFinder_testProgramChoice T
        ((x, s + (x.labelBits + 2).size, c₀, c₁, st.2.1.set j (some false)),
          ((List.ofFn ρ).drop (st.1 * T.coins (x, s + (x.labelBits + 2).size))).take
            (T.coins (x, s + (x.labelBits + 2).size)))
      match answer with
      | .inl b => pure (ForInStep.yield (st.1, st.2.1, some b))
      | .inr d => pure (ForInStep.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
      else pure (ForInStep.yield st))
    (fun j st => if st.2.2.isNone then
      match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
          (st.2.1.set j (some false)) with
      | .inl b => pure (ForInStep.yield (st.1, st.2.1, some b))
      | .inr d => pure (ForInStep.yield (st.1 + 1, st.2.1.set j (some (!d)), st.2.2))
      else pure (ForInStep.yield st)) hbody
  simp only [OracleComp.interpret_bind]
  rw [hloop]
  congr 1
  funext coordState
  cases h : coordState.2.2 <;> simp [OracleComp.interpret_pure]

/-- Lemma used in the proof of `compiledProgram_interpret_eq_search`:
interpret the compiled test calls into the fixed-in-advance pure test, retaining the program's
tag and coordinate control flow. -/
private theorem compiledSemantics_interpretTests
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_testProgramChoice T i) =
          T.proc.run B i)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
    (c₀ c₁ : List Bool)
    (ρ : BitString (exists_differenceFinder_coins T (x, s))) :
    OracleComp.interpret (m := Id) (languageOracle B)
      (differenceFinder_compiledProgram T
        ((x, s, c₀, c₁), List.ofFn ρ)) =
    compiledSemantics_pureSearch
      (L := x.labelBits)
      (exists_differenceFinder_test T B x s c₀ c₁ ρ) := by
  classical
  simp only [differenceFinder_compiledProgram,
    compiledSemantics_pureSearch,
    OracleComp.interpret_bind, Id.run]
  rw [interpretTests_tagLoop
    T htest B x s c₀ c₁ ρ]
  generalize hstate :
    (forIn ([1, 2, 3, 0].filter (fun t => t < 2 ^ x.labelBits))
      (0, none, none) (fun t st =>
        if st.2.1.isNone && st.2.2.isNone then
          match exists_differenceFinder_test T B x s c₀ c₁ ρ st.1
              (exists_differenceFinder_tagFix x.labelBits t) with
          | .inl b => pure (.yield (st.1, some b, st.2.2))
          | .inr false => pure (.yield (st.1 + 1, st.2))
          | .inr true => pure (.yield (st.1, st.2.1, some t))
        else pure (.yield st)) : Id (ℕ × Option Bool × Option ℕ)) = tagState
  rcases tagState with ⟨stage, refusal, chosenTag⟩
  cases refusal with
  | some b => rfl
  | none =>
    cases chosenTag with
    | none => rfl
    | some t =>
      exact interpretTests_coordinateLoop
        T htest B x s c₀ c₁ ρ stage t

private def pureLoops_coordPure
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (js : List ℕ)
    (s0 : ℕ × List (Option Bool) × Option Bool) : ℕ × List (Option Bool) × Option Bool :=
  Id.run (forIn js s0 fun j b =>
    if b.2.2.isNone = true then
      match test b.1 (b.2.1.set j (some false)) with
      | Sum.inl b_1 => pure (ForInStep.yield (b.1, b.2.1, some b_1))
      | Sum.inr d => pure (ForInStep.yield (b.1 + 1, b.2.1.set j (some !d), b.2.2))
    else pure (ForInStep.yield (b.1, b.2.1, b.2.2)))

private def pureLoops_coordTrace
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (js : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)) :
    Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool) :=
  Id.run (forIn js s0 fun j b =>
    match test b.2.1 (b.2.2.2.set j (some false)) with
    | Sum.inl b_1 =>
      pure (ForInStep.done (some (Sum.inl b_1,
        b.2.2.1 ++ [(b.2.2.2.set j (some false), test b.2.1 (b.2.2.2.set j (some false)))]),
        b.2.1, b.2.2.1 ++ [(b.2.2.2.set j (some false), test b.2.1 (b.2.2.2.set j (some false)))],
        b.2.2.2))
    | Sum.inr d =>
      pure (ForInStep.yield (none, b.2.1 + 1,
        b.2.2.1 ++ [(b.2.2.2.set j (some false), test b.2.1 (b.2.2.2.set j (some false)))],
        b.2.2.2.set j (some !d))))

private theorem pureLoops_coordPure_skip
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (js : List ℕ) (st : ℕ)
    (fix : List (Option Bool)) (b : Bool) :
    pureLoops_coordPure
      test js (st, fix, some b) = (st, fix, some b) := by
  induction js with
  | nil => simp [pureLoops_coordPure]
  | cons a js ih =>
    unfold pureLoops_coordPure at ih ⊢
    simpa [List.forIn_cons] using ih

private theorem pureLoops_coord
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (js : List ℕ) :
    ∀ (st : ℕ) (fix : List (Option Bool))
      (tr : List (List (Option Bool) × (Bool ⊕ Bool))),
    (match pureLoops_coordPure
        test js (st, fix, none) with
      | (_, _, some b) => (Sum.inl b : Bool ⊕ Option ℕ)
      | (_, f, none) =>
        Sum.inr (some (Nat.ofBits fun j : Fin L => f.getD j.val none == some true))) =
    (match pureLoops_coordTrace
        test js (none, st, tr, fix) with
      | (some r, _) => r.1
      | (none, _, _, f) =>
        Sum.inr (some (Nat.ofBits fun j : Fin L => f.getD j.val none == some true))) := by
  induction js with
  | nil =>
    intro st fix tr
    simp [pureLoops_coordPure,
      pureLoops_coordTrace]
  | cons a js ih =>
    intro st fix tr
    have h1 := ih
    unfold pureLoops_coordPure
      pureLoops_coordTrace at h1 ⊢
    simp only [List.forIn_cons, Id.run_bind]
    cases h : test st (fix.set a (some false)) with
    | inl b =>
      have := pureLoops_coordPure_skip test js st fix b
      unfold pureLoops_coordPure at this
      simp only [Option.isNone_none, ite_true, Id.run_pure]
      rw [this]
    | inr d =>
      simp only
      simpa using h1 (st + 1) (fix.set a (some !d)) (tr ++ [(fix.set a (some false), Sum.inr d)])

private def pureLoops_tagPure
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (L : ℕ) (l : List ℕ)
    (s0 : ℕ × Option Bool × Option ℕ) : ℕ × Option Bool × Option ℕ :=
  Id.run (forIn l s0 fun a b =>
    if (b.2.1.isNone && b.2.2.isNone) = true then
      match test b.1 (exists_differenceFinder_tagFix L a) with
      | Sum.inl b_1 => pure (ForInStep.yield (b.1, some b_1, b.2.2))
      | Sum.inr false => pure (ForInStep.yield (b.1 + 1, b.2.1, b.2.2))
      | Sum.inr true => pure (ForInStep.yield (b.1, b.2.1, some a))
    else pure (ForInStep.yield (b.1, b.2.1, b.2.2)))

private def pureLoops_tagTrace
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (L : ℕ) (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) :
    Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) :=
  Id.run (forIn l s0 fun a b =>
    match test b.2.1 (exists_differenceFinder_tagFix L a) with
    | Sum.inl b_1 =>
      pure (ForInStep.done (some (Sum.inl b_1,
        b.2.2 ++ [(exists_differenceFinder_tagFix L a,
          test b.2.1 (exists_differenceFinder_tagFix L a))]),
        b.2.1, b.2.2 ++ [(exists_differenceFinder_tagFix L a,
          test b.2.1 (exists_differenceFinder_tagFix L a))]))
    | Sum.inr false =>
      pure (ForInStep.yield (none, b.2.1 + 1,
        b.2.2 ++ [(exists_differenceFinder_tagFix L a,
          test b.2.1 (exists_differenceFinder_tagFix L a))]))
    | Sum.inr true => do
      let __s ← (pureLoops_coordTrace
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, b.2.1, b.2.2 ++ [(exists_differenceFinder_tagFix L a,
            test b.2.1 (exists_differenceFinder_tagFix L a))],
            exists_differenceFinder_tagFix L a) : Id _)
      match __s.1 with
      | some r => pure (ForInStep.done (some r, __s.2.1, __s.2.2.1))
      | none =>
        pure (ForInStep.done
          (some (Sum.inr (some
            (Nat.ofBits fun j : Fin L => __s.2.2.2.getD j.val none == some true)),
            __s.2.2.1), __s.2.1, __s.2.2.1)))

private theorem pureLoops_tagPure_skip
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (L : ℕ) (l : List ℕ)
    (s : ℕ × Option Bool × Option ℕ)
    (hs : (s.2.1.isNone && s.2.2.isNone) = false) :
    pureLoops_tagPure
      test L l s = s := by
  induction l with
  | nil => simp [pureLoops_tagPure]
  | cons a l ih =>
    unfold pureLoops_tagPure at ih ⊢
    simp only [List.forIn_cons, Id.run_bind, hs]
    simpa [hs] using ih

private theorem pureLoops_tags
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ) :
    ∀ (st : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))),
    (match pureLoops_tagPure
        test L l (st, none, none) with
      | (_, some b, _) => (Sum.inl b : Bool ⊕ Option ℕ)
      | (_, none, none) => Sum.inr none
      | (st', none, some t) =>
        match pureLoops_coordPure
            test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
            (st', exists_differenceFinder_tagFix L t, none) with
        | (_, _, some b) => (Sum.inl b : Bool ⊕ Option ℕ)
        | (_, f, none) =>
          Sum.inr (some (Nat.ofBits fun j : Fin L => f.getD j.val none == some true))) =
    (match pureLoops_tagTrace
        test L l (none, st, tr) with
      | (some r, _) => r.1
      | (none, _, _) => Sum.inr none) := by
  induction l with
  | nil =>
    intro st tr
    simp [pureLoops_tagPure,
      pureLoops_tagTrace]
  | cons a l ih =>
    intro st tr
    have h1 := ih
    have hskip1 := fun b c => pureLoops_tagPure_skip
      test L l (st, some b, c)
    have hskip2 := pureLoops_tagPure_skip
      test L l (st, none, some a)
    unfold pureLoops_tagPure at h1 hskip1 hskip2
    unfold pureLoops_tagPure
      pureLoops_tagTrace at ⊢
    unfold pureLoops_tagTrace at h1
    simp only [List.forIn_cons, Id.run_bind]
    cases h : test st (exists_differenceFinder_tagFix L a) with
    | inl b =>
      simp only [Option.isNone_none, Bool.and_true, ite_true, Id.run_pure]
      rw [hskip1 b none (by simp)]
    | inr d =>
      cases d with
      | false =>
        simp only [Option.isNone_none, Bool.and_self, ite_true, Id.run_pure]
        simpa using h1 (st + 1) (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)])
      | true =>
        simp only [Option.isNone_none, Bool.and_self, ite_true, Id.run_pure]
        rw [hskip2 (by simp)]
        refine (pureLoops_coord
          (L := L) test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse) st
          (exists_differenceFinder_tagFix L a)
          (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)])).trans ?_
        generalize pureLoops_coordTrace
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, st, tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) = S
        obtain ⟨o, n, tl, f⟩ := S
        cases o <;> rfl

/-- Lemma used in the proof of `compiledProgram_interpret_eq_search`:
the pure mutable tag and coordinate loops return the same answer as the trace-producing search. -/
private theorem pureSearch_eq_search
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    compiledSemantics_pureSearch (L := L) test =
      exists_differenceFinder_search (L := L) test := by
  unfold compiledSemantics_pureSearch exists_differenceFinder_search
    exists_differenceFinder_searchTrace
  refine Eq.trans ?_ ((pureLoops_tags
    (L := L) test ([1, 2, 3, 0].filter (fun t => t < 2 ^ L)) 0 []).trans ?_)
  · unfold pureLoops_tagPure
      pureLoops_coordPure
    dsimp only [Id.run]
    generalize forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
      (0, none, none) _ = S
    obtain ⟨st, o, c⟩ := S
    cases o with
    | some b => rfl
    | none =>
      cases c with
      | none => rfl
      | some t =>
        conv_lhs => whnf
        conv_rhs => whnf
        generalize forIn (m := Id) (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (st, exists_differenceFinder_tagFix L t, none) _ = S
        obtain ⟨st', f, o'⟩ := S
        cases o' <;> rfl
  · unfold pureLoops_tagTrace
      pureLoops_coordTrace
    dsimp only [Id.run]
    have key : ∀ S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)),
        (match S with
          | (some r, _) => r.1
          | (none, _, _) => Sum.inr none) =
        (match S.1 with
          | some r => r
          | none => ((Sum.inr none, S.2.2) : (Bool ⊕ Option ℕ) ×
              List (List (Option Bool) × (Bool ⊕ Bool)))).1 := by
      intro S
      obtain ⟨o, n, tl⟩ := S
      cases o <;> rfl
    generalize hS : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
      (none, 0, []) _ = S
    rw [key S, ← hS]
    symm
    generalize hT : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
      (none, 0, []) _ = T
    generalize hM : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
      (none, 0, []) _ = M
    have hMT : M = T := by
      rw [← hM, ← hT]
      congr 1
      funext a b
      cases h : test b.2.1 (exists_differenceFinder_tagFix L a) with
      | inl c => simp only
      | inr d =>
        cases d with
        | false => simp only
        | true =>
          simp only
          generalize forIn (m := Id) (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
            (none, b.2.1, b.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
              exists_differenceFinder_tagFix L a) _ = Z
          obtain ⟨o, n, tl, f⟩ := Z
          cases o <;> rfl
    subst hMT
    obtain ⟨o, n, tl⟩ := M
    cases o <;> rfl

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: the compiled
program interprets to the pure search, with each test using the coin block indexed by its stage. -/
private theorem compiledProgram_interpret_eq_search
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (htest : ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List Bool × List (Option Bool)) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_testProgramChoice T i) =
          T.proc.run B i) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
      (c₀ c₁ : List Bool)
      (ρ : BitString (exists_differenceFinder_coins T (x, s))),
      OracleComp.interpret (m := Id) (languageOracle B)
        (differenceFinder_compiledProgram T
          ((x, s, c₀, c₁), List.ofFn ρ)) =
      exists_differenceFinder_search (L := x.labelBits)
          (exists_differenceFinder_test T B x s c₀ c₁ ρ) := by
  intro B x s c₀ c₁ ρ
  exact (compiledSemantics_interpretTests
    T htest B x s c₀ c₁ ρ).trans
      (pureSearch_eq_search
        (L := x.labelBits) (exists_differenceFinder_test T B x s c₀ c₁ ρ))

/-- Lemma used in the proof of `exists_differenceFinder_oracleProgram`: compute the
reserved number of coins from the label width, the test's coin count, and unary arithmetic. -/
private theorem exists_differenceFinder_coins_polyTime
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P) :
    ComputableInPolyTime (exists_differenceFinder_coins T)
      (encProd encSuccinct3CNF encUnary) encUnary := by
  have hx : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.1.labelBits)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp
      (ComputableInPolyTime.fst encSuccinct3CNF encUnary)
  have hs : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.2)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hwidth : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.1.labelBits + 2)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hx (ComputableInPolyTime.const 2)
  have hwidthSize : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => (xs.1.labelBits + 2).size)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hwidth)
  have hexponent : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.2 + (xs.1.labelBits + 2).size)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hs hwidthSize
  have htestCoins : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => T.coins (xs.1, xs.2 + (xs.1.labelBits + 2).size))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    T.coins_polyTime.comp ((ComputableInPolyTime.fst encSuccinct3CNF encUnary).prod hexponent)
  have hwidthCoins : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ =>
        (xs.1.labelBits + 2) * T.coins (xs.1, xs.2 + (xs.1.labelBits + 2).size))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' hwidth htestCoins
  change ComputableInPolyTime
    (fun xs : Succinct3CNFInstance × ℕ =>
      (xs.1.labelBits + 2) * T.coins (xs.1, xs.2 + (xs.1.labelBits + 2).size))
    (encProd encSuccinct3CNF encUnary) encUnary
  exact hwidthCoins

/-- Lemma used in the proof of `exists_differenceFinder`: compile the bounded tag and
coordinate search into one polynomial-time oracle program. Its semantics is the pure search
`exists_differenceFinder_search`, with each stage calling `T.proc` on the corresponding fixed-
in-advance block of `T`'s coins. Correctness of the search and its probability bound are separate
steps. -/
private theorem exists_differenceFinder_oracleProgram {q : Polynomial ℕ} {P : Packing q}
    (T : SubcubeTester P) :
    ∃ program : (Succinct3CNFInstance × ℕ × List Bool × List Bool) × List Bool →
        WordQueryComp Unit (Bool ⊕ Option ℕ),
      ComputableInPolyTime (exists_differenceFinder_coins T)
        (encProd encSuccinct3CNF encUnary) encUnary ∧
      IsOraclePPTOn
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits)
        (encSum encBool (encOption encNat))
        (fun i => OracleComp.interpret ProbOracleComp.query (program i)) ∧
      ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
        (ρ : BitString (exists_differenceFinder_coins T (x, s))),
        OracleComp.interpret (m := Id) (languageOracle B)
          (program ((x, s, c₀, c₁), List.ofFn ρ)) =
          exists_differenceFinder_search (L := x.labelBits)
            (exists_differenceFinder_test T B x s c₀ c₁ ρ) := by
  obtain ⟨htest, htestRun⟩ := differenceFinder_testProgram T
  refine ⟨differenceFinder_compiledProgram T,
    exists_differenceFinder_coins_polyTime T, ?_, ?_⟩
  · exact isOraclePPTOn_compiledProgram T htest
  · exact compiledProgram_interpret_eq_search T htestRun

private def refusalTrace_Inv
    (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) : Prop :=
  ∀ r tr, S.1 = some (r, tr) → ∀ c, r = Sum.inl c → ∃ e ∈ tr, e.2 = Sum.inl c

private def refusalTrace_Inv2
    (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)) : Prop :=
  ∀ r tr, S.1 = some (r, tr) → ∀ c, r = Sum.inl c → ∃ e ∈ tr, e.2 = Sum.inl c

private theorem refusalTrace_forInInv
    {α β : Type} (xs : List α) (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (hstep : ∀ a s, P s → match (f a s).run with | .done s' => P s' | .yield s' => P s')
    {s : β} (hs : P s) : P (forIn (m := Id) xs s f) := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil]; exact hs
  | cons a xs ih =>
    rw [List.forIn_cons]
    change P (match (f a s).run with
      | .done s' => s'
      | .yield s' => (forIn (m := Id) xs s' f))
    have h := hstep a s hs
    cases h' : (f a s).run with
    | done s' => simpa [h'] using h
    | yield s' => exact ih (by simpa [h'] using h)

/-- Lemma used in the proof of `exists_differenceFinder_idealPath`: if the search
returns a refusal, that refusal occurs among its recorded tests. -/
private theorem idealPath_refusalTrace {L : ℕ}
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) {b : Bool}
    (hresult : exists_differenceFinder_search (L := L) test = .inl b) :
    ∃ e ∈ (exists_differenceFinder_searchTrace (L := L) test).2, e.2 = .inl b := by
  classical
  unfold exists_differenceFinder_search at hresult
  unfold exists_differenceFinder_searchTrace at hresult ⊢
  dsimp only [Id.run] at hresult ⊢
  generalize hS : forIn (m := Id)
    (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0]) _ _ = S at hresult ⊢
  have hinv : refusalTrace_Inv S := by
    rw [← hS]
    refine refusalTrace_forInInv _ _
      refusalTrace_Inv ?_ ?_
    · intro t s hs
      rcases hans : test s.2.1 (exists_differenceFinder_tagFix L t) with c | d
      · simp only [Id.run_pure]
        intro r tr h c' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Sum.inl.injEq] at hr
        subst hr
        exact ⟨(exists_differenceFinder_tagFix L t, Sum.inl c), by simp, rfl⟩
      · cases d with
        | false =>
          simp only [Id.run_pure]
          intro r tr h
          simp at h
        | true =>
          simp only [Id.run_bind]
          generalize hT : forIn (m := Id)
            (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse) _ _ = T
          have hTinv : refusalTrace_Inv2 T := by
            rw [← hT]
            refine refusalTrace_forInInv _ _
              refusalTrace_Inv2 ?_ ?_
            · intro j s' hs'
              rcases hans' : test s'.2.1 (s'.2.2.2.set j (some false)) with c | d
              · simp only [Id.run_pure]
                intro r tr h c' hr
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp only [Sum.inl.injEq] at hr
                subst hr
                exact ⟨(s'.2.2.2.set j (some false), Sum.inl c), by simp, rfl⟩
              · simp only [Id.run_pure]
                intro r tr h
                simp at h
            · intro r tr h
              simp at h
          obtain ⟨o, n, l, f⟩ := T
          cases o with
          | none =>
            unfold refusalTrace_Inv
            intro r' tr' h c' hr
            dsimp only [Id.run] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp at hr
          | some p =>
            obtain ⟨r, tr⟩ := p
            unfold refusalTrace_Inv
            intro r' tr' h c' hr
            dsimp only [Id.run] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact hTinv _ _ rfl c' hr
    · intro r tr h
      simp at h
  obtain ⟨o, n, l⟩ := S
  cases o with
  | none =>
    change (Sum.inr none, l).1 = Sum.inl b at hresult
    simp at hresult
  | some p =>
    obtain ⟨r, tr⟩ := p
    change r = Sum.inl b at hresult
    change ∃ e ∈ tr, e.2 = Sum.inl b
    exact hinv r tr rfl b hresult

private def allTagsTrace_innerLoop
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)) :
    Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool) :=
  Id.run (forIn l s0 fun j __s =>
    match test __s.2.1 (__s.2.2.2.set j (some false)) with
    | Sum.inl b =>
      pure
        (ForInStep.done
          (some
              (Sum.inl b,
                __s.2.2.1 ++
                  [(__s.2.2.2.set j (some false), test __s.2.1 (__s.2.2.2.set j (some false)))]),
            __s.2.1,
            __s.2.2.1 ++
              [(__s.2.2.2.set j (some false), test __s.2.1 (__s.2.2.2.set j (some false)))],
            __s.2.2.2))
    | Sum.inr d =>
      pure
        (ForInStep.yield
          (none, __s.2.1 + 1,
            __s.2.2.1 ++
              [(__s.2.2.2.set j (some false), test __s.2.1 (__s.2.2.2.set j (some false)))],
            __s.2.2.2.set j (some !d))))

private theorem allTagsTrace_innerLoop_inv
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (h0 : s0.1 = none ∨ ∃ b tr, s0.1 = some (Sum.inl b, tr)) :
    (allTagsTrace_innerLoop test l s0).1 = none ∨
      ∃ b tr, (allTagsTrace_innerLoop test l s0).1 =
        some (Sum.inl b, tr) := by
  induction l generalizing s0 with
  | nil =>
    simpa [allTagsTrace_innerLoop] using h0
  | cons a l ih =>
    unfold allTagsTrace_innerLoop at ih ⊢
    simp only [List.forIn_cons, Id.run_bind]
    cases h : test s0.2.1 (s0.2.2.2.set a (some false)) with
    | inl b => simp
    | inr d =>
      simp only
      exact ih _ (Or.inl rfl)

private theorem allTagsTrace_allAnswers {L : ℕ}
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (hL : 2 ≤ L)
    (hresult : exists_differenceFinder_search (L := L) test = .inr none) :
    test 0 (exists_differenceFinder_tagFix L 1) = .inr false ∧
      test 1 (exists_differenceFinder_tagFix L 2) = .inr false ∧
      test 2 (exists_differenceFinder_tagFix L 3) = .inr false ∧
      test 3 (exists_differenceFinder_tagFix L 0) = .inr false := by
  have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1,2,3,0] := by
    have : 4 ≤ 2 ^ L := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^L := Nat.pow_le_pow_right (by omega) hL
    simp only [List.filter_cons, List.filter_nil]
    have h1 : 1 < 2^L := by omega
    have h2 : 2 < 2^L := by omega
    have h3 : 3 < 2^L := by omega
    have h0 : 0 < 2^L := by omega
    simp [h1,h2,h3,h0]
  unfold exists_differenceFinder_search exists_differenceFinder_searchTrace at hresult
  simp only [hf] at hresult
  simp only [List.forIn_cons, List.forIn_nil, Id.run_bind] at hresult
  have h1 : test 0 (exists_differenceFinder_tagFix L 1) = .inr false := by
    rcases h1 : test 0 (exists_differenceFinder_tagFix L 1) with b | b
    · simp [h1] at hresult
    cases b
    swap
    · simp only [h1] at hresult
      simp only [List.filter_reverse, List.nil_append, List.getD_eq_getElem?_getD,
          Id.run_bind] at hresult
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp [hn] at hresult
      · simp [hb] at hresult
    rfl
  simp only [h1] at hresult
  simp only [zero_add, List.nil_append, Id.run_pure, List.cons_append,
      Nat.reduceAdd, List.filter_reverse, List.getD_eq_getElem?_getD,
      Id.run_bind] at hresult
  have h2 : test 1 (exists_differenceFinder_tagFix L 2) = .inr false := by
    rcases h2 : test 1 (exists_differenceFinder_tagFix L 2) with b | b
    · simp [h2] at hresult
    cases b
    swap
    · simp only [h2] at hresult
      simp only [Id.run_bind] at hresult
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp [hn] at hresult
      · simp [hb] at hresult
    rfl
  simp only [h2] at hresult
  simp only [Id.run_pure, List.cons_append, List.nil_append, Nat.reduceAdd,
      Id.run_bind] at hresult
  have h3 : test 2 (exists_differenceFinder_tagFix L 3) = .inr false := by
    rcases h3 : test 2 (exists_differenceFinder_tagFix L 3) with b | b
    · simp [h3] at hresult
    cases b
    swap
    · simp only [h3] at hresult
      simp only [Id.run_bind] at hresult
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp [hn] at hresult
      · simp [hb] at hresult
    rfl
  simp only [h3] at hresult
  simp only [Id.run_pure, List.cons_append, List.nil_append, Nat.reduceAdd,
      Id.run_bind] at hresult
  have h0 : test 3 (exists_differenceFinder_tagFix L 0) = .inr false := by
    rcases h0 : test 3 (exists_differenceFinder_tagFix L 0) with b | b
    · simp [h0] at hresult
    cases b
    swap
    · simp only [h0] at hresult
      simp only [Id.run_bind] at hresult
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp [hn] at hresult
      · simp [hb] at hresult
    rfl
  exact ⟨h1, h2, h3, h0⟩

/-- Lemma used in the proof of `exists_differenceFinder_idealPath`: if the outer
tag loop finishes without finding a difference, every in-range tag was tested and answered
`false`. -/
private theorem idealPath_allTagsTrace {L : ℕ}
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hresult : exists_differenceFinder_search (L := L) test = .inr none) :
    ∀ t, t ∈ [1, 2, 3, 0] → t < 2 ^ L →
      (exists_differenceFinder_tagFix L t, .inr false) ∈
        (exists_differenceFinder_searchTrace (L := L) test).2 := by
  classical
  intro t htTags htRange
  have htCases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 0 := by
    simpa using htTags
  by_cases hL0 : L = 0
  · subst L
    have ht0 : t = 0 := by
      rcases htCases with h | h | h | h
      · subst t
        norm_num at htRange
      · subst t
        norm_num at htRange
      · subst t
        norm_num at htRange
      · exact h
    subst t
    have hanswer : test 0 (exists_differenceFinder_tagFix 0 0) = .inr false := by
      cases h : test 0 (exists_differenceFinder_tagFix 0 0) with
      | inl b =>
        simp [exists_differenceFinder_search, exists_differenceFinder_searchTrace, h] at hresult
      | inr b =>
        cases b with
        | false => rfl
        | true =>
          simp [exists_differenceFinder_search, exists_differenceFinder_searchTrace, h] at hresult
    simp [exists_differenceFinder_searchTrace, hanswer]
  · by_cases hL1 : L = 1
    · subst L
      have h1 : test 0 (exists_differenceFinder_tagFix 1 1) = .inr false := by
        cases h : test 0 (exists_differenceFinder_tagFix 1 1) with
        | inl b =>
          simp [exists_differenceFinder_search, exists_differenceFinder_searchTrace, h] at hresult
        | inr b =>
          cases b with
          | false => rfl
          | true =>
            simp [exists_differenceFinder_search, exists_differenceFinder_searchTrace, h]
              at hresult
      have h0 : test 1 (exists_differenceFinder_tagFix 1 0) = .inr false := by
        cases h : test 1 (exists_differenceFinder_tagFix 1 0) with
        | inl b =>
          simp [exists_differenceFinder_search, exists_differenceFinder_searchTrace, h1, h]
            at hresult
        | inr b =>
          cases b with
          | false => rfl
          | true =>
            simp [exists_differenceFinder_search, exists_differenceFinder_searchTrace, h1, h]
              at hresult
      rcases htCases with h | h | h | h
      · subst t
        simp [exists_differenceFinder_searchTrace, h1, h0]
      · subst t
        norm_num at htRange
      · subst t
        norm_num at htRange
      · subst t
        simp [exists_differenceFinder_searchTrace, h1, h0]
    · have hL2 : 2 ≤ L := by omega
      have hpow : 4 ≤ 2 ^ L := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL2
      have h1pow : 1 < 2 ^ L := by omega
      have h2pow : 2 < 2 ^ L := by omega
      have h3pow : 3 < 2 ^ L := by omega
      obtain ⟨h1, h2, h3, h0⟩ :=
        allTagsTrace_allAnswers test hL2 hresult
      rcases htCases with h | h | h | h
      · subst t
        simp [exists_differenceFinder_searchTrace, h1, h2, h3, h0, h1pow, h2pow, h3pow]
      · subst t
        simp [exists_differenceFinder_searchTrace, h1, h2, h3, h0, h1pow, h2pow, h3pow]
      · subst t
        simp [exists_differenceFinder_searchTrace, h1, h2, h3, h0, h1pow, h2pow, h3pow]
      · subst t
        simp [exists_differenceFinder_searchTrace, h1, h2, h3, h0, h1pow, h2pow, h3pow]

/-- The coordinate loop only appends trace entries, so its final trace extends the incoming one. -/
private theorem foundDifference_outerSuccess_innerTracePrefix
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    ∀ (l : List ℕ)
      (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
      ∃ extra,
        (allTagsTrace_innerLoop test l s0).2.2.1 =
          s0.2.2.1 ++ extra := by
  intro l
  induction l with
  | nil =>
      intro s0
      refine ⟨[], ?_⟩
      simp [allTagsTrace_innerLoop]
  | cons a l ih =>
      intro s0
      unfold allTagsTrace_innerLoop
      simp only [List.forIn_cons, Id.run_bind]
      cases h : test s0.2.1 (s0.2.2.2.set a (some false)) with
      | inl b =>
          simp only [Id.run_pure]
          refine ⟨[(s0.2.2.2.set a (some false), .inl b)], ?_⟩
          simp
      | inr d =>
          simp only [Id.run_pure]
          obtain ⟨extra, hextra⟩ := ih
            (none, s0.2.1 + 1,
              s0.2.2.1 ++ [(s0.2.2.2.set a (some false), .inr d)],
              s0.2.2.2.set a (some !d))
          refine ⟨(s0.2.2.2.set a (some false), .inr d) :: extra, ?_⟩
          simpa [allTagsTrace_innerLoop,
            List.append_assoc] using hextra

/-- Lemma used in the proof of
`foundDifference_successTraceShape`: the
outer tag loop that returns a label selects a successful tag and identifies the completed
coordinate-loop state that determines that label. -/
private theorem foundDifference_outerSuccess
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) {lab : ℕ}
    (hresult : exists_differenceFinder_search (L := L) test = .inr (some lab)) :
    ∃ (t n : ℕ) (tr0 : List (List (Option Bool) × (Bool ⊕ Bool)))
      (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
      (exists_differenceFinder_tagFix L t, .inr true) ∈
          (exists_differenceFinder_searchTrace (L := L) test).2 ∧
        allTagsTrace_innerLoop test
          ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
          (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
            exists_differenceFinder_tagFix L t) = S ∧
        S.1 = none ∧
        S.2.2.1 = (exists_differenceFinder_searchTrace (L := L) test).2 ∧
        lab = Nat.ofBits (fun j : Fin L => S.2.2.2.getD j.val none == some true) := by
  classical
  unfold exists_differenceFinder_search at hresult
  unfold exists_differenceFinder_searchTrace at hresult ⊢
  dsimp only [Id.run] at hresult ⊢
  let Inv := fun
      (st : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))) =>
    ∀ lab tr, st.1 = some (.inr (some lab), tr) →
      ∃ (t n : ℕ) (tr0 : List (List (Option Bool) × (Bool ⊕ Bool)))
        (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
          List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
        (exists_differenceFinder_tagFix L t, .inr true) ∈ tr ∧
        allTagsTrace_innerLoop test
          ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
          (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
            exists_differenceFinder_tagFix L t) = S ∧
        S.1 = none ∧ S.2.2.1 = tr ∧
        lab = Nat.ofBits (fun j : Fin L => S.2.2.2.getD j.val none == some true)
  generalize houter : forIn (m := Id)
    (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0]) _ _ = O at hresult ⊢
  have hInv : Inv O := by
    rw [← houter]
    refine refusalTrace_forInInv _ _ Inv ?_ ?_
    · intro t st hst
      rcases hans : test st.2.1 (exists_differenceFinder_tagFix L t) with c | d
      · simp only [Id.run_pure]
        simp [Inv]
      · cases d with
        | false =>
            simp only [Id.run_pure]
            simp [Inv]
        | true =>
            simp only [Id.run_bind]
            generalize hT : forIn (m := Id)
              ((List.range L).reverse.filter (fun j => decide (2 ≤ j))) _ _ = T
            have hTinv :
                (allTagsTrace_innerLoop test
                  ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
                  (none, st.2.1,
                    st.2.2 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
                    exists_differenceFinder_tagFix L t)).1 = none ∨
                ∃ b tr,
                  (allTagsTrace_innerLoop test
                    ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
                    (none, st.2.1,
                      st.2.2 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
                      exists_differenceFinder_tagFix L t)).1 = some (Sum.inl b, tr) := by
              exact allTagsTrace_innerLoop_inv
                test _ _ (Or.inl rfl)
            have hloopEq :
                allTagsTrace_innerLoop test
                  ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
                  (none, st.2.1,
                    st.2.2 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
                    exists_differenceFinder_tagFix L t) = T.run := by
              simpa [allTagsTrace_innerLoop] using
                (congrArg Id.run hT)
            rcases hTinv with hn | ⟨b, tr, hb⟩
            · have hn' : T.run.1 = none := by rw [← hloopEq]; exact hn
              obtain ⟨extra, hprefix⟩ :=
                foundDifference_outerSuccess_innerTracePrefix
                  test _ (none, st.2.1,
                    st.2.2 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
                    exists_differenceFinder_tagFix L t)
              have hprefixT : T.run.2.2.1 =
                  (st.2.2 ++ [(exists_differenceFinder_tagFix L t, .inr true)]) ++ extra := by
                rw [← hloopEq]
                exact hprefix
              have htagmem :
                  (exists_differenceFinder_tagFix L t, .inr true) ∈ T.run.2.2.1 := by
                rw [hprefixT]
                simp
              simp only [hn', Id.run_pure]
              simp only [Inv]
              intro lab' outTrace hout
              simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq,
                Option.some.injEq] at hout
              rcases hout with ⟨hlab', htr⟩
              refine ⟨t, st.2.1, st.2.2, T.run, ?_, hloopEq, hn', htr, ?_⟩
              · simpa [htr] using htagmem
              · exact hlab'.symm
            · have hb' : T.run.1 = some (Sum.inl b, tr) := by rw [← hloopEq]; exact hb
              simp [Inv, hb']
    · intro lab tr h
      cases h
  rcases O with ⟨o, stage, trace⟩
  cases o with
  | none =>
      change Sum.inr none = Sum.inr (some lab) at hresult
      cases hresult
  | some p =>
      rcases p with ⟨answer, outTrace⟩
      have hanswer : answer = .inr (some lab) := by
        change answer = .inr (some lab) at hresult
        exact hresult
      obtain ⟨t, n, tr0, S, htag, hS, hSnone, htrace, hlab⟩ :=
        hInv lab outTrace (by simp [hanswer])
      refine ⟨t, n, tr0, S, ?_, hS, hSnone, htrace, hlab⟩
      change (exists_differenceFinder_tagFix L t, .inr true) ∈ outTrace
      exact htag

/-- Lemma used in the proof of
`foundDifference_successTraceShape`: during
the coordinate loop, each visited coordinate is fixed to a Boolean value, and coordinates outside
the loop retain their initial value. -/
private theorem foundDifference_coordinateLoop_fixStatus
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    ∀ (l : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
      (fix : List (Option Bool)),
      (∀ j ∈ l, j < fix.length) →
      (allTagsTrace_innerLoop test l
        (none, n, tr, fix)).1 = none →
      (∀ k, k ∉ l →
        (allTagsTrace_innerLoop test l
          (none, n, tr, fix)).2.2.2.getD k none = fix.getD k none) ∧
      (∀ k, k ∈ l → ∃ b,
        (allTagsTrace_innerLoop test l
          (none, n, tr, fix)).2.2.2.getD k none = some b) := by
  intro l
  induction l with
  | nil =>
      intro n tr fix hcoords hres
      constructor
      · intro k hk
        simp [allTagsTrace_innerLoop]
      · intro k hk
        simp at hk
  | cons a l ih =>
      intro n tr fix hcoords hres
      have ha : a < fix.length := hcoords a (by simp)
      have hcoordsTail : ∀ j ∈ l, j < fix.length := by
        intro j hj
        exact hcoords j (List.mem_cons_of_mem _ hj)
      cases htest : test n (fix.set a (some false)) with
      | inl b =>
          unfold allTagsTrace_innerLoop at hres
          simp only [List.forIn_cons, Id.run_bind, htest] at hres
          simp at hres
      | inr d =>
          have hloop :
              allTagsTrace_innerLoop test (a :: l)
                (none, n, tr, fix) =
              allTagsTrace_innerLoop test l
                (none, n + 1, tr ++ [(fix.set a (some false), .inr d)],
                  fix.set a (some !d)) := by
            unfold allTagsTrace_innerLoop
            simp only [List.forIn_cons, Id.run_bind, htest]
            rfl
          have hresTail :
              (allTagsTrace_innerLoop test l
                (none, n + 1, tr ++ [(fix.set a (some false), .inr d)],
                  fix.set a (some !d))).1 = none := by
            simpa only [hloop] using hres
          obtain ⟨hpres, hvisited⟩ := ih (n + 1)
            (tr ++ [(fix.set a (some false), .inr d)]) (fix.set a (some !d))
            (by simpa using hcoordsTail) hresTail
          constructor
          · intro k hk
            have hka : k ≠ a := by
              intro hEq
              subst k
              exact hk (by simp)
            have hkl : k ∉ l := by
              intro hMem
              exact hk (List.mem_cons_of_mem _ hMem)
            rw [hloop, hpres k hkl, List.getD_set_ne (Ne.symm hka)]
          · intro k hk
            rcases List.mem_cons.mp hk with hEq | hMem
            · subst k
              by_cases hal : a ∈ l
              · simpa only [hloop] using hvisited a hal
              · have hval :
                    (allTagsTrace_innerLoop test l
                      (none, n + 1, tr ++ [(fix.set a (some false), .inr d)],
                        fix.set a (some !d))).2.2.2.getD a none = some (!d) := by
                  rw [hpres a hal, List.getD_set_self ha]
                exact ⟨!d, by simpa only [hloop] using hval⟩
            · simpa only [hloop] using hvisited k hMem

/-- Lemma used in the proof of
`foundDifference_successTraceShape`: a
coordinate loop that finishes without refusal has a list of successful tests matching its input
coordinates, its trace extends the incoming trace, and its final fixing is the fold of its updates.
-/
private theorem foundDifference_loopTraceShape
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    ∀ (l : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
      (fix : List (Option Bool)),
      (∀ j ∈ l, j < L) →
      (allTagsTrace_innerLoop test l
        (none, n, tr, fix)).1 = none →
      ∃ steps : List (Fin L × Bool),
        steps.map (fun step => step.1.val) = l ∧
        (∃ extra, (allTagsTrace_innerLoop test l
          (none, n, tr, fix)).2.2.1 = tr ++ extra) ∧
        (let update := fun (state : List (Option Bool)) (step : Fin L × Bool) =>
          state.set step.1.val (some (!step.2))
         ∀ i (hi : i < steps.length),
          (((steps.take i).foldl update fix).set (steps.get ⟨i, hi⟩).1.val (some false),
            .inr (steps.get ⟨i, hi⟩).2) ∈
            (allTagsTrace_innerLoop test l
              (none, n, tr, fix)).2.2.1) ∧
        (allTagsTrace_innerLoop test l
          (none, n, tr, fix)).2.2.2 =
          steps.foldl (fun (state : List (Option Bool)) (step : Fin L × Bool) =>
            state.set step.1.val (some (!step.2))) fix := by
  intro l
  induction l with
  | nil =>
      intro n tr fix hcoords hres
      refine ⟨[], by simp, ?_, ?_, by simp [allTagsTrace_innerLoop]⟩
      · refine ⟨[], ?_⟩
        simp [allTagsTrace_innerLoop]
      · intro update i hi
        simp at hi
  | cons a l ih =>
      intro n tr fix hcoords hres
      have ha : a < L := hcoords a (by simp)
      have hcoordsTail : ∀ j ∈ l, j < L := by
        intro j hj
        exact hcoords j (List.mem_cons_of_mem _ hj)
      cases htest : test n (fix.set a (some false)) with
      | inl b =>
          unfold allTagsTrace_innerLoop at hres
          simp only [List.forIn_cons, Id.run_bind, htest] at hres
          simp at hres
      | inr d =>
          have hloop :
              allTagsTrace_innerLoop test (a :: l)
                (none, n, tr, fix) =
              allTagsTrace_innerLoop test l
                (none, n + 1, tr ++ [(fix.set a (some false), .inr d)],
                  fix.set a (some !d)) := by
            unfold allTagsTrace_innerLoop
            simp only [List.forIn_cons, Id.run_bind, htest]
            rfl
          have hresTail :
              (allTagsTrace_innerLoop test l
                (none, n + 1, tr ++ [(fix.set a (some false), .inr d)],
                  fix.set a (some !d))).1 = none := by
            simpa only [hloop] using hres
          obtain ⟨steps, hmap, htrace, hqueries, hfix⟩ :=
            ih (n + 1) (tr ++ [(fix.set a (some false), .inr d)])
              (fix.set a (some !d)) hcoordsTail hresTail
          refine ⟨(⟨a, ha⟩, d) :: steps, ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons]
            simp only [hmap]
          · obtain ⟨extra, hextra⟩ := htrace
            refine ⟨(fix.set a (some false), .inr d) :: extra, ?_⟩
            rw [hloop, hextra]
            simp [List.append_assoc]
          · intro update i hi
            cases i with
            | zero =>
                simp only [List.take_zero, List.foldl]
                obtain ⟨extra, hextra⟩ := htrace
                rw [hloop, hextra]
                simp [List.append_assoc]
            | succ i =>
                have hi' : i < steps.length := by simpa using hi
                have hq := hqueries i hi'
                rw [hloop]
                simpa [List.take_succ_cons, List.get_cons_succ, List.foldl_cons] using hq
          · rw [hloop, hfix]
            simp only [List.foldl_cons]

/-- Lemma used in the proof of
`foundDifference_successTraceShape`: for a
selected successful tag, the coordinate loop's queries are exactly the successful coordinate
tests along the descent, and its final fixing is the fold of those updates. -/
private theorem foundDifference_coordinateTests
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (t n : ℕ)
    (tr0 : List (List (Option Bool) × (Bool ⊕ Bool)))
    (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (hS : allTagsTrace_innerLoop test
      ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
      (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
        exists_differenceFinder_tagFix L t) = S)
    (hSnone : S.1 = none) :
    ∃ steps : List (Fin L × Bool),
      (let update := fun (fix : List (Option Bool)) (step : Fin L × Bool) =>
        fix.set step.1.val (some (!step.2))
       ∀ i (hi : i < steps.length),
        (((steps.take i).foldl update (exists_differenceFinder_tagFix L t)).set
            (steps.get ⟨i, hi⟩).1.val (some false),
          .inr (steps.get ⟨i, hi⟩).2) ∈ S.2.2.1) ∧
      S.2.2.2 = steps.foldl
          (fun (fix : List (Option Bool)) (step : Fin L × Bool) =>
            fix.set step.1.val (some (!step.2))) (exists_differenceFinder_tagFix L t) := by
  have hloopResult :
      (allTagsTrace_innerLoop test
        ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
        (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
          exists_differenceFinder_tagFix L t)).1 = none := by
    rw [hS]
    exact hSnone
  obtain ⟨steps, -, -, hqueries, hfix⟩ :=
    foundDifference_loopTraceShape test
      _ n _ (exists_differenceFinder_tagFix L t)
      (by
        intro j hj
        have hj' : 2 ≤ j ∧ j < L := by
          simpa [List.mem_filter, List.mem_reverse, List.mem_range, and_comm] using hj
        exact hj'.2)
      hloopResult
  refine ⟨steps, ?_, ?_⟩
  · intro update i hi
    simpa only [hS] using hqueries i hi
  · simpa only [hS] using hfix

/-- Lemma used in the proof of
`idealPath_foundDifference`: a successful search records a
successful tag test, the successful coordinate tests along its descent, and the final label. This
is only the control-flow shape of the trace; it makes no claim about the polynomial values. -/
private theorem foundDifference_successTraceShape
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) {lab : ℕ}
    (hresult : exists_differenceFinder_search (L := L) test = .inr (some lab)) :
    ∃ t : ℕ, ∃ steps : List (Fin L × Bool),
        (exists_differenceFinder_tagFix L t, .inr true) ∈
          (exists_differenceFinder_searchTrace (L := L) test).2 ∧
        (let update := fun (fix : List (Option Bool)) (step : Fin L × Bool) =>
          fix.set step.1.val (some (!step.2))
         ∀ i (hi : i < steps.length),
          (((steps.take i).foldl update (exists_differenceFinder_tagFix L t)).set
              (steps.get ⟨i, hi⟩).1.val (some false),
            .inr (steps.get ⟨i, hi⟩).2) ∈
            (exists_differenceFinder_searchTrace (L := L) test).2) ∧
        (let update := fun (fix : List (Option Bool)) (step : Fin L × Bool) =>
          fix.set step.1.val (some (!step.2))
         let finalFix := steps.foldl update (exists_differenceFinder_tagFix L t)
         (∀ j : Fin L,
            finalFix.getD j.val none = some (lab.testBit j.val))) := by
  obtain ⟨t, n, tr0, S, htag, hS, hSnone, htrace, hlab⟩ :=
    foundDifference_outerSuccess
      test hresult
  obtain ⟨steps, hstep, hfold⟩ :=
    foundDifference_coordinateTests
      test t n tr0 S hS hSnone
  refine ⟨t, steps, htag, ?_, ?_⟩
  · intro update i hi
    rw [← htrace]
    exact hstep i hi
  · intro update finalFix j
    change (steps.foldl
        (fun (fix : List (Option Bool)) (step : Fin L × Bool) =>
          fix.set step.1.val (some (!step.2))) (exists_differenceFinder_tagFix L t)).getD
          j.val none = some (lab.testBit j.val)
    have hmem : ∀ k, k ∈ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) ↔
        2 ≤ k ∧ k < L := by
      intro k
      simp [List.mem_filter, List.mem_reverse, List.mem_range, and_comm]
    have htagLength : (exists_differenceFinder_tagFix L t).length = L := by
      simp [exists_differenceFinder_tagFix]
    have hcoords : ∀ k, k ∈ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) →
        k < (exists_differenceFinder_tagFix L t).length := by
      intro k hk
      rw [htagLength]
      exact ((hmem k).mp hk).2
    have hloopResult :
        (allTagsTrace_innerLoop test
          ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
          (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
            exists_differenceFinder_tagFix L t)).1 = none := by
      rw [hS]
      exact hSnone
    obtain ⟨hpres, hvisited⟩ :=
      foundDifference_coordinateLoop_fixStatus
        test _ n _ (exists_differenceFinder_tagFix L t) hcoords hloopResult
    have hsome : ∃ b, S.2.2.2.getD j.val none = some b := by
      by_cases hj2 : j.val < 2
      · have hjnot : j.val ∉
            (List.range L).reverse.filter (fun k => decide (2 ≤ k)) := by
          rw [hmem]
          omega
        have hpresj := hpres j.val hjnot
        rw [hS] at hpresj
        have htag : (exists_differenceFinder_tagFix L t).getD j.val none =
            some (t.testBit j.val) := by
          have hj1 : j.val ≤ 1 := by omega
          simp [exists_differenceFinder_tagFix, j.isLt, hj1]
        exact ⟨t.testBit j.val, hpresj.trans htag⟩
      · have hjmem : j.val ∈
            (List.range L).reverse.filter (fun k => decide (2 ≤ k)) := by
          rw [hmem]
          omega
        obtain ⟨b, hb⟩ := hvisited j.val hjmem
        exact ⟨b, by simpa only [hS] using hb⟩
    rcases hsome with ⟨b, hb⟩
    have hlabelBit : lab.testBit j.val =
        (S.2.2.2.getD j.val none == some true) := by
      calc
        lab.testBit j.val =
            (Nat.ofBits (fun i : Fin L => S.2.2.2.getD i.val none == some true)).testBit
              j.val := by rw [hlab]
        _ = (S.2.2.2.getD j.val none == some true) :=
          Nat.testBit_ofBits_lt _ _ j.isLt
    have hcompare : (S.2.2.2.getD j.val none == some true) = b := by
      rw [hb]
      cases b <;> rfl
    have hbit : lab.testBit j.val = b := hlabelBit.trans hcompare
    rw [← hfold, hb]
    exact congrArg some hbit.symm

/-- Lemma used in the proof of
`idealPath_foundDifference`: one correct subcube answer
preserves a difference when the search chooses the corresponding half. -/
private theorem foundDifference_preserveCoordinate
    {L p : ℕ} (π₀ π₁ : List Bool → Bool)
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (fix : List (Option Bool)) (j : Fin L) (d : Bool)
    (hfixLength : fix.length = L)
    (hok : SubcubeOutcomeOK π₀ π₁ A₀ A₁ (fix.set j.val (some false)) (.inr d))
    (hdiff : ∃ u : BitString L,
      (∀ (k : Fin L) (v : Bool), fix.getD k.val none = some v → u k = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) :
    ∃ u : BitString L,
      (∀ (k : Fin L) (v : Bool),
        (fix.set j.val (some (!d))).getD k.val none = some v → u k = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := by
  have hj : j.val < fix.length := by simp [hfixLength]
  have hcorrect : (d = true ↔ ∃ u : BitString L,
      (∀ (k : Fin L) (v : Bool), (fix.set j.val (some false)).getD k.val none = some v →
        u k = v) ∧ eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) := by
    simpa only [SubcubeOutcomeOK] using hok
  cases d with
  | true =>
    obtain ⟨u, hu, hne⟩ := hcorrect.mp rfl
    exact ⟨u, by simpa using hu, hne⟩
  | false =>
    have hno : ¬∃ u : BitString L,
        (∀ (k : Fin L) (v : Bool),
          (fix.set j.val (some false)).getD k.val none = some v → u k = v) ∧
          eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := by
      intro hex
      have hbad : false = true := hcorrect.mpr hex
      cases hbad
    obtain ⟨u, hu, hne⟩ := hdiff
    have huj : u j = true := by
      cases hval : u j with
      | true => rfl
      | false =>
        apply False.elim
        apply hno
        refine ⟨u, ?_, hne⟩
        intro k v hk
        by_cases hkj : k = j
        · subst k
          rw [List.getD_set_self hj] at hk
          have hv : v = false := (Option.some.inj hk).symm
          simpa [hv] using hval
        · have hvalNe : j.val ≠ k.val := by
            intro hvalEq
            exact hkj (Fin.ext hvalEq.symm)
          rw [List.getD_set_ne hvalNe] at hk
          exact hu k v hk
    refine ⟨u, ?_, hne⟩
    intro k v hk
    by_cases hkj : k = j
    · subst k
      rw [List.getD_set_self hj] at hk
      have hv : true = v := Option.some.inj hk
      rw [huj, hv]
    · have hvalNe : j.val ≠ k.val := by
        intro hvalEq
        exact hkj (Fin.ext hvalEq.symm)
      rw [List.getD_set_ne hvalNe] at hk
      exact hu k v hk

/-- Lemma used in the proof of `exists_differenceFinder_idealPath`: the coordinate
descent preserves a Boolean difference in its chosen subcube, so its final label names a point
where the two multilinear polynomials differ. -/
private theorem idealPath_foundDifference {L p : ℕ}
    (π₀ π₁ : List Bool → Bool)
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hok : ∀ e ∈ (exists_differenceFinder_searchTrace (L := L) test).2,
      SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1 e.2)
    (lab : ℕ)
    (hresult : exists_differenceFinder_search (L := L) test = .inr (some lab)) :
    eval (bitPoint (varOfLabel L lab)) A₀ ≠ eval (bitPoint (varOfLabel L lab)) A₁ := by
  classical
  obtain ⟨t, steps, htag, hstep, hfinal⟩ :=
    foundDifference_successTraceShape
      test hresult
  have htagDiff : ∃ u : BitString L,
      (∀ (j : Fin L) (v : Bool),
        (exists_differenceFinder_tagFix L t).getD j.val none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := by
    have hcorrect := hok _ htag
    have hiff : (true = true ↔ ∃ u : BitString L,
        (∀ (j : Fin L) (v : Bool),
          (exists_differenceFinder_tagFix L t).getD j.val none = some v → u j = v) ∧
          eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) := by
      simpa only [SubcubeOutcomeOK] using hcorrect
    exact hiff.mp rfl
  let update := fun (fix : List (Option Bool)) (step : Fin L × Bool) =>
    fix.set step.1.val (some (!step.2))
  let fixAt := fun i => (steps.take i).foldl update (exists_differenceFinder_tagFix L t)
  have hfoldLength : ∀ (xs : List (Fin L × Bool)) (fix : List (Option Bool)),
      fix.length = L → (xs.foldl update fix).length = L := by
    intro xs
    induction xs with
    | nil =>
      intro fix hfix
      simpa using hfix
    | cons step xs ih =>
      intro fix hfix
      simp only [List.foldl_cons]
      exact ih (fix.set step.1.val (some (!step.2))) (by simpa using hfix)
  have htagLength : (exists_differenceFinder_tagFix L t).length = L := by
    simp [exists_differenceFinder_tagFix]
  have hfixAtLength (i : ℕ) : (fixAt i).length = L :=
    hfoldLength (steps.take i) (exists_differenceFinder_tagFix L t) htagLength
  have hInv : ∀ i, i ≤ steps.length → ∃ u : BitString L,
      (∀ (j : Fin L) (v : Bool), (fixAt i).getD j.val none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [fixAt, List.take_zero, List.foldl] using htagDiff
    | succ i ih =>
      intro hi
      have hiLe : i ≤ steps.length := by omega
      obtain ⟨u, hu, hne⟩ := ih hiLe
      have hiLt : i < steps.length := by omega
      let step := steps.get ⟨i, hiLt⟩
      have hquery :
          ((fixAt i).set step.1.val (some false), .inr step.2) ∈
            (exists_differenceFinder_searchTrace (L := L) test).2 := by
        simpa only [step, fixAt] using hstep i hiLt
      have hqueryOK : SubcubeOutcomeOK π₀ π₁ A₀ A₁
          ((fixAt i).set step.1.val (some false)) (.inr step.2) := by
        exact hok _ hquery
      have hnext :=
        foundDifference_preserveCoordinate
          π₀ π₁ A₀ A₁ (fixAt i) step.1 step.2 (hfixAtLength i)
          hqueryOK ⟨u, hu, hne⟩
      have hfixAtNext : fixAt (i + 1) = (fixAt i).set step.1.val (some (!step.2)) := by
        dsimp only [fixAt, step]
        rw [List.take_succ_eq_append_getElem hiLt, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        rfl
      rcases hnext with ⟨u', hu', hne'⟩
      refine ⟨u', ?_, hne'⟩
      rw [hfixAtNext]
      exact hu'
  obtain ⟨u, hu, hne⟩ := hInv steps.length (Nat.le_refl _)
  have hfullFix : steps.foldl update (exists_differenceFinder_tagFix L t) =
      fixAt steps.length := by
    simp [fixAt]
  have hbit : u = varOfLabel L lab := by
    funext j
    have hjfinal := hfinal j
    have hjfinal' : (fixAt steps.length).getD j.val none = some (lab.testBit j.val) := by
      rw [← hfullFix]
      exact hjfinal
    have huj := hu j (lab.testBit j.val) hjfinal'
    exact huj
  simpa only [hbit] using hne

private theorem noEarlierDifference_innerInv
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ) (hl : l.Pairwise (· > ·))
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (hbd : ∀ k ∈ l, k < s0.2.2.2.length)
    (hres : (allTagsTrace_innerLoop test l s0).1
      = none) :
    (allTagsTrace_innerLoop test l s0).2.2.2.length
        = s0.2.2.2.length ∧
    (∀ k, k ∉ l →
      (allTagsTrace_innerLoop test l s0).2.2.2.getD
        k none = s0.2.2.2.getD k none) ∧
    (∃ tr, (allTagsTrace_innerLoop test l s0).2.2.1
        = s0.2.2.1 ++ tr) ∧
    (∀ j ∈ l, ∃ (fixJ : List (Option Bool)) (d : Bool), fixJ.length = s0.2.2.2.length ∧
      (∀ k, j < k → fixJ.getD k none =
        (allTagsTrace_innerLoop test l s0).2.2.2.getD
          k none) ∧
      (∀ k, k ≤ j → fixJ.getD k none = s0.2.2.2.getD k none) ∧
      (fixJ.set j (some false), Sum.inr d) ∈
        (allTagsTrace_innerLoop test l s0).2.2.1 ∧
      (allTagsTrace_innerLoop test l s0).2.2.2.getD
        j none = some (!d)) := by
  induction l generalizing s0 with
  | nil =>
    simp [allTagsTrace_innerLoop]
  | cons a l ih =>
    have hl' := List.pairwise_cons.mp hl
    cases h : test s0.2.1 (s0.2.2.2.set a (some false)) with
    | inl b =>
      exfalso
      unfold allTagsTrace_innerLoop at hres
      simp only [List.forIn_cons, Id.run_bind] at hres
      simp [h] at hres
    | inr d =>
      have hstep : allTagsTrace_innerLoop test
          (a :: l) s0 =
          allTagsTrace_innerLoop test l
            (none, s0.2.1 + 1, s0.2.2.1 ++ [(s0.2.2.2.set a (some false), Sum.inr d)],
              s0.2.2.2.set a (some !d)) := by
        unfold allTagsTrace_innerLoop
        simp only [List.forIn_cons, Id.run_bind, h]
        rfl
      rw [hstep] at hres ⊢
      obtain ⟨ihlen, ihfix, ⟨tr, ihtr⟩, ihj⟩ := ih hl'.2 _ (fun k hk => by
        have := hbd k (List.mem_cons_of_mem _ hk); simpa using this) hres
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ihlen]; simp
      · intro k hk
        have hka : k ≠ a := fun e => hk (by simp [e])
        have hkl : k ∉ l := fun e => hk (by simp [e])
        rw [ihfix k hkl]
        rw [List.getD_set_ne (Ne.symm hka)]
      · exact ⟨(s0.2.2.2.set a (some false), Sum.inr d) :: tr, by rw [ihtr]; simp⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · refine ⟨s0.2.2.2, d, rfl, ?_, fun k _ => rfl, ?_, ?_⟩
          · intro k hk
            have hkl : k ∉ l := fun e => by have := hl'.1 k e; omega
            rw [ihfix k hkl]
            rw [List.getD_set_ne (Nat.ne_of_lt hk)]
          · rw [ihtr]; simp
          · have hkl : j ∉ l := fun e => by have := hl'.1 j e; omega
            rw [ihfix j hkl]
            have hjl : j < s0.2.2.2.length := hbd j (List.mem_cons_self ..)
            rw [List.getD_set_self hjl]
        · obtain ⟨fixJ, d', hlen, h1, h2, h3, h4⟩ := ihj j hj
          have hja := hl'.1 j hj
          refine ⟨fixJ, d', ?_, h1, ?_, ?_, h4⟩
          · rw [hlen]; simp
          · intro k hk
            rw [h2 k hk]
            have : k ≠ a := by omega
            rw [List.getD_set_ne (Ne.symm this)]
          · exact h3

private theorem noEarlierDifference_listEq
    {l₁ l₂ : List (Option Bool)} (hlen : l₁.length = l₂.length)
    (h : ∀ k, k < l₁.length → l₁.getD k none = l₂.getD k none) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun k hk₁ hk₂ => ?_
  have := h k hk₁
  rwa [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂] at this

private theorem noEarlierDifference_tagSuccess
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (t n : ℕ)
    (tr0 : List (List (Option Bool) × (Bool ⊕ Bool)))
    (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (hS : allTagsTrace_innerLoop test
      ((List.filter (fun j => decide (2 ≤ j)) (List.range L)).reverse)
      (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
        exists_differenceFinder_tagFix L t) = S)
    (hS1 : S.1 = none) (lab : ℕ)
    (hlab : lab = Nat.ofBits (fun j : Fin L => S.2.2.2[j.val]?.getD none == some true)) :
    ∀ (j : ℕ), 2 ≤ j → ∀ (hjL : j < L),
      (varOfLabel L lab ⟨j, hjL⟩ = true) →
      (List.ofFn (fun i : Fin L =>
        if i.val < 2 then some (varOfLabel L lab i)
        else if j < i.val then some (varOfLabel L lab i)
        else if i.val = j then some false
        else none), .inr false) ∈ S.2.2.1 := by
  intro j hj₂ hjL hv
  have hmem : ∀ k, k ∈ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) ↔
      2 ≤ k ∧ k < L := by
    intro k; simp [List.mem_filter, List.mem_reverse, List.mem_range, and_comm]
  have hpw : ((List.range L).reverse.filter (fun j => decide (2 ≤ j))).Pairwise (· > ·) := by
    apply List.Pairwise.filter
    exact List.pairwise_reverse.mpr List.pairwise_lt_range
  have htl : (exists_differenceFinder_tagFix L t).length = L := by
    simp [exists_differenceFinder_tagFix]
  rw [← List.filter_reverse] at hS
  have hlab' : lab = Nat.ofBits (fun j : Fin L => S.2.2.2.getD j.val none == some true) := by
    rw [hlab]; simp [List.getD_eq_getElem?_getD]
  clear hlab
  have hS' := hS
  rw [← hS] at hS1
  obtain ⟨hlen, hfix, -, hjs⟩ := noEarlierDifference_innerInv
    test _ hpw (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
        exists_differenceFinder_tagFix L t) (fun k hk => by
          simp only [htl]; exact ((hmem k).mp hk).2) hS1
  rw [hS] at hlen hfix hjs
  have hv' : ∀ k : Fin L, varOfLabel L lab k = (S.2.2.2.getD k.val none == some true) := by
    intro k
    rw [hlab', varOfLabel_ofBits]
  have hjmem : j ∈ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) :=
    (hmem j).mpr ⟨hj₂, hjL⟩
  obtain ⟨fixJ, d, hlenJ, h1, h2, h3, h4⟩ := hjs j hjmem
  have hdf : d = false := by
    have := hv' ⟨j, hjL⟩
    rw [hv, h4] at this
    cases d with
    | false => rfl
    | true => simp at this
  subst hdf
  have hlenJ' : fixJ.length = L := by simpa [htl] using hlenJ
  have htg : ∀ k, (exists_differenceFinder_tagFix L t).getD k none =
      if k < L ∧ k < 2 then some (t.testBit k) else none := by
    intro k
    by_cases hk : k < L ∧ k < 2
    · simp [exists_differenceFinder_tagFix, hk.1, hk.2]
      omega
    · simp only [hk, ite_false]
      by_cases hkL : k < L
      · have : ¬ k < 2 := fun h => hk ⟨hkL, h⟩
        simp [exists_differenceFinder_tagFix, hkL]
        omega
      · simp [exists_differenceFinder_tagFix, hkL]
  have hset : fixJ.set j (some false) = List.ofFn (fun i : Fin L =>
        if i.val < 2 then some (varOfLabel L lab i)
        else if j < i.val then some (varOfLabel L lab i)
        else if i.val = j then some false
        else none) := by
    apply noEarlierDifference_listEq
    · simp [hlenJ']
    · intro k hk
      have hkL : k < L := by simpa [hlenJ'] using hk
      have hget : (List.ofFn (fun i : Fin L =>
        if i.val < 2 then some (varOfLabel L lab i)
        else if j < i.val then some (varOfLabel L lab i)
        else if i.val = j then some false
        else none)).getD k none =
          if k < 2 then some (varOfLabel L lab ⟨k, hkL⟩)
          else if j < k then some (varOfLabel L lab ⟨k, hkL⟩)
          else if k = j then some false else none := by
        simp [List.getD_eq_getElem?_getD, hkL]
      rw [hget]
      by_cases hkj : k = j
      · subst hkj
        rw [List.getD_set_self (by omega)]
        simp; omega
      · rw [List.getD_set_ne (Ne.symm hkj)]
        by_cases hk2 : k < 2
        · rw [ite_eq_left hk2, h2 k (by omega), hv' ⟨k, hkL⟩]
          have hkn : k ∉ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) := by
            rw [hmem]; omega
          simp only
          rw [hfix k hkn, htg]
          simp [hkL, hk2]
        · rw [ite_eq_right hk2]
          by_cases hjk : j < k
          · rw [ite_eq_left hjk, h1 k hjk, hv' ⟨k, hkL⟩]
            obtain ⟨fixK, dK, -, -, -, -, h4K⟩ := hjs k ((hmem k).mpr ⟨by omega, hkL⟩)
            simp only
            rw [h4K]
            cases dK <;> simp
          · rw [ite_eq_right hjk, ite_eq_right hkj, h2 k (by omega), htg]
            simp [hk2]
  rw [← hset]
  exact h3

private theorem noEarlierDifference_tagSuccess2
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (t n : ℕ) (ht4 : t < 4)
    (htL : t < 2 ^ L)
    (tr0 : List (List (Option Bool) × (Bool ⊕ Bool)))
    (S : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (hS : allTagsTrace_innerLoop test
      ((List.filter (fun j => decide (2 ≤ j)) (List.range L)).reverse)
      (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
        exists_differenceFinder_tagFix L t) = S)
    (hS1 : S.1 = none) (lab : ℕ)
    (hlab : lab = Nat.ofBits (fun j : Fin L => S.2.2.2[j.val]?.getD none == some true)) :
    Nat.ofBits (varOfLabel L lab) % 4 = t ∧ ∀ e ∈ tr0, e ∈ S.2.2.1 := by
  have hmem : ∀ k, k ∈ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) ↔
      2 ≤ k ∧ k < L := by
    intro k; simp [List.mem_filter, List.mem_reverse, List.mem_range, and_comm]
  have hpw : ((List.range L).reverse.filter (fun j => decide (2 ≤ j))).Pairwise (· > ·) := by
    apply List.Pairwise.filter
    exact List.pairwise_reverse.mpr List.pairwise_lt_range
  have htl : (exists_differenceFinder_tagFix L t).length = L := by
    simp [exists_differenceFinder_tagFix]
  rw [← List.filter_reverse] at hS
  have hlab' : lab = Nat.ofBits (fun j : Fin L => S.2.2.2.getD j.val none == some true) := by
    rw [hlab]; simp [List.getD_eq_getElem?_getD]
  rw [← hS] at hS1
  obtain ⟨-, hfix, ⟨tr, htr⟩, -⟩ :=
    noEarlierDifference_innerInv
    test _ hpw (none, n, tr0 ++ [(exists_differenceFinder_tagFix L t, .inr true)],
        exists_differenceFinder_tagFix L t) (fun k hk => by
          simp only [htl]; exact ((hmem k).mp hk).2) hS1
  rw [hS] at hfix htr
  refine ⟨?_, fun e he => ?_⟩
  · have hlabL : lab < 2 ^ L := by
      rw [hlab']; exact Nat.ofBits_lt_two_pow _
    rw [ofBits_varOfLabel hlabL]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow]
    by_cases hi2 : i < 2
    · simp only [hi2, decide_true, Bool.true_and]
      by_cases hiL : i < L
      · rw [hlab', Nat.testBit_ofBits_lt _ i hiL]
        have hkn : i ∉ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) := by
          rw [hmem]; omega
        rw [hfix i hkn]
        have hi1 : i ≤ 1 := by omega
        simp [exists_differenceFinder_tagFix, hiL, hi1]
      · have h1 : lab < 2 ^ i := lt_of_lt_of_le hlabL (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : t < 2 ^ i := lt_of_lt_of_le htL (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]
    · have h2 : t < 2 ^ i := lt_of_lt_of_le ht4
        (le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [Nat.testBit_eq_false_of_lt h2]
      simp [hi2]
  · rw [htr]
    simp [he]

/-- Lemma used in the proof of
`idealPath_noEarlierDifference`: each in-range tag preceding
the returned label's tag (in the order `1, 2, 3, 0`) was tested and answered equal. -/
private theorem noEarlierDifference_earlierTagTest
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (lab : ℕ)
    (hresult : exists_differenceFinder_search (L := L) test = .inr (some lab)) :
    ∀ t, t ∈ [1, 2, 3, 0] → t < 2 ^ L →
      (t + 3) % 4 <
        (Nat.ofBits (varOfLabel L lab) % 4 + 3) % 4 →
      (exists_differenceFinder_tagFix L t, .inr false) ∈
        (exists_differenceFinder_searchTrace (L := L) test).2 := by
  intro t' ht'm ht'L hlt
  obtain rfl | rfl | hL := (by omega : L = 0 ∨ L = 1 ∨ 2 ≤ L)
  · exfalso
    have h := Nat.ofBits_lt_two_pow (varOfLabel 0 lab)
    simp only [Nat.ofBits_zero, pow_zero, Order.lt_one_iff] at h ht'L
    simp [ht'L] at hlt
  · have h := Nat.ofBits_lt_two_pow (varOfLabel 1 lab)
    have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ 1)) = [1, 0] := by decide
    unfold exists_differenceFinder_search exists_differenceFinder_searchTrace at hresult
    unfold exists_differenceFinder_searchTrace
    simp only [hf] at hresult ⊢
    simp only [List.forIn_cons, List.forIn_nil, Id.run_bind] at hresult ⊢
    rcases h1 : test 0 (exists_differenceFinder_tagFix 1 1) with b | b
    · simp [h1] at hresult
    cases b
    swap
    · simp only [h1] at hresult ⊢
      simp only [List.range_one, List.reverse_cons, List.reverse_nil, List.nil_append,
          nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, decide_false, Bool.false_eq_true,
          not_false_eq_true, List.filter_cons_of_neg, List.filter_nil, List.forIn_nil,
          Fin.val_eq_zero, List.getD_eq_getElem?_getD, pure_bind, Id.run_pure,
          Sum.inr.injEq, Option.some.injEq, List.mem_cons, Prod.mk.injEq, and_false,
          List.not_mem_nil, or_self] at hresult ⊢
      have hlab : lab.testBit 0 = true := by
        rw [← hresult, Nat.testBit_ofBits_lt _ 0 (by norm_num)]
        simp [exists_differenceFinder_tagFix]
      have hlabL : lab < 2 ^ 1 := by
        rw [← hresult]; exact Nat.ofBits_lt_two_pow _
      rw [Nat.testBit_zero] at hlab
      simp only [decide_eq_true_eq] at hlab
      rw [ofBits_varOfLabel hlabL] at hlt
      omega
    simp only [h1] at hresult ⊢
    simp only [zero_add, List.nil_append, Id.run_pure, List.cons_append,
        Nat.reduceAdd, List.range_one, List.reverse_cons, List.reverse_nil,
        nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.filter_nil, List.forIn_nil,
        Fin.val_eq_zero, List.getD_eq_getElem?_getD, pure_bind,
        Id.run_bind] at hresult ⊢
    rcases h0 : test 1 (exists_differenceFinder_tagFix 1 0) with b | b
    · simp [h0] at hresult
    cases b
    swap
    · simp only [h0] at hresult ⊢
      simp only [Id.run_pure, Sum.inr.injEq, Option.some.injEq, List.mem_cons,
          Prod.mk.injEq, and_true, Bool.false_eq_true, and_false, List.not_mem_nil,
          or_self, or_false] at hresult ⊢
      have hlab : lab.testBit 0 = false := by
        rw [← hresult, Nat.testBit_ofBits_lt _ 0 (by norm_num)]
        simp [exists_differenceFinder_tagFix]
      have hlabL : lab < 2 ^ 1 := by
        rw [← hresult]; exact Nat.ofBits_lt_two_pow _
      rw [Nat.testBit_zero] at hlab
      simp only [decide_eq_false_iff_not, Nat.mod_two_not_eq_one] at hlab
      rw [ofBits_varOfLabel hlabL] at hlt
      have ht1 : t' = 1 := by omega
      subst ht1
      simp
    simp [h0] at hresult
  · have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1,2,3,0] := by
      have : 4 ≤ 2 ^ L := by
        calc 4 = 2^2 := by norm_num
          _ ≤ 2^L := Nat.pow_le_pow_right (by omega) hL
      simp only [List.filter_cons, List.filter_nil]
      have h1 : 1 < 2^L := by omega
      have h2 : 2 < 2^L := by omega
      have h3 : 3 < 2^L := by omega
      have h0 : 0 < 2^L := by omega
      simp [h1,h2,h3,h0]
    have h4 : 4 ≤ 2 ^ L := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^L := Nat.pow_le_pow_right (by omega) hL
    unfold exists_differenceFinder_search exists_differenceFinder_searchTrace at hresult
    unfold exists_differenceFinder_searchTrace
    simp only [hf] at hresult ⊢
    simp only [List.forIn_cons, List.forIn_nil, Id.run_bind] at hresult ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'm
    rcases h1 : test 0 (exists_differenceFinder_tagFix L 1) with b | b
    · simp [h1] at hresult
    cases b
    swap
    · simp only [h1] at hresult ⊢
      simp only [List.filter_reverse, List.nil_append, List.getD_eq_getElem?_getD,
          Id.run_bind] at hresult ⊢
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult ⊢
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult ⊢
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult
        obtain ⟨htag, hsub⟩ :=
          noEarlierDifference_tagSuccess2
            test 1 0 (by norm_num) (by omega) [] S (by simpa using hS) hn lab hresult.symm
        rw [htag] at hlt
        omega
      · simp [hb] at hresult
    simp only [h1] at hresult ⊢
    simp only [zero_add, List.nil_append, Id.run_pure, List.cons_append,
        Nat.reduceAdd, List.filter_reverse, List.getD_eq_getElem?_getD,
        Id.run_bind] at hresult ⊢
    rcases h2 : test 1 (exists_differenceFinder_tagFix L 2) with b | b
    · simp [h2] at hresult
    cases b
    swap
    · simp only [h2] at hresult ⊢
      simp only [Id.run_bind] at hresult ⊢
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult ⊢
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult ⊢
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
        obtain ⟨htag, hsub⟩ :=
          noEarlierDifference_tagSuccess2
            test 2 1 (by norm_num) (by omega) [(exists_differenceFinder_tagFix L 1, .inr false)]
            S (by simpa using hS) hn lab hresult.symm
        rw [htag] at hlt
        rcases ht'm with rfl | rfl | rfl | rfl <;> first | (exfalso; omega) | (apply hsub; simp)
      · simp [hb] at hresult
    simp only [h2] at hresult ⊢
    simp only [Id.run_pure, List.cons_append, List.nil_append, Nat.reduceAdd,
        Id.run_bind] at hresult ⊢
    rcases h3 : test 2 (exists_differenceFinder_tagFix L 3) with b | b
    · simp [h3] at hresult
    cases b
    swap
    · simp only [h3] at hresult ⊢
      simp only [Id.run_bind] at hresult ⊢
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult ⊢
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult ⊢
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
        obtain ⟨htag, hsub⟩ :=
          noEarlierDifference_tagSuccess2
            test 3 2 (by norm_num) (by omega) [(exists_differenceFinder_tagFix L 1, .inr false),
              (exists_differenceFinder_tagFix L 2, .inr false)]
            S (by simpa using hS) hn lab hresult.symm
        rw [htag] at hlt
        rcases ht'm with rfl | rfl | rfl | rfl <;> first | (exfalso; omega) | (apply hsub; simp)
      · simp [hb] at hresult
    simp only [h3] at hresult ⊢
    simp only [Id.run_pure, List.cons_append, List.nil_append, Nat.reduceAdd,
        Id.run_bind] at hresult ⊢
    rcases h0 : test 3 (exists_differenceFinder_tagFix L 0) with b | b
    · simp [h0] at hresult
    cases b
    swap
    · simp only [h0] at hresult ⊢
      simp only [Id.run_bind] at hresult ⊢
      simp only [← allTagsTrace_innerLoop.eq_1]
        at hresult ⊢
      generalize hS : allTagsTrace_innerLoop test _ _
        = S at hresult ⊢
      have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
        rw [← hS]
        exact allTagsTrace_innerLoop_inv test _ _
          (Or.inl rfl)
      rcases hinv with hn | ⟨b, tr, hb⟩
      · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
        obtain ⟨htag, hsub⟩ :=
          noEarlierDifference_tagSuccess2
            test 0 3 (by norm_num) (by omega) [(exists_differenceFinder_tagFix L 1, .inr false),
              (exists_differenceFinder_tagFix L 2, .inr false),
              (exists_differenceFinder_tagFix L 3, .inr false)]
            S (by simpa using hS) hn lab hresult.symm
        rw [htag] at hlt
        rcases ht'm with rfl | rfl | rfl | rfl <;> first | (exfalso; omega) | (apply hsub; simp)
      · simp [hb] at hresult
    simp [h0] at hresult

/-- Lemma used in the proof of
`idealPath_noEarlierDifference`: when the returned label has a
one at a descended coordinate `j ≥ 2`, the test that fixed that coordinate to zero (with the tag
bits, the higher coordinates of the returned label, and `j` set to `false`) is in the trace and
answered equal. -/
private theorem noEarlierDifference_zeroHalfTest
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (lab : ℕ)
    (hresult : exists_differenceFinder_search (L := L) test = .inr (some lab)) :
    ∀ (j : ℕ), 2 ≤ j → ∀ (hjL : j < L),
      (varOfLabel L lab ⟨j, hjL⟩ = true) →
      (List.ofFn (fun i : Fin L =>
        if i.val < 2 then some (varOfLabel L lab i)
        else if j < i.val then some (varOfLabel L lab i)
        else if i.val = j then some false
        else none), .inr false) ∈
          (exists_differenceFinder_searchTrace (L := L) test).2 := by
  intro j hj₂ hjL hv
  have hL : 2 ≤ L := by omega
  have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1,2,3,0] := by
    have : 4 ≤ 2 ^ L := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^L := Nat.pow_le_pow_right (by omega) hL
    simp only [List.filter_cons, List.filter_nil]
    have h1 : 1 < 2^L := by omega
    have h2 : 2 < 2^L := by omega
    have h3 : 3 < 2^L := by omega
    have h0 : 0 < 2^L := by omega
    simp [h1,h2,h3,h0]
  unfold exists_differenceFinder_search exists_differenceFinder_searchTrace at hresult
  unfold exists_differenceFinder_searchTrace
  simp only [hf] at hresult ⊢
  simp only [List.forIn_cons, List.forIn_nil, Id.run_bind] at hresult ⊢
  rcases h1 : test 0 (exists_differenceFinder_tagFix L 1) with b | b
  · simp [h1] at hresult
  cases b
  swap
  · simp only [h1] at hresult ⊢
    simp only [List.filter_reverse, List.nil_append, List.getD_eq_getElem?_getD,
        Id.run_bind, Order.lt_two_iff] at hresult ⊢
    simp only [← allTagsTrace_innerLoop.eq_1]
      at hresult ⊢
    generalize hS : allTagsTrace_innerLoop test _ _
      = S at hresult ⊢
    have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
      rw [← hS]
      exact allTagsTrace_innerLoop_inv test _ _
        (Or.inl rfl)
    rcases hinv with hn | ⟨b, tr, hb⟩
    · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
      simpa using noEarlierDifference_tagSuccess
        test 1 0 [] S (by simpa using hS) hn lab hresult.symm j hj₂ hjL hv
    · simp [hb] at hresult
  simp only [h1] at hresult ⊢
  simp only [zero_add, List.nil_append, Id.run_pure, List.cons_append,
      Nat.reduceAdd, List.filter_reverse, List.getD_eq_getElem?_getD,
      Id.run_bind, Order.lt_two_iff] at hresult ⊢
  rcases h2 : test 1 (exists_differenceFinder_tagFix L 2) with b | b
  · simp [h2] at hresult
  cases b
  swap
  · simp only [h2] at hresult ⊢
    simp only [Id.run_bind] at hresult ⊢
    simp only [← allTagsTrace_innerLoop.eq_1]
      at hresult ⊢
    generalize hS : allTagsTrace_innerLoop test _ _
      = S at hresult ⊢
    have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
      rw [← hS]
      exact allTagsTrace_innerLoop_inv test _ _
        (Or.inl rfl)
    rcases hinv with hn | ⟨b, tr, hb⟩
    · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
      simpa using noEarlierDifference_tagSuccess
        test 2 1 [(exists_differenceFinder_tagFix L 1, .inr false)] S (by simpa using hS) hn lab
        hresult.symm j hj₂ hjL hv
    · simp [hb] at hresult
  simp only [h2] at hresult ⊢
  simp only [Id.run_pure, List.cons_append, List.nil_append, Nat.reduceAdd,
      Id.run_bind] at hresult ⊢
  rcases h3 : test 2 (exists_differenceFinder_tagFix L 3) with b | b
  · simp [h3] at hresult
  cases b
  swap
  · simp only [h3] at hresult ⊢
    simp only [Id.run_bind] at hresult ⊢
    simp only [← allTagsTrace_innerLoop.eq_1]
      at hresult ⊢
    generalize hS : allTagsTrace_innerLoop test _ _
      = S at hresult ⊢
    have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
      rw [← hS]
      exact allTagsTrace_innerLoop_inv test _ _
        (Or.inl rfl)
    rcases hinv with hn | ⟨b, tr, hb⟩
    · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
      simpa using noEarlierDifference_tagSuccess
        test 3 2 [(exists_differenceFinder_tagFix L 1, .inr false),
          (exists_differenceFinder_tagFix L 2, .inr false)] S (by simpa using hS) hn lab
        hresult.symm j hj₂ hjL hv
    · simp [hb] at hresult
  simp only [h3] at hresult ⊢
  simp only [Id.run_pure, List.cons_append, List.nil_append, Nat.reduceAdd,
      Id.run_bind] at hresult ⊢
  rcases h0 : test 3 (exists_differenceFinder_tagFix L 0) with b | b
  · simp [h0] at hresult
  cases b
  swap
  · simp only [h0] at hresult ⊢
    simp only [Id.run_bind] at hresult ⊢
    simp only [← allTagsTrace_innerLoop.eq_1]
      at hresult ⊢
    generalize hS : allTagsTrace_innerLoop test _ _
      = S at hresult ⊢
    have hinv : S.1 = none ∨ ∃ b tr, S.1 = some (Sum.inl b, tr) := by
      rw [← hS]
      exact allTagsTrace_innerLoop_inv test _ _
        (Or.inl rfl)
    rcases hinv with hn | ⟨b, tr, hb⟩
    · simp only [hn, Id.run_pure, Sum.inr.injEq, Option.some.injEq] at hresult ⊢
      simpa using noEarlierDifference_tagSuccess
        test 0 3 [(exists_differenceFinder_tagFix L 1, .inr false),
          (exists_differenceFinder_tagFix L 2, .inr false),
          (exists_differenceFinder_tagFix L 3, .inr false)] S (by simpa using hS) hn lab
        hresult.symm j hj₂ hjL hv
    · simp [hb] at hresult
  simp [h0] at hresult

/-- Lemma used in the proof of
`idealPath_noEarlierDifference`: an earlier Boolean label
either has an earlier tag, or agrees on its tag and first differs from the later label at a
coordinate `j ≥ 2` where it has zero and the later label has one, with all higher coordinates
equal. -/
private theorem noEarlierDifference_orderCases
    {L : ℕ} (u v : BitString L) (huv : VarLT u v) :
    ((Nat.ofBits u + 3) % 4 < (Nat.ofBits v + 3) % 4) ∨
      ((∀ i : Fin L, i.val < 2 → u i = v i) ∧
        ∃ j : Fin L, 2 ≤ j.val ∧ u j = false ∧ v j = true ∧
          ∀ k : Fin L, j.val < k.val → u k = v k) := by
  let a := Nat.ofBits u
  let b := Nat.ofBits v
  have ha : a < 2 ^ L := by dsimp [a]; exact Nat.ofBits_lt_two_pow u
  have hb : b < 2 ^ L := by dsimp [b]; exact Nat.ofBits_lt_two_pow v
  change LabelLT a b at huv
  unfold LabelLT at huv
  rcases huv with htag | ⟨htag, hquot⟩
  · exact Or.inl htag
  · have hmod : a % 4 = b % 4 := by omega
    have hab : a < b := by omega
    have hspec := Cslib.BitString.highestDiff_spec ha hb hab.ne
    have hbits := Cslib.BitString.highestDiff_bits_of_lt ha hb hab
    have hmodbit (x i : ℕ) (hi : i < 2) : (x % 4).testBit i = x.testBit i := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow]
      simp only [hi, decide_true, Bool.true_and]
    have hlow : ∀ i : Fin L, i.val < 2 → u i = v i := by
      intro i hi
      have hbitsMod := congrArg (fun n : ℕ => n.testBit i.val) hmod
      calc
        u i = a.testBit i.val := (Nat.testBit_ofBits_lt u i.val i.isLt).symm
        _ = (a % 4).testBit i.val := (hmodbit a i.val hi).symm
        _ = (b % 4).testBit i.val := hbitsMod
        _ = b.testBit i.val := hmodbit b i.val hi
        _ = v i := Nat.testBit_ofBits_lt v i.val i.isLt
    let j : Fin L := ⟨Cslib.BitString.highestDiff L a b, hspec.1⟩
    have hj₂ : 2 ≤ j.val := by
      by_contra hnot
      have hjlt : j.val < 2 := by omega
      have hbit : a.testBit j.val = b.testBit j.val := by
        calc
          a.testBit j.val = u j := Nat.testBit_ofBits_lt u j.val j.isLt
          _ = v j := hlow j hjlt
          _ = b.testBit j.val := (Nat.testBit_ofBits_lt v j.val j.isLt).symm
      exact hspec.2.1 hbit
    refine Or.inr ⟨hlow, j, hj₂, ?_, ?_, ?_⟩
    · exact (Nat.testBit_ofBits_lt u j.val j.isLt).symm.trans hbits.1
    · exact (Nat.testBit_ofBits_lt v j.val j.isLt).symm.trans hbits.2
    · intro k hjk
      calc
        u k = a.testBit k.val := (Nat.testBit_ofBits_lt u k.val k.isLt).symm
        _ = b.testBit k.val := hspec.2.2 k.val hjk
        _ = v k := Nat.testBit_ofBits_lt v k.val k.isLt

/-- Lemma used in the proof of `exists_differenceFinder_idealPath`: an earlier tag
or the first zero half at which an earlier label differs was tested equal, so every label before
the returned one agrees on the Boolean cube. -/
private theorem idealPath_noEarlierDifference {L p : ℕ}
    (π₀ π₁ : List Bool → Bool)
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hok : ∀ e ∈ (exists_differenceFinder_searchTrace (L := L) test).2,
      SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1 e.2)
    (lab : ℕ)
    (hresult : exists_differenceFinder_search (L := L) test = .inr (some lab)) :
    ∀ u : BitString L, VarLT u (varOfLabel L lab) →
      eval (bitPoint u) A₀ = eval (bitPoint u) A₁ := by
  classical
  intro u huv
  let v := varOfLabel L lab
  rcases noEarlierDifference_orderCases
      u v huv with htag | ⟨hlow, ⟨j, hj₂, hu₀, hv₁, hagree⟩⟩
  · let t := Nat.ofBits u % 4
    have ht4 : t < 4 := by dsimp [t]; exact Nat.mod_lt _ (by omega)
    have htm : t ∈ [1, 2, 3, 0] := by
      interval_cases t <;> norm_num at ht4 ⊢
    have huBound : Nat.ofBits u < 2 ^ L := Nat.ofBits_lt_two_pow u
    have htBound : t < 2 ^ L := by
      dsimp [t]
      exact (Nat.mod_le _ _).trans_lt huBound
    have htag' : (t + 3) % 4 < (Nat.ofBits v % 4 + 3) % 4 := by
      dsimp [t]
      omega
    have htrace :=
      noEarlierDifference_earlierTagTest
        test lab hresult t htm htBound htag'
    have htest := hok _ htrace
    have hcompatible : ∀ (i : Fin L) (b : Bool),
        (exists_differenceFinder_tagFix L t).getD i.val none = some b → u i = b := by
      intro i b hi
      by_cases hi₂ : i.val < 2
      · have hbit : t.testBit i.val = u i := by
          dsimp [t]
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow]
          simp only [hi₂, decide_true, Bool.true_and]
          exact Nat.testBit_ofBits_lt u i.val i.isLt
        have hfix : (exists_differenceFinder_tagFix L t).getD i.val none =
            some (t.testBit i.val) := by
          simp [exists_differenceFinder_tagFix]
          omega
        rw [hbit] at hfix
        exact Option.some.inj (hfix.symm.trans hi)
      · simp [exists_differenceFinder_tagFix] at hi
        omega
    have hcorrect : (false = true ↔ ∃ w : BitString L,
        (∀ (i : Fin L) (b : Bool),
          (exists_differenceFinder_tagFix L t).getD i.val none = some b → w i = b) ∧
          eval (bitPoint w) A₀ ≠ eval (bitPoint w) A₁) := by
      simpa only [SubcubeOutcomeOK] using htest
    have hnoDiff : ¬∃ w : BitString L,
        (∀ (i : Fin L) (b : Bool),
          (exists_differenceFinder_tagFix L t).getD i.val none = some b → w i = b) ∧
          eval (bitPoint w) A₀ ≠ eval (bitPoint w) A₁ := by
      intro h
      cases hcorrect.mpr h
    by_contra hne
    exact hnoDiff ⟨u, hcompatible, hne⟩
  · let fix := List.ofFn (fun i : Fin L =>
      if i.val < 2 then some (v i)
      else if j.val < i.val then some (v i)
      else if i.val = j.val then some false
      else none)
    have htrace :=
      noEarlierDifference_zeroHalfTest
        test lab hresult j.val hj₂ j.isLt hv₁
    have htest := hok _ htrace
    have hget (i : Fin L) : fix.getD i.val none =
        if i.val < 2 then some (v i)
        else if j.val < i.val then some (v i)
        else if i.val = j.val then some false
        else none := by
      simp [fix]
    have hcompatible : ∀ (i : Fin L) (b : Bool),
        fix.getD i.val none = some b → u i = b := by
      intro i b hi
      by_cases hi₂ : i.val < 2
      · have hfix : fix.getD i.val none = some (v i) := by
          rw [hget, ite_eq_left hi₂]
        have huv' := hlow i hi₂
        rw [huv']
        exact Option.some.inj (hfix.symm.trans hi)
      · by_cases hij : i.val = j.val
        · have hfix : fix.getD i.val none = some false := by
            rw [hget, ite_eq_right hi₂, ite_eq_right (by omega), ite_eq_left hij]
          have hijFin : i = j := Fin.ext hij
          subst i
          rw [hu₀]
          exact Option.some.inj (hfix.symm.trans hi)
        · by_cases hji : j.val < i.val
          · have hfix : fix.getD i.val none = some (v i) := by
              rw [hget, ite_eq_right hi₂, ite_eq_left hji]
            rw [hagree i hji]
            exact Option.some.inj (hfix.symm.trans hi)
          · have hlt : i.val < j.val := by omega
            have hfix : fix.getD i.val none = none := by
              rw [hget, ite_eq_right hi₂, ite_eq_right hji, ite_eq_right hij]
            rw [hfix] at hi
            cases hi
    have hcorrect : (false = true ↔ ∃ w : BitString L,
        (∀ (i : Fin L) (b : Bool), fix.getD i.val none = some b → w i = b) ∧
          eval (bitPoint w) A₀ ≠ eval (bitPoint w) A₁) := by
      simpa only [SubcubeOutcomeOK] using htest
    have hnoDiff : ¬∃ w : BitString L,
        (∀ (i : Fin L) (b : Bool), fix.getD i.val none = some b → w i = b) ∧
          eval (bitPoint w) A₀ ≠ eval (bitPoint w) A₁ := by
      intro h
      cases hcorrect.mpr h
    by_contra hne
    exact hnoDiff ⟨u, hcompatible, hne⟩

/-- Lemma used in the proof of `exists_differenceFinder`: on the path actually taken by the
search, correct subcube-test outcomes identify the first difference. Here `A₀` and `A₁` are
multilinear (`restrictDegree 1`), as `Near` gives. -/
private theorem exists_differenceFinder_idealPath {L p : ℕ} [Fact p.Prime]
    (π₀ π₁ : List Bool → Bool) (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (h₀ : A₀ ∈ restrictDegree (Fin L) (ZMod p) 1) (h₁ : A₁ ∈ restrictDegree (Fin L) (ZMod p) 1)
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hok : ∀ e ∈ (exists_differenceFinder_searchTrace (L := L) test).2,
      SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1 e.2) :
    DiffOutcomeOK π₀ π₁ A₀ A₁ (exists_differenceFinder_search (L := L) test) := by
  classical
  let trace := exists_differenceFinder_searchTrace (L := L) test
  change DiffOutcomeOK π₀ π₁ A₀ A₁ trace.1
  cases hresult : trace.1 with
  | inl b =>
    have hsearch : exists_differenceFinder_search (L := L) test = .inl b := by
      change trace.1 = .inl b
      exact hresult
    obtain ⟨e, he, hanswer⟩ :=
      idealPath_refusalTrace test hsearch
    have heok := hok e he
    rcases e with ⟨fix, answer⟩
    cases answer with
    | inl b' =>
      have hb : b' = b := by simpa using hanswer
      subst b'
      change ¬ExactCorrection (if b then π₁ else π₀) (if b then A₁ else A₀)
      exact heok
    | inr d => cases hanswer
  | inr result =>
    cases result with
    | none =>
      have hsearch : exists_differenceFinder_search (L := L) test = .inr Option.none := by
        change trace.1 = .inr Option.none
        exact hresult
      have htags := idealPath_allTagsTrace test hsearch
      have heval : ∀ u : BitString L, eval (bitPoint u) A₀ = eval (bitPoint u) A₁ := by
        intro u
        let t := Nat.ofBits u % 4
        have hu : Nat.ofBits u < 2 ^ L := Nat.ofBits_lt_two_pow u
        have ht : t < 2 ^ L := by
          dsimp [t]
          exact lt_of_le_of_lt (Nat.mod_le _ _) hu
        have ht4 : t < 4 := by
          dsimp [t]
          exact Nat.mod_lt _ (by omega)
        have htm : t ∈ [1, 2, 3, 0] := by
          interval_cases t <;> norm_num at ht4 ⊢
        have he : (exists_differenceFinder_tagFix L t, .inr false) ∈ trace.2 := by
          simpa only [trace] using htags t htm ht
        have htest := hok _ he
        have hcompatible : ∀ (j : Fin L) (v : Bool),
            (exists_differenceFinder_tagFix L t).getD j.val none = some v → u j = v := by
          intro j v hj
          by_cases hj2 : j.val < 2
          · have hbit : t.testBit j.val = u j := by
              dsimp [t]
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow]
              simp only [hj2, decide_true, Bool.true_and]
              exact Nat.testBit_ofBits_lt u j.val j.isLt
            have hfix : (exists_differenceFinder_tagFix L t).getD j.val none =
                some (t.testBit j.val) := by
              simp [exists_differenceFinder_tagFix]
              omega
            rw [hbit] at hfix
            have := Option.some.inj (hfix.symm.trans hj)
            exact this
          · simp [exists_differenceFinder_tagFix] at hj
            omega
        have hcorrect : (false = true ↔ ∃ v : BitString L,
            (∀ (j : Fin L) (b : Bool), (exists_differenceFinder_tagFix L t).getD j.val none =
              some b → v j = b) ∧ eval (bitPoint v) A₀ ≠ eval (bitPoint v) A₁) := by
          simpa only [SubcubeOutcomeOK] using htest
        by_contra hne
        have hdiff : eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁ := hne
        have hex : ∃ v : BitString L,
            (∀ (j : Fin L) (b : Bool), (exists_differenceFinder_tagFix L t).getD j.val none =
              some b → v j = b) ∧ eval (bitPoint v) A₀ ≠ eval (bitPoint v) A₁ :=
          ⟨u, hcompatible, hdiff⟩
        have hfalse : false = true := hcorrect.mpr hex
        cases hfalse
      exact eq_of_mem_restrictDegree_of_forall_eval_bitPoint h₀ h₁ heval
    | some lab =>
      have hsearch : exists_differenceFinder_search (L := L) test = .inr (some lab) := by
        change trace.1 = .inr (some lab)
        exact hresult
      change
        eval (bitPoint (varOfLabel L lab)) A₀ ≠ eval (bitPoint (varOfLabel L lab)) A₁ ∧
          ∀ u : BitString L, VarLT u (varOfLabel L lab) →
            eval (bitPoint u) A₀ = eval (bitPoint u) A₁
      exact ⟨
        idealPath_foundDifference
          π₀ π₁ A₀ A₁ test hok lab hsearch,
        idealPath_noEarlierDifference
          π₀ π₁ A₀ A₁ test hok lab hsearch⟩

/-- Recover a query's stage from its position in a no-refusal trace. -/
private def idealPath_traceStage
    {L : ℕ} (i : ℕ) (fix : List (Option Bool)) : ℕ :=
  i - if (List.range L).any (fun j =>
      decide (2 ≤ j ∧ fix.getD j none = some false)) then 1 else 0

/-- Index a deterministic search trace by stage and subcube. -/
private def idealPath_queries
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    Finset (ℕ × List (Option Bool)) :=
  ((exists_differenceFinder_searchTrace (L := L) test).2.zipIdx.map fun (e, i) =>
    (idealPath_traceStage (L := L) i e.1,
      e.1)).toFinset

/-- Lemma used in the proof of
`idealPath_pathBounds`: a non-refusing
coordinate loop records one trace entry per coordinate tested. -/
private theorem pathBounds_innerLoopLength
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinr : ∀ stage fix, ∃ d, test stage fix = .inr d)
    (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (h0 : s0.1 = none) :
    let S := allTagsTrace_innerLoop test l s0
    S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length := by
  induction l generalizing s0 with
  | nil => simp [allTagsTrace_innerLoop, h0]
  | cons j l ih =>
    obtain ⟨d, hd⟩ := hinr s0.2.1 (s0.2.2.2.set j (some false))
    have hstep :
        allTagsTrace_innerLoop test (j :: l) s0 =
          allTagsTrace_innerLoop test l
            (none, s0.2.1 + 1,
              s0.2.2.1 ++ [(s0.2.2.2.set j (some false), .inr d)],
              s0.2.2.2.set j (some !d)) := by
      unfold allTagsTrace_innerLoop
      simp only [List.forIn_cons, Id.run_bind, hd]
      rfl
    rw [hstep]
    have htail := ih (none, s0.2.1 + 1,
      s0.2.2.1 ++ [(s0.2.2.2.set j (some false), .inr d)],
      s0.2.2.2.set j (some !d)) rfl
    rcases htail with ⟨hnone, hlen⟩
    refine ⟨hnone, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega

/-- Lemma used in the proof of
`pathBounds_traceLength`:
bound the trace when the first tag test finds a difference. -/
private theorem traceLength_firstTagSuccess
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length)
    (hL : 2 ≤ L)
    (h1 : ideal 0 (exists_differenceFinder_tagFix L 1) = .inr true) :
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length ≤ L + 2 := by
  classical
  have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1, 2, 3, 0] := by
    have hpow : 4 ≤ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    simp only [List.filter_cons, List.filter_nil]
    have h1' : 1 < 2 ^ L := by omega
    have h2 : 2 < 2 ^ L := by omega
    have h3 : 3 < 2 ^ L := by omega
    have h0 : 0 < 2 ^ L := by omega
    simp [h1', h2, h3, h0]
  unfold exists_differenceFinder_searchTrace
  simp only [hf, List.forIn_cons, List.forIn_nil, Id.run_bind]
  simp only [h1]
  simp only [List.filter_reverse, List.nil_append, List.getD_eq_getElem?_getD,
      Id.run_bind, ge_iff_le]
  simp only [← allTagsTrace_innerLoop.eq_1]
  generalize hS : allTagsTrace_innerLoop ideal
      (((List.range L).filter (fun j => decide (2 ≤ j))).reverse)
      (none, 0, [(exists_differenceFinder_tagFix L 1, .inr true)],
        exists_differenceFinder_tagFix L 1) = S
  have hS' : S.1 = none ∧
      S.2.2.1.length = 1 + (((List.range L).filter (fun j => decide (2 ≤ j))).reverse).length := by
    simpa only [hS, List.length_cons, List.length_nil] using
      hinner (((List.range L).filter (fun j => decide (2 ≤ j))).reverse)
        (none, 0, [(exists_differenceFinder_tagFix L 1, .inr true)],
          exists_differenceFinder_tagFix L 1) rfl
  obtain ⟨hSnone, hSlen⟩ := hS'
  simp only [hSnone, Id.run_pure, ge_iff_le]
  have hlen : (((List.range L).filter (fun j => decide (2 ≤ j))).reverse).length ≤ L := by
    simp only [List.length_reverse]
    exact (List.length_filter_le _ _).trans (by simp)
  rw [hSlen]
  omega

/-- Lemma used in the proof of
`traceLength_secondTagSuccess`:
reduce the search trace after the first two tag answers to the coordinate-loop trace. -/
private theorem traceLength_secondTagSuccess_traceReduction
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length)
    (hL : 2 ≤ L)
    (h1 : ideal 0 (exists_differenceFinder_tagFix L 1) = .inr false)
    (h2 : ideal 1 (exists_differenceFinder_tagFix L 2) = .inr true) :
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length =
      (allTagsTrace_innerLoop ideal
        (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
        (none, 1,
          [(exists_differenceFinder_tagFix L 1, .inr false),
            (exists_differenceFinder_tagFix L 2, .inr true)],
          exists_differenceFinder_tagFix L 2)).2.2.1.length := by
  classical
  have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1, 2, 3, 0] := by
    have hpow : 4 ≤ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    simp only [List.filter_cons, List.filter_nil]
    have h1' : 1 < 2 ^ L := by omega
    have h2' : 2 < 2 ^ L := by omega
    have h3' : 3 < 2 ^ L := by omega
    have h0' : 0 < 2 ^ L := by omega
    simp [h1', h2', h3', h0']
  have hSnone := (hinner
    (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
    (none, 1,
      [(exists_differenceFinder_tagFix L 1, .inr false),
        (exists_differenceFinder_tagFix L 2, .inr true)],
      exists_differenceFinder_tagFix L 2) rfl).1
  simp only [exists_differenceFinder_searchTrace, hf, h1, h2,
    List.forIn_cons, List.forIn_nil, Id.run_bind, Id.run_pure]
  simp only [← allTagsTrace_innerLoop.eq_1]
  simp only [Nat.zero_add, List.nil_append, List.cons_append]
  generalize hS : allTagsTrace_innerLoop ideal
    (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
    (none, 1,
      [(exists_differenceFinder_tagFix L 1, .inr false),
        (exists_differenceFinder_tagFix L 2, .inr true)],
      exists_differenceFinder_tagFix L 2) = S at ⊢
  have hSnone' : S.1 = none := by rw [← hS]; exact hSnone
  obtain ⟨o, n, tr, fix⟩ := S
  cases o <;> simp_all

/-- Lemma used in the proof of
`pathBounds_traceLength`:
bound the trace when the second tag test finds a difference. -/
private theorem traceLength_secondTagSuccess
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length)
    (hL : 2 ≤ L)
    (h1 : ideal 0 (exists_differenceFinder_tagFix L 1) = .inr false)
    (h2 : ideal 1 (exists_differenceFinder_tagFix L 2) = .inr true) :
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length ≤ L + 2 := by
  classical
  let l := List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse
  let s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool) := (none, 1,
    [(exists_differenceFinder_tagFix L 1, Sum.inr false),
      (exists_differenceFinder_tagFix L 2, Sum.inr true)],
    exists_differenceFinder_tagFix L 2)
  have htrace :=
    traceLength_secondTagSuccess_traceReduction
      ideal hinner hL h1 h2
  have hinnerLen :
      (allTagsTrace_innerLoop ideal l s0).2.2.1.length =
        2 + l.length := by
    simpa [s0] using (hinner l s0 rfl).2
  have hl : l.length ≤ L := by
    calc
      l.length ≤ ((List.range L).reverse).length := List.length_filter_le _ _
      _ = L := by simp
  calc
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length =
        (allTagsTrace_innerLoop ideal l s0).2.2.1.length := by
      simpa [l, s0] using htrace
    _ = 2 + l.length := hinnerLen
    _ ≤ L + 2 := by omega

/-- Lemma used in the proof of
`pathBounds_traceLength`:
bound the trace when the third tag test finds a difference. -/
private theorem traceLength_thirdTagSuccess
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length)
    (hL : 2 ≤ L)
    (h1 : ideal 0 (exists_differenceFinder_tagFix L 1) = .inr false)
    (h2 : ideal 1 (exists_differenceFinder_tagFix L 2) = .inr false)
    (h3 : ideal 2 (exists_differenceFinder_tagFix L 3) = .inr true) :
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length ≤ L + 2 := by
  classical
  have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1, 2, 3, 0] := by
    have hpow : 4 ≤ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    simp only [List.filter_cons, List.filter_nil]
    have h1' : 1 < 2 ^ L := by omega
    have h2' : 2 < 2 ^ L := by omega
    have h3' : 3 < 2 ^ L := by omega
    have h0' : 0 < 2 ^ L := by omega
    simp [h1', h2', h3', h0']
  let l := (List.range L).reverse.filter (fun j => decide (2 ≤ j))
  let s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) ×
      ℕ × List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool) := (none, 2,
    [(exists_differenceFinder_tagFix L 1, .inr false),
      (exists_differenceFinder_tagFix L 2, .inr false),
      (exists_differenceFinder_tagFix L 3, .inr true)],
    exists_differenceFinder_tagFix L 3)
  let S := allTagsTrace_innerLoop ideal l s0
  have hS := hinner l s0 rfl
  have hSnone :
      (allTagsTrace_innerLoop ideal l s0).1 = none :=
    hS.1
  have hcoord : l.length ≤ L - 2 := by
    have hnd : l.Nodup := List.Nodup.filter _ (List.nodup_reverse.mpr List.nodup_range)
    have hset : l.toFinset = Finset.Icc 2 (L - 1) := by
      ext j
      simp [l, List.mem_range, Finset.mem_Icc]
      omega
    rw [← List.toFinset_card_of_nodup hnd, hset, Nat.card_Icc]
    omega
  have hlen : S.2.2.1.length ≤ L + 2 := by
    have hlen' := hS.2
    change S.2.2.1.length = 3 + l.length at hlen'
    omega
  change (exists_differenceFinder_searchTrace (L := L) ideal).2.length ≤ L + 2
  unfold exists_differenceFinder_searchTrace
  simp only [hf]
  simp only [List.forIn_cons, List.forIn_nil, Id.run_bind]
  have hSnone' :
      (allTagsTrace_innerLoop ideal
        ((List.range L).filter (fun j => decide (2 ≤ j))).reverse
        (none, 2,
          [(exists_differenceFinder_tagFix L 1, .inr false),
            (exists_differenceFinder_tagFix L 2, .inr false),
            (exists_differenceFinder_tagFix L 3, .inr true)],
          exists_differenceFinder_tagFix L 3)).1 = none := by
    simpa [l, s0, List.filter_reverse] using hSnone
  simp only [h1, zero_add, List.nil_append, Id.run_pure, h2, Nat.reduceAdd, List.cons_append,
    List.filter_reverse, List.getD_eq_getElem?_getD, pure_bind, h3, bind_assoc, Id.run_bind,
    ← allTagsTrace_innerLoop.eq_1, ge_iff_le]
  simp only [hSnone']
  have hlen' :
      (allTagsTrace_innerLoop ideal
        ((List.range L).filter (fun j => decide (2 ≤ j))).reverse
        (none, 2,
          [(exists_differenceFinder_tagFix L 1, .inr false),
            (exists_differenceFinder_tagFix L 2, .inr false),
            (exists_differenceFinder_tagFix L 3, .inr true)],
          exists_differenceFinder_tagFix L 3)).2.2.1.length ≤ L + 2 := by
    simpa [S, l, s0, List.filter_reverse] using hlen
  change (allTagsTrace_innerLoop ideal
    ((List.range L).filter (fun j => decide (2 ≤ j))).reverse
    (none, 2,
      [(exists_differenceFinder_tagFix L 1, .inr false),
        (exists_differenceFinder_tagFix L 2, .inr false),
        (exists_differenceFinder_tagFix L 3, .inr true)],
      exists_differenceFinder_tagFix L 3)).2.2.1.length ≤ L + 2
  exact hlen'

/-- Lemma used in the proof of
`pathBounds_traceLength`:
bound the trace when the fourth tag test finds a difference. -/
private theorem traceLength_fourthTagSuccess
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length)
    (hL : 2 ≤ L)
    (h1 : ideal 0 (exists_differenceFinder_tagFix L 1) = .inr false)
    (h2 : ideal 1 (exists_differenceFinder_tagFix L 2) = .inr false)
    (h3 : ideal 2 (exists_differenceFinder_tagFix L 3) = .inr false)
    (h0 : ideal 3 (exists_differenceFinder_tagFix L 0) = .inr true) :
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length ≤ L + 2 := by
  classical
  have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1, 2, 3, 0] := by
    have hpow : 4 ≤ 2 ^ L := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    simp only [List.filter_cons, List.filter_nil]
    have h1' : 1 < 2 ^ L := by omega
    have h2' : 2 < 2 ^ L := by omega
    have h3' : 3 < 2 ^ L := by omega
    have h0' : 0 < 2 ^ L := by omega
    simp [h1', h2', h3', h0']
  let l := ((List.range L).filter (fun j => decide (2 ≤ j))).reverse
  have hcount : Nat.count (fun j => 2 ≤ j) L = L - 2 := by
    rw [← Nat.sub_add_cancel hL, Nat.count_add']
    simp [Nat.count]
  have hl : l.length = L - 2 := by
    dsimp [l]
    rw [List.length_reverse, ← List.countP_eq_length_filter]
    simpa [Nat.count] using hcount
  have hl' : ((List.filter (fun j => decide (2 ≤ j)) (List.range L)).length) = L - 2 := by
    simpa [l] using hl
  let tr : List (List (Option Bool) × (Bool ⊕ Bool)) :=
    [(exists_differenceFinder_tagFix L 1, .inr false),
    (exists_differenceFinder_tagFix L 2, .inr false),
    (exists_differenceFinder_tagFix L 3, .inr false),
    (exists_differenceFinder_tagFix L 0, .inr true)]
  have hinner' := hinner l (none, 3, tr, exists_differenceFinder_tagFix L 0) rfl
  rcases hinner' with ⟨hinnerNone, hinnerLength⟩
  have hinnerNoneRaw := hinnerNone
  have hinnerLengthRaw := hinnerLength
  unfold allTagsTrace_innerLoop at hinnerNoneRaw hinnerLengthRaw
  simp only [tr] at hinnerNoneRaw hinnerLengthRaw
  simp [exists_differenceFinder_searchTrace, hf, h1, h2, h3, h0, hinnerNoneRaw,
    hinnerLengthRaw, l, hl']
  omega

/-- Lemma used in the proof of
`idealPath_pathBounds`: use the coordinate
loop count to bound all entries in the tag-and-coordinate search trace. -/
private theorem pathBounds_traceLength
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinr : ∀ stage fix, ∃ d, ideal stage fix = .inr d)
    (hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length) :
    (exists_differenceFinder_searchTrace (L := L) ideal).2.length ≤ L + 2 := by
  classical
  obtain rfl | rfl | hL := (by omega : L = 0 ∨ L = 1 ∨ 2 ≤ L)
  · obtain ⟨d, hd⟩ := hinr 0 (exists_differenceFinder_tagFix 0 0)
    cases d <;> simp [exists_differenceFinder_searchTrace, hd]
  · obtain ⟨d₁, hd₁⟩ := hinr 0 (exists_differenceFinder_tagFix 1 1)
    cases d₁ with
    | true => simp [exists_differenceFinder_searchTrace, hd₁]
    | false =>
        obtain ⟨d₀, hd₀⟩ := hinr 1 (exists_differenceFinder_tagFix 1 0)
        cases d₀ <;> simp [exists_differenceFinder_searchTrace, hd₁, hd₀]
  · have hf : [1, 2, 3, 0].filter (fun t => decide (t < 2 ^ L)) = [1, 2, 3, 0] := by
      have hpow : 4 ≤ 2 ^ L := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
      simp only [List.filter_cons, List.filter_nil]
      have h1 : 1 < 2 ^ L := by omega
      have h2 : 2 < 2 ^ L := by omega
      have h3 : 3 < 2 ^ L := by omega
      have h0 : 0 < 2 ^ L := by omega
      simp [h1, h2, h3, h0]
    obtain ⟨d₁, hd₁⟩ := hinr 0 (exists_differenceFinder_tagFix L 1)
    cases d₁ with
    | true =>
        exact
          traceLength_firstTagSuccess
            ideal hinner hL hd₁
    | false =>
        obtain ⟨d₂, hd₂⟩ := hinr 1 (exists_differenceFinder_tagFix L 2)
        cases d₂ with
        | true =>
            exact
              traceLength_secondTagSuccess
                ideal hinner hL hd₁ hd₂
        | false =>
            obtain ⟨d₃, hd₃⟩ := hinr 2 (exists_differenceFinder_tagFix L 3)
            cases d₃ with
            | true =>
                exact
                  traceLength_thirdTagSuccess
                    ideal hinner hL hd₁ hd₂ hd₃
            | false =>
                obtain ⟨d₀, hd₀⟩ := hinr 3 (exists_differenceFinder_tagFix L 0)
                cases d₀ with
                | true =>
                    exact
                      traceLength_fourthTagSuccess
                        ideal hinner hL hd₁ hd₂ hd₃ hd₀
                | false =>
                    simp [exists_differenceFinder_searchTrace, hf, hd₁, hd₂, hd₃, hd₀]
                    omega

/-- Lemma used in the proof of `pathError_idealPath`:
bound the number of queries and their stages on a search whose answers never refuse. The query
set indexes the recorded trace by the stage used for each tag or coordinate query. -/
private theorem idealPath_pathBounds
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hinr : ∀ stage fix, ∃ d, ideal stage fix = .inr d) :
    (idealPath_queries (L := L) ideal).card ≤
        2 ^ (L + 2).size ∧
      ∀ query ∈ idealPath_queries
        (L := L) ideal,
        query.1 < L + 2 := by
  classical
  let trace := (exists_differenceFinder_searchTrace (L := L) ideal).2
  have hinner : ∀ l s0,
      s0.1 = none →
        let S := allTagsTrace_innerLoop ideal l s0
        S.1 = none ∧ S.2.2.1.length = s0.2.2.1.length + l.length := by
    intro l s0 h0
    exact
      pathBounds_innerLoopLength
        ideal hinr l s0 h0
  have htrace : trace.length ≤ L + 2 :=
    pathBounds_traceLength
      ideal hinr hinner
  constructor
  · calc
      (idealPath_queries
          (L := L) ideal).card ≤
          (trace.zipIdx.map fun (e, i) =>
            (idealPath_traceStage
              (L := L) i e.1, e.1)).length := by
            change
              ((trace.zipIdx.map fun (e, i) =>
                (idealPath_traceStage
                  (L := L) i e.1, e.1)).toFinset).card ≤ _
            exact List.toFinset_card_le _
      _ = trace.length := by simp [trace]
      _ ≤ L + 2 := htrace
      _ ≤ 2 ^ (L + 2).size := (Nat.lt_size_self (L + 2)).le
  · intro query hquery
    have hmem : query ∈ trace.zipIdx.map (fun (e, i) =>
        (idealPath_traceStage
          (L := L) i e.1, e.1)) := by
      have hfin : query ∈
          ((trace.zipIdx.map fun (e, i) =>
            (idealPath_traceStage
              (L := L) i e.1, e.1)).toFinset) := by
        change query ∈
          ((trace.zipIdx.map fun (e, i) =>
          (idealPath_traceStage
            (L := L) i e.1, e.1)).toFinset)
        exact hquery
      exact List.mem_toFinset.mp hfin
    obtain ⟨entry, hentry, hqueryEq⟩ := List.mem_map.mp hmem
    rcases entry with ⟨e, i⟩
    have hi : i < trace.length := by
      have hzip : ∀ z ∈ trace.zipIdx, z.2 < trace.length :=
        List.forall_mem_zipIdx'.2 (by intro j hj; exact hj)
      exact hzip (e, i) hentry
    have hqueryVal : query.1 =
        idealPath_traceStage
          (L := L) i e.1 := by
      simpa using congrArg Prod.fst hqueryEq.symm
    have hstage :
        idealPath_traceStage
          (L := L) i e.1 ≤ i := by
      dsimp [idealPath_traceStage]
      exact Nat.sub_le _ _
    rw [hqueryVal]
    omega

/-- Lemma used in the proof of
`idealPath_firstBad`: select the earliest
incorrect entry of a finite trace, so every earlier trace entry has a correct outcome. -/
private theorem firstBad_firstBadIndex
    {L p : ℕ} (π₀ π₁ : List Bool → Bool)
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (trace : List (List (Option Bool) × (Bool ⊕ Bool)))
    (hbad : ∃ e ∈ trace, ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1 e.2) :
    ∃ (i : ℕ) (e : List (Option Bool) × (Bool ⊕ Bool)),
      (trace)[i]? = some e ∧ ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1 e.2 ∧
      ∀ j, j < i → ∀ e' : List (Option Bool) × (Bool ⊕ Bool),
        (trace)[j]? = some e' →
        SubcubeOutcomeOK π₀ π₁ A₀ A₁ e'.1 e'.2 := by
  classical
  induction trace with
  | nil =>
      rcases hbad with ⟨e, he, _⟩
      simp at he
  | cons head tail ih =>
      by_cases hhead : SubcubeOutcomeOK π₀ π₁ A₀ A₁ head.1 head.2
      · rcases hbad with ⟨e, he, hb⟩
        simp only [List.mem_cons] at he
        rcases he with he | he
        · subst e
          exact False.elim (hb hhead)
        · obtain ⟨i, e, hget, hbad', hprior⟩ := ih ⟨e, he, hb⟩
          refine ⟨i + 1, e, ?_, hbad', ?_⟩
          · simpa only [List.getElem?_cons_succ] using hget
          · intro j hj e' hget'
            by_cases hj0 : j = 0
            · subst j
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hget'
              subst e'
              exact hhead
            · have hj' : j - 1 < i := by omega
              have hget'' : (tail)[j - 1]? = some e' := by
                have hjEq : j = (j - 1) + 1 := by omega
                rw [hjEq, List.getElem?_cons_succ] at hget'
                exact hget'
              exact hprior (j - 1) hj' e' hget''
      · refine ⟨0, head, by simp, hhead, ?_⟩
        intro j hj
        omega

/-- Trace property: every recorded answer is a non-refusal. -/
private def firstBad_allInr
    (trace : List (List (Option Bool) × (Bool ⊕ Bool))) : Prop :=
  ∀ e ∈ trace, ∃ d, e.2 = .inr d

/-- Trace property: every entry except possibly the last is a non-refusal. -/
private def firstBad_beforeLastInr
    (trace : List (List (Option Bool) × (Bool ⊕ Bool))) : Prop :=
  ∀ j e, (trace)[j]? = some e → j + 1 < trace.length → ∃ d, e.2 = .inr d

private theorem firstBad_beforeLastInr_of_allInr
    (trace : List (List (Option Bool) × (Bool ⊕ Bool)))
    (hall : firstBad_allInr
      trace) :
    firstBad_beforeLastInr
      trace := by
  intro j e hget _
  exact hall e (List.mem_of_getElem? hget)

private theorem firstBad_allInr_append
    (trace : List (List (Option Bool) × (Bool ⊕ Bool)))
    (e : List (Option Bool) × (Bool ⊕ Bool)) (d : Bool)
    (hall : firstBad_allInr
      trace) (he : e.2 = .inr d) :
    firstBad_allInr
      (trace ++ [e]) := by
  intro e' he'
  simp only [List.mem_append, List.mem_singleton] at he'
  rcases he' with he' | rfl
  · exact hall e' he'
  · exact ⟨d, he⟩

private theorem firstBad_beforeLastInr_append
    (trace : List (List (Option Bool) × (Bool ⊕ Bool)))
    (e : List (Option Bool) × (Bool ⊕ Bool))
    (hall : firstBad_allInr
      trace) :
    firstBad_beforeLastInr
      (trace ++ [e]) := by
  intro j e' hget hlt
  have hidx : j < trace.length := by
    have hidx := (List.getElem?_eq_some_iff.mp hget).1
    simp only [List.length_append, List.length_cons, List.length_nil] at hidx hlt
    omega
  have hget' : (trace)[j]? = some e' := by
    rw [List.getElem?_append_left hidx] at hget
    exact hget
  exact hall e' (List.mem_of_getElem? hget')

/-- An `Id` for-loop that begins active either remains active at its final state or stops at a
state satisfying the terminal invariant. -/
private theorem firstBad_activeForIn
    {α β : Type} (xs : List α) (step : α → β → Id (ForInStep β))
    (Active Done : β → Prop)
    (hstep : ∀ a s, Active s →
      match (step a s).run with
      | .done s' => Done s'
      | .yield s' => Active s')
    {s : β} (hs : Active s) :
    Active (forIn (m := Id) xs s step) ∨ Done (forIn (m := Id) xs s step) := by
  induction xs generalizing s with
  | nil =>
      rw [List.forIn_nil]
      exact Or.inl hs
  | cons a xs ih =>
      rw [List.forIn_cons]
      change Active (match (step a s).run with
        | .done s' => s'
        | .yield s' => forIn (m := Id) xs s' step) ∨
        Done (match (step a s).run with
        | .done s' => s'
        | .yield s' => forIn (m := Id) xs s' step)
      cases hrun : (step a s).run with
      | done s' =>
          simp only
          exact Or.inr (by simpa only [hrun] using hstep a s hs)
      | yield s' =>
          simp only
          exact ih (by simpa only [hrun] using hstep a s hs)

/-- The coordinate loop records no refusal except possibly at its last entry. -/
private theorem firstBad_innerTrace
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (h0 : s0.1 = none)
    (hall : firstBad_allInr
      s0.2.2.1) :
    let S := allTagsTrace_innerLoop test l s0
    (S.1 = none ∧
        firstBad_allInr
          S.2.2.1) ∨
      (S.1 ≠ none ∧ ∀ r tr, S.1 = some (r, tr) →
        tr = S.2.2.1 ∧
          firstBad_beforeLastInr
            S.2.2.1) := by
  classical
  induction l generalizing s0 with
  | nil =>
      simp only [allTagsTrace_innerLoop,
        List.forIn_nil, Id.run]
      exact Or.inl ⟨h0, hall⟩
  | cons j l ih =>
      unfold allTagsTrace_innerLoop
      simp only [List.forIn_cons, Id.run_bind]
      rcases hanswer : test s0.2.1 (s0.2.2.2.set j (some false)) with b | d
      · simp only [Id.run_pure]
        right
        refine ⟨by simp, ?_⟩
        intro r tr h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl,
          firstBad_beforeLastInr_append
            _ _ hall⟩
      · simp only [Id.run_pure]
        have hall' :=
          firstBad_allInr_append
            s0.2.2.1 (s0.2.2.2.set j (some false), Sum.inr d) d hall rfl
        exact ih (s0 := (none, s0.2.1 + 1,
          s0.2.2.1 ++ [(s0.2.2.2.set j (some false), Sum.inr d)],
          s0.2.2.2.set j (some (!d)))) rfl hall'

/-- The complete tag-and-coordinate search trace has no refusal before its last entry. -/
private theorem firstBad_searchTracePrefix
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    firstBad_beforeLastInr
      ((exists_differenceFinder_searchTrace (L := L) test).2) := by
  classical
  let State : Type := Option ((Bool ⊕ Option ℕ) ×
      List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))
  let Active : State → Prop := fun s =>
    s.1 = none ∧
      firstBad_allInr
        s.2.2
  let Done : State → Prop := fun s =>
    s.1 ≠ none ∧ ∀ r tr, s.1 = some (r, tr) →
      tr = s.2.2 ∧
        firstBad_beforeLastInr
          s.2.2
  unfold exists_differenceFinder_searchTrace
  dsimp only [Id.run]
  generalize hS : forIn (m := Id)
    (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0]) _ _ = S
  have hInv : Active S ∨ Done S := by
    rw [← hS]
    apply firstBad_activeForIn
    · intro t s hs
      rcases hs with ⟨hsnone, htrace⟩
      rcases hanswer : test s.2.1 (exists_differenceFinder_tagFix L t) with b | d
      · simp only [Id.run_pure]
        dsimp only [Done]
        refine ⟨by simp, ?_⟩
        intro r tr h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl,
          firstBad_beforeLastInr_append
            _ _ htrace⟩
      · cases d with
        | false =>
            simp only [Id.run_pure]
            dsimp only [Active]
            exact ⟨rfl,
              firstBad_allInr_append
                _ _ false htrace rfl⟩
        | true =>
            simp only [Id.run_bind]
            simp only [← allTagsTrace_innerLoop.eq_1]
            generalize hT : allTagsTrace_innerLoop
              test ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
              (none, s.2.1,
                s.2.2 ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
                exists_differenceFinder_tagFix L t) = T
            have hTinv :=
              firstBad_innerTrace
                test ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
                (none, s.2.1,
                  s.2.2 ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
                  exists_differenceFinder_tagFix L t)
                rfl
                (firstBad_allInr_append
                  _ _ true htrace rfl)
            have hTinv' := hTinv
            have hTinv'' :
                (T.1 = none ∧
                    firstBad_allInr
                      T.2.2.1) ∨
                  (T.1 ≠ none ∧ ∀ r tr, T.1 = some (r, tr) →
                    tr = T.2.2.1 ∧
                      firstBad_beforeLastInr
                        T.2.2.1) := by
              simpa only [hT] using hTinv'
            obtain ⟨o, n, trace, fix⟩ := T
            cases o with
            | none =>
                rcases hTinv'' with ⟨_, hall⟩ | ⟨hne, hdone⟩
                · simp only [Id.run_pure]
                  dsimp only [Done]
                  refine ⟨by simp, ?_⟩
                  intro r tr h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨rfl,
                    firstBad_beforeLastInr_of_allInr
                      _ hall⟩
                · exact False.elim (hne rfl)
            | some p =>
                obtain ⟨r, trace'⟩ := p
                rcases hTinv'' with hactive | hdone
                · have hnone := hactive.1
                  simp at hnone
                · have ⟨htraceEq, hbefore⟩ := hdone.2 r trace' rfl
                  simp only [Id.run_pure]
                  dsimp only [Done]
                  refine ⟨by simp, ?_⟩
                  intro r' tr h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, htrace'⟩
                  exact ⟨htrace'.symm.trans htraceEq, hbefore⟩
    · exact ⟨rfl, by simp [firstBad_allInr]⟩
  obtain ⟨o, n, trace⟩ := S
  cases o with
  | none =>
      rcases hInv with ⟨_, hall⟩ | hdone
      · exact firstBad_beforeLastInr_of_allInr
          trace hall
      · exact False.elim (hdone.1 rfl)
  | some p =>
      obtain ⟨r, resultTrace⟩ := p
      rcases hInv with hactive | hdone
      · have hnone := hactive.1
        simp at hnone
      · have ⟨htraceEq, hbefore⟩ := hdone.2 r resultTrace rfl
        change firstBad_beforeLastInr
          resultTrace
        rw [htraceEq]
        exact hbefore

/-- Lemma used in the proof of
`idealPath_firstBad`: a trace entry cannot
have a refusal earlier in the trace, because refusal returns from the search immediately. -/
private theorem firstBad_noEarlierRefusal
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i : ℕ) (e : List (Option Bool) × (Bool ⊕ Bool))
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? = some e) :
    ∀ j, j < i → ∀ e',
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? = some e' →
        ∃ d, e'.2 = .inr d := by
  have hprefix :=
    firstBad_searchTracePrefix
      (L := L) actual
  intro j hj e' hjEntry
  have hi : i < ((exists_differenceFinder_searchTrace (L := L) actual).2).length :=
    (List.getElem?_eq_some_iff.mp hentry).1
  exact hprefix j e' hjEntry (by omega)

private theorem entryStage_forInInv
    {α β : Type} (l : List α) (f : α → β → Id (ForInStep β))
    (P R : β → Prop) (hPR : ∀ b, P b → R b)
    (hy : ∀ a ∈ l, ∀ b, P b → ∀ b', f a b = ForInStep.yield b' → P b')
    (hd : ∀ a ∈ l, ∀ b, P b → ∀ b', f a b = ForInStep.done b' → R b')
    (init : β) (h0 : P init) : R (Id.run (forIn l init f)) := by
  induction l generalizing init with
  | nil => simpa using hPR _ h0
  | cons a l ih =>
    rw [List.forIn_cons]
    cases h : f a init with
    | done b' =>
      have := hd a (by simp) init h0 b' h
      exact this
    | yield b' =>
      have hP := hy a (by simp) init h0 b' h
      exact ih (fun a ha => hy a (by simp [ha]))
        (fun a ha => hd a (by simp [ha])) b' hP

private theorem entryStage_forInInv3
    {α β γ : Type} (l : List α) (f : α → β → Id (ForInStep β)) (k : β → Id γ)
    (P R : β → Prop) (G : Id γ → Prop) (hPR : ∀ b, P b → R b) (hRG : ∀ b, R b → G (k b))
    (hy : ∀ a ∈ l, ∀ b, P b → ∀ b', f a b = ForInStep.yield b' → P b')
    (hd : ∀ a ∈ l, ∀ b, P b → ∀ b', f a b = ForInStep.done b' → R b')
    (init : β) (h0 : P init) : G (forIn l init f >>= k) :=
  hRG _ (entryStage_forInInv
    l f P R hPR hy hd init h0)

private abbrev entryStage_Tr :=
  List (List (Option Bool) × (Bool ⊕ Bool))

private abbrev entryStage_OutSt :=
  Option ((Bool ⊕ Option ℕ) ×
    entryStage_Tr) ×
    ℕ × entryStage_Tr

private abbrev entryStage_InSt :=
  Option ((Bool ⊕ Option ℕ) ×
    entryStage_Tr) ×
    ℕ × entryStage_Tr ×
      List (Option Bool)

/-- The entry-stage property of a trace. -/
private def entryStage_good
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (T : List (List (Option Bool) × (Bool ⊕ Bool))) : Prop :=
  ∀ i e, T[i]? = some e →
    e.2 = test
      (idealPath_traceStage (L := L) i e.1)
      e.1

private theorem entryStage_good_append
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (T : List (List (Option Bool) × (Bool ⊕ Bool))) (e : List (Option Bool) × (Bool ⊕ Bool))
    (hT : entryStage_good
      (L := L) test T)
    (he : e.2 = test
      (idealPath_traceStage (L := L)
        T.length e.1) e.1) :
    entryStage_good
      (L := L) test (T ++ [e]) := by
  intro i e' h
  by_cases hi : i < T.length
  · rw [List.getElem?_append_left hi] at h
    exact hT i e' h
  · have hi' : i = T.length := by
      by_contra hne
      rw [List.getElem?_append_right (by omega)] at h
      have h2 : [e][i - T.length]? = none := List.getElem?_eq_none (by simp; omega)
      rw [h2] at h
      cases h
    subst hi'
    rw [List.getElem?_append_right (by omega)] at h
    simp only [tsub_self, List.length_cons, List.length_nil, zero_add,
        Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero, Option.some.injEq] at h
    subst h
    exact he

private theorem entryStage_tagStage
    (L t i : ℕ) :
    idealPath_traceStage (L := L) i
      (exists_differenceFinder_tagFix L t) = i := by
  unfold idealPath_traceStage
  have : (List.range L).any (fun j =>
      decide (2 ≤ j ∧ (exists_differenceFinder_tagFix L t).getD j none = some false)) = false := by
    rw [List.any_eq_false]
    intro j hj
    simp only [decide_eq_true_eq, not_and]
    intro h2
    unfold exists_differenceFinder_tagFix
    simp only [Order.lt_two_iff, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        show ¬ j ≤ 1 by omega, ↓reduceIte, dite_eq_ite]
    split <;> simp
  rw [this]
  simp

private theorem entryStage_setStage
    (L i j : ℕ) (fix : List (Option Bool)) (hfix : fix.length = L) (hj2 : 2 ≤ j) (hjL : j < L) :
    idealPath_traceStage (L := L) i
      (fix.set j (some false)) = i - 1 := by
  unfold idealPath_traceStage
  have : (List.range L).any (fun j' =>
      decide (2 ≤ j' ∧ (fix.set j (some false)).getD j' none = some false)) = true := by
    rw [List.any_eq_true]
    refine ⟨j, by simpa using hjL, ?_⟩
    simp [List.getD_eq_getElem?_getD, hj2, hfix, hjL]
  rw [this]
  simp

private def entryStage_outP
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (b : entryStage_OutSt) :
    Prop :=
  entryStage_good
    (L := L) test b.2.2 ∧ b.2.1 = b.2.2.length ∧ b.1 = none

private def entryStage_outR
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (b : entryStage_OutSt) :
    Prop :=
  entryStage_good
    (L := L) test b.2.2 ∧ ∀ r', b.1 = some r' → r'.2 = b.2.2

private def entryStage_inP
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (b : entryStage_InSt) :
    Prop :=
  entryStage_good
    (L := L) test b.2.2.1 ∧ b.2.1 + 1 = b.2.2.1.length ∧ b.1 = none ∧ b.2.2.2.length = L

private def entryStage_inR
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (b : entryStage_InSt) :
    Prop :=
  entryStage_good
    (L := L) test b.2.2.1 ∧ ∀ r', b.1 = some r' → r'.2 = b.2.2.1

private theorem entryStage_good_trace
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    entryStage_good
      (L := L) test (exists_differenceFinder_searchTrace (L := L) test).2 := by
  classical
  unfold exists_differenceFinder_searchTrace
  dsimp only
  refine entryStage_forInInv3
    (β := entryStage_OutSt)
    _ _ _
    (entryStage_outP
      (L := L) test)
    (entryStage_outR
      (L := L) test)
    (fun (Y : Id ((Bool ⊕ Option ℕ) ×
        entryStage_Tr)) =>
      entryStage_good
      (L := L) test (Id.run Y).2)
    ?_ ?_ ?_ ?_ _ ?_
  · rintro ⟨r, s, T⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    intro r' h
    have h3' : r = none := h3
    subst h3'
    cases h
  · rintro ⟨r, s, T⟩ ⟨h1, h2⟩
    cases r with
    | none => exact h1
    | some r0 =>
      have h3 := h2 r0 rfl
      change entryStage_good
        (L := L) test r0.2
      rw [h3]
      exact h1
  · intro t ht b hb b' hb'
    rcases b with ⟨r, s, T⟩
    unfold entryStage_outP
      at hb
    obtain ⟨hg, hs, hr⟩ := hb
    replace hs : s = T.length := hs
    replace hr : r = none := hr
    subst hr
    subst hs
    dsimp only at hg hb'
    rcases hans : test T.length (exists_differenceFinder_tagFix L t) with c | d
    · simp [hans] at hb'
    · cases d
      · simp only [hans] at hb'
        injection hb' with hb''
        subst hb''
        unfold entryStage_outP
        refine ⟨?_, by simp, rfl⟩
        refine entryStage_good_append
          test T _ hg ?_
        rw [entryStage_tagStage]
        exact hans.symm
      · exfalso
        simp only [hans] at hb'
        revert hb'
        refine entryStage_forInInv3
          (β := entryStage_InSt)
          _ _ _ (fun _ => True) (fun _ => True) (fun Y => Y = ForInStep.yield b' → False)
          (fun _ _ => trivial) ?_ ?_ ?_ _ trivial
        · rintro ⟨r, s, T', fix⟩ _ h
          cases r <;> simp at h
        · intros; trivial
        · intros; trivial
  · intro t ht b hb b' hb'
    rcases b with ⟨r, s, T⟩
    unfold entryStage_outP
      at hb
    obtain ⟨hg, hs, hr⟩ := hb
    replace hs : s = T.length := hs
    replace hr : r = none := hr
    subst hr
    subst hs
    dsimp only at hg hb'
    rcases hans : test T.length (exists_differenceFinder_tagFix L t) with c | d
    · simp only [hans] at hb'
      injection hb' with hb''
      subst hb''
      unfold entryStage_outR
      refine ⟨?_, ?_⟩
      · refine entryStage_good_append
          test T _ hg ?_
        rw [entryStage_tagStage]
        exact hans.symm
      · intro r' h
        cases h
        rfl
    · cases d
      · simp [hans] at hb'
      · simp only [hans] at hb'
        revert hb'
        refine entryStage_forInInv3
          (β := entryStage_InSt)
          _ _ _
          (entryStage_inP
            (L := L) test)
          (entryStage_inR
            (L := L) test)
          (fun Y => Y = ForInStep.done b' →
            entryStage_outR
              (L := L) test b')
          ?_ ?_ ?_ ?_ _ ?_
        · rintro ⟨r, s, T', fix⟩ ⟨h1, h2, h3, h4⟩
          refine ⟨h1, ?_⟩
          intro r' h
          have h3' : r = none := h3
          subst h3'
          cases h
        · rintro ⟨r, s, T', fix⟩ ⟨h1, h2⟩ h
          cases r with
          | none =>
            injection h with h'
            subst h'
            exact ⟨h1, fun r' h => by cases h; rfl⟩
          | some r0 =>
            injection h with h'
            subst h'
            exact ⟨h1, fun r' hh => by cases hh; exact h2 r0 rfl⟩
        · intro j hj b hb b' hb'
          rcases b with ⟨r, s, T', fix⟩
          unfold entryStage_inP
            at hb
          obtain ⟨hg', hs, hr, hfix⟩ := hb
          replace hr : r = none := hr
          subst hr
          simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hj
          obtain ⟨hjL, hj2⟩ := hj
          dsimp only at hg' hs hfix hb'
          rcases hans' : test s (fix.set j (some false)) with c | d
          · simp [hans'] at hb'
          · simp only [hans'] at hb'
            injection hb' with hb''
            subst hb''
            unfold entryStage_inP
            refine ⟨?_, ?_, rfl, ?_⟩
            · refine entryStage_good_append
                test T' _ hg' ?_
              change Sum.inr d = test
                (idealPath_traceStage (L := L)
                  T'.length (fix.set j (some false))) (fix.set j (some false))
              rw [entryStage_setStage
                L T'.length j fix hfix hj2 hjL]
              have hsub : T'.length - 1 = s := by omega
              rw [hsub]
              exact hans'.symm
            · change s + 1 + 1 = (T' ++ _).length
              simp only [List.length_append, List.length_singleton]
              omega
            · simp [hfix]
        · intro j hj b hb b' hb'
          rcases b with ⟨r, s, T', fix⟩
          unfold entryStage_inP
            at hb
          obtain ⟨hg', hs, hr, hfix⟩ := hb
          replace hr : r = none := hr
          subst hr
          simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hj
          obtain ⟨hjL, hj2⟩ := hj
          dsimp only at hg' hs hfix hb'
          rcases hans' : test s (fix.set j (some false)) with c | d
          · simp only [hans'] at hb'
            injection hb' with hb''
            subst hb''
            unfold entryStage_inR
            refine ⟨?_, fun r' h => by cases h; rfl⟩
            refine entryStage_good_append
              test T' _ hg' ?_
            change Sum.inl c = test
              (idealPath_traceStage (L := L)
                T'.length (fix.set j (some false))) (fix.set j (some false))
            rw [entryStage_setStage
              L T'.length j fix hfix hj2 hjL]
            have hsub : T'.length - 1 = s := by omega
            rw [hsub]
            exact hans'.symm
          · simp [hans'] at hb'
        · unfold entryStage_inP
          refine ⟨?_, ?_, rfl, ?_⟩
          · refine entryStage_good_append
              test T _ hg ?_
            rw [entryStage_tagStage]
            exact hans.symm
          · change List.length T + 1 = (T ++ _).length
            simp
          · simp [exists_differenceFinder_tagFix]
  · unfold entryStage_outP
    refine ⟨?_, rfl, rfl⟩
    intro i e h
    simp at h

/-- Lemma used in the proof of
`idealPath_firstBad`: the answer stored at
trace index `i` was queried at the stage recovered from its tag or coordinate subcube. -/
private theorem firstBad_entryStage
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i : ℕ) (e : List (Option Bool) × (Bool ⊕ Bool))
    (hentry : ((exists_differenceFinder_searchTrace (L := L) test).2)[i]? = some e) :
    e.2 = test
      (idealPath_traceStage (L := L) i e.1)
      e.1 :=
  entryStage_good_trace
    test i e hentry

/-- Trace shape predicate for the proof of `firstBad_queryShape`. -/
private def queryShape_Shape
    (L : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))) : Prop :=
  ∀ (i : ℕ) (fix : List (Option Bool)) (answer : Bool ⊕ Bool), tr[i]? = some (fix, answer) →
    (∃ t, fix = exists_differenceFinder_tagFix L t) ∨
      ∃ (k t j : ℕ), k < i ∧ tr[k]? = some (exists_differenceFinder_tagFix L t, Sum.inr true) ∧
        2 ≤ j ∧ j < L ∧ fix.getD j none = some false

private theorem queryShape_shape_append
    {L : ℕ} (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
    (e : List (Option Bool) × (Bool ⊕ Bool))
    (hs : queryShape_Shape L tr)
    (he : (∃ t, e.1 = exists_differenceFinder_tagFix L t) ∨
      ∃ k t j, k < tr.length ∧ tr[k]? = some (exists_differenceFinder_tagFix L t, Sum.inr true) ∧
        2 ≤ j ∧ j < L ∧ e.1.getD j none = some false) :
    queryShape_Shape L
      (tr ++ [e]) := by
  intro i fix answer h
  by_cases hi : i < tr.length
  · rw [List.getElem?_append_left hi] at h
    rcases hs i fix answer h with h1 | ⟨k, t, j, hk, hkt, hj2, hjL, hf⟩
    · exact Or.inl h1
    · refine Or.inr ⟨k, t, j, hk, ?_, hj2, hjL, hf⟩
      rw [List.getElem?_append_left (by omega)]
      exact hkt
  · have hlen : i < (tr ++ [e]).length := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hieq : i = tr.length := by omega
    subst hieq
    rw [List.getElem?_append_right (le_refl _)] at h
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
    have he1 : e.1 = fix := by rw [h]
    rcases he with h1 | ⟨k, t, j, hk, hkt, hj2, hjL, hf⟩
    · exact Or.inl (by rw [← he1]; exact h1)
    · refine Or.inr ⟨k, t, j, hk, ?_, hj2, hjL, by rw [← he1]; exact hf⟩
      rw [List.getElem?_append_left hk]
      exact hkt

private theorem queryShape_inner
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (k t : ℕ)
    (l : List ℕ) (hl : ∀ j ∈ l, 2 ≤ j ∧ j < L)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (h0 : s0.1 = none)
    (hs : queryShape_Shape L s0.2.2.1)
    (hk : s0.2.2.1[k]? = some (exists_differenceFinder_tagFix L t, Sum.inr true))
    (hlen : s0.2.2.2.length = L) :
    let S := allTagsTrace_innerLoop test l s0
    queryShape_Shape L S.2.2.1 ∧
      S.2.2.1[k]? = some (exists_differenceFinder_tagFix L t, Sum.inr true) ∧
      (∀ r tr, S.1 = some (r, tr) → tr = S.2.2.1) := by
  classical
  induction l generalizing s0 with
  | nil =>
      simp only [allTagsTrace_innerLoop,
        List.forIn_nil, Id.run]
      refine ⟨hs, hk, ?_⟩
      intro r tr h
      change s0.1 = some (r, tr) at h
      rw [h0] at h
      simp at h
  | cons j l ih =>
      have hj := hl j (by simp)
      have hl' : ∀ j' ∈ l, 2 ≤ j' ∧ j' < L := fun j' hj' => hl j' (by simp [hj'])
      have hnew : (∃ t', (s0.2.2.2.set j (some false)) = exists_differenceFinder_tagFix L t') ∨
          ∃ k' t' j', k' < s0.2.2.1.length ∧
            s0.2.2.1[k']? = some (exists_differenceFinder_tagFix L t', Sum.inr true) ∧
            2 ≤ j' ∧ j' < L ∧ (s0.2.2.2.set j (some false)).getD j' none = some false := by
        refine Or.inr ⟨k, t, j, (List.getElem?_eq_some_iff.mp hk).1, hk, hj.1, hj.2, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        rfl
      have hs' := queryShape_shape_append
        s0.2.2.1 (s0.2.2.2.set j (some false), test s0.2.1 (s0.2.2.2.set j (some false))) hs hnew
      have hk' : (s0.2.2.1 ++ [(s0.2.2.2.set j (some false),
          test s0.2.1 (s0.2.2.2.set j (some false)))])[k]? =
          some (exists_differenceFinder_tagFix L t, Sum.inr true) := by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
        exact hk
      unfold allTagsTrace_innerLoop
      simp only [List.forIn_cons, Id.run_bind]
      rcases hanswer : test s0.2.1 (s0.2.2.2.set j (some false)) with b | d
      · simp only [hanswer, Id.run_pure] at hs' hk' ⊢
        refine ⟨hs', hk', ?_⟩
        intro r tr h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp only [hanswer, Id.run_pure] at hs' hk' ⊢
        exact ih (s0 := (none, s0.2.1 + 1,
          s0.2.2.1 ++ [(s0.2.2.2.set j (some false), Sum.inr d)],
          s0.2.2.2.set j (some (!d)))) hl' rfl hs' hk' (by simpa using hlen)

private theorem queryShape_searchTraceShape
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    queryShape_Shape L
      ((exists_differenceFinder_searchTrace (L := L) test).2) := by
  classical
  let State : Type := Option ((Bool ⊕ Option ℕ) ×
      List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))
  let Active : State → Prop := fun s =>
    s.1 = none ∧
      queryShape_Shape
        L s.2.2
  let Done : State → Prop := fun s =>
    s.1 ≠ none ∧ ∀ r tr, s.1 = some (r, tr) →
      queryShape_Shape
        L tr
  have hshape_tag : ∀ (tr : List (List (Option Bool) × (Bool ⊕ Bool))) (t : ℕ) (a : Bool ⊕ Bool),
      queryShape_Shape L tr →
      queryShape_Shape L
        (tr ++ [(exists_differenceFinder_tagFix L t, a)]) := by
    intro tr t a htr
    exact queryShape_shape_append
      tr _ htr (Or.inl ⟨t, rfl⟩)
  unfold exists_differenceFinder_searchTrace
  dsimp only [Id.run]
  generalize hS : forIn (m := Id)
    (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0]) _ _ = S
  have hInv : Active S ∨ Done S := by
    rw [← hS]
    apply firstBad_activeForIn
    · intro t s hs
      rcases hs with ⟨hsnone, htrace⟩
      rcases hanswer : test s.2.1 (exists_differenceFinder_tagFix L t) with b | d
      · simp only [Id.run_pure]
        dsimp only [Done]
        refine ⟨by simp, ?_⟩
        intro r tr h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hshape_tag _ _ _ htrace
      · cases d with
        | false =>
            simp only [Id.run_pure]
            dsimp only [Active]
            exact ⟨rfl, hshape_tag _ _ _ htrace⟩
        | true =>
            simp only [Id.run_bind]
            simp only [← allTagsTrace_innerLoop.eq_1]
            generalize hT : allTagsTrace_innerLoop
              test ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
              (none, s.2.1,
                s.2.2 ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
                exists_differenceFinder_tagFix L t) = T
            have hTinv :=
              queryShape_inner
                test s.2.2.length t ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
                (by
                  intro j hj
                  simp only [List.mem_filter, List.mem_reverse, List.mem_range,
                    decide_eq_true_eq] at hj
                  exact ⟨hj.2, hj.1⟩)
                (none, s.2.1,
                  s.2.2 ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
                  exists_differenceFinder_tagFix L t)
                rfl
                (hshape_tag _ _ _ htrace)
                (by simp)
                (by simp [exists_differenceFinder_tagFix])
            have hTinv' :
                queryShape_Shape
                    L T.2.2.1 ∧
                  T.2.2.1[s.2.2.length]? =
                    some (exists_differenceFinder_tagFix L t, Sum.inr true) ∧
                  (∀ r tr, T.1 = some (r, tr) → tr = T.2.2.1) := by
              simpa only [hT] using hTinv
            obtain ⟨o, n, trace, fix⟩ := T
            obtain ⟨hshape, _, hres⟩ := hTinv'
            cases o with
            | none =>
                simp only [Id.run_pure]
                dsimp only [Done]
                refine ⟨by simp, ?_⟩
                intro r tr h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact hshape
            | some p =>
                obtain ⟨r, trace'⟩ := p
                have htraceEq := hres r trace' rfl
                simp only [Id.run_pure]
                dsimp only [Done]
                refine ⟨by simp, ?_⟩
                intro r' tr h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, htrace'⟩
                rw [← htrace']
                rw [htraceEq]
                exact hshape
    · exact ⟨rfl, by
        intro i fix answer h
        simp at h⟩
  obtain ⟨o, n, trace⟩ := S
  cases o with
  | none =>
      rcases hInv with ⟨_, hall⟩ | hdone
      · exact hall
      · exact False.elim (hdone.1 rfl)
  | some p =>
      obtain ⟨r, resultTrace⟩ := p
      rcases hInv with hactive | hdone
      · have hnone := hactive.1
        simp at hnone
      · exact hdone.2 r resultTrace rfl

/-- Lemma used in the proof of
`idealPath_firstBad`: every trace query is
either one of the four tag subcubes or a coordinate query after a successful tag query. -/
private theorem firstBad_queryShape
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i : ℕ) (fix : List (Option Bool)) (answer : Bool ⊕ Bool)
    (hentry : ((exists_differenceFinder_searchTrace (L := L) test).2)[i]? =
      some (fix, answer)) :
    (∃ t, fix = exists_differenceFinder_tagFix L t) ∨
      ∃ k t j, k < i ∧
        ((exists_differenceFinder_searchTrace (L := L) test).2)[k]? =
          some (exists_differenceFinder_tagFix L t, .inr true) ∧
        2 ≤ j ∧ j < L ∧ fix.getD j none = some false :=
  queryShape_searchTraceShape
    (L := L) test i fix answer hentry

/-- Lemma used in the proof of `tagPosition_noEarlierSuccess`: the trace shape
"after a successful answer, every later entry has a false coordinate `j` with `2 ≤ j < L`". -/
private def noEarlierSuccess_Shape
    (L : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))) : Prop :=
  ∀ (i : ℕ) (e : List (Option Bool) × (Bool ⊕ Bool)), tr[i]? = some e → e.2 = .inr true →
    ∀ (k : ℕ) (e' : List (Option Bool) × (Bool ⊕ Bool)), i < k → tr[k]? = some e' →
      ∃ j, 2 ≤ j ∧ j < L ∧ e'.1.getD j none = some false

private theorem noEarlierSuccess_shape_append_tag
    {L : ℕ} (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
    (e : List (Option Bool) × (Bool ⊕ Bool))
    (hall : ∀ x ∈ tr, x.2 = .inr false) :
    noEarlierSuccess_Shape L (tr ++ [e]) := by
  intro i e1 h1 h1t k e' hik hk
  have hklen := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_cons, List.length_nil] at hklen
  have hi : i < tr.length := by omega
  rw [List.getElem?_append_left hi] at h1
  have := hall e1 (List.mem_of_getElem? h1)
  rw [this] at h1t
  simp at h1t

private theorem noEarlierSuccess_shape_append_coord
    {L : ℕ} (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
    (e : List (Option Bool) × (Bool ⊕ Bool))
    (hs : noEarlierSuccess_Shape L tr)
    (he : ∃ j, 2 ≤ j ∧ j < L ∧ e.1.getD j none = some false) :
    noEarlierSuccess_Shape L (tr ++ [e]) := by
  intro i e1 h1 h1t k e' hik hk
  have hklen := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_cons, List.length_nil] at hklen
  by_cases hk' : k < tr.length
  · rw [List.getElem?_append_left hk'] at hk
    rw [List.getElem?_append_left (by omega)] at h1
    exact hs i e1 h1 h1t k e' hik hk
  · have hkeq : k = tr.length := by omega
    subst hkeq
    rw [List.getElem?_append_right (le_refl _)] at hk
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
    rw [← hk]
    exact he

private theorem noEarlierSuccess_inner
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (l : List ℕ) (hl : ∀ j ∈ l, 2 ≤ j ∧ j < L)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (h0 : s0.1 = none)
    (hs : noEarlierSuccess_Shape L s0.2.2.1)
    (hlen : s0.2.2.2.length = L) :
    let S := allTagsTrace_innerLoop test l s0
    noEarlierSuccess_Shape L S.2.2.1 ∧
      (∀ r tr, S.1 = some (r, tr) → tr = S.2.2.1) := by
  classical
  induction l generalizing s0 with
  | nil =>
      simp only [allTagsTrace_innerLoop,
        List.forIn_nil, Id.run]
      refine ⟨hs, ?_⟩
      intro r tr h
      change s0.1 = some (r, tr) at h
      rw [h0] at h
      simp at h
  | cons j l ih =>
      have hj := hl j (by simp)
      have hl' : ∀ j' ∈ l, 2 ≤ j' ∧ j' < L := fun j' hj' => hl j' (by simp [hj'])
      have hnew : ∃ j', 2 ≤ j' ∧ j' < L ∧
          (s0.2.2.2.set j (some false)).getD j' none = some false := by
        refine ⟨j, hj.1, hj.2, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        rfl
      have hs' := noEarlierSuccess_shape_append_coord
        s0.2.2.1 (s0.2.2.2.set j (some false), test s0.2.1 (s0.2.2.2.set j (some false))) hs hnew
      unfold allTagsTrace_innerLoop
      simp only [List.forIn_cons, Id.run_bind]
      rcases hanswer : test s0.2.1 (s0.2.2.2.set j (some false)) with b | d
      · simp only [hanswer, Id.run_pure] at hs' ⊢
        refine ⟨hs', ?_⟩
        intro r tr h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp only [hanswer, Id.run_pure] at hs' ⊢
        exact ih (s0 := (none, s0.2.1 + 1,
          s0.2.2.1 ++ [(s0.2.2.2.set j (some false), Sum.inr d)],
          s0.2.2.2.set j (some (!d)))) hl' rfl hs' (by simpa using hlen)

private theorem noEarlierSuccess_searchTraceShape
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    noEarlierSuccess_Shape L ((exists_differenceFinder_searchTrace (L := L) test).2) := by
  classical
  let State : Type := Option ((Bool ⊕ Option ℕ) ×
      List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))
  let Active : State → Prop := fun s =>
    s.1 = none ∧ ∀ x ∈ s.2.2, x.2 = .inr false
  let Done : State → Prop := fun s =>
    s.1 ≠ none ∧ ∀ r tr, s.1 = some (r, tr) →
      noEarlierSuccess_Shape L tr
  unfold exists_differenceFinder_searchTrace
  dsimp only [Id.run]
  generalize hS : forIn (m := Id)
    (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0]) _ _ = S
  have hInv : Active S ∨ Done S := by
    rw [← hS]
    apply firstBad_activeForIn
    · intro t s hs
      rcases hs with ⟨hsnone, htrace⟩
      rcases hanswer : test s.2.1 (exists_differenceFinder_tagFix L t) with b | d
      · simp only [Id.run_pure]
        dsimp only [Done]
        refine ⟨by simp, ?_⟩
        intro r tr h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact noEarlierSuccess_shape_append_tag _ _ htrace
      · cases d with
        | false =>
            simp only [Id.run_pure]
            dsimp only [Active]
            refine ⟨rfl, ?_⟩
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact htrace x hx
            · rfl
        | true =>
            simp only [Id.run_bind]
            simp only [← allTagsTrace_innerLoop.eq_1]
            generalize hT : allTagsTrace_innerLoop
              test ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
              (none, s.2.1,
                s.2.2 ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
                exists_differenceFinder_tagFix L t) = T
            have hTinv :=
              noEarlierSuccess_inner
                test ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
                (by
                  intro j hj
                  simp only [List.mem_filter, List.mem_reverse, List.mem_range,
                    decide_eq_true_eq] at hj
                  exact ⟨hj.2, hj.1⟩)
                (none, s.2.1,
                  s.2.2 ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
                  exists_differenceFinder_tagFix L t)
                rfl
                (noEarlierSuccess_shape_append_tag _ _ htrace)
                (by simp [exists_differenceFinder_tagFix])
            have hTinv' :
                noEarlierSuccess_Shape L T.2.2.1 ∧
                  (∀ r tr, T.1 = some (r, tr) → tr = T.2.2.1) := by
              simpa only [hT] using hTinv
            obtain ⟨o, n, trace, fix⟩ := T
            obtain ⟨hshape, hres⟩ := hTinv'
            cases o with
            | none =>
                simp only [Id.run_pure]
                dsimp only [Done]
                refine ⟨by simp, ?_⟩
                intro r tr h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact hshape
            | some p =>
                obtain ⟨r, trace'⟩ := p
                have htraceEq := hres r trace' rfl
                simp only [Id.run_pure]
                dsimp only [Done]
                refine ⟨by simp, ?_⟩
                intro r' tr h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, htrace'⟩
                rw [← htrace']
                rw [htraceEq]
                exact hshape
    · exact ⟨rfl, by
        intro x hx
        simp at hx⟩
  obtain ⟨o, n, trace⟩ := S
  cases o with
  | none =>
      rcases hInv with ⟨_, hall⟩ | hdone
      · have key : noEarlierSuccess_Shape L trace := by
          intro i e1 h1 h1t k e' hik hk
          have := hall e1 (List.mem_of_getElem? h1)
          rw [this] at h1t
          simp at h1t
        exact key
      · exact False.elim (hdone.1 rfl)
  | some p =>
      obtain ⟨r, resultTrace⟩ := p
      rcases hInv with hactive | hdone
      · have hnone := hactive.1
        simp at hnone
      · exact hdone.2 r resultTrace rfl

/-
The two steps below separate locating the successful outer iteration from unfolding the loop at
that iteration. -/
/-- Lemma used in the proof of
`outerLoopSuccess_tagPosition`:
after a successful tag answer, the remaining trace entries come from coordinate queries, so none
can be another tag answer. -/
private theorem tagPosition_noEarlierSuccess
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k u : ℕ)
    (htrue : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L u, .inr true)) :
    ∀ i, i < k → ∀ e,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? = some e →
        e.2 ≠ .inr true := by
  intro i hik e hget he
  obtain ⟨j, hj2, hjL, hj⟩ :=
    noEarlierSuccess_searchTraceShape
      (L := L) actual i e hget he k _ hik htrue
  have h1j : 1 < j := by omega
  have h2 : (exists_differenceFinder_tagFix L u).getD j none = none := by
    simp [exists_differenceFinder_tagFix, List.getD_eq_getElem?_getD, hjL, h1j]
  have hj' : (exists_differenceFinder_tagFix L u).getD j none = some false := hj
  rw [h2] at hj'
  simp at hj'

/-- The final trace of an outer-loop state: the stored result trace if the loop stopped early,
otherwise the running trace. -/
private def outerPrefix_fin
    (O : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) :
    List (List (Option Bool) × (Bool ⊕ Bool)) :=
  match O.1 with
  | none => O.2.2
  | some p => p.2

private theorem outerPrefix_forInCons
    {S : Type} (step : ℕ → S → Id (ForInStep S)) (a : ℕ) (l : List ℕ) (s : S) :
    forIn (m := Id) (a :: l) s step =
      match (step a s).run with
      | .done s' => s'
      | .yield s' => forIn (m := Id) l s' step := by
  rw [List.forIn_cons]
  rfl

/-- Lemma used in the proof of
`tagPosition_outerPrefix`:
an outer loop whose step function behaves like the search loop only appends to the trace. -/
private theorem outerPrefix_ext
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (step : ℕ → (Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) →
      Id (ForInStep (Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)))))
    (hinl : ∀ t n tr b, test n (exists_differenceFinder_tagFix L t) = .inl b →
      ∃ s', (step t (none, n, tr)).run = ForInStep.done s' ∧
        outerPrefix_fin
          s' = tr ++ [(exists_differenceFinder_tagFix L t, .inl b)])
    (hfalse : ∀ t n tr, test n (exists_differenceFinder_tagFix L t) = .inr false →
      (step t (none, n, tr)).run =
        ForInStep.yield (none, n + 1, tr ++ [(exists_differenceFinder_tagFix L t, .inr false)]))
    (htrue : ∀ t n tr, test n (exists_differenceFinder_tagFix L t) = .inr true →
      ∃ s' extra, (step t (none, n, tr)).run = ForInStep.done s' ∧
        outerPrefix_fin
          s' = tr ++ (exists_differenceFinder_tagFix L t, .inr true) :: extra) :
    ∀ (l : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))),
      ∃ extra,
        outerPrefix_fin
          (forIn (m := Id) l (none, n, tr) step) = tr ++ extra := by
  intro l
  induction l with
  | nil =>
      intro n tr
      exact ⟨[], by rw [List.append_nil]; rfl⟩
  | cons a l ih =>
      intro n tr
      rw [outerPrefix_forInCons]
      rcases hans : test n (exists_differenceFinder_tagFix L a) with b | d
      · obtain ⟨s', hs', hfin⟩ := hinl a n tr b hans
        rw [hs']
        exact ⟨_, hfin⟩
      · cases d with
        | false =>
            rw [hfalse a n tr hans]
            obtain ⟨extra, hextra⟩ := ih (n + 1)
              (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)])
            exact ⟨(exists_differenceFinder_tagFix L a, Sum.inr false) :: extra, by
              simpa [List.append_assoc] using hextra⟩
        | true =>
            obtain ⟨s', extra, hs', hfin⟩ := htrue a n tr hans
            rw [hs']
            exact ⟨_, hfin⟩

/-- Lemma used in the proof of
`tagPosition_outerPrefix`:
induction on the tag list: a trace entry preceded only by false answers is the entry of the
matching loop iteration. -/
private theorem outerPrefix_replay
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (step : ℕ → (Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) →
      Id (ForInStep (Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)))))
    (hinl : ∀ t n tr b, test n (exists_differenceFinder_tagFix L t) = .inl b →
      ∃ s', (step t (none, n, tr)).run = ForInStep.done s' ∧
        outerPrefix_fin
          s' = tr ++ [(exists_differenceFinder_tagFix L t, .inl b)])
    (hfalse : ∀ t n tr, test n (exists_differenceFinder_tagFix L t) = .inr false →
      (step t (none, n, tr)).run =
        ForInStep.yield (none, n + 1, tr ++ [(exists_differenceFinder_tagFix L t, .inr false)]))
    (htrue : ∀ t n tr, test n (exists_differenceFinder_tagFix L t) = .inr true →
      ∃ s' extra, (step t (none, n, tr)).run = ForInStep.done s' ∧
        outerPrefix_fin
          s' = tr ++ (exists_differenceFinder_tagFix L t, .inr true) :: extra) :
    ∀ (l : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))) (m : ℕ)
      (e : List (Option Bool) × (Bool ⊕ Bool)),
      (outerPrefix_fin
        (forIn (m := Id) l (none, n, tr) step))[tr.length + m]? = some e →
      (∀ j, j < m → ∀ e',
        (outerPrefix_fin
          (forIn (m := Id) l (none, n, tr) step))[tr.length + j]? = some e' →
          e'.2 = .inr false) →
      (∃ u, l[m]? = some u ∧ e.1 = exists_differenceFinder_tagFix L u) ∧
        ∀ j, j < m → ∃ v, l[j]? = some v ∧
          (outerPrefix_fin
            (forIn (m := Id) l (none, n, tr) step))[tr.length + j]? =
            some (exists_differenceFinder_tagFix L v, .inr false) := by
  intro l
  induction l with
  | nil =>
      intro n tr m e hent _
      change tr[tr.length + m]? = some e at hent
      rw [List.getElem?_eq_none (by omega)] at hent
      cases hent
  | cons a l ih =>
      intro n tr m e hent hprior
      rw [outerPrefix_forInCons] at hent hprior ⊢
      rcases hans : test n (exists_differenceFinder_tagFix L a) with b | d
      · obtain ⟨s', hs', hfin⟩ := hinl a n tr b hans
        rw [hs', hfin] at hent
        rw [hs', hfin] at hprior
        rw [hs', hfin]
        cases m with
        | zero =>
            refine ⟨⟨a, by simp, ?_⟩, by intro j hj; omega⟩
            simp only [add_zero, List.length_append, List.length_cons, List.length_nil,
                zero_add, lt_add_iff_pos_right, Order.lt_one_iff, getElem?_pos, Std.le_refl,
                List.getElem_append_right, tsub_self, List.getElem_cons_zero,
                Option.some.injEq] at hent
            rw [← hent]
        | succ m =>
            simp at hent
      · cases d with
        | false =>
            have hrun := hfalse a n tr hans
            rw [hrun] at hent hprior ⊢
            simp only at hent hprior ⊢
            obtain ⟨extra, hextra⟩ :=
              outerPrefix_ext
                test step hinl hfalse htrue l (n + 1)
                (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)])
            have hhead :
                (outerPrefix_fin
                  (forIn (m := Id) l (none, n + 1,
                    tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) step))[
                      tr.length]? =
                some (exists_differenceFinder_tagFix L a, Sum.inr false) := by
              rw [hextra, List.append_assoc]
              rw [List.getElem?_append_right (Nat.le_refl _)]
              simp
            cases m with
            | zero =>
                refine ⟨⟨a, by simp, ?_⟩, by intro j hj; omega⟩
                simp only [Nat.add_zero] at hent
                rw [hhead] at hent
                rw [← Option.some.inj hent]
            | succ m =>
                have hent' :
                    (outerPrefix_fin
                      (forIn (m := Id) l (none, n + 1,
                        tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) step))[
                      (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]).length + m]? =
                      some e := by
                  rw [List.length_append, List.length_singleton]
                  simpa [Nat.add_assoc, Nat.add_comm 1 m] using hent
                have hprior' : ∀ j, j < m → ∀ e',
                    (outerPrefix_fin
                      (forIn (m := Id) l (none, n + 1,
                        tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) step))[
                      (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]).length + j]? =
                      some e' → e'.2 = .inr false := by
                  intro j hj e' he'
                  apply hprior (j + 1) (by omega) e'
                  rw [List.length_append, List.length_singleton] at he'
                  simpa [Nat.add_assoc, Nat.add_comm 1 j] using he'
                obtain ⟨⟨u, hu, hu'⟩, hrest⟩ := ih (n + 1)
                  (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) m e hent' hprior'
                refine ⟨⟨u, by simpa using hu, hu'⟩, ?_⟩
                intro j hj
                cases j with
                | zero =>
                    refine ⟨a, by simp, ?_⟩
                    simpa using hhead
                | succ j =>
                    obtain ⟨v, hv, hv'⟩ := hrest j (by omega)
                    refine ⟨v, by simpa using hv, ?_⟩
                    rw [List.length_append, List.length_singleton] at hv'
                    simpa [Nat.add_assoc, Nat.add_comm 1 j] using hv'
        | true =>
            obtain ⟨s', extra, hs', hfin⟩ := htrue a n tr hans
            rw [hs', hfin] at hent hprior ⊢
            cases m with
            | zero =>
                refine ⟨⟨a, by simp, ?_⟩, by intro j hj; omega⟩
                simp only [add_zero, List.length_append, List.length_cons,
                    lt_add_iff_pos_right, Order.lt_add_one_iff, zero_le, getElem?_pos,
                    Std.le_refl, List.getElem_append_right, tsub_self, List.getElem_cons_zero,
                    Option.some.injEq] at hent
                rw [← hent]
            | succ m =>
                exfalso
                have h0 := hprior 0 (by omega) (exists_differenceFinder_tagFix L a, .inr true)
                  (by simp)
                simp at h0

private theorem outerPrefix_innerDone
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    ∀ (l : List ℕ)
      (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
      s0.1 = none → ∀ r trp,
        (allTagsTrace_innerLoop test l s0).1 =
          some (r, trp) →
        trp = (allTagsTrace_innerLoop test l s0).2.2.1 := by
  intro l
  induction l with
  | nil =>
      intro s0 h0 r trp h
      simp [allTagsTrace_innerLoop, h0] at h
  | cons a l ih =>
      intro s0 h0 r trp h
      unfold allTagsTrace_innerLoop at h ih ⊢
      simp only [List.forIn_cons, Id.run_bind] at h ⊢
      cases hans : test s0.2.1 (s0.2.2.2.set a (some false)) with
      | inl b =>
          simp only [hans, Id.run_pure] at h ⊢
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.2.symm
      | inr d =>
          simp only [hans, Id.run_pure] at h ⊢
          exact ih _ rfl r trp h

private theorem outerPrefix_outerEq
    (l : List ℕ) (step : ℕ → (Option ((Bool ⊕ Option ℕ) ×
      List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) → Id (ForInStep (Option ((Bool ⊕ Option ℕ) ×
      List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))))) :
    ((do
      let __s ← forIn (m := Id) l (none, 0, []) step
      match __s.1 with
      | some r => pure r
      | none => pure (Sum.inr none, __s.2.2) :
        Id ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))))).2 =
    outerPrefix_fin
      (forIn (m := Id) l (none, 0, []) step) := by
  obtain ⟨o, n, tr⟩ := forIn (m := Id) l (none, 0, []) step
  cases o <;> rfl

private def outerPrefix_stepFn
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool) (t : ℕ)
    (__s : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool))) :
    Id (ForInStep (Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)))) :=
  match actual __s.2.1 (exists_differenceFinder_tagFix L t) with
  | Sum.inl b =>
    pure
      (ForInStep.done
        (some
            (Sum.inl b,
              __s.2.2 ++
                [(exists_differenceFinder_tagFix L t,
                    actual __s.2.1 (exists_differenceFinder_tagFix L t))]),
          __s.2.1,
          __s.2.2 ++
            [(exists_differenceFinder_tagFix L t,
              actual __s.2.1 (exists_differenceFinder_tagFix L t))]))
  | Sum.inr false =>
    pure
      (ForInStep.yield
        (none, __s.2.1 + 1,
          __s.2.2 ++
            [(exists_differenceFinder_tagFix L t,
              actual __s.2.1 (exists_differenceFinder_tagFix L t))]))
  | Sum.inr true =>
    do
    let __s ←
      forIn (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
        (none, __s.2.1,
          __s.2.2 ++
            [(exists_differenceFinder_tagFix L t,
              actual __s.2.1 (exists_differenceFinder_tagFix L t))],
          exists_differenceFinder_tagFix L t)
        fun j __s =>
          match actual __s.2.1 (__s.2.2.2.set j (some false)) with
          | Sum.inl b =>
            pure
              (ForInStep.done
                (some
                    (Sum.inl b,
                      __s.2.2.1 ++
                        [(__s.2.2.2.set j (some false),
                          actual __s.2.1 (__s.2.2.2.set j (some false)))]),
                  __s.2.1,
                  __s.2.2.1 ++
                    [(__s.2.2.2.set j (some false), actual __s.2.1 (__s.2.2.2.set j (some false)))],
                  __s.2.2.2))
          | Sum.inr d =>
            pure
              (ForInStep.yield
                (none, __s.2.1 + 1,
                  __s.2.2.1 ++
                    [(__s.2.2.2.set j (some false), actual __s.2.1 (__s.2.2.2.set j (some false)))],
                  __s.2.2.2.set j (some !d)))
    match __s.1 with
    | some r => pure (ForInStep.done (some r, __s.2.1, __s.2.2.1))
    | none =>
      pure
        (ForInStep.done
          (some (Sum.inr (some (Nat.ofBits fun j : Fin L => __s.2.2.2.getD (↑j) none == some true)),
            __s.2.2.1), __s.2.1, __s.2.2.1))

/-- Lemma used in the proof of
`tagPosition_outerPrefix`:
the trace of `exists_differenceFinder_searchTrace` is the final trace (`..._fin`) of the outer
`forIn` over the filtered tag list `[1, 2, 3, 0].filter (· < 2 ^ L)` from the state
`(none, 0, [])`, whose step function `..._stepFn` is a verbatim copy of the loop body of
`exists_differenceFinder_searchTrace`. Proof: unfold `exists_differenceFinder_searchTrace`,
`dsimp only [Id.run]`, then `..._outerEq` (the final `match` on the state) plus definitional
equality of the loop bodies (a `convert` leaves only goals closed by definitional unfolding of
the two `match`es; `exact` failed to unify them automatically). -/
private theorem outerPrefix_searchEq
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    ((exists_differenceFinder_searchTrace (L := L) actual).2) =
      outerPrefix_fin
        (forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0]) (none, 0, [])
          (outerPrefix_stepFn
            (L := L) actual)) := by
  unfold exists_differenceFinder_searchTrace
  dsimp only [Id.run]
  convert outerPrefix_outerEq
    (l := List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
    (step := outerPrefix_stepFn
      (L := L) actual)
  case e'_5 t s =>
    unfold outerPrefix_stepFn
    cases h : actual s.2.1 (exists_differenceFinder_tagFix L t) with
    | inl b => simp only
    | inr d =>
      cases d with
      | false => simp only
      | true =>
        simp only [List.filter_reverse, List.getD_eq_getElem?_getD]
        congr 8
        funext x
        cases hx : x.1 <;> simp
  case e'_6 s =>
    cases h : s.1 <;> rfl

/-- Lemma used in the proof of
`outerLoopSuccess_tagPosition`:
when every earlier trace answer is false, those trace positions are exactly the preceding
iterations of the filtered outer tag list. -/
private theorem tagPosition_outerPrefix
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i t : ℕ)
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
      some (exists_differenceFinder_tagFix L t, .inr true))
    (hpriorFalse : ∀ j, j < i → ∀ e,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? = some e →
        e.2 = .inr false) :
    ∃ u, ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[i]? = some u ∧
      exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t ∧
      ∀ j, j < i → ∃ v,
        ([1, 2, 3, 0].filter (fun v => v < 2 ^ L))[j]? = some v ∧
          ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? =
            some (exists_differenceFinder_tagFix L v, .inr false) := by
  classical
  rw [outerPrefix_searchEq] at hentry hpriorFalse ⊢
  have hinl : ∀ t n tr b, actual n (exists_differenceFinder_tagFix L t) = .inl b →
      ∃ s', (outerPrefix_stepFn
          (L := L) actual t (none, n, tr)).run = ForInStep.done s' ∧
        outerPrefix_fin
          s' = tr ++ [(exists_differenceFinder_tagFix L t, .inl b)] := by
    intro t n tr b h
    refine ⟨(some (Sum.inl b, tr ++ [(exists_differenceFinder_tagFix L t, Sum.inl b)]), n,
      tr ++ [(exists_differenceFinder_tagFix L t, Sum.inl b)]), ?_, rfl⟩
    simp [outerPrefix_stepFn, h]
  have hfalse : ∀ t n tr, actual n (exists_differenceFinder_tagFix L t) = .inr false →
      (outerPrefix_stepFn
          (L := L) actual t (none, n, tr)).run =
        ForInStep.yield
          (none, n + 1, tr ++ [(exists_differenceFinder_tagFix L t, Sum.inr false)]) := by
    intro t n tr h
    simp [outerPrefix_stepFn, h]
  have htrue : ∀ t n tr, actual n (exists_differenceFinder_tagFix L t) = .inr true →
      ∃ s' extra, (outerPrefix_stepFn
          (L := L) actual t (none, n, tr)).run = ForInStep.done s' ∧
        outerPrefix_fin
          s' = tr ++ (exists_differenceFinder_tagFix L t, Sum.inr true) :: extra := by
    intro t n tr h
    obtain ⟨extra, hextra⟩ :=
      foundDifference_outerSuccess_innerTracePrefix
        actual ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
        (none, n, tr ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
          exists_differenceFinder_tagFix L t)
    have hdone :=
      outerPrefix_innerDone
        actual ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
        (none, n, tr ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
          exists_differenceFinder_tagFix L t) rfl
    unfold allTagsTrace_innerLoop at hextra hdone
    dsimp only [Id.run] at hextra hdone
    simp only [outerPrefix_stepFn, h, Id.run_bind]
    generalize forIn (m := Id) ((List.range L).reverse.filter (fun j => decide (2 ≤ j))) _ _ = T
      at hextra hdone ⊢
    obtain ⟨o, n', trace, fix⟩ := T
    cases o with
    | none =>
        refine ⟨_, extra, rfl, ?_⟩
        change trace = _
        simp only at hextra
        rw [hextra]
        simp
    | some p =>
        obtain ⟨r, trp⟩ := p
        refine ⟨_, extra, rfl, ?_⟩
        change trp = _
        have := hdone r trp rfl
        simp only at hextra this
        rw [this, hextra]
        simp
  obtain ⟨hhead, hrest⟩ :=
    outerPrefix_replay
      actual _ hinl hfalse htrue _ 0 [] i (exists_differenceFinder_tagFix L t, Sum.inr true)
      (by simpa using hentry)
      (by simpa using hpriorFalse)
  obtain ⟨u, hu, hu'⟩ := hhead
  refine ⟨u, hu, ?_, ?_⟩
  · exact hu'.symm
  · simpa using hrest

/-- Lemma used in the proof of
`successTagSuffix_outerLoopSuccess`:
locate a successful tag entry in the filtered outer list and show its preceding tag answers were
false. -/
private theorem outerLoopSuccess_tagPosition
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k u : ℕ)
    (htrue : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L u, .inr true)) :
    ∃ tagPrefix t suffix,
      [1, 2, 3, 0].filter (fun v => v < 2 ^ L) = tagPrefix ++ t :: suffix ∧
      tagPrefix.length = k ∧
      exists_differenceFinder_tagFix L t = exists_differenceFinder_tagFix L u ∧
      actual k (exists_differenceFinder_tagFix L t) = .inr true ∧
      ∀ i, i < k → ∃ v, tagPrefix[i]? = some v ∧
        actual i (exists_differenceFinder_tagFix L v) = .inr false := by
  classical
  have hpriorFalse : ∀ i, i < k → ∀ e,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? = some e →
        e.2 = .inr false := by
    intro i hi e hget
    obtain ⟨d, hd⟩ :=
      firstBad_noEarlierRefusal
        actual k (exists_differenceFinder_tagFix L u, .inr true) htrue i hi e hget
    cases d with
    | false => exact hd
    | true =>
      exact False.elim
        (tagPosition_noEarlierSuccess
          actual k u htrue i hi e hget hd)
  obtain ⟨t, htagIndex, htagFix, htracePrefix⟩ :=
    tagPosition_outerPrefix
      actual k u htrue hpriorFalse
  let tags := [1, 2, 3, 0].filter (fun v => v < 2 ^ L)
  have hklt : k < tags.length := (List.getElem?_eq_some_iff.mp htagIndex).1
  have hget : tags[k] = t := by
    have h := htagIndex
    rw [List.getElem?_eq_getElem hklt] at h
    exact Option.some.inj h
  have hsplit : tags = tags.take k ++ t :: tags.drop (k + 1) := by
    calc
      tags = tags.take (k + 1) ++ tags.drop (k + 1) :=
        (List.take_append_drop (k + 1) tags).symm
      _ = (tags.take k ++ [tags[k]]) ++ tags.drop (k + 1) := by
        rw [List.take_succ_eq_append_getElem hklt]
      _ = tags.take k ++ t :: tags.drop (k + 1) := by
        rw [hget]
        simp [List.append_assoc]
  have hcurrent : actual k (exists_differenceFinder_tagFix L t) = .inr true := by
    have hentryStage :=
      firstBad_entryStage
        actual k (exists_differenceFinder_tagFix L u, .inr true) htrue
    have htagStage :=
      entryStage_tagStage
        L u k
    have hcurrentU : actual k (exists_differenceFinder_tagFix L u) = .inr true := by
      simpa [htagStage] using hentryStage.symm
    rw [htagFix]
    exact hcurrentU
  refine ⟨tags.take k, t, tags.drop (k + 1), hsplit, ?_, htagFix, hcurrent, ?_⟩
  · simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hklt)]
  · intro i hi
    obtain ⟨v, hindex, htrace⟩ := htracePrefix i hi
    refine ⟨v, ?_, ?_⟩
    · rw [List.getElem?_take_of_lt hi]
      exact hindex
    · have hentryStage :=
        firstBad_entryStage
          actual i (exists_differenceFinder_tagFix L v, .inr false) htrace
      have htagStage :=
        entryStage_tagStage
          L v i
      simpa [htagStage] using hentryStage.symm

private theorem forIn_append_of_false_prefix
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (f : ℕ → Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) →
      Id (ForInStep (Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)))))
    (hstep : ∀ a n tr, actual n (exists_differenceFinder_tagFix L a) = .inr false →
      f a (none, n, tr) =
        pure (ForInStep.yield
          (none, n + 1, tr ++ [(exists_differenceFinder_tagFix L a, .inr false)])))
    (rest : List ℕ) :
    ∀ (pre : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))),
      (∀ i, i < pre.length → ∃ v, pre[i]? = some v ∧
        actual (n + i) (exists_differenceFinder_tagFix L v) = .inr false) →
      forIn (pre ++ rest) (none, n, tr) f =
        forIn rest (none, n + pre.length,
          tr ++ pre.map fun v => (exists_differenceFinder_tagFix L v, Sum.inr false)) f := by
  intro pre
  induction pre with
  | nil => intro n tr _; simp
  | cons a pre ih =>
    intro n tr h
    obtain ⟨v, hv, hans⟩ := h 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    simp only [Nat.add_zero] at hans
    simp only [List.cons_append, List.forIn_cons, hstep a n tr hans, pure_bind]
    rw [ih (n + 1) _ ?_]
    · simp [List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
    · intro i hi
      obtain ⟨w, hw, hwa⟩ := h (i + 1) (by simpa using hi)
      refine ⟨w, by simpa using hw, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using hwa

private theorem innerLoop_fst_eq_none_or_inl
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (h0 : s0.1 = none ∨ ∃ b, s0.1 = some (Sum.inl b, s0.2.2.1)) :
    (allTagsTrace_innerLoop test l s0).1 = none ∨
      ∃ b, (allTagsTrace_innerLoop test l s0).1 =
        some (Sum.inl b,
          (allTagsTrace_innerLoop test l s0).2.2.1) := by
  induction l generalizing s0 with
  | nil =>
    simpa [allTagsTrace_innerLoop] using h0
  | cons a l ih =>
    unfold allTagsTrace_innerLoop at ih ⊢
    simp only [List.forIn_cons, Id.run_bind]
    cases h : test s0.2.1 (s0.2.2.2.set a (some false)) with
    | inl b => simp
    | inr d =>
      simp only
      exact ih _ (Or.inl rfl)

/-- Lemma used in the proof of
`successTagSuffix_outerLoopSuccess`:
unfold the outer loop at a known successful tag after its false-answer prefix. -/
private theorem outerLoopSuccess_outerIteration
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k t : ℕ) (tagPrefix suffix : List ℕ)
    (htags : [1, 2, 3, 0].filter (fun v => v < 2 ^ L) = tagPrefix ++ t :: suffix)
    (hprefixLength : tagPrefix.length = k)
    (hprefix : ∀ i, i < k → ∃ v, tagPrefix[i]? = some v ∧
      actual i (exists_differenceFinder_tagFix L v) = .inr false)
    (hcurrent : actual k (exists_differenceFinder_tagFix L t) = .inr true) :
    (exists_differenceFinder_searchTrace (L := L) actual).2 =
      (allTagsTrace_innerLoop actual
        ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
        (none, k,
          (tagPrefix.map fun v => (exists_differenceFinder_tagFix L v, Sum.inr false)) ++
            [(exists_differenceFinder_tagFix L t, Sum.inr true)],
          exists_differenceFinder_tagFix L t)).2.2.1 := by
  unfold exists_differenceFinder_searchTrace
  rw [htags]
  dsimp only
  rw [forIn_append_of_false_prefix
    (L := L) actual _ ?_ (t :: suffix) tagPrefix 0 [] ?_]
  rotate_left
  · intro a n tr h
    simp [h]
  · intro i hi
    obtain ⟨v, hv, hans⟩ := hprefix i (by omega)
    exact ⟨v, hv, by simpa using hans⟩
  simp only [Nat.zero_add, List.nil_append, hprefixLength, List.forIn_cons, hcurrent,
    Id.run_bind]
  simp only [← allTagsTrace_innerLoop.eq_1]
  generalize hS : allTagsTrace_innerLoop actual _ _
    = S
  have hinv : S.1 = none ∨ ∃ b, S.1 = some (Sum.inl b, S.2.2.1) := by
    rw [← hS]
    exact innerLoop_fst_eq_none_or_inl
      _ _ _ (Or.inl rfl)
  obtain ⟨o, n, l, fix⟩ := S
  simp only at hinv
  rcases hinv with h | ⟨b, h⟩
  · subst h
    simp
  · subst h
    simp

/-- Lemma used in the proof of
`actualTagPrefix_successTagSuffix`:
a successful outer tag iteration ends the tag search and leaves exactly its coordinate-loop
trace. -/
private theorem successTagSuffix_outerLoopSuccess
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k u : ℕ)
    (htrue : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L u, .inr true)) :
    ∃ prior : List (List (Option Bool) × (Bool ⊕ Bool)), prior.length = k ∧
      (exists_differenceFinder_searchTrace (L := L) actual).2 =
        (allTagsTrace_innerLoop actual
          ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
          (none, k, prior ++ [(exists_differenceFinder_tagFix L u, .inr true)],
            exists_differenceFinder_tagFix L u)).2.2.1 := by
  obtain ⟨tagPrefix, t, suffix, htags, hprefixLength, htagFix, hcurrent, hprefix⟩ :=
    outerLoopSuccess_tagPosition
      actual k u htrue
  refine ⟨tagPrefix.map (fun v => (exists_differenceFinder_tagFix L v, Sum.inr false)), ?_, ?_⟩
  · simp [hprefixLength]
  · have hrun :=
      outerLoopSuccess_outerIteration
        actual k t tagPrefix suffix htags hprefixLength hprefix hcurrent
    rw [← htagFix]
    exact hrun

/-- Lemma used in the proof of
`actualTagPrefix_successTagSuffix`:
each entry appended by the coordinate loop fixes one of its loop coordinates to false. -/
private theorem successTagSuffix_innerLoopAppend
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (l : List ℕ)
    (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
      List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool))
    (hfix : s0.2.2.2.length = L)
    (hl : ∀ j ∈ l, j < L) :
    ∃ added : List (List (Option Bool) × (Bool ⊕ Bool)),
      (allTagsTrace_innerLoop actual l s0).2.2.1 =
        s0.2.2.1 ++ added ∧
      ∀ e ∈ added, ∃ j, j ∈ l ∧ e.1.getD j none = some false := by
  induction l generalizing s0 with
  | nil =>
      refine ⟨[], ?_, ?_⟩
      · simp [allTagsTrace_innerLoop]
      · simp
  | cons j l ih =>
      rcases s0 with ⟨out, stage, trace, fix⟩
      have hfix' : fix.length = L := hfix
      let entry := (fix.set j (some false), actual stage (fix.set j (some false)))
      rcases hanswer : actual stage (fix.set j (some false)) with b | d
      · refine ⟨[entry], ?_, ?_⟩
        · simp only [allTagsTrace_innerLoop,
            List.forIn_cons, Id.run_bind, hanswer, Id.run_pure, entry]
        · intro e he
          simp only [List.mem_singleton] at he
          subst e
          refine ⟨j, by simp, ?_⟩
          change (fix.set j (some false)).getD j none = some false
          rw [List.getD_set_self (by simpa [hfix'] using hl j (by simp))]
      · have hfix'' : (fix.set j (some false)).length = L := by simp [hfix']
        obtain ⟨added, hadd, hcoord⟩ := ih
          (s0 := (none, stage + 1, trace ++ [entry], fix.set j (some (!d))))
          (by simp [hfix'])
          (by intro j' hj'; exact hl j' (by simp [hj']))
        refine ⟨entry :: added, ?_, ?_⟩
        · calc
            (allTagsTrace_innerLoop actual
                (j :: l) (out, stage, trace, fix)).2.2.1 =
                (allTagsTrace_innerLoop actual l
                  (none, stage + 1, trace ++ [entry], fix.set j (some (!d)))).2.2.1 := by
                    simp only [allTagsTrace_innerLoop,
                      List.forIn_cons, Id.run_bind, hanswer, Id.run_pure, entry]
            _ = (trace ++ [entry]) ++ added := hadd
            _ = trace ++ entry :: added := by simp [List.append_assoc]
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with he | he
          · subst e
            refine ⟨j, by simp, ?_⟩
            change (fix.set j (some false)).getD j none = some false
            rw [List.getD_set_self (by simpa [hfix'] using hl j (by simp))]
          · obtain ⟨j', hj', hfalse⟩ := hcoord e he
            exact ⟨j', by simp [hj'], hfalse⟩

/-- Lemma used in the proof of
`tagPrefix_actualTagPrefix`:
after a successful tag test, every later trace entry comes from the coordinate loop. -/
private theorem actualTagPrefix_successTagSuffix
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k u : ℕ)
    (htrue : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L u, .inr true)) :
    ∀ i, k < i → ∀ e,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? = some e →
        ∃ j, 2 ≤ j ∧ j < L ∧ e.1.getD j none = some false := by
  obtain ⟨prior, hpriorLen, htrace⟩ :=
    successTagSuffix_outerLoopSuccess
      actual k u htrue
  let tagEntry : List (Option Bool) × (Bool ⊕ Bool) :=
    (exists_differenceFinder_tagFix L u, Sum.inr true)
  obtain ⟨added, happend, hcoord⟩ :=
    successTagSuffix_innerLoopAppend
      (L := L) actual ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
      (none, k, prior ++ [tagEntry],
        exists_differenceFinder_tagFix L u)
      (by simp [exists_differenceFinder_tagFix])
      (by
        intro j hj
        simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hj
        exact hj.1)
  have hstartLen :
      (prior ++ [tagEntry]).length = k + 1 := by
    simp [hpriorLen]
  intro i hik e he
  have hi : (prior ++ [tagEntry]).length ≤ i := by
    rw [hstartLen]
    omega
  rw [htrace, happend] at he
  rw [List.getElem?_append_right hi] at he
  have hemem : e ∈ added := List.mem_of_getElem? he
  obtain ⟨j, hj, hfalse⟩ := hcoord e hemem
  have hj' : j ∈ (List.range L).reverse.filter (fun j => decide (2 ≤ j)) := hj
  simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hj'
  exact ⟨j, hj'.2, hj'.1, hfalse⟩

/-- Helper for
`actualTagPrefix_outerPrefixFalse`:
the done-state result trace of the coordinate loop is its final trace. -/
private theorem outerPrefixFalse_innerDone
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ) :
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
      s0.1 = none → ∀ r tr,
        (allTagsTrace_innerLoop test l s0).1 =
          some (r, tr) →
        tr = (allTagsTrace_innerLoop test l s0).2.2.1 := by
  induction l with
  | nil =>
    intro s0 h0 r tr h
    simp [allTagsTrace_innerLoop, h0] at h
  | cons j l ih =>
    intro s0 h0 r tr h
    unfold allTagsTrace_innerLoop at h ⊢
    simp only [List.forIn_cons, Id.run_bind] at h ⊢
    rcases hanswer : test s0.2.1 (s0.2.2.2.set j (some false)) with b | d
    · simp only [hanswer, Id.run_pure] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · simp only [hanswer, Id.run_pure] at h ⊢
      exact ih _ rfl r tr h

/-- Helper for
`actualTagPrefix_outerPrefixFalse`:
one iteration of the outer tag loop records the tag query of its tag first, and keeps the result
trace equal to the final trace. -/
private theorem outerPrefixFalse_tagsStep
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (a : ℕ) (l : List ℕ)
    (ih : ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))),
      s0.1 = none →
      (∀ r tr,
        (pureLoops_tagTrace
          test L l s0).1 = some (r, tr) →
          tr = (pureLoops_tagTrace
            test L l s0).2.2) ∧
        ∃ extra,
          (pureLoops_tagTrace
            test L l s0).2.2 = s0.2.2 ++ extra) :
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))),
      s0.1 = none →
      (∀ r tr,
        (pureLoops_tagTrace
          test L (a :: l) s0).1 = some (r, tr) →
          tr = (pureLoops_tagTrace
            test L (a :: l) s0).2.2) ∧
        ∃ extra,
          (pureLoops_tagTrace
            test L (a :: l) s0).2.2 =
            s0.2.2 ++ ((exists_differenceFinder_tagFix L a,
              test s0.2.1 (exists_differenceFinder_tagFix L a)) :: extra) := by
  · intro s0 h0
    unfold pureLoops_tagTrace
    simp only [List.forIn_cons, Id.run_bind]
    rcases hanswer : test s0.2.1 (exists_differenceFinder_tagFix L a) with b | d
    · simp only [Id.run_pure]
      refine ⟨?_, [], rfl⟩
      intro r tr h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · cases d with
      | false =>
        simp only [Id.run_pure]
        obtain ⟨hP, extra, hex⟩ := ih (none, s0.2.1 + 1,
          s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) rfl
        refine ⟨hP, extra, ?_⟩
        rw [List.append_assoc, List.singleton_append] at hex
        exact hex
      | true =>
        simp only [Id.run_bind]
        have hpre := foundDifference_outerSuccess_innerTracePrefix
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, s0.2.1, s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a)
        have hQ := outerPrefixFalse_innerDone
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, s0.2.1, s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) rfl
        change ∃ extra,
          (pureLoops_coordTrace
            test _ _).2.2.1 = _ ++ extra at hpre
        change ∀ r tr,
          (pureLoops_coordTrace
            test _ _).1 = some (r, tr) →
          tr = (pureLoops_coordTrace
            test _ _).2.2.1 at hQ
        generalize pureLoops_coordTrace
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, s0.2.1, s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) = T at hpre hQ ⊢
        obtain ⟨o, n, tr, f⟩ := T
        obtain ⟨extra, hex⟩ := hpre
        cases o with
        | none =>
          have hex' : tr = (s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)]) ++
              extra := hex
          have hfinal : tr =
              s0.2.2 ++ ((exists_differenceFinder_tagFix L a, Sum.inr true) :: extra) := by
            simp only [hex', List.append_assoc, List.singleton_append]
          refine ⟨?_, extra, hfinal⟩
          intro r tr' h
          have h2 := Option.some.inj h
          exact (Prod.mk.inj h2).2.symm
        | some p =>
          obtain ⟨r, tr'⟩ := p
          have hQ' := hQ r tr' rfl
          have hex' : tr = (s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)]) ++
              extra := hex
          have hfinal : tr =
              s0.2.2 ++ ((exists_differenceFinder_tagFix L a, Sum.inr true) :: extra) := by
            simp only [hex', List.append_assoc, List.singleton_append]
          refine ⟨?_, extra, hfinal⟩
          intro r' tr'' h
          have h2 := Option.some.inj h
          have h3 := (Prod.mk.inj h2).2
          rw [← h3]
          exact hQ'

/-- Helper for
`actualTagPrefix_outerPrefixFalse`:
the outer tag loop only appends to its trace, and its result trace is its final trace. -/
private theorem outerPrefixFalse_tags
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ) :
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))),
      s0.1 = none →
      (∀ r tr,
        (pureLoops_tagTrace
          test L l s0).1 = some (r, tr) →
          tr = (pureLoops_tagTrace
            test L l s0).2.2) ∧
        ∃ extra,
          (pureLoops_tagTrace
            test L l s0).2.2 = s0.2.2 ++ extra := by
  induction l with
  | nil =>
    intro s0 h0
    refine ⟨?_, [], by
      simp [pureLoops_tagTrace]⟩
    intro r tr h
    simp [pureLoops_tagTrace,
      h0] at h
  | cons a l ih =>
    intro s0 h0
    obtain ⟨h1, extra, h2⟩ :=
      outerPrefixFalse_tagsStep
        test a l ih s0 h0
    exact ⟨h1, _, h2⟩

/-- Helper for
`actualTagPrefix_outerPrefixFalse`:
a tag query answered `.inr false` just appends its entry and increments the stage. -/
private theorem outerPrefixFalse_stepFalse
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (a : ℕ) (l : List ℕ) (n : ℕ)
    (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
    (h : test n (exists_differenceFinder_tagFix L a) = .inr false) :
    pureLoops_tagTrace
        test L (a :: l) (none, n, tr) =
      pureLoops_tagTrace
        test L l (none, n + 1, tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) := by
  unfold pureLoops_tagTrace
  simp only [List.forIn_cons, Id.run_bind, h, Id.run_pure]

/-- Helper for
`actualTagPrefix_outerPrefixFalse`:
the trace of the search is the final trace of the tag loop. -/
private theorem outerPrefixFalse_bridge
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    (exists_differenceFinder_searchTrace (L := L) test).2 =
      (pureLoops_tagTrace
        test L ([1, 2, 3, 0].filter (fun t => t < 2 ^ L)) (none, 0, [])).2.2 := by
  obtain ⟨hP, _⟩ :=
    outerPrefixFalse_tags
      (L := L) test ([1, 2, 3, 0].filter (fun t => t < 2 ^ L)) (none, 0, []) rfl
  unfold pureLoops_tagTrace
    pureLoops_coordTrace at hP ⊢
  unfold exists_differenceFinder_searchTrace
  dsimp only [Id.run] at hP ⊢
  generalize hT : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
    (none, 0, []) _ = T
  generalize hM : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
    (none, 0, []) _ = M
  simp only [hM] at hP
  have hMT : M = T := by
    rw [← hM, ← hT]
    congr 1
    funext a b
    cases h : test b.2.1 (exists_differenceFinder_tagFix L a) with
    | inl c => simp only
    | inr d =>
      cases d with
      | false => simp only
      | true =>
        simp only
        generalize forIn (m := Id) (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, b.2.1, b.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) _ = Z
        obtain ⟨o, n, tl, f⟩ := Z
        cases o <;> rfl
  subst hMT
  obtain ⟨o, n, tl⟩ := M
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨r, tr⟩ := p
    exact hP r tr rfl

/-- Helper for
`actualTagPrefix_outerPrefixFalse`:
run the outer tag loop from an active state; if the entries before position `i` (counted from the
incoming trace) all answer `.inr false`, then the entry at position `i` is the tag query of the
`i`-th tag of the loop list, and the earlier entries are the false tag queries of the earlier
tags. -/
private theorem outerPrefixFalse_loop
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (i : ℕ) :
    ∀ (l : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
      (fix : List (Option Bool)) (answer : Bool ⊕ Bool),
      (pureLoops_tagTrace
        test L l (none, n, tr)).2.2[tr.length + i]? = some (fix, answer) →
      (∀ j, j < i → ∀ e,
        (pureLoops_tagTrace
          test L l (none, n, tr)).2.2[tr.length + j]? = some e → e.2 = .inr false) →
      ∃ u, l[i]? = some u ∧ fix = exists_differenceFinder_tagFix L u ∧
        ∀ j, j < i → ∃ v, l[j]? = some v ∧
          (pureLoops_tagTrace
            test L l (none, n, tr)).2.2[tr.length + j]? =
            some (exists_differenceFinder_tagFix L v, .inr false) := by
  induction i with
  | zero =>
    intro l n tr fix answer hentry _
    cases l with
    | nil =>
      simp [pureLoops_tagTrace]
        at hentry
    | cons a rest =>
      obtain ⟨_, extra, hex⟩ :=
        outerPrefixFalse_tagsStep
          test a rest
          (outerPrefixFalse_tags
            test rest) (none, n, tr) rfl
      rw [hex] at hentry
      simp only [Nat.add_zero, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hentry
      refine ⟨a, rfl, hentry.1.symm, ?_⟩
      intro j hj
      omega
  | succ i ih =>
    intro l n tr fix answer hentry hprior
    cases l with
    | nil =>
      simp [pureLoops_tagTrace]
        at hentry
    | cons a rest =>
      obtain ⟨_, extra, hex⟩ :=
        outerPrefixFalse_tagsStep
          test a rest
          (outerPrefixFalse_tags
            test rest) (none, n, tr) rfl
      have h0 :
          (pureLoops_tagTrace
            test L (a :: rest) (none, n, tr)).2.2[tr.length + 0]? =
            some (exists_differenceFinder_tagFix L a,
              test n (exists_differenceFinder_tagFix L a)) := by
        rw [hex]
        simp only [Nat.add_zero, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      have hfalse : test n (exists_differenceFinder_tagFix L a) = .inr false :=
        hprior 0 (Nat.succ_pos i) _ h0
      have hstep :=
        outerPrefixFalse_stepFalse
          test a rest n tr hfalse
      have hlen :
          (tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))]).length =
            tr.length + 1 := by
        simp
      rw [hstep] at hentry hprior h0
      rw [hfalse] at h0
      have hentry' :
          (pureLoops_tagTrace
            test L rest (none, n + 1,
              tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))])).2.2[
              (tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))]).length +
                i]? = some (fix, answer) := by
        rw [hlen, show tr.length + 1 + i = tr.length + (i + 1) by omega]
        exact hentry
      have hprior' : ∀ j, j < i → ∀ e,
          (pureLoops_tagTrace
            test L rest (none, n + 1,
              tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))])).2.2[
              (tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))]).length +
                j]? = some e → e.2 = .inr false := by
        intro j hj e he
        rw [hlen, show tr.length + 1 + j = tr.length + (j + 1) by omega] at he
        exact hprior (j + 1) (by omega) e he
      obtain ⟨u, hu, hfix, hrest⟩ := ih rest (n + 1)
        (tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))])
        fix answer hentry' hprior'
      refine ⟨u, by simpa using hu, hfix, ?_⟩
      intro j hj
      rw [hstep]
      cases j with
      | zero =>
        exact ⟨a, rfl, h0⟩
      | succ j =>
        obtain ⟨v, hv, hve⟩ := hrest j (by omega)
        refine ⟨v, by simpa using hv, ?_⟩
        rw [hlen, show tr.length + 1 + j = tr.length + (j + 1) by omega] at hve
        exact hve

/-- Lemma used in the proof of
`tagPrefix_actualTagPrefix`:
when all earlier answers are false, the outer loop's trace entries agree with its tag list. -/
private theorem actualTagPrefix_outerPrefixFalse
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i t : ℕ) (answer : Bool ⊕ Bool)
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
      some (exists_differenceFinder_tagFix L t, answer))
    (hpriorFalse : ∀ j, j < i → ∀ e,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? = some e →
        e.2 = .inr false) :
    ∃ u, ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[i]? = some u ∧
      exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t ∧
      ∀ j, j < i → ∃ v,
        ([1, 2, 3, 0].filter (fun v => v < 2 ^ L))[j]? = some v ∧
          ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? =
            some (exists_differenceFinder_tagFix L v, .inr false) := by
  rw [outerPrefixFalse_bridge]
    at hentry hpriorFalse ⊢
  have hloop :=
    outerPrefixFalse_loop
      (L := L) actual i ([1, 2, 3, 0].filter (fun u => u < 2 ^ L)) 0 []
      (exists_differenceFinder_tagFix L t) answer
  simp only [List.length_nil, Nat.zero_add] at hloop
  obtain ⟨u, hu, hfix, hprior⟩ := hloop hentry hpriorFalse
  exact ⟨u, hu, hfix.symm, hprior⟩

/-- Lemma used in the proof of
`firstBad_tagPrefix`: a tag
entry can occur only after earlier tags returned false, since a successful tag ends the search
after its coordinate descent. -/
private theorem tagPrefix_actualTagPrefix
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i t : ℕ) (answer : Bool ⊕ Bool)
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
      some (exists_differenceFinder_tagFix L t, answer)) :
    ∃ u, ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[i]? = some u ∧
      exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t ∧
      ∀ j, j < i → ∃ v,
        ([1, 2, 3, 0].filter (fun v => v < 2 ^ L))[j]? = some v ∧
          ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? =
            some (exists_differenceFinder_tagFix L v, .inr false) := by
  have hnoEarlierRefusal :=
    firstBad_noEarlierRefusal
      actual i (exists_differenceFinder_tagFix L t, answer) hentry
  have hpriorFalse : ∀ j, j < i → ∀ e,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? = some e →
        e.2 = .inr false := by
    intro j hj e hjEntry
    obtain ⟨d, hd⟩ := hnoEarlierRefusal j hj e hjEntry
    cases d with
    | false => exact hd
    | true =>
      have hpair : e = (e.1, .inr true) := by
        cases e with
        | mk fix ans => simpa [hd]
      have hjEntryTrue : ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? =
          some (e.1, .inr true) := by
        exact hjEntry.trans (congrArg some hpair)
      rcases firstBad_queryShape
          actual j e.1 (.inr true) hjEntryTrue with ⟨u, htag⟩ |
        ⟨k, u, x, hk, hsuccess, hx2, hxL, hxval⟩
      · have htagTrue :
            ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? =
              some (exists_differenceFinder_tagFix L u, .inr true) := by
          rw [← htag]
          exact hjEntryTrue
        obtain ⟨x, hx2, hxL, hxval⟩ :=
          actualTagPrefix_successTagSuffix
            actual j u htagTrue i hj (exists_differenceFinder_tagFix L t, answer) hentry
        have hxnot1 : ¬ x ≤ 1 := by omega
        simp [exists_differenceFinder_tagFix, hxL, hxnot1] at hxval
      · obtain ⟨x, hx2, hxL, hxval⟩ :=
          actualTagPrefix_successTagSuffix
            actual k u hsuccess i (by omega) (exists_differenceFinder_tagFix L t, answer) hentry
        have hxnot1 : ¬ x ≤ 1 := by omega
        simp [exists_differenceFinder_tagFix, hxL, hxnot1] at hxval
  exact actualTagPrefix_outerPrefixFalse
    actual i t answer hentry hpriorFalse

/-- Helper: the done-state result trace of the coordinate loop is its final trace. -/
private theorem idealTagPrefix_innerDone
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ) :
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
      s0.1 = none → ∀ r tr,
        (allTagsTrace_innerLoop test l s0).1 =
          some (r, tr) →
        tr = (allTagsTrace_innerLoop test l s0).2.2.1 := by
  induction l with
  | nil =>
    intro s0 h0 r tr h
    simp [allTagsTrace_innerLoop, h0] at h
  | cons j l ih =>
    intro s0 h0 r tr h
    unfold allTagsTrace_innerLoop at h ⊢
    simp only [List.forIn_cons, Id.run_bind] at h ⊢
    rcases hanswer : test s0.2.1 (s0.2.2.2.set j (some false)) with b | d
    · simp only [hanswer, Id.run_pure] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · simp only [hanswer, Id.run_pure] at h ⊢
      exact ih _ rfl r tr h

/-- Helper: the outer tag loop only appends to its trace, and its result trace is its final
trace. -/
private theorem idealTagPrefix_tagsStep
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (a : ℕ) (l : List ℕ)
    (ih : ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))),
      s0.1 = none →
      (∀ r tr,
        (pureLoops_tagTrace
          test L l s0).1 = some (r, tr) →
          tr = (pureLoops_tagTrace
            test L l s0).2.2) ∧
        ∃ extra,
          (pureLoops_tagTrace
            test L l s0).2.2 = s0.2.2 ++ extra) :
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))),
      s0.1 = none →
      (∀ r tr,
        (pureLoops_tagTrace
          test L (a :: l) s0).1 = some (r, tr) →
          tr = (pureLoops_tagTrace
            test L (a :: l) s0).2.2) ∧
        ∃ extra,
          (pureLoops_tagTrace
            test L (a :: l) s0).2.2 =
            s0.2.2 ++ ((exists_differenceFinder_tagFix L a,
              test s0.2.1 (exists_differenceFinder_tagFix L a)) :: extra) := by
  · intro s0 h0
    unfold pureLoops_tagTrace
    simp only [List.forIn_cons, Id.run_bind]
    rcases hanswer : test s0.2.1 (exists_differenceFinder_tagFix L a) with b | d
    · simp only [Id.run_pure]
      refine ⟨?_, [], rfl⟩
      intro r tr h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    · cases d with
      | false =>
        simp only [Id.run_pure]
        obtain ⟨hP, extra, hex⟩ := ih (none, s0.2.1 + 1,
          s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) rfl
        refine ⟨hP, extra, ?_⟩
        rw [List.append_assoc, List.singleton_append] at hex
        exact hex
      | true =>
        simp only [Id.run_bind]
        have hpre := foundDifference_outerSuccess_innerTracePrefix
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, s0.2.1, s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a)
        have hQ := idealTagPrefix_innerDone
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, s0.2.1, s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) rfl
        change ∃ extra,
          (pureLoops_coordTrace
            test _ _).2.2.1 = _ ++ extra at hpre
        change ∀ r tr,
          (pureLoops_coordTrace
            test _ _).1 = some (r, tr) →
          tr = (pureLoops_coordTrace
            test _ _).2.2.1 at hQ
        generalize pureLoops_coordTrace
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, s0.2.1, s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) = T at hpre hQ ⊢
        obtain ⟨o, n, tr, f⟩ := T
        obtain ⟨extra, hex⟩ := hpre
        cases o with
        | none =>
          have hex' : tr = (s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)]) ++
              extra := hex
          have hfinal : tr =
              s0.2.2 ++ ((exists_differenceFinder_tagFix L a, Sum.inr true) :: extra) := by
            simp only [hex', List.append_assoc, List.singleton_append]
          refine ⟨?_, extra, hfinal⟩
          intro r tr' h
          have h2 := Option.some.inj h
          exact (Prod.mk.inj h2).2.symm
        | some p =>
          obtain ⟨r, tr'⟩ := p
          have hQ' := hQ r tr' rfl
          have hex' : tr = (s0.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)]) ++
              extra := hex
          have hfinal : tr =
              s0.2.2 ++ ((exists_differenceFinder_tagFix L a, Sum.inr true) :: extra) := by
            simp only [hex', List.append_assoc, List.singleton_append]
          refine ⟨?_, extra, hfinal⟩
          intro r' tr'' h
          have h2 := Option.some.inj h
          have h3 := (Prod.mk.inj h2).2
          rw [← h3]
          exact hQ'

/-- Helper: the outer tag loop only appends to its trace, and its result trace is its final
trace. -/
private theorem idealTagPrefix_tags
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (l : List ℕ) :
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool))),
      s0.1 = none →
      (∀ r tr,
        (pureLoops_tagTrace
          test L l s0).1 = some (r, tr) →
          tr = (pureLoops_tagTrace
            test L l s0).2.2) ∧
        ∃ extra,
          (pureLoops_tagTrace
            test L l s0).2.2 = s0.2.2 ++ extra := by
  induction l with
  | nil =>
    intro s0 h0
    refine ⟨?_, [], by
      simp [pureLoops_tagTrace]⟩
    intro r tr h
    simp [pureLoops_tagTrace,
      h0] at h
  | cons a l ih =>
    intro s0 h0
    obtain ⟨h1, extra, h2⟩ :=
      idealTagPrefix_tagsStep
        test a l ih s0 h0
    exact ⟨h1, _, h2⟩

/-- Helper: a tag query answered `.inr false` just appends its entry and increments the stage. -/
private theorem idealTagPrefix_stepFalse
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (a : ℕ) (l : List ℕ) (n : ℕ)
    (tr : List (List (Option Bool) × (Bool ⊕ Bool)))
    (h : test n (exists_differenceFinder_tagFix L a) = .inr false) :
    pureLoops_tagTrace
        test L (a :: l) (none, n, tr) =
      pureLoops_tagTrace
        test L l (none, n + 1, tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) := by
  unfold pureLoops_tagTrace
  simp only [List.forIn_cons, Id.run_bind, h, Id.run_pure]

/-- Helper: the `i`-th tag of the loop is queried, as entry `tr.length + i` of the trace. -/
private theorem idealTagPrefix_index
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (t : ℕ) (i : ℕ) :
    ∀ (l : List ℕ) (n : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))),
      (∃ u, l[i]? = some u ∧
        exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t) →
      (∀ j, j < i → ∃ u, l[j]? = some u ∧
        test (n + j) (exists_differenceFinder_tagFix L u) = .inr false) →
      ∃ answer,
        (pureLoops_tagTrace
          test L l (none, n, tr)).2.2[tr.length + i]? =
        some (exists_differenceFinder_tagFix L t, answer) := by
  induction i with
  | zero =>
    intro l n tr hcur _
    obtain ⟨u, hl, hu⟩ := hcur
    cases l with
    | nil => simp at hl
    | cons a rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      obtain ⟨_, extra, hex⟩ :=
        idealTagPrefix_tagsStep
          test a rest
          (idealTagPrefix_tags
            test rest) (none, n, tr) rfl
      refine ⟨test n (exists_differenceFinder_tagFix L a), ?_⟩
      rw [hex, hu]
      simp
  | succ i ih =>
    intro l n tr hcur hprior
    obtain ⟨u, hl, hu⟩ := hcur
    cases l with
    | nil => simp at hl
    | cons a rest =>
      obtain ⟨v, hv, hfalse⟩ := hprior 0 (Nat.succ_pos i)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      rw [Nat.add_zero] at hfalse
      rw [idealTagPrefix_stepFalse
        test a rest n tr hfalse]
      have hlen : tr.length + (i + 1) =
          (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]).length + i := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hlen]
      refine ih rest (n + 1)
        (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) ⟨u, hl, hu⟩ ?_
      intro j hj
      obtain ⟨w, hw, hwf⟩ := hprior (j + 1) (by omega)
      refine ⟨w, hw, ?_⟩
      rw [show n + 1 + j = n + (j + 1) by omega]
      exact hwf

/-- Helper: the trace of the search is the final trace of the tag loop. -/
private theorem idealTagPrefix_bridge
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) :
    (exists_differenceFinder_searchTrace (L := L) test).2 =
      (pureLoops_tagTrace
        test L ([1, 2, 3, 0].filter (fun t => t < 2 ^ L)) (none, 0, [])).2.2 := by
  obtain ⟨hP, _⟩ :=
    idealTagPrefix_tags
      (L := L) test ([1, 2, 3, 0].filter (fun t => t < 2 ^ L)) (none, 0, []) rfl
  unfold pureLoops_tagTrace
    pureLoops_coordTrace at hP ⊢
  unfold exists_differenceFinder_searchTrace
  dsimp only [Id.run] at hP ⊢
  generalize hT : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
    (none, 0, []) _ = T
  generalize hM : forIn (m := Id) (List.filter (fun t => decide (t < 2 ^ L)) [1, 2, 3, 0])
    (none, 0, []) _ = M
  simp only [hM] at hP
  have hMT : M = T := by
    rw [← hM, ← hT]
    congr 1
    funext a b
    cases h : test b.2.1 (exists_differenceFinder_tagFix L a) with
    | inl c => simp only
    | inr d =>
      cases d with
      | false => simp only
      | true =>
        simp only
        generalize forIn (m := Id) (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, b.2.1, b.2.2 ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) _ = Z
        obtain ⟨o, n, tl, f⟩ := Z
        cases o <;> rfl
  subst hMT
  obtain ⟨o, n, tl⟩ := M
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨r, tr⟩ := p
    exact hP r tr rfl

/-- Lemma used in the proof of
`firstBad_tagPrefix`: run
the outer tag loop when its earlier answers are all `.inr false`; the current tag is then queried
at its loop index, whatever answer that query returns. -/
private theorem tagPrefix_idealTagPrefix
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool) (i t : ℕ)
    (hcurrent : ∃ u,
      ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[i]? = some u ∧
        exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t)
    (hprior : ∀ j, j < i → ∃ u,
      ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[j]? = some u ∧
        ideal j (exists_differenceFinder_tagFix L u) = .inr false) :
    ∃ answer, ((exists_differenceFinder_searchTrace (L := L) ideal).2)[i]? =
      some (exists_differenceFinder_tagFix L t, answer) := by
  rw [idealTagPrefix_bridge]
  have := idealTagPrefix_index
    (L := L) ideal t i ([1, 2, 3, 0].filter (fun u => u < 2 ^ L)) 0 [] hcurrent
    (by intro j hj; simpa using hprior j hj)
  simpa using this

/-- Lemma used in the proof of
`idealPath_firstBad`: if the actual and ideal
answers agree at all earlier tag queries, the ideal search reaches the same tag query. -/
private theorem firstBad_tagPrefix
    {L : ℕ} (actual ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (i t : ℕ) (answer : Bool ⊕ Bool)
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
      some (exists_differenceFinder_tagFix L t, answer))
    (hagree : ∀ j, j < i → ∀ fix answer,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[j]? = some (fix, answer) →
        ideal (idealPath_traceStage
          (L := L) j fix) fix = answer) :
    (∃ answer, ((exists_differenceFinder_searchTrace (L := L) ideal).2)[i]? =
      some (exists_differenceFinder_tagFix L t, answer)) ∧
      (idealPath_traceStage (L := L) i
        (exists_differenceFinder_tagFix L t), exists_differenceFinder_tagFix L t) ∈
        idealPath_queries (L := L) ideal := by
  obtain ⟨u, htag, hfix, hprior⟩ :=
    tagPrefix_actualTagPrefix
      actual i t answer hentry
  have hpriorIdeal : ∀ j, j < i → ∃ v,
      ([1, 2, 3, 0].filter (fun v => v < 2 ^ L))[j]? = some v ∧
        ideal j (exists_differenceFinder_tagFix L v) = .inr false := by
    intro j hj
    obtain ⟨v, hindex, hentry⟩ := hprior j hj
    have hstage :
        idealPath_traceStage
          (L := L) j (exists_differenceFinder_tagFix L v) = j := by
      dsimp [idealPath_traceStage]
      have hno : ¬ ∃ x < L, 2 ≤ x ∧
          (exists_differenceFinder_tagFix L v)[x]?.getD none = some false := by
        rintro ⟨x, hxL, hx2, hval⟩
        have hxnot1 : ¬ x ≤ 1 := by omega
        simp [exists_differenceFinder_tagFix, hxL, hxnot1] at hval
      simp [hno]
    have hanswer := hagree j hj (exists_differenceFinder_tagFix L v) (.inr false) hentry
    exact ⟨v, hindex, by simpa [hstage] using hanswer⟩
  have hquery :=
    tagPrefix_idealTagPrefix
      ideal i t ⟨u, htag, hfix⟩ hpriorIdeal
  obtain ⟨a, hidealEntry⟩ := hquery
  constructor
  · exact ⟨a, hidealEntry⟩
  · let trace := (exists_differenceFinder_searchTrace (L := L) ideal).2
    have hzip : ((exists_differenceFinder_tagFix L t, a), i) ∈ trace.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact hidealEntry
    change (idealPath_traceStage
        (L := L) i (exists_differenceFinder_tagFix L t), exists_differenceFinder_tagFix L t) ∈
      (trace.zipIdx.map fun (e, k) =>
        (idealPath_traceStage
          (L := L) k e.1, e.1)).toFinset
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨((exists_differenceFinder_tagFix L t, a), i), hzip, rfl⟩

/- The two steps below separate the trace-shape argument from replaying a prescribed coordinate
prefix in a second search. -/
/- The tag-prefix fact is enough to replay the outer loop once its failed answers are exposed. -/
/-- Lemma used in the proof of
`actualPrefix_outerLoop`:
if every preceding outer tag query returns `.inr false` and the current selected tag returns
`.inr true`, the search trace is the coordinate loop entered at that tag. -/
private theorem outerLoop_outerPrefixReplay
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k t : ℕ)
    (hprior : ∀ j, j < k → ∃ u,
      ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[j]? = some u ∧
        actual j (exists_differenceFinder_tagFix L u) = .inr false)
    (hcurrent : ∃ u,
      ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[k]? = some u ∧
        exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t)
    (hanswer : actual k (exists_differenceFinder_tagFix L t) = .inr true) :
    ∃ prior : List (List (Option Bool) × (Bool ⊕ Bool)), prior.length = k ∧
      (exists_differenceFinder_searchTrace (L := L) actual).2 =
        (allTagsTrace_innerLoop actual
          ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
          (none, k, prior ++ [(exists_differenceFinder_tagFix L t, .inr true)],
            exists_differenceFinder_tagFix L t)).2.2.1 := by
  obtain ⟨answer, hentry⟩ :=
    idealTagPrefix_index
      (L := L) actual t k ([1, 2, 3, 0].filter (fun u => u < 2 ^ L)) 0 []
      hcurrent (by
        intro j hj
        obtain ⟨u, hu, hanswer⟩ := hprior j hj
        exact ⟨u, hu, by simpa using hanswer⟩)
  have hentry' : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L t, answer) := by
    rw [idealTagPrefix_bridge]
    simpa using hentry
  have hstage :=
    firstBad_entryStage
      actual k (exists_differenceFinder_tagFix L t, answer) hentry'
  rw [entryStage_tagStage]
    at hstage
  rw [hanswer] at hstage
  have hanswer' : answer = .inr true := by simpa using hstage
  have htrue : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true) := by
    rw [hanswer'] at hentry'
    exact hentry'
  exact successTagSuffix_outerLoopSuccess
    actual k t htrue

/-- Lemma used in the proof of
`coordinatePrefix_actualPrefix`:
once an outer tag query succeeds, the rest of the search trace is exactly the coordinate loop
started from that tag subcube. -/
private theorem actualPrefix_outerLoop
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k t : ℕ)
    (hactualTag : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true)) :
    ∃ prior : List (List (Option Bool) × (Bool ⊕ Bool)), prior.length = k ∧
      (exists_differenceFinder_searchTrace (L := L) actual).2 =
        (allTagsTrace_innerLoop actual
          ((List.range L).reverse.filter (fun j => decide (2 ≤ j)))
          (none, k, prior ++ [(exists_differenceFinder_tagFix L t, .inr true)],
            exists_differenceFinder_tagFix L t)).2.2.1 := by
  have ⟨u, htag, hfix, hprior⟩ :=
    tagPrefix_actualTagPrefix
      actual k t (.inr true) hactualTag
  have hanswer :=
    firstBad_entryStage
      actual k (exists_differenceFinder_tagFix L t, .inr true) hactualTag
  have htagStage :=
    entryStage_tagStage
      L t k
  have hcurrent :
      ∃ u,
        ([1, 2, 3, 0].filter (fun u => u < 2 ^ L))[k]? = some u ∧
          exists_differenceFinder_tagFix L u = exists_differenceFinder_tagFix L t :=
    ⟨u, htag, hfix⟩
  have hpriorAnswers : ∀ j, j < k → ∃ v,
      ([1, 2, 3, 0].filter (fun v => v < 2 ^ L))[j]? = some v ∧
        actual j (exists_differenceFinder_tagFix L v) = .inr false := by
    intro j hj
    obtain ⟨v, hindex, hentry⟩ := hprior j hj
    have hentryStage :=
      firstBad_entryStage
        actual j (exists_differenceFinder_tagFix L v, .inr false) hentry
    have htagStage :=
      entryStage_tagStage
        L v j
    exact ⟨v, hindex, by simpa [htagStage] using hentryStage.symm⟩
  have hactualAnswer : actual k (exists_differenceFinder_tagFix L t) = .inr true := by
    simpa [htagStage] using hanswer.symm
  exact outerLoop_outerPrefixReplay
    actual k t hpriorAnswers hcurrent hactualAnswer

/-- Lemma used in the proof of
`coordinatePrefix_actualPrefix`:
an entry of a coordinate loop is the next coordinate query after its successful prefix, and the
loop trace records the answers that determine its subcube. -/
private theorem actualPrefix_coordinateLoopEntry
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (coordinates : List ℕ) (hcoordinates : ∀ j ∈ coordinates, 2 ≤ j ∧ j < L)
    (stage index : ℕ) (trace : List (List (Option Bool) × (Bool ⊕ Bool)))
    (startFix : List (Option Bool)) (i : ℕ) (fix : List (Option Bool))
    (answer : Bool ⊕ Bool)
    (hindex : index = trace.length)
    (hi : index ≤ i)
    (hentry : ((allTagsTrace_innerLoop actual
      coordinates (none, stage, trace, startFix)).2.2.1)[i]? = some (fix, answer)) :
    ∃ (steps : List (ℕ × Bool)) (j : ℕ),
      i = index + steps.length ∧
      steps.length < coordinates.length ∧
      j = coordinates.getD steps.length 0 ∧
      2 ≤ j ∧ j < L ∧
      fix = (steps.foldl
        (fun (f : List (Option Bool)) (step : ℕ × Bool) =>
          f.set step.1 (some (!step.2))) startFix).set j (some false) ∧
      ∀ m, m < steps.length →
        (steps.getD m (0, false)).1 = coordinates.getD m 0 ∧
        ((allTagsTrace_innerLoop actual
          coordinates (none, stage, trace, startFix)).2.2.1)[index + m]? =
          some (((steps.take m).foldl
            (fun (f : List (Option Bool)) (step : ℕ × Bool) =>
              f.set step.1 (some (!step.2))) startFix).set (coordinates.getD m 0)
                (some false), .inr (steps.getD m (0, false)).2) := by
  classical
  induction coordinates generalizing stage index trace startFix i fix answer with
  | nil =>
      simp only [allTagsTrace_innerLoop,
        List.forIn_nil, Id.run] at hentry
      have hi' : i < trace.length := (List.getElem?_eq_some_iff.mp hentry).1
      omega
  | cons c cs ih =>
      let query := startFix.set c (some false)
      have hc := hcoordinates c (by simp)
      have hcoordinatesTail : ∀ j ∈ cs, 2 ≤ j ∧ j < L := by
        intro j hj
        exact hcoordinates j (List.mem_cons_of_mem _ hj)
      cases hanswer : actual stage query with
      | inl b =>
          have htrace :
              (allTagsTrace_innerLoop actual
                (c :: cs) (none, stage, trace, startFix)).2.2.1 =
                trace ++ [(query, Sum.inl b)] := by
            simp [allTagsTrace_innerLoop,
              query, hanswer]
          have hentry' := hentry
          rw [htrace] at hentry'
          have hiLen : i < (trace ++ [(query, Sum.inl b)]).length :=
            (List.getElem?_eq_some_iff.mp hentry').1
          have hieq : i = index := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hiLen
            omega
          have hcurrent : (fix, answer) = (query, Sum.inl b) := by
            have hiTrace : i = trace.length := by omega
            rw [hiTrace, List.getElem?_append_right (le_refl _)] at hentry'
            simpa only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] using
              hentry'.symm
          refine ⟨[], c, hieq, by simp, by simp, hc.1, hc.2, ?_, ?_⟩
          · simpa [query] using congrArg Prod.fst hcurrent
          · intro m hm
            simp at hm
      | inr d =>
          have hloop :
              allTagsTrace_innerLoop actual
                (c :: cs) (none, stage, trace, startFix) =
              allTagsTrace_innerLoop actual cs
                (none, stage + 1, trace ++ [(query, .inr d)],
                  startFix.set c (some (!d))) := by
            unfold allTagsTrace_innerLoop
            simp only [List.forIn_cons, Id.run_bind, query, hanswer, Id.run_pure]
          have hloopTrace :
              (allTagsTrace_innerLoop actual
                (c :: cs) (none, stage, trace, startFix)).2.2.1 =
                (allTagsTrace_innerLoop actual cs
                  (none, stage + 1, trace ++ [(query, .inr d)],
                    startFix.set c (some (!d)))).2.2.1 := by
            rw [hloop]
          by_cases hieq : i = index
          · obtain ⟨extra, hextra⟩ :=
                foundDifference_outerSuccess_innerTracePrefix
                  actual cs (none, stage + 1,
                    trace ++ [(query, .inr d)], startFix.set c (some (!d)))
            have hfullTrace :
                (allTagsTrace_innerLoop actual
                  (c :: cs) (none, stage, trace, startFix)).2.2.1 =
                  (trace ++ [(query, .inr d)]) ++ extra := by
              rw [hloopTrace]
              exact hextra
            have hcurrent : (fix, answer) = (query, Sum.inr d) := by
              have h := hentry
              rw [hfullTrace] at h
              have hiTrace : i = trace.length := by omega
              rw [List.getElem?_append_left (by simp [hiTrace])] at h
              rw [hiTrace, List.getElem?_append_right (le_refl _)] at h
              simpa only [Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] using h.symm
            refine ⟨[], c, hieq, by simp, by simp, hc.1, hc.2, ?_, ?_⟩
            · simpa [query] using congrArg Prod.fst hcurrent
            · intro m hm
              simp at hm
          · have hlt : index < i := by omega
            have hentryTail := hentry
            rw [hloopTrace] at hentryTail
            have hindexTail : index + 1 =
                (trace ++ [(query, Sum.inr d)]).length := by
              simp [hindex]
            obtain ⟨steps, j, hi, hstepsLength, hj, hj₂, hjL, hfix, hprefix⟩ :=
              ih hcoordinatesTail (stage + 1) (index + 1)
                (trace ++ [(query, .inr d)]) (startFix.set c (some (!d))) i fix answer
                hindexTail (by omega) hentryTail
            obtain ⟨extra, hextra⟩ :=
              foundDifference_outerSuccess_innerTracePrefix
                actual cs (none, stage + 1,
                  trace ++ [(query, .inr d)], startFix.set c (some (!d)))
            have hfullTrace :
                (allTagsTrace_innerLoop actual
                  (c :: cs) (none, stage, trace, startFix)).2.2.1 =
                (trace ++ [(query, Sum.inr d)]) ++ extra := by
              rw [hloopTrace]
              exact hextra
            refine ⟨(c, d) :: steps, j, ?_, ?_, ?_, hj₂, hjL, ?_, ?_⟩
            · simp only [List.length_cons]
              omega
            · simp only [List.length_cons]
              omega
            · simpa only [List.length_cons, List.getD_cons_succ] using hj
            · simpa only [List.foldl_cons] using hfix
            · intro m hm
              cases m with
              | zero =>
                  constructor
                  · simp
                  · rw [hfullTrace]
                    rw [List.getElem?_append_left (by simp [hindex])]
                    rw [List.getElem?_append_right (by omega)]
                    simp [hindex, query]
              | succ m =>
                  have hm' : m < steps.length := by
                    simp only [List.length_cons] at hm
                    omega
                  obtain ⟨hstep, hentryStep⟩ := hprefix m hm'
                  refine ⟨?_, ?_⟩
                  · simpa only [List.getD_cons_succ] using hstep
                  · have hindexStep : (trace ++ [(query, Sum.inr d)]).length + m =
                        index + (m + 1) := by
                      simp [hindex]
                      omega
                    rw [hloopTrace, ← hindexStep]
                    simpa [hindex, List.take_succ_cons, List.foldl_cons] using hentryStep

/-- Lemma used in the proof of
`firstBad_coordinatePrefix`:
an entry after a successful tag query is reached by the coordinate loop's ordered prefix, and
the preceding entries record exactly the successful answers that determine its subcube. -/
private theorem coordinatePrefix_actualPrefix
    {L : ℕ} (actual : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k i t : ℕ) (fix : List (Option Bool)) (answer : Bool ⊕ Bool)
    (hki : k < i)
    (hactualTag : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true))
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
      some (fix, answer))
    (hcoordinate : ∃ j, 2 ≤ j ∧ j < L ∧ fix.getD j none = some false) :
    let coordinates := (List.range L).reverse.filter (fun j => decide (2 ≤ j))
    let update := fun (f : List (Option Bool)) (step : ℕ × Bool) =>
      f.set step.1 (some (!step.2))
    let queryFix := fun (steps : List (ℕ × Bool)) (m : ℕ) =>
      ((steps.take m).foldl update (exists_differenceFinder_tagFix L t)).set
        (coordinates.getD m 0) (some false)
    ∃ (steps : List (ℕ × Bool)) (j : ℕ),
      i = k + 1 + steps.length ∧
      steps.length < coordinates.length ∧
      j = coordinates.getD steps.length 0 ∧
      2 ≤ j ∧ j < L ∧
      fix = (steps.foldl update (exists_differenceFinder_tagFix L t)).set j (some false) ∧
      ∀ m, m < steps.length →
        (steps.getD m (0, false)).1 = coordinates.getD m 0 ∧
        ((exists_differenceFinder_searchTrace (L := L) actual).2)[k + 1 + m]? =
          some (queryFix steps m, .inr (steps.getD m (0, false)).2) ∧
        idealPath_traceStage
          (L := L) (k + 1 + m) (queryFix steps m) = k + m := by
  classical
  let coordinates := (List.range L).reverse.filter (fun j => decide (2 ≤ j))
  let update := fun (f : List (Option Bool)) (step : ℕ × Bool) =>
    f.set step.1 (some (!step.2))
  let queryFix := fun (steps : List (ℕ × Bool)) (m : ℕ) =>
    ((steps.take m).foldl update (exists_differenceFinder_tagFix L t)).set
      (coordinates.getD m 0) (some false)
  obtain ⟨prior, hpriorLength, htrace⟩ :=
    actualPrefix_outerLoop
      actual k t hactualTag
  have hindex : (k + 1) =
      (prior ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)]).length := by
    simp [hpriorLength]
  have hloopEntry :
      ((allTagsTrace_innerLoop actual coordinates
        (none, k, prior ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)],
          exists_differenceFinder_tagFix L t)).2.2.1)[i]? = some (fix, answer) := by
    rw [← htrace]
    exact hentry
  obtain ⟨steps, j, hi, hstepsLength, hj, hj₂, hjL, hfix, hprefix⟩ :=
    actualPrefix_coordinateLoopEntry
      actual coordinates
      (by
        intro j hj
        simpa [coordinates, List.mem_filter, List.mem_reverse, List.mem_range, and_comm] using hj)
      k (k + 1) (prior ++ [(exists_differenceFinder_tagFix L t, Sum.inr true)])
      (exists_differenceFinder_tagFix L t) i fix answer hindex (by omega) hloopEntry
  refine ⟨steps, j, ?_, hstepsLength, hj, hj₂, hjL, ?_, ?_⟩
  · exact hi
  · simpa [update] using hfix
  · intro m hm
    obtain ⟨hstep, hquery⟩ := hprefix m hm
    refine ⟨hstep, ?_⟩
    constructor
    · simpa [htrace, coordinates, queryFix, update] using hquery
    have hfoldLength :
        ((steps.take m).foldl update (exists_differenceFinder_tagFix L t)).length = L := by
      have hfold : ∀ (xs : List (ℕ × Bool)) (f : List (Option Bool)), f.length = L →
          (xs.foldl update f).length = L := by
        intro xs
        induction xs with
        | nil => intro f hf; simpa using hf
        | cons step xs ih =>
            intro f hf
            simp only [List.foldl_cons, update]
            exact ih _ (by simpa using hf)
      apply hfold
      simp [exists_differenceFinder_tagFix]
    have hmCoordinates : m < coordinates.length := by omega
    have hmemCoordinates : coordinates.getD m 0 ∈ coordinates := by
      rw [List.getD_eq_getElem _ _ hmCoordinates]
      exact List.getElem_mem hmCoordinates
    have hcoordinateBounds : 2 ≤ coordinates.getD m 0 ∧ coordinates.getD m 0 < L := by
      simpa [coordinates, List.mem_filter, List.mem_reverse, List.mem_range, and_comm]
        using hmemCoordinates
    have hAny : (List.range L).any (fun r =>
        decide (2 ≤ r ∧ (queryFix steps m).getD r none = some false)) = true := by
      apply List.any_eq_true.mpr
      refine ⟨coordinates.getD m 0, List.mem_range.mpr hcoordinateBounds.2, ?_⟩
      simp only [decide_eq_true_eq]
      refine ⟨hcoordinateBounds.1, ?_⟩
      change List.getD
        (((steps.take m).foldl update (exists_differenceFinder_tagFix L t)).set
          (coordinates.getD m 0) (some false)) (coordinates.getD m 0) none = some false
      have hsetBound : coordinates.getD m 0 <
          ((steps.take m).foldl update (exists_differenceFinder_tagFix L t)).length := by
        rw [hfoldLength]
        exact hcoordinateBounds.2
      rw [List.getD_set_self hsetBound]
    have hstageValue :
        idealPath_traceStage
          (L := L) (k + 1 + m) (queryFix steps m) = k + m := by
      unfold idealPath_traceStage
      rw [ite_eq_left hAny]
      omega
    exact hstageValue

/-- Lemma used in the proof of
`replay_tagLoopState`:
the coordinate loop only appends entries, each with a `some false` coordinate in `[2, L)`. -/
private theorem tagLoopState_innerEntries
    (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (L : ℕ) :
    ∀ (l : List ℕ), (∀ j ∈ l, 2 ≤ j ∧ j < L) →
    ∀ (s0 : Option ((Bool ⊕ Option ℕ) × List (List (Option Bool) × (Bool ⊕ Bool))) × ℕ ×
        List (List (Option Bool) × (Bool ⊕ Bool)) × List (Option Bool)),
      s0.2.2.2.length = L →
      ∃ extra,
        (allTagsTrace_innerLoop test l s0).2.2.1 =
          s0.2.2.1 ++ extra ∧
        ∀ e ∈ extra, ∃ j, 2 ≤ j ∧ j < L ∧ e.1.getD j none = some false := by
  intro l
  induction l with
  | nil =>
    intro _ s0 _
    refine ⟨[], ?_, by simp⟩
    simp [allTagsTrace_innerLoop]
  | cons a l ih =>
    intro hl s0 hlen
    have ha := hl a (by simp)
    have hl' : ∀ j ∈ l, 2 ≤ j ∧ j < L := fun j hj => hl j (by simp [hj])
    have hget : ((s0.2.2.2.set a (some false)).getD a none) = some false := by
      rw [List.getD_eq_getElem?_getD]
      simp [hlen, ha.2]
    unfold allTagsTrace_innerLoop
    simp only [List.forIn_cons, Id.run_bind]
    cases h : test s0.2.1 (s0.2.2.2.set a (some false)) with
    | inl b =>
      simp only [Id.run_pure]
      refine ⟨[(s0.2.2.2.set a (some false), .inl b)], by simp, ?_⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨a, ha.1, ha.2, hget⟩
    | inr d =>
      simp only [Id.run_pure]
      obtain ⟨extra, hextra, hall⟩ := ih hl'
        (none, s0.2.1 + 1,
          s0.2.2.1 ++ [(s0.2.2.2.set a (some false), .inr d)],
          s0.2.2.2.set a (some !d)) (by simpa using hlen)
      refine ⟨(s0.2.2.2.set a (some false), .inr d) :: extra, ?_, ?_⟩
      · simpa [allTagsTrace_innerLoop,
          List.append_assoc] using hextra
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨a, ha.1, ha.2, hget⟩
        · exact hall e he

/-- Lemma used in the proof of
`replay_tagLoopState`:
the outer tag loop, started with stage equal to trace length. -/
private theorem tagLoopState_tags
    {L : ℕ} (test : ℕ → List (Option Bool) → Bool ⊕ Bool) (t : ℕ) :
    ∀ (l : List ℕ) (k : ℕ) (tr : List (List (Option Bool) × (Bool ⊕ Bool))),
      tr.length ≤ k →
      (pureLoops_tagTrace
          test L l (none, tr.length, tr)).2.2[k]? =
        some (exists_differenceFinder_tagFix L t, .inr true) →
      ∃ P : List (List (Option Bool) × (Bool ⊕ Bool)), P.length = k + 1 ∧
        (pureLoops_tagTrace
          test L l (none, tr.length, tr)).2.2 =
        (allTagsTrace_innerLoop test
          ((List.range L).reverse.filter (fun r => decide (2 ≤ r)))
          (none, k, P, exists_differenceFinder_tagFix L t)).2.2.1 := by
  intro l
  induction l with
  | nil =>
    intro k tr hk h
    simp only [pureLoops_tagTrace, List.forIn_nil, Id.run_pure, List.filter_reverse] at h
    have := (List.getElem?_eq_some_iff.mp h).1
    omega
  | cons a l ih =>
    intro k tr hk h
    rcases hanswer : test tr.length (exists_differenceFinder_tagFix L a) with b | d
    · unfold pureLoops_tagTrace at h
      simp only [List.forIn_cons, Id.run_bind] at h
      simp only [hanswer, Id.run_pure] at h
      rcases Nat.lt_or_ge k
        (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inl b)]).length with hlt | hge
      · have hk' : k = tr.length := by simp at hlt; omega
        subst hk'
        simp at h
      · rw [List.getElem?_eq_none hge] at h
        cases h
    · cases d with
      | false =>
        rw [idealTagPrefix_stepFalse
          test a l tr.length tr hanswer] at h ⊢
        have e : (tr ++
            [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))]).length
            = tr.length + 1 := by simp
        obtain ⟨_, extra, hex⟩ :=
          idealTagPrefix_tags
            (L := L) test l
            (none, tr.length + 1, tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) rfl
        rcases Nat.lt_or_ge k
          (tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr false : Bool ⊕ Bool))]).length
          with hlt | hge
        · have hk' : k = tr.length := by simp at hlt; omega
          subst hk'
          exfalso
          rw [hex] at h
          simp at h
        · obtain ⟨P, hP, hPe⟩ := ih k
            (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr false)]) hge (by rw [e]; exact h)
          exact ⟨P, hP, by rw [e] at hPe; exact hPe⟩
      | true =>
        unfold pureLoops_tagTrace at h ⊢
        simp only [List.forIn_cons, Id.run_bind] at h ⊢
        simp only [hanswer, Id.run_bind] at h ⊢
        have hC : ∀ j ∈ (List.range L).reverse.filter (fun r => decide (2 ≤ r)),
            2 ≤ j ∧ j < L := by
          intro j hj
          simpa [List.mem_filter, List.mem_reverse, List.mem_range, and_comm] using hj
        obtain ⟨extra, hex, hall⟩ :=
          tagLoopState_innerEntries
            test L _ hC
            (none, tr.length, tr ++ [(exists_differenceFinder_tagFix L a, .inr true)],
              exists_differenceFinder_tagFix L a)
            (by simp [exists_differenceFinder_tagFix])
        have hex' : (pureLoops_coordTrace
            test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
            (none, tr.length, tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
              exists_differenceFinder_tagFix L a)).2.2.1 =
            (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)]) ++ extra := hex
        generalize pureLoops_coordTrace
          test (List.filter (fun j => decide (2 ≤ j)) (List.range L).reverse)
          (none, tr.length, tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)],
            exists_differenceFinder_tagFix L a) = T at hex' h ⊢
        have final : ∀ T1 : List (List (Option Bool) × (Bool ⊕ Bool)),
            T1 = (tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)]) ++ extra →
            T1[k]? = some (exists_differenceFinder_tagFix L t, Sum.inr true) →
            ∃ P : List (List (Option Bool) × (Bool ⊕ Bool)), P.length = k + 1 ∧
              T1 = (allTagsTrace_innerLoop test
                ((List.range L).reverse.filter (fun r => decide (2 ≤ r)))
                (none, k, P, exists_differenceFinder_tagFix L t)).2.2.1 := by
          intro T1 h1 h2
          rcases Nat.lt_or_ge k
            (tr ++ [(exists_differenceFinder_tagFix L a, (Sum.inr true : Bool ⊕ Bool))]).length
            with hlt | hge
          · have hk' : k = tr.length := by simp at hlt; omega
            subst hk'
            have h3 : T1[tr.length]? =
                some (exists_differenceFinder_tagFix L a, (Sum.inr true : Bool ⊕ Bool)) := by
              rw [h1, List.append_assoc, List.getElem?_append_right (by simp)]
              simp
            rw [h3] at h2
            have h4 : exists_differenceFinder_tagFix L a = exists_differenceFinder_tagFix L t := by
              simpa using h2
            refine ⟨tr ++ [(exists_differenceFinder_tagFix L a, Sum.inr true)], by simp, ?_⟩
            rw [← h4, h1]
            exact hex.symm
          · exfalso
            rw [h1, List.getElem?_append_right hge] at h2
            have hmem := List.mem_of_getElem? h2
            obtain ⟨j, hj2, hjL, hval⟩ := hall _ hmem
            have hxnot1 : ¬ j ≤ 1 := by omega
            simp [exists_differenceFinder_tagFix, hjL, hxnot1] at hval
        obtain ⟨o, n, trT, f⟩ := T
        cases o with
        | none => exact final trT hex' h
        | some p => obtain ⟨r, tr'⟩ := p; exact final trT hex' h

/- The tag loop has already committed to the selected subcube before the coordinate loop starts;
the next two lemmas expose that loop state and then replay only its coordinate prefix. -/
/-- Lemma used in the proof of
`coordinatePrefix_replay`:
a successful tag entry is the starting state of the coordinate loop, whose trace is the complete
search trace. -/
private theorem replay_tagLoopState
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k t : ℕ)
    (hidealTag : ((exists_differenceFinder_searchTrace (L := L) ideal).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true)) :
    ∃ tracePrefix : List (List (Option Bool) × (Bool ⊕ Bool)),
      tracePrefix.length = k + 1 ∧
      (exists_differenceFinder_searchTrace (L := L) ideal).2 =
        (allTagsTrace_innerLoop ideal
          ((List.range L).reverse.filter (fun r => decide (2 ≤ r)))
          (none, k, tracePrefix, exists_differenceFinder_tagFix L t)).2.2.1 := by
  rw [idealTagPrefix_bridge] at hidealTag ⊢
  exact
    tagLoopState_tags
      (L := L) ideal t ([1, 2, 3, 0].filter (fun t => t < 2 ^ L)) k [] (Nat.zero_le _) hidealTag

/-- Lemma used in the proof of
`coordinatePrefix_replay`:
within the coordinate loop, prescribed successful answers on a prefix make its next query the
folded subcube with the next coordinate fixed to false. -/
private theorem replay_innerLoopReplay
    (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k : ℕ) (startFix : List (Option Bool))
    (tracePrefix : List (List (Option Bool) × (Bool ⊕ Bool)))
    (coordinates : List ℕ) (steps : List (ℕ × Bool)) (j : ℕ)
    (hprefixLength : tracePrefix.length = k + 1)
    (hstepsLength : steps.length < coordinates.length)
    (hj : j = coordinates.getD steps.length 0)
    (hstepCoordinates : ∀ m, m < steps.length →
      (steps.getD m (0, false)).1 = coordinates.getD m 0)
    (hanswers : ∀ m, m < steps.length →
      ideal (k + m)
        (((steps.take m).foldl
          (fun (f : List (Option Bool)) (step : ℕ × Bool) => f.set step.1 (some (!step.2)))
          startFix).set
            (coordinates.getD m 0)
            (some false)) = .inr (steps.getD m (0, false)).2) :
    ∃ a,
      ((allTagsTrace_innerLoop ideal
        coordinates
        (none, k, tracePrefix, startFix)).2.2.1)[
          k + 1 + steps.length]? =
          some ((steps.foldl
            (fun (f : List (Option Bool)) (step : ℕ × Bool) => f.set step.1 (some (!step.2)))
            startFix).set j (some false), a) := by
  classical
  induction steps generalizing k startFix tracePrefix coordinates j with
  | nil =>
      cases hcoordinates : coordinates with
      | nil => simp [hcoordinates] at hstepsLength
      | cons r rs =>
          let query := startFix.set r (some false)
          have hjr : j = r := by simpa [hcoordinates] using hj
          cases hanswer : ideal k (startFix.set r (some false)) with
          | inl b =>
              have htrace :
                  (allTagsTrace_innerLoop ideal
                    (r :: rs) (none, k, tracePrefix, startFix)).2.2.1 =
                    tracePrefix ++ [(query, .inl b)] := by
                unfold allTagsTrace_innerLoop
                simp only [List.forIn_cons, Id.run_bind]
                simp only [hanswer, Id.run_pure]
                rfl
              refine ⟨.inl b, ?_⟩
              rw [htrace]
              simp only [List.length_nil, Nat.add_zero]
              rw [← hprefixLength, hjr]
              simp [query]
          | inr d =>
              have htail :=
                foundDifference_outerSuccess_innerTracePrefix
                  ideal rs (none, k + 1,
                    tracePrefix ++ [(query, .inr d)], startFix.set r (some (!d)))
              obtain ⟨extra, hextra⟩ := htail
              have htrace :
                  (allTagsTrace_innerLoop ideal
                    (r :: rs) (none, k, tracePrefix, startFix)).2.2.1 =
                    tracePrefix ++ [(query, .inr d)] ++ extra := by
                unfold allTagsTrace_innerLoop
                simp only [List.forIn_cons, Id.run_bind]
                simp only [hanswer, Id.run_pure]
                simpa [allTagsTrace_innerLoop,
                  List.append_assoc, query] using hextra
              refine ⟨.inr d, ?_⟩
              rw [htrace]
              simp only [List.length_nil, Nat.add_zero]
              rw [← hprefixLength, hjr]
              simp [query]
  | cons step rest ih =>
      cases hcoordinates : coordinates with
      | nil => simp [hcoordinates] at hstepsLength
      | cons r rs =>
          have hstepCoordinate : step.1 = r := by
            have h := hstepCoordinates 0 (by simp)
            simpa [hcoordinates] using h
          have hanswer0 := hanswers 0 (by simp)
          have hanswer : ideal k (startFix.set r (some false)) = Sum.inr step.2 := by
            simpa [hcoordinates, hstepCoordinate] using hanswer0
          have hprefixLength' :
              (tracePrefix ++ [(startFix.set r (some false), Sum.inr step.2)]).length =
                (k + 1) + 1 := by
            simp [hprefixLength]
          have hcoordinatesLength : (step :: rest).length < (r :: rs).length := by
            simpa [hcoordinates] using hstepsLength
          have hstepsLength' : rest.length < rs.length := by
            simp only [List.length_cons] at hcoordinatesLength
            omega
          have hj' : j = rs.getD rest.length 0 := by
            simpa [hcoordinates, List.getD_cons_succ] using hj
          have hstepCoordinates' : ∀ m, m < rest.length →
              (rest.getD m (0, false)).1 = rs.getD m 0 := by
            intro m hm
            have h := hstepCoordinates (m + 1) (by simp; omega)
            simpa [hcoordinates, List.getD_cons_succ] using h
          have hanswers' : ∀ m, m < rest.length →
              ideal ((k + 1) + m)
                (((rest.take m).foldl
                  (fun (f : List (Option Bool)) (step : ℕ × Bool) =>
                    f.set step.1 (some (!step.2)))
                  (startFix.set r (some (!step.2)))).set (rs.getD m 0) (some false)) =
                Sum.inr (rest.getD m (0, false)).2 := by
            intro m hm
            have hm' : m + 1 < (step :: rest).length := by simp; omega
            have h := hanswers (m + 1) hm'
            have htake : (step :: rest).take (m + 1) = step :: rest.take m := by
              rw [List.take_succ_cons]
            have hcoordinate : coordinates.getD (m + 1) 0 = rs.getD m 0 := by
              simp [hcoordinates]
            have hstepAnswer :
                ((step :: rest).getD (m + 1) (0, false)).2 =
                  (rest.getD m (0, false)).2 := by simp
            rw [show k + (m + 1) = (k + 1) + m by omega, htake,
              List.foldl_cons, hstepCoordinate, hcoordinate, hstepAnswer] at h
            exact h
          have hloop :
              allTagsTrace_innerLoop ideal
                (r :: rs) (none, k, tracePrefix, startFix) =
              allTagsTrace_innerLoop ideal rs
                (none, k + 1,
                  tracePrefix ++ [(startFix.set r (some false), Sum.inr step.2)],
                  startFix.set r (some (!step.2))) := by
            unfold allTagsTrace_innerLoop
            simp only [List.forIn_cons, Id.run_bind]
            simp only [hanswer, Id.run_pure]
          obtain ⟨a, hentry⟩ := ih
            (k := k + 1)
            (startFix := startFix.set r (some (!step.2)))
            (tracePrefix := tracePrefix ++ [(startFix.set r (some false), Sum.inr step.2)])
            (coordinates := rs) (j := j) hprefixLength' hstepsLength' hj'
            hstepCoordinates' hanswers'
          have hindex : k + 1 + (step :: rest).length = (k + 1) + 1 + rest.length := by
            simp only [List.length_cons]
            omega
          rw [hloop, hindex]
          refine ⟨a, ?_⟩
          simpa only [hstepCoordinate, List.foldl_cons] using hentry

/-- Lemma used in the proof of
`firstBad_coordinatePrefix`:
starting at a successful tag entry, the ideal search records the next coordinate query after the
given prefix whenever each preceding coordinate answer is the prescribed one. -/
private theorem coordinatePrefix_replay
    {L : ℕ} (ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k i t : ℕ) (fix : List (Option Bool)) (steps : List (ℕ × Bool)) (j : ℕ)
    (hidealTag : ((exists_differenceFinder_searchTrace (L := L) ideal).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true))
    (hi : i = k + 1 + steps.length)
    (hstepsLength : steps.length <
      ((List.range L).reverse.filter (fun r => decide (2 ≤ r))).length)
    (hj : j = ((List.range L).reverse.filter (fun r => decide (2 ≤ r))).getD steps.length 0)
    (hfix : fix = (steps.foldl
      (fun (f : List (Option Bool)) (step : ℕ × Bool) => f.set step.1 (some (!step.2)))
      (exists_differenceFinder_tagFix L t)).set j (some false))
    (hstepCoordinates : ∀ m, m < steps.length →
      (steps.getD m (0, false)).1 =
        ((List.range L).reverse.filter (fun r => decide (2 ≤ r))).getD m 0)
    (hanswers : ∀ m, m < steps.length →
      ideal (k + m)
        (((steps.take m).foldl
          (fun (f : List (Option Bool)) (step : ℕ × Bool) => f.set step.1 (some (!step.2)))
          (exists_differenceFinder_tagFix L t)).set
            (((List.range L).reverse.filter (fun r => decide (2 ≤ r))).getD m 0)
            (some false)) = .inr (steps.getD m (0, false)).2) :
    ∃ a, ((exists_differenceFinder_searchTrace (L := L) ideal).2)[i]? = some (fix, a) := by
  obtain ⟨tracePrefix, hprefixLength, htrace⟩ :=
    replay_tagLoopState
      ideal k t hidealTag
  obtain ⟨a, hentry⟩ :=
    replay_innerLoopReplay
      ideal k (exists_differenceFinder_tagFix L t) tracePrefix
      ((List.range L).reverse.filter (fun r => decide (2 ≤ r))) steps j
      hprefixLength hstepsLength hj hstepCoordinates hanswers
  refine ⟨a, ?_⟩
  rw [htrace, hi]
  rw [hfix]
  exact hentry

/-- Lemma used in the proof of
`idealPath_firstBad`: after a matched
successful tag query, matching correct coordinate answers keep the inner descent on the same
subcube. -/
private theorem firstBad_coordinatePrefix
    {L : ℕ} (actual ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (k i t : ℕ) (fix : List (Option Bool)) (answer : Bool ⊕ Bool)
    (hki : k < i)
    (hactualTag : ((exists_differenceFinder_searchTrace (L := L) actual).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true))
    (hidealTag : ((exists_differenceFinder_searchTrace (L := L) ideal).2)[k]? =
      some (exists_differenceFinder_tagFix L t, .inr true))
    (hentry : ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
      some (fix, answer))
    (hcoordinate : ∃ j, 2 ≤ j ∧ j < L ∧ fix.getD j none = some false)
    (hagree : ∀ r, k < r → r < i → ∀ f a,
      ((exists_differenceFinder_searchTrace (L := L) actual).2)[r]? = some (f, a) →
        ideal (idealPath_traceStage
          (L := L) r f) f = a) :
    (∃ a, ((exists_differenceFinder_searchTrace (L := L) ideal).2)[i]? = some (fix, a)) ∧
      (idealPath_traceStage (L := L) i fix,
        fix) ∈
        idealPath_queries (L := L) ideal := by
  classical
  let coordinates := (List.range L).reverse.filter (fun j => decide (2 ≤ j))
  let update := fun (f : List (Option Bool)) (step : ℕ × Bool) =>
    f.set step.1 (some (!step.2))
  let queryFix := fun (steps : List (ℕ × Bool)) (m : ℕ) =>
    ((steps.take m).foldl update (exists_differenceFinder_tagFix L t)).set
      (coordinates.getD m 0) (some false)
  obtain ⟨steps, j, hi, hstepsLength, hj, hj₂, hjL, hfix, hprefix⟩ :=
    coordinatePrefix_actualPrefix
      actual k i t fix answer hki hactualTag hentry hcoordinate
  have hanswers : ∀ m, m < steps.length →
      ideal (k + m) (queryFix steps m) = .inr (steps.getD m (0, false)).2 := by
    intro m hm
    obtain ⟨_, hactualEntry, hstage⟩ := hprefix m hm
    have hcorrect := hagree (k + 1 + m) (by omega) (by omega)
      (queryFix steps m) (.inr (steps.getD m (0, false)).2) hactualEntry
    rw [hstage] at hcorrect
    exact hcorrect
  obtain ⟨a, hidealEntry⟩ :=
    coordinatePrefix_replay
      ideal k i t fix steps j hidealTag hi hstepsLength hj hfix
      (fun m hm => (hprefix m hm).1) hanswers
  refine ⟨⟨a, hidealEntry⟩, ?_⟩
  obtain ⟨jFalse, hjFalse₂, hjFalseL, hjFalse⟩ := hcoordinate
  have hAny : (List.range L).any (fun r =>
      decide (2 ≤ r ∧ fix.getD r none = some false)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨jFalse, List.mem_range.mpr hjFalseL, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨hjFalse₂, hjFalse⟩
  have hstage :
      idealPath_traceStage
        (L := L) i fix = i - 1 := by
    dsimp [idealPath_traceStage]
    rw [hAny]
    rfl
  let trace := (exists_differenceFinder_searchTrace (L := L) ideal).2
  have hzip : ((fix, a), i) ∈ trace.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact hidealEntry
  have hmap :
      (idealPath_traceStage
          (L := L) i fix, fix) ∈
        trace.zipIdx.map (fun (e, n) =>
          (idealPath_traceStage
            (L := L) n e.1, e.1)) := by
    apply List.mem_map.mpr
    refine ⟨((fix, a), i), hzip, ?_⟩
    simp only [hstage]
  change (idealPath_traceStage
      (L := L) i fix, fix) ∈
    (trace.zipIdx.map (fun (e, n) =>
      (idealPath_traceStage
        (L := L) n e.1, e.1))).toFinset
  exact List.mem_toFinset.mpr hmap

/-- Lemma used in the proof of `pathError_idealPath`:
the first incorrect outcome on an adaptive trace occurs at a query of the all-correct path.
Correct non-refusal answers uniquely determine the ideal answer, so the two searches agree up
to the first bad entry. -/
private theorem idealPath_firstBad
    {L p : ℕ} (π₀ π₁ : List Bool → Bool)
    (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (actual ideal : ℕ → List (Option Bool) → Bool ⊕ Bool)
    (hunique : ∀ stage fix d,
      SubcubeOutcomeOK π₀ π₁ A₀ A₁ fix (.inr d) → ideal stage fix = .inr d)
    (hbad : exists_differenceFinder_pathBad π₀ π₁ A₀ A₁ actual) :
    ∃ query ∈ idealPath_queries
      (L := L) ideal,
      ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁ query.2 (actual query.1 query.2) := by
  classical
  let actualTrace := (exists_differenceFinder_searchTrace (L := L) actual).2
  obtain ⟨i, e, hentry, hbadEntry, hprior⟩ :=
    firstBad_firstBadIndex
      π₀ π₁ A₀ A₁ actualTrace hbad
  have hnoRefusal :=
    firstBad_noEarlierRefusal
      actual i e (by simpa only [actualTrace] using hentry)
  have hprefix : ∀ j, j < i → ∀ fix answer,
      (actualTrace)[j]? = some (fix, answer) →
        ideal (idealPath_traceStage
          (L := L) j fix) fix = answer := by
    intro j hj fix answer hjEntry
    have hok := hprior j hj (fix, answer) (by simpa only [actualTrace] using hjEntry)
    obtain ⟨d, hans⟩ := hnoRefusal j hj (fix, answer) (by simpa only [actualTrace] using hjEntry)
    change answer = .inr d at hans
    have hok' : SubcubeOutcomeOK π₀ π₁ A₀ A₁ fix (.inr d) := by
      simpa only [hans] using hok
    have hideal := hunique (idealPath_traceStage
      (L := L) j fix) fix d hok'
    calc
      ideal (idealPath_traceStage
        (L := L) j fix) fix = .inr d := hideal
      _ = answer := hans.symm
  have hstage :=
    firstBad_entryStage
      actual i e (by simpa only [actualTrace] using hentry)
  have hbadCurrent :
      ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁ e.1
        (actual (idealPath_traceStage
          (L := L) i e.1) e.1) := by
    rw [← hstage]
    exact hbadEntry
  have hentryPair : actualTrace[i]? = some (e.1, e.2) := by
    simpa only [Prod.eta] using hentry
  have hshape :=
    firstBad_queryShape
      actual i e.1 e.2 (by simpa only [actualTrace] using hentry)
  rcases hshape with ⟨t, hfix⟩ | ⟨k, t, j, hki, htag, hj₂, hjL, hfalse⟩
  · have hentryTag :
        ((exists_differenceFinder_searchTrace (L := L) actual).2)[i]? =
          some (exists_differenceFinder_tagFix L t, e.2) := by
      simpa only [actualTrace, hfix] using hentryPair
    obtain ⟨_, hquery⟩ :=
      firstBad_tagPrefix
        actual ideal i t e.2 (by simpa only [actualTrace] using hentryTag) hprefix
    have hbadTag : ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁
        (exists_differenceFinder_tagFix L t)
        (actual (idealPath_traceStage
          (L := L) i (exists_differenceFinder_tagFix L t))
          (exists_differenceFinder_tagFix L t)) := by
      simpa only [hfix] using hbadCurrent
    exact ⟨_, hquery, hbadTag⟩
  · have hprefixK : ∀ r, r < k → ∀ fix answer,
        ((exists_differenceFinder_searchTrace (L := L) actual).2)[r]? = some (fix, answer) →
          ideal (idealPath_traceStage
            (L := L) r fix) fix = answer := by
      intro r hr fix answer hrEntry
      exact hprefix r (by omega) fix answer hrEntry
    obtain ⟨hidealTagExists, _⟩ :=
      firstBad_tagPrefix
        actual ideal k t (.inr true) htag hprefixK
    obtain ⟨a, hidealTagQuery⟩ := hidealTagExists
    have hidealTag : ((exists_differenceFinder_searchTrace (L := L) ideal).2)[k]? =
        some (exists_differenceFinder_tagFix L t, .inr true) := by
      have hentryIdeal :=
        firstBad_entryStage
          ideal k (exists_differenceFinder_tagFix L t, a) hidealTagQuery
      have hanswer := hprefix k hki (exists_differenceFinder_tagFix L t) (.inr true) htag
      change a = ideal (idealPath_traceStage
        (L := L) k (exists_differenceFinder_tagFix L t)) (exists_differenceFinder_tagFix L t)
        at hentryIdeal
      have ha : a = .inr true := hentryIdeal.trans hanswer
      simpa only [ha] using hidealTagQuery
    obtain ⟨_, hquery⟩ :=
      firstBad_coordinatePrefix
        actual ideal k i t e.1 e.2 hki htag hidealTag
        (by simpa only [actualTrace] using hentryPair) ⟨j, hj₂, hjL, hfalse⟩
        (by
          intro r hrk hri f a hrEntry
          exact hprefix r hri f a hrEntry)
    exact ⟨_, hquery, hbadCurrent⟩

/-- Lemma used in the proof of `exists_differenceFinder_pathError`: construct the
deterministic path of correct polynomial comparisons. Every bad entry on any adaptive trace is
covered by a bad query on this path, whose number of stages fits in the allotted coin blocks. -/
private theorem pathError_idealPath
    {L p N : ℕ} (π₀ π₁ : List Bool → Bool) (A₀ A₁ : MvPolynomial (Fin L) (ZMod p))
    (test : BitString N → ℕ → List (Option Bool) → Bool ⊕ Bool) :
    ∃ Q : Finset (ℕ × List (Option Bool)),
      (∀ ρ : BitString N,
        exists_differenceFinder_pathBad π₀ π₁ A₀ A₁ (fun stage fix => test ρ stage fix) →
          ∃ query ∈ Q,
            ¬SubcubeOutcomeOK π₀ π₁ A₀ A₁ query.2 (test ρ query.1 query.2)) ∧
      Q.card ≤ 2 ^ (L + 2).size ∧
      ∀ query ∈ Q, query.1 < L + 2 := by
  classical
  let ideal : ℕ → List (Option Bool) → Bool ⊕ Bool := fun _ fix =>
    .inr (decide (∃ u : BitString L,
      (∀ (j : Fin L) (v : Bool), fix.getD j none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁))
  have hinr : ∀ stage fix, ∃ d, ideal stage fix = .inr d := by
    intro stage fix
    exact ⟨decide (∃ u : BitString L,
      (∀ (j : Fin L) (v : Bool), fix.getD j none = some v → u j = v) ∧
        eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁), rfl⟩
  have hunique : ∀ stage fix d,
      SubcubeOutcomeOK π₀ π₁ A₀ A₁ fix (.inr d) → ideal stage fix = .inr d := by
    intro stage fix d hok
    simp only [SubcubeOutcomeOK] at hok
    have hd : d = decide (∃ u : BitString L,
        (∀ (j : Fin L) (v : Bool), fix.getD j none = some v → u j = v) ∧
          eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hok
    change Sum.inr (decide (∃ u : BitString L,
        (∀ (j : Fin L) (v : Bool), fix.getD j none = some v → u j = v) ∧
          eval (bitPoint u) A₀ ≠ eval (bitPoint u) A₁)) = Sum.inr d
    exact congrArg Sum.inr hd.symm
  let Q := idealPath_queries (L := L) ideal
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro ρ hbad
    exact idealPath_firstBad
      (L := L) (p := p) π₀ π₁ A₀ A₁ (fun stage fix => test ρ stage fix) ideal
      hunique hbad
  · exact (idealPath_pathBounds
      ideal hinr).1
  · exact (idealPath_pathBounds
      ideal hinr).2

open Classical in
/-- Lemma used in the proof of `exists_differenceFinder_pathError`: for one fixed
subcube and one fixed stage, lift `T.correct` from that stage's reserved coin block to the full
concatenation of blocks. -/
private theorem pathError_fixedQueryBound
    {q : Polynomial ℕ} {P : Packing q} (T : SubcubeTester P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (p : ℕ) [Fact p.Prime] (hp : p = bertrandPrime x.fieldBound)
    (A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p))
    (h₀ : Near (keyProof P B x c₀) A₀) (h₁ : Near (keyProof P B x c₁) A₁)
    (query : ℕ × List (Option Bool)) (hstage : query.1 < x.labelBits + 2) :
    2 ^ (s + (x.labelBits + 2).size) *
        (Finset.univ.filter fun ρ : BitString (exists_differenceFinder_coins T (x, s)) =>
          ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ query.2
            (exists_differenceFinder_test T B x s c₀ c₁ ρ query.1 query.2)).card ≤
      2 ^ exists_differenceFinder_coins T (x, s) := by
  classical
  let N := exists_differenceFinder_coins T (x, s)
  let m := T.coins (x, s + (x.labelBits + 2).size)
  let start := query.1 * m
  let bad (e : List Bool) : Prop :=
    ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ query.2
      (T.proc.run B ((x, s + (x.labelBits + 2).size, c₀, c₁, query.2), e))
  have hblockEnd : start + m ≤ N := by
    dsimp [start, N, exists_differenceFinder_coins, m]
    calc
      query.1 * T.coins (x, s + (x.labelBits + 2).size) +
          T.coins (x, s + (x.labelBits + 2).size) =
          (query.1 + 1) * T.coins (x, s + (x.labelBits + 2).size) := by
        rw [Nat.add_mul]
        simp
      _ ≤ (x.labelBits + 2) * T.coins (x, s + (x.labelBits + 2).size) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hstage)
  have hstart : start ≤ N := by omega
  have htail : m ≤ N - start := by omega
  have hcorrect : 2 ^ (s + (x.labelBits + 2).size) *
      (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card ≤ 2 ^ m := by
    simpa [bad, m] using
      (T.correct B x (s + (x.labelBits + 2).size) c₀ c₁ query.2 p hp A₀ A₁ h₀ h₁)
  have htotalBlockCount :
      (Finset.univ.filter fun ρ : BitString N =>
        bad (((List.ofFn ρ).drop start).take m)).card =
        2 ^ (N - m) * (Finset.univ.filter fun ρ : BitString m =>
          bad (List.ofFn ρ)).card := by
    have hsplit := BitString.card_filter_take_drop hstart
      (fun _ : List Bool => True) (fun w : List Bool => bad (w.take m))
    have hsuffix := BitString.card_filter_take htail
      (fun w : List Bool => bad (w.take m))
    have hbaseCount :
        (Finset.univ.filter fun ρ : BitString m =>
          bad ((List.ofFn ρ).take m)).card =
        (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro ρ _
      rw [List.take_of_length_le (by simp)]
    have hsuffix' :
        (Finset.univ.filter fun ρ : BitString (N - start) =>
          bad ((List.ofFn ρ).take m)).card =
        2 ^ ((N - start) - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
      calc
        _ = (Finset.univ.filter fun ρ : BitString (N - start) =>
            bad (((List.ofFn ρ).take m).take m)).card := by
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro ρ _
          rw [List.take_take, Nat.min_self]
        _ = 2 ^ ((N - start) - m) *
            (Finset.univ.filter fun ρ : BitString m =>
              bad ((List.ofFn ρ).take m)).card := hsuffix
        _ = 2 ^ ((N - start) - m) *
            (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card :=
          congrArg (fun n => 2 ^ ((N - start) - m) * n) hbaseCount
    have hprefix : (Finset.univ.filter fun ρ : BitString start => True).card = 2 ^ start := by
      simp [BitString]
    have hexponent : start + ((N - start) - m) = N - m := by omega
    calc
      _ = (Finset.univ.filter fun ρ : BitString N =>
          True ∧ bad (((List.ofFn ρ).drop start).take m)).card := by
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro ρ _
        simp
      _ = (Finset.univ.filter fun ρ : BitString start => True).card *
          (Finset.univ.filter fun ρ : BitString (N - start) =>
            bad ((List.ofFn ρ).take m)).card := by
        simpa using hsplit
      _ = 2 ^ start * (2 ^ ((N - start) - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) := by
        rw [hprefix]
        exact congrArg (fun n => 2 ^ start * n) hsuffix'
      _ = 2 ^ (N - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
        calc
          2 ^ start * (2 ^ ((N - start) - m) *
              (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) =
              (2 ^ start * 2 ^ ((N - start) - m)) *
                (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by ac_rfl
          _ = 2 ^ (N - m) *
              (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
            rw [← pow_add, hexponent]
  have hfilter :
      (Finset.univ.filter fun ρ : BitString N =>
        ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ query.2
          (exists_differenceFinder_test T B x s c₀ c₁ ρ query.1 query.2)) =
      (Finset.univ.filter fun ρ : BitString N =>
        bad (((List.ofFn ρ).drop start).take m)) := by
    apply Finset.filter_congr
    intro ρ _
    simp only [exists_differenceFinder_test, bad, start, m]
  calc
    2 ^ (s + (x.labelBits + 2).size) *
        (Finset.univ.filter fun ρ : BitString N =>
          ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ query.2
            (exists_differenceFinder_test T B x s c₀ c₁ ρ query.1 query.2)).card =
        2 ^ (s + (x.labelBits + 2).size) *
          (2 ^ (N - m) * (Finset.univ.filter fun ρ : BitString m =>
            bad (List.ofFn ρ)).card) := by
      rw [hfilter, htotalBlockCount]
    _ = 2 ^ (N - m) * (2 ^ (s + (x.labelBits + 2).size) *
        (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) := by ring
    _ ≤ 2 ^ (N - m) * 2 ^ m := Nat.mul_le_mul_left _ hcorrect
    _ = 2 ^ N := by
      rw [← pow_add]
      congr 1
      omega

open Classical in
/-- Lemma used in the proof of `exists_differenceFinder_pathError`: union-bound a
finite family of fixed-query error sets. The exponent in each query bound pays for the family. -/
private theorem pathError_unionBound
    {α : Type} {N s k : ℕ} (Q : Finset α) (bad : α → Finset (BitString N))
    (hQ : Q.card ≤ 2 ^ k)
    (hbound : ∀ query ∈ Q,
      2 ^ (s + k) * (bad query).card ≤ 2 ^ N) :
    2 ^ s * (Q.biUnion bad).card ≤ 2 ^ N := by
  classical
  have hcard : (Q.biUnion bad).card ≤ ∑ query ∈ Q, (bad query).card := by
    have aux (S : Finset α) :
        (S.biUnion bad).card ≤ ∑ query ∈ S, (bad query).card := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert query S hquery ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hquery]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    exact aux Q
  let D := 2 ^ k
  have hDpos : 0 < D := by simp [D]
  have hterm (query : α) (hquery : query ∈ Q) :
      2 ^ s * (bad query).card ≤ 2 ^ N / D := by
    apply (Nat.le_div_iff_mul_le hDpos).2
    calc
      (2 ^ s * (bad query).card) * D = 2 ^ (s + k) * (bad query).card := by
        simp [D, pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2 ^ N := hbound query hquery
  have hsum : (∑ query ∈ Q, 2 ^ s * (bad query).card) ≤
      Q.card * (2 ^ N / D) := by
    calc
      (∑ query ∈ Q, 2 ^ s * (bad query).card) ≤
          ∑ query ∈ Q, (2 ^ N / D) :=
        Finset.sum_le_sum fun query hquery => hterm query hquery
      _ = Q.card * (2 ^ N / D) := by simp
  calc
    2 ^ s * (Q.biUnion bad).card ≤
        2 ^ s * (∑ query ∈ Q, (bad query).card) := Nat.mul_le_mul_left _ hcard
    _ = ∑ query ∈ Q, 2 ^ s * (bad query).card := by rw [Finset.mul_sum]
    _ ≤ Q.card * (2 ^ N / D) := hsum
    _ ≤ 2 ^ k * (2 ^ N / D) := Nat.mul_le_mul_right _ hQ
    _ ≤ 2 ^ N := by simpa [D] using (Nat.mul_div_le (2 ^ N) (2 ^ k))

open Classical in
/-- Lemma used in the proof of `exists_differenceFinder`: bound the chance that any test on
the adaptive search path has an incorrect outcome. Each visited level uses its own coin block at
exponent `s + (L + 2).size`; the union bound covers all four tag tests and all coordinate tests,
including the small-width cases. -/
private theorem exists_differenceFinder_pathError {q : Polynomial ℕ} {P : Packing q}
    (T : SubcubeTester P) :
    ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
      (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound → 0 < x.labelBits →
      ∀ A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p),
        Near (keyProof P B x c₀) A₀ → Near (keyProof P B x c₁) A₁ →
        2 ^ s * (Finset.univ.filter fun ρ : BitString (exists_differenceFinder_coins T (x, s)) =>
          exists_differenceFinder_pathBad (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁
            (exists_differenceFinder_test T B x s c₀ c₁ ρ)).card ≤
          2 ^ exists_differenceFinder_coins T (x, s) := by
  classical
  intro B x s c₀ c₁ p hpPrime hp hL A₀ A₁ h₀ h₁
  let badQuery : (ℕ × List (Option Bool)) →
      Finset (BitString (exists_differenceFinder_coins T (x, s))) :=
    fun query => Finset.univ.filter fun ρ =>
      ¬SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ query.2
        (exists_differenceFinder_test T B x s c₀ c₁ ρ query.1 query.2)
  obtain ⟨Q, hcover, hQ, hstage⟩ :=
    pathError_idealPath
      (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁
      (fun ρ stage fix => exists_differenceFinder_test T B x s c₀ c₁ ρ stage fix)
  have hfixed : ∀ query ∈ Q,
      2 ^ (s + (x.labelBits + 2).size) * (badQuery query).card ≤
        2 ^ exists_differenceFinder_coins T (x, s) := by
    intro query hquery
    simpa only [badQuery] using
      pathError_fixedQueryBound T B x s c₀ c₁ p hp
        A₀ A₁ h₀ h₁ query (hstage query hquery)
  have hunion := pathError_unionBound
    (N := exists_differenceFinder_coins T (x, s)) (s := s)
    (k := (x.labelBits + 2).size) Q badQuery hQ (by
      intro query hquery
      exact hfixed query hquery)
  let pathSet := Finset.univ.filter fun ρ : BitString (exists_differenceFinder_coins T (x, s)) =>
    exists_differenceFinder_pathBad (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁
      (exists_differenceFinder_test T B x s c₀ c₁ ρ)
  let unionSet := Q.biUnion badQuery
  have hsubset : pathSet ⊆ unionSet := by
    intro ρ hρ
    simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    simp only [unionSet, Finset.mem_biUnion]
    obtain ⟨query, hquery, hbad⟩ := hcover ρ hρ
    have hbad' : ρ ∈ badQuery query := by
      simp only [badQuery, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbad
    exact ⟨query, hquery, hbad'⟩
  have hcard := Finset.card_le_card hsubset
  calc
    2 ^ s * pathSet.card ≤ 2 ^ s * unionSet.card := Nat.mul_le_mul_left _ hcard
    _ ≤ 2 ^ exists_differenceFinder_coins T (x, s) := by
      simpa only [unionSet] using hunion

/-- Node 7.5 (the first difference; CCC 2015, Claim 4.9). Descend along the order `≺`: test the
subcubes of the four tags in the order `1, 2, 3, 0`, and then, inside the first tag found
different, the subcubes in which the next coordinate from the most significant one is `0`, going
to `0` if a difference is found and to `1` otherwise; a refused test refuses the search. Each of
the at most `L + 2` levels uses its own block of coins and the error exponent
`s + (L + 2).size`, and the error is bounded by comparison with the path taken when every test
is correct. -/
theorem SubcubeTester.exists_differenceFinder {P : Packing q} (T : SubcubeTester P) :
    Nonempty (DifferenceFinder P) := by
  classical
  obtain ⟨program, hcoins, hprogram, hrun⟩ := exists_differenceFinder_oracleProgram T
  refine ⟨{
    coins := exists_differenceFinder_coins T
    program := program
    coins_polyTime := hcoins
    program_polyTime := hprogram
    correct := ?_ }⟩
  intro B x s c₀ c₁ p _ hp hL A₀ A₁ h₀ h₁
  have hpathBound := exists_differenceFinder_pathError T B x s c₀ c₁ p hp hL A₀ A₁ h₀ h₁
  have hsubset :
      (Finset.univ.filter fun ρ : BitString (exists_differenceFinder_coins T (x, s)) =>
        ¬DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁
          (OracleComp.interpret (m := Id) (languageOracle B)
            (program ((x, s, c₀, c₁), List.ofFn ρ)))) ⊆
      (Finset.univ.filter fun ρ : BitString (exists_differenceFinder_coins T (x, s)) =>
        exists_differenceFinder_pathBad (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁
          (exists_differenceFinder_test T B x s c₀ c₁ ρ)) := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    by_contra hgood
    have hok : ∀ e ∈ (exists_differenceFinder_searchTrace (L := x.labelBits)
        (exists_differenceFinder_test T B x s c₀ c₁ ρ)).2,
        SubcubeOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ e.1 e.2 := by
      intro e he
      by_contra hbad
      exact hgood ⟨e, he, hbad⟩
    have hsearch := exists_differenceFinder_idealPath
      (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ h₀.1 h₁.1
      (exists_differenceFinder_test T B x s c₀ c₁ ρ) hok
    have hr := hrun B x s c₀ c₁ ρ
    rw [hr] at hρ
    exact hρ hsearch
  have hcard := Finset.card_le_card hsubset
  exact le_trans (Nat.mul_le_mul_left (2 ^ s) hcard) hpathBound

end Cslib.Complexity.MIP
