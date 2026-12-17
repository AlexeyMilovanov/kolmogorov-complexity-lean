/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.PCP.Round
public import KolmogorovFrontier.RandomStringsOracle.Succinct.LexMax

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
-- needs the private definition `verifyChallenges` of `ArithmeticRound`
import all CslibFrontier.Computability.Complexity.Classes.MIP.ArithmeticRound

/-!
# Soundness of the round in decoding form

The library proves soundness of the arithmetic test for unsatisfiable formulas. The selector
needs more: a proof that the round accepts with high probability is close to a multilinear
polynomial whose Boolean values **are a satisfying assignment**. The clause algebra gives this
for a fixed polynomial: if the base constraint of `A` vanishes at all Boolean points, then the
assignment `b ↦ decide (A b = 1)` satisfies the formula. Hence the arithmetic test rejects, with
the probability of the library's bound, every proof whose nearby polynomial has a non-satisfying
assignment.

## Main results

* `Cslib.Complexity.MIP.eval_toCNF_decide_of_forall_eval_base_eq_zero`: the clause algebra.
* `Cslib.Complexity.MIP.acceptProb_arithmeticRound_le_of_eval_ne`: fixed-assignment soundness of
  the arithmetic test.
* `Cslib.Complexity.MIP.exists_decoded_of_lt_acceptProb_proofRound`: decoding.
* `Cslib.Complexity.MIP.IsLexMaxSat.first_difference`: the decision rule at the first difference.
-/

public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open MvPolynomial Probability Turing.MultiTapeTM
open scoped ENNReal

/-- Clause algebra, with the witness explicit. If the base constraint of a
polynomial `A` over a field vanishes at every Boolean point, then the assignment
`b ↦ decide (A b = 1)` satisfies the formula of the circuit. -/
theorem eval_toCNF_decide_of_forall_eval_base_eq_zero {Q L : ℕ} {F : Type} [Field F]
    [DecidableEq F] (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) F)
    (hA : ∀ y : Fin (Q + c.size) → Bool,
      MvPolynomial.eval (bitPoint y) (gateTracePoly F c * clauseUnsatPoly c A) = 0) :
    (SuccinctVerifier.toCNF c).eval
      (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) = true := by
  classical
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
  intro idx
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  let trace := evalCode interpretation false (List.ofFn idx) c.code.1
  let w : Fin c.size → Bool := fun j => trace.getD (Q + j.val) false
  have hw : ∀ j : Fin c.size, w j = trace.getD (Q + j.val) false := fun _ => rfl
  have h0 := hA (Fin.append idx w)
  rw [map_mul, eval_gateTracePoly_bitPoint] at h0
  split_ifs at h0 with hok
  · rw [one_mul, eval_clauseUnsatPoly_trace c A idx hw] at h0
    obtain ⟨r, -, hr0⟩ := Finset.prod_eq_zero_iff.mp h0
    refine ⟨r, ?_⟩
    dsimp only at hr0
    cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r)
    · rw [hs] at hr0
      simp only [Bool.false_eq_true, ↓reduceIte] at hr0
      simp [hr0]
    · rw [hs] at hr0
      simp only [↓reduceIte, sub_eq_zero] at hr0
      simp [hr0.symm]
  · exact absurd hw hok

/-- Over a uniform pair of challenge vectors, the probability that the sumcheck transcript is
accepted with a claim equal to the tableau constraint polynomial is small when the Boolean values
of `A` are not a satisfying assignment. -/
private theorem toOuterMeasure_transcript_claim_le_of_eval_ne
    {Q L p d : ℕ} [Fact p.Prime] (c : Circuit signature Q (3 * (L + 1)))
    {A : MvPolynomial (Fin L) (ZMod p)} (hA : A ∈ restrictDegree (Fin L) (ZMod p) 1)
    (hbad : (SuccinctVerifier.toCNF c).eval
      (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) ≠ true)
    (hd : 1 + 3 * c.size + 3 * (L + 1) ≤ d)
    (π : List Bool → Bool) (w : ℕ) :
    (PMF.uniformOfFintype
      ((Fin (Q + c.size) → ZMod p) × (Fin (Q + c.size) → ZMod p))).toOuterMeasure
      {rz | let s := SumcheckProof.transcript π p (List.ofFn fun i => (rz.1 i).val) d w
              (List.ofFn fun i => (rz.2 i).val)
            s.ok = true ∧ (s.claim : ZMod p) =
              eval rz.2 (tableauConstraintPoly c A rz.1)} ≤
      (Q + c.size : ℕ) * ((d : ℝ≥0∞) + 1) / p := by
  classical
  let R := Q + c.size
  let bad : Set (Fin R → ZMod p) :=
    {r | Cslib.Interactive.Sumcheck.partialSum (tableauConstraintPoly c A r) Fin.elim0 = 0}
  have hdeg := fun r v => (tableauConstraintPoly_degreeOf_le c hA r v).trans hd
  let E : MvPolynomial (Fin R) (ZMod p) :=
    multilinearExtension fun y =>
      MvPolynomial.eval (bitPoint y) (gateTracePoly (ZMod p) c * clauseUnsatPoly c A)
  have hE_ne : E ≠ 0 := by
    intro h0
    have hall : ∀ y : Fin R → Bool,
        MvPolynomial.eval (bitPoint y) (gateTracePoly (ZMod p) c * clauseUnsatPoly c A) = 0 := by
      intro y
      have h := congrArg (MvPolynomial.eval (bitPoint y)) h0
      simpa [E, eval_multilinearExtension] using h
    exact hbad (eval_toCNF_decide_of_forall_eval_base_eq_zero c A hall)
  have hEdeg : E.totalDegree ≤ R := by
    apply (totalDegree_multilinearExtension_le (R := ZMod p) fun y : Fin R → Bool =>
      MvPolynomial.eval (bitPoint y) (gateTracePoly (ZMod p) c * clauseUnsatPoly c A)).trans
    simp
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hE_ne hEdeg
  have hcard :
      ((Finset.univ : Finset (Fin R → ZMod p)).filter fun r =>
        Cslib.Interactive.Sumcheck.partialSum (tableauConstraintPoly c A r) Fin.elim0 = 0).card *
          Fintype.card (ZMod p) ≤ R * Fintype.card (ZMod p) ^ R := by
    simpa only [E, partialSum_tableauConstraintPoly_eq] using hsz
  have hzero : (PMF.uniformOfFintype (Fin R → ZMod p)).toOuterMeasure bad ≤
      (R : ℝ≥0∞) / p := by
    rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le
        (Or.inl (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (by simp),
      ← ENNReal.mul_div_right_comm,
      ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard ⊢
    exact_mod_cast hcard
  rw [← PMF.uniformOfFintype_prod]
  refine (PMF.toOuterMeasure_bind_le_add _ _ bad _ ((R : ℝ≥0∞) * (d / p)) ?_).trans ?_
  · intro r _ hr
    rw [PMF.toOuterMeasure_map_apply]
    have hfalse : Cslib.Interactive.Sumcheck.partialSum
        (tableauConstraintPoly c A r) Fin.elim0 ≠ 0 := by
      simpa [bad] using hr
    simpa only [Set.preimage, Set.mem_ofPred_eq] using
      SumcheckProof.transcript_sound (tableauConstraintPoly c A r) (hdeg r) hfalse π
        (List.ofFn fun i => (r i).val) w
  · calc
      _ ≤ R / (p : ℝ≥0∞) + R * ((d : ℝ≥0∞) / p) := add_le_add hzero le_rfl
      _ = _ := by simp [R, div_eq_mul_inv, mul_add, add_mul, mul_assoc, add_comm]

/-- Fixed-assignment soundness of the arithmetic test. The bound of the
library's `acceptProb_arithmeticRound_le`, under the hypothesis that the Boolean values of the
multilinear polynomial `A` are not a satisfying assignment, in place of unsatisfiability of the
formula. -/
theorem acceptProb_arithmeticRound_le_of_eval_ne (π : List Bool → Bool) {p : ℕ} [Fact p.Prime]
    {x : Succinct3CNFInstance} (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1)))
    (hc : c.code = x.code) {A : MvPolynomial (Fin x.labelBits) (ZMod p)}
    (hA : A ∈ restrictDegree _ _ 1)
    (hbad : (SuccinctVerifier.toCNF c).eval
      (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) ≠ true)
    (hp : x.labelBits + 1 < p) (precision : ℕ) :
    acceptProb (arithmeticRound x p precision) (Prover.ofProof π) ≤
      (x.sumcheckVars : ℝ≥0∞) * (x.sumcheckDegree + 1) / p +
        3 * ((x.labelBits + 1 : ℝ≥0∞) * hammingDist (proofPoint π p) (fun y => eval y A) /
          p ^ x.labelBits + 1 / 2 ^ precision) + (1 / 2 ^ precision + 1 / 2 ^ precision) := by
  let R := x.clauseBits + c.size
  let ν := PMF.uniformOfFintype ((Fin R → ZMod p) × (Fin R → ZMod p))
  let words (v : Fin R → ZMod p) := List.ofFn fun i => (v i).val
  let encode (v : (Fin R → ZMod p) × (Fin R → ZMod p)) := (words v.1, words v.2)
  let kernel (v : List ℕ × List ℕ) :=
    ((Prover.ofProof π).run (verifyChallenges x p precision v.1 v.2) ()).map Prod.fst
  let bad := {rz : (Fin R → ZMod p) × (Fin R → ZMod p) |
    let t := SumcheckProof.transcript π p (words rz.1) x.sumcheckDegree p.size (words rz.2)
    t.ok = true ∧ (t.claim : ZMod p) = eval rz.2 (tableauConstraintPoly c A rz.1)}
  let ε : ℝ≥0∞ := (x.labelBits + 1 : ℝ≥0∞) *
    hammingDist (proofPoint π p) (fun y => eval y A) / p ^ x.labelBits + 1 / 2 ^ precision
  have htest := toOuterMeasure_transcript_claim_le_of_eval_ne c hA hbad
    (Succinct3CNFInstance.sumcheckDegree_eq c hc).ge π p.size
  have hbadMeasure : ν.toOuterMeasure bad ≤
      (R : ℝ≥0∞) * (x.sumcheckDegree + 1) / p := htest
  have hideal : ((ν.map encode).bind kernel).toOuterMeasure {true} ≤
      ν.toOuterMeasure bad + 3 * ε := by
    rw [_root_.PMF.bind_map]
    apply Probability.PMF.toOuterMeasure_bind_le_add _ _ bad
    rintro ⟨r, z⟩ _ hg
    let rv := words r
    let zv := words z
    let t := SumcheckProof.transcript π p rv x.sumcheckDegree p.size zv
    change (((Prover.ofProof π).run (verifyChallenges x p precision rv zv) ()).map
      Prod.fst).toOuterMeasure {true} ≤ _
    rw [_root_.PMF.toOuterMeasure_apply_singleton]
    simp only [verifyChallenges, Prover.run_bind, SumcheckProof.run_verifyRounds,
      _root_.PMF.pure_bind]
    change (((Prover.ofProof π).run (if t.ok then _ else pure false) ()).map Prod.fst true) ≤ _
    cases hok : t.ok with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hn : eval z (tableauConstraintPoly c A r) ≠ (t.claim : ZMod p) :=
        fun he => hg ⟨hok, he.symm⟩
      exact acceptProb_checkTerminal_of_wrong_claim π c hc A r z t.claim precision hp
        (Code.isMultilinear_eval_of_mem_restrictDegree hA) hn
  have hsample := (closeTo_sampleTableauChallenges R p precision).bind_left kernel {true}
  have hrun : acceptProb (arithmeticRound x p precision) (Prover.ofProof π) =
      ((ProbComp.eval (sampleTableauChallenges R p precision)).bind kernel).toOuterMeasure
        {true} := by
    simp only [acceptProb, arithmeticRound, Prover.run_bind, Prover.run_sample,
      _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.map_bind, _root_.PMF.bind_map,
      sumcheckVars_eq c hc]
    rfl
  rw [hrun, sumcheckVars_eq c hc]
  exact hsample.trans (add_le_add (hideal.trans (add_le_add hbadMeasure le_rfl)) le_rfl)

/-- Decoding. If the round accepts a proof with probability greater than
`1 - 1 / (2 · axisGapDenominator L)`, then the point table of the proof is close to a multilinear
polynomial whose Boolean values are a satisfying assignment. Here `p` is the prime of the
instance. -/
theorem exists_decoded_of_lt_acceptProb_proofRound (π : List Bool → Bool)
    {x : Succinct3CNFInstance} {p : ℕ} [Fact p.Prime] (hp : p = bertrandPrime x.fieldBound)
    (hL : 0 < x.labelBits) (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1)))
    (hc : c.code = x.code)
    (hacc : 1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ <
      acceptProb (proofRound x) (Prover.ofProof π)) :
    ∃ A ∈ restrictDegree (Fin x.labelBits) (ZMod p) 1,
      (hammingDist (proofPoint π p) (fun y => eval y A) : ℝ) <
        (p : ℝ) ^ x.labelBits / (100 * (x.labelBits + 1)) ∧
      (SuccinctVerifier.toCNF c).eval
        (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) = true := by
  classical
  by_contra hno
  have hbad : ∀ A, A ∈ restrictDegree (Fin x.labelBits) (ZMod p) 1 →
      (hammingDist (proofPoint π p) (fun y => eval y A) : ℝ) <
        (p : ℝ) ^ x.labelBits / (100 * (x.labelBits + 1)) →
      (SuccinctVerifier.toCNF c).eval
        (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) ≠ true := by
    intro A hA hdist hsat
    exact hno ⟨A, hA, hdist, hsat⟩
  have : NeZero x.labelBits := ⟨hL.ne'⟩
  obtain ⟨_, hfield, _⟩ := bertrandPrime_spec x.fieldBound_pos.ne'
  rw [← hp] at hfield
  change 1000 * (x.labelBits + 1) ^ 3 +
    100 * (x.sumcheckVars + 1) * (x.sumcheckDegree + 1) < p at hfield
  have hq : 1000 * (x.labelBits + 1) ^ 3 ≤ p := by omega
  have hsmall : x.labelBits + 1 < p := by
    have := Nat.le_self_pow (a := x.labelBits + 1) (by decide : 3 ≠ 0)
    omega
  have hprime : 0 < p := by omega
  have hvalid : (x.valid && decide (0 < x.labelBits)) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact x.valid_eq_true_iff.mpr ⟨c, hc⟩
    · simp [hL]
  have hnear : ∀ A ∈ restrictDegree (Fin x.labelBits) (ZMod p) 1,
      (hammingDist (proofPoint π p) (fun y => MvPolynomial.eval y A) : ℝ) <
        p ^ x.labelBits / (100 * (x.labelBits + 1)) →
      ((((Prover.ofProof π).run (arithmeticRound x p (4 * axisGapDenominator x.labelBits).size) ()
          ).map Prod.fst) true).toReal ≤ 1 / 2 := by
    intro A hA hdist
    have hreal := ENNReal.ofReal_le_ofReal (arithmeticError_le_half hfield hdist)
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hreal
    have h := (acceptProb_arithmeticRound_le_of_eval_ne π c hc hA (hbad A hA hdist) hsmall
      (4 * axisGapDenominator x.labelBits).size).trans hreal
    unfold acceptProb at h
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (by norm_num) h
  have hbound : acceptProb (proofRound x) (Prover.ofProof π) ≤
      1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ := by
    change (((Prover.ofProof π).run (proofRound x) ()).map Prod.fst) true ≤ _
    simp only [proofRound, hvalid, ↓reduceIte, hp.symm, Nat.cast_mul, Nat.cast_ofNat]
    exact axisAnd_accept_le π hq (arithmeticRound x p (4 * axisGapDenominator x.labelBits).size)
      hnear
  exact (not_lt_of_ge hbound) hacc

/-- Uniqueness of the nearby polynomial. Two multilinear polynomials that are both close to the
point table of one proof are equal. -/
theorem eq_of_hammingDist_proofPoint_lt (π : List Bool → Bool) {n p : ℕ} [Fact p.Prime]
    (hp : n + 1 < p) {A A' : MvPolynomial (Fin n) (ZMod p)}
    (hA : A ∈ restrictDegree (Fin n) (ZMod p) 1) (hA' : A' ∈ restrictDegree (Fin n) (ZMod p) 1)
    (hd : (hammingDist (proofPoint π p) (fun y => eval y A) : ℝ) <
      (p : ℝ) ^ n / (100 * (n + 1)))
    (hd' : (hammingDist (proofPoint π p) (fun y => eval y A') : ℝ) <
      (p : ℝ) ^ n / (100 * (n + 1))) :
    A = A' := by
  let D : MvPolynomial (Fin n) (ZMod p) := A - A'
  have hDmem : D ∈ restrictDegree (Fin n) (ZMod p) 1 := by
    dsimp [D]
    exact Submodule.sub_mem _ hA hA'
  have hdeg (i : Fin n) : D.degreeOf i ≤ 1 := by
    rw [degreeOf_le_iff]
    intro s hs
    exact (mem_restrictDegree _ _ _).mp hDmem s hs i
  by_contra hne
  have hDnz : D ≠ 0 := by
    intro h
    apply hne
    exact sub_eq_zero.mp (by simpa [D] using h)
  let f : (Fin n → ZMod p) → ZMod p := fun x => eval x A
  let g : (Fin n → ZMod p) → ZMod p := fun x => eval x A'
  have htri := hammingDist_triangle f (proofPoint π p) g
  have htriR : (hammingDist f g : ℝ) ≤
      (hammingDist f (proofPoint π p) : ℝ) + (hammingDist (proofPoint π p) g : ℝ) := by
    exact_mod_cast htri
  rw [hammingDist_comm f (proofPoint π p)] at htriR
  have hdistUpper : (hammingDist f g : ℝ) < (p : ℝ)^n / (50 * (n + 1)) := by
    have hs := add_lt_add hd hd'
    have hs' : (hammingDist (proofPoint π p) f : ℝ) +
        (hammingDist (proofPoint π p) g : ℝ) < (p : ℝ)^n / (50 * (n + 1)) := by
      calc
        _ < (p : ℝ)^n / (100 * (n + 1)) + (p : ℝ)^n / (100 * (n + 1)) := hs
        _ = (p : ℝ)^n / (50 * (n + 1)) := by field_simp; ring
    exact htriR.trans_lt hs'
  let Z : Finset (Fin n → ZMod p) := Finset.univ.filter fun x => eval x D = 0
  have hszRaw := MvPolynomial.schwartz_zippel_sum_degreeOf hDnz (fun _ : Fin n => Finset.univ)
  have hsz : (Z.card : ℚ≥0) / (p : ℚ≥0)^n ≤
      (n : ℚ≥0) / (p : ℚ≥0) := by
    have hsz' : (Z.card : ℚ≥0) / (p : ℚ≥0)^n ≤
        ∑ i : Fin n, (D.degreeOf i : ℚ≥0) / (p : ℚ≥0) := by
      simpa [Z, ZMod.card] using hszRaw
    calc
      (Z.card : ℚ≥0) / (p : ℚ≥0)^n ≤
          ∑ i : Fin n, (D.degreeOf i : ℚ≥0) / (p : ℚ≥0) := hsz'
      _ ≤ ∑ _i : Fin n, (1 : ℚ≥0) / (p : ℚ≥0) := by
        apply Finset.sum_le_sum
        intro i hi
        gcongr
        exact_mod_cast hdeg i
      _ = (n : ℚ≥0) / (p : ℚ≥0) := by simp [div_eq_mul_inv, Finset.sum_const]
  have hzeroR : (Z.card : ℝ) / (p : ℝ)^n ≤ (n : ℝ) / (p : ℝ) := by
    have h := (NNRat.cast_le (K := ℝ)).2 hsz
    simpa [NNRat.cast_div] using h
  have hagree :
      (Finset.univ.filter fun x : Fin n → ZMod p => eval x A = eval x A').card = Z.card := by
    dsimp [Z]
    congr 1
    ext x
    simp [D, eval_sub, sub_eq_zero]
  have hcard : Fintype.card (Fin n → ZMod p) = p^n := by
    simp [ZMod.card]
  have hcount := card_filter_eq_add_hammingDist f g
  rw [hagree, hcard] at hcount
  have hcountR : (Z.card : ℝ) + (hammingDist f g : ℝ) = (p : ℝ)^n := by
    exact_mod_cast hcount
  have hpR : (n : ℝ) + 1 < (p : ℝ) := by exact_mod_cast hp
  have hpRpos : 0 < (p : ℝ) := by linarith
  have hpNat : n + 2 ≤ p := by omega
  have hpR2 : (n : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hpNat
  have hnum : (2 : ℝ) * p ≤ (p - n) * ((n : ℝ) + 2) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (show (0 : ℝ) ≤ p - n - 2 by linarith)]
  have hfrac : (2 : ℝ) / ((n : ℝ) + 2) ≤ 1 - (n : ℝ) / p := by
    calc
      (2 : ℝ) / ((n : ℝ) + 2) ≤ (p - n) / p := by
        exact (div_le_div_iff₀ (by positivity) hpRpos).2 hnum
      _ = 1 - (n : ℝ) / p := by field_simp
  have hfrac' : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 - (n : ℝ) / p := by
    exact (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hfrac
  have hzeroLe : (Z.card : ℝ) ≤ (n : ℝ) / p * p^n :=
    (div_le_iff₀ (by positivity)).mp hzeroR
  have hpowPos : (0 : ℝ) < p^n := by positivity
  have hdistLower : p^n / ((n : ℝ) + 2) ≤ (hammingDist f g : ℝ) := by
    have heq : (hammingDist f g : ℝ) = p^n - (Z.card : ℝ) := by linarith [hcountR]
    rw [heq]
    calc
      p^n / ((n : ℝ) + 2) = p^n * (1 / ((n : ℝ) + 2)) := by ring
      _ ≤ p^n * (1 - (n : ℝ) / p) :=
        mul_le_mul_of_nonneg_left hfrac' (by positivity)
      _ = p^n - (n : ℝ) / p * p^n := by ring
      _ ≤ p^n - (Z.card : ℝ) := by linarith [hzeroLe]
  have hden : (n : ℝ) + 2 < 50 * ((n : ℝ) + 1) := by
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have hsmall : p^n / (50 * ((n : ℝ) + 1)) < p^n / ((n : ℝ) + 2) := by
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith [hden, hpowPos])
  linarith [hdistUpper, hdistLower, hsmall]

/-- Decision rule. Let `σ` be the largest satisfying assignment and let `a` assign
field values to the variables so that `b ↦ decide (a b = 1)` is a satisfying assignment. At the
first variable `v` at which `a` differs from the values of `σ`, either `σ v` is `true` and
`a v ≠ 1`, or `σ v` is `false` and `a v` is neither `0` nor `1`. -/
theorem IsLexMaxSat.first_difference {L : ℕ} {F : Type} [Field F] [DecidableEq F]
    {φ : CNF (BitString L)} {σ : BitString L → Bool} (hσ : IsLexMaxSat φ σ)
    (a : BitString L → F) (ha : φ.eval (fun b => decide (a b = 1)) = true) (v : BitString L)
    (hv : a v ≠ if σ v then 1 else 0)
    (hbefore : ∀ u, VarLT u v → a u = if σ u then 1 else 0) :
    (σ v = true ∧ a v ≠ 1) ∨ (σ v = false ∧ a v ≠ 0 ∧ a v ≠ 1) := by
  cases hσv : σ v with
  | false =>
      have hav0 : a v ≠ 0 := by simpa [hσv] using hv
      have hav1 : a v ≠ 1 := by
        intro hav
        let τ : BitString L → Bool := fun b => decide (a b = 1)
        have hτsat : φ.eval τ = true := by simpa [τ] using ha
        have hτv : τ v = true := by simp [τ, hav]
        have hτne : τ ≠ σ := by
          intro h
          have h' := congrFun h v
          rw [hτv, hσv] at h'
          cases h'
        obtain ⟨w, hτw, hσw, hw⟩ := hσ.2 τ hτsat hτne
        have horder : VarLT w v ∨ w = v ∨ VarLT v w := by
          rcases labelLT_trichotomous (Nat.ofBits w) (Nat.ofBits v) with hlt | heq | hgt
          · exact Or.inl hlt
          · right
            left
            have hfin : Cslib.BitString.equivFin L w = Cslib.BitString.equivFin L v := by
              apply Fin.ext
              simpa only [Cslib.BitString.val_equivFin_eq_ofBits] using heq
            exact (Cslib.BitString.equivFin L).injective hfin
          · exact Or.inr (Or.inr hgt)
        rcases horder with hwv | hwEq | hvw
        · have haw : a w = 1 := by
            calc
              a w = if σ w then 1 else 0 := hbefore w hwv
              _ = 1 := by simp [hσw]
          have hτw' : τ w = true := by simp [τ, haw]
          rw [hτw'] at hτw
          cases hτw
        · subst w
          rw [hσv] at hσw
          cases hσw
        · have hEq := hw v hvw
          rw [hτv, hσv] at hEq
          cases hEq
      exact Or.inr ⟨rfl, hav0, hav1⟩
  | true =>
      have hav1 : a v ≠ 1 := by simpa [hσv] using hv
      exact Or.inl ⟨rfl, hav1⟩

end Cslib.Complexity.MIP
