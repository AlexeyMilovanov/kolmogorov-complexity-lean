/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.CorrectionProbability
public import Mathlib.Computability.Partrec
public import KolmogorovFrontier.RandomStringsOracle.PCP.Round
public import KolmogorovFrontier.RandomStringsOracle.Succinct.LexMax
import CslibFrontier.Probability.PMF.Bind
import KolmogorovFrontier.RandomStringsOracle.PCP.TableSearch
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.Primrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# The honest table of the largest satisfying assignment

An *honest table* of an assignment `σ` of a succinct instance is a proof whose point table is the
multilinear extension of `σ` over the prime field of the instance, which the round accepts with
probability one, and on which the correction procedure returns the value of the extension at
every point with probability one. Every satisfying assignment has an honest table; the round and
the correction procedure read only words of polynomially bounded length, so the table may be cut
off at that length. The largest satisfying assignment is computable from the instance word, and a
bounded search over the finitely many cut-off tables gives a computable honest table.

## Main definitions

* `Cslib.Complexity.MIP.assignmentPoly`, `Cslib.Complexity.MIP.ExactCorrection`,
  `Cslib.Complexity.MIP.IsHonestTable`, `Cslib.Complexity.MIP.IsLexMaxProof`.

## Main results

* `Cslib.Complexity.MIP.exists_isHonestTable`: an honest table of a satisfying assignment.
* `Cslib.Complexity.MIP.exists_isHonestTable_truncate`: honest tables cut off at a polynomial
  length.
* `Cslib.Complexity.MIP.exists_computable_lexMaxTable`: the largest satisfying assignment is
  computable.
* `Cslib.Complexity.MIP.exists_computable_isHonestTable`: a computable honest table, by bounded
  search.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Code Cslib.Interactive
  Cslib.Logic.PL
open MvPolynomial Probability Turing.MultiTapeTM
open QBFProtocol
open Cslib.Encoding (encNat)
open scoped ENNReal

/-- The multilinear extension over `ZMod p` of an assignment of the variables, with `true` read
as `1` and `false` as `0`. -/
noncomputable def assignmentPoly {L : ℕ} (p : ℕ) (σ : BitString L → Bool) :
    MvPolynomial (Fin L) (ZMod p) :=
  multilinearExtension fun b => bitVal (ZMod p) (σ b)

/-- The correction procedure on the proof `π` returns the value of `A` at every point of the
field with probability one, at every precision. -/
def ExactCorrection {L p : ℕ} (π : List Bool → Bool) (A : MvPolynomial (Fin L) (ZMod p)) :
    Prop :=
  ∀ (z : Fin L → ZMod p) (precision : ℕ),
    (((Prover.ofProof π).run
      (correctPoint p L precision (List.ofFn fun j => (z j).val)) ()).map Prod.fst)
        (some (eval z A).val) = 1

/-- The proof `π` is an honest table of the assignment `σ` of the instance `x`: the round accepts
it with probability one, and over the prime field of the instance its point table is the
multilinear extension of `σ` and the correction procedure is exact for that extension. -/
def IsHonestTable (x : Succinct3CNFInstance) (σ : BitString x.labelBits → Bool)
    (π : List Bool → Bool) : Prop :=
  acceptProb (proofRound x) (Prover.ofProof π) = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound →
      proofPoint π p = (fun z => eval z (assignmentPoly p σ)) ∧
        ExactCorrection π (assignmentPoly p σ)

/-- A satisfying Boolean assignment
makes the arithmetized clause constraint vanish at every Boolean tableau point when its own
multilinear extension is used. -/
private lemma eval_gateTracePoly_mul_clauseUnsatPoly_eq_zero {Q L p : ℕ} [Fact p.Prime]
    (c : Circuit signature Q (3 * (L + 1))) (σ : BitString L → Bool)
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    ∀ y : Fin (Q + c.size) → Bool,
      MvPolynomial.eval (bitPoint y)
        (gateTracePoly (ZMod p) c * clauseUnsatPoly c (assignmentPoly p σ)) = 0 := by
  intro y
  obtain ⟨idx, w, rfl⟩ : ∃ (idx : Fin Q → Bool) (w : Fin c.size → Bool),
      y = Fin.append idx w :=
    ⟨fun i => y (Fin.castAdd c.size i), fun j => y (Fin.natAdd Q j), by
      funext u
      induction u using Fin.addCases with
      | left i => simp
      | right j => simp⟩
  rw [map_mul, eval_gateTracePoly_bitPoint]
  split_ifs with htrace
  · rw [one_mul, eval_clauseUnsatPoly_trace c _ idx htrace]
    have hclause : (SuccinctVerifier.clause c idx).eval σ = true := by
      rw [SuccinctVerifier.eval_toCNF_eq_true_iff] at hσ
      exact hσ idx
    obtain ⟨r, hr⟩ := (SuccinctVerifier.eval_clause_eq_true_iff c σ idx).1 hclause
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    dsimp only
    rw [assignmentPoly, eval_multilinearExtension]
    cases hs : c.eval interpretation idx (SuccinctVerifier.signWire L r) <;>
      simp [hs, hr, bitVal]
  · exact zero_mul _

/-- Vanishing of the base constraint on
the Boolean cube makes every external sum-check claim zero. -/
private lemma partialSum_tableauConstraintPoly_eq_zero {Q L p : ℕ} [Fact p.Prime]
    (c : Circuit signature Q (3 * (L + 1))) (A : MvPolynomial (Fin L) (ZMod p))
    (hbase : ∀ y : Fin (Q + c.size) → Bool,
      MvPolynomial.eval (bitPoint y)
        (gateTracePoly (ZMod p) c * clauseUnsatPoly c A) = 0) :
    ∀ r : Fin (Q + c.size) → ZMod p,
      Sumcheck.partialSum (tableauConstraintPoly c A r) Fin.elim0 = 0 := by
  intro r
  rw [partialSum_tableauConstraintPoly_eq, eval_multilinearExtension_eq_sum]
  simp [hbase]

/-- One multilinear polynomial whose
tableau constraint vanishes on the Boolean cube has a static proof table with correct point,
axis, correction, and sum-check answers. -/
private lemma exists_proof_layers_of_base_eq_zero (x : Succinct3CNFInstance)
    (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))) (hc : c.code = x.code)
    {p : ℕ} [Fact p.Prime] [NeZero x.labelBits]
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hA : A ∈ restrictDegree (Fin x.labelBits) (ZMod p) 1)
    (hbase : ∀ y : Fin (x.clauseBits + c.size) → Bool,
      MvPolynomial.eval (bitPoint y)
        (gateTracePoly (ZMod p) c * clauseUnsatPoly c A) = 0) :
    ∃ π : List Bool → Bool,
      proofPoint π p = (fun z => MvPolynomial.eval z A) ∧
      (∀ precision, (Prover.ofProof π).run (axisRound x.labelBits p precision) () =
        PMF.pure (true, ())) ∧
      (∀ y v : Fin x.labelBits → ZMod p,
        correctionAnswer π y v = some (MvPolynomial.eval y A).val) ∧
      ExactCorrection π A ∧
      ∀ r z : Fin (x.clauseBits + c.size) → ZMod p,
        let s := SumcheckProof.transcript π p (List.ofFn fun j => (r j).val)
          x.sumcheckDegree p.size (List.ofFn fun j => (z j).val)
        s.ok = true ∧ (s.claim : ZMod p) = MvPolynomial.eval z (tableauConstraintPoly c A r) := by
  classical
  have hzero := partialSum_tableauConstraintPoly_eq_zero (p := p) c A hbase
  have hf := isMultilinear_eval_of_mem_restrictDegree hA
  obtain ⟨lines, hlines⟩ := exists_axisTable_of_mem_restrictDegree hA
  let correction := extendCorrectionTable hf (fun _ => 0)
  let other := extendAxisTable (fun z => MvPolynomial.eval z A) lines correction
  let point (ext : List ℕ) (j : Fin (x.clauseBits + c.size)) : ZMod p := ext.getD j 0
  let P (ext : List ℕ) := tableauConstraintPoly c A (point ext)
  have hP : ∀ ext j, (P ext).degreeOf j ≤ x.sumcheckDegree := by
    intro ext j
    unfold P
    rw [Succinct3CNFInstance.sumcheckDegree_eq c hc]
    exact tableauConstraintPoly_degreeOf_le c hA (point ext) j
  obtain ⟨π, hrows, hrest⟩ :=
    SumcheckProof.exists_proof_transcript_complete P other hP
  have htranscript : ∀ r z : Fin (x.clauseBits + c.size) → ZMod p,
      let s := SumcheckProof.transcript π p (List.ofFn fun j => (r j).val) x.sumcheckDegree
        p.size (List.ofFn fun j => (z j).val)
      s.ok = true ∧ (s.claim : ZMod p) = MvPolynomial.eval z (tableauConstraintPoly c A r) := by
    intro r z
    let ext := List.ofFn fun j : Fin (x.clauseBits + c.size) => (r j).val
    have hext : point ext = r := by
      funext j
      simp [point, ext]
    have hpartial : Sumcheck.partialSum (P ext) Fin.elim0 = 0 := by
      change Sumcheck.partialSum (tableauConstraintPoly c A (point ext)) Fin.elim0 = 0
      rw [hext]
      exact hzero r
    have htrans := hrows ext p.size (fun j => (z j).val)
      (Nat.le_of_lt (Nat.lt_size_self p)) hpartial
    constructor
    · exact htrans.1
    · simpa only [P, point, hext, ZMod.natCast_zmod_val] using htrans.2
  have haxisReads : ∀ key, key.take 2 ≠ [true, true] →
      ProofWord.value π key p.size = other key % 2 ^ p.size := by
    intro key hk
    apply hrest key p.size
    intro htag
    apply hk
    simpa only [List.take_take, show min 2 3 = 2 by decide,
      List.take_succ_cons, List.take_zero] using congrArg (List.take 2) htag
  obtain ⟨hpoint, haxis⟩ := hlines correction π haxisReads
  have hcorrectAnswer : ∀ y v : Fin x.labelBits → ZMod p,
      correctionAnswer π y v = some (MvPolynomial.eval y A).val := by
    intro y v
    have htable : ∀ key : List Bool, key.take 3 = [true, true, true] →
        ProofWord.value π key (replyLimit p x.labelBits) =
          extendCorrectionTable hf (fun _ => 0) key % 2 ^ replyLimit p x.labelBits := by
      intro key hkey
      have htag : key.take 3 ≠ [true, true, false] := by
        intro heq
        rw [hkey] at heq
        cases heq
      have hkey' : key = [true, true, true] ++ key.drop 3 := by
        calc
          key = key.take 3 ++ key.drop 3 := (List.take_append_drop 3 key).symm
          _ = [true, true, true] ++ key.drop 3 := by rw [hkey]
      calc
        ProofWord.value π key (replyLimit p x.labelBits) = other key %
            2 ^ replyLimit p x.labelBits := hrest key _ htag
        _ = extendCorrectionTable hf (fun _ => 0) key %
            2 ^ replyLimit p x.labelBits := by
          rw [hkey']
          simp only [other, List.cons_append]
          rw [extendAxisTable_reserved]
    exact correctionAnswer_extendCorrectionTable hf (fun _ => 0) π hpoint htable y v
  have hcorrection : ExactCorrection π A := by
    intro z precision
    have hrun := run_correctPoint_of_forall π z (MvPolynomial.eval z A).val
      (hcorrectAnswer z) precision
    change (((Prover.ofProof π).run
      (correctPoint p x.labelBits precision (List.ofFn fun j => (z j).val)) ()).map Prod.fst)
        (some (MvPolynomial.eval z A).val) = 1
    rw [hrun]
    simp
  exact ⟨π, hpoint, haxis, hcorrectAnswer, hcorrection, htranscript⟩

/-- Completeness for a fixed assignment. Every satisfying assignment of a
valid instance with a positive number of label bits has an honest table: the point table is the
multilinear extension of the assignment, and the axis-line, correction and sum-check layers are
computed from that extension, so that the round accepts on all coins. -/
theorem exists_isHonestTable (x : Succinct3CNFInstance)
    (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))) (hc : c.code = x.code)
    (hL : 0 < x.labelBits) (σ : BitString x.labelBits → Bool)
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    ∃ π : List Bool → Bool, IsHonestTable x σ π := by
  classical
  have hp : Fact (bertrandPrime x.fieldBound).Prime :=
    ⟨(bertrandPrime_spec x.fieldBound_pos.ne').1⟩
  let _ := hp
  let _ : NeZero x.labelBits := ⟨hL.ne'⟩
  have hA : assignmentPoly (bertrandPrime x.fieldBound) σ ∈
      restrictDegree (Fin x.labelBits) (ZMod (bertrandPrime x.fieldBound)) 1 := by
    dsimp [assignmentPoly]
    exact multilinearExtension_mem_restrictDegree _
  have hbase := eval_gateTracePoly_mul_clauseUnsatPoly_eq_zero
    (p := bertrandPrime x.fieldBound) c σ hσ
  obtain ⟨π, hpoint, haxis, hcorrectAnswer, hcorrection, htranscript⟩ :=
    exists_proof_layers_of_base_eq_zero x c hc (p := bertrandPrime x.fieldBound)
      (assignmentPoly (bertrandPrime x.fieldBound) σ) hA hbase
  have harithmetic := run_arithmeticRound_of_honest π c hc
    (assignmentPoly (bertrandPrime x.fieldBound) σ)
    hcorrectAnswer htranscript
    (4 * axisGapDenominator x.labelBits).size
  have hvalid : x.valid = true := x.valid_eq_true_iff.mpr ⟨c, hc⟩
  have hrun : (Prover.ofProof π).run (proofRound x) () = PMF.pure (true, ()) := by
    simp only [proofRound, hvalid, hL, decide_true, Bool.and_self, ↓reduceIte,
      Prover.run_bind, haxis, _root_.PMF.pure_bind, harithmetic]
  refine ⟨π, ?_⟩
  unfold IsHonestTable
  refine ⟨?_, ?_⟩
  · change (((Prover.ofProof π).run (proofRound x) ()).map Prod.fst) true = 1
    rw [hrun]
    simp
  · intro q hq hqeq
    subst q
    exact ⟨hpoint, hcorrection⟩

/-- The round's acceptance
probability depends only on proof answers at words bounded by a polynomial in the instance length.
This packages the round's nonadaptive query bound as invariance under changing answers elsewhere. -/
private theorem exists_polynomial_acceptProb_eq_of_agree :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (π π' : List Bool → Bool),
      (∀ y : List Bool, y.length ≤ q.eval (encSuccinct3CNF x).length → π' y = π y) →
      acceptProb (proofRound x) (Prover.ofProof π') =
        acceptProb (proofRound x) (Prover.ofProof π) := by
  obtain ⟨m, P, q, hm, hlen, hprob⟩ := exists_nonadaptive_proofRound
  refine ⟨q, ?_⟩
  intro x π π' hagree
  rw [hprob x π', hprob x π]
  apply congrArg (fun s : Finset (BitString (m x)) =>
    (s.card : ℝ≥0∞) / 2 ^ m x)
  apply Finset.ext
  intro ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrun : P.run {w | π' w = true} (x, List.ofFn ρ) =
      P.run {w | π w = true} (x, List.ofFn ρ) := by
    apply P.run_congr
    intro j hj
    change π' (P.query ((x, List.ofFn ρ), j)) = true ↔
      π (P.query ((x, List.ofFn ρ), j)) = true
    rw [hagree _ (hlen x ρ j hj)]
  rw [hrun]

/-- Every bit-address used by a
point-table lookup has polynomial length in the instance word, uniformly over the selected field,
the point and the bit index. -/
private theorem exists_polynomial_length_pointQuery_le :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (p : ℕ) [Fact p.Prime],
      p = bertrandPrime x.fieldBound → ∀ z : Fin x.labelBits → ZMod p,
      ∀ i : Fin p.size,
        (encProd encBits encNat
          (pointTableKey (List.ofFn fun k => (z k).val), i.val)).length ≤
            q.eval (encSuccinct3CNF x).length := by
  have hfieldPoly : Turing.MultiTapeTM.PolyBounded
      (fun x => (encSuccinct3CNF x).length) (fun x => x.fieldBound) := by
    simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using
      Succinct3CNFInstance.computableInPolyTime_fieldBound.polyBounded_length
  obtain ⟨q, hq⟩ := hfieldPoly.exists_polynomial
  refine ⟨Polynomial.C 8 * (q + 1) ^ 2, ?_⟩
  intro x p _ hp z i
  let n := (encSuccinct3CNF x).length
  let b := q.eval n
  have hfield : x.fieldBound ≤ b := by simpa [n, b] using hq x
  have hlabelField : x.labelBits ≤ x.fieldBound := by
    have hpow := Nat.le_self_pow (a := x.labelBits + 1) (by decide : 3 ≠ 0)
    unfold Succinct3CNFInstance.fieldBound
    omega
  have hpBound : p ≤ 2 * x.fieldBound := by
    rw [hp]
    exact (bertrandPrime_spec x.fieldBound_pos.ne').2.2
  have hpB : p ≤ 2 * b := hpBound.trans (Nat.mul_le_mul_left 2 hfield)
  have hlabelB : x.labelBits ≤ b := hlabelField.trans hfield
  have hsizep : p.size ≤ p := Nat.size_le.mpr Nat.lt_two_pow_self
  have hi : i.val ≤ p := (Nat.le_of_lt i.isLt).trans hsizep
  let vals : List ℕ := List.ofFn fun k : Fin x.labelBits => (z k).val
  have hvals : ∀ a ∈ vals, (Turing.MultiTapeTM.encUnary a).length ≤ p := by
    dsimp [vals]
    simp only [List.length_replicate, List.forall_mem_ofFn_iff]
    intro k
    exact (ZMod.val_lt (z k)).le
  have hlist : (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary vals).length ≤
      x.labelBits * (2 * p + 1) := by
    simpa only [vals, List.length_ofFn] using
      (Turing.MultiTapeTM.length_encList_le Turing.MultiTapeTM.encUnary vals hvals)
  have hkey : (pointTableKey vals).length ≤ 1 + x.labelBits * (2 * p + 1) := by
    simp only [pointTableKey, List.length_cons]
    omega
  have hnatLength (m : ℕ) : (encNat m).length ≤ m := by
    rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hpoly : (Polynomial.C 8 * (q + 1) ^ 2).eval n = 8 * (b + 1) ^ 2 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_one, b]
  have hfactor : 2 * p + 1 ≤ 4 * b + 1 := by omega
  have hproduct : x.labelBits * (2 * p + 1) ≤ b * (4 * b + 1) :=
    Nat.mul_le_mul hlabelB hfactor
  have hbig : 3 + 2 * (x.labelBits * (2 * p + 1)) + p ≤ 8 * (b + 1) ^ 2 := by
    nlinarith [hproduct, hpB]
  change (encProd encBits encNat (pointTableKey vals, i.val)).length ≤
    (Polynomial.C 8 * (q + 1) ^ 2).eval n
  have hlenAddress : (encProd encBits encNat (pointTableKey vals, i.val)).length ≤
      8 * (b + 1) ^ 2 := by
    calc
      (encProd encBits encNat (pointTableKey vals, i.val)).length =
          2 * (pointTableKey vals).length + 1 + (encNat i.val).length := by
        rw [length_encProd, encBits_apply]
      _ ≤ 3 + 2 * (x.labelBits * (2 * p + 1)) + p := by
        have hiLen := hnatLength i.val
        nlinarith [hkey, hiLen]
      _ ≤ 8 * (b + 1) ^ 2 := hbig
  exact hlenAddress.trans_eq hpoly.symm

/-- Agreement on all short
point-table bit-addresses gives equal point-table values. -/
private theorem exists_polynomial_proofPoint_eq_of_agree :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (p : ℕ) [Fact p.Prime],
      p = bertrandPrime x.fieldBound → ∀ (π π' : List Bool → Bool),
      (∀ y : List Bool, y.length ≤ q.eval (encSuccinct3CNF x).length → π' y = π y) →
      ∀ z : Fin x.labelBits → ZMod p, proofPoint π' p z = proofPoint π p z := by
  obtain ⟨q, hquery⟩ := exists_polynomial_length_pointQuery_le
  refine ⟨q, ?_⟩
  intro x p _ hp π π' hagree z
  unfold proofPoint
  change (ProofWord.value π' (pointTableKey (List.ofFn fun k => (z k).val)) p.size : ZMod p) =
    (ProofWord.value π (pointTableKey (List.ofFn fun k => (z k).val)) p.size : ZMod p)
  unfold ProofWord.value
  apply congrArg (fun a : ℕ => (a : ZMod p))
  apply congrArg Turing.MultiTapeTM.ofBits
  apply List.ext_getElem
  · simp only [List.length_ofFn]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    have hi : i < p.size := by simpa only [List.length_ofFn] using hi₁
    exact hagree _ (hquery x p hp z ⟨i, hi⟩)

/-- Every bit-address used by a
reply-word lookup of the correction procedure has polynomial length in the instance word,
uniformly over the selected field, the point, the direction and the bit index. -/
private theorem exists_polynomial_length_replyQuery_le :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (p : ℕ) [Fact p.Prime],
      p = bertrandPrime x.fieldBound → ∀ (z v : Fin x.labelBits → ZMod p),
        ∀ i : Fin (replyLimit p x.labelBits),
          (encProd encBits encNat
            (correctionKey (List.ofFn fun j => (z j).val)
              (List.ofFn fun j => (v j).val), i.val)).length ≤
            q.eval (encSuccinct3CNF x).length := by
  obtain ⟨c, d, hfield⟩ :=
    Succinct3CNFInstance.computableInPolyTime_fieldBound.polyBounded_length.exists_le
  let q := Polynomial.C (100 * (c + 1) ^ 2) * (Polynomial.X + 1) ^ (d * 2)
  refine ⟨q, ?_⟩
  intro x p _ hp z v i
  let n := x.labelBits
  let B := x.fieldBound
  let m := (encSuccinct3CNF x).length
  have hB : B ≤ c * (m + 1) ^ d := by
    change x.fieldBound ≤ c * ((encSuccinct3CNF x).length + 1) ^ d
    simpa only [encUnary_apply, List.length_replicate] using hfield x
  have hnB : n ≤ B := by
    dsimp [n, B]
    unfold Succinct3CNFInstance.fieldBound
    have hpow2 : 1 ≤ (x.labelBits + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hpow : x.labelBits ≤ (x.labelBits + 1) ^ 3 := by
      calc
        x.labelBits ≤ x.labelBits + 1 := Nat.le_succ _
        _ ≤ (x.labelBits + 1) * (x.labelBits + 1) ^ 2 := by
          calc
            x.labelBits + 1 = (x.labelBits + 1) * 1 := by omega
            _ ≤ (x.labelBits + 1) * (x.labelBits + 1) ^ 2 :=
              Nat.mul_le_mul_left (x.labelBits + 1) hpow2
        _ = (x.labelBits + 1) ^ 3 := by ring
    omega
  have hpB : p ≤ 2 * B := by
    dsimp [B]
    rw [hp]
    exact (bertrandPrime_spec x.fieldBound_pos.ne').2.2
  have hlist (w : Fin n → ZMod p) :
      (encList encUnary (List.ofFn fun j => (w j).val)).length ≤ 2 * (n * p) + n := by
    have hunaryLength : ∀ a, (encUnary a).length = a := fun a => by
      simp only [encUnary_apply, List.length_replicate]
    have hsum : (List.ofFn fun j => (w j).val).sum ≤ n * p := by
      rw [List.sum_ofFn]
      calc
        (∑ j : Fin n, (w j).val) ≤ ∑ j : Fin n, p :=
          Finset.sum_le_sum fun j _ => (ZMod.val_lt (w j)).le
        _ = n * p := by simp
    calc
      (encList encUnary (List.ofFn fun j => (w j).val)).length =
          2 * (List.ofFn fun j => (w j).val).sum + n := by
        simp only [length_encList, List.map_ofFn, hunaryLength, List.sum_ofFn,
          Function.comp_apply]
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (n * p) + n := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsum) _
  let point := List.ofFn fun j => (z j).val
  let direction := List.ofFn fun j => (v j).val
  have hkey : (correctionKey point direction).length ≤ 4 + 3 * (2 * (n * p) + n) := by
    calc
      (correctionKey point direction).length =
          4 + 2 * (encList encUnary point).length + (encList encUnary direction).length := by
        simp only [correctionKey, List.length_cons, length_encProd]
        ring
      _ ≤ 4 + 3 * (2 * (n * p) + n) := by
        have hz : (encList encUnary point).length ≤ 2 * (n * p) + n := by
          dsimp [point]
          exact hlist z
        have hv : (encList encUnary direction).length ≤ 2 * (n * p) + n := by
          dsimp [direction]
          exact hlist v
        omega
  have hwidth : width p ≤ p + 1 := by
    change Nat.log 2 p + 1 ≤ p + 1
    exact Nat.add_le_add_right (Nat.log_le_self 2 p) 1
  have hiBound : i.val ≤ (n + 1) * (p + 1) := by
    calc
      i.val ≤ replyLimit p n := Nat.le_of_lt i.isLt
      _ = (n + 1) * width p := by rfl
      _ ≤ (n + 1) * (p + 1) := Nat.mul_le_mul_left (n + 1) hwidth
  have hiBound' : i.val ≤ n * p + n + p + 1 := by
    have heq : (n + 1) * (p + 1) = n * p + n + p + 1 := by ring
    rw [heq] at hiBound
    exact hiBound
  have haddr :
      (encProd encBits encNat (correctionKey point direction, i.val)).length ≤
        10 + 13 * (n * p) + 7 * n + p := by
    have hnat := length_encNat_le_self i.val
    rw [length_encProd]
    change 2 * (correctionKey point direction).length + 1 + (encNat i.val).length ≤ _
    omega
  have hnp : n * p ≤ 2 * B ^ 2 := by
    calc
      n * p ≤ B * p := Nat.mul_le_mul_right p hnB
      _ ≤ B * (2 * B) := Nat.mul_le_mul_left B hpB
      _ = 2 * B ^ 2 := by ring
  have haddrB :
      (encProd encBits encNat (correctionKey point direction, i.val)).length ≤
        100 * (B + 1) ^ 2 := by
    have hrough := haddr
    nlinarith
  have hpow : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hBplus : B + 1 ≤ (c + 1) * (m + 1) ^ d := by
    calc
      B + 1 ≤ c * (m + 1) ^ d + 1 := Nat.add_le_add_right hB 1
      _ ≤ c * (m + 1) ^ d + (m + 1) ^ d := Nat.add_le_add_left hpow _
      _ = (c + 1) * (m + 1) ^ d := by ring
  have hBplusSq : (B + 1) ^ 2 ≤ ((c + 1) * (m + 1) ^ d) ^ 2 :=
    Nat.pow_le_pow_left hBplus 2
  have hpoly :
      100 * (B + 1) ^ 2 ≤ 100 * (c + 1) ^ 2 * (m + 1) ^ (d * 2) := by
    calc
      100 * (B + 1) ^ 2 ≤ 100 * ((c + 1) * (m + 1) ^ d) ^ 2 :=
        Nat.mul_le_mul_left 100 hBplusSq
      _ = 100 * (c + 1) ^ 2 * (m + 1) ^ (d * 2) := by
        simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  have hfinal := haddrB.trans hpoly
  simpa only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using hfinal

/-- Agreement on polynomially
bounded proof words preserves every deterministic answer of the correction procedure. -/
private theorem exists_polynomial_correctionAnswer_eq_of_agree :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (p : ℕ) [Fact p.Prime],
      p = bertrandPrime x.fieldBound →
      ∀ (π π' : List Bool → Bool),
      (∀ y : List Bool, y.length ≤ q.eval (encSuccinct3CNF x).length → π' y = π y) →
      ∀ (z v : Fin x.labelBits → ZMod p),
        correctionAnswer π' z v = correctionAnswer π z v := by
  obtain ⟨qPoint, hPoint⟩ := exists_polynomial_proofPoint_eq_of_agree
  obtain ⟨qReply, hReply⟩ :=
    exists_polynomial_length_replyQuery_le
  refine ⟨qPoint + qReply, ?_⟩
  intro x p _ hp π π' hagree z v
  have hPointEval : qPoint.eval (encSuccinct3CNF x).length ≤
      (qPoint + qReply).eval (encSuccinct3CNF x).length := by
    simp only [Polynomial.eval_add]
    omega
  have hReplyEval : qReply.eval (encSuccinct3CNF x).length ≤
      (qPoint + qReply).eval (encSuccinct3CNF x).length := by
    simp only [Polynomial.eval_add]
    omega
  have hagreePoint : ∀ y : List Bool,
      y.length ≤ qPoint.eval (encSuccinct3CNF x).length → π' y = π y := by
    intro y hy
    exact hagree y (hy.trans hPointEval)
  have hagreeReply : ∀ y : List Bool,
      y.length ≤ qReply.eval (encSuccinct3CNF x).length → π' y = π y := by
    intro y hy
    exact hagree y (hy.trans hReplyEval)
  have hpoint : ∀ w : Fin x.labelBits → ZMod p, proofPoint π' p w = proofPoint π p w :=
    hPoint x p hp π π' hagreePoint
  have hreply : correctionReply π' z v = correctionReply π z v := by
    unfold correctionReply
    apply List.ext_getElem
    · simp only [List.length_ofFn]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn]
      exact hagreeReply _ (hReply x p hp z v ⟨i, by simpa only [List.length_ofFn] using hi₁⟩)
  have hreads :
      List.ofFn (fun i : Fin (x.labelBits + 1) =>
        (proofPoint π' p (z + ((i.val + 1 : ℕ) : ZMod p) • v)).val) =
      List.ofFn (fun i : Fin (x.labelBits + 1) =>
        (proofPoint π p (z + ((i.val + 1 : ℕ) : ZMod p) • v)).val) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn]
      exact congrArg (fun a : ZMod p => a.val) (hpoint _)
  unfold correctionAnswer
  rw [hreply, hreads]

/-- Equality of all
deterministic correction answers preserves the sampled correction distribution at every precision,
and hence preserves `ExactCorrection`. -/
private theorem exactCorrection_of_correctionAnswer_eq {n p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin n) (ZMod p)) (π π' : List Bool → Bool)
    (hanswer : ∀ (z v : Fin n → ZMod p), correctionAnswer π' z v = correctionAnswer π z v) :
    ExactCorrection π A → ExactCorrection π' A := by
  intro hcorrect z precision
  have hrun :
      (Prover.ofProof π').run
          (correctPoint p n precision (List.ofFn fun j => (z j).val)) () =
        (Prover.ofProof π).run
          (correctPoint p n precision (List.ofFn fun j => (z j).val)) () := by
    simp only [correctPoint, Prover.run_bind, Prover.run_sample, _root_.PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro xs hxs
    obtain ⟨v, rfl⟩ := ProbComp.exists_vector_of_mem_support_replicate_sampleModIndex hxs
    simp only [Function.comp_apply, run_correctAt, hanswer z v]
  rw [hrun]
  exact hcorrect z precision

/-- The correction procedure
reads only polynomially bounded proof words, so its exact-answer property survives truncation. -/
private theorem exists_polynomial_exactCorrection_of_agree :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (p : ℕ) [Fact p.Prime],
      p = bertrandPrime x.fieldBound →
      ∀ (A : MvPolynomial (Fin x.labelBits) (ZMod p)) (π π' : List Bool → Bool),
      (∀ y : List Bool, y.length ≤ q.eval (encSuccinct3CNF x).length → π' y = π y) →
      ExactCorrection π A → ExactCorrection π' A := by
  obtain ⟨q, hanswer⟩ := exists_polynomial_correctionAnswer_eq_of_agree
  refine ⟨q, ?_⟩
  intro x p _ hp A π π' hagree hcorrect
  apply exactCorrection_of_correctionAnswer_eq A π π'
  · exact hanswer x p hp π π' hagree
  · exact hcorrect

/-- Honest tables can be cut off at a polynomial length. The round, the point table at the
points of the field and the correction procedure at these points read the proof only at words of
length at most `q |x|`, so an honest table stays honest when it is set to `false` on all longer
words. -/
theorem exists_isHonestTable_truncate :
    ∃ q : Polynomial ℕ, ∀ (x : Succinct3CNFInstance) (σ : BitString x.labelBits → Bool)
      (π : List Bool → Bool), IsHonestTable x σ π →
      IsHonestTable x σ
        (fun y => decide (y.length ≤ q.eval (encSuccinct3CNF x).length) && π y) := by
  obtain ⟨qRound, hRound⟩ := exists_polynomial_acceptProb_eq_of_agree
  obtain ⟨qPoint, hPoint⟩ := exists_polynomial_proofPoint_eq_of_agree
  obtain ⟨qCorrection, hCorrection⟩ := exists_polynomial_exactCorrection_of_agree
  refine ⟨qRound + qPoint + qCorrection, ?_⟩
  intro x σ π hπ
  let π' : List Bool → Bool := fun y =>
    decide (y.length ≤ (qRound + qPoint + qCorrection).eval
      (encSuccinct3CNF x).length) && π y
  have hRoundEval : qRound.eval (encSuccinct3CNF x).length ≤
      (qRound + qPoint + qCorrection).eval (encSuccinct3CNF x).length := by
    simp only [Polynomial.eval_add]
    omega
  have hPointEval : qPoint.eval (encSuccinct3CNF x).length ≤
      (qRound + qPoint + qCorrection).eval (encSuccinct3CNF x).length := by
    simp only [Polynomial.eval_add]
    omega
  have hCorrectionEval : qCorrection.eval (encSuccinct3CNF x).length ≤
      (qRound + qPoint + qCorrection).eval (encSuccinct3CNF x).length := by
    simp only [Polynomial.eval_add]
    omega
  have agreeRound : ∀ y : List Bool,
      y.length ≤ qRound.eval (encSuccinct3CNF x).length → π' y = π y := by
    intro y hy
    change (decide (y.length ≤ (qRound + qPoint + qCorrection).eval
      (encSuccinct3CNF x).length) && π y) = π y
    rw [decide_eq_true (hy.trans hRoundEval)]
    simp
  have agreePoint : ∀ y : List Bool,
      y.length ≤ qPoint.eval (encSuccinct3CNF x).length → π' y = π y := by
    intro y hy
    change (decide (y.length ≤ (qRound + qPoint + qCorrection).eval
      (encSuccinct3CNF x).length) && π y) = π y
    rw [decide_eq_true (hy.trans hPointEval)]
    simp
  have agreeCorrection : ∀ y : List Bool,
      y.length ≤ qCorrection.eval (encSuccinct3CNF x).length → π' y = π y := by
    intro y hy
    change (decide (y.length ≤ (qRound + qPoint + qCorrection).eval
      (encSuccinct3CNF x).length) && π y) = π y
    rw [decide_eq_true (hy.trans hCorrectionEval)]
    simp
  rcases hπ with ⟨haccept, hfield⟩
  refine ⟨(hRound x π π' agreeRound).trans haccept, ?_⟩
  intro p _ hp
  obtain ⟨hpoint, hcorrect⟩ := hfield p hp
  refine ⟨?_, hCorrection x p hp (assignmentPoly p σ) π π' agreeCorrection hcorrect⟩
  funext z
  exact (hPoint x p hp π π' agreePoint z).trans (congrFun hpoint z)

/-- The assignment values listed in label order. -/
private def lexMaxAssignmentTable
    {L : ℕ} (σ : BitString L → Bool) : List Bool :=
  List.ofFn fun i : Fin (2 ^ L) => σ (varOfLabel L i.val)

/-- The assignment that reads a
variable's value at its `Nat.ofBits` label, defaulting to false. -/
private def lexMaxTableAssignment
    {L : ℕ} (T : List Bool) : BitString L → Bool :=
  fun b => T.getD (Nat.ofBits b) false

/-- A fixed-length table is maximal when it satisfies `sat` and every satisfying assignment is
either its decoded assignment or first differs from it by changing a `true` bit to `false`. -/
private def lexMaxIsMaximal
    (sat : List Bool × List Bool → Bool) (code : List Bool) (L : ℕ) (T : List Bool) : Prop :=
  T.length = 2 ^ L ∧ sat (code, T) = true ∧
    ∀ τ : BitString L → Bool,
      sat (code,
        lexMaxAssignmentTable τ) = true →
      τ = lexMaxTableAssignment T ∨
        ∃ v, τ v = false ∧
          lexMaxTableAssignment T v = true ∧
          ∀ u, VarLT u v →
            τ u = lexMaxTableAssignment T u

/-- Two width-`2^L` table words satisfy the label-order maximality test when their decoded
assignments agree at every label, or the second is false and the first true at some label while
the assignments agree at all preceding `LabelLT` labels. -/
private def lexMaxIndexedBetter
    (L : ℕ) (T S : List Bool) : Prop :=
  (∀ k < 2 ^ L, S.getD k false = T.getD k false) ∨
    ∃ v < 2 ^ L, S.getD v false = false ∧ T.getD v false = true ∧
      ∀ u < 2 ^ L, LabelLT u v → S.getD u false = T.getD u false

/-- A table passes the finite indexed maximality test when it has width `2^L`, satisfies `sat`,
and every satisfying table among the `2^(2^L)` width-`2^L` binary words is no larger in the
`LabelLT` order on assignments. -/
private def lexMaxIndexedMaximal
    (sat : List Bool × List Bool → Bool) (code : List Bool) (L : ℕ) (T : List Bool) : Prop :=
  T.length = 2 ^ L ∧ sat (code, T) = true ∧
    ∀ j < 2 ^ (2 ^ L),
      sat (code, Cslib.BitString.binaryWord (2 ^ L) j) = true →
        lexMaxIndexedBetter L T
          (Cslib.BitString.binaryWord (2 ^ L) j)

/-- The padded, big-endian binary candidate is computable by primitive recursive list
operations. -/
private theorem
    computable_binaryWord_two_pow
    : Computable (fun p : (List Bool × ℕ) × ℕ =>
        Cslib.BitString.binaryWord (2 ^ p.1.2) p.2) := by
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hwidth : Computable fun p : (List Bool × ℕ) × ℕ => 2 ^ p.1.2 :=
    hpow.comp (Computable.const 2) (Computable.snd.comp (Computable.fst.comp Computable.id))
  have hbits : Computable fun p : (List Bool × ℕ) × ℕ => Nat.bits p.2 :=
    Turing.PartrecToTM2.primrec_bits.to_comp.comp Computable.snd
  have hreverse : Computable fun p : (List Bool × ℕ) × ℕ => (Nat.bits p.2).reverse :=
    Primrec.list_reverse.to_comp.comp hbits
  have hbitlen : Computable fun p : (List Bool × ℕ) × ℕ => (Nat.bits p.2).length :=
    Primrec.list_length.to_comp.comp hbits
  have hpadLength : Computable fun p : (List Bool × ℕ) × ℕ =>
      2 ^ p.1.2 - (Nat.bits p.2).length :=
    (Primrec.nat_sub.to_comp : Computable₂ fun a b : ℕ => a - b).comp hwidth hbitlen
  have hreplicate : Primrec fun n : ℕ => List.replicate n false := by
    have hstep : Primrec₂ (fun (_ : ℕ) (xs : List Bool) => false :: xs) :=
      Primrec₂.mk (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
    exact (Primrec.nat_rec₁ [] hstep).of_eq fun n => by
      induction n <;> simp [List.replicate, *]
  have hpadding : Computable fun p : (List Bool × ℕ) × ℕ =>
      List.replicate (2 ^ p.1.2 - (Nat.bits p.2).length) false :=
    hreplicate.to_comp.comp hpadLength
  have happend : Computable fun p : (List Bool × ℕ) × ℕ =>
      List.replicate (2 ^ p.1.2 - (Nat.bits p.2).length) false ++ (Nat.bits p.2).reverse :=
    Primrec.list_append.to_comp.comp hpadding hreverse
  exact happend.of_eq fun p => by simp [Cslib.BitString.binaryWord]

set_option maxHeartbeats 1600000 in
-- Bounded predicate composition over these nested tuple encodings needs additional reduction fuel.
/-- The finite indexed maximality predicate can be decided by bounded searches over all
encoded tables and labels. -/
private theorem computablePred_lexMaxIndexedMaximal
    (sat : List Bool × List Bool → Bool) (hsat : Computable sat) :
    ComputablePred (fun q : (List Bool × ℕ) × List Bool =>
      lexMaxIndexedMaximal sat
        q.1.1 q.1.2 q.2) := by
  classical
  let P := (List Bool × ℕ) × List Bool
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hwidth : Computable fun p : P => 2 ^ p.1.2 :=
    hpow.comp (Computable.const 2)
      (Computable.snd.comp (Computable.fst.comp Computable.id))
  have hbound : Computable fun p : P => 2 ^ (2 ^ p.1.2) :=
    hpow.comp (Computable.const 2)
      (hpow.comp (Computable.const 2)
        (Computable.snd.comp (Computable.fst.comp Computable.id)))
  have hlength : Computable fun p : P => p.2.length :=
    Computable.list_length.comp Computable.snd
  have hlengthEq : ComputablePred fun p : P => p.2.length = 2 ^ p.1.2 := by
    have h₁ := ComputablePred.nat_le hlength hwidth
    have h₂ := ComputablePred.nat_le hwidth hlength
    exact Cslib.ForMathlib.ComputablePred.and h₁ h₂ |>.of_eq fun _ => by omega
  have hsatCurrent : ComputablePred fun p : P => sat (p.1.1, p.2) = true := by
    have hrun : Computable fun p : P => sat (p.1.1, p.2) :=
      hsat.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
    exact hrun.computablePred
  let candidate : P × ℕ → List Bool := fun z => Cslib.BitString.binaryWord (2 ^ z.1.1.2) z.2
  have hcand : Computable candidate := by
    change Computable (fun z : P × ℕ =>
      Cslib.BitString.binaryWord (2 ^ z.1.1.2) z.2)
    have hwidthCand : Computable fun z : P × ℕ => 2 ^ z.1.1.2 :=
      hpow.comp (Computable.const 2)
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.id)))
    have hbits : Computable fun z : P × ℕ => Nat.bits z.2 :=
      Turing.PartrecToTM2.primrec_bits.to_comp.comp Computable.snd
    have hreverse : Computable fun z : P × ℕ => (Nat.bits z.2).reverse :=
      Primrec.list_reverse.to_comp.comp hbits
    have hbitlen : Computable fun z : P × ℕ => (Nat.bits z.2).length :=
      Primrec.list_length.to_comp.comp hbits
    have hpadLength : Computable fun z : P × ℕ => 2 ^ z.1.1.2 - (Nat.bits z.2).length :=
      (Primrec.nat_sub.to_comp : Computable₂ fun a b : ℕ => a - b).comp
        hwidthCand hbitlen
    have hreplicate : Primrec fun n : ℕ => List.replicate n false := by
      have hstep : Primrec₂ (fun (_ : ℕ) (xs : List Bool) => false :: xs) :=
        Primrec₂.mk (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      exact (Primrec.nat_rec₁ [] hstep).of_eq fun n => by
        induction n <;> simp [List.replicate, *]
    have hpadding : Computable fun z : P × ℕ =>
        List.replicate (2 ^ z.1.1.2 - (Nat.bits z.2).length) false :=
      hreplicate.to_comp.comp hpadLength
    have happend : Computable fun z : P × ℕ =>
        List.replicate (2 ^ z.1.1.2 - (Nat.bits z.2).length) false ++ (Nat.bits z.2).reverse :=
      Primrec.list_append.to_comp.comp hpadding hreverse
    exact happend.of_eq fun z => by simp [Cslib.BitString.binaryWord]
  let R := P × List Bool
  let readS : (R × ℕ) → Bool := fun z => z.1.2.getD z.2 false
  let readT : (R × ℕ) → Bool := fun z => z.1.1.2.getD z.2 false
  have hreadS : Computable readS := by
    change Computable fun z : (R × ℕ) => z.1.2.getD z.2 false
    exact (Primrec.list_getD false).to_comp.comp
      (Computable.snd.comp Computable.fst) Computable.snd
  have hreadT : Computable readT := by
    change Computable fun z : (R × ℕ) => z.1.1.2.getD z.2 false
    exact (Primrec.list_getD false).to_comp.comp
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.id)))
      Computable.snd
  have hreadEq : ComputablePred fun z : R × ℕ => readS z = readT z := by
    have heq : Computable fun z : R × ℕ => decide (readS z = readT z) :=
      (Primrec.eq.decide (α := Bool)).to_comp.comp hreadS hreadT
    exact heq.computablePred
  have hreadSFalse : ComputablePred fun z : R × ℕ => readS z = false := by
    have heq : Computable fun z : R × ℕ => decide (readS z = false) :=
      (Primrec.eq.decide (α := Bool)).to_comp.comp hreadS (Computable.const false)
    exact heq.computablePred
  have hreadTTrue : ComputablePred fun z : R × ℕ => readT z = true := by
    have heq : Computable fun z : R × ℕ => decide (readT z = true) :=
      (Primrec.eq.decide (α := Bool)).to_comp.comp hreadT (Computable.const true)
    exact heq.computablePred
  have htag : Computable fun n : ℕ => (n + 3) % 4 := by
    exact (Primrec.nat_mod.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 3)) (Primrec.const 4)).to_comp
  have hquot : Computable fun n : ℕ => n / 4 :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 4)).to_comp
  have htagLt : ComputablePred fun z : ℕ × ℕ => (z.1 + 3) % 4 < (z.2 + 3) % 4 :=
    ComputablePred.nat_lt (htag.comp Computable.fst) (htag.comp Computable.snd)
  have htagEq : ComputablePred fun z : ℕ × ℕ => (z.1 + 3) % 4 = (z.2 + 3) % 4 := by
    have h₁ := ComputablePred.nat_le (htag.comp Computable.fst) (htag.comp Computable.snd)
    have h₂ := ComputablePred.nat_le (htag.comp Computable.snd) (htag.comp Computable.fst)
    exact Cslib.ForMathlib.ComputablePred.and h₁ h₂ |>.of_eq fun _ => by omega
  have hquotLt : ComputablePred fun z : ℕ × ℕ => z.1 / 4 < z.2 / 4 :=
    ComputablePred.nat_lt (hquot.comp Computable.fst) (hquot.comp Computable.snd)
  have hlabel : ComputablePred fun z : ℕ × ℕ => LabelLT z.1 z.2 :=
    (htagLt.or (Cslib.ForMathlib.ComputablePred.and htagEq hquotLt)).of_eq fun _ => by rfl
  have hwidthR : Computable fun z : R => 2 ^ z.1.1.2 :=
    hwidth.comp Computable.fst
  have hsame : ComputablePred fun z : R =>
      ∀ k < 2 ^ z.1.1.2, z.2.getD k false = z.1.2.getD k false := by
    exact ComputablePred.forall_lt
      (p := fun z k => z.2.getD k false = z.1.2.getD k false) hreadEq hwidthR
  have hlabelAt : ComputablePred fun z : (R × ℕ) × ℕ => LabelLT z.2 z.1.2 :=
    hlabel.comp (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))
  have hsameAt : ComputablePred fun z : (R × ℕ) × ℕ =>
      z.1.1.2.getD z.2 false = z.1.1.1.2.getD z.2 false := by
    exact hreadEq.comp
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hprefix : ComputablePred fun z : R × ℕ =>
      ∀ u < 2 ^ z.1.1.1.2,
        LabelLT u z.2 → z.1.2.getD u false = z.1.1.2.getD u false := by
    have hbefore : ComputablePred fun z : (R × ℕ) × ℕ =>
        LabelLT z.2 z.1.2 →
          z.1.1.2.getD z.2 false = z.1.1.1.2.getD z.2 false :=
      hlabelAt.imp hsameAt
    exact ComputablePred.forall_lt
      (p := fun z u =>
        LabelLT u z.2 → z.1.2.getD u false = z.1.1.2.getD u false)
      hbefore (hwidthR.comp Computable.fst)
  have hchanged : ComputablePred fun z : R × ℕ =>
      z.1.2.getD z.2 false = false ∧
        (z.1.1.2.getD z.2 false = true ∧
          ∀ u < 2 ^ z.1.1.1.2, LabelLT u z.2 →
            z.1.2.getD u false = z.1.1.2.getD u false) := by
    exact Cslib.ForMathlib.ComputablePred.and hreadSFalse
      (Cslib.ForMathlib.ComputablePred.and hreadTTrue hprefix)
  have hexists : ComputablePred fun z : R =>
      ∃ v < 2 ^ z.1.1.2,
        z.2.getD v false = false ∧ z.1.2.getD v false = true ∧
          ∀ u < 2 ^ z.1.1.2, LabelLT u v →
            z.2.getD u false = z.1.2.getD u false := by
    exact Cslib.ForMathlib.ComputablePred.exists_lt
      (p := fun z v =>
        z.2.getD v false = false ∧ z.1.2.getD v false = true ∧
          ∀ u < 2 ^ z.1.1.2, LabelLT u v →
            z.2.getD u false = z.1.2.getD u false)
      hchanged hwidthR
  have hbetter : ComputablePred fun z : R =>
      (∀ k < 2 ^ z.1.1.2, z.2.getD k false = z.1.2.getD k false) ∨
        (∃ v < 2 ^ z.1.1.2,
          z.2.getD v false = false ∧ z.1.2.getD v false = true ∧
            ∀ u < 2 ^ z.1.1.2, LabelLT u v →
              z.2.getD u false = z.1.2.getD u false) :=
    hsame.or hexists
  have hindexedBetter : ComputablePred fun z : R =>
      lexMaxIndexedBetter
        z.1.1.2 z.1.2 z.2 :=
    hbetter.of_eq fun _ => by
      simp only [lexMaxIndexedBetter]
  have hsatCandidate : ComputablePred fun z : P × ℕ =>
      sat (z.1.1.1, candidate z) = true := by
    have hrun : Computable fun z : P × ℕ => sat (z.1.1.1, candidate z) :=
      hsat.comp (Computable.pair
        (Computable.fst.comp (Computable.fst.comp Computable.fst)) hcand)
    exact hrun.computablePred
  have hbetterCandidate : ComputablePred fun z : P × ℕ =>
      lexMaxIndexedBetter
        z.1.1.2 z.1.2 (candidate z) :=
    hindexedBetter.comp (Computable.pair Computable.fst hcand)
  have hmaxInner := hsatCandidate.imp hbetterCandidate
  have hmaximal : ComputablePred fun p : P =>
      ∀ j < 2 ^ (2 ^ p.1.2),
        sat (p.1.1, Cslib.BitString.binaryWord (2 ^ p.1.2) j) = true →
          lexMaxIndexedBetter
            p.1.2 p.2 (Cslib.BitString.binaryWord (2 ^ p.1.2) j) := by
    exact ComputablePred.forall_lt
      (p := fun p j =>
        sat (p.1.1, Cslib.BitString.binaryWord (2 ^ p.1.2) j) = true →
          lexMaxIndexedBetter
            p.1.2 p.2 (Cslib.BitString.binaryWord (2 ^ p.1.2) j))
      hmaxInner hbound
  exact Cslib.ForMathlib.ComputablePred.and hlengthEq
    (Cslib.ForMathlib.ComputablePred.and hsatCurrent hmaximal) |>.of_eq fun _ => by
    simp only [lexMaxIndexedMaximal]

/-- The finite indexed table test is equivalent to maximality over all width-`L` assignments,
by the binary encoding bijections for tables and assignments. -/
private theorem
    lexMaxIndexedMaximal_iff_isMaximal
    (sat : List Bool × List Bool → Bool) (code : List Bool) (L : ℕ) (T : List Bool) :
    lexMaxIndexedMaximal sat code L T ↔
      lexMaxIsMaximal sat code L T := by
  have hdecode (τ : BitString L → Bool) :
      lexMaxTableAssignment
        (lexMaxAssignmentTable τ) = τ := by
    funext b
    have hb : Nat.ofBits b < 2 ^ L := by
      rw [← Cslib.BitString.val_equivFin_eq_ofBits]
      exact (Cslib.BitString.equivFin L b).isLt
    simp [lexMaxTableAssignment,
      lexMaxAssignmentTable,
      varOfLabel_ofBits, hb]
  have hencode (S : List Bool) (hS : S.length = 2 ^ L) :
      lexMaxAssignmentTable (L := L)
        (lexMaxTableAssignment (L := L) S) =
          S := by
    apply List.ext_getElem
    · simp only [lexMaxAssignmentTable,
        List.length_ofFn]
      exact hS.symm
    · intro j hj₁ hj₂
      have hj : j < 2 ^ L := by
        simpa [lexMaxAssignmentTable] using hj₁
      simp only [lexMaxAssignmentTable,
        List.getElem_ofFn]
      dsimp [lexMaxTableAssignment]
      rw [ofBits_varOfLabel hj]
      rw [List.getD_eq_getElem S false hj₂]
  constructor
  · rintro ⟨hTlen, hTsat, htest⟩
    refine ⟨hTlen, hTsat, ?_⟩
    intro τ hτ
    let S := lexMaxAssignmentTable τ
    have hSlen : S.length = 2 ^ L := by
      simp [S, lexMaxAssignmentTable]
    let j := Cslib.BitString.binaryValue S
    have hj : j < 2 ^ (2 ^ L) := by
      dsimp [j]
      simpa [hSlen] using Cslib.BitString.binaryValue_lt_two_pow S
    have hword : Cslib.BitString.binaryWord (2 ^ L) j = S := by
      dsimp [j]
      rw [← hSlen]
      exact Cslib.BitString.binaryWord_binaryValue S
    have hdecodeS :
        lexMaxTableAssignment S = τ := by
      simpa [S] using hdecode τ
    have hsatS : sat (code, S) = true := by
      simpa [S] using hτ
    have hindex := htest j hj (by simpa [hword] using hsatS)
    rw [hword] at hindex
    rcases hindex with hagree | ⟨v, hv, hSfalse, hTtrue, hbefore⟩
    · left
      funext b
      have hb : Nat.ofBits b < 2 ^ L := by
        rw [← Cslib.BitString.val_equivFin_eq_ofBits]
        exact (Cslib.BitString.equivFin L b).isLt
      rw [← hdecodeS]
      exact hagree (Nat.ofBits b) hb
    · right
      refine ⟨varOfLabel L v, ?_, ?_, ?_⟩
      · rw [← hdecodeS]
        change S.getD (Nat.ofBits (varOfLabel L v)) false = false
        rw [ofBits_varOfLabel hv]
        exact hSfalse
      · change T.getD (Nat.ofBits (varOfLabel L v)) false = true
        rw [ofBits_varOfLabel hv]
        exact hTtrue
      · intro u huv
        have hu : Nat.ofBits u < 2 ^ L := by
          rw [← Cslib.BitString.val_equivFin_eq_ofBits]
          exact (Cslib.BitString.equivFin L u).isLt
        have hlabel : LabelLT (Nat.ofBits u) v := by
          simpa [VarLT, ofBits_varOfLabel hv] using huv
        have hval := hbefore (Nat.ofBits u) hu hlabel
        rw [← hdecodeS]
        exact hval
  · rintro ⟨hTlen, hTsat, hmax⟩
    refine ⟨hTlen, hTsat, ?_⟩
    intro j hj hsatS
    let S := Cslib.BitString.binaryWord (2 ^ L) j
    have hSlen : S.length = 2 ^ L := by
      simpa [S] using Cslib.BitString.length_binaryWord hj
    let τ := lexMaxTableAssignment (L := L) S
    have hencodeS :
        lexMaxAssignmentTable τ = S := by
      simpa [τ] using hencode S hSlen
    have hsatτ :
        sat (code,
          lexMaxAssignmentTable τ) = true := by
      simpa [hencodeS, S] using hsatS
    rcases hmax τ hsatτ with heq | ⟨v, hτfalse, hTtrue, hbefore⟩
    · left
      intro k hk
      have hvalue := congrFun heq (varOfLabel L k)
      simpa [τ, lexMaxTableAssignment,
        ofBits_varOfLabel hk] using hvalue
    · right
      refine ⟨Nat.ofBits v, ?_, ?_, ?_, ?_⟩
      · have hv : Nat.ofBits v < 2 ^ L := by
          rw [← Cslib.BitString.val_equivFin_eq_ofBits]
          exact (Cslib.BitString.equivFin L v).isLt
        exact hv
      · simpa [τ, lexMaxTableAssignment] using
          hτfalse
      · simpa [lexMaxTableAssignment] using
          hTtrue
      · intro k hk hlt
        have huv : VarLT (varOfLabel L k) v := by
          change LabelLT (Nat.ofBits (varOfLabel L k)) (Nat.ofBits v)
          rw [ofBits_varOfLabel hk]
          exact hlt
        have hvalue := hbefore (varOfLabel L k) huv
        simpa [τ, lexMaxTableAssignment,
          ofBits_varOfLabel hk] using hvalue

/-- A
computable Boolean predicate can be searched over a computable finite bound, returning a
satisfying index whenever one exists. -/
private theorem exists_computable_boundedSearch
    {α : Type*} [Primcodable α]
    (predicate : α × ℕ → Bool) (bound : α → ℕ)
    (hp : Computable predicate) (hb : Computable bound) :
    ∃ choose : α → ℕ, Computable choose ∧
      ∀ a, (∃ i, i < bound a ∧ predicate (a, i) = true) →
        choose a < bound a ∧ predicate (a, choose a) = true := by
  let marker : α → ℕ → Option ℕ := fun a i =>
    if predicate (a, i) then some i else if i = bound a then some i else none
  have heq : Computable₂ (fun i j : ℕ => decide (i = j)) :=
    (Primrec.eq.decide).to_comp
  have htest : Computable fun z : α × ℕ => decide (z.2 = bound z.1) := by
    exact heq.comp Computable.snd (hb.comp Computable.fst)
  have hsome : Computable fun z : α × ℕ => some z.2 :=
    Computable.option_some.comp Computable.snd
  have hnone : Computable fun _ : α × ℕ => (none : Option ℕ) := Computable.const _
  have hmarker : Computable₂ marker := by
    change Computable (fun z : α × ℕ => marker z.1 z.2)
    exact (Computable.cond hp hsome (Computable.cond htest hsome hnone)).of_eq fun z => by
      simp [marker, Bool.cond_eq_ite]
  have hpart : Partrec fun a => Nat.rfindOpt (marker a) := Partrec.rfindOpt hmarker
  have hdom (a : α) : (Nat.rfindOpt (marker a)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    refine ⟨bound a, bound a, ?_⟩
    simp [marker]
  let choose : α → ℕ := fun a => (Nat.rfindOpt (marker a)).get (hdom a)
  have hchoose : Computable choose := by
    exact hpart.of_eq_tot fun a => Part.get_mem (hdom a)
  refine ⟨choose, hchoose, ?_⟩
  intro a hex
  obtain ⟨i, hi, hpi⟩ := hex
  have hmem : choose a ∈ Nat.rfindOpt (marker a) := Part.get_mem (hdom a)
  change choose a ∈
    ((Nat.rfind fun j => (marker a j).isSome).bind fun j => marker a j) at hmem
  obtain ⟨k, hk, hkval⟩ := Part.mem_bind_iff.1 hmem
  have hkmin : k ≤ i := by
    by_contra hki
    have hik : i < k := Nat.lt_of_not_ge hki
    have hfalse := Nat.rfind_min hk hik
    simp [marker, hpi] at hfalse
  have hklt : k < bound a := hkmin.trans_lt hi
  have hkval' : choose a ∈ marker a k := Part.mem_coe.1 hkval
  have hresult : choose a = k ∧ predicate (a, k) = true := by
    have hne : k ≠ bound a := Nat.ne_of_lt hklt
    have hresult' : predicate (a, k) = true ∧ k = choose a := by
      simpa [marker, hne] using hkval'
    exact ⟨hresult'.2.symm, hresult'.1⟩
  rw [hresult.1]
  exact ⟨hklt, hresult.2⟩

/-- Finite
tables and the test for a satisfying table to be `VarLT`-maximal can be computed from `sat`. The
candidate at index `i` is the width-`2^L` big-endian binary word for `i`; the maximality test ranges
over all assignments of width `L`. -/
private theorem exists_computable_candidate_test
    (sat : List Bool × List Bool → Bool) (hsat : Computable sat) :
    ∃ candidate : (List Bool × ℕ) × ℕ → List Bool,
      ∃ test : (List Bool × ℕ) × ℕ → Bool,
        Computable candidate ∧ Computable test ∧
        (∀ code L i, candidate ((code, L), i) =
          Cslib.BitString.binaryWord (2 ^ L) i) ∧
        (∀ code L i, test ((code, L), i) = true ↔
          i < 2 ^ (2 ^ L) ∧
            lexMaxIsMaximal
              sat code L (candidate ((code, L), i))) := by
  classical
  let candidate : (List Bool × ℕ) × ℕ → List Bool := fun p =>
    Cslib.BitString.binaryWord (2 ^ p.1.2) p.2
  have hcandidate : Computable candidate := by
    change Computable (fun p : (List Bool × ℕ) × ℕ =>
      Cslib.BitString.binaryWord (2 ^ p.1.2) p.2)
    exact
      computable_binaryWord_two_pow
  let bound : List Bool × ℕ → ℕ := fun a => 2 ^ (2 ^ a.2)
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hbound : Computable bound := by
    change Computable (fun a : List Bool × ℕ => 2 ^ (2 ^ a.2))
    exact hpow.comp (Computable.const 2)
      (hpow.comp (Computable.const 2) (Computable.snd.comp Computable.id))
  have hindexed :=
    computablePred_lexMaxIndexedMaximal
      sat hsat
  have hmaximal : ComputablePred (fun q : (List Bool × ℕ) × ℕ =>
      lexMaxIndexedMaximal sat
        q.1.1 q.1.2 (candidate q)) := by
    exact (ComputablePred.comp hindexed
      (Computable.pair Computable.fst hcandidate)).of_eq fun q => by simp
  have hindex : ComputablePred (fun q : (List Bool × ℕ) × ℕ => q.2 < bound q.1) :=
    ComputablePred.nat_lt Computable.snd (hbound.comp Computable.fst)
  have htestPred := Cslib.ForMathlib.ComputablePred.and hindex hmaximal
  let test : (List Bool × ℕ) × ℕ → Bool := fun q =>
    decide (q.2 < bound q.1 ∧
      lexMaxIndexedMaximal sat
        q.1.1 q.1.2 (candidate q))
  have htest : Computable test := by
    dsimp [test]
    exact htestPred.decide
  refine ⟨candidate, test, hcandidate, htest, ?_, ?_⟩
  · intro code L i
    rfl
  · intro code L i
    dsimp [test, bound]
    rw [decide_eq_true_eq]
    have hbridge :=
      lexMaxIndexedMaximal_iff_isMaximal
        sat code L (candidate ((code, L), i))
    exact and_congr_right' hbridge

/-- A computable predicate on
finite assignments has a computable table for its `VarLT`-lexicographically largest satisfying
assignment. -/
private theorem exists_computable_table_of_computable_sat :
    ∀ (sat : List Bool × List Bool → Bool) (width : List Bool → ℕ),
      Computable sat → Computable width →
      ∃ table : List Bool × ℕ → List Bool, Computable table ∧
        ∀ (code : List Bool) (L : ℕ) (σ : BitString L → Bool),
          width code = L →
          sat (code, List.ofFn fun i : Fin (2 ^ L) => σ (varOfLabel L i.val)) = true →
          (∀ τ : BitString L → Bool,
            sat (code, List.ofFn fun i : Fin (2 ^ L) => τ (varOfLabel L i.val)) = true →
            τ ≠ σ →
            ∃ v, τ v = false ∧ σ v = true ∧ ∀ u, VarLT u v → τ u = σ u) →
          ∀ b : BitString L,
            (table (code, L)).getD (Nat.ofBits b) false = σ b := by
  intro sat width hsat hwidth
  obtain ⟨candidate, test, hcandidate, htest, hcandidate_spec, htest_spec⟩ :=
    exists_computable_candidate_test sat hsat
  let bound : List Bool × ℕ → ℕ := fun a => 2 ^ (2 ^ a.2)
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hbound : Computable bound := by
    change Computable (fun a : List Bool × ℕ => 2 ^ (2 ^ a.2))
    exact hpow.comp (Computable.const 2) (hpow.comp (Computable.const 2) Computable.snd)
  obtain ⟨choose, hchoose, hchoose_spec⟩ :=
    exists_computable_boundedSearch test bound htest hbound
  let table : List Bool × ℕ → List Bool := fun a => candidate (a, choose a)
  have htable : Computable table := by
    change Computable (candidate ∘ fun a : List Bool × ℕ => (a, choose a))
    exact hcandidate.comp (Computable.id.pair hchoose)
  refine ⟨table, htable, ?_⟩
  intro code L σ hw hσ hmax b
  let baseTable :=
    List.ofFn fun i : Fin (2 ^ L) => σ (varOfLabel L i.val)
  have hbaseLen : baseTable.length = 2 ^ L := by simp [baseTable]
  have hdecodeBase :
      lexMaxTableAssignment baseTable = σ := by
    funext v
    have hv : Nat.ofBits v < 2 ^ L := by
      rw [← Cslib.BitString.val_equivFin_eq_ofBits]
      exact (Cslib.BitString.equivFin L v).isLt
    simp [lexMaxTableAssignment,
      baseTable, varOfLabel_ofBits, hv]
  have hbaseMax :
      lexMaxIsMaximal sat code L baseTable := by
    refine ⟨hbaseLen, hσ, ?_⟩
    intro τ hτ
    by_cases hEq : τ = σ
    · left
      rw [hEq, hdecodeBase]
    · right
      obtain ⟨v, hτv, hσv, hbefore⟩ := hmax τ hτ hEq
      refine ⟨v, hτv, ?_, ?_⟩
      · rw [hdecodeBase]
        exact hσv
      · intro u huv
        rw [hdecodeBase]
        exact hbefore u huv
  let i₀ := Cslib.BitString.binaryValue baseTable
  have hi₀ : i₀ < 2 ^ (2 ^ L) := by
    dsimp [i₀]
    simpa [hbaseLen] using Cslib.BitString.binaryValue_lt_two_pow baseTable
  have hcandidateBase : candidate ((code, L), i₀) = baseTable := by
    rw [hcandidate_spec]
    dsimp [i₀]
    rw [← hbaseLen]
    exact Cslib.BitString.binaryWord_binaryValue baseTable
  have htestBase : test ((code, L), i₀) = true :=
    (htest_spec code L i₀).2 ⟨hi₀, by simpa [hcandidateBase] using hbaseMax⟩
  have hfound := hchoose_spec (code, L) ⟨i₀, hi₀, htestBase⟩
  have hselected := (htest_spec code L (choose (code, L))).1 hfound.2
  rcases hselected with ⟨hindex, hbest⟩
  let chosenTable := candidate ((code, L), choose (code, L))
  rcases hbest with ⟨hchosenLen, hchosenSat, hchosenMax⟩
  let chosenAssignment : BitString L → Bool :=
    lexMaxTableAssignment (L := L) chosenTable
  have hencodedChosen :
      lexMaxAssignmentTable chosenAssignment =
        chosenTable := by
    apply List.ext_getElem
    · simp only [lexMaxAssignmentTable,
        List.length_ofFn]
      exact hchosenLen.symm
    · intro j hj₁ hj₂
      have hj : j < 2 ^ L := by
        simpa [lexMaxAssignmentTable] using hj₁
      simp only [lexMaxAssignmentTable,
        List.getElem_ofFn]
      dsimp [chosenAssignment,
        lexMaxTableAssignment]
      rw [ofBits_varOfLabel hj]
      rw [List.getD_eq_getElem chosenTable false hj₂]
  have hchosenSatAssignment :
      sat (code,
        lexMaxAssignmentTable chosenAssignment) =
          true := by
    rw [hencodedChosen]
    exact hchosenSat
  have hchosenMaxAssignment :
      ∀ τ : BitString L → Bool,
        sat (code,
          lexMaxAssignmentTable τ) = true →
        τ ≠ chosenAssignment →
        ∃ v, τ v = false ∧ chosenAssignment v = true ∧
          ∀ u, VarLT u v → τ u = chosenAssignment u := by
    intro τ hτ hne
    rcases hchosenMax τ hτ with heq | hdiff
    · exact (hne heq).elim
    · exact hdiff
  have hequal : chosenAssignment = σ := by
    by_contra hne
    obtain ⟨v, hchosenFalse, hσTrue, hchosenBefore⟩ :=
      hmax chosenAssignment hchosenSatAssignment hne
    obtain ⟨w, hσFalse, hchosenTrue, hσBefore⟩ :=
      hchosenMaxAssignment σ hσ (Ne.symm hne)
    rcases varLT_trichotomous v w with hvw | hvw | hwv
    · have hbits := hσBefore v hvw
      rw [hchosenFalse, hσTrue] at hbits
      cases hbits
    · subst w
      rw [hchosenFalse] at hchosenTrue
      cases hchosenTrue
    · have hbits := hchosenBefore w hwv
      rw [hchosenTrue, hσFalse] at hbits
      cases hbits
  change chosenTable.getD (Nat.ofBits b) false = σ b
  exact congrFun hequal b

/-- For one clause address, a computable
test on the encoded instance, candidate truth table, and address evaluates that decoded clause.
The test uses the raw circuit code from the instance encoding and agrees with the typed circuit
whenever the supplied circuit has that code. -/
private theorem exists_computable_clauseSat :
    ∃ clauseSat : ((List Bool × List Bool) × List Bool) → Bool, Computable clauseSat ∧
      ∀ (x : Succinct3CNFInstance)
        (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))), c.code = x.code →
        ∀ σ : BitString x.labelBits → Bool, ∀ a : BitString x.clauseBits,
          clauseSat ((encSuccinct3CNF x,
            List.ofFn fun i : Fin (2 ^ x.labelBits) => σ (varOfLabel x.labelBits i.val)),
            List.ofFn a) = (SuccinctVerifier.clause c a).eval σ := by
  let inputEnc := encProd (encProd encBits encBits) encBits
  let codeDecoder : Decoder Cslib.Circuits.Boolean.encCode :=
    Decoder.pair
      (Decoder.list (Decoder.pair Cslib.Circuits.Boolean.decOp (Decoder.list Decoder.nat)))
      (Decoder.list Decoder.nat)
  let width (p : (List Bool × List Bool) × List Bool) : ℕ :=
    (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited p.1.1)).length
  let rawCode (p : (List Bool × List Bool) × List Bool) : List Bool :=
    Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited p.1.1)
  let code (p : (List Bool × List Bool) × List Bool) := codeDecoder.decode (rawCode p)
  let outputs (p : (List Bool × List Bool) × List Bool) :=
    Cslib.Complexity.evalCircuitOutputs (code p) p.2
  let addressBits (j : ℕ) (p : (List Bool × List Bool) × List Bool) :=
    (List.range (width p)).map fun i => (outputs p).getD (j * (width p + 1) + i) false
  let address (j : ℕ) (p : (List Bool × List Bool) × List Bool) :=
    Turing.MultiTapeTM.ofBits (addressBits j p)
  let tableValue (j : ℕ) (p : (List Bool × List Bool) × List Bool) :=
    p.1.2.getD (address j p) false
  let signValue (j : ℕ) (p : (List Bool × List Bool) × List Bool) :=
    (outputs p).getD (j * (width p + 1) + width p) false
  let literalSat (j : ℕ) (p : (List Bool × List Bool) × List Bool) :=
    decide (tableValue j p = signValue j p)
  let clauseSat (p : (List Bool × List Bool) × List Bool) :=
    literalSat 0 p || (literalSat 1 p || literalSat 2 p)
  have hword : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1)
      inputEnc encBits := by fun_prop
  have htable : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2)
      inputEnc encBits := by fun_prop
  have hquery : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.2)
      inputEnc encBits := by fun_prop
  have hwidth : ComputableInPolyTime width inputEnc encUnary := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited p.1.1)).length)
      inputEnc encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      (Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp
        (Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp hword))
  have hrawCode : ComputableInPolyTime rawCode inputEnc encBits := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited p.1.1)) inputEnc encBits
    exact Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp
      (Internal.DecoderWords.dropDelimited_degree.computableInPolyTime.comp hword)
  have hcode : ComputableInPolyTime code inputEnc Cslib.Circuits.Boolean.encCode := by
    change ComputableInPolyTime (fun p => codeDecoder.decode (rawCode p)) inputEnc
      Cslib.Circuits.Boolean.encCode
    exact codeDecoder.computableInPolyTime.comp hrawCode
  have houtputs : ComputableInPolyTime outputs inputEnc encBits := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        Cslib.Complexity.evalCircuitOutputs (code p) p.2) inputEnc encBits
    exact Cslib.Complexity.computableInPolyTime_evalCircuitOutputs hcode hquery
  have haddressIndex (j : ℕ) :
      ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) × ℕ => j * (width z.1 + 1) + z.2)
        (encProd inputEnc encUnary) encUnary := by
    have hw := hwidth.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst inputEnc encUnary)
    fun_prop
  have haddressBits (j : ℕ) :
      ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => addressBits j p)
        inputEnc encBits := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        (List.range (width p)).map fun i => (outputs p).getD (j * (width p + 1) + i) false)
      inputEnc encBits
    apply Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp hwidth)
    have houtputs' := houtputs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst inputEnc encUnary)
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput houtputs'
      (haddressIndex j) false
  have haddress (j : ℕ) :
      ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => address j p)
        inputEnc encNat := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => Turing.MultiTapeTM.ofBits (addressBits j p))
      inputEnc encNat
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp (haddressBits j)
  have htableValue (j : ℕ) :
      ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => tableValue j p)
        inputEnc encBool := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        p.1.2.getD (address j p) false) inputEnc encBool
    exact Turing.MultiTapeTM.ComputableInPolyTime.listGetD_binary false htable (haddress j)
  have hsignIndex (j : ℕ) :
      ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => j * (width p + 1) + width p)
        inputEnc encUnary := by
    have hw := hwidth
    fun_prop
  have hsignValue (j : ℕ) :
      ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => signValue j p)
        inputEnc encBool := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        (outputs p).getD (j * (width p + 1) + width p) false) inputEnc encBool
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput houtputs (hsignIndex j) false
  have hliteralSat (j : ℕ) :
      ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => literalSat j p)
        inputEnc encBool := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        decide (tableValue j p = signValue j p)) inputEnc encBool
    fun_prop
  have hclauseSat : ComputableInPolyTime clauseSat inputEnc encBool := by
    change ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        literalSat 0 p || (literalSat 1 p || literalSat 2 p)) inputEnc encBool
    fun_prop
  have henc : Computable inputEnc := by
    exact Turing.MultiTapeTM.computable_encProd
      (Turing.MultiTapeTM.computable_encProd Computable.id Computable.id) Computable.id
  have hcomputable : Computable clauseSat := hclauseSat.isComputable.computable_bool henc
  refine ⟨clauseSat, hcomputable, ?_⟩
  intro x c hc σ a
  let table : List Bool := List.ofFn fun i : Fin (2 ^ x.labelBits) =>
    σ (varOfLabel x.labelBits i.val)
  have hwidth_spec : width ((encSuccinct3CNF x, table), List.ofFn a) = x.labelBits := by
    simp [width, encSuccinct3CNF_apply, Cslib.Complexity.MIP.encSuccinct3CNFFields,
      Cslib.Encoding.encProd_apply, Turing.MultiTapeTM.encUnary_apply,
      Cslib.Encoding.dropDelimited_delimit_append,
      Cslib.Encoding.undelimit_delimit_append]
  have hrawCode_spec :
      rawCode ((encSuccinct3CNF x, table), List.ofFn a) =
        Cslib.Circuits.Boolean.encCode x.code := by
    simp [rawCode, encSuccinct3CNF_apply, Cslib.Complexity.MIP.encSuccinct3CNFFields,
      Cslib.Encoding.encProd_apply, Turing.MultiTapeTM.encUnary_apply,
      Cslib.Circuits.Boolean.encCode, Cslib.Circuits.Circuit.encCode,
      Cslib.Encoding.dropDelimited_delimit_append]
  have hcode_spec : code ((encSuccinct3CNF x, table), List.ofFn a) = x.code := by
    change codeDecoder.decode (rawCode ((encSuccinct3CNF x, table), List.ofFn a)) = x.code
    rw [hrawCode_spec, codeDecoder.decode_enc]
  have houtputs_spec : outputs ((encSuccinct3CNF x, table), List.ofFn a) =
      List.ofFn (c.eval interpretation a) := by
    change Cslib.Complexity.evalCircuitOutputs
      (code ((encSuccinct3CNF x, table), List.ofFn a)) (List.ofFn a) = _
    rw [hcode_spec, ← hc]
    exact Cslib.Complexity.evalCircuitOutputs_code c a
  have haddressBits_length (j : Fin 3) :
      (addressBits j.val ((encSuccinct3CNF x, table), List.ofFn a)).length = x.labelBits := by
    simp only [addressBits, List.length_map, List.length_range]
    exact hwidth_spec
  have haddr (j : Fin 3) :
      addressBits j.val ((encSuccinct3CNF x, table), List.ofFn a) =
        List.ofFn (fun i : Fin x.labelBits =>
          c.eval interpretation a (SuccinctVerifier.addressWire x.labelBits j i)) := by
    apply List.ext_getElem (by simpa using haddressBits_length j)
    intro i hi _
    simp only [addressBits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hwidth_spec]
    rw [houtputs_spec]
    have hi' : i < x.labelBits := by rw [← haddressBits_length j]; exact hi
    have hmul : j.val * (x.labelBits + 1) < 3 * (x.labelBits + 1) :=
      Nat.mul_lt_mul_of_pos_right j.isLt (by omega)
    have hj : j.val ≤ 2 := by omega
    have hmul' : j.val * (x.labelBits + 1) ≤ 2 * (x.labelBits + 1) :=
      Nat.mul_le_mul_right (x.labelBits + 1) hj
    have hidx : j.val * (x.labelBits + 1) + i < 3 * (x.labelBits + 1) := by omega
    have hlen : (List.ofFn (c.eval interpretation a)).length = 3 * (x.labelBits + 1) := by
      simp only [List.length_ofFn]
    have hidx' : j.val * (x.labelBits + 1) + i < (List.ofFn (c.eval interpretation a)).length := by
      rw [hlen]
      exact hidx
    rw [List.getD_eq_getElem _ _ hidx', List.getElem_ofFn]
    rfl
  have hsign (j : Fin 3) :
      signValue j.val ((encSuccinct3CNF x, table), List.ofFn a) =
        c.eval interpretation a (SuccinctVerifier.signWire x.labelBits j) := by
    change (outputs ((encSuccinct3CNF x, table), List.ofFn a)).getD
      (j.val * (width ((encSuccinct3CNF x, table), List.ofFn a) + 1) +
        width ((encSuccinct3CNF x, table), List.ofFn a)) false = _
    rw [hwidth_spec]
    rw [houtputs_spec]
    have hmul : j.val * (x.labelBits + 1) < 3 * (x.labelBits + 1) :=
      Nat.mul_lt_mul_of_pos_right j.isLt (by omega)
    have hj : j.val ≤ 2 := by omega
    have hmul' : j.val * (x.labelBits + 1) ≤ 2 * (x.labelBits + 1) :=
      Nat.mul_le_mul_right (x.labelBits + 1) hj
    have hidx : j.val * (x.labelBits + 1) + x.labelBits < 3 * (x.labelBits + 1) := by omega
    have hlen : (List.ofFn (c.eval interpretation a)).length = 3 * (x.labelBits + 1) := by
      simp only [List.length_ofFn]
    have hidx' : j.val * (x.labelBits + 1) + x.labelBits <
        (List.ofFn (c.eval interpretation a)).length := by rw [hlen]; exact hidx
    rw [List.getD_eq_getElem _ _ hidx', List.getElem_ofFn]
    rfl
  have htableValue_spec (j : Fin 3) :
      tableValue j.val ((encSuccinct3CNF x, table), List.ofFn a) =
        σ (fun i : Fin x.labelBits =>
          c.eval interpretation a (SuccinctVerifier.addressWire x.labelBits j i)) := by
    change table.getD
      (Turing.MultiTapeTM.ofBits
        (addressBits j.val ((encSuccinct3CNF x, table), List.ofFn a))) false = _
    rw [haddr, Turing.MultiTapeTM.ofBits_ofFn, Cslib.BitString.val_equivFin_eq_ofBits]
    have hlt : Nat.ofBits
        (fun i : Fin x.labelBits =>
          c.eval interpretation a (SuccinctVerifier.addressWire x.labelBits j i)) <
          2 ^ x.labelBits := by
      rw [← Cslib.BitString.val_equivFin_eq_ofBits]
      exact (Cslib.BitString.equivFin x.labelBits _).isLt
    have htableLen : table.length = 2 ^ x.labelBits := by simp [table]
    rw [List.getD_eq_getElem table false (by rw [htableLen]; exact hlt)]
    simp only [table, List.getElem_ofFn, varOfLabel_ofBits]
  have hliteral (j : Fin 3) :
      literalSat j.val ((encSuccinct3CNF x, table), List.ofFn a) =
        decide (σ (fun i : Fin x.labelBits =>
          c.eval interpretation a (SuccinctVerifier.addressWire x.labelBits j i)) =
          c.eval interpretation a (SuccinctVerifier.signWire x.labelBits j)) := by
    simp only [literalSat, htableValue_spec j, hsign j]
  change (literalSat 0 ((encSuccinct3CNF x, table), List.ofFn a) ||
      (literalSat 1 ((encSuccinct3CNF x, table), List.ofFn a) ||
        literalSat 2 ((encSuccinct3CNF x, table), List.ofFn a))) =
    (SuccinctVerifier.clause c a).eval σ
  rw [hliteral ⟨0, by omega⟩, hliteral ⟨1, by omega⟩, hliteral ⟨2, by omega⟩]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, Bool.or_eq_true]
  simp only [decide_eq_true_eq]
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨⟨0, by omega⟩, h⟩
    · exact ⟨⟨1, by omega⟩, h⟩
    · exact ⟨⟨2, by omega⟩, h⟩
  · rintro ⟨⟨j, hj⟩, hjval⟩
    interval_cases j <;> simp_all

/-- A computable one-clause test can be
conjoined over the finitely many clause addresses encoded by the first unary field of an instance
word. -/
private theorem computable_all_clauseSat
    (clauseSat : ((List Bool × List Bool) × List Bool) → Bool) (hclauseSat : Computable clauseSat) :
    Computable (fun p : List Bool × List Bool =>
      (BitString.enumList (Cslib.Encoding.undelimit p.1).length).all fun a =>
        clauseSat ((p, a))) := by
  let addresses : (List Bool × List Bool) → List (List Bool) := fun p =>
    BitString.enumList (Cslib.Encoding.undelimit p.1).length
  have hdecode : Computable (fun p : List Bool × List Bool =>
      Cslib.Encoding.undelimit p.1) := by
    exact Internal.DecoderWords.undelimit_degree.isComputable.computable_bits.comp
      Computable.fst
  have haddresses : Computable addresses := by
    change Computable (BitString.enumList ∘ fun p : List Bool × List Bool =>
      (Cslib.Encoding.undelimit p.1).length)
    exact BitString.primrec_enumList.to_comp.comp
      (Computable.list_length.comp hdecode)
  have hlength : Computable fun p : List Bool × List Bool => (addresses p).length :=
    Computable.list_length.comp haddresses
  have hentry : Computable (fun r : (List Bool × List Bool) × (ℕ × Bool) =>
      (addresses r.1).getD r.2.1 []) := by
    exact (Primrec.list_getD ([] : List Bool)).to_comp.comp
      (haddresses.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have htest : Computable (fun r : (List Bool × List Bool) × (ℕ × Bool) =>
      clauseSat (r.1, (addresses r.1).getD r.2.1 [])) := by
    exact hclauseSat.comp (Computable.fst.pair hentry)
  have hstep : Computable₂ (fun p : List Bool × List Bool => fun q : ℕ × Bool =>
      q.2 && clauseSat ((p, (addresses p).getD q.1 []))) := by
    have hacc : Computable fun r : (List Bool × List Bool) × (ℕ × Bool) => r.2.2 :=
      Computable.snd.comp Computable.snd
    have hand : Computable fun r : (List Bool × List Bool) × (ℕ × Bool) =>
        r.2.2 && clauseSat ((r.1, (addresses r.1).getD r.2.1 [])) :=
      (Primrec.and.to_comp).comp hacc htest
    exact hand.to₂
  let fold (p : List Bool × List Bool) : Bool :=
    Nat.rec true (fun i acc => acc && clauseSat ((p, (addresses p).getD i [])))
      (addresses p).length
  have hfold : Computable fold := by
    exact Computable.nat_rec hlength (Computable.const true) hstep
  have hfold_true_iff (p : List Bool × List Bool) (n : ℕ) :
      (Nat.rec true (fun i acc => acc && clauseSat ((p, (addresses p).getD i []))) n = true) ↔
        ∀ i < n, clauseSat ((p, (addresses p).getD i [])) = true := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec true (fun i acc => acc &&
        clauseSat ((p, (addresses p).getD i []))) n &&
          clauseSat ((p, (addresses p).getD n [])) = true) ↔ _
      rw [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hall, hn⟩ i hi
        by_cases hin : i < n
        · exact hall i hin
        · have : i = n := by omega
          subst i
          exact hn
      · intro hall
        exact ⟨(fun i hi => hall i (by omega)), hall n (by omega)⟩
  have hfold_eq (p : List Bool × List Bool) :
      fold p = (addresses p).all fun a => clauseSat ((p, a)) := by
    apply Bool.eq_iff_iff.mpr
    rw [hfold_true_iff p (addresses p).length, List.all_eq_true,
      List.forall_mem_iff_getElem]
    constructor
    · intro h i hi
      have h' := h i hi
      rw [List.getD_eq_getElem (addresses p) [] hi] at h'
      exact h'
    · intro h i hi
      rw [List.getD_eq_getElem (addresses p) [] hi]
      exact h i hi
  apply hfold.of_eq
  intro p
  exact hfold_eq p

/-- Evaluating the decoded
succinct formula on a candidate assignment is computable from its instance word and assignment. -/
private theorem exists_computable_sat_eq_eval_toCNF :
    ∃ sat : List Bool × List Bool → Bool, Computable sat ∧
      ∀ (x : Succinct3CNFInstance)
        (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))), c.code = x.code →
        ∀ σ : BitString x.labelBits → Bool,
          sat (encSuccinct3CNF x,
            List.ofFn fun i : Fin (2 ^ x.labelBits) => σ (varOfLabel x.labelBits i.val)) =
            (SuccinctVerifier.toCNF c).eval σ := by
  obtain ⟨clauseSat, hclauseSat, hclauseSat_spec⟩ :=
    exists_computable_clauseSat
  let sat : List Bool × List Bool → Bool := fun p =>
    (BitString.enumList (Cslib.Encoding.undelimit p.1).length).all fun a =>
      clauseSat ((p, a))
  have hsat : Computable sat := by
    change Computable (fun p : List Bool × List Bool =>
      (BitString.enumList (Cslib.Encoding.undelimit p.1).length).all fun a =>
        clauseSat ((p, a)))
    exact computable_all_clauseSat
      clauseSat hclauseSat
  refine ⟨sat, hsat, ?_⟩
  intro x c hc σ
  let table : List Bool :=
    List.ofFn fun i : Fin (2 ^ x.labelBits) => σ (varOfLabel x.labelBits i.val)
  have hclauseBits : (Cslib.Encoding.undelimit (encSuccinct3CNF x)).length = x.clauseBits := by
    simp [encSuccinct3CNF_apply]
  apply Bool.eq_iff_iff.mpr
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff]
  change (BitString.enumList (Cslib.Encoding.undelimit (encSuccinct3CNF x)).length).all
      (fun a => clauseSat ((encSuccinct3CNF x, table), a)) = true ↔ _
  rw [hclauseBits, List.all_eq_true]
  constructor
  · intro hall a
    have hmem : List.ofFn a ∈ BitString.enumList x.clauseBits := by
      rw [BitString.enumList_eq_map_ofFn]
      exact List.mem_map.mpr ⟨a, BitString.mem_enum _ a, rfl⟩
    have h := hall (List.ofFn a) hmem
    rw [show table = List.ofFn (fun i : Fin (2 ^ x.labelBits) =>
      σ (varOfLabel x.labelBits i.val)) by rfl] at h
    rw [hclauseSat_spec x c hc σ a] at h
    exact h
  · intro hall a ha
    rw [BitString.enumList_eq_map_ofFn] at ha
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha
    subst a
    rw [hclauseSat_spec x c hc σ b]
    exact hall b

/-- The largest satisfying assignment is computable from the instance word: on the word of an
instance whose formula has a largest satisfying assignment `σ`, a computable function returns the
table of `σ`, indexed by the labels of the variables. -/
theorem exists_computable_lexMaxTable :
    ∃ tab : List Bool → List Bool, Computable tab ∧
      ∀ (x : Succinct3CNFInstance)
        (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))), c.code = x.code →
        0 < x.labelBits → ∀ σ : BitString x.labelBits → Bool,
        IsLexMaxSat (SuccinctVerifier.toCNF c) σ → ∀ b : BitString x.labelBits,
          (tab (encSuccinct3CNF x)).getD (Nat.ofBits b) false = σ b := by
  obtain ⟨sat, hsat, hsat_spec⟩ :=
    exists_computable_sat_eq_eval_toCNF
  let width : List Bool → ℕ := fun w => (undelimit (dropDelimited w)).length
  have hwidth : Computable width := by
    change Computable (fun w : List Bool => (undelimit (dropDelimited w)).length)
    exact Computable.list_length.comp
      (Internal.DecoderWords.undelimit_degree.isComputable.computable_bits.comp
        Internal.DecoderWords.dropDelimited_degree.isComputable.computable_bits)
  have hwidth_spec (x : Succinct3CNFInstance) :
      width (encSuccinct3CNF x) = x.labelBits := by
    simp [width, encSuccinct3CNF_apply]
  obtain ⟨solver, hsolver, hsolver_spec⟩ :=
    exists_computable_table_of_computable_sat sat width hsat hwidth
  let tab : List Bool → List Bool := fun w => solver (w, width w)
  have htab : Computable tab := by
    change Computable (solver ∘ fun w : List Bool => (w, width w))
    exact hsolver.comp (Computable.id.pair hwidth)
  refine ⟨tab, htab, ?_⟩
  intro x c hc hL σ hσ b
  have hsatσ : sat (encSuccinct3CNF x,
      List.ofFn fun i : Fin (2 ^ x.labelBits) => σ (varOfLabel x.labelBits i.val)) = true := by
    rw [hsat_spec x c hc σ]
    exact hσ.1
  have hmax : ∀ τ : BitString x.labelBits → Bool,
      sat (encSuccinct3CNF x,
        List.ofFn fun i : Fin (2 ^ x.labelBits) => τ (varOfLabel x.labelBits i.val)) = true →
      τ ≠ σ →
        ∃ v, τ v = false ∧ σ v = true ∧
          ∀ u, VarLT u v → τ u = σ u := by
    intro τ hτ hne
    apply hσ.2 τ
    · rw [← hsat_spec x c hc τ]
      exact hτ
    · exact hne
  have htable := hsolver_spec (encSuccinct3CNF x) x.labelBits σ (hwidth_spec x)
    hsatσ hmax b
  change (solver (encSuccinct3CNF x, width (encSuccinct3CNF x))).getD
    (Nat.ofBits b) false = σ b
  rw [hwidth_spec]
  exact htable

/-- Lay out a Boolean proof in blocks by word length, ordered within each block by `binaryValue`. -/
private def blockProofTable (p : List Bool → Bool) : ℕ → List Bool
  | 0 => [p []]
  | n + 1 => blockProofTable p n ++
      List.ofFn (fun i : Fin (2 ^ (n + 1)) => p (Cslib.BitString.binaryWord (n + 1) i))

private theorem blockProofTable_length (p : List Bool → Bool)
    (n : ℕ) :
    (blockProofTable p n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [blockProofTable]
  | succ n ih =>
    simp only [blockProofTable, List.length_append,
      List.length_ofFn, ih]
    rw [Nat.pow_succ]
    omega

private theorem blockProofTable_getD_tableIndex (p : List Bool → Bool)
    {n : ℕ} {w : List Bool} (hw : w.length ≤ n) :
    (blockProofTable p n).getD (tableIndex w) false = p w := by
  induction n with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    simp [blockProofTable, tableIndex,
      Cslib.BitString.binaryValue]
  | succ n ih =>
    by_cases hwb : w.length ≤ n
    · have hidx : tableIndex w <
          (blockProofTable p n).length := by
        rw [blockProofTable_length]
        dsimp [tableIndex]
        have hv := Cslib.BitString.binaryValue_lt_two_pow w
        have hp : 2 ^ (w.length + 1) ≤ 2 ^ (n + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hsmall : 2 ^ w.length - 1 + Cslib.BitString.binaryValue w <
            2 ^ (w.length + 1) - 1 := by omega
        exact hsmall.trans_le (Nat.sub_le_sub_right hp 1)
      rw [blockProofTable, List.getD_append _ _ _ _ hidx, ih hwb]
    · have hlen : w.length = n + 1 := by omega
      have hval : Cslib.BitString.binaryValue w < 2 ^ (n + 1) := by
        simpa [hlen] using Cslib.BitString.binaryValue_lt_two_pow w
      have hidx : (blockProofTable p n).length ≤ tableIndex w := by
        rw [blockProofTable_length]
        dsimp [tableIndex]
        rw [hlen]
        omega
      rw [blockProofTable, List.getD_append_right _ _ _ _ hidx]
      simp only [blockProofTable_length, tableIndex, hlen,
        Nat.add_sub_cancel_left]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_ite]
      split_ifs
      · simp only [Option.getD_some]
        rw [← hlen, Cslib.BitString.binaryWord_binaryValue]

/-- A proof that is `false`
on the words longer than `b` is the proof read from a table of length `2 ^ (b + 1) - 1`. -/
private theorem exists_table_finiteProof_eq (π : List Bool → Bool)
    (b : ℕ) (hπ : ∀ y : List Bool, b < y.length → π y = false) :
    ∃ T : List Bool, T.length = 2 ^ (b + 1) - 1 ∧ ∀ y, finiteProof b T y = π y := by
  refine ⟨blockProofTable π b,
    blockProofTable_length π b, fun y => ?_⟩
  unfold finiteProof
  by_cases hy : y.length ≤ b
  · have := blockProofTable_getD_tableIndex π hy
    simp only [hy, decide_true, Bool.true_and]
    exact this
  · simp [hy, hπ y (by omega)]

open Turing.MultiTapeTM in
/-- A function computable in polynomial time is, on the codes of its arguments, a primitive
recursive function of the code: the machine is run for a polynomial number of steps. -/
private theorem exists_computable_isHonestTable_primrec_of_polyTime {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hf : ComputableInPolyTime f encIn encOut) :
    ∃ g : List Bool → List Bool, Primrec g ∧ ∀ a, g (encIn a) = encOut (f a) := by
  obtain ⟨t, s, ht, -, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨fun w => (tm.runFor w (c * (w.length + 1) ^ d)).getD [], ?_, ?_⟩
  · have hpow : Primrec fun w : List Bool => (w.length + 1) ^ d :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.succ.comp Primrec.list_length)
        (Primrec.const d)
    have hclock : Primrec fun w : List Bool => c * (w.length + 1) ^ d :=
      Primrec.nat_mul.comp (Primrec.const c) hpow
    exact Primrec.option_getD.comp (tm.primrec_runFor.comp Primrec.id hclock) (Primrec.const [])
  · intro a
    obtain ⟨p, hhead, hhalt, hout, hlen, -⟩ :=
      (computesInTimeAndSpace_iff_exists_runPath (tm := tm)).mp (htm a)
    have hlast : p.last = tm.runFrom (tm.initCfg (encIn a)) p.length := by
      rw [← hhead]
      exact runPath_last_eq_runFrom p
    have hmem : encOut (f a) ∈ tm.runFor (encIn a) p.length := by
      rw [mem_runFor_iff]
      exact ⟨hlast ▸ hhalt, hlast ▸ hout⟩
    have hmem' := tm.runFor_mono (encIn a) (hlen.trans (hcd _)) hmem
    rw [Option.mem_def] at hmem'
    simp only [hmem', Option.getD_some]

/-- Framing a word (`delimit`) is primitive recursive. -/
private theorem exists_computable_isHonestTable_primrec_delimit :
    Primrec Cslib.Encoding.delimit := by
  have hpair : Primrec₂ fun (_ : List Bool) (bit : Bool) => [true, bit] :=
    Primrec₂.mk <| Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  exact (Primrec.list_append.comp (Primrec.list_flatMap Primrec.id hpair)
    (Primrec.const [false])).of_eq fun _ => rfl

/-- Reading a table is primitive recursive, uniformly in the bound, the table and the word. -/
private theorem exists_computable_isHonestTable_primrec_finiteProof :
    Primrec fun p : (ℕ × List Bool) × List Bool => finiteProof p.1.1 p.1.2 p.2 := by
  have hbool : Primrec fun bit : Bool => bit.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun bit => by
      cases bit <;> rfl
  have hstep : Primrec₂ fun (_ : List Bool) (accb : ℕ × Bool) =>
      2 * accb.1 + accb.2.toNat :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
      (hbool.comp (Primrec.snd.comp Primrec.snd))
  have hbinary : Primrec BitString.binaryValue :=
    (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep).of_eq fun _ => rfl
  have hpow : Primrec fun word : List Bool => 2 ^ word.length :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.list_length
  have hindex : Primrec fun word : List Bool => tableIndex word := by
    change Primrec fun word : List Bool => 2 ^ word.length - 1 + BitString.binaryValue word
    exact Primrec.nat_add.comp
      (Primrec.nat_sub.comp hpow (Primrec.const 1)) hbinary
  have hlength : Primrec fun p : (ℕ × List Bool) × List Bool =>
      decide (p.2.length ≤ p.1.1) :=
    Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)
  have hread : Primrec fun p : (ℕ × List Bool) × List Bool =>
      p.1.2.getD (tableIndex p.2) false :=
    (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) (hindex.comp Primrec.snd)
  exact (Primrec.and.comp hlength hread).of_eq fun _ => rfl

/-- Acceptance with
probability one of the round, against the proof read from a table `T` on the words of length at
most `q |x|`, is a computable test of the instance word and `T`. (The round reads finitely many
addresses, from finitely many words of coins: `run_proofRound`, `fixedRound`; an address longer
than `q |x|` reads `false`.) -/
private theorem exists_computable_acceptTest (q : Polynomial ℕ) :
    ∃ test : List Bool × List Bool → Bool, Computable test ∧
      ∀ (x : Succinct3CNFInstance) (T : List Bool),
        test (encSuccinct3CNF x, T) = true ↔
          acceptProb (proofRound x)
            (Prover.ofProof
              (fun y => finiteProof (q.eval (encSuccinct3CNF x).length) T y)) = 1 := by
  obtain ⟨m, P, -, hm, -, hprob⟩ := exists_nonadaptive_proofRound
  obtain ⟨gm, hgm, hgm_spec⟩ := exists_computable_isHonestTable_primrec_of_polyTime hm
  obtain ⟨gc, hgc, hgc_spec⟩ :=
    exists_computable_isHonestTable_primrec_of_polyTime P.count_polyTime
  obtain ⟨gq, hgq, hgq_spec⟩ :=
    exists_computable_isHonestTable_primrec_of_polyTime P.query_polyTime
  obtain ⟨gb, hgb, hgb_spec⟩ :=
    exists_computable_isHonestTable_primrec_of_polyTime P.combine_polyTime
  let run : (List Bool × List Bool) × List Bool → Bool := fun a =>
    (gb (Cslib.Encoding.delimit (Cslib.Encoding.delimit a.1.1 ++ a.2) ++
      (List.range (gc (Cslib.Encoding.delimit a.1.1 ++ a.2)).length).map fun j =>
        finiteProof (q.eval a.1.1.length) a.1.2
          (gq (Cslib.Encoding.delimit (Cslib.Encoding.delimit a.1.1 ++ a.2) ++
            encUnary j)))).head?.getD false
  let test : List Bool × List Bool → Bool := fun a =>
    (BitString.enumList (gm a.1).length).all fun ρ => run (a, ρ)
  refine ⟨test, ?_, ?_⟩
  · have hdel := exists_computable_isHonestTable_primrec_delimit
    have hfp := exists_computable_isHonestTable_primrec_finiteProof
    have hu : Primrec fun a : (List Bool × List Bool) × List Bool => a.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hT : Primrec fun a : (List Bool × List Bool) × List Bool => a.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hi : Primrec fun a : (List Bool × List Bool) × List Bool =>
        Cslib.Encoding.delimit a.1.1 ++ a.2 :=
      Primrec.list_append.comp (hdel.comp hu) Primrec.snd
    have hdi : Primrec fun a : (List Bool × List Bool) × List Bool =>
        Cslib.Encoding.delimit (Cslib.Encoding.delimit a.1.1 ++ a.2) :=
      hdel.comp hi
    have hcount : Primrec fun a : (List Bool × List Bool) × List Bool =>
        List.range (gc (Cslib.Encoding.delimit a.1.1 ++ a.2)).length :=
      Primrec.list_range.comp (Primrec.list_length.comp (hgc.comp hi))
    have hb : Primrec fun a : (List Bool × List Bool) × List Bool => q.eval a.1.1.length :=
      (primrec_eval q).comp (Primrec.list_length.comp hu)
    have hentry : Primrec₂ fun (a : (List Bool × List Bool) × List Bool) (j : ℕ) =>
        finiteProof (q.eval a.1.1.length) a.1.2
          (gq (Cslib.Encoding.delimit (Cslib.Encoding.delimit a.1.1 ++ a.2) ++
            encUnary j)) := by
      apply Primrec₂.mk
      exact hfp.comp (Primrec.pair (Primrec.pair (hb.comp Primrec.fst) (hT.comp Primrec.fst))
        (hgq.comp (Primrec.list_append.comp (hdi.comp Primrec.fst)
          (primrec_encUnary.comp Primrec.snd))))
    have hans := Primrec.list_map hcount hentry
    have hrun : Primrec run :=
      Primrec.option_getD.comp (Primrec.list_head?.comp
        (hgb.comp (Primrec.list_append.comp hdi hans))) (Primrec.const false)
    have htest : Primrec test :=
      Primrec.list_all (BitString.primrec_enumList.comp
        (Primrec.list_length.comp (hgm.comp Primrec.fst))) hrun.to₂
    exact htest.to_comp
  · intro x T
    let π : List Bool → Bool := fun y => finiteProof (q.eval (encSuccinct3CNF x).length) T y
    have hrunEq : ∀ ρ : BitString (m x), run ((encSuccinct3CNF x, T), List.ofFn ρ) =
        P.run {w | π w = true} (x, List.ofFn ρ) := by
      intro ρ
      have hc : (gc (Cslib.Encoding.delimit (encSuccinct3CNF x) ++ List.ofFn ρ)).length =
          P.count (x, List.ofFn ρ) := by
        have h := hgc_spec (x, List.ofFn ρ)
        change gc (Cslib.Encoding.delimit (encSuccinct3CNF x) ++ List.ofFn ρ) =
          List.replicate (P.count (x, List.ofFn ρ)) true at h
        rw [h, List.length_replicate]
      have hq' : ∀ j, gq (Cslib.Encoding.delimit (Cslib.Encoding.delimit (encSuccinct3CNF x) ++
          List.ofFn ρ) ++ encUnary j) = P.query ((x, List.ofFn ρ), j) :=
        fun j => hgq_spec ((x, List.ofFn ρ), j)
      have hb' : ∀ ans, (gb (Cslib.Encoding.delimit (Cslib.Encoding.delimit (encSuccinct3CNF x) ++
          List.ofFn ρ) ++ ans)).head?.getD false = P.combine ((x, List.ofFn ρ), ans) := by
        intro ans
        have h := hgb_spec ((x, List.ofFn ρ), ans)
        change gb (Cslib.Encoding.delimit (Cslib.Encoding.delimit (encSuccinct3CNF x) ++
          List.ofFn ρ) ++ ans) = [P.combine ((x, List.ofFn ρ), ans)] at h
        rw [h]
        rfl
      change (gb (Cslib.Encoding.delimit (Cslib.Encoding.delimit (encSuccinct3CNF x) ++
          List.ofFn ρ) ++
        (List.range (gc (Cslib.Encoding.delimit (encSuccinct3CNF x) ++ List.ofFn ρ)).length).map
          fun j => π (gq (Cslib.Encoding.delimit (Cslib.Encoding.delimit (encSuccinct3CNF x) ++
            List.ofFn ρ) ++ encUnary j)))).head?.getD false = _
      rw [hb', hc]
      simp only [hq', NonadaptiveProc.run, truthTableAnswers]
      congr 2
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        simp [π]
    have hall : test (encSuccinct3CNF x, T) = true ↔
        ∀ ρ : BitString (m x), P.run {w | π w = true} (x, List.ofFn ρ) = true := by
      have hlen : (gm (encSuccinct3CNF x)).length = m x := by
        have h := hgm_spec x
        change gm (encSuccinct3CNF x) = List.replicate (m x) true at h
        rw [h, List.length_replicate]
      change (BitString.enumList (gm (encSuccinct3CNF x)).length).all
          (fun ρ => run ((encSuccinct3CNF x, T), ρ)) = true ↔ _
      rw [hlen, List.all_eq_true, BitString.enumList_eq_map_ofFn]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · intro h ρ
        rw [← hrunEq ρ]
        exact h ρ (BitString.mem_enum _ ρ)
      · intro h ρ _
        rw [hrunEq ρ]
        exact h ρ
    rw [hall, hprob x π]
    have h2 : (2 : ℝ≥0∞) ^ m x ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2' : (2 : ℝ≥0∞) ^ m x ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.div_eq_one_iff h2 h2']
    have hcard : (Finset.univ : Finset (BitString (m x))).card = 2 ^ m x := by
      simp
    constructor
    · intro h
      have hfilter : (Finset.univ.filter fun ρ : BitString (m x) =>
          P.run {w | π w = true} (x, List.ofFn ρ) = true) = Finset.univ :=
        Finset.filter_true_of_mem fun ρ _ => h ρ
      rw [hfilter, hcard]
      norm_num
    · intro h ρ
      have hcard' : (Finset.univ.filter fun ρ : BitString (m x) =>
          P.run {w | π w = true} (x, List.ofFn ρ) = true).card =
          (Finset.univ : Finset (BitString (m x))).card := by
        rw [hcard]
        exact_mod_cast h
      have := Finset.filter_card_eq hcard' ρ (Finset.mem_univ ρ)
      exact this

/-- The number of label bits and the prime of the field of an instance are primitive recursive
functions of the instance word (both are computable in polynomial time in unary). -/
private theorem exists_primrec_labelBits_prime :
    ∃ gL gp : List Bool → ℕ, Primrec gL ∧ Primrec gp ∧ ∀ x : Succinct3CNFInstance,
      gL (encSuccinct3CNF x) = x.labelBits ∧
        gp (encSuccinct3CNF x) = bertrandPrime x.fieldBound := by
  have hL : ComputableInPolyTime (fun x : Succinct3CNFInstance => x.labelBits)
      encSuccinct3CNF encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun x : Succinct3CNFInstance => bertrandPrime x.fieldBound)
      encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_bertrandPrime Succinct3CNFInstance.computableInPolyTime_fieldBound
  obtain ⟨g1, hg1, hg1s⟩ := exists_computable_isHonestTable_primrec_of_polyTime hL
  obtain ⟨g2, hg2, hg2s⟩ := exists_computable_isHonestTable_primrec_of_polyTime hp
  have hlen : ∀ n : ℕ, (encUnary n).length = n := fun n => List.length_replicate
  refine ⟨fun u => (g1 u).length, fun u => (g2 u).length, Primrec.list_length.comp hg1,
    Primrec.list_length.comp hg2, fun x => ⟨?_, ?_⟩⟩
  · change (g1 (encSuccinct3CNF x)).length = _
    rw [hg1s x, hlen]
  · change (g2 (encSuccinct3CNF x)).length = _
    rw [hg2s x, hlen]

/-- The lists of length `L` with entries below `p`: the canonical representatives of the points
of `(ZMod p) ^ L`. -/
private def exists_computable_isHonestTable_pointList (p : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | L + 1 => (exists_computable_isHonestTable_pointList p L).flatMap fun l =>
      (List.range p).map fun a => a :: l

private theorem exists_computable_isHonestTable_mem_pointList {p : ℕ} :
    ∀ {L : ℕ} {l : List ℕ}, l ∈ exists_computable_isHonestTable_pointList p L ↔
      l.length = L ∧ ∀ a ∈ l, a < p
  | 0, l => by
    cases l <;> simp [exists_computable_isHonestTable_pointList]
  | L + 1, l => by
    cases l with
    | nil => simp [exists_computable_isHonestTable_pointList]
    | cons a l =>
      simp only [exists_computable_isHonestTable_pointList, List.mem_flatMap, List.mem_map,
        List.mem_range, exists_computable_isHonestTable_mem_pointList, List.length_cons,
        List.mem_cons, forall_eq_or_imp, List.cons.injEq]
      constructor
      · rintro ⟨l', ⟨hl', hl'p⟩, a', ha', rfl, rfl⟩
        exact ⟨by omega, ha', hl'p⟩
      · rintro ⟨hlen, ha, hl⟩
        exact ⟨l, ⟨by omega, hl⟩, a, ha, rfl, rfl⟩

private theorem exists_computable_isHonestTable_primrec_pointList :
    Primrec fun a : ℕ × ℕ => exists_computable_isHonestTable_pointList a.2 a.1 := by
  have hstep : Primrec₂ fun (a : ℕ × ℕ) (r : ℕ × List (List ℕ)) =>
      r.2.flatMap fun l => (List.range a.2).map fun x => x :: l := by
    apply Primrec₂.mk
    exact Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec₂.mk (Primrec.list_map
        (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec₂.mk (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))))
  refine (Primrec.nat_rec' Primrec.fst (Primrec.const [[]]) hstep).of_eq ?_
  rintro ⟨L, p⟩
  induction L with
  | zero => rfl
  | succ L ih =>
    dsimp only at ih ⊢
    rw [exists_computable_isHonestTable_pointList, ← ih]

private theorem exists_computable_isHonestTable_forall_pointList {L p : ℕ} (hp : 0 < p)
    (P : List ℕ → Prop) :
    (∀ zl ∈ exists_computable_isHonestTable_pointList p L, P zl) ↔
      ∀ z : Fin L → ZMod p, P (List.ofFn fun i => (z i).val) := by
  have : NeZero p := ⟨hp.ne'⟩
  constructor
  · intro h z
    apply h
    rw [exists_computable_isHonestTable_mem_pointList]
    refine ⟨List.length_ofFn, ?_⟩
    intro a ha
    simp only [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact ZMod.val_lt (z i)
  · intro h zl hzl
    rw [exists_computable_isHonestTable_mem_pointList] at hzl
    obtain ⟨hlen, hlt⟩ := hzl
    have h' := h (fun i => ((zl[i.val]'(by omega) : ℕ) : ZMod p))
    have heq : (List.ofFn fun i : Fin L => (((zl[i.val]'(by omega) : ℕ) : ZMod p)).val) = zl := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.getElem_ofFn, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _))
    rw [heq] at h'
    exact h'

/-- Reading a word as a number, least significant bit first, is primitive recursive. -/
private theorem exists_computable_isHonestTable_primrec_ofBits :
    Primrec Turing.MultiTapeTM.ofBits := by
  have hbool : Primrec fun bit : Bool => bit.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun bit => by
      cases bit <;> rfl
  have hstep : Primrec₂ fun (_ : List Bool) (q : Bool × ℕ) => 2 * q.2 + q.1.toNat :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      (hbool.comp (Primrec.fst.comp Primrec.snd))
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq fun w => ?_
  change w.foldr (fun b s => 2 * s + b.toNat) 0 = Turing.MultiTapeTM.ofBits w
  unfold Turing.MultiTapeTM.ofBits
  congr 1
  funext bit s
  rw [Nat.bit_val]

/-- For
`0 < p`, the value at a point `z` of `(ZMod p) ^ L` of the multilinear extension of the
assignment read from the word `tw` (the variable with label `bs` has the value
`tw.getD (Nat.ofBits bs) false`) is the residue of a primitive recursive function of `L`, `p`,
`tw` and the canonical representatives `(z i).val` of the coordinates of `z`. (The value is the
sum over the labels `a` with a `true` value of the product over `i` of `z i` or `1 - z i`; in
natural numbers `1 - z i` is replaced by `1 + (p - (z i).val)`.) -/
private theorem exists_primrec_mleValue :
    ∃ F : (ℕ × ℕ) × (List Bool × List ℕ) → ℕ, Primrec F ∧
      ∀ (L p : ℕ), 0 < p → ∀ (tw : List Bool) (z : Fin L → ZMod p),
        eval z (assignmentPoly p fun bs : BitString L => tw.getD (Nat.ofBits bs) false) =
          (F ((L, p), (tw, List.ofFn fun i => (z i).val)) : ZMod p) := by
  have hofBits := exists_computable_isHonestTable_primrec_ofBits
  let factor : (ℕ × (List Bool × List ℕ)) × ℕ → ℕ := fun a =>
    if a.1.2.1.getD a.2 false then a.1.2.2.getD a.2 0 else 1 + (a.1.1 - a.1.2.2.getD a.2 0)
  let term : ((ℕ × ℕ) × (List Bool × List ℕ)) × List Bool → ℕ := fun a =>
    if a.1.2.1.getD (Turing.MultiTapeTM.ofBits a.2) false then
      (List.range a.1.1.1).foldr (fun i acc => factor ((a.1.1.2, (a.2, a.1.2.2)), i) * acc) 1
    else 0
  let F : (ℕ × ℕ) × (List Bool × List ℕ) → ℕ := fun a =>
    ((BitString.enumList a.1.1).map fun bl => term (a, bl)).sum
  refine ⟨F, ?_, ?_⟩
  · have hfactor : Primrec factor := by
      have hbl : Primrec fun a : (ℕ × (List Bool × List ℕ)) × ℕ => a.1.2.1.getD a.2 false :=
        (Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd
      have hzl : Primrec fun a : (ℕ × (List Bool × List ℕ)) × ℕ => a.1.2.2.getD a.2 0 :=
        (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd
      exact (Primrec.cond hbl hzl (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) hzl))).of_eq fun a => by
          simp only [factor]
          cases a.1.2.1.getD a.2 false <;> rfl
    have hterm : Primrec term := by
      have hcond : Primrec fun a : ((ℕ × ℕ) × (List Bool × List ℕ)) × List Bool =>
          a.1.2.1.getD (Turing.MultiTapeTM.ofBits a.2) false :=
        (Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (hofBits.comp Primrec.snd)
      have hstep : Primrec₂ fun (a : ((ℕ × ℕ) × (List Bool × List ℕ)) × List Bool)
          (q : ℕ × ℕ) => factor ((a.1.1.2, (a.2, a.1.2.2)), q.1) * q.2 := by
        apply Primrec₂.mk
        exact Primrec.nat_mul.comp (hfactor.comp (Primrec.pair (Primrec.pair
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
          (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
      have hprod := Primrec.list_foldr
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const 1) hstep
      exact (Primrec.cond hcond hprod (Primrec.const 0)).of_eq fun a => by
        simp only [term]
        cases a.1.2.1.getD (Turing.MultiTapeTM.ofBits a.2) false <;> rfl
    exact Primrec.list_sum (Primrec.list_map
      (BitString.primrec_enumList.comp (Primrec.fst.comp Primrec.fst)) hterm.to₂)
  · intro L p hp tw z
    have : NeZero p := ⟨hp.ne'⟩
    have hfold : ∀ (l : List ℕ) (g : ℕ → ℕ),
        l.foldr (fun i acc => g i * acc) 1 = (l.map g).prod := by
      intro l g
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    have hrange : ∀ g : ℕ → ℕ, (List.range L).map g = List.ofFn fun i : Fin L => g i := by
      intro g
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    have hterm : ∀ a : BitString L,
        ((term (((L, p), (tw, List.ofFn fun i => (z i).val)), List.ofFn a) : ℕ) : ZMod p) =
          bitVal (ZMod p) (tw.getD (Nat.ofBits a) false) *
            ∏ i, if a i then z i else 1 - z i := by
      intro a
      have hbits : Turing.MultiTapeTM.ofBits (List.ofFn a) = Nat.ofBits a := by
        rw [Turing.MultiTapeTM.ofBits_ofFn, BitString.val_equivFin_eq_ofBits]
      simp only [term, hbits]
      cases tw.getD (Nat.ofBits a) false with
      | false => simp
      | true =>
        simp only [↓reduceIte, bitVal_true, one_mul]
        rw [hfold, hrange, List.prod_ofFn, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have ha : (List.ofFn a).getD i.val false = a i := by
          rw [List.getD_eq_getElem _ _ (by simp)]
          simp
        have hz : (List.ofFn fun k => (z k).val).getD i.val 0 = (z i).val := by
          rw [List.getD_eq_getElem _ _ (by simp)]
          simp
        simp only [factor, ha, hz]
        cases hai : a i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Nat.cast_add, Nat.cast_sub (ZMod.val_le (z i)), ZMod.natCast_self,
            ZMod.natCast_zmod_val, Nat.cast_one]
          ring
        · simp only [↓reduceIte]
          exact ZMod.natCast_zmod_val (z i)
    simp only [assignmentPoly, multilinearExtension, map_sum, map_mul, MvPolynomial.eval_C,
      eval_indicatorPoly_apply]
    change _ = ((((BitString.enumList L).map fun bl =>
      term (((L, p), (tw, List.ofFn fun i => (z i).val)), bl)).sum : ℕ) : ZMod p)
    rw [BitString.enumList_eq_map_ofFn, List.map_map, Nat.cast_list_sum, List.map_map,
      ← List.sum_toFinset _ (BitString.nodup_enum L)]
    have huniv : (BitString.enum L).toFinset = Finset.univ := by
      ext a
      simp
    rw [huniv]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (hterm a).symm

/-- The
entry at a point `z` of `(ZMod p) ^ L` of the point table of the proof read from a table `T` (on
the words of length at most `b`) is the residue of a primitive recursive function of `p`, `T`,
`b` and the canonical representatives `(z i).val` of the coordinates of `z`. (It is
`ProofWord.value` of that proof at the key `pointTableKey` of the representatives, on `p.size`
bits, see `proofPoint`.) -/
private theorem exists_primrec_pointValue :
    ∃ G : ℕ × ((List Bool × ℕ) × List ℕ) → ℕ, Primrec G ∧
      ∀ (p : ℕ) (T : List Bool) (b : ℕ) {L : ℕ} (z : Fin L → ZMod p),
        proofPoint (fun y => finiteProof b T y) p z =
          (G (p, ((T, b), List.ofFn fun i => (z i).val)) : ZMod p) := by
  obtain ⟨gb, hgb, hgbs⟩ :=
    exists_computable_isHonestTable_primrec_of_polyTime ComputableInPolyTime.unary_to_binary
  have hbits : Primrec fun n : ℕ => gb (encUnary n) := hgb.comp primrec_encUnary
  have hdel := exists_computable_isHonestTable_primrec_delimit
  have hfp := exists_computable_isHonestTable_primrec_finiteProof
  have hofBits := exists_computable_isHonestTable_primrec_ofBits
  have hkey : Primrec fun zl : List ℕ => pointTableKey zl := by
    have henc : Primrec₂ fun (_ : List ℕ) (a : ℕ) => Cslib.Encoding.delimit (encUnary a) :=
      Primrec₂.mk (hdel.comp (primrec_encUnary.comp Primrec.snd))
    exact (Primrec.list_cons.comp (Primrec.const false)
      (Primrec.list_flatMap Primrec.id henc)).of_eq fun zl => rfl
  let G : ℕ × ((List Bool × ℕ) × List ℕ) → ℕ := fun a =>
    Turing.MultiTapeTM.ofBits ((List.range (gb (encUnary a.1)).length).map fun i =>
      finiteProof a.2.1.2 a.2.1.1
        (Cslib.Encoding.delimit (pointTableKey a.2.2) ++ gb (encUnary i)))
  refine ⟨G, ?_, ?_⟩
  · have hw : Primrec fun a : ℕ × ((List Bool × ℕ) × List ℕ) =>
        List.range (gb (encUnary a.1)).length :=
      Primrec.list_range.comp (Primrec.list_length.comp (hbits.comp Primrec.fst))
    have hentry : Primrec₂ fun (a : ℕ × ((List Bool × ℕ) × List ℕ)) (i : ℕ) =>
        finiteProof a.2.1.2 a.2.1.1
          (Cslib.Encoding.delimit (pointTableKey a.2.2) ++ gb (encUnary i)) := by
      apply Primrec₂.mk
      exact hfp.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.list_append.comp
          (hdel.comp (hkey.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          (hbits.comp Primrec.snd)))
    exact hofBits.comp (Primrec.list_map hw hentry)
  · intro p T b L z
    have hlen : (gb (encUnary p)).length = p.size := by
      rw [hgbs p]
      exact Nat.size_eq_bits_len p
    change ((ProofWord.value (fun y => finiteProof b T y)
        (pointTableKey (List.ofFn fun k => (z k).val)) p.size : ℕ) : ZMod p) =
      ((Turing.MultiTapeTM.ofBits ((List.range (gb (encUnary p)).length).map fun i =>
        finiteProof b T (Cslib.Encoding.delimit (pointTableKey (List.ofFn fun k => (z k).val)) ++
          gb (encUnary i))) : ℕ) : ZMod p)
    rw [hlen]
    unfold ProofWord.value
    congr 2
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [hgbs i]
      rfl

/-- For
`0 < p`, the deterministic correction answer `correctionAnswer` on the proof read from a table `T`
(on the words of length at most `b`), at a point `z` and a direction `v` of `(ZMod p) ^ L`, is a
primitive recursive function of `L`, `p`, `T`, `b` and the canonical representatives of the
coordinates of `z` and `v`. (`correctionAnswer` reads the reply word and the point table on the
`L + 1` points of the line by list operations on these representatives.) -/
private theorem exists_primrec_correctionAnswer :
    ∃ H : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) → Option ℕ, Primrec H ∧
      ∀ (L p : ℕ), 0 < p → ∀ (T : List Bool) (b : ℕ) (z v : Fin L → ZMod p),
        correctionAnswer (fun y => finiteProof b T y) z v =
          H ((L, p), ((T, b), (List.ofFn fun i => (z i).val, List.ofFn fun i => (v i).val))) := by
  obtain ⟨G, hG, hGspec⟩ := exists_primrec_pointValue
  obtain ⟨gbits, hgbits, hgbitss⟩ :=
    exists_computable_isHonestTable_primrec_of_polyTime ComputableInPolyTime.unary_to_binary
  have hRLpoly : ComputableInPolyTime (fun a : ℕ × ℕ => QBFProtocol.replyLimit a.1 a.2)
      (encProd encUnary encUnary) encUnary :=
    QBFProtocol.computableInPolyTime_replyLimit (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.snd _ _)
  obtain ⟨gRL, hgRL, hgRLs⟩ := exists_computable_isHonestTable_primrec_of_polyTime hRLpoly
  have hchkpoly : ComputableInPolyTime
      (fun a : ℕ × (ℕ × (List Bool × List ℕ)) => checkLineReply a.1 a.2.1 a.2.2.1 a.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encBits (encList encUnary)))) encBool := by
    fun_prop
  obtain ⟨gchk, hgchk, hgchks⟩ := exists_computable_isHonestTable_primrec_of_polyTime hchkpoly
  have hvalpoly : ComputableInPolyTime (fun a : ℕ × (ℕ × List Bool) =>
      Polynomial.evalCoeffListMod a.1 0 (QBFProtocol.decodeReply a.1 a.2.1 a.2.2))
      (encProd encUnary (encProd encUnary encBits)) encUnary := by
    fun_prop
  obtain ⟨gval, hgval, hgvals⟩ := exists_computable_isHonestTable_primrec_of_polyTime hvalpoly
  have hdel := exists_computable_isHonestTable_primrec_delimit
  have hfp := exists_computable_isHonestTable_primrec_finiteProof
  have huenc : Primrec fun n : ℕ => Cslib.Encoding.delimit (encUnary n) :=
    hdel.comp primrec_encUnary
  have hencList : Primrec fun l : List ℕ =>
      l.flatMap fun n => Cslib.Encoding.delimit (encUnary n) :=
    Primrec.list_flatMap Primrec.id (huenc.comp Primrec.snd).to₂
  have hkey : Primrec₂ correctionKey := by
    apply Primrec₂.mk
    exact (Primrec.list_cons.comp (Primrec.const true) (Primrec.list_cons.comp
      (Primrec.const true) (Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_append.comp (hdel.comp (hencList.comp Primrec.fst))
          (hencList.comp Primrec.snd))))).of_eq fun _ => rfl
  let wordF : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) → List Bool := fun a =>
    (List.range (gRL (Cslib.Encoding.delimit (encUnary a.1.2) ++ encUnary a.1.1)).length).map
      fun i => finiteProof a.2.1.2 a.2.1.1
        (Cslib.Encoding.delimit (correctionKey a.2.2.1 a.2.2.2) ++ gbits (encUnary i))
  let readsF : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) → List ℕ := fun a =>
    (List.range (a.1.1 + 1)).map fun i =>
      G (a.1.2, ((a.2.1.1, a.2.1.2), (List.range a.1.1).map fun j =>
        (a.2.2.1.getD j 0 + (i + 1) * a.2.2.2.getD j 0) % a.1.2)) % a.1.2
  let okF : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) → Bool := fun a =>
    (gchk (Cslib.Encoding.delimit (encUnary a.1.2) ++ (Cslib.Encoding.delimit (encUnary a.1.1) ++
      (Cslib.Encoding.delimit (wordF a) ++ (readsF a).flatMap fun r =>
        Cslib.Encoding.delimit (encUnary r))))).head?.getD false
  let valueF : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) → ℕ := fun a =>
    (gval (Cslib.Encoding.delimit (encUnary a.1.2) ++
      (Cslib.Encoding.delimit (encUnary a.1.1) ++ wordF a))).length
  refine ⟨fun a => cond (okF a) (some (valueF a)) none, ?_, ?_⟩
  · have hL : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) => a.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hp : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) => a.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hT : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) => a.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hb : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) => a.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hzl : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) => a.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hvl : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) => a.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hword : Primrec wordF := by
      have hrange : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) =>
          List.range (gRL (Cslib.Encoding.delimit (encUnary a.1.2) ++ encUnary a.1.1)).length :=
        Primrec.list_range.comp (Primrec.list_length.comp (hgRL.comp
          (Primrec.list_append.comp (huenc.comp hp) (primrec_encUnary.comp hL))))
      have hentry : Primrec₂ fun (a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)))
          (i : ℕ) => finiteProof a.2.1.2 a.2.1.1
            (Cslib.Encoding.delimit (correctionKey a.2.2.1 a.2.2.2) ++ gbits (encUnary i)) := by
        apply Primrec₂.mk
        exact hfp.comp (Primrec.pair (Primrec.pair (hb.comp Primrec.fst) (hT.comp Primrec.fst))
          (Primrec.list_append.comp
            (hdel.comp (hkey.comp (hzl.comp Primrec.fst) (hvl.comp Primrec.fst)))
            (hgbits.comp (primrec_encUnary.comp Primrec.snd))))
      exact Primrec.list_map hrange hentry
    have hreads : Primrec readsF := by
      have hrange : Primrec fun a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)) =>
          List.range (a.1.1 + 1) :=
        Primrec.list_range.comp (Primrec.succ.comp hL)
      have hcoord : Primrec₂ fun (q : ((ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ))) × ℕ)
          (j : ℕ) => (q.1.2.2.1.getD j 0 + (q.2 + 1) * q.1.2.2.2.getD j 0) % q.1.1.2 := by
        apply Primrec₂.mk
        exact Primrec.nat_mod.comp (Primrec.nat_add.comp
          ((Primrec.list_getD 0).comp (hzl.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
            ((Primrec.list_getD 0).comp (hvl.comp (Primrec.fst.comp Primrec.fst))
              Primrec.snd)))
          (hp.comp (Primrec.fst.comp Primrec.fst))
      have hpt : Primrec fun q : ((ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ))) × ℕ =>
          (List.range q.1.1.1).map fun j =>
            (q.1.2.2.1.getD j 0 + (q.2 + 1) * q.1.2.2.2.getD j 0) % q.1.1.2 :=
        Primrec.list_map (Primrec.list_range.comp (hL.comp Primrec.fst)) hcoord
      have hentry : Primrec₂ fun (a : (ℕ × ℕ) × ((List Bool × ℕ) × (List ℕ × List ℕ)))
          (i : ℕ) => G (a.1.2, ((a.2.1.1, a.2.1.2), (List.range a.1.1).map fun j =>
            (a.2.2.1.getD j 0 + (i + 1) * a.2.2.2.getD j 0) % a.1.2)) % a.1.2 := by
        apply Primrec₂.mk
        exact Primrec.nat_mod.comp (hG.comp (Primrec.pair (hp.comp Primrec.fst)
          (Primrec.pair (Primrec.pair (hT.comp Primrec.fst) (hb.comp Primrec.fst)) hpt)))
          (hp.comp Primrec.fst)
      exact Primrec.list_map hrange hentry
    have hok : Primrec okF :=
      Primrec.option_getD.comp (Primrec.list_head?.comp (hgchk.comp
        (Primrec.list_append.comp (huenc.comp hp) (Primrec.list_append.comp (huenc.comp hL)
          (Primrec.list_append.comp (hdel.comp hword) (hencList.comp hreads))))))
        (Primrec.const false)
    have hvalue : Primrec valueF :=
      Primrec.list_length.comp (hgval.comp (Primrec.list_append.comp (huenc.comp hp)
        (Primrec.list_append.comp (huenc.comp hL) hword)))
    exact Primrec.cond hok (Primrec.option_some.comp hvalue) (Primrec.const none)
  · intro L p hp T b z v
    have : NeZero p := ⟨hp.ne'⟩
    have hRL : (gRL (Cslib.Encoding.delimit (encUnary p) ++ encUnary L)).length =
        QBFProtocol.replyLimit p L := by
      have h := hgRLs (p, L)
      change gRL (Cslib.Encoding.delimit (encUnary p) ++ encUnary L) =
        encUnary (QBFProtocol.replyLimit p L) at h
      rw [h]
      exact List.length_replicate
    have hword : wordF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
        List.ofFn fun i => (v i).val))) = correctionReply (fun y => finiteProof b T y) z v := by
      change (List.range (gRL (Cslib.Encoding.delimit (encUnary p) ++
        encUnary L)).length).map _ = _
      rw [hRL]
      unfold correctionReply
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        rw [hgbitss i]
        rfl
    have hreads : readsF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
        List.ofFn fun i => (v i).val))) = List.ofFn fun i : Fin (L + 1) =>
          (proofPoint (fun y => finiteProof b T y) p
            (z + ((i.val + 1 : ℕ) : ZMod p) • v)).val := by
      apply List.ext_getElem
      · simp [readsF]
      · intro i h1 h2
        simp only [readsF, List.getElem_ofFn, List.getElem_map, List.getElem_range]
        rw [hGspec, ZMod.val_natCast]
        congr 4
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
          have hjL : j < L := by simpa using hj1
          have hzj : (List.ofFn fun i => (z i).val).getD j 0 = (z ⟨j, hjL⟩).val := by
            rw [List.getD_eq_getElem _ _ (by simpa using hjL)]
            simp
          have hvj : (List.ofFn fun i => (v i).val).getD j 0 = (v ⟨j, hjL⟩).val := by
            rw [List.getD_eq_getElem _ _ (by simpa using hjL)]
            simp
          rw [hzj, hvj, ← ZMod.val_natCast]
          congr 1
          push_cast
          simp
    have hok : okF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
        List.ofFn fun i => (v i).val))) =
          checkLineReply p L (correctionReply (fun y => finiteProof b T y) z v)
            (List.ofFn fun i : Fin (L + 1) => (proofPoint (fun y => finiteProof b T y) p
              (z + ((i.val + 1 : ℕ) : ZMod p) • v)).val) := by
      have h := hgchks (p, (L, (correctionReply (fun y => finiteProof b T y) z v,
        List.ofFn fun i : Fin (L + 1) => (proofPoint (fun y => finiteProof b T y) p
          (z + ((i.val + 1 : ℕ) : ZMod p) • v)).val)))
      calc okF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
            List.ofFn fun i => (v i).val)))
          = (gchk ((encProd encUnary (encProd encUnary (encProd encBits (encList encUnary))))
              (p, (L, (correctionReply (fun y => finiteProof b T y) z v,
                List.ofFn fun i : Fin (L + 1) => (proofPoint (fun y => finiteProof b T y) p
                  (z + ((i.val + 1 : ℕ) : ZMod p) • v)).val))))).head?.getD false := by
            simp only [okF]
            rw [hword, hreads]
            rfl
        _ = _ := by
            rw [h]
            rfl
    have hvalue : valueF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
        List.ofFn fun i => (v i).val))) = Polynomial.evalCoeffListMod p 0
          (QBFProtocol.decodeReply p L (correctionReply (fun y => finiteProof b T y) z v)) := by
      have h := hgvals (p, (L, correctionReply (fun y => finiteProof b T y) z v))
      calc valueF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
            List.ofFn fun i => (v i).val)))
          = (gval ((encProd encUnary (encProd encUnary encBits))
              (p, (L, correctionReply (fun y => finiteProof b T y) z v)))).length := by
            simp only [valueF]
            rw [hword]
            rfl
        _ = _ := by
            rw [h]
            exact List.length_replicate
    have hite : ∀ (c : Bool) (x : Option ℕ), (if c = true then x else none) = cond c x none := by
      intro c x
      cases c <;> rfl
    change correctionAnswer (fun y => finiteProof b T y) z v =
      cond (okF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
        List.ofFn fun i => (v i).val))))
        (some (valueF ((L, p), ((T, b), (List.ofFn fun i => (z i).val,
          List.ofFn fun i => (v i).val))))) none
    rw [hok, hvalue]
    unfold correctionAnswer
    dsimp only
    rw [hite]

/-- For a positive modulus `p`, that the point table over `ZMod p` of the proof read from a
table `T` (on the words of length at most `b`) is the multilinear extension of the assignment
read from the word `tw` (the variable with label `bs` has the value `tw.getD (Nat.ofBits bs)
false`) is a computable test of `L`, `p`, `tw`, `T` and `b`. (Finitely many points of
`(ZMod p) ^ L`; the value of the extension at a point is a sum over the `2 ^ L` labels; the
point table is read by `ProofWord.value` at `p.size` bits.) -/
private theorem exists_computable_pointCheck :
    ∃ check : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ) → Bool, Computable check ∧
      ∀ (L p : ℕ), 0 < p → ∀ (tw T : List Bool) (b : ℕ),
        (check ((L, p), ((tw, T), b)) = true ↔
          proofPoint (fun y => finiteProof b T y) p =
            fun z : Fin L → ZMod p =>
              eval z (assignmentPoly p fun bs : BitString L => tw.getD (Nat.ofBits bs) false)) := by
  obtain ⟨F, hF, hFspec⟩ := exists_primrec_mleValue
  obtain ⟨G, hG, hGspec⟩ := exists_primrec_pointValue
  let check : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ) → Bool := fun a =>
    (exists_computable_isHonestTable_pointList a.1.2 a.1.1).all fun zl =>
      decide (G (a.1.2, ((a.2.1.2, a.2.2), zl)) % a.1.2 =
        F ((a.1.1, a.1.2), (a.2.1.1, zl)) % a.1.2)
  refine ⟨check, ?_, ?_⟩
  · have hpts : Primrec fun a : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ) =>
        exists_computable_isHonestTable_pointList a.1.2 a.1.1 :=
      exists_computable_isHonestTable_primrec_pointList.comp Primrec.fst
    have hp : Primrec fun q : ((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ => q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hL : Primrec fun q : ((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ => q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have htw : Primrec fun q : ((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ =>
        q.1.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hT : Primrec fun q : ((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ =>
        q.1.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hb : Primrec fun q : ((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ => q.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hcmp : Primrec₂ fun (a : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) (zl : List ℕ) =>
        decide (G (a.1.2, ((a.2.1.2, a.2.2), zl)) % a.1.2 =
          F ((a.1.1, a.1.2), (a.2.1.1, zl)) % a.1.2) := by
      apply Primrec₂.mk
      exact Primrec.eq.decide.comp
        (Primrec.nat_mod.comp (hG.comp (Primrec.pair hp
          (Primrec.pair (Primrec.pair hT hb) Primrec.snd))) hp)
        (Primrec.nat_mod.comp (hF.comp (Primrec.pair (Primrec.pair hL hp)
          (Primrec.pair htw Primrec.snd))) hp)
    exact (Primrec.list_all hpts hcmp).to_comp
  · intro L p hp tw T b
    have hall := exists_computable_isHonestTable_forall_pointList (L := L) hp
      (fun zl => G (p, ((T, b), zl)) % p = F ((L, p), (tw, zl)) % p)
    change ((exists_computable_isHonestTable_pointList p L).all fun zl =>
      decide (G (p, ((T, b), zl)) % p = F ((L, p), (tw, zl)) % p)) = true ↔ _
    rw [List.all_eq_true]
    simp only [decide_eq_true_eq]
    rw [hall, funext_iff]
    refine forall_congr' fun z => ?_
    rw [hGspec, hFspec L p hp, ZMod.natCast_eq_natCast_iff']

/-- Over a prime field, the correction procedure is exact for `A` on the proof `π` if and
only if its deterministic answer `correctionAnswer π z v` is the value of `A` at `z` for every
point `z` and every direction `v` (`run_correctAt`; the directions are drawn by
`sampleModIndex` on at least `p.size` coins, which reaches every residue). -/
private theorem exactCorrection_iff_correctionAnswer_eq {L p : ℕ}
    [Fact p.Prime] (π : List Bool → Bool) (A : MvPolynomial (Fin L) (ZMod p)) :
    ExactCorrection π A ↔
      ∀ z v : Fin L → ZMod p, correctionAnswer π z v = some (eval z A).val := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hsupp : ∀ (k : ℕ), p.size ≤ k → ∀ v : Fin L → ZMod p,
      List.ofFn (fun j => (v j).val) ∈
        (ProbComp.eval (OracleComp.replicate L (ProbComp.sampleModIndex k p))).support := by
    intro k hk v
    rw [ProbComp.sampleModIndex_eq_sampleModNat _ hp0,
      ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val k p),
      _root_.PMF.mem_support_map_iff]
    refine ⟨v, ?_, rfl⟩
    rw [ProbComp.mem_support_replicateFin_iff]
    intro i
    rw [ProbComp.eval_map, _root_.PMF.mem_support_map_iff]
    refine ⟨(v i).val, ?_, ZMod.natCast_zmod_val (v i)⟩
    rw [ProbComp.eval_sampleModNat, _root_.PMF.mem_support_map_iff]
    have hlt : (v i).val < 2 ^ k :=
      calc (v i).val < p := ZMod.val_lt (v i)
        _ < 2 ^ p.size := Nat.lt_size_self p
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact ⟨⟨(v i).val, hlt⟩, by simp, Nat.mod_eq_of_lt (ZMod.val_lt (v i))⟩
  constructor
  · intro h z v
    have h1 := h z 0
    have hmem : correctionAnswer π z v ∈ (((Prover.ofProof π).run
        (correctPoint p L 0 (List.ofFn fun j => (z j).val)) ()).map Prod.fst).support := by
      simp only [correctPoint, Prover.run_bind, Prover.run_sample, _root_.PMF.bind_map]
      rw [_root_.PMF.mem_support_map_iff]
      refine ⟨(correctionAnswer π z v, ()), ?_, rfl⟩
      rw [_root_.PMF.mem_support_bind_iff]
      refine ⟨List.ofFn fun j => (v j).val, hsupp _ (by omega) v, ?_⟩
      simp only [Function.comp_apply, run_correctAt, _root_.PMF.support_pure,
        Set.mem_singleton_iff]
    rw [_root_.PMF.apply_eq_one_iff] at h1
    rw [h1] at hmem
    exact hmem
  · intro h z precision
    have hrun : (Prover.ofProof π).run
        (correctPoint p L precision (List.ofFn fun j => (z j).val)) () =
          _root_.PMF.pure (some (eval z A).val, ()) := by
      simp only [correctPoint, Prover.run_bind, Prover.run_sample, _root_.PMF.bind_map]
      rw [← _root_.PMF.bind_const (ProbComp.eval (OracleComp.replicate L
        (ProbComp.sampleModIndex (L.size + p.size + precision) p)))
        (_root_.PMF.pure (some (eval z A).val, ()))]
      apply Cslib.Probability.PMF.bind_congr_on_support
      intro xs hxs
      obtain ⟨v, rfl⟩ := ProbComp.exists_vector_of_mem_support_replicate_sampleModIndex hxs
      simp only [Function.comp_apply, run_correctAt, h z v]
    rw [hrun]
    simp

/-- For a positive modulus `p`, that the deterministic correction answer on the proof read
from a table `T` (on the words of length at most `b`) is the value of the multilinear extension
of the assignment read from the word `tw` at every point `z` and every direction `v` of
`(ZMod p) ^ L` is a computable test of `L`, `p`, `tw`, `T` and `b`. (Finitely many pairs
`(z, v)`; `correctionAnswer` reads finitely many bits of the proof and is computed by list
operations.) -/
private theorem exists_computable_correctionCheck :
    ∃ check : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ) → Bool, Computable check ∧
      ∀ (L p : ℕ), 0 < p → ∀ (tw T : List Bool) (b : ℕ),
        (check ((L, p), ((tw, T), b)) = true ↔
          ∀ z v : Fin L → ZMod p, correctionAnswer (fun y => finiteProof b T y) z v =
            some (eval z
              (assignmentPoly p fun bs : BitString L => tw.getD (Nat.ofBits bs) false)).val) := by
  obtain ⟨F, hF, hFspec⟩ := exists_primrec_mleValue
  obtain ⟨H, hH, hHspec⟩ := exists_primrec_correctionAnswer
  let check : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ) → Bool := fun a =>
    (exists_computable_isHonestTable_pointList a.1.2 a.1.1).all fun zl =>
      (exists_computable_isHonestTable_pointList a.1.2 a.1.1).all fun vl =>
        decide (H (a.1, ((a.2.1.2, a.2.2), (zl, vl))) =
          some (F (a.1, (a.2.1.1, zl)) % a.1.2))
  refine ⟨check, ?_, ?_⟩
  · have hpts : Primrec fun a : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ) =>
        exists_computable_isHonestTable_pointList a.1.2 a.1.1 :=
      exists_computable_isHonestTable_primrec_pointList.comp Primrec.fst
    have hinner : Primrec₂ fun (q : ((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ)
        (vl : List ℕ) => decide (H (q.1.1, ((q.1.2.1.2, q.1.2.2), (q.2, vl))) =
          some (F (q.1.1, (q.1.2.1.1, q.2)) % q.1.1.2)) := by
      apply Primrec₂.mk
      have ha : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.1 := Primrec.fst.comp Primrec.fst
      have hLp : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.1.1 := Primrec.fst.comp ha
      have htw : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.1.2.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp ha))
      have hT : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.1.2.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp ha))
      have hb : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp ha)
      have hzl : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.2 := Primrec.snd.comp Primrec.fst
      have hp : Primrec fun r : (((ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) × List ℕ) ×
          List ℕ => r.1.1.1.2 := Primrec.snd.comp hLp
      exact Primrec.eq.decide.comp
        (hH.comp (Primrec.pair hLp (Primrec.pair (Primrec.pair hT hb)
          (Primrec.pair hzl Primrec.snd))))
        (Primrec.option_some.comp (Primrec.nat_mod.comp
          (hF.comp (Primrec.pair hLp (Primrec.pair htw hzl))) hp))
    have houter : Primrec₂ fun (a : (ℕ × ℕ) × ((List Bool × List Bool) × ℕ)) (zl : List ℕ) =>
        (exists_computable_isHonestTable_pointList a.1.2 a.1.1).all fun vl =>
          decide (H (a.1, ((a.2.1.2, a.2.2), (zl, vl))) =
            some (F (a.1, (a.2.1.1, zl)) % a.1.2)) := by
      apply Primrec₂.mk
      exact Primrec.list_all (hpts.comp Primrec.fst) hinner
    exact (Primrec.list_all hpts houter).to_comp
  · intro L p hp tw T b
    have : NeZero p := ⟨hp.ne'⟩
    change ((exists_computable_isHonestTable_pointList p L).all fun zl =>
      (exists_computable_isHonestTable_pointList p L).all fun vl =>
        decide (H ((L, p), ((T, b), (zl, vl))) = some (F ((L, p), (tw, zl)) % p))) = true ↔ _
    rw [List.all_eq_true]
    simp only [List.all_eq_true, decide_eq_true_eq]
    rw [exists_computable_isHonestTable_forall_pointList hp
      (fun zl => ∀ vl ∈ exists_computable_isHonestTable_pointList p L,
        H ((L, p), ((T, b), (zl, vl))) = some (F ((L, p), (tw, zl)) % p))]
    refine forall_congr' fun z => ?_
    rw [exists_computable_isHonestTable_forall_pointList hp
      (fun vl => H ((L, p), ((T, b), (List.ofFn fun i => (z i).val, vl))) =
        some (F ((L, p), (tw, List.ofFn fun i => (z i).val)) % p))]
    refine forall_congr' fun v => ?_
    rw [hHspec L p hp, hFspec L p hp, ZMod.val_natCast]

/-- That the point table of
the proof read from `T` (on the words of length at most `q |x|`) is the multilinear extension of
the assignment `σ` read from the computable `tab`, over the prime field of the instance, is a
computable test of the instance word and `T`. (Finitely many points of `(ZMod p) ^ L`; the
value of `assignmentPoly p σ` at a point is a computable sum over the `2 ^ L` labels, and the
bit reading of the point table is `ProofWord.value` at `p.size` bits.) -/
private theorem exists_computable_pointTest
    {tab : List Bool → List Bool} (htab : Computable tab) (q : Polynomial ℕ) :
    ∃ test : List Bool × List Bool → Bool, Computable test ∧
      ∀ (x : Succinct3CNFInstance) (σ : BitString x.labelBits → Bool),
        0 < x.labelBits →
        (∀ b : BitString x.labelBits,
          (tab (encSuccinct3CNF x)).getD (Nat.ofBits b) false = σ b) →
        ∀ T : List Bool,
          (test (encSuccinct3CNF x, T) = true ↔
            ∀ (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound →
              proofPoint (fun y => finiteProof (q.eval (encSuccinct3CNF x).length) T y) p =
                (fun z => eval z (assignmentPoly p σ))) := by
  obtain ⟨gL, gp, hgL, hgp, hdec⟩ := exists_primrec_labelBits_prime
  obtain ⟨check, hcheck, hspec⟩ := exists_computable_pointCheck
  refine ⟨fun a => check ((gL a.1, gp a.1), ((tab a.1, a.2), q.eval a.1.length)), ?_, ?_⟩
  · exact hcheck.comp (Computable.pair
      (Computable.pair (hgL.to_comp.comp Computable.fst) (hgp.to_comp.comp Computable.fst))
      (Computable.pair (Computable.pair (htab.comp Computable.fst) Computable.snd)
        ((primrec_eval q).to_comp.comp (Computable.list_length.comp Computable.fst))))
  · intro x σ _ hσ T
    obtain ⟨h1, h2⟩ := hdec x
    have hpp : (bertrandPrime x.fieldBound).Prime := (bertrandPrime_spec x.fieldBound_pos.ne').1
    have hσ' : σ = fun bs => (tab (encSuccinct3CNF x)).getD (Nat.ofBits bs) false :=
      funext fun bs => (hσ bs).symm
    subst hσ'
    change check ((gL (encSuccinct3CNF x), gp (encSuccinct3CNF x)),
      ((tab (encSuccinct3CNF x), T), q.eval (encSuccinct3CNF x).length)) = true ↔ _
    rw [h1, h2, hspec _ _ hpp.pos]
    constructor
    · intro h p _ hp
      exact hp ▸ h
    · intro h
      exact @h _ ⟨hpp⟩ rfl

/-- That the correction
procedure on the proof read from `T` (on the words of length at most `q |x|`) is exact for the
extension of the assignment `σ` read from the computable `tab`, is a computable test of
the instance word and `T`. (`ExactCorrection π A` is equivalent to
`correctionAnswer π z v = some (eval z A).val` for all points `z` and directions `v`, by
`run_correctAt` and since `sampleModIndex` on enough coins reaches every residue; the queries
of `correctAt` do not depend on the precision; there are finitely many `(z, v)`.) -/
private theorem exists_computable_correctionTest
    {tab : List Bool → List Bool} (htab : Computable tab) (q : Polynomial ℕ) :
    ∃ test : List Bool × List Bool → Bool, Computable test ∧
      ∀ (x : Succinct3CNFInstance) (σ : BitString x.labelBits → Bool),
        0 < x.labelBits →
        (∀ b : BitString x.labelBits,
          (tab (encSuccinct3CNF x)).getD (Nat.ofBits b) false = σ b) →
        ∀ T : List Bool,
          (test (encSuccinct3CNF x, T) = true ↔
            ∀ (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound →
              ExactCorrection
                (fun y => finiteProof (q.eval (encSuccinct3CNF x).length) T y)
                (assignmentPoly p σ)) := by
  obtain ⟨gL, gp, hgL, hgp, hdec⟩ := exists_primrec_labelBits_prime
  obtain ⟨check, hcheck, hspec⟩ := exists_computable_correctionCheck
  refine ⟨fun a => check ((gL a.1, gp a.1), ((tab a.1, a.2), q.eval a.1.length)), ?_, ?_⟩
  · exact hcheck.comp (Computable.pair
      (Computable.pair (hgL.to_comp.comp Computable.fst) (hgp.to_comp.comp Computable.fst))
      (Computable.pair (Computable.pair (htab.comp Computable.fst) Computable.snd)
        ((primrec_eval q).to_comp.comp (Computable.list_length.comp Computable.fst))))
  · intro x σ _ hσ T
    obtain ⟨h1, h2⟩ := hdec x
    have hpp : (bertrandPrime x.fieldBound).Prime := (bertrandPrime_spec x.fieldBound_pos.ne').1
    have hσ' : σ = fun bs => (tab (encSuccinct3CNF x)).getD (Nat.ofBits bs) false :=
      funext fun bs => (hσ bs).symm
    subst hσ'
    change check ((gL (encSuccinct3CNF x), gp (encSuccinct3CNF x)),
      ((tab (encSuccinct3CNF x), T), q.eval (encSuccinct3CNF x).length)) = true ↔ _
    rw [h1, h2, hspec _ _ hpp.pos]
    constructor
    · intro h p _ hp
      have h' := (exactCorrection_iff_correctionAnswer_eq (L := x.labelBits)
        (p := p) (fun y => finiteProof (q.eval (encSuccinct3CNF x).length) T y)
        (assignmentPoly p fun bs : BitString x.labelBits =>
          (tab (encSuccinct3CNF x)).getD (Nat.ofBits bs) false)).2
      apply h'
      exact hp ▸ h
    · intro h
      have hF : Fact (bertrandPrime x.fieldBound).Prime := ⟨hpp⟩
      exact (exactCorrection_iff_correctionAnswer_eq _ _).1 (@h _ hF rfl)

/-- A computable honest table, by bounded search. Let `tab` be computable, and let
every satisfying assignment of a valid instance with a positive number of label bits have an
honest table that is `false` on the words longer than `q |x|`. Then a computable function of the
instance word and the address is, on every such instance, an honest table of the assignment read
from `tab` whenever that assignment is satisfying, and is `false` on the longer words: it takes
the first table on the words of length at most `q |x|` that passes a decidable test equivalent to
honesty. -/
theorem exists_computable_isHonestTable {tab : List Bool → List Bool} (htab : Computable tab)
    (q : Polynomial ℕ)
    (hq : ∀ (x : Succinct3CNFInstance)
      (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))), c.code = x.code →
      0 < x.labelBits → ∀ σ : BitString x.labelBits → Bool,
      (SuccinctVerifier.toCNF c).eval σ = true →
      ∃ π : List Bool → Bool, IsHonestTable x σ π ∧
        ∀ y : List Bool, q.eval (encSuccinct3CNF x).length < y.length → π y = false) :
    ∃ h : List Bool × List Bool → Bool, Computable h ∧
      ∀ (x : Succinct3CNFInstance)
        (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))), c.code = x.code →
        0 < x.labelBits → ∀ σ : BitString x.labelBits → Bool,
        (SuccinctVerifier.toCNF c).eval σ = true →
        (∀ b : BitString x.labelBits, (tab (encSuccinct3CNF x)).getD (Nat.ofBits b) false = σ b) →
        IsHonestTable x σ (fun y => h (encSuccinct3CNF x, y)) ∧
          ∀ y : List Bool, q.eval (encSuccinct3CNF x).length < y.length →
            h (encSuccinct3CNF x, y) = false := by
  obtain ⟨tA, htA, hA⟩ := exists_computable_acceptTest q
  obtain ⟨tB, htB, hB⟩ := exists_computable_pointTest htab q
  obtain ⟨tC, htC, hC⟩ := exists_computable_correctionTest htab q
  let test : List Bool × List Bool → Bool := fun u => tA u && tB u && tC u
  have htest : Computable test :=
    (Primrec.and.to_comp : Computable₂ and).comp
      ((Primrec.and.to_comp : Computable₂ and).comp htA htB) htC
  let bound : List Bool → ℕ := fun u => q.eval u.length
  have hbound : Computable bound := by
    dsimp [bound]
    exact (primrec_eval q).to_comp.comp Computable.list_length
  let h : List Bool × List Bool → Bool := fun p =>
    finiteProof (bound p.1) (searchTable test bound p.1) p.2
  have hh : Computable h := by
    have hb : Computable fun p : List Bool × List Bool => bound p.1 :=
      hbound.comp Computable.fst
    have hs : Computable fun p : List Bool × List Bool => searchTable test bound p.1 :=
      (computable_searchTable htest hbound).comp Computable.fst
    exact computable_finiteProof hb hs Computable.snd
  refine ⟨h, hh, ?_⟩
  intro x c hc hL σ hσ htabσ
  obtain ⟨π, hπ, hπlong⟩ := hq x c hc hL σ hσ
  obtain ⟨T, hTlen, hTπ⟩ :=
    exists_table_finiteProof_eq π (q.eval (encSuccinct3CNF x).length)
      hπlong
  have hfun : (fun y => finiteProof (q.eval (encSuccinct3CNF x).length) T y) = π :=
    funext hTπ
  have hTtest : test (encSuccinct3CNF x, T) = true := by
    obtain ⟨hacc, hpt⟩ := hπ
    simp only [test, Bool.and_eq_true]
    refine ⟨⟨(hA x T).2 (by rw [hfun]; exact hacc), (hB x σ hL htabσ T).2 ?_⟩,
      (hC x σ hL htabσ T).2 ?_⟩
    · intro p _ hp
      rw [hfun]; exact (hpt p hp).1
    · intro p _ hp
      rw [hfun]; exact (hpt p hp).2
  have hsearch := searchTable_spec test bound (encSuccinct3CNF x) ⟨T, hTlen, hTtest⟩
  simp only [test, Bool.and_eq_true] at hsearch
  obtain ⟨⟨hsA, hsB⟩, hsC⟩ := hsearch
  refine ⟨?_, ?_⟩
  · change IsHonestTable x σ
      (fun y => finiteProof (bound (encSuccinct3CNF x))
        (searchTable test bound (encSuccinct3CNF x)) y)
    exact ⟨(hA x _).1 hsA, fun p _ hp => ⟨(hB x σ hL htabσ _).1 hsB p hp,
      (hC x σ hL htabσ _).1 hsC p hp⟩⟩
  · intro y hy
    change (decide (y.length ≤ q.eval (encSuccinct3CNF x).length) &&
      (searchTable test bound (encSuccinct3CNF x)).getD (tableIndex y) false) = false
    have hdec : decide (y.length ≤ q.eval (encSuccinct3CNF x).length) = false :=
      decide_eq_false_iff_not.mpr (Nat.not_le_of_gt hy)
    rw [hdec]
    rfl

/-- The function `h` of an instance word and an address is an honest table of the largest
satisfying assignment, with addresses of length at most `q |x|`: for every valid instance `x`
with a positive number of label bits and largest satisfying assignment `σ`, there is a
multilinear polynomial `A` over the field of the instance with the Boolean values of `σ`, such
that the proof `h (x, ·)` vanishes on the words longer than `q |x|`, is accepted by the round with
probability one, has the point table `A`, and makes the correction procedure return the value of
`A` at every point with probability one. -/
def IsLexMaxProof (h : List Bool × List Bool → Bool) (q : Polynomial ℕ) : Prop :=
  ∀ (x : Succinct3CNFInstance) (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))),
    c.code = x.code → 0 < x.labelBits →
    ∀ σ : BitString x.labelBits → Bool, IsLexMaxSat (SuccinctVerifier.toCNF c) σ →
    ∀ (p : ℕ) [Fact p.Prime], p = bertrandPrime x.fieldBound →
    ∃ A ∈ restrictDegree (Fin x.labelBits) (ZMod p) 1,
      (∀ b : BitString x.labelBits,
        MvPolynomial.eval (bitPoint b) A = if σ b then 1 else 0) ∧
      (∀ y : List Bool, q.eval (encSuccinct3CNF x).length < y.length →
        h (encSuccinct3CNF x, y) = false) ∧
      acceptProb (proofRound x) (Prover.ofProof fun y => h (encSuccinct3CNF x, y)) = 1 ∧
      (∀ z : Fin x.labelBits → ZMod p,
        proofPoint (fun y => h (encSuccinct3CNF x, y)) p z = MvPolynomial.eval z A) ∧
      ∀ (z : Fin x.labelBits → ZMod p) (precision : ℕ),
        (((Prover.ofProof fun y => h (encSuccinct3CNF x, y)).run
          (correctPoint p x.labelBits precision (List.ofFn fun j => (z j).val)) ()).map
            Prod.fst) (some (MvPolynomial.eval z A).val) = 1

end Cslib.Complexity.MIP
