/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.ArithmeticRound
public import CslibFrontier.Computability.Complexity.Classes.MIP.AxisSoundness
public import CslibFrontier.Computability.Complexity.Classes.MIP.Correction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat.ModIndex
public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
-- needs the body of `checkAxisAt` and the private `checkValues`, `axisKeys`
import all CslibFrontier.Computability.Complexity.Classes.MIP.AxisTest
-- needs the body of `correctAt` and the private `verdict`, `linePoint`, `pointKeys`
import all CslibFrontier.Computability.Complexity.Classes.MIP.Correction
import CslibFrontier.Foundations.Data.List.RowMajor
-- needs the bodies of `checkConstraintClaim` and `verifyConstraint`
import all CslibFrontier.Computability.Complexity.Classes.MIP.ConstraintCheck

/-!
# The round of the proof-oracle verifier with all coins drawn first

Every random choice of the round of the proof-oracle verifier for succinct 3-satisfiability is a
residue `min b (v % b)` of a number `v` read in binary from a block of fair bits of a fixed width:
the axis and the point of the axis test, the two challenge vectors of the arithmetic test and the
directions of the three local corrections. All these blocks fit in one word of `roundCoins x` bits,
from which the drawn values are decoded by `roundChallenges`. With the drawn values fixed, the round
reads the proof at addresses that depend on the instance and on these values only, so against a
static proof it is a nonadaptive procedure.

## Main definitions

* `Cslib.Complexity.MIP.roundCoins`: the number of fair bits of one round.
* `Cslib.Complexity.MIP.RoundChallenges`, `Cslib.Complexity.MIP.roundChallenges`: the values drawn
  by one round, decoded from a word of coins.
* `Cslib.Complexity.MIP.fixedRound`: the round with the drawn values given.

## Main results

* `Cslib.Complexity.MIP.eval_replicate_sampleModIndex`,
  `Cslib.Complexity.MIP.uniformOfFintype_bind_append`: independent draws are blocks of one
  uniformly random word.
* `Cslib.Complexity.MIP.computableInPolyTime_roundCoins`,
  `Cslib.Complexity.MIP.computableInPolyTime_roundChallenges`: the decoding is polynomial time.
* `Cslib.Complexity.MIP.exists_nonadaptive_checkAxisAt`,
  `Cslib.Complexity.MIP.exists_nonadaptive_transcript`,
  `Cslib.Complexity.MIP.exists_nonadaptive_correctAt`: the axis test, the sumcheck transcript and
  the local correction with given values are nonadaptive procedures against every static proof.
* `Cslib.Complexity.MIP.exists_nonadaptive_fixedRound`: the round with the drawn values given is a
  nonadaptive procedure against every static proof.
* `Cslib.Complexity.NonadaptiveProc.exists_length_query_le_of_coins`: the queries of a nonadaptive
  procedure on an instance and a polynomial number of coins have polynomially bounded length.
* `Cslib.Complexity.NonadaptiveProc.exists_prod`: two nonadaptive procedures on one input.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- The queries of a nonadaptive procedure, on an instance and a word of `m i` coins where `m` is
computable in polynomial time in unary, have length bounded by a polynomial in the length of the
code of the instance: the number of queries and the queries are computed in polynomial time. -/
theorem NonadaptiveProc.exists_length_query_le_of_coins {I O : Type} {encI : I ↪ List Bool}
    {encO : O ↪ List Bool} (P : NonadaptiveProc (encProd encI encBits) encO) {m : I → ℕ}
    (hm : ComputableInPolyTime m encI encUnary) :
    ∃ q : Polynomial ℕ, ∀ (i : I) (ρ : BitString (m i)) (j : ℕ),
      j < P.count (i, List.ofFn ρ) →
        (P.query ((i, List.ofFn ρ), j)).length ≤ q.eval (encI i).length := by
  let X := {p : I × List Bool // p.2.length = m p.1}
  have hmX : PolyBounded (fun p : X => (encI p.val.1).length)
      (fun p => m p.val.1) := by
    have h := hm.polyBounded_length.comp (g := fun p : X => p.val.1)
      (PolyBounded.self)
    simpa only [encUnary_apply, List.length_replicate] using h
  have hcoinWord : PolyBounded (fun p : X => (encI p.val.1).length)
      (fun p => p.val.2.length) :=
    hmX.mono fun p => p.property.le
  have hcoinsSize : PolyBounded (fun p : X => (encI p.val.1).length)
      (fun p => (encProd encI encBits p.val).length) := by
    growth_poly [hcoinWord]
  have hcountSize : PolyBounded
      (fun p : I × List Bool => (encProd encI encBits p).length)
      (fun p => P.count p) := by
    simpa only [encUnary_apply, List.length_replicate] using
      P.count_polyTime.polyBounded_length
  have hcountX : PolyBounded (fun p : X => (encI p.val.1).length)
      (fun p => P.count p.val) :=
    hcountSize.comp (g := fun p : X => p.val) hcoinsSize
  let Y := {p : (I × List Bool) × ℕ //
    p.1.2.length = m p.1.1 ∧ p.2 < P.count p.1}
  have hcountY : PolyBounded (fun p : Y => (encI p.val.1.1).length)
      (fun p => P.count p.val.1) := by
    have hbase : PolyBounded (fun p : Y => (encI p.val.1.1).length)
        (fun p : Y => (encI (⟨p.val.1, p.property.1⟩ : X).val.1).length) := by
      simpa using (PolyBounded.self :
        PolyBounded (fun p : Y => (encI p.val.1.1).length)
          (fun p => (encI p.val.1.1).length))
    have h := hcountX.comp
      (g := fun p : Y => (⟨p.val.1, p.property.1⟩ : X)) hbase
    simpa using h
  have hindex : PolyBounded (fun p : Y => (encI p.val.1.1).length)
      (fun p : Y => p.val.2) :=
    hcountY.mono fun p => Nat.le_of_lt p.property.2
  have hcoinY : PolyBounded (fun p : Y => (encI p.val.1.1).length)
      (fun p : Y => p.val.1.2.length) := by
    have hbase : PolyBounded (fun p : Y => (encI p.val.1.1).length)
        (fun p : Y => (encI (⟨p.val.1, p.property.1⟩ : X).val.1).length) := by
      simpa using (PolyBounded.self :
        PolyBounded (fun p : Y => (encI p.val.1.1).length)
          (fun p => (encI p.val.1.1).length))
    have h := hcoinWord.comp
      (g := fun p : Y => (⟨p.val.1, p.property.1⟩ : X)) hbase
    simpa using h
  have hquerySize : PolyBounded (fun p : Y => (encI p.val.1.1).length)
      (fun p : Y => (encProd (encProd encI encBits) encUnary (p.val.1, p.val.2)).length) := by
    growth_poly [hindex, hcoinY]
  have hqueryLength : PolyBounded (fun p : Y => (encI p.val.1.1).length)
      (fun p : Y => (encBits (P.query (p.val.1, p.val.2))).length) :=
    P.query_polyTime.polyBounded_length.comp hquerySize
  obtain ⟨q, hq⟩ := hqueryLength.exists_polynomial
  refine ⟨q, fun i ρ j hj => ?_⟩
  have hρ : (List.ofFn ρ).length = m i := by simp
  let p : Y := ⟨((i, List.ofFn ρ), j), hρ, hj⟩
  simpa [p, Y, encBits_apply] using hq p

/-- Two nonadaptive procedures on the same input are one nonadaptive procedure returning the pair
of their outputs: it asks the queries of the first procedure and then those of the second. -/
theorem NonadaptiveProc.exists_prod {I O₁ O₂ : Type} {encI : I ↪ List Bool}
    {encO₁ : O₁ ↪ List Bool} {encO₂ : O₂ ↪ List Bool} (P₁ : NonadaptiveProc encI encO₁)
    (P₂ : NonadaptiveProc encI encO₂) :
    ∃ P : NonadaptiveProc encI (encProd encO₁ encO₂),
      ∀ (B : Set (List Bool)) (i : I), P.run B i = (P₁.run B i, P₂.run B i) := by
  classical
  let count : I → ℕ := fun i => P₁.count i + P₂.count i
  let query : I × ℕ → List Bool := fun p =>
    if p.2 < P₁.count p.1 then P₁.query p else
      P₂.query (p.1, p.2 - P₁.count p.1)
  let combine : I × List Bool → O₁ × O₂ := fun p =>
    (P₁.combine (p.1, p.2.take (P₁.count p.1)),
      P₂.combine (p.1, p.2.drop (P₁.count p.1)))
  have hcount : ComputableInPolyTime count encI encUnary := by
    exact ComputableInPolyTime.unary_add' P₁.count_polyTime P₂.count_polyTime
  have hquery : ComputableInPolyTime query (encProd encI encUnary) encBits := by
    dsimp [query]
    have hindex : ComputableInPolyTime (fun p : I × ℕ => p.2)
        (encProd encI encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hcount₁ : ComputableInPolyTime (fun p : I × ℕ => P₁.count p.1)
        (encProd encI encUnary) encUnary :=
      P₁.count_polyTime.comp (ComputableInPolyTime.fst _ _)
    have hlt : ComputableInPolyTime (fun p : I × ℕ => decide (p.2 < P₁.count p.1))
        (encProd encI encUnary) encBool := ComputableInPolyTime.unary_lt' hindex hcount₁
    have hsub : ComputableInPolyTime (fun p : I × ℕ => p.2 - P₁.count p.1)
        (encProd encI encUnary) encUnary := ComputableInPolyTime.unary_sub' hindex hcount₁
    refine ComputableInPolyTime.ite_decide hlt P₁.query_polyTime ?_
    exact P₂.query_polyTime.comp ((ComputableInPolyTime.fst _ _).prod hsub)
  have hcombine : ComputableInPolyTime combine (encProd encI encBits)
      (encProd encO₁ encO₂) := by
    dsimp [combine]
    have hi : ComputableInPolyTime (fun p : I × List Bool => p.1)
        (encProd encI encBits) encI := ComputableInPolyTime.fst _ _
    have hanswers : ComputableInPolyTime (fun p : I × List Bool => p.2)
        (encProd encI encBits) encBits := ComputableInPolyTime.snd _ _
    have hcount₁ : ComputableInPolyTime (fun p : I × List Bool => P₁.count p.1)
        (encProd encI encBits) encUnary := P₁.count_polyTime.comp hi
    have htake := ComputableInPolyTime.bitsTakeWithInput hanswers hcount₁
    have hdrop := ComputableInPolyTime.bitsDropWithInput hanswers hcount₁
    exact (P₁.combine_polyTime.comp (hi.prod htake)).prod
      (P₂.combine_polyTime.comp (hi.prod hdrop))
  let P : NonadaptiveProc encI (encProd encO₁ encO₂) :=
    { count := count
      query := query
      combine := combine
      count_polyTime := hcount
      query_polyTime := hquery
      combine_polyTime := hcombine }
  refine ⟨P, ?_⟩
  intro B i
  let answers := truthTableAnswers (query ⁻¹' B) count i
  have hfirst : answers.take (P₁.count i) =
      truthTableAnswers (P₁.query ⁻¹' B) P₁.count i := by
    have h := truthTableAnswers_drop_take (Q := query) (C := B) (N := count)
      (q := fun p : I × ℕ => p.1) (r' := P₁.count) (q' := P₁.query) (k := 1)
      (a := i) (i := 0) (by dsimp [count]; omega)
      (by intro j hj; dsimp [query]; simp [hj])
    simpa [answers] using h
  have hsecond : answers.drop (P₁.count i) =
      truthTableAnswers (P₂.query ⁻¹' B) P₂.count i := by
    have h := truthTableAnswers_drop_take (Q := query) (C := B) (N := count)
      (q := fun p : I × ℕ => p.1) (r' := P₂.count) (q' := P₂.query) (k := 1)
      (a := i) (i := P₁.count i) (by dsimp [count]; omega) (by
        intro j hj
        change j < P₂.count i at hj
        have hnot : ¬ P₁.count i + j < P₁.count i := by omega
        dsimp [query]
        simp only [Nat.mul_one]
        rw [ite_eq_right hnot]
        simp only [Nat.add_sub_cancel_left])
    have htail : (answers.drop (P₁.count i)).take (P₂.count i) =
        answers.drop (P₁.count i) := by
      apply List.take_of_length_le
      rw [List.length_drop, length_truthTableAnswers]
      dsimp [count]
      omega
    calc
      answers.drop (P₁.count i) = (answers.drop (P₁.count i)).take (P₂.count i) := htail.symm
      _ = truthTableAnswers (P₂.query ⁻¹' B) P₂.count i := by simpa [answers] using h
  change
    (P₁.combine (i, answers.take (P₁.count i)),
      P₂.combine (i, answers.drop (P₁.count i))) =
      (P₁.combine (i, truthTableAnswers (P₁.query ⁻¹' B) P₁.count i),
        P₂.combine (i, truthTableAnswers (P₂.query ⁻¹' B) P₂.count i))
  rw [hfirst, hsecond]

namespace MIP

open Probability

/-- The residue drawn by `ProbComp.sampleModIndex (b.length) bound` from the word of fair bits
`b`: the binary value of `b` modulo `bound`, capped at `bound`. -/
def modIndexOf (bound : ℕ) (b : List Bool) : ℕ :=
  min bound (BitString.binaryValue b % bound)

/-- The `count` residues below `bound` drawn from the consecutive blocks of `width` bits of `ρ`
that start at position `offset`; missing bits of a short word are omitted from the blocks. -/
def modIndexBlocks (count width bound offset : ℕ) (ρ : List Bool) : List ℕ :=
  (List.range count).map fun j => modIndexOf bound ((ρ.drop (offset + j * width)).take width)

/-- `count` independent draws of `ProbComp.sampleModIndex width bound` are the residues of the
consecutive blocks of `width` bits of a uniformly random word of `count * width` bits. -/
theorem eval_replicate_sampleModIndex (count width bound : ℕ) :
    ProbComp.eval (OracleComp.replicate count (ProbComp.sampleModIndex width bound)) =
      (PMF.uniformOfFintype (BitString (count * width))).map fun e =>
        modIndexBlocks count width bound 0 (List.ofFn e) := by
  have hsingle : ProbComp.eval (ProbComp.sampleModIndex width bound) =
      (BitString.uniformList width).map (modIndexOf bound) := by
    calc
      ProbComp.eval (ProbComp.sampleModIndex width bound) =
          (PMF.uniformOfFintype (Fin (2 ^ width))).map
            (fun n => min bound (n.val % bound)) := by
        simp only [ProbComp.sampleModIndex, ProbComp.eval_map, ProbComp.sampleModNat,
          ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp,
          Function.comp_def]
      _ = (BitString.uniformList width).map (modIndexOf bound) := by
        change (PMF.uniformOfFintype (Fin (2 ^ width))).map
            (fun n => min bound (n.val % bound)) =
          (BitString.uniformList width).map
            (fun b => min bound (BitString.binaryValue b % bound))
        simpa only [PMF.map_comp, Function.comp_def] using
          (congrArg (PMF.map (fun n => min bound (n % bound)))
            (BitString.uniformList_binaryValue width)).symm
  have hrep := ProbComp.eval_replicate_of_uniformList count width
    (ProbComp.sampleModIndex width bound) (modIndexOf bound) hsingle
  rw [hrep, BitString.uniformList, PMF.map_comp]
  congr 1 with e : 1
  simp only [modIndexBlocks, BitString.listRows, BitString.listRow, List.map_map,
    Function.comp_def, Nat.zero_add, Nat.mul_comm]
  refine List.map_congr_left fun a ha => ?_
  have ha' : a < count := List.mem_range.mp ha
  have hrow : a * width + width ≤ count * width := by
    calc
      a * width + width = (a + 1) * width := by simp [Nat.add_mul]
      _ ≤ count * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt ha')
  have hlen : (List.ofFn e).length = count * width := by simp
  have hdrop : width ≤ ((List.ofFn e).drop (a * width)).length := by
    rw [List.length_drop, hlen]
    omega
  simpa only [Nat.mul_comm width a] using
    congrArg (modIndexOf bound) (List.take_append_of_le_length hdrop)

/-- A uniformly random word of `a + b` bits is a uniformly random word of `a` bits followed by an
independent uniformly random word of `b` bits. -/
theorem uniformOfFintype_bind_append {β : Type} (a b : ℕ) (f : List Bool → PMF β) :
    (PMF.uniformOfFintype (BitString (a + b))).bind (fun e => f (List.ofFn e)) =
      (PMF.uniformOfFintype (BitString a)).bind fun e₁ =>
        (PMF.uniformOfFintype (BitString b)).bind fun e₂ => f (List.ofFn e₁ ++ List.ofFn e₂) := by
  let append : BitString a × BitString b ≃ BitString (a + b) := Fin.appendEquiv a b
  have huniform :
      (PMF.uniformOfFintype (BitString a × BitString b)).map append =
        PMF.uniformOfFintype (BitString (a + b)) :=
    Probability.PMF.uniformOfFintype_map_equiv append
  calc
    _ = ((PMF.uniformOfFintype (BitString a × BitString b)).map append).bind
        (fun e => f (List.ofFn e)) := by rw [huniform]
    _ = (PMF.uniformOfFintype (BitString a × BitString b)).bind
        (fun p => f (List.ofFn (append p))) := by
      rw [PMF.bind_map]
      rfl
    _ = (PMF.uniformOfFintype (BitString a × BitString b)).bind
        (fun p => f (List.ofFn p.1 ++ List.ofFn p.2)) := by
      congr 1
      funext p
      simp [append, Fin.appendEquiv, List.ofFn_fin_append]
    _ = ((PMF.uniformOfFintype (BitString a)).bind fun e₁ =>
          (PMF.uniformOfFintype (BitString b)).map fun e₂ => (e₁, e₂)).bind
        (fun p => f (List.ofFn p.1 ++ List.ofFn p.2)) := by
      rw [← Probability.PMF.uniformOfFintype_prod (BitString a) (BitString b)]
    _ = (PMF.uniformOfFintype (BitString a)).bind fun e₁ =>
          (PMF.uniformOfFintype (BitString b)).bind fun e₂ =>
            f (List.ofFn e₁ ++ List.ofFn e₂) := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- The number of fair bits of one round on the instance `x`: `1 + |L| + s` bits for the axis,
`|L| + |p| + s` bits for each of the `L` coordinates of the point and of the three directions,
and `|R| + |p| + s` bits for each of the `2 R` coordinates of the challenge vectors, where `L` is
the number of label bits, `R` the number of sumcheck variables, `p` the prime and `s` the
precision of the round, and `|n|` is the binary length of `n`. -/
def roundCoins (x : Succinct3CNFInstance) : ℕ :=
  let L := x.labelBits
  let R := x.sumcheckVars
  let p := bertrandPrime x.fieldBound
  let s := (4 * axisGapDenominator L).size
  1 + L.size + s + L * (L.size + p.size + s) + 2 * (R * (R.size + p.size + s)) +
    3 * (L * (L.size + p.size + s))

/-- The number of fair bits of one round is computable in polynomial time in unary. -/
theorem computableInPolyTime_roundCoins :
    ComputableInPolyTime roundCoins encSuccinct3CNF encUnary := by
  unfold roundCoins
  have hL : ComputableInPolyTime (fun x : Succinct3CNFInstance => x.labelBits)
      encSuccinct3CNF encUnary :=
    encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id'
  have hR : ComputableInPolyTime (fun x : Succinct3CNFInstance => x.sumcheckVars)
      encSuccinct3CNF encUnary := Succinct3CNFInstance.computableInPolyTime_sumcheckVars
  have hp : ComputableInPolyTime (fun x : Succinct3CNFInstance => bertrandPrime x.fieldBound)
      encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_bertrandPrime
      Succinct3CNFInstance.computableInPolyTime_fieldBound
  have hsize {f : Succinct3CNFInstance → ℕ}
      (hf : ComputableInPolyTime f encSuccinct3CNF encUnary) :
      ComputableInPolyTime (fun x => (f x).size) encSuccinct3CNF encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hf)
  have hLSize := hsize hL
  have hRSize := hsize hR
  have hpSize := hsize hp
  have hD : ComputableInPolyTime (fun x : Succinct3CNFInstance => axisGapDenominator x.labelBits)
      encSuccinct3CNF encUnary := computableInPolyTime_axisGapDenominator.comp hL
  have h4D : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => 4 * axisGapDenominator x.labelBits)
      encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hD
  have hs := hsize h4D
  have hu : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => x.labelBits.size +
        (bertrandPrime x.fieldBound).size + (4 * axisGapDenominator x.labelBits).size)
      encSuccinct3CNF encUnary :=
    (ComputableInPolyTime.unary_add' hLSize hpSize).unary_add' hs
  have hv : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => x.sumcheckVars.size +
        (bertrandPrime x.fieldBound).size + (4 * axisGapDenominator x.labelBits).size)
      encSuccinct3CNF encUnary :=
    (ComputableInPolyTime.unary_add' hRSize hpSize).unary_add' hs
  have hAxis : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => 1 + x.labelBits.size +
        (4 * axisGapDenominator x.labelBits).size)
      encSuccinct3CNF encUnary :=
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hLSize).unary_add' hs
  have hLU : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => x.labelBits *
        (x.labelBits.size + (bertrandPrime x.fieldBound).size +
          (4 * axisGapDenominator x.labelBits).size))
      encSuccinct3CNF encUnary := ComputableInPolyTime.unary_mul' hL hu
  have hRV : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => x.sumcheckVars *
        (x.sumcheckVars.size + (bertrandPrime x.fieldBound).size +
          (4 * axisGapDenominator x.labelBits).size))
      encSuccinct3CNF encUnary := ComputableInPolyTime.unary_mul' hR hv
  have h2RV : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => 2 *
        (x.sumcheckVars * (x.sumcheckVars.size + (bertrandPrime x.fieldBound).size +
          (4 * axisGapDenominator x.labelBits).size)))
      encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hRV
  have h3LU : ComputableInPolyTime
      (fun x : Succinct3CNFInstance => 3 *
        (x.labelBits * (x.labelBits.size + (bertrandPrime x.fieldBound).size +
          (4 * axisGapDenominator x.labelBits).size)))
      encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hLU
  change ComputableInPolyTime (fun x : Succinct3CNFInstance =>
    1 + x.labelBits.size + (4 * axisGapDenominator x.labelBits).size +
      x.labelBits * (x.labelBits.size + (bertrandPrime x.fieldBound).size +
        (4 * axisGapDenominator x.labelBits).size) +
      2 * (x.sumcheckVars * (x.sumcheckVars.size + (bertrandPrime x.fieldBound).size +
        (4 * axisGapDenominator x.labelBits).size)) +
      3 * (x.labelBits * (x.labelBits.size + (bertrandPrime x.fieldBound).size +
        (4 * axisGapDenominator x.labelBits).size))) encSuccinct3CNF encUnary
  exact (((hAxis.unary_add' hLU).unary_add' h2RV).unary_add' h3LU)

/-- The values drawn by one round: the axis and the point of the axis test, the two challenge
vectors of the arithmetic test, and the directions of the local corrections. -/
structure RoundChallenges where
  /-- The axis of the axis test. -/
  axis : ℕ
  /-- The point of the axis test. -/
  point : List ℕ
  /-- The external challenge vector of the sumcheck. -/
  external : List ℕ
  /-- The challenges of the rounds of the sumcheck. -/
  challenges : List ℕ
  /-- The directions of the three local corrections. -/
  directions : List (List ℕ)

/-- The axis in unary followed by the framed lists of unary residues, in the order of the
fields. -/
enc_structure encRoundChallenges : RoundChallenges where
  axis : encUnary,
  point : (encList encUnary),
  external : (encList encUnary),
  challenges : (encList encUnary),
  directions : (encList (encList encUnary))

/-- The values drawn by one round on the instance `x` from the word of coins `ρ`, read from
consecutive blocks in the order: the axis, the point, the two challenge vectors and the three
directions (see `roundCoins` for the widths). -/
def roundChallenges (x : Succinct3CNFInstance) (ρ : List Bool) : RoundChallenges :=
  let L := x.labelBits
  let R := x.sumcheckVars
  let p := bertrandPrime x.fieldBound
  let s := (4 * axisGapDenominator L).size
  let a := 1 + L.size + s
  let u := L.size + p.size + s
  let v := R.size + p.size + s
  { axis := modIndexOf L (ρ.take a)
    point := modIndexBlocks L u p a ρ
    external := modIndexBlocks R v p (a + L * u) ρ
    challenges := modIndexBlocks R v p (a + L * u + R * v) ρ
    directions := (List.range 3).map fun j =>
      modIndexBlocks L u p (a + L * u + 2 * (R * v) + j * (L * u)) ρ }

@[fun_prop] private theorem computableInPolyTime_roundChallenges_modIndexOf :
    ComputableInPolyTime (fun z : ℕ × List Bool => modIndexOf z.1 z.2)
      (encProd encUnary encBits) encUnary := by
  unfold modIndexOf
  apply ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.fst encUnary encBits)
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd encUnary encBits))
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encBits))

@[fun_prop] private theorem computableInPolyTime_roundChallenges_modIndexBlocks :
    ComputableInPolyTime
      (fun z : ℕ × (ℕ × (ℕ × (ℕ × List Bool))) =>
        modIndexBlocks z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encBits))))
      (encList encUnary) := by
  unfold modIndexBlocks
  fun_prop

private theorem computableInPolyTime_roundChallenges_modIndexOfWithInput
    {α : Type} {enc : α ↪ List Bool} {bound : α → ℕ} {word : α → List Bool}
    (hbound : ComputableInPolyTime bound enc encUnary)
    (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => modIndexOf (bound x) (word x)) enc encUnary := by
  exact computableInPolyTime_roundChallenges_modIndexOf.comp (hbound.prod hword)

private theorem computableInPolyTime_roundChallenges_modIndexBlocksWithInput
    {α : Type} {enc : α ↪ List Bool} {count width bound offset : α → ℕ}
    {word : α → List Bool}
    (hcount : ComputableInPolyTime count enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hbound : ComputableInPolyTime bound enc encUnary)
    (hoffset : ComputableInPolyTime offset enc encUnary)
    (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime
      (fun x => modIndexBlocks (count x) (width x) (bound x) (offset x) (word x))
      enc (encList encUnary) := by
  exact computableInPolyTime_roundChallenges_modIndexBlocks.comp
    (hcount.prod (hwidth.prod (hbound.prod (hoffset.prod hword))))

private theorem computableInPolyTime_roundChallenges_bertrandPrimeSize
    {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
    (hB : ComputableInPolyTime B enc encUnary) :
    ComputableInPolyTime (fun x => (bertrandPrime (B x)).size) enc encUnary := by
  exact ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_bertrandPrime hB))

/-- The decoding of the drawn values is computable in polynomial time. -/
theorem computableInPolyTime_roundChallenges :
    ComputableInPolyTime (fun z : Succinct3CNFInstance × List Bool => roundChallenges z.1 z.2)
      (encProd encSuccinct3CNF encBits) encRoundChallenges := by
  let hx : ComputableInPolyTime (fun z : Succinct3CNFInstance × List Bool => z.1)
      (encProd encSuccinct3CNF encBits) encSuccinct3CNF :=
    ComputableInPolyTime.fst encSuccinct3CNF encBits
  let hρ : ComputableInPolyTime (fun z : Succinct3CNFInstance × List Bool => z.2)
      (encProd encSuccinct3CNF encBits) encBits :=
    ComputableInPolyTime.snd encSuccinct3CNF encBits
  have hL : ComputableInPolyTime (fun z : Succinct3CNFInstance × List Bool => z.1.labelBits)
      (encProd encSuccinct3CNF encBits) encUnary :=
    encSuccinct3CNF_labelBits_polyTime hx
  have hR : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.sumcheckVars)
      (encProd encSuccinct3CNF encBits) encUnary :=
    Succinct3CNFInstance.computableInPolyTime_sumcheckVars.comp hx
  have hp : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => bertrandPrime z.1.fieldBound)
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.unary_bertrandPrime
      (Succinct3CNFInstance.computableInPolyTime_fieldBound.comp hx)
  have hLsize : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.labelBits.size)
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hL)
  have hRsize : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.sumcheckVars.size)
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hR)
  have hpsize : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => (bertrandPrime z.1.fieldBound).size)
      (encProd encSuccinct3CNF encBits) encUnary :=
    computableInPolyTime_roundChallenges_bertrandPrimeSize
      (Succinct3CNFInstance.computableInPolyTime_fieldBound.comp hx)
  have hprec : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => (4 * axisGapDenominator z.1.labelBits).size)
      (encProd encSuccinct3CNF encBits) encUnary := by
    exact ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (computableInPolyTime_axisGapDenominator.comp hL)))
  have ha : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => 1 + z.1.labelBits.size +
        (4 * axisGapDenominator z.1.labelBits).size)
      (encProd encSuccinct3CNF encBits) encUnary := by
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hLsize) hprec)
  have hu : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.labelBits.size +
        (bertrandPrime z.1.fieldBound).size + (4 * axisGapDenominator z.1.labelBits).size)
      (encProd encSuccinct3CNF encBits) encUnary := by
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hLsize hpsize) hprec)
  have hv : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.sumcheckVars.size +
        (bertrandPrime z.1.fieldBound).size + (4 * axisGapDenominator z.1.labelBits).size)
      (encProd encSuccinct3CNF encBits) encUnary := by
    exact (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hRsize hpsize) hprec)
  have hLu : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.labelBits *
        (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
          (4 * axisGapDenominator z.1.labelBits).size))
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.unary_mul' hL hu
  have hRv : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.1.sumcheckVars *
        (z.1.sumcheckVars.size + (bertrandPrime z.1.fieldBound).size +
          (4 * axisGapDenominator z.1.labelBits).size))
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.unary_mul' hR hv
  have hAxisWord : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => z.2.take
        (1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size))
      (encProd encSuccinct3CNF encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hρ ha
  have hAxis : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => modIndexOf z.1.labelBits (z.2.take
        (1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size)))
      (encProd encSuccinct3CNF encBits) encUnary :=
    computableInPolyTime_roundChallenges_modIndexOfWithInput hL hAxisWord
  have hPoint : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool =>
        modIndexBlocks z.1.labelBits
          (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size)
          (bertrandPrime z.1.fieldBound)
          (1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size) z.2)
      (encProd encSuccinct3CNF encBits) (encList encUnary) :=
    computableInPolyTime_roundChallenges_modIndexBlocksWithInput hL hu hp ha hρ
  have hExternalOffset : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool =>
        1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size +
          z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size))
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.unary_add' ha hLu
  have hExternal : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool =>
        modIndexBlocks z.1.sumcheckVars
          (z.1.sumcheckVars.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size)
          (bertrandPrime z.1.fieldBound)
          (1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size +
            z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size)) z.2)
      (encProd encSuccinct3CNF encBits) (encList encUnary) :=
    computableInPolyTime_roundChallenges_modIndexBlocksWithInput hR hv hp hExternalOffset hρ
  have hChallengeOffset : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool =>
        1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size +
          z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size) +
          z.1.sumcheckVars * (z.1.sumcheckVars.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size))
      (encProd encSuccinct3CNF encBits) encUnary :=
    ComputableInPolyTime.unary_add' hExternalOffset hRv
  have hChallenges : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool =>
        modIndexBlocks z.1.sumcheckVars
          (z.1.sumcheckVars.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size)
          (bertrandPrime z.1.fieldBound)
          (1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size +
            z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size) +
            z.1.sumcheckVars * (z.1.sumcheckVars.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size)) z.2)
      (encProd encSuccinct3CNF encBits) (encList encUnary) :=
    computableInPolyTime_roundChallenges_modIndexBlocksWithInput hR hv hp hChallengeOffset hρ
  have hDirections : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => (List.range 3).map fun j =>
        modIndexBlocks z.1.labelBits
          (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
            (4 * axisGapDenominator z.1.labelBits).size)
          (bertrandPrime z.1.fieldBound)
          (1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size +
            z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size) +
            2 * (z.1.sumcheckVars * (z.1.sumcheckVars.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size)) +
            j * (z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size))) z.2)
      (encProd encSuccinct3CNF encBits) (encList (encList encUnary)) := by
    apply ComputableInPolyTime.mapConst (List.range 3)
    intro j hj
    have hOffset : ComputableInPolyTime
        (fun z : Succinct3CNFInstance × List Bool =>
          1 + z.1.labelBits.size + (4 * axisGapDenominator z.1.labelBits).size +
            z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size) +
            2 * (z.1.sumcheckVars * (z.1.sumcheckVars.size +
              (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size)) +
            j * (z.1.labelBits * (z.1.labelBits.size + (bertrandPrime z.1.fieldBound).size +
              (4 * axisGapDenominator z.1.labelBits).size)))
        (encProd encSuccinct3CNF encBits) encUnary := by
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hExternalOffset
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hRv))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const j) hLu)
    exact computableInPolyTime_roundChallenges_modIndexBlocksWithInput hL hu hp hOffset hρ
  exact encRoundChallenges_mk_polyTime hAxis hPoint hExternal hChallenges hDirections

/-- The round with the drawn values `ch` given: on a valid instance with a positive number of
label bits, the axis test at the axis and point of `ch`, then the sumcheck with the challenge
vectors of `ch`, then the final comparison with the three local corrections along the directions
of `ch`; `false` on all other instances. -/
noncomputable def fixedRound (x : Succinct3CNFInstance) (ch : RoundChallenges) :
    FunctionOracleComp Unit Bool :=
  if x.valid && decide (0 < x.labelBits) then do
    let ok ← checkAxisAt (bertrandPrime x.fieldBound) ch.axis ch.point
    if ok then do
      let t ← SumcheckProof.verifyRounds (bertrandPrime x.fieldBound) ch.external
        x.sumcheckDegree (bertrandPrime x.fieldBound).size ch.challenges
      if t.ok then
        verifyConstraint (bertrandPrime x.fieldBound) x.clauseBits x.code.1 ch.external
          ch.challenges x.signWires t.claim fun j =>
            correctAt (bertrandPrime x.fieldBound) x.labelBits
              ((x.addressWires j).map fun w => ch.challenges.getD w 0) (ch.directions.getD j [])
      else pure false
    else pure false
  else pure false

/-- Against a static proof, the axis test at a given axis and point is a nonadaptive procedure on
the modulus (in unary), the axis and the point: it reads the low `|p|` bits of the values stored
at the keys of the point and of the two coefficients of the axis line. -/
private def exists_nonadaptive_checkAxisAt_readValueProc :
    NonadaptiveProc (encProd encBits encUnary) encNat where
  count := fun z => z.2
  query := fun z => encProd encBits encNat (z.1.1, z.2)
  combine := fun z => ofBits z.2
  count_polyTime := ComputableInPolyTime.snd encBits encUnary
  query_polyTime := ComputableInPolyTime.encoding_comp <| by
    have harg := ComputableInPolyTime.fst (encProd encBits encUnary) encUnary
    have hkey := (ComputableInPolyTime.fst encBits encUnary).comp harg
    have hindex := ComputableInPolyTime.snd (encProd encBits encUnary) encUnary
    exact hkey.prod (ComputableInPolyTime.unary_to_binary.comp hindex)
  combine_polyTime := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.snd (encProd encBits encUnary) encBits)

private theorem exists_nonadaptive_checkAxisAt_readValueProc_run
    (π : List Bool → Bool) (key : List Bool) (width : ℕ) :
    exists_nonadaptive_checkAxisAt_readValueProc.run {w | π w = true} (key, width) =
      ProofWord.value π key width := by
  classical
  simp only [NonadaptiveProc.run, exists_nonadaptive_checkAxisAt_readValueProc,
    encProd_apply, encBits_apply, encNat_apply, Set.preimage_ofPred_eq,
    truthTableAnswers_eq_map_range, Set.mem_ofPred_eq, Bool.decide_eq_true,
    ProofWord.value]
  change ofBits ((List.range width).map
      (fun j => π (encProd encBits encNat (key, j)))) =
    ofBits (List.ofFn fun j : Fin width => π (encProd encBits encNat (key, j.val)))
  exact congrArg ofBits (List.map_range_eq_ofFn width
    (fun j => π (encProd encBits encNat (key, j))))

private def exists_nonadaptive_checkAxisAt_keys
    (z : ℕ × (ℕ × List ℕ)) : List (List Bool) :=
  [pointTableKey z.2.2, axisTableKey true z.2.1 z.2.2,
    axisTableKey false z.2.1 z.2.2]

private theorem exists_nonadaptive_checkAxisAt_keys_polyTime :
    ComputableInPolyTime exists_nonadaptive_checkAxisAt_keys
      (encProd encUnary (encProd encUnary (encList encUnary))) (encList encBits) := by
  have htail : ComputableInPolyTime (fun z : ℕ × (ℕ × List ℕ) => z.2)
      (encProd encUnary (encProd encUnary (encList encUnary)))
      (encProd encUnary (encList encUnary)) := ComputableInPolyTime.snd _ _
  have hi : ComputableInPolyTime (fun z : ℕ × (ℕ × List ℕ) => z.2.1)
      (encProd encUnary (encProd encUnary (encList encUnary))) encUnary :=
    (ComputableInPolyTime.fst _ _).comp htail
  have hpoint : ComputableInPolyTime (fun z : ℕ × (ℕ × List ℕ) => z.2.2)
      (encProd encUnary (encProd encUnary (encList encUnary))) (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp htail
  have hpointKey : ComputableInPolyTime
      (fun z : ℕ × (ℕ × List ℕ) => pointTableKey z.2.2)
      (encProd encUnary (encProd encUnary (encList encUnary))) encBits :=
    ComputableInPolyTime.bitsCons (.const _) (.encoding_comp hpoint)
  have hbase := ComputableInPolyTime.listSetWithInput encUnary hpoint hi (.const 0)
  have hlineKey (b : Bool) : ComputableInPolyTime
      (fun z : ℕ × (ℕ × List ℕ) => axisTableKey b z.2.1 z.2.2)
      (encProd encUnary (encProd encUnary (encList encUnary))) encBits :=
    ComputableInPolyTime.bitsCons (.const _) (ComputableInPolyTime.bitsCons (.const _)
      (.encoding_comp ((ComputableInPolyTime.const b).prod (hi.prod hbase))))
  change ComputableInPolyTime (fun z : ℕ × (ℕ × List ℕ) =>
      [pointTableKey z.2.2, axisTableKey true z.2.1 z.2.2,
        axisTableKey false z.2.1 z.2.2])
    (encProd encUnary (encProd encUnary (encList encUnary))) (encList encBits)
  exact (ComputableInPolyTime.cons encBits).comp (hpointKey.prod
    ((ComputableInPolyTime.cons encBits).comp ((hlineKey true).prod
      ((ComputableInPolyTime.cons encBits).comp ((hlineKey false).prod (.const []))))))

private def exists_nonadaptive_checkAxisAt_combine
    (z : (ℕ × (ℕ × List ℕ)) × List ℕ) : Bool :=
  decide ((z.2.getD 1 0 * z.1.2.2.getD z.1.2.1 0 + z.2.getD 2 0) % z.1.1 =
    z.2.getD 0 0 % z.1.1)

private theorem exists_nonadaptive_checkAxisAt_combine_polyTime :
    ComputableInPolyTime exists_nonadaptive_checkAxisAt_combine
      (encProd (encProd encUnary (encProd encUnary (encList encUnary)))
        (encList encNat)) encBool := by
  let eI := encProd encUnary (encProd encUnary (encList encUnary))
  let eD := encProd eI (encList encNat)
  have hOuter : ComputableInPolyTime (fun z : (ℕ × (ℕ × List ℕ)) × List ℕ => z.1)
      eD eI := ComputableInPolyTime.fst _ _
  have hpUnary : ComputableInPolyTime
      (fun z : (ℕ × (ℕ × List ℕ)) × List ℕ => z.1.1) eD encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encUnary (encList encUnary))).comp hOuter
  have hp := ComputableInPolyTime.unary_to_binary.comp hpUnary
  have htail : ComputableInPolyTime
      (fun z : (ℕ × (ℕ × List ℕ)) × List ℕ => z.1.2)
      eD (encProd encUnary (encList encUnary)) :=
    (ComputableInPolyTime.snd encUnary (encProd encUnary (encList encUnary))).comp hOuter
  have hi := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp htail
  have hpoint := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp htail
  have hx := ComputableInPolyTime.unary_to_binary.comp <|
    (ComputableInPolyTime.listGetD 0).comp (hpoint.prod hi)
  have hvalues : ComputableInPolyTime
      (fun z : (ℕ × (ℕ × List ℕ)) × List ℕ => z.2) eD (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hv (k : ℕ) : ComputableInPolyTime
      (fun z : (ℕ × (ℕ × List ℕ)) × List ℕ => z.2.getD k 0) eD encNat :=
    (ComputableInPolyTime.listGetD 0).comp (hvalues.prod (.const k))
  change ComputableInPolyTime (fun z : (ℕ × (ℕ × List ℕ)) × List ℕ =>
      decide ((z.2.getD 1 0 * z.1.2.2.getD z.1.2.1 0 + z.2.getD 2 0) % z.1.1 =
        z.2.getD 0 0 % z.1.1)) eD encBool
  exact ComputableInPolyTime.decide_eq'
    (.binary_mod' (.binary_add' (.binary_mul' (hv 1) hx) (hv 2)) hp)
    (.binary_mod' (hv 0) hp)

/-- The axis test with given axis and point is a nonadaptive procedure against every static
proof. -/
theorem exists_nonadaptive_checkAxisAt :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd encUnary (encList encUnary))) encBool,
      ∀ (π : List Bool → Bool) (p i : ℕ) (point : List ℕ),
        (Prover.ofProof π).run (checkAxisAt p i point) () =
          PMF.pure (P.run {w | π w = true} (p, i, point), ()) := by
  classical
  let encI := encProd encUnary (encProd encUnary (encList encUnary))
  let keys := exists_nonadaptive_checkAxisAt_keys
  let items : ℕ × (ℕ × List ℕ) → List (List Bool × ℕ) := fun z =>
    (keys z).map fun key => (key, z.1.size)
  have hsize : ComputableInPolyTime (fun z : ℕ × (ℕ × List ℕ) => z.1.size)
      encI encUnary := ComputableInPolyTime.binary_size.comp <|
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)
  have hitem : ComputableInPolyTime
      (fun z : (ℕ × (ℕ × List ℕ)) × List Bool => (z.2, z.1.1.size))
      (encProd encI encBits) (encProd encBits encUnary) :=
    (ComputableInPolyTime.snd _ _).prod
      (hsize.comp (ComputableInPolyTime.fst _ _))
  have hitems : ComputableInPolyTime items encI
      (encList (encProd encBits encUnary)) := by
    change ComputableInPolyTime (fun z => (keys z).map fun key => (key, z.1.size)) encI _
    exact ComputableInPolyTime.mapWithInput exists_nonadaptive_checkAxisAt_keys_polyTime hitem
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map
    (P := exists_nonadaptive_checkAxisAt_readValueProc) (items := items) hitems
  obtain ⟨P, hP⟩ := NonadaptiveProc.exists_map_with (P := Q)
    (f := exists_nonadaptive_checkAxisAt_combine)
    exists_nonadaptive_checkAxisAt_combine_polyTime
  refine ⟨P, ?_⟩
  intro π p i point
  let B : Set (List Bool) := {w | π w = true}
  have hreads : Q.run B (p, i, point) =
      (keys (p, (i, point))).map fun key => ProofWord.value π key p.size := by
    rw [hQ]
    simp only [items, keys, List.map_map, Function.comp_def]
    exact List.map_congr_left fun key hk => by
      rw [exists_nonadaptive_checkAxisAt_readValueProc_run]
  change (Prover.ofProof π).run (checkAxisAt p i point) () =
    PMF.pure (P.run B (p, i, point), ())
  rw [hP B (p, i, point), hreads]
  simp only [checkAxisAt, Prover.run_bind, ProofWord.run_readValues,
    PMF.pure_bind, Prover.run_pure]
  simp [keys, exists_nonadaptive_checkAxisAt_keys, exists_nonadaptive_checkAxisAt_combine,
    checkValues, axisKeys]

private abbrev exists_nonadaptive_transcript_encJ :=
  encProd (encList encUnary) (encProd (encList encUnary) (encProd encUnary encUnary))

private abbrev exists_nonadaptive_transcript_encI :=
  encProd encUnary (encProd (encList encUnary)
    (encProd encUnary (encProd encUnary (encList encUnary))))

private theorem exists_nonadaptive_transcript_hmapBin :
    ComputableInPolyTime (List.map id) (encList encUnary) (encList encNat) :=
  ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encList encUnary) encUnary))

private theorem exists_nonadaptive_transcript_listBin :
    ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) :=
  exists_nonadaptive_transcript_hmapBin.of_enc_eq fun _ => congrArg _ (by simp)

private theorem exists_nonadaptive_transcript_items_poly : ComputableInPolyTime
    (fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => (List.range (z.2.2.1 + 1)).map fun e =>
      (SumcheckProof.coefficientKey ⟨z.1, z.2.1, e⟩, z.2.2.2))
    exists_nonadaptive_transcript_encJ (encList (encProd encBits encUnary)) := by
  have h2 : ComputableInPolyTime (fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => z.2.1)
      exists_nonadaptive_transcript_encJ (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have h1 : ComputableInPolyTime (fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => z.1)
      exists_nonadaptive_transcript_encJ (encList encUnary) :=
    ComputableInPolyTime.fst _ _
  have h3 : ComputableInPolyTime (fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => z.2.2.1)
      exists_nonadaptive_transcript_encJ encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have h4 : ComputableInPolyTime (fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => z.2.2.2)
      exists_nonadaptive_transcript_encJ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hrange : ComputableInPolyTime
      (fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => List.range (z.2.2.1 + 1))
      exists_nonadaptive_transcript_encJ (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' h3 (ComputableInPolyTime.const 1))
  apply ComputableInPolyTime.mapWithInput hrange
  have g1 : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × (ℕ × ℕ))) × ℕ => q.1.1)
      (encProd exists_nonadaptive_transcript_encJ encUnary) (encList encNat) :=
    exists_nonadaptive_transcript_listBin.comp (h1.comp (ComputableInPolyTime.fst _ _))
  have g2 : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × (ℕ × ℕ))) × ℕ => q.1.2.1)
      (encProd exists_nonadaptive_transcript_encJ encUnary) (encList encNat) :=
    exists_nonadaptive_transcript_listBin.comp (h2.comp (ComputableInPolyTime.fst _ _))
  have g3 : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × (ℕ × ℕ))) × ℕ => q.2)
      (encProd exists_nonadaptive_transcript_encJ encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have g4 : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × (ℕ × ℕ))) × ℕ => q.1.2.2.2)
      (encProd exists_nonadaptive_transcript_encJ encUnary) encUnary :=
    h4.comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime
      (fun q : (List ℕ × (List ℕ × (ℕ × ℕ))) × ℕ =>
        (⟨q.1.1, q.1.2.1, q.2⟩ : SumcheckProof.Address))
      (encProd exists_nonadaptive_transcript_encJ encUnary) SumcheckProof.encAddress :=
    SumcheckProof.encAddress_mk_polyTime g1 g2 g3
  have hkey := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
        (ComputableInPolyTime.encoding_comp ha)))
  exact hkey.prod g4

/-- The row of the coefficient table at one public history is a nonadaptive procedure. -/
private theorem exists_nonadaptive_transcript_row :
    ∃ R : NonadaptiveProc exists_nonadaptive_transcript_encJ (encList encNat),
      ∀ (π : List Bool → Bool) (external pref : List ℕ) (d width : ℕ),
        R.run {w | π w = true} (external, pref, d, width) =
          SumcheckProof.row π external pref d width := by
  obtain ⟨R, hR⟩ := NonadaptiveProc.exists_map
    (P := exists_nonadaptive_checkAxisAt_readValueProc)
    (items := fun z : List ℕ × (List ℕ × (ℕ × ℕ)) => (List.range (z.2.2.1 + 1)).map fun e =>
      (SumcheckProof.coefficientKey ⟨z.1, z.2.1, e⟩, z.2.2.2))
    exists_nonadaptive_transcript_items_poly
  refine ⟨R, fun π external pref d width => ?_⟩
  rw [hR]
  simp only [List.map_map, SumcheckProof.row]
  exact List.map_congr_left fun e _ => by
    simp [exists_nonadaptive_checkAxisAt_readValueProc_run]

/-- The rows at the public prefixes of the challenges, one for each round. -/
private def exists_nonadaptive_transcript_rows (π : List Bool → Bool)
    (external pref : List ℕ) (d width : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | r :: rs => SumcheckProof.row π external pref d width ::
      exists_nonadaptive_transcript_rows π external (pref ++ [r]) d width rs

private theorem exists_nonadaptive_transcript_rows_eq (π : List Bool → Bool)
    (external : List ℕ) (d width : ℕ) (rs pref : List ℕ) :
    exists_nonadaptive_transcript_rows π external pref d width rs =
      (List.range rs.length).map fun i =>
        SumcheckProof.row π external (pref ++ rs.take i) d width := by
  induction rs generalizing pref with
  | nil => simp [exists_nonadaptive_transcript_rows]
  | cons r rs ih =>
    rw [exists_nonadaptive_transcript_rows, ih, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp [Function.comp_def, List.append_assoc]

/-- The rows at the public challenge prefixes can be collected into one nonadaptive list-valued
procedure (rows in binary). -/
private theorem exists_nonadaptive_transcript_rows_proc :
    ∃ Q : NonadaptiveProc exists_nonadaptive_transcript_encI (encList (encList encNat)),
      ∀ (π : List Bool → Bool) (p : ℕ) (external : List ℕ) (d width : ℕ) (rs : List ℕ),
        Q.run {w | π w = true} (p, external, d, width, rs) =
          exists_nonadaptive_transcript_rows π external [] d width rs := by
  obtain ⟨R, hR⟩ := exists_nonadaptive_transcript_row
  have hI : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ × ℕ × List ℕ =>
      (List.range z.2.2.2.2.length).map fun i => (z.2.1, z.2.2.2.2.take i, z.2.2.1, z.2.2.2.1))
      exists_nonadaptive_transcript_encI (encList exists_nonadaptive_transcript_encJ) := by
    have hext : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ × ℕ × List ℕ => z.2.1)
        exists_nonadaptive_transcript_encI (encList encUnary) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hd : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ × ℕ × List ℕ => z.2.2.1)
        exists_nonadaptive_transcript_encI encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hw : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ × ℕ × List ℕ => z.2.2.2.1)
        exists_nonadaptive_transcript_encI encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    have hrs : ComputableInPolyTime (fun z : ℕ × List ℕ × ℕ × ℕ × List ℕ => z.2.2.2.2)
        exists_nonadaptive_transcript_encI (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encUnary |>.comp hrs))
    have hfst : ∀ {γ : Type} {f : (ℕ × List ℕ × ℕ × ℕ × List ℕ) → γ} {e : γ ↪ List Bool},
        ComputableInPolyTime f exists_nonadaptive_transcript_encI e →
        ComputableInPolyTime (fun q : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × ℕ => f q.1)
          (encProd exists_nonadaptive_transcript_encI encUnary) e :=
      fun h => h.comp (ComputableInPolyTime.fst _ _)
    exact (hfst hext).prod (((ComputableInPolyTime.takeUnary encUnary).comp
      ((hfst hrs).prod (ComputableInPolyTime.snd _ _))).prod ((hfst hd).prod (hfst hw)))
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map (P := R) hI
  refine ⟨Q, fun π p external d width rs => ?_⟩
  rw [hQ, exists_nonadaptive_transcript_rows_eq, List.map_map]
  exact List.map_congr_left fun i _ => by simp [hR]

private def exists_nonadaptive_transcript_fold
    (z : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ)) : Interactive.Sumcheck.WordState :=
  (z.1.2.2.2.2.zip z.2).foldl (fun s q => s.advance z.1.1 q.2 q.1) ⟨[], 0, true⟩

/-- Folding supplied rows (in binary) into the sumcheck state, one round per challenge, is
polynomial time. -/
private theorem exists_nonadaptive_transcript_fold_polyTime :
    ComputableInPolyTime exists_nonadaptive_transcript_fold
      (encProd exists_nonadaptive_transcript_encI (encList (encList encNat)))
      Interactive.Sumcheck.encWordState := by
  let encIn := encProd exists_nonadaptive_transcript_encI (encList (encList encNat))
  let modulus (x : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ)) := x.1.1
  let challenges (x : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ)) :=
    x.1.2.2.2.2
  let rows (x : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ)) := x.2
  let pairs (x : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ)) :=
    (challenges x).zip (rows x)
  let step (p : ℕ) (s : Interactive.Sumcheck.WordState) (q : ℕ × List ℕ) :=
    s.advance p q.2 q.1
  let growth (x : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ)) :=
    20 * ((encList encUnary (challenges x)).length + (encUnary (modulus x)).length + 1)
  have hmodUnary : ComputableInPolyTime modulus encIn encUnary := by
    unfold modulus encIn exists_nonadaptive_transcript_encI
    fun_prop
  have hpar : ComputableInPolyTime modulus encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmodUnary
  have hchallenges : ComputableInPolyTime challenges encIn (encList encUnary) := by
    unfold challenges encIn exists_nonadaptive_transcript_encI
    fun_prop
  have hchallengesBin : ComputableInPolyTime challenges encIn (encList encNat) :=
    exists_nonadaptive_transcript_listBin.comp hchallenges
  have hrows : ComputableInPolyTime rows encIn (encList (encList encNat)) := by
    unfold rows
    fun_prop
  have hpoly : PolyBounded (fun x => (encIn x).length) growth := by
    dsimp [growth]
    growth_poly [hchallenges.polyBounded_length, hmodUnary.polyBounded_length]
  have hpairs : ComputableInPolyTime pairs encIn
      (encList (encProd encNat (encList encNat))) := by
    unfold pairs
    exact (ComputableInPolyTime.zip encNat (encList encNat)).comp
      (hchallengesBin.prod hrows)
  have hinit : ComputableInPolyTime (fun _ : (ℕ × List ℕ × ℕ × ℕ × List ℕ) × List (List ℕ) =>
      (⟨[], 0, true⟩ : Interactive.Sumcheck.WordState)) encIn Interactive.Sumcheck.encWordState :=
    ComputableInPolyTime.const _
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Interactive.Sumcheck.WordState) × (ℕ × List ℕ) =>
        q.1.2.advance q.1.1 q.2.2 q.2.1)
      (encProd (encProd encNat Interactive.Sumcheck.encWordState)
        (encProd encNat (encList encNat))) Interactive.Sumcheck.encWordState := by
    have hs : ComputableInPolyTime
        (fun q : (ℕ × Interactive.Sumcheck.WordState) × (ℕ × List ℕ) => q.1.2)
        (encProd (encProd encNat Interactive.Sumcheck.encWordState)
          (encProd encNat (encList encNat))) Interactive.Sumcheck.encWordState := by
      fun_prop
    have hp : ComputableInPolyTime
        (fun q : (ℕ × Interactive.Sumcheck.WordState) × (ℕ × List ℕ) => q.1.1)
        (encProd (encProd encNat Interactive.Sumcheck.encWordState)
          (encProd encNat (encList encNat))) encNat := by
      fun_prop
    have hc : ComputableInPolyTime
        (fun q : (ℕ × Interactive.Sumcheck.WordState) × (ℕ × List ℕ) => q.2.2)
        (encProd (encProd encNat Interactive.Sumcheck.encWordState)
          (encProd encNat (encList encNat))) (encList encNat) := by
      fun_prop
    have hr : ComputableInPolyTime
        (fun q : (ℕ × Interactive.Sumcheck.WordState) × (ℕ × List ℕ) => q.2.1)
        (encProd (encProd encNat Interactive.Sumcheck.encWordState)
          (encProd encNat (encList encNat))) encNat := by
      fun_prop
    exact Interactive.Sumcheck.WordState.computableInPolyTime_advance hs hp hc hr
  have hfirstMem : ∀ {l : List ℕ} {u : List (List ℕ)} {q : ℕ × List ℕ},
      q ∈ l.zip u → q.1 ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih =>
      intro u q h
      cases u with
      | nil => simp at h
      | cons row u =>
        simp only [List.zip_cons_cons, List.mem_cons] at h
        rcases h with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
  have hgrowth : ∀ x s q, q ∈ pairs x →
      (Interactive.Sumcheck.encWordState (step (modulus x) s q)).length ≤
        (Interactive.Sumcheck.encWordState s).length + growth x := by
    intro x s q hq
    have hq' : q ∈ (challenges x).zip (rows x) := by simpa [pairs] using hq
    have hqMem : q.1 ∈ challenges x := hfirstMem hq'
    have hrEnc : (encUnary q.1).length ≤ (encList encUnary (challenges x)).length :=
      length_le_encList_of_mem encUnary hqMem
    have hrBound : q.1 ≤ (encList encUnary (challenges x)).length := by
      simpa only [encUnary_apply, List.length_replicate] using hrEnc
    have hrBin : q.1.size ≤ q.1 := Nat.size_le_self q.1
    have hvalBound : Polynomial.evalCoeffListMod (modulus x) q.1 q.2 ≤ modulus x := by
      have hval := Polynomial.evalCoeffListMod_lt (modulus x) q.1 q.2
      by_cases hp : modulus x = 0
      · have hval0 : Polynomial.evalCoeffListMod 0 q.1 q.2 < 1 := by
          simpa [hp] using hval
        rw [hp]
        omega
      · have hmax : max (modulus x) 1 = modulus x := max_eq_left (by omega)
        rw [hmax] at hval
        exact hval.le
    have hclaimSize :
        (Polynomial.evalCoeffListMod (modulus x) q.1 q.2).size ≤ modulus x :=
      (Nat.size_le_self _).trans hvalBound
    have happend :
        (encList encNat (s.challenges ++ [q.1])).length =
          (encList encNat s.challenges).length + 2 * (encNat q.1).length + 1 := by
      simp [length_encList, Nat.add_assoc]
    change (Interactive.Sumcheck.encWordState
      (s.advance (modulus x) q.2 q.1)).length ≤ _
    dsimp only [step, Interactive.Sumcheck.WordState.advance]
    dsimp [growth]
    enc_len [Interactive.Sumcheck.encWordState_apply,
      Interactive.Sumcheck.encWordStateFields, happend, encNat_apply, Nat.size_eq_bits_len,
      encUnary_apply, List.length_replicate, hclaimSize, hrBin, hrBound]
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (hpar := hpar) (hlist := hpairs) (hinit := hinit) (hstep := hstep) hpoly hgrowth
  change ComputableInPolyTime
    (fun x => (x.1.2.2.2.2.zip x.2).foldl
      (fun s q => s.advance x.1.1 q.2 q.1) ⟨[], 0, true⟩)
    (encProd exists_nonadaptive_transcript_encI (encList (encList encNat)))
    Interactive.Sumcheck.encWordState
  exact hfold

/-- Folding the rows at the public prefixes agrees with advancing the state round by round. -/
private theorem exists_nonadaptive_transcript_foldl_zip_rows
    (π : List Bool → Bool) (p : ℕ) (external : List ℕ) (d width : ℕ)
    (pref : List ℕ) (s : Interactive.Sumcheck.WordState) (rs : List ℕ)
    (hs : s.challenges = pref) :
    (rs.zip (exists_nonadaptive_transcript_rows π external pref d width rs)).foldl
        (fun s q => s.advance p q.2 q.1) s =
      rs.foldl
        (fun s r => s.advance p (SumcheckProof.row π external s.challenges d width) r) s := by
  induction rs generalizing pref s with
  | nil => rfl
  | cons r rs ih =>
    simp only [exists_nonadaptive_transcript_rows, List.zip_cons_cons, List.foldl_cons]
    rw [hs]
    apply ih (pref ++ [r]) (s.advance p (SumcheckProof.row π external pref d width) r)
    simp [Interactive.Sumcheck.WordState.advance, hs]

/-- The sumcheck transcript of a static proof is a nonadaptive procedure on the modulus, the
external challenges, the degree, the width and the challenges (all numbers in unary): the row of
each round is stored at a key made of the external challenges and the challenges of the earlier
rounds, whatever the rows of the earlier rounds are. -/
theorem exists_nonadaptive_transcript :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd (encList encUnary)
        (encProd encUnary (encProd encUnary (encList encUnary)))))
        Interactive.Sumcheck.encWordState,
      ∀ (π : List Bool → Bool) (p : ℕ) (external : List ℕ) (d width : ℕ) (rs : List ℕ),
        P.run {w | π w = true} (p, external, d, width, rs) =
          SumcheckProof.transcript π p external d width rs := by
  obtain ⟨Q, hQ⟩ := exists_nonadaptive_transcript_rows_proc
  obtain ⟨P, hP⟩ := NonadaptiveProc.exists_map_with Q
    exists_nonadaptive_transcript_fold_polyTime
  refine ⟨P, fun π p external d width rs => ?_⟩
  rw [hP, hQ]
  simpa [exists_nonadaptive_transcript_fold, SumcheckProof.transcript] using
    exists_nonadaptive_transcript_foldl_zip_rows π p external d width []
      ⟨[], 0, true⟩ rs rfl

/-- Against a static proof, the local correction at a given point along a given direction is a
nonadaptive procedure on the modulus, the dimension (in unary), the point and the direction: it
reads the coefficient word of the line and the values at the points of the line, whose keys depend
on the point and the direction only. -/
private def exists_nonadaptive_correctAt_requests
    (i : ℕ × ℕ × List ℕ × List ℕ) : List (List Bool) :=
  let p := i.1
  let n := i.2.1
  let point := i.2.2.1
  let direction := i.2.2.2
  let pointKeys := (List.range (n + 1)).map fun j =>
    pointTableKey ((List.range n).map fun k =>
      (point.getD k 0 + (j + 1) * direction.getD k 0) % p)
  ((List.range (QBFProtocol.replyLimit p n)).map fun j =>
    encProd encBits encNat (correctionKey point direction, j)) ++
      pointKeys.flatMap (fun key => (List.range p.size).map fun k =>
        encProd encBits encNat (key, k))

/-- Decode the flattened answers to `exists_nonadaptive_correctAt_requests`: the coefficient
bits come first, followed by `p.size` bits per point-table key. -/
private def exists_nonadaptive_correctAt_finish
    (i : ℕ × ℕ × List ℕ × List ℕ) (answers : List Bool) : Option ℕ :=
  let p := i.1
  let n := i.2.1
  let word := answers.take (QBFProtocol.replyLimit p n)
  let reads := (List.range (n + 1)).map fun j =>
    ofBits ((answers.drop (QBFProtocol.replyLimit p n + j * p.size)).take p.size)
  verdict p n word reads

/-- The fixed coefficient-bit and line-value-bit request list can be generated in polynomial time
from the unary parameters and the point and direction lists. -/
private theorem exists_nonadaptive_correctAt_requests_polyTime :
    ComputableInPolyTime exists_nonadaptive_correctAt_requests
      (encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary))))
      (encList encBits) := by
  let encI := encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
  have hp : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.1)
      encI encUnary := ComputableInPolyTime.fst _ _
  have htail : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.2)
      encI (encProd encUnary (encProd (encList encUnary) (encList encUnary))) :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.2.1)
      encI encUnary := (ComputableInPolyTime.fst _ _).comp htail
  have htail' : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.2.2)
      encI (encProd (encList encUnary) (encList encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp htail
  have hpoint : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.2.2.1)
      encI (encList encUnary) := (ComputableInPolyTime.fst _ _).comp htail'
  have hdirection : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.2.2.2)
      encI (encList encUnary) := (ComputableInPolyTime.snd _ _).comp htail'
  have hlinePoint {α : Type} {enc : α ↪ List Bool} {p n t : α → ℕ}
      {point direction : α → List ℕ}
      (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
      (ht : ComputableInPolyTime t enc encUnary)
      (hpoint : ComputableInPolyTime point enc (encList encUnary))
      (hdirection : ComputableInPolyTime direction enc (encList encUnary)) :
      ComputableInPolyTime (fun a => linePoint (p a) (n a) (t a) (point a) (direction a))
        enc (encList encUnary) := by
    unfold linePoint
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    have hpar := ComputableInPolyTime.fst enc encUnary
    have hj := ComputableInPolyTime.snd enc encUnary
    have hpointJ := ComputableInPolyTime.listGetDWithInput (hpoint.comp hpar) hj 0
    have hdirectionJ := ComputableInPolyTime.listGetDWithInput (hdirection.comp hpar) hj 0
    exact (hpointJ.unary_add' ((ht.comp hpar).unary_mul' hdirectionJ)).unary_mod'
      (hp.comp hpar)
  have hpoints : ComputableInPolyTime
      (fun i : ℕ × ℕ × List ℕ × List ℕ =>
        (List.range (i.2.1 + 1)).map fun j =>
          pointTableKey (linePoint i.1 i.2.1 (j + 1) i.2.2.1 i.2.2.2))
      encI (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hn.unary_add' (.const 1)))
    have hpar := ComputableInPolyTime.fst encI encUnary
    have hj := ComputableInPolyTime.snd encI encUnary
    have hpointAt : ComputableInPolyTime (fun z : (ℕ × ℕ × List ℕ × List ℕ) × ℕ => z.1.2.2.1)
        (encProd encI encUnary) (encList encUnary) := hpoint.comp hpar
    have hdirectionAt : ComputableInPolyTime
        (fun z : (ℕ × ℕ × List ℕ × List ℕ) × ℕ => z.1.2.2.2)
        (encProd encI encUnary) (encList encUnary) := hdirection.comp hpar
    have hline := hlinePoint (hp.comp hpar) (hn.comp hpar)
      (hj.unary_add' (.const 1)) hpointAt hdirectionAt
    exact .bitsCons (.const _) (.encoding_comp hline)
  have hcoeffKey : ComputableInPolyTime
      (fun i : ℕ × ℕ × List ℕ × List ℕ => correctionKey i.2.2.1 i.2.2.2) encI encBits :=
    .bitsCons (.const _) (.bitsCons (.const _) (.bitsCons (.const _)
      (.encoding_comp (hpoint.prod hdirection))))
  have hcoeff : ComputableInPolyTime
      (fun i : ℕ × ℕ × List ℕ × List ℕ =>
        (List.range (QBFProtocol.replyLimit i.1 i.2.1)).map fun j =>
          encProd encBits encNat (correctionKey i.2.2.1 i.2.2.2, j)) encI (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (QBFProtocol.computableInPolyTime_replyLimit hp hn))
    exact .encoding_comp
      ((hcoeffKey.comp (.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
  have hpointQueries : ComputableInPolyTime
      (fun i : ℕ × ℕ × List ℕ × List ℕ =>
        ((List.range (i.2.1 + 1)).map fun j =>
          pointTableKey (linePoint i.1 i.2.1 (j + 1) i.2.2.1 i.2.2.2)).flatMap fun key =>
          (List.range i.1.size).map fun k => encProd encBits encNat (key, k))
      encI (encList encBits) := by
    apply ComputableInPolyTime.flatMapWithInput hpoints
    have hpar := ComputableInPolyTime.fst encI encBits
    have hwidth : ComputableInPolyTime (fun z : ℕ × ℕ × List ℕ × List ℕ => z.1.size)
        encI encUnary :=
      ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hp)
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hwidth.comp hpar))
    have hkey : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × List ℕ × List ℕ) × List Bool) × ℕ => z.1.2)
        (encProd (encProd encI encBits) encUnary) encBits :=
      (ComputableInPolyTime.snd encI encBits).comp
        (ComputableInPolyTime.fst (encProd encI encBits) encUnary)
    exact .encoding_comp (hkey.prod (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd (encProd encI encBits) encUnary)))
  change ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ =>
    ((List.range (QBFProtocol.replyLimit i.1 i.2.1)).map fun j =>
      encProd encBits encNat (correctionKey i.2.2.1 i.2.2.2, j)) ++
    ((List.range (i.2.1 + 1)).map fun j =>
      pointTableKey (linePoint i.1 i.2.1 (j + 1) i.2.2.1 i.2.2.2)).flatMap fun key =>
      (List.range i.1.size).map fun k => encProd encBits encNat (key, k)) encI (encList encBits)
  exact (ComputableInPolyTime.listAppend encBits).comp (hcoeff.prod hpointQueries)

/-- Interpreting the flattened fixed-width answer blocks as a coefficient word and line values,
then applying the line verifier, is polynomial time. -/
private theorem exists_nonadaptive_correctAt_finish_polyTime :
    ComputableInPolyTime (fun z : (ℕ × ℕ × List ℕ × List ℕ) × List Bool =>
      exists_nonadaptive_correctAt_finish z.1 z.2)
      (encProd (encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary))))
        encBits) (encOption encUnary) := by
  let encI := encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
  let encIn := encProd encI encBits
  have hpI : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.1)
      encI encUnary := ComputableInPolyTime.fst _ _
  have htail := ComputableInPolyTime.snd encUnary
    (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
  have hnI : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ => i.2.1)
      encI encUnary := (ComputableInPolyTime.fst _ _).comp htail
  have hlimI : ComputableInPolyTime (fun i : ℕ × ℕ × List ℕ × List ℕ =>
      QBFProtocol.replyLimit i.1 i.2.1) encI encUnary :=
    QBFProtocol.computableInPolyTime_replyLimit hpI hnI
  have hpar := ComputableInPolyTime.fst encI encBits
  have hp := hpI.comp hpar
  have hn := hnI.comp hpar
  have hlim := hlimI.comp hpar
  have hbits := ComputableInPolyTime.snd encI encBits
  have hword : ComputableInPolyTime (fun z : (ℕ × ℕ × List ℕ × List ℕ) × List Bool =>
      z.2.take (QBFProtocol.replyLimit z.1.1 z.1.2.1)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hbits hlim
  have hreads : ComputableInPolyTime
      (fun z : (ℕ × ℕ × List ℕ × List ℕ) × List Bool =>
        (List.range (z.1.2.1 + 1)).map fun j =>
          ofBits ((z.2.drop (QBFProtocol.replyLimit z.1.1 z.1.2.1 +
            j * z.1.1.size)).take z.1.1.size)) encIn (encList encNat) := by
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hn.unary_add' (.const 1)))
    have hpar' := ComputableInPolyTime.fst encIn encUnary
    have hI : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × List ℕ × List ℕ) × List Bool) × ℕ => z.1.1)
        (encProd encIn encUnary) encI := (ComputableInPolyTime.fst encI encBits).comp hpar'
    have hp' := hpI.comp hI
    have hlim' := hlimI.comp hI
    have hsize' := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hp')
    have hindex := ComputableInPolyTime.snd encIn encUnary
    have hstart := hlim'.unary_add' (hindex.unary_mul' hsize')
    have hanswer : ComputableInPolyTime
        (fun z : ((ℕ × ℕ × List ℕ × List ℕ) × List Bool) × ℕ => z.1.2)
        (encProd encIn encUnary) encBits :=
      (ComputableInPolyTime.snd encI encBits).comp hpar'
    exact ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hanswer hstart) hsize')
  have hnorm : ComputableInPolyTime
      (fun z : (ℕ × ℕ × List ℕ × List ℕ) × List Bool =>
        ((List.range (z.1.2.1 + 1)).map fun j =>
          ofBits ((z.2.drop (QBFProtocol.replyLimit z.1.1 z.1.2.1 +
            j * z.1.1.size)).take z.1.1.size)).map fun r =>
              min z.1.1 (r % z.1.1)) encIn (encList encUnary) := by
    apply ComputableInPolyTime.mapWithInput hreads
    have hpar' := ComputableInPolyTime.fst encIn encNat
    have hp' := hpI.comp ((ComputableInPolyTime.fst encI encBits).comp hpar')
    exact hp'.binary_min_unary'
      ((ComputableInPolyTime.snd encIn encNat).binary_mod'
        (ComputableInPolyTime.unary_to_binary.comp hp'))
  unfold exists_nonadaptive_correctAt_finish verdict
  exact (computableInPolyTime_checkLineReply hp hn hword hnorm).ite
    ((ComputableInPolyTime.optionSome encUnary).comp
      (ComputableInPolyTime.evalCoeffListMod_unary hp (.const 0)
        (QBFProtocol.computableInPolyTime_decodeReply hp hn hword)))
    (.const none)

/-- Against a static proof, the correction's two oracle traversals return the coefficient word and
the ordered line values. -/
private theorem exists_nonadaptive_correctAt_run_eq
    (π : List Bool → Bool) (p n : ℕ) (point direction : List ℕ) :
    (Prover.ofProof π).run (correctAt p n point direction) () =
      PMF.pure
        (verdict p n
          (List.ofFn fun i : Fin (QBFProtocol.replyLimit p n) =>
            π (encProd encBits encNat (correctionKey point direction, i.val)))
          ((pointKeys p n point direction).map fun key => ProofWord.value π key p.size), ()) := by
  simp only [correctAt, Prover.run_bind, ProofWord.run_readBits, PMF.pure_bind,
    ProofWord.run_readValues, Prover.run_pure]

/-- A fixed-width block in a flattened list of line-value bit blocks is the block for that line
key. -/
private theorem exists_nonadaptive_correctAt_block_eq
    (π : List Bool → Bool) (keys : List (List Bool)) (w j : ℕ) (hj : j < keys.length) :
    ((keys.flatMap fun key => (List.range w).map fun k =>
      π (encProd encBits encNat (key, k))).drop (j * w)).take w =
      (List.range w).map fun k => π (encProd encBits encNat (keys[j], k)) := by
  classical
  let f := fun key : List Bool => (List.range w).map fun m =>
    π (encProd encBits encNat (key, m))
  have hf : ∀ x ∈ keys, (f x).length = w := by
    intro x hx
    simp [f]
  have hflatLen : (keys.flatMap f).length = keys.length * w := by
    induction keys with
    | nil => simp [f]
    | cons x keys ih => simp [f, List.flatMap_cons, Nat.succ_mul, Nat.add_comm]
  have hmul : j * w + w ≤ keys.length * w := by
    calc
      j * w + w = (j + 1) * w := by rw [Nat.succ_mul]
      _ ≤ keys.length * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hj)
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hflatLen, List.length_map, List.length_range]
    omega
  intro k hk hk'
  have hkw : k < w := by
    rw [List.length_take, List.length_drop, hflatLen] at hk
    omega
  have hindex : j * w + k < (keys.flatMap f).length := by
    rw [hflatLen]
    omega
  have hblock := List.getElem?_flatMap_mul_add keys f w hf hj hkw
  have hblockIndex : k < (f keys[j]).length := by simpa [f] using hkw
  rw [List.getElem?_eq_getElem hindex, List.getElem?_eq_getElem hblockIndex] at hblock
  injection hblock with hvalue
  simpa [f, hkw, List.getElem_take, List.getElem_drop, List.getElem_map,
    List.getElem_range] using hvalue

/-- The fixed-width line values and coefficient word read from a static proof are exactly the
blocks decoded from the flattened request answers. -/
private theorem exists_nonadaptive_correctAt_verdict_eq_finish
    (π : List Bool → Bool) (p n : ℕ) (point direction : List ℕ) :
    verdict p n
        (List.ofFn fun i : Fin (QBFProtocol.replyLimit p n) =>
          π (encProd encBits encNat (correctionKey point direction, i.val)))
        ((pointKeys p n point direction).map fun key => ProofWord.value π key p.size) =
      exists_nonadaptive_correctAt_finish (p, n, point, direction)
        ((exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π) := by
  classical
  let keys := pointKeys p n point direction
  let coeff := (List.range (QBFProtocol.replyLimit p n)).map fun j =>
    π (encProd encBits encNat (correctionKey point direction, j))
  let blocks := keys.flatMap fun key => (List.range p.size).map fun k =>
    π (encProd encBits encNat (key, k))
  have hcoeffLen : coeff.length = QBFProtocol.replyLimit p n := by simp [coeff]
  have hkeys : (List.range (n + 1)).map (fun j =>
      pointTableKey ((List.range n).map fun k =>
        (point.getD k 0 + (j + 1) * direction.getD k 0) % p)) = keys := by
    rfl
  have hrequests :
      (exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π =
        coeff ++ blocks := by
    simp [exists_nonadaptive_correctAt_requests, coeff, blocks, keys,
      pointKeys, linePoint, List.map_flatMap, List.map_map, Function.comp_def]
  have hprefix :
      ((exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π).take
        (QBFProtocol.replyLimit p n) =
      List.ofFn fun i : Fin (QBFProtocol.replyLimit p n) =>
        π (encProd encBits encNat (correctionKey point direction, i.val)) := by
    rw [hrequests, List.take_append]
    have htake : coeff.take (QBFProtocol.replyLimit p n) = coeff := by
      simp [← hcoeffLen]
    rw [htake, hcoeffLen]
    simp only [Nat.sub_self, List.take_zero, List.append_nil]
    simpa [coeff] using (List.map_range_eq_ofFn (QBFProtocol.replyLimit p n)
      (fun j => π (encProd encBits encNat (correctionKey point direction, j))) )
  have htail :
      ((exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π).drop
        (QBFProtocol.replyLimit p n) = blocks := by
    rw [hrequests, List.drop_append_of_le_length]
    · simp [coeff]
    · simp [coeff]
  have hblock (j : ℕ) (hj : j < keys.length) :
      (((exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π).drop
        (QBFProtocol.replyLimit p n + j * p.size)).take p.size =
        (List.range p.size).map fun k => π (encProd encBits encNat (keys[j], k)) := by
    rw [← List.drop_drop, htail]
    exact exists_nonadaptive_correctAt_block_eq π keys p.size j hj
  have hget (j : ℕ) (hj : j < keys.length) :
      keys[j] = pointTableKey (linePoint p n (j + 1) point direction) := by
    simp [keys, pointKeys, linePoint]
  have hraw :
      keys.map (fun key => ProofWord.value π key p.size) =
        (List.range (n + 1)).map (fun j =>
          ofBits ((((exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π).drop
            (QBFProtocol.replyLimit p n + j * p.size)).take p.size)) := by
    rw [← hkeys, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hjlt : j < n + 1 := List.mem_range.mp hj
    have hj' : j < keys.length := by simpa [keys, pointKeys] using hjlt
    have hb := hblock j hj'
    rw [hget j hj'] at hb
    dsimp [ProofWord.value]
    rw [List.map_range_eq_ofFn] at hb
    exact congrArg ofBits hb.symm
  have hreads := congrArg (List.map fun r => min p (r % p)) hraw
  have hreads' :
      (pointKeys p n point direction).map (fun key => min p (ProofWord.value π key p.size % p)) =
        (List.range (n + 1)).map (fun j => min p
          (ofBits ((((exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π).drop
            (QBFProtocol.replyLimit p n + j * p.size)).take p.size) % p)) := by
    simpa [keys, List.map_map, Function.comp_def] using hreads
  have hword :
      List.ofFn (fun i : Fin (QBFProtocol.replyLimit p n) =>
        π (encProd encBits encNat (correctionKey point direction, i.val))) =
      List.ofFn (fun i : Fin (QBFProtocol.replyLimit p n) =>
        π (delimit (correctionKey point direction) ++ i.val.bits)) := by
    simp only [encProd_apply, encBits_apply, encNat_apply]
  dsimp [exists_nonadaptive_correctAt_finish, verdict, keys]
  rw [hprefix]
  simp only [List.map_map, Function.comp_def]
  rw [hreads']
  rw [← hword]

/-- The local correction with given values is a nonadaptive procedure against every static
proof. -/
theorem exists_nonadaptive_correctAt :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd encUnary
        (encProd (encList encUnary) (encList encUnary)))) (encOption encUnary),
      ∀ (π : List Bool → Bool) (p n : ℕ) (point direction : List ℕ),
        (Prover.ofProof π).run (correctAt p n point direction) () =
          PMF.pure (P.run {w | π w = true} (p, n, point, direction), ()) := by
  have hrequests := exists_nonadaptive_correctAt_requests_polyTime
  have hfinish := exists_nonadaptive_correctAt_finish_polyTime
  classical
  let P : NonadaptiveProc (encProd encUnary (encProd encUnary
      (encProd (encList encUnary) (encList encUnary)))) (encOption encUnary) := {
    count := fun i => (exists_nonadaptive_correctAt_requests i).length
    query := fun z => (exists_nonadaptive_correctAt_requests z.1).getD z.2 []
    combine := fun z => exists_nonadaptive_correctAt_finish z.1 z.2
    count_polyTime := ComputableInPolyTime.length_list' hrequests
    query_polyTime := ComputableInPolyTime.listGetDWithInput
      (hrequests.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) []
    combine_polyTime := hfinish
  }
  refine ⟨P, ?_⟩
  intro π p n point direction
  have hanswers :
      truthTableAnswers (P.query ⁻¹' {w | π w = true}) P.count
          (p, n, point, direction) =
        (exists_nonadaptive_correctAt_requests (p, n, point, direction)).map π := by
    rw [truthTableAnswers_eq_map_range]
    unfold P
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine List.ext_getElem ?_ ?_
    · simp
    · intro j hj₁ hj₂
      have hj : j < (exists_nonadaptive_correctAt_requests (p, n, point, direction)).length := by
        simpa using hj₁
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [exists_nonadaptive_correctAt_run_eq, exists_nonadaptive_correctAt_verdict_eq_finish,
    NonadaptiveProc.run, hanswers]

/-- Compute the modular constraint check from the batched outputs in polynomial time. -/
private theorem exists_nonadaptive_fixedRound_checkConstraintClaim_polyTime
    {α : Type} {enc : α ↪ List Bool} {p Q claim : α → ℕ}
    {gates : α → List (Circuits.Boolean.Op × List ℕ)} {r z signs : α → List ℕ}
    {v : α → Fin 3 → Option ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hgates : ComputableInPolyTime gates enc (encList Circuits.Boolean.encGate))
    (hr : ComputableInPolyTime r enc (encList encNat))
    (hz : ComputableInPolyTime z enc (encList encNat))
    (hsigns : ComputableInPolyTime signs enc (encList encNat))
    (hclaim : ComputableInPolyTime claim enc encNat)
    (hv : ∀ j, ComputableInPolyTime (fun a => v a j) enc (encOption encUnary)) :
    ComputableInPolyTime
      (fun a => checkConstraintClaim (p a) (Q a) (gates a) (r a) (z a) (signs a)
        (claim a) (v a)) enc encBool := by
  have val (j : Fin 3) := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.optionGetDWithInput (hv j) (.const 0))
  have hvals : ComputableInPolyTime
      (fun a => [(v a 0).getD 0, (v a 1).getD 0, (v a 2).getD 0]) enc (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((val 0).prod
      ((ComputableInPolyTime.cons encNat).comp
        ((val 1).prod ((ComputableInPolyTime.cons encNat).comp ((val 2).prod (.const []))))))
  have t := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod'
      (computableInPolyTime_evalConstraintMod hp hQ hgates hr hz hsigns hvals) hp)
    (ComputableInPolyTime.binary_mod' hclaim hp)
  have state (j : Fin 3) := ComputableInPolyTime.optionIsSome (hv j)
  unfold checkConstraintClaim
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp ((state 0).prod (state 1))).prod (state 2))).prod t)

private abbrev exists_nonadaptive_fixedRound_phaseOutput :=
  (((Bool × Interactive.Sumcheck.WordState) × Option ℕ) × Option ℕ) × Option ℕ

private abbrev exists_nonadaptive_fixedRound_encPhaseOutput :=
  encProd (encProd (encProd (encProd encBool Interactive.Sumcheck.encWordState)
    (encOption encUnary)) (encOption encUnary)) (encOption encUnary)

private abbrev exists_nonadaptive_fixedRound_batchOutput :=
  exists_nonadaptive_fixedRound_phaseOutput × ℕ

private abbrev exists_nonadaptive_fixedRound_encBatchOutput :=
  encProd exists_nonadaptive_fixedRound_encPhaseOutput encUnary

/-- The fixed axis test, the sumcheck transcript and the three local corrections can be batched
into one procedure returning their results. -/
private theorem exists_nonadaptive_fixedRound_batchPhases :
    ∃ P : NonadaptiveProc (encProd encSuccinct3CNF encRoundChallenges)
        exists_nonadaptive_fixedRound_encBatchOutput,
      ∀ (x : Succinct3CNFInstance) (ch : RoundChallenges) (π : List Bool → Bool),
        let output := P.run {w | π w = true} (x, ch)
        let o := output.1
        let p := output.2
        (Prover.ofProof π).run (checkAxisAt (bertrandPrime x.fieldBound) ch.axis ch.point) () =
          PMF.pure (o.1.1.1.1, ()) ∧
        (Prover.ofProof π).run
          (SumcheckProof.verifyRounds (bertrandPrime x.fieldBound) ch.external
            x.sumcheckDegree (bertrandPrime x.fieldBound).size ch.challenges) () =
          PMF.pure (o.1.1.1.2, ()) ∧
        (Prover.ofProof π).run (correctAt (bertrandPrime x.fieldBound) x.labelBits
          ((x.addressWires 0).map fun w => ch.challenges.getD w 0)
          (ch.directions.getD 0 [])) () = PMF.pure (o.1.1.2, ()) ∧
        (Prover.ofProof π).run (correctAt (bertrandPrime x.fieldBound) x.labelBits
          ((x.addressWires 1).map fun w => ch.challenges.getD w 0)
          (ch.directions.getD 1 [])) () = PMF.pure (o.1.2, ()) ∧
        (Prover.ofProof π).run (correctAt (bertrandPrime x.fieldBound) x.labelBits
          ((x.addressWires 2).map fun w => ch.challenges.getD w 0)
          (ch.directions.getD 2 [])) () = PMF.pure (o.2, ()) ∧
        p = bertrandPrime x.fieldBound := by
  classical
  let encInput := encProd encSuccinct3CNF encRoundChallenges
  have hX : ComputableInPolyTime (fun a : Succinct3CNFInstance × RoundChallenges => a.1)
      encInput encSuccinct3CNF := ComputableInPolyTime.fst _ _
  have hPrime : ComputableInPolyTime
      (fun a : Succinct3CNFInstance × RoundChallenges => bertrandPrime a.1.fieldBound)
      encInput encUnary :=
    ComputableInPolyTime.unary_bertrandPrime
      (Succinct3CNFInstance.computableInPolyTime_fieldBound.comp hX)
  have hsize {f : Succinct3CNFInstance × RoundChallenges → ℕ}
      (hf : ComputableInPolyTime f encInput encUnary) :
      ComputableInPolyTime (fun a => (f a).size) encInput encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hf)
  have hPrimeSize : ComputableInPolyTime
      (fun a : Succinct3CNFInstance × RoundChallenges =>
        (bertrandPrime a.1.fieldBound).size) encInput encUnary := hsize hPrime
  let axisInput (a : Succinct3CNFInstance × RoundChallenges) :=
    (bertrandPrime a.1.fieldBound, a.2.axis, a.2.point)
  have hAxisInput : ComputableInPolyTime axisInput encInput
      (encProd encUnary (encProd encUnary (encList encUnary))) := by
    fun_prop
  let transcriptInput (a : Succinct3CNFInstance × RoundChallenges) :=
    (bertrandPrime a.1.fieldBound, a.2.external, a.1.sumcheckDegree,
      (bertrandPrime a.1.fieldBound).size, a.2.challenges)
  have hTranscriptInput : ComputableInPolyTime transcriptInput encInput
      (encProd encUnary (encProd (encList encUnary)
        (encProd encUnary (encProd encUnary (encList encUnary))))) := by
    fun_prop
  let correctInput (j : Fin 3) (a : Succinct3CNFInstance × RoundChallenges) :=
    (bertrandPrime a.1.fieldBound, a.1.labelBits,
      (a.1.addressWires j.val).map fun w => a.2.challenges.getD w 0,
      a.2.directions.getD j.val [])
  have hCorrectInput (j : Fin 3) : ComputableInPolyTime (correctInput j) encInput
      (encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary)))) := by
    dsimp [correctInput]
    have hChallenges : ComputableInPolyTime
        (fun a : Succinct3CNFInstance × RoundChallenges => a.2.challenges)
        encInput (encList encUnary) := by fun_prop
    have hDirections : ComputableInPolyTime
        (fun a : Succinct3CNFInstance × RoundChallenges => a.2.directions)
        encInput (encList (encList encUnary)) := by fun_prop
    have hWires : ComputableInPolyTime
        (fun a : Succinct3CNFInstance × RoundChallenges => a.1.addressWires j.val)
        encInput (encList encNat) :=
      Succinct3CNFInstance.computableInPolyTime_addressWires hX (.const j.val)
    have hLookup : ComputableInPolyTime
        (fun q : List ℕ × ℕ => q.1.getD q.2 0)
        (encProd (encList encUnary) encNat) encUnary :=
      ComputableInPolyTime.listGetD_binary 0 (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    have hPoint := ComputableInPolyTime.mapWith hLookup hChallenges hWires
    have hIndex : ComputableInPolyTime
        (fun _ : Succinct3CNFInstance × RoundChallenges => j.val)
        encInput encUnary := ComputableInPolyTime.const _
    have hDirection := ComputableInPolyTime.listGetDWithInput hDirections hIndex []
    have hLabel := encSuccinct3CNF_labelBits_polyTime hX
    exact hPrime.prod (hLabel.prod (hPoint.prod hDirection))
  obtain ⟨axisBase, hAxisBase⟩ := exists_nonadaptive_checkAxisAt
  obtain ⟨transcriptBase, hTranscriptBase⟩ := exists_nonadaptive_transcript
  obtain ⟨correctBase, hCorrectBase⟩ := exists_nonadaptive_correctAt
  let axisProc := axisBase.preprocess hAxisInput
  let transcriptProc := transcriptBase.preprocess hTranscriptInput
  let correct0 := correctBase.preprocess (hCorrectInput 0)
  let correct1 := correctBase.preprocess (hCorrectInput 1)
  let correct2 := correctBase.preprocess (hCorrectInput 2)
  obtain ⟨P01, hP01⟩ := axisProc.exists_prod transcriptProc
  obtain ⟨P012, hP012⟩ := P01.exists_prod correct0
  obtain ⟨P0123, hP0123⟩ := P012.exists_prod correct1
  obtain ⟨P01234, hP01234⟩ := P0123.exists_prod correct2
  let appendPrime (a : (Succinct3CNFInstance × RoundChallenges) ×
      exists_nonadaptive_fixedRound_phaseOutput) :=
    (a.2, bertrandPrime a.1.1.fieldBound)
  have hAppendPrime : ComputableInPolyTime appendPrime
      (encProd encInput exists_nonadaptive_fixedRound_encPhaseOutput)
      exists_nonadaptive_fixedRound_encBatchOutput := by
    have hInstance : ComputableInPolyTime
        (fun a : (Succinct3CNFInstance × RoundChallenges) ×
          exists_nonadaptive_fixedRound_phaseOutput => a.1.1)
        (encProd encInput exists_nonadaptive_fixedRound_encPhaseOutput) encSuccinct3CNF :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hp := ComputableInPolyTime.unary_bertrandPrime
      (Succinct3CNFInstance.computableInPolyTime_fieldBound.comp hInstance)
    exact (ComputableInPolyTime.snd _ _).prod hp
  obtain ⟨allProc, hAllProc⟩ := P01234.exists_map_with hAppendPrime
  refine ⟨allProc, ?_⟩
  intro x ch π
  let B : Set (List Bool) := {w | π w = true}
  let i : Succinct3CNFInstance × RoundChallenges := (x, ch)
  let output := allProc.run B i
  let o := output.1
  let p := output.2
  have hShape : output =
      (((((axisProc.run B i, transcriptProc.run B i), correct0.run B i),
        correct1.run B i), correct2.run B i), bertrandPrime x.fieldBound) := by
    calc
      output = appendPrime (i, P01234.run B i) := by
        simpa [output] using hAllProc B i
      _ = (((((axisProc.run B i, transcriptProc.run B i), correct0.run B i),
          correct1.run B i), correct2.run B i), bertrandPrime x.fieldBound) := by
        simp [appendPrime, hP01234 B i, hP0123 B i, hP012 B i, hP01 B i, i]
  have hAxisRun : (Prover.ofProof π).run
      (checkAxisAt (bertrandPrime x.fieldBound) ch.axis ch.point) () =
      PMF.pure (axisProc.run B i, ()) := by
    simpa [axisProc, NonadaptiveProc.run_preprocess, axisInput, B, i] using
      hAxisBase π (bertrandPrime x.fieldBound) ch.axis ch.point
  have hTranscriptRun : (Prover.ofProof π).run
      (SumcheckProof.verifyRounds (bertrandPrime x.fieldBound) ch.external
        x.sumcheckDegree (bertrandPrime x.fieldBound).size ch.challenges) () =
      PMF.pure (transcriptProc.run B i, ()) := by
    calc
      _ = PMF.pure (SumcheckProof.transcript π (bertrandPrime x.fieldBound) ch.external
          x.sumcheckDegree (bertrandPrime x.fieldBound).size ch.challenges, ()) :=
        SumcheckProof.run_verifyRounds π (bertrandPrime x.fieldBound) ch.external
          x.sumcheckDegree (bertrandPrime x.fieldBound).size ch.challenges
      _ = PMF.pure (transcriptProc.run B i, ()) := by
        congr 1
        symm
        simpa [transcriptProc, NonadaptiveProc.run_preprocess, transcriptInput, B, i] using
          hTranscriptBase π (bertrandPrime x.fieldBound) ch.external x.sumcheckDegree
            (bertrandPrime x.fieldBound).size ch.challenges
  have hCorrectRun (j : Fin 3) :
      (Prover.ofProof π).run (correctAt (bertrandPrime x.fieldBound) x.labelBits
        ((x.addressWires j.val).map fun w => ch.challenges.getD w 0)
        (ch.directions.getD j.val [])) () =
      PMF.pure ((![correct0.run B i, correct1.run B i, correct2.run B i] j), ()) := by
    fin_cases j
    · simpa [correct0, NonadaptiveProc.run_preprocess, correctInput, B, i] using
        hCorrectBase π (bertrandPrime x.fieldBound) x.labelBits
          ((x.addressWires 0).map fun w => ch.challenges.getD w 0) (ch.directions.getD 0 [])
    · simpa [correct1, NonadaptiveProc.run_preprocess, correctInput, B, i] using
        hCorrectBase π (bertrandPrime x.fieldBound) x.labelBits
          ((x.addressWires 1).map fun w => ch.challenges.getD w 0) (ch.directions.getD 1 [])
    · simpa [correct2, NonadaptiveProc.run_preprocess, correctInput, B, i] using
        hCorrectBase π (bertrandPrime x.fieldBound) x.labelBits
          ((x.addressWires 2).map fun w => ch.challenges.getD w 0) (ch.directions.getD 2 [])
  constructor
  · simpa [output, o, i, B, hShape] using hAxisRun
  constructor
  · simpa [output, o, i, B, hShape] using hTranscriptRun
  constructor
  · simpa [output, o, i, B, hShape] using hCorrectRun 0
  constructor
  · simpa [output, o, i, B, hShape] using hCorrectRun 1
  constructor
  · simpa [output, o, i, B, hShape] using hCorrectRun 2
  · change output.2 = bertrandPrime x.fieldBound
    change (allProc.run B i).2 = bertrandPrime x.fieldBound
    rw [hAllProc B i]

/-- Against a static proof, the round with the drawn values given is a nonadaptive procedure on
the instance and the drawn values: the addresses of the axis test, of the rows of the sumcheck and
of the local corrections depend on the instance and on the drawn values only. -/
theorem exists_nonadaptive_fixedRound :
    ∃ P : NonadaptiveProc (encProd encSuccinct3CNF encRoundChallenges) encBool,
      ∀ (x : Succinct3CNFInstance) (ch : RoundChallenges) (π : List Bool → Bool),
        (Prover.ofProof (Operation := Unit) π).run (fixedRound x ch) () =
          PMF.pure (P.run {w | π w = true} (x, ch), ()) := by
  classical
  obtain ⟨allProc, hbatch⟩ := exists_nonadaptive_fixedRound_batchPhases
  let combine : ((Succinct3CNFInstance × RoundChallenges) ×
      exists_nonadaptive_fixedRound_batchOutput) → Bool := fun a =>
    let x := a.1.1
    let ch := a.1.2
    let o := a.2.1
    let p := a.2.2
    if x.valid && decide (0 < x.labelBits) then
      if o.1.1.1.1 then
        let t := o.1.1.1.2
        if t.ok then
          checkConstraintClaim p x.clauseBits x.code.1
            ch.external ch.challenges x.signWires t.claim ![o.1.1.2, o.1.2, o.2]
        else false
      else false
    else false
  let encCheckInput := encProd (encProd encSuccinct3CNF encRoundChallenges)
    exists_nonadaptive_fixedRound_encBatchOutput
  have hInputI : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1)
      encCheckInput (encProd encSuccinct3CNF encRoundChallenges) :=
    ComputableInPolyTime.fst _ _
  have hInputX : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1.1)
      encCheckInput encSuccinct3CNF :=
    (ComputableInPolyTime.fst _ _).comp hInputI
  have hcheckP : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.2.2)
      encCheckInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcheckQ : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1.1.clauseBits)
      encCheckInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (encSuccinct3CNF_clauseBits_polyTime hInputX)
  have hcheckGates : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1.1.code.1)
      encCheckInput (encList Circuits.Boolean.encGate) := by
    fun_prop
  have hcheckR : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1.2.external)
      encCheckInput (encList encNat) := by
    exact (by fun_prop : ComputableInPolyTime (fun a : _ => a.1.2.external)
      (encProd (encProd encSuccinct3CNF encRoundChallenges)
        exists_nonadaptive_fixedRound_encBatchOutput) (encList encUnary)).reencodeList
      ComputableInPolyTime.unary_to_binary
  have hcheckZ : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1.2.challenges)
      encCheckInput (encList encNat) := by
    exact (by fun_prop : ComputableInPolyTime (fun a : _ => a.1.2.challenges)
      (encProd (encProd encSuccinct3CNF encRoundChallenges)
        exists_nonadaptive_fixedRound_encBatchOutput) (encList encUnary)).reencodeList
      ComputableInPolyTime.unary_to_binary
  have hcheckSigns : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.1.1.signWires)
      encCheckInput (encList encNat) := by
    fun_prop
  have hstate : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.2.1.1.1.1.2)
      encCheckInput Interactive.Sumcheck.encWordState := by fun_prop
  have hcheckStateClaim := Cslib.Interactive.Sumcheck.encWordState_claim_polyTime hstate
  have hcheckStateOK := Cslib.Interactive.Sumcheck.encWordState_ok_polyTime hstate
  have hcheckClaim : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => a.2.1.1.1.1.2.claim)
      encCheckInput encNat := hcheckStateClaim
  let vals : ((Succinct3CNFInstance × RoundChallenges) ×
      exists_nonadaptive_fixedRound_batchOutput) → Fin 3 → Option ℕ :=
    fun a => ![a.2.1.1.1.2, a.2.1.1.2, a.2.1.2]
  have hcheckVals : ∀ j : Fin 3, ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput => vals a j)
      encCheckInput (encOption encUnary) := by
    intro j
    fin_cases j <;> dsimp [vals] <;> fun_prop
  have hcheck : ComputableInPolyTime
      (fun a : (Succinct3CNFInstance × RoundChallenges) ×
        exists_nonadaptive_fixedRound_batchOutput =>
        checkConstraintClaim a.2.2 a.1.1.clauseBits
          a.1.1.code.1 a.1.2.external a.1.2.challenges a.1.1.signWires
          a.2.1.1.1.1.2.claim (vals a))
      encCheckInput encBool :=
    exists_nonadaptive_fixedRound_checkConstraintClaim_polyTime hcheckP hcheckQ
      hcheckGates hcheckR hcheckZ hcheckSigns hcheckClaim hcheckVals
  have hcombine : ComputableInPolyTime combine
      (encProd (encProd encSuccinct3CNF encRoundChallenges)
        exists_nonadaptive_fixedRound_encBatchOutput) encBool := by
    dsimp [combine, vals]
    fun_prop
  obtain ⟨P, hP⟩ := allProc.exists_map_with hcombine
  refine ⟨P, ?_⟩
  intro x ch π
  let B : Set (List Bool) := {w | π w = true}
  let inp : Succinct3CNFInstance × RoundChallenges := (x, ch)
  let output := allProc.run {w | π w = true} (x, ch)
  let o := output.1
  let p := output.2
  have hphase := hbatch x ch π
  rcases hphase with ⟨hAxisRun, hTranscriptRun, hCorrect0, hCorrect1, hCorrect2, hPrime⟩
  have hPrimeOut : p = bertrandPrime x.fieldBound := by simpa only [output] using hPrime
  have hCorrect (j : Fin 3) :
      (Prover.ofProof π).run (correctAt (bertrandPrime x.fieldBound) x.labelBits
        ((x.addressWires j.val).map fun w => ch.challenges.getD w 0)
        (ch.directions.getD j.val [])) () = PMF.pure (![o.1.1.2, o.1.2, o.2] j, ()) := by
    fin_cases j
    · simpa using hCorrect0
    · simpa using hCorrect1
    · simpa using hCorrect2
  have hCorrectRun (j : Fin 3) (s : Unit) :
      (Prover.ofProof π).run (correctAt (bertrandPrime x.fieldBound) x.labelBits
        ((x.addressWires j.val).map fun w => ch.challenges.getD w 0)
        (ch.directions.getD j.val [])) s = PMF.pure (![o.1.1.2, o.1.2, o.2] j, s) := by
    cases s
    exact hCorrect j
  have hAxisRun' : (Prover.ofProof π).run
      (checkAxisAt (bertrandPrime x.fieldBound) ch.axis ch.point) () =
      PMF.pure (o.1.1.1.1, ()) := by simpa only [output, o] using hAxisRun
  have hTranscriptRun' : (Prover.ofProof π).run
      (SumcheckProof.verifyRounds (bertrandPrime x.fieldBound) ch.external
        x.sumcheckDegree (bertrandPrime x.fieldBound).size ch.challenges) () =
      PMF.pure (o.1.1.1.2, ()) := by simpa only [output, o] using hTranscriptRun
  have hterminal (claim : ℕ) :
      (Prover.ofProof π).run
        (verifyConstraint (bertrandPrime x.fieldBound) x.clauseBits x.code.1
          ch.external ch.challenges x.signWires claim fun j =>
            correctAt (bertrandPrime x.fieldBound) x.labelBits
              ((x.addressWires j.val).map fun w => ch.challenges.getD w 0)
              (ch.directions.getD j.val [])) () =
        PMF.pure (checkConstraintClaim (bertrandPrime x.fieldBound) x.clauseBits x.code.1
          ch.external ch.challenges x.signWires claim ![o.1.1.2, o.1.2, o.2], ()) := by
    simp only [verifyConstraint, Prover.run_bind, Prover.run_map, hCorrectRun,
      _root_.PMF.pure_bind, _root_.PMF.pure_map]
    congr 1
  have hrun : (Prover.ofProof π).run (fixedRound x ch) () =
      PMF.pure (combine (inp, output), ()) := by
    by_cases hg : (x.valid && decide (0 < x.labelBits)) = true
    · simp only [fixedRound, hg, ↓reduceIte, Prover.run_bind, hAxisRun',
        _root_.PMF.pure_bind]
      by_cases ha : o.1.1.1.1 = true
      · simp only [ha, ↓reduceIte, Prover.run_bind, hTranscriptRun',
          _root_.PMF.pure_bind]
        by_cases ht : o.1.1.1.2.ok = true
        · simp only [ht, ↓reduceIte, hterminal]
          simp [combine, inp, output, o, p, hg, ha, ht, hPrimeOut]
        · simp [combine, inp, output, o, hg, ha, ht]
      · simp [combine, inp, output, o, hg, ha]
    · simp [fixedRound, combine, inp, output, hg]
  rw [hP B inp]
  simpa only [B, inp] using hrun

/-- The axis test of the round draws its challenge (an axis below `n` and a point of `n` residues
below `p`) first and then runs the deterministic check `checkAxisAt`. This is the definition of
`axisRound` with its sampler written out; it is stated here because this file sees the bodies of
the definitions of the axis test. -/
theorem axisRound_eq_sample_bind_checkAxisAt (n p precision : ℕ) :
    axisRound n p precision = (do
      let challenge ← ProbOracleComp.sample (do
        let i ← OracleComp.replicate 1
          (ProbComp.sampleModIndex (1 + n.size + precision) n)
        Prod.mk (i.headD 0) <$> OracleComp.replicate n
          (ProbComp.sampleModIndex (n.size + p.size + precision) p))
      checkAxisAt p challenge.1 challenge.2) := by
  unfold axisRound sampleAxisChallenge
  rfl

end MIP

end Cslib.Complexity
