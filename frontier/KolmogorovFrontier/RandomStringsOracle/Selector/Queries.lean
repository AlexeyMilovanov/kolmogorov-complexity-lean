/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse

/-!
# Relabelled queries and oracle programs of nonadaptive procedures

Two general facts about nonadaptive procedures: the queries may be relabelled by a
polynomial-time map, with a polynomial-time guard that answers `false` without asking; and a
nonadaptive procedure is one polynomial-time oracle program, the same for every oracle.

## Main results

* `Cslib.Complexity.NonadaptiveProc.exists_relabel`: relabelled and guarded queries.
* `Cslib.Complexity.NonadaptiveProc.exists_program`: the procedure as one oracle program.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {I O : Type} {encI : I ↪ List Bool} {encO : O ↪ List Bool}

/-- Relabelled queries: replacing every query `y` on the input `i` by the word `f (i, y)` when
`g (i, y)` holds, and by the answer `false` otherwise, gives a nonadaptive procedure, for maps `f`
and `g` computable in polynomial time. -/
theorem NonadaptiveProc.exists_relabel (P : NonadaptiveProc encI encO)
    {f : I × List Bool → List Bool} {g : I × List Bool → Bool}
    (hf : ComputableInPolyTime f (encProd encI encBits) encBits)
    (hg : ComputableInPolyTime g (encProd encI encBits) encBool) :
    ∃ P' : NonadaptiveProc encI encO, ∀ (B : Set (List Bool)) (i : I),
      P'.run B i = P.run {y | g (i, y) = true ∧ f (i, y) ∈ B} i := by
  classical
  let q : I × ℕ → List Bool := fun p => f (p.1, P.query p)
  let c : I × List Bool → O := fun p => P.combine (p.1,
    (List.range (P.count p.1)).map fun j =>
      g (p.1, P.query (p.1, j)) && p.2.getD j false)
  have hq : ComputableInPolyTime q (encProd encI encUnary) encBits := by
    exact hf.comp ((ComputableInPolyTime.fst encI encUnary).prod P.query_polyTime)
  have hc : ComputableInPolyTime c (encProd encI encBits) encO := by
    unfold c
    apply P.combine_polyTime.comp
    apply (ComputableInPolyTime.fst encI encBits).prod
    apply ComputableInPolyTime.listToBits.comp
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (P.count_polyTime.comp (ComputableInPolyTime.fst encI encBits)))
    have hI : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ => p.1.1)
        (encProd (encProd encI encBits) encUnary) encI :=
      (ComputableInPolyTime.fst encI encBits).comp
        (ComputableInPolyTime.fst (encProd encI encBits) encUnary)
    have hindex : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ => p.2)
        (encProd (encProd encI encBits) encUnary) encUnary :=
      ComputableInPolyTime.snd (encProd encI encBits) encUnary
    have hquery : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ => P.query (p.1.1, p.2))
        (encProd (encProd encI encBits) encUnary) encBits := by
      exact P.query_polyTime.comp (hI.prod hindex)
    have hguard : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ => g (p.1.1, P.query (p.1.1, p.2)))
        (encProd (encProd encI encBits) encUnary) encBool := by
      exact hg.comp (hI.prod hquery)
    have hanswers : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ => p.1.2)
        (encProd (encProd encI encBits) encUnary) encBits :=
      (ComputableInPolyTime.snd encI encBits).comp
        (ComputableInPolyTime.fst (encProd encI encBits) encUnary)
    have hanswer : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ => p.1.2.getD p.2 false)
        (encProd (encProd encI encBits) encUnary) encBool :=
      ComputableInPolyTime.listGetD_binary (encA := encBool) (encL := encBits)
        false hanswers (ComputableInPolyTime.unary_to_binary.comp hindex)
    exact ComputableInPolyTime.bool_and.comp (hguard.prod hanswer)
  let P' : NonadaptiveProc encI encO :=
    { count := P.count
      query := q
      combine := c
      count_polyTime := P.count_polyTime
      query_polyTime := hq
      combine_polyTime := hc }
  refine ⟨P', ?_⟩
  intro B i
  let S : Set (List Bool) := {y | g (i, y) = true ∧ f (i, y) ∈ B}
  have hget (j : ℕ) (hj : j < P.count i) :
      (truthTableAnswers (q ⁻¹' B) P.count i).getD j false = decide (q (i, j) ∈ B) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [length_truthTableAnswers] using hj)]
    simp [truthTableAnswers]
  have hanswers :
      (List.range (P.count i)).map (fun j =>
        g (i, P.query (i, j)) && (truthTableAnswers (q ⁻¹' B) P.count i).getD j false) =
      truthTableAnswers (P.query ⁻¹' S) P.count i := by
    rw [truthTableAnswers_eq_map_range (P.query ⁻¹' S) P.count i]
    refine List.map_congr_left fun j hj => ?_
    rw [hget j (List.mem_range.mp hj)]
    simp [q, S]
  change P.combine (i, (List.range (P.count i)).map (fun j =>
      g (i, P.query (i, j)) &&
        (truthTableAnswers (q ⁻¹' B) P.count i).getD j false)) =
    P.combine (i, truthTableAnswers (P.query ⁻¹' S) P.count i)
  exact congrArg (fun answers => P.combine (i, answers)) hanswers

/-- A nonadaptive procedure is one deterministic polynomial-time oracle program for all oracles:
the program computes the queries, asks them and applies the combiner to the answers. -/
theorem NonadaptiveProc.exists_program (P : NonadaptiveProc encI encO) :
    ∃ program : I → WordQueryComp Unit O,
      IsOraclePPTOn encI encO (fun i => OracleComp.interpret ProbOracleComp.query (program i)) ∧
      ∀ (B : Set (List Bool)) (i : I),
        OracleComp.interpret (m := Id) (languageOracle B) (program i) = P.run B i := by
  classical
  let queryProgram : I → ℕ → WordQueryComp Unit Bool := fun i j =>
    (fun reply => reply.headD false) <$> (List.take 1 <$>
      OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), P.query (i, j)))
  let queries : I → List ℕ := fun i => List.range (P.count i)
  let batch : I → WordQueryComp Unit (List Bool) := fun i => (queries i).mapM (queryProgram i)
  let program : I → WordQueryComp Unit O := fun i =>
    (fun answers => P.combine (i, answers)) <$> batch i
  have hqueries : ComputableInPolyTime queries encI (encList encUnary) := by
    exact ComputableInPolyTime.range.comp P.count_polyTime
  have hquery : IsOraclePPTOn (encProd encI encUnary) encBool
      (Function.uncurry fun i j => OracleComp.interpret ProbOracleComp.query
        (queryProgram i j)) := by
    change IsOraclePPTOn (encProd encI encUnary) encBool (fun p =>
      (fun reply : List Bool => reply.headD false) <$>
        (List.take 1 <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), P.query p)))
    exact (IsOraclePPTOn.query_take (op := ()) P.query_polyTime
      (ComputableInPolyTime.const 1)).map
        (ComputableInPolyTime.headD (encA := encBool) false)
  have htraverse : IsOraclePPTOn encI (encList encBool)
      (fun i => (queries i).mapM fun j =>
        OracleComp.interpret ProbOracleComp.query (queryProgram i j)) := by
    refine IsOraclePPTOn.mapM_with_of_bounded_output (output := encBool) 0 hqueries
      (program := fun i j => OracleComp.interpret ProbOracleComp.query (queryProgram i j))
      ?_ (ComputableInPolyTime.const 1) ?_
    · simpa only [Function.uncurry] using hquery
    · intro i j b hb
      simp [encBool_apply]
  have hconverted := htraverse.map (Turing.MultiTapeTM.bits_encList_polyTime encBool).2
  have hbatch : IsOraclePPTOn encI encBits
      (fun i => OracleComp.interpret ProbOracleComp.query (batch i)) := by
    apply hconverted.congr
    intro i State oracle s
    have hcommute (xs : List ℕ) :
        OracleComp.interpret ProbOracleComp.query (xs.mapM (queryProgram i)) =
          xs.mapM fun j => OracleComp.interpret ProbOracleComp.query (queryProgram i j) := by
      induction xs with
      | nil => simp only [List.mapM_nil, OracleComp.interpret_pure]
      | cons j xs ih =>
        simp only [List.mapM_cons, OracleComp.interpret_bind, ih,
          OracleComp.interpret_pure]
    rw [← hcommute (queries i)]
    rw [ProbOracleComp.runWith_map]
    have hmap : Prod.map (fun word : List Bool => word) (id : State → State) =
        (id : List Bool × State → List Bool × State) := by
      funext pair
      cases pair
      rfl
    rw [hmap, PMF.map_id]
  have hprogram : IsOraclePPTOn encI encO
      (fun i => OracleComp.interpret ProbOracleComp.query (program i)) := by
    simpa only [program, OracleComp.interpret_map] using
      hbatch.map_with (f := fun i answers => P.combine (i, answers)) P.combine_polyTime
  refine ⟨program, ?_, ?_⟩
  · simpa only [program, batch] using hprogram
  · intro B i
    have hqueryRun (j : ℕ) :
        OracleComp.interpret (m := Id) (languageOracle B) (queryProgram i j) =
          decide (P.query (i, j) ∈ B) := by
      simp only [List.headD, Functor.map_map, OracleComp.interpret_map,
        OracleComp.interpret_query, languageOracle_apply, queryProgram]
      rfl
    have hmapRun (xs : List ℕ) :
        OracleComp.interpret (m := Id) (languageOracle B)
            (xs.mapM (queryProgram i)) =
          xs.map fun j => decide (P.query (i, j) ∈ B) := by
      induction xs with
      | nil => rfl
      | cons j xs ih =>
        simp only [List.mapM_cons, OracleComp.interpret_bind, hqueryRun, ih,
          OracleComp.interpret_pure, List.map_cons]
        rfl
    simp only [program, OracleComp.interpret_map, batch, queries, NonadaptiveProc.run]
    rw [hmapRun]
    rw [truthTableAnswers_eq_map_range]
    rfl

end Cslib.Complexity
