/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive

/-!
# Composition with an oracle that depends on the input

A nonadaptive procedure `P` whose oracle on the input `i` is the language decided by a Boolean
nonadaptive procedure `Q` on the pairs `(i, y)` is again a nonadaptive procedure: it asks, for
every query `y` of `P` on `i`, all queries of `Q` on `(i, y)`, and combines the answers in two
rounds. Unlike `Cslib.Complexity.NonadaptiveProc.exists_comp`, the inner language may depend on
the input of the outer procedure; this is what the chain of reconstruction procedures needs,
where the inner key is a part of the outer input.

## Main results

* `Cslib.Complexity.NonadaptiveProc.exists_comp_with`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Composition with an input-dependent oracle: for a nonadaptive procedure `P` and a Boolean
nonadaptive procedure `Q` on pairs of an input of `P` and a word, one nonadaptive procedure runs
`P` on `i` with the oracle `{y | Q.run B (i, y) = true}`. -/
theorem NonadaptiveProc.exists_comp_with {I O : Type} {encI : I ↪ List Bool}
    {encO : O ↪ List Bool} (P : NonadaptiveProc encI encO)
    (Q : NonadaptiveProc (encProd encI encBits) encBool) :
    ∃ P' : NonadaptiveProc encI encO, ∀ (B : Set (List Bool)) (i : I),
      P'.run B i = P.run {y | Q.run B (i, y) = true} i := by
  classical
  let queries : I → List (List Bool) := fun i =>
    (List.range (P.count i)).map fun j => P.query (i, j)
  have hqueries : ComputableInPolyTime queries encI (encList encBits) := by
    dsimp [queries]
    exact ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp P.count_polyTime) P.query_polyTime
  obtain ⟨R, hR⟩ := NonadaptiveProc.exists_map_list_bool (list := queries) hqueries Q
  obtain ⟨P', hP'⟩ := NonadaptiveProc.exists_map_with (P := R) (f := P.combine)
    P.combine_polyTime
  refine ⟨P', ?_⟩
  intro B i
  rw [hP' B i, hR B i]
  apply congrArg (fun answers => P.combine (i, answers))
  rw [truthTableAnswers_eq_map_range]
  simp only [queries, List.map_map, Function.comp_def]
  refine List.map_congr_left fun j _ => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

end Cslib.Complexity
