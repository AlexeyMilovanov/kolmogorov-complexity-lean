/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive

/-!
# Substituting a nonadaptive procedure for an oracle

If a Boolean function is polynomial time relative to an oracle `B₁`, and `B₁` is decided by a
nonadaptive procedure with oracle `D` (after a polynomial-time translation of the query word into
an input of the procedure), then the function is polynomial time relative to `D`. The oracle `B₁`
is one fixed language: every parameter of the simulated procedure is read off the query word.

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.of_nonadaptive`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α J : Type}

/-- Node 2.5 (substitution). A Boolean function that is polynomial time relative to `B₁` is
polynomial time relative to `D`, if `B₁` is decided by a nonadaptive procedure with oracle `D`
through a polynomial-time map `g` of query words. -/
theorem ComputableInPolyTimeWithOracle.of_nonadaptive {D B₁ : Set (List Bool)} {f : α → Bool}
    {encA : α ↪ List Bool} (hf : ComputableInPolyTimeWithOracle B₁ f encA encBool)
    {encJ : J ↪ List Bool} (P : NonadaptiveProc encJ encBool) {g : List Bool → J}
    (hg : ComputableInPolyTime g encBits encJ)
    (hB : ∀ y, y ∈ B₁ ↔ P.run D (g y) = true) :
    ComputableInPolyTimeWithOracle D f encA encBool := by
  have hB₁ : B₁ ∈ PWithOracle D encBits := by
    refine ⟨(P.preprocess hg).run D,
      (P.preprocess hg).computableInPolyTimeWithOracle_run D, ?_⟩
    intro y
    rw [NonadaptiveProc.run_preprocess]
    exact hB y
  exact ComputableInPolyTimeWithOracle.of_mem_PWithOracle hB₁ hf

end Cslib.Complexity
