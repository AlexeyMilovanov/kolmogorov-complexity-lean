/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Selector.Pairs

/-!
# The selector exists

There is a computable function with a selector in the sense of
`KolmogorovFrontier.RandomStringsOracle.Selector.Defs` (Hirahara, *Identifying an honest `EXP^NP`
oracle among many*, CCC 2015; ECCC TR20-050, Lemma 6.2 and footnote 11).

## Main results

* `Cslib.Complexity.MIP.exists_selector`: there is a computable `g` with a selector.
-/

public section

namespace Cslib.Complexity.MIP

/-- **Chapters 6 and 7 (CCC 2015 selector; TR20-050 Lemma 6.2).** There is a computable function
with a selector. -/
theorem exists_selector : ∃ g : List Bool → Bool, Computable g ∧ Nonempty (Selector g) := by
  obtain ⟨g, hg, ⟨P⟩⟩ := exists_pairSelector
  exact ⟨g, hg, P.exists_selector⟩

end Cslib.Complexity.MIP
