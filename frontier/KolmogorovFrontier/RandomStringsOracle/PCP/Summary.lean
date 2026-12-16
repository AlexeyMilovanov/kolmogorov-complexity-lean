/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.PCP.Base

/-!
# A nonadaptive proof system for succinct satisfiability with a computable honest proof

The proof system of `KolmogorovFrontier.RandomStringsOracle.PCP.Defs` exists: a base proof
system, an honest proof found by exhaustive search, packing and amplification (Hirahara,
ECCC TR20-050, Lemma 6.4).

## Main results

* `Cslib.Complexity.MIP.exists_oraclePCP`: there is a computable `g` with such a proof system.
-/

public section

namespace Cslib.Complexity.MIP

/-- **Chapter 6, plain form (TR20-050 Lemma 6.4).** There is a computable function that is the
honest proof of a nonadaptive proof system for succinct 3-satisfiability. -/
theorem exists_oraclePCP : ∃ g : List Bool → Bool, Computable g ∧ Nonempty (OraclePCP g) := by
  obtain ⟨V⟩ := exists_basePCP
  obtain ⟨h, hh, hV⟩ := exists_computable_baseProof V
  obtain ⟨P⟩ := exists_packing V.addressBound
  exact ⟨packedProof P h, computable_packedProof P hh, V.exists_oraclePCP P hV⟩

end Cslib.Complexity.MIP
