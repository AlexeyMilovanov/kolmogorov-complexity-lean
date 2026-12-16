/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Main.BPP_P
public import KolmogorovFrontier.RandomStringsOracle.Main.EXPNP_BPP

/-!
# `EXP^NP ⊆ P^{R_K}`

## Main results

* `Cslib.Complexity.EXPNP_subset_PWithOracle_randomStrings`.
-/

public section

namespace Cslib.Complexity

open Cslib.Kolmogorov

/-- **A3, second part.** For every optimal prefix-free description method `U`:
`EXP^NP ⊆ P^{R_K}`. -/
theorem EXPNP_subset_PWithOracle_randomStrings {U : DescriptionMethod (List Bool)}
    (hU : IsOptimalPrefix U) {α : Type} (enc : α ↪ List Bool) :
    EXPNP enc ⊆ PWithOracle (randomStrings U) enc :=
  (EXPNP_subset_BPPWithOracle_randomStrings hU enc).trans
    (BPPWithOracle_randomStrings_subset_PWithOracle hU enc)

end Cslib.Complexity
