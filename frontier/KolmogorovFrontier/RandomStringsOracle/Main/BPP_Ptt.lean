/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP.TruthTableDerandomization
public import KolmogorovFrontier.RandomStringsOracle.Circuits.LowerBound

/-!
# `BPP ⊆ P_tt^{R_K}`

Every problem in `BPP` is polynomial-time truth-table reducible to the set of random strings of
prefix-free Kolmogorov complexity (Buhrman, Fortnow, Koucký and Loff, *Derandomizing from random
strings*, Corollary 7).

## Main results

* `Cslib.Complexity.BPP_polyTimeTruthTableReducible_randomStrings`.
-/

public section

namespace Cslib.Complexity

open Cslib.Kolmogorov Turing.MultiTapeTM

/-- **A4** (BFKL, Corollary 7). For every optimal prefix-free description method `U`, every problem
in `BPP` is polynomial-time truth-table reducible to the set of `K_U`-random strings. -/
theorem BPP_polyTimeTruthTableReducible_randomStrings {U : DescriptionMethod (List Bool)}
    (hU : IsOptimalPrefix U) {α : Type} (enc : α ↪ List Bool) {A : Set α} (hA : A ∈ BPP enc) :
    PolyTimeTruthTableReducible enc encBits A (randomStrings U) :=
  BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard (by norm_num)
    hU.eventually_two_pow_le_complexity_randomStrings enc hA

end Cslib.Complexity
