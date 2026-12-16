/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Core
public import Mathlib.Tactic.NormNum

/-!
# Elementary semantic invariants

These lemmas verify basic properties of the finite-coin probability and budget
interfaces. They do not establish universality, efficient simulation, coding,
or any implication of the HN theorem.
-/

public section

namespace HiraharaNanashima

/-- The finite uniform coin probability is nonnegative. -/
theorem coinProbability_nonneg (n : ℕ) (event : Bits n → Prop) :
    0 ≤ coinProbability n event := by
  classical
  unfold coinProbability
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro coins _
    split <;> norm_num
  · exact Nat.cast_nonneg _

/-- The finite uniform coin probability is at most one. -/
theorem coinProbability_le_one (n : ℕ) (event : Bits n → Prop) :
    coinProbability n event ≤ 1 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card (Bits n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold coinProbability
  apply (div_le_iff₀ hcard).2
  have hsum :
      (∑ coins : Bits n, if event coins then (1 : ℝ) else 0) ≤
        (Fintype.card (Bits n) : ℝ) := by
    calc
      _ ≤ ∑ _ : Bits n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro coins _
        split <;> norm_num
      _ = _ := by simp
  simpa only [one_mul] using hsum

/-- Observed exact-output mass is a nonnegative probability. -/
theorem qMass_nonneg (U : MachineInterface) (time : ℕ) (x advice : Word) :
    0 ≤ qMass U time x advice :=
  coinProbability_nonneg _ _

/-- Observed exact-output mass cannot exceed one. -/
theorem qMass_le_one (U : MachineInterface) (time : ℕ) (x advice : Word) :
    qMass U time x advice ≤ 1 :=
  coinProbability_le_one _ _

/-- Every finite logarithmic budget requires positive observed output mass. -/
theorem QBudget.mass_pos {U : MachineInterface} {time : ℕ} {x advice : Word}
    {budget : ℝ} (h : QBudget U time x advice budget) :
    0 < qMass U time x advice :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h

/-- A probability at most one cannot have a negative logarithmic budget. -/
theorem QBudget.nonneg {U : MachineInterface} {time : ℕ} {x advice : Word}
    {budget : ℝ} (h : QBudget U time x advice budget) : 0 ≤ budget := by
  by_contra hnegative
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (-budget) :=
    Real.one_lt_rpow (by norm_num) (neg_pos.mpr (lt_of_not_ge hnegative))
  exact (not_lt_of_ge (le_trans h (qMass_le_one U time x advice))) hpow

end HiraharaNanashima
