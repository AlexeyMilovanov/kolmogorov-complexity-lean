/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Data.BitString.WordsOfLength

/-!
# Randomized average-case complexity classes

Ensembles obtained by normalizing a positive weight function on each length, and the randomized
distributional classes of Bogdanov and Trevisan: `HeurBPP` and `AvgBPP` (heuristic and errorless
schemes with an error parameter `k`), and `HeurDeltaBPP δ` and `AvgDeltaBPP δ` (heuristic and
errorless algorithms with error bound `δ`). Success probabilities over coin strings are stated as
integer inequalities between coin counts.

## Main definitions

* `Cslib.Complexity.Ensemble.ofWeight`: the length-conditioned ensemble of a weight function.
* `Cslib.Complexity.encScheme`, `Cslib.Complexity.CoinFractionGE`,
  `Cslib.Complexity.CoinFractionLE`.
* `Cslib.Complexity.DistProblem.IsRandHeuristicScheme`,
  `Cslib.Complexity.DistProblem.IsRandErrorlessScheme`,
  `Cslib.Complexity.DistProblem.IsRandHeuristicAlgorithm`,
  `Cslib.Complexity.DistProblem.IsRandErrorlessAlgorithm`.
* `Cslib.Complexity.HeurBPP`, `Cslib.Complexity.AvgBPP`, `Cslib.Complexity.HeurDeltaBPP`,
  `Cslib.Complexity.AvgDeltaBPP`.

## Main results

* `Cslib.Complexity.Ensemble.ofWeight_dist_apply`: point masses of `Ensemble.ofWeight`.
* `Cslib.Complexity.coinFractionGE_iff_coinFractionLE_not`: complementary coin fractions.

## References

* A. Bogdanov, L. Trevisan, *Average-case complexity*, Found. Trends TCS 2(1), 2006,
  Definitions 12–15.
-/

@[expose] public section

namespace Cslib.Complexity

open scoped ENNReal

/-- The total weight of the words of length `n` is nonzero for a positive weight. -/
theorem Ensemble.tsum_lengthWeight_ne_zero (w : List Bool → ℝ≥0∞) (hpos : ∀ x, w x ≠ 0)
    (n : ℕ) : (∑' y : List Bool, if y.length = n then w y else 0) ≠ 0 := by
  apply ne_of_gt
  have hle : w (List.replicate n false) ≤
      ∑' y : List Bool, if y.length = n then w y else 0 := by
    calc
      w (List.replicate n false) =
          (if (List.replicate n false).length = n then w (List.replicate n false) else 0) := by
        simp
      _ ≤ ∑' y : List Bool, if y.length = n then w y else 0 :=
        le_tsum (fun y : List Bool => if y.length = n then w y else 0) _
  exact (pos_iff_ne_zero.mpr (hpos _)).trans_le hle

/-- The total weight of the words of length `n` is finite for a finite weight. -/
theorem Ensemble.tsum_lengthWeight_ne_top (w : List Bool → ℝ≥0∞) (hfin : ∀ x, w x ≠ ⊤)
    (n : ℕ) : (∑' y : List Bool, if y.length = n then w y else 0) ≠ ⊤ := by
  rw [tsum_eq_sum (s := Cslib.BitString.wordsOfLength n) (fun y hy => by
    have hlen : y.length ≠ n := by
      simpa only [Cslib.BitString.mem_wordsOfLength] using hy
    simp [hlen])]
  apply ENNReal.sum_ne_top.mpr
  intro y hy
  have hlen : y.length = n := by
    simpa only [Cslib.BitString.mem_wordsOfLength] using hy
  simpa [hlen] using hfin y

/-- The ensemble whose distribution on length `n` is the weight `w` normalized on the words of
length `n`. -/
noncomputable def Ensemble.ofWeight (w : List Bool → ℝ≥0∞)
    (hpos : ∀ x, w x ≠ 0) (hfin : ∀ x, w x ≠ ⊤) : Ensemble where
  dist n := PMF.normalize (fun y => if y.length = n then w y else 0)
    (Ensemble.tsum_lengthWeight_ne_zero w hpos n) (Ensemble.tsum_lengthWeight_ne_top w hfin n)
  length_eq n x hx := by
    rw [PMF.mem_support_iff, PMF.normalize_apply] at hx
    by_contra h
    simp [h] at hx

/-- The probability of `x` under `Ensemble.ofWeight w` at its length is `w x` divided by the total
weight of the words of length `|x|`. -/
theorem Ensemble.ofWeight_dist_apply (w : List Bool → ℝ≥0∞)
    (hpos : ∀ x, w x ≠ 0) (hfin : ∀ x, w x ≠ ⊤) (x : List Bool) :
    (Ensemble.ofWeight w hpos hfin).dist x.length x =
      w x / ∑ y ∈ Cslib.BitString.wordsOfLength x.length, w y := by
  simp only [Ensemble.ofWeight, PMF.normalize_apply, div_eq_mul_inv]
  rw [tsum_eq_sum (s := Cslib.BitString.wordsOfLength x.length)]
  · have hsum :
        (∑ y ∈ Cslib.BitString.wordsOfLength x.length,
          if y.length = x.length then w y else 0) =
        ∑ y ∈ Cslib.BitString.wordsOfLength x.length, w y := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      simp [Cslib.BitString.mem_wordsOfLength.mp hy]
    rw [hsum]
    simp
  · intro y hy
    by_cases h : y.length = x.length
    · exact (hy (Cslib.BitString.mem_wordsOfLength.mpr h)).elim
    · simp [h]

/-- The encoding of the input of a scheme: a string and an error parameter in unary. -/
abbrev encScheme : List Bool × ℕ ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary

/-- At least a `num / den` fraction of the coin strings of length `p (|enc a|)` make the output of
`V` on `a` satisfy `P`. -/
abbrev CoinFractionGE {α β : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → β) (a : α) (P : β → Prop) [DecidablePred P] (num den : ℕ) : Prop :=
  num * 2 ^ p.eval (enc a).length ≤
    den * (Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
      P (V (a, List.ofFn r))).card

/-- At most a `num / den` fraction of the coin strings of length `p (|enc a|)` make the output of
`V` on `a` satisfy `P`. -/
abbrev CoinFractionLE {α β : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → β) (a : α) (P : β → Prop) [DecidablePred P] (num den : ℕ) : Prop :=
  den * (Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
    P (V (a, List.ofFn r))).card ≤ num * 2 ^ p.eval (enc a).length

/-- A randomized heuristic scheme: a polynomial-time verifier with coins of length `ρ` such that,
for every length `n` and error parameter `k`, the instances on which it errs with probability at
least `1/4` have probability at most `1/(k + 1)`. -/
structure DistProblem.IsRandHeuristicScheme (L : DistProblem) (ρ : Polynomial ℕ)
    (V : (List Bool × ℕ) × List Bool → Bool) : Prop where
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime V
    (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBool
  error_le : ∀ n k, (L.ens.dist n).toOuterMeasure
    {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
      CoinFractionGE encScheme ρ V (x, k) (· ≠ b) 1 4} ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹

/-- A randomized errorless scheme: a polynomial-time verifier with coins of length `ρ` that, on
every instance in the support, outputs the wrong answer with probability at most `1/4`, and such
that the instances on which it fails (outputs `none`) with probability at least `1/4` have
probability at most `1/(k + 1)`. -/
structure DistProblem.IsRandErrorlessScheme (L : DistProblem) (ρ : Polynomial ℕ)
    (V : (List Bool × ℕ) × List Bool → Option Bool) : Prop where
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime V
    (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits)
    (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
  correct : ∀ n x k (b : Bool), x ∈ (L.ens.dist n).support → (b = true ↔ x ∈ L.lang) →
    CoinFractionGE encScheme ρ V (x, k) (· ≠ some (!b)) 3 4
  failure_le : ∀ n k, (L.ens.dist n).toOuterMeasure
    {x | CoinFractionGE encScheme ρ V (x, k) (· = none) 1 4} ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹

/-- A randomized heuristic algorithm with error `δ`: the instances on which the verifier errs with
probability at least `1/4` have probability at most `δ n` on length `n`. -/
structure DistProblem.IsRandHeuristicAlgorithm (L : DistProblem) (δ : ℕ → ℝ≥0∞)
    (ρ : Polynomial ℕ) (V : List Bool × List Bool → Bool) : Prop where
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime V
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBool
  error_le : ∀ n, (L.ens.dist n).toOuterMeasure
    {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
      CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· ≠ b) 1 4} ≤ δ n

/-- A randomized errorless algorithm with failure `δ`: wrong answers have probability at most
`1/4` on every instance in the support, and the instances on which it fails with probability at
least `1/4` have probability at most `δ n` on length `n`. -/
structure DistProblem.IsRandErrorlessAlgorithm (L : DistProblem) (δ : ℕ → ℝ≥0∞)
    (ρ : Polynomial ℕ) (V : List Bool × List Bool → Option Bool) : Prop where
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime V
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
  correct : ∀ n x (b : Bool), x ∈ (L.ens.dist n).support → (b = true ↔ x ∈ L.lang) →
    CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· ≠ some (!b)) 3 4
  failure_le : ∀ n, (L.ens.dist n).toOuterMeasure
    {x | CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· = none) 1 4} ≤ δ n

/-- Distributional problems with a randomized heuristic scheme. -/
def HeurBPP : Set DistProblem := {L | ∃ ρ V, L.IsRandHeuristicScheme ρ V}

/-- Distributional problems with a randomized errorless scheme. -/
def AvgBPP : Set DistProblem := {L | ∃ ρ V, L.IsRandErrorlessScheme ρ V}

/-- Distributional problems with a randomized heuristic algorithm of error `δ`. -/
def HeurDeltaBPP (δ : ℕ → ℝ≥0∞) : Set DistProblem :=
  {L | ∃ ρ V, L.IsRandHeuristicAlgorithm δ ρ V}

/-- Distributional problems with a randomized errorless algorithm of failure `δ`. -/
def AvgDeltaBPP (δ : ℕ → ℝ≥0∞) : Set DistProblem :=
  {L | ∃ ρ V, L.IsRandErrorlessAlgorithm δ ρ V}

/-- Bounded error at `a` towards `b` is a two-thirds coin fraction of outputs equal to `b`. -/
theorem boundedErrorAt_iff_coinFractionGE {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} {a : α} {b : Bool} :
    BoundedErrorAt enc p V a b ↔ CoinFractionGE enc p V a (· = b) 2 3 := Iff.rfl

/-- For `num ≤ den`, a fraction at least `num / den` satisfying `P` is a fraction at most
`(den - num) / den` not satisfying `P`. -/
theorem coinFractionGE_iff_coinFractionLE_not {α β : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → β} {a : α} {P : β → Prop} [DecidablePred P]
    {num den : ℕ} (h : num ≤ den) :
    CoinFractionGE enc p V a P num den ↔
      CoinFractionLE enc p V a (fun b => ¬ P b) (den - num) den := by
  classical
  let m := p.eval (enc a).length
  let good := Finset.univ.filter fun r : Fin m → Bool => P (V (a, List.ofFn r))
  let bad := Finset.univ.filter fun r : Fin m → Bool => ¬ P (V (a, List.ofFn r))
  change num * 2 ^ m ≤ den * good.card ↔ den * bad.card ≤ (den - num) * 2 ^ m
  have hcard : good.card + bad.card = 2 ^ m := by
    dsimp [good, bad]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool]
    simp
  have hbad : bad.card = 2 ^ m - good.card := by omega
  rw [hbad, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
  rw [Nat.sub_le_sub_iff_left (Nat.mul_le_mul_right (2 ^ m) h)]

end Cslib.Complexity
