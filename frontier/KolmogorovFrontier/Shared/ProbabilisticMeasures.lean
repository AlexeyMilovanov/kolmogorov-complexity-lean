/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Probability.BitString

/-!
# Probabilistic Kolmogorov complexity

Probabilistic time-bounded Kolmogorov complexity `pK^t(x | y)` is the least `k` such that, for at
least two thirds of the coin strings `r ∈ {0,1}^t`, the conditional complexity `K^t(x | y, r)` is
at most `k`. Randomized complexity `rK^t(x | y)` asks for a single program that outputs `x` on at
least two thirds of the coin strings. Levin-type variants charge `⌈log₂ t⌉` instead of a fixed
time bound.

## Main definitions

* `Cslib.Kolmogorov.withCoins`: the auxiliary input pairing a condition with a coin string.
* `Cslib.Kolmogorov.coinQuantile`: the `num / den` quantile of a functional over coin strings.
* `Cslib.Kolmogorov.condProbTimeBoundedAt`, `Cslib.Kolmogorov.probTimeBoundedAt`,
  `Cslib.Kolmogorov.probTimeBounded`: `pK^t`.
* `Cslib.Kolmogorov.condRTimeBoundedAt`, `Cslib.Kolmogorov.rTimeBoundedAt`,
  `Cslib.Kolmogorov.rTimeBounded`: `rK^t`.
* `Cslib.Kolmogorov.condProbLevinKt`, `Cslib.Kolmogorov.probLevinKt`,
  `Cslib.Kolmogorov.condRLevinKt`, `Cslib.Kolmogorov.rLevinKt`: `pKt` and `rKt`.
* `Cslib.Kolmogorov.samplerLaw`: the law of an indexed sampler on uniform coins.

## Main results

* `Cslib.Kolmogorov.samplerLaw_apply`: point probabilities of `samplerLaw` as fiber counts.

## References

* H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira, *Probabilistic Kolmogorov complexity with
  applications to average-case complexity*, CCC 2022 (ECCC TR22-072).
* S. Hirahara, Z. Lu, I. C. Oliveira, TCC 2024 (ECCC TR24-136), Definition 24.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Kolmogorov

/-- The auxiliary input `encProd encBits encBits (y, r)` pairing a condition `y` with a coin
string `r`. -/
abbrev withCoins (y r : List Bool) : List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (y, r)

/-- The coin quantile: the least `k` such that at least a `num / den` fraction of the coin strings
`c ∈ {0,1}^r` satisfy `f c ≤ k`. -/
noncomputable def coinQuantile (r num den : ℕ) (f : List Bool → ℕ∞) : ℕ∞ :=
  sInf { k : ℕ∞ | num * 2 ^ r ≤
    den * (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ k).card }

/-- Conditional probabilistic complexity `pK^t(x | y)`: the least `k` such that
`K^t(x | y, r) ≤ k` for at least two thirds of the coin strings `r ∈ {0,1}^t`. -/
noncomputable def condProbTimeBoundedAt (t : ℕ) (x y : List Bool) : ℕ∞ :=
  coinQuantile t 2 3 (fun r => condTimeBoundedAt t x (withCoins y r))

/-- Probabilistic complexity `pK^t(x)`. -/
noncomputable abbrev probTimeBoundedAt (t : ℕ) (x : List Bool) : ℕ∞ :=
  condProbTimeBoundedAt t x []

/-- Probabilistic complexity with a time bound depending on the length of `x`. -/
noncomputable def probTimeBounded (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  probTimeBoundedAt (t x.length) x

/-- Conditional randomized complexity `rK^t(x | y)`: the least length of a program that, given
`y` and a coin string `r ∈ {0,1}^t`, outputs `x` within `t` steps for at least two thirds of the
coin strings. -/
noncomputable def condRTimeBoundedAt (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : 2 * 2 ^ t ≤
    3 * (Finset.univ.filter fun c : Fin t → Bool =>
      DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) t = some x).card),
    (p.length : ℕ∞)

/-- Randomized complexity `rK^t(x)`. -/
noncomputable abbrev rTimeBoundedAt (t : ℕ) (x : List Bool) : ℕ∞ :=
  condRTimeBoundedAt t x []

/-- Randomized complexity with a time bound depending on the length of `x`. -/
noncomputable def rTimeBounded (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  rTimeBoundedAt (t x.length) x

/-- Conditional probabilistic Levin complexity: the least two-thirds coin quantile of
`Kt(x | y, r)` over all coin lengths. The coin length is chosen freely by the describer. -/
noncomputable def condProbLevinKt (x y : List Bool) : ℕ∞ :=
  ⨅ r : ℕ, coinQuantile r 2 3 (fun c => condLevinKt x (withCoins y c))

/-- Probabilistic Levin complexity `pKt(x)`. -/
noncomputable abbrev probLevinKt (x : List Bool) : ℕ∞ := condProbLevinKt x []

/-- Conditional randomized Levin complexity `rKt(x | y) = min_s (rK^s(x | y) + ⌈log₂ s⌉)`. -/
noncomputable def condRLevinKt (x y : List Bool) : ℕ∞ :=
  ⨅ (s : ℕ), condRTimeBoundedAt s x y + (Nat.clog 2 s : ℕ∞)

/-- Randomized Levin complexity `rKt(x)`. -/
noncomputable abbrev rLevinKt (x : List Bool) : ℕ∞ := condRLevinKt x []

/-- The law of the indexed sampler `F n` on `R n` uniform coins. -/
noncomputable def samplerLaw (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ) (n : ℕ) :
    PMF (List Bool) :=
  (Cslib.BitString.uniformList (R n)).map (F n)

/-- The probability of `y` under `samplerLaw F R n` is the fraction of coin strings
`c ∈ {0,1}^(R n)` with `F n c = y`. -/
theorem samplerLaw_apply (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ) (n : ℕ) (y : List Bool) :
    samplerLaw F R n y =
      ((Finset.univ.filter fun c : Fin (R n) → Bool => F n (List.ofFn c) = y).card : ℝ≥0∞) /
        (2 : ℝ≥0∞) ^ R n :=
  Cslib.BitString.uniformList_map_apply (F n) (R n) y

end Cslib.Kolmogorov
