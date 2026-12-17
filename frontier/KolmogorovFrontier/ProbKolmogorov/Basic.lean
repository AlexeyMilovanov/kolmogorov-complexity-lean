/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Basic
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
public import KolmogorovFrontier.Shared.ProbabilisticMeasures
public import Cslib.Foundations.Data.BitString
public import Mathlib.Computability.Partrec
import KolmogorovFrontier.Shared.SublinearTwoFrames
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

/-!
# Basic properties of probabilistic and randomized Kolmogorov complexity

Probabilistic time-bounded complexity `pK^t(x | y)` is the two-thirds coin quantile of
`K^t(x | y, r)` over coin strings `r ∈ {0,1}^t`; randomized complexity `rK^t(x | y)` asks for one
program that outputs `x` on two thirds of the coin strings; `pKt` and `rKt` are the Levin-type
variants. This file develops their elementary theory.

* The order-theoretic API of the coin quantile and finite threshold characterizations of all four
  measures; both time-bounded measures are `⊤` at `t = 0`.
* A `t`-step run reads only the first `t` coins, hence `pK^t` and `rK^t` are antitone in `t`.
* The exact comparisons `pK^t ≤ rK^t`, `pKt ≤ rKt` and `pKt ≤ pK^t + ⌈log₂ t⌉`.
* A uniform-program lift from `ComputableInOWithOutput` certificates, the literal bound
  `rK^t(x | y) ≤ |x| + O(1)`, and `rK^{poly(t)}(x | y) ≤ K^t(x) + 2 log t + O(1)`.
* Counting bounds: fewer than `2^k` strings have `rK^t < k`, and `2 · #{pK^t < k} < 3 · 2^k`.
* A computable enumeration of the strings of `pK^t ≤ k`, and from it the plain-complexity lower
  bounds `C(x | t) ≤ pK^t(x) + O(log |x|)` and `C(x) ≤ pK^{t(|x|)}(x) + O(log |x|)` for computable
  `t`; the computability of list folds under `Computable` step functions is proved on the way.

## Main definitions

* `Cslib.Kolmogorov.wordsList`, `Cslib.Kolmogorov.wordsUpTo`: enumerations of bit strings.
* `Cslib.Kolmogorov.probHeavyList`: the strings `x` with `pK^t(x) ≤ k`.

## Main results

* `Cslib.Kolmogorov.coinQuantile_le_natCast_iff`, `Cslib.Kolmogorov.coinQuantile_comp_take`.
* `Cslib.Kolmogorov.condProbTimeBoundedAt_le_natCast_iff`,
  `Cslib.Kolmogorov.condRTimeBoundedAt_le_natCast_iff`.
* `Cslib.Kolmogorov.condProbTimeBoundedAt_antitone`,
  `Cslib.Kolmogorov.condRTimeBoundedAt_antitone`.
* `Cslib.Kolmogorov.probTimeBoundedAt_le_rTimeBoundedAt`,
  `Cslib.Kolmogorov.probLevinKt_le_rLevinKt`,
  `Cslib.Kolmogorov.condProbLevinKt_le_condProbTimeBoundedAt_add`.
* `Cslib.Kolmogorov.exists_condUniversalTMRunFor_of_computableInO`.
* `Cslib.Kolmogorov.exists_condRTimeBoundedAt_le_length_add`,
  `Cslib.Kolmogorov.exists_rTimeBoundedAt_le_timeBoundedAt`.
* `Cslib.Kolmogorov.encard_setOf_condRTimeBoundedAt_lt`,
  `Cslib.Kolmogorov.encard_setOf_probTimeBoundedAt_lt`.
* `Cslib.Kolmogorov.computable_list_foldl`.
* `Cslib.Kolmogorov.exists_condPlain_le_probTimeBoundedAt`,
  `Cslib.Kolmogorov.exists_plain_le_probTimeBounded_of_computable`.

## References

* H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira, *Probabilistic Kolmogorov complexity with
  applications to average-case complexity*, CCC 2022 (ECCC TR22-072).
* Z. Lu, I. C. Oliveira, M. Zimand, *Optimal coding theorems in time-bounded Kolmogorov
  complexity*, ICALP 2022 (ECCC TR22-056).
* S. Hirahara, Z. Lu, I. C. Oliveira, TCC 2024 (ECCC TR24-136).
-/

public section

namespace Cslib.Kolmogorov

/-! ### The coin quantile -/

open Classical in
/-- For a finite threshold `k`, `coinQuantile r num den f ≤ k` holds exactly when
`num · 2^r ≤ den · #{c ∈ {0,1}^r | f c ≤ k}`. -/
theorem coinQuantile_le_natCast_iff (r num den : ℕ) (f : List Bool → ℕ∞) (k : ℕ) :
    coinQuantile r num den f ≤ (k : ℕ∞) ↔
      num * 2 ^ r ≤
        den * (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ (k : ℕ∞)).card := by
  change sInf {m : ℕ∞ | num * 2 ^ r ≤
    den * (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ m).card} ≤
      (k : ℕ∞) ↔ _
  constructor
  · intro h
    have hlt : sInf {m : ℕ∞ | num * 2 ^ r ≤
        den * (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ m).card} <
        ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
    obtain ⟨m, hm, hm_lt⟩ := sInf_lt_iff.mp hlt
    have hm_le : m ≤ (k : ℕ∞) := by
      cases m with
      | top => simp at hm_lt
      | coe n =>
        exact WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp hm_lt))
    have hcard :
        (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ m).card ≤
          (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ (k : ℕ∞)).card := by
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact le_trans hc hm_le
    change num * 2 ^ r ≤
      den * (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ m).card at hm
    exact hm.trans (Nat.mul_le_mul_left den hcard)
  · intro h
    exact sInf_le h

open Classical in
/-- For a proper fraction `num / den` (`num ≤ den`, `0 < den`), `coinQuantile r num den f ≤ k`
holds exactly when `num · 2^r ≤ den · #{c ∈ {0,1}^r | f c ≤ k}`, for every `k ∈ ℕ∞`. -/
theorem coinQuantile_le_iff {r num den : ℕ} (hnd : num ≤ den) (_hd : 0 < den)
    (f : List Bool → ℕ∞) (k : ℕ∞) :
    coinQuantile r num den f ≤ k ↔
      num * 2 ^ r ≤
        den * (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ k).card := by
  classical
  cases k with
  | top =>
      constructor
      · intro _
        simpa using Nat.mul_le_mul_right (2 ^ r) hnd
      · intro _
        exact le_top
  | coe k =>
      exact coinQuantile_le_natCast_iff r num den f k

/-- The coin quantile is monotone in the functional, pointwise on `r`-bit words. -/
theorem coinQuantile_mono {r : ℕ} (num den : ℕ) {f g : List Bool → ℕ∞}
    (hfg : ∀ c : Fin r → Bool, f (List.ofFn c) ≤ g (List.ofFn c)) :
    coinQuantile r num den f ≤ coinQuantile r num den g := by
  unfold coinQuantile
  apply le_sInf
  intro k hk
  apply sInf_le
  change num * 2 ^ r ≤ den *
    (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ k).card
  have hcard :
      (Finset.univ.filter fun c : Fin r → Bool => g (List.ofFn c) ≤ k).card ≤
        (Finset.univ.filter fun c : Fin r → Bool => f (List.ofFn c) ≤ k).card := by
    apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (hfg c).trans hc
  exact hk.trans (Nat.mul_le_mul_left den hcard)

/-- A functional that reads only the first `r₁` coins has the same quantile over `r₂ ≥ r₁`
coins as over `r₁` coins. -/
theorem coinQuantile_comp_take {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (num den : ℕ) (f : List Bool → ℕ∞) :
    coinQuantile r₂ num den (fun c => f (c.take r₁)) = coinQuantile r₁ num den f := by
  classical
  unfold coinQuantile
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [Cslib.BitString.card_filter_take hr (fun w => f w ≤ k),
    ← pow_sub_mul_pow 2 hr, mul_left_comm num, mul_left_comm den]
  exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos _)

/-! ### Finite threshold characterizations -/

open Classical in
/-- `pK^t(x | y) ≤ k` iff `K^t(x | y, c) ≤ k` for at least two thirds of the coin strings
`c ∈ {0,1}^t`. -/
theorem condProbTimeBoundedAt_le_natCast_iff {t k : ℕ} {x y : List Bool} :
    condProbTimeBoundedAt t x y ≤ (k : ℕ∞) ↔
      2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun c : Fin t → Bool =>
        condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)).card := by
  simpa only [condProbTimeBoundedAt] using
    (coinQuantile_le_natCast_iff t 2 3
      (fun r => condTimeBoundedAt t x (withCoins y r)) k)

/-- `rK^t(x | y) ≤ k` iff some program of length at most `k` outputs `x` within `t` steps on at
least two thirds of the coin strings `c ∈ {0,1}^t`. -/
theorem condRTimeBoundedAt_le_natCast_iff {t k : ℕ} {x y : List Bool} :
    condRTimeBoundedAt t x y ≤ (k : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ k ∧
        2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun c : Fin t → Bool =>
          DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) t =
            some x).card := by
  classical
  change (⨅ (p : List Bool) (_ : 2 * 2 ^ t ≤
      3 * (Finset.univ.filter fun c : Fin t → Bool =>
        DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) t =
          some x).card),
        (p.length : ℕ∞)) ≤ (k : ℕ∞) ↔ _
  constructor
  · intro h
    have hlt : (⨅ (p : List Bool) (_ : 2 * 2 ^ t ≤
        3 * (Finset.univ.filter fun c : Fin t → Bool =>
          DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) t =
            some x).card),
          (p.length : ℕ∞)) < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
    simp only [iInf_lt_iff, exists_prop, ENat.natCast_lt_natCast, Nat.lt_add_one_iff] at hlt
    rcases hlt with ⟨p, hcoins, hlen⟩
    exact ⟨p, hlen, hcoins⟩
  · rintro ⟨p, hlen, hcoins⟩
    calc
      (⨅ (q : List Bool) (_ : 2 * 2 ^ t ≤
          3 * (Finset.univ.filter fun c : Fin t → Bool =>
            DescriptionMethod.condUniversalTMRunFor q (withCoins y (List.ofFn c)) t =
              some x).card),
          (q.length : ℕ∞)) ≤ (p.length : ℕ∞) :=
        iInf_le_of_le p (iInf_le_of_le hcoins le_rfl)
      _ ≤ (k : ℕ∞) := WithTop.coe_le_coe.mpr hlen

open Classical in
/-- `pKt(x | y) ≤ k` iff for some coin length `r`, `Kt(x | y, c) ≤ k` for at least two thirds of
the coin strings `c ∈ {0,1}^r`. -/
theorem condProbLevinKt_le_natCast_iff {k : ℕ} {x y : List Bool} :
    condProbLevinKt x y ≤ (k : ℕ∞) ↔
      ∃ r : ℕ, 2 * 2 ^ r ≤ 3 * (Finset.univ.filter fun c : Fin r → Bool =>
        condLevinKt x (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)).card := by
  constructor
  · intro h
    have hlt : condProbLevinKt x y < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
    rw [condProbLevinKt, iInf_lt_iff] at hlt
    obtain ⟨r, hr⟩ := hlt
    refine ⟨r, ?_⟩
    exact (coinQuantile_le_natCast_iff r 2 3
      (fun c => condLevinKt x (withCoins y c)) k).mp
      ((ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp hr)
  · rintro ⟨r, hr⟩
    rw [condProbLevinKt]
    exact (iInf_le (fun r : ℕ => coinQuantile r 2 3
      (fun c => condLevinKt x (withCoins y c))) r).trans
      ((coinQuantile_le_natCast_iff r 2 3
        (fun c => condLevinKt x (withCoins y c)) k).mpr hr)

/-- `rKt(x | y) ≤ k` iff there are a program `p` and a step count `s` with
`|p| + ⌈log₂ s⌉ ≤ k` such that `p` outputs `x` within `s` steps on at least two thirds of the coin
strings `c ∈ {0,1}^s`. -/
theorem condRLevinKt_le_natCast_iff {k : ℕ} {x y : List Bool} :
    condRLevinKt x y ≤ (k : ℕ∞) ↔
      ∃ (p : List Bool) (s : ℕ), p.length + Nat.clog 2 s ≤ k ∧
        2 * 2 ^ s ≤ 3 * (Finset.univ.filter fun c : Fin s → Bool =>
          DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) s =
            some x).card := by
  constructor
  · intro h
    have hlt : condRLevinKt x y < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
    rw [condRLevinKt, iInf_lt_iff] at hlt
    obtain ⟨s, hs⟩ := hlt
    have hfinite : condRTimeBoundedAt s x y ≠ ⊤ := by
      intro htop
      rw [htop] at hs
      simp at hs
    have hsum : (condRTimeBoundedAt s x y).toNat + Nat.clog 2 s ≤ k := by
      have hs' :
          (((condRTimeBoundedAt s x y).toNat + Nat.clog 2 s : ℕ) : ℕ∞) <
            ((k + 1 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ENat.natCast_toNat hfinite]
        exact hs
      exact Nat.le_of_lt_succ (by simpa using ENat.natCast_lt_natCast.mp hs')
    have htimeNat : (condRTimeBoundedAt s x y).toNat ≤ k - Nat.clog 2 s :=
      Nat.le_sub_of_add_le hsum
    have htime : condRTimeBoundedAt s x y ≤ ((k - Nat.clog 2 s : ℕ) : ℕ∞) := by
      rw [← ENat.natCast_toNat hfinite]
      exact ENat.natCast_le_natCast.mpr htimeNat
    obtain ⟨p, hp, hcoins⟩ :=
      (condRTimeBoundedAt_le_natCast_iff (t := s) (k := k - Nat.clog 2 s)
        (x := x) (y := y)).mp htime
    refine ⟨p, s, ?_, hcoins⟩
    omega
  · rintro ⟨p, s, hbound, hcoins⟩
    have htime : condRTimeBoundedAt s x y ≤ (p.length : ℕ∞) :=
      (condRTimeBoundedAt_le_natCast_iff (t := s) (k := p.length)
        (x := x) (y := y)).mpr ⟨p, le_rfl, hcoins⟩
    have hsum :
        condRTimeBoundedAt s x y + (Nat.clog 2 s : ℕ∞) ≤ (k : ℕ∞) := by
      calc
        condRTimeBoundedAt s x y + (Nat.clog 2 s : ℕ∞) ≤
            (p.length : ℕ∞) + (Nat.clog 2 s : ℕ∞) :=
          add_le_add_left htime (Nat.clog 2 s : ℕ∞)
        _ = ((p.length + Nat.clog 2 s : ℕ) : ℕ∞) := by rw [Nat.cast_add]
        _ ≤ (k : ℕ∞) := ENat.natCast_le_natCast.mpr hbound
    rw [condRLevinKt]
    exact (iInf_le _ s).trans hsum

/-- With zero steps no string has a description: `pK^0(x | y) = ⊤`. -/
@[simp]
theorem condProbTimeBoundedAt_zero (x y : List Bool) : condProbTimeBoundedAt 0 x y = ⊤ := by
  simp only [condProbTimeBoundedAt, coinQuantile, pow_zero, mul_one, Finset.univ_unique,
    List.ofFn_zero, Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
    List.append_nil, condTimeBoundedAt_zero, top_le_iff, Finset.filter_const,
    sInf_eq_top, Set.mem_ofPred_eq]
  intro a ha
  cases a with
  | top => rfl
  | coe n => simp at ha

/-- With zero steps no program outputs anything: `rK^0(x | y) = ⊤`. -/
@[simp]
theorem condRTimeBoundedAt_zero (x y : List Bool) : condRTimeBoundedAt 0 x y = ⊤ := by
  unfold condRTimeBoundedAt
  refine iInf_eq_top.mpr fun p => iInf_eq_top.mpr fun hp => ?_
  have hcard : (Finset.univ.filter fun c : Fin 0 → Bool =>
      DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) 0 =
        some x).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [DescriptionMethod.condUniversalTMRunFor_zero]
    simp
  have hfalse : ¬ (2 * 2 ^ 0 ≤ 3 * (Finset.univ.filter fun c : Fin 0 → Bool =>
      DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) 0 = some x).card) := by
    rw [hcard]
    norm_num
  exact (hfalse hp).elim

/-! ### Coin truncation and antitonicity in the step budget -/

/-- At step budget `t`, `K^t(x | y, r)` depends on the coin word `r` only through its first `t`
bits. -/
theorem condTimeBoundedAt_withCoins_take (t : ℕ) (x y r : List Bool) :
    condTimeBoundedAt t x (withCoins y r) = condTimeBoundedAt t x (withCoins y (r.take t)) := by
  unfold condTimeBoundedAt DescriptionMethod.etimeBoundedComplexity
  have hrun (p : List Bool) :
      DescriptionMethod.condUniversalTMRunFor p (withCoins y r) t =
        DescriptionMethod.condUniversalTMRunFor p (withCoins y (r.take t)) t := by
    simpa [withCoins] using
      DescriptionMethod.condUniversalTMRunFor_encProd_take p y r t
  apply le_antisymm
  · apply le_iInf₂
    intro p hp
    apply iInf₂_le p
    rw [DescriptionMethod.condUniversalTM_runFor, hrun p]
    simpa only [DescriptionMethod.condUniversalTM_runFor] using hp
  · apply le_iInf₂
    intro p hp
    apply iInf₂_le p
    rw [DescriptionMethod.condUniversalTM_runFor, ← hrun p]
    simpa only [DescriptionMethod.condUniversalTM_runFor] using hp

/-- `pK^t(x | y)` is antitone in the step budget `t`. -/
theorem condProbTimeBoundedAt_antitone (x y : List Bool) :
    Antitone (condProbTimeBoundedAt · x y) := by
  intro t₁ t₂ ht
  change condProbTimeBoundedAt t₂ x y ≤ condProbTimeBoundedAt t₁ x y
  unfold condProbTimeBoundedAt
  have hmono :
      coinQuantile t₂ 2 3 (fun r => condTimeBoundedAt t₂ x (withCoins y r)) ≤
        coinQuantile t₂ 2 3
          (fun r => condTimeBoundedAt t₁ x (withCoins y (r.take t₁))) := by
    apply coinQuantile_mono (r := t₂) 2 3
    intro c
    calc
      condTimeBoundedAt t₂ x (withCoins y (List.ofFn c)) ≤
          condTimeBoundedAt t₁ x (withCoins y (List.ofFn c)) :=
        condTimeBoundedAt_antitone x _ ht
      _ = condTimeBoundedAt t₁ x (withCoins y ((List.ofFn c).take t₁)) :=
        condTimeBoundedAt_withCoins_take t₁ x y (List.ofFn c)
  exact hmono.trans_eq
    (coinQuantile_comp_take ht 2 3 (fun r => condTimeBoundedAt t₁ x (withCoins y r)))

/-- `pK^t(x)` is antitone in the step budget `t`. -/
theorem probTimeBoundedAt_antitone (x : List Bool) :
    Antitone (probTimeBoundedAt · x) :=
  condProbTimeBoundedAt_antitone x []

/-- `rK^t(x | y)` is antitone in the step budget `t`. -/
theorem condRTimeBoundedAt_antitone (x y : List Bool) :
    Antitone (condRTimeBoundedAt · x y) := by
  intro t₁ t₂ ht
  unfold condRTimeBoundedAt
  refine le_iInf₂ fun p hp => ?_
  apply iInf₂_le p
  have hprefix : 2 * 2 ^ t₂ ≤ 3 * (Finset.univ.filter fun c : Fin t₂ → Bool =>
      DescriptionMethod.condUniversalTMRunFor p
        (withCoins y ((List.ofFn c).take t₁)) t₁ = some x).card := by
    rw [Cslib.BitString.card_filter_take ht
      (fun r => DescriptionMethod.condUniversalTMRunFor p (withCoins y r) t₁ = some x)]
    calc
      2 * 2 ^ t₂ = 2 ^ (t₂ - t₁) * (2 * 2 ^ t₁) := by
        rw [← pow_sub_mul_pow 2 ht]
        ring
      _ ≤ 2 ^ (t₂ - t₁) *
          (3 * (Finset.univ.filter fun c : Fin t₁ → Bool =>
            DescriptionMethod.condUniversalTMRunFor p
              (withCoins y (List.ofFn c)) t₁ = some x).card) :=
        Nat.mul_le_mul_left _ hp
      _ = 3 * (2 ^ (t₂ - t₁) *
          (Finset.univ.filter fun c : Fin t₁ → Bool =>
            DescriptionMethod.condUniversalTMRunFor p
              (withCoins y (List.ofFn c)) t₁ = some x).card) := by ring
  have hsubset :
      (Finset.univ.filter fun c : Fin t₂ → Bool =>
        DescriptionMethod.condUniversalTMRunFor p
          (withCoins y ((List.ofFn c).take t₁)) t₁ = some x).card ≤
      (Finset.univ.filter fun c : Fin t₂ → Bool =>
        DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) t₂ =
          some x).card := by
    apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hrun₁ : DescriptionMethod.condUniversalTMRunFor p
        (withCoins y (List.ofFn c)) t₁ = some x := by
      rw [DescriptionMethod.condUniversalTMRunFor_encProd_take p y (List.ofFn c) t₁]
      exact hc
    have hmem₁ : x ∈ DescriptionMethod.condUniversalTMRunFor p
        (withCoins y (List.ofFn c)) t₁ := Option.mem_def.mpr hrun₁
    have hmem₂ := DescriptionMethod.condUniversalTMRunFor_mono p _ ht hmem₁
    exact Option.mem_def.mp hmem₂
  exact hprefix.trans (Nat.mul_le_mul_left 3 hsubset)

/-- `rK^t(x)` is antitone in the step budget `t`. -/
theorem rTimeBoundedAt_antitone (x : List Bool) :
    Antitone (rTimeBoundedAt · x) :=
  condRTimeBoundedAt_antitone x []

/-! ### Comparisons between the measures -/

/-- `pK^t(x | y) ≤ rK^t(x | y)`, at the same step budget and without additive overhead. -/
theorem condProbTimeBoundedAt_le_condRTimeBoundedAt (t : ℕ) (x y : List Bool) :
    condProbTimeBoundedAt t x y ≤ condRTimeBoundedAt t x y := by
  change coinQuantile t 2 3 (fun r => condTimeBoundedAt t x (withCoins y r)) ≤ _
  unfold condRTimeBoundedAt
  refine le_iInf₂ fun p hp => ?_
  rw [coinQuantile_le_natCast_iff]
  apply hp.trans
  apply Nat.mul_le_mul_left 3
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  apply DescriptionMethod.etimeBoundedComplexity_le_length
  rw [DescriptionMethod.condUniversalTM_runFor]
  exact Option.mem_def.mpr hc

/-- `pK^t(x) ≤ rK^t(x)`. -/
theorem probTimeBoundedAt_le_rTimeBoundedAt (t : ℕ) (x : List Bool) :
    probTimeBoundedAt t x ≤ rTimeBoundedAt t x :=
  condProbTimeBoundedAt_le_condRTimeBoundedAt t x []

/-- `pK^{f(|x|)}(x) ≤ rK^{f(|x|)}(x)` for every time schedule `f`. -/
theorem probTimeBounded_le_rTimeBounded (f : ℕ → ℕ) (x : List Bool) :
    probTimeBounded f x ≤ rTimeBounded f x :=
  probTimeBoundedAt_le_rTimeBoundedAt (f x.length) x

/-- `pKt(x | y) ≤ pK^t(x | y) + ⌈log₂ t⌉` for every step budget `t`. -/
theorem condProbLevinKt_le_condProbTimeBoundedAt_add (t : ℕ) (x y : List Bool) :
    condProbLevinKt x y ≤ condProbTimeBoundedAt t x y + (Nat.clog 2 t : ℕ∞) := by
  apply le_trans (iInf_le _ t)
  cases hp : condProbTimeBoundedAt t x y with
  | top => simp
  | coe k =>
      have hcoins : 2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun c : Fin t → Bool =>
          condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)).card :=
        (condProbTimeBoundedAt_le_natCast_iff).mp (by simp [hp])
      have hcard :
          (Finset.univ.filter fun c : Fin t → Bool =>
            condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)).card ≤
          (Finset.univ.filter fun c : Fin t → Bool =>
            condLevinKt x (withCoins y (List.ofFn c)) ≤
              ((k + Nat.clog 2 t : ℕ) : ℕ∞)).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact (condLevinKt_le_condTimeBoundedAt_add t x (withCoins y (List.ofFn c))).trans <| by
          calc
            condTimeBoundedAt t x (withCoins y (List.ofFn c)) +
                (Nat.clog 2 t : ℕ∞) ≤
              (k : ℕ∞) + (Nat.clog 2 t : ℕ∞) := by
                exact add_le_add_left hc _
            _ = ((k + Nat.clog 2 t : ℕ) : ℕ∞) := by simp
      have hquant :
          coinQuantile t 2 3 (fun c => condLevinKt x (withCoins y c)) ≤
            ((k + Nat.clog 2 t : ℕ) : ℕ∞) := by
        unfold coinQuantile
        apply sInf_le
        exact hcoins.trans (Nat.mul_le_mul_left 3 hcard)
      simpa [hp] using hquant

/-- `rKt(x | y) ≤ rK^t(x | y) + ⌈log₂ t⌉` for every step budget `t`. -/
theorem condRLevinKt_le_condRTimeBoundedAt_add (t : ℕ) (x y : List Bool) :
    condRLevinKt x y ≤ condRTimeBoundedAt t x y + (Nat.clog 2 t : ℕ∞) :=
  iInf_le (fun s => condRTimeBoundedAt s x y + (Nat.clog 2 s : ℕ∞)) t

/-- `pKt(x | y) ≤ rKt(x | y)`. -/
theorem condProbLevinKt_le_condRLevinKt (x y : List Bool) :
    condProbLevinKt x y ≤ condRLevinKt x y := by
  unfold condRLevinKt
  apply le_iInf
  intro s
  exact (condProbLevinKt_le_condProbTimeBoundedAt_add s x y).trans
    (by
      simpa [add_comm] using
        add_le_add_left (condProbTimeBoundedAt_le_condRTimeBoundedAt s x y)
          (Nat.clog 2 s : ℕ∞))

/-- `pKt(x) ≤ rKt(x)`. -/
theorem probLevinKt_le_rLevinKt (x : List Bool) :
    probLevinKt x ≤ rLevinKt x :=
  condProbLevinKt_le_condRLevinKt x []

/-! ### Uniform programs from machines -/

/-- If `F` is computable in time `O(T)` on pairs `(w, u)`, there is a constant `c` such that for
every `w` a single program `p` with `|p| ≤ |w| + c` outputs `F (w, u)` on every condition `u`
within any step budget `t ≥ c (T (w, u) + 1)`. -/
theorem exists_condUniversalTMRunFor_of_computableInO
    {F : List Bool × List Bool → List Bool} {T S : List Bool × List Bool → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ w : List Bool, ∃ p : List Bool,
      p.length ≤ w.length + c ∧
      ∀ (u : List Bool) (t : ℕ), c * (T (w, u) + 1) ≤ t →
        DescriptionMethod.condUniversalTMRunFor p u t = some (F (w, u)) := by
  obtain ⟨c₁, ⟨k, State, hfin, tm, htm⟩, _⟩ := hF
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr : List Bool := Cslib.Encoding.delimit
    (Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))
  refine ⟨max c₁ hdr.length, fun w => ⟨hdr ++ w, ?_, fun u t ht => ?_⟩⟩
  · rw [List.length_append]
    omega
  · have htime : tm.RunsInTime
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (w, u)) t :=
      (htm (w, u)).2.1.mono
        ((Nat.mul_le_mul_right _ (Nat.le_max_left c₁ hdr.length)).trans ht)
    have hmem : F (w, u) ∈
        ((Cslib.Kolmogorov.DescriptionMethod.ofMultiTapeTM tm).run
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (w, u))).runFor t :=
      Cslib.Kolmogorov.DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr
        ⟨htime, (htm (w, u)).1⟩
    have hprog : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram (hdr ++ w) u =
        hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (w, u) := by
      simp [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram, hdr]
    rw [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor, hprog,
      Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor_delimit_eDesc_append]
    exact Option.mem_def.mp hmem

/-- There is a constant `c` with `rK^t(x | y) ≤ |x| + c` whenever `t ≥ c (|x| + 1)`,
independently of `y`. -/
theorem exists_condRTimeBoundedAt_le_length_add :
    ∃ c : ℕ, ∀ {t : ℕ} (x y : List Bool), c * (x.length + 1) ≤ t →
      condRTimeBoundedAt t x y ≤ ((x.length + c : ℕ) : ℕ∞) := by
  obtain ⟨c, hc⟩ := exists_condUniversalTMRunFor_of_computableInO
    (Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  refine ⟨c, ?_⟩
  intro t x y ht
  obtain ⟨p, hp, hrun⟩ := hc x
  have hcoins : 2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun r : Fin t → Bool =>
      DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn r)) t = some x).card := by
    have hgood : (Finset.univ.filter fun r : Fin t → Bool =>
        DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn r)) t = some x) =
        Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hrun (withCoins y (List.ofFn r)) t (by simpa using ht)
    rw [hgood]
    simp
  have hbound : condRTimeBoundedAt t x y ≤ (p.length : ℕ∞) :=
    (condRTimeBoundedAt_le_natCast_iff (t := t) (k := p.length) (x := x) (y := y)).mpr
      ⟨p, le_rfl, hcoins⟩
  exact hbound.trans <| ENat.natCast_le_natCast.mpr (by omega)

/-- There is a constant `c` with `pK^t(x) ≤ |x| + c` whenever `t ≥ c (|x| + 1)`. -/
theorem exists_probTimeBoundedAt_le_length_add :
    ∃ c : ℕ, ∀ {t : ℕ} (x : List Bool), c * (x.length + 1) ≤ t →
      probTimeBoundedAt t x ≤ ((x.length + c : ℕ) : ℕ∞) := by
  obtain ⟨c, hc⟩ := exists_condRTimeBoundedAt_le_length_add
  refine ⟨c, ?_⟩
  intro t x ht
  exact (probTimeBoundedAt_le_rTimeBoundedAt t x).trans (hc x [] ht)

/-- `rKt(x | y)` is finite. -/
theorem condRLevinKt_ne_top (x y : List Bool) : condRLevinKt x y ≠ ⊤ := by
  obtain ⟨c, hc⟩ := exists_condRTimeBoundedAt_le_length_add
  let t := c * (x.length + 1)
  have ht : c * (x.length + 1) ≤ t := by
    simp [t]
  have hbound : condRTimeBoundedAt t x y ≤ ((x.length + c : ℕ) : ℕ∞) :=
    hc x y ht
  have hle : condRLevinKt x y ≤
      ((x.length + c + Nat.clog 2 t : ℕ) : ℕ∞) := by
    calc
      condRLevinKt x y ≤ condRTimeBoundedAt t x y + (Nat.clog 2 t : ℕ∞) :=
        condRLevinKt_le_condRTimeBoundedAt_add t x y
      _ ≤ ((x.length + c : ℕ) : ℕ∞) + (Nat.clog 2 t : ℕ∞) :=
        add_le_add_left hbound _
      _ = ((x.length + c + Nat.clog 2 t : ℕ) : ℕ∞) := by simp
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- `pKt(x | y)` is finite. -/
theorem condProbLevinKt_ne_top (x y : List Bool) : condProbLevinKt x y ≠ ⊤ := by
  intro htop
  apply condRLevinKt_ne_top x y
  apply top_unique
  simpa [htop] using condProbLevinKt_le_condRLevinKt x y

open Turing.MultiTapeTM in
/-- A decoder that reads a binary clock and program, then runs the program for the decoded number
of steps, is computable in polynomial time and space in the clock value plus input length. -/
private theorem exists_computableInO_clocked_decoder :
    ∃ d : ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun a : List Bool × List Bool =>
          (DescriptionMethod.universalTMRunFor
            (Cslib.Encoding.dropDelimited a.1)
            (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1))).getD [])
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits
        (fun a =>
          (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1) + a.1.length + 1) ^ d)
        (fun a =>
          (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1) + a.1.length + 1) ^ d) := by
  let L : (List Bool × List Bool) → ℕ := fun a => a.1.length
  let clk : (List Bool × List Bool) → ℕ := fun a =>
    Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1)
  let H : (List Bool × List Bool) → ℕ := fun a => clk a + L a + 1
  let Hrun : (List Bool × ℕ) → ℕ := fun a => a.1.length + a.2 + 1
  let g : (List Bool × List Bool) → List Bool × ℕ := fun a =>
    (Cslib.Encoding.dropDelimited a.1, clk a)
  let A : (List Bool × List Bool) → ℕ := fun a =>
    L a + ((Cslib.Encoding.undelimit a.1).length + clk a)
  let D : (List Bool × List Bool) → ℕ := fun a => L a + A a
  let F : (List Bool × List Bool) → List Bool := fun a =>
    (DescriptionMethod.universalTMRunFor
      (Cslib.Encoding.dropDelimited a.1)
      (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1))).getD []
  have hfst : ComputableInOWithOutput (fun a : List Bool × List Bool => a.1)
      (encProd encBits encBits) encBits L L := by
    simpa [L] using ComputableInOWithOutput.fstAfterFrame encBits encBits
  have hdrop := ComputableInOWithOutput.dropDelimited' hfst
  have hund := ComputableInOWithOutput.undelimit' hfst
  have hbits : ComputableInOWithOutput (fun a : List Bool × List Bool => clk a)
      (encProd encBits encBits) encNat
      (fun a => L a + (Cslib.Encoding.undelimit a.1).length)
      (fun a => L a + (Cslib.Encoding.undelimit a.1).length) := by
    simpa [clk, L, Function.comp_def] using ComputableInOWithOutput.bitsToNat.comp hund
  have hunary : ComputableInOWithOutput (fun a : List Bool × List Bool => clk a)
      (encProd encBits encBits) encUnary A A := by
    simpa [A, clk, L, Function.comp_def, Nat.add_assoc] using
      ComputableInOWithOutput.natToUnary.comp hbits
  have hpair :
      ComputableInOWithOutput g (encProd encBits encBits) (encProd encBits encUnary) D D := by
    simpa [g, A, D, L, clk, Nat.add_assoc] using hdrop.prod hunary
  obtain ⟨cU, hUlen⟩ := hund.length_le
  obtain ⟨cDrop, hDroplen⟩ := hdrop.length_le
  obtain ⟨P, Q, hP, hQ, hRunO⟩ :=
    DescriptionMethod.computableInPolyTime_universalTMRunFor.exists_computableInO
  obtain ⟨cP, dP, hPbound⟩ := PolyBounded.exists_le hP
  obtain ⟨cQ, dQ, hQbound⟩ := PolyBounded.exists_le hQ
  let d := max dP dQ
  let K := max (cP * 2 ^ dP) (cQ * 2 ^ dQ)
  let run : (List Bool × ℕ) → Option (List Bool) := fun a =>
    DescriptionMethod.universalTMRunFor a.1 a.2
  have hRunBound :
      ComputableInOWithOutput run (encProd encBits encUnary) (encOption encBits)
        (fun a => Hrun a ^ d) (fun a => Hrun a ^ d) := by
    apply hRunO.mono K
    · intro a
      have hSize : (encProd encBits encUnary a).length + 1 ≤ 2 * Hrun a := by
        simp [Hrun, encProd_apply, encBits_apply, encUnary_apply, length_delimit]
        omega
      have hbase : 1 ≤ Hrun a := by simp [Hrun]
      calc
        P a ≤ cP * ((encProd encBits encUnary a).length + 1) ^ dP := hPbound a
        _ ≤ cP * (2 * Hrun a) ^ dP := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize dP)
        _ = (cP * 2 ^ dP) * Hrun a ^ dP := by rw [Nat.mul_pow]; ring
        _ ≤ K * Hrun a ^ d := by
          apply Nat.mul_le_mul
          · exact le_max_left _ _
          · exact Nat.pow_le_pow_right hbase (le_max_left _ _)
        _ ≤ K * (Hrun a ^ d + 1) := Nat.mul_le_mul_left K (Nat.le_add_right _ _)
    · intro a
      have hSize : (encProd encBits encUnary a).length + 1 ≤ 2 * Hrun a := by
        simp [Hrun, encProd_apply, encBits_apply, encUnary_apply, length_delimit]
        omega
      have hbase : 1 ≤ Hrun a := by simp [Hrun]
      calc
        Q a ≤ cQ * ((encProd encBits encUnary a).length + 1) ^ dQ := hQbound a
        _ ≤ cQ * (2 * Hrun a) ^ dQ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize dQ)
        _ = (cQ * 2 ^ dQ) * Hrun a ^ dQ := by rw [Nat.mul_pow]; ring
        _ ≤ K * Hrun a ^ d := by
          apply Nat.mul_le_mul
          · exact le_max_right _ _
          · exact Nat.pow_le_pow_right hbase (le_max_right _ _)
        _ ≤ K * (Hrun a ^ d + 1) := Nat.mul_le_mul_left K (Nat.le_add_right _ _)
  have hEval := ComputableInOWithOutput.optionGetD [] (hRunBound.comp hpair)
  refine ⟨d + 1, ?_⟩
  obtain ⟨cUlen, hUlen'⟩ := hund.length_le
  obtain ⟨cDroplen, hDroplen'⟩ := hdrop.length_le
  have hFinal : ComputableInOWithOutput F (encProd encBits encBits) encBits
      (fun a => H a ^ (d + 1)) (fun a => H a ^ (d + 1)) := by
    apply hEval.mono ((cUlen + 3) + (cDroplen + 1) ^ d)
    all_goals
      intro a
      have hHbase : L a + 1 ≤ H a := by simp [H, L, clk]
      have hU : (Cslib.Encoding.undelimit a.1).length ≤ cUlen * H a := by
        calc
          (Cslib.Encoding.undelimit a.1).length ≤ cUlen * (L a + 1) := by
            have := hUlen' a
            simpa [encBits_apply, L] using this
          _ ≤ cUlen * H a := Nat.mul_le_mul_left cUlen hHbase
      have hDrop : (Cslib.Encoding.dropDelimited a.1).length ≤ cDroplen * H a := by
        calc
          (Cslib.Encoding.dropDelimited a.1).length ≤ cDroplen * (L a + 1) := by
            have := hDroplen' a
            simpa [encBits_apply, L] using this
          _ ≤ cDroplen * H a := Nat.mul_le_mul_left cDroplen hHbase
      have hHlen : L a ≤ H a := by dsimp [H]; omega
      have hclk : clk a ≤ H a := by dsimp [H]; omega
      have hclk1 : clk a + 1 ≤ H a := by dsimp [H]; omega
      have hD : D a ≤ (cUlen + 3) * H a := by
        change L a + (L a + ((Cslib.Encoding.undelimit a.1).length + clk a)) ≤
          (cUlen + 3) * H a
        calc
          L a + (L a + ((Cslib.Encoding.undelimit a.1).length + clk a)) ≤
              H a + (H a + (cUlen * H a + H a)) :=
            Nat.add_le_add hHlen
              (Nat.add_le_add hHlen (Nat.add_le_add hU hclk))
          _ = (cUlen + 3) * H a := by ring
      have hR : Hrun (g a) ≤ (cDroplen + 1) * H a := by
        change (Cslib.Encoding.dropDelimited a.1).length + clk a + 1 ≤
          (cDroplen + 1) * H a
        calc
          (Cslib.Encoding.dropDelimited a.1).length + clk a + 1 =
              (Cslib.Encoding.dropDelimited a.1).length + (clk a + 1) := by omega
          _ ≤ cDroplen * H a + H a := Nat.add_le_add hDrop hclk1
          _ = (cDroplen + 1) * H a := by ring
      have hHpos : 1 ≤ H a := by simp [H, L, clk]
      have hHpow : H a ≤ H a ^ (d + 1) := by
        simpa using pow_le_pow_right hHpos (by omega : 1 ≤ d + 1)
      have hRunpow : Hrun (g a) ^ d ≤ ((cDroplen + 1) ^ d) * H a ^ d := by
        calc
          Hrun (g a) ^ d ≤ ((cDroplen + 1) * H a) ^ d := Nat.pow_le_pow_left hR d
          _ = (cDroplen + 1) ^ d * H a ^ d := by rw [Nat.mul_pow]
      have hHpow' : H a ^ d ≤ H a ^ (d + 1) := by
        exact pow_le_pow_right hHpos (by omega)
      have hcost : D a + Hrun (g a) ^ d ≤
          ((cUlen + 3) + (cDroplen + 1) ^ d) * H a ^ (d + 1) := by
        calc
          D a + Hrun (g a) ^ d ≤ (cUlen + 3) * H a +
              ((cDroplen + 1) ^ d) * H a ^ d := Nat.add_le_add hD hRunpow
          _ ≤ (cUlen + 3) * H a ^ (d + 1) +
              ((cDroplen + 1) ^ d) * H a ^ (d + 1) := by
            exact Nat.add_le_add
              (Nat.mul_le_mul_left _ hHpow)
              (Nat.mul_le_mul_left _ hHpow')
          _ = ((cUlen + 3) + (cDroplen + 1) ^ d) * H a ^ (d + 1) := by ring
      calc
        D a + Hrun (g a) ^ d ≤
            ((cUlen + 3) + (cDroplen + 1) ^ d) * H a ^ (d + 1) := hcost
        _ ≤ ((cUlen + 3) + (cDroplen + 1) ^ d) * (H a ^ (d + 1) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  simpa [F, H, clk, L, run, g, Function.comp_def] using hFinal

/-- There are a polynomial `q` and a constant `c` such that `K^t(x) ≤ k` implies
`rK^{q(t + k)}(x | y) ≤ k + 2 size(t) + c` for every condition `y`. -/
theorem exists_condRTimeBoundedAt_le_of_timeBoundedAt_le :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ {t k : ℕ} (x y : List Bool),
      timeBoundedAt t x ≤ (k : ℕ∞) →
        condRTimeBoundedAt (q.eval (t + k)) x y ≤ ((k + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨d, hdecoder⟩ :=
    exists_computableInO_clocked_decoder
  let F : List Bool × List Bool → List Bool := fun a =>
    (DescriptionMethod.universalTMRunFor
      (Cslib.Encoding.dropDelimited a.1)
      (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1))).getD []
  let T : List Bool × List Bool → ℕ := fun a =>
    (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit a.1) + a.1.length + 1) ^ d
  have hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits T T := by
    simpa only [F, T] using hdecoder
  obtain ⟨c₁, hc₁⟩ := exists_condUniversalTMRunFor_of_computableInO hF
  let q : Polynomial ℕ :=
    Polynomial.C (2 * c₁ + 1) *
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) ^ d
  refine ⟨q, c₁ + 1, ?_⟩
  intro t k x y hK
  obtain ⟨p₀, hp₀, hx⟩ := (timeBoundedAt_le_natCast_iff (t := t) (x := x) (k := k)).mp hK
  have hxrun : x ∈ DescriptionMethod.universalTMRunFor p₀ t := by
    simpa only [← DescriptionMethod.universalTM_runFor] using hx
  have hxsome : DescriptionMethod.universalTMRunFor p₀ t = some x :=
    Option.mem_def.mp hxrun
  let w : List Bool := Cslib.Encoding.delimit t.bits ++ p₀
  have hwlen : w.length = 2 * Nat.size t + 1 + p₀.length := by
    simp [w, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len]
  have hsize : Nat.size t ≤ t := Nat.size_le.mpr t.lt_two_pow_self
  have hwbound : w.length ≤ 2 * Nat.size t + 1 + k := by
    rw [hwlen]
    omega
  have hvalue (u : List Bool) : F (w, u) = x := by
    simp [F, w, Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append, Turing.MultiTapeTM.ofBits_bits, hxsome]
  obtain ⟨p, hpLen, hpRun⟩ := hc₁ w
  have hbase : t + w.length + 1 ≤ 3 * (t + k) + 3 := by
    rw [hwlen]
    omega
  have hT (u : List Bool) : T (w, u) = (t + w.length + 1) ^ d := by
    simp [T, w, Cslib.Encoding.undelimit_delimit_append,
      Turing.MultiTapeTM.ofBits_bits]
  let b := 3 * (t + k) + 3
  have hpow : (t + w.length + 1) ^ d ≤ b ^ d := by
    exact Nat.pow_le_pow_left (by simpa [b] using hbase) d
  have hb : 1 ≤ b ^ d := by
    exact Nat.one_le_pow d b (by dsimp [b]; omega)
  have hcost : c₁ * (T (w, []) + 1) ≤ (2 * c₁ + 1) * b ^ d := by
    rw [hT]
    calc
      c₁ * ((t + w.length + 1) ^ d + 1) ≤ c₁ * (b ^ d + 1) :=
        Nat.mul_le_mul_left c₁ (Nat.add_le_add_right hpow 1)
      _ = c₁ * b ^ d + c₁ := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ c₁ * b ^ d + c₁ * b ^ d := by
        have hc : c₁ ≤ c₁ * b ^ d := by
          simpa using Nat.mul_le_mul_left c₁ hb
        exact Nat.add_le_add_left hc (c₁ * b ^ d)
      _ = (2 * c₁) * b ^ d := by rw [Nat.two_mul, Nat.add_mul]
      _ ≤ (2 * c₁ + 1) * b ^ d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hqeval : q.eval (t + k) = (2 * c₁ + 1) * b ^ d := by
    simp [q, b, Polynomial.eval_mul, Polynomial.eval_add]
  have hcost' : c₁ * (T (w, []) + 1) ≤ q.eval (t + k) := by
    rw [hqeval]
    exact hcost
  have hlen : p.length ≤ k + 2 * Nat.size t + (c₁ + 1) := by
    omega
  have hcoins :
      2 * 2 ^ q.eval (t + k) ≤
        3 * (Finset.univ.filter fun v : Fin (q.eval (t + k)) → Bool =>
          DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn v))
              (q.eval (t + k)) = some x).card := by
    have hfilter :
        (Finset.univ.filter fun v : Fin (q.eval (t + k)) → Bool =>
          DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn v))
              (q.eval (t + k)) = some x) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrun₀ := hpRun (withCoins y (List.ofFn v)) (q.eval (t + k)) (by
        simpa [T] using hcost')
      have hrun : DescriptionMethod.condUniversalTMRunFor p
          (withCoins y (List.ofFn v)) (q.eval (t + k)) = some x := by
        simpa [hvalue] using hrun₀
      exact ⟨fun _ => trivial, fun _ => hrun⟩
    rw [hfilter]
    simp
  exact (condRTimeBoundedAt_le_natCast_iff
    (t := q.eval (t + k))
    (k := k + 2 * Nat.size t + (c₁ + 1)) (x := x) (y := y)).2
      ⟨p, hlen, hcoins⟩

/-- There are a polynomial `q` and a constant `c` such that `K^t(x) ≤ k` implies
`rK^{q(t + k)}(x) ≤ k + 2 size(t) + c`. -/
theorem exists_rTimeBoundedAt_le_timeBoundedAt :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ {t k : ℕ} (x : List Bool),
      timeBoundedAt t x ≤ (k : ℕ∞) →
        rTimeBoundedAt (q.eval (t + k)) x ≤ ((k + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨q, c, h⟩ := exists_condRTimeBoundedAt_le_of_timeBoundedAt_le
  refine ⟨q, c, ?_⟩
  intro t k x hK
  simpa [rTimeBoundedAt] using h x [] hK

/-- The logarithm of a polynomial evaluated at an argument bounded exponentially in `k` is
bounded linearly in `k`. -/
private theorem clog_poly_eval_le_linear_of_le_pow
    (q : Polynomial ℕ) :
    ∃ a b : ℕ, ∀ k n : ℕ, n ≤ 2 ^ (k + 1) →
      Nat.clog 2 (q.eval n) ≤ a * k + b := by
  let B := ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i
  let d := q.natDegree
  have heval (m : ℕ) : q.eval m ≤ B * (m + 1) ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
      (Nat.pow_le_pow_right (by omega) hi')
  have hn1 (k n : ℕ) (hn : n ≤ 2 ^ (k + 1)) : n + 1 ≤ 2 ^ (k + 2) := by
    rw [pow_succ]
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨d, Nat.clog 2 (B + 1) + 2 * d, fun k n hn => ?_⟩
  have hpow : (n + 1) ^ d ≤ 2 ^ ((k + 2) * d) := by
    calc
      (n + 1) ^ d ≤ (2 ^ (k + 2)) ^ d := Nat.pow_le_pow_left (hn1 k n hn) d
      _ = 2 ^ ((k + 2) * d) := by rw [← pow_mul]
  have hmain : q.eval n ≤ (B + 1) * (n + 1) ^ d := by
    calc
      q.eval n ≤ B * (n + 1) ^ d := heval n
      _ ≤ B * (n + 1) ^ d + (n + 1) ^ d := Nat.le_add_right _ _
      _ = (B + 1) * (n + 1) ^ d := by ring
  have hbound : q.eval n ≤ 2 ^ (Nat.clog 2 (B + 1) + (k + 2) * d) := by
    calc
      q.eval n ≤ (B + 1) * (n + 1) ^ d := hmain
      _ ≤ 2 ^ Nat.clog 2 (B + 1) * 2 ^ ((k + 2) * d) :=
        Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _) hpow
      _ = 2 ^ (Nat.clog 2 (B + 1) + (k + 2) * d) := by rw [← pow_add]
  calc
    Nat.clog 2 (q.eval n) ≤ Nat.clog 2 (B + 1) + (k + 2) * d :=
      Nat.clog_le_of_le_pow hbound
    _ = d * k + (Nat.clog 2 (B + 1) + 2 * d) := by ring

/-- `rKt(x) ≤ c · Kt(x) + c` for a universal constant `c`. -/
theorem exists_rLevinKt_le_mul_levinKt :
    ∃ c : ℕ, ∀ x : List Bool, rLevinKt x ≤ c * levinKt x + c := by
  obtain ⟨q, c, hq⟩ := exists_rTimeBoundedAt_le_timeBoundedAt
  obtain ⟨a, b, hab⟩ :=
    clog_poly_eval_le_linear_of_le_pow q
  let C := max (a + 3) (c + b + 2)
  refine ⟨C, ?_⟩
  intro x
  let k := levinKtNat x
  obtain ⟨p, s, hx, hps⟩ :=
    (levinKt_le_natCast_iff (x := x) (k := k)).mp (by
      dsimp [k]
      rw [← natCast_levinKtNat x])
  have hp : p.length ≤ k := by omega
  have hclog : Nat.clog 2 s ≤ k := by omega
  have htime : timeBoundedAt s x ≤ (p.length : ℕ∞) :=
    (timeBoundedAt_le_natCast_iff (t := s) (x := x) (k := p.length)).2
      ⟨p, le_rfl, hx⟩
  have hrt : rTimeBoundedAt (q.eval (s + p.length)) x ≤
      ((p.length + 2 * Nat.size s + c : ℕ) : ℕ∞) :=
    hq (t := s) (k := p.length) x htime
  have hs_exp : s ≤ 2 ^ k := by
    exact (Nat.le_pow_clog Nat.one_lt_two s).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hclog)
  have hk_exp : k ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
  have hclock : s + p.length ≤ 2 ^ (k + 1) := by
    calc
      s + p.length ≤ 2 ^ k + k := Nat.add_le_add hs_exp hp
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hk_exp _
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hlog : Nat.clog 2 (q.eval (s + p.length)) ≤ a * k + b :=
    hab k (s + p.length) hclock
  have hsize : Nat.size s ≤ Nat.clog 2 s + 1 := by
    apply Nat.size_le.mpr
    calc
      s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog Nat.one_lt_two s
      _ < 2 ^ (Nat.clog 2 s + 1) := by
        rw [pow_succ]
        have hpos : 0 < 2 ^ Nat.clog 2 s := Nat.pow_pos (by decide)
        omega
  have hlev : rLevinKt x ≤ rTimeBoundedAt (q.eval (s + p.length)) x +
      (Nat.clog 2 (q.eval (s + p.length)) : ℕ∞) := by
    simpa [rLevinKt, rTimeBoundedAt] using
      (condRLevinKt_le_condRTimeBoundedAt_add
        (q.eval (s + p.length)) x [])
  have hlev' : rLevinKt x ≤
      ((p.length + 2 * Nat.size s + c + Nat.clog 2 (q.eval (s + p.length)) : ℕ) : ℕ∞) := by
    calc
      rLevinKt x ≤ rTimeBoundedAt (q.eval (s + p.length)) x +
          (Nat.clog 2 (q.eval (s + p.length)) : ℕ∞) := hlev
      _ ≤ ((p.length + 2 * Nat.size s + c : ℕ) : ℕ∞) +
          (Nat.clog 2 (q.eval (s + p.length)) : ℕ∞) := add_le_add_left hrt _
      _ = ((p.length + 2 * Nat.size s + c +
          Nat.clog 2 (q.eval (s + p.length)) : ℕ) : ℕ∞) := by simp
  have hnum : p.length + 2 * Nat.size s + c + Nat.clog 2 (q.eval (s + p.length)) ≤
      (a + 3) * k + (c + b + 2) := by
    calc
      p.length + 2 * Nat.size s + c + Nat.clog 2 (q.eval (s + p.length)) ≤
          k + 2 * (k + 1) + c + (a * k + b) := by
            have hsiz : Nat.size s ≤ k + 1 := by omega
            omega
      _ = (a + 3) * k + (c + b + 2) := by ring
  have hnum' : (a + 3) * k + (c + b + 2) ≤ C * k + C := by
    dsimp [C]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right k (le_max_left (a + 3) (c + b + 2)))
      (le_max_right (a + 3) (c + b + 2))
  have hbound : rLevinKt x ≤ ((C * k + C : ℕ) : ℕ∞) := by
    exact hlev'.trans (ENat.natCast_le_natCast.mpr (hnum.trans hnum'))
  simpa [k, C, natCast_levinKtNat] using hbound

/-! ### Counting and incompressibility -/

/-- Fewer than `2^k` strings `x` satisfy `rK^t(x | y) < k`. -/
theorem encard_setOf_condRTimeBoundedAt_lt (y : List Bool) (t k : ℕ) :
    {x : List Bool | condRTimeBoundedAt t x y < (k : ℕ∞)}.encard < 2 ^ k := by
  classical
  cases k with
  | zero => simp
  | succ m =>
      let U : Set (List Bool) :=
        {x | condRTimeBoundedAt t x y ≤ (m : ℕ∞)}
      let Short : Set (List Bool) := {p | p.length < m + 1}
      let good : List Bool → List Bool → Finset (Fin t → Bool) := fun p x =>
        Finset.univ.filter fun c =>
          DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn c)) t = some x
      let program : List Bool → List Bool := fun x =>
        if hx : condRTimeBoundedAt t x y ≤ (m : ℕ∞) then
          Classical.choose
            ((condRTimeBoundedAt_le_natCast_iff (t := t) (k := m) (x := x) (y := y)).mp hx)
        else []
      have hset :
          {x : List Bool | condRTimeBoundedAt t x y < ((m + 1 : ℕ) : ℕ∞)} = U := by
        ext x
        simp only [Set.mem_ofPred_eq, U, Nat.cast_succ]
        exact ENat.lt_add_one_iff (ENat.natCast_ne_top m)
      have hSpec (x : List Bool) (hx : condRTimeBoundedAt t x y ≤ (m : ℕ∞)) :
          (program x).length ≤ m ∧
            2 * 2 ^ t ≤ 3 * (good (program x) x).card := by
        simpa only [program, dite_eq_left hx, good] using
          Classical.choose_spec
            ((condRTimeBoundedAt_le_natCast_iff
              (t := t) (k := m) (x := x) (y := y)).mp hx)
      have hinj : Set.InjOn program U := by
        intro x hx x' hx' hpx
        by_contra hne
        let A := good (program x) x
        let B := good (program x') x'
        have hdis : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro c hc hc'
          change c ∈ Finset.univ.filter (fun c =>
            DescriptionMethod.condUniversalTMRunFor (program x)
              (withCoins y (List.ofFn c)) t = some x) at hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          change c ∈ Finset.univ.filter (fun c =>
            DescriptionMethod.condUniversalTMRunFor (program x')
              (withCoins y (List.ofFn c)) t = some x') at hc'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
          have hrun :
              DescriptionMethod.condUniversalTMRunFor (program x)
                (withCoins y (List.ofFn c)) t = some x := by
            exact hc
          have hrun' :
              DescriptionMethod.condUniversalTMRunFor (program x')
                (withCoins y (List.ofFn c)) t = some x' := by
            exact hc'
          rw [← hpx] at hrun'
          exact hne (Option.some.inj (hrun.symm.trans hrun'))
        have hcard : A.card + B.card ≤ 2 ^ t := by
          calc
            A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdis).symm
            _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
            _ = 2 ^ t := by simp
        have hxR : condRTimeBoundedAt t x y ≤ (m : ℕ∞) := by
          simpa [U] using hx
        have hxR' : condRTimeBoundedAt t x' y ≤ (m : ℕ∞) := by
          simpa [U] using hx'
        have hA : 2 * 2 ^ t ≤ 3 * A.card := by
          simpa [A, good] using (hSpec x hxR).2
        have hB : 2 * 2 ^ t ≤ 3 * B.card := by
          simpa [B, good] using (hSpec x' hxR').2
        have hfour : 4 * 2 ^ t ≤ 3 * (A.card + B.card) := by omega
        have hthree : 3 * (A.card + B.card) ≤ 3 * 2 ^ t :=
          Nat.mul_le_mul_left 3 hcard
        have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
        omega
      have hcount : U.encard ≤ Short.encard :=
        Set.encard_le_encard_of_injOn (f := program) (s := U) (t := Short)
          (fun x hx => by
            have hxR : condRTimeBoundedAt t x y ≤ (m : ℕ∞) := by
              simpa [U] using hx
            have hlen := (hSpec x hxR).1
            dsimp [Short]
            exact Nat.lt_succ_of_le hlen)
          hinj
      have hshort : Short.encard + 1 = (2 ^ (m + 1) : ℕ∞) := by
        simpa [Short] using Cslib.BitString.encard_setOf_length_lt_add_one (m + 1)
      have hshort_ne : Short.encard ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at hshort
        exact ENat.top_ne_natCast (2 ^ (m + 1)) hshort
      rw [hset]
      have hlt : U.encard < Short.encard + 1 :=
        (ENat.lt_add_one_iff hshort_ne).2 hcount
      rw [hshort] at hlt
      exact hlt

/-- Twice the number of strings `x` with `pK^t(x | y) < k` is less than `3 · 2^k`. -/
theorem two_mul_encard_setOf_condProbTimeBoundedAt_lt (y : List Bool) (t k : ℕ) :
    2 * {x : List Bool | condProbTimeBoundedAt t x y < (k : ℕ∞)}.encard < 3 * 2 ^ k := by
  classical
  cases k with
  | zero => simp
  | succ m =>
      let U : Set (List Bool) := {x | condProbTimeBoundedAt t x y ≤ (m : ℕ∞)}
      let good : (Fin t → Bool) → Set (List Bool) := fun c =>
        {x | condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)}
      have hset :
          {x : List Bool | condProbTimeBoundedAt t x y < ((m + 1 : ℕ) : ℕ∞)} = U := by
        ext x
        simp only [Set.mem_ofPred_eq, U, Nat.cast_succ]
        exact ENat.lt_add_one_iff (ENat.natCast_ne_top m)
      have hgood_lt (c : Fin t → Bool) :
          (good c).encard < ((2 ^ (m + 1) : ℕ) : ℕ∞) := by
        simpa [good, condTimeBoundedAt, Nat.cast_succ,
          ENat.lt_add_one_iff (ENat.natCast_ne_top m)] using
          (DescriptionMethod.encard_setOf_etimeBoundedComplexity_lt
            (DescriptionMethod.condUniversalTM (withCoins y (List.ofFn c))) t (m + 1))
      have hgood_finite (c : Fin t → Bool) : (good c).Finite := by
        exact Set.encard_lt_top_iff.mp
          (lt_trans (hgood_lt c) (ENat.natCast_lt_top (2 ^ (m + 1))))
      have hU_subset : U ⊆ ⋃ c : Fin t → Bool, good c := by
        intro x hx
        have hcount :=
          (condProbTimeBoundedAt_le_natCast_iff (t := t) (k := m) (x := x) (y := y)).mp hx
        have hpos : 0 < (Finset.univ.filter fun c : Fin t → Bool =>
            condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card := by
          by_contra hzero
          have hzero' : (Finset.univ.filter fun c : Fin t → Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card = 0 :=
            Nat.eq_zero_of_not_pos hzero
          rw [hzero'] at hcount
          have hpow : 0 < 2 ^ t := Nat.two_pow_pos t
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        exact Set.mem_iUnion.mpr ⟨c, (Finset.mem_filter.mp hc).2⟩
      have hU_finite : U.Finite := by
        apply (Set.finite_iUnion hgood_finite).subset
        exact hU_subset
      let F : Finset (List Bool) := hU_finite.toFinset
      have hFmem (x : List Bool) (hx : x ∈ F) : x ∈ U := by
        simpa [F] using hx
      have hcount (x : List Bool) (hx : x ∈ F) :
          2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun c : Fin t → Bool =>
            condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card :=
        (condProbTimeBoundedAt_le_natCast_iff (t := t) (k := m) (x := x) (y := y)).mp
          (hFmem x hx)
      have htotal :
          2 * 2 ^ t * F.card ≤
            3 * (∑ x ∈ F, (Finset.univ.filter fun c : Fin t → Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) := by
        calc
          2 * 2 ^ t * F.card = ∑ x ∈ F, 2 * 2 ^ t := by simp [Nat.mul_comm]
          _ ≤ ∑ x ∈ F, 3 * (Finset.univ.filter fun c : Fin t → Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card := by
            apply Finset.sum_le_sum
            intro x hx
            exact hcount x hx
          _ = 3 * (∑ x ∈ F, (Finset.univ.filter fun c : Fin t → Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) := by
            rw [← Finset.mul_sum]
      have hswap :
          (∑ x ∈ F, (Finset.univ.filter fun c : Fin t → Bool =>
            condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) =
          ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
            (F.filter fun x : List Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card := by
        calc
          (∑ x ∈ F, (Finset.univ.filter fun c : Fin t → Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) =
              ∑ x ∈ F, ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
                if condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)
                  then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.card_filter]
          _ = ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
                ∑ x ∈ F, if condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)
                  then 1 else 0 := Finset.sum_comm
          _ = ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
                (F.filter fun x : List Bool =>
                  condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [Finset.card_filter]
      have hcoinbound (c : Fin t → Bool) :
          (F.filter fun x : List Bool =>
            condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card ≤
              2 ^ (m + 1) - 1 := by
        let A := F.filter fun x : List Bool =>
          condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)
        let B : Set (List Bool) := {x |
          condTimeBoundedAt t x (withCoins y (List.ofFn c)) < ((m + 1 : ℕ) : ℕ∞)}
        have hA_subset : (A : Set (List Bool)) ⊆ B := by
          intro x hx
          have hx' : condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞) := by
            simpa [A] using (Finset.mem_filter.mp hx).2
          change condTimeBoundedAt t x (withCoins y (List.ofFn c)) <
            ((m + 1 : ℕ) : ℕ∞)
          exact (ENat.lt_add_one_iff (ENat.natCast_ne_top m)).2 hx'
        have hencard : (A : Set (List Bool)).encard ≤ B.encard :=
          Set.encard_le_encard hA_subset
        have hB : B.encard < ((2 ^ (m + 1) : ℕ) : ℕ∞) := by
          simpa [B, condTimeBoundedAt] using
            (DescriptionMethod.encard_setOf_etimeBoundedComplexity_lt
              (DescriptionMethod.condUniversalTM (withCoins y (List.ofFn c))) t (m + 1))
        have hA' : (A.card : ℕ∞) ≤ B.encard := by
          simpa only [Set.encard_coe_eq_coe_finsetCard] using hencard
        have hA_lt : A.card < 2 ^ (m + 1) :=
          ENat.natCast_lt_natCast.mp (lt_of_le_of_lt hA' hB)
        simpa [A] using Nat.le_pred_of_lt hA_lt
      have hsumBound :
          (∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
            (F.filter fun x : List Bool =>
              condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) ≤
            2 ^ t * (2 ^ (m + 1) - 1) := by
        calc
          _ ≤ ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)), (2 ^ (m + 1) - 1) := by
            apply Finset.sum_le_sum
            intro c hc
            exact hcoinbound c
          _ = 2 ^ t * (2 ^ (m + 1) - 1) := by simp
      have hmain :
          2 * 2 ^ t * F.card ≤ 3 * (2 ^ t * (2 ^ (m + 1) - 1)) := by
        calc
          2 * 2 ^ t * F.card ≤
              3 * (∑ x ∈ F, (Finset.univ.filter fun c : Fin t → Bool =>
                condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) := htotal
          _ = 3 * (∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
                (F.filter fun x : List Bool =>
                  condTimeBoundedAt t x (withCoins y (List.ofFn c)) ≤ (m : ℕ∞)).card) := by
            rw [hswap]
          _ ≤ 3 * (2 ^ t * (2 ^ (m + 1) - 1)) := Nat.mul_le_mul_left 3 hsumBound
      have hcancel :
          2 ^ t * (2 * F.card) ≤ 2 ^ t * (3 * (2 ^ (m + 1) - 1)) := by
        calc
          2 ^ t * (2 * F.card) = 2 * 2 ^ t * F.card := by ring
          _ ≤ 3 * (2 ^ t * (2 ^ (m + 1) - 1)) := hmain
          _ = 2 ^ t * (3 * (2 ^ (m + 1) - 1)) := by ring
      have hnat : 2 * F.card ≤ 3 * (2 ^ (m + 1) - 1) :=
        (Nat.mul_le_mul_left_iff (Nat.two_pow_pos t)).mp hcancel
      have hpowpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
      have hstrict : 2 * F.card < 3 * 2 ^ (m + 1) := by
        calc
          2 * F.card ≤ 3 * (2 ^ (m + 1) - 1) := hnat
          _ < 3 * 2 ^ (m + 1) := Nat.mul_lt_mul_of_pos_left
            (Nat.sub_lt hpowpos (by decide)) (by decide)
      rw [hset]
      rw [hU_finite.encard_eq_coe_toFinset_card]
      change 2 * (F.card : ℕ∞) < 3 * ((2 : ℕ∞) ^ (m + 1))
      exact_mod_cast hstrict

/-- Fewer than `2^(k+1)` strings `x` satisfy `pK^t(x | y) < k`. -/
theorem encard_setOf_condProbTimeBoundedAt_lt (y : List Bool) (t k : ℕ) :
    {x : List Bool | condProbTimeBoundedAt t x y < (k : ℕ∞)}.encard < 2 ^ (k + 1) := by
  let S : Set (List Bool) := {x | condProbTimeBoundedAt t x y < (k : ℕ∞)}
  have h := two_mul_encard_setOf_condProbTimeBoundedAt_lt y t k
  change 2 * S.encard < 3 * (2 : ℕ∞) ^ k at h
  have hne : S.encard ≠ ⊤ := by
    intro he
    rw [he] at h
    simp at h
  have hS : S.Finite := Set.encard_ne_top_iff.mp hne
  have hNat : 2 * hS.toFinset.card < 3 * 2 ^ k := by
    rw [hS.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpw : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_add]
    norm_num
    ring
  have hsmall : hS.toFinset.card < 2 ^ (k + 1) := by
    rw [hpw]
    omega
  change S.encard < (2 : ℕ∞) ^ (k + 1)
  rw [hS.encard_eq_coe_toFinset_card]
  exact_mod_cast hsmall

/-- Fewer than `2^(k+1)` strings `x` satisfy `pK^t(x) < k`. -/
theorem encard_setOf_probTimeBoundedAt_lt (t k : ℕ) :
    {x : List Bool | probTimeBoundedAt t x < (k : ℕ∞)}.encard < 2 ^ (k + 1) :=
  encard_setOf_condProbTimeBoundedAt_lt [] t k

private lemma card_condTimeBoundedAt_le_lt_pow_two
    (t n k : ℕ) (y : List Bool) (c : Fin t → Bool)
    (s : Finset (Cslib.BitString n)) :
    (s.filter fun x : Cslib.BitString n =>
      condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)).card ≤
        2 ^ (k + 1) - 1 := by
  classical
  let A := s.filter fun x : Cslib.BitString n =>
    condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)
  let B : Set (List Bool) := {w | condTimeBoundedAt t w (withCoins y (List.ofFn c)) <
    ((k + 1 : ℕ) : ℕ∞)}
  have hle : (A : Set (Cslib.BitString n)).encard ≤ B.encard := by
    apply Set.encard_le_encard_of_injOn (f := List.ofFn)
    · intro x hx
      change x ∈ A at hx
      simp only [A, Finset.mem_filter] at hx
      exact (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).2 hx.2
    · intro x hx x' hx' hxx'
      exact List.ofFn_injective hxx'
  have hle' : (A.card : ℕ∞) ≤ B.encard := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using hle
  have hB : B.encard < (2 ^ (k + 1) : ℕ∞) := by
    simpa [B, condTimeBoundedAt] using
      (DescriptionMethod.encard_setOf_etimeBoundedComplexity_lt
        (DescriptionMethod.condUniversalTM (withCoins y (List.ofFn c))) t (k + 1))
  have hlt : A.card < 2 ^ (k + 1) :=
    ENat.natCast_lt_natCast.mp (lt_of_le_of_lt hle' hB)
  exact Nat.le_pred_of_lt hlt

open Classical in
/-- For every quantile `num / den`, the number `N` of `n`-bit strings whose `num / den` coin
quantile of `K^t(· | y, r)` is below `m` satisfies `num · N ≤ den · (2^m - 1)`. -/
theorem num_mul_card_coinQuantile_condTimeBoundedAt_lt_le
    (num den t n m : ℕ) (y : List Bool) :
    num * (Finset.univ.filter fun x : Cslib.BitString n =>
      coinQuantile t num den (fun r => condTimeBoundedAt t (List.ofFn x) (withCoins y r)) <
        (m : ℕ∞)).card ≤ den * (2 ^ m - 1) := by
  classical
  cases m with
  | zero => simp
  | succ k =>
    let F : Finset (Cslib.BitString n) := Finset.univ.filter fun x =>
      coinQuantile t num den
        (fun r => condTimeBoundedAt t (List.ofFn x) (withCoins y r)) <
          ((k + 1 : ℕ) : ℕ∞)
    let G : Cslib.BitString n → Finset (Fin t → Bool) := fun x =>
      Finset.univ.filter fun c =>
        condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤ (k : ℕ∞)
    have hcount (x : Cslib.BitString n) (hx : x ∈ F) :
        num * 2 ^ t ≤ den * (G x).card := by
      have hq : coinQuantile t num den
          (fun r => condTimeBoundedAt t (List.ofFn x) (withCoins y r)) <
            ((k + 1 : ℕ) : ℕ∞) := by
        simpa [F] using (Finset.mem_filter.mp hx).2
      have hq' : coinQuantile t num den
          (fun r => condTimeBoundedAt t (List.ofFn x) (withCoins y r)) ≤ (k : ℕ∞) :=
        (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp (by simpa using hq)
      have hthreshold := (coinQuantile_le_natCast_iff t num den
        (fun r => condTimeBoundedAt t (List.ofFn x) (withCoins y r)) k).mp hq'
      simpa [G] using hthreshold
    have hsum :
        (∑ x ∈ F, num * 2 ^ t) ≤ ∑ x ∈ F, den * (G x).card := by
      apply Finset.sum_le_sum
      intro x hx
      exact hcount x hx
    have htotal : num * 2 ^ t * F.card ≤ den * (∑ x ∈ F, (G x).card) := by
      calc
        num * 2 ^ t * F.card = ∑ x ∈ F, num * 2 ^ t := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ F, den * (G x).card := hsum
        _ = den * (∑ x ∈ F, (G x).card) := by rw [← Finset.mul_sum]
    have hswap :
        (∑ x ∈ F, (G x).card) =
          ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
            (F.filter fun x : Cslib.BitString n =>
              condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
                (k : ℕ∞)).card := by
      dsimp only [G]
      calc
        (∑ x ∈ F, (Finset.univ.filter fun c : Fin t → Bool =>
            condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
              (k : ℕ∞)).card) =
            ∑ x ∈ F, ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
              if condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
                  (k : ℕ∞) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.card_filter]
        _ = ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
              ∑ x ∈ F, if condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
                  (k : ℕ∞) then 1 else 0 := Finset.sum_comm
        _ = ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
              (F.filter fun x : Cslib.BitString n =>
                condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
                  (k : ℕ∞)).card := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.card_filter]
    have hsumBound :
        (∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
          (F.filter fun x : Cslib.BitString n =>
            condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
              (k : ℕ∞)).card) ≤
          2 ^ t * (2 ^ (k + 1) - 1) := by
      calc
        (∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
            (F.filter fun x : Cslib.BitString n =>
              condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
                (k : ℕ∞)).card) ≤
            ∑ c ∈ (Finset.univ : Finset (Fin t → Bool)), (2 ^ (k + 1) - 1) := by
          apply Finset.sum_le_sum
          intro c hc
          exact card_condTimeBoundedAt_le_lt_pow_two
            t n k y c F
        _ = 2 ^ t * (2 ^ (k + 1) - 1) := by simp
    have hmain :
        num * 2 ^ t * F.card ≤ den * (2 ^ t * (2 ^ (k + 1) - 1)) := by
      calc
        num * 2 ^ t * F.card ≤ den * (∑ x ∈ F, (G x).card) := htotal
        _ = den * (∑ c ∈ (Finset.univ : Finset (Fin t → Bool)),
            (F.filter fun x : Cslib.BitString n =>
              condTimeBoundedAt t (List.ofFn x) (withCoins y (List.ofFn c)) ≤
                (k : ℕ∞)).card) := by rw [hswap]
        _ ≤ den * (2 ^ t * (2 ^ (k + 1) - 1)) := Nat.mul_le_mul_left den hsumBound
    have hcancel :
        2 ^ t * (num * F.card) ≤ 2 ^ t * (den * (2 ^ (k + 1) - 1)) := by
      calc
        2 ^ t * (num * F.card) = num * 2 ^ t * F.card := by ring
        _ ≤ den * (2 ^ t * (2 ^ (k + 1) - 1)) := hmain
        _ = 2 ^ t * (den * (2 ^ (k + 1) - 1)) := by ring
    have hresult : num * F.card ≤ den * (2 ^ (k + 1) - 1) :=
      (Nat.mul_le_mul_left_iff (Nat.two_pow_pos t)).mp hcancel
    simpa [F] using hresult

/-- Every length `n` has a string `x` with `pK^t(x | y) ≥ n - 1`. -/
theorem exists_length_eq_le_condProbTimeBoundedAt (t : ℕ) (y : List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ((n - 1 : ℕ) : ℕ∞) ≤ condProbTimeBoundedAt t x y := by
  by_cases hn : n = 0
  · subst n
    exact ⟨[], by simp, bot_le⟩
  · have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let bad : Finset (Cslib.BitString n) := Finset.univ.filter fun x =>
      coinQuantile t 2 3
        (fun r => condTimeBoundedAt t (List.ofFn x) (withCoins y r)) <
          ((n - 1 : ℕ) : ℕ∞)
    have hbad : 2 * bad.card ≤ 3 * (2 ^ (n - 1) - 1) := by
      simpa [bad] using
        (num_mul_card_coinQuantile_condTimeBoundedAt_lt_le 2 3 t n (n - 1) y)
    have hp : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      calc
        2 ^ n = 2 ^ (n - 1 + 1) := congrArg (fun k => 2 ^ k) hsub.symm
        _ = 2 ^ (n - 1) * 2 := by rw [pow_succ]
        _ = 2 * 2 ^ (n - 1) := by omega
    have hsmall : bad.card < 2 ^ n := by
      rw [hpow]
      omega
    have hcard : bad.card < (Finset.univ : Finset (Cslib.BitString n)).card := by
      simpa using hsmall
    obtain ⟨v, hv, hvbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨List.ofFn v, ?_, ?_⟩
    · simp
    · change ((n - 1 : ℕ) : ℕ∞) ≤
        coinQuantile t 2 3
          (fun r => condTimeBoundedAt t (List.ofFn v) (withCoins y r))
      apply le_of_not_gt
      intro hvlt
      apply hvbad
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩

/-! ### Computable list folds -/

/-- If `f`, `g` are computable and `h` is computable in two arguments, then the left fold
`a ↦ (f a).foldl (fun s b => h a (s, b)) (g a)` is computable. -/
theorem computable_list_foldl {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable₂ fun a (p : ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((f a)[p.1]?) p.2 (fun b => h a (p.2, b)) := by
    refine Computable.option_casesOn
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) ?_
    exact (hh.comp (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd)).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hf) hg hstep).of_eq fun a => ?_
  suffices H : ∀ n, Nat.rec (motive := fun _ => σ) (g a)
      (fun y IH => Option.casesOn (motive := fun _ => σ) ((f a)[y]?) IH (fun b => h a (IH, b))) n =
      ((f a).take n).foldl (fun s b => h a (s, b)) (g a) by
    simpa using H (f a).length
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ih, List.take_add_one, List.foldl_append]
    cases (f a)[n]? <;> simp

/-- `a ↦ (f a).map (g a)` is computable for computable `f` and `g`. -/
theorem computable_list_map {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have hstepFun : Computable fun q : α × (List σ × β) =>
      q.2.1 ++ [g q.1 q.2.2] := by
    exact Computable.list_concat.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
  have hstep : Computable₂ fun a (p : List σ × β) => p.1 ++ [g a p.2] :=
    hstepFun.to₂
  have hfold := computable_list_foldl hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  have hfoldEq (l : List β) (acc : List σ) :
      l.foldl (fun s b => s ++ [g a b]) acc = acc ++ l.map (g a) := by
    induction l generalizing acc with
    | nil => simp
    | cons b bs ih =>
        rw [List.foldl_cons, ih, List.map_cons]
        simp [List.append_assoc]
  simpa using hfoldEq (f a) []

/-- `a ↦ (f a).flatMap (g a)` is computable for computable `f` and `g`. -/
theorem computable_list_flatMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).flatMap (g a) := by
  have hstep : Computable₂ fun a (p : List σ × β) => p.1 ++ g a p.2 := by
    refine (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  have hfold := computable_list_foldl hf (Computable.const ([] : List σ)) hstep
  have hfoldEq (a : α) (l : List β) (acc : List σ) :
      l.foldl (fun s b => s ++ g a b) acc = acc ++ l.flatMap (g a) := by
    induction l generalizing acc with
    | nil => simp
    | cons b l ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [List.flatMap_cons, List.append_assoc]
  refine hfold.of_eq fun a => ?_
  simpa using hfoldEq a (f a) []

/-- `a ↦ (f a).filterMap (g a)` is computable for computable `f` and `g`. -/
theorem computable_list_filterMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → Option σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).filterMap (g a) := by
  have hstep : Computable₂ fun a (p : List σ × β) => p.1 ++ (g a p.2).toList := by
    have hgo : Computable fun z : α × (List σ × β) => g z.1 z.2.2 :=
      hg.comp Computable.fst (Computable.snd.comp Computable.snd)
    have hbranch : Computable₂ fun z : α × (List σ × β) => fun x : σ => z.2.1 ++ [x] := by
      exact (Computable.list_concat.comp
        (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
    have hstepRaw : Computable fun z : α × (List σ × β) =>
        z.2.1 ++ (g z.1 z.2.2).toList := by
      refine (Computable.option_casesOn hgo (Computable.fst.comp Computable.snd) hbranch).of_eq ?_
      intro z
      cases g z.1 z.2.2 <;> simp
    exact hstepRaw.to₂
  have hfold (a : α) : ∀ (l : List β) (s : List σ),
      l.foldl (fun s b => s ++ (g a b).toList) s = s ++ l.filterMap (g a) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons b l ih =>
        intro s
        rw [List.foldl_cons, ih]
        cases h : g a b <;> simp [h, List.append_assoc]
  apply (computable_list_foldl hf (Computable.const []) hstep).of_eq
  intro a
  simpa using (hfold a (f a) [])

/-- `a ↦ (f a).filter (p a)` is computable for computable `f` and `p`. -/
theorem computable_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).filter (p a) := by
  have hstep : Computable₂ fun a (sb : List β × β) =>
      if p a sb.2 then sb.1 ++ [sb.2] else sb.1 := by
    have hc : Computable fun q : α × (List β × β) => p q.1 q.2.2 :=
      hp.comp Computable.fst (Computable.snd.comp (Computable.snd.comp Computable.id))
    have ht : Computable fun q : α × (List β × β) => q.2.1 ++ [q.2.2] :=
      Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)
    have hf' : Computable fun q : α × (List β × β) => q.2.1 :=
      Computable.fst.comp Computable.snd
    apply Computable₂.mk
    exact (Computable.cond hc ht hf').of_eq fun q => by
      cases p q.1 q.2.2 <;> rfl
  have hfold : Computable fun a => (f a).foldl
      (fun s b => if p a b then s ++ [b] else s) ([] : List β) :=
    computable_list_foldl hf (Computable.const []) hstep
  refine hfold.of_eq fun a => ?_
  have hidentity : ∀ l acc : List β,
      l.foldl (fun s b => if p a b then s ++ [b] else s) acc = acc ++ l.filter (p a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
        intro acc
        simp only [List.foldl_cons, List.filter_cons, ih]
        by_cases hb : p a b <;> simp [hb, List.append_assoc]
  simpa using hidentity (f a) []

/-- `a ↦ (f a).countP (p a)` is computable for computable `f` and `p`. -/
theorem computable_list_countP {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).countP (p a) := by
  have hstep : Computable₂ fun a (s : ℕ × β) =>
      if p a s.2 then s.1 + 1 else s.1 := by
    apply Computable₂.mk
    refine (Computable.cond
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.snd)).of_eq ?_
    intro ⟨a, s⟩
    cases p a s.2 <;> rfl
  have hfold : Computable fun a =>
      (f a).foldl (fun s b => if p a b then s + 1 else s) 0 :=
    computable_list_foldl hf (Computable.const 0) hstep
  have hcount (a : α) : ∀ l : List β, ∀ n : ℕ,
      l.foldl (fun s b => if p a b then s + 1 else s) n = n + l.countP (p a) := by
    intro l
    induction l with
    | nil =>
        intro n
        simp
    | cons b l ih =>
        intro n
        rw [List.foldl_cons, ih]
        by_cases h : p a b <;>
          simp [h, Nat.add_comm, Nat.add_left_comm]
  refine hfold.of_eq fun a => ?_
  simpa using hcount a (f a) 0

/-- `a ↦ (f a).any (p a)` is computable for computable `f` and `p`. -/
theorem computable_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).any (p a) := by
  have hstep : Computable₂ fun a (q : Bool × β) => q.1 || p a q.2 := by
    refine (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  have hfold := computable_list_foldl hf (Computable.const false) hstep
  have hfoldEq (a : α) (l : List β) (b : Bool) :
      l.foldl (fun acc x => acc || p a x) b = (b || l.any (p a)) := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      simp only [Bool.or_assoc]
  refine hfold.of_eq fun a => ?_
  simpa only [Bool.false_or] using hfoldEq a (f a) false

/-! ### Enumerating the strings of small `pK^t` -/

/-- The list of all `2^m` bit strings of length `m`. -/
def wordsList : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (wordsList m).map (false :: ·) ++ (wordsList m).map (true :: ·)

/-- The list of all bit strings of length at most `k`. -/
def wordsUpTo (k : ℕ) : List (List Bool) :=
  (List.range (k + 1)).flatMap wordsList

/-- The strings `z`, without repetition, for which at least two thirds of the coin strings
`r ∈ {0,1}^t` admit a program of length at most `k` outputting `z` within `t` steps with empty
condition. The program may depend on `r`. -/
def probHeavyList (k t : ℕ) : List (List Bool) :=
  let coins := wordsList t
  let progs := wordsUpTo k
  let cands := (coins.flatMap fun r =>
    progs.filterMap fun p => DescriptionMethod.condUniversalTMRunFor p (withCoins [] r) t).eraseDups
  cands.filter fun z =>
    decide (2 * 2 ^ t ≤ 3 * coins.countP fun r =>
      progs.any fun p => DescriptionMethod.condUniversalTMRunFor p (withCoins [] r) t == some z)

private theorem mem_probHeavyList_iff_wordsList_mem (m : ℕ) {w : List Bool} :
    w ∈ wordsList m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
      cases w with
      | nil => simp [wordsList]
      | cons b w => simp [wordsList]
  | succ m ih =>
      cases w with
      | nil => simp [wordsList]
      | cons b w =>
          cases b <;> simp [wordsList, ih]

private theorem mem_probHeavyList_iff_wordsList_nodup (m : ℕ) :
    (wordsList m).Nodup := by
  induction m with
  | zero => simp [wordsList]
  | succ m ih =>
      apply List.Nodup.append
      · exact ih.map (by intro a b h; exact (List.cons.inj h).2)
      · exact ih.map (by intro a b h; exact (List.cons.inj h).2)
      · intro a ha hb
        obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        obtain ⟨b', hb', hab⟩ := List.mem_map.mp hb
        cases hab

private theorem mem_probHeavyList_iff_wordsUpTo_mem (k : ℕ) {p : List Bool} :
    p ∈ wordsUpTo k ↔ p.length ≤ k := by
  unfold wordsUpTo
  constructor
  · intro hp
    obtain ⟨n, hn, hp⟩ := List.mem_flatMap.mp hp
    have hlen := (mem_probHeavyList_iff_wordsList_mem n).mp hp
    simp only [List.mem_range] at hn
    omega
  · intro hp
    apply List.mem_flatMap.mpr
    refine ⟨p.length, List.mem_range.mpr ?_, ?_⟩
    · omega
    · exact (mem_probHeavyList_iff_wordsList_mem p.length).mpr rfl

private theorem mem_probHeavyList_iff_wordsList_countP (t : ℕ) (P : List Bool → Bool) :
    (wordsList t).countP P =
      (Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card := by
  have hsets : (wordsList t).toFinset = (Cslib.BitString.enumList t).toFinset := by
    ext w
    simp only [List.mem_toFinset, mem_probHeavyList_iff_wordsList_mem,
      Cslib.BitString.mem_enumList]
  calc
    (wordsList t).countP P =
        (Finset.filter (fun w => P w = true) (wordsList t).toFinset).card := by
          simpa using (mem_probHeavyList_iff_wordsList_nodup t).card_eq_countP
            (P := fun w => P w = true) |>.symm
    _ = (Finset.filter (fun w => P w = true) (Cslib.BitString.enumList t).toFinset).card := by
          rw [hsets]
    _ = (Cslib.BitString.enumList t).countP P := by
          simpa using (Cslib.BitString.nodup_enumList t).card_eq_countP
            (P := fun w => P w = true)
    _ = (Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card := by
          exact Cslib.BitString.countP_enumList t P

private theorem mem_probHeavyList_iff_progAny {k t : ℕ} {x r : List Bool} :
    (wordsUpTo k).any
        (fun p => DescriptionMethod.condUniversalTMRunFor p (withCoins [] r) t == some x) = true ↔
      condTimeBoundedAt t x (withCoins [] r) ≤ (k : ℕ∞) := by
  rw [List.any_eq_true, condTimeBoundedAt_le_natCast_iff]
  constructor
  · rintro ⟨p, hp, hr⟩
    have hlen := (mem_probHeavyList_iff_wordsUpTo_mem k).mp hp
    have hrun : DescriptionMethod.condUniversalTMRunFor p (withCoins [] r) t = some x :=
      beq_iff_eq.mp hr
    refine ⟨p, hlen, ?_⟩
    rw [DescriptionMethod.condUniversalTM_runFor]
    exact Option.mem_def.mpr hrun
  · rintro ⟨p, hp, hmem⟩
    have hlen := (mem_probHeavyList_iff_wordsUpTo_mem k).mpr hp
    have hrun : DescriptionMethod.condUniversalTMRunFor p (withCoins [] r) t = some x := by
      apply Option.mem_def.mp
      simpa only [DescriptionMethod.condUniversalTM_runFor] using hmem
    refine ⟨p, hlen, ?_⟩
    exact beq_iff_eq.mpr hrun

/-- `x` is listed in `probHeavyList k t` iff `pK^t(x) ≤ k`. -/
theorem mem_probHeavyList_iff {k t : ℕ} {x : List Bool} :
    x ∈ probHeavyList k t ↔ probTimeBoundedAt t x ≤ (k : ℕ∞) := by
  classical
  let coins := wordsList t
  let progs := wordsUpTo k
  let run : List Bool → List Bool → Option (List Bool) := fun p r =>
    DescriptionMethod.condUniversalTMRunFor p (withCoins [] r) t
  let progAny : List Bool → Bool := fun r => progs.any (fun p => run p r == some x)
  let cands := (coins.flatMap fun r => progs.filterMap fun p => run p r).eraseDups
  have hmajority :
      2 * 2 ^ t ≤ 3 * coins.countP progAny ↔
        probTimeBoundedAt t x ≤ (k : ℕ∞) := by
    rw [mem_probHeavyList_iff_wordsList_countP]
    have hfilter :
        (Finset.univ.filter fun c : Fin t → Bool => progAny (List.ofFn c) = true) =
          (Finset.univ.filter fun c : Fin t → Bool =>
            condTimeBoundedAt t x (withCoins [] (List.ofFn c)) ≤ (k : ℕ∞)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_probHeavyList_iff_progAny
    rw [hfilter]
    simpa [probTimeBoundedAt] using
      (condProbTimeBoundedAt_le_natCast_iff (t := t) (k := k) (x := x) (y := [])).symm
  change x ∈ cands.filter (fun z => decide
      (2 * 2 ^ t ≤ 3 * coins.countP (fun r => progs.any (fun p => run p r == some z)))) ↔ _
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact hmajority.mp (by simpa [progAny] using h)
  · intro hx
    refine ⟨?_, hmajority.mpr hx⟩
    have hpos : 0 < (Finset.univ.filter fun c : Fin t → Bool =>
        progAny (List.ofFn c) = true).card := by
      have hp := Nat.two_pow_pos t
      have h := hmajority.mpr hx
      rw [mem_probHeavyList_iff_wordsList_countP] at h
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    have hprog : progAny (List.ofFn c) = true := (Finset.mem_filter.mp hc).2
    obtain ⟨p, hp, hr⟩ := List.any_eq_true.mp hprog
    have hrun : run p (List.ofFn c) = some x := beq_iff_eq.mp hr
    apply List.mem_eraseDups.mpr
    apply List.mem_flatMap.mpr
    refine ⟨List.ofFn c, ?_, ?_⟩
    · exact (mem_probHeavyList_iff_wordsList_mem t).mpr (by simp)
    · apply List.mem_filterMap.mpr
      exact ⟨p, hp, hrun⟩

/-- Fewer than `3 · 2^k` strings have `pK^t ≤ k`. -/
theorem length_probHeavyList_lt (k t : ℕ) :
    (probHeavyList k t).length < 3 * 2 ^ k := by
  classical
  have hnd : (probHeavyList k t).Nodup := by
    unfold probHeavyList
    exact List.nodup_eraseDups.filter _
  let S : Set (List Bool) := (probHeavyList k t).toFinset
  have hSencard : S.encard = ((probHeavyList k t).length : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd]
  let U : Set (List Bool) :=
    {x | condProbTimeBoundedAt t x [] < ((k + 1 : ℕ) : ℕ∞)}
  have hsub : S ⊆ U := by
    intro x hx
    have hxmem : x ∈ probHeavyList k t := by
      simpa [S] using hx
    have hxprob : probTimeBoundedAt t x ≤ (k : ℕ∞) :=
      (mem_probHeavyList_iff.mp hxmem)
    have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.lt_succ_self k
    change condProbTimeBoundedAt t x [] < ((k + 1 : ℕ) : ℕ∞)
    exact lt_of_le_of_lt (by simpa [probTimeBoundedAt] using hxprob) hlt
  have hcount := two_mul_encard_setOf_condProbTimeBoundedAt_lt [] t (k + 1)
  change 2 * U.encard < 3 * (2 : ℕ∞) ^ (k + 1) at hcount
  have hbound : 2 * S.encard < 3 * (2 : ℕ∞) ^ (k + 1) := by
    exact (mul_le_mul_right (Set.encard_le_encard hsub) 2).trans_lt hcount
  have hNat : 2 * (probHeavyList k t).length < 3 * 2 ^ (k + 1) := by
    have hbound' :
        ((2 * (probHeavyList k t).length : ℕ) : ℕ∞) <
          ((3 * 2 ^ (k + 1) : ℕ) : ℕ∞) := by
      simpa [hSencard] using hbound
    exact_mod_cast hbound'
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ]
    ring
  rw [hp] at hNat
  omega

/-- The universal conditional run remains computable when its time and condition are selected
from an indexed list-enumeration input. -/
private theorem computable_indexed_condUniversalTMRunFor :
    Computable₂ fun q : (ℕ × ℕ) × List Bool => fun p : List Bool =>
      DescriptionMethod.condUniversalTMRunFor p q.2 q.1.2 := by
  have hRun : Computable fun pyt : List Bool × (List Bool × ℕ) =>
      DescriptionMethod.condUniversalTMRunFor pyt.1 pyt.2.1 pyt.2.2 := by
    have hPT : Turing.MultiTapeTM.ComputableInPolyTime
        (fun pyt : List Bool × (List Bool × ℕ) =>
          DescriptionMethod.condUniversalTMRunFor pyt.1 pyt.2.1 pyt.2.2)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary))
        (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits) :=
      DescriptionMethod.computableInPolyTime_condUniversalTMRunFor
    have hInput : Computable
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)) :=
      Turing.MultiTapeTM.computable_encProd Computable.id
        (Turing.MultiTapeTM.computable_encProd Computable.id
          Turing.MultiTapeTM.computable_encUnary)
    have hDecode : Primrec fun w : List Bool =>
        if w.head? = some true then some w.tail else none := by
      exact (Primrec.cond
        (Primrec.eq.comp Primrec.list_head? (Primrec.const (some true))).decide
        (Primrec.option_some.comp Primrec.list_tail)
        (Primrec.const none)).of_eq fun _ => by simp [Bool.cond_eq_ite]
    have hDecodeLeftInverse (o : Option (List Bool)) :
        (if (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits o).head? = some true
          then some (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits o).tail
          else none) = o := by
      cases o <;> simp [Turing.MultiTapeTM.encOption_none,
        Turing.MultiTapeTM.encOption_some]
    exact hPT.isComputable.computable hInput hDecode.to_comp hDecodeLeftInverse
  have hInput : Computable fun u : ((ℕ × ℕ) × List Bool) × List Bool =>
      (u.2, (u.1.2, u.1.1.2)) := by
    exact Computable.pair Computable.snd <| Computable.pair
      (Computable.snd.comp Computable.fst)
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  apply Computable₂.mk
  exact (hRun.comp hInput).of_eq fun ⟨q, p⟩ => rfl

/-- The conditional universal run is computable with the tuple input encoding used here. -/
private theorem computable_condUniversalTMRunFor_tuple :
    Computable fun pyt : List Bool × (List Bool × ℕ) =>
      DescriptionMethod.condUniversalTMRunFor pyt.1 pyt.2.1 pyt.2.2 := by
  apply DescriptionMethod.computableInPolyTime_condUniversalTMRunFor.isComputable.computable
  · exact Turing.MultiTapeTM.computable_encProd Computable.id
      (Turing.MultiTapeTM.computable_encProd Computable.id
        Turing.MultiTapeTM.computable_encUnary)
  · exact Computable.cond
      ((Primrec.eq.comp Primrec.list_head? (Primrec.const (some true))).decide.to_comp)
      (Primrec.option_some.to_comp.comp Primrec.list_tail.to_comp)
      (Computable.const none)
  · intro o
    cases o <;> simp [Turing.MultiTapeTM.encOption]

/-- Comparing the conditional universal run with a proposed output word is computable. -/
private theorem computable_run_eq_some :
    Computable₂ fun q : (ℕ × ℕ) × (List Bool × List Bool) => fun p : List Bool =>
      DescriptionMethod.condUniversalTMRunFor p q.2.1 q.1.2 == some q.2.2 := by
  have hRunBase : Computable₂ fun p : List Bool => fun yt : List Bool × ℕ =>
      DescriptionMethod.condUniversalTMRunFor p yt.1 yt.2 :=
    Computable₂.mk computable_condUniversalTMRunFor_tuple
  have hProgram : Computable₂ fun (_ : (ℕ × ℕ) × (List Bool × List Bool)) =>
      fun p : List Bool => p := by
    apply Computable₂.mk
    exact Computable.snd
  have hConditionTime : Computable₂ fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
      fun _ : List Bool => (q.2.1, q.1.2) := by
    apply Computable₂.mk
    exact Computable.pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hRun : Computable₂ fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
      fun p : List Bool => DescriptionMethod.condUniversalTMRunFor p q.2.1 q.1.2 :=
    Computable₂.comp₂
      (f := fun p : List Bool => fun yt : List Bool × ℕ =>
        DescriptionMethod.condUniversalTMRunFor p yt.1 yt.2)
      (g := fun (_ : (ℕ × ℕ) × (List Bool × List Bool)) (p : List Bool) => p)
      (h := fun q : (ℕ × ℕ) × (List Bool × List Bool) => fun _ : List Bool =>
        (q.2.1, q.1.2))
      hRunBase hProgram hConditionTime
  have hSome : Computable₂ fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
      fun _ : List Bool => some q.2.2 := by
    apply Computable₂.mk
    exact Primrec.option_some.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hTest : Computable₂ fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
      fun p : List Bool => decide (DescriptionMethod.condUniversalTMRunFor p q.2.1 q.1.2 =
        some q.2.2) :=
    (Primrec.eq.decide.to_comp).comp₂ hRun hSome
  apply Computable₂.mk
  exact (show Computable fun u :
      (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) =>
        decide (DescriptionMethod.condUniversalTMRunFor u.2 u.1.2.1 u.1.1.2 =
          some u.1.2.2) from hTest).of_eq fun ⟨q, p⟩ =>
      (Bool.beq_eq_decide_eq _ _).symm

/-- `probHeavyList` is computable. -/
theorem computable_probHeavyList : Computable₂ probHeavyList := by
  let run : List Bool → List Bool → ℕ → Option (List Bool) :=
    fun p y t => DescriptionMethod.condUniversalTMRunFor p y t
  have hWithCoins : Computable fun r : List Bool => withCoins [] r := by
    change Computable (fun r : List Bool => Turing.MultiTapeTM.delimit [] ++ r)
    exact Computable.list_append.comp (Computable.const (Turing.MultiTapeTM.delimit []))
      Computable.id
  have hConsFalse : Primrec fun w : List Bool => false :: w :=
    Primrec.list_cons.comp (Primrec.const false) Primrec.id
  have hConsTrue : Primrec fun w : List Bool => true :: w :=
    Primrec.list_cons.comp (Primrec.const true) Primrec.id
  have hMapFalse : Primrec fun L : List (List Bool) => L.map (false :: ·) :=
    Primrec.list_map Primrec.id (Primrec₂.mk (hConsFalse.comp Primrec.snd))
  have hMapTrue : Primrec fun L : List (List Bool) => L.map (true :: ·) :=
    Primrec.list_map Primrec.id (Primrec₂.mk (hConsTrue.comp Primrec.snd))
  have hStep : Primrec fun L : List (List Bool) => L.map (false :: ·) ++ L.map (true :: ·) :=
    (Primrec.list_append.comp hMapFalse hMapTrue).of_eq fun _ => rfl
  have hStep₂ : Primrec₂ fun (_ : ℕ) (L : List (List Bool)) =>
      L.map (false :: ·) ++ L.map (true :: ·) :=
    Primrec₂.mk (hStep.comp Primrec.snd)
  have hWordsList : Primrec wordsList := by
    have hrec : Primrec (Nat.rec (motive := fun _ => List (List Bool)) [[]]
        (fun _ IH => IH.map (false :: ·) ++ IH.map (true :: ·))) :=
      Primrec.nat_rec₁ [[]] hStep₂
    refine hrec.of_eq fun m => ?_
    induction m with
    | zero => rfl
    | succ m ih => simp [wordsList, ih]
  have hWordsUpTo : Primrec wordsUpTo := by
    have hrange : Primrec fun k : ℕ => List.range (k + 1) :=
      Primrec.list_range.comp (Primrec.succ.comp Primrec.id)
    have hflat : Primrec fun k : ℕ => (List.range (k + 1)).flatMap wordsList :=
      Primrec.list_flatMap hrange (Primrec₂.mk (hWordsList.comp Primrec.snd))
    exact hflat.of_eq fun _ => rfl
  have hCoins : Computable fun a : ℕ × ℕ => wordsList a.2 :=
    hWordsList.to_comp.comp Computable.snd
  have hProgs : Computable fun a : ℕ × ℕ => wordsUpTo a.1 :=
    hWordsUpTo.to_comp.comp Computable.fst
  have hWithCoins₂ : Computable₂ fun (_ : ℕ × ℕ) (r : List Bool) => withCoins [] r := by
    apply Computable₂.mk
    exact hWithCoins.comp Computable.snd
  let encodedCoins : ℕ × ℕ → List (List Bool) := fun a =>
    (wordsList a.2).map (withCoins [])
  have hEncodedCoins : Computable encodedCoins :=
    computable_list_map hCoins hWithCoins₂
  have hInnerPred : Computable₂ fun q : (ℕ × ℕ) × List Bool => fun p : List Bool =>
      run p q.2 q.1.2 := computable_indexed_condUniversalTMRunFor
  have hInner : Computable fun q : (ℕ × ℕ) × List Bool =>
      (wordsUpTo q.1.1).filterMap fun p => run p q.2 q.1.2 :=
    computable_list_filterMap (hProgs.comp Computable.fst) hInnerPred
  have hCandRaw : Computable fun a : ℕ × ℕ =>
      (encodedCoins a).flatMap fun y =>
        (wordsUpTo a.1).filterMap fun p => run p y a.2 := by
    exact computable_list_flatMap hEncodedCoins hInner.to₂
  have hAnyPred : Computable₂ fun q : List (List Bool) × List Bool => fun b : List Bool =>
      decide (q.2 = b) := by
    apply Computable₂.mk
    exact (Primrec.eq.decide.to_comp).comp (Computable.snd.comp Computable.fst) Computable.snd
  let seen : List (List Bool) × List Bool → Bool := fun q =>
    q.1.any fun b => decide (q.2 = b)
  have hAny : Computable seen :=
    computable_list_any Computable.fst hAnyPred
  have hEraseStep : Computable₂ fun (_ : ℕ × ℕ)
      (q : List (List Bool) × List Bool) =>
        if seen q then q.1 else q.1 ++ [q.2] := by
    apply Computable₂.mk
    have hq : Computable fun u : (ℕ × ℕ) × (List (List Bool) × List Bool) => u.2.1 :=
      Computable.fst.comp Computable.snd
    have happend : Computable fun u : (ℕ × ℕ) × (List (List Bool) × List Bool) =>
        u.2.1 ++ [u.2.2] :=
      Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)
    exact (Computable.cond (hAny.comp Computable.snd) hq happend).of_eq fun _ => by
      simp [Bool.cond_eq_ite]
  have hCandidates : Computable fun a : ℕ × ℕ =>
      (((encodedCoins a).flatMap fun y =>
        (wordsUpTo a.1).filterMap fun p => run p y a.2).eraseDups) := by
    have hfold := computable_list_foldl hCandRaw (Computable.const []) hEraseStep
    refine hfold.of_eq fun a => ?_
    simp only [List.eraseDups, List.eraseDupsBy_eq_foldl]
    simp [seen, beq_iff_eq]
  have hProgPred : Computable₂ fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
      fun p : List Bool =>
        run p q.2.1 q.1.2 == some q.2.2 :=
    computable_run_eq_some
  let progAny : (ℕ × ℕ) × (List Bool × List Bool) → Bool := fun q =>
      (wordsUpTo q.1.1).any fun p =>
        run p q.2.1 q.1.2 == some q.2.2
  have hProgAny : Computable progAny :=
    computable_list_any (hProgs.comp Computable.fst) hProgPred
  have hCountPred : Computable₂ fun q : (ℕ × ℕ) × List Bool => fun r : List Bool =>
      progAny (q.1, (r, q.2)) := by
    apply Computable₂.mk
    exact hProgAny.comp <| Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))
  let count : (ℕ × ℕ) × List Bool → ℕ := fun q =>
    (encodedCoins q.1).countP fun y => progAny (q.1, (y, q.2))
  have hCount : Computable count :=
    computable_list_countP (hEncodedCoins.comp Computable.fst) hCountPred
  have hLhs : Computable fun q : (ℕ × ℕ) × List Bool => 2 * 2 ^ q.1.2 := by
    have hp : Computable₂ fun n m : ℕ => n ^ m :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
    exact Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hp.comp (Computable.const 2) (Computable.snd.comp (Computable.fst.comp Computable.id)))
  have hRhs : Computable fun q : (ℕ × ℕ) × List Bool => 3 * count q :=
    Primrec.nat_mul.to_comp.comp (Computable.const 3) hCount
  let heavyPred : (ℕ × ℕ) × List Bool → Bool := fun q =>
    decide (2 * 2 ^ q.1.2 ≤ 3 * count q)
  have hHeavyPred : Computable heavyPred :=
    (Primrec.nat_le.decide.to_comp).comp hLhs hRhs
  have hFilterPred : Computable₂ fun a : ℕ × ℕ => fun z : List Bool => heavyPred (a, z) :=
    Computable₂.mk hHeavyPred
  have hResult : Computable fun a : ℕ × ℕ =>
      (((encodedCoins a).flatMap fun y =>
        (wordsUpTo a.1).filterMap fun p => run p y a.2).eraseDups).filter
        (fun z => heavyPred (a, z)) := by
    have hfilter := computable_list_filter hCandidates hFilterPred
    exact hfilter
  apply Computable₂.mk
  exact hResult.of_eq fun a => by
    simp [probHeavyList, run, heavyPred, count, progAny, encodedCoins,
      List.flatMap_map, List.countP_map, Function.comp_def]
    rfl

/-! ### Plain complexity lower bounds -/

/-- A total decoder recovers an item of `probHeavyList` from its threshold and list index using a
self-delimited threshold and binary index in the description. -/
private theorem exists_plain_decoder_for_probHeavyList :
    ∃ cDec : ℕ, ∀ (k t i : ℕ) (x : List Bool),
      (probHeavyList k t)[i]? = some x →
        condPlain x (Turing.MultiTapeTM.encNat t) ≤
          (((sdNat k).length + i.bits.length + cDec : ℕ) : ℕ∞) := by
  classical
  obtain ⟨d, hd, hd_spec⟩ := exists_primrec_decodeSdNat
  have h_ofBits : Computable Turing.MultiTapeTM.ofBits := by
    unfold Turing.MultiTapeTM.ofBits
    exact Primrec.list_foldr_nat_bit.to_comp
  let F : List Bool × List Bool → List Bool := fun q =>
    Option.casesOn (d q.1) [] fun p =>
      ((probHeavyList p.1 (Turing.MultiTapeTM.ofBits q.2))[
        Turing.MultiTapeTM.ofBits p.2]?).getD []
  have h_branch : Computable fun z : (List Bool × List Bool) × (ℕ × List Bool) =>
      ((probHeavyList z.2.1 (Turing.MultiTapeTM.ofBits z.1.2))[
        Turing.MultiTapeTM.ofBits z.2.2]?).getD [] := by
    have hlist : Computable fun z : (List Bool × List Bool) × (ℕ × List Bool) =>
        probHeavyList z.2.1 (Turing.MultiTapeTM.ofBits z.1.2) :=
      computable_probHeavyList.comp (Computable.fst.comp Computable.snd)
        (h_ofBits.comp (Computable.snd.comp Computable.fst))
    have hindex : Computable fun z : (List Bool × List Bool) × (ℕ × List Bool) =>
        Turing.MultiTapeTM.ofBits z.2.2 :=
      h_ofBits.comp (Computable.snd.comp Computable.snd)
    exact Computable.option_getD
      (Computable.list_getElem?.comp hlist hindex) (Computable.const [])
  have hF : Computable F := by
    dsimp [F]
    exact Computable.option_casesOn (hd.to_comp.comp Computable.fst)
      (Computable.const []) h_branch.to₂
  have hundelimit : Computable Cslib.Encoding.undelimit :=
    Turing.MultiTapeTM.ComputableInPolyTime.undelimit.isComputable.computable_bits
  have hdrop : Computable Cslib.Encoding.dropDelimited :=
    Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.isComputable.computable_bits
  let g : List Bool → List Bool := fun u =>
    F (Cslib.Encoding.undelimit u, Cslib.Encoding.dropDelimited u)
  have hg : Computable g := hF.comp (Computable.pair hundelimit hdrop)
  have hmachine : Turing.MultiTapeTM.IsComputable F
      (Cslib.Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.isComputable_of_computable_enc g hg (by
      intro ⟨w, y⟩
      simp [g, Turing.MultiTapeTM.encProd_apply])
  obtain ⟨numTapes, State, hfinite, tm, htm⟩ :=
    Turing.MultiTapeTM.isComputable_iff.mp hmachine
  obtain ⟨cSim, hsim⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_condUniversalTM_le_ofMultiTapeTM tm
  refine ⟨cSim, fun k t i x hindex => ?_⟩
  let w := sdNat k ++ i.bits
  have hdw : d w = some (k, i.bits) :=
    (hd_spec w k i.bits).2 rfl
  have houtput : F (w, Turing.MultiTapeTM.encNat t) = x := by
    simp [F, w, hdw, hindex, Turing.MultiTapeTM.ofBits,
      Nat.foldr_bit_bits, Turing.MultiTapeTM.encNat_apply]
  have houtputBits : F (w, t.bits) = x := by
    simpa [Turing.MultiTapeTM.encNat_apply] using houtput
  have hcomp : tm.Computes
      (Cslib.Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (w, Turing.MultiTapeTM.encNat t)) x := by
    simpa [Turing.MultiTapeTM.encBits, Turing.MultiTapeTM.encNat_apply, houtputBits] using
      htm (w, Turing.MultiTapeTM.encNat t)
  obtain ⟨clock, _, htime⟩ := hcomp.exists_computesInTimeAndSpace
  have hsim' := hsim clock w (Turing.MultiTapeTM.encNat t) x htime.2.1 htime.1
  have hcond := condPlain_le_condTimeBoundedAt clock x (Turing.MultiTapeTM.encNat t)
  have hlen : w.length = (sdNat k).length + i.bits.length := List.length_append
  calc
    condPlain x (Turing.MultiTapeTM.encNat t) ≤
        condTimeBoundedAt clock x (Turing.MultiTapeTM.encNat t) := hcond
    _ ≤ (w.length + cSim : ℕ∞) := hsim'
    _ = (((sdNat k).length + i.bits.length + cSim : ℕ) : ℕ∞) := by
      rw [hlen]
      simp only [Nat.cast_add]

/-- There is a constant `c` with `C(x | t) ≤ pK^t(x) + |sdNat |x|| + c` for all `t` and `x`. -/
theorem exists_condPlain_le_probTimeBoundedAt :
    ∃ c : ℕ, ∀ (t : ℕ) (x : List Bool),
      condPlain x (Turing.MultiTapeTM.encNat t) ≤
        probTimeBoundedAt t x + (((sdNat x.length).length + c : ℕ) : ℕ∞) := by
  obtain ⟨cDec, hdecode⟩ :=
    exists_plain_decoder_for_probHeavyList
  obtain ⟨_, cCopy, _, _, _, hcopy⟩ := exists_condTimeBoundedAt_le_length_add
  refine ⟨max cCopy (cDec + 2), ?_⟩
  intro t x
  by_cases htop : probTimeBoundedAt t x = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hmem : x ∈ probHeavyList k t := by
      rw [mem_probHeavyList_iff, hk]
    by_cases hshort : x.length < k
    · have hcopy' := hcopy x (Turing.MultiTapeTM.encNat t)
      have hcopyLe : cCopy ≤ max cCopy (cDec + 2) := Nat.le_max_left _ _
      have hlen : x.length + cCopy ≤ k + (sdNat x.length).length +
          max cCopy (cDec + 2) := by omega
      calc
        condPlain x (Turing.MultiTapeTM.encNat t) ≤ (x.length + cCopy : ℕ∞) := hcopy'
        _ ≤ ((k + (sdNat x.length).length + max cCopy (cDec + 2) : ℕ) : ℕ∞) := by
          exact_mod_cast hlen
        _ = (k : ℕ∞) +
            (((sdNat x.length).length + max cCopy (cDec + 2) : ℕ) : ℕ∞) := by
          simp only [Nat.cast_add, add_assoc]
        _ = probTimeBoundedAt t x +
            (((sdNat x.length).length + max cCopy (cDec + 2) : ℕ) : ℕ∞) := by
          rw [← hk]
    · have hxle : k ≤ x.length := Nat.le_of_not_gt hshort
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have hlistlen := length_probHeavyList_lt k t
      rcases List.getElem?_eq_some_iff.mp hi with ⟨hiLen, _⟩
      have hiBound : i < 3 * 2 ^ k := by
        omega
      have hiPow : i < 2 ^ (k + 2) := by
        rw [pow_add]
        norm_num at hiBound ⊢
        omega
      have hiSize : i.bits.length ≤ k + 2 := by
        rw [Nat.size_eq_bits_len]
        exact (Nat.size_le.mpr hiPow)
      have hsd : (sdNat k).length ≤ (sdNat x.length).length := by
        rw [length_sdNat, length_sdNat]
        have hsz : k.size ≤ x.length.size := Nat.size_le_size hxle
        have hsz' : k.size.size ≤ x.length.size.size := Nat.size_le_size hsz
        omega
      have hdecLe : cDec + 2 ≤ max cCopy (cDec + 2) := Nat.le_max_right _ _
      have hnat : (sdNat k).length + i.bits.length + cDec ≤
          k + (sdNat x.length).length + max cCopy (cDec + 2) := by
        omega
      have hbound := hdecode k t i x hi
      calc
        condPlain x (Turing.MultiTapeTM.encNat t) ≤
            (((sdNat k).length + i.bits.length + cDec : ℕ) : ℕ∞) := hbound
        _ ≤ ((k + (sdNat x.length).length + max cCopy (cDec + 2) : ℕ) : ℕ∞) := by
          exact_mod_cast hnat
        _ = (k : ℕ∞) +
            (((sdNat x.length).length + max cCopy (cDec + 2) : ℕ) : ℕ∞) := by
          simp only [Nat.cast_add, add_assoc]
        _ = probTimeBoundedAt t x +
            (((sdNat x.length).length + max cCopy (cDec + 2) : ℕ) : ℕ∞) := by
          rw [← hk]

/-- For a computable time schedule `t`, there is a constant `c` with
`C(x) ≤ pK^{t(|x|)}(x) + 2 |sdNat |x|| + c` for every `x`. -/
theorem exists_plain_le_probTimeBounded_of_computable {t : ℕ → ℕ} (ht : Computable t) :
    ∃ c : ℕ, ∀ x : List Bool,
      plain x ≤ probTimeBounded t x + ((2 * (sdNat x.length).length + c : ℕ) : ℕ∞) := by
  classical
  obtain ⟨d, hd, hd_spec⟩ := exists_primrec_decodeSdNat
  have hOfBits : Computable Turing.MultiTapeTM.ofBits := by
    unfold Turing.MultiTapeTM.ofBits
    exact Primrec.list_foldr_nat_bit.to_comp
  let F : List Bool → List Bool := fun w =>
    Option.casesOn (d w) [] fun (n, rest) =>
      (d rest).elim [] fun (k, idx) =>
        ((probHeavyList k (t n))[Turing.MultiTapeTM.ofBits idx]?).getD []
  have hSecond : Computable fun q : (ℕ × List Bool) =>
      (d q.2).elim ([] : List Bool) (fun (p : ℕ × List Bool) =>
        ((probHeavyList p.1 (t q.1))[Turing.MultiTapeTM.ofBits p.2]?).getD []) := by
    have hBody : Computable fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
        ((probHeavyList z.2.1 (t z.1.1))[Turing.MultiTapeTM.ofBits z.2.2]?).getD [] := by
      have hLists : Computable fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
          probHeavyList z.2.1 (t z.1.1) := by
        exact computable_probHeavyList.comp
          (Computable.fst.comp Computable.snd)
          (ht.comp (Computable.fst.comp Computable.fst))
      have hIndices : Computable fun z : (ℕ × List Bool) × (ℕ × List Bool) =>
          Turing.MultiTapeTM.ofBits z.2.2 :=
        hOfBits.comp (Computable.snd.comp Computable.snd)
      exact Computable.option_getD
        (Computable.list_getElem?.comp hLists hIndices) (Computable.const [])
    refine (Computable.option_casesOn (hd.to_comp.comp Computable.snd)
      (Computable.const []) hBody.to₂).of_eq ?_
    intro q
    cases d q.2 <;> rfl
  have hF : Computable F := by
    dsimp [F]
    have hBranch : Computable₂ (fun (_ : List Bool) (q : ℕ × List Bool) =>
        (d q.2).elim ([] : List Bool) (fun (p : ℕ × List Bool) =>
          ((probHeavyList p.1 (t q.1))[Turing.MultiTapeTM.ofBits p.2]?).getD [])) := by
      apply Computable₂.mk
      exact hSecond.comp (Computable.snd : Computable fun z : List Bool × (ℕ × List Bool) => z.2)
    exact Computable.option_casesOn (hd.to_comp.comp Computable.id)
      (Computable.const []) hBranch
  have hmachine : Turing.MultiTapeTM.IsComputable F
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.isComputable_of_computable_enc F hF (by
      intro w
      simp [Turing.MultiTapeTM.encBits_apply])
  obtain ⟨numTapes, State, hfinite, tm, htm⟩ :=
    Turing.MultiTapeTM.isComputable_iff.mp hmachine
  obtain ⟨cSim, hsim⟩ :=
    DescriptionMethod.exists_ecomplexity_universalTM_le_ofMultiTapeTM tm
  have hplainBound (w : List Bool) :
      plain (F w) ≤ (w.length + cSim : ℕ∞) := by
    have hcomp : tm.Computes w (F w) := by
      simpa [Turing.MultiTapeTM.encBits_apply] using htm w
    calc
      plain (F w) ≤ (DescriptionMethod.ofMultiTapeTM tm).ecomplexity (F w) + cSim :=
        hsim (F w)
      _ ≤ (w.length : ℕ∞) + cSim :=
        by gcongr; exact DescriptionMethod.ecomplexity_ofMultiTapeTM_le hcomp
      _ = (w.length + cSim : ℕ∞) := by simp
  refine ⟨max copyOverhead (cSim + 2), ?_⟩
  intro x
  by_cases htop : probTimeBounded t x = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hkAt : probTimeBoundedAt (t x.length) x = (k : ℕ∞) := by
      simpa [probTimeBounded] using hk.symm
    have hmem : x ∈ probHeavyList k (t x.length) := by
      rw [mem_probHeavyList_iff, hkAt]
    by_cases hshort : x.length < k
    · have hnat : x.length + copyOverhead ≤ k + 2 * (sdNat x.length).length +
          max copyOverhead (cSim + 2) := by omega
      calc
        plain x ≤ (x.length + copyOverhead : ℕ∞) := plain_le_length_add x
        _ ≤ ((k + 2 * (sdNat x.length).length + max copyOverhead (cSim + 2) : ℕ) : ℕ∞) := by
          exact_mod_cast hnat
        _ = (k : ℕ∞) +
            ((2 * (sdNat x.length).length + max copyOverhead (cSim + 2) : ℕ) : ℕ∞) := by
          simp [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc]
        _ = probTimeBounded t x +
            ((2 * (sdNat x.length).length + max copyOverhead (cSim + 2) : ℕ) : ℕ∞) := by
          rw [← hk]
    · have hkx : k ≤ x.length := Nat.le_of_not_gt hshort
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have hlenHeavy := length_probHeavyList_lt k (t x.length)
      rcases List.getElem?_eq_some_iff.mp hi with ⟨hiLen, _⟩
      have hiBound : i < 3 * 2 ^ k := by omega
      have hiPow : i < 2 ^ (k + 2) := by
        rw [pow_add]
        norm_num at hiBound ⊢
        omega
      have hiSize : i.bits.length ≤ k + 2 := by
        rw [Nat.size_eq_bits_len]
        exact Nat.size_le.mpr hiPow
      have hsd : (sdNat k).length ≤ (sdNat x.length).length := by
        rw [length_sdNat, length_sdNat]
        have hsz : k.size ≤ x.length.size := Nat.size_le_size hkx
        have hsz' : k.size.size ≤ x.length.size.size := Nat.size_le_size hsz
        omega
      let w := sdNat x.length ++ (sdNat k ++ i.bits)
      have hdw₁ : d w = some (x.length, sdNat k ++ i.bits) := by
        exact (hd_spec w x.length (sdNat k ++ i.bits)).2 rfl
      have hdw₂ : d (sdNat k ++ i.bits) = some (k, i.bits) := by
        exact (hd_spec (sdNat k ++ i.bits) k i.bits).2 rfl
      have houtput : F w = x := by
        dsimp [F]
        rw [hdw₁]
        dsimp
        rw [hdw₂]
        simp [Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits, hi]
      have hc : cSim + 2 ≤ max copyOverhead (cSim + 2) := Nat.le_max_right _ _
      have hlen : w.length + cSim ≤
          2 * (sdNat x.length).length + k + max copyOverhead (cSim + 2) := by
        simp only [w, List.length_append]
        omega
      calc
        plain x = plain (F w) := by rw [houtput]
        _ ≤ (w.length + cSim : ℕ∞) := hplainBound w
        _ ≤ ((2 * (sdNat x.length).length + k + max copyOverhead (cSim + 2) : ℕ) : ℕ∞) := by
          exact_mod_cast hlen
        _ = (k : ℕ∞) +
            ((2 * (sdNat x.length).length + max copyOverhead (cSim + 2) : ℕ) : ℕ∞) := by
          simp [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_comm, add_left_comm]
        _ = probTimeBounded t x +
            ((2 * (sdNat x.length).length + max copyOverhead (cSim + 2) : ℕ) : ℕ∞) := by
          rw [← hk]

end Cslib.Kolmogorov
