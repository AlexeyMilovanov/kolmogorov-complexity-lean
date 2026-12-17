/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling.Verifier
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Foundations.Analysis.ENNRealFraction
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Crypto.Computational.MAC
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs
public import KolmogorovFrontier.Shared.InteractiveModel

/-!
# Infinitely-often promise classes and interactive Kolmogorov complexity problems

A promise problem lies in `IoPromiseBPP` if a single polynomial-time bounded-error verifier solves
it on infinitely many nonempty slices of instances of a fixed encoded length; the interval variant
asks for infinitely many nonempty intervals `[f m, m]` of encoded lengths with `f m = o(m)`.

The promise problem `RIKtP` (Ball, Liu, Mazor, Pass) separates triples `(π, x, y)` whose
interactive complexity is close to the plain complexity of the transcript from triples whose joint
plain complexity exceeds that of the transcript by a margin; `CIPair` is its pair form, and
`QDelta` restricts to triples whose outputs are close in conditional time-bounded complexity.

## Main definitions

* `Cslib.Kolmogorov.logThreshold`: `⌊c log₂ n⌋`.
* `Cslib.Complexity.lengthSlice`, `Cslib.Complexity.IoPromiseBPP`,
  `Cslib.Complexity.IntervalIoPromiseBPP`.
* `Cslib.Kolmogorov.RIKtP`, `Cslib.Kolmogorov.QDelta`, `Cslib.Kolmogorov.CIPair`.

## Main results

* `Cslib.exists_le_pow_add_of_polynomiallyBounded`: a global bound `n ^ D + C`.
* `Cslib.Complexity.mem_IoPromiseBPP_iff_exists_isPPTOn`: characterization through probabilistic
  polynomial-time algorithms.
* `Cslib.Complexity.mem_ioPromiseBPP_of_mem_intervalIoPromiseBPP`: interval inclusion.
* `Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting`: the self-delimiting decoder is
  polynomial-time.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Definitions 3.1–3.2.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Definitions 1.2–1.3.
-/

@[expose] public section

namespace Cslib.Kolmogorov

/-- The logarithmic threshold `⌊c log₂ n⌋`. -/
noncomputable def logThreshold (c : ℝ) (n : ℕ) : ℕ := ⌊c * Real.logb 2 n⌋₊

/-- For `c ≥ 0`, `⌊c log₂ n⌋ ≤ c log₂ n`. -/
theorem logThreshold_le_real (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (logThreshold c n : ℝ) ≤ c * Real.logb 2 n := by
  have hlog : 0 ≤ Real.logb 2 n :=
    le_trans (Nat.cast_nonneg (Nat.log 2 n)) (Real.natLog_le_logb n 2)
  dsimp only [logThreshold]
  exact Nat.floor_le (mul_nonneg hc hlog)

/-- For `c' < c`, eventually `c' log₂ n ≤ ⌊c log₂ n⌋`. -/
theorem eventually_real_le_logThreshold {c c' : ℝ} (hc : c' < c) :
    ∀ᶠ n : ℕ in Filter.atTop, c' * Real.logb 2 n ≤ (logThreshold c n : ℝ) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 n) Filter.atTop Filter.atTop := by
    change Filter.Tendsto (Real.logb 2 ∘ (Nat.cast : ℕ → ℝ)) Filter.atTop Filter.atTop
    exact
      (Real.tendsto_logb_atTop (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)).comp
        tendsto_natCast_atTop_atTop
  have hgap : 0 < c - c' := sub_pos.mpr hc
  filter_upwards [hlog.eventually_ge_atTop (1 / (c - c'))] with n hn
  have hmul : 1 ≤ (c - c') * Real.logb 2 n := by
    calc
      1 = (c - c') * (1 / (c - c')) := by field_simp [ne_of_gt hgap]
      _ ≤ (c - c') * Real.logb 2 n := mul_le_mul_of_nonneg_left hn hgap.le
  dsimp only [logThreshold]
  have hfloor : c * Real.logb 2 n < (⌊c * Real.logb 2 n⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [sub_mul] at hmul
  linarith

/-- `⌊c log₂ n⌋` is eventually at most a constant multiple of `⌊log₂ n⌋`. -/
theorem exists_logThreshold_le_mul_natLog (c : ℝ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, logThreshold c n ≤ C * Nat.log 2 n := by
  let K : ℕ := ⌈max c 0⌉₊
  let C : ℕ := 2 * K
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_atTop.2 ⟨4, fun n hn => hn⟩] with n hn
  have hn2 : 2 ≤ n := by omega
  have hnatlogOne : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn2
  have hnatlogLeLogb : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.natLog_le_logb n 2
  have hlogLt : Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
    have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpowR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hpow
    calc
      Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hnR hpowR
      _ = (Nat.log 2 n : ℝ) + 1 := by rw [Real.logb_pow]; simp
  have hlogLe : Real.logb 2 (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
    have hnatlogOneR : 1 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hnatlogOne
    linarith
  have hlogNonneg : 0 ≤ Real.logb 2 (n : ℝ) := le_trans (by norm_num) hnatlogLeLogb
  by_cases hc : 0 ≤ c
  · have hcK : c ≤ (K : ℝ) := by
      dsimp [K]
      exact (le_max_left c 0).trans (Nat.le_ceil (max c 0))
    have hthreshold : (logThreshold c n : ℝ) ≤ c * Real.logb 2 (n : ℝ) := by
      dsimp [logThreshold]
      exact Nat.floor_le (mul_nonneg hc hlogNonneg)
    have hbound : (logThreshold c n : ℝ) ≤ ((C * Nat.log 2 n : ℕ) : ℝ) := by
      calc
        (logThreshold c n : ℝ) ≤ c * Real.logb 2 (n : ℝ) := hthreshold
        _ ≤ (K : ℝ) * Real.logb 2 (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcK hlogNonneg
        _ ≤ (K : ℝ) * (2 * (Nat.log 2 n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogLe (by positivity)
        _ = ((C * Nat.log 2 n : ℕ) : ℝ) := by simp [C, K]; ring
    exact_mod_cast hbound
  · have hc' : c ≤ 0 := le_of_not_ge hc
    have harg : c * Real.logb 2 (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' hlogNonneg
    have hzero : logThreshold c n = 0 := by
      dsimp [logThreshold]
      exact Nat.floor_of_nonpos harg
    rw [hzero]
    exact Nat.zero_le _

end Cslib.Kolmogorov

/-- A polynomially bounded function is bounded everywhere by `n ^ D + C` for some constants `D`
and `C`. -/
theorem Cslib.exists_le_pow_add_of_polynomiallyBounded {f : ℕ → ℕ}
    (hf : Cslib.PolynomiallyBounded f) :
    ∃ D C : ℕ, ∀ n : ℕ, f n ≤ n ^ D + C := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hd
  let C := ∑ k ∈ Finset.range N, f k
  refine ⟨d, C, ?_⟩
  intro n
  by_cases hn : n < N
  · have hsum : f n ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (f k))
        (Finset.mem_range.mpr hn)
    calc
      f n ≤ C := hsum
      _ ≤ n ^ d + C := Nat.le_add_left C (n ^ d)
  · calc
      f n ≤ n ^ d := hN n (Nat.le_of_not_gt hn)
      _ ≤ n ^ d + C := Nat.le_add_right _ _

namespace Cslib.Complexity

/-- The instances whose encoding has length `m`. -/
def lengthSlice {α : Type} (enc : α ↪ List Bool) (m : ℕ) : Set α :=
  {a | (enc a).length = m}

/-- Infinitely-often `PromiseBPP`: some polynomial-time bounded-error verifier solves the
restriction of the problem to the instances of encoded length `m` for infinitely many `m` at which
this restriction has a nonempty promise. -/
def IoPromiseBPP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool ∧
    ∃ᶠ m in Filter.atTop,
      (Q.restrict (lengthSlice enc m)).promise.Nonempty ∧
      (Q.restrict (lengthSlice enc m)).SolvesWithBoundedError enc p V}

/-- Interval infinitely-often `PromiseBPP`: some polynomial-time bounded-error verifier solves the
restriction of the problem to the encoded lengths in `[f m, m]`, with `f m = o(m)`, for infinitely
many `m` at which this restriction has a nonempty promise. -/
def IntervalIoPromiseBPP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (f : ℕ → ℕ),
    Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool ∧
    Asymptotics.IsLittleO Filter.atTop (fun m : ℕ => (f m : ℝ)) (fun m : ℕ => (m : ℝ)) ∧
    ∃ᶠ m in Filter.atTop,
      (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).promise.Nonempty ∧
      (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).SolvesWithBoundedError
        enc p V}

/-- A verifier solving the restriction of a promise problem to a set also solves its restriction
to any subset. -/
theorem PromiseProblem.SolvesWithBoundedError.mono_restrict {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} {S₁ S₂ : Set α} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hS : S₁ ⊆ S₂) (h : (Q.restrict S₂).SolvesWithBoundedError enc p V) :
    (Q.restrict S₁).SolvesWithBoundedError enc p V := by
  intro a
  exact ⟨fun ha => (h a).1 ⟨ha.1, hS ha.2⟩,
    fun ha => (h a).2 ⟨ha.1, hS ha.2⟩⟩

/-- Membership in `IoPromiseBPP` depends only on the instances of large encoded length: promise
problems agreeing on all instances of encoded length at least `M` are both in it or both not. -/
theorem mem_IoPromiseBPP_congr_eventually {α : Type} {enc : α ↪ List Bool}
    {Q₁ Q₂ : PromiseProblem α} (M : ℕ)
    (h : ∀ a, M ≤ (enc a).length → (a ∈ Q₁.yes ↔ a ∈ Q₂.yes) ∧ (a ∈ Q₁.no ↔ a ∈ Q₂.no)) :
    Q₁ ∈ IoPromiseBPP enc ↔ Q₂ ∈ IoPromiseBPP enc := by
  have transfer {Q R : PromiseProblem α}
      (hag : ∀ a, M ≤ (enc a).length →
        (a ∈ Q.yes ↔ a ∈ R.yes) ∧ (a ∈ Q.no ↔ a ∈ R.no))
      (hQ : Q ∈ IoPromiseBPP enc) : R ∈ IoPromiseBPP enc := by
    rcases hQ with ⟨p, V, hV, hfreq⟩
    refine ⟨p, V, hV, ?_⟩
    have hlarge : ∀ᶠ m : ℕ in Filter.atTop, M ≤ m :=
      Filter.eventually_atTop.2 ⟨M, fun _ hm => hm⟩
    apply (hfreq.and_eventually hlarge).mono
    intro m hm
    rcases hm with ⟨⟨hne, hsolve⟩, hm⟩
    have hAgreeAt (a : α) (ha : a ∈ lengthSlice enc m) :
        (a ∈ Q.yes ↔ a ∈ R.yes) ∧ (a ∈ Q.no ↔ a ∈ R.no) := by
      apply hag a
      change (enc a).length = m at ha
      omega
    have hneR : (R.restrict (lengthSlice enc m)).promise.Nonempty := by
      rcases hne with ⟨a, ha⟩
      have ha' :
          a ∈ (Q.restrict (lengthSlice enc m)).yes ∨
            a ∈ (Q.restrict (lengthSlice enc m)).no := by
        simpa only [PromiseProblem.promise, Set.mem_union] using ha
      simp only [PromiseProblem.yes_restrict, PromiseProblem.no_restrict,
        Set.mem_inter_iff] at ha'
      rcases ha' with (⟨hy, hs⟩ | ⟨hn, hs⟩)
      · refine ⟨a, ?_⟩
        change a ∈ (R.restrict (lengthSlice enc m)).yes ∪
          (R.restrict (lengthSlice enc m)).no
        rw [PromiseProblem.yes_restrict, PromiseProblem.no_restrict]
        exact Or.inl ⟨(hAgreeAt a hs).1.mp hy, hs⟩
      · refine ⟨a, ?_⟩
        change a ∈ (R.restrict (lengthSlice enc m)).yes ∪
          (R.restrict (lengthSlice enc m)).no
        rw [PromiseProblem.yes_restrict, PromiseProblem.no_restrict]
        exact Or.inr ⟨(hAgreeAt a hs).2.mp hn, hs⟩
    have hsolveR : (R.restrict (lengthSlice enc m)).SolvesWithBoundedError enc p V := by
      intro a
      constructor
      · intro ha
        have ha' : a ∈ R.yes ∩ lengthSlice enc m := by
          simpa only [PromiseProblem.yes_restrict, Set.mem_inter_iff] using ha
        have haQ : a ∈ (Q.restrict (lengthSlice enc m)).yes := by
          rw [PromiseProblem.yes_restrict]
          exact ⟨(hAgreeAt a ha'.2).1.mpr ha'.1, ha'.2⟩
        exact (hsolve a).1 haQ
      · intro ha
        have ha' : a ∈ R.no ∩ lengthSlice enc m := by
          simpa only [PromiseProblem.no_restrict, Set.mem_inter_iff] using ha
        have haQ : a ∈ (Q.restrict (lengthSlice enc m)).no := by
          rw [PromiseProblem.no_restrict]
          exact ⟨(hAgreeAt a ha'.2).2.mpr ha'.1, ha'.2⟩
        exact (hsolve a).2 haQ
    exact ⟨hneR, hsolveR⟩
  constructor
  · intro hQ₁
    exact transfer h hQ₁
  · intro hQ₂
    apply transfer (Q := Q₂) (R := Q₁) ?_ hQ₂
    intro a ha
    exact ⟨(h a ha).1.symm, (h a ha).2.symm⟩

open scoped ENNReal

/-- A promise problem is in `IoPromiseBPP` if and only if some probabilistic polynomial-time
algorithm answers correctly with probability at least `2/3` on all promise instances of encoded
length `m`, for infinitely many `m` at which such instances exist. -/
theorem mem_IoPromiseBPP_iff_exists_isPPTOn {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ IoPromiseBPP enc ↔
      ∃ M : α → Cslib.ProbComp Bool,
        Cslib.Probability.IsPPTOn enc Turing.MultiTapeTM.encBool M ∧
        ∃ᶠ m in Filter.atTop,
          (∃ a ∈ Q.promise, (enc a).length = m) ∧
          ∀ a, (enc a).length = m →
            (a ∈ Q.yes → (2 : ℝ≥0∞) / 3 ≤ (Cslib.ProbComp.eval (M a)) true) ∧
            (a ∈ Q.no  → (2 : ℝ≥0∞) / 3 ≤ (Cslib.ProbComp.eval (M a)) false) := by
  constructor
  · intro hQ
    change ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V
        (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBool ∧
      ∃ᶠ m in Filter.atTop,
        (Q.restrict (lengthSlice enc m)).promise.Nonempty ∧
        (Q.restrict (lengthSlice enc m)).SolvesWithBoundedError enc p V at hQ
    rcases hQ with ⟨p, V, hV, hfreq⟩
    let M : α → Cslib.ProbComp Bool := fun a =>
      (fun w => V (a, w)) <$> Cslib.BitString.sampleList (p.eval (enc a).length)
    refine ⟨M, Cslib.Probability.isPPTOn_sampleVerify p hV, ?_⟩
    refine hfreq.mono ?_
    intro m hm
    rcases hm with ⟨⟨a, ha⟩, hsolve⟩
    have hex : ∃ a ∈ Q.promise, (enc a).length = m := by
      refine ⟨a, ?_, ?_⟩
      · change a ∈ (Q.yes ∩ lengthSlice enc m) ∪ (Q.no ∩ lengthSlice enc m) at ha
        change a ∈ Q.yes ∪ Q.no
        exact ha.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      · change a ∈ (Q.yes ∩ lengthSlice enc m) ∪ (Q.no ∩ lengthSlice enc m) at ha
        rcases ha with h | h
        · simpa [lengthSlice] using h.2
        · simpa [lengthSlice] using h.2
    refine ⟨hex, ?_⟩
    intro b hb
    refine ⟨?_, ?_⟩
    · intro hyes
      have hbounded := (hsolve b).1 ?_
      · have hcount := boundedErrorAt_true_iff.mp hbounded
        change (2 : ℝ≥0∞) / 3 ≤ (Cslib.ProbComp.eval (M b)) true
        rw [show Cslib.ProbComp.eval (M b) =
          (Cslib.BitString.uniformList (p.eval (enc b).length)).map
            (fun w => V (b, w)) by simp [M]]
        rw [Cslib.Complexity.uniformList_acceptCount]
        exact ENNReal.two_div_three_le_natCast_div_two_pow_iff.mpr hcount
      · change b ∈ Q.yes ∩ lengthSlice enc m
        exact ⟨hyes, by simpa [lengthSlice] using hb⟩
    · intro hno
      have hbounded := (hsolve b).2 ?_
      · change (2 : ℝ≥0∞) / 3 ≤ (Cslib.ProbComp.eval (M b)) false
        rw [show Cslib.ProbComp.eval (M b) =
          (Cslib.BitString.uniformList (p.eval (enc b).length)).map
            (fun w => V (b, w)) by simp [M]]
        rw [Cslib.BitString.uniformList_map_apply]
        apply ENNReal.two_div_three_le_natCast_div_two_pow_iff.mpr
        exact hbounded
      · change b ∈ Q.no ∩ lengthSlice enc m
        exact ⟨hno, by simpa [lengthSlice] using hb⟩
  · rintro ⟨M, hM, hfreq⟩
    obtain ⟨c, d, evaluate, hV, hlaw⟩ := hM.exists_seeded_evaluator
    let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
    let V : α × List Bool → Bool := fun x => evaluate x.1 x.2
    have hp (a : α) : p.eval (enc a).length = c * ((enc a).length + 1) ^ d := by
      simp [p]
    refine ⟨p, V, hV, ?_⟩
    refine hfreq.mono ?_
    intro m hm
    rcases hm with ⟨⟨a, ha, hlen⟩, hcorrect⟩
    refine ⟨?_, ?_⟩
    · refine ⟨a, ?_⟩
      change a ∈ (Q.yes ∩ lengthSlice enc m) ∪ (Q.no ∩ lengthSlice enc m)
      change a ∈ Q.yes ∪ Q.no at ha
      rcases ha with hy | hn
      · exact Or.inl ⟨hy, by simpa [lengthSlice] using hlen⟩
      · exact Or.inr ⟨hn, by simpa [lengthSlice] using hlen⟩
    · intro b
      refine ⟨?_, ?_⟩
      · intro hb
        have hb' : b ∈ Q.yes := hb.1
        have hlen' : (enc b).length = m := by simpa [lengthSlice] using hb.2
        have hprob := (hcorrect b hlen').1 hb'
        rw [hlaw b, Cslib.BitString.uniformList_map_apply (evaluate b) _ true] at hprob
        have hcount :
            2 * 2 ^ (p.eval (enc b).length) ≤
              3 * Cslib.Complexity.acceptCount V b (p.eval (enc b).length) := by
          rw [hp b]
          simpa [V, Cslib.Complexity.acceptCount] using
            ENNReal.two_div_three_le_natCast_div_two_pow_iff.mp hprob
        simpa [Cslib.Complexity.BoundedErrorAt, Cslib.Complexity.acceptCount] using hcount
      · intro hb
        have hb' : b ∈ Q.no := hb.1
        have hlen' : (enc b).length = m := by simpa [lengthSlice] using hb.2
        have hprob := (hcorrect b hlen').2 hb'
        rw [hlaw b, Cslib.BitString.uniformList_map_apply (evaluate b) _ false] at hprob
        have hcount :
            2 * 2 ^ (p.eval (enc b).length) ≤
              3 * (Finset.univ.filter fun r : Fin (p.eval (enc b).length) → Bool =>
                V (b, List.ofFn r) = false).card := by
          rw [hp b]
          simpa [V] using ENNReal.two_div_three_le_natCast_div_two_pow_iff.mp hprob
        simpa [Cslib.Complexity.BoundedErrorAt] using hcount

/-- A problem in `PromiseBPP` with infinitely many nonempty length slices is in
`IoPromiseBPP`. -/
theorem mem_ioPromiseBPP_of_mem_promiseBPP {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α}
    (hne : ∃ᶠ m in Filter.atTop, (Q.restrict (lengthSlice enc m)).promise.Nonempty)
    (hQ : Q ∈ PromiseBPP enc) : Q ∈ IoPromiseBPP enc := by
  rcases hQ with ⟨p, V, hV, hsolve⟩
  refine ⟨p, V, hV, ?_⟩
  apply hne.mono
  intro m hm
  refine ⟨hm, ?_⟩
  intro a
  constructor
  · intro ha
    exact (hsolve a).1 ha.1
  · intro ha
    exact (hsolve a).2 ha.1

/-- A problem in `IntervalIoPromiseBPP` with infinitely many nonempty length slices is in
`IoPromiseBPP`. -/
theorem mem_ioPromiseBPP_of_mem_intervalIoPromiseBPP {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α}
    (hne : ∃ᶠ m in Filter.atTop, (Q.restrict (lengthSlice enc m)).promise.Nonempty)
    (hQ : Q ∈ IntervalIoPromiseBPP enc) : Q ∈ IoPromiseBPP enc := by
  classical
  rcases hQ with ⟨p, V, f, hV, hf, hgood⟩
  refine ⟨p, V, hV, ?_⟩
  apply Filter.frequently_atTop.2
  intro N
  by_cases hbounded : ∃ B, ∀ m,
      (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).promise.Nonempty ∧
        (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).SolvesWithBoundedError
          enc p V → f m ≤ B
  · obtain ⟨B, hB⟩ := hbounded
    obtain ⟨n, hn, hnne⟩ := Filter.frequently_atTop.1 hne (max N B)
    obtain ⟨m, hnm, hmgood⟩ := Filter.frequently_atTop.1 hgood n
    rcases hmgood with ⟨hmne, hmsolve⟩
    have hfm : f m ≤ B := hB m ⟨hmne, hmsolve⟩
    have hnlo : B ≤ n := le_trans (Nat.le_max_right N B) hn
    have hnhi : n ≤ m := hnm
    have hsub : lengthSlice enc n ⊆ {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m} := by
      intro a ha
      have hlen : (enc a).length = n := by simpa [lengthSlice] using ha
      exact ⟨by omega, by omega⟩
    refine ⟨n, le_trans (Nat.le_max_left N B) hn, ?_⟩
    exact ⟨hnne, PromiseProblem.SolvesWithBoundedError.mono_restrict hsub hmsolve⟩
  · have hunbounded : ∀ K, ∃ m,
        (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).promise.Nonempty ∧
          (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).SolvesWithBoundedError
            enc p V ∧ K ≤ f m := by
      intro K
      by_contra hnot
      have hbound : ∀ m,
          (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).promise.Nonempty ∧
            (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).SolvesWithBoundedError
              enc p V → f m ≤ K := by
        intro m hm
        by_contra hgt
        have hKm : K ≤ f m := by omega
        exact hnot ⟨m, hm.1, hm.2, hKm⟩
      exact hbounded ⟨K, hbound⟩
    obtain ⟨m, hmne, hmsolve, hKm⟩ := hunbounded N
    rcases hmne with ⟨a, ha⟩
    have ha' : a ∈ (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).yes ∨
        a ∈ (Q.restrict {a | f m ≤ (enc a).length ∧ (enc a).length ≤ m}).no := by
      simpa only [PromiseProblem.promise, Set.mem_union] using ha
    simp only [PromiseProblem.yes_restrict, PromiseProblem.no_restrict,
      Set.mem_inter_iff] at ha'
    have haI : f m ≤ (enc a).length ∧ (enc a).length ≤ m := by
      rcases ha' with h | h
      · exact h.2
      · exact h.2
    let n := (enc a).length
    have hnlo : f m ≤ n := haI.1
    have hnhi : n ≤ m := haI.2
    have hneN : (Q.restrict (lengthSlice enc n)).promise.Nonempty := by
      refine ⟨a, ?_⟩
      change a ∈ (Q.restrict (lengthSlice enc n)).yes ∪
        (Q.restrict (lengthSlice enc n)).no
      rw [PromiseProblem.yes_restrict, PromiseProblem.no_restrict]
      rcases ha' with h | h
      · exact Or.inl ⟨h.1, by simp [lengthSlice, n]⟩
      · exact Or.inr ⟨h.1, by simp [lengthSlice, n]⟩
    have hsub : lengthSlice enc n ⊆ {b | f m ≤ (enc b).length ∧ (enc b).length ≤ m} := by
      intro b hb
      have hlen : (enc b).length = n := by simpa [lengthSlice] using hb
      exact ⟨by omega, by omega⟩
    refine ⟨n, le_trans hKm hnlo, ?_⟩
    exact ⟨hneN, PromiseProblem.SolvesWithBoundedError.mono_restrict hsub hmsolve⟩

end Cslib.Complexity

/-- The total self-delimiting decoder, which splits `sdNat n ++ r` into `(n.bits, r)`, is
computable in polynomial time. -/
@[fun_prop]
theorem Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting :
    Turing.MultiTapeTM.ComputableInPolyTime Cslib.Kolmogorov.decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  let k : List Bool → ℕ := fun q => q.idxOf false
  let r : List Bool → List Bool := fun q => q.drop (k q + 1)
  let rest : List Bool → List Bool := fun q => (r q).drop (k q)
  let pref : List Bool → List Bool := fun q => (r q).take (k q)
  let value : List Bool → ℕ := fun q => Turing.MultiTapeTM.ofBits (pref q)
  let m : List Bool → ℕ := fun q => min (rest q).length (value q)
  let capped : List Bool → List Bool × List Bool := fun q =>
    ((rest q).take (m q), (rest q).drop (m q))
  have hk : Turing.MultiTapeTM.ComputableInPolyTime k
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hkSucc : Turing.MultiTapeTM.ComputableInPolyTime (fun q => k q + 1)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hk
  have hId : Turing.MultiTapeTM.ComputableInPolyTime (fun q : List Bool => q)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.id'
  have hR : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hId hkSucc
  have hPrefix : Turing.MultiTapeTM.ComputableInPolyTime pref
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hR hk
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hR hk
  have hOfBits : Turing.MultiTapeTM.ComputableInPolyTime Turing.MultiTapeTM.ofBits
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
      Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime value
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := hOfBits.comp hPrefix
  have hLength : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (rest q).length)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
  have hMin : Turing.MultiTapeTM.ComputableInPolyTime m
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hLength hValue
  have hTake : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (rest q).take (m q))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hMin
  have hDrop : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (rest q).drop (m q))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hMin
  have hcapped : Turing.MultiTapeTM.ComputableInPolyTime capped
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun q => ((rest q).take (m q), (rest q).drop (m q)))
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    exact hTake.prod hDrop
  refine hcapped.of_enc_eq fun q => congrArg
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) ?_
  dsimp only [capped, m, rest, r, k, value, pref, Cslib.Kolmogorov.decodeSelfDelimiting,
    Turing.MultiTapeTM.ofBits]
  set rest := (q.drop (q.idxOf false + 1)).drop (q.idxOf false)
  set n := ((q.drop (q.idxOf false + 1)).take (q.idxOf false)).foldr Nat.bit 0
  rcases le_total rest.length n with hle | hle
  · rw [Nat.min_eq_left hle, List.take_length, List.drop_length,
      List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
  · rw [Nat.min_eq_right hle]

namespace Cslib.Kolmogorov

/-- The yes-condition of `RIKtP`: equal-length triples whose interactive complexity is at most the
plain complexity of the transcript plus `σY`. -/
def rikYesRaw (t σY : ℕ → ℕ) : Set Triple :=
  {i | i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
    interactive t i.1 i.2.1 i.2.2 ≤ plain i.1 + (σY i.1.length : ℕ∞)}

/-- The no-condition of `RIKtP`: equal-length triples whose joint plain complexity exceeds the
plain complexity of the transcript by at least `σN`. -/
def rikNoRaw (σN : ℕ → ℕ) : Set Triple :=
  {i | i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
    plain i.1 + (σN i.1.length : ℕ∞) ≤ plain (Cslib.Crypto.encBitsTriple i)}

/-- The promise problem `RIKtP`: yes-instances satisfy the yes-condition and not the
no-condition; no-instances satisfy the no-condition. -/
def RIKtP (t σY σN : ℕ → ℕ) : Cslib.Complexity.PromiseProblem Triple where
  yes := rikYesRaw t σY \ rikNoRaw σN
  no  := rikNoRaw σN
  disjoint := Set.disjoint_sdiff_left

/-- Triples whose outputs are equal, or are within `Δ` of each other in conditional time-bounded
complexity in both directions. -/
def QDelta (t Δ : ℕ → ℕ) : Set Triple :=
  {i | i.2.1 = i.2.2 ∨
    (condTimeBounded t i.2.1 i.2.2 ≤ (Δ i.1.length : ℕ∞) ∧
     condTimeBounded t i.2.2 i.2.1 ≤ (Δ i.1.length : ℕ∞))}

/-- The yes-condition of `CIPair`: the symmetric interactive complexity of `(π, x)` is at most
the plain complexity of `π` plus `σY`. -/
def ciYesRaw (t σY : ℕ → ℕ) : Set (List Bool × List Bool) :=
  {i | interactivePair t i.1 i.2 ≤ plain i.1 + (σY (i.1.length + i.2.length) : ℕ∞)}

/-- The no-condition of `CIPair`: the plain complexity of the pair exceeds that of `π` by at
least `σN`. -/
def ciNoRaw (σN : ℕ → ℕ) : Set (List Bool × List Bool) :=
  {i | plain i.1 + (σN (i.1.length + i.2.length) : ℕ∞) ≤
    plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits i)}

/-- The pair promise problem `CIPair`. -/
def CIPair (t σY σN : ℕ → ℕ) : Cslib.Complexity.PromiseProblem (List Bool × List Bool) where
  yes := ciYesRaw t σY \ ciNoRaw σN
  no  := ciNoRaw σN
  disjoint := Set.disjoint_sdiff_left

end Cslib.Kolmogorov
