/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.MultiTape
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Probability.BitString.AffineHash
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Foundations.Combinatorics.FiniteCover.Basic
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import KolmogorovFrontier.Shared.IoPromise

/-!
# Symmetry of information and time-bounded lifts

Time-bounded symmetry of information in its hard direction: `K^{q(t)}(x) + K^{q(t)}(y | x)` is at
most `K^t(x, y)` plus a logarithmic term. A pairwise-independent hash family isolates every element
of a small set with one of a few seeds. Computable post-processing of a shortest program costs a
self-delimiting header, and machines with explicit running times give clock-preserving upper bounds
on time-bounded complexity.

## Main definitions

* `Cslib.Kolmogorov.SoIWith`, `Cslib.Kolmogorov.UniformPolySoI`, `Cslib.Kolmogorov.PolySoI`.

## Main results

* `Cslib.Kolmogorov.polySoI_of_uniformPolySoI`.
* `Cslib.Probability.exists_isolating_seeds`: Sipser's isolating hash seeds.
* `Cslib.Kolmogorov.exists_plain_le_plain_add_of_computable`: plain complexity of computable
  post-processing.
* `Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInTimeAndSpace`,
  `Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInO`,
  `Cslib.Kolmogorov.exists_timeBoundedAt_le_of_unaryParam`,
  `Cslib.Kolmogorov.exists_timeBoundedAt_le_of_twoPowParam`: time-bounded lifts.
* `Cslib.Kolmogorov.exists_timeBoundedAt_le_of_condTimeBoundedAt`: from conditional to
  unconditional time-bounded complexity.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, FOCS 2018
  (ECCC TR18-138).
* T. Lee, A. Romashchenko, *Resource bounded symmetry of information revisited*,
  Theoret. Comput. Sci., 2005.
* M. Sipser, *A complexity theoretic approach to randomness*, STOC 1983.
-/

public section

namespace Cslib.Kolmogorov

/-- Time-bounded symmetry of information in its hard direction with time overhead `q` and error
`e`: for `|x| + |y| ≤ t`, `K^{q t}(x) + K^{q t}(y | x) ≤ K^t(x, y) + e t`. -/
def SoIWith (q e : ℕ → ℕ) : Prop :=
  ∀ (x y : List Bool) (t : ℕ), x.length + y.length ≤ t →
    timeBoundedAt (q t) x + condTimeBoundedAt (q t) y x ≤
      timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, y)) +
        (e t : ℕ∞)

/-- Symmetry of information persists under a larger time overhead. -/
theorem SoIWith.mono_time {q q' e : ℕ → ℕ} (hq : ∀ t, q t ≤ q' t) (h : SoIWith q e) :
    SoIWith q' e := fun x y t ht =>
  (add_le_add (timeBoundedAt_anti (hq t)) (condTimeBoundedAt_anti (hq t))).trans (h x y t ht)

/-- Uniform polynomial-time symmetry of information: one polynomial overhead and a logarithmic
error `c log₂ t + c` for all time bounds `t`. -/
def UniformPolySoI : Prop :=
  ∃ (q : Polynomial ℕ) (c : ℕ), SoIWith q.eval (fun t => c * Nat.log 2 t + c)

/-- Polynomial-time symmetry of information: for every polynomial time bound `p` there are a
polynomial `q` and a constant `c` with
`K^{q(n)}(x) + K^{q(n)}(y | x) ≤ K^{p(n)}(x, y) + c log₂ (n + 1) + c`, `n = |x| + |y|`. -/
def PolySoI : Prop :=
  ∀ p : Polynomial ℕ, ∃ (q : Polynomial ℕ) (c : ℕ), ∀ x y : List Bool,
    timeBoundedAt (q.eval (x.length + y.length)) x +
        condTimeBoundedAt (q.eval (x.length + y.length)) y x ≤
      timeBoundedAt (p.eval (x.length + y.length))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, y)) +
        ((c * Nat.log 2 (x.length + y.length + 1) + c : ℕ) : ℕ∞)

/-- A fixed natural polynomial has logarithmic growth in its input, with the floor logarithm
and the successor convention used by `PolySoI`. -/
private lemma poly_eval_log_bound (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ,
      Nat.log 2 (p.eval n) ≤ k * Nat.log 2 (n + 1) + k := by
  let B := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let d := p.natDegree
  let k := Nat.clog 2 (B + 1) + d + 1
  refine ⟨k, fun n => ?_⟩
  have hp : p.eval n ≤ B * (n + 1) ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
      (Nat.pow_le_pow_right (by omega) hi')
  have hpow : (n + 1) ^ d ≤ (n + 2) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have hone : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
  have hmain : p.eval n + 1 ≤ (B + 1) * (n + 2) ^ d := by
    calc
      p.eval n + 1 ≤ B * (n + 1) ^ d + 1 := Nat.add_le_add_right hp 1
      _ ≤ B * (n + 2) ^ d + (n + 2) ^ d :=
        Nat.add_le_add (Nat.mul_le_mul_left B hpow) hone
      _ = (B + 1) * (n + 2) ^ d := by ring
  let L := Nat.clog 2 (n + 2)
  let C := Nat.clog 2 (B + 1)
  have hL : 1 ≤ L := Nat.clog_pos Nat.one_lt_two (by omega)
  have hC : C ≤ C * L := by simpa using Nat.mul_le_mul_left C hL
  have hexponent : C + d * L ≤ (C + d + 1) * L := by
    rw [add_mul, add_mul, one_mul]
    omega
  have hclog : Nat.clog 2 (p.eval n + 1) ≤ k * L := by
    apply Nat.clog_le_of_le_pow
    calc
      p.eval n + 1 ≤ (B + 1) * (n + 2) ^ d := hmain
      _ ≤ 2 ^ C * (2 ^ L) ^ d :=
        Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
          (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) d)
      _ = 2 ^ (C + d * L) := by simp only [← pow_mul, ← pow_add, Nat.mul_comm d L]
      _ ≤ 2 ^ (k * L) := Nat.pow_le_pow_right (by omega) hexponent
  have hLlog : L ≤ Nat.log 2 (n + 1) + 1 := by
    apply Nat.clog_le_of_le_pow
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)
    have hle : n + 2 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) := by omega
    simpa [L] using hle
  calc
    Nat.log 2 (p.eval n) ≤ Nat.clog 2 (p.eval n) := Nat.log_le_clog 2 (p.eval n)
    _ ≤ Nat.clog 2 (p.eval n + 1) := Nat.clog_mono_right 2 (by omega)
    _ ≤ k * L := hclog
    _ ≤ k * (Nat.log 2 (n + 1) + 1) := Nat.mul_le_mul_left k hLlog
    _ = k * Nat.log 2 (n + 1) + k := by ring

/-- Uniform polynomial-time symmetry of information implies polynomial-time symmetry of
information. -/
theorem polySoI_of_uniformPolySoI (h : UniformPolySoI) : PolySoI := by
  rcases h with ⟨q₀, c₀, h₀⟩
  intro p
  let p' : Polynomial ℕ := p + Polynomial.X
  obtain ⟨k, hk⟩ := poly_eval_log_bound p'
  let c := c₀ * (k + 1)
  refine ⟨q₀.comp p', c, fun x y => ?_⟩
  let n := x.length + y.length
  have hp : p.eval n ≤ p'.eval n := by
    simp [p', Polynomial.eval_add, Polynomial.eval_X]
  have hn : n ≤ p'.eval n := by
    simp [p', Polynomial.eval_add, Polynomial.eval_X]
  have hSoI := h₀ x y (p'.eval n) hn
  have herr : c₀ * Nat.log 2 (p'.eval n) + c₀ ≤
      c * Nat.log 2 (n + 1) + c := by
    calc
      c₀ * Nat.log 2 (p'.eval n) + c₀ ≤
          c₀ * (k * Nat.log 2 (n + 1) + k) + c₀ := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left c₀ (hk n)) c₀
      _ ≤ c * Nat.log 2 (n + 1) + c := by
        dsimp [c]
        nlinarith [Nat.zero_le (c₀ * Nat.log 2 (n + 1))]
  calc
    timeBoundedAt ((q₀.comp p').eval n) x + condTimeBoundedAt ((q₀.comp p').eval n) y x =
        timeBoundedAt (q₀.eval (p'.eval n)) x + condTimeBoundedAt (q₀.eval (p'.eval n)) y x := by
          rw [Polynomial.eval_comp]
    _ ≤ timeBoundedAt (p'.eval n)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (x, y)) + ((c₀ * Nat.log 2 (p'.eval n) + c₀ : ℕ) : ℕ∞) := hSoI
    _ ≤ timeBoundedAt (p.eval n)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (x, y)) + ((c * Nat.log 2 (n + 1) + c : ℕ) : ℕ∞) := by
          exact add_le_add (timeBoundedAt_anti hp) (by exact_mod_cast herr)

end Cslib.Kolmogorov

namespace Cslib.Probability

private theorem card_filter_exists_collision_mul_le_pair_count_eq
    {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {h : ι → X → Y} (hh : IsPairwiseIndependentHash h) {x₁ x₂ : X} (hx : x₁ ≠ x₂) :
    (Finset.univ.filter fun i : ι => h i x₁ = h i x₂).card * Fintype.card Y =
      Fintype.card ι := by
  classical
  by_cases hι0 : Fintype.card ι = 0
  · have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι0
    simp
  · have hιpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hι0
    let nonemptyι : Nonempty ι := Fintype.card_pos_iff.mp hιpos
    let nonemptyY : Nonempty Y := ⟨h (Classical.choice nonemptyι) x₁⟩
    let C : Finset ι := Finset.univ.filter fun i => h i x₁ = h i x₂
    have hι : (Fintype.card ι : ℚ≥0) ≠ 0 := by exact_mod_cast hι0
    have hY : (Fintype.card Y : ℚ≥0) ^ 2 ≠ 0 := by
      exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
    have hjoint (y : Y) :
        (Finset.univ.filter fun i : ι => h i x₁ = y ∧ h i x₂ = y).card *
            Fintype.card Y ^ 2 = Fintype.card ι := by
      have hd := hh.dens_filter_apply_eq_and_apply_eq hx y y
      rw [Finset.dens, div_eq_iff hι] at hd
      have hq :
          ((Finset.univ.filter fun i : ι => h i x₁ = y ∧ h i x₂ = y).card : ℚ≥0) *
              (Fintype.card Y : ℚ≥0) ^ 2 = Fintype.card ι := by
        rw [hd, mul_comm, ← mul_assoc, mul_inv_cancel₀ hY, one_mul]
      exact_mod_cast hq
    have hmap : (C : Set ι).MapsTo (fun i => h i x₁) (Finset.univ : Finset Y) := by
      intro i hi
      exact Finset.mem_univ _
    have hsum : C.card =
        ∑ y ∈ (Finset.univ : Finset Y), (C.filter fun i => h i x₁ = y).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    have hfiber (y : Y) :
        (C.filter fun i => h i x₁ = y).card =
          (Finset.univ.filter fun i : ι => h i x₁ = y ∧ h i x₂ = y).card := by
      congr 1
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h12, h1⟩
        exact ⟨h1, h12.symm.trans h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.trans h2.symm, h1⟩
    have hsumMul : C.card * Fintype.card Y ^ 2 = Fintype.card Y * Fintype.card ι := by
      calc
        C.card * Fintype.card Y ^ 2 =
            (∑ y ∈ (Finset.univ : Finset Y),
              (Finset.univ.filter fun i : ι => h i x₁ = y ∧ h i x₂ = y).card) *
                Fintype.card Y ^ 2 := by
          congr 1
          calc
            C.card = ∑ y ∈ (Finset.univ : Finset Y), (C.filter fun i => h i x₁ = y).card := hsum
            _ = ∑ y ∈ (Finset.univ : Finset Y),
                (Finset.univ.filter fun i : ι => h i x₁ = y ∧ h i x₂ = y).card := by
                  apply Finset.sum_congr rfl
                  intro y hy
                  exact hfiber y
        _ = ∑ y ∈ (Finset.univ : Finset Y),
              ((Finset.univ.filter fun i : ι => h i x₁ = y ∧ h i x₂ = y).card *
                Fintype.card Y ^ 2) := by rw [Finset.sum_mul]
        _ = ∑ _y ∈ (Finset.univ : Finset Y), Fintype.card ι := by
              apply Finset.sum_congr rfl
              intro y hy
              exact hjoint y
        _ = Fintype.card Y * Fintype.card ι := by simp
    have hmul : (C.card * Fintype.card Y) * Fintype.card Y =
        Fintype.card ι * Fintype.card Y := by
      calc
        (C.card * Fintype.card Y) * Fintype.card Y =
            C.card * (Fintype.card Y * Fintype.card Y) := Nat.mul_assoc _ _ _
        _ = C.card * Fintype.card Y ^ 2 := by rw [Nat.pow_two]
        _ = Fintype.card Y * Fintype.card ι := hsumMul
        _ = Fintype.card ι * Fintype.card Y := Nat.mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul

/-- For a pairwise-independent hash family, the number of seeds under which `x` collides with
another element of `S`, times `|Y|`, is at most `|S \ {x}| · |ι|`. -/
theorem IsPairwiseIndependentHash.card_filter_exists_collision_mul_le
    {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {h : ι → X → Y} (hh : IsPairwiseIndependentHash h) (S : Finset X) (x : X) :
    (Finset.univ.filter fun i : ι => ∃ x' ∈ S, x' ≠ x ∧ h i x' = h i x).card * Fintype.card Y ≤
      (S.erase x).card * Fintype.card ι := by
  classical
  let bad : Finset ι := Finset.univ.filter fun i =>
    ∃ x' ∈ S, x' ≠ x ∧ h i x' = h i x
  have hsub : bad ⊆ (S.erase x).biUnion fun x' =>
      Finset.univ.filter fun i : ι => h i x' = h i x := by
    intro i hi
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨x', hxS, hxne, heq⟩
    refine Finset.mem_biUnion.mpr ⟨x', Finset.mem_erase.mpr ⟨hxne, hxS⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  change bad.card * Fintype.card Y ≤ (S.erase x).card * Fintype.card ι
  calc
    bad.card * Fintype.card Y ≤
        ((S.erase x).biUnion fun x' =>
          Finset.univ.filter fun i : ι => h i x' = h i x).card * Fintype.card Y :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ x' ∈ S.erase x,
          (Finset.univ.filter fun i : ι => h i x' = h i x).card) * Fintype.card Y :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ x' ∈ S.erase x,
          ((Finset.univ.filter fun i : ι => h i x' = h i x).card * Fintype.card Y) := by
      rw [Finset.sum_mul]
    _ = ∑ _x' ∈ S.erase x, Fintype.card ι := by
      apply Finset.sum_congr rfl
      intro x' hx'
      exact card_filter_exists_collision_mul_le_pair_count_eq hh (Finset.mem_erase.mp hx').1
    _ = (S.erase x).card * Fintype.card ι := by simp

/-- Isolating seeds: for every set `S` of at most `2 ^ s` strings of length `n` there are `s + 1`
affine hash seeds into `{0,1}^(s+1)` such that every element of `S` is isolated in `S` by one of
them. -/
theorem exists_isolating_seeds {n s : ℕ} (S : Finset (Cslib.BitString n)) (hS : S.card ≤ 2 ^ s) :
    ∃ seeds : Fin (s + 1) → (Fin (s + 1) → Cslib.BitString n) × Cslib.BitString (s + 1),
      ∀ v ∈ S, ∃ i : Fin (s + 1), ∀ v' ∈ S, v' ≠ v →
        Cslib.BitString.LinearHash.affineHash (seeds i) v' ≠
          Cslib.BitString.LinearHash.affineHash (seeds i) v := by
  classical
  let Seed := (Fin (s + 1) → Cslib.BitString n) × Cslib.BitString (s + 1)
  let W := {v : Cslib.BitString n // v ∈ S}
  let hit (seed : Seed) (v : W) : Prop :=
    ∀ v' ∈ S, v' ≠ v.val →
      Cslib.BitString.LinearHash.affineHash seed v' ≠
        Cslib.BitString.LinearHash.affineHash seed v.val
  let collision (v : W) : Finset Seed :=
    Finset.univ.filter fun seed =>
      ∃ v' ∈ S, v' ≠ v.val ∧
        Cslib.BitString.LinearHash.affineHash seed v' =
          Cslib.BitString.LinearHash.affineHash seed v.val
  have hnot (v : W) (seed : Seed) :
      ¬ hit seed v ↔ seed ∈ collision v := by
    constructor
    · intro hbad
      by_contra hno
      apply hbad
      intro v' hv' hne heq
      apply hno
      simp only [collision, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v', hv', hne, heq⟩
    · intro hbad hgood
      simp only [collision, Finset.mem_filter, Finset.mem_univ, true_and] at hbad
      obtain ⟨v', hv', hne, heq⟩ := hbad
      exact (hgood v' hv' hne) heq
  have hcardBad (v : W) :
      Fintype.card {seed : Seed // ¬ hit seed v} = (collision v).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext seed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnot v seed
  have hh : IsPairwiseIndependentHash
      (Cslib.BitString.LinearHash.affineHash (k := s + 1) (n := n)) :=
    Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash (s + 1) n
  have hOutputCard : Fintype.card (Cslib.BitString (s + 1)) = 2 * 2 ^ s := by
    rw [Cslib.BitString.card, pow_succ]
    ring
  have localBound (v : W) :
      2 * Fintype.card {seed : Seed // ¬ hit seed v} ≤ Fintype.card Seed := by
    have hcoll := hh.card_filter_exists_collision_mul_le S v.val
    have hcollision :
        (collision v).card * Fintype.card (Cslib.BitString (s + 1)) ≤
          (S.erase v.val).card * Fintype.card Seed := by
      simpa [collision, Seed] using hcoll
    have herase : (S.erase v.val).card ≤ 2 ^ s := Finset.card_erase_le.trans hS
    have hscaled :
        (2 * (collision v).card) * 2 ^ s ≤ Fintype.card Seed * 2 ^ s := by
      calc
        (2 * (collision v).card) * 2 ^ s =
            (collision v).card * (2 * 2 ^ s) := by ac_rfl
        _ = (collision v).card * Fintype.card (Cslib.BitString (s + 1)) := by
          rw [hOutputCard]
        _ ≤ (S.erase v.val).card * Fintype.card Seed := hcollision
        _ ≤ 2 ^ s * Fintype.card Seed := Nat.mul_le_mul_right _ herase
        _ = Fintype.card Seed * 2 ^ s := Nat.mul_comm _ _
    have hcancel := Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by decide))
    calc
      2 * Fintype.card {seed : Seed // ¬ hit seed v} = 2 * (collision v).card := by
        rw [hcardBad]
      _ ≤ Fintype.card Seed := hcancel
  have hW : Fintype.card W = S.card := by
    change Fintype.card {v : Cslib.BitString n // v ∈ S} = S.card
    exact Fintype.card_coe S
  have hpow : 2 ^ s < 2 ^ (s + 1) := by
    calc
      2 ^ s < 2 ^ s * 2 := by
        have hk : 0 < 2 ^ s := Nat.pow_pos (by decide)
        nlinarith
      _ = 2 ^ (s + 1) := by rw [pow_succ]
  have hsmall : Fintype.card W * 1 ^ (s + 1) < 2 ^ (s + 1) := by
    rw [hW, one_pow, Nat.mul_one]
    exact hS.trans_lt hpow
  obtain ⟨seeds, hseeds⟩ :=
    Cslib.exists_cover_of_scaled_card_lt hit 1 2 (s + 1)
      (fun v => by simpa using localBound v) hsmall
  refine ⟨seeds, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := hseeds ⟨v, hv⟩
  exact ⟨i, by simpa [hit] using hi⟩

end Cslib.Probability

namespace Cslib.Kolmogorov

/-- For computable `G`, `C(G(x, w)) ≤ C(x) + |w| + |sdNat |w|| + O(1)`. -/
private def exists_plain_le_plain_add_of_computable_split (q : List Bool) :
    List Bool × List Bool :=
  let (b, rest) := decodeSelfDelimiting q
  let L := min rest.length (Turing.MultiTapeTM.ofBits b)
  (rest.take L, rest.drop L)

private def exists_plain_le_plain_add_of_computable_stage
    (hdr : List Bool) (z : List Bool × ℕ) : Option (List Bool) :=
  (DescriptionMethod.universalTMRunFor
      (exists_plain_le_plain_add_of_computable_split z.1).2 z.2).elim none
    (fun x => DescriptionMethod.universalTMRunFor
      (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (x, (exists_plain_le_plain_add_of_computable_split z.1).1)) z.2)

/-- The capped decoder, two universal-machine runs, and option bind are polynomial-time. -/
private theorem computable_in_poly_time_plain_postprocess_stage
    (hdr : List Bool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (exists_plain_le_plain_add_of_computable_stage hdr)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
  let decode := Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  let rest : List Bool → List Bool := fun q => (decodeSelfDelimiting q).2
  let value : List Bool → ℕ := fun q =>
    Turing.MultiTapeTM.ofBits (decodeSelfDelimiting q).1
  let L : List Bool → ℕ := fun q => (rest q).length
  let splitW : List Bool → List Bool := fun q => (rest q).take (min (L q) (value q))
  let splitP : List Bool → List Bool := fun q => (rest q).drop (min (L q) (value q))
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp decode
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime value
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp decode)
  have hLength : Turing.MultiTapeTM.ComputableInPolyTime L
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
  have hMin : Turing.MultiTapeTM.ComputableInPolyTime (fun q => min (L q) (value q))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hLength hValue
  have hW : Turing.MultiTapeTM.ComputableInPolyTime splitW
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hMin
  have hP : Turing.MultiTapeTM.ComputableInPolyTime splitP
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hMin
  have hRunIn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ℕ => (splitP z.1, z.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary) := by
    exact (hP.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hRun1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ℕ => DescriptionMethod.universalTMRunFor (splitP z.1) z.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    fun_prop
  have hArgsPair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool => (z.2, splitW z.1.1))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
      (hW.comp ((Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)))
  have hArgs := hArgsPair.encoding_comp
  have hProgram : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool =>
        hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (z.2, splitW z.1.1))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Turing.MultiTapeTM.ComputableInPolyTime.const hdr) hArgs
  have hClock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool => z.1.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hRun2In : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool =>
        (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits (z.2, splitW z.1.1), z.1.2))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary) := by
    exact hProgram.prod hClock
  have hRun2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (List Bool × ℕ) × List Bool =>
        DescriptionMethod.universalTMRunFor
          (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits (z.2, splitW z.1.1)) z.1.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    fun_prop
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun z : List Bool × ℕ =>
      (DescriptionMethod.universalTMRunFor (splitP z.1) z.2).elim none
        (fun x => DescriptionMethod.universalTMRunFor
          (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits (x, splitW z.1)) z.2))
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
    (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits)
  exact Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
    (encA := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
    (encB := Turing.MultiTapeTM.encBits)
    (body := fun a x => DescriptionMethod.universalTMRunFor
      (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (x, splitW a.1)) a.2)
    hRun1
    (Turing.MultiTapeTM.ComputableInPolyTime.const
      (encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (encOut := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) none)
    hRun2

private theorem split_eq_of_self_delimiting_length (w p : List Bool) :
    exists_plain_le_plain_add_of_computable_split (sdNat w.length ++ w ++ p) = (w, p) := by
  have hdecode : decodeSelfDelimiting (sdNat w.length ++ w ++ p) =
      (w.length.bits, w ++ p) := by
    simp [sdNat, List.append_assoc]
  have hlen : w.length ≤ (w ++ p).length := by simp
  dsimp only [exists_plain_le_plain_add_of_computable_split]
  rw [hdecode]
  simp only [Turing.MultiTapeTM.ofBits_bits]
  rw [Nat.min_eq_right hlen]
  exact Prod.ext (List.take_left' rfl) (List.drop_left' rfl)

/-- On a well-formed description, the stage succeeds with the output of the total machine, and
every successful stage has that same output. -/
private theorem plain_postprocess_stage_success_and_unique
    {G : List Bool × List Bool → List Bool} {k : ℕ} {State : Type}
    [Fintype State] (tmG : Turing.MultiTapeTM k Bool State) (eS : State ↪ ℕ)
    (x w p : List Bool)
    (hGtm : tmG.Computes
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, w))
      (G (x, w))) (hp : DescriptionMethod.universalTM.Produces p x) :
    (∃ t, exists_plain_le_plain_add_of_computable_stage
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tmG)))
      (sdNat w.length ++ w ++ p, t) = some (G (x, w))) ∧
    (∀ t y, exists_plain_le_plain_add_of_computable_stage
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tmG)))
      (sdNat w.length ++ w ++ p, t) = some y → y = G (x, w)) := by
  let hdr := Cslib.Encoding.delimit
    (Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tmG))
  let q := sdNat w.length ++ w ++ p
  have hsplit : exists_plain_le_plain_add_of_computable_split q = (w, p) := by
    dsimp [q]
    exact split_eq_of_self_delimiting_length w p
  have hpRun : ∃ t, DescriptionMethod.universalTMRunFor p t = some x := by
    obtain ⟨t, ht⟩ := DescriptionMethod.produces_iff_exists_mem_runFor.mp hp
    exact ⟨t, by simpa [DescriptionMethod.universalTM_runFor] using ht⟩
  have hGProd : DescriptionMethod.universalTM.Produces
      (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (x, w)) (G (x, w)) := by
    have htmProd : (DescriptionMethod.ofMultiTapeTM tmG).Produces
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, w))
        (G (x, w)) := DescriptionMethod.ofMultiTapeTM_produces_iff.mpr hGtm
    obtain ⟨t, ht⟩ := DescriptionMethod.produces_iff_exists_mem_runFor.mp htmProd
    apply DescriptionMethod.Produces.of_mem_runFor
    change G (x, w) ∈ DescriptionMethod.universalTMRunFor
      (Cslib.Encoding.delimit
        (Turing.MultiTapeTM.Universal.eDesc
          (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tmG)) ++
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, w)) t
    rw [DescriptionMethod.universalTMRunFor_delimit_eDesc_append]
    exact ht
  have hGRun : ∃ t, DescriptionMethod.universalTMRunFor
      (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (x, w)) t = some (G (x, w)) := by
    obtain ⟨t, ht⟩ := DescriptionMethod.produces_iff_exists_mem_runFor.mp hGProd
    exact ⟨t, by simpa [DescriptionMethod.universalTM_runFor] using ht⟩
  constructor
  · obtain ⟨t₁, ht₁⟩ := hpRun
    obtain ⟨t₂, ht₂⟩ := hGRun
    refine ⟨max t₁ t₂, ?_⟩
    have hx := DescriptionMethod.universalTMRunFor_mono p (Nat.le_max_left t₁ t₂) ht₁
    have hy := DescriptionMethod.universalTMRunFor_mono
      (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (x, w)) (Nat.le_max_right t₁ t₂) ht₂
    have hxEq : DescriptionMethod.universalTMRunFor p (max t₁ t₂) = some x := by
      simpa using hx
    have hyEq : DescriptionMethod.universalTMRunFor
        (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (x, w)) (max t₁ t₂) = some (G (x, w)) := by
      simpa using hy
    change (DescriptionMethod.universalTMRunFor
        (exists_plain_le_plain_add_of_computable_split q).2 (max t₁ t₂)).elim none
        (fun z => DescriptionMethod.universalTMRunFor
          (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (z, (exists_plain_le_plain_add_of_computable_split q).1)) (max t₁ t₂)) =
      some (G (x, w))
    rw [hsplit, hxEq, Option.elim_some]
    exact hyEq
  · intro t y hstage
    have hinner : ∃ x', DescriptionMethod.universalTMRunFor p t = some x' ∧
        DescriptionMethod.universalTMRunFor
          (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (x', w)) t = some y := by
      change (DescriptionMethod.universalTMRunFor
          (exists_plain_le_plain_add_of_computable_split q).2 t).elim none
          (fun z => DescriptionMethod.universalTMRunFor
            (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
              (z, (exists_plain_le_plain_add_of_computable_split q).1)) t) = some y at hstage
      rw [hsplit] at hstage
      cases hrun : DescriptionMethod.universalTMRunFor p t with
      | none => simp [hrun] at hstage
      | some x' =>
        rw [hrun] at hstage
        simp only [Option.elim_some] at hstage
        refine ⟨x', ?_, ?_⟩
        · rfl
        · exact hstage
    obtain ⟨t₁, ht₁⟩ := hpRun
    obtain ⟨x', hfirst, hsecond⟩ := hinner
    have hx₁ := DescriptionMethod.universalTMRunFor_mono p (Nat.le_max_left t₁ t) ht₁
    have hx₂ := DescriptionMethod.universalTMRunFor_mono p (Nat.le_max_right t₁ t) hfirst
    have hxeq : x' = x := Option.some.inj (hx₂.symm.trans hx₁)
    rw [hxeq] at hsecond
    have hy : DescriptionMethod.universalTM.Produces
        (hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (x, w)) y := by
      apply DescriptionMethod.Produces.of_mem_runFor
      simpa [DescriptionMethod.universalTM_runFor] using hsecond
    exact hy.unique hGProd

/-- Computable post-processing increases plain description length by at most the length of the
auxiliary input, its self-delimiting length header, and a constant. -/
theorem exists_plain_le_plain_add_of_computable
    {G : List Bool × List Bool → List Bool} (hG : Computable G) :
    ∃ c : ℕ, ∀ x w : List Bool,
      plain (G (x, w)) ≤
        plain x + ((w.length + (sdNat w.length).length + c : ℕ) : ℕ∞) := by
  have hundelimit : Computable Cslib.Encoding.undelimit :=
    Turing.MultiTapeTM.ComputableInPolyTime.undelimit.isComputable.computable_bits
  have hdrop : Computable Cslib.Encoding.dropDelimited :=
    Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.isComputable.computable_bits
  let g : List Bool → List Bool := fun u =>
    G (Cslib.Encoding.undelimit u, Cslib.Encoding.dropDelimited u)
  have hg : Computable g := hG.comp (Computable.pair hundelimit hdrop)
  have hmachine : Turing.MultiTapeTM.IsComputable G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.isComputable_of_computable_enc g hg (by
      intro ⟨x, w⟩
      simp [g, Turing.MultiTapeTM.encProd_apply])
  obtain ⟨kG, StateG, hfiniteG, tmG, htmG⟩ :=
    Turing.MultiTapeTM.isComputable_iff.mp hmachine
  let finiteStateG : Finite StateG := hfiniteG
  let fintypeStateG : Fintype StateG := Fintype.ofFinite StateG
  let eS : StateG ↪ ℕ := (Fintype.equivFin StateG).toEmbedding.trans Fin.valEmbedding
  let hdr := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tmG))
  have hstage : Turing.MultiTapeTM.ComputableInPolyTime
      (exists_plain_le_plain_add_of_computable_stage hdr)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
    computable_in_poly_time_plain_postprocess_stage hdr
  let stageSearch : List Bool → ℕ → Option (List Bool) := fun q s =>
    exists_plain_le_plain_add_of_computable_stage hdr (q, s)
  have hstageSearch : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ℕ => stageSearch z.1 z.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    simpa [stageSearch] using hstage
  obtain ⟨kS, StateS, hfiniteS, tmS, C, D, hterm, _hhalts⟩ :=
    Turing.MultiTapeTM.exists_unboundedSearch hstageSearch
  let finiteStateS : Finite StateS := hfiniteS
  obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_universalTM_le_ofMultiTapeTM tmS
  refine ⟨c, fun x w => ?_⟩
  obtain ⟨p, hp, hplen⟩ :=
    DescriptionMethod.exists_length_eq_ecomplexity (M := DescriptionMethod.universalTM)
      (plain_ne_top x)
  have hpU : DescriptionMethod.universalTM.Produces p x := by
    simpa [plain] using hp
  have hplen' : (p.length : ℕ∞) = plain x := by
    simpa [plain] using hplen
  let q := sdNat w.length ++ w ++ p
  have hbehavior := plain_postprocess_stage_success_and_unique
    tmG eS x w p (htmG (x, w)) hpU
  have hsome : ∃ t, (exists_plain_le_plain_add_of_computable_stage hdr (q, t)).isSome := by
    obtain ⟨t, ht⟩ := hbehavior.1
    exact ⟨t, by rw [ht]; simp⟩
  let t := Nat.find hsome
  have htSome : (exists_plain_le_plain_add_of_computable_stage hdr (q, t)).isSome :=
    Nat.find_spec hsome
  obtain ⟨y, hyRun⟩ := Option.isSome_iff_exists.mp htSome
  have hy : y = G (x, w) := hbehavior.2 t y hyRun
  have hnone : ∀ s < t, exists_plain_le_plain_add_of_computable_stage hdr (q, s) = none := by
    intro s hs
    have hnot := Nat.find_min hsome hs
    cases hrun : exists_plain_le_plain_add_of_computable_stage hdr (q, s) with
    | none => rfl
    | some z => simp [hrun] at hnot
  have hsearch := hterm q t y hnone hyRun
  have hsearch' : tmS.Computes q (G (x, w)) := by
    simpa [hy] using hsearch.1
  have hsim := hc (G (x, w))
  have hmachineLen := DescriptionMethod.ecomplexity_ofMultiTapeTM_le hsearch'
  have hqLen : q.length = (sdNat w.length).length + w.length + p.length := by
    simp [q, List.length_append, Nat.add_assoc]
  calc
    plain (G (x, w)) = DescriptionMethod.universalTM.ecomplexity (G (x, w)) := rfl
    _ ≤ (DescriptionMethod.ofMultiTapeTM tmS).ecomplexity (G (x, w)) + c := hsim
    _ ≤ (q.length : ℕ∞) + c := by
      calc
        _ = c + (DescriptionMethod.ofMultiTapeTM tmS).ecomplexity (G (x, w)) := add_comm _ _
        _ ≤ c + (q.length : ℕ∞) := add_le_add_right hmachineLen c
        _ = (q.length : ℕ∞) + c := add_comm _ _
    _ = plain x + ((w.length + (sdNat w.length).length + c : ℕ) : ℕ∞) := by
      rw [hqLen]
      push_cast
      rw [hplen']
      ac_rfl

/-- For computable `g`, `C(g(w)) ≤ |w| + O(1)`. -/
theorem exists_plain_le_length_add_of_computable
    {g : List Bool → List Bool} (hg : Computable g) :
    ∃ c : ℕ, ∀ w : List Bool,
      plain (g w) ≤ ((w.length + c : ℕ) : ℕ∞) := by
  have hmachine : Turing.MultiTapeTM.IsComputable g
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.isComputable_of_computable_enc g hg (by
      intro w
      rfl)
  obtain ⟨k, State, hfinite, tm, htm⟩ :=
    Turing.MultiTapeTM.isComputable_iff.mp hmachine
  obtain ⟨c, hc⟩ :=
    DescriptionMethod.exists_ecomplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨c, fun w => ?_⟩
  have htm' : tm.Computes w (g w) := by
    simpa only [Turing.MultiTapeTM.encBits_apply] using htm w
  calc
    plain (g w) ≤ (DescriptionMethod.ofMultiTapeTM tm).ecomplexity (g w) + c := by
      simpa [plain] using hc (g w)
    _ ≤ (w.length : ℕ∞) + c := by
      simpa only [add_comm] using
        add_le_add_right (DescriptionMethod.ecomplexity_ofMultiTapeTM_le htm')
          (c : ℕ∞)
    _ = ((w.length + c : ℕ) : ℕ∞) := by simp

/-- If `f` is computed within time `T (|w|)`, then `K^{T(|w|)}(f w) ≤ |w| + O(1)`, with no
multiplicative overhead on the time bound. -/
theorem exists_timeBoundedAt_le_of_computableInTimeAndSpace
    {f : List Bool → List Bool} {T S : ℕ → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength f
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ w : List Bool,
      timeBoundedAt (T w.length) (f w) ≤ ((w.length + c : ℕ) : ℕ∞) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, hc⟩ := DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨c, fun w => ?_⟩
  have h1 := DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le (htm w).2.1 (htm w).1
  refine (hc _ _).trans ?_
  simpa [Nat.cast_add] using add_le_add_right h1 (c : ℕ∞)

/-- If `F` is computed within time `T` of the length of the encoded pair `(w, y)`, then
`K^{T(2|w| + 1 + |y|)}(F(w, y) | y) ≤ |w| + O(1)`. -/
theorem exists_condTimeBoundedAt_le_of_computableInTimeAndSpace
    {F : List Bool × List Bool → List Bool} {T S : ℕ → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ w y : List Bool,
      condTimeBoundedAt (T (2 * w.length + 1 + y.length)) (F (w, y)) y ≤
        ((w.length + c : ℕ) : ℕ∞) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hF
  obtain ⟨c, hc⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_condUniversalTM_le_ofMultiTapeTM tm
  refine ⟨c, fun w y => ?_⟩
  have hlen :
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (w, y)).length = 2 * w.length + 1 + y.length := by
    simp
  simpa only [condTimeBoundedAt, hlen] using
    hc (T (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
      (w, y)).length)
      w y (F (w, y)) (htm (w, y)).2.1 (htm (w, y)).1

/-- If `F` has a `ComputableInOWithOutput` certificate with per-input time bound `T`, then
`K^{c (T w + 1)}(F w) ≤ |w| + c` for some constant `c`. -/
theorem exists_timeBoundedAt_le_of_computableInO
    {F : List Bool → List Bool} {T S : List Bool → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ w : List Bool,
      timeBoundedAt (c * (T w + 1)) (F w) ≤ ((w.length + c : ℕ) : ℕ∞) := by
  obtain ⟨c₁, ⟨k, State, hfin, tm, htm⟩, _⟩ := hF
  obtain ⟨c₂, hc₂⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨max c₁ c₂, fun w => ?_⟩
  have htime := (htm w).2.1
  have hcomp := (htm w).1
  have hbound := hc₂ (c₁ * (T w + 1)) (F w)
  have hmachine := DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le htime hcomp
  have hmachine' : (DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity
      (c₁ * (T w + 1)) (F w) ≤ (w.length : ℕ∞) := by
    simpa only [Turing.MultiTapeTM.encBits_apply] using hmachine
  apply (timeBoundedAt_anti
    (Nat.mul_le_mul_right (T w + 1) (Nat.le_max_left c₁ c₂))).trans
  exact hbound.trans (by
    calc
      (DescriptionMethod.ofMultiTapeTM tm).etimeBoundedComplexity
          (c₁ * (T w + 1)) (F w) + c₂ ≤ (w.length : ℕ∞) + c₂ := by
            simpa only [add_comm] using
              add_le_add_right hmachine' (c₂ : ℕ∞)
      _ ≤ ((w.length + max c₁ c₂ : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.add_le_add_left (Nat.le_max_right c₁ c₂) w.length)

/-- The conditional form of `exists_timeBoundedAt_le_of_computableInO`. -/
theorem exists_condTimeBoundedAt_le_of_computableInO
    {F : List Bool × List Bool → List Bool} {T S : List Bool × List Bool → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ w y : List Bool,
      condTimeBoundedAt (c * (T (w, y) + 1)) (F (w, y)) y ≤ ((w.length + c : ℕ) : ℕ∞) := by
  obtain ⟨c₁, ⟨k, State, hfin, tm, htm⟩, _⟩ := hF
  obtain ⟨c₂, hc₂⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_condUniversalTM_le_ofMultiTapeTM tm
  refine ⟨max c₁ c₂, fun w y => ?_⟩
  have htime := (htm (w, y)).2.1
  have hcomp := (htm (w, y)).1
  have hbound := hc₂ (c₁ * (T (w, y) + 1)) w y (F (w, y)) htime hcomp
  apply (condTimeBoundedAt_anti (Nat.mul_le_mul_right _ (Nat.le_max_left c₁ c₂))).trans
  exact hbound.trans (by
    exact_mod_cast Nat.add_le_add_left (Nat.le_max_right c₁ c₂) w.length)

/-- Decoding a delimited binary parameter and expanding it to unary has linear time and space
in the input and reconstructed components. -/
private theorem decode_delimited_unary_parameter_in_o :
    Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : List Bool =>
        (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z),
          Cslib.Encoding.dropDelimited z))
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (fun z => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z) + z.length +
        (Cslib.Encoding.undelimit z).length + (Cslib.Encoding.dropDelimited z).length + 1)
      (fun z => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z) + z.length +
        (Cslib.Encoding.undelimit z).length + (Cslib.Encoding.dropDelimited z).length + 1) := by
  let encOutput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encBits
  let D : List Bool → ℕ × List Bool := fun z =>
    (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z), Cslib.Encoding.dropDelimited z)
  let A : List Bool → ℕ := fun z =>
    Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z) + z.length +
      (Cslib.Encoding.undelimit z).length + (Cslib.Encoding.dropDelimited z).length + 1
  have hUnframe : Turing.MultiTapeTM.ComputableInOWithOutput Cslib.Encoding.undelimit
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits List.length List.length :=
    Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'
      Turing.MultiTapeTM.ComputableInOWithOutput.id'
  have hNatBin : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : List Bool => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun z => z.length + (Cslib.Encoding.undelimit z).length)
      (fun z => z.length + (Cslib.Encoding.undelimit z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp hUnframe
  have hNatUnary := Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hNatBin
  have hRest : Turing.MultiTapeTM.ComputableInOWithOutput Cslib.Encoding.dropDelimited
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits List.length List.length :=
    Turing.MultiTapeTM.ComputableInOWithOutput.dropDelimited'
      Turing.MultiTapeTM.ComputableInOWithOutput.id'
  have hDecode := hNatUnary.prod hRest
  change Turing.MultiTapeTM.ComputableInOWithOutput D Turing.MultiTapeTM.encBits encOutput A A
  refine hDecode.mono 32 ?_ ?_ <;> intro z <;>
    simp [A] <;> omega

/-- If `G` is polynomial-time with its natural parameter in unary, then `G (t, w)` has a
description of length `2 size(t) + 1 + |w| + O(1)` running in time polynomial in `t + |w|`. -/
theorem exists_timeBoundedAt_le_of_unaryParam
    {G : ℕ × List Bool → List Bool}
    (hG : Turing.MultiTapeTM.ComputableInPolyTime G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (t : ℕ) (w : List Bool),
      timeBoundedAt (q.eval (t + w.length)) (G (t, w)) ≤
        ((2 * Nat.size t + 1 + w.length + c : ℕ) : ℕ∞) := by
  let F : List Bool → List Bool := fun z =>
    G (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z),
      Cslib.Encoding.dropDelimited z)
  let D : List Bool → ℕ × List Bool := fun z =>
    (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z), Cslib.Encoding.dropDelimited z)
  let A : List Bool → ℕ := fun z =>
    Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z) + z.length +
      (Cslib.Encoding.undelimit z).length + (Cslib.Encoding.dropDelimited z).length + 1
  obtain ⟨d₀, e₀, hGdeg⟩ := hG.exists_degree
  have hG' : Turing.MultiTapeTM.ComputableInOWithOutput G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun a => ((Turing.MultiTapeTM.encProd
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits a).length + 1) ^ d₀)
      (fun a => ((Turing.MultiTapeTM.encProd
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits a).length + 1) ^ d₀) :=
    hGdeg.inO
  have hD : Turing.MultiTapeTM.ComputableInOWithOutput D Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) A A :=
    decode_delimited_unary_parameter_in_o
  have hcomp := hG'.comp hD
  let L : List Bool → ℕ := fun z =>
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
      (D z)).length + 1
  have hcompBound (z : List Bool) :
      A z + L z ^ d₀ ≤ (4 ^ d₀ + 1) * ((A z) ^ (d₀ + 1) + 1) := by
    have hA : 1 ≤ A z := by dsimp [A]; omega
    have hlen : L z ≤ 4 * A z := by
      simp [L, D, A, Cslib.Encoding.length_delimit, List.length_replicate,
        Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encUnary_apply,
        Turing.MultiTapeTM.encBits_apply]
      omega
    have hpow : L z ^ d₀ ≤ 4 ^ d₀ * (A z) ^ d₀ := by
      calc
        L z ^ d₀ ≤ (4 * A z) ^ d₀ := Nat.pow_le_pow_left hlen d₀
        _ = 4 ^ d₀ * (A z) ^ d₀ := by rw [Nat.mul_pow]
    have hApow : A z ≤ (A z) ^ (d₀ + 1) := by
      have hOne : 1 ≤ (A z) ^ d₀ := Nat.one_le_pow _ _ hA
      calc
        A z = A z * 1 := by omega
        _ ≤ A z * (A z) ^ d₀ := Nat.mul_le_mul_left _ hOne
        _ = (A z) ^ (d₀ + 1) := by rw [pow_succ, Nat.mul_comm]
    have hpow' : (A z) ^ d₀ ≤ (A z) ^ (d₀ + 1) :=
      Nat.pow_le_pow_right hA (Nat.le_succ d₀)
    have hsum : A z + 4 ^ d₀ * (A z) ^ d₀ ≤
        (4 ^ d₀ + 1) * (A z) ^ (d₀ + 1) := by
      calc
        _ ≤ (A z) ^ (d₀ + 1) + 4 ^ d₀ * (A z) ^ (d₀ + 1) :=
          Nat.add_le_add hApow (Nat.mul_le_mul_left _ hpow')
        _ = _ := by ring
    calc
      A z + L z ^ d₀ ≤ A z + 4 ^ d₀ * (A z) ^ d₀ := Nat.add_le_add_left hpow _
      _ ≤ (4 ^ d₀ + 1) * (A z) ^ (d₀ + 1) := hsum
      _ ≤ (4 ^ d₀ + 1) * ((A z) ^ (d₀ + 1) + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hF' : Turing.MultiTapeTM.ComputableInOWithOutput F Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits (fun z => A z ^ (d₀ + 1))
      (fun z => A z ^ (d₀ + 1)) := by
    exact hcomp.mono (4 ^ d₀ + 1) hcompBound hcompBound
  obtain ⟨c, hc⟩ := exists_timeBoundedAt_le_of_computableInO hF'
  let q : Polynomial ℕ := Polynomial.C (2 * (c + 1)) *
    (4 * Polynomial.X + 2) ^ (d₀ + 1)
  refine ⟨q, c, fun t w => ?_⟩
  let p := Cslib.Encoding.delimit (Turing.MultiTapeTM.encNat t) ++ w
  have hpLen : p.length = 2 * Nat.size t + 1 + w.length := by
    simp [p, Cslib.Encoding.length_delimit, Turing.MultiTapeTM.encNat_apply,
      Nat.size_eq_bits_len]
  have hU : Cslib.Encoding.undelimit p = Turing.MultiTapeTM.encNat t := by
    simp [p, Cslib.Encoding.undelimit_delimit_append]
  have hR : Cslib.Encoding.dropDelimited p = w := by
    simp [p, Cslib.Encoding.dropDelimited_delimit_append]
  have hn : Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.encNat t) = t := by
    simp [Turing.MultiTapeTM.ofBits, Turing.MultiTapeTM.encNat_apply,
      Nat.foldr_bit_bits]
  have hFval : F p = G (t, w) := by
    simp [F, hU, hR, Turing.MultiTapeTM.ofBits, Turing.MultiTapeTM.encNat_apply,
      Nat.foldr_bit_bits]
  have hAvalue : A p = t + p.length + Nat.size t + w.length + 1 := by
    simp [A, hU, hR, Turing.MultiTapeTM.ofBits, Turing.MultiTapeTM.encNat_apply,
      Nat.foldr_bit_bits, Nat.size_eq_bits_len]
  let n := t + w.length
  have hsize : Nat.size t ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbase : t + p.length + Nat.size t + w.length + 1 ≤ 4 * n + 2 := by
    rw [hpLen]
    dsimp [n]
    omega
  have hpow :
      (t + p.length + Nat.size t + w.length + 1) ^ (d₀ + 1) + 1 ≤
        2 * (4 * n + 2) ^ (d₀ + 1) := by
    have hpow' : (t + p.length + Nat.size t + w.length + 1) ^ (d₀ + 1) ≤
        (4 * n + 2) ^ (d₀ + 1) := Nat.pow_le_pow_left hbase (d₀ + 1)
    have hone : 1 ≤ (4 * n + 2) ^ (d₀ + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hclock : c * (A p ^ (d₀ + 1) + 1) ≤
      2 * (c + 1) * (4 * n + 2) ^ (d₀ + 1) := by
    rw [hAvalue]
    calc
      c * ((t + p.length + Nat.size t + w.length + 1) ^ (d₀ + 1) + 1) ≤
          c * (2 * (4 * n + 2) ^ (d₀ + 1)) := Nat.mul_le_mul_left c hpow
      _ = 2 * c * (4 * n + 2) ^ (d₀ + 1) := by ring
      _ ≤ 2 * (c + 1) * (4 * n + 2) ^ (d₀ + 1) := by
        calc
          2 * c * (4 * n + 2) ^ (d₀ + 1) =
              2 * (c * (4 * n + 2) ^ (d₀ + 1)) := by ring
          _ ≤ 2 * ((c + 1) * (4 * n + 2) ^ (d₀ + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_add_right c 1))
          _ = 2 * (c + 1) * (4 * n + 2) ^ (d₀ + 1) := by ring
  have hclock' : c * (A p ^ (d₀ + 1) + 1) ≤ q.eval n := by
    simpa [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add] using hclock
  have hbound : timeBoundedAt (c * (A p ^ (d₀ + 1) + 1)) (G (t, w)) ≤
      ((p.length + c : ℕ) : ℕ∞) := by
    simpa [hFval] using hc p
  exact (timeBoundedAt_anti hclock').trans (by simpa [hpLen] using hbound)

/-- Decoding a delimited binary header, expanding its number to unary, and assembling the
conditional input has linear time and space bounds, including on noncanonical headers. -/
private theorem decode_delimited_conditional_unary_parameter_in_o :
    Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : List Bool × List Bool =>
        ((Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1),
          Cslib.Encoding.dropDelimited z.1), z.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      (fun z => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1) +
        z.1.length +
        (Cslib.Encoding.undelimit z.1).length +
        (Cslib.Encoding.dropDelimited z.1).length + z.2.length + 1)
      (fun z => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1) +
        z.1.length +
        (Cslib.Encoding.undelimit z.1).length +
        (Cslib.Encoding.dropDelimited z.1).length + z.2.length + 1) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    Turing.MultiTapeTM.encBits
  let encMiddle := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encBits
  let D : List Bool × List Bool → (ℕ × List Bool) × List Bool := fun z =>
    ((Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1),
      Cslib.Encoding.dropDelimited z.1), z.2)
  let A : List Bool × List Bool → ℕ := fun z =>
    Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1) + z.1.length +
      (Cslib.Encoding.undelimit z.1).length +
      (Cslib.Encoding.dropDelimited z.1).length + z.2.length + 1
  have hfst : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst encInput
      Turing.MultiTapeTM.encBits (fun z => (encInput z).length) (fun z => (encInput z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fst _ _
  have hUnframe : Turing.MultiTapeTM.ComputableInOWithOutput Cslib.Encoding.undelimit
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits List.length List.length :=
    Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'
      Turing.MultiTapeTM.ComputableInOWithOutput.id'
  have hBitsNat := Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat
  have hNatBin : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit p))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun p => p.length + (Cslib.Encoding.undelimit p).length)
      (fun p => p.length + (Cslib.Encoding.undelimit p).length) := by
    exact hBitsNat.comp hUnframe
  have hNatUnary := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp hNatBin
  have hRest : Turing.MultiTapeTM.ComputableInOWithOutput Cslib.Encoding.dropDelimited
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits List.length List.length :=
    Turing.MultiTapeTM.ComputableInOWithOutput.dropDelimited'
      Turing.MultiTapeTM.ComputableInOWithOutput.id'
  have hNatOnPair := hNatUnary.comp hfst
  have hRestOnPair := hRest.comp hfst
  have hFirstTwo := hNatOnPair.prod hRestOnPair
  have hSecond := Turing.MultiTapeTM.ComputableInOWithOutput.snd
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hDecode := hFirstTwo.prod hSecond
  refine hDecode.mono 32 ?_ ?_ <;> intro z <;>
    simp [encInput, Cslib.Encoding.length_delimit,
      Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
      List.length_append] <;> omega

/-- The conditional form of `exists_timeBoundedAt_le_of_unaryParam`. -/
theorem exists_condTimeBoundedAt_le_of_unaryParam
    {G : (ℕ × List Bool) × List Bool → List Bool}
    (hG : Turing.MultiTapeTM.ComputableInPolyTime G
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (t : ℕ) (w y : List Bool),
      condTimeBoundedAt (q.eval (t + w.length + y.length)) (G ((t, w), y)) y ≤
        ((2 * Nat.size t + 1 + w.length + c : ℕ) : ℕ∞) := by
  let F : List Bool × List Bool → List Bool := fun z =>
    G ((Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1),
      Cslib.Encoding.dropDelimited z.1), z.2)
  let D : List Bool × List Bool → (ℕ × List Bool) × List Bool := fun z =>
    ((Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1),
      Cslib.Encoding.dropDelimited z.1), z.2)
  let A : List Bool × List Bool → ℕ := fun z =>
    Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit z.1) +
      z.1.length +
      (Cslib.Encoding.undelimit z.1).length +
      (Cslib.Encoding.dropDelimited z.1).length + z.2.length + 1
  obtain ⟨d₀, e₀, hGdeg⟩ := hG.exists_degree
  have hG' : Turing.MultiTapeTM.ComputableInOWithOutput G
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun a =>
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits a).length + 1) ^ d₀)
      (fun a =>
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits a).length + 1) ^ d₀) := hGdeg.inO
  have hD : Turing.MultiTapeTM.ComputableInOWithOutput D
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits) A A :=
    decode_delimited_conditional_unary_parameter_in_o
  have hcomp := hG'.comp hD
  let L : List Bool × List Bool → ℕ := fun z =>
    (Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits (D z)).length + 1
  have hcompBound (z : List Bool × List Bool) :
      A z + L z ^ d₀ ≤ (4 ^ d₀ + 1) * ((A z) ^ (d₀ + 1) + 1) := by
    have hA : 1 ≤ A z := by dsimp [A]; omega
    have hlen : L z ≤ 4 * A z := by
      simp [L, D, A, Cslib.Encoding.length_delimit, List.length_replicate,
        List.length_append]
      omega
    have hpow : L z ^ d₀ ≤ 4 ^ d₀ * (A z) ^ d₀ := by
      calc
        L z ^ d₀ ≤ (4 * A z) ^ d₀ := Nat.pow_le_pow_left hlen d₀
        _ = 4 ^ d₀ * (A z) ^ d₀ := by rw [Nat.mul_pow]
    have hApow : A z ≤ (A z) ^ (d₀ + 1) := by
      have hOne : 1 ≤ (A z) ^ d₀ := Nat.one_le_pow _ _ hA
      calc
        A z = A z * 1 := by omega
        _ ≤ A z * (A z) ^ d₀ := Nat.mul_le_mul_left _ hOne
        _ = (A z) ^ (d₀ + 1) := by rw [pow_succ, Nat.mul_comm]
    have hpow' : (A z) ^ d₀ ≤ (A z) ^ (d₀ + 1) :=
      Nat.pow_le_pow_right hA (Nat.le_succ d₀)
    have hsum : A z + 4 ^ d₀ * (A z) ^ d₀ ≤
        (4 ^ d₀ + 1) * (A z) ^ (d₀ + 1) := by
      calc
        _ ≤ (A z) ^ (d₀ + 1) + 4 ^ d₀ * (A z) ^ (d₀ + 1) :=
          Nat.add_le_add hApow (Nat.mul_le_mul_left _ hpow')
        _ = _ := by ring
    calc
      A z + L z ^ d₀ ≤ A z + 4 ^ d₀ * (A z) ^ d₀ :=
        Nat.add_le_add_left hpow _
      _ ≤ (4 ^ d₀ + 1) * (A z) ^ (d₀ + 1) := hsum
      _ ≤ (4 ^ d₀ + 1) * ((A z) ^ (d₀ + 1) + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hF' : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits (fun z => A z ^ (d₀ + 1))
      (fun z => A z ^ (d₀ + 1)) := by
    exact hcomp.mono (4 ^ d₀ + 1) hcompBound hcompBound
  obtain ⟨c, hc⟩ := exists_condTimeBoundedAt_le_of_computableInO hF'
  let q : Polynomial ℕ := Polynomial.C (2 * (c + 1)) *
    (4 * Polynomial.X + 2) ^ (d₀ + 1)
  refine ⟨q, c, fun t w y => ?_⟩
  let p := Cslib.Encoding.delimit (Turing.MultiTapeTM.encNat t) ++ w
  have hpLen : p.length = 2 * Nat.size t + 1 + w.length := by
    simp [p, Cslib.Encoding.length_delimit, Turing.MultiTapeTM.encNat_apply,
      Nat.size_eq_bits_len]
  have hU : Cslib.Encoding.undelimit p = Turing.MultiTapeTM.encNat t := by
    simp [p, Cslib.Encoding.undelimit_delimit_append]
  have hR : Cslib.Encoding.dropDelimited p = w := by
    simp [p, Cslib.Encoding.dropDelimited_delimit_append]
  have hn : Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.encNat t) = t := by
    simp [Turing.MultiTapeTM.ofBits, Turing.MultiTapeTM.encNat_apply,
      Nat.foldr_bit_bits]
  have hnBits : Turing.MultiTapeTM.ofBits t.bits = t := by
    simp
  have hFval : F (p, y) = G ((t, w), y) := by
    simp [F, hU, hR, hnBits]
  have hAvalue : A (p, y) = t + Nat.size t + p.length + w.length + y.length + 1 := by
    simp [A, hU, hR, hnBits, Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    omega
  let n := t + w.length + y.length
  have hsize : Nat.size t ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
  have hbase : t + Nat.size t + p.length + w.length + y.length + 1 ≤ 4 * n + 2 := by
    rw [hpLen]
    dsimp [n]
    omega
  have hpow :
      (t + Nat.size t + p.length + w.length + y.length + 1) ^ (d₀ + 1) + 1 ≤
        2 * (4 * n + 2) ^ (d₀ + 1) := by
    have hpow' := Nat.pow_le_pow_left hbase (d₀ + 1)
    have hone : 1 ≤ (4 * n + 2) ^ (d₀ + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hclock : c * (A (p, y) ^ (d₀ + 1) + 1) ≤
      2 * (c + 1) * (4 * n + 2) ^ (d₀ + 1) := by
    rw [hAvalue]
    calc
      c * ((t + Nat.size t + p.length + w.length + y.length + 1) ^ (d₀ + 1) + 1) ≤
          c * (2 * (4 * n + 2) ^ (d₀ + 1)) := Nat.mul_le_mul_left c hpow
      _ = 2 * c * (4 * n + 2) ^ (d₀ + 1) := by ring
      _ ≤ 2 * (c + 1) * (4 * n + 2) ^ (d₀ + 1) := by
        calc
          2 * c * (4 * n + 2) ^ (d₀ + 1) =
              2 * (c * (4 * n + 2) ^ (d₀ + 1)) := by ring
          _ ≤ 2 * ((c + 1) * (4 * n + 2) ^ (d₀ + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_add_right c 1))
          _ = 2 * (c + 1) * (4 * n + 2) ^ (d₀ + 1) := by ring
  have hclock' : c * (A (p, y) ^ (d₀ + 1) + 1) ≤ q.eval n := by
    simpa [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add] using hclock
  have hbound : condTimeBoundedAt (c * (A (p, y) ^ (d₀ + 1) + 1))
      (G ((t, w), y)) y ≤
      ((2 * Nat.size t + 1 + w.length + c : ℕ) : ℕ∞) := by
    simpa [hFval, hpLen, hAvalue] using hc p y
  exact (condTimeBoundedAt_anti hclock').trans (by simpa [n] using hbound)

/-- If `G` is polynomial-time with its natural parameter in unary, then `G (2 ^ k, w)` has a
description of length `|sdNat k| + |w| + O(1)` running in time polynomial in `2 ^ k + |w|`. -/
theorem exists_timeBoundedAt_le_of_twoPowParam
    {G : ℕ × List Bool → List Bool}
    (hG : Turing.MultiTapeTM.ComputableInPolyTime G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (k : ℕ) (w : List Bool),
      timeBoundedAt (q.eval (2 ^ k + w.length)) (G (2 ^ k, w)) ≤
        (((sdNat k).length + w.length + c : ℕ) : ℕ∞) := by
  let D : List Bool → List Bool × List Bool := decodeSelfDelimiting
  let B : List Bool → List Bool := fun u => (D u).1
  let R : List Bool → List Bool := fun u => (D u).2
  let N : List Bool → ℕ := fun u => Turing.MultiTapeTM.ofBits (B u)
  let H : List Bool → ℕ := fun u => 2 ^ N u
  let input : List Bool → ℕ × List Bool := fun u => (H u, R u)
  obtain ⟨dD, eD, hDdegree⟩ :=
    Turing.MultiTapeTM.ComputableInPolyTime.exists_degree
      Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  let TD : List Bool → ℕ := fun u => ((u.length + 1) ^ dD)
  have hDO : Turing.MultiTapeTM.ComputableInOWithOutput D
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      TD TD := by
    exact hDdegree.inO
  have hB : Turing.MultiTapeTM.ComputableInOWithOutput B
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits TD TD := by
    simpa [B, D] using hDO.fst'
  have hR : Turing.MultiTapeTM.ComputableInOWithOutput R
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits TD TD := by
    simpa [R, D] using hDO.snd'
  let TN : List Bool → ℕ := fun u => TD u + (B u).length
  have hN : Turing.MultiTapeTM.ComputableInOWithOutput N
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat TN TN := by
    simpa [N, TN, B, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp hB)
  let TU : List Bool → ℕ := fun u => TN u + N u
  have hU : Turing.MultiTapeTM.ComputableInOWithOutput N
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary TU TU := by
    simpa [TU, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hN)
  let TP : List Bool → ℕ := fun u => TU u + (N u + 1) * 2 ^ N u
  have hPraw := Turing.MultiTapeTM.ComputableInOWithOutput.unary_two_pow.comp hU
  have hP : Turing.MultiTapeTM.ComputableInOWithOutput H
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary TP TP := by
    refine hPraw.mono_le ?_ ?_
    · intro u
      rfl
    · intro u
      simp [TP, TU]
  let TPair : List Bool → ℕ := fun u => TP u + TD u
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput input
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      TPair TPair := by
    simpa [input, TPair, H] using hP.prod hR
  obtain ⟨dG, eG, hGdegree⟩ := hG.exists_degree
  let TG : ℕ × List Bool → ℕ := fun z =>
    ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
      z).length + 1) ^ dG
  have hGO : Turing.MultiTapeTM.ComputableInOWithOutput G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits TG TG := hGdegree.inO
  let T : List Bool → ℕ := fun u => TPair u + TG (input u)
  let F : List Bool → List Bool := fun u => G (input u)
  have hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits T T := by
    simpa [F, T, Function.comp_def] using hGO.comp hPair
  obtain ⟨c₀, hc₀⟩ :=
    exists_timeBoundedAt_le_of_computableInO (F := F) (T := T) (S := T) hF
  obtain ⟨cB, hcB⟩ := hB.length_le_time
  let E : ℕ := max (max dD 2) dG
  let C₀ : ℕ := 2 * 4 ^ dD + cB * (4 ^ dD + 1) + 2 + 2 ^ dG
  let A : ℕ := c₀ * (C₀ + 1)
  let q : Polynomial ℕ := Polynomial.C A * (Polynomial.X + 1) ^ E
  refine ⟨q, c₀, fun k w => ?_⟩
  let u := sdNat k ++ w
  let m := 2 ^ k + w.length + 1
  have hdecode : decodeSelfDelimiting u = (k.bits, w) := by
    simp [u, sdNat]
  have hNvalue : N u = k := by
    simp [N, B, D, hdecode, Turing.MultiTapeTM.ofBits_bits]
  have hRvalue : R u = w := by
    simp [R, D, hdecode]
  have huLen : u.length = (sdNat k).length + w.length := by
    simp [u, List.length_append]
  have hkLeTwoPow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hkSize : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have hkSizeSize : k.size.size ≤ k.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hM : u.length + 1 ≤ 4 * m := by
    rw [huLen, length_sdNat]
    dsimp [m]
    omega
  have hTD : TD u ≤ 4 ^ dD * m ^ dD := by
    dsimp [TD]
    calc
      (u.length + 1) ^ dD ≤ (4 * m) ^ dD := Nat.pow_le_pow_left hM dD
      _ = 4 ^ dD * m ^ dD := by rw [Nat.mul_pow]
  have hmPowD : 1 ≤ m ^ dD := Nat.one_le_pow _ _ hm
  have hBlen : (B u).length ≤ cB * (TD u + 1) := by
    simpa only [Turing.MultiTapeTM.encBits_apply] using hcB u
  have hBlen' : (B u).length ≤ cB * (4 ^ dD + 1) * m ^ dD := by
    have hfactor : TD u + 1 ≤ (4 ^ dD + 1) * m ^ dD := by
      calc
        TD u + 1 ≤ 4 ^ dD * m ^ dD + 1 := Nat.add_le_add_right hTD 1
        _ ≤ (4 ^ dD + 1) * m ^ dD := by nlinarith [hmPowD]
    calc
      (B u).length ≤ cB * (TD u + 1) := hBlen
      _ ≤ cB * ((4 ^ dD + 1) * m ^ dD) := Nat.mul_le_mul_left _ hfactor
      _ = cB * (4 ^ dD + 1) * m ^ dD := by ring
  have hkPow : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hNleM : k ≤ m := by dsimp [m]; omega
  have hk1leM : k + 1 ≤ m := by dsimp [m]; omega
  have hTwoPowLeM : 2 ^ k ≤ m := by dsimp [m]; omega
  have hExpCost : (k + 1) * 2 ^ k ≤ m ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hk1leM hTwoPowLeM
  have hPairLen :
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
        (2 ^ k, w)).length + 1 ≤ 2 * m := by
    simp only [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encUnary_apply,
      Turing.MultiTapeTM.encBits_apply, List.length_append, Encoding.length_delimit,
      List.length_replicate, Order.add_one_le_iff]
    dsimp [m]
    omega
  have hTG : TG (input u) ≤ 2 ^ dG * m ^ dG := by
    simp only [TG, input, H, hNvalue, hRvalue]
    calc
      ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
          (2 ^ k, w)).length + 1) ^ dG ≤ (2 * m) ^ dG := Nat.pow_le_pow_left hPairLen dG
      _ = 2 ^ dG * m ^ dG := by rw [Nat.mul_pow]
  have hE_D : dD ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have hE_2 : 2 ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hE_G : dG ≤ E := le_max_right _ _
  have hmPowE : 1 ≤ m ^ E := Nat.one_le_pow _ _ hm
  have hMD : m ^ dD ≤ m ^ E := Nat.pow_le_pow_right hm hE_D
  have hM2 : m ^ 2 ≤ m ^ E := Nat.pow_le_pow_right hm hE_2
  have hMG : m ^ dG ≤ m ^ E := Nat.pow_le_pow_right hm hE_G
  have hmLEpow : m ≤ m ^ E := by
    calc
      m = m ^ 1 := by simp
      _ ≤ m ^ E := Nat.pow_le_pow_right hm (by omega)
  have hTval : T u = 2 * TD u + (B u).length + k + (k + 1) * 2 ^ k +
      TG (input u) := by
    simp [T, TPair, TP, TU, TN, input, H, N, B, D, hNvalue, hRvalue]
    omega
  have hTbound : T u ≤ C₀ * m ^ E := by
    have hTD' : TD u ≤ 4 ^ dD * m ^ E := hTD.trans
      (Nat.mul_le_mul_left _ hMD)
    have hBlen'' : (B u).length ≤ cB * (4 ^ dD + 1) * m ^ E :=
      hBlen'.trans (Nat.mul_le_mul_left _ hMD)
    have hk' : k ≤ m ^ E := hNleM.trans hmLEpow
    have hExp' : (k + 1) * 2 ^ k ≤ m ^ E := hExpCost.trans hM2
    have hTG' : TG (input u) ≤ 2 ^ dG * m ^ E := hTG.trans
      (Nat.mul_le_mul_left _ hMG)
    have h2TD : 2 * TD u ≤ 2 * (4 ^ dD * m ^ E) :=
      Nat.mul_le_mul_left 2 hTD'
    calc
      T u = 2 * TD u + (B u).length + k + (k + 1) * 2 ^ k + TG (input u) := hTval
      _ ≤ 2 * (4 ^ dD * m ^ E) + cB * (4 ^ dD + 1) * m ^ E +
          m ^ E + m ^ E + 2 ^ dG * m ^ E := by omega
      _ = C₀ * m ^ E := by
        dsimp [C₀]
        ring
  have hclock : c₀ * (T u + 1) ≤ q.eval (2 ^ k + w.length) := by
    change c₀ * (T u + 1) ≤
      (Polynomial.C A * (Polynomial.X + 1) ^ E).eval (2 ^ k + w.length)
    have hTplus : T u + 1 ≤ (C₀ + 1) * m ^ E := by
      calc
        T u + 1 ≤ C₀ * m ^ E + 1 := Nat.add_le_add_right hTbound 1
        _ ≤ (C₀ + 1) * m ^ E := by nlinarith [hmPowE]
    simpa [A, m, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.mul_assoc] using
      Nat.mul_le_mul_left c₀ hTplus
  have hFvalue : F u = G (2 ^ k, w) := by
    simp [F, input, H, hNvalue, hRvalue]
  have hbound := hc₀ u
  rw [hFvalue, huLen] at hbound
  exact (timeBoundedAt_anti hclock).trans hbound

/-- From `K^{t₁}(y) ≤ s₁` and `K^{t₂}(x | y) ≤ s₂`:
`K^{q(t₁ + t₂ + s₁ + s₂ + |x| + |y|)}(x) ≤ s₁ + s₂ + |sdNat s₁| + 2 size(t₁) + 2 size(t₂) + c`. -/
theorem exists_timeBoundedAt_le_of_condTimeBoundedAt :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (t₁ t₂ s₁ s₂ : ℕ) (x y : List Bool),
      timeBoundedAt t₁ y ≤ (s₁ : ℕ∞) →
      condTimeBoundedAt t₂ x y ≤ (s₂ : ℕ∞) →
      timeBoundedAt (q.eval (t₁ + t₂ + s₁ + s₂ + x.length + y.length)) x ≤
        ((s₁ + s₂ + (sdNat s₁).length + 2 * Nat.size t₁ + 2 * Nat.size t₂ + c : ℕ) : ℕ∞) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encBits
  let decodeArg : ℕ × List Bool → List Bool × List Bool :=
    fun a => decodeSelfDelimiting a.2
  let argValue : ℕ × List Bool → ℕ := fun a =>
    Turing.MultiTapeTM.ofBits (decodeArg a).1
  let argRest : ℕ × List Bool → List Bool := fun a => (decodeArg a).2
  let argLimit : ℕ × List Bool → ℕ := fun a => min (argRest a).length (argValue a)
  let first : ℕ × List Bool → List Bool := fun a => (argRest a).take (argLimit a)
  let second : ℕ × List Bool → List Bool := fun a => (argRest a).drop (argLimit a)
  let G : ℕ × List Bool → List Bool := fun a =>
    ((DescriptionMethod.universalTMRunFor (first a) a.1).elim none
      (fun yy => DescriptionMethod.condUniversalTMRunFor (second a) yy a.1)).getD []
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeArg encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    exact Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime argValue encInput
      Turing.MultiTapeTM.encNat := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hDecode)
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime argRest encInput
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hDecode
  have hRestLength : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (argRest a).length)
      encInput Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
  have hLimit : Turing.MultiTapeTM.ComputableInPolyTime argLimit encInput
      Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hRestLength hValue
  have hFirst : Turing.MultiTapeTM.ComputableInPolyTime first encInput
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hLimit
  have hSecond : Turing.MultiTapeTM.ComputableInPolyTime second encInput
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hLimit
  have hClock : Turing.MultiTapeTM.ComputableInPolyTime (fun a : ℕ × List Bool => a.1)
      encInput Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hRunFirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : ℕ × List Bool => DescriptionMethod.universalTMRunFor (first a) a.1)
      encInput (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    fun_prop
  have hSecondInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool => (second a.1, (a.2, a.1.1)))
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)) := by
    fun_prop
  have hRunSecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : (ℕ × List Bool) × List Bool =>
        DescriptionMethod.condUniversalTMRunFor (second a.1) a.2 a.1.1)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    fun_prop
  have hCombined : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : ℕ × List Bool =>
        (DescriptionMethod.universalTMRunFor (first a) a.1).elim none
          (fun yy => DescriptionMethod.condUniversalTMRunFor (second a) yy a.1))
      encInput (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    exact hRunFirst.optionElimWithInput
      (fallback := fun _ => (none : Option (List Bool)))
      (body := fun a yy => DescriptionMethod.condUniversalTMRunFor (second a) yy a.1)
      (Turing.MultiTapeTM.ComputableInPolyTime.const none) hRunSecond
  have hG : Turing.MultiTapeTM.ComputableInPolyTime G encInput
      Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hCombined
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  obtain ⟨q₀, c₀, hUnary⟩ := exists_timeBoundedAt_le_of_unaryParam hG
  let q : Polynomial ℕ := q₀.comp (4 * Polynomial.X + 1)
  refine ⟨q, c₀ + 1, fun t₁ t₂ s₁ s₂ x y h₁ h₂ => ?_⟩
  obtain ⟨p₁, hp₁, hRun₁⟩ := timeBoundedAt_le_natCast_iff.mp h₁
  obtain ⟨p₂, hp₂, hRun₂⟩ := condTimeBoundedAt_le_natCast_iff.mp h₂
  have hRun₁' : y ∈ DescriptionMethod.universalTMRunFor p₁ t₁ := by
    simpa only [DescriptionMethod.universalTM_runFor] using hRun₁
  have hRun₂' : x ∈ DescriptionMethod.condUniversalTMRunFor p₂ y t₂ := by
    simpa only [DescriptionMethod.condUniversalTM_runFor] using hRun₂
  let T := max t₁ t₂
  have hRun₁T := DescriptionMethod.universalTMRunFor_mono p₁
    (Nat.le_max_left t₁ t₂) hRun₁'
  have hRun₂T := DescriptionMethod.condUniversalTMRunFor_mono p₂ y
    (Nat.le_max_right t₁ t₂) hRun₂'
  have hRun₁Eq : DescriptionMethod.universalTMRunFor p₁ T = some y :=
    Option.mem_def.mp hRun₁T
  have hRun₂Eq : DescriptionMethod.condUniversalTMRunFor p₂ y T = some x :=
    Option.mem_def.mp hRun₂T
  let u := sdNat p₁.length ++ (p₁ ++ p₂)
  have hDecodeU : decodeSelfDelimiting u = (p₁.length.bits, p₁ ++ p₂) := by
    simp [u, sdNat, decodeSelfDelimiting_selfDelimitingCode_append]
  have hFirstU : first (T, u) = p₁ := by
    dsimp [first, argRest, argLimit, argValue, decodeArg]
    rw [hDecodeU]
    simp only [Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits]
    rw [Nat.min_eq_right (by simp)]
    simp
  have hSecondU : second (T, u) = p₂ := by
    dsimp [second, argRest, argLimit, argValue, decodeArg]
    rw [hDecodeU]
    simp only [Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits]
    rw [Nat.min_eq_right (by simp)]
    simp
  have hGValue : G (T, u) = x := by
    simp [G, hFirstU, hSecondU, hRun₁Eq, hRun₂Eq]
  have hBound := hUnary T u
  have hBoundX : timeBoundedAt (q₀.eval (T + u.length)) x ≤
      ((2 * Nat.size T + 1 + u.length + c₀ : ℕ) : ℕ∞) := by
    simpa only [hGValue] using hBound
  have hLengthSd : (sdNat p₁.length).length ≤ (sdNat s₁).length := by
    rw [length_sdNat, length_sdNat]
    have hSize := Nat.size_le_size hp₁
    have hSizeSize := Nat.size_le_size hSize
    omega
  have hLengthU : u.length ≤ (sdNat s₁).length + s₁ + s₂ := by
    dsimp [u]
    simp only [List.length_append]
    omega
  have hSizeT : Nat.size T ≤ Nat.size t₁ + Nat.size t₂ := by
    by_cases ht : t₁ ≤ t₂
    · simp [T, Nat.max_eq_right ht]
    · have ht' : t₂ ≤ t₁ := Nat.le_of_not_ge ht
      simp [T, Nat.max_eq_left ht']
  have hSizeSd : (sdNat s₁).length ≤ 3 * s₁ + 1 := by
    rw [length_sdNat]
    have hSize := Nat.size_le_self s₁
    have hSizeSize := Nat.size_le_self (Nat.size s₁)
    omega
  let n := t₁ + t₂ + s₁ + s₂ + x.length + y.length
  have hClock : T + u.length ≤ 4 * n + 1 := by
    dsimp [n]
    omega
  have hEvalMono : ∀ {a b : ℕ}, a ≤ b → q₀.eval a ≤ q₀.eval b := by
    intro a b hab
    refine Polynomial.induction_on' q₀ ?_ ?_
    · intro p r hp hr
      simpa only [Polynomial.eval_add] using Nat.add_le_add hp hr
    · intro k d
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left hab k)
  have hEval : q₀.eval (T + u.length) ≤ q.eval n := by
    calc
      q₀.eval (T + u.length) ≤ q₀.eval (4 * n + 1) := hEvalMono hClock
      _ = q.eval n := by simp [q, Polynomial.eval_comp]
  have hFinalBound := (timeBoundedAt_anti hEval).trans hBoundX
  have hCost : 2 * Nat.size T + 1 + u.length + c₀ ≤
      s₁ + s₂ + (sdNat s₁).length + 2 * Nat.size t₁ + 2 * Nat.size t₂ + (c₀ + 1) := by
    omega
  calc
    timeBoundedAt (q.eval n) x ≤
        ((2 * Nat.size T + 1 + u.length + c₀ : ℕ) : ℕ∞) := hFinalBound
    _ ≤ ((s₁ + s₂ + (sdNat s₁).length + 2 * Nat.size t₁ +
        2 * Nat.size t₂ + (c₀ + 1) : ℕ) : ℕ∞) := by exact_mod_cast hCost

end Cslib.Kolmogorov
