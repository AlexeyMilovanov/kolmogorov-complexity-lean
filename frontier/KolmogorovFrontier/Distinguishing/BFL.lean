/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import KolmogorovFrontier.Shared.DistinguishingMeasures
import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.Distinguishing.Basic
import KolmogorovFrontier.Distinguishing.IsolatingHash
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Distinguishing complexity of sets in `P` and of sparse sets

For a set `A ∈ P`, every member `x` has `CD^t(x) ≤ 2 log ‖A^{=|x|}‖ + 2 log |x| + O(1)` in
polynomial time `t`, without oracle (Corollary 3.4 of Buhrman, Fortnow and Laplante), and the same
bound holds for `CND^t`. A set `S` is sparse iff every member has logarithmic distinguishing
complexity relative to `S`, and, for `S ∈ P`, iff every member has logarithmic distinguishing
complexity without oracle (Corollary 3.5, items 1 and 2).

## Main results

* `Cslib.Kolmogorov.exists_cdLenAt_le_of_mem_P`: the bound for sets in `P`.
* `Cslib.Kolmogorov.exists_log_ncard_slice_le_of_mem_SPARSE`,
  `Cslib.Kolmogorov.mem_SPARSE_of_forall_encard_slice_lt`: slices of sparse sets.
* `Cslib.Kolmogorov.mem_SPARSE_iff_exists_cdLenOracleAt_le`,
  `Cslib.Kolmogorov.mem_SPARSE_iff_exists_cdLenAt_le`: characterizations of sparse sets.
* `Cslib.Kolmogorov.exists_cndLenAt_le_of_mem_P`: the nondeterministic form for sets in `P`.

## References

* H. Buhrman, L. Fortnow, S. Laplante, *Resource-bounded Kolmogorov complexity revisited*,
  SIAM J. Comput. 31(3), 2002.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Kolmogorov

/-- Corollary 3.4 of Buhrman, Fortnow and Laplante: for `A ∈ P` there are a polynomial `q` and a
constant `c` such that every `x ∈ A` has `CD^t(x) ≤ 2 log ‖A^{=|x|}‖ + 2 log |x| + c` for all
`t ≥ q(|x|)`. -/
theorem exists_cdLenAt_le_of_mem_P {A : Set (List Bool)}
    (hA : A ∈ Cslib.Complexity.P encBits) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ x ∈ A, ∀ t : ℕ, q.eval x.length ≤ t →
      cdLenAt t x [] ≤
        ((2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
          2 * Nat.log 2 x.length + c : ℕ) : ℕ∞) := by
  obtain ⟨fA, hfA, hmem⟩ := Cslib.Complexity.mem_P.mp hA
  obtain ⟨hdr, pF, hpF, hmono, hrun⟩ :=
    exists_condUniversalTMRunFor_eq_of_computableInPolyTime
      (computableInPolyTime_bflDecide hfA)
  let q : Polynomial ℕ := pF.comp (10 * Polynomial.X + 22)
  refine ⟨q, 10 + hdr.length, ?_⟩
  intro x hx t ht
  obtain ⟨m, r, hr, hlen, hinput, hres⟩ := exists_bflData_length_le A hx
  let w := bflData m r
  have hq : q.eval x.length = pF.eval (10 * x.length + 22) := by
    simp [q, Polynomial.eval_comp]
  have htime : ∀ z : List Bool, z.length = x.length →
      pF.eval (encProd encBits encBits (w, encProd encBits encBits (z, []))).length ≤ t := by
    intro z hz
    calc
      pF.eval (encProd encBits encBits (w, encProd encBits encBits (z, []))).length ≤
          pF.eval (10 * x.length + 22) := hmono (hinput z hz)
      _ = q.eval x.length := hq.symm
      _ ≤ t := ht
  have hdec : ∀ z : List Bool, z.length = x.length →
      (bflDecide fA (w, encProd encBits encBits (z, [])) = [true] ↔ z = x) := by
    intro z hz
    constructor
    · intro hout
      have hb : fA z && decide (Cslib.BitString.binaryValue z % (m + 1) = r) = true := by
        simpa [bflDecide, w, encProd_apply, encBits_apply,
          Cslib.Encoding.undelimit_delimit_append, bflResidueOK_bflData hr] using hout
      have hparts := Bool.and_eq_true_iff.mp hb
      have hzA : z ∈ A := (hmem z).mpr hparts.1
      exact (hres z hzA hz).mp (of_decide_eq_true hparts.2)
    · intro hzx
      subst z
      have hfx : fA x = true := (hmem x).mp hx
      have hxr : Cslib.BitString.binaryValue x % (m + 1) = r :=
        (hres x hx (by rfl)).mpr rfl
      simp [bflDecide, w, encProd_apply, encBits_apply,
        bflResidueOK_bflData hr, hfx, hxr]
  have hcd := cdLenAt_le_of_decider (F := bflDecide fA) (hdr := hdr) (pF := pF)
    hrun htime hdec
  have hbound : w.length + hdr.length ≤
      2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
        2 * Nat.log 2 x.length + (10 + hdr.length) := by
    dsimp [w]
    omega
  exact hcd.trans (by exact_mod_cast hbound)

/-- The slices of a sparse set have logarithmic `log`-size: `log ‖S^{=n}‖ ≤ C (log n + 1)`. -/
theorem exists_log_ncard_slice_le_of_mem_SPARSE {S : Set (List Bool)}
    (hS : S ∈ Cslib.Complexity.SPARSE encBits) :
    ∃ C : ℕ, ∀ n : ℕ, Nat.log 2 {z | z ∈ S ∧ z.length = n}.ncard ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨p, hp, hSparse⟩ := Cslib.Complexity.mem_SPARSE.mp hS
  obtain ⟨D, c₀, hpoly⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hp
  refine ⟨c₀ + D, fun n => ?_⟩
  let A : Set (List Bool) := {z | z ∈ S ∧ z.length = n}
  let k := Nat.log 2 n + 1
  have hAfinite : A.Finite := by
    apply (List.finite_length_eq Bool n).subset
    intro z hz
    change z ∈ S ∧ z.length = n at hz
    exact hz.2
  have hsub : A ⊆ {z ∈ S | (encBits z).length ≤ n} := by
    intro z hz
    change z ∈ S ∧ z.length = n at hz
    change z ∈ S ∧ (encBits z).length ≤ n
    exact ⟨hz.1, by simpa only [encBits_apply] using hz.2.le⟩
  have hcard : A.ncard ≤ n ^ D + c₀ := by
    have hcast : (A.ncard : ℕ∞) ≤ (n ^ D + c₀ : ℕ) := by
      calc
        (A.ncard : ℕ∞) = A.encard := hAfinite.cast_ncard_eq
        _ ≤ p n := (Set.encard_mono hsub).trans (hSparse n)
        _ ≤ n ^ D + c₀ := by exact_mod_cast hpoly n
    exact Nat.cast_le.mp hcast
  have hk : 1 ≤ k := by simp [k]
  have hn : n ≤ 2 ^ k := by
    exact (by simpa [k] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  have hbase : n ^ D ≤ 2 ^ (D * k) := by
    calc
      n ^ D ≤ (2 ^ k) ^ D := by gcongr
      _ = 2 ^ (k * D) := by rw [Nat.pow_mul]
      _ = 2 ^ (D * k) := by rw [Nat.mul_comm]
  have hadd : ∀ c : ℕ, n ^ D + c ≤ 2 ^ (D * k + c) := by
    intro c
    induction c with
    | zero => simpa using hbase
    | succ c ih =>
      calc
        n ^ D + Nat.succ c = (n ^ D + c) + 1 := by omega
        _ ≤ 2 ^ (D * k + c) + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (D * k + c + 1) := by
          rw [pow_succ]
          have hpowpos : 1 ≤ 2 ^ (D * k + c) := Nat.one_le_two_pow
          omega
        _ = 2 ^ (D * k + Nat.succ c) := by congr 1
  have hNpow : A.ncard ≤ 2 ^ (D * k + c₀) := hcard.trans (hadd c₀)
  have hlog : Nat.log 2 A.ncard ≤ D * k + c₀ := by
    calc
      Nat.log 2 A.ncard ≤ Nat.log 2 (2 ^ (D * k + c₀)) := Nat.log_mono_right hNpow
      _ = D * k + c₀ := Nat.log_pow (by decide : 1 < 2) _
  have hscale : D * k + c₀ ≤ (c₀ + D) * k := by
    calc
      D * k + c₀ ≤ D * k + c₀ * k :=
        Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left c₀ hk) (D * k)
      _ = (c₀ + D) * k := by ring
  simpa [A, k] using hlog.trans hscale

/-- A set whose slices satisfy `‖S^{=n}‖ < 2 ^ (c (log n + 1) + 1)` for all `n` is sparse. -/
theorem mem_SPARSE_of_forall_encard_slice_lt {S : Set (List Bool)} (c : ℕ)
    (h : ∀ n : ℕ, {z | z ∈ S ∧ z.length = n}.encard < 2 ^ (c * (Nat.log 2 n + 1) + 1)) :
    S ∈ Cslib.Complexity.SPARSE encBits := by
  let slice : ℕ → Set (List Bool) := fun m => {z | z ∈ S ∧ z.length = m}
  let p : ℕ → ℕ := fun n => 2 ^ (c + 1) * (n + 1) ^ (c + 1)
  have hlogpow (m : ℕ) : 2 ^ Nat.log 2 m ≤ m + 1 := by
    cases m with
    | zero => simp
    | succ m =>
        exact (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)).trans (Nat.le_succ _)
  have hslice (m : ℕ) : (slice m).encard ≤ (2 ^ (c + 1) * (m + 1) ^ c : ℕ) := by
    have hfinite : (slice m).Finite := by
      apply (List.finite_length_eq Bool m).subset
      intro z hz
      exact hz.2
    have hcard : (slice m).ncard < 2 ^ (c * (Nat.log 2 m + 1) + 1) := by
      have hh := h m
      rw [← hfinite.cast_ncard_eq] at hh
      exact_mod_cast hh
    have hpow : 2 ^ (c * (Nat.log 2 m + 1) + 1) =
        2 ^ (c + 1) * (2 ^ Nat.log 2 m) ^ c := by
      calc
        _ = 2 ^ ((c + 1) + Nat.log 2 m * c) := by congr 1; ring
        _ = 2 ^ (c + 1) * 2 ^ (Nat.log 2 m * c) := by rw [Nat.pow_add]
        _ = 2 ^ (c + 1) * (2 ^ Nat.log 2 m) ^ c := by rw [Nat.pow_mul]
    have hbound : 2 ^ (c * (Nat.log 2 m + 1) + 1) ≤
        2 ^ (c + 1) * (m + 1) ^ c := by
      rw [hpow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlogpow m) c)
    have hcard_le : (slice m).ncard ≤ 2 ^ (c + 1) * (m + 1) ^ c :=
      hcard.le.trans hbound
    rw [← hfinite.cast_ncard_eq]
    exact_mod_cast hcard_le
  have hbounded (n : ℕ) : {z | z ∈ S ∧ z.length ≤ n}.encard ≤ (p n : ℕ∞) := by
    have hsub : {z | z ∈ S ∧ z.length ≤ n} ⊆ ⋃ m ∈ (Finset.range (n + 1)), slice m := by
      intro z hz
      have hm : z.length ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hz.2)
      refine Set.mem_iUnion.mpr ⟨z.length, Set.mem_iUnion.mpr ⟨hm, ?_⟩⟩
      change z ∈ S ∧ z.length = z.length
      exact ⟨hz.1, rfl⟩
    calc
      {z | z ∈ S ∧ z.length ≤ n}.encard ≤ (⋃ m ∈ (Finset.range (n + 1)), slice m).encard :=
        Set.encard_le_encard hsub
      _ ≤ ∑ m ∈ Finset.range (n + 1), (slice m).encard :=
        Finset.set_encard_biUnion_le _ _
      _ ≤ ∑ m ∈ Finset.range (n + 1),
          ((2 ^ (c + 1) * (n + 1) ^ c : ℕ) : ℕ∞) := by
        apply Finset.sum_le_sum
        intro m hm
        calc
          (slice m).encard ≤ (2 ^ (c + 1) * (m + 1) ^ c : ℕ∞) := by exact_mod_cast hslice m
          _ ≤ (2 ^ (c + 1) * (n + 1) ^ c : ℕ∞) := by
            have hm' : m + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
            exact_mod_cast (Nat.mul_le_mul_left (2 ^ (c + 1))
              (Nat.pow_le_pow_left hm' c))
      _ = p n := by
        simp only [p, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
          Nat.cast_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [pow_succ]
        ring
  apply Cslib.Complexity.mem_SPARSE.mpr
  refine ⟨p, ?_, ?_⟩
  · apply Cslib.polynomiallyBounded_iff_le.mpr
    exact ⟨2 ^ (c + 1), c + 1, fun n => le_rfl⟩
  · intro n
    simpa only [encBits_apply] using hbounded n

/-- Corollary 3.5 (item 1) of Buhrman, Fortnow and Laplante: a set `S` is sparse iff for some
polynomial `q` and constant `c` every `x ∈ S` has `CD^{q(|x|),S}(x) ≤ c (log |x| + 1)`. -/
theorem mem_SPARSE_iff_exists_cdLenOracleAt_le {S : Set (List Bool)} :
    S ∈ Cslib.Complexity.SPARSE encBits ↔
      ∃ (q : Polynomial ℕ) (c : ℕ), ∀ x ∈ S,
        cdLenOracleAt S (q.eval x.length) x [] ≤ ((c * (Nat.log 2 x.length + 1) : ℕ) : ℕ∞) := by
  constructor
  · intro hS
    obtain ⟨C, hC⟩ := exists_log_ncard_slice_le_of_mem_SPARSE hS
    obtain ⟨q, c₀, hc₀⟩ := exists_cdLenOracleAt_le
    refine ⟨q, 2 * C + 2 + c₀, ?_⟩
    intro x hx
    have hbound := hc₀ S x hx (q.eval x.length) le_rfl
    have hlog := hC x.length
    have hk : 1 ≤ Nat.log 2 x.length + 1 := by omega
    have hnat :
        2 * Nat.log 2 {z | z ∈ S ∧ z.length = x.length}.ncard +
          2 * Nat.log 2 x.length + c₀ ≤
        (2 * C + 2 + c₀) * (Nat.log 2 x.length + 1) := by
      calc
        _ ≤ 2 * (C * (Nat.log 2 x.length + 1)) +
              2 * Nat.log 2 x.length + c₀ := by omega
        _ ≤ 2 * (C * (Nat.log 2 x.length + 1)) +
              2 * (Nat.log 2 x.length + 1) + c₀ * (Nat.log 2 x.length + 1) := by
          have hlog' : Nat.log 2 x.length ≤ Nat.log 2 x.length + 1 := Nat.le_add_right _ _
          have hc' : c₀ ≤ c₀ * (Nat.log 2 x.length + 1) := by
            simpa using Nat.mul_le_mul_left c₀ hk
          omega
        _ = (2 * C + 2 + c₀) * (Nat.log 2 x.length + 1) := by ring
    exact hbound.trans (by exact_mod_cast hnat)
  · rintro ⟨q, c, hcd⟩
    apply mem_SPARSE_of_forall_encard_slice_lt c
    intro n
    let k := c * (Nat.log 2 n + 1) + 1
    have hsub : {z | z ∈ S ∧ z.length = n} ⊆
        {x | x.length = n ∧ cdLenOracleAt S (q.eval n) x [] < (k : ℕ∞)} := by
      intro z hz
      rcases hz with ⟨hzS, hzn⟩
      refine ⟨hzn, ?_⟩
      have hle : cdLenOracleAt S (q.eval n) z [] ≤
          ((c * (Nat.log 2 n + 1) : ℕ) : ℕ∞) := by
        simpa only [hzn] using hcd z hzS
      have hlt : ((c * (Nat.log 2 n + 1) : ℕ) : ℕ∞) < (k : ℕ∞) := by
        exact_mod_cast (Nat.lt_succ_self (c * (Nat.log 2 n + 1)))
      exact hle.trans_lt hlt
    calc
      {z | z ∈ S ∧ z.length = n}.encard ≤
          {x | x.length = n ∧ cdLenOracleAt S (q.eval n) x [] < (k : ℕ∞)}.encard :=
        Set.encard_mono hsub
      _ < 2 ^ k := encard_setOf_cdLenOracleAt_lt S (q.eval n) n k []
      _ = 2 ^ (c * (Nat.log 2 n + 1) + 1) := by rfl

/-- Corollary 3.5 (item 2) of Buhrman, Fortnow and Laplante: a set `S ∈ P` is sparse iff for some
polynomial `q` and constant `c` every `x ∈ S` has `CD^{q(|x|)}(x) ≤ c (log |x| + 1)`. -/
theorem mem_SPARSE_iff_exists_cdLenAt_le {S : Set (List Bool)}
    (hS : S ∈ Cslib.Complexity.P encBits) :
    S ∈ Cslib.Complexity.SPARSE encBits ↔
      ∃ (q : Polynomial ℕ) (c : ℕ), ∀ x ∈ S,
        cdLenAt (q.eval x.length) x [] ≤ ((c * (Nat.log 2 x.length + 1) : ℕ) : ℕ∞) := by
  constructor
  · intro hSparse
    obtain ⟨C, hC⟩ := exists_log_ncard_slice_le_of_mem_SPARSE hSparse
    obtain ⟨q, c₀, hcd⟩ := exists_cdLenAt_le_of_mem_P hS
    refine ⟨q, 2 * C + 2 + c₀, fun x hx => ?_⟩
    let k := Nat.log 2 x.length + 1
    have hk : 1 ≤ k := by simp [k]
    have hlog := hC x.length
    have hbound := hcd x hx (q.eval x.length) le_rfl
    have hnat :
        2 * Nat.log 2 {z | z ∈ S ∧ z.length = x.length}.ncard +
            2 * Nat.log 2 x.length + c₀ ≤ (2 * C + 2 + c₀) * k := by
      calc
        2 * Nat.log 2 {z | z ∈ S ∧ z.length = x.length}.ncard +
            2 * Nat.log 2 x.length + c₀ ≤ 2 * (C * k) + 2 * k + c₀ := by
          have hslice :
              2 * Nat.log 2 {z | z ∈ S ∧ z.length = x.length}.ncard ≤ 2 * (C * k) := by
            dsimp [k]
            exact Nat.mul_le_mul_left 2 hlog
          have hlen : 2 * Nat.log 2 x.length ≤ 2 * k := by
            exact Nat.mul_le_mul_left 2 (Nat.le_succ (Nat.log 2 x.length))
          exact Nat.add_le_add_right (Nat.add_le_add hslice hlen) c₀
        _ ≤ 2 * (C * k) + 2 * k + c₀ * k := by
          have hc : c₀ ≤ c₀ * k := by
            simpa using Nat.mul_le_mul_left c₀ hk
          exact Nat.add_le_add_left hc (2 * (C * k) + 2 * k)
        _ = (2 * C + 2 + c₀) * k := by ring
    calc
      cdLenAt (q.eval x.length) x [] ≤
          ((2 * Nat.log 2 {z | z ∈ S ∧ z.length = x.length}.ncard +
            2 * Nat.log 2 x.length + c₀ : ℕ) : ℕ∞) := hbound
      _ ≤ ((2 * C + 2 + c₀) * (Nat.log 2 x.length + 1) : ℕ∞) := by
        exact_mod_cast hnat
  · rintro ⟨q, c, hcd⟩
    apply mem_SPARSE_of_forall_encard_slice_lt (S := S) c
    intro n
    let k := c * (Nat.log 2 n + 1) + 1
    have hsub : {z | z ∈ S ∧ z.length = n} ⊆
        {x | x.length = n ∧ cdLenAt (q.eval n) x [] < (k : ℕ∞)} := by
      intro x hx
      refine ⟨hx.2, ?_⟩
      have hbound := hcd x hx.1
      rw [hx.2] at hbound
      have hlt : c * (Nat.log 2 n + 1) < k := by simp [k]
      exact hbound.trans_lt (by exact_mod_cast hlt)
    have hcard := (Set.encard_mono hsub).trans_lt
      (encard_setOf_cdLenAt_lt (q.eval n) n k [])
    simpa [k] using hcard

/-- The nondeterministic form of Corollary 3.4: for `A ∈ P` there are a polynomial `q` and a
constant `c` such that every `x ∈ A` has `CND^t(x) ≤ 2 log ‖A^{=|x|}‖ + 2 log |x| + c` for all
`t ≥ q(|x|)`. -/
theorem exists_cndLenAt_le_of_mem_P {A : Set (List Bool)}
    (hA : A ∈ Cslib.Complexity.P encBits) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ x ∈ A, ∀ t : ℕ, q.eval x.length ≤ t →
      cndLenAt t x [] ≤
        ((2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
          2 * Nat.log 2 x.length + c : ℕ) : ℕ∞) := by
  obtain ⟨q, c₀, h⟩ := exists_cdLenAt_le_of_mem_P hA
  refine ⟨q, c₀ + 1, fun x hx t ht => (cndLenAt_le_cdLenAt_add_one t x []).trans ?_⟩
  calc cdLenAt t x [] + 1 ≤ ((2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
          2 * Nat.log 2 x.length + c₀ : ℕ) : ℕ∞) + 1 := by gcongr; exact h x hx t ht
    _ = _ := by push_cast; ring

end Cslib.Kolmogorov
