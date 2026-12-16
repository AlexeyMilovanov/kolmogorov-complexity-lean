/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Slice
public import KolmogorovFrontier.RandomStringsOracle.Circuits.Hitting
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound

/-!
# Circuits for the random strings are large

The set of `K_U`-random strings of length `n` has no Boolean circuit with `2 ^ (n / 3)` gates, for
all sufficiently large `n` (Buhrman, Fortnow, Koucký and Loff, *Derandomizing from random
strings*, Theorem 4, in the circuit form and for prefix-free complexity). The elements of a
computable short hitting sequence are compressible, and a small circuit accepting at least half of
its inputs accepts one of them.

## Main results

* `Cslib.Kolmogorov.IsOptimalPrefix.exists_forall_ecomplexity_lt_of_mem`: the entries of a
  computable sequence of short lists are compressible.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_two_pow_div_three_lt_complexity_randomStrings`,
  `Cslib.Kolmogorov.IsOptimalPrefix.eventually_two_pow_le_complexity_randomStrings`: the circuit
  lower bound.
-/

public section

namespace Language

open Cslib

/-- The number of accepted inputs of a slice is the number of words of that length in the
language. -/
theorem card_filter_slice_eq_ncard (L : Language Bool) (n : ℕ) :
    (Finset.univ.filter fun x : BitString n => Language.slice L n x = true).card =
      {w : List Bool | w.length = n ∧ w ∈ L}.ncard := by
  classical
  let F : Finset (BitString n) :=
    Finset.univ.filter fun x : BitString n => Language.slice L n x = true
  have hcard : F.card = (F : Set (BitString n)).ncard := by
    rw [Set.ncard_eq_toFinset_card (F : Set (BitString n)) F.finite_toSet,
      F.finite_toSet_toFinset]
  calc
    (Finset.univ.filter fun x : BitString n => Language.slice L n x = true).card =
        (F : Set (BitString n)).ncard := by
      exact hcard
    _ = {w : List Bool | w.length = n ∧ w ∈ L}.ncard := by
      refine Set.ncard_congr (s := (F : Set (BitString n)))
        (t := {w : List Bool | w.length = n ∧ w ∈ L})
        (fun x _ => List.ofFn x) ?_ ?_ ?_
      · intro x hx
        have hxF : x ∈ F := by simpa using hx
        have hxslice := (Finset.mem_filter.mp hxF).2
        exact ⟨by simp, Language.slice_eq_true_iff.mp hxslice⟩
      · intro x y _ _ hxy
        exact List.ofFn_injective hxy
      · intro w hw
        rcases hw with ⟨hlen, hwL⟩
        let x : BitString n := fun i => w[Fin.cast hlen.symm i]
        have hword : List.ofFn x = w := by
          dsimp [x]
          exact (List.ofFn_congr hlen (fun i : Fin w.length => w[i])).symm.trans
            List.ofFn_getElem
        have hxF : x ∈ F := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Language.slice_eq_true_iff, hword]
          exact hwL
        exact ⟨x, by simpa using hxF, hword⟩

end Language

namespace Cslib.Kolmogorov

open Cslib.Circuits Cslib.Circuits.Boolean Filter

variable {U : DescriptionMethod (List Bool)}

/-- A list of at most `2 ^ (n / 3) * (6 * n + 12)` entries has binary logarithm of its length
(rounded up) at most `n / 3 + size n + 4`. -/
theorem clog_hitting_bound_le (n m : ℕ) (hm : m ≤ 2 ^ (n / 3) * (6 * n + 12)) :
    Nat.clog 2 m ≤ n / 3 + n.size + 4 := by
  apply Nat.clog_le_of_le_pow
  have hn : n + 1 ≤ 2 ^ n.size := by
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    omega
  have hfactor : 6 * n + 12 ≤ 2 ^ (n.size + 4) := by
    calc
      6 * n + 12 ≤ 16 * (n + 1) := by omega
      _ ≤ 16 * 2 ^ n.size := Nat.mul_le_mul_left 16 hn
      _ = 2 ^ 4 * 2 ^ n.size := by norm_num
      _ = 2 ^ (4 + n.size) := by rw [← pow_add]
      _ = 2 ^ (n.size + 4) := by rw [Nat.add_comm]
  calc
    m ≤ 2 ^ (n / 3) * (6 * n + 12) := hm
    _ ≤ 2 ^ (n / 3) * 2 ^ (n.size + 4) := Nat.mul_le_mul_left _ hfactor
    _ = 2 ^ (n / 3 + n.size + 4) := by
      rw [← pow_add]
      congr 1

/-- For all sufficiently large `n`, the length of the self-delimiting code of `n`, plus the
logarithm of the number of entries of a hitting list of size `2 ^ (n / 3) * (6 * n + 12)`, plus the
constant `c`, is less than `n`. -/
theorem eventually_hitting_description_lt (c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (sdNat n).length + Nat.clog 2 (2 ^ (n / 3) * (6 * n + 12)) + c < n := by
  apply Filter.eventually_atTop.2
  refine ⟨3 * (22 + c), ?_⟩
  intro n hn
  have hpow : ∀ u : ℕ, 12 * u + 12 ≤ 2 ^ (u + 4) := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih =>
      calc
        12 * (u + 1) + 12 ≤ 2 * (12 * u + 12) := by omega
        _ ≤ 2 * 2 ^ (u + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (u + 4 + 1) := by rw [pow_succ]; ring
        _ = 2 ^ (u + 1 + 4) := by congr 1
  have hsize : n.size ≤ n / 12 + 4 := by
    apply Nat.size_le.mpr
    have hmod := Nat.mod_lt n (by omega : 0 < 12)
    have hdiv := Nat.mod_add_div n 12
    have hleft : n < 12 * (n / 12) + 12 := by omega
    exact hleft.trans_le (hpow (n / 12))
  have hsmallSize : n.size.size ≤ n.size :=
    Nat.size_le.mpr (Nat.lt_pow_self (by decide : 1 < 2))
  have hclog := clog_hitting_bound_le n (2 ^ (n / 3) * (6 * n + 12)) (le_rfl)
  have hsum :
      (sdNat n).length + Nat.clog 2 (2 ^ (n / 3) * (6 * n + 12)) + c ≤
        2 * (n / 3) + 21 + c := by
    rw [length_sdNat]
    omega
  have hfinal : 2 * (n / 3) + 21 + c < n := by omega
  exact hsum.trans_lt hfinal

/-- The entries of a computable sequence of lists are described by the index of the list and the
position in it. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_list_index (hU : IsOptimalPrefix U)
    {L : ℕ → List (List Bool)} (hL : Computable L) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : List Bool), x ∈ L n →
      U.ecomplexity x ≤ (((sdNat n).length + Nat.clog 2 (L n).length + c : ℕ) : ℕ∞) := by
  let W : (Fin 1 → ℕ) → Set (List Bool) := fun v => {x | x ∈ L (v 0)}
  let t : (Fin 1 → ℕ) → ℕ := fun v => Nat.clog 2 (L (v 0)).length
  have hMemRel : PrimrecRel (fun xs : List (List Bool) => fun x : List Bool => x ∈ xs) := by
    apply PrimrecRel.of_eq ((Primrec.eq (α := List Bool)).exists_mem_list)
    intro xs x
    simp
  have hMemPred : PrimrecPred (fun z : List (List Bool) × List Bool => z.2 ∈ z.1) :=
    hMemRel.comp Primrec.fst Primrec.snd
  have hMemComp : ComputablePred (fun z : List (List Bool) × List Bool => z.2 ∈ z.1) :=
    hMemPred.computablePred
  have hv0 : Computable (fun v : Fin 1 → ℕ => v 0) :=
    (Primrec.fin_app.comp (Primrec.id) (Primrec.const (0 : Fin 1))).to_comp
  have hMem : ComputablePred (fun p : (Fin 1 → ℕ) × List Bool => p.2 ∈ W p.1) := by
    change ComputablePred (fun p : (Fin 1 → ℕ) × List Bool => p.2 ∈ L (p.1 0))
    exact hMemComp.comp (Computable.pair (hL.comp (hv0.comp Computable.fst)) Computable.snd)
  have hW : REPred (fun p : (Fin 1 → ℕ) × List Bool => p.2 ∈ W p.1) := hMem.to_re
  have hPow : Computable (fun z : ℕ × ℕ => z.1 ^ z.2) :=
    (Primrec₂.uncurry.mp (Primrec₂.unpaired'.1 Nat.Primrec.pow)).to_comp
  have hPowTwo : Computable (fun z : ℕ × ℕ => 2 ^ z.2) :=
    hPow.comp (Computable.pair (Computable.const (2 : ℕ)) Computable.snd)
  have hP : ComputablePred (fun z : ℕ × ℕ => z.1 ≤ 2 ^ z.2) :=
    ComputablePred.nat_le Computable.fst hPowTwo
  have hP_ex : ∀ n : ℕ, ∃ k : ℕ, n ≤ 2 ^ k := fun n =>
    ⟨n, Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))⟩
  have hClog : Computable (Nat.clog 2) := by
    have hf : Computable fun n : ℕ => Nat.find (hP_ex n) := Computable.find hP hP_ex
    refine hf.of_eq ?_
    intro n
    apply Nat.le_antisymm
    · exact Nat.find_min' (hP_ex n) (Nat.le_pow_clog (by decide : 1 < 2) n)
    · exact Nat.clog_le_of_le_pow (Nat.find_spec (hP_ex n))
  have ht : Computable t := by
    unfold t
    exact hClog.comp (Computable.list_length.comp (hL.comp hv0))
  have hcard : ∀ v : Fin 1 → ℕ, (W v).encard ≤ 2 ^ t v := by
    intro v
    have hset : W v = ↑((L (v 0)).toFinset) := by
      ext x
      simp [W]
    rw [hset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le (L (v 0))).trans
      (Nat.le_pow_clog (by decide : 1 < 2) ((L (v 0)).length))
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_le_sum_sdNat (r := 1) (W := W) hW (t := t) ht hcard
  refine ⟨c, fun n x hx => ?_⟩
  let v : Fin 1 → ℕ := fun _ => n
  have hx' : x ∈ W v := by simpa [W, v] using hx
  have h := hc v x hx'
  simpa [W, t, v] using h

/-- For `n ≥ 8`, `2 ^ (n / 4)` (real power) is at most `2 ^ (n / 3)` with natural-number
division. -/
theorem two_rpow_quarter_le_pow_div_three {n : ℕ} (hn : 8 ≤ n) :
    (2 : ℝ) ^ ((1 / 4 : ℝ) * n) ≤ ((2 ^ (n / 3) : ℕ) : ℝ) := by
  have hnat : n ≤ 4 * (n / 3) := by omega
  have hcast : (n : ℝ) ≤ 4 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hexp : (1 / 4 : ℝ) * n ≤ ((n / 3 : ℕ) : ℝ) := by nlinarith
  calc
    (2 : ℝ) ^ ((1 / 4 : ℝ) * n) ≤ (2 : ℝ) ^ ((n / 3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (n / 3) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- If `hit` is computable and `hit n` has at most `2 ^ (n / 3) * (6 * n + 12)`
entries, then for all sufficiently large `n` every entry of `hit n` has complexity less than `n`. -/
theorem IsOptimalPrefix.exists_forall_ecomplexity_lt_of_mem (hU : IsOptimalPrefix U)
    {hit : ℕ → List (List Bool)} (hhit : Computable hit)
    (hlen : ∀ n : ℕ, (hit n).length ≤ 2 ^ (n / 3) * (6 * n + 12)) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ x ∈ hit n, U.ecomplexity x < n := by
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_le_list_index hhit
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (eventually_hitting_description_lt c)
  refine ⟨n₁, ?_⟩
  intro n hn x hx
  have hclog := Nat.clog_mono_right 2 (hlen n)
  have hsum : (sdNat n).length + Nat.clog 2 (hit n).length + c ≤
      (sdNat n).length + Nat.clog 2 (2 ^ (n / 3) * (6 * n + 12)) + c := by
    exact Nat.add_le_add_right (Nat.add_le_add_left hclog _) _
  have hlt : (sdNat n).length + Nat.clog 2 (hit n).length + c < n :=
    hsum.trans_lt (hn₁ n hn)
  exact (hc n x hx).trans_lt (by exact_mod_cast hlt)

/-- For all sufficiently large `n`, Boolean circuits for the random strings of length
`n` have more than `2 ^ (n / 3)` gates. -/
theorem IsOptimalPrefix.exists_two_pow_div_three_lt_complexity_randomStrings
    (hU : IsOptimalPrefix U) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, 2 ^ (n / 3) <
      complexity interpretation (single (Language.slice (randomStrings U) n)) := by
  obtain ⟨hit, hhit, hhitlen, hhitprop⟩ := Cslib.Circuits.Boolean.exists_computable_hitting
  obtain ⟨n₁, hn₁⟩ := hU.exists_forall_ecomplexity_lt_of_mem hhit hhitlen
  refine ⟨n₁, fun n hn => ?_⟩
  by_contra hsmall
  have hsmall' : complexity interpretation (single (Language.slice (randomStrings U) n)) ≤
      2 ^ (n / 3) := Nat.le_of_not_gt hsmall
  have hlarge : 2 ^ n ≤ 2 * (Finset.univ.filter fun x : BitString n =>
      Language.slice (randomStrings U) n x = true).card := by
    rw [Language.card_filter_slice_eq_ncard (L := (randomStrings U : Language Bool))]
    exact two_pow_le_two_mul_ncard_randomStrings hU.prefixFree n
  obtain ⟨x, hxhit, hxslice⟩ := hhitprop n (Language.slice (randomStrings U) n)
    hsmall' hlarge
  have hrandom : List.ofFn x ∈ randomStrings U := Language.slice_eq_true_iff.mp hxslice
  have hshort : U.ecomplexity (List.ofFn x) < n := hn₁ n hn (List.ofFn x) hxhit
  have hlong : ((List.ofFn x).length : ℕ∞) ≤ U.ecomplexity (List.ofFn x) :=
    Cslib.Kolmogorov.mem_randomStrings.mp hrandom
  have hlength : (List.ofFn x).length = n := by simp
  rw [hlength] at hlong
  exact (not_lt_of_ge hlong) hshort

/-- (BFKL, Theorem 4, circuit form.) For all sufficiently large `n`, Boolean circuits
for the random strings of length `n` have at least `2 ^ (n / 4)` gates. -/
theorem IsOptimalPrefix.eventually_two_pow_le_complexity_randomStrings
    (hU : IsOptimalPrefix U) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((1 / 4 : ℝ) * n) ≤
      complexity interpretation (single (Language.slice (randomStrings U) n)) := by
  obtain ⟨n₁, hn₁⟩ := hU.exists_two_pow_div_three_lt_complexity_randomStrings
  apply Filter.eventually_atTop.2
  refine ⟨max n₁ 8, ?_⟩
  intro n hn
  have hn₁' : n₁ ≤ n := (Nat.le_max_left _ _).trans hn
  have hn8 : 8 ≤ n := (Nat.le_max_right _ _).trans hn
  have hNat : 2 ^ (n / 3) <
      complexity interpretation (single (Language.slice (randomStrings U) n)) :=
    hn₁ n hn₁'
  have hReal : ((2 ^ (n / 3) : ℕ) : ℝ) ≤
      complexity interpretation (single (Language.slice (randomStrings U) n)) := by
    exact_mod_cast hNat.le
  exact (two_rpow_quarter_le_pow_div_three hn8).trans hReal

end Cslib.Kolmogorov
