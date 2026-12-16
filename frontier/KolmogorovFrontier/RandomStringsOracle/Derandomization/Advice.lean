/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.RandomStrings
import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Set.Nat

/-!
# Finite advice for the set of random strings

The set of random strings restricted to the strings of length at most `q` is computable from one
number below `2 ^ (q + 1)`: the number of non-random strings of length at most `q`. Enumerate the
non-random strings until that many have appeared.

## Main definitions

* `Cslib.Kolmogorov.nonRandomCount`: the number of non-random strings of length at most `q`.

## Main results

* `Cslib.Kolmogorov.IsOptimalPrefix.exists_partrec_nonRandomTable`: a partial recursive function
  that, given `q` and the true count, returns the list of the non-random strings of length at most
  `q`.
-/

@[expose] public section

namespace Cslib.Kolmogorov

variable {U : DescriptionMethod (List Bool)}

/-- The number of non-random strings of length at most `q`. -/
noncomputable def nonRandomCount (U : DescriptionMethod (List Bool)) (q : ℕ) : ℕ :=
  {x : List Bool | x.length ≤ q ∧ x ∉ randomStrings U}.ncard

/-- Node 9.1.1. There are fewer than `2 ^ (q + 1)` strings of length at most `q`. -/
theorem nonRandomCount_lt_two_pow (U : DescriptionMethod (List Bool)) (q : ℕ) :
    nonRandomCount U q < 2 ^ (q + 1) := by
  classical
  have hbad : {x : List Bool | x.length ≤ q ∧ x ∉ randomStrings U} ⊆
      (BitString.shortWords q : Set (List Bool)) := by
    intro x hx
    rcases hx with ⟨hlen, _⟩
    exact Finset.mem_coe.mpr (BitString.mem_shortWords.mpr hlen)
  calc
    nonRandomCount U q ≤ (BitString.shortWords q : Set (List Bool)).ncard :=
      Set.ncard_le_ncard hbad (Finset.finite_toSet _)
    _ = (BitString.shortWords q).card := Set.ncard_coe_finset _
    _ < 2 ^ (q + 1) := BitString.card_shortWords_lt q

private theorem exists_partrec_finiteTable_totalRank {W : ℕ → Set (List Bool)}
    {e : ℕ × ℕ →. List Bool}
    (hcover : ∀ q x, x ∈ W q → ∃ j, j < (W q).ncard ∧ x ∈ e (q, j)) :
    ∀ q i, i < (W q).ncard → (e (q, i)).Dom := by
  classical
  intro q i hi
  by_contra hnot
  let ranks : Set ℕ := {j | j < (W q).ncard ∧ (e (q, j)).Dom}
  have hranks_sub : ranks ⊆ Set.Iio (W q).ncard := fun _ h => h.1
  have hranks_sproper : ranks ⊂ Set.Iio (W q).ncard :=
    Set.ssubset_iff_of_subset hranks_sub |>.mpr ⟨i, hi, fun h => hnot h.2⟩
  have hranks_fin : ranks.Finite := (Set.finite_Iio _).subset hranks_sub
  let rank : List Bool → ℕ := fun x =>
    if hx : x ∈ W q then Classical.choose (hcover q x hx) else 0
  have hrank_maps : ∀ x ∈ W q, rank x ∈ ranks := by
    intro x hx
    have hs := Classical.choose_spec (hcover q x hx)
    change rank x < (W q).ncard ∧ (e (q, rank x)).Dom
    simp only [rank, dite_eq_left hx]
    exact ⟨hs.1, Part.dom_iff_mem.mpr ⟨x, hs.2⟩⟩
  have hrank_inj : Set.InjOn rank (W q) := by
    intro x hx y hy hxy
    have hxmem : x ∈ e (q, rank x) := by
      simpa only [rank, dite_eq_left hx] using (Classical.choose_spec (hcover q x hx)).2
    have hymem : y ∈ e (q, rank y) := by
      simpa only [rank, dite_eq_left hy] using (Classical.choose_spec (hcover q y hy)).2
    rw [← hxy] at hymem
    exact Part.mem_unique hxmem hymem
  have hcard : (W q).ncard ≤ ranks.ncard :=
    Set.ncard_le_ncard_of_injOn rank hrank_maps hrank_inj hranks_fin
  have hsmall : ranks.ncard < (Set.Iio (W q).ncard).ncard :=
    Set.ncard_lt_ncard hranks_sproper (Set.finite_Iio _)
  have : ranks.ncard < (W q).ncard := by
    simpa only [Set.ncard_Iio_nat] using hsmall
  omega

/-- Finite tables of a uniformly recursively enumerable family of finite sets: there is a partial
recursive function that, on `q` and the number of elements of `W q`, halts with a list without
repetitions of exactly the elements of `W q`. -/
theorem exists_partrec_finiteTable {W : ℕ → Set (List Bool)}
    (hW : REPred fun p : ℕ × List Bool => p.2 ∈ W p.1)
    (hfin : ∀ q, (W q).Finite) :
    ∃ tbl : ℕ × ℕ →. List (List Bool), Partrec tbl ∧
      ∀ q, ∃ T ∈ tbl (q, (W q).ncard),
        T.Nodup ∧ ∀ x, x ∈ T ↔ x ∈ W q := by
  obtain ⟨e, he, hsnd, huniq, hcover⟩ := exists_partrec_rankEnumeration hW hfin
  have htotal := exists_partrec_finiteTable_totalRank hcover
  let tbl : ℕ × ℕ →. List (List Bool) := fun p =>
    p.2.rec (Part.some []) fun j IH =>
      IH.bind fun acc => (e (p.1, j)).map fun x => acc ++ [x]
  have hstep : Partrec fun z : (ℕ × ℕ) × (ℕ × List (List Bool)) =>
      (e (z.1.1, z.2.1)).map fun x => z.2.2 ++ [x] := by
    apply Partrec.map
    · exact he.comp <| (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.id))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.id))).to_comp
    · exact (Primrec.list_concat.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.id)))
        (Primrec.snd.comp Primrec.id)).to_comp
  have htbl : Partrec tbl := by
    change Partrec (fun p : ℕ × ℕ =>
      p.2.rec (Part.some []) fun j IH =>
        IH.bind fun acc => (e (p.1, j)).map fun x => acc ++ [x])
    exact Partrec.nat_rec Computable.snd (Partrec.const' (Part.some [])) (Partrec.to₂ hstep)
  have hdomTbl : ∀ q n, n ≤ (W q).ncard → (tbl (q, n)).Dom := by
    intro q n hn
    induction n with
    | zero => simp [tbl]
    | succ n ih =>
      have hprev := ih (by omega)
      have hcur := htotal q n (by omega)
      change ((tbl (q, n)).bind fun acc => (e (q, n)).map fun x => acc ++ [x]).Dom
      apply Part.dom_iff_mem.mpr
      obtain ⟨acc, hacc⟩ := Part.dom_iff_mem.mp hprev
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hcur
      refine ⟨acc ++ [x], Part.mem_bind_iff.mpr ⟨acc, hacc, ?_⟩⟩
      exact (Part.mem_map_iff _).mpr ⟨x, hx, rfl⟩
  have htableSpec : ∀ q n, n ≤ (W q).ncard → ∀ T, T ∈ tbl (q, n) →
      T.Nodup ∧ ∀ x, x ∈ T ↔ ∃ j, j < n ∧ x ∈ e (q, j) := by
    intro q n hn
    induction n with
    | zero =>
      intro T hT
      have hT' : T = [] := by simpa [tbl] using hT
      subst T
      constructor
      · simp
      · intro x
        simp
    | succ n ih =>
      intro T hT
      change T ∈ (tbl (q, n)).bind fun acc =>
        (e (q, n)).map fun x => acc ++ [x] at hT
      obtain ⟨acc, hacc, hlast⟩ := Part.mem_bind_iff.mp hT
      obtain ⟨x, hx, hEq⟩ := (Part.mem_map_iff _).mp hlast
      have ⟨haccNodup, haccSpec⟩ := ih (by omega) acc hacc
      have hxNotMem : x ∉ acc := by
        intro hxacc
        obtain ⟨j, hj, hxj⟩ := (haccSpec x).mp hxacc
        have := huniq q j n x hxj hx
        omega
      subst T
      constructor
      · rw [List.nodup_append']
        simp [haccNodup, hxNotMem]
      · intro y
        constructor
        · intro hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · obtain ⟨j, hj, hyj⟩ := (haccSpec y).mp hy
            exact ⟨j, by omega, hyj⟩
          · exact ⟨n, by omega, hx⟩
        · rintro ⟨j, hj, hyj⟩
          by_cases hjn : j < n
          · exact List.mem_append_left _ ((haccSpec y).mpr ⟨j, hjn, hyj⟩)
          · have hjeq : j = n := by omega
            have hyx : y = x := Part.mem_unique (by simpa [hjeq] using hyj) hx
            exact List.mem_append_right _ (by simp [hyx])
  refine ⟨tbl, htbl, ?_⟩
  intro q
  let n := (W q).ncard
  obtain ⟨T, hT⟩ := Part.dom_iff_mem.mp (hdomTbl q n (by rfl))
  refine ⟨T, hT, (htableSpec q n (by rfl) T hT).1, ?_⟩
  intro x
  have hmem := (htableSpec q n (by rfl) T hT).2 x
  constructor
  · intro hx
    obtain ⟨j, hj, hxj⟩ := hmem.mp hx
    exact hsnd q j x hxj
  · intro hx
    obtain ⟨j, hj, hxj⟩ := hcover q x hx
    exact hmem.mpr ⟨j, hj, hxj⟩

/-- Nodes 9.1.2 and 9.1.3. There is a partial recursive function that, on `q` and the number of
non-random strings of length at most `q`, halts with a list of exactly these strings. (On other
second arguments nothing is claimed.) -/
theorem IsOptimalPrefix.exists_partrec_nonRandomTable (hU : IsOptimalPrefix U) :
    ∃ tbl : ℕ × ℕ →. List (List Bool), Partrec tbl ∧
      ∀ q : ℕ, ∃ T ∈ tbl (q, nonRandomCount U q),
        ∀ x : List Bool, x ∈ T ↔ x.length ≤ q ∧ x ∉ randomStrings U := by
  let W : ℕ → Set (List Bool) := fun q => {x | x.length ≤ q ∧ x ∉ randomStrings U}
  obtain ⟨R, hR, hRspec⟩ := hU.rePred_notMem_randomStrings.exists_computablePred
  have hlen : ComputablePred fun p : ℕ × List Bool => p.2.length ≤ p.1 :=
    ComputablePred.nat_le (Computable.list_length.comp Computable.snd) Computable.fst
  have hrel : ComputablePred (Function.uncurry fun (p : ℕ × List Bool) (k : ℕ) =>
      p.2.length ≤ p.1 ∧ R p.2 k) := by
    change ComputablePred (fun z : (ℕ × List Bool) × ℕ =>
      z.1.2.length ≤ z.1.1 ∧ R z.1.2 z.2)
    exact Cslib.ForMathlib.ComputablePred.and (hlen.comp Computable.fst)
      (hR.comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
  have hW : REPred fun p : ℕ × List Bool => p.2 ∈ W p.1 := by
    change REPred fun p : ℕ × List Bool => p.2.length ≤ p.1 ∧ p.2 ∉ randomStrings U
    exact (Cslib.ForMathlib.ComputablePred.rePred_exists hrel).of_eq fun p => by
      constructor
      · rintro ⟨k, hlen, hRk⟩
        exact ⟨hlen, (hRspec p.2).2 ⟨k, hRk⟩⟩
      · rintro ⟨hlen, hnot⟩
        obtain ⟨k, hRk⟩ := (hRspec p.2).1 hnot
        exact ⟨k, hlen, hRk⟩
  have hfin : ∀ q, (W q).Finite := by
    intro q
    refine (List.finite_length_le Bool q).subset ?_
    intro x hx
    exact hx.1
  obtain ⟨tbl, htbl, htbl_spec⟩ := exists_partrec_finiteTable hW hfin
  have hcount (q : ℕ) : (W q).ncard = nonRandomCount U q := by
    simp [W, nonRandomCount]
  refine ⟨tbl, htbl, fun q => ?_⟩
  obtain ⟨T, hT, _, hTspec⟩ := htbl_spec q
  refine ⟨T, ?_, ?_⟩
  · rw [← hcount q]
    exact hT
  · intro x
    simpa [W] using hTspec x

end Cslib.Kolmogorov
