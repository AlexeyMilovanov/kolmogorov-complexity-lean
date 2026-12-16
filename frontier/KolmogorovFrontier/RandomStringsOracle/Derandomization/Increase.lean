/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.List

/-!
# Increasing the complexity of a string along a small-bias mask

A string of length `m` that is not random has a neighbour of strictly larger complexity among its
translates by the masks of an explicit small-bias set (the idea of Buhrman, Fortnow, Newman and
Vereshchagin, *Increasing Kolmogorov complexity*, with the expander taken to be the Cayley graph of
the cube over a small-bias set).

## Main definitions

* `Cslib.Kolmogorov.badSet`: the strings all of whose translates have small complexity.

## Main results

* `Cslib.BitString.card_filter_forall_xor_mem_le`: dispersal in the Cayley graph of a small-bias
  family.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_mask_ecomplexity_lt`: the complexity increase.
-/

@[expose] public section

namespace Cslib.BitString

/-- Node 9.2.1 (dispersal). Let `S` be a set of at most half of the `m`-bit strings and `s` a
nonempty indexed family of masks whose uniform distribution is `ε`-biased. Then at most
`4 ε² |S|` strings have all their translates by the masks in `S`. -/
theorem card_filter_forall_xor_mem_le {m d : ℕ} [NeZero d] (S : Finset (BitString m))
    (hS : 2 * S.card ≤ 2 ^ m) (s : Fin d → BitString m) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : IsSmallBias ε (PMF.map s (Cslib.Probability.PMF.uniformOfFintype (Fin d)))) :
    ((Finset.univ.filter fun x : BitString m =>
        ∀ i : Fin d, (fun j => Bool.xor (x j) (s i j)) ∈ S).card : ℝ) ≤ 4 * ε ^ 2 * S.card := by
  let B : Finset (BitString m) := Finset.univ.filter fun x : BitString m =>
    ∀ i : Fin d, (fun j => Bool.xor (x j) (s i j)) ∈ S
  have hEdgeSet : (Cslib.RotationMap.cubeCayley s).interedges B S = B ×ˢ Finset.univ := by
    ext p
    rcases p with ⟨x, i⟩
    simp only [Cslib.RotationMap.mem_interedges, Cslib.RotationMap.cubeCayley_neighbor,
      Finset.mem_product, Finset.mem_univ, and_true]
    change (x ∈ B ∧ x + s i ∈ S) ↔ x ∈ B
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      have hx' : ∀ j : Fin d, (fun k => Bool.xor (x k) (s j k)) ∈ S := by
        simpa [B] using hx
      have hxor : x + s i = fun k => Bool.xor (x k) (s i k) := by
        ext k
        simp [Pi.add_apply, Bool.add_eq_xor]
      rw [hxor]
      exact hx' i
  have hEdgeCard : ((Cslib.RotationMap.cubeCayley s).interedges B S).card = d * B.card := by
    rw [hEdgeSet]
    simp [Nat.mul_comm]
  have hmix := Cslib.RotationMap.card_interedges_cubeCayley_le (ι := Fin m) s hε hs B S
  have hmix' : (d : ℝ) * B.card ≤
      (d : ℝ) * B.card * S.card / (2 : ℝ) ^ m +
        ε * d * √((B.card : ℝ) * S.card) := by
    simpa only [hEdgeCard, Nat.cast_mul, Fintype.card_fin] using hmix
  have hS' : (2 : ℝ) * S.card ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hS
  have hden : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hhalf : (S.card : ℝ) / (2 : ℝ) ^ m ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [hS']
  have hfirst : (d : ℝ) * B.card * S.card / (2 : ℝ) ^ m ≤
      (d : ℝ) * B.card / 2 := by
    calc
      _ = ((d : ℝ) * B.card) * (S.card / (2 : ℝ) ^ m) := by ring
      _ ≤ ((d : ℝ) * B.card) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = (d : ℝ) * B.card / 2 := by ring
  have hmid : (d : ℝ) * B.card / 2 ≤ ε * d * √((B.card : ℝ) * S.card) := by
    nlinarith [hmix', hfirst]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcore : B.card / 2 ≤ ε * √((B.card : ℝ) * S.card) := by
    apply (mul_le_mul_iff_of_pos_left hdpos).mp
    calc
      (d : ℝ) * (B.card / 2) = (d : ℝ) * B.card / 2 := by ring
      _ ≤ ε * d * √((B.card : ℝ) * S.card) := hmid
      _ = (d : ℝ) * (ε * √((B.card : ℝ) * S.card)) := by ring
  have hBnonneg : (0 : ℝ) ≤ (B.card : ℝ) / 2 := by positivity
  have hRnonneg : (0 : ℝ) ≤ ε * √((B.card : ℝ) * S.card) :=
    mul_nonneg hε (Real.sqrt_nonneg _)
  have hsq : (B.card : ℝ) ^ 2 / 4 ≤ ε ^ 2 * (B.card : ℝ) * S.card := by
    calc
      _ = ((B.card : ℝ) / 2) ^ 2 := by ring
      _ ≤ (ε * √((B.card : ℝ) * S.card)) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hcore) (add_nonneg hBnonneg hRnonneg)]
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (B.card : ℝ) * S.card)]
        ring
  have hfinal : (B.card : ℝ) ≤ 4 * ε ^ 2 * S.card := by
    by_cases hBzero : B.card = 0
    · simp only [hBzero, Nat.cast_zero]
      positivity
    have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBzero)
    have hdiv : ((B.card : ℝ) ^ 2 / 4) / B.card ≤ ε ^ 2 * S.card := by
      apply (div_le_iff₀ hBpos).2
      calc
        (B.card : ℝ) ^ 2 / 4 ≤ ε ^ 2 * (B.card : ℝ) * S.card := hsq
        _ = (ε ^ 2 * S.card) * B.card := by ring
    have hcancel : ((B.card : ℝ) ^ 2 / 4) / B.card = B.card / 4 := by
      field_simp [ne_of_gt hBpos]
    rw [hcancel] at hdiv
    nlinarith
  simpa [B] using hfinal

end Cslib.BitString

namespace Cslib.Kolmogorov

open DescriptionMethod BitString

variable {U : DescriptionMethod (List Bool)}

/-- Node 9.2.2. Removing a final `false` increases the complexity by at most a constant. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_append_false (hU : IsOptimalPrefix U) :
    ∃ c : ℕ, ∀ u : List Bool, U.ecomplexity u ≤ U.ecomplexity (u ++ [false]) + c := by
  have hdrop : Computable (List.dropLast : List Bool → List Bool) :=
    (Primrec.list_take.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.id) (Primrec.const 1))
      Primrec.id).to_comp.of_eq fun x => by simp [List.dropLast_eq_take]
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_map_le hdrop
  refine ⟨c, fun u => ?_⟩
  simpa using hc (u ++ [false])

/-- The strings of length `m` all of whose translates by the masks `poweringMasks m (m ^ 3)` have
complexity at most `m - 1 - j`. -/
def badSet (U : DescriptionMethod (List Bool)) (m j : ℕ) : Set (List Bool) :=
  {x | x.length = m ∧ ∀ a ∈ poweringMasks m (m ^ 3),
    U.ecomplexity (List.zipWith Bool.xor x a) ≤ ((m - 1 - j : ℕ) : ℕ∞)}

/-- Node 9.2.3 (the bad set is small). For `1 ≤ m` and `j < m`:
`|badSet m j| ≤ 4 m⁻⁶ 2 ^ (m - 1 - j)`, stated without division. -/
theorem pow_mul_ncard_badSet_le (hU : U.IsPrefixFree) {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    m ^ 6 * (badSet U m j).ncard ≤ 4 * 2 ^ (m - 1 - j) := by
  classical
  let k := m - 1 - j
  let masks := poweringMasks m (m ^ 3)
  let s : Fin masks.length → BitString m := fun i => ofList m (masks.getD i [])
  let S : Finset (BitString m) := Finset.univ.filter fun z =>
    U.ecomplexity (List.ofFn z) ≤ (k : ℕ∞)
  let B : Finset (BitString m) := Finset.univ.filter fun x =>
    ∀ i : Fin masks.length, (fun q => Bool.xor (x q) (s i q)) ∈ S
  -- Kraft bounds the complexity sublevel set and therefore its bitstring copy.
  have hKraft :
      ({x : List Bool | U.ecomplexity x ≤ (k : ℕ∞)} : Set (List Bool)).encard ≤ 2 ^ k := by
    exact hU.encard_setOf_ecomplexity_le k
  have hT := Set.encard_le_coe_iff_finite_ncard_le.mp hKraft
  have hS_card : S.card ≤ 2 ^ k := by
    rw [← Set.ncard_coe_finset S]
    calc
      (S : Set (BitString m)).ncard ≤
          ({x : List Bool | U.ecomplexity x ≤ (k : ℕ∞)} : Set (List Bool)).ncard :=
        Set.ncard_le_ncard_of_injOn (s := (S : Set (BitString m)))
          (t := {x : List Bool | U.ecomplexity x ≤ (k : ℕ∞)}) List.ofFn
          (by
            intro z hz
            simpa [S] using hz)
          (by
            intro z hz w hw hzw
            exact List.ofFn_injective hzw)
          hT.1
      _ ≤ 2 ^ k := hT.2
  have hk : k ≤ m - 1 := by
    dsimp [k]
    omega
  have hS_half : 2 * S.card ≤ 2 ^ m := by
    calc
      2 * S.card ≤ 2 * 2 ^ (m - 1) :=
        Nat.mul_le_mul_left 2 (hS_card.trans (Nat.pow_le_pow_right (by omega) hk))
      _ = 2 ^ m := by
        calc
          2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := Nat.mul_comm _ _
          _ = 2 ^ ((m - 1) + 1) := by rw [Nat.pow_succ]
          _ = 2 ^ m := by congr 1; omega
  -- The powering family has bias `1 / m^3`, so the dispersal theorem controls `B`.
  have hsmallBias : IsSmallBias (1 / ((m : ℝ) ^ 3))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin masks.length)).map s) := by
    rw [← Nat.cast_pow]
    simpa only [s, masks] using
      (BitString.isSmallBias_poweringMasks m (k := m ^ 3) (by positivity))
  have hε : 0 ≤ (1 / ((m : ℝ) ^ 3)) := by positivity
  have hdispersal := BitString.card_filter_forall_xor_mem_le
    (S := S) hS_half s hε hsmallBias
  have hB_bound : (B.card : ℝ) ≤ 4 * (1 / ((m : ℝ) ^ 3)) ^ 2 * S.card := by
    simpa [B] using hdispersal
  -- Each bad string maps injectively to a vertex whose every translated word lies in `S`.
  have hbad_maps : ∀ x ∈ badSet U m j, ofList m x ∈ (B : Set (BitString m)) := by
    intro x hx
    rcases hx with ⟨hxlen, hxmask⟩
    have hconditions : ∀ i : Fin masks.length,
        (fun q => Bool.xor (ofList m x q) (s i q)) ∈ S := by
      intro i
      have hmask_mem : masks.get i ∈ masks := List.mem_iff_get.mpr ⟨i, rfl⟩
      have hmask_len : (masks.get i).length = m := (poweringMasks_size m (m ^ 3)).2.2
        (masks.get i) hmask_mem
      have hbound := (List.forall_mem_iff_get.mp hxmask) i
      have hs : s i = ofList m (masks.get i) := by
        dsimp [s]
        rw [List.getD_eq_getElem (l := masks) (d := []) i.isLt]
      have htranslate : List.ofFn (ofList m x + ofList m (masks.get i)) =
          List.zipWith Bool.xor x (masks.get i) := by
        rw [BitString.ofFn_add, BitString.ofFn_ofList hxlen,
          BitString.ofFn_ofList hmask_len]
      have hsum : (fun q => Bool.xor (ofList m x q) (s i q)) =
          ofList m x + ofList m (masks.get i) := by
        rw [hs]
        funext q
        simp [Pi.add_apply, Bool.add_eq_xor]
      rw [hsum]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      change U.ecomplexity (List.ofFn (ofList m x + ofList m (masks.get i))) ≤ (k : ℕ∞)
      rw [htranslate]
      exact hbound
    change (ofList m x ∈ Finset.univ.filter fun z : BitString m =>
      ∀ i : Fin masks.length, (fun q => Bool.xor (z q) (s i q)) ∈ S)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hconditions
  have hbad_inj : Set.InjOn (ofList m) (badSet U m j) := by
    intro x hx y hy hxy
    have hxy' := congrArg List.ofFn hxy
    rw [BitString.ofFn_ofList hx.1, BitString.ofFn_ofList hy.1] at hxy'
    exact hxy'
  have hbad_card : (badSet U m j).ncard ≤ B.card := by
    calc
      (badSet U m j).ncard ≤ (B : Set (BitString m)).ncard :=
        Set.ncard_le_ncard_of_injOn (s := badSet U m j) (t := (B : Set (BitString m)))
          (ofList m) hbad_maps hbad_inj B.finite_toSet
      _ = B.card := Set.ncard_coe_finset B
  have hbad_card_real : ((badSet U m j).ncard : ℝ) ≤ B.card := by
    exact_mod_cast hbad_card
  have hm_ne : (m : ℝ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by omega)
  have hcancel : (m : ℝ) ^ 6 * (1 / (m : ℝ) ^ 3) ^ 2 = 1 := by
    field_simp [hm_ne]
  -- Multiply the real dispersal bound by `m^6`, then cast to the natural-number goal.
  have hfinal_real : (m : ℝ) ^ 6 * (badSet U m j).ncard ≤ 4 * (2 ^ k : ℕ) := by
    calc
      (m : ℝ) ^ 6 * (badSet U m j).ncard ≤ (m : ℝ) ^ 6 * B.card :=
        mul_le_mul_of_nonneg_left hbad_card_real (by positivity)
      _ ≤ (m : ℝ) ^ 6 * (4 * (1 / ((m : ℝ) ^ 3)) ^ 2 * S.card) :=
        mul_le_mul_of_nonneg_left hB_bound (by positivity)
      _ = 4 * ((m : ℝ) ^ 6 * (1 / (m : ℝ) ^ 3) ^ 2) * S.card := by ring
      _ = 4 * S.card := by rw [hcancel]; ring
      _ ≤ 4 * (2 ^ k : ℕ) := by gcongr
  exact_mod_cast hfinal_real

/-! ### Recursive enumerability of the bad set -/

set_option maxHeartbeats 1600000 in
-- The conversion unfolds the fixed list encodings when composing the Turing and Mathlib certificates.
/-- The relation "the translate of the word by the mask has complexity at most the threshold" is
recursively enumerable, being a computable translate of the enumerable upper graph of `K_U`. -/
private theorem rePred_ecomplexity_zipWith_le
    (hU : IsOptimalPrefix U) :
    REPred fun p : ((ℕ × ℕ) × List Bool) × List Bool =>
      U.ecomplexity (List.zipWith Bool.xor p.1.2 p.2) ≤
        ((p.1.1.1 - 1 - p.1.1.2 : ℕ) : ℕ∞) := by
  have hzip : Computable fun q : List Bool × List Bool =>
      List.zipWith Bool.xor q.1 q.2 :=
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsZipWith Bool.xor).isComputable.computable
      (Turing.MultiTapeTM.computable_encProd Computable.id Computable.id)
      Computable.id (fun _ => rfl)
  have hwords : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool => (p.1.2, p.2) :=
    Computable.pair (Computable.snd.comp Computable.fst) Computable.snd
  have htranslated : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool =>
      List.zipWith Bool.xor p.1.2 p.2 := hzip.comp hwords
  have hm : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool => p.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hj : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool => p.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hminusOne : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool => p.1.1.1 - 1 :=
    (Primrec.nat_sub).to_comp.comp hm (Computable.const 1)
  have hbound : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool =>
      p.1.1.1 - 1 - p.1.1.2 := (Primrec.nat_sub).to_comp.comp hminusOne hj
  have hmap : Computable fun p : ((ℕ × ℕ) × List Bool) × List Bool =>
      (List.zipWith Bool.xor p.1.2 p.2, p.1.1.1 - 1 - p.1.1.2) :=
    Computable.pair htranslated hbound
  exact (hU.rePred_ecomplexity_le.comp hmap).of_eq fun _ => by
    rfl

section
open Turing.MultiTapeTM

private abbrev MaskParseState :=
  (List (List Bool) × List Bool) × Bool

private def maskParseStep
    (q : MaskParseState × Bool) :
    MaskParseState :=
  if q.1.2 then ((q.1.1.1, q.2 :: q.1.1.2), false)
  else if q.2 then ((q.1.1.1, q.1.1.2), true)
  else ((q.1.1.2.reverse :: q.1.1.1, []), false)

private theorem primrec_maskParseStep :
    Primrec maskParseStep := by
  have hdone : Primrec (fun q :
      MaskParseState × Bool =>
      q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcurr : Primrec (fun q :
      MaskParseState × Bool =>
      q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hbit : Primrec (fun q :
      MaskParseState × Bool =>
      q.2) := Primrec.snd
  have hpend : PrimrecPred (fun q :
      MaskParseState × Bool =>
      q.1.2) := by
    apply Primrec.primrecPred
    change Primrec (fun q :
      MaskParseState × Bool =>
      q.1.2)
    exact Primrec.snd.comp Primrec.fst
  have hbitp : PrimrecPred (fun q :
      MaskParseState × Bool =>
      q.2) := by
    apply Primrec.primrecPred
    change Primrec (fun q :
      MaskParseState × Bool =>
      q.2)
    exact hbit
  have h1 : Primrec (fun q :
      MaskParseState × Bool =>
      ((q.1.1.1, q.2 :: q.1.1.2), false)) := by
    exact Primrec.pair (Primrec.pair hdone (Primrec.list_cons.comp hbit hcurr))
      (Primrec.const false)
  have h2 : Primrec (fun q :
      MaskParseState × Bool =>
      ((q.1.1.1, q.1.1.2), true)) := by
    exact Primrec.pair (Primrec.pair hdone hcurr) (Primrec.const true)
  have h3left : Primrec
      (fun q :
      MaskParseState × Bool =>
        q.1.1.2.reverse :: q.1.1.1) := by
    exact (Primrec.list_cons (α := List Bool)).comp (Primrec.list_reverse.comp hcurr) hdone
  have h3 : Primrec (fun q :
      MaskParseState × Bool =>
      (((q.1.1.2.reverse :: q.1.1.1, ([] : List Bool)), false) :
        MaskParseState)) := by
    exact Primrec.pair (Primrec.pair h3left (Primrec.const ([] : List Bool)))
      (Primrec.const false)
  exact (Primrec.ite hpend h1 (Primrec.ite hbitp h2 h3)).of_eq fun q => by
    simp [maskParseStep]

private def maskDecodeList
    (w : List Bool) : List (List Bool) :=
  ((w.foldl (fun s b => maskParseStep (s, b))
    (([], []), false)).1.1).reverse

private theorem primrec_maskDecodeList :
    Primrec maskDecodeList := by
  unfold maskDecodeList
  have hstep : Primrec₂ (fun (w : List Bool)
      (s : MaskParseState × Bool) =>
        maskParseStep s) :=
    (primrec_maskParseStep.comp
      Primrec.snd).to₂
  have hfold : Primrec fun w : List Bool =>
      w.foldl (fun s b => maskParseStep (s, b))
        (([], []), false) :=
    Primrec.list_foldl Primrec.id (Primrec.const (([], []), false)) hstep
  exact Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.fst.comp hfold))

private theorem foldl_maskParseStep_delimit
    (done : List (List Bool)) (current : List Bool) (w : List Bool) :
    (Cslib.Encoding.delimit w).foldl
      (fun s b => maskParseStep (s, b))
      ((done, current), false) = (((current.reverse ++ w) :: done, []), false) := by
  induction w generalizing done current with
  | nil => simp [Cslib.Encoding.delimit,
      maskParseStep]
  | cons b w ih =>
      have hstepTrue :
          maskParseStep
              (((done, current), false), true) = ((done, current), true) := by
        simp [maskParseStep]
      have hstepBit :
          maskParseStep
              (((done, current), true), b) = ((done, b :: current), false) := by
        simp [maskParseStep]
      have hlist : (b :: current).reverse ++ w = current.reverse ++ (b :: w) := by
        calc
          _ = (current.reverse ++ [b]) ++ w := by rw [List.reverse_cons]
          _ = current.reverse ++ ([b] ++ w) := by rw [List.append_assoc]
          _ = _ := by simp
      simp only [Cslib.Encoding.delimit_cons, List.foldl_cons, hstepTrue, hstepBit]
      simpa only [hlist] using (ih done (b :: current))

private theorem foldl_maskParseStep_encList
    (done : List (List Bool)) (l : List (List Bool)) :
    (Cslib.Encoding.encList encBits l).foldl
      (fun s b => maskParseStep (s, b))
      ((done, []), false) = ((l.reverse ++ done, []), false) := by
  induction l generalizing done with
  | nil => simp
  | cons a l ih =>
      rw [Cslib.Encoding.encList_cons, List.foldl_append,
        foldl_maskParseStep_delimit]
      rw [ih]
      simp [List.reverse_cons]

private theorem maskDecodeList_encList
    (l : List (List Bool)) :
    maskDecodeList
      (Cslib.Encoding.encList encBits l) = l := by
  unfold maskDecodeList
  rw [foldl_maskParseStep_encList [] l]
  simp

/-- The explicit powering-mask family `m ↦ poweringMasks m (m ^ 3)` is computable. -/
private theorem computable_poweringMasks_cube :
    Computable fun m : ℕ => BitString.poweringMasks m (m ^ 3) := by
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := by fun_prop
  have hpow : ComputableInPolyTime (fun m : ℕ => m ^ 3) encUnary encUnary :=
    (ComputableInPolyTime.unary_pow 3).comp hm
  have hparams : ComputableInPolyTime (fun m : ℕ => (m, m ^ 3)) encUnary
      (encProd encUnary encUnary) := hm.prod hpow
  have hpt : ComputableInPolyTime
      (fun m : ℕ => BitString.poweringMasks m (m ^ 3)) encUnary (encList encBits) := by
    simpa only [Function.comp_def] using (BitString.poweringMasks_polyTime.comp hparams)
  exact hpt.isComputable.computable Turing.MultiTapeTM.computable_encUnary
    primrec_maskDecodeList.to_comp
    maskDecodeList_encList

end

/-- A universal quantifier over a computable finite list of indices preserves recursive
enumerability when every indexed predicate is recursively enumerable. -/
private theorem rePred_forall_mem_list
    {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {R : α × β → Prop} (hR : REPred R) {f : α → List β} (hf : Computable f) :
    REPred fun a : α => ∀ b ∈ f a, R (a, b) := by
  classical
  obtain ⟨S, hS, hiff⟩ := hR.exists_computablePred
  let Q : (α × List ℕ) → Prop := fun z =>
    ∀ i < (f z.1).length,
      S (z.1, (f z.1).getD i default) (z.2.getD i 0)
  have hinput : Computable fun q : (α × List ℕ) × ℕ =>
      ((q.1.1, (f q.1.1).getD q.2 default), q.1.2.getD q.2 0) := by
    have hb : Computable fun q : (α × List ℕ) × ℕ => (f q.1.1).getD q.2 default := by
      exact (Primrec.list_getD default).to_comp.comp
        (hf.comp (Computable.fst.comp Computable.fst)) Computable.snd
    have hk : Computable fun q : (α × List ℕ) × ℕ => q.1.2.getD q.2 0 := by
      exact (Primrec.list_getD 0).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd
    exact Computable.pair
      (Computable.pair (Computable.fst.comp Computable.fst) hb) hk
  have hQ : ComputablePred (Function.uncurry fun z : α × List ℕ => fun i =>
      S (z.1, (f z.1).getD i default) (z.2.getD i 0)) := hS.comp hinput
  have hlen : Computable fun z : α × List ℕ => (f z.1).length :=
    Computable.list_length.comp (hf.comp Computable.fst)
  have hQall : ComputablePred Q := by
    change ComputablePred (fun z : α × List ℕ =>
      ∀ i < (f z.1).length,
        S (z.1, (f z.1).getD i default) (z.2.getD i 0))
    exact ComputablePred.forall_lt hQ hlen
  have hex : REPred fun a : α => ∃ ks : List ℕ, Q (a, ks) :=
    Cslib.ForMathlib.ComputablePred.rePred_exists hQall
  refine hex.of_eq fun a => ?_
  constructor
  · rintro ⟨ks, hks⟩ b hb
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
    have hi' : (f a).getD i default = b := by
      rw [List.getD_eq_getElem _ _ hi, hget]
    have hsk : S (a, (f a).getD i default) (ks.getD i 0) := hks i hi
    have : ∃ k, S (a, b) k := ⟨ks.getD i 0, hi' ▸ hsk⟩
    exact (hiff (a, b)).2 this
  · intro hall
    let ks : List ℕ := (f a).map fun b =>
      if hb : b ∈ f a then Classical.choose ((hiff (a, b)).1 (hall b hb)) else 0
    refine ⟨ks, ?_⟩
    intro i hi
    change i < (f a).length at hi
    let b := (f a).getD i default
    have hElem : (f a)[i] = b := by
      dsimp [b]
      exact (List.getD_eq_getElem _ _ hi).symm
    have hbi : b ∈ f a := by
      rw [← hElem]
      exact List.getElem_mem hi
    have hchoose : S (a, b) (Classical.choose ((hiff (a, b)).1 (hall b hbi))) :=
      Classical.choose_spec ((hiff (a, b)).1 (hall b hbi))
    have hklen : ks.length = (f a).length := by simp [ks]
    have hiKs : i < ks.length := by simpa [hklen] using hi
    have hks : ks.getD i 0 = Classical.choose ((hiff (a, b)).1 (hall b hbi)) := by
      rw [List.getD_eq_getElem _ _ hiKs]
      rw [List.getElem_map]
      rw [hElem]
      simp only [dite_eq_left hbi]
    change S (a, b) (ks.getD i 0)
    rw [hks]
    exact hchoose

/-- Intersecting an r.e. predicate with a computable condition preserves recursive
enumerability. -/
private theorem rePred_and_of_computablePred
    {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : ComputablePred q) : REPred fun a => p a ∧ q a := by
  obtain ⟨hdec, hcomp⟩ := hq
  let _ := hdec
  unfold REPred at hp ⊢
  refine (Partrec.cond hcomp hp Partrec.none).of_eq fun a => ?_
  by_cases hqa : q a
  · simp only [decide_eq_true hqa, Bool.cond_true]
    apply Part.ext
    intro x
    simp [Part.assert, hqa]
  · simp only [decide_eq_false hqa, Bool.cond_false]
    apply Part.ext
    intro x
    simp [Part.assert, hqa]

/-- Node 9.2.3 (the bad set is recursively enumerable, uniformly in `m` and `j`). -/
theorem IsOptimalPrefix.rePred_mem_badSet (hU : IsOptimalPrefix U) :
    REPred fun p : (ℕ × ℕ) × List Bool => let ((m, j), s) := p; s ∈ badSet U m j := by
  have hm : Computable (fun p : (ℕ × ℕ) × List Bool => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hlenComp : Computable (fun p : (ℕ × ℕ) × List Bool => p.2.length) :=
    Computable.list_length.comp Computable.snd
  have hlen : ComputablePred (fun p : (ℕ × ℕ) × List Bool => p.2.length = p.1.1) := by
    exact (Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.nat_le hlenComp hm) (ComputablePred.nat_le hm hlenComp)).of_eq
      fun _ => by omega
  have hbounds : REPred fun p : (ℕ × ℕ) × List Bool =>
      ∀ a ∈ BitString.poweringMasks p.1.1 (p.1.1 ^ 3),
        U.ecomplexity (List.zipWith Bool.xor p.2 a) ≤
          ((p.1.1 - 1 - p.1.2 : ℕ) : ℕ∞) :=
    rePred_forall_mem_list
      (rePred_ecomplexity_zipWith_le hU)
      (computable_poweringMasks_cube.comp hm)
  have hcombined : REPred fun p : (ℕ × ℕ) × List Bool =>
      p.2.length = p.1.1 ∧
        ∀ a ∈ BitString.poweringMasks p.1.1 (p.1.1 ^ 3),
          U.ecomplexity (List.zipWith Bool.xor p.2 a) ≤
            ((p.1.1 - 1 - p.1.2 : ℕ) : ℕ∞) :=
    (rePred_and_of_computablePred hbounds hlen).of_eq fun _ => and_comm
  exact hcombined.of_eq fun p => by
    simp only [badSet, Set.mem_ofPred_eq]

/-- The bad set at valid indices `1 ≤ m` and `j < m`, and the empty set otherwise. -/
def guardedBadSet (U : DescriptionMethod (List Bool)) (m j : ℕ) : Set (List Bool) :=
  if 1 ≤ m ∧ j < m then badSet U m j else ∅

/-- The number of bits `m + 1 - j - log₂(m⁶)` of an index in the guarded bad set. -/
def badIndexBits (m j : ℕ) : ℕ := m + 1 - j - Nat.log 2 (m ^ 6)

/-- The bad set is finite: all its strings have length `m`. -/
theorem finite_badSet (U : DescriptionMethod (List Bool)) (m j : ℕ) :
    (badSet U m j).Finite := by
  exact (List.finite_length_eq Bool m).subset fun _ hx => hx.1

/-- If the bad set at valid indices is nonempty, then `log₂(m⁶) ≤ m + 1 - j`. -/
theorem log_pow_le_of_badSet_nonempty {U : DescriptionMethod (List Bool)}
    (hU : U.IsPrefixFree) {m j : ℕ} (hm : 1 ≤ m) (hj : j < m)
    (hne : (badSet U m j).Nonempty) :
    Nat.log 2 (m ^ 6) ≤ m + 1 - j := by
  have hncard : 1 ≤ (badSet U m j).ncard := by
    have hpos := (Set.ncard_pos (finite_badSet U m j)).2 hne
    omega
  have hcount := pow_mul_ncard_badSet_le hU hm hj
  have hpow : m ^ 6 ≤ 4 * 2 ^ (m - 1 - j) := by
    calc
      m ^ 6 = m ^ 6 * 1 := by simp
      _ ≤ m ^ 6 * (badSet U m j).ncard := Nat.mul_le_mul_left _ hncard
      _ ≤ 4 * 2 ^ (m - 1 - j) := hcount
  have hpow' : m ^ 6 ≤ 2 ^ (m + 1 - j) := by
    calc
      m ^ 6 ≤ 4 * 2 ^ (m - 1 - j) := hpow
      _ = 2 ^ (m + 1 - j) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_add]
        congr 1
        omega
  have hlog := Nat.log_mono_right (b := 2) hpow'
  rw [Nat.log_pow (by decide : 1 < 2)] at hlog
  exact hlog

/-- The guarded bad set has at most `2 ^ badIndexBits m j` elements, for all `m` and `j`. -/
theorem encard_guardedBadSet_le {U : DescriptionMethod (List Bool)}
    (hU : U.IsPrefixFree) (m j : ℕ) :
    (guardedBadSet U m j).encard ≤ (2 : ℕ∞) ^ badIndexBits m j := by
  by_cases hvalid : 1 ≤ m ∧ j < m
  · rw [guardedBadSet, ite_eq_left hvalid]
    have hfinite := finite_badSet U m j
    have hcount : (badSet U m j).ncard ≤ 2 ^ badIndexBits m j := by
      by_cases hne : (badSet U m j).Nonempty
      · have hlog := log_pow_le_of_badSet_nonempty hU hvalid.1 hvalid.2 hne
        have hmul := pow_mul_ncard_badSet_le hU hvalid.1 hvalid.2
        have hpow : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 :=
          Nat.pow_log_le_self 2 (pow_ne_zero 6 (by omega : m ≠ 0))
        have hprod :
            (badSet U m j).ncard * 2 ^ Nat.log 2 (m ^ 6) ≤
              2 ^ badIndexBits m j * 2 ^ Nat.log 2 (m ^ 6) := by
          calc
            (badSet U m j).ncard * 2 ^ Nat.log 2 (m ^ 6) =
                2 ^ Nat.log 2 (m ^ 6) * (badSet U m j).ncard := Nat.mul_comm _ _
            _ ≤ m ^ 6 * (badSet U m j).ncard := Nat.mul_le_mul_right _ hpow
            _ ≤ 4 * 2 ^ (m - 1 - j) := hmul
            _ = 2 ^ (m + 1 - j) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_add]
              congr 1
              omega
            _ = 2 ^ badIndexBits m j * 2 ^ Nat.log 2 (m ^ 6) := by
              rw [badIndexBits, ← Nat.pow_add, Nat.sub_add_cancel hlog]
        exact Nat.le_of_mul_le_mul_right hprod (by positivity)
      · have hEmpty : badSet U m j = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hEmpty]
    rw [← hfinite.cast_ncard_eq]
    exact_mod_cast hcount
  · simp [guardedBadSet, hvalid]

/-- The number of index bits is computable. -/
theorem computable_badIndexBits : Computable₂ badIndexBits := by
  change Computable (fun p : ℕ × ℕ => p.1 + 1 - p.2 - Nat.log 2 (p.1 ^ 6))
  have hpow : Primrec fun p : ℕ × ℕ => p.1 ^ 6 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.fst (Primrec.const 6)
  have hlog : Primrec fun p : ℕ × ℕ => Nat.log 2 (p.1 ^ 6) := by
    refine (Primrec.nat_sub.comp (Nat.primrec_size.comp hpow) (Primrec.const 1)).of_eq ?_
    intro ⟨m, j⟩
    rw [← Nat.log2_eq_log_two, Nat.log2_eq_size_sub_one]
  exact (Primrec.nat_sub.comp
    (Primrec.nat_sub.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      Primrec.snd)
    hlog).to_comp

private lemma eventually_sdNat_pair_lt_log_pow_size_bound (n : ℕ) :
    n.size ≤ n / 2 + 2 := by
  have hpow : ∀ k : ℕ, 2 * k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k = 0
      · subst k
        norm_num
      · have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hmul := Nat.mul_le_mul_left 2 ih
        rw [pow_succ]
        nlinarith
  apply Nat.size_le.mpr
  calc
    n < 2 * (n / 2 + 2) := by omega
    _ ≤ 2 ^ (n / 2 + 2) := hpow _

private lemma eventually_sdNat_pair_lt_log_pow_length_bound (n : ℕ) :
    (sdNat n).length ≤ 2 * n.size + 5 := by
  rw [length_sdNat]
  have hs := eventually_sdNat_pair_lt_log_pow_size_bound n.size
  omega

/-- For every constant `c` and all sufficiently large `m`, the self-delimiting descriptions of `m`
and of any `j < m`, plus `c + 2`, are shorter than `log₂(m⁶)`. -/
theorem eventually_sdNat_pair_lt_log_pow (c : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ j < m,
      (sdNat m).length + (sdNat j).length + c + 2 < Nat.log 2 (m ^ 6) := by
  refine ⟨2 ^ (c + 10), ?_⟩
  intro m hm j hj
  have hsize : c + 11 ≤ m.size := by
    by_contra hnot
    have hsize_le : m.size ≤ c + 10 := by omega
    have hsmall : m < 2 ^ (c + 10) := Nat.size_le.mp hsize_le
    omega
  have hmpos : 0 < m := by
    have hpow : 0 < 2 ^ (c + 10) := by positivity
    omega
  have hmne : m ≠ 0 := Nat.ne_of_gt hmpos
  have hsize_log : m.size - 1 = Nat.log 2 m := by
    rw [Nat.size_eq_log_two_add_one hmne]
    omega
  have hbase : 2 ^ (m.size - 1) ≤ m := by
    simpa only [hsize_log] using Nat.pow_log_le_self 2 hmne
  have hpow : 2 ^ (6 * (m.size - 1)) ≤ m ^ 6 := by
    calc
      2 ^ (6 * (m.size - 1)) = (2 ^ (m.size - 1)) ^ 6 := by
        rw [Nat.mul_comm 6, pow_mul]
      _ ≤ m ^ 6 := Nat.pow_le_pow_left hbase 6
  have hlog : 6 * (m.size - 1) ≤ Nat.log 2 (m ^ 6) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have hmLen := eventually_sdNat_pair_lt_log_pow_length_bound m
  have hjLen := eventually_sdNat_pair_lt_log_pow_length_bound j
  have hjsize : j.size ≤ m.size := Nat.size_le_size hj.le
  calc
    (sdNat m).length + (sdNat j).length + c + 2 ≤
        (2 * m.size + 5) + (2 * m.size + 5) + c + 2 := by omega
    _ < 6 * (m.size - 1) := by omega
    _ ≤ Nat.log 2 (m ^ 6) := hlog

/-- Guarding the uniformly recursively enumerable bad sets by the valid index conditions
preserves recursive enumerability. -/
private theorem rePred_mem_guardedBadSet
    (hU : IsOptimalPrefix U) :
    REPred fun p : (ℕ × ℕ) × List Bool => p.2 ∈ guardedBadSet U p.1.1 p.1.2 := by
  obtain ⟨R, hR, hrepr⟩ := hU.rePred_mem_badSet.exists_computablePred
  have hguard : ComputablePred fun p : (ℕ × ℕ) × List Bool =>
      1 ≤ p.1.1 ∧ p.1.2 < p.1.1 :=
    Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.nat_le (Computable.const 1) (Computable.fst.comp Computable.fst))
      (ComputablePred.nat_lt (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.fst))
  have hguard' : ComputablePred fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
      1 ≤ p.1.1.1 ∧ p.1.1.2 < p.1.1.1 :=
    hguard.comp Computable.fst
  have hproj : REPred fun p : (ℕ × ℕ) × List Bool =>
      ∃ k, R p k ∧ (1 ≤ p.1.1 ∧ p.1.2 < p.1.1) :=
    Cslib.ForMathlib.ComputablePred.rePred_exists
      (Cslib.ForMathlib.ComputablePred.and hR hguard')
  refine hproj.of_eq ?_
  intro p
  by_cases hg : 1 ≤ p.1.1 ∧ p.1.2 < p.1.1
  · simp [guardedBadSet, hg, hrepr p]
  · simp [guardedBadSet, hg]

/-- Enumeration gives one uniform description bound for every member of every guarded bad set. -/
private theorem exists_ecomplexity_le_of_mem_guardedBadSet
    (hU : IsOptimalPrefix U) :
    ∃ c : ℕ, ∀ m j : ℕ, ∀ x : List Bool, x ∈ guardedBadSet U m j →
      U.ecomplexity x ≤
        (( (sdNat m).length + (sdNat j).length + badIndexBits m j + c : ℕ) : ℕ∞) := by
  let W : (Fin 2 → ℕ) → Set (List Bool) := fun v =>
    guardedBadSet U (v 0) (v 1)
  have hcoord0 : Computable fun v : Fin 2 → ℕ => v 0 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 2))).to_comp
  have hcoord1 : Computable fun v : Fin 2 → ℕ => v 1 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (1 : Fin 2))).to_comp
  have hidx : Computable fun v : Fin 2 → ℕ => (v 0, v 1) :=
    Computable.pair hcoord0 hcoord1
  have hmap : Computable fun p : (Fin 2 → ℕ) × List Bool => ((p.1 0, p.1 1), p.2) :=
    Computable.pair (hidx.comp Computable.fst) Computable.snd
  have hW : REPred fun p : (Fin 2 → ℕ) × List Bool => p.2 ∈ W p.1 := by
    change REPred fun p : (Fin 2 → ℕ) × List Bool =>
      p.2 ∈ guardedBadSet U (p.1 0) (p.1 1)
    have hguardRE := rePred_mem_guardedBadSet hU
    exact (hguardRE.comp hmap).of_eq fun _ => Iff.rfl
  have hbits : Computable fun v : Fin 2 → ℕ => badIndexBits (v 0) (v 1) := by
    have h := computable_badIndexBits
    exact h.comp hcoord0 hcoord1
  have hcard : ∀ v : Fin 2 → ℕ, (W v).encard ≤ 2 ^ badIndexBits (v 0) (v 1) := by
    intro v
    exact encard_guardedBadSet_le hU.prefixFree (v 0) (v 1)
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_le_sum_sdNat
    (r := 2) hW hbits hcard
  refine ⟨c, fun m j x hx => ?_⟩
  let v : Fin 2 → ℕ := fun i => if i = 0 then m else j
  have hv0 : v 0 = m := by simp [v]
  have hv1 : v 1 = j := by simp [v]
  have hx' : x ∈ W v := by simpa [W, hv0, hv1] using hx
  have hbound := hc v x hx'
  have hsum : (∑ i, (sdNat (v i)).length) = (sdNat m).length + (sdNat j).length := by
    simp [Fin.sum_univ_succ, hv0, hv1]
  simpa only [hsum, hv0, hv1] using hbound

/-- The index-description bound contradicts membership in a bad set when the element has the
threshold complexity. -/
private theorem false_of_mem_badSet_of_complexity_eq
    (hU : IsOptimalPrefix U) {c m j : ℕ} {x : List Bool}
    (hm : 1 ≤ m) (hj : j < m)
    (hindex : (sdNat m).length + (sdNat j).length + c + 2 < Nat.log 2 (m ^ 6))
    (hbound : ∀ m j : ℕ, ∀ x : List Bool, x ∈ guardedBadSet U m j →
      U.ecomplexity x ≤
        (( (sdNat m).length + (sdNat j).length + badIndexBits m j + c : ℕ) : ℕ∞))
    (hx : x ∈ badSet U m j) (hK : m - 1 - j = U.complexity x) : False := by
  have hlog := log_pow_le_of_badSet_nonempty hU.prefixFree hm hj ⟨x, hx⟩
  have hguard : x ∈ guardedBadSet U m j := by
    simp [guardedBadSet, hm, hj, hx]
  have hb := hbound m j x hguard
  have hsmall :
      (sdNat m).length + (sdNat j).length + badIndexBits m j + c < m - 1 - j := by
    dsimp [badIndexBits]
    omega
  have hsmall' :
      (((sdNat m).length + (sdNat j).length + badIndexBits m j + c : ℕ) : ℕ∞) <
        ((m - 1 - j : ℕ) : ℕ∞) := by
    exact_mod_cast hsmall
  have hcomplex : U.ecomplexity x = ((m - 1 - j : ℕ) : ℕ∞) := by
    rw [← hU.natCast_complexity x]
    exact_mod_cast hK.symm
  have : U.ecomplexity x < U.ecomplexity x := by
    exact lt_of_le_of_lt hb (hsmall'.trans_eq hcomplex.symm)
  exact (lt_irrefl _ this)

/-- Node 9.2.4 (complexity increase). For all sufficiently large `m`, every string of length `m`
that is not random has a translate by a mask of `poweringMasks m (m ^ 3)` of strictly larger
complexity. -/
theorem IsOptimalPrefix.exists_mask_ecomplexity_lt (hU : IsOptimalPrefix U) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x : List Bool, x.length = m → U.ecomplexity x < m →
      ∃ a ∈ poweringMasks m (m ^ 3),
        U.ecomplexity x < U.ecomplexity (List.zipWith Bool.xor x a) := by
  obtain ⟨c, hbound⟩ :=
    exists_ecomplexity_le_of_mem_guardedBadSet hU
  obtain ⟨m₀, hm₀⟩ := eventually_sdNat_pair_lt_log_pow c
  refine ⟨max 1 m₀, fun m hm x hxlen hxsmall => ?_⟩
  have hkltEn : (U.complexity x : ℕ∞) < (m : ℕ∞) := by
    rw [hU.natCast_complexity x]
    exact hxsmall
  have hklt : U.complexity x < m := by exact_mod_cast hkltEn
  let j := m - 1 - U.complexity x
  have hj : j < m := by dsimp [j]; omega
  have hK : m - 1 - j = U.complexity x := by dsimp [j]; omega
  have hindex :
      (sdNat m).length + (sdNat j).length + c + 2 < Nat.log 2 (m ^ 6) := by
    apply hm₀
    · exact le_trans (le_max_right 1 m₀) hm
    · exact hj
  by_contra hno
  push Not at hno
  have hbad : x ∈ badSet U m j := by
    refine ⟨hxlen, ?_⟩
    intro a ha
    have hle : U.ecomplexity (List.zipWith Bool.xor x a) ≤ U.ecomplexity x := hno a ha
    have hcomplex : U.ecomplexity x = ((m - 1 - j : ℕ) : ℕ∞) := by
      rw [← hU.natCast_complexity x]
      exact_mod_cast hK.symm
    exact hle.trans_eq hcomplex
  exact false_of_mem_badSet_of_complexity_eq hU
    (by omega) hj hindex hbound hbad hK

end Cslib.Kolmogorov
