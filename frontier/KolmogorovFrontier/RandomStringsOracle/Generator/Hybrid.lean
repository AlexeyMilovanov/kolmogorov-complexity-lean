/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
public import KolmogorovFrontier.RandomStringsOracle.Generator.Reconstruction
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# The hybrid argument for a seed-revealing generator

The generator built from a block function `bit` on `b` bits maps a seed of `k` blocks
`v₁, …, v_k` to the seed followed by the `k` bits `bit v₁, …, bit v_k`. If an oracle `D`
distinguishes its outputs from uniform strings with gap `1 / 2`, then for some position `i` and
some sign the next-bit predictor for the position `i` predicts `bit v_i` with advantage
`1 / (2 k)`; fixing the other blocks and the random bits, with probability `1 / (4 k)` the
predictor, as a function of the block `v_i` alone, agrees with `bit` on a `1 / 2 + 1 / (4 k)`
fraction of the blocks. The predictor asks one query; the position, the sign and the at most `k`
bits `bit v_j` that it needs are advice (Hirahara, ECCC TR20-050, Theorem 5.4; Yao's hybrid
argument).

## Main definitions

* `Cslib.Complexity.blockGenerator`.
* `Cslib.Complexity.hybridPredict`: the one-query predictor; `Cslib.Complexity.hybridAdvice`: its
  advice word.

## Main results

* `Cslib.Complexity.exists_nonadaptive_hybridPredict`: the predictor is a nonadaptive procedure.
* `Cslib.Complexity.exists_card_hybridPredict_ge`: the predictor has advantage `1 / (2 k)`.
* `Cslib.Complexity.card_hybridPredict_good`: fixing the other blocks.
* `Cslib.Complexity.exists_hybrid_reconstruction`.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean

/-- The seed-revealing generator of a block function: the first `k * b` bits of the
seed (padded with `false`), followed by the values of `bit` on its `k` blocks of `b` bits. -/
def blockGenerator (b k : ℕ) (bit : List Bool → Bool) (z : List Bool) : List Bool :=
  (List.ofFn fun i : Fin (k * b) => z.getD i false) ++
    List.ofFn fun j : Fin k => bit (List.ofFn fun i : Fin b => z.getD (j * b + i) false)

/-- The output of `blockGenerator b k bit` has length `k * b + k`. -/
@[simp]
theorem length_blockGenerator (b k : ℕ) (bit : List Bool → Bool) (z : List Bool) :
    (blockGenerator b k bit z).length = k * b + k := by
  simp [blockGenerator]

/-- Telescoping: if the first and the last of `k + 1` numbers differ by at least `1 / 2`, two
consecutive ones differ by at least `1 / (2 k)`. -/
theorem exists_abs_sub_succ_ge {k : ℕ} (hk : 0 < k) (p : ℕ → ℝ) (h : 1 / 2 ≤ |p 0 - p k|) :
    ∃ i < k, 1 / (2 * (k : ℝ)) ≤ |p i - p (i + 1)| := by
  by_contra hn
  have hsmall : ∀ i ∈ Finset.range k,
      |p i - p (i + 1)| < 1 / (2 * (k : ℝ)) := by
    intro i hi
    have hnot : ¬ 1 / (2 * (k : ℝ)) ≤ |p i - p (i + 1)| := by
      intro hbound
      exact hn ⟨i, Finset.mem_range.mp hi, hbound⟩
    exact lt_of_not_ge hnot
  have hsumlt :
      (∑ i ∈ Finset.range k, |p i - p (i + 1)|) <
        ∑ i ∈ Finset.range k, (1 / (2 * (k : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne') hsmall
  have htel : (∑ i ∈ Finset.range k, (p i - p (i + 1))) = p 0 - p k :=
    Finset.sum_range_sub' p k
  have habs : |p 0 - p k| ≤ ∑ i ∈ Finset.range k, |p i - p (i + 1)| := by
    rw [← htel]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ i ∈ Finset.range k, (1 / (2 * (k : ℝ)))) = 1 / 2 := by
    simp only [one_div, mul_inv_rev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  linarith

open Classical in
/-- Averaging: if a relation holds on at least a `1 / 2 + 2 θ` fraction of the pairs, then for at
least a `θ` fraction of the first components it holds on at least a `1 / 2 + θ` fraction of the
second components. The type of second components is nonempty: with no second components the
hypothesis says nothing. -/
theorem card_filter_half_add_le_card_filter {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    {S : α → β → Prop} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : (1 / 2 + 2 * θ) * (Fintype.card α * Fintype.card β) ≤
      ((Finset.univ.filter fun p : α × β => S p.1 p.2).card : ℝ)) :
    θ * Fintype.card α ≤
      ((Finset.univ.filter fun x : α =>
        (1 / 2 + θ) * Fintype.card β ≤ ((Finset.univ.filter fun y : β => S x y).card : ℝ)).card :
        ℝ) := by
  let edges : Finset (α × β) := Finset.univ.filter fun p => S p.1 p.2
  let row : α → Finset β := fun x => Finset.univ.filter fun y => S x y
  let good : Finset α := Finset.univ.filter fun x =>
    (1 / 2 + θ) * Fintype.card β ≤ ((row x).card : ℝ)
  let bad : Finset α := Finset.univ.filter fun x =>
    ¬ ((1 / 2 + θ) * Fintype.card β ≤ ((row x).card : ℝ))
  change θ * (Fintype.card α : ℝ) ≤ (good.card : ℝ)
  have hβpos : 0 < (Fintype.card β : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty β›)
  have hrow (x : α) :
      ({p ∈ edges | p.1 = x} : Finset (α × β)).card = (row x).card := by
    symm
    apply Finset.card_bij (fun y _ => (x, y))
    · intro y hy
      simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [edges, hy]
    · intro y₁ _ y₂ _ heq
      exact congrArg Prod.snd heq
    · intro p hp
      rcases p with ⟨x', y⟩
      simp only [Finset.mem_filter] at hp
      rcases hp with ⟨hpE, rfl⟩
      refine ⟨y, ?_, rfl⟩
      simpa [row, edges] using hpE
  have hcountNat : edges.card =
      ∑ x ∈ (Finset.univ : Finset α), (row x).card := by
    calc
      edges.card = {p ∈ edges | p.1 ∈ (Finset.univ : Finset α)}.card := by simp
      _ = ∑ x ∈ (Finset.univ : Finset α), {p ∈ edges | p.1 = x}.card := by
        symm
        simpa using (Finset.sum_card_fiberwise_eq_card_filter edges
          (Finset.univ : Finset α) Prod.fst)
      _ = ∑ x ∈ (Finset.univ : Finset α), (row x).card := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hrow x
  have hcount : (edges.card : ℝ) =
      ∑ x ∈ (Finset.univ : Finset α), ((row x).card : ℝ) := by
    exact_mod_cast hcountNat
  have hrowMax (x : α) : ((row x).card : ℝ) ≤ Fintype.card β := by
    have hr : (row x).card ≤ Fintype.card β := by
      calc
        (row x).card ≤ (Finset.univ : Finset β).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card β := by simp
    exact_mod_cast hr
  have hrowBad (x : α) (hx : x ∉ good) :
      ((row x).card : ℝ) ≤ (1 / 2 + θ) * (Fintype.card β : ℝ) := by
    by_contra hn
    have hh : (1 / 2 + θ) * Fintype.card β ≤ ((row x).card : ℝ) := le_of_not_ge hn
    exact hx (by simpa [good] using hh)
  have hrowBound (x : α) : ((row x).card : ℝ) ≤
      if x ∈ good then (Fintype.card β : ℝ) else (1 / 2 + θ) * (Fintype.card β : ℝ) := by
    by_cases hx : x ∈ good
    · simpa [hx] using hrowMax x
    · simpa [hx] using hrowBad x hx
  have hsumUpper : (edges.card : ℝ) ≤ ∑ x ∈ (Finset.univ : Finset α),
      if x ∈ good then (Fintype.card β : ℝ) else (1 / 2 + θ) * (Fintype.card β : ℝ) := by
    rw [hcount]
    apply Finset.sum_le_sum
    intro x hx
    exact hrowBound x
  have hsumEval :
      (∑ x ∈ (Finset.univ : Finset α),
        if x ∈ good then (Fintype.card β : ℝ) else (1 / 2 + θ) * (Fintype.card β : ℝ)) =
        (good.card : ℝ) * (Fintype.card β : ℝ) +
          (bad.card : ℝ) * ((1 / 2 + θ) * (Fintype.card β : ℝ)) := by
    rw [Finset.sum_ite]
    simp [good, bad, Finset.sum_const, nsmul_eq_mul]
  have hpartitionNat : good.card + bad.card = Fintype.card α := by
    simpa [good, bad] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset α))
        (fun x => (1 / 2 + θ) * Fintype.card β ≤ ((row x).card : ℝ)))
  have hpartition : (good.card : ℝ) + (bad.card : ℝ) = Fintype.card α := by
    exact_mod_cast hpartitionNat
  have hcombined : (1 / 2 + 2 * θ) * (Fintype.card α * Fintype.card β) ≤
      (good.card : ℝ) * (Fintype.card β : ℝ) +
        (bad.card : ℝ) * ((1 / 2 + θ) * (Fintype.card β : ℝ)) := by
    calc
      (1 / 2 + 2 * θ) * (Fintype.card α * Fintype.card β) ≤ (edges.card : ℝ) := h
      _ ≤ ∑ x ∈ (Finset.univ : Finset α),
          if x ∈ good then (Fintype.card β : ℝ) else (1 / 2 + θ) * (Fintype.card β : ℝ) :=
        hsumUpper
      _ = (good.card : ℝ) * (Fintype.card β : ℝ) +
          (bad.card : ℝ) * ((1 / 2 + θ) * (Fintype.card β : ℝ)) := hsumEval
  have htargetB : θ * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) ≤
      (1 / 2 - θ) * (good.card : ℝ) * (Fintype.card β : ℝ) := by
    rw [← hpartition] at hcombined
    nlinarith [hcombined]
  have htarget : θ * (Fintype.card α : ℝ) ≤ (1 / 2 - θ) * (good.card : ℝ) :=
    le_of_mul_le_mul_right htargetB hβpos
  have hfac : (1 / 2 - θ) ≤ 1 := by linarith
  have hfacGood : (1 / 2 - θ) * (good.card : ℝ) ≤ (good.card : ℝ) := by
    calc
      (1 / 2 - θ) * (good.card : ℝ) ≤ 1 * (good.card : ℝ) :=
        mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
      _ = (good.card : ℝ) := one_mul _
  exact htarget.trans hfacGood

/-! ### The predictor -/

open Classical in
/-- The one-query predictor of the hybrid argument at the position `i` with the sign `flip`. The
query consists of the `k` blocks of `b` bits of the word `e`, except that the block `i` is the
input `y`, followed by `k` bits: the advice bits `a` at the positions before `i` and the bits of
`e` after its blocks at the positions from `i` on. The prediction is the bit of `e` after its
blocks at the position `i`, negated if the oracle rejects the query and negated once more if
`flip` holds. -/
noncomputable def hybridPredict (D : Set (List Bool)) (b k i : ℕ) (flip : Bool)
    (e a y : List Bool) : Bool :=
  (e.getD (k * b + i) false ^^
      !decide ((List.ofFn fun j : Fin k => List.ofFn fun u : Fin b =>
          if j.val = i then y.getD u.val false else e.getD (j.val * b + u.val) false).flatten ++
        List.ofFn (fun j : Fin k =>
          if j.val < i then a.getD j.val false else e.getD (k * b + j.val) false) ∈ D)) ^^
    flip

/-- The advice word of the hybrid predictor: the sign, then the position `i` written in unary with
`k` bits, then the advice bits `a`. -/
def hybridAdvice (k i : ℕ) (flip : Bool) (a : List Bool) : List Bool :=
  flip :: ((List.ofFn fun j : Fin k => decide (j.val < i)) ++ a)

private abbrev exists_nonadaptive_hybridPredict_Input := ℕ × List Bool × List Bool
private abbrev exists_nonadaptive_hybridPredict_inputEnc :
    exists_nonadaptive_hybridPredict_Input ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

private def exists_nonadaptive_hybridPredict_index (k : ℕ → ℕ)
    (z : exists_nonadaptive_hybridPredict_Input) : ℕ :=
  ((Cslib.Encoding.dropDelimited z.2.2).drop 1).take (k z.1) |>.countP id

private theorem exists_nonadaptive_hybridPredict_index_poly {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (exists_nonadaptive_hybridPredict_index k)
      exists_nonadaptive_hybridPredict_inputEnc encUnary := by
  have hpacked : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => z.2.2)
      exists_nonadaptive_hybridPredict_inputEnc encBits := by fun_prop
  have hadvice : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => Cslib.Encoding.dropDelimited z.2.2)
      exists_nonadaptive_hybridPredict_inputEnc encBits :=
    ComputableInPolyTime.dropDelimited.comp hpacked
  have hkz : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => k z.1)
      exists_nonadaptive_hybridPredict_inputEnc encUnary :=
    hk.comp (ComputableInPolyTime.fst _ _)
  have hprefix : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input =>
        ((Cslib.Encoding.dropDelimited z.2.2).drop 1).take (k z.1))
      exists_nonadaptive_hybridPredict_inputEnc encBits := by
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hadvice (ComputableInPolyTime.const 1)) hkz
  exact Turing.MultiTapeTM.ComputableInPolyTime.countPWith
    (encA := encBool) (encL := encBits) (encP := encBool)
    (test := fun p : Bool × Bool => p.2)
    (par := fun _ : exists_nonadaptive_hybridPredict_Input => false)
    (list := fun z : exists_nonadaptive_hybridPredict_Input =>
      ((Cslib.Encoding.dropDelimited z.2.2).drop 1).take (k z.1))
    (by fun_prop) (ComputableInPolyTime.const false) hprefix

private def exists_nonadaptive_hybridPredict_query (b k : ℕ → ℕ)
    (z : exists_nonadaptive_hybridPredict_Input) : List Bool :=
  let ℓ := z.1
  let y := z.2.1
  let packed := z.2.2
  let e := Cslib.Encoding.undelimit packed
  let advice := Cslib.Encoding.dropDelimited packed
  let K := k ℓ
  let B := b ℓ
  let idx := exists_nonadaptive_hybridPredict_index k z
  let a := advice.drop (K + 1)
  let blocks := (List.range K).map fun j =>
    (List.range B).map fun u =>
      if j = idx then y.getD u false else e.getD (j * B + u) false
  let tail := (List.range K).map fun j =>
    if j < idx then a.getD j false else e.getD (K * B + j) false
  blocks.flatten ++ tail

private theorem exists_nonadaptive_hybridPredict_query_polyTime {b k : ℕ → ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (exists_nonadaptive_hybridPredict_query b k)
      exists_nonadaptive_hybridPredict_inputEnc encBits := by
  have hℓ : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => z.1)
      exists_nonadaptive_hybridPredict_inputEnc encUnary :=
    ComputableInPolyTime.fst _ _
  have hy : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => z.2.1)
      exists_nonadaptive_hybridPredict_inputEnc encBits := by fun_prop
  have hpacked : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => z.2.2)
      exists_nonadaptive_hybridPredict_inputEnc encBits := by fun_prop
  have he : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => Cslib.Encoding.undelimit z.2.2)
      exists_nonadaptive_hybridPredict_inputEnc encBits :=
    ComputableInPolyTime.undelimit.comp hpacked
  have hadvice : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => Cslib.Encoding.dropDelimited z.2.2)
      exists_nonadaptive_hybridPredict_inputEnc encBits :=
    ComputableInPolyTime.dropDelimited.comp hpacked
  have hbz : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => b z.1)
      exists_nonadaptive_hybridPredict_inputEnc encUnary := hb.comp hℓ
  have hkz : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => k z.1)
      exists_nonadaptive_hybridPredict_inputEnc encUnary := hk.comp hℓ
  have exists_nonadaptive_hybridPredict_indexCert := exists_nonadaptive_hybridPredict_index_poly hk
  have hrows : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => (List.range (k z.1)).map fun j =>
        (List.range (b z.1)).map fun u =>
          if j = exists_nonadaptive_hybridPredict_index k z then z.2.1.getD u false
          else Cslib.Encoding.undelimit z.2.2 |>.getD (j * b z.1 + u) false)
      exists_nonadaptive_hybridPredict_inputEnc (encList (encList encBool)) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hkz)
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hbz.comp (ComputableInPolyTime.fst _ _)))
    fun_prop
  have hblocksFrame : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => (((List.range (k z.1)).map fun j =>
        (List.range (b z.1)).map fun u =>
          if j = exists_nonadaptive_hybridPredict_index k z then z.2.1.getD u false
          else Cslib.Encoding.undelimit z.2.2 |>.getD (j * b z.1 + u) false)).flatten)
      exists_nonadaptive_hybridPredict_inputEnc (encList encBool) :=
    ComputableInPolyTime.flatten encBool |>.comp hrows
  have hblocks : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => (((List.range (k z.1)).map fun j =>
        (List.range (b z.1)).map fun u =>
          if j = exists_nonadaptive_hybridPredict_index k z then z.2.1.getD u false
          else Cslib.Encoding.undelimit z.2.2 |>.getD (j * b z.1 + u) false)).flatten)
      exists_nonadaptive_hybridPredict_inputEnc encBits :=
    Turing.MultiTapeTM.bits_encList_polyTime encBool |>.2 |>.comp hblocksFrame
  have htailFrame : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => (List.range (k z.1)).map fun j =>
        if j < exists_nonadaptive_hybridPredict_index k z then
          (Cslib.Encoding.dropDelimited z.2.2).drop (k z.1 + 1) |>.getD j false
        else Cslib.Encoding.undelimit z.2.2 |>.getD (k z.1 * b z.1 + j) false)
      exists_nonadaptive_hybridPredict_inputEnc (encList encBool) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hkz)
    fun_prop
  have htail : ComputableInPolyTime
      (fun z : exists_nonadaptive_hybridPredict_Input => (List.range (k z.1)).map fun j =>
        if j < exists_nonadaptive_hybridPredict_index k z then
          (Cslib.Encoding.dropDelimited z.2.2).drop (k z.1 + 1) |>.getD j false
        else Cslib.Encoding.undelimit z.2.2 |>.getD (k z.1 * b z.1 + j) false)
      exists_nonadaptive_hybridPredict_inputEnc encBits :=
    Turing.MultiTapeTM.bits_encList_polyTime encBool |>.2 |>.comp htailFrame
  have hwhole := ComputableInPolyTime.bitsAppend hblocks htail
  -- the preceding construction is definitionally the queried word
  exact hwhole.of_enc_eq fun z => rfl


private theorem exists_nonadaptive_hybridPredict_countRange (n i : ℕ) (hi : i < n) :
    ((List.range n).map fun j => decide (j < i)).countP id = i := by
  simp only [List.countP_map, Function.comp_def]
  rw [List.countP_range_eq_card_filter]
  change (Finset.univ.filter fun j : Fin n => j.val < i).card = i
  let f : Fin i ↪ Fin n := ⟨fun j => ⟨j.val, lt_trans j.isLt hi⟩, fun x y h => by
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) h⟩
  have heq : (Finset.univ.filter fun j : Fin n => j.val < i) = Finset.univ.map f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change j.val < i ↔ ∃ x : Fin i, f x = j
    constructor
    · intro hj
      refine ⟨⟨j.val, hj⟩, ?_⟩
      apply Fin.ext
      rfl
    · rintro ⟨x, h⟩
      have hval : x.val = j.val := congrArg (fun z : Fin n => z.val) h
      simpa [hval] using x.isLt
  rw [heq]
  simp

private theorem exists_nonadaptive_hybridPredict_index_correct {k : ℕ → ℕ}
    (ℓ i : ℕ) (flip : Bool) (e a y : List Bool) (hi : i < k ℓ) :
    exists_nonadaptive_hybridPredict_index k
        (ℓ, y, encProd encBits encBits (e, hybridAdvice (k ℓ) i flip a)) = i := by
  unfold exists_nonadaptive_hybridPredict_index hybridAdvice
  simp only [dropDelimited_encProd_encBits]
  have hprefixLen :
      (List.ofFn fun j : Fin (k ℓ) => decide (j.val < i)).length = k ℓ := by simp
  have htake :
      (List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) ++ a).take (k ℓ) =
        List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) :=
    by simpa only [List.length_ofFn] using
      (List.take_left (l₁ := List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i))) (l₂ := a))
  have hidx :
      (List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i))).countP id = i := by
    have hmap : (List.range (k ℓ)).map (fun j => decide (j < i)) =
        List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) := List.map_range_eq_ofFn _ _
    rw [← hmap]
    exact exists_nonadaptive_hybridPredict_countRange (k ℓ) i hi
  simp only [List.drop_succ_cons, List.drop_zero, htake, hidx]

private theorem exists_nonadaptive_hybridPredict_query_correct {b k : ℕ → ℕ}
    (ℓ i : ℕ) (flip : Bool) (e a y : List Bool) (hi : i < k ℓ) :
    exists_nonadaptive_hybridPredict_query b k
        (ℓ, y, encProd encBits encBits (e, hybridAdvice (k ℓ) i flip a)) =
      (List.ofFn fun j : Fin (k ℓ) => List.ofFn fun u : Fin (b ℓ) =>
        if j.val = i then y.getD u.val false else e.getD (j.val * b ℓ + u.val) false).flatten ++
      List.ofFn (fun j : Fin (k ℓ) =>
        if j.val < i then a.getD j.val false else e.getD (k ℓ * b ℓ + j.val) false) := by
  unfold exists_nonadaptive_hybridPredict_query exists_nonadaptive_hybridPredict_index hybridAdvice
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  have hprefix :
      (List.ofFn fun j : Fin (k ℓ) => decide (j.val < i)).length = k ℓ := by simp
  have htake :
      (List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) ++ a).take (k ℓ) =
        List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) :=
    by simpa only [List.length_ofFn] using
      (List.take_left (l₁ := List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i))) (l₂ := a))
  have hdrop :
      (List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) ++ a).drop (k ℓ) = a :=
    by simpa only [List.length_ofFn] using
      (List.drop_left (l₁ := List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i))) (l₂ := a))
  have hidx :
      (List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i))).countP id = i := by
    have hmap : (List.range (k ℓ)).map (fun j => decide (j < i)) =
        List.ofFn (fun j : Fin (k ℓ) => decide (j.val < i)) :=
      List.map_range_eq_ofFn _ _
    rw [← hmap]
    exact exists_nonadaptive_hybridPredict_countRange (k ℓ) i hi
  simp only [List.drop_succ_cons, List.drop_zero, htake, hdrop, hidx]
  simp only [List.map_range_eq_ofFn]


/-- The hybrid predictor is a nonadaptive procedure with one query: for block widths `b ℓ` and
numbers of blocks `k ℓ` computable in polynomial time in unary, one procedure computes
`hybridPredict` on `(ℓ, (y, key))` for every key made of a word `e` and the advice word of a
position `i < k ℓ`, a sign and any advice bits. -/
theorem exists_nonadaptive_hybridPredict {b k : ℕ → ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBool,
      ∀ (D : Set (List Bool)) (ℓ i : ℕ) (flip : Bool) (e a y : List Bool), i < k ℓ →
        P.run D (ℓ, y, encProd encBits encBits (e, hybridAdvice (k ℓ) i flip a)) =
          hybridPredict D (b ℓ) (k ℓ) i flip e a y := by
  classical
  let query : exists_nonadaptive_hybridPredict_Input × ℕ → List Bool := fun p =>
    exists_nonadaptive_hybridPredict_query b k p.1
  let combine : exists_nonadaptive_hybridPredict_Input × List Bool → Bool := fun p =>
    let z := p.1
    let e := Cslib.Encoding.undelimit z.2.2
    let advice := Cslib.Encoding.dropDelimited z.2.2
    (e.getD (k z.1 * b z.1 + exists_nonadaptive_hybridPredict_index k z) false ^^
      !(p.2.getD 0 false)) ^^ advice.getD 0 false
  let P : NonadaptiveProc exists_nonadaptive_hybridPredict_inputEnc encBool := {
    count := fun _ => 1
    query := query
    combine := combine
    count_polyTime := by fun_prop
    query_polyTime := by
      exact (exists_nonadaptive_hybridPredict_query_polyTime hb hk).comp
        (ComputableInPolyTime.fst exists_nonadaptive_hybridPredict_inputEnc encUnary)
    combine_polyTime := by
      have hbz : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => b z.1)
          exists_nonadaptive_hybridPredict_inputEnc encUnary :=
        hb.comp (ComputableInPolyTime.fst _ _)
      have hkz : ComputableInPolyTime (fun z : exists_nonadaptive_hybridPredict_Input => k z.1)
          exists_nonadaptive_hybridPredict_inputEnc encUnary :=
        hk.comp (ComputableInPolyTime.fst _ _)
      have hidx := exists_nonadaptive_hybridPredict_index_poly hk
      change ComputableInPolyTime combine
        (encProd exists_nonadaptive_hybridPredict_inputEnc encBits) encBool
      fun_prop
  }
  refine ⟨P, ?_⟩
  intro D ℓ i flip e a y hi
  have hquery := exists_nonadaptive_hybridPredict_query_correct (b := b) (k := k) ℓ i flip e a y hi
  have hanswer :
      truthTableAnswers (P.query ⁻¹' D) P.count
          (ℓ, y, encProd encBits encBits (e, hybridAdvice (k ℓ) i flip a)) =
        [decide
          (query ((ℓ, y, encProd encBits encBits (e, hybridAdvice (k ℓ) i flip a)), 0) ∈ D)] := by
    simp only [truthTableAnswers, encProd_apply, encBits_apply, Fin.val_eq_zero,
      Set.mem_preimage, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, P, query]
    rfl
  rw [NonadaptiveProc.run, hanswer]
  simp only [P, combine, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    List.getD_cons_zero, query]
  rw [exists_nonadaptive_hybridPredict_index_correct (k := k) ℓ i flip e a y hi]
  simp only [hquery]
  simp only [hybridAdvice, List.getD_cons_zero]
  rfl

/-- Hybrid word with the seed in its first `k * b` bits and a tail whose first `j` bits are
computed from the seed blocks and whose remaining bits come from the random tail of `e`. -/
private def exists_card_hybridPredict_ge_hybridWord (b k : ℕ)
    (bit : List Bool → Bool) (j : ℕ) (e : BitString (k * b + k)) : List Bool :=
  List.ofFn (fun u : Fin (k * b) => e ⟨u.val, by omega⟩) ++
    List.ofFn (fun r : Fin k =>
      if r.val < j then
        bit (List.ofFn fun u : Fin b => e ⟨r.val * b + u.val, by
          have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
          have hblock : r.val * b + b ≤ k * b := by
            simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
          have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
          omega⟩)
      else e ⟨k * b + r.val, by omega⟩)

/-- Fraction of uniform `e : BitString (k * b + k)` whose `j`-th hybrid word is accepted by `D`. -/
private noncomputable def exists_card_hybridPredict_ge_hybridProb (D : Set (List Bool))
    (b k : ℕ) (bit : List Bool → Bool) (j : ℕ) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun e : BitString (k * b + k) =>
      exists_card_hybridPredict_ge_hybridWord b k bit j e ∈ D).card : ℝ) /
      2 ^ (k * b + k)

private theorem hybridWord_zero_append
    (b k : ℕ) (bit : List Bool → Bool) (s : BitString (k * b)) (t : BitString k) :
    exists_card_hybridPredict_ge_hybridWord b k bit 0 (Fin.append s t) =
      List.ofFn (Fin.append s t) := by
  unfold exists_card_hybridPredict_ge_hybridWord
  have hprefix :
      (fun u : Fin (k * b) => Fin.append s t ⟨u.val, by omega⟩) = s := by
    funext u
    have hu : (⟨u.val, by omega⟩ : Fin (k * b + k)) = Fin.castAdd k u := by
      apply Fin.ext
      rfl
    rw [hu, Fin.append_left]
  have htail :
      (fun r : Fin k => Fin.append s t ⟨k * b + r.val, by omega⟩) = t := by
    funext r
    have hr : (⟨k * b + r.val, by omega⟩ : Fin (k * b + k)) = Fin.natAdd (k * b) r := by
      apply Fin.ext
      rfl
    rw [hr, Fin.append_right]
  simp [hprefix, htail, List.ofFn_fin_append]

private theorem hybridWord_last_append
    (b k : ℕ) (bit : List Bool → Bool) (s : BitString (k * b)) (t : BitString k) :
    exists_card_hybridPredict_ge_hybridWord b k bit k (Fin.append s t) =
      blockGenerator b k bit (List.ofFn s) := by
  unfold exists_card_hybridPredict_ge_hybridWord blockGenerator
  have hprefix :
      (fun u : Fin (k * b) => Fin.append s t ⟨u.val, by omega⟩) = s := by
    funext u
    have hu : (⟨u.val, by omega⟩ : Fin (k * b + k)) = Fin.castAdd k u := by
      apply Fin.ext
      rfl
    rw [hu, Fin.append_left]
  have hblock (r : Fin k) (u : Fin b) :
      Fin.append s t ⟨r.val * b + u.val, by
        have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
        have hblock : r.val * b + b ≤ k * b := by
          simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
        have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
        omega⟩ = s ⟨r.val * b + u.val, by
          have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
          have hblock : r.val * b + b ≤ k * b := by
            simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
          have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
          omega⟩ := by
    have hidx : r.val * b + u.val < k * b := by
      have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
      have hblock : r.val * b + b ≤ k * b := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
      have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
      omega
    have hi :
        (⟨r.val * b + u.val, by
          have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
          have hblock : r.val * b + b ≤ k * b := by
            simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
          have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
          omega⟩ : Fin (k * b + k)) =
          Fin.castAdd k ⟨r.val * b + u.val, hidx⟩ := by
      apply Fin.ext
      rfl
    rw [hi, Fin.append_left]
  rw [hprefix]
  have htail :
      (fun r : Fin k => if r.val < k then
        bit (List.ofFn fun u : Fin b => Fin.append s t ⟨r.val * b + u.val, by
          have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
          have hblock : r.val * b + b ≤ k * b := by
            simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
          have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
          omega⟩)
      else Fin.append s t ⟨k * b + r.val, by omega⟩) =
      (fun r : Fin k => bit (List.ofFn fun u : Fin b =>
        (List.ofFn s).getD (r.val * b + u.val) false)) := by
    funext r
    simp only [ite_eq_left r.isLt]
    congr 1
    apply congrArg List.ofFn
    funext u
    have hidx : r.val * b + u.val < k * b := by
      have hb : 0 < b := Nat.zero_lt_of_lt u.isLt
      have hblock' : r.val * b + b ≤ k * b := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
      have hwithin := Nat.add_lt_add_left u.isLt (r.val * b)
      omega
    rw [hblock r u]
    exact (List.getD_ofFn_of_lt s hidx false).symm
  rw [htail]
  have hseed :
      List.ofFn (fun i : Fin (k * b) => (List.ofFn s).getD i false) = List.ofFn s := by
    congr 1
    funext i
    exact List.getD_ofFn s i false
  rw [hseed]

open Classical in
/-- The `0`-th hybrid is a uniform string. -/
private theorem hybridProb_zero_eq (D : Set (List Bool)) {b k : ℕ} (bit : List Bool → Bool) :
    exists_card_hybridPredict_ge_hybridProb D b k bit 0 =
      ((Finset.univ.filter fun y : BitString (k * b + k) => List.ofFn y ∈ D).card : ℝ) /
        2 ^ (k * b + k) := by
  classical
  let d := k * b
  have hzeroCard :
      (Finset.univ.filter fun e : BitString (d + k) =>
        exists_card_hybridPredict_ge_hybridWord b k bit 0 e ∈ D).card =
      (Finset.univ.filter fun y : BitString (d + k) => List.ofFn y ∈ D).card := by
    calc
      _ = (Finset.univ.filter fun p : BitString d × BitString k =>
          exists_card_hybridPredict_ge_hybridWord b k bit 0 (Fin.append p.1 p.2) ∈ D).card := by
        symm
        apply Finset.card_equiv (Fin.appendEquiv d k)
        intro p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [Fin.appendEquiv]
      _ = _ := by
        apply Finset.card_equiv (Fin.appendEquiv d k)
        intro p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hybridWord_zero_append]
        simp [Fin.appendEquiv]
  unfold exists_card_hybridPredict_ge_hybridProb
  rw [hzeroCard]

open Classical in
/-- The `k`-th hybrid is a generator output. -/
private theorem hybridProb_last_eq (D : Set (List Bool)) {b k : ℕ} (bit : List Bool → Bool) :
    exists_card_hybridPredict_ge_hybridProb D b k bit k =
      ((Finset.univ.filter fun z : BitString (k * b) =>
        blockGenerator b k bit (List.ofFn z) ∈ D).card : ℝ) / 2 ^ (k * b) := by
  classical
  let d := k * b
  have hlastWord (s : BitString d) (t : BitString k) :
      exists_card_hybridPredict_ge_hybridWord b k bit k (Fin.append s t) =
        blockGenerator b k bit (List.ofFn s) := by
    simpa [d] using hybridWord_last_append b k bit s t
  have hcount :
      (Finset.univ.filter fun e : BitString (d + k) =>
        exists_card_hybridPredict_ge_hybridWord b k bit k e ∈ D).card =
        (Finset.univ.filter fun z : BitString d => blockGenerator b k bit (List.ofFn z) ∈ D).card *
          2 ^ k := by
    calc
      _ = (Finset.univ.filter fun p : BitString d × BitString k =>
          blockGenerator b k bit (List.ofFn p.1) ∈ D).card := by
        apply Finset.card_equiv (Fin.appendEquiv d k).symm
        intro e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        let p := (Fin.appendEquiv d k).symm e
        change exists_card_hybridPredict_ge_hybridWord b k bit k e ∈ D ↔
          blockGenerator b k bit (List.ofFn p.1) ∈ D
        have happend : Fin.append p.1 p.2 = e := by
          simpa [p, Fin.appendEquiv] using (Fin.appendEquiv d k).apply_symm_apply e
        rw [← happend, hlastWord]
      _ = _ := by
        have hset :
            (Finset.univ.filter fun p : BitString d × BitString k =>
              blockGenerator b k bit (List.ofFn p.1) ∈ D) =
            (Finset.univ.filter fun z : BitString d =>
              blockGenerator b k bit (List.ofFn z) ∈ D) ×ˢ Finset.univ := by
          ext ⟨z, t⟩
          simp
        rw [hset, Finset.card_product]
        change (Finset.univ.filter fun z : BitString d =>
          blockGenerator b k bit (List.ofFn z) ∈ D).card *
            Fintype.card (BitString k) = _
        rw [Cslib.BitString.card]
  unfold exists_card_hybridPredict_ge_hybridProb
  rw [hcount]
  change ((Finset.univ.filter fun z : BitString d =>
    blockGenerator b k bit (List.ofFn z) ∈ D).card * 2 ^ k : ℕ) / (2 : ℝ) ^ (d + k) =
    ((Finset.univ.filter fun z : BitString d =>
      blockGenerator b k bit (List.ofFn z) ∈ D).card : ℝ) / 2 ^ d
  norm_cast
  rw [pow_add]
  field_simp
  push_cast
  ring

open Classical in
/-- `hybridProb ... j` is the acceptance fraction of the words formed by taking uniform
`e : BitString (k * b + k)`, retaining its first `k * b` seed bits, and replacing the first `j`
tail bits with `bit` of the corresponding seed blocks. Its endpoint hybrids are uniform strings
and generator outputs, so distinguishing them gives an endpoint gap of at least `1 / 2`. -/
private theorem one_half_le_abs_hybridProb_sub (D : Set (List Bool))
    {b k : ℕ} (bit : List Bool → Bool)
    (hD : Distinguishes D (k * b) k (blockGenerator b k bit)) :
    1 / 2 ≤ |exists_card_hybridPredict_ge_hybridProb D b k bit 0 -
      exists_card_hybridPredict_ge_hybridProb D b k bit k| := by
  classical
  have hdist :
      (1 / 2 : ℝ) ≤
        |((Finset.univ.filter fun z : BitString (k * b) =>
            blockGenerator b k bit (List.ofFn z) ∈ D).card : ℝ) / 2 ^ (k * b) -
          ((Finset.univ.filter fun y : BitString (k * b + k) => List.ofFn y ∈ D).card : ℝ) /
            2 ^ (k * b + k)| := hD
  rw [hybridProb_zero_eq, hybridProb_last_eq]
  simpa [abs_sub_comm] using hdist

open Classical in
private def hybridBlock
    {b k : ℕ} (i : Fin k) (e : BitString (k * b + k)) : BitString b :=
  fun u => e ⟨i.val * b + u.val, by
    have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
    have hblock := Nat.mul_le_mul_right b hi'
    have hblock' : i.val * b + b ≤ k * b := by
      simpa [Nat.succ_mul] using hblock
    omega⟩

private def replaceBlock
    {b k : ℕ} (i : Fin k) (e : BitString (k * b + k)) (y : BitString b) :
    BitString (k * b + k) :=
  fun x => if h : i.val * b ≤ x.val ∧ x.val < i.val * b + b then
    y ⟨x.val - i.val * b, by omega⟩ else e x

private theorem replaceBlock_apply_block
    {b k : ℕ} (i : Fin k) (e : BitString (k * b + k)) (y : BitString b) (u : Fin b) :
    replaceBlock i e y
      ⟨i.val * b + u.val, by
        have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
        have hblock := Nat.mul_le_mul_right b hi'
        have hblock' : i.val * b + b ≤ k * b := by
          simpa [Nat.succ_mul] using hblock
        omega⟩ = y u := by
  have hblock : i.val * b ≤ i.val * b + u.val ∧ i.val * b + u.val < i.val * b + b := by
    omega
  simp only [replaceBlock,
    dite_eq_left hblock]
  congr 1
  apply Fin.ext
  simp

private theorem hybridBlock_replaceBlock
    {b k : ℕ} (i : Fin k) (e : BitString (k * b + k)) (y : BitString b) :
    hybridBlock i
      (replaceBlock i e y) = y := by
  funext u
  exact replaceBlock_apply_block i e y u

private theorem replaceBlock_replaceBlock_hybridBlock
    {b k : ℕ} (i : Fin k) (e : BitString (k * b + k)) (y : BitString b) :
    replaceBlock i
      (replaceBlock i e y)
      (hybridBlock i e) = e := by
  funext x
  by_cases hx : i.val * b ≤ x.val ∧ x.val < i.val * b + b
  · let u : Fin b := ⟨x.val - i.val * b, by omega⟩
    have hidx :
        (⟨i.val * b + u.val, by
          have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
          have hblock := Nat.mul_le_mul_right b hi'
          have hblock' : i.val * b + b ≤ k * b := by
            simpa [Nat.succ_mul] using hblock
          omega⟩ : Fin (k * b + k)) = x := by
      apply Fin.ext
      simp only [u]
      omega
    calc
      replaceBlock i
          (replaceBlock i e y)
          (hybridBlock i e) x =
          replaceBlock i
            (replaceBlock i e y)
            (hybridBlock i e)
            ⟨i.val * b + u.val, by
              have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
              have hblock := Nat.mul_le_mul_right b hi'
              have hblock' : i.val * b + b ≤ k * b := by
                simpa [Nat.succ_mul] using hblock
              omega⟩ := by rw [hidx]
      _ = hybridBlock i e u :=
        replaceBlock_apply_block i
          (replaceBlock i e y)
          (hybridBlock i e) u
      _ = e x := by
        change e ⟨i.val * b + u.val, _⟩ = e x
        rw [hidx]
  · simp [replaceBlock, hx]

private def hybridBlockEquiv
    (b k : ℕ) (i : Fin k) :
    (BitString (k * b + k) × BitString b) ≃ (BitString (k * b + k) × BitString b) where
  toFun p :=
    (replaceBlock i p.1 p.2,
      hybridBlock i p.1)
  invFun p :=
    (replaceBlock i p.1 p.2,
      hybridBlock i p.1)
  left_inv p := by
    rcases p with ⟨e, y⟩
    change (replaceBlock i
        (replaceBlock i e y)
        (hybridBlock i e),
      hybridBlock i
        (replaceBlock i e y)) = (e, y)
    rw [replaceBlock_replaceBlock_hybridBlock,
      hybridBlock_replaceBlock]
  right_inv p := by
    rcases p with ⟨e, y⟩
    change (replaceBlock i
        (replaceBlock i e y)
        (hybridBlock i e),
      hybridBlock i
        (replaceBlock i e y)) = (e, y)
    rw [replaceBlock_replaceBlock_hybridBlock,
      hybridBlock_replaceBlock]

open Classical in
/-- After replacing block `i` by `y`, the predictor's answer is the tail-bit test using the
corresponding hybrid word. -/
private theorem hybridPredict_eq_xor_replaceBlock
    (D : Set (List Bool)) {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (flip : Bool)
    (e : BitString (k * b + k)) (y : BitString b) :
    hybridPredict D b k i.val flip (List.ofFn e)
        ((blockGenerator b k bit (List.ofFn e)).drop (k * b)) (List.ofFn y) =
      (((replaceBlock i e y)
          ⟨k * b + i.val, by omega⟩ ^^
        !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val
          (replaceBlock i e y) ∈ D))
          ^^ flip) := by
  classical
  let e' := replaceBlock i e y
  have hblockIdx (r : Fin k) (u : Fin b) : r.val * b + u.val < k * b := by
    have hblock : r.val * b + b ≤ k * b := by
      simpa [Nat.succ_mul] using
        Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
    omega
  have hfullIdx (r : Fin k) (u : Fin b) :
      r.val * b + u.val < k * b + k := by
    have hs := hblockIdx r u
    omega
  have hreplaceBlock (r : Fin k) (u : Fin b) :
      e' ⟨r.val * b + u.val, hfullIdx r u⟩ =
        (if r = i then y u else e ⟨r.val * b + u.val, hfullIdx r u⟩) := by
    change replaceBlock
        i e y ⟨r.val * b + u.val, hfullIdx r u⟩ = _
    by_cases hri : r.val = i.val
    · have hri' : r = i := Fin.ext hri
      subst r
      have hsegment : i.val * b ≤ i.val * b + u.val ∧
          i.val * b + u.val < i.val * b + b := by omega
      simp only [replaceBlock,
        dite_eq_left hsegment, ite_eq_left]
      congr 1
      apply Fin.ext
      simp
    · have hsegment : ¬ (i.val * b ≤ r.val * b + u.val ∧
          r.val * b + u.val < i.val * b + b) := by
        intro hs
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · have hmul := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
          have hmul' : r.val * b + b ≤ i.val * b := by
            simpa [Nat.succ_mul] using hmul
          omega
        · have hmul := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hgt)
          have hmul' : i.val * b + b ≤ r.val * b := by
            simpa [Nat.succ_mul] using hmul
          omega
      have hri' : r ≠ i := by
        intro h
        exact hri (congrArg Fin.val h)
      simp only [replaceBlock,
        dite_eq_right hsegment, ite_eq_right hri']
  have hblockBits :
      List.ofFn (fun r : Fin k => bit (List.ofFn fun u : Fin b =>
        (List.ofFn e).getD (r.val * b + u.val) false)) =
      List.ofFn (fun r : Fin k => bit (List.ofFn fun u : Fin b =>
        e ⟨r.val * b + u.val, hfullIdx r u⟩)) := by
    apply congrArg List.ofFn
    funext r
    apply congrArg bit
    apply List.ofFn_inj.2
    funext u
    exact List.getD_ofFn_of_lt e (hfullIdx r u) false
  have hadvice :
      (blockGenerator b k bit (List.ofFn e)).drop (k * b) =
        List.ofFn (fun r : Fin k => bit (List.ofFn fun u : Fin b =>
          e ⟨r.val * b + u.val, hfullIdx r u⟩)) := by
    unfold blockGenerator
    have hdrop :
        (List.ofFn (fun x : Fin (k * b) => (List.ofFn e).getD x false) ++
          List.ofFn (fun r : Fin k => bit (List.ofFn fun u : Fin b =>
            (List.ofFn e).getD (r.val * b + u.val) false))).drop (k * b) =
          List.ofFn (fun r : Fin k => bit (List.ofFn fun u : Fin b =>
            (List.ofFn e).getD (r.val * b + u.val) false)) := by
      simp
    rw [hdrop, hblockBits]
  have hprefix :
      (List.ofFn (fun r : Fin k => List.ofFn (fun u : Fin b =>
        if r.val = i.val then (List.ofFn y).getD u.val false
        else (List.ofFn e).getD (r.val * b + u.val) false))).flatten =
      List.ofFn (fun x : Fin (k * b) => e' ⟨x.val, by omega⟩) := by
    rw [List.ofFn_mul (m := k) (n := b)
      (f := fun x : Fin (k * b) => e' ⟨x.val, by omega⟩)]
    apply congrArg List.flatten
    apply List.ofFn_inj.2
    funext r
    apply List.ofFn_inj.2
    funext u
    have hy := List.getD_ofFn_of_lt y u.isLt false
    have he := List.getD_ofFn_of_lt e (hfullIdx r u) false
    rw [hy, he]
    by_cases hri : r.val = i.val
    · have hri' : r = i := Fin.ext hri
      simpa [hri, hri'] using (hreplaceBlock r u).symm
    · have hri' : r ≠ i := by
        intro h
        exact hri (congrArg Fin.val h)
      simpa [hri, hri'] using (hreplaceBlock r u).symm
  have htailCoord (r : Fin k) :
      e' ⟨k * b + r.val, by omega⟩ = e ⟨k * b + r.val, by omega⟩ := by
    have hblock : i.val * b + b ≤ k * b := by
      simpa [Nat.succ_mul] using
        Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
    have hsegment : ¬ (i.val * b ≤ k * b + r.val ∧
        k * b + r.val < i.val * b + b) := by omega
    change replaceBlock
      i e y ⟨k * b + r.val, by omega⟩ = _
    simp [replaceBlock,
      hsegment]
  have htail :
      List.ofFn (fun r : Fin k =>
        if r.val < i.val then
          (List.ofFn (fun j : Fin k => bit (List.ofFn fun u : Fin b =>
            e ⟨j.val * b + u.val, hfullIdx j u⟩))).getD r.val false
        else (List.ofFn e).getD (k * b + r.val) false) =
      List.ofFn (fun r : Fin k =>
        if r.val < i.val then
          bit (List.ofFn fun u : Fin b => e' ⟨r.val * b + u.val, hfullIdx r u⟩)
        else e' ⟨k * b + r.val, by omega⟩) := by
    congr 1
    funext r
    by_cases hr : r.val < i.val
    · have hri : r.val ≠ i.val := by omega
      have hblockEq :
          List.ofFn (fun u : Fin b => e' ⟨r.val * b + u.val, hfullIdx r u⟩) =
            List.ofFn (fun u : Fin b => e ⟨r.val * b + u.val, hfullIdx r u⟩) := by
        apply List.ofFn_inj.2
        funext u
        have hri' : r ≠ i := by
          intro h
          exact hri (congrArg Fin.val h)
        simpa [hri'] using (hreplaceBlock r u)
      simp only [ite_eq_left hr, List.getD_ofFn_of_lt _ r.isLt false]
      rw [hblockEq]
    · rw [ite_eq_right hr, ite_eq_right hr]
      rw [List.getD_ofFn_of_lt e (by omega) false]
      exact (htailCoord r).symm
  have hquery :
      (List.ofFn (fun r : Fin k => List.ofFn (fun u : Fin b =>
        if r.val = i.val then (List.ofFn y).getD u.val false
        else (List.ofFn e).getD (r.val * b + u.val) false))).flatten ++
        List.ofFn (fun r : Fin k =>
          if r.val < i.val then
            ((blockGenerator b k bit (List.ofFn e)).drop (k * b)).getD r.val false
          else (List.ofFn e).getD (k * b + r.val) false) =
      exists_card_hybridPredict_ge_hybridWord b k bit i.val e' := by
    unfold exists_card_hybridPredict_ge_hybridWord
    rw [hprefix, hadvice, htail]
  have hpred :
      (List.ofFn e).getD (k * b + i.val) false = e' ⟨k * b + i.val, by omega⟩ := by
    rw [List.getD_ofFn_of_lt e (by omega) false]
    exact (htailCoord i).symm
  unfold hybridPredict
  rw [hquery, hpred]

open Classical in
/-- Replacing the selected seed block by `y` makes the original block an independent coordinate,
so every resulting hybrid input has exactly `2 ^ b` preimages. -/
private theorem card_hybridPredict_agree_eq_two_pow_mul
    (D : Set (List Bool)) {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (flip : Bool) :
    ((Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
      hybridPredict D b k i.val flip (List.ofFn p.1)
          ((blockGenerator b k bit (List.ofFn p.1)).drop (k * b)) (List.ofFn p.2) =
        bit (List.ofFn p.2)).card : ℝ) =
      (2 ^ b : ℝ) *
        ((Finset.univ.filter fun e : BitString (k * b + k) =>
          ((e ⟨k * b + i.val, by omega⟩ ^^
              !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ flip) =
            bit (List.ofFn fun u : Fin b => e ⟨i.val * b + u.val, by
              have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
              have hblock := Nat.mul_le_mul_right b hi'
              have hblock' : i.val * b + b ≤ k * b := by
                simpa [Nat.succ_mul] using hblock
              omega⟩)).card : ℝ) := by
  classical
  let Good : BitString (k * b + k) → Prop := fun e =>
    (((e ⟨k * b + i.val, by omega⟩ ^^
        !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ flip) =
      bit (List.ofFn fun u : Fin b => e ⟨i.val * b + u.val, by
        have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
        have hblock := Nat.mul_le_mul_right b hi'
        have hblock' : i.val * b + b ≤ k * b := by
          simpa [Nat.succ_mul] using hblock
        omega⟩))
  have hpred (e : BitString (k * b + k)) (y : BitString b) :
      (hybridPredict D b k i.val flip (List.ofFn e)
          ((blockGenerator b k bit (List.ofFn e)).drop (k * b)) (List.ofFn y) =
        bit (List.ofFn y)) ↔
      Good (replaceBlock i e y) := by
    dsimp only [Good]
    rw [hybridPredict_eq_xor_replaceBlock]
    have hbit :
        bit (List.ofFn fun u : Fin b =>
          replaceBlock i e y
            ⟨i.val * b + u.val, by
              have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
              have hblock := Nat.mul_le_mul_right b hi'
              have hblock' : i.val * b + b ≤ k * b := by
                simpa [Nat.succ_mul] using hblock
              omega⟩) = bit (List.ofFn y) := by
      apply congrArg bit
      apply List.ofFn_inj.2
      funext u
      simp [replaceBlock]
    rw [hbit]
  have hcount :
      (Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
        hybridPredict D b k i.val flip (List.ofFn p.1)
            ((blockGenerator b k bit (List.ofFn p.1)).drop (k * b)) (List.ofFn p.2) =
          bit (List.ofFn p.2)).card =
      (Finset.univ.filter fun p : BitString (k * b + k) × BitString b => Good p.1).card := by
    refine Finset.card_equiv
      (hybridBlockEquiv b k i) ?_
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpred p.1 p.2
  have hproduct :
      (Finset.univ.filter fun p : BitString (k * b + k) × BitString b => Good p.1) =
        (Finset.univ.filter Good) ×ˢ (Finset.univ : Finset (BitString b)) := by
    ext ⟨e, y⟩
    simp [Finset.mem_filter, Finset.mem_univ, Finset.mem_product]
  rw [hcount, hproduct, Finset.card_product]
  simp [Good, Finset.card_univ]
  ring

open Classical in
/-- Counting core of the pairing argument: an involution `σ` swapping `R` and `¬R`, preserving `X`,
with `X = Y` on `R`. -/
private theorem card_filter_pairing_of_involutive
    {α : Type} [Fintype α] (σ : α → α) (hσ : Function.Involutive σ)
    (R X Y : α → Prop) (hR : ∀ e, R (σ e) ↔ ¬ R e) (hX : ∀ e, X (σ e) ↔ X e)
    (hXY : ∀ e, R e → (X e ↔ Y e)) :
    2 * (Finset.univ.filter fun e => (R e ∧ X e) ∨ (¬ R e ∧ ¬ Y e)).card +
      2 * (Finset.univ.filter Y).card =
      Fintype.card α + 2 * (Finset.univ.filter X).card := by
  have hc : ∀ (P Q : α → Prop) [DecidablePred P] [DecidablePred Q], (∀ e, P e ↔ Q e) →
      (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    intro P Q _ _ h
    congr 1
    ext e
    simp [h e]
  have split : ∀ (Q T : α → Prop) [DecidablePred Q] [DecidablePred T],
      (Finset.univ.filter Q).card =
      (Finset.univ.filter fun e => Q e ∧ T e).card +
        (Finset.univ.filter fun e => Q e ∧ ¬ T e).card := by
    intro Q T _ _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_filter]
      intro e _ h1 h2
      exact h2.2 h1.2
  have swap : ∀ (T : α → Prop) [DecidablePred T], (∀ e, T (σ e) ↔ T e) →
      (Finset.univ.filter fun e => R e ∧ T e).card =
        (Finset.univ.filter fun e => ¬ R e ∧ T e).card := by
    intro T _ hT
    apply Finset.card_bij' (fun e _ => σ e) (fun e _ => σ e)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨fun h => ((hR e).1 h) he.1, (hT e).2 he.2⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨(hR e).2 he.1, (hT e).2 he.2⟩
    · intro e _
      exact hσ e
    · intro e _
      exact hσ e
  have h1 : (Finset.univ.filter fun e => R e ∧ True).card =
      (Finset.univ.filter fun e => ¬ R e ∧ True).card := by
    convert swap (fun _ => True) (fun _ => Iff.rfl)
  have h2 := swap X hX
  have f1 := split (fun e => (R e ∧ X e) ∨ (¬ R e ∧ ¬ Y e)) R
  have e1 : (Finset.univ.filter fun e => ((R e ∧ X e) ∨ (¬ R e ∧ ¬ Y e)) ∧ R e).card =
      (Finset.univ.filter fun e => R e ∧ X e).card :=
    hc _ _ fun e => by tauto
  have e2 : (Finset.univ.filter fun e => ((R e ∧ X e) ∨ (¬ R e ∧ ¬ Y e)) ∧ ¬ R e).card =
      (Finset.univ.filter fun e => ¬ R e ∧ ¬ Y e).card :=
    hc _ _ fun e => by tauto
  have f2 := split (fun e => ¬ R e) Y
  have f3 := split Y R
  have e3 : (Finset.univ.filter fun e => Y e ∧ R e).card =
      (Finset.univ.filter fun e => R e ∧ X e).card :=
    hc _ _ fun e => by
      by_cases hRe : R e
      · have := hXY e hRe; tauto
      · tauto
  have e3' : (Finset.univ.filter fun e => Y e ∧ ¬ R e).card =
      (Finset.univ.filter fun e => ¬ R e ∧ Y e).card := hc _ _ fun e => by tauto
  have f4 := split X R
  have e4 : (Finset.univ.filter fun e => X e ∧ R e).card =
      (Finset.univ.filter fun e => R e ∧ X e).card := hc _ _ fun e => by tauto
  have e4' : (Finset.univ.filter fun e => X e ∧ ¬ R e).card =
      (Finset.univ.filter fun e => ¬ R e ∧ X e).card := hc _ _ fun e => by tauto
  have f5 : (Finset.univ.filter fun e => R e).card +
      (Finset.univ.filter fun e => ¬ R e).card = Fintype.card α := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) R
    simpa using this
  have e6 : (Finset.univ.filter fun e => R e ∧ True).card =
      (Finset.univ.filter fun e => R e).card := hc _ _ fun e => by tauto
  have e7 : (Finset.univ.filter fun e => ¬ R e ∧ True).card =
      (Finset.univ.filter fun e => ¬ R e).card := hc _ _ fun e => by tauto
  omega

/-- The seed block `i` of a hybrid input. -/
private def seedBlockBit
    {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (e : BitString (k * b + k)) : Bool :=
  bit (List.ofFn fun u : Fin b => e ⟨i.val * b + u.val, by
    have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
    have hblock := Nat.mul_le_mul_right b hi'
    have hblock' : i.val * b + b ≤ k * b := by
      simpa [Nat.succ_mul] using hblock
    omega⟩)

/-- Flip the tail bit `i`. -/
private def flipTailBit
    (b k : ℕ) (i : Fin k) (e : BitString (k * b + k)) : BitString (k * b + k) :=
  Function.update e ⟨k * b + i.val, by omega⟩ (!e ⟨k * b + i.val, by omega⟩)

private theorem flipTailBit_of_ne
    (b k : ℕ) (i : Fin k) (e : BitString (k * b + k)) (x : Fin (k * b + k))
    (hx : x.val ≠ k * b + i.val) :
    flipTailBit b k i e x = e x := by
  unfold flipTailBit
  exact Function.update_of_ne (fun h => hx (by rw [h])) _ _

private theorem flipTailBit_apply_tail
    (b k : ℕ) (i : Fin k) (e : BitString (k * b + k)) :
    flipTailBit b k i e
        ⟨k * b + i.val, by omega⟩ = !e ⟨k * b + i.val, by omega⟩ := by
  unfold flipTailBit
  simp

private theorem involutive_flipTailBit
    (b k : ℕ) (i : Fin k) :
    Function.Involutive
      (flipTailBit b k i) := by
  intro e
  funext x
  by_cases hx : x.val = k * b + i.val
  · have hx' : x = ⟨k * b + i.val, by omega⟩ := Fin.ext hx
    rw [hx']
    simp [flipTailBit_apply_tail]
  · rw [flipTailBit_of_ne b k i _ x hx,
      flipTailBit_of_ne b k i e x hx]

private theorem seedBlockBit_flipTailBit
    {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (e : BitString (k * b + k)) :
    seedBlockBit bit i
        (flipTailBit b k i e) =
      seedBlockBit bit i e := by
  unfold seedBlockBit
  congr 2
  funext u
  apply flipTailBit_of_ne
  have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
  have hblock := Nat.mul_le_mul_right b hi'
  have hblock' : i.val * b + b ≤ k * b := by
    simpa [Nat.succ_mul] using hblock
  have := u.isLt
  simp only
  omega

private theorem hybridWord_succ_flipTailBit
    {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (e : BitString (k * b + k)) :
    exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1)
        (flipTailBit b k i e) =
      exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e := by
  unfold exists_card_hybridPredict_ge_hybridWord
  congr 1
  · congr 1
    funext u
    apply flipTailBit_of_ne
    have := u.isLt
    simp only
    omega
  · congr 1
    funext r
    by_cases hr : r.val < i.val + 1
    · simp only [hr, ite_true]
      congr 2
      funext u
      apply flipTailBit_of_ne
      have hr' : r.val + 1 ≤ k := Nat.succ_le_of_lt r.isLt
      have hblock := Nat.mul_le_mul_right b hr'
      have hblock' : r.val * b + b ≤ k * b := by
        simpa [Nat.succ_mul] using hblock
      have := u.isLt
      simp only
      omega
    · simp only [hr, ite_false]
      apply flipTailBit_of_ne
      simp only
      omega

private theorem hybridWord_eq_succ_of_tail_eq
    {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (e : BitString (k * b + k))
    (h : e ⟨k * b + i.val, by omega⟩ =
      seedBlockBit bit i e) :
    exists_card_hybridPredict_ge_hybridWord b k bit i.val e =
      exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e := by
  unfold exists_card_hybridPredict_ge_hybridWord
  congr 2
  funext r
  by_cases hr : r.val = i.val
  · have hri : r = i := Fin.ext hr
    subst hri
    simp only [lt_irrefl, ite_false, Nat.lt_succ_self, ite_true]
    exact h
  · have : (r.val < i.val) ↔ (r.val < i.val + 1) := by omega
    simp only [this]

open Classical in
/-- Pairing hybrid inputs that differ only in the random tail bit at position `i`: the
predictor's success count differs from half of all hybrid inputs by the signed difference of the
two adjacent acceptance counts. -/
private theorem two_mul_card_filter_hybridPredict_eq
    (D : Set (List Bool)) {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (flip : Bool) :
    (2 : ℝ) *
        ((Finset.univ.filter fun e : BitString (k * b + k) =>
          ((e ⟨k * b + i.val, by omega⟩ ^^
              !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ flip) =
            bit (List.ofFn fun u : Fin b => e ⟨i.val * b + u.val, by
              have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
              have hblock := Nat.mul_le_mul_right b hi'
              have hblock' : i.val * b + b ≤ k * b := by
                simpa [Nat.succ_mul] using hblock
              omega⟩)).card : ℝ) =
      (2 ^ (k * b + k) : ℝ) + 2 * (if flip then
        ((Finset.univ.filter fun e : BitString (k * b + k) =>
          exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D).card : ℝ) -
          ((Finset.univ.filter fun e : BitString (k * b + k) =>
            exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D).card : ℝ)
      else
        ((Finset.univ.filter fun e : BitString (k * b + k) =>
          exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D).card : ℝ) -
          ((Finset.univ.filter fun e : BitString (k * b + k) =>
            exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D).card : ℝ)) := by
  let p : Fin (k * b + k) := ⟨k * b + i.val, by omega⟩
  let blk := seedBlockBit
    (b := b) bit i
  have hS : ∀ e : BitString (k * b + k),
      (((e p ^^ !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ false) =
        blk e) ↔
      ((e p = blk e ∧ exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D) ∨
        (¬ e p = blk e ∧ ¬ exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) := by
    intro e
    by_cases hR : e p = blk e
    · have hw := hybridWord_eq_succ_of_tail_eq
        bit i e hR
      rw [← hw]
      by_cases hy : exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D
      · rw [hR]
        generalize blk e = g
        cases g <;> simp [hy]
      · rw [hR]
        generalize blk e = g
        cases g <;> simp [hy]
    · by_cases hy : exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D
      · simp only [hR, hy, false_and]
        generalize e p = a at *
        generalize blk e = g at *
        cases a <;> cases g <;> simp_all
      · simp only [hR, hy, false_and, not_false_eq_true, and_self, or_true, iff_true]
        generalize e p = a at *
        generalize blk e = g at *
        cases a <;> cases g <;> simp_all
  have hcard : Fintype.card (BitString (k * b + k)) = 2 ^ (k * b + k) := by simp
  have key := card_filter_pairing_of_involutive
    (flipTailBit b k i)
    (involutive_flipTailBit b k i)
    (fun e : BitString (k * b + k) => e p = blk e)
    (fun e => exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D)
    (fun e => exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)
    (by
      intro e
      have h1 := flipTailBit_apply_tail
        b k i e
      have h2 := seedBlockBit_flipTailBit
        (b := b) bit i e
      change _ = _ ↔ _
      change _ = _ at h1
      simp only [p, h1, blk, h2]
      generalize e ⟨k * b + i.val, by omega⟩ = a
      generalize seedBlockBit
        (b := b) bit i e = g
      cases a <;> cases g <;> simp)
    (by
      intro e
      simp only [hybridWord_succ_flipTailBit])
    (by
      intro e he
      simp only [hybridWord_eq_succ_of_tail_eq
        bit i e he])
  rw [hcard] at key
  have key' : 2 * (Finset.univ.filter fun e : BitString (k * b + k) =>
        (e p = blk e ∧ exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D) ∨
        (¬ e p = blk e ∧ ¬ exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)).card +
      2 * (Finset.univ.filter fun e : BitString (k * b + k) =>
        exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D).card =
      2 ^ (k * b + k) + 2 * (Finset.univ.filter fun e : BitString (k * b + k) =>
        exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D).card := by
    convert key
  have hq : (Finset.univ.filter fun e : BitString (k * b + k) =>
      ((e p ^^ !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ false) =
        blk e).card =
      (Finset.univ.filter fun e : BitString (k * b + k) =>
        (e p = blk e ∧ exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D) ∨
        (¬ e p = blk e ∧ ¬ exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)).card := by
    congr 1
    exact Finset.filter_congr fun e _ => hS e
  have keyR := congrArg (Nat.cast : ℕ → ℝ) key'
  push_cast at keyR
  cases flip
  · simp only [Bool.false_eq_true, ite_false]
    change (2 : ℝ) * ((Finset.univ.filter fun e : BitString (k * b + k) =>
      ((e p ^^ !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ false) =
        blk e).card : ℝ) = _
    rw [hq]
    linarith
  · simp only [ite_true]
    have hneg := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (k * b + k))))
      (fun e : BitString (k * b + k) =>
        (e p = blk e ∧ exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D) ∨
        (¬ e p = blk e ∧ ¬ exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D))
    have hq2 : (Finset.univ.filter fun e : BitString (k * b + k) =>
      ((e p ^^ !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ true) =
        blk e).card =
      (Finset.univ.filter fun e : BitString (k * b + k) => ¬
        ((e p = blk e ∧ exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D) ∨
        (¬ e p = blk e ∧ ¬ exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D))).card := by
      congr 1
      refine Finset.filter_congr fun e _ => ?_
      rw [← hS e]
      generalize e p = a
      generalize blk e = g
      generalize decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D) = d
      cases a <;> cases g <;> cases d <;> simp
    change (2 : ℝ) * ((Finset.univ.filter fun e : BitString (k * b + k) =>
      ((e p ^^ !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ true) =
        blk e).card : ℝ) = _
    rw [hq2]
    have hneg' := congrArg (Nat.cast : ℕ → ℝ) hneg
    simp only [Finset.card_univ, hcard] at hneg'
    push_cast at hneg'
    linarith

open Classical in
/-- Averaging over the uniform pair `(e, y)`, the predictor's exact success count is determined
by the difference between the adjacent acceptance fractions `hybridProb ... i.val` and
`hybridProb ... (i.val + 1)`. -/
private theorem card_hybridPredict_agree_eq_mul_hybridProb (D : Set (List Bool))
    {b k : ℕ} (bit : List Bool → Bool) (i : Fin k) (flip : Bool) :
    ((Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
      hybridPredict D b k i.val flip (List.ofFn p.1)
          ((blockGenerator b k bit (List.ofFn p.1)).drop (k * b)) (List.ofFn p.2) =
        bit (List.ofFn p.2)).card : ℝ) =
      (1 / 2 + if flip then
        exists_card_hybridPredict_ge_hybridProb D b k bit i.val -
          exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1)
      else
        exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1) -
          exists_card_hybridPredict_ge_hybridProb D b k bit i.val) *
        (2 ^ (k * b + k) * 2 ^ b) := by
  classical
  let c : ℝ :=
    ((Finset.univ.filter fun e : BitString (k * b + k) =>
      ((e ⟨k * b + i.val, by omega⟩ ^^
          !decide (exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D)) ^^ flip) =
        bit (List.ofFn fun u : Fin b => e ⟨i.val * b + u.val, by
          have hi' : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
          have hblock := Nat.mul_le_mul_right b hi'
          have hblock' : i.val * b + b ≤ k * b := by
            simpa [Nat.succ_mul] using hblock
          omega⟩)).card : ℝ)
  let a : ℝ :=
    ((Finset.univ.filter fun e : BitString (k * b + k) =>
      exists_card_hybridPredict_ge_hybridWord b k bit i.val e ∈ D).card : ℝ)
  let a' : ℝ :=
    ((Finset.univ.filter fun e : BitString (k * b + k) =>
      exists_card_hybridPredict_ge_hybridWord b k bit (i.val + 1) e ∈ D).card : ℝ)
  let n : ℕ := k * b + k
  let q : ℝ := (2 ^ n : ℝ)
  have hpair := two_mul_card_filter_hybridPredict_eq
    D (b := b) bit i flip
  have hpair' : 2 * c = q + 2 * (if flip then a - a' else a' - a) := by
    simpa [c, a, a', q, n] using hpair
  have hq : 0 < q := by positivity
  have hPi :
      exists_card_hybridPredict_ge_hybridProb D b k bit i.val = a / q := by
    simp [exists_card_hybridPredict_ge_hybridProb, a, q, n]
  have hPi' :
      exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1) = a' / q := by
    simp [exists_card_hybridPredict_ge_hybridProb, a', q, n]
  have hform : c =
      (1 / 2 + if flip then
        exists_card_hybridPredict_ge_hybridProb D b k bit i.val -
          exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1)
      else
        exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1) -
          exists_card_hybridPredict_ge_hybridProb D b k bit i.val) * q := by
    rw [hPi, hPi']
    by_cases hf : flip
    · simp only [hf, ↓reduceIte, one_div] at hpair' ⊢
      have hqne : q ≠ 0 := ne_of_gt hq
      field_simp at *
      nlinarith [hpair']
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, one_div] at hpair' ⊢
      have hqne : q ≠ 0 := ne_of_gt hq
      field_simp at *
      nlinarith [hpair']
  calc
    ((Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
        hybridPredict D b k i.val flip (List.ofFn p.1)
            ((blockGenerator b k bit (List.ofFn p.1)).drop (k * b)) (List.ofFn p.2) =
          bit (List.ofFn p.2)).card : ℝ) = (2 ^ b : ℝ) * c := by
      simpa [c] using
        (card_hybridPredict_agree_eq_two_pow_mul D bit i flip)
    _ = (1 / 2 + if flip then
          exists_card_hybridPredict_ge_hybridProb D b k bit i.val -
            exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1)
        else
          exists_card_hybridPredict_ge_hybridProb D b k bit (i.val + 1) -
            exists_card_hybridPredict_ge_hybridProb D b k bit i.val) *
        (2 ^ (k * b + k) * 2 ^ b) := by
      rw [hform]
      simp [n, q]
      ring

open Classical in
/-- Yao's hybrid argument. If `D` distinguishes the generator of `bit` with `k > 0`
blocks, then for some position `i` and sign the predictor, with the advice bits `bit` of the
blocks of `e`, predicts `bit y` on at least a `1 / 2 + 1 / (2 k)` fraction of the pairs `(e, y)`.
The hybrids interpolate between uniform strings (no bit of a block revealed) and the outputs of
the generator (all bits revealed); the predictor at `i` queries the `i`-th hybrid. -/
theorem exists_card_hybridPredict_ge (D : Set (List Bool)) {b k : ℕ} (hk : 0 < k)
    (bit : List Bool → Bool) (hD : Distinguishes D (k * b) k (blockGenerator b k bit)) :
    ∃ (i : Fin k) (flip : Bool),
      (1 / 2 + 1 / (2 * (k : ℝ))) * (2 ^ (k * b + k) * 2 ^ b) ≤
        ((Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
          hybridPredict D b k i flip (List.ofFn p.1)
              ((blockGenerator b k bit (List.ofFn p.1)).drop (k * b)) (List.ofFn p.2) =
            bit (List.ofFn p.2)).card : ℝ) := by
  classical
  have hend := one_half_le_abs_hybridProb_sub D bit hD
  obtain ⟨i, hi, hgap⟩ := exists_abs_sub_succ_ge hk
    (exists_card_hybridPredict_ge_hybridProb D b k bit) hend
  let i' : Fin k := ⟨i, hi⟩
  have hgap' : 1 / (2 * (k : ℝ)) ≤
      |exists_card_hybridPredict_ge_hybridProb D b k bit i -
        exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1)| := by
    simpa [i'] using hgap
  by_cases hsign : exists_card_hybridPredict_ge_hybridProb D b k bit i -
      exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1) ≥ 1 / (2 * (k : ℝ))
  · refine ⟨i', true, ?_⟩
    rw [card_hybridPredict_agree_eq_mul_hybridProb D bit i' true]
    have hbase : 1 / 2 + 1 / (2 * (k : ℝ)) ≤
        1 / 2 + (exists_card_hybridPredict_ge_hybridProb D b k bit i -
          exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1)) := by linarith
    exact mul_le_mul_of_nonneg_right hbase (by positivity)
  · have hsign' : exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1) -
        exists_card_hybridPredict_ge_hybridProb D b k bit i ≥ 1 / (2 * (k : ℝ)) := by
      have hneg : exists_card_hybridPredict_ge_hybridProb D b k bit i -
          exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1) <
            1 / (2 * (k : ℝ)) := lt_of_not_ge hsign
      have hxneg : exists_card_hybridPredict_ge_hybridProb D b k bit i -
          exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1) < 0 := by
        by_contra hn
        have habs : |exists_card_hybridPredict_ge_hybridProb D b k bit i -
            exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1)| =
            exists_card_hybridPredict_ge_hybridProb D b k bit i -
              exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1) :=
          abs_of_nonneg (le_of_not_gt hn)
        rw [habs] at hgap'
        linarith
      rw [abs_of_neg hxneg] at hgap'
      linarith
    refine ⟨i', false, ?_⟩
    rw [card_hybridPredict_agree_eq_mul_hybridProb D bit i' false]
    have hbase : 1 / 2 + 1 / (2 * (k : ℝ)) ≤
        1 / 2 + (exists_card_hybridPredict_ge_hybridProb D b k bit (i + 1) -
          exists_card_hybridPredict_ge_hybridProb D b k bit i) := by linarith
    exact mul_le_mul_of_nonneg_right hbase (by positivity)

open Classical in
/-- Averaging the pairwise agreement bound for a fixed position and sign over the words `e` and
`y`, using the generator's advice bits from `e` to fix the other blocks. -/
private theorem le_card_filter_good_of_hybridPredict_ge (D : Set (List Bool))
    {b k : ℕ} (hk : 0 < k) (bit : List Bool → Bool) (i : Fin k) (flip : Bool)
    (hglobal :
      (1 / 2 + 1 / (2 * (k : ℝ))) *
          (2 ^ (k * b + k) * 2 ^ b) ≤
        ((Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
          hybridPredict D b k i flip (List.ofFn p.1)
              ((blockGenerator b k bit (List.ofFn p.1)).drop (k * b)) (List.ofFn p.2) =
            bit (List.ofFn p.2)).card : ℝ)) :
    1 / (4 * (k : ℝ)) * 2 ^ (k * b + k) ≤
      ((Finset.univ.filter fun e : BitString (k * b + k) =>
        (1 / 2 + 1 / (4 * (k : ℝ))) * 2 ^ b ≤
          ((Finset.univ.filter fun y : BitString b =>
            hybridPredict D b k i flip (List.ofFn e)
                ((blockGenerator b k bit (List.ofFn e)).drop (k * b)) (List.ofFn y) =
              bit (List.ofFn y)).card : ℝ)).card : ℝ) := by
  classical
  let θ : ℝ := 1 / (4 * (k : ℝ))
  let S : BitString (k * b + k) → BitString b → Prop := fun e y =>
    hybridPredict D b k i flip (List.ofFn e)
        ((blockGenerator b k bit (List.ofFn e)).drop (k * b)) (List.ofFn y) =
      bit (List.ofFn y)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have hθ : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hcardE : (Fintype.card (BitString (k * b + k)) : ℝ) =
      (2 : ℝ) ^ (k * b + k) := by simp [BitString]
  have hcardY : (Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ b := by
    simp [BitString]
  have hcoef : 1 / 2 + 2 * θ = 1 / 2 + 1 / (2 * (k : ℝ)) := by
    dsimp [θ]
    field_simp [hkR]
    ring
  have hpair :
      (1 / 2 + 2 * θ) *
          ((Fintype.card (BitString (k * b + k)) : ℝ) *
            (Fintype.card (BitString b) : ℝ)) ≤
        ((Finset.univ.filter fun p : BitString (k * b + k) × BitString b =>
          S p.1 p.2).card : ℝ) := by
    rw [hcardE, hcardY, hcoef]
    simpa only [S] using hglobal
  have havg := @card_filter_half_add_le_card_filter _ _ _ _ _ S θ hθ (by
    convert hpair using 2
    simp only [S])
  convert havg using 2 <;> simp only [θ, S, hcardE, hcardY]

open Classical in
/-- Fixing the other blocks. If `D` distinguishes the generator of `bit` with `k > 0`
blocks, then for some position `i` and sign, for at least a `1 / (4 k)` fraction of the words `e`
there are advice bits with which the predictor, as a function of the block `y` alone, agrees with
`bit` on at least a `1 / 2 + 1 / (4 k)` fraction of the blocks. -/
theorem card_hybridPredict_good (D : Set (List Bool)) {b k : ℕ} (hk : 0 < k)
    (bit : List Bool → Bool) (hD : Distinguishes D (k * b) k (blockGenerator b k bit)) :
    ∃ (i : Fin k) (flip : Bool),
      2 ^ (k * b + k) ≤ 4 * k *
        (Finset.univ.filter fun e : BitString (k * b + k) =>
          ∃ a : BitString k,
            (1 / 2 + 1 / (4 * (k : ℝ))) * 2 ^ b ≤
              ((Finset.univ.filter fun y : BitString b =>
                hybridPredict D b k i flip (List.ofFn e) (List.ofFn a) (List.ofFn y) =
                  bit (List.ofFn y)).card : ℝ)).card := by
  classical
  obtain ⟨i, flip, hglobal⟩ := exists_card_hybridPredict_ge D hk bit hD
  let good (e : BitString (k * b + k)) : Prop :=
    (1 / 2 + 1 / (4 * (k : ℝ))) * 2 ^ b ≤
      ((Finset.univ.filter fun y : BitString b =>
        hybridPredict D b k i flip (List.ofFn e)
            ((blockGenerator b k bit (List.ofFn e)).drop (k * b)) (List.ofFn y) =
          bit (List.ofFn y)).card : ℝ)
  have havg : (1 / (4 * (k : ℝ))) * 2 ^ (k * b + k) ≤
      ((Finset.univ.filter fun e : BitString (k * b + k) => good e).card : ℝ) := by
    simpa only [good] using le_card_filter_good_of_hybridPredict_ge D hk bit i flip hglobal
  let advice (e : BitString (k * b + k)) : BitString k :=
    BitString.ofList k ((blockGenerator b k bit (List.ofFn e)).drop (k * b))
  have hadviceLen (e : BitString (k * b + k)) :
      ((blockGenerator b k bit (List.ofFn e)).drop (k * b)).length = k := by
    rw [List.length_drop, length_blockGenerator]
    omega
  have hadvice (e : BitString (k * b + k)) :
      List.ofFn (advice e) = (blockGenerator b k bit (List.ofFn e)).drop (k * b) :=
    BitString.ofFn_ofList (hadviceLen e)
  let targetGood (e : BitString (k * b + k)) : Prop :=
    ∃ a : BitString k,
      (1 / 2 + 1 / (4 * (k : ℝ))) * 2 ^ b ≤
        ((Finset.univ.filter fun y : BitString b =>
          hybridPredict D b k i flip (List.ofFn e) (List.ofFn a) (List.ofFn y) =
            bit (List.ofFn y)).card : ℝ)
  refine ⟨i, flip, ?_⟩
  have hsubset :
      (Finset.univ.filter fun e : BitString (k * b + k) => good e).card ≤
        (Finset.univ.filter targetGood).card := by
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨advice e, ?_⟩
    simpa only [good, hadvice e] using he
  have hsubsetR :
      ((Finset.univ.filter fun e : BitString (k * b + k) => good e).card : ℝ) ≤
        ((Finset.univ.filter targetGood).card : ℝ) := by
    exact_mod_cast hsubset
  have hreal : (2 : ℝ) ^ (k * b + k) ≤
      (4 * (k : ℝ)) * ((Finset.univ.filter targetGood).card : ℝ) := by
    calc
      (2 : ℝ) ^ (k * b + k) =
          (4 * (k : ℝ)) * ((1 / (4 * (k : ℝ))) * 2 ^ (k * b + k)) := by
            have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
            field_simp
      _ ≤ (4 * (k : ℝ)) *
          ((Finset.univ.filter fun e : BitString (k * b + k) => good e).card : ℝ) :=
        mul_le_mul_of_nonneg_left havg (by positivity)
      _ ≤ (4 * (k : ℝ)) *
          ((Finset.univ.filter targetGood).card : ℝ) := by
          exact mul_le_mul_of_nonneg_left hsubsetR (by positivity)
  change 2 ^ (k * b + k) ≤ 4 * k * (Finset.univ.filter targetGood).card
  exact_mod_cast hreal

/-! ### The reconstruction procedure -/

open Classical in
/-- The hybrid argument with the other blocks fixed gives a reconstruction procedure. Let the
block width `b ℓ` and the number of blocks `k ℓ` be computable in polynomial time in unary, with
`k ℓ`
positive and `2 ^ k ℓ` polynomially bounded. There is a reconstruction procedure that, for every
oracle `D`, every `ℓ` and every block function `bit` whose generator `D` distinguishes, achieves
a language that agrees with `bit` on at least a `1 / 2 + 1 / (4 k ℓ)` fraction of the words of
`b ℓ` bits. -/
theorem exists_hybrid_reconstruction {b k : ℕ → ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary) (hk : ComputableInPolyTime k encUnary encUnary)
    (hkpos : ∀ ℓ, 0 < k ℓ) {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ k ℓ ≤ p.eval ℓ) :
    ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (bit : List Bool → Bool),
      Distinguishes D (k ℓ * b ℓ) (k ℓ) (blockGenerator (b ℓ) (k ℓ) bit) →
      R.Achieves D ℓ fun B =>
        (1 / 2 + 1 / (4 * (k ℓ : ℝ))) * 2 ^ b ℓ ≤
          ((Finset.univ.filter fun y : BitString (b ℓ) =>
            decide (List.ofFn y ∈ B) = bit (List.ofFn y)).card : ℝ) := by
  classical
  obtain ⟨P, hP⟩ := exists_nonadaptive_hybridPredict hb hk
  obtain ⟨q, hq⟩ := hk.polynomiallyBounded.exists_polynomial_le
  refine ⟨{ proc := P
            coins := fun ℓ => k ℓ * b ℓ + k ℓ
            advice := fun ℓ => k ℓ + k ℓ + 1
            loss := Polynomial.C 4 * q
            adviceBound := Polynomial.C 2 * p ^ 2
            coins_polyTime := (hk.unary_mul' hb).unary_add' hk
            advice_polyTime := (hk.unary_add' hk).unary_add' (ComputableInPolyTime.const 1)
            two_pow_advice_le := fun ℓ => by
              have h := Nat.mul_le_mul (hp ℓ) (hp ℓ)
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
              rw [pow_succ, pow_add]
              nlinarith }, fun D ℓ bit hD => ?_⟩
  obtain ⟨i, flip, hcount⟩ := card_hybridPredict_good D (hkpos ℓ) bit hD
  refine hcount.trans (Nat.mul_le_mul ?_ (Finset.card_le_card fun e he => ?_))
  · simp only [Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_le_mul_left 4 (hq ℓ).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨a, ha⟩ := he
  refine ⟨Fin.cons flip (Fin.append (fun j : Fin (k ℓ) => decide (j.val < i.val)) a), ?_⟩
  have hadv : List.ofFn (Fin.cons flip (Fin.append (fun j : Fin (k ℓ) => decide (j.val < i.val))
      a) : BitString (k ℓ + k ℓ + 1)) = hybridAdvice (k ℓ) i flip (List.ofFn a) := by
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hybridAdvice]
    rw [← List.ofFn_fin_append]
  simp only [hadv, Reconstruction.mem_decoded, hP D ℓ i flip _ _ _ i.isLt, Bool.decide_eq_true]
  exact ha

end Cslib.Complexity
