/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.Code.BinaryJohnson
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# The code of a small-bias set

The codeword of a message `z` of length `N` lists the inner products of `z` with the masks of the
small-bias set `poweringMasks N κ`. Two different messages give codewords at relative distance at
least `1/2 - 1/(2κ)`, so by the binary Johnson bound few messages have codewords close to a given
word.

## Main definitions

* `Cslib.BitString.dotBit`: the inner product modulo two of two words.
* `Cslib.BitString.sbCode`: the codeword, as a Boolean function of the index of the mask.

## Main results

* `Cslib.BitString.le_hammingDist_sbCode`: the distance.
* `Cslib.BitString.computableInPolyTime_table_sbCode`: the table of the codeword is computable in
  polynomial time.
* `Cslib.BitString.ncard_setOf_hammingDist_sbCode_le_mul_lt_one`: the list bound.
-/

@[expose] public section

namespace Cslib.BitString

open Turing.MultiTapeTM
open Cslib.Encoding (encProd)
open Finset

/-- The inner product modulo two of two words (positions beyond the shorter word are ignored). -/
def dotBit (z a : List Bool) : Bool :=
  (List.zipWith and z a).foldl Bool.xor false

/-- The codeword of `z` in the code of the small-bias set `poweringMasks N κ`: the bit at the
position `y` is the inner product of `z` with the mask whose index is the number of `y`. The list
of masks has exactly `2 ^ (2 * smallBiasDegree N κ)` entries. -/
def sbCode (N κ : ℕ) (z : List Bool) : BooleanFunction (2 * smallBiasDegree N κ) :=
  fun y => dotBit z ((poweringMasks N κ).getD (equivFin _ y) [])

private theorem le_hammingDist_sbCode_parity {N : ℕ} {z z' row : List Bool}
    (hz : z.length = N) (hz' : z'.length = N) (hrow : row.length = N) :
    (dotBit z row ^^ dotBit z' row) =
      parityOn {i : Fin N | (ofList N z + ofList N z') i = true} (ofList N row) := by
  have hdot := listDot_zipWith_xor (v := z) (w := z') (by omega) row
  have henc : List.ofFn (ofList N z + ofList N z') = List.zipWith Bool.xor z z' := by
    rw [ofFn_add, ofFn_ofList hz, ofFn_ofList hz']
  calc
    (dotBit z row ^^ dotBit z' row) = listDot z row + listDot z' row := by
      change (listDot z row ^^ listDot z' row) = listDot z row + listDot z' row
      exact (Bool.add_eq_xor _ _).symm
    _ = listDot (List.zipWith Bool.xor z z') row := hdot.symm
    _ = listDot (List.ofFn (ofList N z + ofList N z'))
        (List.ofFn (ofList N row)) := by
      exact congrArg₂ listDot henc.symm (ofFn_ofList hrow).symm
    _ = (ofList N z + ofList N z') ⬝ᵥ ofList N row := by rw [listDot_ofFn]
    _ = parityOn {i : Fin N | (ofList N z + ofList N z') i = true} (ofList N row) := by
      rw [dotProduct_comm, dotProduct_eq_parityOn]

/-- Node 9.3.1 (distance). For `1 ≤ κ`, the codewords of two different messages of length `N`
differ in at least a `1/2 - 1/(2κ)` fraction of the positions. -/
theorem le_hammingDist_sbCode {N κ : ℕ} (hκ : 1 ≤ κ) {z z' : List Bool} (hz : z.length = N)
    (hz' : z'.length = N) (hne : z ≠ z') :
    (1 / 2 - 1 / (2 * κ) : ℝ) * 2 ^ (2 * smallBiasDegree N κ) ≤
      hammingDist (sbCode N κ z) (sbCode N κ z') := by
  let d := 2 ^ (2 * smallBiasDegree N κ)
  let S : Finset (Fin N) := {i | (ofList N z + ofList N z') i = true}
  have hsize : (poweringMasks N κ).length = d := by
    calc
      (poweringMasks N κ).length = (2 ^ smallBiasDegree N κ) ^ 2 :=
        (poweringMasks_size N κ).1
      _ = 2 ^ (2 * smallBiasDegree N κ) := by rw [← pow_mul, Nat.mul_comm]
  have hS : S.Nonempty := by
    by_contra hS
    have hEmpty : S = ∅ := by
      ext i
      constructor
      · intro hi
        exact (hS ⟨i, hi⟩).elim
      · simp
    have hv : ofList N z + ofList N z' = 0 := by
      funext i
      have hi : i ∉ S := by rw [hEmpty]; simp
      have hvfalse : (ofList N z + ofList N z') i = false := by
        cases hv : (ofList N z + ofList N z') i with
        | false => rfl
        | true => exact (hi (by simpa [S] using hv)).elim
      cases hzv : ofList N z i <;> cases hzv' : ofList N z' i <;>
        simp_all [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]
    have hviews : ofList N z = ofList N z' := by
      funext i
      have hi := congrFun hv i
      change (ofList N z i ^^ ofList N z' i) = false at hi
      cases hzv : ofList N z i <;> cases hzv' : ofList N z' i <;> simp_all
    have hzz : z = z' := by
      calc
        z = List.ofFn (ofList N z) := (ofFn_ofList hz).symm
        _ = List.ofFn (ofList N z') := congrArg List.ofFn hviews
        _ = z' := ofFn_ofList hz'
    exact hne hzz
  have hrow (j : Fin d) :
      ((poweringMasks N κ).getD (j : ℕ) []).length = N := by
    have hj : (j : ℕ) < (poweringMasks N κ).length := by rw [hsize]; exact j.isLt
    rw [List.getD_eq_getElem (poweringMasks N κ) [] hj]
    exact (poweringMasks_size N κ).2.2 _ (List.getElem_mem _)
  have hcount :
      hammingDist (sbCode N κ z) (sbCode N κ z') =
        #{j : Fin (poweringMasks N κ).length | parityOn S
          (ofList N ((poweringMasks N κ).getD j [])) = true} := by
    rw [hammingDist, ← Fintype.card_subtype, ← Fintype.card_subtype]
    apply Fintype.card_congr
    let e : BitString (2 * smallBiasDegree N κ) ≃ Fin (poweringMasks N κ).length :=
      (equivFin _).trans (finCongr hsize).symm
    refine e.subtypeEquiv ?_
    intro y
    let j : Fin d := equivFin (2 * smallBiasDegree N κ) y
    have hval : (e y : ℕ) = (j : ℕ) := by simp [e, j, Fin.val_cast]
    have hparity := le_hammingDist_sbCode_parity hz hz'
      (hrow j)
    have hbool (a b : Bool) : (a ≠ b) ↔ (a ^^ b) = true := by
      cases a <;> cases b <;> decide
    change (sbCode N κ z y ≠ sbCode N κ z' y) ↔
      parityOn S (ofList N ((poweringMasks N κ).getD (e y) [])) = true
    rw [hval, hbool, sbCode, sbCode, hparity]
  have hsmall := (isSmallBias_poweringMasks N (by omega : 0 < κ)).le_card_filter_parityOn hS
  have hκR : (κ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  have hcoef : (1 / 2 - 1 / (2 * (κ : ℝ))) = (1 - 1 / (κ : ℝ)) / 2 := by
    field_simp
  simpa only [hcoef, hsize, hcount, d, Nat.cast_pow, Nat.cast_ofNat] using hsmall

private theorem table_sbCode_eq_map_masks_eq_ofFn (N κ : ℕ) :
    let w := smallBiasDegree N κ
    poweringMasks N κ = List.ofFn fun j : Fin (2 ^ w * 2 ^ w) =>
      poweringWord (Cslib.BinaryField.fieldTable w) N
        (List.ofFn ((equivFin w).symm (finProdFinEquiv.symm j).1))
        (List.ofFn ((equivFin w).symm (finProdFinEquiv.symm j).2)) := by
  dsimp only
  rw [List.ofFn_mul]
  simp only [poweringMasks, enumList_eq_ofFn, List.flatMap, List.map_ofFn, Function.comp_def]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hpair : (⟨i * 2 ^ smallBiasDegree N κ + j, by
      nlinarith [i.isLt, j.isLt]⟩ : Fin (2 ^ smallBiasDegree N κ * 2 ^ smallBiasDegree N κ)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    change (i : ℕ) * 2 ^ smallBiasDegree N κ + j =
      j + 2 ^ smallBiasDegree N κ * i
    ring
  rw [hpair, Equiv.symm_apply_apply]

/-- The table of the codeword, along the standard enumeration of the positions, is the list of the
inner products of the message with the masks. -/
theorem table_sbCode_eq_map (N κ : ℕ) (z : List Bool) :
    (enum (2 * smallBiasDegree N κ)).map (sbCode N κ z) =
      (poweringMasks N κ).map (dotBit z) := by
  let w := smallBiasDegree N κ
  have hpow : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by
    rw [show 2 * w = w + w by omega, pow_add]
  unfold sbCode
  rw [enum_eq_ofFn, List.map_ofFn]
  rw [List.ofFn_congr hpow]
  rw [table_sbCode_eq_map_masks_eq_ofFn, List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hi : (Fin.cast hpow.symm i : Fin (2 ^ (2 * w))).val < 2 ^ w * 2 ^ w := by
    simpa only [Fin.val_cast] using i.isLt
  rw [List.getD_ofFn_of_lt _ hi []]
  have heq :
      (⟨(Fin.cast hpow.symm i : Fin (2 ^ (2 * w))).val, hi⟩ : Fin (2 ^ w * 2 ^ w)) = i := by
    apply Fin.ext
    simp only [Fin.val_cast]
  rw [heq]

/-- The entry of a table at the position whose number is written in binary, least significant
bit first, by the word `x`; `false` beyond the end of the table. -/
def lookupTable (table x : List Bool) : Bool :=
  table.getD (x.foldr Nat.bit 0) false

/-- Lookup in a table is computable in polynomial time. -/
theorem computableInPolyTime_lookupTable :
    ComputableInPolyTime (fun p : List Bool × List Bool => lookupTable p.1 p.2)
      (encProd encBits encBits) encBool := by
  have hindex : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.foldr Nat.bit 0)
      (encProd encBits encBits) encNat := by
    have hreverse : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.reverse) (encProd encBits encBits) encBits :=
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsReverse).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.snd encBits encBits)
    have hvalue : ComputableInPolyTime
        (fun p : List Bool × List Bool => Cslib.BitString.binaryValue p.2.reverse)
        (encProd encBits encBits) encNat :=
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsBinaryValue).comp hreverse
    simpa only [Function.comp_def, ← Cslib.BitString.lsbValue_eq_binaryValue_reverse,
      Cslib.BitString.lsbValue_eq_foldr_bit] using hvalue
  simpa only [lookupTable] using
    Turing.MultiTapeTM.ComputableInPolyTime.listGetD_binary
      (encA := encBool) (encL := encBits) false
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encBits encBits) hindex

/-- Looking up a position in the table of the codeword gives the bit of the codeword there. -/
theorem lookupTable_table_sbCode (N κ : ℕ) (z : List Bool)
    (x : BitString (2 * smallBiasDegree N κ)) :
    lookupTable ((enum _).map (sbCode N κ z)) (List.ofFn x) = sbCode N κ z x := by
  let w := 2 * smallBiasDegree N κ
  have hval : (List.ofFn x).foldr Nat.bit 0 = (equivFin w x : ℕ) := by
    rw [Nat.foldr_bit_ofFn, val_equivFin_eq_sum]
  unfold lookupTable
  rw [enum_eq_ofFn, List.map_ofFn, hval]
  rw [List.getD_ofFn_of_lt _ (equivFin w x).isLt false]
  simp only [Function.comp_apply]
  have hindex : (⟨(equivFin w x : ℕ), (equivFin w x).isLt⟩ : Fin (2 ^ w)) =
      equivFin w x := Fin.ext rfl
  rw [hindex, Equiv.symm_apply_apply]

/-- Node 9.3.1 (certificate). The table of the codeword, along the standard enumeration of the
positions, is computable in polynomial time from `N` and `κ` in unary and the message. -/
theorem computableInPolyTime_table_sbCode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (enum _).map (sbCode p.1.1 p.1.2 p.2))
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  let enc := encProd (encProd encUnary encUnary) encBits
  have hparams : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1)
      enc (encProd encUnary encUnary) :=
    ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
  have hmasks : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => poweringMasks p.1.1 p.1.2)
      enc (encList encBits) := by
    simpa [Function.comp_def] using (poweringMasks_polyTime.comp hparams)
  have hmessage : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2)
      enc encBits :=
    ComputableInPolyTime.snd (encProd encUnary encUnary) encBits
  have hdot : ComputableInPolyTime
      (fun q : List Bool × List Bool => dotBit q.1 q.2)
      (encProd encBits encBits) encBool := by
    simpa [dotBit, Cslib.BitString.listDot] using
      (ComputableInPolyTime.bitsListDot
        (ComputableInPolyTime.fst encBits encBits)
        (ComputableInPolyTime.snd encBits encBits))
  have htableList : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (poweringMasks p.1.1 p.1.2).map (dotBit p.2))
      enc (encList encBool) := by
    simpa [Function.comp_def] using
      (ComputableInPolyTime.mapWith hdot hmessage hmasks)
  have htable : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (poweringMasks p.1.1 p.1.2).map (dotBit p.2))
      enc encBits := by
    simpa [Function.comp_def] using
      (ComputableInPolyTime.listToBits.comp htableList)
  exact htable.of_enc_eq fun p =>
    congrArg encBits (table_sbCode_eq_map p.1.1 p.1.2 p.2)

/-- For `2 ≤ κ`, different messages of length `N` have different codewords. -/
theorem sbCode_injective_on_length {N κ : ℕ} (hκ : 2 ≤ κ) :
    Set.InjOn (sbCode N κ) {z : List Bool | z.length = N} := by
  intro z hz z' hz' hcode
  change z.length = N at hz
  change z'.length = N at hz'
  by_contra hne
  have hdist := le_hammingDist_sbCode (N := N) (κ := κ) (by omega) hz hz' hne
  have hκreal : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hden : (0 : ℝ) < 2 * κ := by positivity
  have hfrac : (1 / (2 * κ : ℝ) : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith [hκreal]
  have hcoef : (0 : ℝ) < 1 / 2 - 1 / (2 * κ) := sub_pos.mpr hfrac
  have hpositive :
      (0 : ℝ) < (1 / 2 - 1 / (2 * κ) : ℝ) * 2 ^ (2 * smallBiasDegree N κ) :=
    mul_pos hcoef (by positivity)
  have hle : (1 / 2 - 1 / (2 * κ) : ℝ) * 2 ^ (2 * smallBiasDegree N κ) ≤ 0 := by
    simpa [hcode] using hdist
  exact (not_le_of_gt hpositive) hle

/-- Node 9.3.2 (list bound). If `2 ≤ κ`, `0 < ε` and `1/(2κ) ≤ ε²`, then for every word `g` the
number of messages of length `N` whose codeword is within relative distance `1/2 - ε` of `g` is
less than `1/(2ε²)`. -/
theorem ncard_setOf_hammingDist_sbCode_le_mul_lt_one {N κ : ℕ} (hκ : 2 ≤ κ) {ε : ℝ}
    (hε : 0 < ε) (hκε : 1 / (2 * κ : ℝ) ≤ ε ^ 2)
    (g : BooleanFunction (2 * smallBiasDegree N κ)) :
    ({z : List Bool | z.length = N ∧
        (hammingDist (sbCode N κ z) g : ℝ) ≤
          (1 / 2 - ε) * 2 ^ (2 * smallBiasDegree N κ)}.ncard : ℝ) * (2 * ε ^ 2) < 1 := by
  classical
  let h := 2 * smallBiasDegree N κ
  let code : BitString N → BooleanFunction h := fun z => sbCode N κ (List.ofFn z)
  have hcode_inj : Function.Injective code := by
    intro x y hxy
    apply List.ofFn_injective
    exact (sbCode_injective_on_length hκ) (by simp) (by simp) hxy
  have hcard : Fintype.card (BitString h) = 2 ^ h := by simp [BitString]
  let good : BitString N → Prop := fun x =>
    (hammingDist (code x) g : ℝ) ≤ (1 / 2 - ε) * (2 : ℝ) ^ h
  let A : Finset (BitString N) := Finset.univ.filter good
  let C : Finset (BooleanFunction h) := Finset.univ.image code
  have hsep : ∀ x y : BitString N, x ≠ y →
      (1 / 2 - ε ^ 2 : ℝ) * Fintype.card (BitString h) ≤ hammingDist (code x) (code y) := by
    intro x y hxy
    have hbase := le_hammingDist_sbCode (N := N) (κ := κ) (by omega)
      (z := List.ofFn x) (z' := List.ofFn y) List.length_ofFn List.length_ofFn
      (by intro heq; exact hxy (List.ofFn_injective heq))
    have hcoef : (1 / 2 - ε ^ 2 : ℝ) ≤ 1 / 2 - 1 / (2 * κ : ℝ) := by
      linarith
    rw [hcard]
    calc
      (1 / 2 - ε ^ 2 : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤
          (1 / 2 - 1 / (2 * κ : ℝ)) * ((2 ^ h : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ hammingDist (code x) (code y) := by
        simpa [code, h] using hbase
  have hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      (1 / 2 - ε ^ 2 : ℝ) * Fintype.card (BitString h) ≤ hammingDist c c' := by
    intro c hc c' hc' hne
    rcases Finset.mem_image.mp hc with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨y, -, rfl⟩
    exact hsep x y (fun hxy => hne (congrArg code hxy))
  have hj := Code.card_filter_hammingDist_le_mul_two_mul_sq_lt_one
    (C := C) (hε := le_of_lt hε) hC g
  have hfiltercard :
      ({c ∈ C | (hammingDist c g : ℝ) ≤ (1 / 2 - ε) * (2 ^ h : ℝ)}.card) = A.card := by
    simp only [C, Finset.filter_image]
    rw [Finset.card_image_of_injective _ hcode_inj]
  have hcount_congr :
      ({x : BitString N | good x}.ncard) =
        ({z : List Bool | z.length = N ∧
          (hammingDist (sbCode N κ z) g : ℝ) ≤
            (1 / 2 - ε) * 2 ^ (2 * smallBiasDegree N κ)}.ncard) := by
    apply Set.ncard_congr (fun x _ => List.ofFn x)
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact ⟨by simp, by simpa [good, code, h] using hx⟩
    · intro x y _ _ hxy
      exact List.ofFn_injective hxy
    · intro z hz
      rcases hz with ⟨hzlen, hzdist⟩
      refine ⟨BitString.ofList N z, ?_, BitString.ofFn_ofList hzlen⟩
      simpa [good, code, h, BitString.ofFn_ofList hzlen] using hzdist
  have hset : ({x : BitString N | good x} : Set (BitString N)) = A := by
    ext x
    simp [A]
  have hcount :
      ({z : List Bool | z.length = N ∧
        (hammingDist (sbCode N κ z) g : ℝ) ≤
          (1 / 2 - ε) * 2 ^ (2 * smallBiasDegree N κ)}.ncard : ℝ) = (A.card : ℝ) := by
    rw [← hcount_congr, hset, Set.ncard_coe_finset]
  calc
    ({z : List Bool | z.length = N ∧
        (hammingDist (sbCode N κ z) g : ℝ) ≤
          (1 / 2 - ε) * 2 ^ (2 * smallBiasDegree N κ)}.ncard : ℝ) * (2 * ε ^ 2) =
        (A.card : ℝ) * (2 * ε ^ 2) := by rw [hcount]
    _ = ({c ∈ C | (hammingDist c g : ℝ) ≤ (1 / 2 - ε) * (2 ^ h : ℝ)}.card : ℝ) *
        (2 * ε ^ 2) := by rw [hfiltercard]
    _ < 1 := by simpa [hcard] using hj

end Cslib.BitString
