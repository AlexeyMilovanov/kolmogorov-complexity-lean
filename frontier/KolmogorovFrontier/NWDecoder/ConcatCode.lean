/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import KolmogorovFrontier.NWDecoder.WeakDesign
-- needs the bodies of `NWParams.fieldDeg`, `numCoeffs`, `advInv`, `weight`, `agreeMin`,
-- `blockPts`, and the definition of `NWParams.Valid` for unfolding and projections.
import all KolmogorovFrontier.NWDecoder.WeakDesign
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.Code.SudanInterpolant
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
public import Mathlib.Data.List.GetD
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.BinaryJohnson
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# A concatenated Reed–Solomon ∘ Hadamard code and its list decoder

The message `x` is cut into `k` symbols of `s = ⌊blockLen / 2⌋` bits, read as the coefficients of
a polynomial `P_x` over `GF(2^s)`. The codeword at a point `u ∈ {0,1}^blockLen` is the inner product
of the coordinate word of `P_x(α)` with `r`, where `α` is the first and `r` the second `s` bits of
`u`. All field arithmetic is done on coordinate words with the multiplication table of the field.

The list decoder decodes every Hadamard block by brute force, computes by Gaussian elimination over
`𝔽₂` a Sudan interpolant of least `Y`-degree through the pairs of the inner lists, lifts a root by
Newton iteration from every pair, and keeps the candidates that agree with at least
`⌈2^s / E⌉` pairs (`E = m · epsInv`). If a received word agrees with the codeword of `x` on a
`1/2 + 1/E` fraction of the points, `x` is in the list, at an index below `4 E³` (a Johnson-type
count). Every step is computable in polynomial time.

## Main definitions

* `Cslib.Kolmogorov.NW.allWords`: the words of a given length.
* `Cslib.Kolmogorov.NW.polyOfWords`, `Cslib.Kolmogorov.NW.evalW`: polynomials over `GF(2^s)` on
  coefficient words.
* `Cslib.Kolmogorov.NW.codeFn`: the concatenated code.
* `Cslib.Kolmogorov.NW.innerList`, `Cslib.Kolmogorov.NW.pairList`: inner list decoding.
* `Cslib.Kolmogorov.NW.interpRows`, `Cslib.Kolmogorov.NW.interpolate`: the interpolation system
  and its least-`Y`-degree solution.
* `Cslib.Kolmogorov.NW.mulTruncW`, `Cslib.Kolmogorov.NW.newtonCand`: truncated arithmetic and
  Newton lifting.
* `Cslib.Kolmogorov.NW.decodeList`: the list decoder.
* `Cslib.Kolmogorov.NW.ParamsPolyTime`: parameters computable in polynomial time.

## Main results

* `Cslib.Code.Sudan.exists_eq_mul_eval_ne_zero_of_injOn`: Sudan's root lemma with repeated
  abscissae.
* `Cslib.Kolmogorov.NW.newtonCand_eq`: Newton lifting returns the root.
* `Cslib.Kolmogorov.NW.card_mul_le_of_agree`: the Johnson bound for list recovery.
* `Cslib.Kolmogorov.NW.exists_lt_getD_decodeList_eq`: the decoding theorem.
* `Cslib.Kolmogorov.NW.computableInPolyTime_decodeList`: the decoder in polynomial time.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Theorem 4.7.
-/

@[expose] public section

namespace Cslib.Kolmogorov.NW

/-! ### Words -/

/-- The list of all `2 ^ n` bit words of length `n`. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => [false :: w, true :: w]

/-- The members of `allWords n` are the words of length `n`. -/
theorem mem_allWords {n : ℕ} {w : List Bool} : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp [allWords]
  | succ n ih =>
      simp only [allWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨u, hu, hwu⟩
        rcases hwu with hwu | hwu
        · rw [hwu]
          simp [ih.mp hu]
        · rw [hwu]
          simp [ih.mp hu]
      · intro hw
        cases w with
        | nil => simp at hw
        | cons b tail =>
            have htail : tail.length = n := by simpa using hw
            refine ⟨tail, ih.mpr htail, ?_⟩
            cases b <;> simp

/-- `allWords n` has no repetitions. -/
theorem nodup_allWords (n : ℕ) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      rw [allWords, List.nodup_flatMap]
      constructor
      · intro w _
        simp
      · apply ih.imp
        intro w w' hne
        change List.Disjoint [false :: w, true :: w] [false :: w', true :: w']
        rw [List.disjoint_left]
        intro z hz hz'
        simp only [List.mem_pair] at hz hz'
        rcases hz with h | h <;> rcases hz' with h' | h'
        · exact hne (List.cons.inj (h.symm.trans h')).2
        · cases (List.cons.inj (h.symm.trans h')).1
        · cases (List.cons.inj (h.symm.trans h')).1
        · exact hne (List.cons.inj (h.symm.trans h')).2

/-- `allWords n` has `2 ^ n` entries. -/
theorem length_allWords (n : ℕ) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allWords, List.length_flatMap]
      change ((allWords n).map (fun _ => 2)).sum = 2 ^ (n + 1)
      calc
        _ = (allWords n).length * 2 := by
          change (List.map (Function.const (List Bool) 2) (allWords n)).sum = _
          rw [List.map_const, List.sum_replicate, Nat.nsmul_eq_mul]
        _ = 2 ^ (n + 1) := by rw [ih, Nat.pow_succ]

/-- Counting a predicate over `allWords n` counts the functions `Fin n → Bool`. -/
theorem countP_allWords (n : ℕ) (p : List Bool → Bool) :
    (allWords n).countP p =
      (Finset.univ.filter fun v : Fin n → Bool => p (List.ofFn v) = true).card := by
  classical
  let L : List (List Bool) :=
    ((Finset.univ : Finset (Fin n → Bool)).toList.map List.ofFn)
  have hL : L.Nodup := by
    dsimp [L]
    exact (Finset.nodup_toList _).map List.ofFn_injective
  have hrepr {w : List Bool} (hw : w.length = n) :
      ∃ v : Fin n → Bool, List.ofFn v = w := by
    cases hw
    exact ⟨List.get w, List.ofFn_get w⟩
  have hmem : ∀ w : List Bool, w ∈ allWords n ↔ w ∈ L := by
    intro w
    constructor
    · intro hw
      obtain ⟨v, hv⟩ := hrepr (mem_allWords.mp hw)
      change w ∈ ((Finset.univ : Finset (Fin n → Bool)).toList.map List.ofFn)
      rw [List.mem_map]
      exact ⟨v, by simp, hv⟩
    · intro hw
      change w ∈ ((Finset.univ : Finset (Fin n → Bool)).toList.map List.ofFn) at hw
      rcases List.mem_map.mp hw with ⟨v, hv, heq⟩
      apply mem_allWords.mpr
      rw [← heq, List.length_ofFn]
  have hperm : List.Perm (allWords n) L :=
    (List.perm_ext_iff_of_nodup (nodup_allWords n) hL).2 hmem
  calc
    (allWords n).countP p = L.countP p := hperm.countP_eq p
    _ = (Finset.univ.filter fun v : Fin n → Bool => p (List.ofFn v) = true).card := by
      dsimp [L]
      rw [List.countP_map]
      rw [List.countP_eq_length_filter]
      have hnodup :
          (Finset.univ.toList.filter fun v : Fin n → Bool => p (List.ofFn v) = true).Nodup :=
        (Finset.nodup_toList _).filter _
      calc
        _ = ((Finset.univ.toList.filter fun v : Fin n → Bool =>
            p (List.ofFn v) = true).toFinset).card :=
          (List.toFinset_card_of_nodup hnodup).symm
        _ = (Finset.univ.filter fun v : Fin n → Bool => p (List.ofFn v) = true).card := by
          congr 1
          ext v
          simp

/-- With a unary budget `B ≥ 2 ^ n`, the list `allWords n` is computable in polynomial time. -/
theorem computableInPolyTime_allWords {α : Type} {input : α ↪ List Bool} {n B : α → ℕ}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n input Turing.MultiTapeTM.encUnary)
    (hB : Turing.MultiTapeTM.ComputableInPolyTime B input Turing.MultiTapeTM.encUnary)
    (hle : ∀ a, 2 ^ n a ≤ B a) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => allWords (n a)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let step : ℕ → List (List Bool) → List (List Bool) :=
    fun _ L => L.flatMap fun w => [false :: w, true :: w]
  let par : α → ℕ := fun _ => 0
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime par input Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.const 0
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : α => [[]]) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const [[]]
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool => [false :: p.2, true :: p.2])
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    have hfalse : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => false :: p.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
        (Turing.MultiTapeTM.ComputableInPolyTime.const false)
        (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
    have htrue : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => true :: p.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
        (Turing.MultiTapeTM.ComputableInPolyTime.const true)
        (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
    have htail : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (ℕ × List (List Bool)) × List Bool => [true :: p.2])
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
      exact ((Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
        (htrue.prod (Turing.MultiTapeTM.ComputableInPolyTime.const
          ([] : List (List Bool))))).of_enc_eq (fun _ => rfl)
    exact (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hfalse.prod htail)
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => step p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    simpa [step] using
      (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) hbody)
  have hsize : Turing.MultiTapeTM.PolyBounded (fun a => (input a).length)
      (fun a => B a * (2 * n a + 3)) := by
    exact hB.polyBounded.mul
      (((Turing.MultiTapeTM.PolyBounded.const 2).mul hn.polyBounded).add
        (Turing.MultiTapeTM.PolyBounded.const 3))
  have hbound : ∀ a i state, i ≤ n a → state = allWords i →
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits state).length ≤
        B a * (2 * n a + 3) := by
    intro a i state hi hstate
    subst state
    have hsumAux : ∀ l : List (List Bool), (∀ w ∈ l, w.length = i) →
        (l.map fun w => 2 * w.length + 1).sum = l.length * (2 * i + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons w ws ih =>
        intro h
        have hw : w.length = i := h w (by simp)
        have hws : ∀ z ∈ ws, z.length = i := by
          intro z hz
          exact h z (by simp [hz])
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hw, ih hws]
        ring
    have hsum : ((allWords i).map fun w => 2 * w.length + 1).sum =
        (allWords i).length * (2 * i + 1) :=
      hsumAux (allWords i) (fun w hw => mem_allWords.mp hw)
    have henc :
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits (allWords i)).length =
          2 ^ i * (2 * i + 1) := by
      simp only [Turing.MultiTapeTM.length_encList, Turing.MultiTapeTM.encBits_apply]
      rw [hsum, length_allWords]
    have hpow : 2 ^ i ≤ B a :=
      (Nat.pow_le_pow_right (by norm_num) hi).trans (hle a)
    have hfactor : 2 * i + 1 ≤ 2 * n a + 3 := by omega
    calc
      _ = 2 ^ i * (2 * i + 1) := henc
      _ ≤ B a * (2 * i + 1) := Nat.mul_le_mul_right _ hpow
      _ ≤ B a * (2 * n a + 3) := Nat.mul_le_mul_left _ hfactor
  let invariant : α → ℕ → List (List Bool) → Prop := fun _ i state => state = allWords i
  have hiter := Turing.MultiTapeTM.ComputableInPolyTime.iterateWith_spec
    (par := par) (count := n) (init := fun _ : α => [[]]) (step := step)
    hpar hn hinit hstep invariant
    (by intro a; rfl)
    (by
      intro a i state _ hstate
      change state = allWords i at hstate
      rw [hstate]
      rfl)
    (size := fun a => B a * (2 * n a + 3)) hsize
    (by intro a i state hi hstate; exact hbound a i state hi hstate)
  exact hiter.1.of_enc_eq fun a =>
    congrArg (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) (hiter.2 a).symm

/-! ### Arithmetic of `GF(2^s)` on coordinate words -/

section WordArith
open Cslib.BinaryField

/-- Sum of two coordinate words (bitwise exclusive or, width `s`). -/
def addW (s : ℕ) (a b : List Bool) : List Bool := Cslib.BitString.listXor s [a, b]

/-- Product of two coordinate words, by the multiplication table of `GF(2^s)`. -/
def mulW (s : ℕ) (a b : List Bool) : List Bool := fieldMul (fieldTable s) a b

/-- The power `a ^ i` of a coordinate word. -/
def powW (s : ℕ) (a : List Bool) (i : ℕ) : List Bool := powerWord (fieldTable s) a i

/-- The inverse of a nonzero coordinate word, as `a ^ (2 ^ s - 2)`. -/
def invW (s : ℕ) (a : List Bool) : List Bool := powW s a (2 ^ s - 2)

/-- The zero word of length `s`. -/
def zeroW (s : ℕ) : List Bool := List.replicate s false

/-- The `t`-th unit word of length `s` (coordinate vector of the `t`-th basis element). -/
def unitW (s t : ℕ) : List Bool := (List.replicate s false).set t true

/-- Horner's rule: the value at `a` of the polynomial with coefficient words `cs`. -/
def evalW (s : ℕ) (cs : List (List Bool)) (a : List Bool) : List Bool :=
  cs.foldr (fun c acc => addW s c (mulW s acc a)) (zeroW s)

/-- Normalize a word to length `s` (missing bits `false`). -/
def normW (s : ℕ) (a : List Bool) : List Bool := List.ofFn fun t : Fin s => a.getD t false

/-- The polynomial `Σ_j c_j X^j` over `GF(2^s)` of a list of coefficient words (constant term
first). -/
noncomputable def polyOfWords {s : ℕ} (hs : s ≠ 0) :
    List (List Bool) → Polynomial (Cslib.BinaryField s)
  | [] => 0
  | c :: cs => Polynomial.C (fieldOfBits (basis hs) c) + Polynomial.X * polyOfWords hs cs

/-- The coordinate word of a field element. -/
noncomputable def wordOf {s : ℕ} (hs : s ≠ 0) (y : Cslib.BinaryField s) : List Bool :=
  List.ofFn (equivBits hs y)

variable {s : ℕ} (hs : s ≠ 0)

/-- `addW` computes the sum of the field elements. -/
theorem fob_addW (a b : List Bool) :
    fieldOfBits (basis hs) (addW s a b) = fieldOfBits (basis hs) a + fieldOfBits (basis hs) b := by
  rw [addW, fieldOfBits_listXor]
  simp

/-- `mulW` computes the product of the field elements. -/
theorem fob_mulW (a b : List Bool) :
    fieldOfBits (basis hs) (mulW s a b) = fieldOfBits (basis hs) a * fieldOfBits (basis hs) b := by
  exact fieldOfBits_fieldMul (isMulTable_fieldTable hs) a b

/-- `powW` computes powers. -/
theorem fob_powW (a : List Bool) (i : ℕ) :
    fieldOfBits (basis hs) (powW s a i) = fieldOfBits (basis hs) a ^ i := by
  exact fieldOfBits_powerWord hs a i

/-- `invW` computes the inverse of a nonzero element. -/
theorem fob_invW {a : List Bool} (ha : fieldOfBits (basis hs) a ≠ 0) :
    fieldOfBits (basis hs) (invW s a) = (fieldOfBits (basis hs) a)⁻¹ := by
  change fieldOfBits (basis hs) (powerWord (fieldTable s) a (2 ^ s - 2)) = _
  rw [fieldOfBits_powerWord hs]
  rw [← Cslib.BinaryField.card hs]
  exact FiniteField.pow_card_sub_two_eq_inv (fieldOfBits (basis hs) a) ha

/-- The zero word represents `0`. -/
theorem fob_zeroW : fieldOfBits (basis hs) (zeroW s) = 0 := by
  rw [← fieldOfBits_nil (basis hs), fieldOfBits_basis, fieldOfBits_basis]
  congr 1
  funext i
  simp [zeroW]

/-- The unit word `unitW s 0` represents `1`. -/
theorem fob_unitW_zero : fieldOfBits (basis hs) (unitW s 0) = 1 := by
  rw [← Cslib.BinaryField.fieldOfBits_one hs]
  simp only [Cslib.BinaryField.fieldOfBits_basis]
  apply congrArg (Cslib.BinaryField.equivBits hs).symm
  funext j
  by_cases hj : (j : ℕ) = 0
  · have hj' : j = ⟨0, Nat.pos_of_ne_zero hs⟩ := Fin.ext hj
    subst j
    simp [unitW, Nat.pos_of_ne_zero hs]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hlt : k + 1 < s := by omega
    have hj' : j = ⟨k + 1, hlt⟩ := Fin.ext hk
    subst j
    simp [unitW]

/-- The unit word `unitW s t` represents the `t`-th basis element. -/
theorem fob_unitW {t : ℕ} (ht : t < s) : fieldOfBits (basis hs) (unitW s t) = basis hs ⟨t, ht⟩ := by
  rw [fieldOfBits_basis hs, BinaryField.equivBits_symm_apply hs]
  rw [Fintype.sum_eq_single ⟨t, ht⟩]
  · change Cslib.BitString.bitEquiv.symm
      (((List.replicate s false).set t true).getD t false) • basis hs ⟨t, ht⟩ = _
    rw [List.getD_set_self (by simp [ht])]
    simp [Cslib.BitString.bitEquiv_symm_true]
  · intro j hj
    have hne : t ≠ (j : ℕ) := by
      intro h
      exact hj (Fin.ext h.symm)
    change Cslib.BitString.bitEquiv.symm
      (((List.replicate s false).set t true).getD j false) • basis hs j = 0
    rw [List.getD_set_ne hne]
    simp [Cslib.BitString.bitEquiv_symm_false]

/-- Normalizing a word does not change the element it represents. -/
theorem fob_normW (a : List Bool) :
    fieldOfBits (basis hs) (normW s a) = fieldOfBits (basis hs) a := by
  rw [fieldOfBits_basis, fieldOfBits_basis]
  congr 1
  funext i
  simp [normW]

/-- Horner evaluation on words computes polynomial evaluation. -/
theorem fob_evalW (cs : List (List Bool)) (a : List Bool) :
    fieldOfBits (basis hs) (evalW s cs a) =
      (polyOfWords hs cs).eval (fieldOfBits (basis hs) a) := by
  induction cs with
  | nil =>
      simp [evalW, polyOfWords, fob_zeroW hs]
  | cons c cs ih =>
      change fieldOfBits (basis hs)
          (addW s c (mulW s (evalW s cs a) a)) =
        (Polynomial.C (fieldOfBits (basis hs) c) +
          Polynomial.X * polyOfWords hs cs).eval (fieldOfBits (basis hs) a)
      rw [fob_addW hs, fob_mulW hs, ih]
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
      ring

/-- `addW` returns a word of length `s`. -/
theorem length_addW (a b : List Bool) : (addW s a b).length = s := by
  exact Cslib.BitString.length_listXor s [a, b]

/-- `mulW` returns a word of length `s`. -/
theorem length_mulW (a b : List Bool) : (mulW s a b).length = s := by
  rw [mulW, length_fieldMul]
  by_cases hs : s = 0
  · subst s
    have hcode : leastIrreducibleCode 2 0 < 2 := by
      unfold leastIrreducibleCode
      cases hfind : (List.range 2).find?
          (fun m => Nat.log 2 m == 0 && isIrreducibleCode m) with
      | none => simp
      | some m =>
        have hm : m ∈ List.range 2 := List.mem_of_find?_eq_some hfind
        simpa using List.mem_range.mp hm
    have hbits : (modulusBits 0).length ≤ 1 := by
      change (leastIrreducibleCode 2 0).bits.length ≤ 1
      rw [Nat.size_eq_bits_len]
      apply Nat.size_le.2
      simpa using hcode
    simpa [fieldTable, powerMulTable] using Nat.sub_eq_zero_of_le hbits
  · exact (isMulTable_fieldTable hs).1

/-- `evalW` returns a word of length `s`. -/
theorem length_evalW (cs : List (List Bool)) (a : List Bool) : (evalW s cs a).length = s := by
  cases cs with
  | nil => simp [evalW, zeroW]
  | cons c cs => simp [evalW, addW]

/-- Words of length `s` are determined by the field elements they represent. -/
theorem word_ext {a b : List Bool} (ha : a.length = s) (hb : b.length = s)
    (h : fieldOfBits (basis hs) a = fieldOfBits (basis hs) b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hia hib
  have his : i < s := by omega
  have hbit := congrArg (fun z => equivBits hs z ⟨i, his⟩) h
  rw [equivBits_fieldOfBits, equivBits_fieldOfBits] at hbit
  simpa only [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hib] using hbit

/-- `wordOf y` represents `y`. -/
theorem fob_wordOf (y : Cslib.BinaryField s) : fieldOfBits (basis hs) (wordOf hs y) = y := by
  simp [wordOf, fieldOfBits_ofFn]

/-- `wordOf y` has length `s`. -/
theorem length_wordOf (y : Cslib.BinaryField s) : (wordOf hs y).length = s := by
  simp [wordOf]

/-- A word of length `s` represents `0` iff all its bits are `false`. -/
theorem fob_eq_zero_iff {a : List Bool} (ha : a.length = s) :
    fieldOfBits (basis hs) a = 0 ↔ a.any id = false := by
  constructor
  · intro h
    have hbit (i : Fin s) : a.getD i false = false := by
      have hcoord : (basis hs).repr (fieldOfBits (basis hs) a) i = 0 := by
        rw [h]
        simp
      have hcoord' : Cslib.BitString.bitEquiv.symm (a.getD i false) = 0 := by
        simpa only [repr_fieldOfBits, Pi.zero_apply] using hcoord
      calc
        a.getD i false = Cslib.BitString.bitEquiv
            (Cslib.BitString.bitEquiv.symm (a.getD i false)) := by simp
        _ = Cslib.BitString.bitEquiv 0 := congrArg Cslib.BitString.bitEquiv hcoord'
        _ = false := by decide
    apply List.any_eq_false.mpr
    intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have hfalse := hbit ⟨i, by omega⟩
    rw [List.getD_eq_getElem _ _ (by omega)] at hfalse
    simp [hfalse]
  · intro h
    have hbit (i : Fin s) : a.getD i false = false := by
      have hi : i.val < a.length := by omega
      have hmem : a.getD i false ∈ a := by
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      simpa using (List.any_eq_false.mp h _ hmem)
    apply (basis hs).repr.injective
    ext i
    rw [repr_fieldOfBits, hbit i]
    simp

/-- The coefficient `j` of `polyOfWords cs` is the element of the word `j` of `cs`. -/
theorem coeff_polyOfWords (cs : List (List Bool)) (j : ℕ) :
    (polyOfWords hs cs).coeff j = fieldOfBits (basis hs) (cs.getD j []) := by
  induction cs generalizing j with
  | nil =>
      simp [polyOfWords]
  | cons c cs ih =>
      cases j with
      | zero =>
          simp [polyOfWords]
      | succ j =>
          simpa [polyOfWords] using ih j

/-- `polyOfWords cs` has degree less than `|cs|`. -/
theorem degree_polyOfWords_lt (cs : List (List Bool)) :
    (polyOfWords hs cs).degree < cs.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_polyOfWords]
  rw [List.getD_eq_default (l := cs) (d := []) hj, Cslib.BinaryField.fieldOfBits_nil]

/-- Truncating the coefficient list beyond the degree does not change the polynomial. -/
theorem polyOfWords_take {cs : List (List Bool)} {d : ℕ}
    (h : (polyOfWords hs cs).degree < d) : polyOfWords hs (cs.take d) = polyOfWords hs cs := by
  apply AddMonoidAlgebra.ext
  ext j
  rw [coeff_polyOfWords hs (cs.take d) j, coeff_polyOfWords hs cs j]
  by_cases hj : j < d
  · have hget : (cs.take d).getD j [] = cs.getD j [] := by
      simpa using (List.getD_take_drop cs 0 (w := d) (i := j) hj ([] : List Bool))
    rw [hget]
  · have hzero : (polyOfWords hs cs).coeff j = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero _ _).mp h j (by omega)
    rw [coeff_polyOfWords hs cs j] at hzero
    have htake : (cs.take d).getD j [] = [] := by
      apply List.getD_eq_default
      simp only [List.length_take]
      omega
    rw [htake, Cslib.BinaryField.fieldOfBits_nil]
    exact hzero.symm

end WordArith

/-! ### The concatenated code -/

/-- Symbol `j` of `x`: the `s` bits of `x` from position `j s` (`false` beyond the end). -/
def chunkW (s : ℕ) (x : List Bool) (j : ℕ) : List Bool :=
  List.ofFn fun t : Fin s => x.getD (j * s + t) false

/-- The `k` coefficient words of the message polynomial of `x`. -/
def msgWords (P : NWParams) (x : List Bool) : List (List Bool) :=
  (List.range P.numCoeffs).map (chunkW P.fieldDeg x)

/-- The message of length `msgLen` read back from coefficient words. -/
def msgOfWords (P : NWParams) (cs : List (List Bool)) : List Bool :=
  (List.range P.msgLen).map fun i =>
    (cs.getD (i / P.fieldDeg) []).getD (i % P.fieldDeg) false

/-- The codeword bit of `x` at the point `u`: the inner product of the word of `P_x(α)` with `r`,
where `α` and `r` are the first and the second `s` bits of `u`. -/
def codeBit (P : NWParams) (x u : List Bool) : Bool :=
  Cslib.BitString.listDot (evalW P.fieldDeg (msgWords P x) (u.take P.fieldDeg))
    ((u.drop P.fieldDeg).take P.fieldDeg)

/-- The concatenated Reed–Solomon ∘ Hadamard code of `x`, as a Boolean function on
`{0,1}^blockLen`. -/
def codeFn (P : NWParams) (x : List Bool) : (Fin P.blockLen → Bool) → Bool :=
  fun u => codeBit P x (List.ofFn u)

/-- The message polynomial `P_x = Σ_{j < k} symbol_j X^j` over `GF(2^s)`. -/
noncomputable def msgPoly (P : NWParams) (hs : P.fieldDeg ≠ 0) (x : List Bool) :
    Polynomial (Cslib.BinaryField P.fieldDeg) :=
  polyOfWords hs (msgWords P x)

/-- The message polynomial has degree less than `k`. -/
theorem degree_msgPoly_lt (P : NWParams) (hs : P.fieldDeg ≠ 0) (x : List Bool) :
    (msgPoly P hs x).degree < P.numCoeffs := by
  simpa only [msgPoly, msgWords, List.length_map, List.length_range] using
    degree_polyOfWords_lt hs (msgWords P x)

/-- The codeword bit is the inner product of the word of `P_x(α)` with `r`. -/
theorem codeBit_eq (P : NWParams) (hs : P.fieldDeg ≠ 0) (x u : List Bool) :
    codeBit P x u = Cslib.BitString.listDot
      (wordOf hs ((msgPoly P hs x).eval
        (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) (u.take P.fieldDeg))))
      ((u.drop P.fieldDeg).take P.fieldDeg) := by
  unfold codeBit
  congr 1
  apply word_ext hs (length_evalW (msgWords P x) (u.take P.fieldDeg))
    (length_wordOf hs _)
  calc
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs)
        (evalW P.fieldDeg (msgWords P x) (u.take P.fieldDeg)) =
      (polyOfWords hs (msgWords P x)).eval
        (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) (u.take P.fieldDeg)) :=
          fob_evalW hs (msgWords P x) (u.take P.fieldDeg)
    _ = (msgPoly P hs x).eval
        (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) (u.take P.fieldDeg)) := rfl
    _ = Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs)
        (wordOf hs ((msgPoly P hs x).eval
          (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) (u.take P.fieldDeg)))) :=
          (fob_wordOf hs _).symm

/-- Reading the message back from its own coefficient words gives `x`. -/
theorem msgOfWords_msgWords {P : NWParams} (hP : P.Valid) {x : List Bool}
    (hx : x.length = P.msgLen) : msgOfWords P (msgWords P x) = x := by
  rcases hP with ⟨_, hb, _, _⟩
  have hs : 1 ≤ P.fieldDeg := by
    dsimp [NWParams.fieldDeg]
    omega
  have hmsg : P.msgLen ≤ P.numCoeffs * P.fieldDeg := by
    change P.msgLen ≤ ((P.msgLen + P.fieldDeg - 1) / P.fieldDeg) * P.fieldDeg
    have hdiv : ((P.msgLen + P.fieldDeg - 1) / P.fieldDeg) * P.fieldDeg +
        (P.msgLen + P.fieldDeg - 1) % P.fieldDeg = P.msgLen + P.fieldDeg - 1 :=
      Nat.div_add_mod' (P.msgLen + P.fieldDeg - 1) P.fieldDeg
    have hmod : (P.msgLen + P.fieldDeg - 1) % P.fieldDeg < P.fieldDeg :=
      Nat.mod_lt _ (by omega)
    omega
  apply List.ext_getElem
  · simp [msgOfWords, hx]
  · intro i hiL hiR
    have hi : i < P.msgLen := by simpa [msgOfWords] using hiL
    have hcoeff : i / P.fieldDeg < P.numCoeffs := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      exact lt_of_lt_of_le hi hmsg
    have hbit : i % P.fieldDeg < P.fieldDeg := Nat.mod_lt _ (by omega)
    simp only [msgOfWords, List.getElem_map, List.getElem_range]
    unfold msgWords
    rw [List.getD_map_range _ _ hcoeff]
    unfold chunkW
    rw [List.getD_ofFn_of_lt _ hbit false, Nat.div_add_mod']
    exact List.getD_eq_getElem _ _ hiR

/-- Coefficient words of the message polynomial of `x` give back `x`. -/
theorem msgOfWords_eq_of_polyOfWords {P : NWParams} (hP : P.Valid) (hs : P.fieldDeg ≠ 0)
    {x : List Bool} (hx : x.length = P.msgLen) {cs : List (List Bool)}
    (hpoly : polyOfWords hs cs = msgPoly P hs x) :
    msgOfWords P cs = x := by
  rcases hP with ⟨_, hblock, _, _⟩
  have hpos : 0 < P.fieldDeg := by
    change 0 < P.blockLen / 2
    omega
  have hmsgBound : P.msgLen ≤ P.numCoeffs * P.fieldDeg := by
    have hdiv :
        P.numCoeffs * P.fieldDeg +
            (P.msgLen + P.fieldDeg - 1) % P.fieldDeg =
          P.msgLen + P.fieldDeg - 1 := by
      simpa [NWParams.numCoeffs, Nat.mul_comm] using
        (Nat.div_add_mod' (P.msgLen + P.fieldDeg - 1) P.fieldDeg)
    have hmod := Nat.mod_lt (P.msgLen + P.fieldDeg - 1) hpos
    omega
  have hfieldEq (j : ℕ) :
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) (cs.getD j []) =
        Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs)
          ((msgWords P x).getD j []) := by
    calc
      _ = (polyOfWords hs cs).coeff j := (coeff_polyOfWords hs cs j).symm
      _ = (msgPoly P hs x).coeff j := by rw [hpoly]
      _ = (polyOfWords hs (msgWords P x)).coeff j := rfl
      _ = _ := coeff_polyOfWords hs (msgWords P x) j
  have hread (i : ℕ) :
      (cs.getD (i / P.fieldDeg) []).getD (i % P.fieldDeg) false =
        ((msgWords P x).getD (i / P.fieldDeg) []).getD (i % P.fieldDeg) false := by
    let j := i / P.fieldDeg
    let t := i % P.fieldDeg
    have ht : t < P.fieldDeg := by
      dsimp [t]
      exact Nat.mod_lt _ hpos
    have hbits : (cs.getD j []).getD t false =
        ((msgWords P x).getD j []).getD t false := by
      have h := congrArg
        (fun y : Cslib.BinaryField P.fieldDeg =>
          Cslib.BinaryField.equivBits hs y ⟨t, ht⟩) (hfieldEq j)
      rw [Cslib.BinaryField.equivBits_fieldOfBits hs _ ⟨t, ht⟩,
        Cslib.BinaryField.equivBits_fieldOfBits hs _ ⟨t, ht⟩] at h
      simpa using h
    simpa [j, t] using hbits
  have hsame : msgOfWords P cs = msgOfWords P (msgWords P x) := by
    change (List.range P.msgLen).map
        (fun i => (cs.getD (i / P.fieldDeg) []).getD (i % P.fieldDeg) false) =
      (List.range P.msgLen).map
        (fun i => ((msgWords P x).getD (i / P.fieldDeg) []).getD
          (i % P.fieldDeg) false)
    apply List.map_congr_left
    intro i hi
    exact hread i
  have hround : msgOfWords P (msgWords P x) = x := by
    calc
      _ = (List.range P.msgLen).map (fun i =>
          ((msgWords P x).getD (i / P.fieldDeg) []).getD
            (i % P.fieldDeg) false) := rfl
      _ = (List.range P.msgLen).map (x.getD · false) := by
        apply List.map_congr_left
        intro i hi
        have hi : i < P.msgLen := List.mem_range.mp hi
        let j := i / P.fieldDeg
        let t := i % P.fieldDeg
        have hj : j < P.numCoeffs := by
          dsimp [j]
          apply (Nat.div_lt_iff_lt_mul hpos).2
          exact hi.trans_le hmsgBound
        have ht : t < P.fieldDeg := by
          dsimp [t]
          exact Nat.mod_lt _ hpos
        have hword : (msgWords P x).getD j [] = chunkW P.fieldDeg x j := by
          change ((List.range P.numCoeffs).map (chunkW P.fieldDeg x)).getD j [] = _
          rw [List.getD_eq_getElem _ _ (by simp [hj])]
          simp
        have hindex : j * P.fieldDeg + t = i := by
          dsimp [j, t]
          exact Nat.div_add_mod' i P.fieldDeg
        have hchunk : (chunkW P.fieldDeg x j).getD t false = x.getD i false := by
          change (List.ofFn (fun u : Fin P.fieldDeg =>
            x.getD (j * P.fieldDeg + (u : ℕ)) false)).getD t false = _
          rw [List.getD_ofFn_of_lt _ ht false, hindex]
        change ((msgWords P x).getD j []).getD t false = x.getD i false
        rw [hword, hchunk]
      _ = x := by
        apply List.ext_getElem
        · simp [hx]
        · intro i hi₁ hi₂
          simp only [List.getElem_map, List.getElem_range]
          exact List.getD_eq_getElem _ _ hi₂
  exact hsame.trans hround

/-- The field table computes the field element used by `computableInPolyTime_codeBit`.
multiplication table used by the word arithmetic. -/
private theorem computableInPolyTime_codeBit_fieldTable {α : Type}
    {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hbl : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).blockLen) input
      Turing.MultiTapeTM.encUnary)
    (hB : Turing.MultiTapeTM.ComputableInPolyTime B input Turing.MultiTapeTM.encUnary)
    (hle : ∀ a, 2 ^ (P a).blockLen ≤ B a) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => Cslib.BinaryField.fieldTable (P a).fieldDeg) input Cslib.BinaryField.encTable := by
  let hb : Turing.MultiTapeTM.ComputableInPolyTime (fun a => 2 * B a + 2) input
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hB)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hwidth : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).fieldDeg) input Turing.MultiTapeTM.encUnary := by
    simpa [NWParams.fieldDeg] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hbl
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hbound : ∀ a, 2 ^ ((P a).fieldDeg + 1) ≤ 2 * B a + 2 := by
    intro a
    have hexp : (P a).fieldDeg + 1 ≤ (P a).blockLen + 1 := by
      change (P a).blockLen / 2 + 1 ≤ (P a).blockLen + 1
      exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
    calc
      2 ^ ((P a).fieldDeg + 1) ≤ 2 ^ ((P a).blockLen + 1) := hp
      _ = 2 * 2 ^ (P a).blockLen := by rw [Nat.pow_succ]; omega
      _ ≤ 2 * B a := Nat.mul_le_mul_left 2 (hle a)
      _ ≤ 2 * B a + 2 := Nat.le_add_right _ _
  exact Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_fieldTable_bounded
    hwidth hb hbound

/-- The message words used by `computableInPolyTime_codeBit` have the required length.
coefficient words from the message and the unary message and block lengths. -/
private theorem computableInPolyTime_codeBit_msgWords {α : Type}
    {input : α ↪ List Bool} {P : α → NWParams} {x : α → List Bool}
    (hml : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).msgLen) input
      Turing.MultiTapeTM.encUnary)
    (hbl : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).blockLen) input
      Turing.MultiTapeTM.encUnary)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => msgWords (P a) (x a)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  have hs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).fieldDeg) input Turing.MultiTapeTM.encUnary := by
    simpa [NWParams.fieldDeg] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hbl
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hk : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).numCoeffs) input Turing.MultiTapeTM.encUnary := by
    simpa [NWParams.numCoeffs] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hml hs)
          (Turing.MultiTapeTM.ComputableInPolyTime.const 1)) hs
  have houter := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hk
  have hsQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α × ℕ => (P q.1).fieldDeg)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary :=
    hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hinner := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hsQ
  have hgetWord : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => x q.1.1 |>.getD
        (q.1.2 * (P q.1.1).fieldDeg + q.2) false)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool := by
    have hxD := hx.comp ((Turing.MultiTapeTM.ComputableInPolyTime.fst input
      Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst
          (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary))
    have hjD := (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
    have hsD := hs.comp ((Turing.MultiTapeTM.ComputableInPolyTime.fst input
      Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst
          (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary))
    have htD := Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary
    have hindex := Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hjD hsD) htD
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hxD hindex false
  have hchunk : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α × ℕ => chunkW (P q.1).fieldDeg (x q.1) q.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits := by
    have hmap := Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
      (enc := Turing.MultiTapeTM.encUnary)
      (f := fun q t => (x q.1).getD (q.2 * (P q.1).fieldDeg + t) false)
      hinner hgetWord
    convert hmap using 1
    funext q
    simp [chunkW, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range]
  have hwords := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (encA := Turing.MultiTapeTM.encUnary) (encB := Turing.MultiTapeTM.encBits)
    (f := fun a j => chunkW (P a).fieldDeg (x a) j) houter hchunk
  simpa [msgWords, NWParams.numCoeffs, NWParams.fieldDeg] using hwords

/-- If `msgLen`, `blockLen` and a budget `B ≥ 2 ^ blockLen` are polynomial-time in unary and
`x`, `u` in bits, the codeword bit `codeBit P x u` is computable in polynomial time. -/
theorem computableInPolyTime_codeBit {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {x u : α → List Bool} {B : α → ℕ}
    (hml : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).msgLen) input
      Turing.MultiTapeTM.encUnary)
    (hbl : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).blockLen) input
      Turing.MultiTapeTM.encUnary)
    (hB : Turing.MultiTapeTM.ComputableInPolyTime B input Turing.MultiTapeTM.encUnary)
    (hle : ∀ a, 2 ^ (P a).blockLen ≤ B a)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x input Turing.MultiTapeTM.encBits)
    (hu : Turing.MultiTapeTM.ComputableInPolyTime u input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => codeBit (P a) (x a) (u a)) input
      Turing.MultiTapeTM.encBool := by
  have htable := computableInPolyTime_codeBit_fieldTable hbl hB hle
  have hwords := computableInPolyTime_codeBit_msgWords hml hbl hx
  have hs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).fieldDeg) input Turing.MultiTapeTM.encUnary := by
    simpa [NWParams.fieldDeg] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hbl
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hpoint : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (u a).take (P a).fieldDeg) input Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hu hs
  have hlist : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (msgWords (P a) (x a)).reverse) input
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.listReverse Turing.MultiTapeTM.encBits).comp hwords
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => zeroW (P a).fieldDeg) input Turing.MultiTapeTM.encBits := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => List.replicate (P a).fieldDeg false) input Turing.MultiTapeTM.encBits
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hs
  let encQ := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encBits
  let encStep := Turing.MultiTapeTM.encProd encQ Turing.MultiTapeTM.encBits
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        Cslib.BitString.listXor (P q.1.1).fieldDeg
          [q.2,
            Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (P q.1.1).fieldDeg)
              q.1.2 ((u q.1.1).take (P q.1.1).fieldDeg)]) encStep
        Turing.MultiTapeTM.encBits := by
    have hfst := Turing.MultiTapeTM.ComputableInPolyTime.fst encQ Turing.MultiTapeTM.encBits
    have hparam :=
      (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encBits).comp hfst
    have hacc :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encBits).comp hfst
    have hc := Turing.MultiTapeTM.ComputableInPolyTime.snd encQ Turing.MultiTapeTM.encBits
    have hsStep := hs.comp hparam
    have htabStep := htable.comp hparam
    have hpointStep := hpoint.comp hparam
    have hmul :=
      Cslib.BinaryField.computableInPolyTime_fieldMul' htabStep hacc hpointStep
    have hsingleton :=
      (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hmul.prod (Turing.MultiTapeTM.ComputableInPolyTime.const []))
    have hterms := (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hc.prod hsingleton)
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsXorWithInput hsStep hterms
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := input) (encA := Turing.MultiTapeTM.encBits)
    (encL := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
    (encB := Turing.MultiTapeTM.encBits)
    (list := fun a => (msgWords (P a) (x a)).reverse)
    (init := fun a => zeroW (P a).fieldDeg)
    (step := fun a acc c => Cslib.BitString.listXor (P a).fieldDeg
      [c, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (P a).fieldDeg)
        acc ((u a).take (P a).fieldDeg)])
    hinit ⟨hlist, hstep, inferInstance, inferInstance⟩
    (growth := fun a => (P a).fieldDeg)
    ⟨hs.polyBounded, fun a state c _ => by
      simp [Cslib.BitString.length_listXor]⟩
  have heq (a : α) : evalW (P a).fieldDeg (msgWords (P a) (x a))
      ((u a).take (P a).fieldDeg) =
      ((msgWords (P a) (x a)).reverse.foldl
        (fun acc c => Cslib.BitString.listXor (P a).fieldDeg
          [c, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (P a).fieldDeg)
            acc ((u a).take (P a).fieldDeg)])
        (zeroW (P a).fieldDeg)) := by
    unfold evalW
    rw [List.foldr_eq_foldl_reverse]
    rfl
  have heval := hfold.of_enc_eq (encD := Turing.MultiTapeTM.encBits)
    (g := fun a => evalW (P a).fieldDeg (msgWords (P a) (x a))
      ((u a).take (P a).fieldDeg)) heq
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (u a).drop (P a).fieldDeg) input Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hu hs
  have hsecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => ((u a).drop (P a).fieldDeg).take (P a).fieldDeg) input
        Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput htail hs
  simpa [codeBit] using
    Turing.MultiTapeTM.ComputableInPolyTime.bitsListDot heval hsecond

/-! ### Inner list decoding -/

/-- The table of a received word: every point of `{0,1}^blockLen` with its value. -/
def wordTable (P : NWParams) (g : List Bool → Bool) : List (List Bool × Bool) :=
  (allWords P.blockLen).map fun u => (u, g u)

/-- The number of points `u` with prefix `α` at which the received value equals `⟨β, r(u)⟩`. -/
def blockAgree (P : NWParams) (tbl : List (List Bool × Bool)) (α β : List Bool) : ℕ :=
  tbl.countP fun e => decide (e.1.take P.fieldDeg = α) &&
    (e.2 == Cslib.BitString.listDot β ((e.1.drop P.fieldDeg).take P.fieldDeg))

/-- The inner list of the block `α`: the words `β` of length `s` with
`(E + 1) M ≤ 2 E · blockAgree α β`, i.e. agreement at least `1/2 + 1/(2E)` of the block. -/
def innerList (P : NWParams) (tbl : List (List Bool × Bool)) (α : List Bool) : List (List Bool) :=
  (allWords P.fieldDeg).filter fun β =>
    decide ((P.advInv + 1) * P.blockPts ≤ 2 * P.advInv * blockAgree P tbl α β)

/-- All pairs `(α, β)` with `β` in the inner list of `α`. -/
def pairList (P : NWParams) (tbl : List (List Bool × Bool)) : List (List Bool × List Bool) :=
  (allWords P.fieldDeg).flatMap fun α => (innerList P tbl α).map fun β => (α, β)

/-- The pair list has no repetitions. -/
theorem nodup_pairList (P : NWParams) (tbl : List (List Bool × Bool)) :
    (pairList P tbl).Nodup := by
  classical
  have hwords : ∀ n, (allWords n).Nodup := by
    intro n
    induction n with
    | zero => simp [allWords]
    | succ n ih =>
      rw [allWords]
      apply List.nodup_flatMap.mpr
      constructor
      · intro w hw
        simp
      · apply ih.imp
        intro w w' hne
        apply List.disjoint_left.mpr
        intro x hx hx'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
        rcases hx with hx | hx <;> rcases hx' with hx' | hx'
        · apply hne
          exact (List.cons.inj (hx.symm.trans hx')).2
        · cases (List.cons.inj (hx.symm.trans hx')).1
        · cases (List.cons.inj (hx.symm.trans hx')).1
        · apply hne
          exact (List.cons.inj (hx.symm.trans hx')).2
  unfold pairList
  apply List.nodup_flatMap.mpr
  constructor
  · intro α hα
    exact (List.Nodup.filter _ (hwords P.fieldDeg)).map
      (fun β β' h => (Prod.mk.inj h).2)
  · apply (hwords P.fieldDeg).imp
    intro α α' hne
    apply List.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hp
    obtain ⟨β', hβ', heq⟩ := List.mem_map.mp hp'
    exact hne (congrArg Prod.fst heq).symm

/-- Membership in the pair list. -/
theorem mem_pairList {P : NWParams} {tbl : List (List Bool × Bool)} {p : List Bool × List Bool} :
    p ∈ pairList P tbl ↔ p.1.length = P.fieldDeg ∧ p.2 ∈ innerList P tbl p.1 := by
  constructor
  · intro hp
    simp only [pairList, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨α, hα, β, hβ, hpair⟩
    have hfst : α = p.1 := congrArg Prod.fst hpair
    have hsnd : β = p.2 := congrArg Prod.snd hpair
    constructor
    · rw [← hfst]
      exact mem_allWords.mp hα
    · rw [← hfst, ← hsnd]
      exact hβ
  · rintro ⟨hlen, hβ⟩
    have hα : p.1 ∈ allWords P.fieldDeg := mem_allWords.mpr hlen
    simp only [pairList, List.mem_flatMap, List.mem_map]
    exact ⟨p.1, hα, p.2, hβ, rfl⟩

/-- Reindexing the points in a block bounds the prefix contribution to `length_innerList_lt`.
tail after its prefix. A prefix of the wrong length has no points in the table. -/
private theorem length_innerList_lt_prefixCount {P : NWParams}
    (g : List Bool → Bool) (α β : List Bool) :
    blockAgree P (wordTable P g) α β =
      if α.length = P.fieldDeg then
        (Finset.univ.filter fun v : Fin (P.blockLen - P.fieldDeg) → Bool =>
          g (α ++ List.ofFn v) =
            Cslib.BitString.listDot β ((List.ofFn v).take P.fieldDeg)).card
      else 0 := by
  classical
  have hsn : P.fieldDeg ≤ P.blockLen := by
    change P.blockLen / 2 ≤ P.blockLen
    exact Nat.div_le_self _ _
  have hlen : P.fieldDeg + (P.blockLen - P.fieldDeg) = P.blockLen := by omega
  unfold blockAgree wordTable
  rw [List.countP_map, countP_allWords]
  simp only [Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  by_cases hα : α.length = P.fieldDeg
  · let fromTail (v : Fin (P.blockLen - P.fieldDeg) → Bool) :
        Fin P.blockLen → Bool := fun i => (α ++ List.ofFn v).getD i false
    let toTail (u : Fin P.blockLen → Bool) :
        Fin (P.blockLen - P.fieldDeg) → Bool :=
      fun i => ((List.ofFn u).drop P.fieldDeg).getD i false
    let left : Finset (Fin P.blockLen → Bool) := Finset.univ.filter fun u =>
      (List.ofFn u).take P.fieldDeg = α ∧
        g (List.ofFn u) =
          Cslib.BitString.listDot β ((List.ofFn u).drop P.fieldDeg |>.take P.fieldDeg)
    let right : Finset (Fin (P.blockLen - P.fieldDeg) → Bool) := Finset.univ.filter fun v =>
      g (α ++ List.ofFn v) =
        Cslib.BitString.listDot β ((List.ofFn v).take P.fieldDeg)
    have hfrom (v : Fin (P.blockLen - P.fieldDeg) → Bool) :
        List.ofFn (fromTail v) = α ++ List.ofFn v := by
      apply List.ofFn_getD_eq_of_length false
      simp only [List.length_append, List.length_ofFn, hα]
      exact hlen
    have hto (u : Fin P.blockLen → Bool) :
        List.ofFn (toTail u) = (List.ofFn u).drop P.fieldDeg := by
      apply List.ofFn_getD_eq_of_length false
      simp [List.length_drop, List.length_ofFn]
    have hfull (u : Fin P.blockLen → Bool)
        (hpre : (List.ofFn u).take P.fieldDeg = α) :
        α ++ List.ofFn (toTail u) = List.ofFn u := by
      calc
        α ++ List.ofFn (toTail u) =
            (List.ofFn u).take P.fieldDeg ++ (List.ofFn u).drop P.fieldDeg := by
              rw [← hpre, hto]
        _ = List.ofFn u := List.take_append_drop _ _
    have hdecode (v : Fin (P.blockLen - P.fieldDeg) → Bool) : toTail (fromTail v) = v := by
      apply List.ofFn_injective
      calc
        List.ofFn (toTail (fromTail v)) =
            (List.ofFn (fromTail v)).drop P.fieldDeg := hto _
        _ = (α ++ List.ofFn v).drop P.fieldDeg := by rw [hfrom]
        _ = List.ofFn v := List.drop_left' hα
    have hencode (u : Fin P.blockLen → Bool)
        (hpre : (List.ofFn u).take P.fieldDeg = α) : fromTail (toTail u) = u := by
      apply List.ofFn_injective
      calc
        List.ofFn (fromTail (toTail u)) = α ++ List.ofFn (toTail u) := hfrom _
        _ = List.ofFn u := hfull u hpre
    have hcard : left.card = right.card := by
      apply Finset.card_bij' (fun u _ => toTail u) (fun v _ => fromTail v)
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hpre, heq⟩
        apply Finset.mem_filter.mpr
        constructor
        · simp
        · rw [hfull u hpre, hto]
          exact heq
      · intro v hv
        have heq := (Finset.mem_filter.mp hv).2
        apply Finset.mem_filter.mpr
        constructor
        · simp
        · constructor
          · rw [hfrom]
            exact List.take_left' hα
          · rw [hfrom, List.drop_left' hα]
            exact heq
      · intro u hu
        exact hencode u ((Finset.mem_filter.mp hu).2.1)
      · intro v hv
        exact hdecode v
    simpa [left, right, hα] using hcard
  · simp only [ite_eq_right hα]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro u _ h
    have hlen' := congrArg List.length h.1
    simp only [List.length_take, List.length_ofFn] at hlen'
    rw [Nat.min_eq_left hsn] at hlen'
    exact hα hlen'.symm

/-- Distinct inner words have exactly
half-distance on the tails of a block. -/
private theorem length_innerList_lt_hadamardDistance {P : NWParams}
    (hP : P.Valid) {i j : Fin P.fieldDeg → Bool} (hij : i ≠ j) :
    2 * hammingDist
        (fun v : Fin (P.blockLen - P.fieldDeg) → Bool =>
          Cslib.BitString.listDot (List.ofFn i) ((List.ofFn v).take P.fieldDeg))
        (fun v : Fin (P.blockLen - P.fieldDeg) → Bool =>
          Cslib.BitString.listDot (List.ofFn j) ((List.ofFn v).take P.fieldDeg)) =
      2 ^ (P.blockLen - P.fieldDeg) := by
  classical
  let s := P.fieldDeg
  let e := P.blockLen - P.fieldDeg
  have hblock : 2 ≤ P.blockLen := hP.2.1
  have hse : s ≤ e := by
    change P.blockLen / 2 ≤ P.blockLen - P.blockLen / 2
    omega
  have hepos : 0 < e := by
    have hspos : 1 ≤ P.fieldDeg := by
      change 1 ≤ P.blockLen / 2
      omega
    dsimp [e]
    omega
  let pad (x : Fin s → Bool) : Fin e → Bool := fun k =>
    if hk : k.val < s then x ⟨k.val, hk⟩ else false
  have heval (x : Fin s → Bool) (v : Fin e → Bool) :
      Cslib.BitString.listDot (List.ofFn x) ((List.ofFn v).take s) =
        Cslib.BitString.hadamardCode (pad x) v := by
    let term : ℕ → Bool := fun n =>
      pad x ⟨n % e, Nat.mod_lt n hepos⟩ * v ⟨n % e, Nat.mod_lt n hepos⟩
    have hprefix :
        (∑ k ∈ Finset.range s, term k) =
          ∑ k : Fin s, x k * v (Fin.castLE hse k) := by
      rw [← Fin.sum_univ_eq_sum_range term s]
      apply Finset.sum_congr rfl
      intro k hk
      have hklt : k.val < e := lt_of_lt_of_le k.isLt hse
      have hmod : k.val % e = k.val := Nat.mod_eq_of_lt hklt
      simp only [term, hmod, pad, dite_eq_left k.isLt]
      congr 2
    have htail : (∑ k ∈ Finset.range (e - s), term (s + k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hklt : s + k < e := by
        have := Finset.mem_range.mp hk
        omega
      have hmod : (s + k) % e = s + k := Nat.mod_eq_of_lt hklt
      simp only [dite_mul, Bool.mul_eq_and, Bool.false_and, hmod,
        show ¬ s + k < s by omega, ↓reduceDIte, Bool.false_eq, term, pad]
      rfl
    have hsplit : (∑ k ∈ Finset.range e, term k) =
        ∑ k : Fin s, x k * v (Fin.castLE hse k) := by
      calc
        (∑ k ∈ Finset.range e, term k) =
            ∑ k ∈ Finset.range (s + (e - s)), term k := by rw [Nat.add_sub_of_le hse]
        _ = _ := by rw [Finset.sum_range_add, hprefix, htail, add_zero]
    have hsplitDot : dotProduct (pad x) v = dotProduct x (Fin.take s hse v) := by
      change (∑ k : Fin e, pad x k * v k) =
        ∑ k : Fin s, x k * v (Fin.castLE hse k)
      calc
        (∑ k : Fin e, pad x k * v k) = ∑ k : Fin e, term k.val := by
          apply Finset.sum_congr rfl
          intro k hk
          have hmod : k.val % e = k.val := Nat.mod_eq_of_lt k.isLt
          simp [term, hmod]
        _ = ∑ k ∈ Finset.range e, term k := Fin.sum_univ_eq_sum_range term e
        _ = ∑ k : Fin s, x k * v (Fin.castLE hse k) := hsplit
        _ = ∑ k : Fin s, x k * (Fin.take s hse v) k := by
          apply Finset.sum_congr rfl
          intro k hk
          rfl
    rw [← Fin.ofFn_take_eq_take_ofFn hse v]
    simp only [Cslib.BitString.listDot_ofFn, Cslib.BitString.hadamardCode_apply]
    exact hsplitDot.symm
  have hpad : pad i ≠ pad j := by
    intro h
    apply hij
    funext k
    have hh := congrFun h (Fin.castLE hse k)
    simpa [pad, k.isLt] using hh
  have hi : (fun v : Fin e → Bool => Cslib.BitString.listDot (List.ofFn i) ((List.ofFn v).take s)) =
      Cslib.BitString.hadamardCode (pad i) := funext (heval i)
  have hj : (fun v : Fin e → Bool => Cslib.BitString.listDot (List.ofFn j) ((List.ofFn v).take s)) =
      Cslib.BitString.hadamardCode (pad j) := funext (heval j)
  rw [hi, hj]
  simpa [e, Fintype.card_fin] using Cslib.BitString.two_mul_hammingDist_hadamardCode hpad

/-- The binary Johnson bound applies to a
finite family whose distinct words have half-distance. -/
private theorem length_innerList_lt_Johnson {ι X : Type*} [Fintype ι] [Fintype X]
    [Nonempty X] (E M : ℕ) (hE : 1 ≤ E)
    (hM : Fintype.card X = M) (f : X → Bool) (c : ι → X → Bool)
    (hdist : ∀ i j, i ≠ j → 2 * hammingDist (c i) (c j) = M) :
    (Finset.univ.filter fun i => (E + 1) * M ≤
      2 * E * (Finset.univ.filter fun x : X => c i x = f x).card).card <
      2 * E ^ 2 := by
  classical
  let ε : ℝ := 1 / (2 * (E : ℝ))
  let s : Finset ι := Finset.univ.filter fun i => (E + 1) * M ≤
    2 * E * (Finset.univ.filter fun x : X => c i x = f x).card
  have hEpos : 0 < (E : ℝ) := by
    exact_mod_cast (by omega : 0 < E)
  have hden : 0 < 2 * (E : ℝ) := by positivity
  have hε : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have hεfrac : 1 / 2 + ε = ((E : ℝ) + 1) / (2 * (E : ℝ)) := by
    dsimp [ε]
    field_simp
  have hεsq : 2 * ε ^ 2 = 1 / (2 * (E : ℝ) ^ 2) := by
    dsimp [ε]
    field_simp
  have hagree {i : ι} (hi : i ∈ s) :
      (1 / 2 + ε) * Fintype.card X ≤
        (Finset.univ.filter fun x : X => c i x = f x).card := by
    have hthreshold := (Finset.mem_filter.mp hi).2
    have hthreshold' : (E + 1) * Fintype.card X ≤
        2 * E * (Finset.univ.filter fun x : X => c i x = f x).card := by
      simpa only [hM] using hthreshold
    have hthresholdR : ((E : ℝ) + 1) * Fintype.card X ≤
        (2 * (E : ℝ)) *
          ((Finset.univ.filter fun x : X => c i x = f x).card : ℝ) := by
      exact_mod_cast hthreshold'
    rw [hεfrac]
    calc
      ((E : ℝ) + 1) / (2 * (E : ℝ)) * Fintype.card X =
          (((E : ℝ) + 1) * Fintype.card X) / (2 * (E : ℝ)) := by ring
      _ ≤ (Finset.univ.filter fun x : X => c i x = f x).card := by
        apply (div_le_iff₀ hden).2
        nlinarith [hthresholdR]
  have hcorr (i j : ι) (hij : i ≠ j) :
      ∑ x, Cslib.BitString.signVal (c i x) * Cslib.BitString.signVal (c j x) ≤
        2 * ε ^ 2 * Fintype.card X := by
    rw [Cslib.BitString.sum_signVal_mul_signVal_eq_card_sub]
    have hdist' : (2 * hammingDist (c i) (c j) : ℝ) = Fintype.card X := by
      have hdistN : 2 * hammingDist (c i) (c j) = Fintype.card X := by
        rw [hM]
        exact hdist i j hij
      exact_mod_cast hdistN
    rw [← hdist']
    simp only [sub_self, ge_iff_le]
    positivity
  have hjohn : (s.card : ℝ) * (2 * ε ^ 2) < 1 := by
    apply Cslib.Code.card_mul_two_mul_sq_lt_one (c := c) (w := f) (s := s) hε
    · intro i hi j hj hij
      exact hcorr i j hij
    · intro i hi
      exact hagree hi
  have hdenSq : 0 < 2 * (E : ℝ) ^ 2 := by positivity
  have hquot : (s.card : ℝ) / (2 * (E : ℝ) ^ 2) < 1 := by
    calc
      (s.card : ℝ) / (2 * (E : ℝ) ^ 2) = (s.card : ℝ) * (2 * ε ^ 2) := by
        rw [hεsq]
        ring
      _ < 1 := hjohn
  have hresult : (s.card : ℝ) < 2 * (E : ℝ) ^ 2 := by
    have h := (div_lt_iff₀ hdenSq).mp hquot
    nlinarith
  exact_mod_cast hresult

/-- Under validity, every inner list has fewer than `2 E²` entries. -/
theorem length_innerList_lt {P : NWParams} (hP : P.Valid) (g : List Bool → Bool)
    (α : List Bool) :
    (innerList P (wordTable P g) α).length < 2 * P.advInv ^ 2 := by
  classical
  have hE : 1 ≤ P.advInv := by
    change 1 ≤ P.m * P.epsInv
    rcases hP with ⟨hm, _, he, _⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hm) (Nat.ne_of_gt he))
  by_cases hα : α.length = P.fieldDeg
  · let code : (Fin P.fieldDeg → Bool) →
        (Fin (P.blockLen - P.fieldDeg) → Bool) → Bool := fun i v =>
      Cslib.BitString.listDot (List.ofFn i) ((List.ofFn v).take P.fieldDeg)
    let received : (Fin (P.blockLen - P.fieldDeg) → Bool) → Bool := fun v =>
      g (α ++ List.ofFn v)
    have hcount (i : Fin P.fieldDeg → Bool) :
        blockAgree P (wordTable P g) α (List.ofFn i) =
          (Finset.univ.filter fun v : Fin (P.blockLen - P.fieldDeg) → Bool =>
            received v = code i v).card := by
      simpa [received, code, hα] using
        length_innerList_lt_prefixCount (P := P) g α (List.ofFn i)
    have hdist (i j : Fin P.fieldDeg → Bool) (hij : i ≠ j) :
        2 * hammingDist (code i) (code j) =
          2 ^ (P.blockLen - P.fieldDeg) := by
      simpa [code] using length_innerList_lt_hadamardDistance hP hij
    have hlength : (innerList P (wordTable P g) α).length =
        (Finset.univ.filter fun i : Fin P.fieldDeg → Bool =>
          (P.advInv + 1) * P.blockPts ≤
            2 * P.advInv *
          (Finset.univ.filter (fun v : Fin (P.blockLen - P.fieldDeg) → Bool =>
                code i v = received v)).card).card := by
      rw [innerList]
      rw [← List.countP_eq_length_filter]
      rw [countP_allWords]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [hcount i, eq_comm, NWParams.blockPts]
    have hM : Fintype.card (Fin (P.blockLen - P.fieldDeg) → Bool) = P.blockPts := by
      simp [NWParams.blockPts]
    have hbound := length_innerList_lt_Johnson P.advInv P.blockPts hE hM
      received code (by
        intro i j hij
        simpa [NWParams.blockPts] using hdist i j hij)
    rw [hlength]
    exact hbound
  · have hzero (β : List Bool) : blockAgree P (wordTable P g) α β = 0 := by
      exact (length_innerList_lt_prefixCount (P := P) g α β).trans (ite_eq_right hα)
    have hpos : 0 < (P.advInv + 1) * P.blockPts := by
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    have hinner : innerList P (wordTable P g) α = [] := by
      simp [innerList, hzero, Nat.not_le_of_gt hpos]
    rw [hinner]
    have hEpos : 0 < P.advInv := by omega
    exact Nat.mul_pos (by decide) (Nat.pow_pos hEpos)

/-- Under validity, the pair list has fewer than `2 E² 2^s` entries. -/
theorem length_pairList_lt {P : NWParams} (hP : P.Valid) (g : List Bool → Bool) :
    (pairList P (wordTable P g)).length < 2 * P.advInv ^ 2 * 2 ^ P.fieldDeg := by
  change ((allWords P.fieldDeg).flatMap fun α =>
    (innerList P (wordTable P g) α).map fun β => (α, β)).length < _
  rw [List.length_flatMap]
  simp only [List.length_map]
  let B : ℕ := 2 * P.advInv ^ 2
  have hle : ∀ l : List (List Bool),
      (∀ α ∈ l, (innerList P (wordTable P g) α).length ≤ B) →
      (l.map fun α => (innerList P (wordTable P g) α).length).sum ≤ l.length * B := by
    intro l
    induction l with
    | nil =>
        intro _
        simp
    | cons α l ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hα := h α (by simp)
        have htail := ih (by
          intro β hβ
          exact h β (by simp [hβ]))
        calc
          _ ≤ B + l.length * B := Nat.add_le_add hα htail
          _ = (l.length + 1) * B := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
  have hsum : ∀ l : List (List Bool), l ≠ [] →
      (∀ α ∈ l, (innerList P (wordTable P g) α).length < B) →
      (l.map fun α => (innerList P (wordTable P g) α).length).sum < l.length * B := by
    intro l hn h
    cases l with
    | nil => simp at hn
    | cons α l =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hα := h α (by simp)
        have htail := hle l (by
          intro β hβ
          exact Nat.le_of_lt (h β (by simp [hβ])))
        calc
          _ < B + l.length * B := Nat.add_lt_add_of_lt_of_le hα htail
          _ = (l.length + 1) * B := by
            rw [Nat.add_mul, Nat.one_mul]
            omega
  have hnonempty : allWords P.fieldDeg ≠ [] := by
    intro h
    have hlen : 0 = 2 ^ P.fieldDeg := by
      simpa [h] using length_allWords P.fieldDeg
    have hpow : 0 < 2 ^ P.fieldDeg := by positivity
    omega
  calc
    _ < (allWords P.fieldDeg).length * B := by
      apply hsum _ hnonempty
      intro α _
      simpa [B] using length_innerList_lt hP g α
    _ = 2 * P.advInv ^ 2 * 2 ^ P.fieldDeg := by
      rw [length_allWords]
      dsimp [B]
      ring

/-- Fixing the first `m` bits leaves at most `2^(n-m)` words of length `n`. -/
private theorem agreeMin_le_card_goodPoints_prefixCard {m n : ℕ}
    (hmn : m ≤ n) (v : Fin m → Bool) :
    (Finset.univ.filter fun u : Fin n → Bool =>
      (List.ofFn u).take m = List.ofFn v).card ≤ 2 ^ (n - m) := by
  classical
  let k := n - m
  have hsum : m + k = n := by simp [k, Nat.add_sub_of_le hmn]
  let castFun : (Fin n → Bool) → (Fin (m + k) → Bool) :=
    fun u i => u (Fin.cast hsum i)
  let split : (Fin n → Bool) → (Fin m → Bool) × (Fin k → Bool) :=
    fun u => (Fin.appendEquiv m k).symm (castFun u)
  let suffix : (Fin n → Bool) → (Fin k → Bool) := fun u => (split u).2
  let S := Finset.univ.filter fun u : Fin n → Bool =>
    (List.ofFn u).take m = List.ofFn v
  have hfirst (u : Fin n → Bool) : (split u).1 = Fin.take m hmn u := by
    funext i
    have hidx : Fin.cast hsum (Fin.castAdd k i) = Fin.castLE hmn i := by
      apply Fin.ext
      rfl
    simp [split, castFun, Fin.take, hidx]
  have hprefix (u : Fin n → Bool) (hu :
      (List.ofFn u).take m = List.ofFn v) : (split u).1 = v := by
    have ht : Fin.take m hmn u = v := by
      apply List.ofFn_injective
      calc
        List.ofFn (Fin.take m hmn u) = (List.ofFn u).take m :=
          Fin.ofFn_take_eq_take_ofFn hmn u
        _ = List.ofFn v := hu
    rw [hfirst u, ht]
  have hcard : S.card ≤ (Finset.univ : Finset (Fin k → Bool)).card := by
    apply Finset.card_le_card_of_injOn (s := S) (t := Finset.univ) suffix
    · intro u hu
      simp
    · intro u hu w hw hsw
      have hp : split u = split w := by
        apply Prod.ext
        · exact (hprefix u (Finset.mem_filter.mp hu).2).trans
            (hprefix w (Finset.mem_filter.mp hw).2).symm
        · exact hsw
      have hc : castFun u = castFun w := by
        calc
          castFun u = Fin.appendEquiv m k (split u) :=
            (Fin.appendEquiv m k).apply_symm_apply (castFun u) |>.symm
          _ = Fin.appendEquiv m k (split w) := congrArg (Fin.appendEquiv m k) hp
          _ = castFun w := (Fin.appendEquiv m k).apply_symm_apply (castFun w)
      funext i
      have hi := congrFun hc (Fin.cast hsum.symm i)
      simpa [castFun] using hi
  simpa [S, k, Fintype.card_fun] using hcard

/-- A single Hadamard block
contains at most `blockPts` points, so its agreement count is bounded by that number. -/
private theorem agreeMin_le_card_goodPoints_blockBound {P : NWParams}
    (x : List Bool) (g : List Bool → Bool) (v : Fin P.fieldDeg → Bool) :
    blockAgree P (wordTable P g) (List.ofFn v)
      (evalW P.fieldDeg (msgWords P x) (List.ofFn v)) ≤ P.blockPts := by
  classical
  have hsle : P.fieldDeg ≤ P.blockLen := by
    dsimp [NWParams.fieldDeg]
    omega
  have hmono : blockAgree P (wordTable P g) (List.ofFn v)
      (evalW P.fieldDeg (msgWords P x) (List.ofFn v)) ≤
      (allWords P.blockLen).countP (fun u => decide (u.take P.fieldDeg = List.ofFn v)) := by
    unfold blockAgree wordTable
    rw [List.countP_map]
    apply List.countP_mono_left
    intro u hu hp
    change (decide (u.take P.fieldDeg = List.ofFn v) &&
      (g u == Cslib.BitString.listDot
        (evalW P.fieldDeg (msgWords P x) (List.ofFn v))
        ((u.drop P.fieldDeg).take P.fieldDeg))) = true at hp
    exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hp).1
  calc
    _ ≤ (allWords P.blockLen).countP
        (fun u => decide (u.take P.fieldDeg = List.ofFn v)) := hmono
    _ = (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        (List.ofFn u).take P.fieldDeg = List.ofFn v).card := by
      rw [countP_allWords]
      simp only [decide_eq_true_eq]
    _ ≤ 2 ^ (P.blockLen - P.fieldDeg) :=
      agreeMin_le_card_goodPoints_prefixCard hsle v
    _ = P.blockPts := by simp [NWParams.blockPts]

/-- Summing the local agreement
counts over all prefixes counts each globally agreeing point exactly once. -/
private theorem agreeMin_le_card_goodPoints_partition {P : NWParams}
    (x : List Bool) (g : List Bool → Bool) :
    (∑ v : Fin P.fieldDeg → Bool,
      blockAgree P (wordTable P g) (List.ofFn v)
        (evalW P.fieldDeg (msgWords P x) (List.ofFn v))) =
      (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).card := by
  classical
  let s := P.fieldDeg
  have hsle : s ≤ P.blockLen := by
    dsimp [s, NWParams.fieldDeg]
    exact Nat.div_le_self _ _
  let pfx (u : Fin P.blockLen → Bool) : Fin s → Bool :=
    fun i => u ⟨i.val, lt_of_lt_of_le i.isLt hsle⟩
  let good : Finset (Fin P.blockLen → Bool) :=
    Finset.univ.filter fun u => codeFn P x u = g (List.ofFn u)
  have hprefix (u : Fin P.blockLen → Bool) :
      List.ofFn (pfx u) = (List.ofFn u).take P.fieldDeg := by
    apply List.ext_getElem (by simp [pfx, s, hsle])
    intro i hi₁ hi₂
    simp [pfx] at *
  have hprefix_eq (v : Fin P.fieldDeg → Bool) (u : Fin P.blockLen → Bool) :
      (List.ofFn u).take P.fieldDeg = List.ofFn v ↔ pfx u = v := by
    constructor
    · intro h
      apply List.ofFn_injective
      calc
        List.ofFn (pfx u) = (List.ofFn u).take P.fieldDeg := hprefix u
        _ = List.ofFn v := h
    · intro h
      calc
        (List.ofFn u).take P.fieldDeg = List.ofFn (pfx u) := (hprefix u).symm
        _ = List.ofFn v := congrArg List.ofFn h
  have hlocal (v : Fin P.fieldDeg → Bool) :
      blockAgree P (wordTable P g) (List.ofFn v)
        (evalW P.fieldDeg (msgWords P x) (List.ofFn v)) =
      (good.filter fun u => pfx u = v).card := by
    have htest (u : Fin P.blockLen → Bool) :
        (decide ((List.ofFn u).take P.fieldDeg = List.ofFn v) &&
          (g (List.ofFn u) == Cslib.BitString.listDot
            (evalW P.fieldDeg (msgWords P x) (List.ofFn v))
            (((List.ofFn u).drop P.fieldDeg).take P.fieldDeg))) =
        decide ((List.ofFn u).take P.fieldDeg = List.ofFn v ∧
          codeFn P x u = g (List.ofFn u)) := by
      by_cases hp : (List.ofFn u).take P.fieldDeg = List.ofFn v
      · have heval : evalW P.fieldDeg (msgWords P x) (List.ofFn v) =
            evalW P.fieldDeg (msgWords P x) ((List.ofFn u).take P.fieldDeg) := by
          rw [← hp]
        cases g (List.ofFn u) <;>
          cases hd : Cslib.BitString.listDot
            (evalW P.fieldDeg (msgWords P x) ((List.ofFn u).take P.fieldDeg))
            (((List.ofFn u).drop P.fieldDeg).take P.fieldDeg) <;>
          simp [hp, heval, codeFn, codeBit, hd]
      · simp [hp]
    unfold blockAgree wordTable
    rw [List.countP_map, countP_allWords]
    change (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
      (decide ((List.ofFn u).take P.fieldDeg = List.ofFn v) &&
        (g (List.ofFn u) == Cslib.BitString.listDot
          (evalW P.fieldDeg (msgWords P x) (List.ofFn v))
          (((List.ofFn u).drop P.fieldDeg).take P.fieldDeg))) = true).card = _
    apply congrArg Finset.card
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [htest u]
    simp [good, hprefix_eq v u, and_comm]
  have hpartition : good.card =
      ∑ v : Fin P.fieldDeg → Bool, (good.filter fun u => pfx u = v).card := by
    simpa [good] using
      (Finset.card_eq_sum_card_fiberwise
        (s := good) (t := Finset.univ) (f := pfx)
        (fun _ _ => Finset.mem_univ _))
  calc
    (∑ v : Fin P.fieldDeg → Bool,
        blockAgree P (wordTable P g) (List.ofFn v)
          (evalW P.fieldDeg (msgWords P x) (List.ofFn v))) =
        ∑ v : Fin P.fieldDeg → Bool, (good.filter fun u => pfx u = v).card := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hlocal v
    _ = good.card := hpartition.symm
    _ = (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
          codeFn P x u = g (List.ofFn u)).card := rfl

/-- The real density
hypothesis into the corresponding integer lower bound on globally agreeing points. -/
private theorem agreeMin_le_card_goodPoints_density {P : NWParams}
    (hP : P.Valid) {x : List Bool} {g : List Bool → Bool}
    (hagree : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      ((Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).dens : ℝ)) :
    (P.advInv + 2) * 2 ^ P.blockLen ≤
      2 * P.advInv * (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).card := by
  classical
  let S : Finset (Fin P.blockLen → Bool) := Finset.univ.filter fun u =>
    codeFn P x u = g (List.ofFn u)
  have hE : 0 < P.advInv := by
    change 0 < P.m * P.epsInv
    rcases hP with ⟨hm, _, he, _⟩
    exact Nat.mul_pos hm he
  have hEreal : (0 : ℝ) < P.advInv := by exact_mod_cast hE
  have hQ : (0 : ℝ) < Fintype.card (Fin P.blockLen → Bool) := by positivity
  have hcardReal : (Fintype.card (Fin P.blockLen → Bool) : ℝ) = 2 ^ P.blockLen := by
    simp
  have hden := hagree
  rw [Finset.nnratCast_dens] at hden
  have hmul :
      (1 / 2 + 1 / (P.advInv : ℝ)) * (Fintype.card (Fin P.blockLen → Bool) : ℝ) ≤
        (S.card : ℝ) := by
    exact (le_div_iff₀ hQ).mp hden
  have hcoeff :
      (2 * (P.advInv : ℝ)) * (1 / 2 + 1 / (P.advInv : ℝ)) = P.advInv + 2 := by
    field_simp [ne_of_gt hEreal]
  have hscaled := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * (P.advInv : ℝ) by positivity)
  have hreal :
      ((P.advInv + 2) * 2 ^ P.blockLen : ℝ) ≤
        (2 * P.advInv * S.card : ℕ) := by
    calc
      ((P.advInv + 2) * 2 ^ P.blockLen : ℝ) =
          (2 * (P.advInv : ℝ)) *
            ((1 / 2 + 1 / (P.advInv : ℝ)) *
              (Fintype.card (Fin P.blockLen → Bool) : ℝ)) := by
        rw [hcardReal]
        rw [← hcoeff]
        ring
      _ ≤ (2 * (P.advInv : ℝ)) * (S.card : ℝ) := hscaled
      _ = (2 * P.advInv * S.card : ℕ) := by norm_cast
  exact_mod_cast hreal

/-- A finite averaging bound
turns a total agreement count into a lower bound on the number of blocks above threshold. -/
private theorem agreeMin_le_card_goodPoints_averaging {α : Type*} [Fintype α]
    (E M : ℕ) (a : α → ℕ) (hE : 1 ≤ E) (hM : 0 < M)
    (hbound : ∀ z, a z ≤ M)
    (htotal : (E + 2) * Fintype.card α * M ≤ 2 * E * ∑ z : α, a z) :
    (Fintype.card α + E - 1) / E ≤
      (Finset.univ.filter fun z : α => decide ((E + 1) * M ≤ 2 * E * a z)).card := by
  classical
  let good : Finset α := Finset.univ.filter fun z => (E + 1) * M ≤ 2 * E * a z
  have hpoint (z : α) :
      2 * E * a z ≤ (E + 1) * M + (E - 1) * M * if z ∈ good then 1 else 0 := by
    by_cases hz : z ∈ good
    · have hza : a z ≤ M := hbound z
      simp only [good, hz, ite_eq_left, Nat.mul_one]
      calc
        2 * E * a z ≤ 2 * E * M := Nat.mul_le_mul_left _ hza
        _ = (E + 1) * M + (E - 1) * M := by
          calc
            (2 * E) * M = ((E + 1) + (E - 1)) * M := by congr 1; omega
            _ = (E + 1) * M + (E - 1) * M := by ring
    · have hbad : 2 * E * a z < (E + 1) * M := by
        have hnot : ¬ (E + 1) * M ≤ 2 * E * a z := by
          intro h
          apply hz
          simp [good, h]
        omega
      simp [hz]
      omega
  have hsum :
      (∑ z : α, 2 * E * a z) ≤
        ∑ z : α, ((E + 1) * M + (E - 1) * M * if z ∈ good then 1 else 0) := by
    exact Finset.sum_le_sum fun z _ => hpoint z
  have hsumL : (∑ z : α, 2 * E * a z) = 2 * E * ∑ z : α, a z := by
    simp [Finset.mul_sum, Nat.mul_assoc]
  have hsumR :
      (∑ z : α, ((E + 1) * M + (E - 1) * M * if z ∈ good then 1 else 0)) =
        (E + 1) * M * Fintype.card α + (E - 1) * M * good.card := by
    rw [Finset.sum_add_distrib]
    have hconst : (∑ z : α, (E + 1) * M) = (E + 1) * M * Fintype.card α := by
      simp
      ring
    have hind : (∑ z : α, if z ∈ good then 1 else 0) = good.card := by
      rw [← Finset.card_filter (p := fun z : α => z ∈ good) Finset.univ]
      simp
    rw [hconst, ← Finset.mul_sum, hind]
  have hupper :
      (E + 2) * Fintype.card α * M ≤
        ((E + 1) * Fintype.card α + (E - 1) * good.card) * M := by
    calc
      (E + 2) * Fintype.card α * M ≤ 2 * E * ∑ z : α, a z := htotal
      _ = ∑ z : α, 2 * E * a z := hsumL.symm
      _ ≤ ∑ z : α, ((E + 1) * M + (E - 1) * M * if z ∈ good then 1 else 0) := hsum
      _ = (E + 1) * M * Fintype.card α + (E - 1) * M * good.card := hsumR
      _ = ((E + 1) * Fintype.card α + (E - 1) * good.card) * M := by ring
  have hcoeff : (E + 2) * Fintype.card α ≤
      (E + 1) * Fintype.card α + (E - 1) * good.card :=
    Nat.le_of_mul_le_mul_right hupper hM
  have hcard : Fintype.card α ≤ (E - 1) * good.card := by nlinarith
  have hdivlt : (Fintype.card α + E - 1) / E < good.card + 1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    have hstep : Fintype.card α + E - 1 < (good.card + 1) * E := by
      calc
        Fintype.card α + E - 1 ≤ (E - 1) * good.card + E - 1 := by omega
        _ ≤ E * good.card + E - 1 := by
          have hm := Nat.mul_le_mul_right good.card (Nat.sub_le E 1)
          omega
        _ < E * good.card + E := by omega
        _ = (good.card + 1) * E := by ring
    exact hstep
  have hres : (Fintype.card α + E - 1) / E ≤ good.card := by omega
  simpa [good] using hres

/-- Averaging: if `g` agrees with the codeword of `x` on a `1/2 + 1/E` fraction of the points,
then at least `⌈2^s / E⌉` words `α` have the word of `P_x(α)` in their inner list. -/
theorem agreeMin_le_card_goodPoints {P : NWParams} (hP : P.Valid)
    {x : List Bool} {g : List Bool → Bool}
    (hagree : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      ((Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).dens : ℝ)) :
    P.agreeMin ≤ ((allWords P.fieldDeg).filter fun α =>
      decide (evalW P.fieldDeg (msgWords P x) α ∈ innerList P (wordTable P g) α)).length := by
  classical
  let α := Fin P.fieldDeg → Bool
  let a : α → ℕ := fun v => blockAgree P (wordTable P g) (List.ofFn v)
    (evalW P.fieldDeg (msgWords P x) (List.ofFn v))
  have hE : 1 ≤ P.advInv := by
    change 1 ≤ P.m * P.epsInv
    rcases hP with ⟨hm, _, he, _⟩
    have hpos := Nat.mul_pos hm he
    omega
  have hM : 0 < P.blockPts := Nat.pow_pos (by decide)
  have hbound : ∀ v : α, a v ≤ P.blockPts := by
    intro v
    exact agreeMin_le_card_goodPoints_blockBound x g v
  have hpart := agreeMin_le_card_goodPoints_partition (P := P) x g
  have hdens := agreeMin_le_card_goodPoints_density hP hagree
  have hfieldLe : P.fieldDeg ≤ P.blockLen := by
    dsimp [NWParams.fieldDeg]
    exact Nat.div_le_self _ _
  have hcardα : Fintype.card α = 2 ^ P.fieldDeg := by
    simp [α]
  have hpow : 2 ^ P.fieldDeg * P.blockPts = 2 ^ P.blockLen := by
    rw [NWParams.blockPts, ← Nat.pow_add]
    congr 1
    omega
  have hcardPts : Fintype.card α * P.blockPts = 2 ^ P.blockLen := by
    rw [hcardα, hpow]
  have htotal : (P.advInv + 2) * Fintype.card α * P.blockPts ≤
      2 * P.advInv * ∑ v : α, a v := by
    calc
      (P.advInv + 2) * Fintype.card α * P.blockPts =
          (P.advInv + 2) * 2 ^ P.blockLen := by
        rw [Nat.mul_assoc, hcardPts]
      _ ≤ 2 * P.advInv *
          (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
            codeFn P x u = g (List.ofFn u)).card := hdens
      _ = 2 * P.advInv * ∑ v : α, a v := by rw [hpart]
  have havg := agreeMin_le_card_goodPoints_averaging
    P.advInv P.blockPts a hE hM hbound htotal
  have hpred (v : α) :
      decide (evalW P.fieldDeg (msgWords P x) (List.ofFn v) ∈
        innerList P (wordTable P g) (List.ofFn v)) =
      decide ((P.advInv + 1) * P.blockPts ≤ 2 * P.advInv * a v) := by
    simp [innerList, a, mem_allWords, length_evalW]
  have hfilters :
      (Finset.univ.filter fun v : α =>
        decide (evalW P.fieldDeg (msgWords P x) (List.ofFn v) ∈
          innerList P (wordTable P g) (List.ofFn v)) = true) =
      (Finset.univ.filter fun v : α =>
        decide ((P.advInv + 1) * P.blockPts ≤ 2 * P.advInv * a v)) := by
    ext v
    simp [hpred]
  have hcount := countP_allWords P.fieldDeg fun a' =>
    decide (evalW P.fieldDeg (msgWords P x) a' ∈ innerList P (wordTable P g) a')
  rw [← List.countP_eq_length_filter, hcount, hfilters]
  simpa [NWParams.agreeMin, α, hcardα] using havg

/-- The arithmetic of the outer decoder under validity, for any number `N < 2 E² 2^s` of pairs. -/
theorem NWParams.Valid.sudan_arith {P : NWParams} (hP : P.Valid) {N : ℕ}
    (hN : N < 2 * P.advInv ^ 2 * 2 ^ P.fieldDeg) :
    1 ≤ P.agreeMin ∧ P.agreeMin ≤ 2 ^ P.fieldDeg ∧ 2 ^ P.fieldDeg ≤ P.advInv * P.agreeMin ∧
    P.sudanDeg < 2 ^ P.fieldDeg ∧ P.sudanDeg < P.agreeMin ∧
    1 ≤ P.weight ∧ P.numCoeffs ≤ P.weight ∧ P.weight ≤ P.numCoeffs + 1 ∧
    2 * P.weight * N < (P.sudanDeg + 1) * (P.sudanDeg + 2) ∧
    2 * N * (P.weight - 1) ≤ P.agreeMin ^ 2 ∧
    2 * N < 4 * P.advInv ^ 3 * P.agreeMin := by
  rcases NWParams.Valid.bounds hP with
    ⟨hs, hEone, hvalid, hEbound, _, _, _, _, _, _, _, _⟩
  let Q : ℕ := 2 ^ P.fieldDeg
  let E : ℕ := P.advInv
  let A : ℕ := P.agreeMin
  let k : ℕ := P.numCoeffs
  have hQpos : 1 ≤ Q := by
    dsimp [Q]
    have hpow : 0 < 2 ^ P.fieldDeg := by positivity
    omega
  have hEpos : 0 < E := by
    dsimp [E]
    omega
  have hvalid' : 16 * E ^ 4 * (k + 1) ≤ Q := by
    simpa [Q, E, k] using hvalid
  have hAdef : A = (Q + E - 1) / E := by
    rfl
  have hAone : 1 ≤ A := by
    have hnum : E ≤ Q + E - 1 := by omega
    by_contra hnot
    have hlt : A < 1 := by omega
    have hlt' : (Q + E - 1) / E < 1 := by simpa [hAdef] using hlt
    have hnum' := (Nat.div_lt_iff_lt_mul hEpos).1 hlt'
    omega
  have hQE : Q ≤ Q * E := by
    simpa using Nat.mul_le_mul_left Q (show 1 ≤ E by omega)
  have hnum_lt : Q + E - 1 < (Q + 1) * E := by
    calc
      Q + E - 1 < Q * E + E := by omega
      _ = (Q + 1) * E := by rw [Nat.add_mul, Nat.one_mul]
  have hAlt : A < Q + 1 := by
    rw [hAdef]
    exact (Nat.div_lt_iff_lt_mul hEpos).2 hnum_lt
  have hAQ : A ≤ Q := by omega
  have hdiv : A * E + (Q + E - 1) % E = Q + E - 1 := by
    rw [hAdef]
    simpa [Nat.mul_comm] using Nat.div_add_mod (Q + E - 1) E
  have hmod : (Q + E - 1) % E < E := Nat.mod_lt _ hEpos
  have hEA : Q ≤ E * A := by
    have hdiv' : E * A + (Q + E - 1) % E = Q + E - 1 := by
      simpa [Nat.mul_comm] using hdiv
    omega
  have hweight1 : 1 ≤ P.weight := by
    dsimp [NWParams.weight]
    exact Nat.le_max_right _ _
  have hweightK : P.numCoeffs ≤ P.weight := by
    dsimp [NWParams.weight]
    exact Nat.le_max_left _ _
  have hweightUp : P.weight ≤ k + 1 := by
    dsimp [NWParams.weight, k]
    exact max_le (by omega) (by omega)
  have hsub : P.weight - 1 ≤ k := by
    by_cases hk : P.numCoeffs = 0
    · simp [NWParams.weight, k, hk]
    · have hkpos : 1 ≤ P.numCoeffs := by omega
      rw [NWParams.weight, max_eq_left hkpos]
      omega
  have hA2 : 16 * E ^ 2 * (k + 1) * Q ≤ A ^ 2 := by
    have hmul : Q * (16 * E ^ 4 * (k + 1)) ≤ Q * Q :=
      Nat.mul_le_mul_left Q hvalid'
    have hsq : Q ^ 2 ≤ (E * A) ^ 2 := by
      apply Nat.pow_le_pow_left hEA
    have hscaled : E ^ 2 * (16 * E ^ 2 * (k + 1) * Q) ≤ E ^ 2 * A ^ 2 := by
      calc
        E ^ 2 * (16 * E ^ 2 * (k + 1) * Q) = Q * (16 * E ^ 4 * (k + 1)) := by ring
        _ ≤ Q * Q := hmul
        _ = Q ^ 2 := by ring
        _ ≤ (E * A) ^ 2 := hsq
        _ = E ^ 2 * A ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left hscaled (by positivity : 0 < E ^ 2)
  have hNscaled : 2 * (k + 1) * N < 4 * (k + 1) * E ^ 2 * Q := by
    calc
      2 * (k + 1) * N = (2 * (k + 1)) * N := by ring
      _ < (2 * (k + 1)) * (2 * E ^ 2 * Q) :=
        Nat.mul_lt_mul_of_pos_left hN (by positivity)
      _ = 4 * (k + 1) * E ^ 2 * Q := by ring
  have hweightN : P.weight * N ≤ (k + 1) * N :=
    Nat.mul_le_mul_right N hweightUp
  have h2weightN : 2 * P.weight * N ≤ 2 * (k + 1) * N := by
    calc
      2 * P.weight * N = 2 * (P.weight * N) := by ring
      _ ≤ 2 * ((k + 1) * N) := Nat.mul_le_mul_left 2 hweightN
      _ = 2 * (k + 1) * N := by ring
  have h4le16 : 4 * (k + 1) * E ^ 2 * Q ≤ 16 * E ^ 2 * (k + 1) * Q := by
    have hcoeff := Nat.mul_le_mul_right (E ^ 2 * (k + 1) * Q) (show 4 ≤ 16 by omega)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcoeff
  have hA_lt : A ^ 2 < A * (A + 1) := by
    have hlt : A < A + 1 := Nat.lt_succ_self A
    simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < A)
  have hD1 : P.sudanDeg + 1 = A := by
    dsimp [NWParams.sudanDeg, A]
    omega
  have hD2 : P.sudanDeg + 2 = A + 1 := by omega
  have hSudan : 2 * P.weight * N < (P.sudanDeg + 1) * (P.sudanDeg + 2) := by
    rw [hD1, hD2]
    calc
      2 * P.weight * N ≤ 2 * (k + 1) * N := h2weightN
      _ < 4 * (k + 1) * E ^ 2 * Q := hNscaled
      _ ≤ 16 * E ^ 2 * (k + 1) * Q := h4le16
      _ ≤ A ^ 2 := hA2
      _ < A * (A + 1) := hA_lt
  have hNle : N ≤ 2 * E ^ 2 * Q := Nat.le_of_lt hN
  have hNk : 2 * N * k ≤ 4 * E ^ 2 * Q * k := by
    calc
      2 * N * k = (2 * k) * N := by ring
      _ ≤ (2 * k) * (2 * E ^ 2 * Q) := Nat.mul_le_mul_left (2 * k) hNle
      _ = 4 * E ^ 2 * Q * k := by ring
  have hKscale : 4 * E ^ 2 * Q * k ≤ 4 * E ^ 2 * (k + 1) * Q := by
    have hmul := Nat.mul_le_mul_left (4 * E ^ 2 * Q) (Nat.le_succ k)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
  have hJohnson : 2 * N * (P.weight - 1) ≤ A ^ 2 := by
    calc
      2 * N * (P.weight - 1) ≤ 2 * N * k := Nat.mul_le_mul_left (2 * N) hsub
      _ ≤ 4 * E ^ 2 * Q * k := hNk
      _ ≤ 4 * E ^ 2 * (k + 1) * Q := hKscale
      _ ≤ 16 * E ^ 2 * (k + 1) * Q := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h4le16
      _ ≤ A ^ 2 := hA2
  have h2N : 2 * N < 4 * E ^ 2 * Q := by
    calc
      2 * N < 2 * (2 * E ^ 2 * Q) :=
        Nat.mul_lt_mul_of_pos_left hN (by norm_num : 0 < 2)
      _ = 4 * E ^ 2 * Q := by ring
  have hlastMul : 4 * E ^ 2 * Q ≤ 4 * E ^ 2 * (E * A) :=
    Nat.mul_le_mul_left (4 * E ^ 2) hEA
  have hlast : 2 * N < 4 * E ^ 3 * A := by
    calc
      2 * N < 4 * E ^ 2 * Q := h2N
      _ ≤ 4 * E ^ 2 * (E * A) := hlastMul
      _ = 4 * E ^ 3 * A := by ring
  have hDltQ : P.sudanDeg < Q := by omega
  have hDltA : P.sudanDeg < A := by omega
  exact ⟨hAone, hAQ, hEA, hDltQ, hDltA, hweight1, hweightK, hweightUp,
    hSudan, hJohnson, hlast⟩

/-! ### Interpolation over `𝔽₂` -/

section Interp
open Cslib.BinaryField

/-- The monomials `(a, b)` with `b ≤ j` and `a + w b ≤ D`, ordered by `b`, then `a`. -/
def monoList (w D j : ℕ) : List (ℕ × ℕ) :=
  (List.range (j + 1)).flatMap fun b =>
    ((List.range (D + 1)).filter fun a => decide (a + w * b ≤ D)).map fun a => (a, b)

/-- The word of the monomial value `α ^ a β ^ b`. -/
def monoW (s : ℕ) (α β : List Bool) (ab : ℕ × ℕ) : List Bool :=
  mulW s (powW s α ab.1) (powW s β ab.2)

/-- The `𝔽₂`-matrix of the interpolation system: one row per pair and coordinate `r < s`, one
column per monomial `μ` and basis index `t < s`, with entry the coordinate `r` of
`e_t · α^{a_μ} β^{b_μ}`. -/
def interpRows (s : ℕ) (ms : List (ℕ × ℕ)) (pairs : List (List Bool × List Bool)) :
    List (List Bool) :=
  pairs.flatMap fun p => (List.range s).map fun r =>
    ms.flatMap fun ab => (List.range s).map fun t =>
      (mulW s (unitW s t) (monoW s p.1 p.2 ab)).getD r false

/-- Cut a bit vector into `n` coefficient words of `s` bits. -/
def coeffWordsOf (s n : ℕ) (v : List Bool) : List (List Bool) :=
  (List.range n).map fun μ => (v.drop (μ * s)).take s

/-- The bivariate polynomial `Σ_μ c_μ X^{a_μ} Y^{b_μ}` with the coefficient words `cw` on the
monomials `ms`. -/
noncomputable def bivOfWords {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ)) (cw : List (List Bool)) :
    Polynomial (Polynomial (Cslib.BinaryField s)) :=
  ((List.range ms.length).map fun μ =>
    Polynomial.monomial (ms.getD μ (0, 0)).2
      (Polynomial.monomial (ms.getD μ (0, 0)).1 (fieldOfBits (basis hs) (cw.getD μ [])))).sum

/-- Membership in the monomial list. -/
theorem mem_monoList {w D j : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monoList w D j ↔ ab.1 + w * ab.2 ≤ D ∧ ab.2 ≤ j := by
  simp only [monoList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, a, ⟨ha, hbound⟩, hab⟩
    cases hab
    exact ⟨hbound, by omega⟩
  · rintro ⟨hbound, hb⟩
    refine ⟨ab.2, by omega, ab.1, ⟨?_, hbound⟩, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right ab.1 (w * ab.2)) hbound)
    · rfl

/-- The monomial list has no repetitions. -/
theorem nodup_monoList (w D j : ℕ) : (monoList w D j).Nodup := by
  unfold monoList
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => (List.Nodup.filter _ List.nodup_range).map
      (fun a a' h => congrArg Prod.fst h),
    List.nodup_range.imp fun {b b'} hne => ?_⟩
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨a, -, rfl⟩ ⟨a', -, h⟩
  exact hne (by simpa using (congrArg Prod.snd h).symm)

private theorem coeff_coeff_bivOfWords_term {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (cw : List (List Bool)) (a b μ : ℕ) :
    ((Polynomial.monomial (ms.getD μ (0, 0)).2
      (Polynomial.monomial (ms.getD μ (0, 0)).1
        (fieldOfBits (basis hs) (cw.getD μ [])))).coeff b).coeff a =
      if ms.getD μ (0, 0) = (a, b) then
        fieldOfBits (basis hs) (cw.getD μ []) else 0 := by
  rw [Polynomial.coeff_monomial_apply]
  by_cases hb : (ms.getD μ (0, 0)).2 = b
  · rw [ite_eq_left hb, Polynomial.coeff_monomial_apply]
    by_cases ha : (ms.getD μ (0, 0)).1 = a
    · have hp : ms.getD μ (0, 0) = (a, b) := Prod.ext ha hb
      rw [ite_eq_left ha, ite_eq_left hp]
    · have hp : ms.getD μ (0, 0) ≠ (a, b) := by
        intro hp
        exact ha (congrArg Prod.fst hp)
      rw [ite_eq_right ha, ite_eq_right hp]
  · have hp : ms.getD μ (0, 0) ≠ (a, b) := by
      intro hp
      exact hb (congrArg Prod.snd hp)
    rw [ite_eq_right hb, Polynomial.coeff_zero, ite_eq_right hp]

private theorem coeff_coeff_bivOfWords_expansion {s : ℕ} (hs : s ≠ 0) {ms : List (ℕ × ℕ)}
    (cw : List (List Bool)) (a b : ℕ) :
    ((bivOfWords hs ms cw).coeff b).coeff a =
      ((List.range ms.length).map fun μ =>
        if ms.getD μ (0, 0) = (a, b) then fieldOfBits (basis hs) (cw.getD μ []) else 0).sum := by
  classical
  unfold bivOfWords
  rw [Polynomial.coeff_list_sum_map]
  rw [Polynomial.coeff_list_sum]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro μ hμ
  exact coeff_coeff_bivOfWords_term hs ms cw a b μ

/-- The coefficient of `X^a Y^b` in `bivOfWords` is the element of the word of `(a, b)`, or `0`
if `(a, b)` is not a listed monomial. -/
theorem coeff_coeff_bivOfWords {s : ℕ} (hs : s ≠ 0) {ms : List (ℕ × ℕ)} (hms : ms.Nodup)
    (cw : List (List Bool)) (a b : ℕ) :
    ((bivOfWords hs ms cw).coeff b).coeff a =
      if (a, b) ∈ ms then fieldOfBits (basis hs) (cw.getD (ms.idxOf (a, b)) []) else 0 := by
  classical
  rw [coeff_coeff_bivOfWords_expansion]
  let g : ℕ → Cslib.BinaryField s := fun μ =>
    if ms.getD μ (0, 0) = (a, b) then fieldOfBits (basis hs) (cw.getD μ []) else 0
  change (List.map g (List.range ms.length)).sum = _
  rw [← List.sum_toFinset g List.nodup_range]
  simp only [List.toFinset_range]
  by_cases hmem : (a, b) ∈ ms
  · let i := ms.idxOf (a, b)
    have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmem
    have hi' : ms.getD i (0, 0) = (a, b) := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    calc
      (∑ j ∈ Finset.range ms.length, g j) = g i := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
        intro j hj hji
        have hjlt := Finset.mem_range.mp hj
        have hnot : ms.getD j (0, 0) ≠ (a, b) := by
          intro he
          have hgetj : ms.get ⟨j, hjlt⟩ = (a, b) := by
            calc
              ms.get ⟨j, hjlt⟩ = ms.getD j (0, 0) :=
                (List.getD_eq_get ms (0, 0) ⟨j, hjlt⟩).symm
              _ = (a, b) := he
          have hgeti : ms.get ⟨i, hi⟩ = (a, b) := by
            calc
              ms.get ⟨i, hi⟩ = ms.getD i (0, 0) :=
                (List.getD_eq_get ms (0, 0) ⟨i, hi⟩).symm
              _ = (a, b) := hi'
          have hij : (⟨j, hjlt⟩ : Fin ms.length) = ⟨i, hi⟩ :=
            (List.Nodup.get_inj_iff hms).mp (hgetj.trans hgeti.symm)
          exact hji (congrArg Fin.val hij)
        change (if ms.getD j (0, 0) = (a, b) then fieldOfBits (basis hs) (cw.getD j []) else 0) = 0
        exact ite_eq_right hnot
      _ = fieldOfBits (basis hs) (cw.getD (ms.idxOf (a, b)) []) := by
        change (if ms.getD i (0, 0) = (a, b) then fieldOfBits (basis hs) (cw.getD i []) else 0) = _
        rw [hi']
        simp [i]
      _ = if (a, b) ∈ ms then fieldOfBits (basis hs) (cw.getD (ms.idxOf (a, b)) []) else 0 := by
        simp [hmem]
  · rw [Finset.sum_eq_zero]
    · simp [hmem]
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hnot : ms.getD j (0, 0) ≠ (a, b) := by
        intro he
        apply hmem
        have hgetj : ms.get ⟨j, hjlt⟩ = (a, b) := by
          calc
            ms.get ⟨j, hjlt⟩ = ms.getD j (0, 0) :=
              (List.getD_eq_get ms (0, 0) ⟨j, hjlt⟩).symm
            _ = (a, b) := he
        exact List.mem_iff_get.mpr ⟨⟨j, hjlt⟩, hgetj⟩
      change (if ms.getD j (0, 0) = (a, b) then fieldOfBits (basis hs) (cw.getD j []) else 0) = 0
      exact ite_eq_right hnot

private theorem mulVec_interpRows_eq_zero_iff_getD_flatMap {α β : Type*} (f : α → List β)
    (s : ℕ) (d : β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = s) → ∀ (j : ℕ) (hj : j < l.length) (r : ℕ),
      r < s → (l.flatMap f).getD (r + s * j) d = (f (l[j])).getD r d
  | [], _, j, hj, _, _ => by simp at hj
  | a :: l, hf, 0, _, r, hr => by
      have hfa := hf a (by simp)
      simp only [List.flatMap_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
  | a :: l, hf, j + 1, hj, r, hr => by
      have hfa := hf a (by simp)
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hidx : r + s * (j + 1) = (f a).length + (r + s * j) := by rw [hfa]; ring
      rw [hidx, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact mulVec_interpRows_eq_zero_iff_getD_flatMap f s d l
        (fun b hb => hf b (by simp [hb])) j (by simpa using hj) r hr

private theorem mulVec_interpRows_eq_zero_iff_getD_map_range {α : Type*} (g : ℕ → α)
    (s r : ℕ) (d : α) (hr : r < s) : ((List.range s).map g).getD r d = g r := by
  simp [List.getD_eq_getElem?_getD, hr]

private theorem mulVec_interpRows_eq_zero_iff_repr_mul {s : ℕ} (hs : s ≠ 0)
    (c m : Cslib.BinaryField s) (r : Fin s) :
    (basis hs).repr (c * m) r =
      ∑ t : Fin s, (basis hs).repr c t * (basis hs).repr (basis hs t * m) r := by
  conv_lhs => rw [← (basis hs).sum_repr c]
  rw [Finset.sum_mul, map_sum]
  simp [Finsupp.finsetSum_apply]

private theorem mulVec_interpRows_eq_zero_iff_evalEval {s : ℕ} (hs : s ≠ 0)
    (ms : List (ℕ × ℕ)) (cw : List (List Bool)) (x y : Cslib.BinaryField s) :
    (bivOfWords hs ms cw).evalEval x y =
      ∑ μ ∈ Finset.range ms.length,
        fieldOfBits (basis hs) (cw.getD μ []) *
          (x ^ (ms.getD μ (0, 0)).1 * y ^ (ms.getD μ (0, 0)).2) := by
  unfold bivOfWords
  have h : ∀ l : List ℕ, (((l.map fun μ =>
      Polynomial.monomial (ms.getD μ (0, 0)).2
        (Polynomial.monomial (ms.getD μ (0, 0)).1
          (fieldOfBits (basis hs) (cw.getD μ [])))).sum).evalEval x y) =
      (l.map fun μ => fieldOfBits (basis hs) (cw.getD μ []) *
          (x ^ (ms.getD μ (0, 0)).1 * y ^ (ms.getD μ (0, 0)).2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons μ l ih =>
        simp only [List.map_cons, List.sum_cons, Polynomial.evalEval_add, ih]
        congr 1
        simp [Polynomial.evalEval, Polynomial.eval_monomial, mul_assoc]
  rw [h]
  rfl

private theorem mulVec_interpRows_eq_zero_iff_entry {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (pairs : List (List Bool × List Bool)) (j : Fin pairs.length) (r : Fin s)
    (μ : Fin ms.length) (t : Fin s) :
    Cslib.AffineDisperser.Li.rowsToZModMatrix (pairs.length * s) (s * ms.length)
        (interpRows s ms pairs) (finProdFinEquiv (j, r))
        (Fin.cast (Nat.mul_comm ms.length s) (finProdFinEquiv (μ, t))) =
      (basis hs).repr (basis hs t *
        (fieldOfBits (basis hs) (pairs[j]).1 ^ (ms[μ]).1 *
          fieldOfBits (basis hs) (pairs[j]).2 ^ (ms[μ]).2)) r := by
  unfold Cslib.AffineDisperser.Li.rowsToZModMatrix Cslib.BitString.bitsToZMod
  simp only [finProdFinEquiv_apply_val, Fin.val_cast]
  unfold interpRows
  rw [mulVec_interpRows_eq_zero_iff_getD_flatMap _ s [] pairs (by simp) j j.isLt r r.isLt]
  rw [mulVec_interpRows_eq_zero_iff_getD_map_range _ _ _ _ r.isLt]
  rw [mulVec_interpRows_eq_zero_iff_getD_flatMap _ s false ms (by simp) μ μ.isLt t t.isLt]
  rw [mulVec_interpRows_eq_zero_iff_getD_map_range _ _ _ _ t.isLt]
  rw [← repr_fieldOfBits (basis hs) _ r]
  congr 2
  rw [monoW, fob_mulW hs, fob_mulW hs, fob_powW hs, fob_powW hs, fob_unitW hs t.isLt]
  rfl

private theorem mulVec_interpRows_eq_zero_iff_vec {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (v : List Bool) (μ : Fin ms.length) (t : Fin s) :
    Cslib.BitString.bitsToZMod (s * ms.length) v
        (Fin.cast (Nat.mul_comm ms.length s) (finProdFinEquiv (μ, t))) =
      (basis hs).repr
        (fieldOfBits (basis hs) ((coeffWordsOf s ms.length v).getD μ [])) t := by
  rw [repr_fieldOfBits]
  unfold Cslib.BitString.bitsToZMod
  simp only [finProdFinEquiv_apply_val, Fin.val_cast]
  congr 1
  have hμ : (μ : ℕ) < ms.length := μ.isLt
  have hcw : (coeffWordsOf s ms.length v).getD μ [] = (v.drop (μ * s)).take s := by
    simp [coeffWordsOf, hμ]
  rw [hcw]
  have hidx : (t : ℕ) + s * μ = μ * s + t := by ring
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, t.isLt,
    ite_true, hidx]

private theorem mulVec_interpRows_eq_zero_iff_row {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (pairs : List (List Bool × List Bool)) (v : List Bool)
    (j : Fin pairs.length) (r : Fin s) :
    Matrix.mulVec (Cslib.AffineDisperser.Li.rowsToZModMatrix (pairs.length * s) (s * ms.length)
        (interpRows s ms pairs)) (Cslib.BitString.bitsToZMod (s * ms.length) v)
        (finProdFinEquiv (j, r)) =
      (basis hs).repr
        ((bivOfWords hs ms (coeffWordsOf s ms.length v)).evalEval
          (fieldOfBits (basis hs) (pairs[j]).1)
          (fieldOfBits (basis hs) (pairs[j]).2)) r := by
  rw [Matrix.mulVec, dotProduct]
  rw [← (finProdFinEquiv.trans (finCongr (Nat.mul_comm ms.length s))).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.trans_apply, finCongr_apply,
    mulVec_interpRows_eq_zero_iff_entry hs ms pairs j r,
    mulVec_interpRows_eq_zero_iff_vec hs ms v]
  rw [mulVec_interpRows_eq_zero_iff_evalEval, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hm : ms.getD μ (0, 0) = ms[μ] := List.getD_eq_getElem _ _ μ.isLt
  rw [hm, mulVec_interpRows_eq_zero_iff_repr_mul hs]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- Kernel bridge: a bit vector is in the kernel of the interpolation matrix iff its polynomial
vanishes at all pairs. -/
theorem mulVec_interpRows_eq_zero_iff {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (pairs : List (List Bool × List Bool)) {v : List Bool}
    (_hv : v.length = s * ms.length) :
    Matrix.mulVec (Cslib.AffineDisperser.Li.rowsToZModMatrix (pairs.length * s) (s * ms.length)
        (interpRows s ms pairs)) (Cslib.BitString.bitsToZMod (s * ms.length) v) = 0 ↔
      ∀ p ∈ pairs, (bivOfWords hs ms (coeffWordsOf s ms.length v)).evalEval
        (fieldOfBits (basis hs) p.1) (fieldOfBits (basis hs) p.2) = 0 := by
  constructor
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    apply (basis hs).repr.injective
    ext r
    have hrow := congrFun h (finProdFinEquiv (⟨j, hj⟩, r))
    rw [mulVec_interpRows_eq_zero_iff_row hs ms pairs v ⟨j, hj⟩ r] at hrow
    simpa using hrow
  · intro h
    funext i
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [mulVec_interpRows_eq_zero_iff_row hs ms pairs v j r]
    have hval := h pairs[j] (List.getElem_mem j.isLt)
    rw [hval, map_zero]
    rfl

/-- The interpolation matrix has `|pairs| · s` rows of `s · |ms|` bits. -/
theorem shape_interpRows (s : ℕ) (ms : List (ℕ × ℕ)) (pairs : List (List Bool × List Bool)) :
    (interpRows s ms pairs).length = pairs.length * s ∧
      ∀ row ∈ interpRows s ms pairs, row.length = s * ms.length := by
  constructor
  · simp [interpRows, List.length_flatMap, List.length_map, List.length_range]
  · intro row hrow
    simp only [interpRows, List.mem_flatMap, List.mem_map] at hrow
    rcases hrow with ⟨p, hp, r, hr, rfl⟩
    simp [List.length_flatMap, List.length_map, List.length_range, Nat.mul_comm]

private lemma bivOfWords_ne_zero_iff_chunk_eq {s n : ℕ} (v : List Bool) (μ : ℕ) (hμ : μ < n) :
    (coeffWordsOf s n v).getD μ [] = (v.drop (μ * s)).take s := by
  simp [coeffWordsOf, hμ]

private lemma bivOfWords_ne_zero_iff_chunk_length {s n : ℕ}
    {v : List Bool} (hv : v.length = s * n) {μ : ℕ} (hμ : μ < n) :
    ((coeffWordsOf s n v).getD μ []).length = s := by
  rw [bivOfWords_ne_zero_iff_chunk_eq v μ hμ, List.length_take]
  have hbound : μ * s + s ≤ s * n := by
    calc
      μ * s + s = (μ + 1) * s := by rw [Nat.succ_mul]
      _ ≤ n * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hμ)
      _ = s * n := Nat.mul_comm _ _
  have hremain : s ≤ s * n - μ * s := by omega
  rw [List.length_drop, hv]
  exact Nat.min_eq_left hremain

private lemma bivOfWords_ne_zero_iff_chunk_cover {s n : ℕ} (hs : s ≠ 0)
    {v : List Bool} (hv : v.length = s * n) (hany : v.any id = true) :
    ∃ μ < n, ((coeffWordsOf s n v).getD μ []).any id = true := by
  obtain ⟨b, hbmem, hbtrue⟩ := List.any_eq_true.mp hany
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hbmem
  let μ := i / s
  let t := i % s
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  have hμ : μ < n := by
    dsimp [μ]
    apply (Nat.div_lt_iff_lt_mul hspos).2
    calc
      i < v.length := hi
      _ = s * n := hv
      _ = n * s := Nat.mul_comm _ _
  have ht : t < s := Nat.mod_lt _ hspos
  have hdecomp : i = μ * s + t := by
    dsimp [μ, t]
    simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div i s).symm
  have hchunk : (coeffWordsOf s n v).getD μ [] = (v.drop (μ * s)).take s :=
    bivOfWords_ne_zero_iff_chunk_eq v μ hμ
  have hdrop : t < (v.drop (μ * s)).length := by
    rw [List.length_drop, hv]
    have hbound : μ * s + s ≤ s * n := by
      calc
        μ * s + s = (μ + 1) * s := by rw [Nat.succ_mul]
        _ ≤ n * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hμ)
        _ = s * n := Nat.mul_comm _ _
    omega
  have htake : t < ((v.drop (μ * s)).take s).length := by
    rw [List.length_take]
    omega
  have hidx : μ * s + t < v.length := by
    rw [← hdecomp]
    exact hi
  have hval : ((v.drop (μ * s)).take s)[t] = true := by
    calc
      ((v.drop (μ * s)).take s)[t] = (v.drop (μ * s))[t] := List.getElem_take
      _ = v[μ * s + t] := (List.getElem_drop' hidx).symm
      _ = v[i] := by simp [hdecomp]
      _ = true := hbi.trans hbtrue
  refine ⟨μ, hμ, ?_⟩
  rw [hchunk]
  exact List.any_eq_true.mpr ⟨_, List.getElem_mem htake, hval⟩

private lemma bivOfWords_ne_zero_iff_chunk_sublist {s : ℕ} (v : List Bool) (μ : ℕ) :
    ((v.drop (μ * s)).take s).Sublist v :=
  (List.take_sublist s (v.drop (μ * s))).trans (List.drop_sublist (μ * s) v)

/-- The polynomial of a bit vector is nonzero iff some bit is set. -/
theorem bivOfWords_ne_zero_iff {s : ℕ} (hs : s ≠ 0) {ms : List (ℕ × ℕ)} (hms : ms.Nodup)
    {v : List Bool} (hv : v.length = s * ms.length) :
    bivOfWords hs ms (coeffWordsOf s ms.length v) ≠ 0 ↔ v.any id = true := by
  constructor
  · intro hQ
    by_contra hAny
    have hvfalse : v.any id = false := by
      cases h : v.any id <;> simp_all
    have hzero : bivOfWords hs ms (coeffWordsOf s ms.length v) = 0 := by
      apply AddMonoidAlgebra.ext
      ext b a
      simp only [Polynomial.coeff_zero]
      rw [coeff_coeff_bivOfWords hs hms (coeffWordsOf s ms.length v) a b]
      by_cases hab : (a, b) ∈ ms
      · rw [ite_eq_left hab]
        let μ := ms.idxOf (a, b)
        have hμ : μ < ms.length := by
          dsimp [μ]
          exact List.idxOf_lt_length_iff.mpr hab
        have hlen := bivOfWords_ne_zero_iff_chunk_length hv hμ
        have hsub := bivOfWords_ne_zero_iff_chunk_sublist (s := s) v μ
        have hfalse : ((v.drop (μ * s)).take s).any id = false := by
          cases hc : ((v.drop (μ * s)).take s).any id with
          | false => rfl
          | true =>
              obtain ⟨c, hc_mem, hc_true⟩ := List.any_eq_true.mp hc
              have hmem : c ∈ v := hsub.subset hc_mem
              have hvany : v.any id = true := List.any_eq_true.mpr ⟨c, hmem, hc_true⟩
              simp [hvfalse] at hvany
        have hwordfalse : ((coeffWordsOf s ms.length v).getD μ []).any id = false := by
          rw [bivOfWords_ne_zero_iff_chunk_eq v μ hμ]
          exact hfalse
        have hfield : fieldOfBits (basis hs) ((coeffWordsOf s ms.length v).getD μ []) = 0 :=
          (fob_eq_zero_iff hs hlen).2 hwordfalse
        simpa [μ] using hfield
      · rw [ite_eq_right hab]
    exact hQ hzero
  · intro hany hzero
    obtain ⟨μ, hμ, hchunk⟩ := bivOfWords_ne_zero_iff_chunk_cover hs hv hany
    let ab : ℕ × ℕ := ms[μ]
    have hab : ab ∈ ms := by
      dsimp [ab]
      exact List.getElem_mem hμ
    have hidx : ms.idxOf ab = μ := by
      dsimp [ab]
      exact hms.idxOf_getElem μ hμ
    have hlen := bivOfWords_ne_zero_iff_chunk_length hv hμ
    have hfield : fieldOfBits (basis hs) ((coeffWordsOf s ms.length v).getD μ []) ≠ 0 := by
      intro hz
      have hz' := (fob_eq_zero_iff hs hlen).mp hz
      rw [hchunk] at hz'
      cases hz'
    have hcoeff :
        ((bivOfWords hs ms (coeffWordsOf s ms.length v)).coeff ab.2).coeff ab.1 ≠ 0 := by
      rw [coeff_coeff_bivOfWords hs hms (coeffWordsOf s ms.length v) ab.1 ab.2]
      simp only [hab, ite_eq_left]
      simpa [hidx] using hfield
    exact hcoeff (by simp [hzero])

/-- Every polynomial supported on `ms` is `bivOfWords` of its coefficient vector. -/
noncomputable def vecOf {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (Q : Polynomial (Polynomial (Cslib.BinaryField s))) : List Bool :=
  ms.flatMap fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1)

/-- The `μ`-th coefficient chunk of `vecOf` is the word of the coefficient at `ms[μ]`. -/
private theorem bivOfWords_vecOf_coeffWords {s : ℕ} (hs : s ≠ 0) (ms : List (ℕ × ℕ))
    (Q : Polynomial (Polynomial (Cslib.BinaryField s))) :
    coeffWordsOf s ms.length (vecOf hs ms Q) =
      ms.map (fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1)) := by
  apply List.ext_getElem
  · simp [coeffWordsOf]
  · intro i hi₁ hi₂
    have hi : i < ms.length := by simpa using hi₂
    have hf : ∀ ab ∈ ms, (wordOf hs ((Q.coeff ab.2).coeff ab.1)).length = s := by
      intro ab hab
      exact length_wordOf hs _
    have hlenvec : (vecOf hs ms Q).length = s * ms.length := by
      calc
        _ = ms.length * s := by simp [vecOf, List.length_flatMap, length_wordOf]
        _ = s * ms.length := Nat.mul_comm _ _
    simp only [coeffWordsOf, List.getElem_map, List.getElem_range]
    change ((vecOf hs ms Q).drop (i * s)).take s =
      wordOf hs ((Q.coeff ms[i].2).coeff ms[i].1)
    apply List.ext_getElem
    · have hremain : s ≤ (vecOf hs ms Q).length - i * s := by
        rw [hlenvec]
        have hmul : i * s + s ≤ s * ms.length := by
          calc
            i * s + s = (i + 1) * s := by rw [Nat.succ_mul]
            _ ≤ ms.length * s := Nat.mul_le_mul_right s (Nat.succ_le_iff.mpr hi)
            _ = s * ms.length := Nat.mul_comm _ _
        omega
      rw [List.length_take, List.length_drop, min_eq_left hremain, length_wordOf]
    · intro j hj₁ hj₂
      have hj : j < s := by simpa [length_wordOf] using hj₂
      have hidx := List.getElem?_flatMap_mul_add ms
        (fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1)) s hf hi hj
      have hbound : i * s + j <
          (ms.flatMap fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1)).length := by
        have hlen :
            (ms.flatMap fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1)).length =
              ms.length * s := by
          rw [List.length_flatMap]
          calc
            (ms.map fun ab => (wordOf hs ((Q.coeff ab.2).coeff ab.1)).length).sum =
                (ms.map fun _ => s).sum := by
              apply congrArg List.sum
              apply List.map_congr_left
              intro ab hab
              exact hf ab hab
            _ = ms.length * s := by simp
        rw [hlen]
        calc
          i * s + j < (i + 1) * s := by rw [Nat.succ_mul]; omega
          _ ≤ ms.length * s := Nat.mul_le_mul_right s (Nat.succ_le_iff.mpr hi)
      have hj' : j < (wordOf hs ((Q.coeff ms[i].2).coeff ms[i].1)).length := by
        simpa [length_wordOf] using hj
      have hval : (ms.flatMap fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1))[i * s + j] =
          (wordOf hs ((Q.coeff ms[i].2).coeff ms[i].1))[j] := by
        have hopt := hidx
        rw [List.getElem?_eq_getElem hbound, List.getElem?_eq_getElem hj'] at hopt
        exact Option.some.inj hopt
      rw [List.getElem_take, List.getElem_drop]
      simpa [vecOf] using hval

/-- A polynomial supported on `ms` is recovered from its coefficient vector. -/
theorem bivOfWords_vecOf {s : ℕ} (hs : s ≠ 0) {ms : List (ℕ × ℕ)} (hms : ms.Nodup)
    {Q : Polynomial (Polynomial (Cslib.BinaryField s))}
    (hQ : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ ms) :
    (vecOf hs ms Q).length = s * ms.length ∧
      bivOfWords hs ms (coeffWordsOf s ms.length (vecOf hs ms Q)) = Q := by
  constructor
  · calc
      _ = ms.length * s := by simp [vecOf, List.length_flatMap, length_wordOf]
      _ = s * ms.length := Nat.mul_comm _ _
  · apply AddMonoidAlgebra.ext
    ext b a
    rw [coeff_coeff_bivOfWords hs hms (coeffWordsOf s ms.length (vecOf hs ms Q)) a b]
    by_cases hab : (a, b) ∈ ms
    · rw [ite_eq_left hab]
      have hcw := bivOfWords_vecOf_coeffWords hs ms Q
      rw [hcw]
      have hlt : ms.idxOf (a, b) < ms.length := List.idxOf_lt_length_iff.mpr hab
      have hmapped : (ms.map (fun ab => wordOf hs ((Q.coeff ab.2).coeff ab.1))).getD
          (ms.idxOf (a, b)) [] = wordOf hs ((Q.coeff b).coeff a) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
        simp [List.getElem_idxOf hlt]
      rw [hmapped, fob_wordOf]
    · rw [ite_eq_right hab]
      have hz : (Q.coeff b).coeff a = 0 := by
        by_contra hn
        exact hab (hQ a b hn)
      exact hz.symm

/-- A kernel vector of the interpolation system on the monomials of `Y`-degree at most `j`. -/
def interpAt (P : NWParams) (pairs : List (List Bool × List Bool)) (j : ℕ) : List Bool :=
  Cslib.AffineDisperser.Li.kernelVecBits (P.fieldDeg * (monoList P.weight P.sudanDeg j).length)
    (interpRows P.fieldDeg (monoList P.weight P.sudanDeg j) pairs)

/-- The least `j ≤ D / w` whose system has a nonzero kernel vector, with the coefficient words of
that vector. -/
def interpolate (P : NWParams) (pairs : List (List Bool × List Bool)) : ℕ × List (List Bool) :=
  match (List.range (P.sudanDeg / P.weight + 1)).find? (fun j => (interpAt P pairs j).any id) with
  | some j =>
    (j, coeffWordsOf P.fieldDeg (monoList P.weight P.sudanDeg j).length (interpAt P pairs j))
  | none => (0, [])

/-- The interpolant as a list of monomials with coefficient words. -/
def interpBiv (P : NWParams) (pairs : List (List Bool × List Bool)) :
    List ((ℕ × ℕ) × List Bool) :=
  (monoList P.weight P.sudanDeg (interpolate P pairs).1).zip (interpolate P pairs).2

/-- The interpolant as a bivariate polynomial over `GF(2^s)`. -/
noncomputable def interpPoly (P : NWParams) (hs : P.fieldDeg ≠ 0)
    (pairs : List (List Bool × List Bool)) :
    Polynomial (Polynomial (Cslib.BinaryField P.fieldDeg)) :=
  bivOfWords hs (monoList P.weight P.sudanDeg (interpolate P pairs).1) (interpolate P pairs).2

/-- A nonzero kernel bit vector on the
monomials through level `j` gives a Sudan interpolant of `Y`-degree at most `j`. -/
private theorem interpolate_spec_kernel_to_interpolant {P : NWParams}
    (hs : P.fieldDeg ≠ 0) {pairs : List (List Bool × List Bool)} (j : ℕ)
    (hj : (interpAt P pairs j).any id = true) :
    let α := fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].1
    let β := fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].2
    Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg
      (bivOfWords hs (monoList P.weight P.sudanDeg j)
        (coeffWordsOf P.fieldDeg (monoList P.weight P.sudanDeg j).length
          (interpAt P pairs j))) ∧
      (bivOfWords hs (monoList P.weight P.sudanDeg j)
        (coeffWordsOf P.fieldDeg (monoList P.weight P.sudanDeg j).length
          (interpAt P pairs j))).natDegree ≤ j := by
  dsimp only
  let ms := monoList P.weight P.sudanDeg j
  let v := interpAt P pairs j
  let cw := coeffWordsOf P.fieldDeg ms.length v
  let Q := bivOfWords hs ms cw
  change Cslib.Code.Sudan.IsInterpolant
      (fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].1)
      (fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].2)
      P.weight P.sudanDeg Q ∧ Q.natDegree ≤ j
  have hms : ms.Nodup := by
    exact nodup_monoList P.weight P.sudanDeg j
  have hv : v.length = P.fieldDeg * ms.length := by
    dsimp [v, interpAt]
    exact Cslib.AffineDisperser.Li.length_kernelVecBits _ _
  have hrows := shape_interpRows P.fieldDeg ms pairs
  have hker := Cslib.AffineDisperser.Li.mulVec_kernelVecBits
    (r := pairs.length * P.fieldDeg) (n := P.fieldDeg * ms.length)
    (interpRows P.fieldDeg ms pairs) hrows.1 hrows.2
  have hzero := (mulVec_interpRows_eq_zero_iff hs ms pairs hv).mp hker
  have hne : Q ≠ 0 := by
    apply (bivOfWords_ne_zero_iff hs hms hv).2
    exact hj
  have hwd : Cslib.Code.Sudan.WeightedDegreeLE P.weight P.sudanDeg Q := by
    intro a b hab
    change ((bivOfWords hs ms cw).coeff b).coeff a ≠ 0 at hab
    rw [coeff_coeff_bivOfWords hs hms cw a b] at hab
    have hm : (a, b) ∈ ms := by
      by_contra hnot
      simp [hnot] at hab
    exact (mem_monoList.mp (by simpa [ms] using hm)).1
  have hdeg : Q.natDegree ≤ j := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun b hb => ?_
    apply AddMonoidAlgebra.ext
    ext a
    change ((bivOfWords hs ms cw).coeff b).coeff a = 0
    rw [coeff_coeff_bivOfWords hs hms cw a b]
    have hm : (a, b) ∉ ms := by
      intro hm
      have hb' := (mem_monoList.mp (by simpa [ms] using hm)).2
      omega
    simp [hm]
  refine ⟨⟨hne, hwd, ?_⟩, hdeg⟩
  intro i
  have hi : pairs[i] ∈ pairs := List.getElem_mem i.isLt
  simpa [Q, cw, ms] using hzero pairs[i] hi

/-- An interpolant of `Y`-degree at most
`j` gives a nonzero kernel vector for the system on monomials through level `j`. -/
private theorem interpolate_spec_interpolant_to_kernel {P : NWParams}
    (hs : P.fieldDeg ≠ 0) {pairs : List (List Bool × List Bool)} (j : ℕ)
    (Q : Polynomial (Polynomial (Cslib.BinaryField P.fieldDeg)))
    (hQ : Cslib.Code.Sudan.IsInterpolant
      (fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].1)
      (fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].2)
      P.weight P.sudanDeg Q) (hdeg : Q.natDegree ≤ j) :
    (interpAt P pairs j).any id = true := by
  classical
  let ms := monoList P.weight P.sudanDeg j
  let v := vecOf hs ms Q
  have hms : ms.Nodup := by
    exact nodup_monoList P.weight P.sudanDeg j
  have hsupport : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ ms := by
    intro a b hab
    have hwd := hQ.weightedDegree_le a b hab
    have hbne : Q.coeff b ≠ 0 := by
      intro hz
      apply hab
      simp [hz]
    have hbdeg : b ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hbne
    exact mem_monoList.mpr ⟨hwd, hbdeg.trans hdeg⟩
  have hvec := bivOfWords_vecOf hs hms hsupport
  have hvanish : ∀ p ∈ pairs,
      (bivOfWords hs ms (coeffWordsOf P.fieldDeg ms.length v)).evalEval
        (fieldOfBits (basis hs) p.1) (fieldOfBits (basis hs) p.2) = 0 := by
    intro p hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp
    have hEval := hQ.evalEval_eq_zero ⟨i, hi⟩
    rw [hvec.2]
    simpa [hip] using hEval
  have hkernel :=
    (mulVec_interpRows_eq_zero_iff hs ms pairs hvec.1).2 hvanish
  have hpolyNe : bivOfWords hs ms (coeffWordsOf P.fieldDeg ms.length v) ≠ 0 := by
    rw [hvec.2]
    exact hQ.ne_zero
  have hany : v.any id = true :=
    (bivOfWords_ne_zero_iff hs hms hvec.1).mp hpolyNe
  have hvecNe : Cslib.BitString.bitsToZMod
      (P.fieldDeg * ms.length) v ≠ 0 := by
    intro hz
    have hfalse := (Cslib.AffineDisperser.Li.bitsToZModVec_eq_zero_iff hvec.1).mp hz
    exact Bool.false_ne_true (hfalse.symm.trans hany)
  have hfound := Cslib.AffineDisperser.Li.kernelVecBits_any_of_exists
    (interpRows P.fieldDeg ms pairs)
    (shape_interpRows P.fieldDeg ms pairs).1
    (shape_interpRows P.fieldDeg ms pairs).2
    ⟨Cslib.BitString.bitsToZMod (P.fieldDeg * ms.length) v,
      hvecNe, hkernel⟩
  simpa [interpAt, ms] using hfound

/-- The bounded search finds its first level
with a nonzero kernel vector. -/
private theorem interpolate_spec_search {P : NWParams}
    (hs : P.fieldDeg ≠ 0) {pairs : List (List Bool × List Bool)}
    (hN : pairs.length < (Cslib.Code.Sudan.monomials P.weight P.sudanDeg).card) :
    ∃ j, (List.range (P.sudanDeg / P.weight + 1)).find?
        (fun k => (interpAt P pairs k).any id) = some j ∧
      (interpAt P pairs j).any id = true ∧
      ∀ k < j, (interpAt P pairs k).any id = false := by
  classical
  have hw : 1 ≤ P.weight := by
    simp [NWParams.weight]
  let α := fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].1
  let β := fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].2
  obtain ⟨Q₀, hQ₀⟩ := Cslib.Code.Sudan.exists_isInterpolant α β
    (d := P.weight) (D := P.sudanDeg) (by simpa using hN)
  have hdegMul := hQ₀.natDegree_mul_le
  have hdeg : Q₀.natDegree ≤ P.sudanDeg / P.weight :=
    (Nat.le_div_iff_mul_le (by omega)).2 hdegMul
  have hhit := interpolate_spec_interpolant_to_kernel hs
    (j := Q₀.natDegree) Q₀ hQ₀ (Nat.le_refl _)
  let L := List.range (P.sudanDeg / P.weight + 1)
  cases hfind : L.find? (fun k => (interpAt P pairs k).any id) with
  | none =>
      have hfalse := (List.find?_eq_none.mp hfind) Q₀.natDegree
        (List.mem_range.mpr (by omega))
      simp [hhit] at hfalse
  | some j =>
      have hpred := List.find?_some hfind
      obtain ⟨_, i, hi, hget, hbefore⟩ :=
        List.find?_eq_some_iff_getElem.mp hfind
      have hji : i = j := by simpa [L] using hget
      subst j
      have hpred' : (interpAt P pairs i).any id = true := by simpa [L] using hpred
      refine ⟨i, ?_, hpred', ?_⟩
      · simp [L]
      · intro k hk
        have hbad := hbefore k hk
        have hget : L[k] = k := by simp [L]
        rw [hget] at hbad
        simpa using hbad

/-- For distinct pairs of words of length `s`, fewer than the monomials of weighted degree `≤ D`,
`interpolate` returns a Sudan interpolant of least `Y`-degree, with one coefficient word per
monomial of its level. -/
theorem interpolate_spec {P : NWParams} (hs : P.fieldDeg ≠ 0)
    {pairs : List (List Bool × List Bool)}
    (hN : pairs.length < (Cslib.Code.Sudan.monomials P.weight P.sudanDeg).card) :
    let α := fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].1
    let β := fun i : Fin pairs.length => fieldOfBits (basis hs) pairs[i].2
    Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg (interpPoly P hs pairs) ∧
      (∀ Q', Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg Q' →
        (interpPoly P hs pairs).natDegree ≤ Q'.natDegree) ∧
      (interpolate P pairs).2.length =
        (monoList P.weight P.sudanDeg (interpolate P pairs).1).length := by
  classical
  obtain ⟨j, hfind, hj, hjmin⟩ :=
    interpolate_spec_search hs hN
  have hinterp := interpolate_spec_kernel_to_interpolant hs j hj
  have hres : interpolate P pairs =
      (j, coeffWordsOf P.fieldDeg (monoList P.weight P.sudanDeg j).length
        (interpAt P pairs j)) := by
    simp [interpolate, hfind]
  refine ⟨?_, ?_, ?_⟩
  · simp only [interpPoly, hres]
    exact hinterp.1
  · intro Q' hQ'
    simp only [interpPoly, hres]
    have hbound := hinterp.2
    by_contra hnot
    have hlt : Q'.natDegree < j := by omega
    have hhit := interpolate_spec_interpolant_to_kernel hs
      (j := Q'.natDegree) Q' hQ' (by omega)
    have hfalse := hjmin Q'.natDegree hlt
    rw [hfalse] at hhit
    cases hhit
  · rw [hres]
    simp [coeffWordsOf]

end Interp

end Cslib.Kolmogorov.NW

/-! ### Sudan's root lemma with repeated abscissae -/

namespace Cslib.Code.Sudan
open Polynomial

/-- An interpolant vanishes at a polynomial of degree `≤ d` that agrees with more than `D` points,
provided the abscissae are distinct on the agreement set. -/
theorem IsInterpolant.eval_eq_zero_of_injOn {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {α w : ι → F} {d D : ℕ} {Q : Polynomial (Polynomial F)} (hQ : IsInterpolant α w d D Q)
    {P : Polynomial F} (hα : Set.InjOn α {i | P.eval (α i) = w i}) (hP : P.natDegree ≤ d)
    (hagree : D < (Finset.univ.filter fun i => P.eval (α i) = w i).card) : Q.eval P = 0 := by
  classical
  let agree : Finset ι := Finset.univ.filter fun i => P.eval (α i) = w i
  have hagree' : D < agree.card := by simpa [agree] using hagree
  have hinj : Set.InjOn α (agree : Set ι) := hα.mono (by
    intro i hi
    exact (Finset.mem_filter.mp hi).2)
  have hcard : D < (agree.image α).card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hagree'
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (agree.image α) ?_ ?_
  · exact (degree_le_natDegree.trans
      (Nat.cast_le.2 (hQ.weightedDegree_le.natDegree_eval_le hP))).trans_lt
      (by exact_mod_cast hcard)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : P.eval (α i) = w i := by simpa [agree] using hi
    rw [Polynomial.eval_eval_eq_evalEval, hi', hQ.evalEval_eq_zero]

/-- For an interpolant of least `Y`-degree and a polynomial `P` as above, `P` is a simple root:
`Q = (Y - P) S` with `S(P) ≠ 0` of degree at most `D - d`. -/
theorem exists_eq_mul_eval_ne_zero_of_injOn {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {α w : ι → F} {d D : ℕ} {Q : Polynomial (Polynomial F)} (hQ : IsInterpolant α w d D Q)
    (hmin : ∀ Q', IsInterpolant α w d D Q' → Q.natDegree ≤ Q'.natDegree) {P : Polynomial F}
    (hα : Set.InjOn α {i | P.eval (α i) = w i}) (hP : P.natDegree ≤ d)
    (hagree : D < (Finset.univ.filter fun i => P.eval (α i) = w i).card) :
    ∃ S : Polynomial (Polynomial F), Q = (Polynomial.X - Polynomial.C P) * S ∧
      S.eval P ≠ 0 ∧ (S.eval P).natDegree ≤ D - d := by
  obtain ⟨S, rfl⟩ := Polynomial.dvd_iff_isRoot.2
    (hQ.eval_eq_zero_of_injOn hα hP hagree)
  have hwd := add_mul_add_one_le_of_mul hP hQ.weightedDegree_le
  have hSwd : WeightedDegreeLE d (D - d) S := fun a b hab => by
    have := hwd a b hab
    rw [mul_add, mul_one] at this
    omega
  have hS0 : S ≠ 0 := fun h => hQ.ne_zero (by rw [h, mul_zero])
  refine ⟨S, rfl, fun hSP => ?_, hSwd.natDegree_eval_le hP⟩
  obtain ⟨S₂, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hSP
  have hS : IsInterpolant α w d D ((Polynomial.X - Polynomial.C P) * S₂) := by
    refine ⟨hS0, fun a b hab => ?_, fun i => ?_⟩
    · have := hwd a b hab
      rw [mul_add, mul_one] at this
      omega
    · have h := hQ.evalEval_eq_zero i
      rw [evalEval_mul, evalEval_sub, evalEval_X, evalEval_C,
        evalEval_mul, evalEval_sub, evalEval_X, evalEval_C] at h
      rw [evalEval_mul, evalEval_sub, evalEval_X, evalEval_C]
      rcases mul_eq_zero.1 h with h' | h'
      · rw [h', zero_mul]
      · exact h'
  have hmon : (Polynomial.X - Polynomial.C P).Monic := Polynomial.monic_X_sub_C P
  have := hmin _ hS
  rw [hmon.natDegree_mul' (by simpa using hS0), Polynomial.natDegree_X_sub_C] at this
  omega

end Cslib.Code.Sudan

namespace Cslib.Kolmogorov.NW

/-! ### Truncated polynomial arithmetic on coefficient words -/

section Trunc
open Cslib.BinaryField

/-- The product of two coefficient-word polynomials modulo `X ^ n` (exactly `n` words). -/
def mulTruncW (s n : ℕ) (f g : List (List Bool)) : List (List Bool) :=
  (List.range n).map fun i => Cslib.BitString.listXor s
    ((List.range (i + 1)).map fun j => mulW s (f.getD j []) (g.getD (i - j) []))

/-- The sum of two coefficient-word polynomials. -/
def addPolyW (s : ℕ) (f g : List (List Bool)) : List (List Bool) :=
  (List.range (max f.length g.length)).map fun i => addW s (f.getD i []) (g.getD i [])

/-- The polynomial `1` with `n` coefficient words. -/
def oneTruncW (s n : ℕ) : List (List Bool) :=
  (List.range n).map fun i => if i = 0 then unitW s 0 else zeroW s

/-- The power `f ^ e` modulo `X ^ n`. -/
def powTruncW (s n : ℕ) (f : List (List Bool)) (e : ℕ) : List (List Bool) :=
  (fun acc => mulTruncW s n acc f)^[e] (oneTruncW s n)

/-- The polynomial `X + τ`. -/
def linW (s : ℕ) (τ : List Bool) : List (List Bool) := [τ, unitW s 0]

/-- Two polynomials agree below `n` when their coefficients at all `i < n` coincide. -/
def AgreeBelow {R : Type*} [Semiring R] (n : ℕ) (p q : Polynomial R) : Prop :=
  ∀ i < n, p.coeff i = q.coeff i

variable {s : ℕ} (hs : s ≠ 0)

private theorem coeff_mulTruncW_list_sum_range {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
      simp [ih]

/-- The coefficients of the truncated product are those of the product below `n`, and `0` above. -/
theorem coeff_mulTruncW (n : ℕ) (f g : List (List Bool)) (i : ℕ) :
    (polyOfWords hs (mulTruncW s n f g)).coeff i =
      if i < n then (polyOfWords hs f * polyOfWords hs g).coeff i else 0 := by
  by_cases hi : i < n
  · simp only [ite_eq_left hi]
    rw [coeff_polyOfWords]
    simp only [mulTruncW, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [Cslib.BinaryField.fieldOfBits_listXor]
    rw [List.map_map]
    simp_rw [Function.comp_def, fob_mulW hs]
    rw [coeff_mulTruncW_list_sum_range]
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_polyOfWords, List.getD_eq_getElem?_getD]
  · simp [coeff_polyOfWords, mulTruncW, hi]

/-- `addPolyW` computes the sum. -/
theorem polyOfWords_addPolyW (f g : List (List Bool)) :
    polyOfWords hs (addPolyW s f g) = polyOfWords hs f + polyOfWords hs g := by
  apply AddMonoidAlgebra.ext
  ext i
  rw [coeff_polyOfWords, Polynomial.coeff_add, coeff_polyOfWords, coeff_polyOfWords]
  by_cases hi : i < max f.length g.length
  · simp only [addPolyW, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact fob_addW hs (f.getD i []) (g.getD i [])
  · have hm : max f.length g.length ≤ i := Nat.le_of_not_gt hi
    have hf : f.getD i [] = [] :=
      List.getD_eq_default (l := f) (d := []) (le_trans (le_max_left _ _) hm)
    have hg : g.getD i [] = [] :=
      List.getD_eq_default (l := g) (d := []) (le_trans (le_max_right _ _) hm)
    have hsum : (addPolyW s f g).getD i [] = [] := by
      apply List.getD_eq_default (l := addPolyW s f g) (d := [])
      simpa [addPolyW] using hm
    rw [hsum, hf, hg]
    simp [Cslib.BinaryField.fieldOfBits_nil]

/-- `linW τ` is the polynomial `X + τ`. -/
theorem polyOfWords_linW (τ : List Bool) :
    polyOfWords hs (linW s τ) = Polynomial.X + Polynomial.C (fieldOfBits (basis hs) τ) := by
  simp [linW, polyOfWords, fob_unitW_zero]
  ring

/-- Appending a coefficient word adds a monomial of degree `|A|`. -/
theorem polyOfWords_append_singleton (A : List (List Bool)) (c : List Bool) :
    polyOfWords hs (A ++ [c]) =
      polyOfWords hs A + Polynomial.C (fieldOfBits (basis hs) c) * Polynomial.X ^ A.length := by
  induction A with
  | nil => simp [polyOfWords]
  | cons a A ih =>
      simp only [List.cons_append, List.length_cons, polyOfWords]
      rw [ih, pow_succ]
      ring

/-- Agreement below `n` is preserved by products. -/
theorem AgreeBelow.mul {R : Type*} [CommSemiring R] {n : ℕ} {p p' q q' : Polynomial R}
    (hp : AgreeBelow n p p') (hq : AgreeBelow n q q') : AgreeBelow n (p * q) (p' * q') := by
  intro i hi
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hp j (by omega), hq (i - j) (by omega)]

/-- The truncated power agrees with the power below `n`. -/
theorem agreeBelow_powTruncW {n : ℕ} (f : List (List Bool)) (e : ℕ) :
    AgreeBelow n (polyOfWords hs (powTruncW s n f e)) (polyOfWords hs f ^ e) := by
  have hbase : AgreeBelow n (polyOfWords hs (oneTruncW s n)) 1 := by
    intro i hi
    rw [coeff_polyOfWords]
    rw [show (oneTruncW s n).getD i [] =
        (if i = 0 then unitW s 0 else zeroW s) from by
      simp only [oneTruncW, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some]]
    by_cases hiz : i = 0
    · subst i
      rw [Polynomial.coeff_one]
      simp [fob_unitW_zero hs]
    · rw [Polynomial.coeff_one]
      simp [hiz, fob_zeroW hs]
  induction e with
  | zero =>
      intro i hi
      simpa [powTruncW] using hbase i hi
  | succ e ih =>
      have hiter : powTruncW s n f (e + 1) =
          mulTruncW s n (powTruncW s n f e) f := by
        simp only [powTruncW, Function.iterate_succ_apply']
      intro i hi
      rw [hiter, coeff_mulTruncW hs]
      simp only [hi, ↓reduceIte]
      have hmul : AgreeBelow n
          (polyOfWords hs (powTruncW s n f e) * polyOfWords hs f)
          ((polyOfWords hs f ^ e) * polyOfWords hs f) :=
        AgreeBelow.mul ih (fun _ _ => rfl)
      simpa only [pow_succ] using hmul i hi

/-- The truncated product has `n` words of length `s`. -/
theorem shape_mulTruncW (n : ℕ) (f g : List (List Bool)) :
    (mulTruncW s n f g).length = n ∧ ∀ c ∈ mulTruncW s n f g, c.length = s := by
  constructor
  · simp [mulTruncW]
  · intro c hc
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    exact Cslib.BitString.length_listXor s _

/-- The sum has `max |f| |g|` words of length `s`. -/
theorem shape_addPolyW (f g : List (List Bool)) :
    (addPolyW s f g).length = max f.length g.length ∧ ∀ c ∈ addPolyW s f g, c.length = s := by
  constructor
  · simp [addPolyW]
  · intro c hc
    simp only [addPolyW, List.mem_map] at hc
    rcases hc with ⟨i, hi, hci⟩
    rw [← hci]
    exact length_addW (s := s) _ _

end Trunc

/-! ### Newton lifting -/

section Newton
open Cslib.BinaryField

/-- The word of `∂Q/∂Y (τ, a)` for a bivariate polynomial given as monomials with coefficient
words (in characteristic two only odd `Y`-exponents contribute). -/
def derivEvalW (s : ℕ) (Q : List ((ℕ × ℕ) × List Bool)) (τ a : List Bool) : List Bool :=
  Cslib.BitString.listXor s (Q.map fun e =>
    if e.1.2 % 2 = 1 then mulW s e.2 (mulW s (powW s τ e.1.1) (powW s a (e.1.2 - 1)))
    else zeroW s)

/-- The word of the coefficient `k + 1` of `Q(X + τ, A(X))`. -/
def shiftCoeffW (s : ℕ) (Q : List ((ℕ × ℕ) × List Bool)) (τ : List Bool)
    (A : List (List Bool)) (k : ℕ) : List Bool :=
  Cslib.BitString.listXor s (Q.map fun e =>
    mulW s e.2 ((mulTruncW s (k + 2) (powTruncW s (k + 2) (linW s τ) e.1.1)
      (powTruncW s (k + 2) A e.1.2)).getD (k + 1) []))

/-- `d` Newton steps from the hint value `a`: the Taylor coefficients at `τ` of the root. -/
def newtonWords (s d : ℕ) (Q : List ((ℕ × ℕ) × List Bool)) (τ a : List Bool) :
    List (List Bool) :=
  (List.range d).foldl
    (fun A k => A ++ [mulW s (shiftCoeffW s Q τ A k) (invW s (derivEvalW s Q τ a))]) [a]

/-- Shift a Taylor expansion at `τ` back to coefficients at `0`, modulo `X ^ n`. -/
def untaylorW (s n : ℕ) (τ : List Bool) (T : List (List Bool)) : List (List Bool) :=
  T.foldr (fun c acc => addPolyW s [c] (mulTruncW s n acc (linW s τ))) []

/-- The Newton candidate from the hint `(τ, a)`: the first `d` coefficient words of the lifted
root, or `none` if `∂Q/∂Y (τ, a) = 0`. -/
def newtonCand (s d : ℕ) (Q : List ((ℕ × ℕ) × List Bool)) (τ a : List Bool) :
    Option (List (List Bool)) :=
  if (derivEvalW s Q τ a).any id then
    some ((untaylorW s (d + 1) τ (newtonWords s d Q τ a)).take d)
  else none

private theorem newtonCand_shape_untaylor {s n : ℕ} (τ : List Bool)
    (T : List (List Bool)) (hn : 0 < n) (hT : T ≠ []) :
    (untaylorW s n τ T).length = n ∧
      ∀ c ∈ untaylorW s n τ T, c.length = s := by
  induction T with
  | nil => exact (hT rfl).elim
  | cons c T ih =>
      simp only [untaylorW, List.foldr_cons]
      have hmul := shape_mulTruncW (s := s) n (untaylorW s n τ T) (linW s τ)
      have hadd := shape_addPolyW (s := s) [c]
        (mulTruncW s n (untaylorW s n τ T) (linW s τ))
      have h1n : 1 ≤ n := Nat.succ_le_iff.mpr hn
      constructor
      · calc
          (addPolyW s [c] (mulTruncW s n (untaylorW s n τ T) (linW s τ))).length
              = max [c].length (mulTruncW s n (untaylorW s n τ T) (linW s τ)).length := hadd.1
          _ = n := by simp [hmul.1, max_eq_right h1n]
      · exact hadd.2

/-- A Newton candidate has `d` words of length `s`. -/
theorem newtonCand_shape {s d : ℕ} {Q : List ((ℕ × ℕ) × List Bool)} {τ a : List Bool}
    {cs : List (List Bool)} (h : newtonCand s d Q τ a = some cs) :
    cs.length = d ∧ ∀ c ∈ cs, c.length = s := by
  have hnewton : newtonWords s d Q τ a ≠ [] := by
    let step : List (List Bool) → ℕ → List (List Bool) := fun A k =>
      A ++ [mulW s (shiftCoeffW s Q τ A k) (invW s (derivEvalW s Q τ a))]
    have hfold : ∀ (L : List ℕ) (A : List (List Bool)), A ≠ [] →
        L.foldl step A ≠ [] := by
      intro L
      induction L with
      | nil => intro A hA; simpa
      | cons k L ih =>
          intro A hA
          simp only [List.foldl_cons]
          apply ih
          cases A with
          | nil => simp at hA
          | cons b bs => simp [step]
    change (List.range d).foldl step [a] ≠ []
    exact hfold _ _ (by simp)
  have hu := newtonCand_shape_untaylor (s := s) (n := d + 1) τ
    (newtonWords s d Q τ a) (by omega) hnewton
  by_cases hder : (derivEvalW s Q τ a).any id
  · have hcs : (untaylorW s (d + 1) τ (newtonWords s d Q τ a)).take d = cs := by
      simpa [newtonCand, hder] using h
    subst cs
    constructor
    · simp [List.length_take, hu.1]
    · intro c hc
      exact hu.2 c (List.mem_of_mem_take hc)
  · simp [newtonCand, hder] at h

/-- Reindexing `bivOfWords` by its zipped monomials. -/
private theorem newtonCand_eq_derivative_bivZip {s : ℕ} (hs : s ≠ 0)
    {ms : List (ℕ × ℕ)} {cw : List (List Bool)} (hcw : cw.length = ms.length) :
    bivOfWords hs ms cw = ((ms.zip cw).map (fun e =>
      Polynomial.monomial e.1.2
        (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2)))).sum := by
  have hterms :
      (List.range ms.length).map (fun μ =>
        Polynomial.monomial (ms.getD μ (0, 0)).2
          (Polynomial.monomial (ms.getD μ (0, 0)).1
            (fieldOfBits (basis hs) (cw.getD μ [])))) =
      (ms.zip cw).map (fun e =>
        Polynomial.monomial e.1.2
          (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2))) := by
    apply List.ext_getElem
    · simp [hcw]
    · intro i hi hj
      have him : i < ms.length := by simpa using hi
      have hic : i < cw.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
      simp [List.getElem?_eq_getElem him, List.getElem?_eq_getElem hic]
  unfold bivOfWords
  rw [hterms]

/-- The characteristic-two word formula for one `Y` derivative monomial. -/
private theorem newtonCand_eq_derivative_term {s : ℕ} (hs : s ≠ 0)
    (a b : ℕ) (c : List Bool) (τ v : List Bool) :
    fieldOfBits (basis hs)
      (if b % 2 = 1 then
        mulW s c (mulW s (powW s τ a) (powW s v (b - 1)))
       else zeroW s) =
    (Polynomial.derivative (Polynomial.monomial b
      (Polynomial.monomial a (fieldOfBits (basis hs) c)))).evalEval
      (fieldOfBits (basis hs) τ) (fieldOfBits (basis hs) v) := by
  by_cases hb : b % 2 = 1
  · have hcast : (b : Cslib.BinaryField s) = 1 := by
      rw [CharTwo.natCast_eq_mod, hb]
      rfl
    rw [ite_eq_left hb, fob_mulW hs, fob_mulW hs, fob_powW hs, fob_powW hs,
      Polynomial.derivative_monomial]
    simp [Polynomial.evalEval, Polynomial.eval_monomial, hcast]
    ring
  · have hmod : b % 2 = 0 := by omega
    have hcast : (b : Cslib.BinaryField s) = 0 := by
      rw [CharTwo.natCast_eq_mod, hmod]
      simp
    rw [ite_eq_right hb, fob_zeroW hs, Polynomial.derivative_monomial]
    simp [Polynomial.evalEval, Polynomial.eval_monomial, hcast]

/-- The word derivative computes the
polynomial derivative, and its nonzero test agrees with the field value. -/
private theorem newtonCand_eq_derivative {s : ℕ} (hs : s ≠ 0)
    {ms : List (ℕ × ℕ)} {cw : List (List Bool)} (hcw : cw.length = ms.length)
    (τ a : List Bool) :
    fieldOfBits (basis hs) (derivEvalW s (ms.zip cw) τ a) =
        (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
          (fieldOfBits (basis hs) τ) (fieldOfBits (basis hs) a) ∧
      ((derivEvalW s (ms.zip cw) τ a).any id = true ↔
        (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
          (fieldOfBits (basis hs) τ) (fieldOfBits (basis hs) a) ≠ 0) := by
  let x := fieldOfBits (basis hs) τ
  let y := fieldOfBits (basis hs) a
  have hval : fieldOfBits (basis hs) (derivEvalW s (ms.zip cw) τ a) =
      (Polynomial.derivative (bivOfWords hs ms cw)).evalEval x y := by
    rw [derivEvalW, Cslib.BinaryField.fieldOfBits_listXor]
    rw [newtonCand_eq_derivative_bivZip hs hcw]
    have hEvalSum (l : List (Polynomial (Polynomial (Cslib.BinaryField s)))) :
        (Polynomial.derivative l.sum).evalEval x y =
          (l.map fun q => (Polynomial.derivative q).evalEval x y).sum := by
      induction l with
      | nil => simp
      | cons q qs ih =>
          simp [Polynomial.derivative_add, Polynomial.evalEval_add, ih]
    rw [hEvalSum]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rcases e with ⟨⟨aa, bb⟩, coeff⟩
    exact newtonCand_eq_derivative_term hs aa bb coeff τ a
  have hlen : (derivEvalW s (ms.zip cw) τ a).length = s := by
    simp [derivEvalW]
  refine ⟨?_, ?_⟩
  · simpa [x, y] using hval
  · constructor
    · intro hany hne
      have hz : fieldOfBits (basis hs) (derivEvalW s (ms.zip cw) τ a) = 0 := by
        rw [hval]
        exact hne
      have hfalse := (fob_eq_zero_iff hs hlen).mp hz
      simp [hfalse] at hany
    · intro hne
      cases hany : (derivEvalW s (ms.zip cw) τ a).any id with
      | false =>
          exact False.elim (hne (by
            rw [← hval]
            exact (fob_eq_zero_iff hs hlen).mpr hany))
      | true => rfl

/-- `shiftCoeffW` computes the requested
coefficient of the bivariate polynomial after substituting `X + τ` and the word polynomial `A`. -/
private theorem newtonCand_eq_shiftCoefficient {s : ℕ} (hs : s ≠ 0)
    {ms : List (ℕ × ℕ)} {cw : List (List Bool)} (hcw : cw.length = ms.length)
    (τ : List Bool) (A : List (List Bool)) (k : ℕ) :
    fieldOfBits (basis hs) (shiftCoeffW s (ms.zip cw) τ A k) =
      (((bivOfWords hs ms cw).map
        (Polynomial.taylorAlgHom (fieldOfBits (basis hs) τ))).eval
          (polyOfWords hs A)).coeff (k + 1) := by
  classical
  let t := fieldOfBits (basis hs) τ
  let φ : Polynomial (Cslib.BinaryField s) →+* Polynomial (Cslib.BinaryField s) :=
    Polynomial.taylorAlgHom t
  have hterms :
      (List.range ms.length).map (fun μ =>
        Polynomial.monomial (ms.getD μ (0, 0)).2
          (Polynomial.monomial (ms.getD μ (0, 0)).1
            (fieldOfBits (basis hs) (cw.getD μ [])))) =
      (ms.zip cw).map (fun e =>
        Polynomial.monomial e.1.2
          (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2))) := by
    apply List.ext_getElem
    · simp [hcw]
    · intro i hi₁ hi₂
      have hi : i < ms.length := by simpa [hcw] using hi₂
      have hi' : i < cw.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
  have hbiv : bivOfWords hs ms cw =
      ((ms.zip cw).map (fun e =>
        Polynomial.monomial e.1.2
          (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2)))).sum := by
    unfold bivOfWords
    rw [hterms]
  have hcoef (e : (ℕ × ℕ) × List Bool) :
      fieldOfBits (basis hs) (mulW s e.2
          ((mulTruncW s (k + 2)
            (powTruncW s (k + 2) (linW s τ) e.1.1)
            (powTruncW s (k + 2) A e.1.2)).getD (k + 1) [])) =
        (Polynomial.eval₂ φ (polyOfWords hs A)
          (Polynomial.monomial e.1.2
            (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2)))).coeff (k + 1) := by
    have hbelow : AgreeBelow (k + 2)
        (polyOfWords hs (powTruncW s (k + 2) (linW s τ) e.1.1) *
          polyOfWords hs (powTruncW s (k + 2) A e.1.2))
        ((Polynomial.X + Polynomial.C t) ^ e.1.1 * (polyOfWords hs A) ^ e.1.2) := by
      apply AgreeBelow.mul
      · simpa only [polyOfWords_linW, t] using
          (agreeBelow_powTruncW hs (linW s τ) e.1.1)
      · exact agreeBelow_powTruncW hs A e.1.2
    have htrunc :
        (polyOfWords hs
          (mulTruncW s (k + 2)
            (powTruncW s (k + 2) (linW s τ) e.1.1)
            (powTruncW s (k + 2) A e.1.2))).coeff (k + 1) =
          ((Polynomial.X + Polynomial.C t) ^ e.1.1 *
            (polyOfWords hs A) ^ e.1.2).coeff (k + 1) := by
      rw [coeff_mulTruncW]
      simp only [ite_eq_left (by omega : k + 1 < k + 2)]
      exact hbelow (k + 1) (by omega)
    rw [fob_mulW hs, ← coeff_polyOfWords hs _ (k + 1), htrunc]
    rw [Polynomial.eval₂_monomial]
    have htay : φ (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2)) =
        Polynomial.C (fieldOfBits (basis hs) e.2) *
          (Polynomial.X + Polynomial.C t) ^ e.1.1 := by
      change Polynomial.taylor t (Polynomial.monomial e.1.1 (fieldOfBits (basis hs) e.2)) = _
      exact Polynomial.taylor_monomial t e.1.1 (fieldOfBits (basis hs) e.2)
    rw [htay, mul_assoc, Polynomial.coeff_C_mul]
  rw [shiftCoeffW, Cslib.BinaryField.fieldOfBits_listXor]
  rw [hbiv, Polynomial.eval_map, Polynomial.eval₂_list_sum, Polynomial.coeff_list_sum]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact hcoef e

/-- One word Newton update represents the next
Taylor coefficient of the simple root. -/
private theorem newtonCand_eq_newtonCoefficient {s : ℕ} (hs : s ≠ 0)
    {d D : ℕ} {ms : List (ℕ × ℕ)} {cw : List (List Bool)}
    (hcw : cw.length = ms.length)
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw))
    (hD : D < 2 ^ s) {P : Polynomial (Cslib.BinaryField s)}
    (hQP : (bivOfWords hs ms cw).eval P = 0) {τ : List Bool}
    (hlam : (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
      (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)) ≠ 0)
    {A : List (List Bool)} {k : ℕ} (hk : k < d)
    (hA : (polyOfWords hs A).natDegree ≤ k)
    (hAP : ∀ i ≤ k, (polyOfWords hs A).coeff i =
      (Polynomial.taylor (fieldOfBits (basis hs) τ) P).coeff i) :
    fieldOfBits (basis hs)
        (mulW s (shiftCoeffW s (ms.zip cw) τ A k)
          (invW s (derivEvalW s (ms.zip cw) τ
            (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))))) =
      (Polynomial.taylor (fieldOfBits (basis hs) τ) P).coeff (k + 1) := by
  let t := fieldOfBits (basis hs) τ
  let Q := bivOfWords hs ms cw
  let A' := polyOfWords hs A
  let φ : Polynomial (Cslib.BinaryField s) →+* Polynomial (Cslib.BinaryField s) :=
    ↑(Polynomial.taylorAlgHom t)
  let G := Q.map φ
  let lam := (Polynomial.derivative Q).evalEval t (P.eval t)
  have hderiv := newtonCand_eq_derivative hs hcw τ
    (wordOf hs (P.eval t))
  have hderivEq : fieldOfBits (basis hs)
      (derivEvalW s (ms.zip cw) τ (wordOf hs (P.eval t))) = lam := by
    simpa [t, Q, lam, fob_wordOf] using hderiv.1
  have hden : fieldOfBits (basis hs)
      (derivEvalW s (ms.zip cw) τ (wordOf hs (P.eval t))) ≠ 0 := by
    rw [hderivEq]
    exact hlam
  have hinv := fob_invW hs hden
  have hshift := newtonCand_eq_shiftCoefficient hs hcw τ A k
  have hshift' : fieldOfBits (basis hs) (shiftCoeffW s (ms.zip cw) τ A k) =
      (G.eval A').coeff (k + 1) := by
    simpa [Q, A', G, t] using hshift
  have hQshift : Cslib.Code.Sudan.WeightedDegreeLE d D G := by
    intro a b hab
    rw [Polynomial.coeff_map] at hab
    have ha : a ≤ (Q.coeff b).natDegree := by
      calc
        a ≤ ((Polynomial.taylorAlgHom t) (Q.coeff b)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hab
        _ = (Q.coeff b).natDegree := by
          rw [show (Polynomial.taylorAlgHom t) (Q.coeff b) =
            Polynomial.taylor t (Q.coeff b) from rfl, Polynomial.natDegree_taylor]
    have hcoeff : Q.coeff b ≠ 0 := by
      intro hz
      apply hab
      have hmap0 : φ (Q.coeff b) = 0 := by rw [hz]; exact map_zero φ
      rw [hmap0]
      simp
    have hbound := hQ (Q.coeff b).natDegree b
      (Polynomial.leadingCoeff_ne_zero.2 hcoeff)
    omega
  have hA'deg : A'.natDegree ≤ d := hA.trans (Nat.le_of_lt hk)
  have hD' : D < Fintype.card (Cslib.BinaryField s) := by
    rw [Cslib.BinaryField.card hs]
    exact hD
  have hRdeg : (G.eval A').natDegree < Fintype.card (Cslib.BinaryField s) :=
    (hQshift.natDegree_eval_le hA'deg).trans_lt hD'
  have hcomp (x : Cslib.BinaryField s) :
      (Polynomial.evalRingHom x).comp (↑(Polynomial.taylorAlgHom t)) =
        Polynomial.evalRingHom (x + t) := by
    exact RingHom.ext fun p => by simp [Polynomial.taylor_eval]
  have heval (x : Cslib.BinaryField s) : (G.eval A').eval x =
      Q.evalEval (x + t) ((A').eval x) := by
    rw [show G = Q.map (↑(Polynomial.taylorAlgHom t)) from rfl,
      Polynomial.eval_map, ← Polynomial.coe_evalRingHom,
      Polynomial.hom_eval₂, Polynomial.coe_evalRingHom, hcomp,
      ← Polynomial.eval₂_evalRingHom]
  have hRcoeff :
      (∑ x, Cslib.Code.coeffWeight (k + 1) x * Q.evalEval (x + t) ((A').eval x)) =
        (G.eval A').coeff (k + 1) := by
    calc
      _ = ∑ x, Cslib.Code.coeffWeight (k + 1) x * (G.eval A').eval x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [heval]
      _ = (G.eval A').coeff (k + 1) :=
        Cslib.Code.sum_coeffWeight_mul_eval hRdeg (k + 1)
  have hformula : Cslib.Code.henselCoeff Q t lam A' (k + 1) =
      (G.eval A').coeff (k + 1) * lam⁻¹ := by
    rw [Cslib.Code.henselCoeff, hRcoeff, div_eq_mul_inv, CharTwo.neg_eq]
  have hnewton := Cslib.Code.henselCoeff_eq hQ hD' hQP hlam hk hA hAP
  calc
    fieldOfBits (basis hs)
        (mulW s (shiftCoeffW s (ms.zip cw) τ A k)
          (invW s (derivEvalW s (ms.zip cw) τ
            (wordOf hs (P.eval t))))) =
        fieldOfBits (basis hs) (shiftCoeffW s (ms.zip cw) τ A k) *
          fieldOfBits (basis hs) (invW s (derivEvalW s (ms.zip cw) τ
            (wordOf hs (P.eval t)))) := fob_mulW hs _ _
    _ = (G.eval A').coeff (k + 1) * lam⁻¹ := by rw [hshift', hinv, hderivEq]
    _ = Cslib.Code.henselCoeff Q t lam A' (k + 1) := hformula.symm
    _ = (Polynomial.taylor t P).coeff (k + 1) := hnewton

/-- Each fold update appends one word, so the
Newton word list has `d + 1` entries. -/
private theorem newtonCand_eq_wordLength {s d : ℕ}
    (Q : List ((ℕ × ℕ) × List Bool)) (τ a : List Bool) :
    (newtonWords s d Q τ a).length = d + 1 := by
  have hfold : ∀ (ks : List ℕ) (A : List (List Bool)),
      (ks.foldl (fun A k => A ++ [mulW s (shiftCoeffW s Q τ A k)
        (invW s (derivEvalW s Q τ a))]) A).length = A.length + ks.length := by
    intro ks
    induction ks with
    | nil =>
        intro A
        simp
    | cons k ks ih =>
        intro A
        simp only [List.foldl_cons]
        rw [ih]
        simp [List.length_append]
        omega
  change ((List.range d).foldl
    (fun A k => A ++ [mulW s (shiftCoeffW s Q τ A k)
      (invW s (derivEvalW s Q τ a))]) [a]).length = d + 1
  rw [hfold (List.range d) [a], List.length_range]
  simp only [List.length_cons, List.length_nil]
  omega

/-- Hensel's polynomial recurrence agrees with
the Taylor expansion of a simple root. -/
private theorem newtonCand_eq_henselTrunc {s : ℕ} (hs : s ≠ 0)
    {d D : ℕ} {ms : List (ℕ × ℕ)} {cw : List (List Bool)}
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw))
    (hD : D < 2 ^ s) {P : Polynomial (Cslib.BinaryField s)}
    (hP : P.degree < d) (hQP : (bivOfWords hs ms cw).eval P = 0)
    {τ : List Bool}
    (hlam : (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
      (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)) ≠ 0) :
    Cslib.Code.henselTrunc (bivOfWords hs ms cw) (fieldOfBits (basis hs) τ)
      (P.eval (fieldOfBits (basis hs) τ))
      ((Polynomial.derivative (bivOfWords hs ms cw)).evalEval
        (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ))) d =
      Polynomial.taylor (fieldOfBits (basis hs) τ) P := by
  let t := fieldOfBits (basis hs) τ
  let lam := (Polynomial.derivative (bivOfWords hs ms cw)).evalEval t (P.eval t)
  have hD' : D < Fintype.card (Cslib.BinaryField s) := by
    rw [Cslib.BinaryField.card hs]
    exact hD
  have hP' : P.natDegree ≤ d := by
    apply (Polynomial.natDegree_le_iff_degree_le).2
    exact_mod_cast hP.le
  have key : ∀ k ≤ d,
      (Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam k).natDegree ≤ k ∧
        ∀ i ≤ k, (Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam k).coeff i =
          (Polynomial.taylor t P).coeff i := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨by simp [Cslib.Code.henselTrunc], fun i hi => ?_⟩
        rw [Nat.le_zero.1 hi]
        simp [Cslib.Code.henselTrunc, Polynomial.taylor_coeff_zero]
    | succ k ih =>
        obtain ⟨hdeg, hcoeff⟩ := ih (Nat.le_of_succ_le hk)
        refine ⟨Polynomial.natDegree_add_le_of_degree_le (hdeg.trans (Nat.le_succ k))
          (Polynomial.natDegree_C_mul_X_pow_le _ _), fun i hi => ?_⟩
        rw [Cslib.Code.henselTrunc, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow,
          Cslib.Code.henselCoeff_eq hQ hD' hQP hlam (Nat.lt_of_succ_le hk) hdeg hcoeff]
        rcases eq_or_lt_of_le hi with rfl | hlt
        · rw [ite_eq_left rfl,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_add]
        · rw [ite_eq_right (by omega), add_zero,
            hcoeff i (Nat.lt_succ_iff.1 hlt)]
  obtain ⟨hdeg, hcoeff⟩ := key d le_rfl
  have heq : Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam d =
      Polynomial.taylor t P := by
    ext i
    by_cases hi : i ≤ d
    · exact hcoeff i hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_taylor]
          omega)]
  exact heq

private theorem newtonCand_eq_fold_shiftedWeightedDegree {s : ℕ} (hs : s ≠ 0)
    {d D : ℕ} {ms : List (ℕ × ℕ)} {cw : List (List Bool)}
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw))
    (t : Cslib.BinaryField s) :
    Cslib.Code.Sudan.WeightedDegreeLE d D
      ((bivOfWords hs ms cw).map
        (Polynomial.taylorAlgHom t : Polynomial (Cslib.BinaryField s) →+*
          Polynomial (Cslib.BinaryField s))) := by
  intro a b hab
  rw [Polynomial.coeff_map] at hab
  change (Polynomial.taylor t ((bivOfWords hs ms cw).coeff b)).coeff a ≠ 0 at hab
  have hp : (bivOfWords hs ms cw).coeff b ≠ 0 := by
    intro hp
    apply hab
    simp [hp]
  have ha : a ≤ ((bivOfWords hs ms cw).coeff b).natDegree := by
    calc
      a ≤ (Polynomial.taylor t ((bivOfWords hs ms cw).coeff b)).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hab
      _ = ((bivOfWords hs ms cw).coeff b).natDegree := Polynomial.natDegree_taylor _ _
  have hlead : ((bivOfWords hs ms cw).coeff b).coeff
      ((bivOfWords hs ms cw).coeff b).natDegree ≠ 0 := by
    simpa only [Polynomial.leadingCoeff] using
      (Polynomial.leadingCoeff_ne_zero.2 hp)
  have hbound := hQ _ b hlead
  omega

private theorem newtonCand_eq_fold_update {s : ℕ} (hs : s ≠ 0)
    {d D : ℕ} {ms : List (ℕ × ℕ)} {cw : List (List Bool)}
    (hcw : cw.length = ms.length)
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw))
    (hD : D < 2 ^ s) {P : Polynomial (Cslib.BinaryField s)} {τ : List Bool}
    (hlam : (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
      (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)) ≠ 0)
    {A : List (List Bool)} {k : ℕ} (hk : k < d)
    (hA : (polyOfWords hs A).natDegree ≤ k) :
    fieldOfBits (basis hs)
        (mulW s (shiftCoeffW s (ms.zip cw) τ A k)
          (invW s (derivEvalW s (ms.zip cw) τ
            (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))))) =
      Cslib.Code.henselCoeff (bivOfWords hs ms cw) (fieldOfBits (basis hs) τ)
        ((Polynomial.derivative (bivOfWords hs ms cw)).evalEval
          (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)))
        (polyOfWords hs A) (k + 1) := by
  let t := fieldOfBits (basis hs) τ
  let lam := (Polynomial.derivative (bivOfWords hs ms cw)).evalEval t (P.eval t)
  let R := ((bivOfWords hs ms cw).map
    (Polynomial.taylorAlgHom t : Polynomial (Cslib.BinaryField s) →+*
      Polynomial (Cslib.BinaryField s))).eval
    (polyOfWords hs A)
  have hderiv := newtonCand_eq_derivative hs hcw τ
    (wordOf hs (P.eval t))
  have hderiv_eq :
      fieldOfBits (basis hs) (derivEvalW s (ms.zip cw) τ
        (wordOf hs (P.eval t))) = lam := by
    simpa [fob_wordOf, lam, t] using hderiv.1
  have hderiv_ne : fieldOfBits (basis hs) (derivEvalW s (ms.zip cw) τ
      (wordOf hs (P.eval t))) ≠ 0 := by
    rw [hderiv_eq]
    exact hlam
  have hinv := fob_invW hs hderiv_ne
  have hshift := newtonCand_eq_shiftCoefficient hs hcw τ A k
  have hshift' : fieldOfBits (basis hs) (shiftCoeffW s (ms.zip cw) τ A k) =
      R.coeff (k + 1) := by
    simpa [R] using hshift
  have hdegA : (polyOfWords hs A).natDegree ≤ d := hA.trans (Nat.le_of_lt hk)
  have hRdeg : R.natDegree ≤ D := by
    exact Cslib.Code.Sudan.WeightedDegreeLE.natDegree_eval_le
      (newtonCand_eq_fold_shiftedWeightedDegree hs hQ t) hdegA
  have hD' : D < Fintype.card (Cslib.BinaryField s) := by
    rw [Cslib.BinaryField.card hs]
    exact hD
  have hEval (x : Cslib.BinaryField s) :
      R.eval x = (bivOfWords hs ms cw).evalEval (x + t) ((polyOfWords hs A).eval x) := by
    have hcomp : (Polynomial.evalRingHom x).comp
        (Polynomial.taylorAlgHom t : Polynomial (Cslib.BinaryField s) →+*
          Polynomial (Cslib.BinaryField s)) = Polynomial.evalRingHom (x + t) :=
      RingHom.ext fun p => by simp [Polynomial.taylor_eval]
    change ((((bivOfWords hs ms cw).map
      (Polynomial.taylorAlgHom t : Polynomial (Cslib.BinaryField s) →+*
        Polynomial (Cslib.BinaryField s))).eval
      (polyOfWords hs A)).eval x) = _
    rw [Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
      Polynomial.coe_evalRingHom, hcomp, ← Polynomial.eval₂_evalRingHom]
  have hsum : R.coeff (k + 1) =
      ∑ x, Cslib.Code.coeffWeight (k + 1) x *
        (bivOfWords hs ms cw).evalEval (x + t) ((polyOfWords hs A).eval x) := by
    calc
      R.coeff (k + 1) = ∑ x, Cslib.Code.coeffWeight (k + 1) x * R.eval x :=
        (Cslib.Code.sum_coeffWeight_mul_eval (hRdeg.trans_lt hD') (k + 1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hEval]
  rw [fob_mulW hs, hshift', hinv, hderiv_eq]
  rw [Cslib.Code.henselCoeff, div_eq_mul_inv, CharTwo.neg_eq, ← hsum]

/-- The word fold represents Hensel's polynomial
recurrence at every coefficient through degree `d`. -/
private theorem newtonCand_eq_fold {s : ℕ} (hs : s ≠ 0)
    {d D : ℕ} {ms : List (ℕ × ℕ)} {cw : List (List Bool)}
    (hcw : cw.length = ms.length)
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw))
    (hD : D < 2 ^ s) {P : Polynomial (Cslib.BinaryField s)}
    {τ : List Bool}
    (hlam : (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
      (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)) ≠ 0) :
    polyOfWords hs (newtonWords s d (ms.zip cw) τ
      (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))) =
      Cslib.Code.henselTrunc (bivOfWords hs ms cw) (fieldOfBits (basis hs) τ)
        (P.eval (fieldOfBits (basis hs) τ))
        ((Polynomial.derivative (bivOfWords hs ms cw)).evalEval
          (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ))) d := by
  let t := fieldOfBits (basis hs) τ
  let a := wordOf hs (P.eval t)
  let lam := (Polynomial.derivative (bivOfWords hs ms cw)).evalEval t (P.eval t)
  let step : List (List Bool) → ℕ → List (List Bool) := fun A k =>
    A ++ [mulW s (shiftCoeffW s (ms.zip cw) τ A k)
      (invW s (derivEvalW s (ms.zip cw) τ a))]
  have hiter : ∀ j ≤ d,
      ((List.range j).foldl step [a]).length = j + 1 ∧
        polyOfWords hs ((List.range j).foldl step [a]) =
          Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam j := by
    intro j hj
    induction j with
    | zero =>
        constructor
        · simp
        · simp [polyOfWords, a, t, Cslib.Code.henselTrunc, fob_wordOf]
    | succ j ih =>
        have hjd : j < d := by omega
        obtain ⟨hlength, hpoly⟩ := ih (by omega)
        let A := (List.range j).foldl step [a]
        have hlengthA : A.length = j + 1 := hlength
        have hpolyA : polyOfWords hs A =
            Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam j := hpoly
        have hfold : (List.range (j + 1)).foldl step [a] =
            A ++ [mulW s (shiftCoeffW s (ms.zip cw) τ A j)
              (invW s (derivEvalW s (ms.zip cw) τ a))] := by
          simp only [List.range_succ, List.foldl_append, List.foldl_cons,
            List.foldl_nil, step, A]
        have hAdeg : (polyOfWords hs A).natDegree ≤ j := by
          rw [hpolyA]
          have hTruncDegree (n : ℕ) :
              (Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam n).natDegree ≤ n := by
            induction n with
            | zero => simp [Cslib.Code.henselTrunc]
            | succ n ih =>
                rw [Cslib.Code.henselTrunc]
                exact Polynomial.natDegree_add_le_of_degree_le
                  (ih.trans (Nat.le_succ n)) (Polynomial.natDegree_C_mul_X_pow_le _ _)
          exact hTruncDegree j
        have hword := newtonCand_eq_fold_update hs hcw hQ hD
          (P := P) (τ := τ) hlam hjd hAdeg
        have hword' : fieldOfBits (basis hs)
            (mulW s (shiftCoeffW s (ms.zip cw) τ A j)
              (invW s (derivEvalW s (ms.zip cw) τ a))) =
            Cslib.Code.henselCoeff (bivOfWords hs ms cw) t lam
              (Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam j)
              (j + 1) := by
          simpa [a, t, lam, hpolyA] using hword
        constructor
        · rw [hfold, List.length_append]
          simp only [List.length_cons, List.length_nil]
          omega
        · rw [hfold, polyOfWords_append_singleton, hlengthA, hpolyA, hword']
          rw [Cslib.Code.henselTrunc]
  have hfinal := hiter d le_rfl
  change polyOfWords hs (newtonWords s d (ms.zip cw) τ a) =
    Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t) lam d
  simpa [newtonWords, step, a, lam, t] using hfinal.2

/-- Undoing the Taylor shift in words computes
the corresponding polynomial substitution. -/
private theorem newtonCand_eq_untaylor {s n : ℕ} (hs : s ≠ 0)
    (τ : List Bool) (T : List (List Bool)) (hT : T.length ≤ n) :
    polyOfWords hs (untaylorW s n τ T) =
      Polynomial.taylor (fieldOfBits (basis hs) τ) (polyOfWords hs T) := by
  let t := fieldOfBits (basis hs) τ
  induction T with
  | nil =>
      simp [untaylorW, polyOfWords]
  | cons c T ih =>
      have hlen : T.length + 1 ≤ n := by simpa using hT
      have htail : T.length < n := by omega
      have ih' : polyOfWords hs (untaylorW s n τ T) =
          Polynomial.taylor t (polyOfWords hs T) := by
        apply ih
        omega
      have htailDeg : (polyOfWords hs (untaylorW s n τ T)).degree < T.length := by
        rw [ih', Polynomial.degree_taylor]
        exact degree_polyOfWords_lt hs T
      have hlinDeg : (polyOfWords hs (linW s τ)).degree ≤ (1 : WithBot ℕ) := by
        rw [polyOfWords_linW, Polynomial.degree_X_add_C]
      have hprodNat :
          (polyOfWords hs (untaylorW s n τ T) * polyOfWords hs (linW s τ)).natDegree < n := by
        by_cases hprod :
            polyOfWords hs (untaylorW s n τ T) * polyOfWords hs (linW s τ) = 0
        · simp only [hprod, Polynomial.natDegree_zero]
          omega
        · have hF : polyOfWords hs (untaylorW s n τ T) ≠ 0 := by
            intro hF
            apply hprod
            simp [hF]
          have hFNat : (polyOfWords hs (untaylorW s n τ T)).natDegree < T.length :=
            (Polynomial.natDegree_lt_iff_degree_lt hF).2 htailDeg
          have hlinNat : (polyOfWords hs (linW s τ)).natDegree ≤ 1 :=
            Polynomial.natDegree_le_of_degree_le hlinDeg
          calc
            _ ≤ (polyOfWords hs (untaylorW s n τ T)).natDegree +
                  (polyOfWords hs (linW s τ)).natDegree := Polynomial.natDegree_mul_le
            _ < T.length + 1 := by omega
            _ ≤ n := hlen
      have hprodDeg :
          (polyOfWords hs (untaylorW s n τ T) * polyOfWords hs (linW s τ)).degree < n := by
        by_cases hprod :
            polyOfWords hs (untaylorW s n τ T) * polyOfWords hs (linW s τ) = 0
        · simp [hprod]
        · exact (Polynomial.natDegree_lt_iff_degree_lt hprod).mp hprodNat
      have hprodCoeff : ∀ i ≥ n,
          (polyOfWords hs (untaylorW s n τ T) * polyOfWords hs (linW s τ)).coeff i = 0 := by
        intro i hi
        exact ((Polynomial.degree_lt_iff_coeff_zero _ _).mp hprodDeg) i hi
      have htrunc :
          polyOfWords hs (mulTruncW s n (untaylorW s n τ T) (linW s τ)) =
            polyOfWords hs (untaylorW s n τ T) * polyOfWords hs (linW s τ) := by
        apply AddMonoidAlgebra.ext
        ext i
        rw [coeff_mulTruncW]
        by_cases hi : i < n
        · simp [hi]
        · simp [hi, hprodCoeff i (Nat.le_of_not_gt hi)]
      have hsingle : polyOfWords hs [c] = Polynomial.C (fieldOfBits (basis hs) c) := by
        simp [polyOfWords]
      have hTaylorCons :
          Polynomial.taylor t (polyOfWords hs (c :: T)) =
            Polynomial.C (fieldOfBits (basis hs) c) +
              (Polynomial.X + Polynomial.C t) * polyOfWords hs (untaylorW s n τ T) := by
        calc
          _ = (Polynomial.C (fieldOfBits (basis hs) c) +
                Polynomial.X * polyOfWords hs T).comp (Polynomial.X + Polynomial.C t) := by
                  rw [polyOfWords, Polynomial.taylor_apply]
          _ = Polynomial.C (fieldOfBits (basis hs) c) +
                (Polynomial.X + Polynomial.C t) *
                  (polyOfWords hs T).comp (Polynomial.X + Polynomial.C t) := by
                  simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
                    Polynomial.X_comp]
          _ = Polynomial.C (fieldOfBits (basis hs) c) +
                (Polynomial.X + Polynomial.C t) * polyOfWords hs (untaylorW s n τ T) := by
                  rw [← Polynomial.taylor_apply, ← ih']
      change polyOfWords hs (addPolyW s [c]
        (mulTruncW s n (untaylorW s n τ T) (linW s τ))) =
          Polynomial.taylor t (polyOfWords hs (c :: T))
      rw [polyOfWords_addPolyW, hsingle, htrunc, polyOfWords_linW, hTaylorCons]
      ring

/-- If `Q` has `(1, d)`-weighted degree `≤ D < 2^s`, `P` has degree `< d`, `Q(X, P(X)) = 0` and
`∂Q/∂Y (τ, P(τ)) ≠ 0`, then the Newton candidate from the hint `(τ, P(τ))` is `P`. -/
theorem newtonCand_eq {s : ℕ} (hs : s ≠ 0) {d D : ℕ} {ms : List (ℕ × ℕ)}
    {cw : List (List Bool)} (hcw : cw.length = ms.length)
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw)) (hD : D < 2 ^ s)
    {P : Polynomial (Cslib.BinaryField s)} (hP : P.degree < d)
    (hQP : (bivOfWords hs ms cw).eval P = 0) {τ : List Bool}
    (hlam : (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
      (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)) ≠ 0) :
    ∃ cs, newtonCand s d (ms.zip cw) τ (wordOf hs (P.eval (fieldOfBits (basis hs) τ))) =
        some cs ∧
      polyOfWords hs cs = P := by
  let t := fieldOfBits (basis hs) τ
  have hderiv := newtonCand_eq_derivative hs hcw τ
    (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))
  have hbranch : (derivEvalW s (ms.zip cw) τ
      (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))).any id = true := by
    exact hderiv.2.mpr (by simpa [t, fob_wordOf] using hlam)
  have hfold := newtonCand_eq_fold hs hcw hQ hD hlam
  have hHensel := newtonCand_eq_henselTrunc hs hQ hD hP hQP hlam
  have hwordLength := newtonCand_eq_wordLength (s := s) (d := d) (ms.zip cw) τ
    (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))
  have hlen : (newtonWords s d (ms.zip cw) τ
      (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))).length ≤ d + 1 := by
    rw [hwordLength]
  have hshift := newtonCand_eq_untaylor (n := d + 1) hs τ
    (newtonWords s d (ms.zip cw) τ
      (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))) hlen
  have hfull : polyOfWords hs (untaylorW s (d + 1) τ
      (newtonWords s d (ms.zip cw) τ
        (wordOf hs (P.eval (fieldOfBits (basis hs) τ))))) = P := by
    calc
      _ = Polynomial.taylor t
          (Cslib.Code.henselTrunc (bivOfWords hs ms cw) t (P.eval t)
            ((Polynomial.derivative (bivOfWords hs ms cw)).evalEval t (P.eval t)) d) := by
        rw [hshift, hfold]
      _ = Polynomial.taylor t (Polynomial.taylor t P) := by rw [hHensel]
      _ = P := by
        rw [Polynomial.taylor_taylor, CharTwo.add_self_eq_zero, Polynomial.taylor_zero]
  refine ⟨(untaylorW s (d + 1) τ (newtonWords s d (ms.zip cw) τ
      (wordOf hs (P.eval (fieldOfBits (basis hs) τ))))).take d, ?_, ?_⟩
  · simp only [newtonCand, hbranch, ite_eq_left]
  · have hdeg : (polyOfWords hs
        (untaylorW s (d + 1) τ (newtonWords s d (ms.zip cw) τ
          (wordOf hs (P.eval (fieldOfBits (basis hs) τ)))))).degree < d := by
      rw [hfull]
      exact hP
    calc
      _ = polyOfWords hs (untaylorW s (d + 1) τ (newtonWords s d (ms.zip cw) τ
          (wordOf hs (P.eval (fieldOfBits (basis hs) τ))))) :=
        polyOfWords_take hs hdeg
      _ = P := hfull

/-- Newton lifting followed by shifting back recovers a polynomial root of degree `< d`
from a hint at which the derivative in `Y` is nonzero. -/
theorem newtonWords_eq {s : ℕ} (hs : s ≠ 0) {d D : ℕ} {ms : List (ℕ × ℕ)}
    {cw : List (List Bool)} (hcw : cw.length = ms.length)
    (hQ : Cslib.Code.Sudan.WeightedDegreeLE d D (bivOfWords hs ms cw)) (hD : D < 2 ^ s)
    {P : Polynomial (Cslib.BinaryField s)} (hP : P.degree < d)
    (hQP : (bivOfWords hs ms cw).eval P = 0) {τ : List Bool}
    (hlam : (Polynomial.derivative (bivOfWords hs ms cw)).evalEval
      (fieldOfBits (basis hs) τ) (P.eval (fieldOfBits (basis hs) τ)) ≠ 0) :
    ∃ cs, newtonCand s d (ms.zip cw) τ (wordOf hs (P.eval (fieldOfBits (basis hs) τ))) =
        some cs ∧
      polyOfWords hs cs = P :=
  newtonCand_eq hs hcw hQ hD hP hQP hlam

end Newton

/-! ### Johnson bound and the decoder -/

/-- Johnson bound for list recovery: if each of the polynomials in `C` (degree `< d`) agrees with
at least `A` points of `S` and `2 |S| (d - 1) ≤ A²`, then `|C| · A ≤ 2 |S|`. -/
theorem card_mul_le_of_agree {F : Type*} [Field F] [DecidableEq F]
    (S : Finset (F × F)) (C : Finset (Polynomial F)) {d A : ℕ}
    (hdeg : ∀ p ∈ C, p.degree < d)
    (hA : ∀ p ∈ C, A ≤ (S.filter fun z => p.eval z.1 = z.2).card)
    (hJ : 2 * S.card * (d - 1) ≤ A ^ 2) :
    C.card * A ≤ 2 * S.card := by
  classical
  have fintypeS : Fintype {z : F × F // z ∈ S} :=
    Fintype.ofFinset S (by intro z; rfl)
  have hcard : Fintype.card {z : F × F // z ∈ S} = S.card := by
    simp
  let T : Polynomial F → Finset {z : F × F // z ∈ S} := fun p =>
    S.attach.filter fun z => p.eval z.val.1 = z.val.2
  have hTcard (p : Polynomial F) :
      (T p).card = (S.filter fun z => p.eval z.1 = z.2).card := by
    have hh := Finset.filter_attach (p := fun z : F × F => p.eval z.1 = z.2) S
    simpa [T] using congrArg Finset.card hh
  have hinter : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → (T p ∩ T q).card ≤ d - 1 := by
    intro p hp q hq hpq
    have hr : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hdegR : (p - q).degree < d := by
      exact (Polynomial.degree_sub_le p q).trans_lt (max_lt (hdeg p hp) (hdeg q hq))
    have hnatR : (p - q).natDegree ≤ d - 1 := by
      have hh := (Polynomial.natDegree_lt_iff_degree_lt hr).2 hdegR
      omega
    let I := T p ∩ T q
    let f : {z : F × F // z ∈ S} → F := fun z => z.val.1
    have hmaps : Set.MapsTo f ↑I ↑(p - q).roots.toFinset := by
      intro z hz
      have hz' := Finset.mem_inter.mp hz
      have hzP := Finset.mem_filter.mp hz'.1
      have hzQ := Finset.mem_filter.mp hz'.2
      change z.val.1 ∈ (p - q).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr]
      change (p - q).eval z.val.1 = 0
      rw [Polynomial.eval_sub, hzP.2, hzQ.2]
      simp
    have hinj : Set.InjOn f ↑I := by
      intro z hz z' hz' h
      apply Subtype.ext
      apply Prod.ext
      · exact h
      · have hz'pair := Finset.mem_inter.mp hz
        have hz'pair' := Finset.mem_inter.mp hz'
        have hzP := (Finset.mem_filter.mp hz'pair.1).2
        have hzP' := (Finset.mem_filter.mp hz'pair'.1).2
        calc
          z.val.2 = p.eval z.val.1 := hzP.symm
          _ = p.eval z'.val.1 := congrArg p.eval h
          _ = z'.val.2 := hzP'
    calc
      (T p ∩ T q).card = I.card := rfl
      _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card_of_injOn f hmaps hinj
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - q).natDegree := Polynomial.card_roots' _
      _ ≤ d - 1 := hnatR
  have hA' : ∀ p ∈ C, A ≤ (T p).card := by
    intro p hp
    rw [hTcard]
    exact hA p hp
  have hJ' : 2 * Fintype.card {z : F × F // z ∈ S} * (d - 1) ≤ A ^ 2 := by
    rw [hcard]
    exact hJ
  have h := Cslib.Code.card_mul_le_two_mul_of_le_card_of_card_inter_le C T hA' hinter hJ'
  simpa [hcard] using h

/-- The number of words `α` of length `s` such that `(α, cs(α))` is a pair. -/
def candAgree (P : NWParams) (pairs : List (List Bool × List Bool)) (cs : List (List Bool)) : ℕ :=
  (allWords P.fieldDeg).countP fun α => decide ((α, evalW P.fieldDeg cs α) ∈ pairs)

/-- The Newton candidates from all pairs. -/
def candList (P : NWParams) (pairs : List (List Bool × List Bool)) : List (List (List Bool)) :=
  pairs.flatMap fun p => (newtonCand P.fieldDeg P.weight (interpBiv P pairs) p.1 p.2).toList

/-- The candidates that agree with at least `A₀` pairs, without repetitions. -/
def goodCands (P : NWParams) (pairs : List (List Bool × List Bool)) : List (List (List Bool)) :=
  ((candList P pairs).filter fun cs => decide (P.agreeMin ≤ candAgree P pairs cs)).eraseDupsBy
    fun a b => decide (a = b)

/-- The list decoder: the messages of the good candidates of the pair list of a word table. -/
def decodeList (P : NWParams) (tbl : List (List Bool × Bool)) : List (List Bool) :=
  (goodCands P (pairList P tbl)).map (msgOfWords P)

/-- The agreements of the message
polynomial with the indexed pair list are numerous enough for Sudan's root lemma, and the first
coordinate is injective on those agreements. -/
private theorem exists_lt_getD_decodeList_eq_agreementData
    {P : NWParams} (hs : P.fieldDeg ≠ 0) {x : List Bool} {g : List Bool → Bool}
    {pairs : List (List Bool × List Bool)}
    (hgood : P.agreeMin ≤ ((allWords P.fieldDeg).filter fun α =>
      decide (evalW P.fieldDeg (msgWords P x) α ∈ innerList P (wordTable P g) α)).length)
    (hD : P.sudanDeg < P.agreeMin)
    (hpairs : pairs = pairList P (wordTable P g)) :
    let α : Fin pairs.length → Cslib.BinaryField P.fieldDeg := fun i =>
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) pairs[i].1
    let β : Fin pairs.length → Cslib.BinaryField P.fieldDeg := fun i =>
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) pairs[i].2
    P.sudanDeg < (Finset.univ.filter fun i =>
      (msgPoly P hs x).eval (α i) = β i).card ∧
    Set.InjOn α {i | (msgPoly P hs x).eval (α i) = β i} := by
  classical
  subst pairs
  let pairs := pairList P (wordTable P g)
  let α : Fin pairs.length → Cslib.BinaryField P.fieldDeg := fun i =>
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) pairs[i].1
  let β : Fin pairs.length → Cslib.BinaryField P.fieldDeg := fun i =>
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) pairs[i].2
  change P.sudanDeg < (Finset.univ.filter fun i =>
      (msgPoly P hs x).eval (α i) = β i).card ∧
    Set.InjOn α {i | (msgPoly P hs x).eval (α i) = β i}
  let good := (allWords P.fieldDeg).filter fun τ =>
    decide (evalW P.fieldDeg (msgWords P x) τ ∈ innerList P (wordTable P g) τ)
  let goodF := good.toFinset
  let agreeF := Finset.univ.filter fun i : Fin pairs.length =>
    (msgPoly P hs x).eval (α i) = β i
  let f : List Bool → Cslib.BinaryField P.fieldDeg := fun τ =>
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ
  have hgoodNodup : good.Nodup := List.Nodup.filter _ (nodup_allWords P.fieldDeg)
  have hgoodCard : goodF.card = good.length := List.toFinset_card_of_nodup hgoodNodup
  have hpairsNodup : pairs.Nodup := nodup_pairList P (wordTable P g)
  have hpairsLen : ∀ i : Fin pairs.length,
      (pairs[i]).1.length = P.fieldDeg ∧ (pairs[i]).2.length = P.fieldDeg := by
    intro i
    have hmem : pairs[i] ∈ pairs := List.getElem_mem i.isLt
    have hmem' := (mem_pairList).mp hmem
    refine ⟨hmem'.1, ?_⟩
    have hsecond : (pairs[i]).2 ∈ allWords P.fieldDeg := by
      have h := hmem'.2
      change (pairs[i]).2 ∈ (allWords P.fieldDeg).filter _ at h
      exact (List.mem_filter.mp h).1
    exact mem_allWords.mp hsecond
  have hfobInj : Set.InjOn f (goodF : Set (List Bool)) := by
    intro a ha b hb hab
    apply word_ext hs
      (mem_allWords.mp ((List.mem_filter.mp (List.mem_toFinset.mp ha)).1))
      (mem_allWords.mp ((List.mem_filter.mp (List.mem_toFinset.mp hb)).1))
    exact hab
  have hpair_of_good (τ : List Bool) (hτ : τ ∈ good) :
      (τ, evalW P.fieldDeg (msgWords P x) τ) ∈ pairs := by
    have hτ' := List.mem_filter.mp hτ
    have hinner : evalW P.fieldDeg (msgWords P x) τ ∈ innerList P (wordTable P g) τ :=
      of_decide_eq_true hτ'.2
    rw [mem_pairList]
    exact ⟨mem_allWords.mp hτ'.1, hinner⟩
  have hgood_image : agreeF.image α = goodF.image f := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      have hiagree := (Finset.mem_filter.mp hi).2
      have hpairmem : pairs[i] ∈ pairs := List.getElem_mem i.isLt
      have hp := (mem_pairList).mp hpairmem
      have hword : (pairs[i]).2 = evalW P.fieldDeg (msgWords P x) (pairs[i]).1 := by
        apply word_ext hs (hpairsLen i).2 (length_evalW _ _)
        calc
          f (pairs[i]).2 = β i := rfl
          _ = (msgPoly P hs x).eval (α i) := hiagree.symm
          _ = f (evalW P.fieldDeg (msgWords P x) (pairs[i]).1) := by
            change (msgPoly P hs x).eval
              (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) (pairs[i]).1) =
              Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs)
                (evalW P.fieldDeg (msgWords P x) (pairs[i]).1)
            rw [msgPoly, ← fob_evalW hs]
      have hgood : (pairs[i]).1 ∈ good := by
        simp only [good, List.mem_filter, decide_eq_true_eq]
        refine ⟨mem_allWords.mpr hp.1, ?_⟩
        rw [← hword]
        exact hp.2
      change α i ∈ goodF.image f
      exact Finset.mem_image.mpr ⟨(pairs[i]).1,
        List.mem_toFinset.mpr hgood, rfl⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨τ, hτF, rfl⟩
      have hτ : τ ∈ good := List.mem_toFinset.mp hτF
      have hpairmem := hpair_of_good τ hτ
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hpairmem
      let i : Fin pairs.length := ⟨j, hj⟩
      have hget' : pairs[i] = (τ, evalW P.fieldDeg (msgWords P x) τ) := by
        exact hget
      have hi : i ∈ agreeF := by
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_univ i
        · have hvalue : (msgPoly P hs x).eval (f τ) =
              f (evalW P.fieldDeg (msgWords P x) τ) := by
            change (msgPoly P hs x).eval
              (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ) =
              Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs)
                (evalW P.fieldDeg (msgWords P x) τ)
            rw [msgPoly, ← fob_evalW hs]
          simpa only [α, β, hget'] using hvalue
      have hαeq : α i = f τ := by
        change f (pairs[i]).1 = f τ
        rw [hget']
      change f τ ∈ agreeF.image α
      exact Finset.mem_image.mpr ⟨i, hi, hαeq⟩
  have hinj : Set.InjOn α (agreeF : Set (Fin pairs.length)) := by
    intro i hi j hj hij
    have hiagree := (Finset.mem_filter.mp hi).2
    have hjagree := (Finset.mem_filter.mp hj).2
    have hfirst : (pairs[i]).1 = (pairs[j]).1 := by
      apply word_ext hs (hpairsLen i).1 (hpairsLen j).1
      exact hij
    have hsecondField : β i = β j := by
      rw [← hiagree, ← hjagree, hij]
    have hsecond : (pairs[i]).2 = (pairs[j]).2 := by
      apply word_ext hs (hpairsLen i).2 (hpairsLen j).2
      exact hsecondField
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpairsNodup).mp (Prod.ext hfirst hsecond))
  have hcard : agreeF.card = good.length := by
    calc
      agreeF.card = (agreeF.image α).card := (Finset.card_image_of_injOn hinj).symm
      _ = (goodF.image f).card := congrArg Finset.card hgood_image
      _ = goodF.card := Finset.card_image_of_injOn hfobInj
      _ = good.length := hgoodCard
  constructor
  · have hA : P.agreeMin ≤ agreeF.card := by
      rw [hcard]
      exact hgood
    exact hD.trans_le hA
  · simpa [agreeF] using hinj

/-- The least-degree Sudan
interpolant has a simple root at one of the good message blocks. -/
private theorem exists_lt_getD_decodeList_eq_simpleRoot
    {P : NWParams} (hs : P.fieldDeg ≠ 0) {x : List Bool} {g : List Bool → Bool} {ι : Type*}
    [Fintype ι] {α β : ι → Cslib.BinaryField P.fieldDeg}
    (hInterp : Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg
      (interpPoly P hs (pairList P (wordTable P g))))
    (hmin : ∀ Q', Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg Q' →
      (interpPoly P hs (pairList P (wordTable P g))).natDegree ≤ Q'.natDegree)
    (hagree : P.sudanDeg < (Finset.univ.filter fun i =>
      (msgPoly P hs x).eval (α i) = β i).card)
    (hinj : Set.InjOn α {i | (msgPoly P hs x).eval (α i) = β i})
    (hPdegree : (msgPoly P hs x).natDegree ≤ P.weight)
    (hgood : P.sudanDeg - P.weight <
      ((allWords P.fieldDeg).filter fun τ =>
        decide (evalW P.fieldDeg (msgWords P x) τ ∈
          innerList P (wordTable P g) τ)).length) :
    ∃ τ ∈ (allWords P.fieldDeg).filter fun τ =>
        decide (evalW P.fieldDeg (msgWords P x) τ ∈
          innerList P (wordTable P g) τ),
      (Polynomial.derivative
        (interpPoly P hs (pairList P (wordTable P g)))).evalEval
          (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ)
          ((msgPoly P hs x).eval
            (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ)) ≠ 0 := by
  classical
  let p := msgPoly P hs x
  let Q := interpPoly P hs (pairList P (wordTable P g))
  obtain ⟨S, hfactor, hS, hSdegree⟩ :=
    Cslib.Code.Sudan.exists_eq_mul_eval_ne_zero_of_injOn hInterp hmin hinj hPdegree hagree
  have hfactorQ : Q = (Polynomial.X - Polynomial.C p) * S := by
    simpa [Q, p] using hfactor
  let good := (allWords P.fieldDeg).filter fun τ =>
    decide (evalW P.fieldDeg (msgWords P x) τ ∈ innerList P (wordTable P g) τ)
  have hgoodNodup : good.Nodup := by
    exact List.Nodup.filter _ (nodup_allWords P.fieldDeg)
  let f : List Bool → Cslib.BinaryField P.fieldDeg := fun τ =>
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ
  have hfobInj : Set.InjOn f (good.toFinset : Set (List Bool)) := by
    intro a ha b hb hab
    apply word_ext hs
      (mem_allWords.mp ((List.mem_filter.mp (List.mem_toFinset.mp ha)).1))
      (mem_allWords.mp ((List.mem_filter.mp (List.mem_toFinset.mp hb)).1))
    exact hab
  let G := good.toFinset.image f
  have hGcard : G.card = good.length := by
    change (good.toFinset.image f).card = good.length
    rw [Finset.card_image_of_injOn hfobInj]
    exact List.toFinset_card_of_nodup hgoodNodup
  have hrootCard : (S.eval p).roots.toFinset.card ≤ P.sudanDeg - P.weight := by
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' (S.eval p)).trans hSdegree)
  have havoid : ∃ z ∈ G, z ∉ (S.eval p).roots.toFinset := by
    by_contra hn
    have hsub : G ⊆ (S.eval p).roots.toFinset := by
      intro z hz
      by_contra hznot
      exact hn ⟨z, hz, hznot⟩
    have hcard := Finset.card_le_card hsub
    have hGroot : good.length ≤ (S.eval p).roots.toFinset.card := by
      rw [← hGcard]
      exact hcard
    exact (not_le_of_gt hgood) (hGroot.trans hrootCard)
  obtain ⟨z, hzG, hznot⟩ := havoid
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hzG
  have hτgood : τ ∈ good := List.mem_toFinset.mp hτ
  have hderiv : (Polynomial.derivative Q).evalEval (f τ) (p.eval (f τ)) =
      (S.eval p).eval (f τ) := by
    rw [← Polynomial.eval_eval_eq_evalEval, hfactorQ, Polynomial.derivative_mul]
    simp
  refine ⟨τ, ?_, ?_⟩
  · simpa [good] using hτgood
  · rw [hderiv]
    intro hz
    apply hznot
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (by simpa [p] using hS)]
    exact hz

/-- Evaluating a polynomial
candidate equal to the message polynomial gives exactly the number of good blocks. -/
private theorem exists_lt_getD_decodeList_eq_candidateAgreement
    {P : NWParams} (hs : P.fieldDeg ≠ 0) {x : List Bool} {g : List Bool → Bool}
    {pairs : List (List Bool × List Bool)} {cs : List (List Bool)}
    (hpairs : pairs = pairList P (wordTable P g))
    (hpoly : polyOfWords hs cs = msgPoly P hs x) :
    candAgree P pairs cs = ((allWords P.fieldDeg).filter fun α =>
      decide (evalW P.fieldDeg (msgWords P x) α ∈ innerList P (wordTable P g) α)).length := by
  classical
  have heval (α : List Bool) : evalW P.fieldDeg cs α =
      evalW P.fieldDeg (msgWords P x) α := by
    apply word_ext hs (length_evalW cs α) (length_evalW (msgWords P x) α)
    rw [fob_evalW hs, fob_evalW hs, hpoly, msgPoly]
  unfold candAgree
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro α hα
  have hαlen := mem_allWords.mp hα
  rw [hpairs]
  simp [mem_pairList, hαlen, heval α]

/-- The pair
list embeds into the finite set of field-coordinate pairs. -/
private theorem exists_lt_getD_decodeList_eq_listBound_pairSetCard
    {P : NWParams} (hs : P.fieldDeg ≠ 0) (g : List Bool → Bool) :
    ((pairList P (wordTable P g)).toFinset.image fun p =>
      (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.1,
        Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.2)).card =
      (pairList P (wordTable P g)).length := by
  classical
  let pairs := pairList P (wordTable P g)
  let f : List Bool × List Bool → Cslib.BinaryField P.fieldDeg × Cslib.BinaryField P.fieldDeg :=
    fun p => (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.1,
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.2)
  have hnodup : pairs.Nodup := nodup_pairList P (wordTable P g)
  have hinj : Set.InjOn f (pairs.toFinset : Set (List Bool × List Bool)) := by
    intro a ha b hb hab
    have ha' : a ∈ pairs := List.mem_toFinset.mp ha
    have hb' : b ∈ pairs := List.mem_toFinset.mp hb
    have halen := (mem_pairList.mp ha').1
    have hblen := (mem_pairList.mp hb').1
    have hasnd := mem_allWords.mp (by
      have h := (mem_pairList.mp ha').2
      have h' : a.2 ∈ (allWords P.fieldDeg).filter _ := h
      exact (List.mem_filter.mp h').1)
    have hbsnd := mem_allWords.mp (by
      have h := (mem_pairList.mp hb').2
      have h' : b.2 ∈ (allWords P.fieldDeg).filter _ := h
      exact (List.mem_filter.mp h').1)
    apply Prod.ext
    · apply word_ext hs halen hblen
      exact congrArg Prod.fst hab
    · apply word_ext hs hasnd hbsnd
      exact congrArg Prod.snd hab
  calc
    (pairs.toFinset.image f).card = pairs.toFinset.card := Finset.card_image_of_injOn hinj
    _ = pairs.length := List.toFinset_card_of_nodup hnodup

/-- Every kept
candidate has the prescribed word shape, and distinct candidates give distinct polynomials. -/
private theorem exists_lt_getD_decodeList_eq_listBound_candidateData
    {P : NWParams} (hs : P.fieldDeg ≠ 0) (g : List Bool → Bool) :
    (∀ p ∈ (goodCands P (pairList P (wordTable P g))).toFinset.image (polyOfWords hs),
      p.degree < P.weight) ∧
    ((goodCands P (pairList P (wordTable P g))).toFinset.image (polyOfWords hs)).card =
      (goodCands P (pairList P (wordTable P g))).length := by
  classical
  let pairs := pairList P (wordTable P g)
  let L := goodCands P pairs
  let C := L.toFinset.image (polyOfWords hs)
  have hLnodup : L.Nodup := by
    dsimp [L, goodCands]
    exact List.nodup_eraseDupsBy_eq _
  have hshape {cs : List (List Bool)} (hcs : cs ∈ L) :
      cs.length = P.weight ∧ ∀ c ∈ cs, c.length = P.fieldDeg := by
    have hkeep : cs ∈ (candList P pairs).filter
        (fun cs => decide (P.agreeMin ≤ candAgree P pairs cs)) :=
      (List.mem_eraseDupsBy_eq).mp hcs
    have hraw : cs ∈ candList P pairs := (List.mem_filter.mp hkeep).1
    simp only [candList, List.mem_flatMap] at hraw
    rcases hraw with ⟨p, hp, hcs'⟩
    cases hcand : newtonCand P.fieldDeg P.weight (interpBiv P pairs) p.1 p.2 with
    | none => simp only [hcand, Option.toList_none, List.mem_nil_iff] at hcs'
    | some out =>
        simp only [hcand, Option.toList_some, List.mem_singleton] at hcs'
        subst cs
        exact newtonCand_shape hcand
  have hinj : Set.InjOn (polyOfWords hs) (L.toFinset : Set (List (List Bool))) := by
    intro cs hcs cs' hcs' hpoly
    have hcsL : cs ∈ L := List.mem_toFinset.mp hcs
    have hcs'L : cs' ∈ L := List.mem_toFinset.mp hcs'
    have hshape₁ := hshape hcsL
    have hshape₂ := hshape hcs'L
    apply List.ext_getElem (by rw [hshape₁.1, hshape₂.1])
    intro i hi₁ hi₂
    have hcoeff := congrArg (fun q : Polynomial (Cslib.BinaryField P.fieldDeg) => q.coeff i) hpoly
    rw [coeff_polyOfWords hs cs i, coeff_polyOfWords hs cs' i] at hcoeff
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hcoeff
    apply word_ext hs
      (hshape₁.2 _ (List.getElem_mem hi₁))
      (hshape₂.2 _ (List.getElem_mem hi₂))
    exact hcoeff
  have hdegree : ∀ p ∈ C, p.degree < P.weight := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨cs, hcs, rfl⟩
    have hlen := (hshape (List.mem_toFinset.mp hcs)).1
    simpa [hlen] using degree_polyOfWords_lt hs cs
  have hcard : C.card = L.length := by
    calc
      C.card = L.toFinset.card := Finset.card_image_of_injOn hinj
      _ = L.length := List.toFinset_card_of_nodup hLnodup
  simpa [L, C, pairs] using And.intro hdegree hcard

/-- Agreement on
the word list injects into agreement on the field-coordinate pair set. -/
private theorem exists_lt_getD_decodeList_eq_listBound_agreement
    {P : NWParams} (hs : P.fieldDeg ≠ 0) (g : List Bool → Bool) :
    let pairs := pairList P (wordTable P g)
    let S := pairs.toFinset.image fun p =>
      (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.1,
        Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.2)
    let L := goodCands P pairs
    let C := L.toFinset.image (polyOfWords hs)
    ∀ p ∈ C, P.agreeMin ≤ (S.filter fun z => p.eval z.1 = z.2).card := by
  classical
  dsimp only
  let pairs := pairList P (wordTable P g)
  let fob : List Bool → Cslib.BinaryField P.fieldDeg :=
    fun a => Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) a
  let S := pairs.toFinset.image fun p => (fob p.1, fob p.2)
  let L := goodCands P pairs
  let C := L.toFinset.image (polyOfWords hs)
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨cs, hcs, rfl⟩
  have hcsL : cs ∈ L := List.mem_toFinset.mp hcs
  have hgood : P.agreeMin ≤ candAgree P pairs cs := by
    have hkeep := (List.mem_eraseDupsBy_eq).mp hcsL
    exact of_decide_eq_true (List.mem_filter.mp hkeep).2
  let W := (allWords P.fieldDeg).filter fun α =>
    decide ((α, evalW P.fieldDeg cs α) ∈ pairs)
  have hWnodup : W.Nodup := List.Nodup.filter _ (nodup_allWords P.fieldDeg)
  have hWcard : W.toFinset.card = candAgree P pairs cs := by
    rw [List.toFinset_card_of_nodup hWnodup]
    dsimp [W, candAgree]
    rw [← List.countP_eq_length_filter]
  let f : List Bool → Cslib.BinaryField P.fieldDeg × Cslib.BinaryField P.fieldDeg :=
    fun α => (fob α, fob (evalW P.fieldDeg cs α))
  have hmaps : Set.MapsTo f (W.toFinset : Set (List Bool))
      (S.filter fun z => (polyOfWords hs cs).eval z.1 = z.2 : Set _) := by
    intro α hα
    have hαmem : α ∈ W := List.mem_toFinset.mp hα
    have hα' := List.mem_filter.mp hαmem
    have hpair : (α, evalW P.fieldDeg cs α) ∈ pairs := of_decide_eq_true hα'.2
    change f α ∈ S.filter (fun z => (polyOfWords hs cs).eval z.1 = z.2)
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_image.mpr ⟨(α, evalW P.fieldDeg cs α),
        List.mem_toFinset.mpr hpair, rfl⟩
    · change (polyOfWords hs cs).eval (fob α) = fob (evalW P.fieldDeg cs α)
      exact (fob_evalW hs cs α).symm
  have hinj : Set.InjOn f (W.toFinset : Set (List Bool)) := by
    intro α hα β hβ hab
    have hαmem : α ∈ W := List.mem_toFinset.mp hα
    have hβmem : β ∈ W := List.mem_toFinset.mp hβ
    have hαlen := mem_allWords.mp (List.mem_filter.mp hαmem).1
    have hβlen := mem_allWords.mp (List.mem_filter.mp hβmem).1
    apply word_ext hs hαlen hβlen
    exact congrArg Prod.fst hab
  have hcardle : W.toFinset.card ≤
      (S.filter fun z => (polyOfWords hs cs).eval z.1 = z.2).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  calc
    P.agreeMin ≤ candAgree P pairs cs := hgood
    _ = W.toFinset.card := hWcard.symm
    _ ≤ (S.filter fun z => (polyOfWords hs cs).eval z.1 = z.2).card := hcardle

/-- The Johnson bound makes the
list of accepted candidates shorter than `4 E³`. -/
private theorem exists_lt_getD_decodeList_eq_listBound
    {P : NWParams} (hP : P.Valid) (g : List Bool → Bool) :
    (goodCands P (pairList P (wordTable P g))).length < 4 * P.advInv ^ 3 := by
  classical
  have hspos : 1 ≤ P.fieldDeg := by
    rcases hP with ⟨_, hb, _, _⟩
    dsimp [NWParams.fieldDeg]
    omega
  have hs : P.fieldDeg ≠ 0 := by omega
  let pairs := pairList P (wordTable P g)
  let S := pairs.toFinset.image fun p =>
    (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.1,
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) p.2)
  let L := goodCands P pairs
  let C := L.toFinset.image (polyOfWords hs)
  have hN := length_pairList_lt hP g
  rcases NWParams.Valid.sudan_arith hP hN with
    ⟨hApos, _, hEA, _, _, _, _, _, _, hJ, hlast⟩
  have hScard : S.card = pairs.length := by
    simpa [S, pairs] using
      (exists_lt_getD_decodeList_eq_listBound_pairSetCard (P := P) hs g)
  have hCdata := exists_lt_getD_decodeList_eq_listBound_candidateData
    (P := P) hs g
  have hCdegree : ∀ p ∈ C, p.degree < P.weight := by
    simpa [C, L, pairs] using hCdata.1
  have hCcard : C.card = L.length := by
    simpa [C, L, pairs] using hCdata.2
  have hAgree : ∀ p ∈ C, P.agreeMin ≤
      (S.filter fun z => p.eval z.1 = z.2).card := by
    simpa [C, L, S, pairs] using
      (exists_lt_getD_decodeList_eq_listBound_agreement (P := P) hs g)
  have hJ' : 2 * S.card * (P.weight - 1) ≤ P.agreeMin ^ 2 := by
    rw [hScard]
    exact hJ
  have hJohnson := card_mul_le_of_agree S C hCdegree hAgree hJ'
  have hLJohnson : L.length * P.agreeMin ≤ 2 * S.card := by
    rw [← hCcard]
    exact hJohnson
  have hSbound : 2 * S.card < 4 * P.advInv ^ 3 * P.agreeMin := by
    rw [hScard]
    exact hlast
  apply Nat.lt_of_mul_lt_mul_right
  calc
    L.length * P.agreeMin ≤ 2 * S.card := hLJohnson
    _ < (4 * P.advInv ^ 3) * P.agreeMin := by simpa [Nat.mul_assoc] using hSbound

/-- If `g` agrees with the codeword of `x` on a `1/2 + 1/E` fraction of the points, a lookup in
the decoded list with default `[]` returns `x` at some index `i < 4 E³`. -/
theorem exists_lt_getD_decodeList_eq {P : NWParams} (hP : P.Valid)
    {x : List Bool} (hx : x.length = P.msgLen) {g : List Bool → Bool}
    (hagree : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      ((Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).dens : ℝ)) :
    ∃ i < 4 * P.advInv ^ 3, (decodeList P (wordTable P g)).getD i [] = x := by
  classical
  have hspos : 1 ≤ P.fieldDeg := by
    rcases hP with ⟨_, hb, _, _⟩
    dsimp [NWParams.fieldDeg]
    omega
  have hs : P.fieldDeg ≠ 0 := by omega
  let pairs := pairList P (wordTable P g)
  have hpairs : pairs = pairList P (wordTable P g) := rfl
  have hpairN := length_pairList_lt hP g
  rcases NWParams.Valid.sudan_arith hP hpairN with
    ⟨hApos, hAle, hQE, hDpow, hDA, hwpos, hkw, hwupper, hmonN, hJ, hlistbound⟩
  have hgood := agreeMin_le_card_goodPoints hP hagree
  have hpairsNodup : pairs.Nodup := by
    dsimp [pairs]
    exact nodup_pairList P (wordTable P g)
  have hpairsLen : ∀ p ∈ pairs,
      p.1.length = P.fieldDeg ∧ p.2.length = P.fieldDeg := by
    intro p hp
    rw [hpairs] at hp
    have hp' := (mem_pairList).mp hp
    refine ⟨hp'.1, ?_⟩
    have hpβ : p.2 ∈ allWords P.fieldDeg := by
      have hpβ' := hp'.2
      change p.2 ∈ (allWords P.fieldDeg).filter _ at hpβ'
      exact (List.mem_filter.mp hpβ').1
    exact mem_allWords.mp hpβ
  have hmonCount := Cslib.Code.Sudan.add_one_mul_add_two_le_two_mul_mul_card_monomials
    hwpos P.sudanDeg
  have hNmon : pairs.length < (Cslib.Code.Sudan.monomials P.weight P.sudanDeg).card := by
    have hscaled : (2 * P.weight) * pairs.length <
        (2 * P.weight) * (Cslib.Code.Sudan.monomials P.weight P.sudanDeg).card := by
      calc
        (2 * P.weight) * pairs.length <
            (P.sudanDeg + 1) * (P.sudanDeg + 2) := by simpa [Nat.mul_assoc] using hmonN
        _ ≤ (2 * P.weight) * (Cslib.Code.Sudan.monomials P.weight P.sudanDeg).card := by
          simpa [Nat.mul_assoc] using hmonCount
    exact Nat.lt_of_mul_lt_mul_left hscaled
  have hinterp := interpolate_spec hs hNmon
  let α : Fin pairs.length → Cslib.BinaryField P.fieldDeg := fun i =>
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) pairs[i].1
  let β : Fin pairs.length → Cslib.BinaryField P.fieldDeg := fun i =>
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) pairs[i].2
  have hInterp : Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg
      (interpPoly P hs pairs) := hinterp.1
  have hmin : ∀ Q', Cslib.Code.Sudan.IsInterpolant α β P.weight P.sudanDeg Q' →
      (interpPoly P hs pairs).natDegree ≤ Q'.natDegree := hinterp.2.1
  have hshape : (interpolate P pairs).2.length =
      (monoList P.weight P.sudanDeg (interpolate P pairs).1).length := hinterp.2.2
  have hAgrData := exists_lt_getD_decodeList_eq_agreementData
    (P := P) hs (x := x) (g := g) (pairs := pairs) hgood hDA hpairs
  rcases hAgrData with ⟨hAgreement, hInj⟩
  have hpxDegree : (msgPoly P hs x).degree < P.weight := by
    exact (degree_msgPoly_lt P hs x).trans_le (WithBot.coe_le_coe.mpr hkw)
  have hpxNat : (msgPoly P hs x).natDegree ≤ P.weight := by
    by_cases hzero : msgPoly P hs x = 0
    · simp [hzero]
    · have hlt : (msgPoly P hs x).natDegree < P.weight :=
        (Polynomial.natDegree_lt_iff_degree_lt hzero).2 hpxDegree
      omega
  have hrootCount : P.sudanDeg - P.weight <
      ((allWords P.fieldDeg).filter fun τ =>
        decide (evalW P.fieldDeg (msgWords P x) τ ∈ innerList P (wordTable P g) τ)).length := by
    omega
  obtain ⟨τ, hτgood, hderiv⟩ :=
    exists_lt_getD_decodeList_eq_simpleRoot (P := P) hs (x := x) (g := g)
      (α := α) (β := β) hInterp hmin hAgreement hInj hpxNat hrootCount
  have hτgood' : τ ∈ allWords P.fieldDeg ∧
      evalW P.fieldDeg (msgWords P x) τ ∈ innerList P (wordTable P g) τ := by
    simpa only [List.mem_filter, decide_eq_true_eq] using hτgood
  rcases hτgood' with ⟨hτwords, hτinner⟩
  have hhint : wordOf hs ((msgPoly P hs x).eval
      (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ)) =
      evalW P.fieldDeg (msgWords P x) τ := by
    apply word_ext hs (length_wordOf hs _) (length_evalW _ _)
    rw [fob_wordOf hs, fob_evalW hs, msgPoly]
  have hpair : (τ, evalW P.fieldDeg (msgWords P x) τ) ∈ pairs := by
    rw [hpairs, mem_pairList]
    exact ⟨mem_allWords.mp hτwords, hτinner⟩
  have hQP : (interpPoly P hs pairs).eval (msgPoly P hs x) = 0 :=
    hInterp.eval_eq_zero_of_injOn hInj hpxNat hAgreement
  let ms := monoList P.weight P.sudanDeg (interpolate P pairs).1
  let cw := (interpolate P pairs).2
  have hcw : cw.length = ms.length := by simpa [cw, ms] using hshape
  have hnewtonWeighted : Cslib.Code.Sudan.WeightedDegreeLE P.weight P.sudanDeg
      (bivOfWords hs ms cw) := by
    simpa [ms, cw, interpPoly] using hInterp.weightedDegree_le
  obtain ⟨cs, hnewton, hpoly⟩ := newtonCand_eq hs hcw hnewtonWeighted hDpow
    hpxDegree hQP hderiv
  have hnewton' : newtonCand P.fieldDeg P.weight (interpBiv P pairs) τ
      (evalW P.fieldDeg (msgWords P x) τ) = some cs := by
    have hh : newtonCand P.fieldDeg P.weight (interpBiv P pairs) τ
        (wordOf hs ((msgPoly P hs x).eval
          (Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hs) τ))) = some cs := by
      simpa [interpBiv, ms, cw] using hnewton
    rw [← hhint]
    exact hh
  have hraw : cs ∈ candList P pairs := by
    rw [candList, List.mem_flatMap]
    refine ⟨(τ, evalW P.fieldDeg (msgWords P x) τ), hpair, ?_⟩
    simp [hnewton']
  have hcandAgree := exists_lt_getD_decodeList_eq_candidateAgreement
    (P := P) hs (x := x) (g := g) (pairs := pairs) (cs := cs) hpairs hpoly
  have hcandGood : cs ∈ goodCands P pairs := by
    rw [goodCands, List.mem_eraseDupsBy_eq]
    exact List.mem_filter.mpr ⟨hraw, by simp [hcandAgree, hgood]⟩
  have hcsShape := newtonCand_shape hnewton
  have hmsg : msgOfWords P cs = x :=
    msgOfWords_eq_of_polyOfWords hP hs hx hpoly
  have hlistlen := exists_lt_getD_decodeList_eq_listBound (P := P) hP g
  let L := goodCands P pairs
  let i := L.idxOf cs
  have hi : i < L.length := List.idxOf_lt_length_iff.mpr hcandGood
  have hLbound : L.length < 4 * P.advInv ^ 3 := by
    simpa [L, pairs] using hlistlen
  refine ⟨i, Nat.lt_trans hi hLbound, ?_⟩
  · change ((L.map (msgOfWords P)).getD i []) = x
    rw [List.getD_eq_getElem _ _ (by simpa [L] using hi)]
    rw [List.getElem_map]
    rw [show L[i] = cs from List.getElem_idxOf hi]
    exact hmsg

/-! ### Polynomial time -/

/-- The parameters of `P a` and a budget `B a ≥ 2 ^ blockLen` are computable in polynomial time
in unary. -/
structure ParamsPolyTime {α : Type} (input : α ↪ List Bool) (P : α → NWParams) (B : α → ℕ) :
    Prop where
  /-- The message length in unary. -/
  msgLen : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).msgLen) input
    Turing.MultiTapeTM.encUnary
  /-- The number of columns minus one in unary. -/
  q : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).q) input Turing.MultiTapeTM.encUnary
  /-- The block length in unary. -/
  blockLen : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).blockLen) input
    Turing.MultiTapeTM.encUnary
  /-- The output length in unary. -/
  m : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).m) input Turing.MultiTapeTM.encUnary
  /-- The inverse advantage in unary. -/
  epsInv : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).epsInv) input
    Turing.MultiTapeTM.encUnary
  /-- The budget in unary. -/
  budget : Turing.MultiTapeTM.ComputableInPolyTime B input Turing.MultiTapeTM.encUnary
  /-- The budget is at least `2 ^ blockLen`. -/
  le_budget : ∀ a, 2 ^ (P a).blockLen ≤ B a

/-- The pair list of a polynomial-time table is computable in polynomial time. -/
theorem computableInPolyTime_pairList {α : Type} {input : α ↪ List Bool} {P : α → NWParams}
    {B : α → ℕ} (hP : ParamsPolyTime input P B) {tbl : α → List (List Bool × Bool)}
    (htbl : Turing.MultiTapeTM.ComputableInPolyTime tbl input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool))) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => pairList (P a) (tbl a)) input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) := by
  classical
  let pairEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  let rowEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool
  let blockCtxEnc := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encBits
  let innerCtxEnc := Turing.MultiTapeTM.encProd blockCtxEnc Turing.MultiTapeTM.encBits
  let testCtxEnc := Turing.MultiTapeTM.encProd innerCtxEnc rowEnc
  have hField : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).fieldDeg) input Turing.MultiTapeTM.encUnary := by
    simpa [NWParams.fieldDeg] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hP.blockLen
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hWords : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => allWords (P a).fieldDeg) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    apply computableInPolyTime_allWords hField hP.budget
    intro a
    have hs : (P a).fieldDeg ≤ (P a).blockLen := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by norm_num) hs).trans (hP.le_budget a)
  have hWordsBlock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => allWords (P z.1).fieldDeg) blockCtxEnc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    apply computableInPolyTime_allWords
      (hField.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encBits))
      (hP.budget.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encBits))
    intro z
    have hs : (P z.1).fieldDeg ≤ (P z.1).blockLen := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by norm_num) hs).trans (hP.le_budget z.1)
  have hOrig : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => z.1.1) innerCtxEnc input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encBits).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst blockCtxEnc Turing.MultiTapeTM.encBits)
  have hS : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => (P z.1.1).fieldDeg) innerCtxEnc
      Turing.MultiTapeTM.encUnary := hField.comp hOrig
  have hBlockLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => (P z.1.1).blockLen) innerCtxEnc
      Turing.MultiTapeTM.encUnary := hP.blockLen.comp hOrig
  have hBudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => B z.1.1) innerCtxEnc
      Turing.MultiTapeTM.encUnary := hP.budget.comp hOrig
  have hPowBin :=
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hBlockLen hS)
  have hPowBound : ∀ z : (α × List Bool) × List Bool,
      2 ^ ((P z.1.1).blockLen - (P z.1.1).fieldDeg) ≤ B z.1.1 := by
    intro z
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans (hP.le_budget z.1.1)
  have hBlockPts := Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
    hPowBin hBudget hPowBound
  have hm : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => (P z.1.1).m) innerCtxEnc
      Turing.MultiTapeTM.encUnary := hP.m.comp hOrig
  have heps : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => (P z.1.1).epsInv) innerCtxEnc
      Turing.MultiTapeTM.encUnary := hP.epsInv.comp hOrig
  have hE := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hm heps
  have hAgree : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool =>
        blockAgree (P z.1.1) (tbl z.1.1) z.1.2 z.2) innerCtxEnc
      Turing.MultiTapeTM.encUnary := by
    let htable := htbl.comp hOrig
    have htable' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool => tbl z.1.1) innerCtxEnc
        (Turing.MultiTapeTM.encList rowEnc) := htable
    let hRowCtx := Turing.MultiTapeTM.ComputableInPolyTime.snd innerCtxEnc rowEnc
    let hRowWord := (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBool).comp hRowCtx
    let hRowValue := (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBool).comp hRowCtx
    let hAlpha :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encBits).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst blockCtxEnc Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst innerCtxEnc rowEnc))
    let hBeta := (Turing.MultiTapeTM.ComputableInPolyTime.snd blockCtxEnc
      Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst innerCtxEnc rowEnc)
    let hSRow := hField.comp (hOrig.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst innerCtxEnc rowEnc))
    let hPrefix := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRowWord hSRow
    let hDrop := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRowWord hSRow
    let hSuffix := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hDrop hSRow
    let hPrefixEq := hPrefix.decide_eq' hAlpha
    let hDot := Turing.MultiTapeTM.ComputableInPolyTime.bitsListDot hBeta hSuffix
    let hValueEq := hRowValue.beq hDot
    let hTest := Turing.MultiTapeTM.ComputableInPolyTime.bool_and' hPrefixEq hValueEq
    let rowTest : ((α × List Bool) × List Bool) → (List Bool × Bool) → Bool :=
      fun z e => decide (e.1.take (P z.1.1).fieldDeg = z.1.2) &&
        (e.2 == Cslib.BitString.listDot z.2
          ((e.1.drop (P z.1.1).fieldDeg).take (P z.1.1).fieldDeg))
    have htest : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((α × List Bool) × List Bool) × (List Bool × Bool) => rowTest p.1 p.2)
        testCtxEnc Turing.MultiTapeTM.encBool := by
      exact hTest
    have hcount := Turing.MultiTapeTM.ComputableInPolyTime.countPWithInput
      (test := rowTest) htable' htest
    simpa [blockAgree, rowTest] using hcount
  have hPlus := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hE
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hLeft := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hPlus hBlockPts
  have hTwoE := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hE
  have hRight := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hTwoE hAgree
  have hKeep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool =>
        decide (((P z.1.1).advInv + 1) * (P z.1.1).blockPts ≤
          2 * (P z.1.1).advInv * blockAgree (P z.1.1) (tbl z.1.1) z.1.2 z.2))
      innerCtxEnc Turing.MultiTapeTM.encBool := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_le' hLeft hRight).of_enc_eq fun z => by
      rfl
  have hInner : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => innerList (P z.1) (tbl z.1) z.2) blockCtxEnc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    simpa [innerList] using
      Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput hWordsBlock hKeep
  have hPairMap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List Bool) × List Bool => (z.1.2, z.2)) innerCtxEnc pairEnc := by
    exact ((Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst blockCtxEnc Turing.MultiTapeTM.encBits)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.snd blockCtxEnc Turing.MultiTapeTM.encBits)
  have hPairStep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => (innerList (P z.1) (tbl z.1) z.2).map fun β => (z.2, β))
      blockCtxEnc (Turing.MultiTapeTM.encList pairEnc) :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hInner hPairMap
  have hPairs := Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput
    (list := fun a => allWords (P a).fieldDeg)
    (f := fun a w => (innerList (P a) (tbl a) w).map fun β => (w, β)) hWords hPairStep
  simpa [pairList] using hPairs

/-- A parameter bundle pulls back along a polynomial-time map. -/
theorem ParamsPolyTime.comp {α β : Type} {input : α ↪ List Bool} {input' : β ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B) {g : β → α}
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g input' input) :
    ParamsPolyTime input' (fun b => P (g b)) (fun b => B (g b)) :=
  ⟨hP.msgLen.comp hg, hP.q.comp hg, hP.blockLen.comp hg, hP.m.comp hg, hP.epsInv.comp hg,
    hP.budget.comp hg, fun b => hP.le_budget (g b)⟩

/-- The field degree `s = ⌊blockLen / 2⌋` is computable in polynomial time in unary. -/
theorem ParamsPolyTime.fieldDeg {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).fieldDeg) input
      Turing.MultiTapeTM.encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hP.blockLen
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)

/-- The multiplication table of `GF(2^s)` is computable in polynomial time under the budget. -/
theorem ParamsPolyTime.fieldTable {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => Cslib.BinaryField.fieldTable (P a).fieldDeg) input Cslib.BinaryField.encTable :=
  Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_fieldTable_bounded hP.fieldDeg
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hP.budget hP.budget) fun a => by
      have h1 : 2 ^ (P a).fieldDeg ≤ 2 ^ (P a).blockLen :=
        Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
      have h2 := hP.le_budget a
      rw [pow_succ]; omega

/-- Horner evaluation on words is computable in polynomial time, given the field table. -/
theorem computableInPolyTime_evalW {α : Type} {input : α ↪ List Bool}
    {s : α → ℕ} {cs : α → List (List Bool)} {a : α → List Bool}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime (fun x => Cslib.BinaryField.fieldTable (s x))
      input Cslib.BinaryField.encTable)
    (hcs : Turing.MultiTapeTM.ComputableInPolyTime cs input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x => evalW (s x) (cs x) (a x)) input
      Turing.MultiTapeTM.encBits := by
  have hrev : Turing.MultiTapeTM.ComputableInPolyTime (fun x => (cs x).reverse) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listReverseWithInput hcs
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime (fun x => zeroW (s x)) input
      Turing.MultiTapeTM.encBits := by
    have hrange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hs
    have hfalse : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ℕ => false)
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBool := Turing.MultiTapeTM.ComputableInPolyTime.const false
    simpa [zeroW, List.map_const'] using
      Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
        (f := fun _ _ => false) hrange hfalse
  let encQ := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits
  have hxQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => q.1.1) encQ input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have haccQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => q.1.2) encQ Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hcQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => q.2) encQ Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have htabQ := htab.comp hxQ
  have hsQ := hs.comp hxQ
  have haQ := ha.comp hxQ
  have hmulQ := Cslib.BinaryField.computableInPolyTime_fieldMul' htabQ haccQ haQ
  have hterms : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        [q.2, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (s q.1.1))
          q.1.2 (a q.1.1)]) encQ
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hcQ.prod ((Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
        (hmulQ.prod (Turing.MultiTapeTM.ComputableInPolyTime.const []))))
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        addW (s q.1.1) q.2
          (mulW (s q.1.1) q.1.2 (a q.1.1))) encQ Turing.MultiTapeTM.encBits := by
    simpa [addW, mulW, Cslib.BinaryField.fieldMul] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsXorWithInput hsQ hterms
  have hgrowth : ∀ x state value, value ∈ (cs x).reverse →
      (Turing.MultiTapeTM.encBits
        (addW (s x) value (mulW (s x) state (a x)))).length ≤
        (Turing.MultiTapeTM.encBits state).length + s x := by
    intro x state value hvalue
    change (Cslib.BitString.listXor (s x)
      [value, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (s x))
        state (a x)]).length ≤ state.length + s x
    rw [Cslib.BitString.length_listXor]
    omega
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := input) (encA := Turing.MultiTapeTM.encBits)
    (encL := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
    (encB := Turing.MultiTapeTM.encBits) (list := fun x => (cs x).reverse)
    (init := fun x => zeroW (s x))
    (step := fun x state value => addW (s x) value (mulW (s x) state (a x)))
    hinit ⟨hrev, hstep, inferInstance, inferInstance⟩
    (growth := s) ⟨hs.polyBounded, hgrowth⟩
  simpa only [evalW, List.foldl_reverse] using hfold

/-! The interpolation algorithm computes parameter arithmetic, weighted monomials, interpolation
matrix rows, a kernel vector, and a finite search with coefficient extraction. -/

/-- Compute the field degree,
the interpolation weight, and the Sudan degree in unary from the parameter bundle. -/
private theorem computableInPolyTime_interpolate_parameters
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).fieldDeg) input
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).weight) input
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).sudanDeg) input
        Turing.MultiTapeTM.encUnary := by
  have hs := ParamsPolyTime.fieldDeg hP
  have hnum : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).numCoeffs) input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => ((P a).msgLen + (P a).fieldDeg - 1) / (P a).fieldDeg)
      input Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hP.msgLen hs)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1)) hs
  have hw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).weight) input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => max (P a).numCoeffs 1) input Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_max.comp
      (hnum.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hE : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).advInv) input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).m * (P a).epsInv) input Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hP.m hP.epsInv
  have hpow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => 2 ^ (P a).fieldDeg) input Turing.MultiTapeTM.encUnary := by
    apply Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hs) hP.budget
    intro a
    have hle : (P a).fieldDeg ≤ (P a).blockLen := by
      exact Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by norm_num) hle).trans (hP.le_budget a)
  have hAgree : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).agreeMin) input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (2 ^ (P a).fieldDeg + (P a).advInv - 1) / (P a).advInv)
      input Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hpow hE)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1)) hE
  have hD : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).sudanDeg) input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).agreeMin - 1) input Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hAgree
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  exact ⟨hs, hw, hD⟩

/-- Construct the bounded
weighted monomial list from unary parameters. -/
private theorem computableInPolyTime_interpolate_monoList
    {α : Type} {input : α ↪ List Bool} {w D j : α → ℕ}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w input Turing.MultiTapeTM.encUnary)
    (hD : Turing.MultiTapeTM.ComputableInPolyTime D input Turing.MultiTapeTM.encUnary)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j input Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => monoList (w a) (D a) (j a)) input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) := by
  unfold monoList
  fun_prop

set_option maxHeartbeats 1600000 in
-- The input-aware list compositions need more heartbeats to normalize their nested encodings.
/-- Form the interpolation
matrix rows using computed field parameters, monomials, coordinate pairs, and multiplication
table. -/
private theorem computableInPolyTime_interpolate_interpRows
    {α : Type} {input : α ↪ List Bool} {s : α → ℕ}
    {ms : α → List (ℕ × ℕ)} {pairs : α → List (List Bool × List Bool)}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hms : Turing.MultiTapeTM.ComputableInPolyTime ms input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)))
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => Cslib.BinaryField.fieldTable (s a)) input Cslib.BinaryField.encTable)
    (hpairs : Turing.MultiTapeTM.ComputableInPolyTime pairs input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => interpRows (s a) (ms a) (pairs a)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let pairEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    Turing.MultiTapeTM.encBits
  let monoEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encUnary
  let gammaEnc := Turing.MultiTapeTM.encProd input pairEnc
  let deltaEnc := Turing.MultiTapeTM.encProd gammaEnc Turing.MultiTapeTM.encUnary
  let deltaMonoEnc := Turing.MultiTapeTM.encProd deltaEnc monoEnc
  let entryEnc := Turing.MultiTapeTM.encProd deltaMonoEnc Turing.MultiTapeTM.encUnary
  have hunitEq (n i : ℕ) : unitW n i = (List.range n).map (fun j => decide (j = i)) := by
    apply List.ext_getElem
    · simp [unitW]
    · intro j hj₁ hj₂
      change ((List.replicate n false).set i true)[j] = _
      by_cases hji : j = i
      · subst i
        rw [List.getElem_set_self hj₁]
        simp
      · rw [List.getElem_set_ne (by omega : i ≠ j) hj₁]
        simp [hji]
  have hdelta : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × (List Bool × List Bool)) × ℕ => q.1)
      deltaEnc gammaEnc := Turing.MultiTapeTM.ComputableInPolyTime.fst gammaEnc
        Turing.MultiTapeTM.encUnary
  have hAlphaDelta : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × (List Bool × List Bool)) × ℕ => q.1.1)
      deltaEnc input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input pairEnc).comp hdelta
  have hPairDelta : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × (List Bool × List Bool)) × ℕ => q.1.2)
      deltaEnc pairEnc :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input pairEnc).comp hdelta
  have hRangeRows := Turing.MultiTapeTM.ComputableInPolyTime.unary_range'
    (hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input pairEnc))
  have hmsDelta := hms.comp hAlphaDelta
  have hDeltaMono : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ) => q.1)
      deltaMonoEnc deltaEnc := Turing.MultiTapeTM.ComputableInPolyTime.fst deltaEnc monoEnc
  have hAlphaDeltaMono := hAlphaDelta.comp hDeltaMono
  have hSDeltaMono := hs.comp hAlphaDeltaMono
  have hRangeT := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hSDeltaMono
  have hAlphaEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.1)
      entryEnc input := by
    exact hAlphaDelta.comp (hDeltaMono.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst deltaMonoEnc
        Turing.MultiTapeTM.encUnary))
  have hPairEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.2)
      entryEnc pairEnc := by
    exact hPairDelta.comp (hDeltaMono.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst deltaMonoEnc
        Turing.MultiTapeTM.encUnary))
  have hAEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.2.1)
      entryEnc Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp hPairEntry
  have hBEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.2.2)
      entryEnc Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp hPairEntry
  have hMonoEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2)
      entryEnc monoEnc := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd deltaEnc monoEnc).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst deltaMonoEnc
        Turing.MultiTapeTM.encUnary)
  have hAExp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1)
      entryEnc Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hMonoEntry
  have hBExp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2)
      entryEnc Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hMonoEntry
  have htableEntry := htab.comp hAlphaEntry
  have hpowA := Cslib.BinaryField.powerWord_polyTime htableEntry hAEntry hAExp
  have hpowB := Cslib.BinaryField.powerWord_polyTime htableEntry hBEntry hBExp
  have hmonoEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ =>
        monoW (s q.1.1.1.1) q.1.1.1.2.1 q.1.1.1.2.2 q.1.2)
      entryEnc Turing.MultiTapeTM.encBits := by
    simpa [monoW, mulW, powW] using
      (Cslib.BinaryField.computableInPolyTime_fieldMul' htableEntry hpowA hpowB)
  have hRangeEntry := Turing.MultiTapeTM.ComputableInPolyTime.unary_range'
    (hs.comp hAlphaEntry)
  have hUnitBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) =>
        decide (q.2 = q.1.2))
      (Turing.MultiTapeTM.encProd entryEnc Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by
    fun_prop
  have hUnitEntryRaw := Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
    (f := fun z i => decide (i = z.2)) hRangeEntry hUnitBit
  have hUnitEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ =>
        unitW (s q.1.1.1.1) q.2)
      entryEnc Turing.MultiTapeTM.encBits := by
    exact hUnitEntryRaw.of_enc_eq fun q => hunitEq _ _
  have hMulEntry := Cslib.BinaryField.computableInPolyTime_fieldMul' htableEntry
    hUnitEntry hmonoEntry
  have hRDeltaMono := (Turing.MultiTapeTM.ComputableInPolyTime.snd gammaEnc
      Turing.MultiTapeTM.encUnary).comp hDeltaMono
  have hREntry := hRDeltaMono.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst deltaMonoEnc
      Turing.MultiTapeTM.encUnary)
  let entryFun : ((α × (List Bool × List Bool)) × ℕ) → (ℕ × ℕ) → ℕ → Bool :=
    fun d ab t =>
      (mulW (s d.1.1) (unitW (s d.1.1) t)
        (monoW (s d.1.1) d.1.2.1 d.1.2.2 ab)).getD d.2 false
  have hEntry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) × ℕ) =>
        entryFun q.1.1 q.1.2 q.2)
      entryEnc Turing.MultiTapeTM.encBool := by
    simpa [entryFun, mulW] using
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput
        (by simpa [mulW] using hMulEntry) hREntry false)
  have hMapT : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) =>
        (List.range (s z.1.1.1)).map (fun t => entryFun z.1 z.2 t))
      deltaMonoEnc Turing.MultiTapeTM.encBits := by
    exact @Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
      (((α × (List Bool × List Bool)) × ℕ) × (ℕ × ℕ)) deltaMonoEnc ℕ
      Turing.MultiTapeTM.encUnary (fun z => List.range (s z.1.1.1))
      (fun z t => entryFun z.1 z.2 t) hRangeT hEntry
  let rowFun : (α × (List Bool × List Bool)) → ℕ → List Bool := fun p r =>
    (ms p.1).flatMap fun ab =>
      (List.range (s p.1)).map fun t => entryFun (p, r) ab t
  have hRowBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (α × (List Bool × List Bool)) × ℕ => rowFun q.1 q.2)
      deltaEnc Turing.MultiTapeTM.encBits := by
    simpa [rowFun, Prod.eta] using
      (@Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
        ((α × (List Bool × List Bool)) × ℕ) deltaEnc (ℕ × ℕ) monoEnc
        (fun d => ms d.1.1)
        (fun d ab => (List.range (s d.1.1)).map (fun t => entryFun d ab t))
        hmsDelta hMapT)
  have hRowsPair := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (f := rowFun) hRangeRows hRowBits
  simpa only [interpRows] using
    (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hpairs hRowsPair)

/-- Apply the binary-field
kernel-vector routine to the computed interpolation matrix. -/
private theorem computableInPolyTime_interpolate_interpAt
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams}
    {pairs : α → List (List Bool × List Bool)}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).fieldDeg) input Turing.MultiTapeTM.encUnary)
    (hmono : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => monoList (P p.1).weight (P p.1).sudanDeg p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)))
    (hrows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => interpRows (P p.1).fieldDeg
        (monoList (P p.1).weight (P p.1).sudanDeg p.2) (pairs p.1))
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => interpAt (P p.1) (pairs p.1) p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits := by
  have hs' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (P p.1).fieldDeg)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary := hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hlen := (Turing.MultiTapeTM.ComputableInPolyTime.length_list
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)).comp hmono
  have hsize := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hs' hlen
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : α × ℕ =>
      Cslib.AffineDisperser.Li.kernelVecBits
        ((P p.1).fieldDeg * (monoList (P p.1).weight (P p.1).sudanDeg p.2).length)
        (interpRows (P p.1).fieldDeg
          (monoList (P p.1).weight (P p.1).sudanDeg p.2) (pairs p.1)))
    (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
    Turing.MultiTapeTM.encBits
  exact (Cslib.AffineDisperser.Li.computableInPolyTime_kernelVecBits).comp (hsize.prod hrows)

/-- Search the computed
finite range for its first nonzero kernel vector. -/
private theorem computableInPolyTime_interpolate_search
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams}
    {pairs : α → List (List Bool × List Bool)}
    (hw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).weight) input Turing.MultiTapeTM.encUnary)
    (hD : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).sudanDeg) input Turing.MultiTapeTM.encUnary)
    (hinterp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => interpAt (P p.1) (pairs p.1) p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (List.range ((P a).sudanDeg / (P a).weight + 1)).find?
        (fun j => (interpAt (P a) (pairs a) j).any id)) input
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encUnary) := by
  have hdiv := Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hD hw
  have hbound := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hdiv
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hrange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hbound
  have htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (interpAt (P p.1) (pairs p.1) p.2).any id)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAnyWithInput hinterp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  exact Turing.MultiTapeTM.ComputableInPolyTime.findWithInput hrange htest

/-- Cut a computed kernel
vector into coefficient words. -/
private theorem computableInPolyTime_interpolate_coeffWords
    {α : Type} {input : α ↪ List Bool} {s n : α → ℕ} {v : α → List Bool}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n input Turing.MultiTapeTM.encUnary)
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => coeffWordsOf (s a) (n a) (v a)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  unfold coeffWordsOf
  fun_prop

/-- Combine the first-hit
search with coefficient extraction, including the no-hit fallback. -/
private theorem computableInPolyTime_interpolate_fromSearch
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams}
    {pairs : α → List (List Bool × List Bool)}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (P a).fieldDeg) input Turing.MultiTapeTM.encUnary)
    (hsearch : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (List.range ((P a).sudanDeg / (P a).weight + 1)).find?
        (fun j => (interpAt (P a) (pairs a) j).any id)) input
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encUnary))
    (hmono : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => monoList (P p.1).weight (P p.1).sudanDeg p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)))
    (hinterp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => interpAt (P p.1) (pairs p.1) p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => interpolate (P a) (pairs a)) input
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) := by
  have hmonoLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (monoList (P p.1).weight (P p.1).sudanDeg p.2).length)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.length_list
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)).comp
        hmono
  have hcoeff := computableInPolyTime_interpolate_coeffWords
    (hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)) hmonoLen hinterp
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ =>
        (p.2, coeffWordsOf (P p.1).fieldDeg
          (monoList (P p.1).weight (P p.1).sudanDeg p.2).length
          (interpAt (P p.1) (pairs p.1) p.2)))
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).prod hcoeff
  unfold interpolate
  have hresult := Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
    (value := fun a : α =>
      (List.range ((P a).sudanDeg / (P a).weight + 1)).find?
        (fun j => (interpAt (P a) (pairs a) j).any id))
    (fallback := fun _ => (0, ([] : List (List Bool))))
    (body := fun a j =>
      (j, coeffWordsOf (P a).fieldDeg
        (monoList (P a).weight (P a).sudanDeg j).length (interpAt (P a) (pairs a) j)))
    hsearch (Turing.MultiTapeTM.ComputableInPolyTime.const (0, ([] : List (List Bool)))) hbody
  convert hresult using 1
  funext a
  cases h : (List.range ((P a).sudanDeg / (P a).weight + 1)).find?
      (fun j => (interpAt (P a) (pairs a) j).any id) <;> simp

/-- The interpolant of a polynomial-time pair list is computable in polynomial time. -/
theorem computableInPolyTime_interpolate {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B)
    {pairs : α → List (List Bool × List Bool)}
    (hpairs : Turing.MultiTapeTM.ComputableInPolyTime pairs input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => interpBiv (P a) (pairs a)) input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits)) := by
  rcases computableInPolyTime_interpolate_parameters hP with ⟨hs, hw, hD⟩
  have hmono : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => monoList (P p.1).weight (P p.1).sudanDeg p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) := by
    exact computableInPolyTime_interpolate_monoList
      (hw.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
      (hD.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hrows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => interpRows (P p.1).fieldDeg
        (monoList (P p.1).weight (P p.1).sudanDeg p.2) (pairs p.1))
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    exact computableInPolyTime_interpolate_interpRows
      (hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)) hmono
      ((ParamsPolyTime.fieldTable hP).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
      (hpairs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
  have hinterp := computableInPolyTime_interpolate_interpAt hs hmono hrows
  have hsearch := computableInPolyTime_interpolate_search hw hD hinterp
  have hinterpolate := computableInPolyTime_interpolate_fromSearch hs hsearch hmono hinterp
  have hj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (interpolate (P a) (pairs a)).1) input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)).comp hinterpolate
  have hmonoOut := computableInPolyTime_interpolate_monoList hw hD hj
  have hcw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (interpolate (P a) (pairs a)).2) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)).comp hinterpolate
  exact (Turing.MultiTapeTM.ComputableInPolyTime.zip
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    Turing.MultiTapeTM.encBits).comp (hmonoOut.prod hcw)

/- The Newton candidate uses truncated products and powers to compute the derivative and Taylor
coefficients, iterates the Newton update, reverses the Taylor shift, and returns an optional
prefix. -/

/-- Compute one truncated
coefficient product by mapping over its output coefficients and the convolution indices. -/
private theorem computableInPolyTime_newtonCand_mulTruncW {α : Type}
    {input : α ↪ List Bool} {s n : α → ℕ} {f g : α → List (List Bool)}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n input Turing.MultiTapeTM.encUnary)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => mulTruncW (s x) (n x) (f x) (g x)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let encWords := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encXi := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  let encXij := Turing.MultiTapeTM.encProd encXi Turing.MultiTapeTM.encUnary
  have hxi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.1) encXij encXi :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst encXi Turing.MultiTapeTM.encUnary
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.1.1) encXij input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary).comp hxi
  have hi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.1.2) encXij Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).comp hxi
  have hj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.2) encXij Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encXi Turing.MultiTapeTM.encUnary
  have hgj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.1.2 - p.2) encXij Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hi hj
  have hfGet : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (f p.1.1).getD p.2 []) encXij
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput (hf.comp hx) hj []
  have hgGet : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (g p.1.1).getD (p.1.2 - p.2) []) encXij
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput (hg.comp hx) hgj []
  have hmul : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        mulW (s p.1.1) ((f p.1.1).getD p.2 []) ((g p.1.1).getD (p.1.2 - p.2) []))
      encXij Turing.MultiTapeTM.encBits := by
    simpa [mulW] using Cslib.BinaryField.computableInPolyTime_fieldMul'
      (htab.comp hx) hfGet hgGet
  have hinnerCount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => p.2 + 1) encXi Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hinnerRange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => List.range (p.2 + 1)) encXi
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hinnerCount
  have hmul' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        mulW (s p.1.1) ((f p.1.1).getD p.2 []) ((g p.1.1).getD (p.1.2 - p.2) []))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits := hmul
  have hconvolution := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (encIn := encXi) (encA := Turing.MultiTapeTM.encUnary)
    (encB := Turing.MultiTapeTM.encBits)
    (list := fun p : α × ℕ => List.range (p.2 + 1))
    (f := fun p j => mulW (s p.1) ((f p.1).getD j []) ((g p.1).getD (p.2 - j) []))
    hinnerRange hmul'
  have hrow := Turing.MultiTapeTM.ComputableInPolyTime.bitsXorWithInput
    (hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary))
    hconvolution
  have houterRange := Turing.MultiTapeTM.ComputableInPolyTime.range.comp hn
  have hresult := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (encIn := input) (encA := Turing.MultiTapeTM.encUnary)
    (encB := Turing.MultiTapeTM.encBits)
    (list := fun x : α => List.range (n x))
    (f := fun x i => Cslib.BitString.listXor (s x)
      ((List.range (i + 1)).map fun j =>
        mulW (s x) ((f x).getD j []) ((g x).getD (i - j) [])))
    houterRange hrow
  simpa only [mulTruncW] using hresult

/-- Compute a truncated power
by iterating truncated multiplication while the coefficient-vector size stays bounded. -/
private theorem computableInPolyTime_newtonCand_powTruncW {α : Type}
    {input : α ↪ List Bool} {s n e : α → ℕ} {f : α → List (List Bool)}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n input Turing.MultiTapeTM.encUnary)
    (he : Turing.MultiTapeTM.ComputableInPolyTime e input Turing.MultiTapeTM.encUnary)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => powTruncW (s x) (n x) (f x) (e x)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let encWords := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encCtx := Turing.MultiTapeTM.encProd input encWords
  let encIdx := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hunit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => unitW (s x) 0) input Turing.MultiTapeTM.encBits := by
    have hzero : Turing.MultiTapeTM.ComputableInPolyTime
        (fun x => s x == 0) input Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hs
        (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
    have htail : Turing.MultiTapeTM.ComputableInPolyTime
        (fun x => List.replicate (s x - 1) false) input Turing.MultiTapeTM.encBits :=
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hs
          (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
    have hnonzero : Turing.MultiTapeTM.ComputableInPolyTime
        (fun x => true :: List.replicate (s x - 1) false) input Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
        (Turing.MultiTapeTM.ComputableInPolyTime.const true) htail
    have hresult := hzero.ite
      (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool)) hnonzero
    exact hresult.of_enc_eq fun x => by
      cases hsx : s x with
      | zero => simp [unitW]
      | succ k => simp [unitW, List.replicate_succ, List.set_cons_zero]
  have hzero : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => zeroW (s x)) input Turing.MultiTapeTM.encBits := by
    convert (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hs using 1
    funext x
    rfl
  have hinitValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => if p.2 = 0 then unitW (s p.1) 0 else zeroW (s p.1))
      encIdx Turing.MultiTapeTM.encBits := by
    have hindex : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ℕ => p.2) encIdx Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
    have heq : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ℕ => p.2 == 0) encIdx Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hindex
        (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
    have hunit' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ℕ => unitW (s p.1) 0) encIdx Turing.MultiTapeTM.encBits :=
      hunit.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
    have hzero' : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ℕ => zeroW (s p.1)) encIdx Turing.MultiTapeTM.encBits :=
      hzero.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
    have hif := heq.ite hunit' hzero'
    exact hif.of_enc_eq fun p => by
      by_cases hp : p.2 = 0 <;> simp [hp]
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => oneTruncW (s x) (n x)) input encWords := by
    have hrange := Turing.MultiTapeTM.ComputableInPolyTime.range.comp hn
    have hmap := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
      (encIn := input) (encA := Turing.MultiTapeTM.encUnary)
      (encB := Turing.MultiTapeTM.encBits)
      (list := fun x => List.range (n x))
      (f := fun x i => if i = 0 then unitW (s x) 0 else zeroW (s x))
      hrange hinitValue
    exact hmap.of_enc_eq fun x => by
      simp only [oneTruncW]
      congr 1
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × List (List Bool) => mulTruncW (s p.1) (n p.1) p.2 (f p.1))
      encCtx encWords := by
    exact computableInPolyTime_newtonCand_mulTruncW
      (hs.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords))
      (hn.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords))
      (htab.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input encWords)
      (hf.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords))
  have hpoly : Turing.MultiTapeTM.PolyBounded (fun x => (input x).length)
      (fun x => n x * (2 * s x + 1)) := by
    exact hn.polyBounded.mul
      (((Turing.MultiTapeTM.PolyBounded.const 2).mul hs.polyBounded).add
        (Turing.MultiTapeTM.PolyBounded.const 1))
  have hgrowth : ∀ x state,
      (encWords (mulTruncW (s x) (n x) state (f x))).length ≤
        (encWords state).length + n x * (2 * s x + 1) := by
    intro x state
    have hshape := shape_mulTruncW (s := s x) (n x) state (f x)
    have hsum : ∀ l : List (List Bool), (∀ w ∈ l, w.length = s x) →
        (l.map fun w => 2 * w.length + 1).sum = l.length * (2 * s x + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons w ws ih =>
        intro h
        have hw : w.length = s x := h w (by simp)
        have hws : ∀ z ∈ ws, z.length = s x := by
          intro z hz
          exact h z (by simp [hz])
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hw, ih hws]
        ring
    have hencoded : (encWords (mulTruncW (s x) (n x) state (f x))).length =
        n x * (2 * s x + 1) := by
      change (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
        (mulTruncW (s x) (n x) state (f x))).length = _
      simp only [Turing.MultiTapeTM.length_encList, Turing.MultiTapeTM.encBits_apply]
      rw [hsum _ hshape.2, hshape.1]
    rw [hencoded]
    omega
  have hresult := Turing.MultiTapeTM.ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (count := e) (init := fun x => oneTruncW (s x) (n x))
    (step := fun x state => mulTruncW (s x) (n x) state (f x))
    he hinit hstep ⟨hpoly, hgrowth⟩
  simpa only [powTruncW] using hresult

/-- Evaluate the formal
`Y`-derivative by mapping over the monomials, powering their coordinates, multiplying, and
XORing. -/
private theorem computableInPolyTime_newtonCand_derivEvalW {α : Type}
    {input : α ↪ List Bool} {s : α → ℕ}
    {Q : α → List ((ℕ × ℕ) × List Bool)} {τ a : α → List Bool}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hQ : Turing.MultiTapeTM.ComputableInPolyTime Q input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits)))
    (hτ : Turing.MultiTapeTM.ComputableInPolyTime τ input Turing.MultiTapeTM.encBits)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a input Turing.MultiTapeTM.encBits)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => derivEvalW (s x) (Q x) (τ x) (a x)) input Turing.MultiTapeTM.encBits := by
  let encEntry := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    Turing.MultiTapeTM.encBits
  let encCtx := Turing.MultiTapeTM.encProd input encEntry
  have hparam : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.1) encCtx input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input encEntry
  have hentry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2) encCtx encEntry :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input encEntry
  have hexps : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.1) encCtx
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits).comp hentry
  have hexp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.1.1) encCtx
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hexps
  have hy : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.1.2) encCtx
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hexps
  have hcoef : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.2) encCtx Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits).comp hentry
  have htab' := htab.comp hparam
  have hpowX := Cslib.BinaryField.powerWord_polyTime htab' (hτ.comp hparam) hexp
  have hexpPred := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hy
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hpowY := Cslib.BinaryField.powerWord_polyTime htab' (ha.comp hparam) hexpPred
  have hproduct := Cslib.BinaryField.computableInPolyTime_fieldMul' htab' hpowX hpowY
  have hterm : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) =>
        mulW (s p.1) (p.2.2)
          (mulW (s p.1) (powW (s p.1) (τ p.1) p.2.1.1)
            (powW (s p.1) (a p.1) (p.2.1.2 - 1)))) encCtx
      Turing.MultiTapeTM.encBits := by
    simpa [mulW, powW] using
      Cslib.BinaryField.computableInPolyTime_fieldMul' htab' (hcoef) hproduct
  have hzero : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => zeroW (s p.1)) encCtx
      Turing.MultiTapeTM.encBits := by
    exact ((Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp
      (hs.comp hparam)).of_enc_eq fun p => by simp [zeroW]
  have hmod := Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hy
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hcond := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hmod
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) =>
        if p.2.1.2 % 2 = 1 then
          mulW (s p.1) (p.2.2)
            (mulW (s p.1) (powW (s p.1) (τ p.1) p.2.1.1)
              (powW (s p.1) (a p.1) (p.2.1.2 - 1)))
        else zeroW (s p.1)) encCtx Turing.MultiTapeTM.encBits := by
    exact (hcond.ite hterm hzero).of_enc_eq fun p => by simp
  have hmap := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (encIn := input) (encA := encEntry) (encB := Turing.MultiTapeTM.encBits)
    (list := Q)
    (f := fun x e => if e.1.2 % 2 = 1 then
      mulW (s x) e.2
        (mulW (s x) (powW (s x) (τ x) e.1.1)
          (powW (s x) (a x) (e.1.2 - 1)))
      else zeroW (s x)) hQ hbody
  exact Turing.MultiTapeTM.ComputableInPolyTime.bitsXorWithInput hs hmap

/-- Compute one shifted
Taylor coefficient using truncated powers, a truncated product, and the monomial list XOR. -/
private theorem computableInPolyTime_newtonCand_shiftCoeffW {α : Type}
    {input : α ↪ List Bool} {s : α → ℕ}
    {Q : α → List ((ℕ × ℕ) × List Bool)} {τ : α → List Bool}
    {A : α → List (List Bool)} {k : α → ℕ}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hQ : Turing.MultiTapeTM.ComputableInPolyTime Q input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits)))
    (hτ : Turing.MultiTapeTM.ComputableInPolyTime τ input Turing.MultiTapeTM.encBits)
    (hA : Turing.MultiTapeTM.ComputableInPolyTime A input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
    (hk : Turing.MultiTapeTM.ComputableInPolyTime k input Turing.MultiTapeTM.encUnary)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => shiftCoeffW (s x) (Q x) (τ x) (A x) (k x)) input
      Turing.MultiTapeTM.encBits := by
  let encEntry := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    Turing.MultiTapeTM.encBits
  let encCtx := Turing.MultiTapeTM.encProd input encEntry
  let encWords := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  have hparam : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.1) encCtx input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input encEntry
  have hentry : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2) encCtx encEntry :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input encEntry
  have hexps : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.1) encCtx
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits).comp hentry
  have hexp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.1.1) encCtx
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hexps
  have hy : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.1.2) encCtx
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hexps
  have hcoef : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => p.2.2) encCtx
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits).comp hentry
  have hs' := hs.comp hparam
  have hk' := hk.comp hparam
  have hτ' := hτ.comp hparam
  have hA' := hA.comp hparam
  have htab' := htab.comp hparam
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => k p.1 + 2) encCtx
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hk'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hunit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => unitW (s p.1) 0) encCtx
      Turing.MultiTapeTM.encBits := by
    have hzero : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : α × ((ℕ × ℕ) × List Bool) => ([] : List Bool)) encCtx
        Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    have htailBits : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × List Bool) =>
          List.replicate (s p.1 - 1) false) encCtx Turing.MultiTapeTM.encBits :=
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hs'
          (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
    have hpositive : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ((ℕ × ℕ) × List Bool) =>
          true :: List.replicate (s p.1 - 1) false) encCtx Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
        (Turing.MultiTapeTM.ComputableInPolyTime.const true) htailBits
    have hcond := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hs'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
    exact (hcond.ite hzero hpositive).of_enc_eq fun p => by
      by_cases h : s p.1 = 0
      · simp [h, unitW]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h
        simp [unitW, ht, List.replicate_succ]
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => [unitW (s p.1) 0]) encCtx encWords := by
    exact ((Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hunit.prod (Turing.MultiTapeTM.ComputableInPolyTime.const
        ([] : List (List Bool))))).of_enc_eq fun _ => rfl
  have hlin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => linW (s p.1) (τ p.1)) encCtx encWords := by
    exact ((Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hτ'.prod htail)).of_enc_eq fun _ => rfl
  have hpowX := computableInPolyTime_newtonCand_powTruncW
    hs' hn hexp htab' hlin
  have hpowY := computableInPolyTime_newtonCand_powTruncW
    hs' hn hy htab' hA'
  have hproduct := computableInPolyTime_newtonCand_mulTruncW
    hs' hn htab' hpowX hpowY
  have hkSucc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) => k p.1 + 1) encCtx
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hk'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) =>
        (mulTruncW (s p.1) (k p.1 + 2)
          (powTruncW (s p.1) (k p.1 + 2) (linW (s p.1) (τ p.1)) p.2.1.1)
          (powTruncW (s p.1) (k p.1 + 2) (A p.1) p.2.1.2)).getD (k p.1 + 1) [])
      encCtx Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hproduct hkSucc []
  have hterm : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ((ℕ × ℕ) × List Bool) =>
        mulW (s p.1) p.2.2
          ((mulTruncW (s p.1) (k p.1 + 2)
            (powTruncW (s p.1) (k p.1 + 2) (linW (s p.1) (τ p.1)) p.2.1.1)
            (powTruncW (s p.1) (k p.1 + 2) (A p.1) p.2.1.2)).getD (k p.1 + 1) []))
      encCtx Turing.MultiTapeTM.encBits := by
    simpa [mulW] using
      Cslib.BinaryField.computableInPolyTime_fieldMul' htab' hcoef hget
  have hmap := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (encIn := input) (encA := encEntry) (encB := Turing.MultiTapeTM.encBits)
    (list := Q)
    (f := fun x e => mulW (s x) e.2
      ((mulTruncW (s x) (k x + 2)
        (powTruncW (s x) (k x + 2) (linW (s x) (τ x)) e.1.1)
        (powTruncW (s x) (k x + 2) (A x) e.1.2)).getD (k x + 1) [])) hQ hterm
  simpa only [shiftCoeffW] using
    Turing.MultiTapeTM.ComputableInPolyTime.bitsXorWithInput hs hmap

/-- Invert the derivative
word by powering it to `2 ^ s - 2`, converting that exponent to unary under the supplied budget. -/
private theorem computableInPolyTime_newtonCand_invDeriv {α : Type}
    {input : α ↪ List Bool} {s : α → ℕ} {B : α → ℕ}
    {Q : α → List ((ℕ × ℕ) × List Bool)} {τ a : α → List Bool}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hQ : Turing.MultiTapeTM.ComputableInPolyTime Q input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits)))
    (hτ : Turing.MultiTapeTM.ComputableInPolyTime τ input Turing.MultiTapeTM.encBits)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a input Turing.MultiTapeTM.encBits)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable)
    (hB : Turing.MultiTapeTM.ComputableInPolyTime B input Turing.MultiTapeTM.encUnary)
    (hle : ∀ x, 2 ^ s x ≤ B x) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => invW (s x) (derivEvalW (s x) (Q x) (τ x) (a x))) input
      Turing.MultiTapeTM.encBits := by
  have hderiv := computableInPolyTime_newtonCand_derivEvalW hs hQ hτ ha htab
  have htwoPow : Turing.MultiTapeTM.ComputableInPolyTime (fun x => 2 ^ s x) input
      Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hs
  have htwoPowUnary := Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
    htwoPow hB hle
  have hexp := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
    htwoPowUnary (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  simpa [invW, powW] using
    Cslib.BinaryField.powerWord_polyTime htab hderiv hexp

/-- Fold the Newton updates,
appending one field-multiplication correction per unary iteration. -/
private theorem computableInPolyTime_newtonCand_newtonWords {α : Type}
    {input : α ↪ List Bool} {s d : α → ℕ}
    {Q : α → List ((ℕ × ℕ) × List Bool)} {τ a : α → List Bool}
    (hd : Turing.MultiTapeTM.ComputableInPolyTime d input Turing.MultiTapeTM.encUnary)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a input Turing.MultiTapeTM.encBits)
    (hshift : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ =>
        shiftCoeffW (s p.1.1) (Q p.1.1) (τ p.1.1) p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd input (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits)
    (hinv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => invW (s x) (derivEvalW (s x) (Q x) (τ x) (a x))) input
      Turing.MultiTapeTM.encBits)
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => newtonWords (s x) (d x) (Q x) (τ x) (a x)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let encWords := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encCtx := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encUnary
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => List.range (d x)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hd
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => [a x]) input encWords :=
    Turing.MultiTapeTM.ComputableInPolyTime.cons' ha
      (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List (List Bool)))
  have hctxFst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.1)
      encCtx (Turing.MultiTapeTM.encProd input encWords) :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.1.1) encCtx input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords).comp hctxFst
  have hA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.1.2) encCtx encWords :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input encWords).comp hctxFst
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ =>
        p.1.2 ++ [mulW (s p.1.1)
          (shiftCoeffW (s p.1.1) (Q p.1.1) (τ p.1.1) p.1.2 p.2)
          (invW (s p.1.1) (derivEvalW (s p.1.1) (Q p.1.1) (τ p.1.1) (a p.1.1)))])
      encCtx encWords := by
    have hmul : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × List (List Bool)) × ℕ =>
          Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (s p.1.1))
            (shiftCoeffW (s p.1.1) (Q p.1.1) (τ p.1.1) p.1.2 p.2)
            (invW (s p.1.1) (derivEvalW (s p.1.1) (Q p.1.1) (τ p.1.1) (a p.1.1))) )
        encCtx Turing.MultiTapeTM.encBits :=
      Cslib.BinaryField.computableInPolyTime_fieldMul' (htab.comp hx) hshift
        (hinv.comp hx)
    have hsingleton : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × List (List Bool)) × ℕ =>
          [Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (s p.1.1))
            (shiftCoeffW (s p.1.1) (Q p.1.1) (τ p.1.1) p.1.2 p.2)
            (invW (s p.1.1) (derivEvalW (s p.1.1) (Q p.1.1) (τ p.1.1) (a p.1.1)))])
        encCtx encWords :=
      Turing.MultiTapeTM.ComputableInPolyTime.cons' hmul
        (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List (List Bool)))
    simpa only [mulW] using Turing.MultiTapeTM.ComputableInPolyTime.listAppend' hA hsingleton
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := input) (encA := Turing.MultiTapeTM.encUnary)
    (encL := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
    (encB := encWords) (list := fun x => List.range (d x))
    (init := fun x => [a x])
    (step := fun x A k => A ++ [mulW (s x)
      (shiftCoeffW (s x) (Q x) (τ x) A k)
      (invW (s x) (derivEvalW (s x) (Q x) (τ x) (a x)))])
    hinit ⟨hrange, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (Cslib.BinaryField.encTable
      (Cslib.BinaryField.fieldTable (s x))).length + 1)
    ⟨((Turing.MultiTapeTM.PolyBounded.const 2).mul htab.polyBounded_length).add
        (Turing.MultiTapeTM.PolyBounded.const 1),
      fun x state k _ => by
        simp only [encWords, Turing.MultiTapeTM.encList_append,
          Turing.MultiTapeTM.encList_cons, Turing.MultiTapeTM.encList_nil,
          List.append_nil, List.length_append, Turing.MultiTapeTM.encBits_apply,
          Cslib.Encoding.length_delimit]
        have hmulLen : (mulW (s x)
            (shiftCoeffW (s x) (Q x) (τ x) state k)
            (invW (s x) (derivEvalW (s x) (Q x) (τ x) (a x)))).length =
              (Cslib.BinaryField.fieldTable (s x)).length := by
          simp [mulW, Cslib.BinaryField.length_fieldMul]
        have htableLen : (Cslib.BinaryField.fieldTable (s x)).length ≤
            (Cslib.BinaryField.encTable (Cslib.BinaryField.fieldTable (s x))).length :=
          Turing.MultiTapeTM.SizedListEncoding.length_le
            (encA := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
            (encL := Cslib.BinaryField.encTable) _
        omega⟩
  simpa only [newtonWords] using hfold

/-- Fold the Taylor
coefficients in reverse order, keeping the truncated polynomial state polynomially bounded. -/
private theorem computableInPolyTime_newtonCand_untaylorW {α : Type}
    {input : α ↪ List Bool} {s n : α → ℕ}
    {τ : α → List Bool} {T : α → List (List Bool)}
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n input Turing.MultiTapeTM.encUnary)
    (hτ : Turing.MultiTapeTM.ComputableInPolyTime τ input Turing.MultiTapeTM.encBits)
    (hT : Turing.MultiTapeTM.ComputableInPolyTime T input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
    (htab : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => Cslib.BinaryField.fieldTable (s x)) input Cslib.BinaryField.encTable) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => untaylorW (s x) (n x) (τ x) (T x)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let encWords := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  have hunitEq (m : ℕ) : (List.range m).map (fun i => i == 0) = unitW m 0 := by
    apply List.ext_getElem
    · simp [unitW]
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range]
      cases i <;> simp [unitW]
  have hunitRaw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => (List.range (s x)).map (fun i => i == 0)) input
      Turing.MultiTapeTM.encBits := by
    have hrange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hs
    have htest : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : α × ℕ => p.2 == 0)
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_beq
        (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput hrange htest
  have hunit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => unitW (s x) 0) input Turing.MultiTapeTM.encBits :=
    hunitRaw.of_enc_eq fun x => by simpa using (hunitEq (s x)).symm
  have hlin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => linW (s x) (τ x)) input encWords := by
    simpa [linW, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
        (hτ.prod ((Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
          (hunit.prod (Turing.MultiTapeTM.ComputableInPolyTime.const []))))
  have hrev : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => (T x).reverse) input encWords :=
    Turing.MultiTapeTM.ComputableInPolyTime.listReverseWithInput hT
  let encFold := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encBits
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => p.1.1) encFold input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encBits)
  have hstate : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => p.1.2) encFold encWords :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input encWords).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encBits)
  have hvalue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => p.2) encFold
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encBits
  have hmul := computableInPolyTime_newtonCand_mulTruncW
    (hs.comp hx) (hn.comp hx) (htab.comp hx) hstate (hlin.comp hx)
  have hleft : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => [p.2]) encFold encWords :=
    (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hvalue.prod (Turing.MultiTapeTM.ComputableInPolyTime.const []))
  have hleftLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => ([p.2] : List (List Bool)).length)
      encFold Turing.MultiTapeTM.encUnary := by
    simpa only [List.length_singleton] using
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1 :
        Turing.MultiTapeTM.ComputableInPolyTime (fun _ : (α × List (List Bool)) × List Bool => 1)
          encFold Turing.MultiTapeTM.encUnary)
  have hmulLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool =>
        (mulTruncW (s p.1.1) (n p.1.1) p.1.2 (linW (s p.1.1) (τ p.1.1))).length)
      encFold Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.length_list Turing.MultiTapeTM.encBits).comp hmul
  have hmax : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool =>
        max ([p.2] : List (List Bool)).length
          (mulTruncW (s p.1.1) (n p.1.1) p.1.2 (linW (s p.1.1) (τ p.1.1))).length)
      encFold Turing.MultiTapeTM.encUnary := by
    simpa using Turing.MultiTapeTM.ComputableInPolyTime.unary_max' hleftLen hmulLen
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool =>
        List.range (max ([p.2] : List (List Bool)).length
          (mulTruncW (s p.1.1) (n p.1.1) p.1.2 (linW (s p.1.1) (τ p.1.1))).length))
      encFold (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hmax
  let encFoldI := Turing.MultiTapeTM.encProd encFold Turing.MultiTapeTM.encUnary
  have hp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((α × List (List Bool)) × List Bool) × ℕ => p.1) encFoldI encFold :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst encFold Turing.MultiTapeTM.encUnary
  have hi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((α × List (List Bool)) × List Bool) × ℕ => p.2) encFoldI
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encFold Turing.MultiTapeTM.encUnary
  have hparamI := hx.comp hp
  have hsI := hs.comp hparamI
  have hleftI := hleft.comp hp
  have hmulI := hmul.comp hp
  have hleftGet := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hleftI hi []
  have hmulGet := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hmulI hi []
  have hterms : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((α × List (List Bool)) × List Bool) × ℕ =>
        [((([p.1.2] : List (List Bool)).getD p.2 [])),
          ((mulTruncW (s p.1.1.1) (n p.1.1.1) p.1.1.2
            (linW (s p.1.1.1) (τ p.1.1.1))).getD p.2 [])])
      encFoldI encWords := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.cons Turing.MultiTapeTM.encBits).comp
      (hleftGet.prod ((Turing.MultiTapeTM.ComputableInPolyTime.cons
        Turing.MultiTapeTM.encBits).comp (hmulGet.prod
          (Turing.MultiTapeTM.ComputableInPolyTime.const []))))
  have hxor : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((α × List (List Bool)) × List Bool) × ℕ =>
        addW (s p.1.1.1)
          (([p.1.2] : List (List Bool)).getD p.2 [])
          ((mulTruncW (s p.1.1.1) (n p.1.1.1) p.1.1.2
            (linW (s p.1.1.1) (τ p.1.1.1))).getD p.2 []))
      encFoldI Turing.MultiTapeTM.encBits := by
    simpa [addW] using Turing.MultiTapeTM.ComputableInPolyTime.bitsXorWithInput hsI hterms
  have hmap := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (encIn := encFold) (encA := Turing.MultiTapeTM.encUnary)
    (encB := Turing.MultiTapeTM.encBits)
    (list := fun p : (α × List (List Bool)) × List Bool =>
      List.range (max ([p.2] : List (List Bool)).length
        (mulTruncW (s p.1.1) (n p.1.1) p.1.2 (linW (s p.1.1) (τ p.1.1))).length))
    (f := fun p i => addW (s p.1.1)
      (([p.2] : List (List Bool)).getD i [])
      ((mulTruncW (s p.1.1) (n p.1.1) p.1.2
        (linW (s p.1.1) (τ p.1.1))).getD i [])) hrange hxor
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool =>
        addPolyW (s p.1.1) [p.2]
          (mulTruncW (s p.1.1) (n p.1.1) p.1.2 (linW (s p.1.1) (τ p.1.1))))
      encFold encWords := by
    simpa only [addPolyW] using hmap
  let step : α → List (List Bool) → List Bool → List (List Bool) :=
    fun x acc c => addPolyW (s x) [c] (mulTruncW (s x) (n x) acc (linW (s x) (τ x)) )
  have hgrowth : Turing.MultiTapeTM.PolyBounded (fun x => (input x).length)
      (fun x => (n x + 1) * (2 * s x + 1)) :=
    (hn.polyBounded.add (Turing.MultiTapeTM.PolyBounded.const 1)).mul
      (((Turing.MultiTapeTM.PolyBounded.const 2).mul hs.polyBounded).add
        (Turing.MultiTapeTM.PolyBounded.const 1))
  have hstepGrowth : ∀ x state value, value ∈ (T x).reverse →
      (encWords (step x state value)).length ≤
        (encWords state).length + (n x + 1) * (2 * s x + 1) := by
    intro x state value _
    have hmulShape := shape_mulTruncW (s := s x) (n x) state (linW (s x) (τ x))
    have haddShape := shape_addPolyW (s := s x) [value]
      (mulTruncW (s x) (n x) state (linW (s x) (τ x)))
    have hlen : (step x state value).length = max 1 (n x) := by
      simp [step, haddShape.1, hmulShape.1]
    have hsize := Turing.MultiTapeTM.length_encList_le Turing.MultiTapeTM.encBits
      (step x state value) (b := s x) (by
        intro c hc
        simpa only [Turing.MultiTapeTM.encBits_apply] using
          le_of_eq (haddShape.2 c hc))
    calc
      (encWords (step x state value)).length
          ≤ (step x state value).length * (2 * s x + 1) := hsize
      _ = max 1 (n x) * (2 * s x + 1) := by rw [hlen]
      _ ≤ (n x + 1) * (2 * s x + 1) := by
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (encWords state).length + (n x + 1) * (2 * s x + 1) := by omega
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encIn := input) (encA := Turing.MultiTapeTM.encBits) (encL := encWords)
    (encB := encWords) (list := fun x => (T x).reverse)
    (init := fun _ => ([] : List (List Bool))) (step := step)
    (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List (List Bool)))
    ⟨hrev, hstep, inferInstance, inferInstance⟩ (growth := fun x => (n x + 1) * (2 * s x + 1))
    ⟨hgrowth, hstepGrowth⟩
  simpa only [untaylorW, List.foldr_eq_foldl_reverse] using hfold

/-- Test the derivative word,
then return the requested prefix of the untaylored list as a silent option. -/
private theorem computableInPolyTime_newtonCand_optionWrap {α : Type}
    {input : α ↪ List Bool} {s d : α → ℕ}
    {Q : α → List ((ℕ × ℕ) × List Bool)} {τ a : α → List Bool}
    (hd : Turing.MultiTapeTM.ComputableInPolyTime d input Turing.MultiTapeTM.encUnary)
    (hderiv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => derivEvalW (s x) (Q x) (τ x) (a x)) input Turing.MultiTapeTM.encBits)
    (hU : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => untaylorW (s x) (d x + 1) (τ x)
        (newtonWords (s x) (d x) (Q x) (τ x) (a x))) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => newtonCand (s x) (d x) (Q x) (τ x) (a x)) input
      (Turing.MultiTapeTM.encSilentOption
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) := by
  have htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × Bool => (fun (_ : α) (b : Bool) => b) p.1 p.2)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool := Turing.MultiTapeTM.ComputableInPolyTime.snd input
        Turing.MultiTapeTM.encBool
  have hany := Turing.MultiTapeTM.ComputableInPolyTime.bitsAnyWithInput
    (test := fun _ b => b) hderiv htest
  have htake := Turing.MultiTapeTM.ComputableInPolyTime.listTakeWithInput hU hd
  have hsome := (Turing.MultiTapeTM.ComputableInPolyTime.optionSome
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)).comp htake
  exact (hany.ite hsome
    (Turing.MultiTapeTM.ComputableInPolyTime.const none)).of_enc_eq fun x => by
      simp [newtonCand]

/-- The Newton candidate is computable in polynomial time. -/
theorem computableInPolyTime_newtonCand {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B)
    {Q : α → List ((ℕ × ℕ) × List Bool)} {τ a : α → List Bool}
    (hQ : Turing.MultiTapeTM.ComputableInPolyTime Q input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits)))
    (hτ : Turing.MultiTapeTM.ComputableInPolyTime τ input Turing.MultiTapeTM.encBits)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => newtonCand (P x).fieldDeg (P x).weight (Q x) (τ x) (a x)) input
      (Turing.MultiTapeTM.encSilentOption
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) := by
  let s : α → ℕ := fun x => (P x).fieldDeg
  let d : α → ℕ := fun x => (P x).weight
  have hs : Turing.MultiTapeTM.ComputableInPolyTime s input Turing.MultiTapeTM.encUnary :=
    hP.fieldDeg
  have hnum : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => (P x).numCoeffs) input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => ((P x).msgLen + (P x).fieldDeg - 1) / (P x).fieldDeg) input
      Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hP.msgLen hs)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1)) hs
  have hd : Turing.MultiTapeTM.ComputableInPolyTime d input Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => max ((P x).numCoeffs) 1) input Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_max' hnum
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have htab := hP.fieldTable
  have hbound : ∀ x, 2 ^ s x ≤ B x := by
    intro x
    have hdeg : s x ≤ (P x).blockLen := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by norm_num) hdeg).trans (hP.le_budget x)
  have hderiv := computableInPolyTime_newtonCand_derivEvalW hs hQ hτ ha htab
  have hinv := computableInPolyTime_newtonCand_invDeriv hs hQ hτ ha htab
    hP.budget hbound
  let encWords := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encCtx := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encUnary
  have hpst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.1)
      encCtx (Turing.MultiTapeTM.encProd input encWords) :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst (Turing.MultiTapeTM.encProd input encWords)
      Turing.MultiTapeTM.encUnary
  have hpx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.1.1) encCtx input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input encWords).comp hpst
  have hpA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.1.2) encCtx encWords :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input encWords).comp hpst
  have hpk : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ => p.2) encCtx Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encProd input encWords) Turing.MultiTapeTM.encUnary
  have hshift := computableInPolyTime_newtonCand_shiftCoeffW
    (s := fun p : (α × List (List Bool)) × ℕ => s p.1.1)
    (Q := fun p => Q p.1.1) (τ := fun p => τ p.1.1)
    (A := fun p => p.1.2) (k := fun p => p.2)
    (hs.comp hpx) (hQ.comp hpx) (hτ.comp hpx) hpA hpk (htab.comp hpx)
  have hnewton := computableInPolyTime_newtonCand_newtonWords
    (s := s) (d := d) (Q := Q) (τ := τ) (a := a) hd ha hshift hinv htab
  have hn : Turing.MultiTapeTM.ComputableInPolyTime (fun x => d x + 1) input
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hd
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hU := computableInPolyTime_newtonCand_untaylorW
    (s := s) (n := fun x => d x + 1) (τ := τ)
    (T := fun x => newtonWords (s x) (d x) (Q x) (τ x) (a x))
    hs hn hτ hnewton htab
  exact computableInPolyTime_newtonCand_optionWrap
    (s := s) (d := d) (Q := Q) (τ := τ) (a := a) hd hderiv hU

/-- The list decoder is computable in polynomial time. -/
theorem computableInPolyTime_decodeList {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B)
    {tbl : α → List (List Bool × Bool)}
    (htbl : Turing.MultiTapeTM.ComputableInPolyTime tbl input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool))) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => decodeList (P a) (tbl a)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  classical
  let pairEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  let candEnc := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let pairCtxEnc := Turing.MultiTapeTM.encProd input pairEnc
  let candCtxEnc := Turing.MultiTapeTM.encProd input candEnc
  let pairs : α → List (List Bool × List Bool) := fun a => pairList (P a) (tbl a)
  have hpairs : Turing.MultiTapeTM.ComputableInPolyTime pairs input
      (Turing.MultiTapeTM.encList pairEnc) := by
    exact computableInPolyTime_pairList hP htbl
  have hinterp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => interpBiv (P a) (pairs a)) input
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits)) := by
    exact computableInPolyTime_interpolate hP hpairs
  have hnewton : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × (List Bool × List Bool) =>
        newtonCand (P z.1).fieldDeg (P z.1).weight (interpBiv (P z.1) (pairs z.1))
          z.2.1 z.2.2) pairCtxEnc
      (Turing.MultiTapeTM.encSilentOption candEnc) := by
    have hbundle : ParamsPolyTime pairCtxEnc (fun z => P z.1) (fun z => B z.1) :=
      hP.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input pairEnc)
    exact computableInPolyTime_newtonCand hbundle
      (hinterp.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input pairEnc))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input pairEnc).fst'
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input pairEnc).snd'
  have hcandList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => pairs a |>.flatMap fun p =>
        (newtonCand (P a).fieldDeg (P a).weight (interpBiv (P a) (pairs a)) p.1 p.2).toList)
      input (Turing.MultiTapeTM.encList candEnc) := by
    have hElimBase : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : α × (List Bool × List Bool) =>
          (newtonCand (P z.1).fieldDeg (P z.1).weight (interpBiv (P z.1) (pairs z.1))
            z.2.1 z.2.2).elim [] fun cs => [cs])
        pairCtxEnc (Turing.MultiTapeTM.encList candEnc) := by
      apply Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput hnewton
        (Turing.MultiTapeTM.ComputableInPolyTime.const [])
      exact (Turing.MultiTapeTM.ComputableInPolyTime.cons candEnc).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd pairCtxEnc candEnc).prod
          (Turing.MultiTapeTM.ComputableInPolyTime.const []))
    have hElim : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : α × (List Bool × List Bool) =>
          (newtonCand (P z.1).fieldDeg (P z.1).weight (interpBiv (P z.1) (pairs z.1))
            z.2.1 z.2.2).toList)
        pairCtxEnc (Turing.MultiTapeTM.encList candEnc) := by
      exact hElimBase.of_enc_eq fun z => by
        cases newtonCand (P z.1).fieldDeg (P z.1).weight (interpBiv (P z.1) (pairs z.1))
            z.2.1 z.2.2 <;> simp [Option.toList]
    exact Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hpairs hElim
  have hallWords : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => allWords (P a).fieldDeg) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    apply computableInPolyTime_allWords hP.fieldDeg hP.budget
    intro a
    have hs : (P a).fieldDeg ≤ (P a).blockLen := Nat.div_le_self _ _
    exact (Nat.pow_le_pow_right (by norm_num) hs).trans (hP.le_budget a)
  have hbundleCand : ParamsPolyTime candCtxEnc (fun z => P z.1) (fun z => B z.1) :=
    hP.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input candEnc)
  have hAgreeMin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List (List Bool) => (P z.1).agreeMin) candCtxEnc
      Turing.MultiTapeTM.encUnary := by
    have hpowBin :=
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow).comp hbundleCand.fieldDeg
    have hpowBound : ∀ z : α × List (List Bool),
        2 ^ (P z.1).fieldDeg ≤ B z.1 := by
      intro z
      have hs : (P z.1).fieldDeg ≤ (P z.1).blockLen := Nat.div_le_self _ _
      exact (Nat.pow_le_pow_right (by norm_num) hs).trans (hP.le_budget z.1)
    have hpow := Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
      hpowBin hbundleCand.budget hpowBound
    have hadv := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      hbundleCand.m hbundleCand.epsInv
    have hnum := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hpow hadv)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
    have hdiv := Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hnum hadv
    simpa [NWParams.agreeMin, NWParams.advInv, NWParams.fieldDeg] using hdiv
  have hEval : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List (List Bool)) × List Bool =>
        evalW (P z.1.1).fieldDeg z.1.2 z.2)
      (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
    exact computableInPolyTime_evalW
      (hbundleCand.fieldDeg.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encBits))
      (hbundleCand.fieldTable.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encBits))
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd input candEnc).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd candCtxEnc Turing.MultiTapeTM.encBits)
  have hpairsAt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List (List Bool)) × List Bool => pairs z.1.1)
      (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encList pairEnc) := by
    exact hpairs.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst input candEnc).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encBits))
  have hquery : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List (List Bool)) × List Bool =>
        (z.2, evalW (P z.1.1).fieldDeg z.1.2 z.2))
      (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits) pairEnc := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd candCtxEnc Turing.MultiTapeTM.encBits).prod
      hEval
  have hmember : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × List (List Bool)) × List Bool =>
        decide ((z.2, evalW (P z.1.1).fieldDeg z.1.2 z.2) ∈ pairs z.1.1))
      (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    let memberTest : ((α × List (List Bool)) × List Bool) →
        (List Bool × List Bool) → Bool := fun q p =>
          (q.2, evalW (P q.1.1).fieldDeg q.1.2 q.2) == p
    have htest : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ((α × List (List Bool)) × List Bool) × (List Bool × List Bool) =>
          memberTest z.1 z.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits) pairEnc)
        Turing.MultiTapeTM.encBool := by
      exact (hquery.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits) pairEnc)).beq
        (Turing.MultiTapeTM.ComputableInPolyTime.snd
          (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encBits) pairEnc)
    have hany := Turing.MultiTapeTM.ComputableInPolyTime.anyWithInput
      (list := fun z : (α × List (List Bool)) × List Bool => pairs z.1.1)
      (test := memberTest) hpairsAt htest
    exact hany.of_enc_eq fun z => by
      apply congrArg Turing.MultiTapeTM.encBool
      simp [memberTest, List.any_beq]
  have hAgree : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List (List Bool) => candAgree (P z.1) (pairs z.1) z.2)
      candCtxEnc Turing.MultiTapeTM.encUnary := by
    let agreeTest : (α × List (List Bool)) → List Bool → Bool := fun z u =>
      decide ((u, evalW (P z.1).fieldDeg z.2 u) ∈ pairs z.1)
    have hcount := Turing.MultiTapeTM.ComputableInPolyTime.countPWithInput
      (list := fun z : α × List (List Bool) => allWords (P z.1).fieldDeg)
      (test := agreeTest)
      (hallWords.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input candEnc)) hmember
    simpa [candAgree, agreeTest] using hcount
  have hkeep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List (List Bool) =>
        decide ((P z.1).agreeMin ≤ candAgree (P z.1) (pairs z.1) z.2))
      candCtxEnc Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_le' hAgreeMin hAgree
  have hfiltered : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a =>
        (candList (P a) (pairs a)).filter fun cs =>
          decide ((P a).agreeMin ≤ candAgree (P a) (pairs a) cs))
      input (Turing.MultiTapeTM.encList candEnc) :=
    Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput hcandList hkeep
  have hdedup : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a =>
        ((candList (P a) (pairs a)).filter fun cs =>
          decide ((P a).agreeMin ≤ candAgree (P a) (pairs a) cs)).eraseDupsBy
            (fun cs cs' => decide (cs = cs')))
      input (Turing.MultiTapeTM.encList candEnc) := by
    have hEq : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (α × List (List Bool)) × List (List Bool) => decide (z.1.2 = z.2))
        (Turing.MultiTapeTM.encProd candCtxEnc candEnc) Turing.MultiTapeTM.encBool := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.snd input candEnc).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc candEnc) |>.decide_eq'
          (Turing.MultiTapeTM.ComputableInPolyTime.snd candCtxEnc candEnc)
    exact Turing.MultiTapeTM.ComputableInPolyTime.eraseDupsByWithInput hfiltered hEq
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List (List Bool) => msgOfWords (P z.1) z.2)
      candCtxEnc Turing.MultiTapeTM.encBits := by
    have hrange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range'
      hbundleCand.msgLen
    have hdiv : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (α × List (List Bool)) × ℕ => z.2 / (P z.1.1).fieldDeg)
        (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_div'
        (Turing.MultiTapeTM.ComputableInPolyTime.snd candCtxEnc Turing.MultiTapeTM.encUnary)
        (hbundleCand.fieldDeg.comp
          (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encUnary))
    have hmod : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (α × List (List Bool)) × ℕ => z.2 % (P z.1.1).fieldDeg)
        (Turing.MultiTapeTM.encProd candCtxEnc Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_mod'
        (Turing.MultiTapeTM.ComputableInPolyTime.snd candCtxEnc Turing.MultiTapeTM.encUnary)
        (hbundleCand.fieldDeg.comp
          (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encUnary))
    have hwords :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input candEnc).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst candCtxEnc Turing.MultiTapeTM.encUnary)
    have hword := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hwords hdiv []
    have hbit := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hword hmod false
    simpa [msgOfWords] using
      (Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput hrange hbit)
  have hdecode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a =>
        (((candList (P a) (pairs a)).filter fun cs =>
          decide ((P a).agreeMin ≤ candAgree (P a) (pairs a) cs)).eraseDupsBy
          (fun cs cs' => decide (cs = cs'))).map (msgOfWords (P a)))
      input (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hdedup hmsg
  simpa [decodeList, goodCands, pairs] using hdecode

end Cslib.Kolmogorov.NW
