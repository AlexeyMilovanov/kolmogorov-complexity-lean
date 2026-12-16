/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.Code.SelfCorrection
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import KolmogorovFrontier.RandomStringsOracle.Generator.Amplification
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.Nat.Doubling
import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-!
# A code with unique local decoding: bits of the low-degree extension

A Boolean function `f` on `ℓ` bits is encoded by the bits of its multilinear extension over a
field of characteristic two with at least `ℓ + 2` elements. From a language that differs from the
code word on a small fraction of the positions, interpolation along random lines through a point
recovers the value of the extension at the point; the majority over `2 (ℓ + 2)` independent lines
is correct at all Boolean points simultaneously with probability at least `1 / 2`. The decoder
needs no advice.

The field is `GF(2 ^ w)` with `w = size (ℓ + 1)`, so that it has between `ℓ + 2` and `2 (ℓ + 1)`
elements; a position of the code is a point, written with `w` bits per coordinate, followed by the
index of a bit of a field element, written with `size w` bits.

## Main definitions

* `Cslib.Complexity.scWidth`, `Cslib.Complexity.scLength`, `Cslib.Complexity.scInverse`,
  `Cslib.Complexity.scLines`, `Cslib.Complexity.scCoins`: the parameters.
* `Cslib.Complexity.scExtension`, `Cslib.Complexity.scCode`: the low-degree extension of a truth
  table and the code.
* `Cslib.Complexity.scPosition`, `Cslib.Complexity.scSymbol`, `Cslib.Complexity.scLine`,
  `Cslib.Complexity.scDecode`: the positions of a symbol, the symbols read from an oracle,
  interpolation along a line, and the decoder.

## Main results

* `Cslib.Code.card_filter_exists_majority_lagrangeDecode_ne_le`: the majority over independent
  lines is correct at all points of a set simultaneously.
* `Cslib.Complexity.exists_nonadaptive_scDecode`: the decoder is a nonadaptive procedure.
* `Cslib.Complexity.card_scDecode_good`: on at least half of the words of directions the decoder
  computes the function at every point.
* `Cslib.Complexity.exists_selfCorrecting_code`: the code and its reconstruction procedure.
-/

@[expose] public section

namespace Cslib.Code

open Finset

open Classical in
private theorem card_filter_exists_majority_lagrangeDecode_ne_le_point
    {F : Type} [Field F] [Fintype F] {m d M : ℕ}
    (ν : Fin (d + 1) ↪ F) (hν : ∀ i, ν i ≠ 0)
    {p : (Fin m → F) → F} (hp : p ∈ reedMuller F m d) (w : (Fin m → F) → F)
    (hw : 16 * (d + 1) * (univ.filter fun y : Fin m → F => w y ≠ p y).card ≤
      Fintype.card F ^ m) (x : Fin m → F) :
    2 ^ M * (univ.filter fun v : Fin M → Fin m → F =>
      M ≤ 2 * (univ.filter fun j : Fin M => lagrangeDecode ν w x (v j) ≠ p x).card).card ≤
        (Fintype.card F ^ m) ^ M := by
  classical
  let V := Fin m → F
  let N := Fintype.card V
  let err (v : V) : Prop := lagrangeDecode ν w x v ≠ p x
  let good : Finset V := univ.filter fun v => ¬ err v
  let wrong : Finset V := univ.filter err
  have hN : N = Fintype.card F ^ m := by simp [N, V]
  have hwrong : wrong.card ≤ (d + 1) * (univ.filter fun y : V => w y ≠ p y).card := by
    simpa [wrong, err] using card_lagrangeDecode_ne_le ν hν hp w x
  have hline : 16 * wrong.card ≤ N := by
    calc
      16 * wrong.card ≤ 16 * ((d + 1) * (univ.filter fun y : V => w y ≠ p y).card) :=
        Nat.mul_le_mul_left _ hwrong
      _ = 16 * (d + 1) * (univ.filter fun y : V => w y ≠ p y).card := by ring
      _ ≤ Fintype.card F ^ m := hw
      _ = N := hN.symm
  have hpart : good.card + wrong.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) err
    have h' : wrong.card + good.card = N := by simpa [good, wrong, N] using h
    omega
  have hgood : N ≤ 2 * good.card := by omega
  have hgood_le : good.card ≤ N := Finset.card_le_univ _
  have hcompl : N - good.card = wrong.card := by omega
  have hnum : 16 * good.card * wrong.card ≤ N ^ 2 := by
    calc
      16 * good.card * wrong.card = good.card * (16 * wrong.card) := by ring
      _ ≤ N * N := Nat.mul_le_mul hgood_le hline
      _ = N ^ 2 := by ring
  by_cases hEven : Even M
  · rcases hEven with ⟨r, hr⟩
    subst M
    let bad : Finset (Fin (r + r) → V) := univ.filter fun v =>
      r + r ≤ 2 * (univ.filter fun j : Fin (r + r) => err (v j)).card
    let tail : Finset (Fin (r + r) → V) := univ.filter fun v =>
      (univ.filter fun j => v j ∈ good).card ≤ r
    have hsub : bad ⊆ tail := by
      intro v hv
      simp only [bad, tail, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hcounts : (univ.filter fun j : Fin (r + r) => v j ∈ good).card +
          (univ.filter fun j : Fin (r + r) => err (v j)).card = r + r := by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (r + r))))
          (fun j => v j ∈ good)
        simpa [err, good] using h
      omega
    have htail := Cslib.card_filter_card_filter_le_le_pow good hgood r
    rw [two_mul] at htail
    have hbad : bad.card ≤ (4 * good.card * (N - good.card)) ^ r := by
      calc
        bad.card ≤ tail.card := Finset.card_le_card hsub
        _ ≤ (4 * good.card * (N - good.card)) ^ r := by
          simpa [tail, N] using htail
    have hnumSub : 16 * good.card * (N - good.card) ≤ N ^ 2 := by
      simpa [hcompl] using hnum
    have hnumPow : (4 * good.card * (N - good.card)) ^ r * 4 ^ r ≤ (N ^ 2) ^ r := by
      calc
        (4 * good.card * (N - good.card)) ^ r * 4 ^ r =
            (16 * good.card * (N - good.card)) ^ r := by
              rw [← mul_pow]
              congr 1
              ring
        _ ≤ (N ^ 2) ^ r := Nat.pow_le_pow_left hnumSub r
    have hbound : 2 ^ (r + r) * bad.card ≤ N ^ (r + r) := by
      have hpow2 : 2 ^ (r + r) = 4 ^ r := by rw [← two_mul, pow_mul]; norm_num
      have hpowN : N ^ (r + r) = (N ^ 2) ^ r := by rw [← two_mul, pow_mul]
      calc
        2 ^ (r + r) * bad.card = 4 ^ r * bad.card := hpow2 ▸ rfl
        _ ≤ 4 ^ r * (4 * good.card * (N - good.card)) ^ r :=
          Nat.mul_le_mul_left _ hbad
        _ ≤ (N ^ 2) ^ r := by
          simpa [Nat.mul_comm] using hnumPow
        _ = N ^ (r + r) := hpowN.symm
    simpa [bad, err, N, hN, two_mul] using hbound
  · have hOdd : Odd M := (Nat.even_or_odd M).resolve_left hEven
    rcases hOdd with ⟨r, hr⟩
    subst M
    let bad : Finset (Fin (2 * r + 1) → V) := univ.filter fun v =>
      2 * r + 1 ≤ 2 * (univ.filter fun j : Fin (2 * r + 1) => err (v j)).card
    let tail : Finset (Fin (2 * r + 2) → V) := univ.filter fun v =>
      (univ.filter fun j => v j ∈ good).card ≤ r + 1
    let source : Finset (V × (Fin (2 * r + 1) → V)) := univ ×ˢ bad
    let cons (a : V) (v : Fin (2 * r + 1) → V) : Fin (2 * r + 2) → V :=
      Fin.cons (α := fun _ : Fin (2 * r + 2) => V) a v
    let extend : (V × (Fin (2 * r + 1) → V)) ↪ (Fin (2 * r + 2) → V) :=
      ⟨fun z => cons z.1 z.2, by
        intro z z'
        rcases z with ⟨a, v⟩
        rcases z' with ⟨b, v'⟩
        intro h
        have hab := congrFun h (0 : Fin (2 * r + 2))
        simp only [cons, Fin.cons_zero] at hab
        have hv : v = v' := by
          funext i
          exact congrFun h i.succ
        exact Prod.ext (by simpa using hab) hv⟩
    have hcount (a : V) (v : Fin (2 * r + 1) → V) :
        (univ.filter fun i : Fin (2 * r + 1) => err (v i)).card ≤
          (univ.filter fun j : Fin (2 * r + 2) => err (cons a v j)).card := by
      apply Finset.card_le_card_of_injOn (fun i => i.succ)
      · intro i hi
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hi' := (Finset.mem_filter.mp hi).2
        simpa [cons, Fin.cons_succ] using hi'
      · intro i hi j hj hij
        exact (Fin.succ_injective _) hij
    have hsub : source.map extend ⊆ tail := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨ab, hab, hext⟩
      subst z
      rcases ab with ⟨a, v⟩
      rcases Finset.mem_product.mp hab with ⟨_, hv⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]
      change (univ.filter fun j : Fin (2 * r + 2) => cons a v j ∈ good).card ≤ r + 1
      have hbadOld : r + 1 ≤ (univ.filter fun i : Fin (2 * r + 1) => err (v i)).card := by
        omega
      have hbadNew := hbadOld.trans (hcount a v)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin (2 * r + 2))))
        (fun j => err (cons a v j))
      have htotal : (univ.filter fun j : Fin (2 * r + 2) => cons a v j ∈ good).card +
          (univ.filter fun j : Fin (2 * r + 2) => err (cons a v j)).card = 2 * r + 2 := by
        have h' : (univ.filter fun j : Fin (2 * r + 2) => err (cons a v j)).card +
            (univ.filter fun j : Fin (2 * r + 2) => cons a v j ∈ good).card = 2 * r + 2 := by
          simpa [err, good] using hsplit
        omega
      omega
    have htail := Cslib.card_filter_card_filter_le_le_pow good hgood (r + 1)
    have hbadN : N * bad.card ≤ (4 * good.card * (N - good.card)) ^ (r + 1) := by
      calc
        N * bad.card = source.card := by simp [source, N, Finset.card_product]
        _ = (source.map extend).card := (Finset.card_map extend).symm
        _ ≤ tail.card := Finset.card_le_card hsub
        _ ≤ (4 * good.card * (N - good.card)) ^ (r + 1) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega] at htail
          simpa [tail, N] using htail
    have hnumSub : 16 * good.card * (N - good.card) ≤ N ^ 2 := by
      simpa [hcompl] using hnum
    have hstrong : 2 ^ (2 * (r + 1)) * (N * bad.card) ≤ N ^ (2 * (r + 1)) := by
      calc
        2 ^ (2 * (r + 1)) * (N * bad.card) ≤
            2 ^ (2 * (r + 1)) * (4 * good.card * (N - good.card)) ^ (r + 1) :=
          Nat.mul_le_mul_left _ hbadN
        _ = (16 * good.card * (N - good.card)) ^ (r + 1) := by
          rw [pow_mul, show 2 ^ 2 = 4 by norm_num, ← mul_pow]
          congr 1
          ring
        _ ≤ (N ^ 2) ^ (r + 1) := Nat.pow_le_pow_left hnumSub (r + 1)
        _ = N ^ (2 * (r + 1)) := by rw [pow_mul]
    have hmul : N * (2 ^ (2 * r + 2) * bad.card) ≤ N * N ^ (2 * r + 1) := by
      calc
        N * (2 ^ (2 * r + 2) * bad.card) =
            N * (2 ^ (2 * (r + 1)) * bad.card) := by
          rw [show 2 * r + 2 = 2 * (r + 1) by omega]
        _ = 2 ^ (2 * (r + 1)) * (N * bad.card) := by ring
        _ ≤ N ^ (2 * (r + 1)) := hstrong
        _ = N * N ^ (2 * r + 1) := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.pow_succ]
          ring
    have hNpos : 0 < N := by rw [hN]; positivity
    have hcancel := Nat.le_of_mul_le_mul_left hmul hNpos
    have hpow : 2 ^ (2 * r + 1) ≤ 2 ^ (2 * r + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hbound : 2 ^ (2 * r + 1) * bad.card ≤ N ^ (2 * r + 1) :=
      (Nat.mul_le_mul_right bad.card hpow).trans hcancel
    simpa [bad, err, N, hN, two_mul] using hbound

open Classical in
/-- Node 4.8 (tail bound and union bound). Let `p` be a polynomial function of total degree at
most `d` in `m` variables over a finite field, `ν` a family of `d + 1` distinct nonzero nodes,
and `w` a word that differs from `p` on at most a `1 / (16 (d + 1))` fraction of the points. For
a set `X` of at most `2 ^ (M - 1)` points, on at least half of the tuples of `M` directions the
interpolation along the lines through `x` gives the value `p x` on more than half of the
directions, for all `x ∈ X` simultaneously. -/
theorem card_filter_exists_majority_lagrangeDecode_ne_le {F : Type} [Field F] [Fintype F]
    {m d M : ℕ} (ν : Fin (d + 1) ↪ F) (hν : ∀ i, ν i ≠ 0)
    {p : (Fin m → F) → F} (hp : p ∈ reedMuller F m d) (w : (Fin m → F) → F)
    (hw : 16 * (d + 1) * (univ.filter fun y : Fin m → F => w y ≠ p y).card ≤
      Fintype.card F ^ m)
    (X : Finset (Fin m → F)) (hX : 2 * X.card ≤ 2 ^ M) :
    2 * (univ.filter fun v : Fin M → Fin m → F =>
        ∃ x ∈ X, M ≤ 2 * (univ.filter fun j : Fin M =>
          lagrangeDecode ν w x (v j) ≠ p x).card).card ≤
      (Fintype.card F ^ m) ^ M := by
  classical
  let V := Fin m → F
  let N := Fintype.card F ^ m
  let bad (x : V) : Finset (Fin M → V) := univ.filter fun v =>
    M ≤ 2 * (univ.filter fun j : Fin M => lagrangeDecode ν w x (v j) ≠ p x).card
  let badAll : Finset (Fin M → V) := univ.filter fun v => ∃ x ∈ X,
    M ≤ 2 * (univ.filter fun j : Fin M => lagrangeDecode ν w x (v j) ≠ p x).card
  have hcover : badAll ⊆ X.biUnion bad := by
    intro v hv
    simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨x, hx, hbad⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  have hUnion : badAll.card ≤ ∑ x ∈ X, (bad x).card := by
    calc
      badAll.card ≤ (X.biUnion bad).card := Finset.card_le_card hcover
      _ ≤ ∑ x ∈ X, (bad x).card := Finset.card_biUnion_le
  have hsum : 2 ^ M * badAll.card ≤ X.card * N ^ M := by
    calc
      2 ^ M * badAll.card ≤ 2 ^ M * (∑ x ∈ X, (bad x).card) :=
        Nat.mul_le_mul_left _ hUnion
      _ = ∑ x ∈ X, 2 ^ M * (bad x).card := by rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ X, N ^ M := by
        apply Finset.sum_le_sum
        intro x hx
        exact card_filter_exists_majority_lagrangeDecode_ne_le_point ν hν hp w hw x
      _ = X.card * N ^ M := by simp [Finset.sum_const]
  have hmul : 2 ^ M * (2 * badAll.card) ≤ 2 ^ M * N ^ M := by
    calc
      2 ^ M * (2 * badAll.card) = 2 * (2 ^ M * badAll.card) := by ring
      _ ≤ 2 * (X.card * N ^ M) := Nat.mul_le_mul_left 2 hsum
      _ = (2 * X.card) * N ^ M := by ring
      _ ≤ 2 ^ M * N ^ M := Nat.mul_le_mul_right (N ^ M) hX
  have hfinal : 2 * badAll.card ≤ N ^ M :=
    Nat.le_of_mul_le_mul_left hmul (by positivity)
  simpa [badAll, N, V] using hfinal

end Cslib.Code

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean

/-! ### The parameters -/

/-- The width `w = size (ℓ + 1)` of the field elements of the code of a function on `ℓ` bits. -/
def scWidth (ℓ : ℕ) : ℕ :=
  (ℓ + 1).size

/-- The number of bits of a position of the code: `ℓ` field elements of `w` bits and the index of
a bit of a field element, written with `size w` bits. -/
def scLength (ℓ : ℕ) : ℕ :=
  ℓ * scWidth ℓ + (scWidth ℓ).size

/-- The inverse distance of the code, `16 (ℓ + 1) 2 ^ size w`: a fraction `1 / scInverse ℓ` of
wrong positions spoils at most a `1 / (16 (ℓ + 1))` fraction of the points. -/
def scInverse (ℓ : ℕ) : ℕ :=
  16 * (ℓ + 1) * 2 ^ (scWidth ℓ).size

/-- The number `2 (ℓ + 2)` of lines of the decoder. -/
def scLines (ℓ : ℕ) : ℕ :=
  2 * (ℓ + 2)

/-- The number of random bits of the decoder: a direction of `ℓ` field elements per line. -/
def scCoins (ℓ : ℕ) : ℕ :=
  scLines ℓ * (ℓ * scWidth ℓ)

/-- The field `GF(2 ^ w)` of the code has at least `ℓ + 2` and at most `2 (ℓ + 1)` elements. -/
theorem scWidth_spec (ℓ : ℕ) :
    0 < scWidth ℓ ∧ ℓ + 2 ≤ 2 ^ scWidth ℓ ∧ 2 ^ scWidth ℓ ≤ 2 * (ℓ + 1) := by
  change 0 < (ℓ + 1).size ∧ ℓ + 2 ≤ 2 ^ (ℓ + 1).size ∧
    2 ^ (ℓ + 1).size ≤ 2 * (ℓ + 1)
  have hpos : 0 < ℓ + 1 := by omega
  refine ⟨Nat.size_pos.mpr hpos, ?_, ?_⟩
  · have hlt := Nat.lt_size_self (ℓ + 1)
    omega
  · obtain ⟨s, hs⟩ : ∃ s, (ℓ + 1).size = s + 1 := by
      exact ⟨(ℓ + 1).size - 1, by have := Nat.size_pos.mpr hpos; omega⟩
    have hhalf : 2 ^ s ≤ ℓ + 1 := Nat.lt_size.mp (by omega)
    rw [hs, pow_succ]
    calc
      2 ^ s * 2 ≤ (ℓ + 1) * 2 := Nat.mul_le_mul_right 2 hhalf
      _ = 2 * (ℓ + 1) := by ring

/-- The length of the positions, the inverse distance and the number of random bits are
computable in polynomial time, in unary. -/
theorem computableInPolyTime_sc_parameters :
    ComputableInPolyTime scLength encUnary encUnary ∧
      ComputableInPolyTime scInverse encUnary encUnary ∧
      ComputableInPolyTime scCoins encUnary encUnary := by
  have hℓ : ComputableInPolyTime (fun ℓ : ℕ => ℓ) encUnary encUnary :=
    ComputableInPolyTime.id'
  have hℓ1 : ComputableInPolyTime (fun ℓ : ℕ => ℓ + 1) encUnary encUnary :=
    hℓ.unary_add' (ComputableInPolyTime.const 1)
  have hw : ComputableInPolyTime scWidth encUnary encUnary := by
    change ComputableInPolyTime (fun ℓ : ℕ => (ℓ + 1).size) encUnary encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hℓ1)
  have hws : ComputableInPolyTime (fun ℓ : ℕ => (scWidth ℓ).size) encUnary encUnary := by
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hw)
  have hLength : ComputableInPolyTime scLength encUnary encUnary := by
    change ComputableInPolyTime (fun ℓ : ℕ => ℓ * scWidth ℓ + (scWidth ℓ).size)
      encUnary encUnary
    exact (hℓ.unary_mul' hw).unary_add' hws
  have hPowBinary : ComputableInPolyTime (fun ℓ : ℕ => 2 ^ (scWidth ℓ).size)
      encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hws
  have hPowBound : ComputableInPolyTime (fun ℓ : ℕ => 2 * scWidth ℓ + 1)
      encUnary encUnary :=
    (ComputableInPolyTime.const 2).unary_mul' hw |>.unary_add'
      (ComputableInPolyTime.const 1)
  have hPow : ComputableInPolyTime (fun ℓ : ℕ => 2 ^ (scWidth ℓ).size)
      encUnary encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hPowBinary hPowBound fun ℓ =>
      Nat.two_pow_size_le (scWidth ℓ)
  have hInverse : ComputableInPolyTime scInverse encUnary encUnary := by
    change ComputableInPolyTime
      (fun ℓ : ℕ => 16 * (ℓ + 1) * 2 ^ (scWidth ℓ).size) encUnary encUnary
    exact ((ComputableInPolyTime.const 16).unary_mul' hℓ1).unary_mul' hPow
  have hℓ2 : ComputableInPolyTime (fun ℓ : ℕ => ℓ + 2) encUnary encUnary :=
    hℓ1.unary_add' (ComputableInPolyTime.const 1)
  have hLines : ComputableInPolyTime scLines encUnary encUnary := by
    change ComputableInPolyTime (fun ℓ : ℕ => 2 * (ℓ + 2)) encUnary encUnary
    exact (ComputableInPolyTime.const 2).unary_mul' hℓ2
  have hDirection : ComputableInPolyTime
      (fun ℓ : ℕ => ℓ * scWidth ℓ) encUnary encUnary :=
    hℓ.unary_mul' hw
  have hCoins : ComputableInPolyTime scCoins encUnary encUnary := by
    change ComputableInPolyTime (fun ℓ : ℕ => scLines ℓ * (ℓ * scWidth ℓ))
      encUnary encUnary
    exact hLines.unary_mul' hDirection
  exact ⟨hLength, hInverse, hCoins⟩

/-- The length of the positions and the inverse distance are computable. -/
theorem computable_sc_parameters : Computable scLength ∧ Computable scInverse := by
  have hWidth : Computable scWidth := by
    change Computable (fun ℓ : ℕ => Nat.size (ℓ + 1))
    exact (Nat.primrec_size.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))).to_comp
  have hWidthSize : Computable (fun ℓ : ℕ => (scWidth ℓ).size) :=
    Nat.primrec_size.to_comp.comp hWidth
  have hLength : Computable (fun ℓ : ℕ =>
      ℓ * scWidth ℓ + (scWidth ℓ).size) :=
    Computable₂.comp Primrec.nat_add.to_comp
      (Computable₂.comp Primrec.nat_mul.to_comp Computable.id hWidth) hWidthSize
  have hPow : Computable (fun p : ℕ × ℕ => p.1 ^ p.2) :=
    (Primrec₂.uncurry.mp (Primrec₂.unpaired'.1 Nat.Primrec.pow)).to_comp
  have hTwoPow : Computable (fun ℓ : ℕ => 2 ^ (scWidth ℓ).size) :=
    hPow.comp ((Computable.const 2).pair hWidthSize)
  have hInverse : Computable (fun ℓ : ℕ => 16 * (ℓ + 1) * 2 ^ (scWidth ℓ).size) :=
    Computable₂.comp Primrec.nat_mul.to_comp
      (Computable₂.comp Primrec.nat_mul.to_comp (Computable.const 16)
        (Computable₂.comp Primrec.nat_add.to_comp Computable.id (Computable.const 1)))
      hTwoPow
  exact ⟨hLength.of_eq (fun _ => rfl), hInverse.of_eq (fun _ => rfl)⟩

/-! ### The code -/

/-- The low-degree extension of a truth table `T` of a function on `ℓ` bits over a ring: the
multilinear extension of the function whose value at `x` is the entry of `T` at the number of `x`
(least significant bit first), read as `0` or `1`. -/
noncomputable def scExtension (F : Type) [CommRing F] (ℓ : ℕ) (T : List Bool) :
    MvPolynomial (Fin ℓ) F :=
  BitString.multilinearExtension fun x : BitString ℓ =>
    BitString.bitVal F (T.getD (BitString.equivFin ℓ x) false)

/-- The code word of a truth table `T` of a function on `ℓ` bits at a position `u`: the bit `i`
of the value of the low-degree extension of `T` over `GF(2 ^ w)` at the point whose coordinates
are read from the first `ℓ w` bits of `u`, where `i` is the number written by the next `size w`
bits of `u`; the bit is `false` if `i ≥ w`. -/
noncomputable def scCode (z : ℕ × List Bool × List Bool) : Bool :=
  let (ℓ, T, u) := z
  if hw : scWidth ℓ = 0 then false else
    if hi : (BitString.equivFin (scWidth ℓ).size
        fun j => u.getD (ℓ * scWidth ℓ + j.val) false : ℕ) < scWidth ℓ then
      BinaryField.equivBits hw (MvPolynomial.eval
        (fun j : Fin ℓ => (BinaryField.equivBits hw).symm
          fun b => u.getD (j.val * scWidth ℓ + b.val) false)
        (scExtension (BinaryField (scWidth ℓ)) ℓ T)) ⟨_, hi⟩
    else false

/-- Coordinate-level evaluator for `scCode`, using the explicit multiplication table of the binary
field and the list-based multilinear-extension evaluator. -/
private def scCodeLdeValue (z : ℕ × List Bool × List Bool) : Bool :=
  if _ : scWidth z.1 = 0 then false else
    let w := scWidth z.1
    let i := Nat.ofBits (fun j : Fin w.size => z.2.2.getD (z.1 * w + j.val) false)
    if _ : i < w then
      (Cslib.HardnessEncoding.ldeVal (BinaryField.fieldTable w) w 1 z.1
        [[false], [true]]
        (((List.range z.2.1.length).filter fun k =>
          k < 2 ^ z.1 ∧ z.2.1.getD k false).map fun k =>
          List.ofFn fun j : Fin z.1 => k.testBit j.val)
        (List.ofFn fun j : Fin z.1 =>
          List.ofFn fun b : Fin w => z.2.2.getD (j.val * w + b.val) false)).getD i false
    else false

/-- Arguments supplied to the list-based low-degree extension evaluator. -/
private abbrev scCodeLdeArgs :=
  List (List (List Bool)) × ℕ × ℕ × ℕ × List (List Bool) × List (List Bool) ×
    List (List Bool)

/-- Product encoding for the explicit low-degree extension arguments. -/
private abbrev encScCodeLdeArgs :=
  Cslib.Encoding.encProd BinaryField.encTable
    (encProd encUnary (encProd encUnary (encProd encUnary
      (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))))

/-- `HardnessEncoding.ldeVal` has a uniform polynomial-time coordinate evaluator when its
multiplication table, widths, Boolean point list and evaluation coordinates are supplied
explicitly. -/
private theorem computableInPolyTime_ldeVal_scCodeArgs :
    ComputableInPolyTime
      (fun p : scCodeLdeArgs => Cslib.HardnessEncoding.ldeVal p.1 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      encScCodeLdeArgs encBits := by
  apply Cslib.HardnessEncoding.computableInPolyTime_ldeVal'
  all_goals fun_prop

set_option maxHeartbeats 1600000 in
-- The nested product encoding is normalized against the generic evaluator's full argument type.
/-- The function `scCodeLdeValue` is computable: it feeds the field table, truth-table points,
coordinate lists and bit-index guards to the generic evaluator `HardnessEncoding.ldeVal`. -/
private theorem computable_scCodeLdeValue : Computable scCodeLdeValue := by
  let encInput := encProd encUnary (encProd encBits encBits)
  have hEncInput : Computable encInput :=
    computable_encProd computable_encUnary
      (computable_encProd Computable.id Computable.id)
  have hUnaryId : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary :=
    ComputableInPolyTime.id'
  have hUnarySucc : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
    hUnaryId.unary_add' (ComputableInPolyTime.const 1)
  have hWidthUnary : ComputableInPolyTime scWidth encUnary encUnary := by
    change ComputableInPolyTime (fun n : ℕ => (n + 1).size) encUnary encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hUnarySucc)
  have hEll : ComputableInPolyTime (fun z : ℕ × List Bool × List Bool => z.1)
      encInput encUnary :=
    ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have hWidth : ComputableInPolyTime (fun z : ℕ × List Bool × List Bool => scWidth z.1)
      encInput encUnary := hWidthUnary.comp hEll
  have hTail : ComputableInPolyTime (fun z : ℕ × List Bool × List Bool => z.2)
      encInput (encProd encBits encBits) :=
    ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hTableInput : ComputableInPolyTime (fun z : ℕ × List Bool × List Bool => z.2.1)
      encInput encBits := (ComputableInPolyTime.fst encBits encBits).comp hTail
  have hWord : ComputableInPolyTime (fun z : ℕ × List Bool × List Bool => z.2.2)
      encInput encBits := (ComputableInPolyTime.snd encBits encBits).comp hTail
  have hWidthBinary : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => scWidth z.1) encInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp hWidth
  have hBound : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => 4 * (z.1 + 1)) encInput encUnary := by
    exact (ComputableInPolyTime.const 4).unary_mul'
      (hEll.unary_add' (ComputableInPolyTime.const 1))
  have hFieldTable : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => Cslib.BinaryField.fieldTable (scWidth z.1))
      encInput Cslib.BinaryField.encTable := by
    apply Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_fieldTable_bounded
    · exact hWidth
    · exact hBound
    · intro z
      calc
        2 ^ (scWidth z.1 + 1) = 2 * 2 ^ scWidth z.1 := by
          rw [pow_succ]
          ring
        _ ≤ 2 * (2 * (z.1 + 1)) := Nat.mul_le_mul_left 2 (scWidth_spec z.1).2.2
        _ = 4 * (z.1 + 1) := by ring
  have hTableLength : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => z.2.1.length) encInput encUnary := by
    fun_prop
  have hRange : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => List.range z.2.1.length)
      encInput (encList encNat) := ComputableInPolyTime.range_binary.comp hTableLength
  let encPointTest := encProd encInput encNat
  have hPointEll : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => q.1.1)
      encPointTest encUnary := by fun_prop
  have hPointIndex : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => q.2)
      encPointTest encNat := ComputableInPolyTime.snd encInput encNat
  have hPointTable : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => q.1.2.1)
      encPointTest encBits := by fun_prop
  have hPointTableLength : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => q.1.2.1.length)
      encPointTest encUnary := by fun_prop
  have hPointIndexClipped : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => min q.1.2.1.length q.2)
      encPointTest encUnary :=
    ComputableInPolyTime.binary_min_unary' hPointTableLength hPointIndex
  have hPointGet : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        q.1.2.1.getD (min q.1.2.1.length q.2) false)
      encPointTest encBool :=
    ComputableInPolyTime.bitsGetDWithInput hPointTable hPointIndexClipped false
  have hPointGetTrue : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        decide (q.1.2.1.getD (min q.1.2.1.length q.2) false = true)) encPointTest encBool := by
    convert hPointGet using 1
    funext q
    simp
  have hPointBound : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => 2 ^ q.1.1)
      encPointTest encNat :=
    ComputableInPolyTime.binary_two_pow.comp hPointEll
  have hPointLt : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => decide (q.2 < 2 ^ q.1.1))
      encPointTest encBool :=
    ComputableInPolyTime.binary_lt' hPointIndex hPointBound
  have hPointTestClipped : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        decide (q.2 < 2 ^ q.1.1 ∧
          q.1.2.1.getD (min q.1.2.1.length q.2) false))
      encPointTest encBool :=
    ComputableInPolyTime.decide_and hPointLt hPointGetTrue
  have hPointTest : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ =>
        decide (q.2 < 2 ^ q.1.1 ∧ q.1.2.1.getD q.2 false))
      encPointTest encBool := by
    convert hPointTestClipped using 1
    funext q
    change (decide (q.2 < 2 ^ q.1.1) && q.1.2.1.getD q.2 false) =
      (decide (q.2 < 2 ^ q.1.1) &&
        q.1.2.1.getD (min q.1.2.1.length q.2) false)
    exact congrArg (fun b => decide (q.2 < 2 ^ q.1.1) && b) <| by
      have hget (l : List Bool) (k : ℕ) :
          l.getD k false = l.getD (min l.length k) false := by
        by_cases hk : k < l.length
        · rw [Nat.min_eq_right (Nat.le_of_lt hk)]
        · simp [List.getD_eq_getElem?_getD, hk,
            Nat.min_eq_left (Nat.le_of_not_gt hk)]
      exact hget q.1.2.1 q.2
  have hFiltered : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool =>
        (List.range z.2.1.length).filter fun k => k < 2 ^ z.1 ∧ z.2.1.getD k false)
      encInput (encList encNat) :=
    ComputableInPolyTime.filterWithInput hRange hPointTest
  have hPointWord : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.ofFn fun j : Fin p.1 => p.2.testBit j.val)
      (encProd encUnary encNat) encBits := by
    convert ComputableInPolyTime.bitsLow
      (ComputableInPolyTime.fst encUnary encNat)
      (ComputableInPolyTime.snd encUnary encNat) using 1
    funext p
    exact (Cslib.BitString.lowBits_eq_ofFn p.1 p.2).symm
  let points (z : ℕ × List Bool × List Bool) : List (List Bool) :=
    (List.range z.2.1.length).filter
      (fun k => k < 2 ^ z.1 ∧ z.2.1.getD k false) |>.map
        (fun k => List.ofFn fun j : Fin z.1 => k.testBit j.val)
  have hPoints : ComputableInPolyTime points encInput (encList encBits) := by
    dsimp [points]
    exact ComputableInPolyTime.mapWith hPointWord hEll hFiltered
  have hCoordinatesSource : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool =>
        Cslib.BitString.listRows z.1 (scWidth z.1) z.2.2)
      encInput (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hEll hWidth hWord
  let coordinates (z : ℕ × List Bool × List Bool) : List (List Bool) :=
    List.ofFn fun j : Fin z.1 =>
      List.ofFn fun b : Fin (scWidth z.1) =>
        z.2.2.getD (j.val * scWidth z.1 + b.val) false
  have hCoordinates : ComputableInPolyTime coordinates encInput (encList encBits) := by
    dsimp [coordinates]
    convert hCoordinatesSource using 1
    funext z
    apply List.ext_getElem (by simp [Cslib.BitString.listRows])
    intro j hj hj'
    simp only [List.getElem_ofFn]
    simp only [Cslib.BitString.listRows, List.getElem_map, List.getElem_range]
    apply List.ext_getElem (by simp [Cslib.BitString.listRow])
    intro b hb hb'
    have hbwidth : b < scWidth z.1 := by simpa using hb
    rw [List.getElem_ofFn]
    rw [Cslib.BitString.getElem_listRow (width := scWidth z.1) (row := j) hbwidth]
  have hOffset : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => z.1 * scWidth z.1) encInput encUnary :=
    ComputableInPolyTime.unary_mul' hEll hWidth
  have hWidthSize : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => (scWidth z.1).size) encInput encUnary :=
    ComputableInPolyTime.binary_size.comp hWidthBinary
  let indexBits (z : ℕ × List Bool × List Bool) : List Bool :=
    Cslib.BitString.listRow (scWidth z.1).size 0 (z.2.2.drop (z.1 * scWidth z.1))
  have hIndexBits : ComputableInPolyTime indexBits encInput encBits := by
    dsimp [indexBits]
    exact ComputableInPolyTime.bitsRowWithInput hWidthSize
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.bitsDropWithInput hWord hOffset)
  have hIndexBitsEq (z : ℕ × List Bool × List Bool) :
      indexBits z = List.ofFn (fun j : Fin (scWidth z.1).size =>
        z.2.2.getD (z.1 * scWidth z.1 + j.val) false) := by
    apply List.ext_getElem (by simp [indexBits])
    intro j hj hj'
    have hjwidth : j < (scWidth z.1).size := by simpa [indexBits] using hj
    rw [List.getElem_ofFn]
    dsimp [indexBits]
    rw [Cslib.BitString.getElem_listRow (width := (scWidth z.1).size)
      (row := 0) hjwidth]
    simp [List.getD_eq_getElem?_getD]
  let index (z : ℕ × List Bool × List Bool) : ℕ :=
    Nat.ofBits (fun j : Fin (scWidth z.1).size =>
      z.2.2.getD (z.1 * scWidth z.1 + j.val) false)
  have hIndexEq (z : ℕ × List Bool × List Bool) :
      index z = Cslib.BitString.binaryValue (indexBits z).reverse := by
    dsimp [index]
    calc
      Nat.ofBits (fun j : Fin (scWidth z.1).size =>
          z.2.2.getD (z.1 * scWidth z.1 + j.val) false) =
        (Cslib.BitString.equivFin (scWidth z.1).size
          (fun j : Fin (scWidth z.1).size =>
            z.2.2.getD (z.1 * scWidth z.1 + j.val) false) : ℕ) := by
          symm
          exact Cslib.BitString.val_equivFin_eq_ofBits _
      _ = Cslib.BitString.binaryValue
          (List.ofFn (fun j : Fin (scWidth z.1).size =>
            z.2.2.getD (z.1 * scWidth z.1 + j.val) false)).reverse :=
        (Cslib.BitString.binaryValue_reverse_ofFn _).symm
      _ = Cslib.BitString.binaryValue (indexBits z).reverse := by
        rw [← hIndexBitsEq z]
  have hIndexValue : ComputableInPolyTime index encInput encNat := by
    convert ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsReverse.comp hIndexBits) using 1
    funext z
    exact hIndexEq z
  have hIndexLt : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => decide (index z < scWidth z.1))
      encInput encBool :=
    ComputableInPolyTime.binary_lt' hIndexValue hWidthBinary
  have hIndexClipped : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => min (scWidth z.1) (index z))
      encInput encUnary :=
    ComputableInPolyTime.binary_min_unary' hWidth hIndexValue
  let ldeArguments (z : ℕ × List Bool × List Bool) : scCodeLdeArgs :=
    (Cslib.BinaryField.fieldTable (scWidth z.1), scWidth z.1, 1, z.1, [[false], [true]],
      points z, coordinates z)
  have hLdeArguments : ComputableInPolyTime ldeArguments encInput encScCodeLdeArgs := by
    dsimp [ldeArguments]
    exact hFieldTable.prod <|
      hWidth.prod <|
        (ComputableInPolyTime.const 1).prod <|
          hEll.prod <|
            (ComputableInPolyTime.const [[false], [true]]).prod
              (hPoints.prod hCoordinates)
  let ldeValue (z : ℕ × List Bool × List Bool) : List Bool :=
    Cslib.HardnessEncoding.ldeVal (ldeArguments z).1 (ldeArguments z).2.1
      (ldeArguments z).2.2.1 (ldeArguments z).2.2.2.1
      (ldeArguments z).2.2.2.2.1 (ldeArguments z).2.2.2.2.2.1
      (ldeArguments z).2.2.2.2.2.2
  have hLdeValue : ComputableInPolyTime ldeValue encInput encBits := by
    simpa only [Function.comp_def, ldeValue] using
      computableInPolyTime_ldeVal_scCodeArgs.comp hLdeArguments
  have hIndexedValue : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool => (ldeValue z).getD (min (scWidth z.1) (index z)) false)
      encInput encBool :=
    ComputableInPolyTime.bitsGetDWithInput hLdeValue hIndexClipped false
  have hBranch : ComputableInPolyTime
      (fun z : ℕ × List Bool × List Bool =>
        if index z < scWidth z.1 then
          (ldeValue z).getD (min (scWidth z.1) (index z)) false else false)
      encInput encBool := hIndexLt.ite_decide hIndexedValue (ComputableInPolyTime.const false)
  have hResult : Computable
      (fun z : ℕ × List Bool × List Bool =>
        if index z < scWidth z.1 then
          (ldeValue z).getD (min (scWidth z.1) (index z)) false else false) :=
    hBranch.isComputable.computable_bool hEncInput
  have hResultEq : scCodeLdeValue = fun z : ℕ × List Bool × List Bool =>
      if index z < scWidth z.1 then
        (ldeValue z).getD (min (scWidth z.1) (index z)) false else false := by
    funext z
    unfold scCodeLdeValue
    have hwidth : scWidth z.1 ≠ 0 := Nat.ne_of_gt (scWidth_spec z.1).1
    simp only [dite_eq_right hwidth]
    dsimp [index, ldeValue, ldeArguments, points, coordinates]
    by_cases hi : Nat.ofBits (fun j : Fin (scWidth z.1).size =>
        z.2.2.getD (z.1 * scWidth z.1 + j.val) false) < scWidth z.1
    · have hmin : min (scWidth z.1)
          (Nat.ofBits (fun j : Fin (scWidth z.1).size =>
            z.2.2.getD (z.1 * scWidth z.1 + j.val) false)) =
          Nat.ofBits (fun j : Fin (scWidth z.1).size =>
            z.2.2.getD (z.1 * scWidth z.1 + j.val) false) :=
        Nat.min_eq_right (Nat.le_of_lt hi)
      simp only [ite_eq_left hi, hmin]
    · simp only [ite_eq_right hi]
  rw [hResultEq]
  exact hResult

section LdeValueLemmas

open Cslib.BitString

private theorem ofFn_testBit_eq_ofFn_equivFin_symm (ℓ k : ℕ) (hk : k < 2 ^ ℓ) :
    (List.ofFn fun j : Fin ℓ => k.testBit j.val) = List.ofFn ((equivFin ℓ).symm ⟨k, hk⟩) := by
  congr 1
  funext j
  simp

private theorem lsbValue_ofFn_testBit (ℓ k : ℕ) (hk : k < 2 ^ ℓ) :
    lsbValue (List.ofFn fun j : Fin ℓ => k.testBit j.val) = k := by
  rw [ofFn_testBit_eq_ofFn_equivFin_symm ℓ k hk, lsbValue_ofFn]
  simp

private theorem perm_map_ofFn_testBit_filter_enumList (T : List Bool) (ℓ : ℕ) :
    List.Perm
      (((List.range T.length).filter fun k => k < 2 ^ ℓ ∧ T.getD k false).map fun k =>
          List.ofFn fun j : Fin ℓ => k.testBit j.val)
      ((enumList (ℓ * 1)).filter fun z => T.getD (lsbValue (z.take (ℓ * 1))) false) := by
  classical
  have h1 : ℓ * 1 = ℓ := Nat.mul_one ℓ
  rw [h1]
  apply List.perm_of_nodup_nodup_toFinset_eq
  · refine List.Nodup.map_on ?_ (List.Nodup.filter _ List.nodup_range)
    intro k hk k' hk' h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk hk'
    have := congrArg (fun l : List Bool => lsbValue l) h
    simpa only [lsbValue_ofFn_testBit ℓ k hk.2.1,
      lsbValue_ofFn_testBit ℓ k' hk'.2.1] using this
  · exact (nodup_enumList ℓ).filter _
  · ext z
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      enumList_eq_map_ofFn, mem_enum]
    constructor
    · rintro ⟨k, ⟨hkT, hk2, hkg⟩, rfl⟩
      refine ⟨⟨(equivFin ℓ).symm ⟨k, hk2⟩, trivial,
        (ofFn_testBit_eq_ofFn_equivFin_symm ℓ k hk2).symm⟩, ?_⟩
      rw [List.take_of_length_le (by simp), lsbValue_ofFn_testBit ℓ k hk2]
      exact hkg
    · rintro ⟨⟨a, -, rfl⟩, h⟩
      rw [List.take_of_length_le (by simp), lsbValue_ofFn] at h
      have hlt : (equivFin ℓ a : ℕ) < 2 ^ ℓ := (equivFin ℓ a).isLt
      refine ⟨equivFin ℓ a, ⟨?_, hlt, h⟩, ?_⟩
      · by_contra hge
        rw [List.getD_eq_default _ _ (by omega)] at h
        simp at h
      · rw [ofFn_testBit_eq_ofFn_equivFin_symm ℓ _ hlt]
        simp

private theorem eval_lagrangeBasis_embed_bitString_one {w : ℕ} (hw : w ≠ 0)
    (hbw : 1 ≤ w) (v : BitString 1) (t : BinaryField w) :
    (Lagrange.basis Finset.univ (BinaryField.embed hw hbw) v).eval t =
      if v 0 then t else 1 - t := by
  classical
  have e0 : BinaryField.embed hw hbw (fun _ => false) = 0 := by
    rw [BinaryField.embed_apply]
    have : (fun j : Fin w => if h : (j : ℕ) < 1 then (fun _ : Fin 1 => false) ⟨j, h⟩ else false)
        = fun _ => false := by
      funext j; split_ifs <;> rfl
    rw [this]; exact map_zero _
  have e1 : BinaryField.embed hw hbw (fun _ => true) = 1 := by
    rw [BinaryField.embed_apply, ← BinaryField.fieldOfBits_one hw, BinaryField.fieldOfBits_basis]
    congr 1
    funext j
    rcases j with ⟨j, hj⟩
    rcases j with _ | j <;> simp
  obtain ⟨b, rfl⟩ : ∃ b : Bool, v = fun _ => b :=
    ⟨v 0, funext fun i => by fin_cases i; rfl⟩
  rw [Lagrange.eval_basis]
  cases b
  · have : (Finset.univ : Finset (BitString 1)).erase (fun _ => false) = {fun _ => true} := by
      decide
    rw [this, Finset.prod_singleton, e0, e1]
    simp [div_neg, neg_sub]
  · have : (Finset.univ : Finset (BitString 1)).erase (fun _ => true) = {fun _ => false} := by
      decide
    rw [this, Finset.prod_singleton, e0, e1]
    simp

private theorem truthTableExtension_slice_eq_eval_scExtension {w : ℕ} (hw : w ≠ 0)
    (hbw : 1 ≤ w) (ℓ : ℕ) (T : List Bool) (x : Fin ℓ → BinaryField w) :
    Cslib.Circuits.Boolean.truthTableExtension (BinaryField.embed hw hbw)
        (Language.slice ({l | T.getD (lsbValue l) false = true} : Language Bool) (ℓ * 1)) x =
      MvPolynomial.eval x (scExtension (BinaryField w) ℓ T) := by
  classical
  rw [Cslib.Circuits.Boolean.truthTableExtension, Cslib.Code.lowDegreeExtension, scExtension,
    eval_multilinearExtension_eq_sum]
  let e1 : (Fin ℓ → BitString 1) ≃ BitString ℓ :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
  refine Fintype.sum_equiv e1 _ _ fun u => ?_
  have hlist : List.ofFn (BitString.blocksEquiv.symm u : BitString (ℓ * 1)) =
      List.ofFn (e1 u) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp only [List.getElem_ofFn]
    simp only [BitString.blocksEquiv, Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply]
    exact congr (congrArg u (Fin.ext (by simp [Fin.divNat]))) (Subsingleton.elim _ _)
  have hslice : (Language.slice ({l | T.getD (lsbValue l) false = true} : Language Bool) (ℓ * 1)
      (BitString.blocksEquiv.symm u)) = T.getD (equivFin ℓ (e1 u)) false := by
    rw [Bool.eq_iff_iff]
    refine Language.slice_eq_true_iff.trans ?_
    rw [hlist]
    change T.getD (lsbValue (List.ofFn (e1 u))) false = true ↔ _
    rw [lsbValue_ofFn]
  rw [hslice, eval_indicatorPoly_apply]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
  rw [eval_lagrangeBasis_embed_bitString_one hw hbw]
  rfl

/-- Decoding the coordinate evaluator's output in the power basis gives the value of the
multilinear extension. -/
private theorem fieldOfBits_ldeVal_eq_eval_scExtension
    (z : ℕ × List Bool × List Bool) (hw : scWidth z.1 ≠ 0) :
    Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hw)
      (Cslib.HardnessEncoding.ldeVal (Cslib.BinaryField.fieldTable (scWidth z.1))
        (scWidth z.1) 1 z.1 [[false], [true]]
        (((List.range z.2.1.length).filter fun k =>
          k < 2 ^ z.1 ∧ z.2.1.getD k false).map fun k =>
          List.ofFn fun j : Fin z.1 => k.testBit j.val)
        (List.ofFn fun j : Fin z.1 =>
          List.ofFn fun b : Fin (scWidth z.1) =>
            z.2.2.getD (j.val * scWidth z.1 + b.val) false)) =
      MvPolynomial.eval
        (fun j : Fin z.1 => (Cslib.BinaryField.equivBits hw).symm fun b =>
          z.2.2.getD (j.val * scWidth z.1 + b.val) false)
        (scExtension (BinaryField (scWidth z.1)) z.1 z.2.1) := by
  classical
  obtain ⟨ℓ, T, u⟩ := z
  dsimp only at hw ⊢
  have hperm := perm_map_ofFn_testBit_filter_enumList T ℓ
  have hperm' : ∀ (pts pts' : List (List Bool)), pts.Perm pts' → ∀ xs : List (List Bool),
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hw)
        (Cslib.HardnessEncoding.ldeVal (Cslib.BinaryField.fieldTable (scWidth ℓ))
          (scWidth ℓ) 1 ℓ [[false], [true]] pts xs) =
      Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hw)
        (Cslib.HardnessEncoding.ldeVal (Cslib.BinaryField.fieldTable (scWidth ℓ))
          (scWidth ℓ) 1 ℓ [[false], [true]] pts' xs) := by
    intro pts pts' h xs
    simp only [Cslib.HardnessEncoding.ldeVal, Cslib.BinaryField.fieldOfBits_listXor]
    exact ((h.map _).map _).sum_eq
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [hperm' _ _ hperm]
    have hs : scWidth 0 = 1 := rfl
    have hR : MvPolynomial.eval
        (fun j : Fin 0 => (Cslib.BinaryField.equivBits hw).symm fun b =>
          u.getD (j.val * scWidth 0 + b.val) false)
        (scExtension (BinaryField (scWidth 0)) 0 T) =
        if T.getD 0 false = true then 1 else 0 := by
      rw [scExtension, eval_multilinearExtension_eq_sum]
      simp [indicatorPoly, Cslib.BitString.bitVal]
    rw [hR]
    cases h : T.getD 0 false
    · have hf : (List.filter (fun z => T.getD (lsbValue (List.take (0 * 1) z)) false)
          (enumList (0 * 1))) = [] := by
        rw [List.getD_eq_getElem?_getD] at h
        simp [enumList, lsbValue, List.getD_eq_getElem?_getD, h]
      rw [hf]
      simp [Cslib.HardnessEncoding.ldeVal, Cslib.BinaryField.fieldOfBits_listXor]
    · have hf : (List.filter (fun z => T.getD (lsbValue (List.take (0 * 1) z)) false)
          (enumList (0 * 1))) = [[]] := by
        rw [List.getD_eq_getElem?_getD] at h
        simp [enumList, lsbValue, List.getD_eq_getElem?_getD, h]
      rw [hf]
      simp [Cslib.HardnessEncoding.ldeVal, Cslib.BinaryField.fieldOfBits_listXor,
        Cslib.HardnessEncoding.termVal, Cslib.BinaryField.fieldOfBits_one]
  · have hw2 : 2 ≤ scWidth ℓ := by
      unfold scWidth
      exact Nat.lt_size.2 (by simp; omega)
    rw [hperm' _ _ hperm]
    have key := Cslib.HardnessEncoding.fieldOfBits_ldeVal (w := scWidth ℓ) hw2 (M := ℓ) (b := 1)
      (by omega) (L := ({l | T.getD (lsbValue l) false = true} : Language Bool))
      (gL := fun l => T.getD (lsbValue l) false) (fun _ => Iff.rfl)
      (List.ofFn fun j : Fin ℓ =>
          List.ofFn fun b : Fin (scWidth ℓ) =>
            u.getD (j.val * scWidth ℓ + b.val) false)
    have hE : Cslib.BitString.enumList 1 = [[false], [true]] := rfl
    rw [hE] at key
    rw [key]
    have hx : (fun i : Fin ℓ => Cslib.BinaryField.fieldOfBits (Cslib.BinaryField.basis hw)
        ((List.ofFn fun j : Fin ℓ => List.ofFn fun b : Fin (scWidth ℓ) =>
          u.getD (j.val * scWidth ℓ + b.val) false).getD i [])) =
        fun j : Fin ℓ => (Cslib.BinaryField.equivBits hw).symm fun b =>
          u.getD (j.val * scWidth ℓ + b.val) false := by
      funext i
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
        Cslib.BinaryField.fieldOfBits_ofFn]
    rw [hx]
    exact truthTableExtension_slice_eq_eval_scExtension hw (by omega) ℓ T _

end LdeValueLemmas

/-- `scCode` spelled with projections of its argument. -/
private theorem scCode_eq_proj (z : ℕ × List Bool × List Bool) :
    scCode z =
      if hw : scWidth z.1 = 0 then false else
        if hi : (BitString.equivFin (scWidth z.1).size
            fun j => z.2.2.getD (z.1 * scWidth z.1 + j.val) false : ℕ) < scWidth z.1 then
          BinaryField.equivBits hw (MvPolynomial.eval
            (fun j : Fin z.1 => (BinaryField.equivBits hw).symm
              fun b => z.2.2.getD (j.val * scWidth z.1 + b.val) false)
            (scExtension (BinaryField (scWidth z.1)) z.1 z.2.1)) ⟨_, hi⟩
        else false := rfl

/-- The evaluator using `fieldTable` and
`ldeVal` returns the same indexed bit as `scCode`. The proof identifies `fieldOfBits` with the
power-basis coordinates, `ldeVal` with the multilinear extension obtained by interpolation at
`0` and `1`, and the numeric range order with `BitString.equivFin`; invalid bit indices are false
in both definitions. -/
private theorem scCodeLdeValue_eq_scCode (z : ℕ × List Bool × List Bool) :
    scCodeLdeValue z = scCode z := by
  classical
  by_cases hw : scWidth z.1 = 0
  · simp [scCodeLdeValue, scCode, hw]
  · have hindex :
        (BitString.equivFin (scWidth z.1).size
          (fun j => z.2.2.getD (z.1 * scWidth z.1 + j.val) false) : ℕ) =
          Nat.ofBits (fun j : Fin (scWidth z.1).size =>
            z.2.2.getD (z.1 * scWidth z.1 + j.val) false) :=
      BitString.val_equivFin_eq_ofBits _
    by_cases hi : Nat.ofBits (fun j : Fin (scWidth z.1).size =>
        z.2.2.getD (z.1 * scWidth z.1 + j.val) false) < scWidth z.1
    · let i := Nat.ofBits (fun j : Fin (scWidth z.1).size =>
        z.2.2.getD (z.1 * scWidth z.1 + j.val) false)
      have hi' : i < scWidth z.1 := hi
      have hfield := fieldOfBits_ldeVal_eq_eval_scExtension z hw
      have hbit := congrArg (fun x : BinaryField (scWidth z.1) =>
        BinaryField.equivBits hw x ⟨i, hi'⟩) hfield
      have hcoords := BinaryField.equivBits_fieldOfBits hw
        (Cslib.HardnessEncoding.ldeVal (BinaryField.fieldTable (scWidth z.1))
          (scWidth z.1) 1 z.1 [[false], [true]]
          (((List.range z.2.1.length).filter fun k =>
            k < 2 ^ z.1 ∧ z.2.1.getD k false).map fun k =>
            List.ofFn fun j : Fin z.1 => k.testBit j.val)
          (List.ofFn fun j : Fin z.1 =>
            List.ofFn fun b : Fin (scWidth z.1) =>
              z.2.2.getD (j.val * scWidth z.1 + b.val) false)) ⟨i, hi'⟩
      have hbit := hcoords.symm.trans hbit
      have hleft : scCodeLdeValue z =
          (Cslib.HardnessEncoding.ldeVal (Cslib.BinaryField.fieldTable (scWidth z.1))
            (scWidth z.1) 1 z.1 [[false], [true]]
            (((List.range z.2.1.length).filter fun k =>
              k < 2 ^ z.1 ∧ z.2.1.getD k false).map fun k =>
              List.ofFn fun j : Fin z.1 => k.testBit j.val)
            (List.ofFn fun j : Fin z.1 =>
              List.ofFn fun b : Fin (scWidth z.1) =>
                z.2.2.getD (j.val * scWidth z.1 + b.val) false)).getD i false := by
        unfold scCodeLdeValue
        rw [dite_eq_right hw, dite_eq_left hi]
      have hright : scCode z =
          BinaryField.equivBits hw
            (MvPolynomial.eval
              (fun j : Fin z.1 => (BinaryField.equivBits hw).symm fun b =>
                z.2.2.getD (j.val * scWidth z.1 + b.val) false)
              (scExtension (BinaryField (scWidth z.1)) z.1 z.2.1))
            ⟨i, hi'⟩ := by
        rw [scCode_eq_proj]
        rw [dite_eq_right hw, hindex, dite_eq_left hi]
      rw [hleft, hright]
      exact hbit
    · let i := Nat.ofBits (fun j : Fin (scWidth z.1).size =>
        z.2.2.getD (z.1 * scWidth z.1 + j.val) false)
      have hleft : scCodeLdeValue z = false := by
        unfold scCodeLdeValue
        rw [dite_eq_right hw, dite_eq_right hi]
      have hright : scCode z = false := by
        rw [scCode_eq_proj]
        rw [dite_eq_right hw, hindex, dite_eq_right hi]
      rw [hleft, hright]

/-- The code is computable. -/
theorem computable_scCode : Computable scCode := by
  apply Computable.of_eq computable_scCodeLdeValue
  intro z
  exact scCodeLdeValue_eq_scCode z

/-! ### The decoder -/

/-- The position of the code at the point `x` and the bit index `i`: the `w` bits of each
coordinate of `x`, followed by the `size w` bits of `i`. -/
noncomputable def scPosition (ℓ : ℕ) (hw : scWidth ℓ ≠ 0) (x : Fin ℓ → BinaryField (scWidth ℓ))
    (i : Fin (scWidth ℓ)) : List Bool :=
  (List.ofFn fun j : Fin ℓ => List.ofFn (BinaryField.equivBits hw (x j))).flatten ++
    List.ofFn ((BitString.equivFin (scWidth ℓ).size).symm
      ⟨i.val, i.isLt.trans (Nat.lt_size_self _)⟩)

open Classical in
/-- The field element read from the oracle `D` at the point `x`: its bit `i` is the membership
of the position of `x` and `i`. -/
noncomputable def scSymbol (ℓ : ℕ) (hw : scWidth ℓ ≠ 0) (D : Set (List Bool))
    (x : Fin ℓ → BinaryField (scWidth ℓ)) : BinaryField (scWidth ℓ) :=
  (BinaryField.equivBits hw).symm fun i => decide (scPosition ℓ hw x i ∈ D)

/-- Interpolation along the line through `x` in the direction `v` with the nodes `1, …, ℓ + 1`
written in binary: the combination of the symbols read from `D` at the points `x + ν_i v` with
the weights `∏_{j ≠ i} ν_j / (ν_j - ν_i)` of the Lagrange interpolation at `0`. -/
noncomputable def scLine (ℓ : ℕ) (hw : scWidth ℓ ≠ 0) (D : Set (List Bool))
    (x v : Fin ℓ → BinaryField (scWidth ℓ)) : BinaryField (scWidth ℓ) :=
  let ν : Fin (ℓ + 1) → BinaryField (scWidth ℓ) := fun i =>
    (BinaryField.equivBits hw).symm fun j => (i.val + 1).testBit j.val
  ∑ i : Fin (ℓ + 1), (∏ j ∈ Finset.univ.erase i, ν j / (ν j - ν i)) * scSymbol ℓ hw D (x + ν i • v)

open Classical in
/-- The self-correcting decoder: at a word `y`, the Boolean point with the coordinates
`y_0, …, y_(ℓ - 1)`; the `2 (ℓ + 2)` directions are read from the word `e` (bit `b` of the
coordinate `i` of the direction `j` at the position `j ℓ w + i w + b`); the output is `true` when
more than half of the lines through the point give the value `1`. -/
noncomputable def scDecode (D : Set (List Bool)) (ℓ : ℕ) (y e : List Bool) : Bool :=
  if hw : scWidth ℓ = 0 then false else
    decide (scLines ℓ < 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
      scLine ℓ hw D (fun i => BitString.bitVal _ (y.getD i.val false))
        (fun i => (BinaryField.equivBits hw).symm fun b =>
          e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) = 1).card)

private abbrev exists_nonadaptive_scDecode_Input := ℕ × (List Bool × List Bool)

private def exists_nonadaptive_scDecode_keyParts (key : List Bool) : List Bool × List Bool :=
  (Cslib.Encoding.undelimit key, Cslib.Encoding.dropDelimited key)

/-- The encoded random word and advice word are recovered from a valid key. -/
private theorem scDecodeKeyParts_encProd (e a : List Bool) :
    exists_nonadaptive_scDecode_keyParts (encProd encBits encBits (e, a)) = (e, a) := by
  simp [exists_nonadaptive_scDecode_keyParts]

private def exists_nonadaptive_scDecode_queryCount
    (input : exists_nonadaptive_scDecode_Input) : ℕ :=
  scLines input.1 * (input.1 + 1) * scWidth input.1

private noncomputable def exists_nonadaptive_scDecode_queryPosition (ℓ : ℕ) (y e : List Bool)
    (j : Fin (scLines ℓ)) (i : Fin (ℓ + 1)) (b : Fin (scWidth ℓ)) : List Bool :=
  let hw := Nat.ne_of_gt (scWidth_spec ℓ).1
  let node : BinaryField (scWidth ℓ) :=
    (BinaryField.equivBits hw).symm fun c => (i.val + 1).testBit c.val
  let point : Fin ℓ → BinaryField (scWidth ℓ) :=
    fun k => BitString.bitVal _ (y.getD k.val false)
  let direction : Fin ℓ → BinaryField (scWidth ℓ) := fun k =>
    (BinaryField.equivBits hw).symm fun c =>
      e.getD (j.val * (ℓ * scWidth ℓ) + k.val * scWidth ℓ + c.val) false
  scPosition ℓ hw (point + node • direction) b

private noncomputable def exists_nonadaptive_scDecode_query
    (p : exists_nonadaptive_scDecode_Input × ℕ) : List Bool :=
  let input := p.1
  let ℓ := input.1
  let y := input.2.1
  let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
  let w := scWidth ℓ
  if p.2 < exists_nonadaptive_scDecode_queryCount input then
    if hw : w ≠ 0 then
      let j : Fin (scLines ℓ) :=
        ⟨p.2 / ((ℓ + 1) * w) % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
      let i : Fin (ℓ + 1) := ⟨p.2 / w % (ℓ + 1), Nat.mod_lt _ (by omega)⟩
      let b : Fin w := ⟨p.2 % w, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)⟩
      exists_nonadaptive_scDecode_queryPosition ℓ y e j i b
    else
      []
  else
    []

private noncomputable def exists_nonadaptive_scDecode_answeredOracle
    (input : exists_nonadaptive_scDecode_Input) (answers : List Bool) : Set (List Bool) :=
  {u | ∃ q, q < exists_nonadaptive_scDecode_queryCount input ∧
    exists_nonadaptive_scDecode_query (input, q) = u ∧ answers.getD q false = true}

private noncomputable def exists_nonadaptive_scDecode_combine
    (p : exists_nonadaptive_scDecode_Input × List Bool) : Bool :=
  let ℓ := p.1.1
  let y := p.1.2.1
  let e := (exists_nonadaptive_scDecode_keyParts p.1.2.2).1
  scDecode (exists_nonadaptive_scDecode_answeredOracle p.1 p.2) ℓ y e

/-- The number of line-node-bit queries is computable in unary in polynomial time. -/
private theorem computableInPolyTime_scDecodeQueryCount :
    ComputableInPolyTime exists_nonadaptive_scDecode_queryCount
      (encProd encUnary (encProd encBits encBits)) encUnary := by
  have hℓ : ComputableInPolyTime (fun p : exists_nonadaptive_scDecode_Input => p.1)
      (encProd encUnary (encProd encBits encBits)) encUnary :=
    ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have hw : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input => scWidth p.1)
      (encProd encUnary (encProd encBits encBits)) encUnary := by
    change ComputableInPolyTime (fun p : exists_nonadaptive_scDecode_Input => (p.1 + 1).size)
      (encProd encUnary (encProd encBits encBits)) encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (hℓ.unary_add' (ComputableInPolyTime.const 1)))
  have hnodes : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input => p.1 + 1)
      (encProd encUnary (encProd encBits encBits)) encUnary :=
    hℓ.unary_add' (ComputableInPolyTime.const 1)
  have hlines : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input => 2 * (p.1 + 2))
      (encProd encUnary (encProd encBits encBits)) encUnary :=
    (ComputableInPolyTime.const 2).unary_mul'
      (hℓ.unary_add' (ComputableInPolyTime.const 2))
  change ComputableInPolyTime
    (fun p : exists_nonadaptive_scDecode_Input =>
      2 * (p.1 + 2) * (p.1 + 1) * (p.1 + 1).size)
    (encProd encUnary (encProd encBits encBits)) encUnary
  simpa [Nat.mul_assoc, scWidth] using (hlines.unary_mul' hnodes).unary_mul' hw

/-- The three unary quotient and remainder counters that select a line, a node, and a field bit
are computable in polynomial time. -/
private theorem computableInPolyTime_queryCounters :
    ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ =>
        (p.2 / ((p.1.1 + 1) * scWidth p.1.1),
          (p.2 / scWidth p.1.1, p.2 % scWidth p.1.1)))
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary)
      (encProd encUnary (encProd encUnary encUnary)) := by
  let encIn := encProd (encProd encUnary (encProd encBits encBits)) encUnary
  have hInput : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.1)
      encIn (encProd encUnary (encProd encBits encBits)) :=
    ComputableInPolyTime.fst _ _
  have hℓ : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hInput
  have hq : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hℓ1 := hℓ.unary_add' (ComputableInPolyTime.const 1)
  have hw : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => scWidth p.1.1) encIn encUnary := by
    change ComputableInPolyTime (fun p => (p.1.1 + 1).size) encIn encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hℓ1)
  exact (hq.unary_div' (hℓ1.unary_mul' hw)).prod
    ((hq.unary_div' hw).prod (hq.unary_mod' hw))

/-- The multiplication table of `GF(2 ^ scWidth ℓ)` is computable in polynomial time from the unary
input length. -/
private theorem computableInPolyTime_fieldTable_scWidth :
    ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input =>
        Cslib.BinaryField.fieldTable (scWidth p.1))
      (encProd encUnary (encProd encBits encBits)) Cslib.BinaryField.encTable := by
  let encIn := encProd encUnary (encProd encBits encBits)
  have hℓ : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hℓ1 := hℓ.unary_add' (ComputableInPolyTime.const 1)
  have hw : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input => scWidth p.1) encIn encUnary := by
    change ComputableInPolyTime (fun p => (p.1 + 1).size) encIn encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hℓ1)
  have hbound : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input => 4 * (p.1 + 1)) encIn encUnary :=
    (ComputableInPolyTime.const 4).unary_mul' hℓ1
  exact Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_fieldTable_bounded
    hw hbound fun p => by
      calc
        2 ^ (scWidth p.1 + 1) = 2 * 2 ^ scWidth p.1 := by rw [pow_succ]; ring
        _ ≤ 2 * (2 * (p.1 + 1)) := Nat.mul_le_mul_left 2 (scWidth_spec p.1).2.2
        _ = 4 * (p.1 + 1) := by ring

private def scDecodePositionAlgorithm
    (p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) : List Bool :=
  let ℓ := p.1.1
  let w := scWidth ℓ
  let j := p.2.1 % scLines ℓ
  let i := p.2.2.1 % (ℓ + 1)
  let b := p.2.2.2 % w
  let node := Cslib.BitString.lowBits w (i + 1)
  let pointRows := (Cslib.BitString.listRows ℓ 1 p.1.2.1).map fun row =>
    if row.getD 0 false then true :: List.replicate (w - 1) false
    else List.replicate w false
  let directionRows := Cslib.BitString.listRows ℓ w
    (p.1.2.2.drop (j * (ℓ * w)))
  let values := (pointRows.zip directionRows).map fun row =>
    Cslib.BitString.listXor w
      [row.1, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w) node row.2]
  values.flatten ++ Cslib.BitString.lowBits w.size b

set_option maxHeartbeats 1200000 in
-- The nested tuple encodings in this certificate require more reduction fuel than the default.
/-- The list implementation `scDecodePositionAlgorithm`, using the supplied multiplication table
operations, is computable in polynomial time. -/
private theorem computableInPolyTime_scDecodePositionAlgorithm
    (htab : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input =>
        Cslib.BinaryField.fieldTable (scWidth p.1))
      (encProd encUnary (encProd encBits encBits)) Cslib.BinaryField.encTable) :
    ComputableInPolyTime
      scDecodePositionAlgorithm
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd encUnary (encProd encUnary encUnary))) encBits := by
  let encScInput := encProd encUnary (encProd encBits encBits)
  let encCounters := encProd encUnary (encProd encUnary encUnary)
  let encInput := encProd encScInput encCounters
  have hInput : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.1)
      encInput encScInput := ComputableInPolyTime.fst _ _
  have hℓ : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.1.1)
      encInput encUnary := (ComputableInPolyTime.fst _ _).comp hInput
  have hy : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.1.2.1)
      encInput encBits := by fun_prop
  have he : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.1.2.2)
      encInput encBits := by fun_prop
  have hCounters : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.2)
      encInput encCounters := ComputableInPolyTime.snd _ _
  have ha : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.2.1)
      encInput encUnary := (ComputableInPolyTime.fst _ _).comp hCounters
  have hcb : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.2.2)
      encInput (encProd encUnary encUnary) := (ComputableInPolyTime.snd _ _).comp hCounters
  have hc : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.2.2.1)
      encInput encUnary := (ComputableInPolyTime.fst _ _).comp hcb
  have hd : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.2.2.2)
      encInput encUnary := (ComputableInPolyTime.snd _ _).comp hcb
  have hℓ1 : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => p.1.1 + 1)
      encInput encUnary := hℓ.unary_add' (ComputableInPolyTime.const 1)
  have hw : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => scWidth p.1.1)
      encInput encUnary := by
    change ComputableInPolyTime (fun p => (p.1.1 + 1).size) encInput encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hℓ1)
  have hlines : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) => scLines p.1.1)
      encInput encUnary := by
    change ComputableInPolyTime (fun p => 2 * (p.1.1 + 2)) encInput encUnary
    exact (ComputableInPolyTime.const 2).unary_mul'
      (hℓ.unary_add' (ComputableInPolyTime.const 2))
  have hj : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        p.2.1 % scLines p.1.1) encInput encUnary := ha.unary_mod' hlines
  have hi : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        p.2.2.1 % (p.1.1 + 1)) encInput encUnary := hc.unary_mod' hℓ1
  have hb : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        p.2.2.2 % scWidth p.1.1) encInput encUnary := hd.unary_mod' hw
  have hNode : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        Cslib.BitString.lowBits (scWidth p.1.1)
          (p.2.2.1 % (p.1.1 + 1) + 1)) encInput encBits :=
    ComputableInPolyTime.bitsLow hw
      (ComputableInPolyTime.unary_to_binary.comp
        (hi.unary_add' (ComputableInPolyTime.const 1)))
  have hOffset : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        (p.2.1 % scLines p.1.1) * (p.1.1 * scWidth p.1.1)) encInput encUnary :=
    hj.unary_mul' (hℓ.unary_mul' hw)
  have hDirectionRows : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        Cslib.BitString.listRows p.1.1 (scWidth p.1.1)
          (p.1.2.2.drop ((p.2.1 % scLines p.1.1) * (p.1.1 * scWidth p.1.1))))
      encInput (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hℓ hw
      (ComputableInPolyTime.bitsDropWithInput he hOffset)
  have hPointSource : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        Cslib.BitString.listRows p.1.1 1 p.1.2.1)
      encInput (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hℓ (ComputableInPolyTime.const 1) hy
  let encPointArg := encProd encInput encBits
  have hwPoint : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) × List Bool =>
        scWidth p.1.1.1) encPointArg encUnary := hw.comp (ComputableInPolyTime.fst _ _)
  have hpointBit : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) × List Bool =>
        p.2.getD 0 false) encPointArg encBool :=
    ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const 0) false
  have hzeroPoint : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) × List Bool =>
        List.replicate (scWidth p.1.1.1) false) encPointArg encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hwPoint
  have honeTail : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) × List Bool =>
        List.replicate (scWidth p.1.1.1 - 1) false) encPointArg encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (hwPoint.unary_sub' (ComputableInPolyTime.const 1))
  have honePoint : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) × List Bool =>
        true :: List.replicate (scWidth p.1.1.1 - 1) false) encPointArg encBits := by
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) honeTail
  have hPointRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) × List Bool =>
        if p.2.getD 0 false then true :: List.replicate (scWidth p.1.1.1 - 1) false
        else List.replicate (scWidth p.1.1.1) false) encPointArg encBits :=
    hpointBit.ite honePoint hzeroPoint
  have hPointRows : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        (Cslib.BitString.listRows p.1.1 1 p.1.2.1).map (fun row =>
          if row.getD 0 false then true :: List.replicate (scWidth p.1.1 - 1) false
          else List.replicate (scWidth p.1.1) false))
      encInput (encList encBits) :=
    ComputableInPolyTime.mapWithInput hPointSource hPointRow
  have hRows : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        (((Cslib.BitString.listRows p.1.1 1 p.1.2.1).map (fun row =>
          if row.getD 0 false then true :: List.replicate (scWidth p.1.1 - 1) false
          else List.replicate (scWidth p.1.1) false))).zip
          (Cslib.BitString.listRows p.1.1 (scWidth p.1.1)
            (p.1.2.2.drop ((p.2.1 % scLines p.1.1) * (p.1.1 * scWidth p.1.1)))))
      encInput (encList (encProd encBits encBits)) :=
    (ComputableInPolyTime.zip encBits encBits).comp (hPointRows.prod hDirectionRows)
  let encRowArg := encProd encInput (encProd encBits encBits)
  have hTableRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) ×
        (List Bool × List Bool) => Cslib.BinaryField.fieldTable (scWidth p.1.1.1))
      encRowArg Cslib.BinaryField.encTable := htab.comp <|
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hNodeRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) ×
        (List Bool × List Bool) =>
          Cslib.BitString.lowBits (scWidth p.1.1.1)
            (p.1.2.2.1 % (p.1.1.1 + 1) + 1)) encRowArg encBits :=
    hNode.comp (ComputableInPolyTime.fst _ _)
  have hLeftRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) ×
        (List Bool × List Bool) => p.2.1) encRowArg encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hRightRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) ×
        (List Bool × List Bool) => p.2.2) encRowArg encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hMulRow := Cslib.BinaryField.computableInPolyTime_fieldMul'
    hTableRow hNodeRow hRightRow
  have hRowTail := (ComputableInPolyTime.cons encBits).comp
    (hMulRow.prod (ComputableInPolyTime.const []))
  have hRowWords := (ComputableInPolyTime.cons encBits).comp (hLeftRow.prod hRowTail)
  have hWidthRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) ×
        (List Bool × List Bool) => scWidth p.1.1.1) encRowArg encUnary :=
    hw.comp (ComputableInPolyTime.fst _ _)
  have hValueRow : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) ×
        (List Bool × List Bool) =>
        Cslib.BitString.listXor (scWidth p.1.1.1)
          [p.2.1, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable (scWidth p.1.1.1))
            (Cslib.BitString.lowBits (scWidth p.1.1.1)
              (p.1.2.2.1 % (p.1.1.1 + 1) + 1)) p.2.2]) encRowArg encBits := by
    exact ComputableInPolyTime.bitsXorWithInput hWidthRow hRowWords
  have hValues := ComputableInPolyTime.mapWith hValueRow
    (ComputableInPolyTime.id') hRows
  have hFlat := ComputableInPolyTime.bitsFlatten hValues
  have hWidthSize : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        (scWidth p.1.1).size) encInput encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hw)
  have hSuffix : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        Cslib.BitString.lowBits (scWidth p.1.1).size
          (p.2.2.2 % scWidth p.1.1)) encInput encBits :=
    ComputableInPolyTime.bitsLow hWidthSize
      (ComputableInPolyTime.unary_to_binary.comp hb)
  unfold scDecodePositionAlgorithm
  exact ComputableInPolyTime.bitsAppend hFlat hSuffix

private theorem
    listXor_fieldMul_eq_ofFn_equivBits_coordinate
    (ℓ : ℕ) (y e : List Bool) (j i : ℕ) (k : Fin ℓ) :
    let w := scWidth ℓ
    Cslib.BitString.listXor w
      [if (Cslib.BitString.listRow 1 k.val y).getD 0 false then
        true :: List.replicate (w - 1) false else List.replicate w false,
       Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w)
        (Cslib.BitString.lowBits w (i + 1))
        (Cslib.BitString.listRow w k.val (e.drop (j * (ℓ * w))))] =
      List.ofFn (Cslib.BinaryField.equivBits (Nat.ne_of_gt (scWidth_spec ℓ).1)
        (Cslib.BitString.bitVal (Cslib.BinaryField (scWidth ℓ)) (y.getD k.val false) +
          (Cslib.BinaryField.equivBits (Nat.ne_of_gt (scWidth_spec ℓ).1)).symm
            (fun t => (i + 1).testBit t.val) *
          (Cslib.BinaryField.equivBits (Nat.ne_of_gt (scWidth_spec ℓ).1)).symm
            (fun t => e.getD (j * (ℓ * scWidth ℓ) + k.val * scWidth ℓ + t.val) false))) := by
  classical
  dsimp only
  let w := scWidth ℓ
  let hw : w ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
  let B := Cslib.BinaryField.basis hw
  let node := Cslib.BitString.lowBits w (i + 1)
  let pointRow := if (Cslib.BitString.listRow 1 k.val y).getD 0 false then
    true :: List.replicate (w - 1) false else List.replicate w false
  let directionRow := Cslib.BitString.listRow w k.val (e.drop (j * (ℓ * w)))
  let point := Cslib.BitString.bitVal (Cslib.BinaryField w) (y.getD k.val false)
  let nodeField : Cslib.BinaryField w :=
    (Cslib.BinaryField.equivBits hw).symm fun t => (i + 1).testBit t.val
  let direction : Cslib.BinaryField w :=
    (Cslib.BinaryField.equivBits hw).symm fun t =>
      e.getD (j * (ℓ * w) + k.val * w + t.val) false
  have hrowbit : (Cslib.BitString.listRow 1 k.val y).getD 0 false =
      y.getD k.val false := by
    rw [Cslib.BitString.getD_listRow (width := 1) (row := k.val) (i := 0) (by omega)]
    simp
  have hzero : Cslib.BinaryField.fieldOfBits B (List.replicate w false) = 0 := by
    rw [Cslib.BinaryField.fieldOfBits_basis]
    apply (Cslib.BinaryField.equivBits hw).injective
    funext t
    simp only [List.getD_eq_getElem?_getD, List.length_replicate, Fin.is_lt, getElem?_pos,
      List.getElem_replicate, Option.getD_some, AddEquiv.apply_symm_apply, map_zero,
      Pi.zero_apply, Bool.false_eq]
    rfl
  have hcoords (t : Fin w) :
      (true :: List.replicate (w - 1) false).getD t.val false =
        [true].getD t.val false := by
    rcases t with ⟨t, ht⟩
    cases t with
    | zero => simp
    | succ t =>
      have ht' : t < w - 1 := by omega
      change (true :: List.replicate (w - 1) false).getD (t + 1) false =
        [true].getD (t + 1) false
      simp [ht']
  have hone : Cslib.BinaryField.fieldOfBits B
      (true :: List.replicate (w - 1) false) = 1 := by
    apply (Cslib.BinaryField.equivBits hw).injective
    funext t
    have hcoord : Cslib.BinaryField.equivBits hw (1 : Cslib.BinaryField w) t =
        [true].getD t.val false := by
      rw [← Cslib.BinaryField.fieldOfBits_one hw,
        Cslib.BinaryField.equivBits_fieldOfBits hw [true] t]
    rw [Cslib.BinaryField.equivBits_fieldOfBits hw _ t, hcoord]
    exact hcoords t
  have hpointRow : Cslib.BinaryField.fieldOfBits B pointRow = point := by
    dsimp [pointRow, point]
    rw [hrowbit]
    cases hb : y.getD k.val false
    · simpa [hb, Cslib.BitString.bitVal] using hzero
    · simpa [hb, Cslib.BitString.bitVal] using hone
  have hnode : Cslib.BinaryField.fieldOfBits B node = nodeField := by
    dsimp [node, nodeField]
    rw [Cslib.BinaryField.fieldOfBits_basis]
    congr 1
    funext t
    rw [Cslib.BitString.lowBits_eq_ofFn]
    simp
  have hdirection : Cslib.BinaryField.fieldOfBits B directionRow = direction := by
    dsimp [direction, directionRow]
    rw [Cslib.BinaryField.fieldOfBits_basis]
    congr 1
    funext t
    rw [Cslib.BitString.getD_listRow t.isLt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [Nat.add_assoc]
  have hmul := Cslib.BinaryField.fieldOfBits_fieldMul
    (Cslib.BinaryField.isMulTable_fieldTable hw) node directionRow
  have hvalue : Cslib.BinaryField.fieldOfBits B
      (Cslib.BitString.listXor w [pointRow,
        Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w) node directionRow]) =
      point + nodeField * direction := by
    rw [Cslib.BinaryField.fieldOfBits_listXor, List.map_cons, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil,
      hpointRow, hmul, hnode, hdirection]
    simp
  apply List.ext_getElem (by simp [Cslib.BitString.listXor])
  intro t ht₁ ht₂
  have ht : t < w := by simpa [Cslib.BitString.listXor] using ht₁
  have hbit' : (Cslib.BitString.listXor w
      [pointRow,
        Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w) node directionRow]).getD
      t false =Cslib.BinaryField.equivBits hw (point + nodeField * direction) ⟨t, ht⟩ := by
    calc
      _ = Cslib.BinaryField.equivBits hw
          (Cslib.BinaryField.fieldOfBits B (Cslib.BitString.listXor w
            [pointRow,
              Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w) node directionRow]))
          ⟨t, ht⟩ := (Cslib.BinaryField.equivBits_fieldOfBits hw _ ⟨t, ht⟩).symm
      _ = _ := congrArg (fun z : Cslib.BinaryField w =>
        Cslib.BinaryField.equivBits hw z ⟨t, ht⟩) hvalue
  rw [← List.getD_eq_getElem _ _ ht₁, List.getElem_ofFn]
  simpa [pointRow, node, directionRow, point, nodeField, direction, w] using hbit'

/-- The coordinate words computed from the table, node bits and direction rows represent the
specified field point, and the final low-order bits represent its field-bit index. -/
private theorem scDecodePositionAlgorithm_eq_queryPosition
    (p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ))) :
    scDecodePositionAlgorithm p =
      exists_nonadaptive_scDecode_queryPosition p.1.1 p.1.2.1 p.1.2.2
        ⟨p.2.1 % scLines p.1.1, Nat.mod_lt _ (by simp [scLines])⟩
        ⟨p.2.2.1 % (p.1.1 + 1), Nat.mod_lt _ (by omega)⟩
        ⟨p.2.2.2 % scWidth p.1.1, Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.ne_of_gt
          (scWidth_spec p.1.1).1))⟩ := by
  classical
  rcases p with ⟨⟨ℓ, y, e⟩, a, c, d⟩
  let w := scWidth ℓ
  let j := a % scLines ℓ
  let i := c % (ℓ + 1)
  let b := d % w
  let hw : w ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
  let node : Cslib.BinaryField w :=
    (Cslib.BinaryField.equivBits hw).symm fun t => (i + 1).testBit t.val
  let point : Fin ℓ → Cslib.BinaryField w :=
    fun k => Cslib.BitString.bitVal _ (y.getD k.val false)
  let direction : Fin ℓ → Cslib.BinaryField w := fun k =>
    (Cslib.BinaryField.equivBits hw).symm fun t =>
      e.getD (j * (ℓ * w) + k.val * w + t.val) false
  have hrows :
      (((Cslib.BitString.listRows ℓ 1 y).map fun row =>
        if row.getD 0 false then true :: List.replicate (w - 1) false
        else List.replicate w false).zip
        (Cslib.BitString.listRows ℓ w (e.drop (j * (ℓ * w))))).map (fun row =>
          Cslib.BitString.listXor w
            [row.1, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w)
              (Cslib.BitString.lowBits w (i + 1)) row.2]) =
      List.ofFn (fun k : Fin ℓ => List.ofFn
        (Cslib.BinaryField.equivBits hw (point k + node • direction k))) := by
    apply List.ext_getElem (by simp [List.length_zip])
    intro k hk hk'
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.getElem_range,
      Cslib.BitString.listRows]
    simpa [j, i, w, node, point, direction] using
      listXor_fieldMul_eq_ofFn_equivBits_coordinate
        ℓ y e j i ⟨k, by simpa using hk⟩
  have hsuffix : Cslib.BitString.lowBits w.size b =
      List.ofFn ((Cslib.BitString.equivFin w.size).symm
        ⟨b, Nat.lt_trans (Nat.mod_lt d (Nat.pos_of_ne_zero hw)) (Nat.lt_size_self _)⟩) := by
    convert Cslib.BitString.lowBits_eq_ofFn_equivFin_symm w.size
      ⟨b, Nat.lt_trans (Nat.mod_lt d (Nat.pos_of_ne_zero hw)) (Nat.lt_size_self _)⟩ using 1
  change
      ((((Cslib.BitString.listRows ℓ 1 y).map (fun row =>
        if row.getD 0 false then true :: List.replicate (w - 1) false
        else List.replicate w false)).zip
        (Cslib.BitString.listRows ℓ w (e.drop (j * (ℓ * w))))).map (fun row =>
          Cslib.BitString.listXor w
            [row.1, Cslib.BinaryField.fieldMul (Cslib.BinaryField.fieldTable w)
              (Cslib.BitString.lowBits w (i + 1)) row.2])).flatten ++
        Cslib.BitString.lowBits w.size b = _
  rw [hrows, hsuffix]
  simp [exists_nonadaptive_scDecode_queryPosition, scPosition, j, i, b, w,
    point, node, direction, Pi.smul_apply]

/-- From precomputed line, node, and bit counters and a polynomial-time multiplication table, the
encoded field position is computable in polynomial time. Each counter is reduced modulo its
dimension before it is used as a finite index. -/
private theorem computableInPolyTime_queryPosition
    (htab : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input =>
        Cslib.BinaryField.fieldTable (scWidth p.1))
      (encProd encUnary (encProd encBits encBits)) Cslib.BinaryField.encTable) :
    ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) =>
        exists_nonadaptive_scDecode_queryPosition p.1.1 p.1.2.1 p.1.2.2
          ⟨p.2.1 % scLines p.1.1, Nat.mod_lt _ (by simp [scLines])⟩
          ⟨p.2.2.1 % (p.1.1 + 1), Nat.mod_lt _ (by omega)⟩
          ⟨p.2.2.2 % scWidth p.1.1, Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.ne_of_gt
            (scWidth_spec p.1.1).1))⟩)
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd encUnary (encProd encUnary encUnary))) encBits := by
  have hAlgorithm :=
    computableInPolyTime_scDecodePositionAlgorithm htab
  exact hAlgorithm.of_enc_eq fun p =>
    (scDecodePositionAlgorithm_eq_queryPosition p).symm

/-- Each oracle position is computable from the input and the line, node, and bit indices in
polynomial time. -/
private theorem computableInPolyTime_scDecodeQuery :
    ComputableInPolyTime exists_nonadaptive_scDecode_query
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits := by
  let encInput := encProd (encProd encUnary (encProd encBits encBits)) encUnary
  let ctxEnc := encProd encUnary (encProd encBits encBits)
  have hInput : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.1) encInput ctxEnc :=
    ComputableInPolyTime.fst _ _
  have hℓ : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.1.1) encInput encUnary :=
    (ComputableInPolyTime.fst _ _).comp hInput
  have hy : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.1.2.1) encInput encBits := by
    fun_prop
  have hkey : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.1.2.2) encInput encBits := by
    fun_prop
  have he : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ =>
        Cslib.Encoding.undelimit p.1.2.2) encInput encBits :=
    ComputableInPolyTime.undelimit.comp hkey
  have hContext : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ =>
        (p.1.1, (p.1.2.1, Cslib.Encoding.undelimit p.1.2.2))) encInput ctxEnc :=
    hℓ.prod (hy.prod he)
  have hTable := computableInPolyTime_fieldTable_scWidth
  have hIndices := computableInPolyTime_queryCounters
  have hPrepare := hContext.prod hIndices
  have hPosition :=
    (computableInPolyTime_queryPosition hTable).comp hPrepare
  have hq : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ => p.2) encInput encUnary :=
    ComputableInPolyTime.snd _ _
  have hCount : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × ℕ =>
        exists_nonadaptive_scDecode_queryCount p.1) encInput encUnary :=
    computableInPolyTime_scDecodeQueryCount.comp hInput
  have hUnder := hq.unary_lt' hCount
  have hEmpty : ComputableInPolyTime
      (fun _ : exists_nonadaptive_scDecode_Input × ℕ => ([] : List Bool)) encInput encBits :=
    ComputableInPolyTime.const []
  have hScheduled := hUnder.ite hPosition hEmpty
  exact hScheduled.of_enc_eq fun p => by
    simp only [encBits_apply, Function.comp_apply]
    by_cases hq' : p.2 < exists_nonadaptive_scDecode_queryCount p.1
    · have hw : scWidth p.1.1 ≠ 0 := Nat.ne_of_gt (scWidth_spec p.1.1).1
      simp [exists_nonadaptive_scDecode_query, exists_nonadaptive_scDecode_keyParts, hq', hw]
    · simp [exists_nonadaptive_scDecode_query, hq']

/-- The Boolean membership predicate for one position in the bounded transcript oracle. -/
private noncomputable def scDecodeAnswerBit
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × List Bool) : Bool :=
  by
    classical
    exact decide (p.2 ∈ exists_nonadaptive_scDecode_answeredOracle p.1.1 p.1.2)

/-- Scanning the bounded query transcript decides in polynomial time whether one position was
answered true. -/
private theorem computableInPolyTime_scDecodeAnswerBit
    (hcount : ComputableInPolyTime exists_nonadaptive_scDecode_queryCount
      (encProd encUnary (encProd encBits encBits)) encUnary)
    (hquery : ComputableInPolyTime exists_nonadaptive_scDecode_query
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits) :
    ComputableInPolyTime scDecodeAnswerBit
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits)
      encBool := by
  classical
  let encInput := encProd encUnary (encProd encBits encBits)
  let encTranscript := encProd encInput encBits
  let encAnswerInput := encProd encTranscript encBits
  let encTestInput := encProd encAnswerInput encUnary
  let scan (p : (exists_nonadaptive_scDecode_Input × List Bool) × List Bool) : Bool :=
    (List.range (exists_nonadaptive_scDecode_queryCount p.1.1)).any fun q =>
      decide (q < exists_nonadaptive_scDecode_queryCount p.1.1 ∧
        exists_nonadaptive_scDecode_query (p.1.1, q) = p.2) && p.1.2.getD q false
  have hcountTranscript : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × List Bool =>
        exists_nonadaptive_scDecode_queryCount p.1)
      encTranscript encUnary :=
    hcount.comp (ComputableInPolyTime.fst encInput encBits)
  have hrange : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × List Bool =>
        List.range (exists_nonadaptive_scDecode_queryCount p.1.1))
      encAnswerInput (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (hcountTranscript.comp (ComputableInPolyTime.fst encTranscript encBits))
  have hcountTest : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        exists_nonadaptive_scDecode_queryCount p.1.1.1)
      encTestInput encUnary := by
    exact hcount.comp
      ((ComputableInPolyTime.fst encInput encBits).comp
        ((ComputableInPolyTime.fst encTranscript encBits).comp
          (ComputableInPolyTime.fst encAnswerInput encUnary)))
  have hqueryParam : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        (p.1.1.1, p.2))
      encTestInput (encProd encInput encUnary) := by
    fun_prop
  have hqueryValue : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        exists_nonadaptive_scDecode_query (p.1.1.1, p.2))
      encTestInput encBits := hquery.comp hqueryParam
  have hposition : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ => p.1.2)
      encTestInput encBits := by fun_prop
  have hqueryEq : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        decide (exists_nonadaptive_scDecode_query (p.1.1.1, p.2) = p.1.2))
      encTestInput encBool := ComputableInPolyTime.decide_eq' hqueryValue hposition
  have hqBinary : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ => p.2)
      encTestInput encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encAnswerInput encUnary)
  have hcountBinary : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        exists_nonadaptive_scDecode_queryCount p.1.1.1)
      encTestInput encNat := ComputableInPolyTime.unary_to_binary.comp hcountTest
  have hless : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        decide (p.2 < exists_nonadaptive_scDecode_queryCount p.1.1.1))
      encTestInput encBool := ComputableInPolyTime.binary_lt' hqBinary hcountBinary
  have hanswers : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ => p.1.1.2)
      encTestInput encBits := by fun_prop
  have hanswerAt : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        p.1.1.2.getD p.2 false)
      encTestInput encBool :=
    ComputableInPolyTime.bitsGetDWithInput hanswers
      (ComputableInPolyTime.snd encAnswerInput encUnary) false
  have hguard : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        decide (p.2 < exists_nonadaptive_scDecode_queryCount p.1.1.1 ∧
          exists_nonadaptive_scDecode_query (p.1.1.1, p.2) = p.1.2))
      encTestInput encBool := ComputableInPolyTime.decide_and hless hqueryEq
  have htest : ComputableInPolyTime
      (fun p : ((exists_nonadaptive_scDecode_Input × List Bool) × List Bool) × ℕ =>
        decide (p.2 < exists_nonadaptive_scDecode_queryCount p.1.1.1 ∧
          exists_nonadaptive_scDecode_query (p.1.1.1, p.2) = p.1.2) && p.1.1.2.getD p.2 false)
      encTestInput encBool := ComputableInPolyTime.bool_and.comp (hguard.prod hanswerAt)
  have hscan : ComputableInPolyTime scan encAnswerInput encBool :=
    ComputableInPolyTime.anyWithInput hrange htest
  have heq : scDecodeAnswerBit = scan := by
    funext p
    rw [Bool.eq_iff_iff]
    simp [scDecodeAnswerBit, scan,
      exists_nonadaptive_scDecode_answeredOracle, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Bool.and_eq_true, and_assoc, and_left_comm, and_comm]
  rw [heq]
  exact hscan

/-- The answer bit of one line, with the line index reduced modulo the number of lines. -/
private noncomputable def
    scDecodeLineResult
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ) : Bool :=
  let input := p.1.1
  let answers := p.1.2
  let ℓ := input.1
  let y := input.2.1
  let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
  if hw : scWidth ℓ = 0 then false else
    let j : Fin (scLines ℓ) :=
      ⟨p.2 % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
    decide (scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
      (fun i => BitString.bitVal _ (y.getD i.val false))
      (fun i => (BinaryField.equivBits hw).symm fun b =>
        e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) = 1)

private noncomputable def
    scDecodeLineSamples
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ) :
    List (List Bool × List Bool) :=
  let input := p.1.1
  let answers := p.1.2
  let ℓ := input.1
  let y := input.2.1
  let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
  let j : Fin (scLines ℓ) := ⟨p.2 % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
  List.ofFn fun i : Fin (ℓ + 1) =>
    (List.ofFn fun b : Fin (scWidth ℓ) => (i.val + 1).testBit b.val,
      List.ofFn fun b : Fin (scWidth ℓ) =>
        scDecodeAnswerBit
          ((input, answers), exists_nonadaptive_scDecode_queryPosition ℓ y e j i b))

private noncomputable def
    scDecodeOneBits
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ) : List Bool :=
  true :: List.replicate (scWidth p.1.1.1 - 1) false

/-- For each interpolation node, its coordinate word and the symbol read from the bounded
transcript by querying each bit position are computable in polynomial time. -/
private theorem
    computableInPolyTime_scDecodeLineSamples
    (hanswer : ComputableInPolyTime
      scDecodeAnswerBit
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits)
      encBool)
    (htab : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input =>
        Cslib.BinaryField.fieldTable (scWidth p.1))
      (encProd encUnary (encProd encBits encBits)) Cslib.BinaryField.encTable) :
    ComputableInPolyTime
      scDecodeLineSamples
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encBits) encNat)
      (encList (encProd encBits encBits)) := by
  classical
  let encInput := encProd encUnary (encProd encBits encBits)
  let encTranscript := encProd encInput encBits
  let encLine := encProd encTranscript encNat
  let encIdx := encProd encLine encUnary
  let encBit := encProd encIdx encUnary
  have hinput : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1.1)
      encLine encInput :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hℓ : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1.1.1)
      encLine encUnary :=
    (ComputableInPolyTime.fst _ _).comp hinput
  have hy : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1.1.2.1)
      encLine encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hinput)
  have hkey : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1.1.2.2)
      encLine encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hinput)
  have he : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ =>
        Cslib.Encoding.undelimit p.1.1.2.2) encLine encBits :=
    ComputableInPolyTime.undelimit.comp hkey
  have hn : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.2)
      encLine encNat := ComputableInPolyTime.snd _ _
  have hL : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => scLines p.1.1.1)
      encLine encUnary := by
    change ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => 2 * (p.1.1.1 + 2))
      encLine encUnary
    exact (ComputableInPolyTime.const 2).unary_mul'
      (hℓ.unary_add' (ComputableInPolyTime.const 2))
  have hj : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.2 % scLines p.1.1.1)
      encLine encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_mod' hn (ComputableInPolyTime.unary_to_binary.comp hL)) hL
      (fun p => (Nat.mod_lt _ (by simp [scLines])).le)
  have hanswers : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1)
      encLine encTranscript := ComputableInPolyTime.fst _ _
  have hwidth : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => scWidth p.1.1.1)
      encLine encUnary := by
    change ComputableInPolyTime (fun p => (p.1.1.1 + 1).size) encLine encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (hℓ.unary_add' (ComputableInPolyTime.const 1)))
  have hposFn := computableInPolyTime_queryPosition htab
  obtain ⟨F, hF, hFeq⟩ : ∃ F : exists_nonadaptive_scDecode_Input × (ℕ × (ℕ × ℕ)) → List Bool,
      ComputableInPolyTime F
        (encProd encInput (encProd encUnary (encProd encUnary encUnary))) encBits ∧
      ∀ (ℓ : ℕ) (y e : List Bool) (a c d : ℕ) (j : Fin (scLines ℓ)) (i : Fin (ℓ + 1))
        (b : Fin (scWidth ℓ)), j.val = a % scLines ℓ → i.val = c % (ℓ + 1) →
        b.val = d % scWidth ℓ →
        F ((ℓ, (y, e)), (a, (c, d))) = exists_nonadaptive_scDecode_queryPosition ℓ y e j i b :=
    ⟨_, hposFn, fun ℓ y e a c d j i b hj hi hb => by
      rcases j with ⟨j, hj'⟩
      rcases i with ⟨i, hi'⟩
      rcases b with ⟨b, hb'⟩
      simp only at hj hi hb
      subst hj hi hb
      rfl⟩
  have lift1 : ∀ {X : Type} {encX : X ↪ List Bool}
      {g : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ → X},
      ComputableInPolyTime g encLine encX →
      ComputableInPolyTime
        (fun q : ((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ => g q.1)
        encIdx encX := fun h => h.comp (ComputableInPolyTime.fst _ _)
  have lift2 : ∀ {X : Type} {encX : X ↪ List Bool}
      {g : ((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ → X},
      ComputableInPolyTime g encIdx encX →
      ComputableInPolyTime
        (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ => g q.1)
        encBit encX := fun h => h.comp (ComputableInPolyTime.fst _ _)
  have hidx : ComputableInPolyTime
      (fun q : ((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ => q.2)
      encIdx encUnary := ComputableInPolyTime.snd _ _
  have hbit : ComputableInPolyTime
      (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ => q.2)
      encBit encUnary := ComputableInPolyTime.snd _ _
  have hidxBit : ComputableInPolyTime
      (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ => q.1.2)
      encBit encUnary := lift2 hidx
  have hnodeBit : ComputableInPolyTime
      (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ =>
        (q.1.2 + 1).testBit q.2) encBit encBool :=
    ComputableInPolyTime.unary_testBit' (hidxBit.unary_add' (ComputableInPolyTime.const 1)) hbit
  have hrangeWidth : ComputableInPolyTime
      (fun q : ((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ =>
        List.range (scWidth q.1.1.1.1)) encIdx (encList encUnary) :=
    ComputableInPolyTime.range.comp (lift1 hwidth)
  have hnodeWord : ComputableInPolyTime
      (fun q : ((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ =>
        (List.range (scWidth q.1.1.1.1)).map fun b => (q.2 + 1).testBit b)
      encIdx encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrangeWidth hnodeBit
  have hctx : ComputableInPolyTime
      (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ =>
        (q.1.1.1.1.1, (q.1.1.1.1.2.1, Cslib.Encoding.undelimit q.1.1.1.1.2.2)))
      encBit encInput :=
    (lift2 (lift1 hℓ)).prod ((lift2 (lift1 hy)).prod (lift2 (lift1 he)))
  have hjb : ComputableInPolyTime
      (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ =>
        q.1.1.2 % scLines q.1.1.1.1.1) encBit encUnary := lift2 (lift1 hj)
  have htrans : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1)
      encLine encTranscript := ComputableInPolyTime.fst _ _
  have hansBit : ComputableInPolyTime
      (fun q : (((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ) × ℕ =>
        scDecodeAnswerBit
          (q.1.1.1, F ((q.1.1.1.1.1, (q.1.1.1.1.2.1, Cslib.Encoding.undelimit q.1.1.1.1.2.2)),
            (q.1.1.2 % scLines q.1.1.1.1.1, (q.1.2, q.2)))))
      encBit encBool :=
    hanswer.comp ((lift2 (lift1 htrans)).prod
      (hF.comp (hctx.prod (hjb.prod (hidxBit.prod hbit)))))
  have hansWord : ComputableInPolyTime
      (fun q : ((exists_nonadaptive_scDecode_Input × List Bool) × ℕ) × ℕ =>
        (List.range (scWidth q.1.1.1.1)).map fun b =>
          scDecodeAnswerBit
            (q.1.1, F ((q.1.1.1.1, (q.1.1.1.2.1,
              Cslib.Encoding.undelimit q.1.1.1.2.2)),
              (q.1.2 % scLines q.1.1.1.1, (q.2, b)))))
      encIdx encBits :=
    ComputableInPolyTime.mapToBitsWithInput hrangeWidth hansBit
  have hrangeNodes : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ =>
        List.range (p.1.1.1 + 1)) encLine (encList encUnary) :=
    ComputableInPolyTime.range.comp (hℓ.unary_add' (ComputableInPolyTime.const 1))
  have hmain := ComputableInPolyTime.mapWithInput hrangeNodes
    (f := fun (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ) (i : ℕ) =>
      ((List.range (scWidth p.1.1.1)).map fun b => (i + 1).testBit b,
       (List.range (scWidth p.1.1.1)).map fun b =>
          scDecodeAnswerBit
            (p.1, F ((p.1.1.1, (p.1.1.2.1, Cslib.Encoding.undelimit p.1.1.2.2)),
              (p.2 % scLines p.1.1.1, (i, b))))))
    (hnodeWord.prod hansWord)
  have heq : scDecodeLineSamples =
      fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ =>
        (List.range (p.1.1.1 + 1)).map fun i =>
          ((List.range (scWidth p.1.1.1)).map fun b => (i + 1).testBit b,
           (List.range (scWidth p.1.1.1)).map fun b =>
            scDecodeAnswerBit
              (p.1, F ((p.1.1.1, (p.1.1.2.1, Cslib.Encoding.undelimit p.1.1.2.2)),
                (p.2 % scLines p.1.1.1, (i, b))))) := by
    funext p
    rcases p with ⟨⟨⟨ℓ, y, key⟩, answers⟩, n⟩
    refine List.ext_getElem
      (by simp [scDecodeLineSamples])
      fun k h1 h2 => ?_
    simp only [scDecodeLineSamples,
      List.getElem_ofFn, List.getElem_map, List.getElem_range]
    refine Prod.ext (List.ext_getElem (by simp) fun m hm1 hm2 => by simp) ?_
    refine List.ext_getElem (by simp) fun m hm1 hm2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    congr 2
    symm
    apply hFeq
    · simp
    · have hk : k < ℓ + 1 := by simpa using h2
      exact (Nat.mod_eq_of_lt hk).symm
    · have hm : m < scWidth ℓ := by simpa using hm2
      exact (Nat.mod_eq_of_lt hm).symm
  rw [heq]
  exact hmain

/-- Decoding one transcript sample gives the oracle symbol at its interpolation point. -/
private theorem
    fieldOfBits_scDecodeAnswerBit_eq_scSymbol
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ) :
    let input := p.1.1
    let answers := p.1.2
    let ℓ := input.1
    let y := input.2.1
    let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
    let hw := Nat.ne_of_gt (scWidth_spec ℓ).1
    let j : Fin (scLines ℓ) := ⟨p.2 % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
    let node : Fin (ℓ + 1) → BinaryField (scWidth ℓ) := fun i =>
      (BinaryField.equivBits hw).symm fun b => (i.val + 1).testBit b.val
    let point : Fin ℓ → BinaryField (scWidth ℓ) := fun i =>
      BitString.bitVal _ (y.getD i.val false)
    let direction : Fin ℓ → BinaryField (scWidth ℓ) := fun i =>
      (BinaryField.equivBits hw).symm fun b =>
        e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false
    ∀ i : Fin (ℓ + 1),
      BinaryField.fieldOfBits (BinaryField.basis hw)
        (List.ofFn fun b : Fin (scWidth ℓ) =>
          scDecodeAnswerBit
            ((input, answers), exists_nonadaptive_scDecode_queryPosition ℓ y e j i b)) =
        scSymbol ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
          (point + node i • direction) := by
  classical
  rcases p with ⟨⟨⟨ℓ, y, key⟩, answers⟩, n⟩
  dsimp only
  let hw : scWidth ℓ ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
  let input : exists_nonadaptive_scDecode_Input := (ℓ, (y, key))
  let j : Fin (scLines ℓ) := ⟨n % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
  let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
  let node : Fin (ℓ + 1) → BinaryField (scWidth ℓ) := fun i =>
    (BinaryField.equivBits hw).symm fun b => (i.val + 1).testBit b.val
  let point : Fin ℓ → BinaryField (scWidth ℓ) := fun i =>
    BitString.bitVal _ (y.getD i.val false)
  let direction : Fin ℓ → BinaryField (scWidth ℓ) := fun i =>
    (BinaryField.equivBits hw).symm fun b =>
      e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false
  intro i
  rw [BinaryField.fieldOfBits_ofFn]
  apply congrArg (BinaryField.equivBits hw).symm
  funext b
  simp [scDecodeAnswerBit,
    exists_nonadaptive_scDecode_queryPosition]

/-- The fixed-width binary words for the interpolation nodes are distinct. -/
private theorem ofFn_equivFin_symm_succ_injective
    (ℓ : ℕ) :
    Function.Injective (fun i : Fin (ℓ + 1) =>
      List.ofFn ((BitString.equivFin (scWidth ℓ)).symm
        ⟨i.val + 1, by
          calc
            i.val + 1 ≤ ℓ + 1 := by omega
            _ < 2 ^ scWidth ℓ := by
              simpa [scWidth] using Nat.lt_size_self (ℓ + 1)⟩)) := by
  intro i j hij
  have hbits := List.ofFn_injective hij
  have hfin := congrArg (BitString.equivFin (scWidth ℓ)) hbits
  apply Fin.ext
  have hval : i.val + 1 = j.val + 1 := by
    simpa only [Equiv.apply_symm_apply] using congrArg Fin.val hfin
  omega

/-- The canonical fixed-width binary words are the sampled coordinate words. -/
private theorem ofFn_equivFin_symm_succ_eq_ofFn_testBit
    (ℓ : ℕ) (i : Fin (ℓ + 1)) :
    List.ofFn ((BitString.equivFin (scWidth ℓ)).symm
      ⟨i.val + 1, by
        calc
          i.val + 1 ≤ ℓ + 1 := by omega
          _ < 2 ^ scWidth ℓ := by
            simpa [scWidth] using Nat.lt_size_self (ℓ + 1)⟩) =
      List.ofFn (fun b : Fin (scWidth ℓ) => (i.val + 1).testBit b.val) := by
  congr 1
  funext b
  exact BitString.equivFin_symm_apply ⟨i.val + 1, by
    calc
      i.val + 1 ≤ ℓ + 1 := by omega
      _ < 2 ^ scWidth ℓ := by
        simpa [scWidth] using Nat.lt_size_self (ℓ + 1)⟩ b

set_option maxHeartbeats 800000 in
-- Normalizing the finite-field coordinates and their list representations exceeds the default
-- budget.
/-- The coordinate interpolant of the transcript samples evaluates to the field-table encoding of
`scLine`, and has the field width. -/
private theorem
    fieldOfBits_interpolateVal_scDecodeLineSamples
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ) :
    let input := p.1.1
    let answers := p.1.2
    let ℓ := input.1
    let y := input.2.1
    let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
    let hw := Nat.ne_of_gt (scWidth_spec ℓ).1
    let j : Fin (scLines ℓ) := ⟨p.2 % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
    BinaryField.fieldOfBits (BinaryField.basis hw)
        (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
          (scWidth ℓ)
          (scDecodeLineSamples p) []) =
        scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
          (fun i => BitString.bitVal _ (y.getD i.val false))
          (fun i => (BinaryField.equivBits hw).symm fun b =>
            e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) ∧
      (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
          (scWidth ℓ)
          (scDecodeLineSamples
            p) []).length =
        scWidth ℓ := by
  classical
  rcases p with ⟨⟨⟨ℓ, y, key⟩, answers⟩, n⟩
  dsimp only
  constructor
  · by_cases hℓ : ℓ = 0
    · subst ℓ
      let hw : scWidth 0 ≠ 0 := Nat.ne_of_gt (scWidth_spec 0).1
      let input : exists_nonadaptive_scDecode_Input := (0, (y, key))
      let j : Fin (scLines 0) := ⟨n % scLines 0, Nat.mod_lt _ (by simp [scLines])⟩
      let e := (exists_nonadaptive_scDecode_keyParts key).1
      let decode := BinaryField.fieldOfBits (BinaryField.basis hw)
      let node : Fin 1 → BinaryField (scWidth 0) := fun i =>
        (BinaryField.equivBits hw).symm fun b => (i.val + 1).testBit b.val
      let point : Fin 0 → BinaryField (scWidth 0) := fun i =>
        BitString.bitVal _ (y.getD i.val false)
      let direction : Fin 0 → BinaryField (scWidth 0) := fun i =>
        (BinaryField.equivBits hw).symm fun b =>
          e.getD (j.val * (0 * scWidth 0) + i.val * scWidth 0 + b.val) false
      let sampleValue : List Bool := List.ofFn fun b : Fin 1 =>
        scDecodeAnswerBit
          (((0, (y, key)), answers),
            exists_nonadaptive_scDecode_queryPosition 0 y e j ⟨0, by omega⟩ b)
      let table := BinaryField.fieldTable 1
      have htab : BinaryField.IsMulTable (BinaryField.basis hw) table := by
        simpa [table, scWidth] using BinaryField.isMulTable_fieldTable hw
      have hsamples :
          scDecodeLineSamples
              (((0, (y, key)), answers), n) = [([true], sampleValue)] := by
        simp [scDecodeLineSamples,
          sampleValue, e, j, scWidth, scLines]
      have hsampleValue : decode sampleValue =
          scSymbol 0 hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            (point + node ⟨0, by omega⟩ • direction) := by
        change BinaryField.fieldOfBits (BinaryField.basis hw)
            (List.ofFn fun b : Fin (scWidth 0) =>
              scDecodeAnswerBit
                (((0, (y, key)), answers),
                  exists_nonadaptive_scDecode_queryPosition 0 y e j ⟨0, by omega⟩ b)) = _
        rw [BinaryField.fieldOfBits_ofFn]
        apply congrArg (BinaryField.equivBits hw).symm
        funext b
        simp [scDecodeAnswerBit,
          exists_nonadaptive_scDecode_queryPosition, exists_nonadaptive_scDecode_answeredOracle,
          input, e, j, point, node, direction]
      have hnum0 : Cslib.HardnessEncoding.lagrangeNum table 1 [[true]] [true] [] = [true] := by
        simp [Cslib.HardnessEncoding.lagrangeNum]
      have hnum1 : Cslib.HardnessEncoding.lagrangeNum table 1 [[true]] [true] [true] = [true] := by
        simp [Cslib.HardnessEncoding.lagrangeNum]
      have hinv : decode (Cslib.HardnessEncoding.fieldInv table 1 [true]) = 1 := by
        unfold decode
        rw [Cslib.HardnessEncoding.fieldInv,
          BinaryField.fieldOfBits_fieldMul htab,
          Cslib.AffineDisperser.fieldOfBits_powerPred htab,
          BinaryField.fieldOfBits_one hw]
        norm_num
      have hinv' : BinaryField.fieldOfBits (BinaryField.basis hw)
          (Cslib.HardnessEncoding.fieldInv table 1 [true]) = 1 := by
        simpa only [decode] using hinv
      have hlagrange : decode
          (Cslib.HardnessEncoding.lagrangeVal table 1 [[true]] [true] []) = 1 := by
        unfold decode
        rw [Cslib.HardnessEncoding.lagrangeVal,
          BinaryField.fieldOfBits_fieldMul htab, hnum0, hnum1,
          BinaryField.fieldOfBits_one hw, hinv']
        simp
      have hlagrange' : decode
          (Cslib.HardnessEncoding.lagrangeVal table (scWidth 0) [[true]] [true] []) = 1 := by
        simpa [scWidth] using hlagrange
      have hinterp : decode (Cslib.HardnessEncoding.interpolateVal table 1
          [([true], sampleValue)] []) = decode sampleValue := by
        unfold decode
        change BinaryField.fieldOfBits (BinaryField.basis hw)
          (Cslib.HardnessEncoding.interpolateVal table (scWidth 0)
            [([true], sampleValue)] []) =
            BinaryField.fieldOfBits (BinaryField.basis hw) sampleValue
        rw [Cslib.HardnessEncoding.interpolateVal]
        simp only [List.map_cons, List.map_nil]
        rw [BinaryField.fieldOfBits_listXor]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          BinaryField.fieldOfBits_fieldMul htab, add_zero]
        change decode (Cslib.HardnessEncoding.lagrangeVal table (scWidth 0)
          [[true]] [true] []) * decode sampleValue = decode sampleValue
        rw [hlagrange', one_mul]
      have hline : scLine 0 hw (exists_nonadaptive_scDecode_answeredOracle input answers)
          point direction =
            scSymbol 0 hw (exists_nonadaptive_scDecode_answeredOracle input answers)
              (point + node ⟨0, by omega⟩ • direction) := by
        simp [scLine, node]
      calc
        decode (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth 0))
            (scWidth 0)
            (scDecodeLineSamples
              (((0, (y, key)), answers), n)) []) =
            decode (Cslib.HardnessEncoding.interpolateVal table 1
              [([true], sampleValue)] []) := by
                rw [hsamples]
                rfl
        _ = decode sampleValue := hinterp
        _ = scSymbol 0 hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            (point + node ⟨0, by omega⟩ • direction) := hsampleValue
        _ = scLine 0 hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            point direction := hline.symm
        _ = scLine 0 (Nat.ne_of_gt (scWidth_spec 0).1)
            (exists_nonadaptive_scDecode_answeredOracle (0, (y, key)) answers)
            (fun i => BitString.bitVal _ (y.getD i.val false))
            (fun i => (BinaryField.equivBits (Nat.ne_of_gt (scWidth_spec 0).1)).symm fun b =>
              e.getD (j.val * (0 * scWidth 0) + i.val * scWidth 0 + b.val) false) := by
                rfl
    · let hw : scWidth ℓ ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
      let input : exists_nonadaptive_scDecode_Input := (ℓ, (y, key))
      let j : Fin (scLines ℓ) := ⟨n % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
      let e := (exists_nonadaptive_scDecode_keyParts key).1
      let decode := BinaryField.fieldOfBits (BinaryField.basis hw)
      let node : Fin (ℓ + 1) → BinaryField (scWidth ℓ) := fun i =>
        (BinaryField.equivBits hw).symm fun b => (i.val + 1).testBit b.val
      let point : Fin ℓ → BinaryField (scWidth ℓ) := fun i =>
        BitString.bitVal _ (y.getD i.val false)
      let direction : Fin ℓ → BinaryField (scWidth ℓ) := fun i =>
        (BinaryField.equivBits hw).symm fun b =>
          e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false
      let nodes : List (Fin (ℓ + 1)) := List.finRange (ℓ + 1)
      let nodeWord : Fin (ℓ + 1) → List Bool := fun i =>
        List.ofFn ((BitString.equivFin (scWidth ℓ)).symm
          ⟨i.val + 1, by
            calc
              i.val + 1 ≤ ℓ + 1 := by omega
              _ < 2 ^ scWidth ℓ := by
                simpa [scWidth] using Nat.lt_size_self (ℓ + 1)⟩)
      let valueWord : Fin (ℓ + 1) → List Bool := fun i =>
        List.ofFn fun b : Fin (scWidth ℓ) =>
          scDecodeAnswerBit
            (((ℓ, (y, key)), answers),
              exists_nonadaptive_scDecode_queryPosition ℓ y e j i b)
      let embedding : Fin (ℓ + 1) ↪ List Bool :=
        ⟨nodeWord, ofFn_equivFin_symm_succ_injective ℓ⟩
      have hwidth : 2 ≤ scWidth ℓ := by
        have hsize : 2 ≤ Nat.size (ℓ + 1) := by
          calc
            2 = Nat.size 2 := by decide
            _ ≤ Nat.size (ℓ + 1) := Nat.size_le_size (by omega)
        simpa [scWidth] using hsize
      have hnodes : nodes.Nodup := by
        exact List.nodup_finRange _
      have hnodeWord (i : Fin (ℓ + 1)) : nodeWord i =
          List.ofFn (fun b : Fin (scWidth ℓ) => (i.val + 1).testBit b.val) := by
        exact ofFn_equivFin_symm_succ_eq_ofFn_testBit ℓ i
      have hvalue (i : Fin (ℓ + 1)) : decode (valueWord i) =
          scSymbol ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            (point + node i • direction) := by
        have hs :=
          fieldOfBits_scDecodeAnswerBit_eq_scSymbol
            (((ℓ, (y, key)), answers), n)
        simpa [decode, input, e, j, hw, point, node, direction, valueWord] using hs i
      have hnode (i : Fin (ℓ + 1)) : decode (nodeWord i) = node i := by
        change BinaryField.fieldOfBits (BinaryField.basis hw) (nodeWord i) = node i
        rw [hnodeWord, BinaryField.fieldOfBits_ofFn]
      have hnodesDecode : decode ∘ nodeWord = node := funext hnode
      have hvaluesDecode : decode ∘ valueWord = fun i =>
          scSymbol ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            (point + node i • direction) := funext hvalue
      have hsamples :
          scDecodeLineSamples
              (((ℓ, (y, key)), answers), n) =
            nodes.map fun i => (nodeWord i, valueWord i) := by
        simp only [scDecodeLineSamples]
        rw [List.ofFn_eq_map]
        apply List.map_congr_left
        intro i hi
        exact Prod.ext (hnodeWord i).symm rfl
      have hinterp :
          decode (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
            (scWidth ℓ) (nodes.map fun i => (nodeWord i, valueWord i)) []) =
            (Lagrange.interpolate nodes.toFinset (decode ∘ nodeWord)
              (decode ∘ valueWord)).eval (decode []) := by
        exact Cslib.HardnessEncoding.fieldOfBits_interpolateVal hwidth
          (BinaryField.isMulTable_fieldTable hw) embedding nodes hnodes valueWord []
      have hnodeSet : nodes.toFinset = Finset.univ := by simp [nodes]
      have hzero : decode [] = 0 := by simp [decode]
      have hcoeff (i : Fin (ℓ + 1)) :
          (Lagrange.basis Finset.univ node i).eval 0 =
            ∏ k ∈ Finset.univ.erase i, node k / (node k - node i) := by
        rw [Lagrange.eval_basis]
        apply Finset.prod_congr rfl
        intro k hk
        calc
          (0 - node k) / (node i - node k) =
              (-(node k - node i))⁻¹ * -node k := by
            rw [show node i - node k = -(node k - node i) by ring, zero_sub,
              div_eq_mul_inv]
            ring
          _ = -(node k - node i)⁻¹ * -node k := by rw [inv_neg]
          _ = node k * (node k - node i)⁻¹ := by ring
          _ = node k / (node k - node i) := by rw [div_eq_mul_inv]
      have hlagrange :
          (Lagrange.interpolate nodes.toFinset (decode ∘ nodeWord)
            (decode ∘ valueWord)).eval (decode []) =
            scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
              point direction := by
        rw [hnodeSet, hzero, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
          hnodesDecode, hvaluesDecode, scLine]
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff i, mul_comm]
      calc
        decode (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
            (scWidth ℓ)
            (scDecodeLineSamples
              (((ℓ, (y, key)), answers), n)) []) =
            decode (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
              (scWidth ℓ) (nodes.map fun i => (nodeWord i, valueWord i)) []) := by rw [hsamples]
        _ = (Lagrange.interpolate nodes.toFinset (decode ∘ nodeWord)
            (decode ∘ valueWord)).eval (decode []) := hinterp
        _ = scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            point direction := hlagrange
        _ = scLine ℓ (Nat.ne_of_gt (scWidth_spec ℓ).1)
            (exists_nonadaptive_scDecode_answeredOracle (ℓ, (y, key)) answers)
            (fun i => BitString.bitVal _ (y.getD i.val false))
            (fun i => (BinaryField.equivBits (Nat.ne_of_gt (scWidth_spec ℓ).1)).symm fun b =>
              (exists_nonadaptive_scDecode_keyParts key).1.getD
                (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) := by
              rfl
  · simp [Cslib.HardnessEncoding.interpolateVal]

/-- Comparing the coordinate interpolant with the width-bit representation of the field element
`1` gives the answer bit of the line. -/
private theorem scDecodeLineResult_eq_decide_interpolateVal
    (p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ)
    (hinterp :
      let input := p.1.1
      let answers := p.1.2
      let ℓ := input.1
      let y := input.2.1
      let e := (exists_nonadaptive_scDecode_keyParts input.2.2).1
      let hw := Nat.ne_of_gt (scWidth_spec ℓ).1
      let j : Fin (scLines ℓ) := ⟨p.2 % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
      BinaryField.fieldOfBits (BinaryField.basis hw)
          (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
            (scWidth ℓ)
            (scDecodeLineSamples p) []) =
          scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            (fun i => BitString.bitVal _ (y.getD i.val false))
            (fun i => (BinaryField.equivBits hw).symm fun b =>
              e.getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) ∧
        (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
            (scWidth ℓ)
            (scDecodeLineSamples
              p) []).length =
          scWidth ℓ) :
    scDecodeLineResult p =
      decide (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable
        (scWidth p.1.1.1)) (scWidth p.1.1.1)
        (scDecodeLineSamples p) [] =
        scDecodeOneBits p) := by
  classical
  rcases p with ⟨⟨⟨ℓ, y, key⟩, answers⟩, n⟩
  let hw : scWidth ℓ ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
  let input : exists_nonadaptive_scDecode_Input := (ℓ, (y, key))
  let j : Fin (scLines ℓ) := ⟨n % scLines ℓ, Nat.mod_lt _ (by simp [scLines])⟩
  let out := Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable (scWidth ℓ))
    (scWidth ℓ)
    (scDecodeLineSamples
      ((input, answers), n)) []
  let one := true :: List.replicate (scWidth ℓ - 1) false
  have hfield : BinaryField.fieldOfBits (BinaryField.basis hw) out =
      scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
        (fun i => BitString.bitVal _ (y.getD i.val false))
        (fun i => (BinaryField.equivBits hw).symm fun b =>
          (exists_nonadaptive_scDecode_keyParts key).1.getD
            (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) := by
    simpa [out, input, j] using hinterp.1
  have hlen : out.length = scWidth ℓ := by
    simpa [out] using hinterp.2
  have honeCoord (i : Fin (scWidth ℓ)) :
      BinaryField.equivBits hw (1 : BinaryField (scWidth ℓ)) i =
        one.getD i.val false := by
    rw [← BinaryField.fieldOfBits_one hw]
    rw [BinaryField.equivBits_fieldOfBits]
    by_cases hz : i.val = 0
    · have hi : i = ⟨0, Nat.pos_of_ne_zero hw⟩ := Fin.ext (by simpa using hz)
      subst i
      simp [one]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hkm : k < scWidth ℓ - 1 := by omega
      rw [hk]
      change List.getD [true] (k + 1) false =
        List.getD (true :: List.replicate (scWidth ℓ - 1) false) (k + 1) false
      have hleft : List.getD [true] (k + 1) false = false := by simp
      have hright :
          List.getD (true :: List.replicate (scWidth ℓ - 1) false) (k + 1) false = false := by
        rw [List.getD_cons_succ]
        exact List.getD_replicate (x := false) (y := false) (i := k)
          (n := scWidth ℓ - 1) hkm
      rw [hleft, hright]
  have honeField : BinaryField.fieldOfBits (BinaryField.basis hw) one = 1 := by
    apply (BinaryField.equivBits hw).injective
    funext i
    rw [BinaryField.equivBits_fieldOfBits]
    exact (honeCoord i).symm
  have honeLength : one.length = scWidth ℓ := by
    simp [one]
    omega
  have hfield_injective {a b : List Bool} (ha : a.length = scWidth ℓ)
      (hb : b.length = scWidth ℓ)
      (hab : BinaryField.fieldOfBits (BinaryField.basis hw) a =
        BinaryField.fieldOfBits (BinaryField.basis hw) b) : a = b := by
    apply List.ext_getElem (by omega)
    intro k hka hkb
    have hkw : k < scWidth ℓ := by omega
    have hbit := congrArg (fun z => BinaryField.equivBits hw z ⟨k, hkw⟩) hab
    rw [BinaryField.equivBits_fieldOfBits, BinaryField.equivBits_fieldOfBits] at hbit
    simpa only [List.getD_eq_getElem _ _ hka, List.getD_eq_getElem _ _ hkb] using hbit
  have hline_one :
      scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
          (fun i => BitString.bitVal _ (y.getD i.val false))
          (fun i => (BinaryField.equivBits hw).symm fun b =>
            (exists_nonadaptive_scDecode_keyParts key).1.getD
              (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) = 1 ↔
        out = one := by
    constructor
    · intro h
      apply hfield_injective hlen honeLength
      rw [hfield, h, honeField]
    · intro h
      rw [← hfield, h, honeField]
  change
    (if hw' : scWidth ℓ = 0 then false else
      decide (scLine ℓ hw' (exists_nonadaptive_scDecode_answeredOracle input answers)
        (fun i => BitString.bitVal _ (y.getD i.val false))
        (fun i => (BinaryField.equivBits hw').symm fun b =>
          (exists_nonadaptive_scDecode_keyParts key).1.getD
            (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) = 1)) =
      decide (out = one)
  rw [dite_eq_right hw]
  exact Bool.decide_congr hline_one

/-- The answer bit of one line is computable in polynomial time: evaluate the field-table
interpolation and test it against the field element `1`, using the transcript-membership program
`scDecodeAnswerBit`. -/
private theorem computableInPolyTime_scDecodeLineResult
    (hanswer : ComputableInPolyTime
      scDecodeAnswerBit
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits)
      encBool) :
    ComputableInPolyTime
      scDecodeLineResult
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encBits) encNat)
      encBool := by
  let encInput := encProd encUnary (encProd encBits encBits)
  let encTranscript := encProd encInput encBits
  let encLineInput := encProd encTranscript encNat
  have hinput : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1.1)
      encLineInput encInput :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hℓ : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => p.1.1.1)
      encLineInput encUnary :=
    (ComputableInPolyTime.fst _ _).comp hinput
  have hwidth : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ => scWidth p.1.1.1)
      encLineInput encUnary := by
    change ComputableInPolyTime (fun p => (p.1.1.1 + 1).size) encLineInput encUnary
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (hℓ.unary_add' (ComputableInPolyTime.const 1)))
  have htabInput : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input =>
        BinaryField.fieldTable (scWidth p.1)) encInput BinaryField.encTable :=
    computableInPolyTime_fieldTable_scWidth
  have htabLine : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ =>
        BinaryField.fieldTable (scWidth p.1.1.1)) encLineInput BinaryField.encTable :=
    htabInput.comp hinput
  have hsamples :=
    computableInPolyTime_scDecodeLineSamples
      hanswer htabInput
  have hinterp := Cslib.HardnessEncoding.computableInPolyTime_interpolateVal
    htabLine hwidth hsamples (ComputableInPolyTime.const [])
  have honeTail : ComputableInPolyTime
      (fun p : (exists_nonadaptive_scDecode_Input × List Bool) × ℕ =>
        List.replicate (scWidth p.1.1.1 - 1) false) encLineInput encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (hwidth.unary_sub' (ComputableInPolyTime.const 1))
  have honeBits : ComputableInPolyTime
      scDecodeOneBits
      encLineInput encBits := by
    change ComputableInPolyTime (fun p => true :: List.replicate (scWidth p.1.1.1 - 1) false)
      encLineInput encBits
    exact ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) honeTail
  have heq : scDecodeLineResult =
      (fun p => decide (Cslib.HardnessEncoding.interpolateVal (BinaryField.fieldTable
        (scWidth p.1.1.1)) (scWidth p.1.1.1)
        (scDecodeLineSamples p) [] =
        scDecodeOneBits p)) := by
    funext p
    exact scDecodeLineResult_eq_decide_interpolateVal p
      (fieldOfBits_interpolateVal_scDecodeLineSamples p)
  rw [heq]
  exact ComputableInPolyTime.decide_eq' hinterp honeBits

/-- The field-table interpolation and Boolean majority are computable in polynomial time from the
transcript of oracle answers. -/
private theorem computableInPolyTime_scDecodeCombine :
    ComputableInPolyTime exists_nonadaptive_scDecode_combine
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBool := by
  classical
  let encInput := encProd encUnary (encProd encBits encBits)
  let encTranscript := encProd encInput encBits
  have hanswer := computableInPolyTime_scDecodeAnswerBit
    computableInPolyTime_scDecodeQueryCount computableInPolyTime_scDecodeQuery
  have hline := computableInPolyTime_scDecodeLineResult hanswer
  have hlines : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × List Bool => scLines p.1.1)
      encTranscript encUnary := by
    change ComputableInPolyTime (fun p : exists_nonadaptive_scDecode_Input × List Bool =>
      2 * (p.1.1 + 2)) encTranscript encUnary
    fun_prop
  have hrange : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × List Bool => List.range (scLines p.1.1))
      encTranscript (encList encNat) := ComputableInPolyTime.range_binary.comp hlines
  have hcount : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × List Bool =>
        (List.range (scLines p.1.1)).countP (fun j =>
          scDecodeLineResult (p, j)))
      encTranscript encUnary :=
    ComputableInPolyTime.countPWithInput hrange hline
  have htwiceCount : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × List Bool =>
        2 * (List.range (scLines p.1.1)).countP (fun j =>
          scDecodeLineResult (p, j)))
      encTranscript encUnary :=
    (ComputableInPolyTime.const 2).unary_mul' hcount
  have hmajority : ComputableInPolyTime
      (fun p : exists_nonadaptive_scDecode_Input × List Bool =>
        decide (scLines p.1.1 < 2 * (List.range (scLines p.1.1)).countP (fun j =>
          scDecodeLineResult (p, j))))
      encTranscript encBool := by
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hlines)
      (ComputableInPolyTime.unary_to_binary.comp htwiceCount)
  have heq : exists_nonadaptive_scDecode_combine = (fun p :
      exists_nonadaptive_scDecode_Input × List Bool =>
        decide (scLines p.1.1 < 2 * (List.range (scLines p.1.1)).countP (fun j =>
          scDecodeLineResult
            (p, j)))) := by
    funext p
    rcases p with ⟨input, answers⟩
    let ℓ := input.1
    have hw : scWidth ℓ ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
    have hcard : (List.range (scLines ℓ)).countP (fun j =>
        scDecodeLineResult
          ((input, answers), j)) =
        (Finset.univ.filter fun j : Fin (scLines ℓ) =>
          scLine ℓ hw (exists_nonadaptive_scDecode_answeredOracle input answers)
            (fun i => BitString.bitVal _ (input.2.1.getD i.val false))
            (fun i => (BinaryField.equivBits hw).symm fun b =>
              (exists_nonadaptive_scDecode_keyParts input.2.2).1.getD
                (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) = 1).card := by
      rw [List.countP_range_eq_card_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold scDecodeLineResult
      rw [dite_eq_right hw]
      simp only [decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt j.isLt]
    simp only [exists_nonadaptive_scDecode_combine, scDecode]
    rw [dite_eq_right (Nat.ne_of_gt (scWidth_spec input.1).1)]
    rw [← hcard]
  rw [heq]
  exact hmajority

/-- The scheduled transcript has one position for each line, interpolation node, and field
bit. -/
private theorem scDecodeQuery_layout :
    ∀ (ℓ : ℕ) (y e a : List Bool) (j : Fin (scLines ℓ))
      (i : Fin (ℓ + 1)) (b : Fin (scWidth ℓ)),
      exists_nonadaptive_scDecode_query
          ((ℓ, (y, encProd encBits encBits (e, a))),
            j.val * ((ℓ + 1) * scWidth ℓ) + i.val * scWidth ℓ + b.val) =
        exists_nonadaptive_scDecode_queryPosition ℓ y e j i b ∧
      j.val * ((ℓ + 1) * scWidth ℓ) + i.val * scWidth ℓ + b.val <
        exists_nonadaptive_scDecode_queryCount ((ℓ, (y, encProd encBits encBits (e, a)))) := by
  intro ℓ y e a j i b
  classical
  let w := scWidth ℓ
  let block := (ℓ + 1) * w
  let rem := i.val * w + b.val
  let q := j.val * block + rem
  let input : exists_nonadaptive_scDecode_Input :=
    (ℓ, (y, encProd encBits encBits (e, a)))
  have hwpos : 0 < w := (scWidth_spec ℓ).1
  have hw : w ≠ 0 := Nat.ne_of_gt hwpos
  have hblock : 0 < block := Nat.mul_pos (Nat.zero_lt_succ ℓ) hwpos
  have hrem : rem < block := by
    dsimp [rem, block]
    calc
      i.val * w + b.val < i.val * w + w := Nat.add_lt_add_left b.isLt _
      _ = (i.val + 1) * w := by ring
      _ ≤ (ℓ + 1) * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)
  have hquotLine : q / block = j.val := by
    dsimp [q]
    rw [Nat.mul_comm j.val block, Nat.mul_add_div hblock,
      Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hcoord : j.val * block = w * ((ℓ + 1) * j.val) := by
    dsimp [block]
    ring
  have hquotCoord : q / w = (ℓ + 1) * j.val + i.val := by
    dsimp [q, rem]
    rw [hcoord, Nat.mul_add_div hwpos]
    have hremdiv : (i.val * w + b.val) / w = i.val := by
      rw [Nat.mul_comm i.val w, Nat.mul_add_div hwpos,
        Nat.div_eq_of_lt b.isLt]
      simp
    rw [hremdiv]
  have hline : q / block % scLines ℓ = j.val := by
    rw [hquotLine, Nat.mod_eq_of_lt j.isLt]
  have hcoordMod : q / w % (ℓ + 1) = i.val := by
    rw [hquotCoord, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hbit : q % w = b.val := by
    have hmul : j.val * block + i.val * w = w * ((ℓ + 1) * j.val + i.val) := by
      dsimp [block]
      ring
    dsimp [q, rem]
    rw [← Nat.add_assoc, hmul, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  have hq : q < exists_nonadaptive_scDecode_queryCount input := by
    have hq' : q < scLines ℓ * block := by
      dsimp [q]
      calc
        j.val * block + rem < j.val * block + block := Nat.add_lt_add_left hrem _
        _ = (j.val + 1) * block := by ring
        _ ≤ scLines ℓ * block := Nat.mul_le_mul_right block
          (Nat.succ_le_of_lt j.isLt)
    simpa [exists_nonadaptive_scDecode_queryCount, input, block, Nat.mul_assoc] using hq'
  have hq'' :
      j.val * ((ℓ + 1) * w) + i.val * w + b.val <
        exists_nonadaptive_scDecode_queryCount
          ((ℓ, (y, encProd encBits encBits (e, a)))) := by
    calc
      j.val * ((ℓ + 1) * w) + i.val * w + b.val = q := by
        simp [q, rem, block, Nat.add_assoc]
      _ < exists_nonadaptive_scDecode_queryCount input := hq
      _ = exists_nonadaptive_scDecode_queryCount
          ((ℓ, (y, encProd encBits encBits (e, a)))) := rfl
  have hkey := scDecodeKeyParts_encProd e a
  have hkey' :
      exists_nonadaptive_scDecode_keyParts (Cslib.Encoding.delimit e ++ a) = (e, a) := by
    simpa [Cslib.Encoding.encProd] using hkey
  have hqfinal :
      j.val * ((ℓ + 1) * w) + i.val * w + b.val < scLines ℓ * (ℓ + 1) * w := by
    simpa [exists_nonadaptive_scDecode_queryCount, Nat.mul_assoc] using hq''
  refine ⟨?_, hq''⟩
  simp only [exists_nonadaptive_scDecode_query, exists_nonadaptive_scDecode_queryCount,
    hqfinal, ↓reduceIte, ne_eq, hw, not_false_eq_true, ↓reduceDIte, encProd_apply,
    encBits_apply, hkey', w]
  congr 1
  · apply Fin.ext
    simpa [q, rem, block, w, Nat.add_assoc] using hline
  · apply Fin.ext
    simpa [q, rem, block, w, Nat.add_assoc] using hcoordMod
  · apply Fin.ext
    simpa [q, rem, block, w, Nat.add_assoc] using hbit

/-- The transcript returned by the scheduled queries reconstructs all symbols that `scDecode`
reads from its oracle. -/
private theorem scDecodeCombine_transcript_eq_scDecode
    (hkey : ∀ e a : List Bool,
      exists_nonadaptive_scDecode_keyParts (encProd encBits encBits (e, a)) = (e, a))
    (hquery : ∀ (ℓ : ℕ) (y e a : List Bool) (j : Fin (scLines ℓ))
      (i : Fin (ℓ + 1)) (b : Fin (scWidth ℓ)),
      exists_nonadaptive_scDecode_query
          ((ℓ, (y, encProd encBits encBits (e, a))),
            j.val * ((ℓ + 1) * scWidth ℓ) + i.val * scWidth ℓ + b.val) =
        exists_nonadaptive_scDecode_queryPosition ℓ y e j i b ∧
      j.val * ((ℓ + 1) * scWidth ℓ) + i.val * scWidth ℓ + b.val <
        exists_nonadaptive_scDecode_queryCount ((ℓ, (y, encProd encBits encBits (e, a))))) :
    ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool),
      exists_nonadaptive_scDecode_combine
          ((ℓ, (y, encProd encBits encBits (e, a))),
            truthTableAnswers
              (exists_nonadaptive_scDecode_query ⁻¹' D)
              exists_nonadaptive_scDecode_queryCount
              (ℓ, (y, encProd encBits encBits (e, a)))) =
        scDecode D ℓ y e := by
  intro D ℓ y e a
  classical
  let input : exists_nonadaptive_scDecode_Input :=
    (ℓ, (y, encProd encBits encBits (e, a)))
  let answers : List Bool := truthTableAnswers
    (exists_nonadaptive_scDecode_query ⁻¹' D)
    exists_nonadaptive_scDecode_queryCount input
  let oracle := exists_nonadaptive_scDecode_answeredOracle input answers
  have hget (q : ℕ) (hq : q < exists_nonadaptive_scDecode_queryCount input) :
      answers.getD q false = decide (exists_nonadaptive_scDecode_query (input, q) ∈ D) := by
    rw [List.getD_eq_getElem _ _ (by simpa [answers] using hq)]
    simp [answers, truthTableAnswers]
  have horacle (q : ℕ) (hq : q < exists_nonadaptive_scDecode_queryCount input) :
      exists_nonadaptive_scDecode_query (input, q) ∈ oracle ↔
        exists_nonadaptive_scDecode_query (input, q) ∈ D := by
    change (∃ q', q' < exists_nonadaptive_scDecode_queryCount input ∧
      exists_nonadaptive_scDecode_query (input, q') =
        exists_nonadaptive_scDecode_query (input, q) ∧ answers.getD q' false = true) ↔ _
    constructor
    · rintro ⟨q', hq', heq, hanswer⟩
      have hdec : decide (exists_nonadaptive_scDecode_query (input, q') ∈ D) = true := by
        calc
          _ = answers.getD q' false := (hget q' hq').symm
          _ = true := hanswer
      rw [← heq]
      exact of_decide_eq_true hdec
    · intro hmem
      refine ⟨q, hq, rfl, ?_⟩
      simpa [hmem] using hget q hq
  let hw : scWidth ℓ ≠ 0 := Nat.ne_of_gt (scWidth_spec ℓ).1
  let point : Fin ℓ → BinaryField (scWidth ℓ) := fun k =>
    BitString.bitVal _ (y.getD k.val false)
  let direction : Fin (scLines ℓ) → Fin ℓ → BinaryField (scWidth ℓ) := fun j k =>
    (BinaryField.equivBits hw).symm fun c =>
      e.getD (j.val * (ℓ * scWidth ℓ) + k.val * scWidth ℓ + c.val) false
  let node : Fin (ℓ + 1) → BinaryField (scWidth ℓ) := fun i =>
    (BinaryField.equivBits hw).symm fun c => (i.val + 1).testBit c.val
  have hsymbol (j : Fin (scLines ℓ)) (i : Fin (ℓ + 1)) :
      scSymbol ℓ hw oracle (point + node i • direction j) =
        scSymbol ℓ hw D (point + node i • direction j) := by
    apply (BinaryField.equivBits hw).injective
    funext b
    have hq := hquery ℓ y e a j i b
    have hpos :
        exists_nonadaptive_scDecode_query
            (input, j.val * ((ℓ + 1) * scWidth ℓ) + i.val * scWidth ℓ + b.val) =
          scPosition ℓ hw (point + node i • direction j) b := by
      simpa [exists_nonadaptive_scDecode_queryPosition, input, point, node, direction, hw]
        using hq.1
    have hm := horacle _ hq.2
    rw [hpos] at hm
    simpa [scSymbol] using hm
  have hline (j : Fin (scLines ℓ)) :
      scLine ℓ hw oracle point (direction j) = scLine ℓ hw D point (direction j) := by
    unfold scLine
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsymbol j i]
  have hfilter :
      (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw oracle
          (fun k => BitString.bitVal _ (y.getD k.val false))
          (fun k => (BinaryField.equivBits hw).symm fun c =>
            e.getD (j.val * (ℓ * scWidth ℓ) + k.val * scWidth ℓ + c.val) false) = 1) =
      (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D
          (fun k => BitString.bitVal _ (y.getD k.val false))
          (fun k => (BinaryField.equivBits hw).symm fun c =>
            e.getD (j.val * (ℓ * scWidth ℓ) + k.val * scWidth ℓ + c.val) false) = 1) := by
    apply Finset.filter_congr
    intro j hj
    change scLine ℓ hw oracle point (direction j) = 1 ↔
      scLine ℓ hw D point (direction j) = 1
    rw [hline j]
  change scDecode oracle ℓ y
    (exists_nonadaptive_scDecode_keyParts (encProd encBits encBits (e, a))).1 =
      scDecode D ℓ y e
  rw [hkey e a]
  by_cases hw0 : scWidth ℓ = 0
  · simp [scDecode, hw0]
  · have hcard := congrArg Finset.card hfilter
    have hdec := congrArg (fun n => decide (scLines ℓ < 2 * n)) hcard
    simpa [scDecode, hw0] using hdec

/-- The decoder is a nonadaptive procedure: one procedure computes `scDecode` on `(ℓ, (y, key))`
for every key made of a word `e` and any advice word. It asks, for every line and every node, the
`w` positions of the symbol at the node; the arithmetic of `GF(2 ^ w)` is done with the tables of
the field. -/
theorem exists_nonadaptive_scDecode :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBool,
      ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool),
        P.run D (ℓ, y, encProd encBits encBits (e, a)) = scDecode D ℓ y e := by
  have hcount := computableInPolyTime_scDecodeQueryCount
  have hquery := computableInPolyTime_scDecodeQuery
  have hcombine := computableInPolyTime_scDecodeCombine
  let P : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBool :=
    { count := exists_nonadaptive_scDecode_queryCount
      query := exists_nonadaptive_scDecode_query
      combine := exists_nonadaptive_scDecode_combine
      count_polyTime := hcount
      query_polyTime := hquery
      combine_polyTime := hcombine }
  refine ⟨P, ?_⟩
  intro D ℓ y e a
  change exists_nonadaptive_scDecode_combine
      ((ℓ, (y, encProd encBits encBits (e, a))),
        truthTableAnswers (exists_nonadaptive_scDecode_query ⁻¹' D)
          exists_nonadaptive_scDecode_queryCount
          (ℓ, (y, encProd encBits encBits (e, a)))) = scDecode D ℓ y e
  exact scDecodeCombine_transcript_eq_scDecode
    (fun e a => scDecodeKeyParts_encProd e a)
    scDecodeQuery_layout D ℓ y e a

/-! ### Counting -/

/-- The code word at the position of a point `x` and a bit index `i` is the bit `i` of the value
of the low-degree extension at `x`. -/
theorem scCode_scPosition (ℓ : ℕ) (hw : scWidth ℓ ≠ 0) (T : List Bool)
    (x : Fin ℓ → BinaryField (scWidth ℓ)) (i : Fin (scWidth ℓ)) :
    scCode (ℓ, T, scPosition ℓ hw x i) =
      BinaryField.equivBits hw (MvPolynomial.eval x (scExtension _ ℓ T)) i := by
  classical
  let w := scWidth ℓ
  let pre := (List.ofFn fun j : Fin ℓ => List.ofFn (BinaryField.equivBits hw (x j))).flatten
  let index : Fin (2 ^ w.size) :=
    ⟨i.val, i.isLt.trans (Nat.lt_size_self w)⟩
  let suffixBits := (BitString.equivFin w.size).symm index
  let suffix := List.ofFn suffixBits
  have hprefixLen : pre.length = ℓ * w := by
    simp [pre, w, List.length_flatten, List.map_ofFn, Function.comp_def]
  have hprefixBit (j : Fin ℓ) (b : Fin w) :
      pre.getD (j.val * w + b.val) false = BinaryField.equivBits hw (x j) b := by
    have hrow := BitString.listRow_flatten_ofFn
      (width := w)
      (rows := fun k : Fin ℓ => List.ofFn (BinaryField.equivBits hw (x k)))
      (hrows := fun _ => by simp [w]) j
    rw [← BitString.getD_listRow (word := pre) b.isLt, hrow]
    simp [w]
  have hprefixIndex (j : Fin ℓ) (b : Fin w) :
      j.val * w + b.val < pre.length := by
    have hlt : j.val * w + b.val < (j.val + 1) * w := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left b.isLt _
    rw [hprefixLen]
    exact hlt.trans_le (Nat.mul_le_mul_right w (Nat.succ_le_of_lt j.isLt))
  have htailBit (b : Fin w.size) :
      (scPosition ℓ hw x i).getD (ℓ * w + b.val) false = suffixBits b := by
    rw [show scPosition ℓ hw x i = pre ++ suffix by
      simp [scPosition, pre, suffix, suffixBits, index, w]]
    rw [List.getD_append_right _ _ _ _ (by rw [hprefixLen]; exact Nat.le_add_right _ _)]
    rw [hprefixLen]
    simp only [Nat.add_sub_cancel_left]
    change (List.ofFn suffixBits).getD b.val false = suffixBits b
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hindex : BitString.equivFin w.size
      (fun b : Fin w.size => (scPosition ℓ hw x i).getD (ℓ * w + b.val) false) = index := by
    rw [show (fun b : Fin w.size => (scPosition ℓ hw x i).getD (ℓ * w + b.val) false) =
      suffixBits from funext htailBit]
    exact (BitString.equivFin w.size).apply_symm_apply index
  have hindexVal : (BitString.equivFin w.size
      (fun b : Fin w.size => (scPosition ℓ hw x i).getD (ℓ * w + b.val) false) : ℕ) = i.val := by
    exact congrArg Fin.val hindex
  have hindexLt : (BitString.equivFin w.size
      (fun b : Fin w.size => (scPosition ℓ hw x i).getD (ℓ * w + b.val) false)).val < w := by
    rw [hindexVal]
    exact i.isLt
  have hpoint : (fun j : Fin ℓ => (BinaryField.equivBits hw).symm
      (fun b : Fin w => (scPosition ℓ hw x i).getD (j.val * w + b.val) false)) = x := by
    funext j
    apply (BinaryField.equivBits hw).injective
    simp only [AddEquiv.apply_symm_apply]
    funext b
    rw [show scPosition ℓ hw x i = pre ++ suffix by
      simp [scPosition, pre, suffix, suffixBits, index, w],
      List.getD_append _ _ _ _ (hprefixIndex j b), hprefixBit]
  have hcodeIndex : (⟨(BitString.equivFin w.size
      (fun b : Fin w.size => (scPosition ℓ hw x i).getD (ℓ * w + b.val) false)).val,
      hindexLt⟩ : Fin w) = i := by
    apply Fin.ext
    exact hindexVal
  rw [scCode_eq_proj]
  dsimp only
  rw [dite_eq_right hw, dite_eq_left hindexLt, hpoint, hcodeIndex]

private lemma card_scSymbol_ne_le_position_length (ℓ : ℕ) (hw : scWidth ℓ ≠ 0)
    (x : Fin ℓ → BinaryField (scWidth ℓ)) (i : Fin (scWidth ℓ)) :
    (scPosition ℓ hw x i).length = scLength ℓ := by
  simp [scPosition, scLength, List.length_flatten, List.map_ofFn, Function.comp_def]

private lemma card_scSymbol_ne_le_position_inj (ℓ : ℕ) (hw : scWidth ℓ ≠ 0)
    {x y : Fin ℓ → BinaryField (scWidth ℓ)} {i j : Fin (scWidth ℓ)}
    (h : scPosition ℓ hw x i = scPosition ℓ hw y j) : x = y := by
  have hlenx :
      ((List.ofFn fun k : Fin ℓ => List.ofFn (BinaryField.equivBits hw (x k))).flatten).length =
        ℓ * scWidth ℓ := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  have hleny :
      ((List.ofFn fun k : Fin ℓ => List.ofFn (BinaryField.equivBits hw (y k))).flatten).length =
        ℓ * scWidth ℓ := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  have hpre :
      (List.ofFn fun k : Fin ℓ => List.ofFn (BinaryField.equivBits hw (x k))).flatten =
        (List.ofFn fun k : Fin ℓ => List.ofFn (BinaryField.equivBits hw (y k))).flatten := by
    have hh := congrArg (List.take (ℓ * scWidth ℓ)) h
    simpa [scPosition, hlenx, hleny] using hh
  funext k
  apply (BinaryField.equivBits hw).injective
  apply List.ofFn_inj.mp
  have hr := congrArg (Cslib.BitString.listRow (scWidth ℓ) k.val) hpre
  rw [Cslib.BitString.listRow_flatten_ofFn
    (rows := fun r : Fin ℓ => List.ofFn (BinaryField.equivBits hw (x r)))
    (hrows := fun _ => by rw [List.length_ofFn]) k,
    Cslib.BitString.listRow_flatten_ofFn
    (rows := fun r : Fin ℓ => List.ofFn (BinaryField.equivBits hw (y r)))
    (hrows := fun _ => by rw [List.length_ofFn]) k] at hr
  exact hr

open Classical in
private lemma card_scSymbol_ne_le_wrong_bit (D : Set (List Bool)) (ℓ : ℕ)
    (hw : scWidth ℓ ≠ 0) (f : BooleanFunction ℓ) (x : Fin ℓ → BinaryField (scWidth ℓ))
    (h : scSymbol ℓ hw D x ≠ MvPolynomial.eval x (scExtension _ ℓ (truthTable f))) :
    ∃ i : Fin (scWidth ℓ),
      decide (scPosition ℓ hw x i ∈ D) ≠
        scCode (ℓ, truthTable f, scPosition ℓ hw x i) := by
  have hb : BinaryField.equivBits hw (scSymbol ℓ hw D x) ≠
      BinaryField.equivBits hw (MvPolynomial.eval x (scExtension _ ℓ (truthTable f))) := by
    intro he
    exact h ((BinaryField.equivBits hw).injective he)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  refine ⟨i, ?_⟩
  rw [scCode_scPosition]
  simpa [scSymbol] using hi

open Classical in
/-- A wrong symbol has a wrong bit at a position of the code: if `D` differs from the code word of
`f` on at most a `1 / scInverse ℓ` fraction of the positions, the symbols read from `D` differ
from the low-degree extension of `f` on at most a `1 / (16 (ℓ + 1))` fraction of the points. -/
theorem card_scSymbol_ne_le (D : Set (List Bool)) (ℓ : ℕ) (hw : scWidth ℓ ≠ 0)
    (f : BooleanFunction ℓ)
    (hD : ComputesUpTo D
      (fun u : BitString (scLength ℓ) => scCode (ℓ, truthTable f, List.ofFn u)) (scInverse ℓ)) :
    16 * (ℓ + 1) * (Finset.univ.filter fun x : Fin ℓ → BinaryField (scWidth ℓ) =>
        scSymbol ℓ hw D x ≠ MvPolynomial.eval x (scExtension _ ℓ (truthTable f))).card ≤
      Fintype.card (BinaryField (scWidth ℓ)) ^ ℓ := by
  classical
  let badPoints : Finset (Fin ℓ → BinaryField (scWidth ℓ)) := Finset.univ.filter fun x =>
    scSymbol ℓ hw D x ≠ MvPolynomial.eval x (scExtension _ ℓ (truthTable f))
  let badInputs : Finset (BitString (scLength ℓ)) := Finset.univ.filter fun u =>
    decide (List.ofFn u ∈ D) ≠ scCode (ℓ, truthTable f, List.ofFn u)
  let idx : (Fin ℓ → BinaryField (scWidth ℓ)) → Fin (scWidth ℓ) := fun x =>
    if hx : scSymbol ℓ hw D x ≠ MvPolynomial.eval x (scExtension _ ℓ (truthTable f)) then
      Classical.choose (card_scSymbol_ne_le_wrong_bit D ℓ hw f x hx)
    else ⟨0, by omega⟩
  let addr : (Fin ℓ → BinaryField (scWidth ℓ)) → BitString (scLength ℓ) := fun x =>
    BitString.ofList (scLength ℓ) (scPosition ℓ hw x (idx x))
  have hidx (x : Fin ℓ → BinaryField (scWidth ℓ)) (hx : x ∈ badPoints) :
      decide (scPosition ℓ hw x (idx x) ∈ D) ≠
        scCode (ℓ, truthTable f, scPosition ℓ hw x (idx x)) := by
    have hx' : scSymbol ℓ hw D x ≠ MvPolynomial.eval x (scExtension _ ℓ (truthTable f)) :=
      (Finset.mem_filter.mp hx).2
    simpa [idx, hx'] using
      Classical.choose_spec (card_scSymbol_ne_le_wrong_bit D ℓ hw f x hx')
  have haddr (x : Fin ℓ → BinaryField (scWidth ℓ)) :
      List.ofFn (addr x) = scPosition ℓ hw x (idx x) := by
    dsimp [addr]
    exact BitString.ofFn_ofList (card_scSymbol_ne_le_position_length ℓ hw x (idx x))
  have hmem (x : Fin ℓ → BinaryField (scWidth ℓ)) (hx : x ∈ badPoints) : addr x ∈ badInputs := by
    simp only [badInputs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [haddr x]
    exact hidx x hx
  have hinj (x : Fin ℓ → BinaryField (scWidth ℓ)) (hx : x ∈ badPoints)
      (y : Fin ℓ → BinaryField (scWidth ℓ)) (hy : y ∈ badPoints) (heq : addr x = addr y) :
      x = y := by
    have hpos := congrArg (List.ofFn) heq
    rw [haddr x, haddr y] at hpos
    exact card_scSymbol_ne_le_position_inj ℓ hw hpos
  have hcard : badPoints.card ≤ badInputs.card :=
    Finset.card_le_card_of_injOn addr hmem hinj
  have hcount : scInverse ℓ * badInputs.card ≤ 2 ^ scLength ℓ := by
    simpa only [ComputesUpTo, badInputs] using hD
  have hbound : scInverse ℓ * badPoints.card ≤ 2 ^ scLength ℓ :=
    (Nat.mul_le_mul_left (scInverse ℓ) hcard).trans hcount
  have hpow : 2 ^ scLength ℓ =
      (2 ^ (scWidth ℓ).size) * (Fintype.card (BinaryField (scWidth ℓ))) ^ ℓ := by
    rw [scLength, Nat.pow_add, BinaryField.card hw, ← pow_mul,
      Nat.mul_comm ℓ (scWidth ℓ)]
    exact Nat.mul_comm _ _
  have hmul : (2 ^ (scWidth ℓ).size) * (16 * (ℓ + 1) * badPoints.card) ≤
      (2 ^ (scWidth ℓ).size) * (Fintype.card (BinaryField (scWidth ℓ))) ^ ℓ := by
    calc
      (2 ^ (scWidth ℓ).size) * (16 * (ℓ + 1) * badPoints.card) =
          scInverse ℓ * badPoints.card := by simp [scInverse]; ring
      _ ≤ 2 ^ scLength ℓ := hbound
      _ = _ := hpow
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private noncomputable def exists_scLine_eq_lagrangeDecode_node (ℓ : ℕ)
    (hw : scWidth ℓ ≠ 0) (i : Fin (ℓ + 1)) : BinaryField (scWidth ℓ) :=
  (BinaryField.equivFin hw).symm ⟨i.val + 1, by
    have hi : i.val + 1 ≤ ℓ + 1 := Nat.succ_le_of_lt i.isLt
    exact hi.trans_lt (Nat.lt_size_self (ℓ + 1))⟩

private theorem exists_scLine_eq_lagrangeDecode_node_eq_bits (ℓ : ℕ)
    (hw : scWidth ℓ ≠ 0) (i : Fin (ℓ + 1)) :
    exists_scLine_eq_lagrangeDecode_node ℓ hw i =
      (BinaryField.equivBits hw).symm (fun j => (i.val + 1).testBit j.val) := by
  let k : Fin (2 ^ scWidth ℓ) := ⟨i.val + 1, by
    have hi : i.val + 1 ≤ ℓ + 1 := Nat.succ_le_of_lt i.isLt
    exact hi.trans_lt (Nat.lt_size_self (ℓ + 1))⟩
  have hleft : BinaryField.equivBits hw ((BinaryField.equivFin hw).symm k) =
      (BitString.equivFin (scWidth ℓ)).symm k := by
    rw [BinaryField.equivFin, Equiv.symm_trans_apply]
    exact (BinaryField.equivBits hw).apply_symm_apply _
  have hright : BinaryField.equivBits hw
      ((BinaryField.equivBits hw).symm (fun j => (i.val + 1).testBit j.val)) =
      (fun j => (i.val + 1).testBit j.val) :=
    (BinaryField.equivBits hw).apply_symm_apply _
  apply (BinaryField.equivBits hw).injective
  change BinaryField.equivBits hw ((BinaryField.equivFin hw).symm k) =
    BinaryField.equivBits hw ((BinaryField.equivBits hw).symm
      (fun j => (i.val + 1).testBit j.val))
  rw [hleft, hright]
  funext j
  exact BitString.equivFin_symm_apply k j

private theorem exists_scLine_eq_lagrangeDecode_nodes (ℓ : ℕ)
    (hw : scWidth ℓ ≠ 0) :
    ∃ ν : Fin (ℓ + 1) ↪ BinaryField (scWidth ℓ),
      (∀ i, ν i ≠ 0) ∧ ∀ i, ν i =
        (BinaryField.equivBits hw).symm (fun j => (i.val + 1).testBit j.val) := by
  refine ⟨⟨exists_scLine_eq_lagrangeDecode_node ℓ hw, ?_⟩, ?_, ?_⟩
  · intro i j hij
    have heq := congrArg (BinaryField.equivFin hw) hij
    have hval := congrArg Fin.val heq
    have hindex : i.val + 1 = j.val + 1 := by
      simpa [exists_scLine_eq_lagrangeDecode_node] using hval
    exact Fin.ext (by omega)
  · intro i hzero
    have heq := congrArg (BinaryField.equivFin hw) hzero
    have hbit0 : BitString.equivFin (scWidth ℓ) (0 : BitString (scWidth ℓ)) = 0 := by
      apply Fin.ext
      simp [BitString.equivFin, finTwoEquiv]
    have hzeroVal : ((BinaryField.equivFin hw) (0 : BinaryField (scWidth ℓ))).val = 0 := by
      change (BitString.equivFin (scWidth ℓ)
        (BinaryField.equivBits hw (0 : BinaryField (scWidth ℓ)))).val = 0
      rw [map_zero, hbit0]
      rfl
    have hindex : (⟨i.val + 1, by
        have hi : i.val + 1 ≤ ℓ + 1 := Nat.succ_le_of_lt i.isLt
        exact hi.trans_lt (Nat.lt_size_self (ℓ + 1))⟩ : Fin (2 ^ scWidth ℓ)) =
        (BinaryField.equivFin hw) 0 := by
      change (BinaryField.equivFin hw)
        (exists_scLine_eq_lagrangeDecode_node ℓ hw i) = (BinaryField.equivFin hw) 0 at heq
      simpa [exists_scLine_eq_lagrangeDecode_node] using heq
    have hval := congrArg Fin.val hindex
    rw [hzeroVal] at hval
    change i.val + 1 = 0 at hval
    omega
  · intro i
    exact exists_scLine_eq_lagrangeDecode_node_eq_bits ℓ hw i

private theorem exists_scLine_eq_lagrangeDecode_weight {F : Type} [Field F]
    {d : ℕ} (ν : Fin (d + 1) ↪ F) (i : Fin (d + 1)) :
    Code.lagrangeWeight ν i = ∏ j ∈ Finset.univ.erase i, ν j / (ν j - ν i) := by
  classical
  rw [Code.lagrangeWeight, Lagrange.basis]
  simp only [Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro j hj
  calc
    (ν i - ν j)⁻¹ * (0 - ν j) = (-(ν j - ν i))⁻¹ * -ν j := by
      rw [show ν i - ν j = -(ν j - ν i) by ring, zero_sub]
    _ = -((ν j - ν i)⁻¹) * -ν j := by rw [inv_neg]
    _ = ν j * (ν j - ν i)⁻¹ := by ring
    _ = ν j / (ν j - ν i) := by rw [div_eq_mul_inv]

/-- The interpolation of the decoder is the Lagrange interpolation of the library along the same
line, for an embedding of `ℓ + 1` nonzero nodes: the numbers `1, …, ℓ + 1` are below `2 ^ w`, so
their binary words are distinct nonzero field elements. -/
theorem exists_scLine_eq_lagrangeDecode (ℓ : ℕ) (hw : scWidth ℓ ≠ 0) :
    ∃ ν : Fin (ℓ + 1) ↪ BinaryField (scWidth ℓ), (∀ i, ν i ≠ 0) ∧
      ∀ (D : Set (List Bool)) (x v : Fin ℓ → BinaryField (scWidth ℓ)),
        scLine ℓ hw D x v = Code.lagrangeDecode ν (scSymbol ℓ hw D) x v := by
  obtain ⟨ν, hν, hnodes⟩ := exists_scLine_eq_lagrangeDecode_nodes ℓ hw
  refine ⟨ν, hν, ?_⟩
  intro D x v
  simp only [scLine, Code.lagrangeDecode]
  apply Finset.sum_congr rfl
  intro i hi
  rw [exists_scLine_eq_lagrangeDecode_weight]
  simp_rw [← hnodes]

open Classical in
private noncomputable def uniformTapesEquiv (ℓ : ℕ)
    (hw : scWidth ℓ ≠ 0) :
    BitString (scCoins ℓ) ≃ (Fin (scLines ℓ) → Fin ℓ → BinaryField (scWidth ℓ)) where
  toFun e j i := (BinaryField.equivBits hw).symm fun b =>
    e (finProdFinEquiv (j, finProdFinEquiv (i, b)))
  invFun v p :=
    let q := finProdFinEquiv.symm p
    let r := finProdFinEquiv.symm q.2
    BinaryField.equivBits hw (v q.1 r.1) r.2
  left_inv e := by
    funext p
    simp only [finProdFinEquiv_symm_apply, AddEquiv.apply_symm_apply]
    let q := finProdFinEquiv.symm p
    let r := finProdFinEquiv.symm q.2
    change e (finProdFinEquiv (q.1, finProdFinEquiv (r.1, r.2))) = e p
    rw [show finProdFinEquiv (r.1, r.2) = q.2 by
      exact finProdFinEquiv.apply_symm_apply q.2,
      show finProdFinEquiv (q.1, q.2) = p by
        exact finProdFinEquiv.apply_symm_apply p]
  right_inv v := by
    funext j
    funext i
    apply (BinaryField.equivBits hw).injective
    funext b
    simp

open Classical in
/-- Uniform random bit tapes represent all tuples of field directions exactly once. -/
private theorem card_filter_uniform_tapes_eq (ℓ : ℕ)
    (hw : scWidth ℓ ≠ 0)
    (P : (Fin (scLines ℓ) → Fin ℓ → BinaryField (scWidth ℓ)) → Prop) :
    (Finset.univ.filter fun e : BitString (scCoins ℓ) =>
      P (fun j i => (BinaryField.equivBits hw).symm fun b =>
        (List.ofFn e).getD
          (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false)).card =
      (Finset.univ.filter P).card := by
  classical
  let e := uniformTapesEquiv ℓ hw
  have he (tape : BitString (scCoins ℓ)) : e tape =
      (fun j i => (BinaryField.equivBits hw).symm fun b =>
        (List.ofFn tape).getD
          (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) := by
    funext j
    funext i
    dsimp only [e, uniformTapesEquiv]
    apply (BinaryField.equivBits hw).injective
    funext b
    simp only [Equiv.coe_fn_mk, AddEquiv.apply_symm_apply]
    have hindex :
        j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val =
          (finProdFinEquiv (j, finProdFinEquiv (i, b)) : Fin (scCoins ℓ)).val := by
      simp only [finProdFinEquiv_apply_val]
      ring
    rw [hindex]
    exact (List.getD_ofFn_of_lt tape
      (finProdFinEquiv (j, finProdFinEquiv (i, b))).isLt false).symm
  refine Finset.card_equiv e ?_
  intro tape
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he tape]

open Classical in
/-- The multilinear extension agrees with the truth table at every Boolean point. -/
private theorem eval_scExtension_truthTable_bitVal (ℓ : ℕ)
    (f : BooleanFunction ℓ) (x : BitString ℓ) :
    MvPolynomial.eval (fun i => BitString.bitVal (BinaryField (scWidth ℓ)) (x i))
        (scExtension (BinaryField (scWidth ℓ)) ℓ (truthTable f)) =
      BitString.bitVal (BinaryField (scWidth ℓ)) (f x) := by
  rw [scExtension, BitString.eval_multilinearExtension]
  congr 1
  simp [truthTable, BitString.enum_eq_ofFn]

open Classical in
/-- A strict majority of correct line values forces the decoder's Boolean majority to return the
truth-table value. -/
private theorem scDecode_eq_of_majority_correct (D : Set (List Bool))
    (ℓ : ℕ) (f : BooleanFunction ℓ) (hw : scWidth ℓ ≠ 0)
    (ν : Fin (ℓ + 1) ↪ BinaryField (scWidth ℓ))
    (hline : ∀ (D : Set (List Bool)) (x v : Fin ℓ → BinaryField (scWidth ℓ)),
      scLine ℓ hw D x v = Code.lagrangeDecode ν (scSymbol ℓ hw D) x v)
    (e : BitString (scCoins ℓ))
    (hgood : ∀ x : BitString ℓ,
      scLines ℓ < 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        Code.lagrangeDecode ν (scSymbol ℓ hw D)
          (fun i => BitString.bitVal (BinaryField (scWidth ℓ)) (x i))
          (fun i => (BinaryField.equivBits hw).symm fun b =>
            (List.ofFn e).getD
              (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) =
          MvPolynomial.eval (fun i => BitString.bitVal (BinaryField (scWidth ℓ)) (x i))
            (scExtension (BinaryField (scWidth ℓ)) ℓ (truthTable f))).card) :
    ∀ x : BitString ℓ,
      scDecode D ℓ (List.ofFn x) (List.ofFn e) = f x := by
  classical
  let point : BitString ℓ → Fin ℓ → BinaryField (scWidth ℓ) := fun x i =>
    BitString.bitVal (BinaryField (scWidth ℓ)) (x i)
  let direction : Fin (scLines ℓ) → Fin ℓ → BinaryField (scWidth ℓ) := fun j i =>
    (BinaryField.equivBits hw).symm fun b =>
      (List.ofFn e).getD
        (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false
  have hGood (x : BitString ℓ) : scLines ℓ < 2 *
      (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D (point x) (direction j) =
          (if f x then (1 : BinaryField (scWidth ℓ)) else 0)).card := by
    have heval := eval_scExtension_truthTable_bitVal ℓ f x
    have hset : Finset.univ.filter (fun j : Fin (scLines ℓ) =>
        Code.lagrangeDecode ν (scSymbol ℓ hw D) (point x) (direction j) =
          MvPolynomial.eval (point x)
            (scExtension (BinaryField (scWidth ℓ)) ℓ (truthTable f))) =
      Finset.univ.filter (fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D (point x) (direction j) =
          (if f x then (1 : BinaryField (scWidth ℓ)) else 0)) := by
      apply Finset.filter_congr
      intro j hj
      rw [← hline D (point x) (direction j), heval]
      simp [BitString.bitVal]
    have hg := hgood x
    rw [hset] at hg
    exact hg
  intro x
  have hdecode : scDecode D ℓ (List.ofFn x) (List.ofFn e) =
      decide (scLines ℓ < 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D (point x) (direction j) = 1).card) := by
    simp [scDecode, hw, point, direction]
  by_cases hf : f x
  · have hstrict : scLines ℓ < 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D (point x) (direction j) = 1).card := by
      simpa [hf] using hGood x
    rw [hdecode]
    simp [hf, hstrict]
  · let zeroLines := Finset.univ.filter fun j : Fin (scLines ℓ) =>
      scLine ℓ hw D (point x) (direction j) = 0
    let nonzeroLines := Finset.univ.filter fun j : Fin (scLines ℓ) =>
      scLine ℓ hw D (point x) (direction j) ≠ 0
    let oneLines := Finset.univ.filter fun j : Fin (scLines ℓ) =>
      scLine ℓ hw D (point x) (direction j) = 1
    have hzero : scLines ℓ < 2 * zeroLines.card := by
      simpa [hf, zeroLines] using hGood x
    have hpartition : zeroLines.card + nonzeroLines.card = scLines ℓ := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (scLines ℓ))))
        (fun j => scLine ℓ hw D (point x) (direction j) = 0)
      simpa [zeroLines, nonzeroLines, Finset.card_univ, Fintype.card_fin,
        ne_eq, not_not] using h
    have hsubset : oneLines ⊆ nonzeroLines := by
      intro j hj
      simp only [oneLines, nonzeroLines, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj ⊢
      simp [hj]
    have hone : (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D (point x) (direction j) = 1).card ≤ nonzeroLines.card := by
      simpa [oneLines] using Finset.card_le_card hsubset
    have hnot : ¬ scLines ℓ < 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        scLine ℓ hw D (point x) (direction j) = 1).card := by omega
    rw [hdecode]
    simp [hf]
    omega

open Classical in
/-- Node 4.8 (counting). If `D` differs from the code word of `f` on at most a `1 / scInverse ℓ`
fraction of the positions, then on at least half of the words of random bits the decoder computes
`f` at every point. The extension has total degree at most `ℓ`, so by
`Cslib.Code.card_filter_exists_majority_lagrangeDecode_ne_le` the majority over `2 (ℓ + 2)`
lines is correct at all `2 ^ ℓ` Boolean points simultaneously with probability at least `1 / 2`. -/
theorem card_scDecode_good (D : Set (List Bool)) (ℓ : ℕ) (f : BooleanFunction ℓ)
    (hD : ComputesUpTo D
      (fun u : BitString (scLength ℓ) => scCode (ℓ, truthTable f, List.ofFn u)) (scInverse ℓ)) :
    2 ^ scCoins ℓ ≤ 2 * (Finset.univ.filter fun e : BitString (scCoins ℓ) =>
      ∀ x : BitString ℓ, scDecode D ℓ (List.ofFn x) (List.ofFn e) = f x).card := by
  classical
  obtain ⟨hwpos, _, _⟩ := scWidth_spec ℓ
  have hw : scWidth ℓ ≠ 0 := Nat.ne_of_gt hwpos
  let F := BinaryField (scWidth ℓ)
  let point : BitString ℓ → Fin ℓ → F := fun x i => BitString.bitVal F (x i)
  let p : (Fin ℓ → F) → F := fun x =>
    MvPolynomial.eval x (scExtension F ℓ (truthTable f))
  have hdeg : (scExtension F ℓ (truthTable f)).totalDegree ≤ ℓ := by
    simpa [F, scExtension] using
      (BitString.totalDegree_multilinearExtension_le
        (R := BinaryField (scWidth ℓ)) fun x : BitString ℓ =>
          BitString.bitVal (BinaryField (scWidth ℓ))
            ((truthTable f).getD (BitString.equivFin ℓ x) false))
  have hp : p ∈ Code.reedMuller F ℓ ℓ := by
    apply Code.eval_mem_reedMuller
    exact hdeg
  have hError : 16 * (ℓ + 1) *
      (Finset.univ.filter fun x : Fin ℓ → F =>
        scSymbol ℓ hw D x ≠ p x).card ≤ Fintype.card F ^ ℓ := by
    simpa [F, p] using card_scSymbol_ne_le D ℓ hw f hD
  obtain ⟨ν, hν, hline⟩ := exists_scLine_eq_lagrangeDecode ℓ hw
  let X : Finset (Fin ℓ → F) := Finset.univ.image point
  have hX : 2 * X.card ≤ 2 ^ (scLines ℓ) := by
    have hcard : X.card ≤ 2 ^ ℓ := by
      calc
        X.card ≤ Finset.univ.card := Finset.card_image_le
        _ = 2 ^ ℓ := by simp
    have hpow : 2 ^ (ℓ + 1) ≤ 2 ^ (scLines ℓ) :=
      Nat.pow_le_pow_right (by decide) (by simp [scLines]; omega)
    calc
      2 * X.card ≤ 2 * 2 ^ ℓ := Nat.mul_le_mul_left 2 hcard
      _ = 2 ^ (ℓ + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (scLines ℓ) := hpow
  have hmajority := Code.card_filter_exists_majority_lagrangeDecode_ne_le
    ν hν hp (scSymbol ℓ hw D) hError X hX
  let badPred : (Fin (scLines ℓ) → Fin ℓ → F) → Prop := fun v =>
    ∃ x ∈ X, scLines ℓ ≤ 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
      Code.lagrangeDecode ν (scSymbol ℓ hw D) x (v j) ≠ p x).card
  let goodPred : (Fin (scLines ℓ) → Fin ℓ → F) → Prop := fun v =>
    ∀ x ∈ X, scLines ℓ < 2 * (Finset.univ.filter fun j : Fin (scLines ℓ) =>
      Code.lagrangeDecode ν (scSymbol ℓ hw D) x (v j) = p x).card
  let bad := Finset.univ.filter badPred
  let good := Finset.univ.filter goodPred
  have hBad : 2 * bad.card ≤ (Finset.univ : Finset
      (Fin (scLines ℓ) → Fin ℓ → F)).card := by
    simpa [bad, badPred, Fintype.card_fun, Fintype.card_fin] using hmajority
  have hcounts (v : Fin (scLines ℓ) → Fin ℓ → F) (x : Fin ℓ → F) :
      (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        Code.lagrangeDecode ν (scSymbol ℓ hw D) x (v j) ≠ p x).card +
      (Finset.univ.filter fun j : Fin (scLines ℓ) =>
        Code.lagrangeDecode ν (scSymbol ℓ hw D) x (v j) = p x).card = scLines ℓ := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (scLines ℓ))))
      (fun j => Code.lagrangeDecode ν (scSymbol ℓ hw D) x (v j) ≠ p x)
    simpa [Finset.card_univ, Fintype.card_fin, ne_eq, not_not] using h
  have hPred (v : Fin (scLines ℓ) → Fin ℓ → F) : goodPred v ↔ ¬ badPred v := by
    constructor
    · intro hg hb
      obtain ⟨x, hx, hbad⟩ := hb
      have hgood := hg x hx
      have hc := hcounts v x
      omega
    · intro hn x hx
      have hc := hcounts v x
      by_contra hnot
      apply hn
      refine ⟨x, hx, ?_⟩
      omega
  have hGoodEq : good = Finset.univ.filter fun v => ¬ badPred v := by
    ext v
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hPred v
  have hpartition : good.card + bad.card =
      (Finset.univ : Finset (Fin (scLines ℓ) → Fin ℓ → F)).card := by
    rw [hGoodEq]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (scLines ℓ) → Fin ℓ → F))) badPred
    simpa [bad, Finset.card_univ, Nat.add_comm] using h
  have hgoodCount : (Finset.univ : Finset
      (Fin (scLines ℓ) → Fin ℓ → F)).card ≤ 2 * good.card := by omega
  let tapesGood : Finset (BitString (scCoins ℓ)) := Finset.univ.filter fun e =>
    goodPred (fun j i => (BinaryField.equivBits hw).symm fun b =>
      (List.ofFn e).getD (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false)
  have hUniform : tapesGood.card = good.card := by
    simpa [tapesGood, good, goodPred, F] using
      card_filter_uniform_tapes_eq ℓ hw goodPred
  have hFieldCard : Fintype.card F = 2 ^ scWidth ℓ := by
    exact BinaryField.card hw
  have hDirectionCard : (Finset.univ : Finset
      (Fin (scLines ℓ) → Fin ℓ → F)).card =
      (Fintype.card F ^ ℓ) ^ scLines ℓ := by
    simp [Fintype.card_fin]
  have hCoins : 2 ^ scCoins ℓ =
      (Finset.univ : Finset (Fin (scLines ℓ) → Fin ℓ → F)).card := by
    have hexp : scCoins ℓ = (scWidth ℓ * ℓ) * scLines ℓ := by
      simp [scCoins, scLines]
      ring
    calc
      2 ^ scCoins ℓ = ((2 ^ scWidth ℓ) ^ ℓ) ^ scLines ℓ := by
        rw [hexp, ← Nat.pow_mul, ← Nat.pow_mul]
        congr 1
        ring
      _ = (Fintype.card F ^ ℓ) ^ scLines ℓ := by rw [hFieldCard]
      _ = (Finset.univ : Finset (Fin (scLines ℓ) → Fin ℓ → F)).card :=
        hDirectionCard.symm
  have hEval (x : BitString ℓ) : p (point x) =
      (if f x then (1 : F) else 0) := by
    change MvPolynomial.eval (fun i => BitString.bitVal F (x i))
      (scExtension F ℓ (truthTable f)) = if f x then (1 : F) else 0
    rw [eval_scExtension_truthTable_bitVal]
    simp [BitString.bitVal]
  have hsubset : tapesGood ⊆ Finset.univ.filter fun e : BitString (scCoins ℓ) =>
      ∀ x : BitString ℓ, scDecode D ℓ (List.ofFn x) (List.ofFn e) = f x := by
    intro e he
    simp only [tapesGood, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hgoodX : ∀ z ∈ X, scLines ℓ < 2 *
        (Finset.univ.filter fun j : Fin (scLines ℓ) =>
          Code.lagrangeDecode ν (scSymbol ℓ hw D) z
            ((fun j i => (BinaryField.equivBits hw).symm fun b =>
              (List.ofFn e).getD
                (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) j) =
          p z).card := he
    have hlineGood : ∀ x : BitString ℓ, scLines ℓ < 2 *
        (Finset.univ.filter fun j : Fin (scLines ℓ) =>
          Code.lagrangeDecode ν (scSymbol ℓ hw D)
            (fun i => BitString.bitVal F (x i))
            (fun i => (BinaryField.equivBits hw).symm fun b =>
              (List.ofFn e).getD
                (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) =
            MvPolynomial.eval (fun i => BitString.bitVal F (x i))
              (scExtension F ℓ (truthTable f))).card := by
      intro x
      have hx : point x ∈ X := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      have hg := hgoodX (point x) hx
      have hEq : (Finset.univ.filter fun j : Fin (scLines ℓ) =>
          Code.lagrangeDecode ν (scSymbol ℓ hw D) (point x)
            ((fun j i => (BinaryField.equivBits hw).symm fun b =>
              (List.ofFn e).getD
                (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false) j) =
          p (point x)).card =
        (Finset.univ.filter fun j : Fin (scLines ℓ) =>
          Code.lagrangeDecode ν (scSymbol ℓ hw D) (point x)
            ((fun i => (BinaryField.equivBits hw).symm fun b =>
              (List.ofFn e).getD
                (j.val * (ℓ * scWidth ℓ) + i.val * scWidth ℓ + b.val) false)) =
          MvPolynomial.eval (point x) (scExtension F ℓ (truthTable f))).card := by
        rfl
      rw [hEq] at hg
      simpa [point] using hg
    exact scDecode_eq_of_majority_correct D ℓ f hw ν hline e hlineGood
  calc
    2 ^ scCoins ℓ = (Finset.univ : Finset
      (Fin (scLines ℓ) → Fin ℓ → F)).card := hCoins
    _ ≤ 2 * good.card := hgoodCount
    _ = 2 * tapesGood.card := by rw [hUniform]
    _ ≤ 2 * (Finset.univ.filter fun e : BitString (scCoins ℓ) =>
      ∀ x : BitString ℓ, scDecode D ℓ (List.ofFn x) (List.ofFn e) = f x).card :=
      Nat.mul_le_mul_left 2 (Finset.card_le_card hsubset)

/-! ### The reconstruction procedure -/

/-- Nodes 4.2 and 4.8 (low-degree extension and self-correction). There are a code — the bit
`code (ℓ, T, u)` at the position `u` of the code word of the truth table `T` of a function on `ℓ`
bits, with positions of `n ℓ` bits — and an inverse distance `a ℓ`, such that one reconstruction
procedure, for every oracle `D` that differs from the code word of `f` on at most a `1 / a ℓ`
fraction of the positions, achieves a language computing `f`. The code is computable; the
numbers `n ℓ` and `a ℓ` are computable in polynomial time in unary. -/
theorem exists_selfCorrecting_code :
    ∃ (n a : ℕ → ℕ) (code : ℕ × List Bool × List Bool → Bool),
      ComputableInPolyTime n encUnary encUnary ∧ ComputableInPolyTime a encUnary encUnary ∧
      Computable n ∧ Computable a ∧ Computable code ∧ (∀ ℓ, 0 < a ℓ) ∧
      ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (f : BooleanFunction ℓ),
        ComputesUpTo D (fun u : BitString (n ℓ) => code (ℓ, truthTable f, List.ofFn u)) (a ℓ) →
        R.Achieves D ℓ fun B => ComputesFunction B f := by
  classical
  obtain ⟨hL, hI, hC⟩ := computableInPolyTime_sc_parameters
  obtain ⟨cL, cI⟩ := computable_sc_parameters
  obtain ⟨P, hP⟩ := exists_nonadaptive_scDecode
  refine ⟨scLength, scInverse, scCode, hL, hI, cL, cI, computable_scCode,
    fun ℓ => by unfold scInverse; positivity,
    { proc := P
      coins := scCoins
      advice := fun _ => 0
      loss := Polynomial.C 2
      adviceBound := 1
      coins_polyTime := hC
      advice_polyTime := ComputableInPolyTime.const 0
      two_pow_advice_le := fun ℓ => by simp }, fun D ℓ f hD => ?_⟩
  refine (card_scDecode_good D ℓ f hD).trans
    (Nat.mul_le_mul (by simp) (Finset.card_le_card fun e he => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  refine ⟨Fin.elim0, fun x => ?_⟩
  change P.run D (ℓ, List.ofFn x, _) = true ↔ f x = true
  rw [hP, he x]

end Cslib.Complexity
