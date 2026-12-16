/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Density
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.GLAmpDecode
-- needs the bodies of `DirectProduct.trialTuple`, `DirectProduct.accepts`, `DirectProduct.dpDecode`
import all CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Decode
-- needs the body of `Probability.firstAccepted`
import all CslibFrontier.Probability.IID.FirstAccepted
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
public import KolmogorovFrontier.RandomStringsOracle.Generator.Reconstruction
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
import CslibFrontier.Foundations.Data.BitString.MajorityVote
import CslibFrontier.Foundations.Data.List.Lookup
import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Decoding the Goldreich–Levin amplified direct product

Let `h` be a Boolean function on `n` bits and `glAmp h t` its amplification: on `t` blocks
`u₁, …, u_t` and a mask `r` it is the inner product of `(h u₁, …, h u_t)` with `r`. From an
oracle that agrees with `glAmp h t` on a `1 / 2 + 1 / g` fraction of the inputs, a polynomial-time
nonadaptive procedure with short advice obtains a language that agrees with `h` on a `1 - 1 / a`
fraction of the inputs, provided that the arity `t` is large enough in terms of `a` and `g`. The
two steps are the Goldreich–Levin list decoding of the masks (Carmosino, Impagliazzo, Kabanets and
Kolokolova, Claim 4.4) and the direct product decoding of Impagliazzo, Jaiswal, Kabanets and
Wigderson; both are in the library in counting form, and here they become reconstruction
procedures.

## Main definitions

* `Cslib.Complexity.ComputesProductOn`, `Cslib.Complexity.ComputesUpTo`.
* `Cslib.Complexity.dpArity`: an arity that is large enough.
* `Cslib.Complexity.glMasks`, `Cslib.Complexity.glInverse`, `Cslib.Complexity.glWord`: the
  parameters and the decoded language of the Goldreich–Levin step.
* `Cslib.Complexity.productRead`, `Cslib.Complexity.dpSeed`, `Cslib.Complexity.dpWord`: the
  oracle as a candidate for the direct product, the seed read from words, and the decoded
  language of the direct product step.

## Main results

* `Cslib.Complexity.exists_nonadaptive_glWord`, `Cslib.Complexity.card_glWord_good`: the
  Goldreich–Levin step as a procedure and its counting.
* `Cslib.Complexity.exists_positionSampler`, `Cslib.Complexity.exists_nonadaptive_dpWord`,
  `Cslib.Complexity.card_filter_dpDecode_good`, `Cslib.Complexity.card_filter_dpSeed_ge`: the
  direct product step as a procedure, its counting on seeds, and the transfer to fair coins.
* `Cslib.Complexity.exists_goldreichLevin_reconstruction`,
  `Cslib.Complexity.exists_directProduct_reconstruction`,
  `Cslib.Complexity.exists_glAmp_reconstruction`.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean
open Cslib.Encoding (encList)

open Classical in
/-- The language `B` computes the direct product of `h` on at least a `1 / d` fraction of the
tuples of `t` blocks: the value at the position `i` of a tuple `τ` is read at the word `τ`
followed by the mask with the single entry `i`. -/
def ComputesProductOn {n : ℕ} (B : Set (List Bool)) (h : BooleanFunction n) (t d : ℕ) : Prop :=
  2 ^ (t * n) ≤ d *
    (Finset.univ.filter fun τ : BitString (t * n) =>
      ∀ i : Fin t, (List.ofFn τ ++ List.ofFn (fun j : Fin t => decide (j = i)) ∈ B ↔
        h (BitString.block τ i) = true)).card

open Classical in
/-- The language `B` differs from the Boolean function `h` on at most a `1 / a` fraction of the
words of `n` bits. -/
def ComputesUpTo {n : ℕ} (B : Set (List Bool)) (h : BooleanFunction n) (a : ℕ) : Prop :=
  a * (Finset.univ.filter fun u : BitString n => decide (List.ofFn u ∈ B) ≠ h u).card ≤ 2 ^ n

/-! ### Parameters -/

/-- An arity of the direct product that is large enough for decoding with inverse error
`a` from inverse advantage `g`. -/
def dpArity (a g : ℕ) : ℕ :=
  2 ^ 14 * a * (a.size + g.size + 1) ^ 2

/-- The arity `dpArity a g` satisfies the condition of the direct product decoder for
every inverse agreement `d` at most `48 g³ (t + 1)`, the bound given by the Goldreich–Levin
step. -/
theorem exists_two_mul_le_dpArity {a g d : ℕ} (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
    (hdle : d ≤ 48 * g ^ 3 * (dpArity a g + 1)) :
    ∃ s : ℕ, 2 * s ≤ dpArity a g ∧
      64 * (a : ℝ) * Real.log (512 * a * (d : ℝ) ^ 2) ≤ s := by
  let S : ℕ := a.size + g.size + 1
  let s : ℕ := 2 ^ 13 * a * S ^ 2
  have haSize : 0 < a.size := Nat.size_pos.mpr ha
  have hgSize : 0 < g.size := Nat.size_pos.mpr hg
  have hS : 3 ≤ S := by
    dsimp [S]
    omega
  have haPow : a < 2 ^ S := by
    dsimp [S]
    calc
      a < 2 ^ a.size := Nat.lt_size_self a
      _ ≤ 2 ^ (a.size + g.size + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgPow : g < 2 ^ S := by
    dsimp [S]
    calc
      g < 2 ^ g.size := Nat.lt_size_self g
      _ ≤ 2 ^ (a.size + g.size + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSpow : S < 2 ^ S :=
    (Nat.lt_size_self S).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.size_le_self S))
  have hSsq : S ^ 2 ≤ 2 ^ (2 * S) := by
    calc
      S ^ 2 = S * S := by ring
      _ ≤ 2 ^ S * 2 ^ S := Nat.mul_le_mul hSpow.le hSpow.le
      _ = 2 ^ (2 * S) := by
        rw [← pow_add]
        congr 1
        omega
  have hSpos : 0 < S := by omega
  have hSsqPos : 0 < S ^ 2 := pow_pos hSpos _
  have hcoef : 2 ^ 14 * a < 2 ^ 14 * 2 ^ S :=
    Nat.mul_lt_mul_of_pos_left haPow (by positivity)
  have hArityLt : dpArity a g < 2 ^ (14 + 3 * S) := by
    have hmul := Nat.mul_lt_mul_of_pos_right hcoef hSsqPos
    calc
      dpArity a g = 2 ^ 14 * a * S ^ 2 := by simp [dpArity, S]
      _ < 2 ^ 14 * 2 ^ S * S ^ 2 := hmul
      _ ≤ 2 ^ 14 * 2 ^ S * 2 ^ (2 * S) :=
        Nat.mul_le_mul_left _ hSsq
      _ = 2 ^ (14 + 3 * S) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  have hArityPlus : dpArity a g + 1 ≤ 2 ^ (14 + 3 * S) := by omega
  have hdBound : d ≤ 2 ^ (20 + 6 * S) := by
    calc
      d ≤ 48 * g ^ 3 * (dpArity a g + 1) := hdle
      _ ≤ 2 ^ 6 * (2 ^ S) ^ 3 * 2 ^ (14 + 3 * S) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hgPow.le 3)
        · exact hArityPlus
      _ = 2 ^ (20 + 6 * S) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have hargNat : 512 * a * d ^ 2 ≤ 2 ^ (13 * S + 49) := by
    calc
      512 * a * d ^ 2 ≤ 2 ^ 9 * 2 ^ S * (2 ^ (20 + 6 * S)) ^ 2 := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul (by norm_num) haPow.le
        · exact Nat.pow_le_pow_left hdBound 2
      _ = 2 ^ (13 * S + 49) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have harg : 512 * (a : ℝ) * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ (13 * S + 49) := by
    exact_mod_cast hargNat
  have hlogArg : 0 < 512 * (a : ℝ) * (d : ℝ) ^ 2 := by positivity
  have hlog := Real.log_le_log hlogArg harg
  have hlogTwo : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogPow : Real.log ((2 : ℝ) ^ (13 * S + 49)) ≤ (13 * S + 49 : ℝ) := by
    rw [Real.log_pow]
    have hcoefNonneg : (0 : ℝ) ≤ ((13 * S + 49 : ℕ) : ℝ) := by positivity
    calc
      ((13 * S + 49 : ℕ) : ℝ) * Real.log 2 ≤
          ((13 * S + 49 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlogTwo hcoefNonneg
      _ = (13 * S + 49 : ℝ) := by push_cast; ring
  have hlinear : 13 * S + 49 ≤ 30 * S := by omega
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have hlogBound : Real.log (512 * (a : ℝ) * (d : ℝ) ^ 2) ≤ 128 * (S : ℝ) ^ 2 := by
    calc
      Real.log (512 * (a : ℝ) * (d : ℝ) ^ 2) ≤ (13 * S + 49 : ℝ) := hlog.trans hlogPow
      _ ≤ 30 * (S : ℝ) := by exact_mod_cast hlinear
      _ ≤ 30 * (S : ℝ) ^ 2 := by
        have hsq : (S : ℝ) ≤ (S : ℝ) ^ 2 := by
          calc
            (S : ℝ) = 1 * S := by ring
            _ ≤ S * S := mul_le_mul_of_nonneg_right hS1 (by positivity)
            _ = (S : ℝ) ^ 2 := by ring
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 128 * (S : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (S : ℝ))
  have hsBound : 64 * (a : ℝ) * Real.log (512 * (a : ℝ) * (d : ℝ) ^ 2) ≤ (s : ℝ) := by
    calc
      64 * (a : ℝ) * Real.log (512 * (a : ℝ) * (d : ℝ) ^ 2) ≤
          64 * (a : ℝ) * (128 * (S : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogBound (by positivity)
      _ = (s : ℝ) := by
        dsimp [s]
        push_cast
        ring
  have hsTwice : 2 * s = dpArity a g := by
    dsimp [s, dpArity, S]
    ring
  exact ⟨s, hsTwice.le, hsBound⟩

/-- The arity is computable in polynomial time, in unary. -/
theorem computableInPolyTime_dpArity {a g : ℕ → ℕ}
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun ℓ => dpArity (a ℓ) (g ℓ)) encUnary encUnary := by
  have haSize : ComputableInPolyTime (fun ℓ => (a ℓ).size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp ha)
  have hgSize : ComputableInPolyTime (fun ℓ => (g ℓ).size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hg)
  have hbase : ComputableInPolyTime (fun ℓ => (a ℓ).size + (g ℓ).size + 1)
      encUnary encUnary :=
    (haSize.unary_add' hgSize).unary_add' (ComputableInPolyTime.const 1)
  have hsquare : ComputableInPolyTime (fun ℓ => ((a ℓ).size + (g ℓ).size + 1) ^ 2)
      encUnary encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp hbase
  have hproduct : ComputableInPolyTime (fun ℓ => a ℓ * ((a ℓ).size + (g ℓ).size + 1) ^ 2)
      encUnary encUnary := ha.unary_mul' hsquare
  have hscaled : ComputableInPolyTime
      (fun ℓ => 2 ^ 14 * (a ℓ * ((a ℓ).size + (g ℓ).size + 1) ^ 2))
      encUnary encUnary := (ComputableInPolyTime.const (2 ^ 14)).unary_mul' hproduct
  convert hscaled using 1
  funext ℓ
  simp only [dpArity, Nat.mul_assoc]

/-- The arity `dpArity` is a primitive recursive function of `(a, g)`. -/
theorem primrec_dpArity : Primrec₂ dpArity := by
  apply Primrec₂.mk
  change Primrec fun p : ℕ × ℕ =>
    2 ^ 14 * p.1 * (p.1.size + p.2.size + 1) ^ 2
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hsize : Primrec fun p : ℕ × ℕ => p.1.size + p.2.size + 1 := by
    exact Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Nat.primrec_size.comp Primrec.fst)
        (Nat.primrec_size.comp Primrec.snd))
      (Primrec.const 1)
  have hsquare : Primrec fun p : ℕ × ℕ => (p.1.size + p.2.size + 1) ^ 2 :=
    hpow.comp hsize (Primrec.const 2)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const (2 ^ 14)) Primrec.fst)
    hsquare

/-! ### Sampling a subset with fair coins -/

/-- The encoding of the input of a sampler that is driven by fair coins: a pair of two natural
numbers followed by a coin word, `((x, y), r) : (ℕ × ℕ) × List Bool`. The encoding is
`encProd (encProd encUnary encUnary) encBits`: first the pair of the sampling parameters, both
unary (`x` then `y`; here `(s, t)` for subsets of `s` among `t` positions and `(m, t)` for
`m` positions below `t`), then the coin word `r` as a plain bit string, the words being framed by
`encProd`. -/
abbrev encSamplerInput : (ℕ × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd encUnary encUnary) encBits

open Classical in
/-- Transfer to subsets. If every element of a finite type is the value of a sampler on at least
a `θ / |X|` fraction of the coin words, then every subset `G` contains the value on at least a
`θ |G| / |X|` fraction of the coin words. -/
theorem card_filter_mem_ge_of_forall_card_filter_eq_ge {X : Type} [Fintype X] {m : ℕ}
    (sample : BitString m → X) {θ : ℝ}
    (h : ∀ x : X, θ * 2 ^ m ≤
      (Fintype.card X : ℝ) * (Finset.univ.filter fun r : BitString m => sample r = x).card)
    (G : Finset X) :
    θ * G.card * 2 ^ m ≤
      (Fintype.card X : ℝ) * (Finset.univ.filter fun r : BitString m => sample r ∈ G).card := by
  classical
  let R : Finset (BitString m) := Finset.univ.filter fun r => sample r ∈ G
  have hmaps : (R : Set (BitString m)).MapsTo sample G := fun r hr =>
    (Finset.mem_filter.mp hr).2
  have hcard : R.card = ∑ x ∈ G, (Finset.univ.filter fun r : BitString m => sample r = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    ext r
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro hr
      exact ⟨hr ▸ hx, hr⟩
  calc
    θ * G.card * 2 ^ m = ∑ x ∈ G, θ * (2 : ℝ) ^ m := by
      simp [mul_left_comm, mul_assoc]
    _ ≤ ∑ x ∈ G, (Fintype.card X : ℝ) *
        (Finset.univ.filter fun r : BitString m => sample r = x).card :=
      Finset.sum_le_sum fun x hx => h x
    _ = (Fintype.card X : ℝ) *
        ∑ x ∈ G, ((Finset.univ.filter fun r : BitString m => sample r = x).card : ℝ) := by
      rw [← Finset.mul_sum]
    _ = (Fintype.card X : ℝ) * R.card := by
      congr 1
      rw [← Nat.cast_sum]
      exact_mod_cast hcard.symm

private def exists_subsetSampler_coinsPerDraw (s t : ℕ) : ℕ :=
  (4 * s * t + 1).size

private def exists_subsetSampler_beta (p : ℕ × ℕ) : ℕ :=
  p.1 * exists_subsetSampler_coinsPerDraw p.1 p.2

/-- One draw from the remaining positions, using the next fixed-width block of the coin word. -/
private def exists_subsetSampler_draw (s t : ℕ) (r : List Bool)
    (state : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let b := exists_subsetSampler_coinsPerDraw s t
  let raw := (r.drop (state.2.length * b)).take b |>.foldr Nat.bit 0
  let x := state.1.getD (raw % state.1.length) 0
  (state.1.erase x, x :: state.2)

private def exists_subsetSampler_sample (p : (ℕ × ℕ) × List Bool) : List ℕ :=
  let s := p.1.1
  let t := p.1.2
  ((List.range s).foldl (fun state _ => exists_subsetSampler_draw s t p.2 state)
    (List.range t, [])).2.reverse

/-- The fold performs one draw for each index in `List.range s`, and each draw prepends exactly
one output position, so the sampler returns `s` positions. -/
private theorem exists_subsetSampler_sample_length (s t : ℕ) (r : List Bool) :
    (exists_subsetSampler_sample ((s, t), r)).length = s := by
  let draw : List ℕ × List ℕ → ℕ → List ℕ × List ℕ :=
    fun state _ => exists_subsetSampler_draw s t r state
  have hfold : ∀ (xs : List ℕ) (state : List ℕ × List ℕ),
      (xs.foldl draw state).2.length = xs.length + state.2.length := by
    intro xs
    induction xs with
    | nil => intro state; simp [draw]
    | cons a xs ih =>
      intro state
      simp only [List.foldl_cons]
      rw [ih]
      simp [draw, exists_subsetSampler_draw]
      omega
  change ((List.range s).foldl draw (List.range t, [])).2.reverse.length = s
  rw [List.length_reverse, hfold]
  simp

/-- When `s ≤ t`, each selected value is erased from a duplicate-free subset of `range t`, so the
returned list is nodup and bounded by `t`. -/
private theorem exists_subsetSampler_sample_nodup_lt (s t : ℕ) (hst : s ≤ t) (r : List Bool) :
    (exists_subsetSampler_sample ((s, t), r)).Nodup ∧
      ∀ j ∈ exists_subsetSampler_sample ((s, t), r), j < t := by
  let Good : List ℕ × List ℕ → Prop := fun state =>
    state.1.Nodup ∧ state.2.Nodup ∧
      (∀ x, x ∈ state.1 → x ∉ state.2) ∧
      (∀ x ∈ state.1, x < t) ∧ (∀ x ∈ state.2, x < t) ∧
      state.1.length + state.2.length = t
  let draw : List ℕ × List ℕ → ℕ → List ℕ × List ℕ :=
    fun state _ => exists_subsetSampler_draw s t r state
  have draw_good : ∀ state i, Good state → 0 < state.1.length → Good (draw state i) := by
    intro state i hstate hpos
    rcases hstate with ⟨hRnodup, hOnodup, hdisj, hRbound, hObound, hlen⟩
    let b := exists_subsetSampler_coinsPerDraw s t
    let raw := ((r.drop (state.2.length * b)).take b).foldr Nat.bit 0
    let x := state.1.getD (raw % state.1.length) 0
    have hidx : raw % state.1.length < state.1.length := Nat.mod_lt _ hpos
    have hx : x ∈ state.1 := by
      dsimp [x]
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem _
    have hxnot : x ∉ state.2 := hdisj x hx
    have hRerase : (state.1.erase x).Nodup := hRnodup.erase x
    have hmemErase : ∀ y, y ∈ state.1.erase x ↔ y ≠ x ∧ y ∈ state.1 :=
      fun _ => hRnodup.mem_erase_iff
    have hRbound' : ∀ y, y ∈ state.1.erase x → y < t := fun y hy =>
      hRbound y (hmemErase y |>.mp hy).2
    have hObound' : ∀ y, y ∈ x :: state.2 → y < t := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hRbound x hx
      · exact hObound y hy
    have hdisj' : ∀ y, y ∈ state.1.erase x → y ∉ x :: state.2 := by
      intro y hy hy'
      rcases List.mem_cons.mp hy' with hyx | hyO
      · exact (hmemErase y |>.mp hy).1 hyx
      · exact hdisj y (hmemErase y |>.mp hy).2 hyO
    have hlenErase := List.length_erase_add_one (a := x) hx
    change Good (state.1.erase x, x :: state.2)
    exact ⟨hRerase, List.nodup_cons.mpr ⟨hxnot, hOnodup⟩, hdisj', hRbound',
      hObound', by simp only [List.length_cons]; omega⟩
  have hfold : ∀ (xs : List ℕ) (state : List ℕ × List ℕ), Good state →
      xs.length ≤ state.1.length → Good (xs.foldl draw state) := by
    intro xs
    induction xs with
    | nil =>
        intro state hstate _
        simpa using hstate
    | cons a xs ih =>
        intro state hstate hlen
        simp only [List.foldl_cons]
        apply ih (draw state a)
        · have hpos : 0 < state.1.length := by simp only [List.length_cons] at hlen; omega
          exact draw_good state a hstate hpos
        · have hnewOut : (draw state a).2.length = state.2.length + 1 := by
            simp [draw, exists_subsetSampler_draw]
          have hcount := hstate.2.2.2.2.2
          have hnewcount := (draw_good state a hstate (by
            simp only [List.length_cons] at hlen
            omega)).2.2.2.2.2
          simp only [List.length_cons] at hlen
          omega
  have hinit : Good (List.range t, []) := by
    refine ⟨List.nodup_range, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro x _ hx
      simp at hx
    · intro x hx
      exact List.mem_range.mp hx
    · intro x hx
      simp at hx
    · simp
  have hresult : Good ((List.range s).foldl draw (List.range t, [])) :=
    hfold (List.range s) (List.range t, []) hinit (by simpa using hst)
  rcases hresult with ⟨_, hOnodup, _, _, hObound, _⟩
  constructor
  · simpa only [exists_subsetSampler_sample, List.nodup_reverse] using hOnodup
  · intro j hj
    apply hObound j
    simpa only [exists_subsetSampler_sample, List.mem_reverse] using hj

private def exists_subsetSampler_remainingAfter
    (t : ℕ) (xs : List ℕ) (k : ℕ) : List ℕ :=
  (xs.take k).foldl List.erase (List.range t)

/-- The value decoded from the `k`-th fixed-width block of the sampler's coin word. -/
private def exists_subsetSampler_blockValue
    (s b : ℕ) (r : BitString (s * b)) (k : Fin s) : ℕ :=
  (List.ofFn (BitString.block r k)).foldr Nat.bit 0

/-- A coin word has the required residue in each block when its `k`-th block selects `xs[k]`
from the list remaining after the first `k` desired outputs have been erased. -/
private def exists_subsetSampler_residueGood
    (s t : ℕ) (xs : List ℕ) (r : BitString (exists_subsetSampler_beta (s, t))) : Prop :=
  ∀ k : Fin s,
    exists_subsetSampler_blockValue s
      (exists_subsetSampler_coinsPerDraw s t) r k % (t - k.val) =
      (exists_subsetSampler_remainingAfter t xs k.val).idxOf
        (xs.getD k.val 0)

/-- Erasing a duplicate-free list from a duplicate-free list
preserves the unprocessed entries and subtracts one position for each erased entry. -/
private theorem exists_subsetSampler_foldl_erase_nodup_length
    (R ys : List ℕ) (hR : R.Nodup) (hys : ys.Nodup)
    (hmem : ∀ y ∈ ys, y ∈ R) :
    (ys.foldl List.erase R).Nodup ∧
      (ys.foldl List.erase R).length + ys.length = R.length ∧
      ∀ x ∈ R, x ∉ ys → x ∈ ys.foldl List.erase R := by
  induction ys generalizing R with
  | nil =>
      exact ⟨hR, by simp, fun _ hx _ => hx⟩
  | cons a ys ih =>
      have hcons := List.nodup_cons.mp hys
      have ha : a ∈ R := hmem a (by simp)
      have htailMem : ∀ y ∈ ys, y ∈ R.erase a := by
        intro y hy
        have hne : y ≠ a := by
          intro heq
          subst y
          exact hcons.1 hy
        exact hR.mem_erase_iff.mpr ⟨hne, hmem y (by simp [hy])⟩
      have htail := ih (R.erase a) (hR.erase a) hcons.2 htailMem
      have hfold : (a :: ys).foldl List.erase R = ys.foldl List.erase (R.erase a) := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hfold]
        exact htail.1
      · rw [hfold]
        have herase := List.length_erase_add_one ha
        simp only [List.length_cons]
        omega
      · intro x hxR hxnot
        rw [hfold]
        have hne : x ≠ a := by
          intro heq
          subst x
          exact hxnot (by simp)
        have hxErase : x ∈ R.erase a := hR.mem_erase_iff.mpr ⟨hne, hxR⟩
        exact htail.2.2 x hxErase (by
          intro hxys
          exact hxnot (by simp [hxys]))

/-- After erasing the first `k` distinct desired outputs,
the remaining list is duplicate-free, has length `t-k`, and contains the next desired output. -/
private theorem exists_subsetSampler_remainingAfter_nodup_length
    (s t : ℕ) (xs : List ℕ) (hlen : xs.length = s)
    (hnodup : xs.Nodup) (hbound : ∀ x ∈ xs, x < t) :
    ∀ k : Fin s,
      (exists_subsetSampler_remainingAfter t xs k.val).Nodup ∧
        (exists_subsetSampler_remainingAfter t xs k.val).length =
          t - k.val ∧ xs.getD k.val 0 ∈
          exists_subsetSampler_remainingAfter t xs k.val := by
  intro k
  let ys := xs.take k.val
  have hysNodup : ys.Nodup := hnodup.sublist (List.take_sublist k.val xs)
  have hysMem : ∀ y ∈ ys, y ∈ List.range t := by
    intro y hy
    exact List.mem_range.mpr (hbound y ((List.take_sublist k.val xs).subset hy))
  have hinv :=
    exists_subsetSampler_foldl_erase_nodup_length
      (List.range t) ys (List.nodup_range) hysNodup hysMem
  have hgetlt : k.val < xs.length := by simp [hlen]
  have hgetmem : xs[k.val] ∈ xs := List.getElem_mem _
  have hidx : xs.idxOf xs[k.val] = k.val := hnodup.idxOf_getElem k.val hgetlt
  have hnot : xs[k.val] ∉ ys := by
    intro hy
    have htake : xs[k.val] ∈ xs.take k.val := by simpa [ys] using hy
    rw [List.mem_take_iff_idxOf_lt hgetmem] at htake
    omega
  have hgetD : xs.getD k.val 0 = xs[k.val] := List.getD_eq_getElem _ _ hgetlt
  have hgetBound : xs.getD k.val 0 ∈ List.range t := by
    rw [hgetD, List.mem_range]
    exact hbound _ hgetmem
  have hlenTake : ys.length = k.val := by
    dsimp [ys]
    simp only [List.length_take]
    omega
  have hlenRem :
      (exists_subsetSampler_remainingAfter t xs k.val).length =
        t - k.val := by
    have hlenRemAdd :
        (exists_subsetSampler_remainingAfter t xs k.val).length +
          k.val = t := by
      simpa [exists_subsetSampler_remainingAfter, ys,
        List.length_range, hlenTake] using hinv.2.1
    omega
  refine ⟨?_, hlenRem, ?_⟩
  · dsimp [exists_subsetSampler_remainingAfter]
    rw [← show ys.foldl List.erase (List.range t) =
      (xs.take k.val).foldl List.erase (List.range t) from rfl]
    exact hinv.1
  · dsimp [exists_subsetSampler_remainingAfter]
    rw [← show ys.foldl List.erase (List.range t) =
      (xs.take k.val).foldl List.erase (List.range t) from rfl]
    have hnotD : xs.getD k.val 0 ∉ ys := by rw [hgetD]; exact hnot
    exact hinv.2.2 _ hgetBound hnotD

open Classical in
/-- Independent fixed-width blocks realize every tuple of
residues with at least the product of the quotient sizes many coin words. -/
private theorem exists_subsetSampler_prod_le_card_residueGood
    (s t : ℕ) (xs : List ℕ)
    (hidx : ∀ k : Fin s,
      (exists_subsetSampler_remainingAfter t xs k.val).idxOf
        (xs.getD k.val 0) < t - k.val) :
    (∏ k ∈ Finset.range s,
      (2 ^ exists_subsetSampler_coinsPerDraw s t / (t - k))) ≤
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_residueGood s t xs r).card := by
  classical
  let b := exists_subsetSampler_coinsPerDraw s t
  let N := 2 ^ b
  let Q := ∀ k : Fin s, Fin (N / (t - k.val))
  let code : Q → BitString (exists_subsetSampler_beta (s, t)) := fun q => by
    refine BitString.blocksEquiv.symm fun k => ?_
    let n := t - k.val
    let i :=
      (exists_subsetSampler_remainingAfter t xs k.val).idxOf
        (xs.getD k.val 0)
    have hi : i < n := hidx k
    have hq : (q k).val < N / n := (q k).isLt
    have hqSucc : (q k).val + 1 ≤ N / n := by omega
    have hprod : ((q k).val + 1) * n ≤ N := by
      calc
        ((q k).val + 1) * n ≤ (N / n) * n := Nat.mul_le_mul_right n hqSucc
        _ ≤ N := Nat.div_mul_le_self N n
    have hval : i + n * (q k).val < N := by
      calc
        i + n * (q k).val < n + n * (q k).val := Nat.add_lt_add_right hi _
        _ = ((q k).val + 1) * n := by ring
        _ ≤ N := hprod
    exact (BitString.equivFin b).symm ⟨i + n * (q k).val, hval⟩
  have hcodeVal (q : Q) (k : Fin s) :
      exists_subsetSampler_blockValue s b (code q) k =
        (exists_subsetSampler_remainingAfter t xs k.val).idxOf
            (xs.getD k.val 0) +
          (t - k.val) * (q k).val := by
    simp only [exists_subsetSampler_blockValue,
      code, BitString.block_blocksEquiv_symm]
    rw [← Cslib.BitString.lsbValue_eq_foldr_bit, Cslib.BitString.lsbValue_ofFn]
    simp
  have hcodeGood (q : Q) :
      exists_subsetSampler_residueGood s t xs (code q) := by
    intro k
    rw [hcodeVal]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hidx k)
  have hmaps : Set.MapsTo code (Finset.univ : Finset Q)
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_residueGood s t xs r) := by
    intro q _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcodeGood q⟩
  have hinj : Set.InjOn code (Finset.univ : Finset Q) := by
    intro q _ q' _ heq
    funext k
    apply Fin.ext
    let n := t - k.val
    let i :=
      (exists_subsetSampler_remainingAfter t xs k.val).idxOf
        (xs.getD k.val 0)
    have hn : 0 < n := by have := hidx k; omega
    have hblocks := congrFun
      (congrArg (BitString.blocksEquiv (m := s) (k := b)) heq) k
    simp only [code] at hblocks
    have hval := congrArg (fun w : BitString b => (BitString.equivFin b w).val) hblocks
    have hnum : i + n * (q k).val = i + n * (q' k).val := by
      simpa [i, n] using hval
    have hmul : n * (q k).val = n * (q' k).val := Nat.add_left_cancel hnum
    exact Nat.eq_of_mul_eq_mul_left hn hmul
  have hcardQ : (Finset.univ : Finset Q).card =
      ∏ k ∈ Finset.range s, (2 ^ b / (t - k)) := by
    calc
      _ = Fintype.card Q := Finset.card_univ
      _ = ∏ k : Fin s, Fintype.card (Fin (N / (t - k.val))) := Fintype.card_pi
      _ = ∏ k : Fin s, N / (t - k.val) := by simp
      _ = ∏ k ∈ Finset.range s, N / (t - k) := by
        simpa using (Finset.prod_range (fun k : ℕ => N / (t - k))).symm
  have hcount := Finset.card_le_card_of_injOn code hmaps hinj
  calc
    ∏ k ∈ Finset.range s, (2 ^ exists_subsetSampler_coinsPerDraw s t / (t - k)) =
        (Finset.univ : Finset Q).card := by simpa [b, N] using hcardQ.symm
    _ ≤ (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_residueGood s t xs r).card := hcount

/-- If each block selects the next desired entry from the
current remaining list, the sampler's fold returns exactly the prescribed ordering. -/
private theorem exists_subsetSampler_sample_eq_of_residueGood
    (s t : ℕ) (xs : List ℕ) (hlen : xs.length = s)
    (hremaining : ∀ k : Fin s,
      (exists_subsetSampler_remainingAfter t xs k.val).Nodup ∧
        (exists_subsetSampler_remainingAfter t xs k.val).length =
          t - k.val ∧ xs.getD k.val 0 ∈
          exists_subsetSampler_remainingAfter t xs k.val)
    (r : BitString (exists_subsetSampler_beta (s, t)))
    (hgood : exists_subsetSampler_residueGood s t xs r) :
    exists_subsetSampler_sample ((s, t), List.ofFn r) = xs := by
  classical
  let b := exists_subsetSampler_coinsPerDraw s t
  let draw : List ℕ × List ℕ → ℕ → List ℕ × List ℕ :=
    fun state _ => exists_subsetSampler_draw s t (List.ofFn r) state
  have hfold : ∀ k, k ≤ s →
      (List.range k).foldl draw (List.range t, []) =
        (exists_subsetSampler_remainingAfter t xs k,
          (xs.take k).reverse) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [draw, exists_subsetSampler_remainingAfter]
    | succ k ih =>
        intro hks
        have hk : k < s := by omega
        have hkLe : k ≤ s := by omega
        have hkxs : k < xs.length := by simpa [hlen] using hk
        have hprev := ih hkLe
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hprev]
        let rem := exists_subsetSampler_remainingAfter t xs k
        have hrem := hremaining ⟨k, hk⟩
        have htakeLen : (xs.take k).length = k := by
          simp only [List.length_take]
          omega
        have htakeSucc : xs.take (k + 1) = xs.take k ++ [xs[k]] :=
          List.take_succ_eq_append_getElem hkxs
        let raw := ((List.ofFn r).drop ((xs.take k).reverse.length * b)).take b |>.foldr Nat.bit 0
        have hblock : ((List.ofFn r).drop (k * b)).take b =
            List.ofFn (BitString.block r ⟨k, hk⟩) := by
          simpa [BitString.listBlock, exists_subsetSampler_beta] using
            (BitString.listBlock_ofFn (m := s) (k := b) (z := r) ⟨k, hk⟩)
        have hraw : raw =
            exists_subsetSampler_blockValue s b r
              ⟨k, hk⟩ := by
          dsimp [raw]
          rw [List.length_reverse, htakeLen, hblock]
          rfl
        have hidx : rem.idxOf (xs.getD k 0) < rem.length :=
          List.idxOf_lt_length_of_mem hrem.2.2
        have hselect : rem.getD (raw % rem.length) 0 = xs.getD k 0 := by
          rw [hrem.2.1, hraw, hgood ⟨k, hk⟩]
          rw [List.getD_eq_getElem _ _ hidx]
          exact List.getElem_idxOf hidx
        have hremSucc :
            exists_subsetSampler_remainingAfter t xs (k + 1) =
              rem.erase (xs.getD k 0) := by
          dsimp [rem, exists_subsetSampler_remainingAfter]
          rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.getD_eq_getElem _ _ hkxs]
        have hrevSucc : xs.getD k 0 :: (xs.take k).reverse =
            (xs.take (k + 1)).reverse := by
          rw [List.getD_eq_getElem _ _ hkxs, htakeSucc, List.reverse_append]
          simp
        change (rem.erase (rem.getD (raw % rem.length) 0),
          rem.getD (raw % rem.length) 0 :: (xs.take k).reverse) =
          (exists_subsetSampler_remainingAfter t xs (k + 1),
            (xs.take (k + 1)).reverse)
        rw [hselect, hremSucc, hrevSucc]
  have hfinal := hfold s (le_rfl)
  change (((List.range s).foldl
      (fun state _ => exists_subsetSampler_draw s t (List.ofFn r) state)
      (List.range t, [])).2.reverse) = xs
  rw [hfinal]
  simp [hlen]

/-- For one fixed ordering of `s` distinct positions below `t`, there are at least the product
of the quotient sizes many coin words on which the sampler returns this ordering. -/
private theorem exists_subsetSampler_prod_le_card_sample_eq
    (s t : ℕ) (xs : List ℕ) (hlen : xs.length = s)
    (hnodup : xs.Nodup) (hbound : ∀ x ∈ xs, x < t) :
    (∏ k ∈ Finset.range s,
      (2 ^ exists_subsetSampler_coinsPerDraw s t / (t - k))) ≤
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_sample ((s, t), List.ofFn r) = xs).card := by
  classical
  have hremaining := exists_subsetSampler_remainingAfter_nodup_length
    s t xs hlen hnodup hbound
  have hidx : ∀ k : Fin s,
      (exists_subsetSampler_remainingAfter t xs k.val).idxOf
        (xs.getD k.val 0) < t - k.val := by
    intro k
    rw [← hremaining k |>.2.1]
    exact List.idxOf_lt_length_iff.mpr (hremaining k |>.2.2)
  have hcount := exists_subsetSampler_prod_le_card_residueGood
    s t xs hidx
  have hsubset :
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_residueGood s t xs r) ⊆
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_sample ((s, t), List.ofFn r) = xs) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact exists_subsetSampler_sample_eq_of_residueGood
      s t xs hlen hremaining r hr
  exact hcount.trans (Finset.card_le_card hsubset)

/-- The fibers for the `s!` distinct orders of `P` are disjoint, so their individual lower
bounds add. -/
private theorem exists_subsetSampler_factorial_mul_le_card
    (s t : ℕ) (hst : s ≤ t) (P : Finset ℕ) (hPcard : P.card = s)
    (M : ℕ)
    (horder : ∀ xs : List ℕ, xs.Nodup → xs.length = s → xs.toFinset = P →
      M ≤ (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_sample ((s, t), List.ofFn r) = xs).card) :
    s.factorial * M ≤
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        (exists_subsetSampler_sample ((s, t), List.ofFn r)).toFinset = P).card := by
  classical
  let O : Finset (List ℕ) := P.toList.permutations.toFinset
  let R : Finset (BitString (exists_subsetSampler_beta (s, t))) :=
    Finset.univ.filter fun r =>
      (exists_subsetSampler_sample ((s, t), List.ofFn r)).toFinset = P
  have hOcard : O.card = s.factorial := by
    dsimp [O]
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ P.nodup_toList),
      List.length_permutations, Finset.length_toList, hPcard]
  have hmaps : (R : Set (BitString (exists_subsetSampler_beta (s, t)))).MapsTo
      (fun r => exists_subsetSampler_sample ((s, t), List.ofFn r)) O := by
    intro r hr
    have hset : (exists_subsetSampler_sample ((s, t), List.ofFn r)).toFinset = P := by
      change r ∈ R at hr
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr
    have hout := exists_subsetSampler_sample_nodup_lt s t hst (List.ofFn r)
    have hp : List.Perm (exists_subsetSampler_sample ((s, t), List.ofFn r)) P.toList :=
      List.perm_of_nodup_nodup_toFinset_eq hout.1 P.nodup_toList
        (hset.trans (by simp))
    change exists_subsetSampler_sample ((s, t), List.ofFn r) ∈
      P.toList.permutations.toFinset
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr hp)
  have hcard : R.card = ∑ xs ∈ O,
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_sample ((s, t), List.ofFn r) = xs).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro xs hxs
    change xs ∈ P.toList.permutations.toFinset at hxs
    congr 1
    ext r
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro heq
      have hperm : List.Perm xs P.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp hxs)
      have hxsset : xs.toFinset = P :=
        (List.toFinset_eq_of_perm xs P.toList hperm).trans (by simp)
      exact ⟨heq ▸ hxsset, heq⟩
  have hsum : ∑ xs ∈ O, M ≤ ∑ xs ∈ O,
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        exists_subsetSampler_sample ((s, t), List.ofFn r) = xs).card :=
    Finset.sum_le_sum fun xs hxs => by
      change xs ∈ P.toList.permutations.toFinset at hxs
      have hperm : List.Perm xs P.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp hxs)
      have hnodup : xs.Nodup := hperm.nodup_iff.mpr P.nodup_toList
      have hlen : xs.length = s := by
        rw [hperm.length_eq, Finset.length_toList, hPcard]
      have hxsset : xs.toFinset = P :=
        (List.toFinset_eq_of_perm xs P.toList hperm).trans (by simp)
      exact horder xs hnodup hlen hxsset
  calc
    s.factorial * M = ∑ xs ∈ O, M := by simp [hOcard]
    _ ≤ ∑ xs ∈ O,
        (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
          exists_subsetSampler_sample ((s, t), List.ofFn r) = xs).card := hsum
    _ = R.card := hcard.symm

/-- The modulo-remainder loss and `2 ^ b > 4 * s * t` imply the required numerical lower
bound. -/
private theorem exists_subsetSampler_three_mul_le_choose_mul_prod
    (s t : ℕ) (hst : s ≤ t) :
    3 * 2 ^ exists_subsetSampler_beta (s, t) ≤
      4 * t.choose s * (s.factorial *
        (∏ k ∈ Finset.range s,
          (2 ^ exists_subsetSampler_coinsPerDraw s t / (t - k)))) := by
  by_cases hs : s = 0
  · subst s
    norm_num [exists_subsetSampler_beta, exists_subsetSampler_coinsPerDraw]
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    let b := exists_subsetSampler_coinsPerDraw s t
    let x := 2 ^ b
    let M := ∏ k ∈ Finset.range s, (x / (t - k))
    change 3 * 2 ^ (s * b) ≤ 4 * t.choose s * (s.factorial * M)
    have hxpos : 0 < x := by positivity
    have hlarge : 4 * s * t < x := by
      dsimp [x, b, exists_subsetSampler_coinsPerDraw]
      have h := Nat.lt_size_self (4 * s * t + 1)
      omega
    have hstle : 1 * t ≤ s * t := Nat.mul_le_mul_right t (by omega : 1 ≤ s)
    have hfour : 4 * t ≤ 4 * s * t := by
      nlinarith [hstle]
    have htle : t ≤ x := by omega
    have hbern : ∀ k : ℕ, x ^ (k + 1) ≤ x * (x - t) ^ k + k * t * x ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsubadd : x - t + t = x := Nat.sub_add_cancel htle
        have hsuble : x - t ≤ x := Nat.sub_le _ _
        have hterm : k * t * x ^ k * (x - t) ≤ k * t * x ^ (k + 1) := by
          calc
            k * t * x ^ k * (x - t) ≤ k * t * x ^ k * x :=
              Nat.mul_le_mul_left _ hsuble
            _ = k * t * x ^ (k + 1) := by rw [pow_succ]; ring
        calc
          x ^ ((k + 1) + 1) = x ^ (k + 1) * (x - t) + x ^ (k + 1) * t := by
            calc
              x ^ ((k + 1) + 1) = x ^ (k + 1) * x := by rw [pow_succ]
              _ = x ^ (k + 1) * ((x - t) + t) := by rw [hsubadd]
              _ = x ^ (k + 1) * (x - t) + x ^ (k + 1) * t := by ring
          _ ≤ (x * (x - t) ^ k + k * t * x ^ k) * (x - t) + x ^ (k + 1) * t :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
          _ = x * (x - t) ^ (k + 1) +
              k * t * x ^ k * (x - t) + t * x ^ (k + 1) := by
            rw [pow_succ]
            ring
          _ ≤ x * (x - t) ^ (k + 1) +
              k * t * x ^ (k + 1) + t * x ^ (k + 1) := by
            exact Nat.add_le_add_right (Nat.add_le_add_left hterm _) _
          _ = x * (x - t) ^ (k + 1) + (k + 1) * t * x ^ (k + 1) := by ring
    have hprod : t.descFactorial s * M ≥ (x - t) ^ s := by
      calc
        t.descFactorial s * M =
            (∏ k ∈ Finset.range s, (t - k)) *
              (∏ k ∈ Finset.range s, (x / (t - k))) := by
          simp only [M, Nat.descFactorial_eq_prod_range]
        _ = ∏ k ∈ Finset.range s, ((t - k) * (x / (t - k))) := by
          rw [← Finset.prod_mul_distrib]
        _ ≥ ∏ _k ∈ Finset.range s, (x - t) := by
          apply Finset.prod_le_prod
          intro k hk
          have hklt : k < s := Finset.mem_range.mp hk
          have hden : 0 < t - k := by omega
          have hmod := Nat.mod_lt x hden
          have hdiv := Nat.mod_add_div x (t - k)
          omega
        _ = (x - t) ^ s := by simp
    have hfactor : t.descFactorial s * M = t.choose s * (s.factorial * M) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    have hproductBound : t.choose s * (s.factorial * M) ≥ (x - t) ^ s := by
      rw [← hfactor]
      exact hprod
    have hstbound : 4 * s * t ≤ x := Nat.le_of_lt hlarge
    have hstpow : 4 * s * t * x ^ s ≤ x * x ^ s :=
      Nat.mul_le_mul_right _ hstbound
    have hbern4 := Nat.mul_le_mul_left 4 (hbern s)
    have hscaledBernoulli : 3 * x ^ (s + 1) ≤ 4 * x * (x - t) ^ s := by
      have hbern4' : 4 * x ^ (s + 1) ≤
          4 * x * (x - t) ^ s + 4 * s * t * x ^ s := by
        nlinarith [hbern4]
      have herror : 4 * s * t * x ^ s ≤ x ^ (s + 1) := by
        calc
          4 * s * t * x ^ s ≤ x * x ^ s := hstpow
          _ = x ^ (s + 1) := by rw [pow_succ]; ring
      omega
    have hmul := Nat.mul_le_mul_left (4 * x) hproductBound
    have hcancelScaled :
        (3 * x ^ s) * x ≤ (4 * (t.choose s * (s.factorial * M))) * x := by
      calc
        (3 * x ^ s) * x = 3 * x ^ (s + 1) := by rw [pow_succ]; ring
        _ ≤ 4 * x * (x - t) ^ s := hscaledBernoulli
        _ ≤ 4 * x * (t.choose s * (s.factorial * M)) := hmul
        _ = (4 * (t.choose s * (s.factorial * M))) * x := by ring
    have hcancel : 3 * x ^ s ≤ 4 * (t.choose s * (s.factorial * M)) := by
      exact Nat.le_of_mul_le_mul_right hcancelScaled hxpos
    have hexp : 2 ^ (s * b) = x ^ s := by
      dsimp [x]
      rw [Nat.mul_comm s b, pow_mul]
    have hresult : 3 * 2 ^ (s * b) ≤ 4 * t.choose s * (s.factorial * M) := by
      simpa only [hexp, Nat.mul_assoc] using hcancel
    exact hresult

/-- Counting the fair-coin words for each ordered sequence of distinct draws, using the
modulo-remainder loss bound, and summing over the `s!` orders of a fixed `s`-element set gives
the binomial lower bound on the number of coin words sampling this set. -/
private theorem exists_subsetSampler_three_mul_le_choose_mul_card :
    ∀ s t : ℕ, s ≤ t → ∀ P : Finset ℕ, P ⊆ Finset.range t → P.card = s →
      3 * 2 ^ exists_subsetSampler_beta (s, t) ≤
        4 * t.choose s * (Finset.univ.filter fun r : BitString
          (exists_subsetSampler_beta (s, t)) =>
            (exists_subsetSampler_sample ((s, t), List.ofFn r)).toFinset = P).card := by
  intro s t hst P hPsub hPcard
  let M := ∏ k ∈ Finset.range s,
    (2 ^ exists_subsetSampler_coinsPerDraw s t / (t - k))
  have hsum : s.factorial * M ≤
      (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
        (exists_subsetSampler_sample ((s, t), List.ofFn r)).toFinset = P).card := by
    apply exists_subsetSampler_factorial_mul_le_card s t hst P hPcard M
    intro xs hnodup hlen hxs
    have hbound : ∀ x ∈ xs, x < t := by
      intro x hx
      have hxP : x ∈ P := by
        rw [← hxs]
        exact List.mem_toFinset.mpr hx
      exact Finset.mem_range.mp (hPsub hxP)
    simpa only [M] using
      exists_subsetSampler_prod_le_card_sample_eq s t xs hlen hnodup hbound
  have hnum := exists_subsetSampler_three_mul_le_choose_mul_prod s t hst
  calc
    3 * 2 ^ exists_subsetSampler_beta (s, t) ≤
        4 * t.choose s * (s.factorial * M) := by simpa only [M] using hnum
    _ ≤ 4 * t.choose s *
        (Finset.univ.filter fun r : BitString (exists_subsetSampler_beta (s, t)) =>
          (exists_subsetSampler_sample ((s, t), List.ofFn r)).toFinset = P).card := by
      exact Nat.mul_le_mul_left _ hsum

/-- The number of coins is unary polynomial-time computable by unary arithmetic and binary
bit-length. -/
private theorem exists_subsetSampler_beta_computable :
    ComputableInPolyTime exists_subsetSampler_beta (encProd encUnary encUnary) encUnary := by
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
      (encProd encUnary encUnary) encUnary := ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
      (encProd encUnary encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 * p.2 + 1)
      (encProd encUnary encUnary) encUnary := by
    exact ((ComputableInPolyTime.const 4).unary_mul' hs).unary_mul' ht |>.unary_add'
      (ComputableInPolyTime.const 1)
  have hwidth : ComputableInPolyTime (fun p : ℕ × ℕ => (4 * p.1 * p.2 + 1).size)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hbase)
  have hbeta := hs.unary_mul' hwidth
  change ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * (4 * p.1 * p.2 + 1).size)
    (encProd encUnary encUnary) encUnary
  exact hbeta

/-- The first-index slices implement erasure, including when the value is absent. -/
private theorem exists_subsetSampler_erase_eq_take_append_drop
    (l : List ℕ) (x : ℕ) :
    l.erase x = l.take (l.idxOf x) ++ l.drop (l.idxOf x + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = x
    · subst a
      simp
    · simp [h, ih, Nat.add_assoc]

/-- Erasing a natural from a unary framed list is polynomial-time via its first index and two
list slices. -/
private theorem exists_subsetSampler_erase_computable :
    ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.erase q.2)
      (encProd (encList encUnary) encUnary) (encList encUnary) := by
  have hidx := ComputableInPolyTime.idxOf encUnary
  have hl := ComputableInPolyTime.fst (encList encUnary) encUnary
  have htake := ComputableInPolyTime.listTakeWithInput hl hidx
  have hdrop := ComputableInPolyTime.listDropWithInput hl
    (hidx.unary_add' (ComputableInPolyTime.const 1))
  convert ComputableInPolyTime.listAppend' htake hdrop using 1
  funext q
  exact exists_subsetSampler_erase_eq_take_append_drop q.1 q.2

/-- One draw, including its block read, remainder lookup, erasure and output cons, is
polynomial-time. -/
private theorem exists_subsetSampler_draw_computable :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        exists_subsetSampler_draw q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd encSamplerInput (encProd (encList encUnary) (encList encUnary)))
      (encProd (encList encUnary) (encList encUnary)) := by
  let encIn := encSamplerInput
  let encState := encProd (encList encUnary) (encList encUnary)
  let encArg := encProd encIn encState
  let width := fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
    exists_subsetSampler_coinsPerDraw q.1.1.1 q.1.1.2
  let block := fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
    (q.1.2.drop (q.2.2.length * width q)).take (width q)
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        4 * q.1.1.1 * q.1.1.2 + 1) encArg encUnary := by
    fun_prop
  have hwidth : ComputableInPolyTime width encArg encUnary := by
    dsimp [width, exists_subsetSampler_coinsPerDraw]
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hbase)
  have hcoins : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => q.1.2)
      encArg encBits := by
    fun_prop
  have hO : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => q.2.2)
      encArg (encList encUnary) := by
    fun_prop
  have hOlen : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => q.2.2.length)
      encArg encUnary := (ComputableInPolyTime.length_list encUnary).comp hO
  have hoffset : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => q.2.2.length * width q)
      encArg encUnary := hOlen.unary_mul' hwidth
  have hblock : ComputableInPolyTime block encArg encBits := by
    dsimp [block]
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hcoins hoffset) hwidth
  have hrawBin : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => ofBits (block q))
      encArg encNat := ComputableInPolyTime.bitsToNat.comp hblock
  let cap := fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
    2 * (4 * q.1.1.1 * q.1.1.2 + 1) + 1
  have hcap : ComputableInPolyTime cap encArg encUnary := by
    dsimp [cap]
    fun_prop
  have hraw_le (q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ)) :
      ofBits (block q) ≤ cap q := by
    have hlen : (block q).length ≤ width q := by simp [block]
    calc
      ofBits (block q) ≤ 2 ^ (block q).length := (ofBits_lt_two_pow _).le
      _ ≤ 2 ^ width q := Nat.pow_le_pow_right (by decide) hlen
      _ ≤ cap q := by
        simpa [cap, width, exists_subsetSampler_coinsPerDraw] using
          (Nat.two_pow_size_le (4 * q.1.1.1 * q.1.1.2 + 1))
  have hraw : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => ofBits (block q))
      encArg encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hrawBin hcap hraw_le
  have hR : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => q.2.1)
      encArg (encList encUnary) := by
    fun_prop
  have hRlen : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) => q.2.1.length)
      encArg encUnary := (ComputableInPolyTime.length_list encUnary).comp hR
  have hmod : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        ofBits (block q) % q.2.1.length) encArg encUnary := hraw.unary_mod' hRlen
  have hx : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        q.2.1.getD (ofBits (block q) % q.2.1.length) 0) encArg encUnary :=
    (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hR.prod hmod)
  have hRnew : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        q.2.1.erase (q.2.1.getD (ofBits (block q) % q.2.1.length) 0))
      encArg (encList encUnary) :=
    (exists_subsetSampler_erase_computable.comp
      (hR.prod hx)).of_enc_eq (fun q => rfl)
  have hOnew : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        q.2.1.getD (ofBits (block q) % q.2.1.length) 0 :: q.2.2)
      encArg (encList encUnary) := ComputableInPolyTime.cons' hx hO
  have hanswer : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ) =>
        (q.2.1.erase (q.2.1.getD (ofBits (block q) % q.2.1.length) 0),
          q.2.1.getD (ofBits (block q) % q.2.1.length) 0 :: q.2.2)) encArg encState :=
    ComputableInPolyTime.pair (enc₁ := encList encUnary) (enc₂ := encList encUnary)
      (enc := encState) hRnew hOnew
  convert hanswer using 1
  funext q
  simp [exists_subsetSampler_draw, width, block, ofBits]

/-- After any prefix of the draw loop, the encoded pair of remaining positions and outputs has
polynomial size. -/
private theorem exists_subsetSampler_state_length_le
    (p : (ℕ × ℕ) × List Bool) (i : ℕ)
    (hi : i ≤ (List.range p.1.1).length) :
    (encProd (encList encUnary) (encList encUnary)
      (((List.range p.1.1).take i).foldl
        (fun state _ => exists_subsetSampler_draw p.1.1 p.1.2 p.2 state)
        (List.range p.1.2, []))).length ≤
      10 * ((encSamplerInput p).length + 1) ^ 2 := by
  let s := p.1.1
  let t := p.1.2
  let r := p.2
  let draw : List ℕ × List ℕ → ℕ → List ℕ × List ℕ := fun state _ =>
    exists_subsetSampler_draw s t r state
  have his : i ≤ s := by simpa [s] using hi
  have hinv : ∀ j : ℕ,
      let state := (List.range j).foldl draw (List.range t, [])
      state.1.length ≤ t ∧ state.2.length = j ∧
        (∀ x ∈ state.1, x ≤ t) ∧ (∀ x ∈ state.2, x ≤ t) := by
    intro j
    induction j with
    | zero =>
      simp [draw, List.mem_range]
      omega
    | succ j ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rcases ih with ⟨hRlen, hOlen, hR, hO⟩
      let state := (List.range j).foldl draw (List.range t, [])
      let raw := (r.drop (state.2.length * exists_subsetSampler_coinsPerDraw s t)).take
        (exists_subsetSampler_coinsPerDraw s t) |>.foldr Nat.bit 0
      let x := state.1.getD (raw % state.1.length) 0
      have hx : x ≤ t := List.getD_le_of_forall_le hR _
      have hR' : ∀ y ∈ state.1.erase x, y ≤ t := fun y hy =>
        hR y (List.mem_of_mem_erase hy)
      change (state.1.erase x).length ≤ t ∧ (x :: state.2).length = j + 1 ∧
        (∀ y ∈ state.1.erase x, y ≤ t) ∧ (∀ y ∈ x :: state.2, y ≤ t)
      refine ⟨(List.length_erase_le ..).trans hRlen, ?_, hR', ?_⟩
      · rw [List.length_cons, hOlen]
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx
        · exact hO y hy
  have htake : (List.range s).take i = List.range i := by
    rw [List.take_range, Nat.min_eq_left his]
  let state := ((List.range s).take i).foldl
    (fun state _ => exists_subsetSampler_draw s t r state) (List.range t, [])
  have hInv := hinv i
  rw [← htake] at hInv
  rcases hInv with ⟨hRlen, hOlen, hR, hO⟩
  let n := (encSamplerInput p).length
  have hpair : (encProd encUnary encUnary p.1).length ≤ n := by
    exact length_le_encProd_left (encProd encUnary encUnary) encBits p
  have hs : s ≤ n := by
    have h := length_le_encProd_left encUnary encUnary p.1
    simpa [s, encUnary_apply] using h.trans hpair
  have ht : t ≤ n := by
    have h := length_le_encProd_right encUnary encUnary p.1
    simpa [t, encUnary_apply] using h.trans hpair
  have hfact : 2 * t + 1 ≤ 2 * n + 1 := by omega
  have hRenc : (encList encUnary state.1).length ≤ state.1.length * (2 * t + 1) :=
    length_encList_le encUnary state.1 (fun x hx => by
      simpa only [encUnary_apply, List.length_replicate] using hR x hx)
  have hOenc : (encList encUnary state.2).length ≤ state.2.length * (2 * t + 1) :=
    length_encList_le encUnary state.2 (fun x hx => by
      simpa only [encUnary_apply, List.length_replicate] using hO x hx)
  have hRproduct : state.1.length * (2 * t + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul (hRlen.trans ht) hfact
  have hOlen' : state.2.length ≤ n := by rw [hOlen]; exact his.trans hs
  have hOproduct : state.2.length * (2 * t + 1) ≤ n * (2 * n + 1) :=
    Nat.mul_le_mul hOlen' hfact
  change (encProd (encList encUnary) (encList encUnary) state).length ≤
    10 * (n + 1) ^ 2
  simp only [length_encProd]
  nlinarith

/-- The draw loop and its list operations are uniformly polynomial-time computable on the
encoded unary parameters and coins. -/
private theorem exists_subsetSampler_sample_computable :
    ComputableInPolyTime exists_subsetSampler_sample encSamplerInput (encList encUnary) := by
  let encIn := encSamplerInput
  let encState := encProd (encList encUnary) (encList encUnary)
  have hlist : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => List.range p.1.1)
      encIn (encList encUnary) := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (List.range p.1.2, [])) encIn encState := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ)) × ℕ =>
        exists_subsetSampler_draw q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2)
      (encProd (encProd encIn encState) encUnary) encState := by
    have hproj : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List Bool) × (List ℕ × List ℕ)) × ℕ => q.1)
        (encProd (encProd encIn encState) encUnary) (encProd encIn encState) :=
      ComputableInPolyTime.fst (encProd encIn encState) encUnary
    exact exists_subsetSampler_draw_computable.comp hproj
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        (List.range p.1.1).foldl
          (fun state _ => exists_subsetSampler_draw p.1.1 p.1.2 p.2 state)
          (List.range p.1.2, [])) encIn encState := by
    exact ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encUnary)
      (encB := encState) (encL := encList encUnary) (encP := encIn)
      (par := id) (list := fun p => List.range p.1.1)
      (init := fun p => (List.range p.1.2, []))
      (step := fun p state _ => exists_subsetSampler_draw p.1.1 p.1.2 p.2 state)
      (B := fun p => 10 * ((encIn p).length + 1) ^ 2)
      ComputableInPolyTime.id' hlist hinit hstep
      ((PolyBounded.const 10).mul ((PolyBounded.self.add (.const 1)).pow 2)) (by
        intro p i hi
        simpa only [encIn, encState, id] using
          exists_subsetSampler_state_length_le p i hi)
  have hsecond : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        ((List.range p.1.1).foldl
          (fun state _ => exists_subsetSampler_draw p.1.1 p.1.2 p.2 state)
          (List.range p.1.2, [])).2.reverse) encIn (encList encUnary) := by
    exact (ComputableInPolyTime.listReverse encUnary).comp
      ((ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hfold)
  unfold exists_subsetSampler_sample
  exact hsecond

open Classical in
/-- Sampler for subsets. Subsets of `s` positions among `t` are sampled with fair coins: there
are a number `β (s, t)` of coins and a sampler, both computable in polynomial time for unary `s`
and `t`, such that for `s ≤ t` the sampler returns a list of `s` distinct positions below `t`,
and every set of `s` positions is the set of entries of the returned list on at least a
`(3 / 4) / C(t, s)` fraction of the coin words. -/
theorem exists_subsetSampler :
    ∃ (β : ℕ × ℕ → ℕ) (sample : (ℕ × ℕ) × List Bool → List ℕ),
      ComputableInPolyTime β (encProd encUnary encUnary) encUnary ∧
      ComputableInPolyTime sample encSamplerInput (encList encUnary) ∧
      ∀ s t : ℕ, s ≤ t →
        (∀ r : List Bool, (sample ((s, t), r)).length = s ∧ (sample ((s, t), r)).Nodup ∧
          ∀ j ∈ sample ((s, t), r), j < t) ∧
        ∀ P : Finset ℕ, P ⊆ Finset.range t → P.card = s →
          3 * 2 ^ β (s, t) ≤
            4 * t.choose s * (Finset.univ.filter fun r : BitString (β (s, t)) =>
              (sample ((s, t), List.ofFn r)).toFinset = P).card := by
  refine ⟨exists_subsetSampler_beta, exists_subsetSampler_sample, ?_, ?_, ?_⟩
  · exact exists_subsetSampler_beta_computable
  · exact exists_subsetSampler_sample_computable
  · intro s t hst
    refine ⟨?_, exists_subsetSampler_three_mul_le_choose_mul_card s t hst⟩
    intro r
    exact ⟨exists_subsetSampler_sample_length s t r,
      exists_subsetSampler_sample_nodup_lt s t hst r⟩

/-! ### The two decoding steps -/

/-! #### The Goldreich–Levin step -/

/-- The number of masks of the Goldreich–Levin step for the arity `t` and the inverse advantage
`g`: the bit length of `2 g² t + 1`, so that `2 g² t < 2 ^ K - 1`. -/
def glMasks (t g : ℕ) : ℕ :=
  (2 * g ^ 2 * t + 1).size

/-- The inverse agreement of the Goldreich–Levin step: `g · 2 ^ (K + 3)` for `K` masks; this is
the inverse of the fraction `γ / 2 ^ (K + 3)` of the library's Claim 4.4 at advantage
`γ = 1 / g`. -/
def glInverse (t g : ℕ) : ℕ :=
  g * 2 ^ (glMasks t g + 3)

/-- The parameters of the Goldreich–Levin step: there is at least one mask, there are enough
masks for Claim 4.4 at advantage `1 / g`, the number of advice words `2 ^ K` is at most the
inverse agreement, and the inverse agreement is positive and at most `48 g³ (t + 1)`. -/
theorem gl_parameters {t g : ℕ} (hg : 0 < g) :
    0 < glMasks t g ∧
      (t : ℝ) ≤ 2 * ((1 / (g : ℝ)) / 2) ^ 2 * (2 ^ glMasks t g - 1 : ℕ) ∧
      2 ^ glMasks t g ≤ glInverse t g ∧
      0 < glInverse t g ∧ glInverse t g ≤ 48 * g ^ 3 * (t + 1) := by
  let K := glMasks t g
  let N := 2 * g ^ 2 * t + 1
  have hg1 : 1 ≤ g := by omega
  have hK : 0 < K := by
    dsimp [K, glMasks, N]
    apply Nat.size_pos.mpr
    positivity
  have hrange : 2 * g ^ 2 * t + 1 < 2 ^ K := by
    simpa only [K, N, glMasks] using Nat.lt_size_self (2 * g ^ 2 * t + 1)
  have hthreshold : 2 * g ^ 2 * t ≤ 2 ^ K - 1 := by omega
  have hthresholdR : (2 : ℝ) * (g : ℝ) ^ 2 * (t : ℝ) ≤
      ((2 ^ K - 1 : ℕ) : ℝ) := by
    exact_mod_cast hthreshold
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have hfactor : 2 * ((1 / (g : ℝ)) / 2) ^ 2 = 1 / (2 * (g : ℝ) ^ 2) := by
    field_simp
  have hsecond : (t : ℝ) ≤
      2 * ((1 / (g : ℝ)) / 2) ^ 2 * ((2 ^ K - 1 : ℕ) : ℝ) := by
    rw [hfactor]
    calc
      (t : ℝ) ≤ ((2 ^ K - 1 : ℕ) : ℝ) / (2 * (g : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (g : ℝ) ^ 2)).2 (by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hthresholdR)
      _ = 1 / (2 * (g : ℝ) ^ 2) * ((2 ^ K - 1 : ℕ) : ℝ) := by ring
  have hpowHalf : 2 ^ (K - 1) ≤ N := by
    have hKsize : K = N.size := rfl
    apply Nat.lt_size.mp
    rw [← hKsize]
    exact Nat.sub_lt hK (by omega)
  have hpowBound : 2 ^ K ≤ 2 * N := by
    have hK' : K - 1 + 1 = K := Nat.sub_add_cancel hK
    calc
      2 ^ K = 2 ^ (K - 1 + 1) := congrArg (fun q : ℕ => 2 ^ q) hK'.symm
      _ = 2 ^ (K - 1) * 2 := by rw [pow_succ]
      _ ≤ N * 2 := Nat.mul_le_mul_right 2 hpowHalf
      _ = 2 * N := by omega
  have hthird : 2 ^ K ≤ glInverse t g := by
    change 2 ^ K ≤ g * 2 ^ (K + 3)
    calc
      2 ^ K ≤ 2 ^ (K + 3) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      _ = 1 * 2 ^ (K + 3) := by simp
      _ ≤ g * 2 ^ (K + 3) := Nat.mul_le_mul_right _ hg1
  have hinvPos : 0 < glInverse t g := by
    change 0 < g * 2 ^ (K + 3)
    positivity
  have hg3 : g ≤ g ^ 3 := by
    have hgg : 1 ≤ g * g := by
      calc
        1 = 1 * 1 := by simp
        _ ≤ g * g := Nat.mul_le_mul hg1 hg1
    calc
      g = g * 1 := by simp
      _ ≤ g * (g * g) := Nat.mul_le_mul_left g hgg
      _ = g ^ 3 := by ring
  have htermT : 32 * g ^ 3 * t ≤ 48 * g ^ 3 * t := by
    have h := Nat.mul_le_mul_right (g ^ 3 * t) (by omega : 32 ≤ 48)
    simpa [Nat.mul_assoc] using h
  have htermG : 16 * g ≤ 48 * g ^ 3 := by
    calc
      16 * g ≤ 48 * g := Nat.mul_le_mul_right g (by omega)
      _ ≤ 48 * g ^ 3 := Nat.mul_le_mul_left 48 hg3
  have hbound : 16 * g * N ≤ 48 * g ^ 3 * (t + 1) := by
    calc
      16 * g * N = 32 * g ^ 3 * t + 16 * g := by dsimp [N]; ring
      _ ≤ 48 * g ^ 3 * t + 48 * g ^ 3 := Nat.add_le_add htermT htermG
      _ = 48 * g ^ 3 * (t + 1) := by ring
  have hinvBound : glInverse t g ≤ 48 * g ^ 3 * (t + 1) := by
    change g * 2 ^ (K + 3) ≤ 48 * g ^ 3 * (t + 1)
    calc
      g * 2 ^ (K + 3) = g * (2 ^ K * 8) := by rw [pow_add]; norm_num
      _ ≤ g * (2 * N * 8) := Nat.mul_le_mul_left g (Nat.mul_le_mul_right 8 hpowBound)
      _ = 16 * g * N := by ring
      _ ≤ 48 * g ^ 3 * (t + 1) := hbound
  exact ⟨hK, hsecond, hthird, hinvPos, hinvBound⟩

/-- The number of masks is computable in polynomial time, in unary. -/
theorem computableInPolyTime_glMasks {t g : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun ℓ => glMasks (t ℓ) (g ℓ)) encUnary encUnary := by
  change ComputableInPolyTime (fun ℓ : ℕ => Nat.size (2 * g ℓ ^ 2 * t ℓ + 1))
    encUnary encUnary
  have hpoly : ComputableInPolyTime (fun ℓ : ℕ => 2 * g ℓ ^ 2 * t ℓ + 1)
      encUnary encUnary := by
    have hproduct := (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) ((ComputableInPolyTime.unary_pow 2).comp hg)).unary_mul' ht
    exact ComputableInPolyTime.unary_add' hproduct (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hpoly)

set_option maxHeartbeats 1600000 in
-- The bounded binary-to-unary conversion needs more reduction fuel for the composed certificate.
/-- The inverse agreement is computable in polynomial time, in unary. -/
theorem computableInPolyTime_glInverse {t g : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun ℓ => glInverse (t ℓ) (g ℓ)) encUnary encUnary := by
  have hK := computableInPolyTime_glMasks ht hg
  have hexp : ComputableInPolyTime (fun ℓ => glMasks (t ℓ) (g ℓ) + 3)
      encUnary encUnary := hK.unary_add' (ComputableInPolyTime.const 3)
  have hpowBin := ComputableInPolyTime.binary_two_pow.comp hexp
  have hN : ComputableInPolyTime (fun ℓ => 2 * g ℓ ^ 2 * t ℓ + 1)
      encUnary encUnary := by
    exact (((ComputableInPolyTime.const 2).unary_mul'
      ((ComputableInPolyTime.unary_pow 2).comp hg)).unary_mul' ht).unary_add'
        (ComputableInPolyTime.const 1)
  have hbound : ComputableInPolyTime (fun ℓ => 16 * (2 * g ℓ ^ 2 * t ℓ + 1))
      encUnary encUnary := (ComputableInPolyTime.const 16).unary_mul' hN
  have hpow : ComputableInPolyTime (fun ℓ => 2 ^ (glMasks (t ℓ) (g ℓ) + 3))
      encUnary encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hpowBin hbound fun ℓ => by
      change 2 ^ ((2 * g ℓ ^ 2 * t ℓ + 1).size + 3) ≤
        16 * (2 * g ℓ ^ 2 * t ℓ + 1)
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
      calc
        2 ^ (2 * g ℓ ^ 2 * t ℓ + 1).size * 8 ≤
            (2 * (2 * g ℓ ^ 2 * t ℓ + 1)) * 8 :=
          Nat.mul_le_mul_right 8
            (Turing.MultiTapeTM.two_pow_size_le_two_mul (by omega))
        _ = 16 * (2 * g ℓ ^ 2 * t ℓ + 1) := by ring
  simpa only [glInverse] using hg.unary_mul' hpow

open Classical in
/-- The language decoded by the Goldreich–Levin step with the predictor `D`. On a word `y`, its
first `t * n` bits are read as a tuple `τ` of `t` blocks of `n` bits and its next `t` bits as a
mask `r`; the `K` masks `e_j` are read from the word `e` (bit `i` of `e_j` at the position
`j t + i`) and their guessed parities from the word `a`. The output is the inner product with `r`
of the Goldreich–Levin candidate for the direct product of the target at `τ`. -/
noncomputable def glWord (D : Set (List Bool)) (n t K : ℕ) (y e a : List Bool) : Bool :=
  glAmpCandidate (fun z : BitString (t * n + t) => decide (List.ofFn z ∈ D))
      (fun (j : Fin K) (i : Fin t) => e.getD (j.val * t + i.val) false)
      (fun j : Fin K => a.getD j.val false)
      (BitString.block fun j : Fin (t * n) => y.getD j.val false) ⬝ᵥ
    fun i : Fin t => y.getD (t * n + i.val) false

private def exists_nonadaptive_glWord_queryTable (n t K : ℕ → ℕ)
    (z : ℕ × (List Bool × List Bool)) : List (List Bool × Bool) :=
  let ℓ := z.1
  let y := z.2.1
  let e := Cslib.Encoding.undelimit z.2.2
  let a := Cslib.Encoding.dropDelimited z.2.2
  let x : BitString (t ℓ * n ℓ) := fun j => y.getD j.val false
  let masks : Fin (K ℓ) → BitString (t ℓ) :=
    fun j i => e.getD (j.val * t ℓ + i.val) false
  let guess : BitString (K ℓ) := fun j => a.getD j.val false
  (List.finRange (t ℓ)).flatMap fun i =>
    ((Cslib.BitString.enumList (K ℓ)).filter fun w => w.any id).map fun w =>
      let S := Finset.univ.filter fun j : Fin (K ℓ) => w.getD j.val false
      let unit : BitString (t ℓ) := Pi.single i true
      let r : BitString (t ℓ) := unit + ∑ j ∈ S, masks j
      (List.ofFn (Fin.append x r), ∑ j ∈ S, guess j)

private def exists_nonadaptive_glWord_decode (n t K : ℕ → ℕ)
    (z : (ℕ × (List Bool × List Bool)) × List Bool) : Bool :=
  let ℓ := z.1.1
  let votes := z.2
  let perCoordinate := (Cslib.BitString.enumList (K ℓ)).length - 1
  let candidate := (List.range (t ℓ)).map fun i =>
    Cslib.BitString.listStrictMajority ((votes.drop (i * perCoordinate)).take perCoordinate)
  ((candidate.zipWith Bool.and (z.1.2.1.drop (t ℓ * n ℓ))).foldl Bool.xor false)

open Classical in
/-- The query budget is polynomial-time computable in unary by bounding `2 ^ K` with `p.eval`. -/
private theorem exists_nonadaptive_glWord_queryCount_computable {t K : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ K ℓ ≤ p.eval ℓ) :
    ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) => t z.1 * (2 ^ K z.1 - 1))
      (encProd encUnary (encProd encBits encBits)) encUnary := by
  have hpowBin : ComputableInPolyTime (fun ℓ => 2 ^ K ℓ) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hK
  have hpow : ComputableInPolyTime (fun ℓ => 2 ^ K ℓ) encUnary encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hpowBin (ComputableInPolyTime.unary_eval p)
      hp
  have hminus : ComputableInPolyTime (fun ℓ => 2 ^ K ℓ - 1) encUnary encUnary :=
    hpow.unary_sub' (ComputableInPolyTime.const 1)
  have hcount : ComputableInPolyTime (fun ℓ => t ℓ * (2 ^ K ℓ - 1)) encUnary encUnary :=
    ht.unary_mul' hminus
  exact hcount.comp (ComputableInPolyTime.fst _ _)

/-- Among the `2 ^ K` enumerated masks, exactly the all-false mask is removed by the nonzero
filter. -/
private theorem exists_nonadaptive_glWord_card_nonzeroMasks (k : ℕ) :
    ((Cslib.BitString.enumList k).filter fun w => w.any id).length = 2 ^ k - 1 := by
  classical
  rw [← List.countP_eq_length_filter, Cslib.BitString.countP_enumList]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString k)))
    (p := fun w => (List.ofFn w).any id = true)
  have hzero : (Finset.univ.filter fun w : BitString k =>
      ¬ ((List.ofFn w).any id = true)).card = 1 := by
    convert Cslib.BitString.card_filter_not_any k using 1
    simp
  have huniv : (Finset.univ : Finset (BitString k)).card = 2 ^ k := by simp
  omega

/-- The table contains one entry for every coordinate and every nonzero mask. -/
private theorem exists_nonadaptive_glWord_queryTable_length
    {n t K : ℕ → ℕ} (z : ℕ × (List Bool × List Bool)) :
    (exists_nonadaptive_glWord_queryTable n t K z).length =
      t z.1 * (2 ^ K z.1 - 1) := by
  simp [exists_nonadaptive_glWord_queryTable,
    exists_nonadaptive_glWord_card_nonzeroMasks]

/-- Selecting an entry of the coordinate-major, nonzero-mask query table is polynomial time in
unary. -/
private def exists_nonadaptive_glWord_entryQuery
    (n t K : ℕ → ℕ) (z : ℕ × (List Bool × List Bool)) (i : ℕ) (w : List Bool) :
    List Bool :=
  (Cslib.BitString.listRow (t z.1 * n z.1) 0 z.2.1) ++
    (Cslib.BitString.listSingle (t z.1) i).zipWith Bool.xor
      (Cslib.BitString.listXorSelected (t z.1) w
        (Cslib.BitString.listRows (K z.1) (t z.1) (Cslib.Encoding.undelimit z.2.2)))

private theorem exists_nonadaptive_glWord_entryQuery_computable
    {n t K : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (((ℕ × (List Bool × List Bool)) × ℕ) × List Bool) =>
        exists_nonadaptive_glWord_entryQuery n t K
          q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits)
      encBits := by
  unfold exists_nonadaptive_glWord_entryQuery
  fun_prop

private theorem exists_nonadaptive_glWord_entryQuery_eq
    {n t K : ℕ → ℕ} (z : ℕ × (List Bool × List Bool)) (i : Fin (t z.1))
    {w : List Bool} (hw : w.length = K z.1) :
    (let e := Cslib.Encoding.undelimit z.2.2
     let x : BitString (t z.1 * n z.1) := fun j => z.2.1.getD j.val false
     let masks : Fin (K z.1) → BitString (t z.1) :=
       fun j b => e.getD (j.val * t z.1 + b.val) false
     let S := Finset.univ.filter fun j : Fin (K z.1) => w.getD j.val false
     let unit : BitString (t z.1) := Pi.single i true
     (List.ofFn (Fin.append x (unit + ∑ j ∈ S, masks j)),
      ∑ j ∈ S, (Cslib.Encoding.dropDelimited z.2.2).getD j.val false)).1 =
      exists_nonadaptive_glWord_entryQuery
        n t K z i.val w := by
  classical
  dsimp only
  let e := Cslib.Encoding.undelimit z.2.2
  let x : BitString (t z.1 * n z.1) := fun j => z.2.1.getD j.val false
  let masks : Fin (K z.1) → BitString (t z.1) :=
    fun j b => e.getD (j.val * t z.1 + b.val) false
  let selector : BitString (K z.1) := Cslib.BitString.ofList (K z.1) w
  let S := Finset.univ.filter fun j : Fin (K z.1) => w.getD j.val false
  have hS : S = Finset.univ.filter (fun j => selector j = true) := by
    ext j
    simp [S, selector, Cslib.BitString.ofList]
  have hrow (j : Fin (K z.1)) : List.ofFn (masks j) =
      Cslib.BitString.listRow (t z.1) j.val e := by
    apply List.ext_getElem (by simp)
    intro b hb₁ hb₂
    have hb : b < t z.1 := by simpa using hb₂
    simpa only [List.getElem_ofFn, masks] using
      (Cslib.BitString.getElem_listRow (width := t z.1) (row := j.val) (i := b)
        (word := e) hb).symm
  have hrows : Cslib.BitString.listRows (K z.1) (t z.1) e =
      List.ofFn (fun j : Fin (K z.1) => List.ofFn (masks j)) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    simpa only [List.getElem_ofFn, Cslib.BitString.listRows, List.getElem_map,
      List.getElem_range] using (hrow ⟨j, by simpa using hj₂⟩).symm
  have hselector : List.ofFn selector = w := Cslib.BitString.ofFn_ofList hw
  have hxor := Cslib.BitString.listXorSelected_eq_ofFn_sum selector masks
  have hselected : Cslib.BitString.listXorSelected (t z.1) w
      (Cslib.BitString.listRows (K z.1) (t z.1) e) =
      List.ofFn (∑ j, if selector j then masks j else 0) := by
    rw [hrows, ← hselector]
    exact hxor
  have hsum : (∑ j ∈ S, masks j) = ∑ j, if selector j then masks j else 0 := by
    rw [hS]
    simp only [Finset.sum_filter]
  have hx : List.ofFn x = Cslib.BitString.listRow (t z.1 * n z.1) 0 z.2.1 := by
    change List.ofFn (Cslib.BitString.ofList (t z.1 * n z.1) z.2.1) = _
    exact (Cslib.BitString.listRow_zero _ _).symm
  have hunit : List.ofFn (Pi.single i true) = Cslib.BitString.listSingle (t z.1) i.val := by
    rw [Cslib.BitString.listSingle_eq_ofFn_single]
  rw [List.ofFn_fin_append, hx, Cslib.BitString.ofFn_add, hunit, hsum, ← hselected]
  rfl

/-- Rewrite the query words as a range scan of coordinates and the nonzero masks. -/
private theorem exists_nonadaptive_glWord_queryTable_map_fst
    {n t K : ℕ → ℕ} (z : ℕ × (List Bool × List Bool)) :
    (exists_nonadaptive_glWord_queryTable n t K z).map Prod.fst =
      (List.range (t z.1)).flatMap fun i =>
        (((Cslib.BitString.enumList (K z.1)).filter fun w => w.any id).map fun w =>
          exists_nonadaptive_glWord_entryQuery
            n t K z i w) := by
  classical
  calc
    _ = (List.finRange (t z.1)).flatMap fun i =>
        ((Cslib.BitString.enumList (K z.1)).filter fun w => w.any id).map fun w =>
          ((let e := Cslib.Encoding.undelimit z.2.2
            let x : BitString (t z.1 * n z.1) := fun j => z.2.1.getD j.val false
            let masks : Fin (K z.1) → BitString (t z.1) :=
              fun j b => e.getD (j.val * t z.1 + b.val) false
            let S := Finset.univ.filter fun j : Fin (K z.1) => w.getD j.val false
            let unit : BitString (t z.1) := Pi.single i true
            (List.ofFn (Fin.append x (unit + ∑ j ∈ S, masks j)),
              ∑ j ∈ S, (Cslib.Encoding.dropDelimited z.2.2).getD j.val false)).1) := by
          simp only [exists_nonadaptive_glWord_queryTable, List.map_flatMap,
            List.map_map, Function.comp_def]
    _ = (List.finRange (t z.1)).flatMap fun i =>
        ((Cslib.BitString.enumList (K z.1)).filter fun w => w.any id).map fun w =>
          exists_nonadaptive_glWord_entryQuery
            n t K z i.val w := by
          apply List.flatMap_congr
          intro i hi
          apply List.map_congr_left
          intro w hw
          have hlen : w.length = K z.1 :=
            Cslib.BitString.length_of_mem_enumList (List.mem_filter.mp hw).1
          exact exists_nonadaptive_glWord_entryQuery_eq
            z i hlen
    _ = (List.range (t z.1)).flatMap fun i =>
        ((Cslib.BitString.enumList (K z.1)).filter fun w => w.any id).map fun w =>
          exists_nonadaptive_glWord_entryQuery
            n t K z i w := by
          rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem exists_nonadaptive_glWord_queries_computable
    {n t K : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ K ℓ ≤ p.eval ℓ) :
    ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × ℕ =>
        ((exists_nonadaptive_glWord_queryTable n t K q.1).getD q.2 ([], false)).1)
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits := by
  classical
  let encZ := encProd encUnary (encProd encBits encBits)
  let maskList : (ℕ × (List Bool × List Bool)) → List (List Bool) := fun z =>
    (Cslib.BitString.enumList (K z.1)).filter fun w => w.any id
  have hℓ : PolyBounded (fun z : ℕ × (List Bool × List Bool) => (encZ z).length)
      (fun z => z.1) := by
    apply PolyBounded.self.mono
    intro z
    simp [encZ, encUnary_apply]
    omega
  have hMasksBudget : PolyBounded (fun z : ℕ × (List Bool × List Bool) => (encZ z).length)
      (fun z => 2 ^ K z.1) := by
    have hpoly : PolyBounded id (fun ℓ => p.eval ℓ) :=
      PolyBounded.of_polynomiallyBounded id (Cslib.PolynomiallyBounded.polynomial_eval p)
    have hEval := PolyBounded.comp hpoly hℓ
    exact hEval.mono fun z => hp z.1
  have hKZ : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => K z.1)
      encZ encUnary := by
    fun_prop
  have hEnum : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) => Cslib.BitString.enumList (K z.1))
      encZ (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hKZ hMasksBudget
  have hnonzero : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => q.2.any id)
      (encProd encZ encBits) encBool := by
    fun_prop
  have hMasks : ComputableInPolyTime maskList encZ (encList encBits) := by
    unfold maskList
    exact ComputableInPolyTime.filterWithInput hEnum hnonzero
  have hCoords : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) => List.range (t z.1)) encZ
      (encList encUnary) := by
    have htZ : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => t z.1)
        encZ encUnary := by fun_prop
    exact ComputableInPolyTime.range.comp htZ
  have hentry : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × ℕ) × List Bool =>
        exists_nonadaptive_glWord_entryQuery
          n t K q.1.1 q.1.2 q.2)
      (encProd (encProd encZ encUnary) encBits) encBits :=
    exists_nonadaptive_glWord_entryQuery_computable
      hn ht hK
  have hMasksAtCoordinate : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × ℕ =>
        (maskList q.1).map fun w =>
          exists_nonadaptive_glWord_entryQuery
            n t K q.1 q.2 w)
      (encProd encZ encUnary) (encList encBits) := by
    exact ComputableInPolyTime.mapWithInput
      (hMasks.comp (ComputableInPolyTime.fst encZ encUnary)) hentry
  have hGeneratedTable : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) =>
        (List.range (t z.1)).flatMap fun i =>
          (maskList z).map fun w =>
            exists_nonadaptive_glWord_entryQuery
              n t K z i w)
      encZ (encList encBits) :=
    ComputableInPolyTime.flatMapWithInput hCoords hMasksAtCoordinate
  have hTable : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) =>
        (exists_nonadaptive_glWord_queryTable n t K z).map Prod.fst)
      encZ (encList encBits) := by
    apply hGeneratedTable.of_enc_eq
    intro z
    exact congrArg (encList encBits)
      (exists_nonadaptive_glWord_queryTable_map_fst z)
  have hTableWithIndex : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × ℕ =>
        (exists_nonadaptive_glWord_queryTable n t K q.1).map Prod.fst)
      (encProd encZ encUnary) (encList encBits) :=
    hTable.comp (ComputableInPolyTime.fst encZ encUnary)
  have hLookup := ComputableInPolyTime.listGetDWithInput hTableWithIndex
    (ComputableInPolyTime.snd encZ encUnary) []
  apply hLookup.of_enc_eq
  intro q
  exact (List.getD_map (l := exists_nonadaptive_glWord_queryTable n t K q.1)
    (n := q.2) (d := ([], false)) Prod.fst).symm

/-- XORing each
answer with the correction bit from its table entry is polynomial time. -/
private theorem exists_nonadaptive_glWord_combine_computable
    {n t K : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ K ℓ ≤ p.eval ℓ) :
    ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        q.2.zipWith (fun b entry => b ^^ entry.2)
          (exists_nonadaptive_glWord_queryTable n t K q.1))
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits := by
  let encInput := encProd (encProd encUnary (encProd encBits encBits)) encBits
  have hEll : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => q.1.1)
      encInput encUnary := by fun_prop
  have htQ : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => t q.1.1)
      encInput encUnary := ht.comp hEll
  have hKQ : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => K q.1.1)
      encInput encUnary := hK.comp hEll
  have hAdvice : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        Cslib.Encoding.dropDelimited q.1.2.2) encInput encBits := by
    fun_prop
  have hPowBin : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => 2 ^ K q.1.1)
      encInput encNat := ComputableInPolyTime.binary_two_pow.comp hKQ
  have hPowBound : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => p.eval q.1.1)
      encInput encUnary := (ComputableInPolyTime.unary_eval p).comp hEll
  have hPow : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => 2 ^ K q.1.1)
      encInput encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hPowBin hPowBound fun q => hp q.1.1
  have hEnum : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        Cslib.BitString.enumList (K q.1.1)) encInput (encList encBits) := by
    apply ComputableInPolyTime.bitsEnumList_of_polyBounded hKQ
    simpa only [encUnary_apply, List.length_replicate] using hPow.polyBounded_length
  have hNonzeroTest : ComputableInPolyTime
      (fun r : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool => r.2.any id)
      (encProd encInput encBits) encBool := by
    have hWord : ComputableInPolyTime
        (fun r : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool => r.2)
        (encProd encInput encBits) encBits := ComputableInPolyTime.snd encInput encBits
    have h := ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hWord (by fun_prop)
    exact h
  have hMasks : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        (Cslib.BitString.enumList (K q.1.1)).filter fun w => w.any id)
      encInput (encList encBits) :=
    ComputableInPolyTime.filterWithInput hEnum hNonzeroTest
  have hWordPair : ComputableInPolyTime
      (fun r : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool => r.2)
      (encProd encInput encBits) encBits := ComputableInPolyTime.snd encInput encBits
  have hAdvicePair : ComputableInPolyTime
      (fun r : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool =>
        Cslib.Encoding.dropDelimited r.1.1.2.2)
      (encProd encInput encBits) encBits := by
    exact hAdvice.comp (ComputableInPolyTime.fst encInput encBits)
  have hParity : ComputableInPolyTime
      (fun r : ((ℕ × (List Bool × List Bool)) × List Bool) × List Bool =>
        Cslib.BitString.listDot r.2 (Cslib.Encoding.dropDelimited r.1.1.2.2))
      (encProd encInput encBits) encBool :=
    ComputableInPolyTime.bitsListDot hWordPair hAdvicePair
  let perCoordinate (q : (ℕ × (List Bool × List Bool)) × List Bool) : List Bool :=
    ((Cslib.BitString.enumList (K q.1.1)).filter fun w => w.any id).map fun w =>
      Cslib.BitString.listDot w (Cslib.Encoding.dropDelimited q.1.2.2)
  let corrections (q : (ℕ × (List Bool × List Bool)) × List Bool) : List Bool :=
    (List.range (t q.1.1)).flatMap fun _ => perCoordinate q
  have hPerCoordinate : ComputableInPolyTime
      perCoordinate encInput encBits := ComputableInPolyTime.mapToBitsWithInput hMasks hParity
  have hRange : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool => List.range (t q.1.1))
      encInput (encList encUnary) := ComputableInPolyTime.range.comp htQ
  have hInner : ComputableInPolyTime
      (fun r : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ => perCoordinate r.1)
      (encProd encInput encUnary) (encList encBool) := by
    exact ComputableInPolyTime.bitsToList.comp
      (hPerCoordinate.comp (ComputableInPolyTime.fst encInput encUnary))
  have hCorrections : ComputableInPolyTime corrections encInput encBits := by
    change ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        List.range (t q.1.1) |>.flatMap fun _ => perCoordinate q)
      encInput encBits
    exact ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.flatMapWithInput hRange hInner)
  have hRangeFin (m : ℕ) (xs : List Bool) :
      (List.range m).flatMap (fun _ => xs) = (List.finRange m).flatMap (fun _ => xs) := by
    rw [← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map]
  have hTableSnd (q : (ℕ × (List Bool × List Bool)) × List Bool) :
      corrections q =
        (exists_nonadaptive_glWord_queryTable n t K q.1).map Prod.snd := by
    let ℓ := q.1.1
    let advice := Cslib.Encoding.dropDelimited q.1.2.2
    let selectors :=
      (Cslib.BitString.enumList (K ℓ)).filter fun w => w.any id
    have hParityEntry (w : List Bool) (hw : w ∈ selectors) :
        Cslib.BitString.listDot w advice =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K ℓ) => w.getD j.val false),
            advice.getD j.val false := by
      have hwEnum : w ∈ Cslib.BitString.enumList (K ℓ) :=
        (List.mem_filter.mp hw).1
      rw [Cslib.BitString.listDot_eq_sum_getD,
        Cslib.BitString.length_of_mem_enumList hwEnum]
      simp only [Finset.sum_filter]
      congr 1
      ext j
      cases hbit : w.getD j.val false <;>
        cases hvalue : advice.getD j.val false <;> decide
    have hMap : selectors.map (fun w => Cslib.BitString.listDot w advice) =
        selectors.map (fun w =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin (K ℓ) => w.getD j.val false),
            advice.getD j.val false) := by
      exact List.map_congr_left fun w hw => hParityEntry w hw
    dsimp [corrections, perCoordinate, ℓ, advice, selectors]
    simp only [exists_nonadaptive_glWord_queryTable, List.map_flatMap,
      List.map_map, Function.comp_def]
    rw [hRangeFin]
    exact List.flatMap_congr fun _ _ => hMap
  have hZip : ComputableInPolyTime
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        q.2.zipWith Bool.xor (corrections q)) encInput encBits :=
    ComputableInPolyTime.bitsZipWithInput Bool.xor
      (ComputableInPolyTime.snd _ _) hCorrections
  have hEq :
      (fun q : (ℕ × (List Bool × List Bool)) × List Bool =>
        q.2.zipWith (fun b entry => b ^^ entry.2)
          (exists_nonadaptive_glWord_queryTable n t K q.1)) =
      (fun q => q.2.zipWith Bool.xor (corrections q)) := by
    funext q
    calc
      _ = q.2.zipWith Bool.xor
          ((exists_nonadaptive_glWord_queryTable n t K q.1).map Prod.snd) := by
            rw [← List.zipWith_map_right]
      _ = q.2.zipWith Bool.xor (corrections q) := by rw [← hTableSnd q]
  rw [hEq]
  exact hZip

open Classical in
/-- The corrected-majority votes can be batched into one nonadaptive query table. The output
is ordered by coordinate, then by the nonzero masks in `enumList` order; each
entry consists of the predictor query and the parity correction for that vote. -/
private theorem exists_nonadaptive_glWord_queryProc {n t K : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ K ℓ ≤ p.eval ℓ) :
    ∃ Q : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBits,
      (∀ z : ℕ × (List Bool × List Bool),
        Q.count z = t z.1 * (2 ^ K z.1 - 1)) ∧
      (∀ z, (List.range (Q.count z)).map (fun j => Q.query (z, j)) =
        (exists_nonadaptive_glWord_queryTable n t K z).map Prod.fst) ∧
      ∀ (D : Set (List Bool)) (z : ℕ × (List Bool × List Bool)),
        Q.run D z = (exists_nonadaptive_glWord_queryTable n t K z).map
          (fun q => decide (q.1 ∈ D) ^^ q.2) := by
  classical
  let count : ℕ × (List Bool × List Bool) → ℕ := fun z => t z.1 * (2 ^ K z.1 - 1)
  let query : (ℕ × (List Bool × List Bool)) × ℕ → List Bool := fun q =>
    ((exists_nonadaptive_glWord_queryTable n t K q.1).getD q.2 ([], false)).1
  let combine : (ℕ × (List Bool × List Bool)) × List Bool → List Bool := fun q =>
    q.2.zipWith (fun b entry => b ^^ entry.2)
      (exists_nonadaptive_glWord_queryTable n t K q.1)
  let Q : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBits := {
    count := count
    query := query
    combine := combine
    count_polyTime := exists_nonadaptive_glWord_queryCount_computable ht hK hp
    query_polyTime := exists_nonadaptive_glWord_queries_computable hn ht hK hp
    combine_polyTime := exists_nonadaptive_glWord_combine_computable ht hK hp
  }
  have hqueryList (z : ℕ × (List Bool × List Bool)) :
      (List.range (count z)).map (fun j => query (z, j)) =
        (exists_nonadaptive_glWord_queryTable n t K z).map Prod.fst := by
    have hlen := exists_nonadaptive_glWord_queryTable_length
      (n := n) (t := t) (K := K) z
    change (List.range (count z)).map (fun j => query (z, j)) = _
    apply List.ext_getElem (by simp [hlen, count])
    intro j hj₁ hj₂
    have hj : j < (exists_nonadaptive_glWord_queryTable n t K z).length := by
      simpa [hlen, count] using hj₁
    simp only [List.getElem_map, List.getElem_range]
    change ((exists_nonadaptive_glWord_queryTable n t K z).getD j ([], false)).1 =
      (exists_nonadaptive_glWord_queryTable n t K z)[j].1
    rw [List.getD_eq_getElem _ _ hj]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro z
    rfl
  · intro z
    exact hqueryList z
  · intro D z
    have hquery := hqueryList z
    have hanswers :
        truthTableAnswers (query ⁻¹' D) count z =
          (exists_nonadaptive_glWord_queryTable n t K z).map
            (fun entry => decide (entry.1 ∈ D)) := by
      rw [truthTableAnswers_eq_map_range]
      simp only [Set.mem_preimage]
      calc
        _ = ((List.range (count z)).map (fun j => query (z, j))).map
            (fun q => decide (q ∈ D)) := by
              simp only [List.map_map, Function.comp_def]
        _ = (exists_nonadaptive_glWord_queryTable n t K z).map
            (fun entry => decide (entry.1 ∈ D)) := by
              rw [hquery]
              simp only [List.map_map, Function.comp_def]
    have hzip : ∀ entries : List (List Bool × Bool),
        (entries.map fun entry => decide (entry.1 ∈ D)).zipWith
          (fun b entry => b ^^ entry.2) entries =
        entries.map fun entry => decide (entry.1 ∈ D) ^^ entry.2 := by
      intro entries
      induction entries with
      | nil => rfl
      | cons entry entries ih => simp [ih]
    rw [NonadaptiveProc.run, hanswers]
    exact hzip (exists_nonadaptive_glWord_queryTable n t K z)

/-- The flat corrected-vote decoder is polynomial time, using the bound on the number of masks
to enumerate them. -/
private theorem exists_nonadaptive_glWord_decode_computable {n t K : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ K ℓ ≤ p.eval ℓ) :
    ComputableInPolyTime (exists_nonadaptive_glWord_decode n t K)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBool := by
  let encBase := encProd encUnary (encProd encBits encBits)
  let encInput := encProd encBase encBits
  have hBase : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => z.1)
      encInput encBase := ComputableInPolyTime.fst encBase encBits
  have hℓ : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => z.1.1)
      encInput encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encBits encBits)).comp hBase
  have hData : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => z.1.2)
      encInput (encProd encBits encBits) :=
    (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp hBase
  have hY : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => z.1.2.1)
      encInput encBits := (ComputableInPolyTime.fst encBits encBits).comp hData
  have hVotes : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => z.2)
      encInput encBits := ComputableInPolyTime.snd encBase encBits
  have hT : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => t z.1.1)
      encInput encUnary := ht.comp hℓ
  have hN : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => n z.1.1)
      encInput encUnary := hn.comp hℓ
  have hKInput : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => K z.1.1)
      encInput encUnary := hK.comp hℓ
  have hSizeℓ (z : (ℕ × (List Bool × List Bool)) × List Bool) :
      z.1.1 ≤ (encInput z).length := by
    have hInner := Turing.MultiTapeTM.length_le_encProd_left
      encUnary (encProd encBits encBits) z.1
    have hOuter := Turing.MultiTapeTM.length_le_encProd_left encBase encBits z
    calc
      z.1.1 = (encUnary z.1.1).length := by simp [encUnary_apply]
      _ ≤ (encBase z.1).length := hInner
      _ ≤ (encInput z).length := hOuter
  have hEval : PolyBounded
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => (encInput z).length)
      (fun z => p.eval z.1.1) := by
    obtain ⟨c, d, hpEval⟩ :=
      Cslib.polynomiallyBounded_iff_le.mp (Cslib.PolynomiallyBounded.polynomial_eval p)
    apply PolyBounded.of_forall_le c d
    intro z
    calc
      p.eval z.1.1 ≤ c * (z.1.1 + 1) ^ d := hpEval z.1.1
      _ ≤ c * ((encInput z).length + 1) ^ d := by
        exact Nat.mul_le_mul_left c
          (Nat.pow_le_pow_left
            (Nat.add_le_add_right (hSizeℓ z) 1) d)
  have hEnumBudget : PolyBounded
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => (encInput z).length)
      (fun z => 2 ^ K z.1.1) :=
    hEval.mono fun z => hp z.1.1
  have hEnum : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool =>
        Cslib.BitString.enumList (K z.1.1))
      encInput (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hKInput hEnumBudget
  have hEnumLength : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool =>
        (Cslib.BitString.enumList (K z.1.1)).length)
      encInput encUnary := ComputableInPolyTime.length_list' hEnum
  have hPerCoordinate : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool =>
        (Cslib.BitString.enumList (K z.1.1)).length - 1)
      encInput encUnary :=
    ComputableInPolyTime.unary_sub' hEnumLength (ComputableInPolyTime.const 1)
  have hRange : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool => List.range (t z.1.1))
      encInput (encList encUnary) := ComputableInPolyTime.range.comp hT
  have hContextFst : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ => q.1)
      (encProd encInput encUnary) encInput :=
    ComputableInPolyTime.fst encInput encUnary
  have hContextIndex : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ => q.2)
      (encProd encInput encUnary) encUnary :=
    ComputableInPolyTime.snd encInput encUnary
  have hVotesContext : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ => q.1.2)
      (encProd encInput encUnary) encBits := hVotes.comp hContextFst
  have hPerCoordinateContext : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ =>
        (Cslib.BitString.enumList (K q.1.1.1)).length - 1)
      (encProd encInput encUnary) encUnary :=
    hPerCoordinate.comp hContextFst
  have hSliceStart : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ =>
        q.2 * ((Cslib.BitString.enumList (K q.1.1.1)).length - 1))
      (encProd encInput encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' hContextIndex hPerCoordinateContext
  have hVoteSlice : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ =>
        (q.1.2.drop (q.2 * ((Cslib.BitString.enumList (K q.1.1.1)).length - 1))).take
          ((Cslib.BitString.enumList (K q.1.1.1)).length - 1))
      (encProd encInput encUnary) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hVotesContext hSliceStart)
      hPerCoordinateContext
  have hVote : ComputableInPolyTime
      (fun q : ((ℕ × (List Bool × List Bool)) × List Bool) × ℕ =>
        Cslib.BitString.listStrictMajority
          ((q.1.2.drop (q.2 * ((Cslib.BitString.enumList (K q.1.1.1)).length - 1))).take
            ((Cslib.BitString.enumList (K q.1.1.1)).length - 1)))
      (encProd encInput encUnary) encBool :=
    ComputableInPolyTime.bitsStrictMajorityWithInput hVoteSlice
  let candidate : ((ℕ × (List Bool × List Bool)) × List Bool) → List Bool := fun z =>
    (List.range (t z.1.1)).map fun i =>
      Cslib.BitString.listStrictMajority
        ((z.2.drop (i * ((Cslib.BitString.enumList (K z.1.1)).length - 1))).take
          ((Cslib.BitString.enumList (K z.1.1)).length - 1))
  have hCandidate : ComputableInPolyTime candidate
      encInput encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput hRange hVote)
  have hYTail : ComputableInPolyTime
      (fun z : (ℕ × (List Bool × List Bool)) × List Bool =>
        z.1.2.1.drop (t z.1.1 * n z.1.1))
      encInput encBits :=
    ComputableInPolyTime.bitsDropWithInput hY (ComputableInPolyTime.unary_mul' hT hN)
  let decodeBody : ((ℕ × (List Bool × List Bool)) × List Bool) → Bool := fun z =>
    ((candidate z).zipWith Bool.and (z.1.2.1.drop (t z.1.1 * n z.1.1))).foldl Bool.xor false
  have hFold : ComputableInPolyTime decodeBody encInput encBool :=
    ComputableInPolyTime.bitsFoldlWithInput Bool.xor
      (ComputableInPolyTime.bitsZipWithInput Bool.and hCandidate hYTail)
      (ComputableInPolyTime.const false)
  change ComputableInPolyTime decodeBody encInput encBool
  exact hFold

open Classical in
/-- The list of all nonzero words in `enumList count` has one fewer element than the full
enumeration. -/
private theorem exists_nonadaptive_glWord_length_filter_enumList
    (count : ℕ) :
    ((Cslib.BitString.enumList count).filter (fun word => word.any id)).length =
      (Cslib.BitString.enumList count).length - 1 := by
  let sel : Cslib.BitString count ≃ Finset (Fin count) := Cslib.BitString.supportEquiv
  let indices :=
    ((Cslib.BitString.enum count).map sel).filter (fun s => decide s.Nonempty)
  have hnodup : indices.Nodup :=
    ((Cslib.BitString.nodup_enum count).map sel.injective).filter _
  have hall : ∀ s, s ∈ (Cslib.BitString.enum count).map sel := by
    intro s
    exact List.mem_map.mpr ⟨sel.symm s, Cslib.BitString.mem_enum _ _, by simp⟩
  have hset : indices.toFinset = Cslib.Crypto.GoldreichLevin.nonemptySubsets count := by
    ext s
    simp [indices, hall]
  have hword :
      (Cslib.BitString.enumList count).filter (fun word => word.any id) =
        indices.map (fun s => List.ofFn (fun i => decide (i ∈ s))) := by
    simp only [indices, sel, Cslib.BitString.enumList_eq_map_ofFn, List.filter_map,
      List.map_map, Function.comp_def, Cslib.BitString.supportEquiv_apply,
      Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_coe]
    congr 2 with guess : 1
    apply Bool.eq_iff_iff.mpr
    simp [Finset.Nonempty]
  calc
    _ = indices.length := by rw [hword, List.length_map]
    _ = indices.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ = (Cslib.Crypto.GoldreichLevin.nonemptySubsets count).card := by rw [hset]
    _ = 2 ^ count - 1 := by simp [Cslib.Crypto.GoldreichLevin.card_nonemptySubsets]
    _ = (Cslib.BitString.enumList count).length - 1 := by simp

open Classical in
/-- For a fixed coordinate, the corresponding vote slice has the Goldreich–Levin candidate bit
as its strict majority. -/
private theorem exists_nonadaptive_glWord_majority_slice_eq
    {n t K : ℕ → ℕ} :
    ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool) (i : Fin (t ℓ)),
      Cslib.BitString.listStrictMajority
        ((((exists_nonadaptive_glWord_queryTable n t K
            (ℓ, (y, encProd encBits encBits (e, a)))).map
          (fun q => decide (q.1 ∈ D) ^^ q.2)).drop
            (i.val * ((Cslib.BitString.enumList (K ℓ)).length - 1))).take
              ((Cslib.BitString.enumList (K ℓ)).length - 1)) =
      Cslib.Circuits.Boolean.glAmpCandidate
        (fun z : Cslib.BitString (t ℓ * n ℓ + t ℓ) =>
          decide (List.ofFn z ∈ D))
        (fun j : Fin (K ℓ) => fun b : Fin (t ℓ) =>
          e.getD (j.val * t ℓ + b.val) false)
        (fun j : Fin (K ℓ) => a.getD j.val false)
        (Cslib.BitString.block (fun j : Fin (t ℓ * n ℓ) => y.getD j.val false)) i := by
  intro D ℓ y e a i
  classical
  let k := K ℓ
  let x : Cslib.BitString (t ℓ * n ℓ) := fun j => y.getD j.val false
  let masks : Fin k → Cslib.BitString (t ℓ) :=
    fun j b => e.getD (j.val * t ℓ + b.val) false
  let guess : Cslib.BitString k := fun j => a.getD j.val false
  let selectors := (Cslib.BitString.enumList k).filter (fun w => w.any id)
  let selectorSet (w : List Bool) : Finset (Fin k) :=
    Finset.univ.filter (fun j => w.getD j.val false)
  let predictor : Cslib.BitString (t ℓ * n ℓ + t ℓ) → Bool :=
    fun z => decide (List.ofFn z ∈ D)
  let voteWord (j : Fin (t ℓ)) (w : List Bool) : Bool :=
    predictor (Fin.append x
      (Pi.single j true + ∑ b ∈ selectorSet w, masks b)) ^^
        ∑ b ∈ selectorSet w, guess b
  let row (j : Fin (t ℓ)) : List Bool := selectors.map (voteWord j)
  let votes := (exists_nonadaptive_glWord_queryTable n t K
    (ℓ, (y, encProd encBits encBits (e, a)))).map
      (fun q => decide (q.1 ∈ D) ^^ q.2)
  have htable : votes = (List.finRange (t ℓ)).flatMap row := by
    simp [votes, row, voteWord, predictor, selectorSet, selectors,
      exists_nonadaptive_glWord_queryTable, x, masks, guess,
      Cslib.Encoding.encProd_apply,
      Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append, List.map_flatMap,
      List.map_map, Function.comp_def]
    rfl
  have hselectors : selectors.length = (Cslib.BitString.enumList k).length - 1 := by
    exact exists_nonadaptive_glWord_length_filter_enumList k
  have hlen (j : Fin (t ℓ)) : (row j).length = (Cslib.BitString.enumList k).length - 1 := by
    simp [row, hselectors]
  have hslice : (votes.drop (i.val * ((Cslib.BitString.enumList k).length - 1))).take
      ((Cslib.BitString.enumList k).length - 1) = row i := by
    rw [htable]
    simpa [Cslib.BitString.listBlock, List.getElem_finRange] using
      (Cslib.BitString.listBlock_flatMap row hlen (List.finRange (t ℓ)) i.val
        (by simp))
  have hvote (s : Finset (Fin k)) :
      voteWord i (List.ofFn (fun j : Fin k => decide (j ∈ s))) =
        Cslib.Crypto.GoldreichLevin.vote
          (fun r : Cslib.BitString (t ℓ) => predictor (Fin.append x r)) masks guess i s := by
    dsimp [voteWord, selectorSet]
    have hset : Finset.univ.filter (fun j : Fin k =>
        (List.ofFn (fun j : Fin k => decide (j ∈ s))).getD j.val false) = s := by
      ext j
      simp
    rw [hset]
    rw [show (Pi.single i true : Cslib.BitString (t ℓ)) =
        Pi.single i (1 : Bool) by
      funext b
      rfl]
    rfl
  have hmajor : Cslib.BitString.listStrictMajority (row i) =
      Cslib.Circuits.Boolean.glAmpCandidate predictor masks guess
        (Cslib.BitString.block x) i := by
    change Cslib.BitString.listStrictMajority
      ((Cslib.Crypto.GoldreichLevin.nonzeroSelectors k).map (voteWord i)) = _
    rw [Cslib.Crypto.GoldreichLevin.listStrictMajority_nonzeroSelectors]
    rw [Cslib.Circuits.Boolean.glAmpCandidate_apply]
    simp only [Cslib.Crypto.GoldreichLevin.candidate]
    apply Cslib.BitString.strictMajorityOn_congr
    intro s hs
    simpa only [Cslib.BitString.blocksEquiv_symm_block] using hvote s
  change Cslib.BitString.listStrictMajority
      ((votes.drop (i.val * ((Cslib.BitString.enumList k).length - 1))).take
        ((Cslib.BitString.enumList k).length - 1)) =
    Cslib.Circuits.Boolean.glAmpCandidate
      (fun z : Cslib.BitString (t ℓ * n ℓ + t ℓ) => decide (List.ofFn z ∈ D))
      (fun j : Fin (K ℓ) => fun b : Fin (t ℓ) => e.getD (j.val * t ℓ + b.val) false)
      (fun j : Fin (K ℓ) => a.getD j.val false)
      (Cslib.BitString.block (fun j : Fin (t ℓ * n ℓ) => y.getD j.val false)) i
  rw [hslice]
  simpa [k, x, masks, guess, predictor] using hmajor

open Classical in
/-- After decoding the delimited key, the strict-majority output on every coordinate slice of the
flat corrected-vote table is the corresponding bit of `glAmpCandidate`. -/
private theorem exists_nonadaptive_glWord_majority_map_eq_candidate
    {n t K : ℕ → ℕ} :
    ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool),
      (List.range (t ℓ)).map (fun i =>
        Cslib.BitString.listStrictMajority
          ((((exists_nonadaptive_glWord_queryTable n t K
              (ℓ, (y, encProd encBits encBits (e, a)))).map
            (fun q => decide (q.1 ∈ D) ^^ q.2)).drop
              (i * ((Cslib.BitString.enumList (K ℓ)).length - 1))).take
                ((Cslib.BitString.enumList (K ℓ)).length - 1))) =
      List.ofFn (fun i : Fin (t ℓ) =>
        Cslib.Circuits.Boolean.glAmpCandidate
          (fun z : Cslib.BitString (t ℓ * n ℓ + t ℓ) =>
            decide (List.ofFn z ∈ D))
          (fun j : Fin (K ℓ) => fun b : Fin (t ℓ) =>
            e.getD (j.val * t ℓ + b.val) false)
          (fun j : Fin (K ℓ) => a.getD j.val false)
          (Cslib.BitString.block (fun j : Fin (t ℓ * n ℓ) => y.getD j.val false)) i) := by
  intro D ℓ y e a
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact exists_nonadaptive_glWord_majority_slice_eq
    D ℓ y e a ⟨i, by simpa using hi⟩

/-- The truncated XOR fold agrees with the fold over the false-padded suffix. -/
private theorem exists_nonadaptive_glWord_foldl_xor_zipWith_init
    {m : ℕ} (candidate : Cslib.BitString m) (suffix : List Bool) (initial : Bool) :
    ((List.ofFn candidate).zipWith Bool.and suffix).foldl Bool.xor initial =
      ((List.ofFn candidate).zipWith Bool.and
        (List.ofFn fun i : Fin m => suffix.getD i.val false)).foldl Bool.xor initial := by
  induction m generalizing suffix initial with
  | zero => simp
  | succ m ih =>
    cases suffix with
    | nil =>
      simpa [List.ofFn_succ] using
        (ih (fun i : Fin m => candidate i.succ) [] initial)
    | cons b suffix =>
      simpa [List.ofFn_succ] using
        (ih (fun i : Fin m => candidate i.succ) suffix
          (initial ^^ (candidate 0 && b)))

/-- Folding the pointwise conjunction of a candidate and a possibly short suffix by XOR agrees with
the dot product after missing suffix bits are read as false. -/
private theorem exists_nonadaptive_glWord_foldl_xor_zipWith
    {m : ℕ} (candidate : Cslib.BitString m) (suffix : List Bool) :
    ((List.ofFn candidate).zipWith Bool.and suffix).foldl Bool.xor false =
      candidate ⬝ᵥ (fun i : Fin m => suffix.getD i.val false) := by
  rw [Cslib.BitString.dotProduct_eq_foldl]
  exact exists_nonadaptive_glWord_foldl_xor_zipWith_init candidate suffix false

open Classical in
/-- The flat vote table contains exactly the corrected votes used by `glAmpCandidate`, and
strict majority followed by parity is therefore `glWord`. -/
private theorem exists_nonadaptive_glWord_decode_eq {n t K : ℕ → ℕ} :
    ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool),
      exists_nonadaptive_glWord_decode n t K
        ((ℓ, (y, encProd encBits encBits (e, a))),
          (exists_nonadaptive_glWord_queryTable n t K
            (ℓ, (y, encProd encBits encBits (e, a)))).map
              (fun q => decide (q.1 ∈ D) ^^ q.2)) =
        glWord D (n ℓ) (t ℓ) (K ℓ) y e a := by
  intro D ℓ y e a
  dsimp only [exists_nonadaptive_glWord_decode, glWord]
  rw [exists_nonadaptive_glWord_majority_map_eq_candidate D ℓ y e a]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using
    exists_nonadaptive_glWord_foldl_xor_zipWith
      (fun i : Fin (t ℓ) =>
      Cslib.Circuits.Boolean.glAmpCandidate
        (fun z : Cslib.BitString (t ℓ * n ℓ + t ℓ) => decide (List.ofFn z ∈ D))
        (fun j : Fin (K ℓ) => fun b : Fin (t ℓ) => e.getD (j.val * t ℓ + b.val) false)
        (fun j : Fin (K ℓ) => a.getD j.val false)
        (Cslib.BitString.block (fun j : Fin (t ℓ * n ℓ) => y.getD j.val false))
        i)
      (y.drop (t ℓ * n ℓ))

/-- The Goldreich–Levin step is a nonadaptive procedure: for `n ℓ`, `t ℓ` and `K ℓ` computable in
polynomial time in unary, with `2 ^ K ℓ` polynomially bounded, one procedure computes `glWord`
on `(ℓ, (y, key))` for every key made of words `e` and `a`. It asks the `t (2 ^ K - 1)` queries of
the corrected majority votes. -/
theorem exists_nonadaptive_glWord {n t K : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    {p : Polynomial ℕ} (hp : ∀ ℓ, 2 ^ K ℓ ≤ p.eval ℓ) :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBool,
      ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool),
        P.run D (ℓ, y, encProd encBits encBits (e, a)) = glWord D (n ℓ) (t ℓ) (K ℓ) y e a := by
  obtain ⟨Q, _hcount, _hqueries, hQ⟩ :=
    exists_nonadaptive_glWord_queryProc hn ht hK hp
  have hdecode := exists_nonadaptive_glWord_decode_computable hn ht hK hp
  have hcorrect := exists_nonadaptive_glWord_decode_eq (n := n) (t := t) (K := K)
  obtain ⟨P, hP⟩ := Q.exists_map_with (f := exists_nonadaptive_glWord_decode n t K) hdecode
  refine ⟨P, ?_⟩
  intro D ℓ y e a
  rw [hP, hQ D (ℓ, (y, encProd encBits encBits (e, a)))]
  exact hcorrect D ℓ y e a

private theorem card_glWord_good_marginalize_candidate {n t g : ℕ} (hg : 0 < g)
    (pred : BooleanFunction (t * n + t)) (h : BooleanFunction n)
    (hD : (1 / 2 + 1 / (g : ℝ)) * 2 ^ (t * n + t) ≤
      ((Finset.univ.filter fun y : BitString (t * n + t) => pred y = glAmp h t y).card : ℝ)) :
    2 ^ (glMasks t g * t) ≤ glInverse t g *
      (Finset.univ.filter fun masks : Fin (glMasks t g) → BitString t =>
        ∃ a : BitString (glMasks t g),
          2 ^ (t * n) ≤ glInverse t g *
            (Finset.univ.filter fun τ : Fin t → BitString n => ∀ i : Fin t,
              glAmpCandidate pred masks a τ i = h (τ i)).card).card := by
  classical
  let K := glMasks t g
  let d := glInverse t g
  let γ : ℝ := 1 / (g : ℝ)
  have hparams := gl_parameters (t := t) (g := g) hg
  have hK : 0 < K := by simpa [K] using hparams.1
  have hsize : (t : ℝ) ≤ 2 * (γ / 2) ^ 2 * (2 ^ K - 1 : ℕ) := by
    simpa [K, γ] using hparams.2.1
  have hden := dens_filter_glAmpCandidate_agree h pred (γ := γ) (by positivity)
    (by simpa [γ] using hD) hK hsize
  let δ : ℝ := γ / 2 ^ (K + 3)
  let Pair := (Fin K → BitString t) × BitString K
  let agreeCount : Pair → ℕ := fun mg =>
    (Finset.univ.filter fun y : Fin t → BitString n =>
      ∀ i : Fin t, glAmpCandidate pred mg.1 mg.2 y i = h (y i)).card
  let goodPair : Finset Pair := Finset.univ.filter fun mg =>
    δ * 2 ^ (t * n) ≤ (agreeCount mg : ℝ)
  have hden' : δ ≤ (goodPair.dens : ℝ) := by
    simpa [goodPair, agreeCount, δ] using hden
  have hdenCast := hden'
  rw [Finset.dens_eq_card_div_card] at hdenCast
  rw [NNRat.cast_div, NNRat.cast_natCast] at hdenCast
  have hPairNonempty : Nonempty Pair := ⟨(fun _ _ => false, fun _ => false)⟩
  have hPairPos : (0 : ℝ) < Fintype.card Pair := by
    exact_mod_cast Fintype.card_pos_iff.mpr hPairNonempty
  have hcount : δ * (Fintype.card Pair : ℝ) ≤ (goodPair.card : ℝ) :=
    (le_div_iff₀ hPairPos).mp hdenCast
  have hdelta : δ = 1 / (d : ℝ) := by
    simp [δ, γ, d, glInverse, K, div_eq_mul_inv]
    ring
  have hCardPair : Fintype.card Pair = 2 ^ (K * t) * 2 ^ K := by
    simp only [Pair, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [Nat.mul_comm K t, ← pow_mul]
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by simpa [d] using hparams.2.2.2.1)
  have hcountNat : 2 ^ (K * t) * 2 ^ K ≤ d * goodPair.card := by
    have hreal : (2 ^ (K * t) * 2 ^ K : ℕ) ≤ d * goodPair.card := by
      have hh := hcount
      rw [hdelta, hCardPair] at hh
      have hh' : (1 / (d : ℝ)) * ((2 ^ (K * t) * 2 ^ K : ℕ) : ℝ) ≤
          (goodPair.card : ℝ) := by simpa [Nat.cast_mul] using hh
      have hh'' := mul_le_mul_of_nonneg_right hh' (le_of_lt hdpos)
      have hh3 : ((2 ^ (K * t) * 2 ^ K : ℕ) : ℝ) ≤
          (d : ℝ) * (goodPair.card : ℝ) := by
        calc
          ((2 ^ (K * t) * 2 ^ K : ℕ) : ℝ) =
              (1 / (d : ℝ)) * ((2 ^ (K * t) * 2 ^ K : ℕ) : ℝ) * d := by field_simp
          _ ≤ (goodPair.card : ℝ) * d := hh''
          _ = d * (goodPair.card : ℝ) := by ring
      exact_mod_cast hh3
    exact hreal
  let goodMasks : Finset (Fin K → BitString t) := Finset.univ.filter fun masks =>
    ∃ a : BitString K, 2 ^ (t * n) ≤ d * agreeCount (masks, a)
  have hpairSpec (mg : Pair) : mg ∈ goodPair ↔
      2 ^ (t * n) ≤ d * agreeCount mg := by
    simp only [goodPair, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdelta]
    constructor
    · intro hm
      have hm' : (2 ^ (t * n) : ℝ) / d ≤ (agreeCount mg : ℝ) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hm
      have hm'' := (div_le_iff₀ hdpos).mp hm'
      have hmNat0 : 2 ^ (t * n) ≤ agreeCount mg * d := by exact_mod_cast hm''
      simpa [Nat.mul_comm] using hmNat0
    · intro hm
      have hmNat : 2 ^ (t * n) ≤ agreeCount mg * d := by
        simpa [Nat.mul_comm] using hm
      have hm' : (2 ^ (t * n) : ℝ) ≤ (agreeCount mg : ℝ) * d := by
        exact_mod_cast hmNat
      have hm'' := (div_le_iff₀ hdpos).2 hm'
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hm''
  have hsubset : goodPair ⊆ goodMasks ×ˢ (Finset.univ : Finset (BitString K)) := by
    intro mg hmg
    rcases mg with ⟨masks, a⟩
    have hgood : 2 ^ (t * n) ≤ d * agreeCount (masks, a) := (hpairSpec (masks, a)).mp hmg
    apply Finset.mem_product.mpr
    constructor
    · simp only [goodMasks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, hgood⟩
    · simp
  have hMarginal : goodPair.card ≤ goodMasks.card * 2 ^ K := by
    calc
      goodPair.card ≤ (goodMasks ×ˢ (Finset.univ : Finset (BitString K))).card :=
        Finset.card_le_card hsubset
      _ = goodMasks.card * 2 ^ K := by simp
  have hcomb : 2 ^ (K * t) * 2 ^ K ≤ d * (goodMasks.card * 2 ^ K) :=
    hcountNat.trans (Nat.mul_le_mul_left d hMarginal)
  have hcomb' : 2 ^ K * 2 ^ (K * t) ≤ 2 ^ K * (d * goodMasks.card) := by
    calc
      2 ^ K * 2 ^ (K * t) = 2 ^ (K * t) * 2 ^ K := by ring
      _ ≤ d * (goodMasks.card * 2 ^ K) := hcomb
      _ = 2 ^ K * (d * goodMasks.card) := by ring
  have hgoal : 2 ^ (K * t) ≤ d * goodMasks.card :=
    (mul_le_mul_iff_right₀ (show 0 < 2 ^ K by positivity)).mp hcomb'
  simpa [K, d, goodMasks, agreeCount] using hgoal

open Classical in
private theorem glWord_singleMask_eq_glAmpCandidate (D : Set (List Bool))
    {n t K : ℕ} (e a : List Bool) (τ : BitString (t * n)) (i : Fin t) :
    glWord D n t K (List.ofFn τ ++ List.ofFn (fun j : Fin t => decide (j = i))) e a =
      glAmpCandidate (fun z : BitString (t * n + t) => decide (List.ofFn z ∈ D))
        (fun (j : Fin K) (i : Fin t) => e.getD (j.val * t + i.val) false)
        (fun j : Fin K => a.getD j.val false) (BitString.block τ) i := by
  unfold glWord
  have hdata : (fun j : Fin (t * n) =>
      (List.ofFn τ ++ List.ofFn (fun j : Fin t => decide (j = i))).getD j.val false) = τ := by
    funext j
    rw [List.getD_append _ _ _ _ (by simp)]
    simp
  have hmask : (fun j : Fin t =>
      (List.ofFn τ ++ List.ofFn (fun j : Fin t => decide (j = i))).getD (t * n + j.val) false) =
        fun j => decide (j = i) := by
    funext j
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [hdata, hmask, dotProduct]
  rw [Finset.sum_eq_single i]
  · cases hv : glAmpCandidate (fun z : BitString (t * n + t) => decide (List.ofFn z ∈ D))
        (fun (j : Fin K) (i : Fin t) => e.getD (j.val * t + i.val) false)
        (fun j : Fin K => a.getD j.val false) (BitString.block τ) i <;>
      simp [Bool.mul_eq_and]
  · intro j hj hji
    cases hv : glAmpCandidate (fun z : BitString (t * n + t) => decide (List.ofFn z ∈ D))
        (fun (j : Fin K) (i : Fin t) => e.getD (j.val * t + i.val) false)
        (fun j : Fin K => a.getD j.val false) (BitString.block τ) j <;>
      simp [hji, Bool.mul_eq_and] <;> rfl
  · simp

open Classical in
/-- The language decoded by the Goldreich–Levin step computes the direct product of `h` on a
`1 / d` fraction of the tuples exactly when the Goldreich–Levin candidate agrees with the direct
product of `h` on a `1 / d` fraction of the tuples: on a tuple followed by the mask with the
single entry `i`, the inner product is the coordinate `i` of the candidate. -/
theorem computesProductOn_glWord_iff (D : Set (List Bool)) {n t K d : ℕ}
    (h : BooleanFunction n) (e a : List Bool) :
    ComputesProductOn {y | glWord D n t K y e a = true} h t d ↔
      2 ^ (t * n) ≤ d *
        (Finset.univ.filter fun τ : BitString (t * n) => ∀ i : Fin t,
          glAmpCandidate (fun z : BitString (t * n + t) => decide (List.ofFn z ∈ D))
              (fun (j : Fin K) (i : Fin t) => e.getD (j.val * t + i.val) false)
              (fun j : Fin K => a.getD j.val false) (BitString.block τ) i =
            h (BitString.block τ i)).card := by
  classical
  have hpred (τ : BitString (t * n)) :
      (∀ i : Fin t,
        List.ofFn τ ++ List.ofFn (fun j : Fin t => decide (j = i)) ∈
          {y | glWord D n t K y e a = true} ↔ h (BitString.block τ i) = true) ↔
      (∀ i : Fin t,
        glAmpCandidate (fun z : BitString (t * n + t) => decide (List.ofFn z ∈ D))
          (fun (j : Fin K) (i : Fin t) => e.getD (j.val * t + i.val) false)
          (fun j : Fin K => a.getD j.val false) (BitString.block τ) i =
            h (BitString.block τ i)) := by
    apply forall_congr'
    intro i
    simp only [Set.mem_ofPred_eq]
    rw [glWord_singleMask_eq_glAmpCandidate D e a τ i]
    exact Bool.eq_iff_iff.symm
  constructor
  · intro hbound
    unfold ComputesProductOn at hbound
    apply hbound.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact (hpred τ).mp hτ
  · intro hbound
    unfold ComputesProductOn
    apply hbound.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact (hpred τ).mpr hτ

open Classical in
/-- Counting form of Claim 4.4 with the guess marginalized. If `D` agrees with `glAmp h t` on
a `1 / 2 + 1 / g` fraction of the inputs, then for at least a `1 / glInverse t g` fraction of the
words of masks there is a guess of their parities with which the decoded language computes the
direct product of `h` on a `1 / glInverse t g` fraction of the tuples. -/
theorem card_glWord_good {n t g : ℕ} (hg : 0 < g) (D : Set (List Bool)) (h : BooleanFunction n)
    (hD : (1 / 2 + 1 / (g : ℝ)) * 2 ^ (t * n + t) ≤
      ((Finset.univ.filter fun y : BitString (t * n + t) =>
        decide (List.ofFn y ∈ D) = glAmp h t y).card : ℝ)) :
    2 ^ (glMasks t g * t) ≤ glInverse t g *
      (Finset.univ.filter fun e : BitString (glMasks t g * t) =>
        ∃ a : BitString (glMasks t g), ComputesProductOn
          {y | glWord D n t (glMasks t g) y (List.ofFn e) (List.ofFn a) = true}
          h t (glInverse t g)).card := by
  let K := glMasks t g
  let d := glInverse t g
  let pred : BooleanFunction (t * n + t) := fun y => decide (List.ofFn y ∈ D)
  have hstep := card_glWord_good_marginalize_candidate hg pred h (by simpa [pred] using hD)
  have hmask (e : BitString (K * t)) :
      (fun (j : Fin K) (i : Fin t) => (List.ofFn e).getD (j.val * t + i.val) false) =
        BitString.block e := by
    funext j i
    rw [BitString.block_apply]
    rw [show j.val * t + i.val = (finProdFinEquiv (j, i)).val by
      simp only [finProdFinEquiv_apply_val]; ring]
    rw [List.getD_ofFn]
  have hguess (a : BitString K) :
      (fun j : Fin K => (List.ofFn a).getD j.val false) = a := by
    funext j
    exact List.getD_ofFn a j false
  have hcountEq (e : BitString (K * t)) (a : BitString K) :
      (Finset.univ.filter fun τ : BitString (t * n) => ∀ i : Fin t,
        glAmpCandidate pred
          (fun (j : Fin K) (i : Fin t) => (List.ofFn e).getD (j.val * t + i.val) false)
          (fun j : Fin K => (List.ofFn a).getD j.val false) (BitString.block τ) i =
            h (BitString.block τ i)).card =
      (Finset.univ.filter fun y : Fin t → BitString n => ∀ i : Fin t,
        glAmpCandidate pred (BitString.block e) a y i = h (y i)).card := by
    refine Finset.card_equiv BitString.blocksEquiv ?_
    intro τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmask e, hguess a, BitString.blocksEquiv_apply]
  have hbridge (e : BitString (K * t)) (a : BitString K) :
      ComputesProductOn
        {y | glWord D n t K y (List.ofFn e) (List.ofFn a) = true} h t d ↔
      2 ^ (t * n) ≤ d *
        (Finset.univ.filter fun y : Fin t → BitString n => ∀ i : Fin t,
          glAmpCandidate pred (BitString.block e) a y i = h (y i)).card := by
    rw [computesProductOn_glWord_iff D h (List.ofFn e) (List.ofFn a)]
    simpa [pred] using congrArg (fun c : ℕ => 2 ^ (t * n) ≤ d * c) (hcountEq e a)
  have houterEq :
      (Finset.univ.filter fun e : BitString (K * t) => ∃ a : BitString K,
        ComputesProductOn {y | glWord D n t K y (List.ofFn e) (List.ofFn a) = true} h t d).card =
      (Finset.univ.filter fun masks : Fin K → BitString t => ∃ a : BitString K,
        2 ^ (t * n) ≤ d *
          (Finset.univ.filter fun y : Fin t → BitString n => ∀ i : Fin t,
            glAmpCandidate pred masks a y i = h (y i)).card).card := by
    refine Finset.card_equiv BitString.blocksEquiv ?_
    intro e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply exists_congr
    intro a
    exact hbridge e a
  simpa [K, d, houterEq] using hstep

open Classical in
/-- The Goldreich–Levin step. Let the block width `n ℓ`, the arity `t ℓ` and the inverse
advantage `g ℓ` be computable in polynomial time in unary, `g ℓ` positive. There are an inverse
agreement `d ℓ ≤ 48 (g ℓ)³ (t ℓ + 1)`, computable in polynomial time in unary, and a
reconstruction procedure that, for every oracle `D` that agrees with `glAmp h (t ℓ)` on at least
a `1 / 2 + 1 / g ℓ` fraction of the inputs, achieves a language computing the direct product of
`h` on at least a `1 / d ℓ` fraction of the tuples. The guess of the parities of the masks is
advice. -/
theorem exists_goldreichLevin_reconstruction {n t g : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary) (hgpos : ∀ ℓ, 0 < g ℓ) :
    ∃ d : ℕ → ℕ, ComputableInPolyTime d encUnary encUnary ∧
      (∀ ℓ, 0 < d ℓ ∧ d ℓ ≤ 48 * g ℓ ^ 3 * (t ℓ + 1)) ∧
      ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (h : BooleanFunction (n ℓ)),
        (1 / 2 + 1 / (g ℓ : ℝ)) * 2 ^ (t ℓ * n ℓ + t ℓ) ≤
          ((Finset.univ.filter fun y : BitString (t ℓ * n ℓ + t ℓ) =>
            decide (List.ofFn y ∈ D) = glAmp h (t ℓ) y).card : ℝ) →
        R.Achieves D ℓ fun B => ComputesProductOn B h (t ℓ) (d ℓ) := by
  classical
  have hK := computableInPolyTime_glMasks ht hg
  have hd := computableInPolyTime_glInverse ht hg
  obtain ⟨q, hq⟩ := hd.polynomiallyBounded.exists_polynomial_le
  have hKq : ∀ ℓ, 2 ^ glMasks (t ℓ) (g ℓ) ≤ q.eval ℓ :=
    fun ℓ => (gl_parameters (t := t ℓ) (hgpos ℓ)).2.2.1.trans (hq ℓ).2
  obtain ⟨P, hP⟩ := exists_nonadaptive_glWord hn ht hK hKq
  refine ⟨fun ℓ => glInverse (t ℓ) (g ℓ), hd,
    fun ℓ => (gl_parameters (t := t ℓ) (hgpos ℓ)).2.2.2, ?_⟩
  refine ⟨{ proc := P
            coins := fun ℓ => glMasks (t ℓ) (g ℓ) * t ℓ
            advice := fun ℓ => glMasks (t ℓ) (g ℓ)
            loss := q
            adviceBound := q
            coins_polyTime := hK.unary_mul' ht
            advice_polyTime := hK
            two_pow_advice_le := hKq }, fun D ℓ h hD => ?_⟩
  refine (card_glWord_good (hgpos ℓ) D h hD).trans
    (Nat.mul_le_mul (hq ℓ).2 (Finset.card_le_card fun e he => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨a, ha⟩ := he
  refine ⟨a, ?_⟩
  convert ha using 2
  ext y
  change P.run D (ℓ, y, _) = true ↔ _
  rw [hP]

/-! #### The direct product step -/

private def exists_positionSampler_beta (p : ℕ × ℕ) : ℕ :=
  (p.2 ^ p.1).size + 2

private def exists_positionSampler_sample (p : (ℕ × ℕ) × List Bool) : List ℕ :=
  let m := p.1.1
  let t := p.1.2
  let value := Turing.MultiTapeTM.ofBits p.2 % t ^ m
  (List.range m).map fun i => min t ((value / t ^ i) % t)

/-- The explicit base-`t` digit sampler and its coin bound have polynomial-time certificates in
the stated unary encodings. -/
private theorem exists_positionSampler_computable :
    ComputableInPolyTime exists_positionSampler_beta
      (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime exists_positionSampler_sample encSamplerInput (encList encUnary) := by
  constructor
  · have hm := ComputableInPolyTime.fst encUnary encUnary
    have ht := ComputableInPolyTime.snd encUnary encUnary
    have hpow : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ p.1)
        (encProd encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_pow.comp
        ((ComputableInPolyTime.unary_to_binary.comp ht).prod hm)
    change ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 ^ p.1).size + 2)
      (encProd encUnary encUnary) encUnary
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.binary_size.comp hpow) (ComputableInPolyTime.const 2)
  · let encP := encSamplerInput
    have hpair : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1)
        encP (encProd encUnary encUnary) := ComputableInPolyTime.fst _ _
    have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1)
        encP encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp hpair
    have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2)
        encP encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp hpair
    have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2)
        encP encBits := ComputableInPolyTime.snd _ _
    have hpow : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2 ^ p.1.1)
        encP encNat := ComputableInPolyTime.binary_pow.comp
          ((ComputableInPolyTime.unary_to_binary.comp ht).prod hm)
    have hvalue : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List Bool => Turing.MultiTapeTM.ofBits p.2 % p.1.2 ^ p.1.1)
        encP encNat := ComputableInPolyTime.binary_mod.comp
          ((ComputableInPolyTime.bitsToNat.comp hr).prod hpow)
    have hlist : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
        List.range p.1.1) encP (encList encUnary) := ComputableInPolyTime.range.comp hm
    let encContext := encProd encP encUnary
    have hfst : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1)
        encContext encP := ComputableInPolyTime.fst _ _
    have ht' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1.1.2)
        encContext encUnary := ht.comp hfst
    have hvalue' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          Turing.MultiTapeTM.ofBits q.1.2 % q.1.1.2 ^ q.1.1.1)
        encContext encNat := hvalue.comp hfst
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.2)
        encContext encUnary := ComputableInPolyTime.snd _ _
    have hpow' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ => q.1.1.2 ^ q.2)
        encContext encNat := ComputableInPolyTime.binary_pow.comp
          ((ComputableInPolyTime.unary_to_binary.comp ht').prod hi)
    have hdiv : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          (Turing.MultiTapeTM.ofBits q.1.2 % q.1.1.2 ^ q.1.1.1) /
            q.1.1.2 ^ q.2)
        encContext encNat := ComputableInPolyTime.binary_div.comp (hvalue'.prod hpow')
    have hmod : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          ((Turing.MultiTapeTM.ofBits q.1.2 % q.1.1.2 ^ q.1.1.1) /
            q.1.1.2 ^ q.2) % q.1.1.2)
        encContext encNat := ComputableInPolyTime.binary_mod.comp
          (hdiv.prod (ComputableInPolyTime.unary_to_binary.comp ht'))
    have hdigit : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          min q.1.1.2 (((Turing.MultiTapeTM.ofBits q.1.2 % q.1.1.2 ^ q.1.1.1) /
            q.1.1.2 ^ q.2) % q.1.1.2))
        encContext encUnary := ComputableInPolyTime.binary_min_unary.comp
          ((ht.comp hfst).prod hmod)
    change ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
      (List.range p.1.1).map fun i => min p.1.2
        (((Turing.MultiTapeTM.ofBits p.2 % p.1.2 ^ p.1.1) / p.1.2 ^ i) % p.1.2))
      encP (encList encUnary)
    exact ComputableInPolyTime.mapWithInput hlist hdigit

/-- The sampler's base-`t` digits always give exactly `m` positions, and positive `t` bounds
every position by `t`. -/
private theorem exists_positionSampler_sample_length_lt {m t : ℕ} (ht : 0 < t)
    (r : List Bool) :
    (exists_positionSampler_sample ((m, t), r)).length = m ∧
      ∀ j ∈ exists_positionSampler_sample ((m, t), r), j < t := by
  constructor
  · simp [exists_positionSampler_sample]
  · intro j hj
    rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
    have hmod : ((Turing.MultiTapeTM.ofBits r % t ^ m) / t ^ i) % t < t :=
      Nat.mod_lt _ ht
    exact lt_of_le_of_lt (Nat.min_le_right _ _) hmod

/-- The explicit digit list equals a fixed tuple exactly when the coin value modulo `t ^ m` is
the tuple's radix encoding. -/
private theorem exists_positionSampler_sample_eq_iff {m t : ℕ} (ht : 0 < t)
    (js : Fin m → Fin t) (r : BitString (exists_positionSampler_beta (m, t))) :
    exists_positionSampler_sample ((m, t), List.ofFn r) =
      List.ofFn (fun i => (js i).val) ↔
    Turing.MultiTapeTM.ofBits (List.ofFn r) % t ^ m =
      Nat.ofDigits t (List.ofFn fun i => (js i).val) := by
  let value := Turing.MultiTapeTM.ofBits (List.ofFn r) % t ^ m
  have hvalue : value < t ^ m := Nat.mod_lt _ (pow_pos ht m)
  have hmap (f : ℕ → ℕ) : (List.range m).map f =
      List.ofFn fun i : Fin m => f i.val := by
    rw [← List.ofFn_getElem_eq_map (List.range m) f]
    simp
  have hdigits : exists_positionSampler_sample ((m, t), List.ofFn r) =
      List.ofFn fun i : Fin m => (value / t ^ i.val) % t := by
    change (List.range m).map (fun i => min t ((value / t ^ i) % t)) = _
    rw [hmap]
    congr 1
    funext i
    exact Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ ht))
  obtain ⟨digits, hdigitBound, hdigitValue⟩ := Nat.exists_ofDigits_ofFn hvalue
  constructor
  · intro hsample
    have hfun := List.ofFn_injective (hdigits.symm.trans hsample)
    have hdecoded (i : Fin m) : value / t ^ i.val % t = digits i := by
      simpa [hdigitValue] using Nat.ofDigits_ofFn_div_mod digits hdigitBound i
    have hdigitsEq : digits = fun i => (js i).val := by
      funext i
      calc
        digits i = value / t ^ i.val % t := (hdecoded i).symm
        _ = (js i).val := congrFun hfun i
    change value = Nat.ofDigits t (List.ofFn fun i => (js i).val)
    rw [← hdigitValue]
    exact congrArg (fun f => Nat.ofDigits t (List.ofFn f)) hdigitsEq
  · intro hvalueEq
    change value = Nat.ofDigits t (List.ofFn fun i => (js i).val) at hvalueEq
    have hdecoded (i : Fin m) : value / t ^ i.val % t = (js i).val := by
      rw [hvalueEq]
      exact Nat.ofDigits_ofFn_div_mod (fun i => (js i).val)
        (fun i => (js i).isLt) i
    calc
      exists_positionSampler_sample ((m, t), List.ofFn r) =
          List.ofFn fun i : Fin m => (value / t ^ i.val) % t := hdigits
      _ = List.ofFn fun i => (js i).val := by
        congr 1
        funext i
        exact hdecoded i

/-- Reducing the coin value modulo
`t ^ m` gives each `m`-tuple at the required lower density. -/
private theorem exists_positionSampler_three_mul_le_card {m t : ℕ} (ht : 0 < t) :
    ∀ js : Fin m → Fin t,
      3 * 2 ^ exists_positionSampler_beta (m, t) ≤
        4 * t ^ m * (Finset.univ.filter fun r : BitString
          (exists_positionSampler_beta (m, t)) =>
            exists_positionSampler_sample ((m, t), List.ofFn r) =
              List.ofFn fun i => (js i).val).card := by
  intro js
  let β := exists_positionSampler_beta (m, t)
  let N := t ^ m
  let M := 2 ^ β
  let y := Nat.ofDigits t (List.ofFn fun i => (js i).val)
  let goodBits : Finset (BitString β) := Finset.univ.filter fun r =>
    exists_positionSampler_sample ((m, t), List.ofFn r) =
      List.ofFn fun i => (js i).val
  let goodNumbers : Finset (Fin M) := Finset.univ.filter fun z => z.val % N = y
  have hN : 0 < N := pow_pos ht m
  have hy : y < N := by
    have hdigitsBound : ∀ a ∈ List.ofFn (fun i => (js i).val), a < t := by
      intro a ha
      rw [List.ofFn_eq_map] at ha
      rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
      exact (js i).isLt
    simpa only [List.length_ofFn] using
      (Nat.ofDigits_lt_base_pow_length_of_pos _ hdigitsBound)
  have hcoin : 4 * N ≤ M := by
    change 4 * t ^ m ≤ 2 ^ ((t ^ m).size + 2)
    have hsize := Nat.lt_size_self (t ^ m)
    calc
      4 * t ^ m ≤ 4 * 2 ^ (t ^ m).size := Nat.mul_le_mul_left 4 hsize.le
      _ = 2 ^ ((t ^ m).size + 2) := by rw [pow_add]; norm_num [Nat.mul_comm]
  have hcard : goodBits.card = goodNumbers.card := by
    apply Finset.card_equiv (Cslib.BitString.equivFin β)
    intro r
    simp only [goodBits, goodNumbers, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [exists_positionSampler_sample_eq_iff ht js r]
    rw [Turing.MultiTapeTM.ofBits_ofFn]
  let q := M / N
  let witness : Fin q → Fin M := fun i => ⟨y + i.val * N, by
    calc
      y + i.val * N < N + i.val * N := Nat.add_lt_add_right hy _
      _ = (i.val + 1) * N := by ring
      _ ≤ q * N := Nat.mul_le_mul_right N (by omega)
      _ ≤ M := Nat.div_mul_le_self M N
    ⟩
  have hwitnessMaps : Set.MapsTo witness (↑(Finset.univ : Finset (Fin q)))
      (↑goodNumbers) := by
    intro i hi
    simp only [goodNumbers]
    simp [witness, Nat.add_mod, Nat.mod_eq_of_lt hy]
  have hwitnessInj : Set.InjOn witness (↑(Finset.univ : Finset (Fin q))) := by
    intro i hi j hj hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    dsimp [witness] at hval
    exact Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hval)
  have hq : q ≤ goodNumbers.card := by
    calc
      q = (Finset.univ : Finset (Fin q)).card := by simp
      _ ≤ goodNumbers.card := Finset.card_le_card_of_injOn witness hwitnessMaps hwitnessInj
  have hdecomp : N * q + M % N = M := by
    calc
      N * q + M % N = M % N + N * (M / N) := by simp [q, Nat.add_comm]
      _ = M := Nat.mod_add_div M N
  have hrem : M % N < N := Nat.mod_lt _ hN
  have hquarter : 3 * M ≤ 4 * N * q := by
    nlinarith [hcoin, hdecomp, hrem]
  have hqGood : q ≤ goodBits.card := by
    rw [hcard]
    exact hq
  change 3 * M ≤ 4 * N * goodBits.card
  calc
    3 * M ≤ 4 * N * q := hquarter
    _ ≤ 4 * N * goodBits.card := Nat.mul_le_mul_left (4 * N) hqGood

open Classical in
/-- Sampler for position tuples. Tuples of `m` positions below `t` are sampled with fair coins:
there are a number `β (m, t)` of coins and a sampler, both computable in polynomial time for unary
`m` and `t`, such that for `t > 0` the sampler returns a list of `m` positions below `t`, and
every tuple of `m` positions below `t` is returned on at least a `(3 / 4) / t ^ m` fraction of the
coin words. -/
theorem exists_positionSampler :
    ∃ (β : ℕ × ℕ → ℕ) (sample : (ℕ × ℕ) × List Bool → List ℕ),
      ComputableInPolyTime β (encProd encUnary encUnary) encUnary ∧
      ComputableInPolyTime sample encSamplerInput (encList encUnary) ∧
      ∀ m t : ℕ, 0 < t →
        (∀ r : List Bool, (sample ((m, t), r)).length = m ∧ ∀ j ∈ sample ((m, t), r), j < t) ∧
        ∀ js : Fin m → Fin t,
          3 * 2 ^ β (m, t) ≤ 4 * t ^ m *
            (Finset.univ.filter fun r : BitString (β (m, t)) =>
              sample ((m, t), List.ofFn r) = List.ofFn fun i => (js i).val).card := by
  refine ⟨exists_positionSampler_beta, exists_positionSampler_sample,
    exists_positionSampler_computable.1, exists_positionSampler_computable.2, ?_⟩
  intro m t ht
  refine ⟨?_, ?_⟩
  · intro r
    exact exists_positionSampler_sample_length_lt ht r
  · exact exists_positionSampler_three_mul_le_card ht

/-- The number of trials `16 d (a + 3)` of the direct product decoder is at least
`16 d log (8 a)`, as the decoder requires for the inverse agreement `d` and the inverse error
`a`. -/
theorem dp_trials_ge {a : ℕ} (ha : 0 < a) (d : ℕ) :
    16 * (d : ℝ) * Real.log (8 * (a : ℝ)) ≤ ((16 * d * (a + 3) : ℕ) : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hloga : Real.log (a : ℝ) ≤ (a : ℝ) - 1 := Real.log_le_sub_one_of_pos haR
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
    calc
      Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      _ ≤ 3 := by
        calc
          3 * Real.log 2 ≤ 3 * 1 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
          _ = 3 := by norm_num
  have hlog : Real.log (8 * (a : ℝ)) ≤ (a : ℝ) + 3 := by
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity : (a : ℝ) ≠ 0)]
    linarith
  calc
    16 * (d : ℝ) * Real.log (8 * (a : ℝ)) ≤
        16 * (d : ℝ) * ((a : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ((16 * d * (a + 3) : ℕ) : ℝ) := by push_cast; ring

open Classical in
/-- The value at the position `i` of a tuple of `t` blocks, read from the oracle `D`: the
membership of the tuple followed by the mask with the single entry `i`. -/
noncomputable def productRead (D : Set (List Bool)) {n t : ℕ} (v : Fin t → BitString n)
    (i : Fin t) : Bool :=
  decide (List.ofFn (BitString.blocksEquiv.symm v) ++
    List.ofFn (fun j : Fin t => decide (j = i)) ∈ D)

/-- The seed of the direct product decoder read from words: the set of the positions below `t`
listed in `subset`; the base tuple, whose block `i` is read from `base` at the positions
`i n + j`; and `m` trials, the trial `r` with the free position `positions[r] mod t` and the
filler tuple read from `fillers` at the positions `r t n + i n + j`. Missing entries read as `0`
and `false`. -/
def dpSeed (n t m : ℕ) (ht : 0 < t) (subset positions : List ℕ) (base fillers : List Bool) :
    Finset (Fin t) × (Fin t → BitString n) × (Fin m → DirectProduct.Trial (BitString n) t) :=
  (Finset.univ.filter fun i : Fin t => i.val ∈ subset,
    fun i j => base.getD (i.val * n + j.val) false,
    fun r => (⟨positions.getD r.val 0 % t, Nat.mod_lt _ ht⟩,
      fun i j => fillers.getD (r.val * (t * n) + i.val * n + j.val) false))

/-- The language decoded by the direct product step with the oracle `D`: on a word `y`, the
direct product decoder with the seed read from `subset`, `positions`, `base` and `fillers`,
applied to the first `n` bits of `y`. For `t = 0` it is empty. -/
noncomputable def dpWord (D : Set (List Bool)) (n t m : ℕ) (subset positions : List ℕ)
    (base fillers y : List Bool) : Bool :=
  if ht : 0 < t then
    let (S, v, trials) := dpSeed n t m ht subset positions base fillers
    DirectProduct.dpDecode (productRead D) false S v trials fun j => y.getD j.val false
  else false

/-- The length, input word and encoded random/advice key given to the procedure. -/
private abbrev exists_nonadaptive_dpWord_Input := ℕ × List Bool × List Bool

/-- One oracle query for a tuple and the mask with its selected coordinate. -/
private def exists_nonadaptive_dpWord_oracleQuery {n t : ℕ}
    (v : Fin t → BitString n) (i : Fin t) : List Bool :=
  List.ofFn (BitString.blocksEquiv.symm v) ++
    List.ofFn (fun j : Fin t => decide (j = i))

/-- The decoder seed read from a procedure input, using the same four word slices as `dpWord`. -/
private def exists_nonadaptive_dpWord_seed
    (n t m s : ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (input : exists_nonadaptive_dpWord_Input) (ht : 0 < t) :=
  dpSeed n t m ht
    (sampleP ((s, t), (Cslib.Encoding.undelimit input.2.2).take (βP (s, t))))
    (sampleI ((m, t),
      ((Cslib.Encoding.undelimit input.2.2).drop (βP (s, t))).take (βI (m, t))))
    (((Cslib.Encoding.undelimit input.2.2).drop (βP (s, t) + βI (m, t))).take (t * n))
    ((Cslib.Encoding.undelimit input.2.2).drop (βP (s, t) + βI (m, t) + t * n))

/-- All base-tuple queries followed by all trial-tuple queries, each queried at every position. -/
private def exists_nonadaptive_dpWord_queries
    (n t m s : ℕ → ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (input : exists_nonadaptive_dpWord_Input) : List (List Bool) :=
  if ht : 0 < t input.1 then
    let seed := exists_nonadaptive_dpWord_seed (n input.1) (t input.1) (m input.1)
      (s input.1) βP βI sampleP sampleI input ht
    let x : BitString (n input.1) := fun j => input.2.1.getD j.val false
    List.ofFn (fun i : Fin (t input.1) =>
      exists_nonadaptive_dpWord_oracleQuery seed.2.1 i) ++
      (List.ofFn (fun r : Fin (m input.1) =>
        List.ofFn (fun i : Fin (t input.1) =>
          exists_nonadaptive_dpWord_oracleQuery
            (DirectProduct.trialTuple seed.1 seed.2.1 x (seed.2.2 r)) i))).flatten
  else []

/-- The number of queries is the base tuple plus every coordinate of every trial tuple. -/
private def exists_nonadaptive_dpWord_count (t m : ℕ → ℕ)
    (input : exists_nonadaptive_dpWord_Input) : ℕ :=
  t input.1 + m input.1 * t input.1

/-- Select a query from the fixed query list, returning the empty word outside its range. -/
private def exists_nonadaptive_dpWord_query
    (n t m s : ℕ → ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (p : exists_nonadaptive_dpWord_Input × ℕ) : List Bool :=
  (exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI p.1).getD p.2 []

open Classical in
/-- Decode a batch of answers as the oracle values on the base and trial tuples. -/
private def exists_nonadaptive_dpWord_combine
    (n t m s : ℕ → ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (p : exists_nonadaptive_dpWord_Input × List Bool) : Bool :=
  let input := p.1
  let answers := p.2
  if ht : 0 < t input.1 then
    let seed := exists_nonadaptive_dpWord_seed (n input.1) (t input.1) (m input.1)
      (s input.1) βP βI sampleP sampleI input ht
    let x : BitString (n input.1) := fun j => input.2.1.getD j.val false
    let queries := exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI input
    let C' : (Fin (t input.1) → BitString (n input.1)) → Fin (t input.1) → Bool :=
      fun v i => answers.getD
        (queries.idxOf (exists_nonadaptive_dpWord_oracleQuery v i)) false
    DirectProduct.dpDecode C' false seed.1 seed.2.1 seed.2.2 x
  else false

/-- The query count is polynomial time because it is the unary sum of the base width and the
product of the trial count and width. -/
private theorem exists_nonadaptive_dpWord_count_computable
    {t m : ℕ → ℕ} (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (exists_nonadaptive_dpWord_count t m)
      (encProd encUnary (encProd encBits encBits)) encUnary := by
  have hℓ : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => z.1)
      (encProd encUnary (encProd encBits encBits)) encUnary :=
    ComputableInPolyTime.fst _ _
  have ht' := ht.comp hℓ
  have hm' := hm.comp hℓ
  change ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) =>
    t z.1 + m z.1 * t z.1) (encProd encUnary (encProd encBits encBits)) encUnary
  exact ht'.unary_add' (hm'.unary_mul' ht')

private def exists_nonadaptive_dpWord_baseQuery
    (n t m s : ℕ → ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (p : exists_nonadaptive_dpWord_Input × ℕ) : List Bool :=
  if ht : 0 < t p.1.1 then
    let seed := exists_nonadaptive_dpWord_seed (n p.1.1) (t p.1.1) (m p.1.1)
      (s p.1.1) βP βI sampleP sampleI p.1 ht
    if hi : p.2 < t p.1.1 then
      exists_nonadaptive_dpWord_oracleQuery seed.2.1 ⟨p.2, hi⟩
    else []
  else []

private def exists_nonadaptive_dpWord_trialQuery
    (n t m s : ℕ → ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) : List Bool :=
  if ht : 0 < t p.1.1 then
    let seed := exists_nonadaptive_dpWord_seed (n p.1.1) (t p.1.1) (m p.1.1)
      (s p.1.1) βP βI sampleP sampleI p.1 ht
    let x : BitString (n p.1.1) := fun j => p.1.2.1.getD j.val false
    if hr : p.2.1 < m p.1.1 then
      if hi : p.2.2 < t p.1.1 then
        exists_nonadaptive_dpWord_oracleQuery
          (DirectProduct.trialTuple seed.1 seed.2.1 x (seed.2.2 ⟨p.2.1, hr⟩))
          ⟨p.2.2, hi⟩
      else []
    else []
  else []

/-- One base tuple query is polynomial-time computable, including the sampled subset and the
totalized key slices. -/
private theorem exists_nonadaptive_dpWord_baseQuery_computable
    {n t m s : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hβP : ComputableInPolyTime βP (encProd encUnary encUnary) encUnary)
    (hβI : ComputableInPolyTime βI (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime
      (exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits := by
  classical
  let encInput := encProd (encProd encUnary (encProd encBits encBits)) encUnary
  have hℓ : ComputableInPolyTime (fun p : exists_nonadaptive_dpWord_Input × ℕ => p.1.1)
      encInput encUnary := by fun_prop
  have hT := ht.comp hℓ
  have hN := hn.comp hℓ
  have hM := hm.comp hℓ
  have hS := hs.comp hℓ
  have hST : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ => (s p.1.1, t p.1.1))
      encInput (encProd encUnary encUnary) := hS.prod hT
  have hMT : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ => (m p.1.1, t p.1.1))
      encInput (encProd encUnary encUnary) := hM.prod hT
  have hPWidth := hβP.comp hST
  have hIWidth := hβI.comp hMT
  have hOffset := hPWidth.unary_add' hIWidth
  have hIndex : ComputableInPolyTime (fun p : exists_nonadaptive_dpWord_Input × ℕ => p.2)
      encInput encUnary := ComputableInPolyTime.snd _ _
  have hTN := hT.unary_mul' hN
  have hKey : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ => Cslib.Encoding.undelimit p.1.2.2)
      encInput encBits := by fun_prop
  let keySlice : exists_nonadaptive_dpWord_Input × ℕ → List Bool := fun p =>
    (Cslib.Encoding.undelimit p.1.2.2).drop
      (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1)) |>.take
        (t p.1.1 * n p.1.1)
  have hKeySlice : ComputableInPolyTime keySlice encInput encBits := by
    dsimp [keySlice]
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hKey hOffset) hTN
  have hBaseRows : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ =>
        Cslib.BitString.listRows (t p.1.1) (n p.1.1) (keySlice p))
      encInput (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput hT hN hKeySlice
  have hBase : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ =>
        (Cslib.BitString.listRows (t p.1.1) (n p.1.1) (keySlice p)).flatten)
      encInput encBits := ComputableInPolyTime.bitsFlatten hBaseRows
  have hMask : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ =>
        Cslib.BitString.listSingle (t p.1.1) p.2)
      encInput encBits :=
    ComputableInPolyTime.bitsSingle.comp (hT.prod hIndex)
  have hJoined := ComputableInPolyTime.bitsAppend hBase hMask
  have hTPositive := (ComputableInPolyTime.const 0).unary_lt' hT
  have hIndexLt := ComputableInPolyTime.unary_lt' hIndex hT
  have hInner := hIndexLt.ite' hJoined (ComputableInPolyTime.const [])
  have hFull := hTPositive.ite' hInner (ComputableInPolyTime.const [])
  have hRowsEq (p : exists_nonadaptive_dpWord_Input × ℕ) :
      List.ofFn (BitString.blocksEquiv.symm (fun i : Fin (t p.1.1) =>
        fun j : Fin (n p.1.1) =>
          keySlice p |>.getD (i.val * n p.1.1 + j.val) false)) =
        (Cslib.BitString.listRows (t p.1.1) (n p.1.1) (keySlice p)).flatten := by
    rw [Cslib.BitString.ofFn_blocksEquiv_symm]
    conv_rhs => rw [Cslib.BitString.listRows_eq_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    simp [Cslib.BitString.ofList, Cslib.BitString.block, finProdFinEquiv_apply_val,
      Nat.mul_comm, Nat.add_comm]
  have hEq :
      exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI =
        (fun p : exists_nonadaptive_dpWord_Input × ℕ =>
          if decide (0 < t p.1.1) then
            if decide (p.2 < t p.1.1) then
              (Cslib.BitString.listRows (t p.1.1) (n p.1.1) (keySlice p)).flatten ++
                Cslib.BitString.listSingle (t p.1.1) p.2
            else []
          else []) := by
    funext p
    by_cases htp : 0 < t p.1.1
    · by_cases hip : p.2 < t p.1.1
      · simp only [exists_nonadaptive_dpWord_baseQuery, dite_eq_left htp,
          dite_eq_left hip, exists_nonadaptive_dpWord_seed, dpSeed,
          exists_nonadaptive_dpWord_oracleQuery]
        simp only [List.getD_eq_getElem?_getD, htp, decide_true, ↓reduceIte, hip]
        change
          (List.ofFn (BitString.blocksEquiv.symm (fun i : Fin (t p.1.1) =>
            fun j : Fin (n p.1.1) =>
              keySlice p |>.getD (i.val * n p.1.1 + j.val) false)) ++
            List.ofFn (fun j : Fin (t p.1.1) => decide (j = (⟨p.2, hip⟩ : Fin (t p.1.1))))) =
            (Cslib.BitString.listRows (t p.1.1) (n p.1.1) (keySlice p)).flatten ++
              Cslib.BitString.listSingle (t p.1.1) p.2
        rw [hRowsEq p]
        apply congrArg (fun w : List Bool =>
          (Cslib.BitString.listRows (t p.1.1) (n p.1.1) (keySlice p)).flatten ++ w)
        simpa using (Cslib.BitString.listSingle_eq_ofFn
          (⟨p.2, hip⟩ : Fin (t p.1.1))).symm
      · simp [exists_nonadaptive_dpWord_baseQuery, htp, hip]
    · simp [exists_nonadaptive_dpWord_baseQuery, htp]
  rw [hEq]
  simpa only [Function.comp_apply, decide_eq_true_eq] using hFull

/-- Rewrites a trial tuple oracle query as its row-major list of updated and filler bits. -/
private theorem exists_nonadaptive_dpWord_oracleQuery_trialTuple_flatten
    {n t : ℕ} (ht : 0 < t) (subset positions : List ℕ) (base fillers y : List Bool)
    (r i : ℕ) (hi : i < t) :
    @exists_nonadaptive_dpWord_oracleQuery n t
      (DirectProduct.trialTuple
        (Finset.univ.filter (fun c : Fin t => c.val ∈ subset))
        (fun c j => base.getD (c.val * n + j.val) false)
        (fun j => y.getD j.val false)
        (⟨⟨positions.getD r 0 % t, Nat.mod_lt _ ht⟩,
          fun c j => fillers.getD (r * (t * n) + c.val * n + j.val) false⟩))
      ⟨i, hi⟩ =
    (List.flatten ((List.range t).map (fun c =>
      (List.range n).map (fun j =>
        if c = positions.getD r 0 % t then y.getD j false
        else if c ∈ subset then base.getD (c * n + j) false
        else fillers.getD (r * (t * n) + c * n + j) false))) ++
      List.ofFn (fun c : Fin t => decide (c.val = i))) := by
  classical
  unfold exists_nonadaptive_dpWord_oracleQuery
  rw [BitString.ofFn_blocksEquiv_symm]
  simp only [List.map_range_eq_ofFn]
  apply congrArg (fun w : List Bool =>
    w ++ List.ofFn (fun c : Fin t => decide (c.val = i)))
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext c
  apply congrArg List.ofFn
  funext j
  by_cases hc : c.val = positions.getD r 0 % t
  · have hfree : c = (⟨positions.getD r 0 % t, Nat.mod_lt _ ht⟩ : Fin t) := Fin.ext hc
    simp [DirectProduct.trialTuple, hfree]
  · have hfree : c ≠ (⟨positions.getD r 0 % t, Nat.mod_lt _ ht⟩ : Fin t) := by
      intro heq
      exact hc (congrArg Fin.val heq)
    rw [DirectProduct.trialTuple, Function.update_of_ne hfree]
    by_cases hP : c.val ∈ subset
    · simp only [Finset.piecewise, Finset.mem_filter, Finset.mem_univ, hP, and_self, ↓reduceIte,
        List.getD_eq_getElem?_getD, right_eq_ite_iff]
      intro heq
      exact (hc heq).elim
    · simp only [Finset.piecewise, Finset.mem_filter, Finset.mem_univ, hP, and_false, ↓reduceIte,
        List.getD_eq_getElem?_getD, right_eq_ite_iff]
      intro heq
      exact (hc heq).elim

/-- One trial tuple query is polynomial-time computable at a chosen trial and coordinate,
including the sampled position and filler bits. -/
private theorem exists_nonadaptive_dpWord_trialQuery_computable
    {n t m s : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hβP : ComputableInPolyTime βP (encProd encUnary encUnary) encUnary)
    (hsampleP : ComputableInPolyTime sampleP encSamplerInput (encList encUnary))
    (hβI : ComputableInPolyTime βI (encProd encUnary encUnary) encUnary)
    (hsampleI : ComputableInPolyTime sampleI encSamplerInput (encList encUnary)) :
    ComputableInPolyTime
      (exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) (encProd encUnary encUnary))
      encBits := by
  let encInput := encProd (encProd encUnary (encProd encBits encBits))
    (encProd encUnary encUnary)
  have hℓ : ComputableInPolyTime (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) => p.1.1)
      encInput encUnary := by fun_prop
  have hN := hn.comp hℓ
  have hT := ht.comp hℓ
  have hM := hm.comp hℓ
  have hS := hs.comp hℓ
  have hPair : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        (s p.1.1, t p.1.1)) encInput (encProd encUnary encUnary) := hS.prod hT
  have hPairI : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        (m p.1.1, t p.1.1)) encInput (encProd encUnary encUnary) := hM.prod hT
  have hβP : ComputableInPolyTime (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
      βP (s p.1.1, t p.1.1)) encInput encUnary := hβP.comp hPair
  have hβI : ComputableInPolyTime (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
      βI (m p.1.1, t p.1.1)) encInput encUnary := hβI.comp hPairI
  have hKey : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        Cslib.Encoding.undelimit p.1.2.2) encInput encBits := by
    exact ComputableInPolyTime.undelimit.comp (by fun_prop)
  have hY : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) => p.1.2.1) encInput encBits := by
    fun_prop
  have hPCoins : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        (Cslib.Encoding.undelimit p.1.2.2).take (βP (s p.1.1, t p.1.1)))
      encInput encBits := ComputableInPolyTime.bitsTakeWithInput hKey hβP
  have hICoins : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        ((Cslib.Encoding.undelimit p.1.2.2).drop (βP (s p.1.1, t p.1.1))).take
          (βI (m p.1.1, t p.1.1))) encInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hKey hβP) hβI
  let subset : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) → List ℕ := fun p =>
    sampleP ((s p.1.1, t p.1.1),
      (Cslib.Encoding.undelimit p.1.2.2).take (βP (s p.1.1, t p.1.1)))
  let positions : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) → List ℕ := fun p =>
    sampleI ((m p.1.1, t p.1.1),
      ((Cslib.Encoding.undelimit p.1.2.2).drop (βP (s p.1.1, t p.1.1))).take
        (βI (m p.1.1, t p.1.1)))
  let base : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) → List Bool := fun p =>
    ((Cslib.Encoding.undelimit p.1.2.2).drop
      (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1))).take
      (t p.1.1 * n p.1.1)
  let fillers : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) → List Bool := fun p =>
    (Cslib.Encoding.undelimit p.1.2.2).drop
      (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1) + t p.1.1 * n p.1.1)
  have hSubset : ComputableInPolyTime subset
      encInput (encList encUnary) :=
    hsampleP.comp (hPair.prod hPCoins)
  have hPositions : ComputableInPolyTime positions encInput (encList encUnary) :=
    hsampleI.comp (hPairI.prod hICoins)
  have hBaseOffset : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1)) encInput encUnary :=
    hβP.unary_add' hβI
  have hBase : ComputableInPolyTime base encInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hKey hBaseOffset) (hT.unary_mul' hN)
  have hFillerOffset : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1) + t p.1.1 * n p.1.1)
      encInput encUnary := hBaseOffset.unary_add' (hT.unary_mul' hN)
  have hFillers : ComputableInPolyTime fillers encInput encBits :=
    ComputableInPolyTime.bitsDropWithInput hKey hFillerOffset
  have hMembership : ComputableInPolyTime
      (fun q : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 ∈ subset q.1))
      (encProd encInput (encProd encUnary encUnary)) encBool := by
    have hlist : ComputableInPolyTime
        (fun q : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × (ℕ × ℕ) => subset q.1)
        (encProd encInput (encProd encUnary encUnary)) (encList encUnary) := by fun_prop
    have hvalue : ComputableInPolyTime
        (fun q : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        (encProd encInput (encProd encUnary encUnary)) encUnary := by fun_prop
    exact Turing.MultiTapeTM.ComputableInPolyTime.decide_mem hlist hvalue
  let bit : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × (ℕ × ℕ) → Bool := fun q =>
        if q.2.1 = (positions q.1).getD (q.1.2.1) 0 % t q.1.1.1 then
          (q.1.1.2.1).getD q.2.2 false
        else if q.2.1 ∈ subset q.1 then
          (base q.1).getD (q.2.1 * n q.1.1.1 + q.2.2) false
        else
          (fillers q.1).getD
            (q.1.2.1 * (t q.1.1.1 * n q.1.1.1) + q.2.1 * n q.1.1.1 + q.2.2)
            false
  have hBit : ComputableInPolyTime bit
      (encProd encInput (encProd encUnary encUnary)) encBool := by
    fun_prop
  have hInnerInput : ComputableInPolyTime
      (fun q : ((exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × ℕ) × ℕ =>
        (q.1.1, (q.1.2, q.2)))
      (encProd (encProd encInput encUnary) encUnary)
      (encProd encInput (encProd encUnary encUnary)) := by fun_prop
  let bitInput : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × ℕ → ℕ → Bool :=
    fun q j => bit (q.1, (q.2, j))
  have hBit₂ : ComputableInPolyTime
      (fun q : ((exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × ℕ) × ℕ =>
        bitInput q.1 q.2)
      (encProd (encProd encInput encUnary) encUnary) encBool := hBit.comp hInnerInput
  have hInnerWidth : ComputableInPolyTime
      (fun q : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × ℕ =>
        n q.1.1.1) (encProd encInput encUnary) encUnary :=
    hN.comp (ComputableInPolyTime.fst _ _)
  have hInnerRange := ComputableInPolyTime.range.comp hInnerWidth
  have hInner := ComputableInPolyTime.mapWithInput
    (f := bitInput) hInnerRange hBit₂
  have hOuterWidth : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) => t p.1.1)
      encInput encUnary := hT
  have hOuterRange := ComputableInPolyTime.range.comp hOuterWidth
  let rows : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) → List (List Bool) := fun p =>
    (List.range (t p.1.1)).map (fun c =>
      (List.range (n p.1.1)).map (fun j =>
        if c = (positions p).getD p.2.1 0 % t p.1.1 then
          p.1.2.1.getD j false
        else if c ∈ subset p then
          (base p).getD (c * n p.1.1 + j) false
        else
          (fillers p).getD
            (p.2.1 * (t p.1.1 * n p.1.1) + c * n p.1.1 + j) false))
  have hRows : ComputableInPolyTime rows encInput (encList (encList encBool)) :=
    ComputableInPolyTime.mapWithInput hOuterRange hInner
  have hRowsBits : ComputableInPolyTime (List.flatten ∘ rows) encInput encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      ((ComputableInPolyTime.flatten encBool).comp hRows)
  let maskBit : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) → ℕ → Bool :=
    fun p c => decide (c = p.2.2)
  have hMaskBit : ComputableInPolyTime
      (fun q : (exists_nonadaptive_dpWord_Input × (ℕ × ℕ)) × ℕ =>
        maskBit q.1 q.2) (encProd encInput encUnary) encBool := by fun_prop
  have hMaskList := ComputableInPolyTime.mapWithInput
    (f := maskBit) (ComputableInPolyTime.range.comp hT) hMaskBit
  have hMaskBits := (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hMaskList
  have hQuery := ComputableInPolyTime.bitsAppend hRowsBits hMaskBits
  have hValid : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) =>
        decide (0 < t p.1.1 ∧ p.2.1 < m p.1.1 ∧ p.2.2 < t p.1.1)) encInput encBool := by
    fun_prop
  have hEmpty : ComputableInPolyTime
      (fun _ : exists_nonadaptive_dpWord_Input × (ℕ × ℕ) => ([] : List Bool))
      encInput encBits := ComputableInPolyTime.const []
  have hResult := hValid.ite hQuery hEmpty
  exact hResult.of_enc_eq fun p => by
    by_cases ht0 : 0 < t p.1.1
    · by_cases hr : p.2.1 < m p.1.1
      · by_cases hi : p.2.2 < t p.1.1
        · simpa [exists_nonadaptive_dpWord_trialQuery,
            exists_nonadaptive_dpWord_seed, dpSeed, exists_nonadaptive_dpWord_oracleQuery,
            subset, positions, base, fillers, rows, maskBit, List.map_range_eq_ofFn,
            ht0, hr, hi] using
            (exists_nonadaptive_dpWord_oracleQuery_trialTuple_flatten
              (n := n p.1.1) (t := t p.1.1)
              ht0 (subset p) (positions p) (base p) (fillers p) p.1.2.1
              p.2.1 p.2.2 hi)
        · simp [exists_nonadaptive_dpWord_trialQuery, hi]
      · simp [exists_nonadaptive_dpWord_trialQuery, hr]
    · simp [exists_nonadaptive_dpWord_trialQuery, ht0]

/-- The table of the base and trial query words, with the trial blocks flattened, is
polynomial-time computable. -/
private theorem exists_nonadaptive_dpWord_queries_computable_of_queryTable
    {n t m s : ℕ → ℕ} {βP βI : ℕ × ℕ → ℕ}
    {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hbase : ComputableInPolyTime
      (exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits)
    (htrial : ComputableInPolyTime
      (exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) (encProd encUnary encUnary)) encBits)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime
      (fun input : exists_nonadaptive_dpWord_Input =>
        ((List.range (t input.1)).map fun i =>
          exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI
            (input, i)) ++
          ((List.range (m input.1)).map fun r =>
            (List.range (t input.1)).map fun i =>
              exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI
                (input, (r, i))).flatten)
      (encProd encUnary (encProd encBits encBits)) (encList encBits) := by
  let encInput := encProd encUnary (encProd encBits encBits)
  have hℓ : ComputableInPolyTime (fun z : exists_nonadaptive_dpWord_Input => z.1)
      encInput encUnary := ComputableInPolyTime.fst _ _
  have hbaseRange : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input => (List.range (t z.1)).map fun i =>
        exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI
          (z, i)) encInput (encList encBits) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (ht.comp hℓ))
    exact hbase
  have hℓ' : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input × ℕ => z.1.1)
      (encProd encInput encUnary) encUnary := by fun_prop
  have hm' := hm.comp hℓ'
  have hinnerRange : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input × ℕ => List.range (t z.1.1))
      (encProd encInput encUnary) (encList encUnary) := by
    exact ComputableInPolyTime.range.comp (ht.comp hℓ')
  have htrialAssoc : ComputableInPolyTime
      (fun z : (exists_nonadaptive_dpWord_Input × ℕ) × ℕ =>
        exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI
          (z.1.1, (z.1.2, z.2)))
      (encProd (encProd encInput encUnary) encUnary) encBits := by
    have hassoc : ComputableInPolyTime
        (fun z : (exists_nonadaptive_dpWord_Input × ℕ) × ℕ =>
          (z.1.1, (z.1.2, z.2)))
        (encProd (encProd encInput encUnary) encUnary)
        (encProd encInput (encProd encUnary encUnary)) := by fun_prop
    exact htrial.comp hassoc
  have hinner : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input × ℕ =>
        (List.range (t z.1.1)).map fun i =>
          exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI
            (z.1, (z.2, i)))
      (encProd encInput encUnary) (encList encBits) := by
    exact ComputableInPolyTime.mapWithInput hinnerRange htrialAssoc
  have houterRange : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input => List.range (m z.1))
      encInput (encList encUnary) := ComputableInPolyTime.range.comp (hm.comp hℓ)
  have htrials : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input =>
        ((List.range (m z.1)).map fun r =>
          (List.range (t z.1)).map fun i =>
            exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI
              (z, (r, i))).flatten)
      encInput (encList encBits) := by
    exact (ComputableInPolyTime.flatten encBits).comp
      (ComputableInPolyTime.mapWithInput houterRange hinner)
  have htable : ComputableInPolyTime
      (fun z : exists_nonadaptive_dpWord_Input =>
        ((List.range (t z.1)).map fun i =>
          exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI
            (z, i)) ++
          ((List.range (m z.1)).map fun r =>
            (List.range (t z.1)).map fun i =>
              exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI
                (z, (r, i))).flatten)
      encInput (encList encBits) := by
    exact (ComputableInPolyTime.listAppend encBits).comp (hbaseRange.prod htrials)
  exact htable

/-- The table assembled from the single-query constructors is exactly the totalized schedule in
`exists_nonadaptive_dpWord`. -/
private theorem exists_nonadaptive_dpWord_queryTable_eq_queries
    {n t m s : ℕ → ℕ} {βP βI : ℕ × ℕ → ℕ}
    {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (input : exists_nonadaptive_dpWord_Input) :
    ((List.range (t input.1)).map fun i =>
      exists_nonadaptive_dpWord_baseQuery n t m s βP βI sampleP sampleI
        (input, i)) ++
      ((List.range (m input.1)).map fun r =>
        (List.range (t input.1)).map fun i =>
          exists_nonadaptive_dpWord_trialQuery n t m s βP βI sampleP sampleI
            (input, (r, i))).flatten =
      exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI input := by
  classical
  by_cases ht : 0 < t input.1
  · simp [exists_nonadaptive_dpWord_queries, exists_nonadaptive_dpWord_baseQuery,
      exists_nonadaptive_dpWord_trialQuery, List.map_range_eq_ofFn, ht]
  · have ht0 : t input.1 = 0 := by omega
    simp [exists_nonadaptive_dpWord_queries, exists_nonadaptive_dpWord_baseQuery,
      exists_nonadaptive_dpWord_trialQuery, ht0]

/-- The tuple-query schedule is polynomial time, including the unary index, the samplers, and
total parsing of short keys. -/
private theorem exists_nonadaptive_dpWord_queries_computable
    {n t m s : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hβP : ComputableInPolyTime βP (encProd encUnary encUnary) encUnary)
    (hsampleP : ComputableInPolyTime sampleP (encProd (encProd encUnary encUnary) encBits)
      (encList encUnary))
    (hβI : ComputableInPolyTime βI (encProd encUnary encUnary) encUnary)
    (hsampleI : ComputableInPolyTime sampleI (encProd (encProd encUnary encUnary) encBits)
      (encList encUnary)) :
    ComputableInPolyTime
      (exists_nonadaptive_dpWord_query n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits := by
  have hbase := exists_nonadaptive_dpWord_baseQuery_computable
    (sampleP := sampleP) (sampleI := sampleI) hn ht hm hs hβP hβI
  have htrial := exists_nonadaptive_dpWord_trialQuery_computable
    hn ht hm hs hβP hsampleP hβI hsampleI
  have htable := exists_nonadaptive_dpWord_queries_computable_of_queryTable hbase htrial ht hm
  have hqueries : ComputableInPolyTime
      (fun input : exists_nonadaptive_dpWord_Input =>
        exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI input)
      (encProd encUnary (encProd encBits encBits)) (encList encBits) :=
    htable.of_enc_eq (encD := encList encBits) fun input =>
      congrArg (encList encBits)
        (exists_nonadaptive_dpWord_queryTable_eq_queries input).symm
  have hinput : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ => p.1)
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary)
      (encProd encUnary (encProd encBits encBits)) := ComputableInPolyTime.fst _ _
  have hlist := hqueries.comp hinput
  have hindex : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × ℕ => p.2)
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  change ComputableInPolyTime
    (fun p : exists_nonadaptive_dpWord_Input × ℕ =>
      (exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI p.1).getD p.2 [])
    (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBits
  exact ComputableInPolyTime.listGetDWithInput hlist hindex []

/-- Prepared decoder data, in order: `(n,t,m)`, subset positions, trial positions, base bits,
filler bits, the input word, the full query list and the supplied replies. -/
private abbrev exists_nonadaptive_dpWord_Prepared :=
  (ℕ × (ℕ × ℕ)) ×
    (List ℕ × List ℕ × List Bool × List Bool × List Bool ×
      List (List Bool) × List Bool)

/-- The product encoding of the prepared decoder data, in the same order: dimensions and
positions are unary, bit words are raw, and the query table is a framed list of bit words. -/
private abbrev exists_nonadaptive_dpWord_PreparedEnc :=
  encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd (encList encUnary)
      (encProd (encList encUnary)
        (encProd encBits
          (encProd encBits
            (encProd encBits
              (encProd (encList encBits) encBits))))))

/-- Extract the sampled seed, query schedule and reply list for the direct-product decoder. -/
private def exists_nonadaptive_dpWord_prepare
    (n t m s : ℕ → ℕ) (βP βI : ℕ × ℕ → ℕ)
    (sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ)
    (p : exists_nonadaptive_dpWord_Input × List Bool) :
    exists_nonadaptive_dpWord_Prepared :=
  let input := p.1
  let ℓ := input.1
  let e := Cslib.Encoding.undelimit input.2.2
  ((n ℓ, (t ℓ, m ℓ)),
    (sampleP ((s ℓ, t ℓ), e.take (βP (s ℓ, t ℓ))),
      (sampleI ((m ℓ, t ℓ), (e.drop (βP (s ℓ, t ℓ))).take (βI (m ℓ, t ℓ))),
        ((e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ))).take (t ℓ * n ℓ),
          (e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ),
            (input.2.1,
              (exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI input,
                p.2)))))))

/-- Reconstruct the direct-product seed tables, answer table lookups from the fixed query list,
and run `DirectProduct.dpDecode`. -/
private def exists_nonadaptive_dpWord_tableDecode
    (p : exists_nonadaptive_dpWord_Prepared) : Bool :=
  let n := p.1.1
  let t := p.1.2.1
  let m := p.1.2.2
  let subset := p.2.1
  let positions := p.2.2.1
  let base := p.2.2.2.1
  let fillers := p.2.2.2.2.1
  let x := p.2.2.2.2.2.1
  let queries := p.2.2.2.2.2.2.1
  let answers := p.2.2.2.2.2.2.2
  if ht : 0 < t then
    let P : Finset (Fin t) := Finset.univ.filter fun i => i.val ∈ subset
    let b₀ : Fin t → BitString n := fun i j => base.getD (i.val * n + j.val) false
    let trials : Fin m → DirectProduct.Trial (BitString n) t := fun r =>
      (⟨positions.getD r.val 0 % t, Nat.mod_lt _ ht⟩,
        fun i j => fillers.getD (r.val * (t * n) + i.val * n + j.val) false)
    let C' : (Fin t → BitString n) → Fin t → Bool := fun v i =>
      answers.getD (queries.idxOf (exists_nonadaptive_dpWord_oracleQuery v i)) false
    DirectProduct.dpDecode C' false P b₀ trials (fun j => x.getD j.val false)
  else false

/-- The seed slices and the complete fixed query table are polynomial-time computable, and the
supplied answer word is retained. -/
private theorem exists_nonadaptive_dpWord_prepare_computable
    {n t m s : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hβP : ComputableInPolyTime βP (encProd encUnary encUnary) encUnary)
    (hsampleP : ComputableInPolyTime sampleP (encProd (encProd encUnary encUnary) encBits)
      (encList encUnary))
    (hβI : ComputableInPolyTime βI (encProd encUnary encUnary) encUnary)
    (hsampleI : ComputableInPolyTime sampleI (encProd (encProd encUnary encUnary) encBits)
      (encList encUnary)) :
    ComputableInPolyTime
      (exists_nonadaptive_dpWord_prepare n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits)
      exists_nonadaptive_dpWord_PreparedEnc := by
  let encQueryInput := encProd encUnary (encProd encBits encBits)
  let encInput := encProd encQueryInput encBits
  have hℓ : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool => p.1.1)
      encInput encUnary := by fun_prop
  have hN := hn.comp hℓ
  have hT := ht.comp hℓ
  have hM := hm.comp hℓ
  have hS := hs.comp hℓ
  have hST : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool => (s p.1.1, t p.1.1))
      encInput (encProd encUnary encUnary) := hS.prod hT
  have hMT : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool => (m p.1.1, t p.1.1))
      encInput (encProd encUnary encUnary) := hM.prod hT
  have hPWidth := hβP.comp hST
  have hIWidth := hβI.comp hMT
  have hKey : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        Cslib.Encoding.undelimit p.1.2.2)
      encInput encBits := by fun_prop
  have hPCoins : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        (Cslib.Encoding.undelimit p.1.2.2).take (βP (s p.1.1, t p.1.1)))
      encInput encBits := ComputableInPolyTime.bitsTakeWithInput hKey hPWidth
  have hICoins : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        ((Cslib.Encoding.undelimit p.1.2.2).drop (βP (s p.1.1, t p.1.1))).take
          (βI (m p.1.1, t p.1.1)))
      encInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hKey hPWidth) hIWidth
  have hOffset := hPWidth.unary_add' hIWidth
  have hBaseTail := ComputableInPolyTime.bitsDropWithInput hKey hOffset
  have hBaseWidth := hT.unary_mul' hN
  have hBaseBits : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        ((Cslib.Encoding.undelimit p.1.2.2).drop
          (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1))).take
          (t p.1.1 * n p.1.1))
      encInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput hBaseTail hBaseWidth
  have hFillers : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        (Cslib.Encoding.undelimit p.1.2.2).drop
          (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1) +
            t p.1.1 * n p.1.1))
      encInput encBits :=
    ComputableInPolyTime.bitsDropWithInput hKey (hOffset.unary_add' hBaseWidth)
  have hSampleP : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        sampleP ((s p.1.1, t p.1.1),
          (Cslib.Encoding.undelimit p.1.2.2).take (βP (s p.1.1, t p.1.1))))
      encInput (encList encUnary) := hsampleP.comp (hST.prod hPCoins)
  have hSampleI : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
        sampleI ((m p.1.1, t p.1.1),
          ((Cslib.Encoding.undelimit p.1.2.2).drop (βP (s p.1.1, t p.1.1))).take
            (βI (m p.1.1, t p.1.1))))
      encInput (encList encUnary) := hsampleI.comp (hMT.prod hICoins)
  have hY : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool => p.1.2.1)
      encInput encBits := by fun_prop
  have hAnswers : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool => p.2)
      encInput encBits := by fun_prop
  have hbase := exists_nonadaptive_dpWord_baseQuery_computable
    (sampleP := sampleP) (sampleI := sampleI) hn ht hm hs hβP hβI
  have htrial := exists_nonadaptive_dpWord_trialQuery_computable
    hn ht hm hs hβP hsampleP hβI hsampleI
  have htable := exists_nonadaptive_dpWord_queries_computable_of_queryTable hbase htrial ht hm
  have hQueries : ComputableInPolyTime
      (fun input : exists_nonadaptive_dpWord_Input =>
        exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI input)
      encQueryInput (encList encBits) :=
    htable.of_enc_eq (encD := encList encBits) fun input =>
      congrArg (encList encBits)
        (exists_nonadaptive_dpWord_queryTable_eq_queries input).symm
  have hInput : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Input × List Bool => p.1)
      encInput encQueryInput := by fun_prop
  have hQueriesInput := hQueries.comp hInput
  change ComputableInPolyTime
    (fun p : exists_nonadaptive_dpWord_Input × List Bool =>
      ((n p.1.1, (t p.1.1, m p.1.1)),
        (sampleP ((s p.1.1, t p.1.1),
            (Cslib.Encoding.undelimit p.1.2.2).take (βP (s p.1.1, t p.1.1))),
          (sampleI ((m p.1.1, t p.1.1),
              ((Cslib.Encoding.undelimit p.1.2.2).drop (βP (s p.1.1, t p.1.1))).take
                (βI (m p.1.1, t p.1.1))),
            (((Cslib.Encoding.undelimit p.1.2.2).drop
                (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1))).take
                (t p.1.1 * n p.1.1),
              ((Cslib.Encoding.undelimit p.1.2.2).drop
                  (βP (s p.1.1, t p.1.1) + βI (m p.1.1, t p.1.1) +
                    t p.1.1 * n p.1.1),
                (p.1.2.1,
                  (exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI p.1,
                    p.2))))))))
    encInput exists_nonadaptive_dpWord_PreparedEnc
  exact (hN.prod (hT.prod hM)).prod
    (hSampleP.prod (hSampleI.prod
      (hBaseBits.prod (hFillers.prod
        (hY.prod (hQueriesInput.prod hAnswers))))))

/-- Table lookup of the prepared data: the reply at the first position of the query in the query
list (`false` outside). -/
private def exists_nonadaptive_dpWord_tableDecode_read
    (p : exists_nonadaptive_dpWord_Prepared) (w : List Bool) : Bool :=
  p.2.2.2.2.2.2.2.getD (p.2.2.2.2.2.2.1.idxOf w) false

private def exists_nonadaptive_dpWord_tableDecode_pos
    (p : exists_nonadaptive_dpWord_Prepared) (r : ℕ) : ℕ :=
  p.2.2.1.getD r 0 % p.1.2.1

private def exists_nonadaptive_dpWord_tableDecode_trialWord
    (p : exists_nonadaptive_dpWord_Prepared) (r : ℕ) : List Bool :=
  ((List.range p.1.2.1).map (fun c => (List.range p.1.1).map (fun j =>
    if c = exists_nonadaptive_dpWord_tableDecode_pos p r then
      p.2.2.2.2.2.1.getD j false
    else if c ∈ p.2.1 then p.2.2.2.1.getD (c * p.1.1 + j) false
    else p.2.2.2.2.1.getD (r * (p.1.2.1 * p.1.1) + c * p.1.1 + j) false))).flatten

private def exists_nonadaptive_dpWord_tableDecode_baseWord
    (p : exists_nonadaptive_dpWord_Prepared) : List Bool :=
  ((List.range p.1.2.1).map (fun c => (List.range p.1.1).map (fun j =>
    p.2.2.2.1.getD (c * p.1.1 + j) false))).flatten

private def exists_nonadaptive_dpWord_tableDecode_mask
    (p : exists_nonadaptive_dpWord_Prepared) (i : ℕ) : List Bool :=
  (List.range p.1.2.1).map (fun c => decide (c = i))

private def exists_nonadaptive_dpWord_tableDecode_accept
    (p : exists_nonadaptive_dpWord_Prepared) (r : ℕ) : Bool :=
  decide (exists_nonadaptive_dpWord_tableDecode_pos p r ∉ p.2.1) &&
    (List.range p.1.2.1).all (fun i => decide (i ∉ p.2.1) ||
      (exists_nonadaptive_dpWord_tableDecode_read p
          (exists_nonadaptive_dpWord_tableDecode_trialWord p r ++
            exists_nonadaptive_dpWord_tableDecode_mask p i) ==
        exists_nonadaptive_dpWord_tableDecode_read p
          (exists_nonadaptive_dpWord_tableDecode_baseWord p ++
            exists_nonadaptive_dpWord_tableDecode_mask p i)))

private def exists_nonadaptive_dpWord_tableDecode_value
    (p : exists_nonadaptive_dpWord_Prepared) (r : ℕ) : Bool :=
  exists_nonadaptive_dpWord_tableDecode_read p
    (exists_nonadaptive_dpWord_tableDecode_trialWord p r ++
      exists_nonadaptive_dpWord_tableDecode_mask p
        (exists_nonadaptive_dpWord_tableDecode_pos p r))

private def exists_nonadaptive_dpWord_tableDecode_program
    (p : exists_nonadaptive_dpWord_Prepared) : Bool :=
  if 0 < p.1.2.1 then
    ((List.range p.1.2.2).map
      (exists_nonadaptive_dpWord_tableDecode_value p)).getD
      (((List.range p.1.2.2).map
        (exists_nonadaptive_dpWord_tableDecode_accept p)).idxOf true) false
  else false

private theorem exists_nonadaptive_dpWord_getD_find_eq_getD_idxOf
    {T V : Type} (acc : T → Bool) (g : T → V) (d : V) :
    ∀ {m : ℕ} (v : Fin m → T) (acc' : ℕ → Bool) (val : ℕ → V),
      (∀ r : Fin m, acc (v r) = acc' r) → (∀ r : Fin m, g (v r) = val r) →
      (((List.ofFn v).find? acc).map g).getD d =
        ((List.range m).map val).getD (((List.range m).map acc').idxOf true) d := by
  intro m
  induction m with
  | zero => intro v acc' val _ _; simp
  | succ m ih =>
    intro v acc' val h1 h2
    have ih' := ih (fun i => v i.succ) (fun r => acc' (r + 1)) (fun r => val (r + 1))
      (fun r => h1 r.succ) (fun r => h2 r.succ)
    have e1 : acc (v 0) = acc' 0 := h1 0
    have e2 : g (v 0) = val 0 := h2 0
    rw [List.ofFn_succ, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.find?_cons, List.idxOf_cons]
    cases hb : acc' 0
    · have hb' : acc (v 0) = false := by rw [e1, hb]
      simp only [hb', Function.comp_def] at ih' ⊢
      simpa [hb] using ih'
    · have hb' : acc (v 0) = true := by rw [e1, hb]
      simp [hb', e2]

private theorem exists_nonadaptive_dpWord_tableDecode_baseWord_eq
    {n t : ℕ} (base : List Bool) (i : ℕ) (hi : i < t) :
    @exists_nonadaptive_dpWord_oracleQuery n t
      (fun c j => base.getD (c.val * n + j.val) false) ⟨i, hi⟩ =
    ((List.range t).map (fun c => (List.range n).map
      (fun j => base.getD (c * n + j) false))).flatten ++
      (List.range t).map (fun c => decide (c = i)) := by
  unfold exists_nonadaptive_dpWord_oracleQuery
  rw [BitString.ofFn_blocksEquiv_symm]
  simp only [List.map_range_eq_ofFn]
  simp [Fin.ext_iff]

private theorem exists_nonadaptive_dpWord_tableDecode_trialWord_eq
    {n t : ℕ} (ht : 0 < t) (subset positions : List ℕ) (base fillers y : List Bool)
    (r i : ℕ) (hi : i < t) :
    @exists_nonadaptive_dpWord_oracleQuery n t
      (DirectProduct.trialTuple
        (Finset.univ.filter (fun c : Fin t => c.val ∈ subset))
        (fun c j => base.getD (c.val * n + j.val) false)
        (fun j => y.getD j.val false)
        (⟨⟨positions.getD r 0 % t, Nat.mod_lt _ ht⟩,
          fun c j => fillers.getD (r * (t * n) + c.val * n + j.val) false⟩))
      ⟨i, hi⟩ =
    (List.flatten ((List.range t).map (fun c =>
      (List.range n).map (fun j =>
        if c = positions.getD r 0 % t then y.getD j false
        else if c ∈ subset then base.getD (c * n + j) false
        else fillers.getD (r * (t * n) + c * n + j) false))) ++
      (List.range t).map (fun c => decide (c = i))) := by
  rw [exists_nonadaptive_dpWord_oracleQuery_trialTuple_flatten ht subset positions
    base fillers y r i hi]
  simp only [List.map_range_eq_ofFn]

private theorem exists_nonadaptive_dpWord_tableDecode_eq_dpDecode
    (p : exists_nonadaptive_dpWord_Prepared) :
    exists_nonadaptive_dpWord_tableDecode p =
      exists_nonadaptive_dpWord_tableDecode_program p := by
  by_cases ht : 0 < p.1.2.1
  · have hF1 : ∀ (r : Fin p.1.2.2) (i : Fin p.1.2.1),
        exists_nonadaptive_dpWord_oracleQuery
          (DirectProduct.trialTuple
            (Finset.univ.filter fun c : Fin p.1.2.1 => c.val ∈ p.2.1)
            (fun (c : Fin p.1.2.1) (j : Fin p.1.1) => p.2.2.2.1.getD (c.val * p.1.1 + j.val) false)
            (fun j => p.2.2.2.2.2.1.getD j.val false)
            ((⟨p.2.2.1.getD r.val 0 % p.1.2.1, Nat.mod_lt _ ht⟩ : Fin p.1.2.1),
              fun (c : Fin p.1.2.1) (j : Fin p.1.1) =>
                p.2.2.2.2.1.getD (r.val * (p.1.2.1 * p.1.1) + c.val * p.1.1 + j.val) false)) i =
        exists_nonadaptive_dpWord_tableDecode_trialWord p r.val ++
          exists_nonadaptive_dpWord_tableDecode_mask p i.val := by
      intro r i
      exact exists_nonadaptive_dpWord_tableDecode_trialWord_eq ht
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 r.val i.val i.isLt
    have hF2 : ∀ i : Fin p.1.2.1,
        exists_nonadaptive_dpWord_oracleQuery
          (fun (c : Fin p.1.2.1) (j : Fin p.1.1) => p.2.2.2.1.getD (c.val * p.1.1 + j.val) false)
          i =
        exists_nonadaptive_dpWord_tableDecode_baseWord p ++
          exists_nonadaptive_dpWord_tableDecode_mask p i.val := by
      intro i
      exact exists_nonadaptive_dpWord_tableDecode_baseWord_eq
        p.2.2.2.1 i.val i.isLt
    unfold exists_nonadaptive_dpWord_tableDecode
      exists_nonadaptive_dpWord_tableDecode_program
    simp only [dite_eq_left ht, ite_eq_left ht]
    unfold DirectProduct.dpDecode Cslib.Probability.firstAccepted
    refine (exists_nonadaptive_dpWord_getD_find_eq_getD_idxOf _ _ _ _
      (exists_nonadaptive_dpWord_tableDecode_accept p)
      (exists_nonadaptive_dpWord_tableDecode_value p) ?_ ?_)
    · intro r
      rw [Bool.eq_iff_iff]
      simp only [DirectProduct.accepts, hF1, hF2,
        exists_nonadaptive_dpWord_tableDecode_accept,
        exists_nonadaptive_dpWord_tableDecode_read,
        exists_nonadaptive_dpWord_tableDecode_pos,
        decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa using h1, fun x hx => ?_⟩
        by_cases hs : x ∈ p.2.1
        · exact Or.inr (h2 ⟨x, hx⟩ hs)
        · exact Or.inl hs
      · rintro ⟨h1, h2⟩
        refine ⟨by simpa using h1, fun i hi => ?_⟩
        rcases h2 i.val i.isLt with h | h
        · exact absurd hi h
        · exact h
    · intro r
      simp only [hF1,
        exists_nonadaptive_dpWord_tableDecode_value,
        exists_nonadaptive_dpWord_tableDecode_read,
        exists_nonadaptive_dpWord_tableDecode_pos]
  · simp [exists_nonadaptive_dpWord_tableDecode,
      exists_nonadaptive_dpWord_tableDecode_program, ht]

/-- The explicit list program
(`..._read` the table lookup `answers.getD (queries.idxOf w) false`, `..._trialWord` and
`..._baseWord` the flattened tuple words, `..._mask` the indicator word of a position,
`..._accept` the acceptance test of trial `r`, `..._value` the reply at its free position, and
`..._program` the first accepted trial's value, `false` if none or `t = 0`) is computable in
polynomial time from the product encoding of the prepared data.  Proof: `n`, `t`, `m` are unary
and the data are projections; the words are `List.range`/`List.map`/`List.flatten`/`getD`
closures, `read` is `idxOf` + `getD`, `accept` is `List.all` over `range t` and the program is
`idxOf true` over `(range m).map accept` followed by `getD` over `(range m).map value`. -/
private theorem exists_nonadaptive_dpWord_tableDecode_program_computable :
    ComputableInPolyTime exists_nonadaptive_dpWord_tableDecode_program
      exists_nonadaptive_dpWord_PreparedEnc encBool := by
  classical
  have hT : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Prepared => p.1.2.1)
      exists_nonadaptive_dpWord_PreparedEnc encUnary := by fun_prop
  have hM : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Prepared => p.1.2.2)
      exists_nonadaptive_dpWord_PreparedEnc encUnary := by fun_prop
  have hRead : ComputableInPolyTime
      (fun q : exists_nonadaptive_dpWord_Prepared × List Bool =>
        exists_nonadaptive_dpWord_tableDecode_read q.1 q.2)
      (encProd exists_nonadaptive_dpWord_PreparedEnc encBits) encBool := by
    have hqueries : ComputableInPolyTime
        (fun q : exists_nonadaptive_dpWord_Prepared × List Bool =>
          q.1.2.2.2.2.2.2.1)
        (encProd exists_nonadaptive_dpWord_PreparedEnc encBits)
        (encList encBits) := by fun_prop
    have hanswers : ComputableInPolyTime
        (fun q : exists_nonadaptive_dpWord_Prepared × List Bool =>
          q.1.2.2.2.2.2.2.2)
        (encProd exists_nonadaptive_dpWord_PreparedEnc encBits) encBits := by
      fun_prop
    have hquery : ComputableInPolyTime
        (fun q : exists_nonadaptive_dpWord_Prepared × List Bool => q.2)
        (encProd exists_nonadaptive_dpWord_PreparedEnc encBits) encBits := by
      fun_prop
    have hindexFromDecEq := ComputableInPolyTime.idxOfWithInput hqueries hquery
    have hbeq : (List.instBEq : BEq (List Bool)) =
        @instBEqOfDecidableEq (List Bool) (inferInstance : DecidableEq (List Bool)) := by
      congrm BEq.mk ?_
      funext l₁ l₂
      change (l₁ == l₂) = _
      rw [Bool.eq_iff_iff, @beq_iff_eq _ _, decide_eq_true_iff]
    have hindex : ComputableInPolyTime
        (fun q : exists_nonadaptive_dpWord_Prepared × List Bool =>
          (q.1.2.2.2.2.2.2.1.idxOf q.2))
        (encProd exists_nonadaptive_dpWord_PreparedEnc encBits) encUnary := by
      rw [hbeq]
      exact hindexFromDecEq
    exact ComputableInPolyTime.bitsGetDWithInput hanswers hindex false
  have hPrep := ComputableInPolyTime.fst
    exists_nonadaptive_dpWord_PreparedEnc encUnary
  have hIdx := ComputableInPolyTime.snd
    exists_nonadaptive_dpWord_PreparedEnc encUnary
  -- the words, as functions of a prepared datum and a trial index
  have hTrialRows : ComputableInPolyTime
      (fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
        (List.range q.1.1.2.1).map (fun c => (List.range q.1.1.1).map (fun j =>
          if c = q.1.2.2.1.getD q.2 0 % q.1.1.2.1 then q.1.2.2.2.2.2.1.getD j false
          else if c ∈ q.1.2.1 then q.1.2.2.2.1.getD (c * q.1.1.1 + j) false
          else q.1.2.2.2.2.1.getD (q.2 * (q.1.1.2.1 * q.1.1.1) + c * q.1.1.1 + j) false)))
      (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary)
      (encList (encList encBool)) := by
    fun_prop
  have hTrialWord : ComputableInPolyTime
      (fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
        exists_nonadaptive_dpWord_tableDecode_trialWord q.1 q.2)
      (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary) encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      ((ComputableInPolyTime.flatten encBool).comp hTrialRows)
  have hBaseRows : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Prepared =>
        (List.range p.1.2.1).map (fun c => (List.range p.1.1).map (fun j =>
          p.2.2.2.1.getD (c * p.1.1 + j) false)))
      exists_nonadaptive_dpWord_PreparedEnc (encList (encList encBool)) := by
    fun_prop
  have hBaseWord : ComputableInPolyTime
      exists_nonadaptive_dpWord_tableDecode_baseWord
      exists_nonadaptive_dpWord_PreparedEnc encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      ((ComputableInPolyTime.flatten encBool).comp hBaseRows)
  have hMask : ∀ {γ : Type} {encG : γ ↪ List Bool} {tt idx : γ → ℕ},
      ComputableInPolyTime tt encG encUnary → ComputableInPolyTime idx encG encUnary →
      ComputableInPolyTime
        (fun x => (List.range (tt x)).map (fun c => decide (c = idx x))) encG encBits := by
    intro γ encG tt idx htt hidx
    have hlist := ComputableInPolyTime.range.comp htt
    have hbit : ComputableInPolyTime (fun z : γ × ℕ => decide (z.2 = idx z.1))
        (encProd encG encUnary) encBool := by
      fun_prop
    exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput (f := fun x c => decide (c = idx x)) hlist hbit)
  have hSub : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Prepared => p.2.1)
      exists_nonadaptive_dpWord_PreparedEnc (encList encUnary) := by fun_prop
  have hPosFn : ComputableInPolyTime
      (fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
        q.1.2.2.1.getD q.2 0 % q.1.1.2.1)
      (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary) encUnary := by
    fun_prop
  have hAcceptTest : ComputableInPolyTime
      (fun z : (exists_nonadaptive_dpWord_Prepared × ℕ) × ℕ =>
        decide (z.2 ∉ z.1.1.2.1) ||
          (exists_nonadaptive_dpWord_tableDecode_read z.1.1
              (exists_nonadaptive_dpWord_tableDecode_trialWord z.1.1 z.1.2 ++
                exists_nonadaptive_dpWord_tableDecode_mask z.1.1 z.2) ==
            exists_nonadaptive_dpWord_tableDecode_read z.1.1
              (exists_nonadaptive_dpWord_tableDecode_baseWord z.1.1 ++
                exists_nonadaptive_dpWord_tableDecode_mask z.1.1 z.2)))
      (encProd (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary)
        encUnary) encBool := by
    have hP : ComputableInPolyTime
        (fun z : (exists_nonadaptive_dpWord_Prepared × ℕ) × ℕ => z.1.1)
        (encProd (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary)
          encUnary) exists_nonadaptive_dpWord_PreparedEnc :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hTW := hTrialWord.comp (ComputableInPolyTime.fst
      (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary) encUnary)
    have hBW := hBaseWord.comp hP
    have hMk : ComputableInPolyTime
        (fun z : (exists_nonadaptive_dpWord_Prepared × ℕ) × ℕ =>
          exists_nonadaptive_dpWord_tableDecode_mask z.1.1 z.2)
        (encProd (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary)
          encUnary) encBits :=
      hMask (tt := fun z : (exists_nonadaptive_dpWord_Prepared × ℕ) × ℕ =>
          z.1.1.1.2.1)
        (idx := fun z : (exists_nonadaptive_dpWord_Prepared × ℕ) × ℕ => z.2)
        (hT.comp hP)
        (ComputableInPolyTime.snd _ _)
    have hMem : ComputableInPolyTime
        (fun z : (exists_nonadaptive_dpWord_Prepared × ℕ) × ℕ =>
          decide (z.2 ∈ z.1.1.2.1))
        (encProd (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary)
          encUnary) encBool :=
      ComputableInPolyTime.decide_mem (hSub.comp hP) (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.decide_not hMem)
      (ComputableInPolyTime.beq
        (hRead.comp (hP.prod (ComputableInPolyTime.bitsAppend hTW hMk)))
        (hRead.comp (hP.prod (ComputableInPolyTime.bitsAppend hBW hMk))))
  have hAccept : ComputableInPolyTime
      (fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
        exists_nonadaptive_dpWord_tableDecode_accept q.1 q.2)
      (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary) encBool := by
    have hAll := ComputableInPolyTime.allWithInput
      (list := fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
        List.range q.1.1.2.1)
      (test := fun q i => decide (i ∉ q.1.2.1) ||
        (exists_nonadaptive_dpWord_tableDecode_read q.1
            (exists_nonadaptive_dpWord_tableDecode_trialWord q.1 q.2 ++
              exists_nonadaptive_dpWord_tableDecode_mask q.1 i) ==
          exists_nonadaptive_dpWord_tableDecode_read q.1
            (exists_nonadaptive_dpWord_tableDecode_baseWord q.1 ++
              exists_nonadaptive_dpWord_tableDecode_mask q.1 i)))
      (ComputableInPolyTime.range.comp (hT.comp hPrep)) hAcceptTest
    have hFirst : ComputableInPolyTime
        (fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
          decide (q.1.2.2.1.getD q.2 0 % q.1.1.2.1 ∉ q.1.2.1))
        (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary) encBool :=
      ComputableInPolyTime.decide_not
        (ComputableInPolyTime.decide_mem (hSub.comp hPrep) hPosFn)
    exact ComputableInPolyTime.bool_and' hFirst hAll
  have hValue : ComputableInPolyTime
      (fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
        exists_nonadaptive_dpWord_tableDecode_value q.1 q.2)
      (encProd exists_nonadaptive_dpWord_PreparedEnc encUnary) encBool :=
    hRead.comp (hPrep.prod (ComputableInPolyTime.bitsAppend hTrialWord
      (hMask (tt := fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
          q.1.1.2.1)
        (idx := fun q : exists_nonadaptive_dpWord_Prepared × ℕ =>
          q.1.2.2.1.getD q.2 0 % q.1.1.2.1)
        (hT.comp hPrep) hPosFn)))
  have hRange : ComputableInPolyTime
      (fun p : exists_nonadaptive_dpWord_Prepared => List.range p.1.2.2)
      exists_nonadaptive_dpWord_PreparedEnc (encList encUnary) :=
    ComputableInPolyTime.range.comp hM
  have hAccList := ComputableInPolyTime.mapWithInput
    (f := fun p r => exists_nonadaptive_dpWord_tableDecode_accept p r)
    hRange hAccept
  have hValList := ComputableInPolyTime.mapWithInput
    (f := fun p r => exists_nonadaptive_dpWord_tableDecode_value p r)
    hRange hValue
  have hFirstIdx := ComputableInPolyTime.idxOfWithInput hAccList
    (ComputableInPolyTime.const true)
  have hValBits := (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hValList
  have hGet := ComputableInPolyTime.bitsGetDWithInput hValBits hFirstIdx false
  have hFull := ((ComputableInPolyTime.const 0).unary_lt' hT).ite' hGet
    (ComputableInPolyTime.const false)
  refine hFull.of_enc_eq fun p => ?_
  unfold exists_nonadaptive_dpWord_tableDecode_program
  by_cases h : 0 < p.1.2.1
  · simp [h]
  · simp [h]

/-- Searching the prepared query table to evaluate the pure direct-product decoder on its
explicit seed tables is polynomial time. -/
private theorem exists_nonadaptive_dpWord_tableDecode_computable :
    ComputableInPolyTime exists_nonadaptive_dpWord_tableDecode
      exists_nonadaptive_dpWord_PreparedEnc encBool := by
  have h := exists_nonadaptive_dpWord_tableDecode_program_computable
  have heq : exists_nonadaptive_dpWord_tableDecode =
      exists_nonadaptive_dpWord_tableDecode_program :=
    funext exists_nonadaptive_dpWord_tableDecode_eq_dpDecode
  rw [heq]
  exact h

/-- The answer combiner searches the queried table for the values of the base and trial
tuples, then runs the pure direct-product decoder. -/
private theorem exists_nonadaptive_dpWord_combine_computable
    {n t m s : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hβP : ComputableInPolyTime βP (encProd encUnary encUnary) encUnary)
    (hsampleP : ComputableInPolyTime sampleP (encProd (encProd encUnary encUnary) encBits)
      (encList encUnary))
    (hβI : ComputableInPolyTime βI (encProd encUnary encUnary) encUnary)
    (hsampleI : ComputableInPolyTime sampleI (encProd (encProd encUnary encUnary) encBits)
      (encList encUnary)) :
    ComputableInPolyTime
      (exists_nonadaptive_dpWord_combine n t m s βP βI sampleP sampleI)
      (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBool := by
  classical
  have hp := exists_nonadaptive_dpWord_prepare_computable hn ht hm hs hβP hsampleP
    hβI hsampleI
  have hd := exists_nonadaptive_dpWord_tableDecode_computable
  have h := hd.comp hp
  convert h using 1
  funext p
  rcases p with ⟨input, answers⟩
  by_cases ht₀ : 0 < t input.1
  · simp [exists_nonadaptive_dpWord_prepare,
      exists_nonadaptive_dpWord_tableDecode,
      exists_nonadaptive_dpWord_combine, exists_nonadaptive_dpWord_seed, dpSeed, ht₀]
    rfl
  · simp [exists_nonadaptive_dpWord_prepare,
      exists_nonadaptive_dpWord_tableDecode,
      exists_nonadaptive_dpWord_combine, ht₀]

open Classical in
private theorem exists_nonadaptive_dpWord_truthTableAnswers_getD
    {α γ : Type*} [BEq γ] [EquivBEq γ]
    (D : Set γ) (q : α × ℕ → γ) (N : α → ℕ) (a : α) (Q : List γ) (x : γ)
    (hx : x ∈ Q) (hQ : Q.length ≤ N a) (hquery : q (a, Q.idxOf x) = x) :
    (truthTableAnswers (q ⁻¹' D) N a).getD (Q.idxOf x) false = decide (x ∈ D) := by
  have hi : Q.idxOf x < N a := (List.idxOf_lt_length_of_mem hx).trans_le hQ
  change (List.ofFn (fun i : Fin (N a) => decide ((a, i.val) ∈ q ⁻¹' D))).getD
    (Q.idxOf x) false = _
  rw [List.getD_ofFn_of_lt _ hi]
  simp [Set.mem_preimage, hquery]

private theorem exists_nonadaptive_dpWord_dpDecode_congr
    {n t m : ℕ} (C₁ C₂ : (Fin t → BitString n) → Fin t → Bool)
    (P : Finset (Fin t)) (b₀ : Fin t → BitString n)
    (v : Fin m → DirectProduct.Trial (BitString n) t) (x : BitString n)
    (hbase : ∀ i, C₁ b₀ i = C₂ b₀ i)
    (htrial : ∀ r i,
      C₁ (DirectProduct.trialTuple P b₀ x (v r)) i =
        C₂ (DirectProduct.trialTuple P b₀ x (v r)) i) :
    DirectProduct.dpDecode C₁ false P b₀ v x = DirectProduct.dpDecode C₂ false P b₀ v x := by
  have hacc : ∀ a ∈ List.ofFn v,
      DirectProduct.accepts C₁ P b₀ x a = DirectProduct.accepts C₂ P b₀ x a := by
    intro a ha
    obtain ⟨r, hr⟩ := List.mem_ofFn.mp ha
    subst a
    simp [Cslib.Circuits.Boolean.DirectProduct.accepts, hbase, htrial]
  have hfirst : Cslib.Probability.firstAccepted (DirectProduct.accepts C₁ P b₀ x) v =
      Cslib.Probability.firstAccepted (DirectProduct.accepts C₂ P b₀ x) v := by
    unfold Cslib.Probability.firstAccepted
    exact List.find?_congr rfl hacc
  unfold Cslib.Circuits.Boolean.DirectProduct.dpDecode
  rw [hfirst]
  cases h : Cslib.Probability.firstAccepted (DirectProduct.accepts C₂ P b₀ x) v with
  | none => rfl
  | some a =>
    obtain ⟨_, r, rfl⟩ := Cslib.Probability.firstAccepted_eq_some h
    simp only [Option.map_some, Option.getD_some]
    exact htrial r (v r).1

/-- The scheduled answers agree with `productRead` on the base tuple and every trial tuple, so
the combiner returns exactly `dpWord`. -/
private theorem exists_nonadaptive_dpWord_combine_eq_dpWord
    {n t m s : ℕ → ℕ}
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool) :
    exists_nonadaptive_dpWord_combine n t m s βP βI sampleP sampleI
      ((ℓ, y, encProd encBits encBits (e, a)),
        truthTableAnswers
          (exists_nonadaptive_dpWord_query n t m s βP βI sampleP sampleI ⁻¹' D)
          (exists_nonadaptive_dpWord_count t m) (ℓ, y, encProd encBits encBits (e, a))) =
      dpWord D (n ℓ) (t ℓ) (m ℓ)
        (sampleP ((s ℓ, t ℓ), e.take (βP (s ℓ, t ℓ))))
        (sampleI ((m ℓ, t ℓ), (e.drop (βP (s ℓ, t ℓ))).take (βI (m ℓ, t ℓ))))
        ((e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ))).take (t ℓ * n ℓ))
        (e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ)) y := by
  by_cases ht : 0 < t ℓ
  · let input : exists_nonadaptive_dpWord_Input :=
      (ℓ, y, encProd encBits encBits (e, a))
    classical
    let queries := exists_nonadaptive_dpWord_queries n t m s βP βI sampleP sampleI input
    let count := exists_nonadaptive_dpWord_count t m input
    let answers := truthTableAnswers
      (exists_nonadaptive_dpWord_query n t m s βP βI sampleP sampleI ⁻¹' D)
      (exists_nonadaptive_dpWord_count t m) input
    let seed := exists_nonadaptive_dpWord_seed (n ℓ) (t ℓ) (m ℓ) (s ℓ)
      βP βI sampleP sampleI input ht
    let x : BitString (n ℓ) := fun j => y.getD j.val false
    let C' : (Fin (t ℓ) → BitString (n ℓ)) → Fin (t ℓ) → Bool := fun v i =>
      answers.getD (queries.idxOf (exists_nonadaptive_dpWord_oracleQuery v i)) false
    have hseed : seed = dpSeed (n ℓ) (t ℓ) (m ℓ) ht
        (sampleP ((s ℓ, t ℓ), e.take (βP (s ℓ, t ℓ))))
        (sampleI ((m ℓ, t ℓ), (e.drop (βP (s ℓ, t ℓ))).take (βI (m ℓ, t ℓ))))
        ((e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ))).take (t ℓ * n ℓ))
        (e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ)) := by
      simp [seed, exists_nonadaptive_dpWord_seed, input]
    have hinput : 0 < t input.1 := by simpa [input] using ht
    have hqueriesLength : queries.length = count := by
      simp only [queries, exists_nonadaptive_dpWord_queries, dite_eq_left hinput,
        List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn,
        List.sum_ofFn]
      simp [count, exists_nonadaptive_dpWord_count, input]
    have hbaseMem (i : Fin (t ℓ)) :
        exists_nonadaptive_dpWord_oracleQuery seed.2.1 i ∈ queries := by
      simp only [queries, exists_nonadaptive_dpWord_queries, dite_eq_left hinput,
        List.mem_append]
      exact Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have htrialMem (r : Fin (m ℓ)) (i : Fin (t ℓ)) :
        exists_nonadaptive_dpWord_oracleQuery
          (DirectProduct.trialTuple seed.1 seed.2.1 x (seed.2.2 r)) i ∈ queries := by
      simp only [queries, exists_nonadaptive_dpWord_queries, dite_eq_left hinput,
        List.mem_append]
      apply Or.inr
      apply List.mem_flatten.mpr
      refine ⟨List.ofFn (fun j : Fin (t ℓ) =>
        exists_nonadaptive_dpWord_oracleQuery
          (DirectProduct.trialTuple seed.1 seed.2.1 x (seed.2.2 r)) j), ?_, ?_⟩
      · exact List.mem_ofFn.mpr ⟨r, rfl⟩
      · exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hC (v : Fin (t ℓ) → BitString (n ℓ)) (i : Fin (t ℓ))
        (hmem : exists_nonadaptive_dpWord_oracleQuery v i ∈ queries) :
        C' v i = productRead D v i := by
      have hanswer := exists_nonadaptive_dpWord_truthTableAnswers_getD D
        (exists_nonadaptive_dpWord_query n t m s βP βI sampleP sampleI)
        (exists_nonadaptive_dpWord_count t m) input queries
        (exists_nonadaptive_dpWord_oracleQuery v i) hmem
        (by simpa [count] using hqueriesLength.le)
        (by
          simp only [exists_nonadaptive_dpWord_query, queries,
            List.getD_eq_getElem?_getD, List.getElem?_idxOf hmem, Option.getD_some])
      change answers.getD (queries.idxOf (exists_nonadaptive_dpWord_oracleQuery v i)) false =
        decide (exists_nonadaptive_dpWord_oracleQuery v i ∈ D)
      exact hanswer
    have hbase (i : Fin (t ℓ)) : C' seed.2.1 i = productRead D seed.2.1 i :=
      hC seed.2.1 i (hbaseMem i)
    have htrial (r : Fin (m ℓ)) (i : Fin (t ℓ)) :
        C' (DirectProduct.trialTuple seed.1 seed.2.1 x (seed.2.2 r)) i =
          productRead D (DirectProduct.trialTuple seed.1 seed.2.1 x (seed.2.2 r)) i :=
      hC _ _ (htrialMem r i)
    have hdecode := exists_nonadaptive_dpWord_dpDecode_congr
      C' (productRead D) seed.1 seed.2.1 seed.2.2 x hbase htrial
    calc
      exists_nonadaptive_dpWord_combine n t m s βP βI sampleP sampleI
          (input, truthTableAnswers
            (exists_nonadaptive_dpWord_query n t m s βP βI sampleP sampleI ⁻¹' D)
            (exists_nonadaptive_dpWord_count t m) input) =
          DirectProduct.dpDecode C' false seed.1 seed.2.1 seed.2.2 x := by
        simp only [exists_nonadaptive_dpWord_combine, input, dite_eq_left ht]
        rfl
      _ = DirectProduct.dpDecode (productRead D) false seed.1 seed.2.1 seed.2.2 x := hdecode
      _ = dpWord D (n ℓ) (t ℓ) (m ℓ)
          (sampleP ((s ℓ, t ℓ), e.take (βP (s ℓ, t ℓ))))
          (sampleI ((m ℓ, t ℓ), (e.drop (βP (s ℓ, t ℓ))).take (βI (m ℓ, t ℓ))))
          ((e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ))).take (t ℓ * n ℓ))
          (e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ)) y := by
        simp [dpWord, ht, hseed, x]
  · simp [exists_nonadaptive_dpWord_combine, dpWord, ht]

/-- The direct product step is a nonadaptive procedure: for `n ℓ`, `t ℓ`, `m ℓ` and `s ℓ`
computable in polynomial time in unary and two samplers computable in polynomial time, one
procedure computes `dpWord` on `(ℓ, (y, key))` for every key made of a word `e` and any advice
word, where the subset is sampled from the first `βP (s ℓ, t ℓ)` bits of `e`, the trial positions
from the next `βI (m ℓ, t ℓ)` bits, the base tuple is read from the next `t ℓ * n ℓ` bits and the
fillers from the rest. The base tuple and all trial tuples are queried at every position in
advance. -/
theorem exists_nonadaptive_dpWord {n t m s : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary)
    {βP βI : ℕ × ℕ → ℕ} {sampleP sampleI : (ℕ × ℕ) × List Bool → List ℕ}
    (hβP : ComputableInPolyTime βP (encProd encUnary encUnary) encUnary)
    (hsampleP : ComputableInPolyTime sampleP encSamplerInput (encList encUnary))
    (hβI : ComputableInPolyTime βI (encProd encUnary encUnary) encUnary)
    (hsampleI : ComputableInPolyTime sampleI encSamplerInput (encList encUnary)) :
    ∃ P : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBool,
      ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e a : List Bool),
        P.run D (ℓ, y, encProd encBits encBits (e, a)) =
          dpWord D (n ℓ) (t ℓ) (m ℓ) (sampleP ((s ℓ, t ℓ), e.take (βP (s ℓ, t ℓ))))
            (sampleI ((m ℓ, t ℓ), (e.drop (βP (s ℓ, t ℓ))).take (βI (m ℓ, t ℓ))))
            ((e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ))).take (t ℓ * n ℓ))
            (e.drop (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ)) y := by
  let count := exists_nonadaptive_dpWord_count t m
  let query := exists_nonadaptive_dpWord_query n t m s βP βI sampleP sampleI
  let combine := exists_nonadaptive_dpWord_combine n t m s βP βI sampleP sampleI
  refine ⟨⟨count, query, combine,
    exists_nonadaptive_dpWord_count_computable ht hm,
    exists_nonadaptive_dpWord_queries_computable hn ht hm hs hβP hsampleP hβI hsampleI,
    exists_nonadaptive_dpWord_combine_computable hn ht hm hs hβP hsampleP hβI hsampleI⟩, ?_⟩
  intro D ℓ y e a
  exact exists_nonadaptive_dpWord_combine_eq_dpWord D ℓ y e a

open Classical in
/-- Counting form of the direct product decoder of the library. If `D` computes the direct
product of `h` on a `1 / d` fraction of the tuples, `2 s ≤ t`, `s ≥ 64 a log (512 a d²)` and
`m ≥ 16 d log (8 a)`, then for at least a `1 / (8 d)` fraction of the seeds with an `s`-subset,
the decoded language differs from `h` on at most a `1 / a` fraction of the inputs. -/
theorem card_filter_dpDecode_good (D : Set (List Bool)) {n t m s d a : ℕ}
    (h : BooleanFunction n) (hd : 0 < d) (ha : 0 < a) (hst : 2 * s ≤ t)
    (hs : 64 * (a : ℝ) * Real.log (512 * a * (d : ℝ) ^ 2) ≤ s)
    (hm : 16 * (d : ℝ) * Real.log (8 * (a : ℝ)) ≤ m) (hD : ComputesProductOn D h t d) :
    1 / (8 * (d : ℝ)) * ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ) ≤
      (((Finset.univ.powersetCard s ×ˢ Finset.univ).filter fun
          ((S, v, trials) : Finset (Fin t) × (Fin t → BitString n) ×
            (Fin m → DirectProduct.Trial (BitString n) t)) =>
        ComputesUpTo {y | DirectProduct.dpDecode (productRead D) false S v trials
          (fun j => y.getD j.val false) = true} h a).card : ℝ) := by
  classical
  let C' : (Fin t → BitString n) → Fin t → Bool := productRead D
  have hagree :
      (DirectProduct.agreeing C' h).card =
        (Finset.univ.filter fun τ : BitString (t * n) =>
          ∀ i : Fin t,
            (List.ofFn τ ++ List.ofFn (fun j : Fin t => decide (j = i)) ∈ D ↔
              h (BitString.block τ i) = true)).card := by
    refine Finset.card_equiv BitString.blocksEquiv.symm fun y => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      DirectProduct.mem_agreeing]
    change (∀ i : Fin t, productRead D y i = h (y i)) ↔
      (∀ i : Fin t,
        ((List.ofFn (BitString.blocksEquiv.symm y) ++
          List.ofFn (fun j : Fin t => decide (j = i)) ∈ D) ↔
          (h (BitString.block (BitString.blocksEquiv.symm y) i) = true)))
    simp only [productRead]
    constructor
    · intro hy i
      simpa only [decide_eq_true_eq, BitString.block_blocksEquiv_symm] using
        Bool.eq_iff_iff.mp (hy i)
    · intro hy i
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq, BitString.block_blocksEquiv_symm] using hy i
  have hD' : 2 ^ (t * n) ≤ d * (DirectProduct.agreeing C' h).card := by
    simpa only [ComputesProductOn, hagree] using hD
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha.ne')
  have hcardU : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
  have hG : (1 / (d : ℝ)) * (Fintype.card (BitString n) : ℝ) ^ t ≤
      (DirectProduct.agreeing C' h).card := by
    have hDreal : (2 : ℝ) ^ (t * n) ≤
        (d : ℝ) * ((DirectProduct.agreeing C' h).card : ℝ) := by
      exact_mod_cast hD'
    calc
      (1 / (d : ℝ)) * (Fintype.card (BitString n) : ℝ) ^ t =
          ((2 : ℝ) ^ (t * n)) / d := by
            rw [hcardU, ← pow_mul, Nat.mul_comm n t]
            ring
      _ ≤ (DirectProduct.agreeing C' h).card :=
        (div_le_iff₀ hdR).2 (by simpa [mul_comm] using hDreal)
  have hε1 : (1 / (a : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ haR]
    simpa using ha1
  have hδ1 : (1 / (d : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ hdR]
    simpa using hd1
  have hs' : 64 / (1 / (a : ℝ)) *
      Real.log (512 / ((1 / (a : ℝ)) * (1 / (d : ℝ)) ^ 2)) ≤ s := by
    have hcoef : 64 / (1 / (a : ℝ)) = 64 * a := by field_simp
    have harg : 512 / ((1 / (a : ℝ)) * (1 / (d : ℝ)) ^ 2) =
        512 * a * (d : ℝ) ^ 2 := by field_simp
    rw [hcoef, harg]
    exact hs
  have hm' : 16 / (1 / (d : ℝ)) * Real.log (8 / (1 / (a : ℝ))) ≤ m := by
    have hcoef : 16 / (1 / (d : ℝ)) = 16 * d := by field_simp
    have harg : 8 / (1 / (a : ℝ)) = 8 * a := by field_simp
    rw [hcoef, harg]
    exact hm
  have hlib := DirectProduct.card_filter_seed_dpDecode_err_le_ge
    (C' := C') (f := h) (dflt := false) (s := s) (m := m)
    (ε := 1 / (a : ℝ)) (δ := 1 / (d : ℝ))
    (by positivity) (by positivity) hε1 hδ1 hG hst hs' hm'
  have hdecodeGood (P : Finset (Fin t)) (b₀ : Fin t → BitString n)
      (v : Fin m → DirectProduct.Trial (BitString n) t) :
      ComputesUpTo {y | DirectProduct.dpDecode C' false P b₀ v
        (fun j => y.getD j.val false) = true} h a ↔
        ((Finset.univ.filter fun x : BitString n =>
          DirectProduct.dpDecode C' false P b₀ v x ≠ h x).card : ℝ) ≤
          (1 / (a : ℝ)) * Fintype.card (BitString n) := by
    unfold ComputesUpTo
    have hcount :
        (Finset.univ.filter fun u : BitString n =>
          @decide (List.ofFn u ∈ {y | DirectProduct.dpDecode C' false P b₀ v
            (fun j => y.getD j.val false) = true}) (Classical.propDecidable _) ≠ h u).card =
        (Finset.univ.filter fun x : BitString n =>
          DirectProduct.dpDecode C' false P b₀ v x ≠ h x).card := by
      congr 1
      ext u
      simp [C']
    rw [hcount]
    have hnat_real (q : ℕ) :
        (a * q ≤ 2 ^ n) ↔ (a : ℝ) * (q : ℝ) ≤ (2 : ℝ) ^ n := by
      constructor <;> intro hq <;> exact_mod_cast hq
    have halg (q : ℕ) :
        (a : ℝ) * (q : ℝ) ≤ (2 : ℝ) ^ n ↔
          (q : ℝ) ≤ (1 / (a : ℝ)) * Fintype.card (BitString n) := by
      rw [hcardU]
      rw [show (1 / (a : ℝ)) * (2 : ℝ) ^ n = (2 : ℝ) ^ n / a by ring,
        le_div_iff₀ haR]
      constructor <;> intro hq <;> simpa [mul_comm] using hq
    exact (hnat_real _).trans (halg _)
  have hfilters :
      ((Finset.univ.powersetCard s ×ˢ
        (Finset.univ : Finset ((Fin t → BitString n) ×
          (Fin m → DirectProduct.Trial (BitString n) t)))).filter fun x =>
          ComputesUpTo {y | DirectProduct.dpDecode C' false x.1 x.2.1 x.2.2
            (fun j => y.getD j.val false) = true} h a).card =
      ((Finset.univ.powersetCard s ×ˢ
        (Finset.univ : Finset ((Fin t → BitString n) ×
          (Fin m → DirectProduct.Trial (BitString n) t)))).filter fun x =>
          (({u : BitString n |
            DirectProduct.dpDecode C' false x.1 x.2.1 x.2.2 u ≠ h u} :
              Finset (BitString n)).card : ℝ) ≤
            (1 / (a : ℝ)) * Fintype.card (BitString n)).card := by
    congr 1
    apply Finset.filter_congr
    intro x _
    exact hdecodeGood x.1 x.2.1 x.2.2
  have htrial : Fintype.card (DirectProduct.Trial (BitString n) t) =
      t * 2 ^ (t * n) := by
    simp [DirectProduct.Trial, Nat.pow_mul, Nat.mul_comm]
  rw [show 1 / (8 * (d : ℝ)) = (1 / (d : ℝ)) / 8 by ring]
  rw [hfilters.symm] at hlib
  convert hlib using 1
  · simp only [htrial, Nat.cast_mul, Nat.cast_pow]
    rw [hcardU, ← pow_mul, Nat.mul_comm n t]
    ring

open Classical in
/-- The fixed base tuple and all trial filler tuples can be encoded in their respective payload
blocks. -/
private theorem card_filter_dpSeed_fiber_payload_words
    {n t m : ℕ} (base : Fin t → BitString n)
    (trials : Fin m → DirectProduct.Trial (BitString n) t) :
    ∃ baseBits : BitString (t * n), ∃ fillerBits : BitString (m * (t * n)),
      (∀ i : Fin t, ∀ j : Fin n,
        (List.ofFn baseBits).getD (i.val * n + j.val) false = base i j) ∧
      (∀ r : Fin m, ∀ i : Fin t, ∀ j : Fin n,
        (List.ofFn fillerBits).getD (r.val * (t * n) + i.val * n + j.val) false =
          (trials r).2 i j) := by
  refine ⟨BitString.blocksEquiv.symm base,
    BitString.blocksEquiv.symm (fun r => BitString.blocksEquiv.symm (trials r).2), ?_, ?_⟩
  · intro i j
    let q := finProdFinEquiv (i, j)
    have hval : i.val * n + j.val = q.val := by
      simp [q, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    have hidx : i.val * n + j.val < t * n := by simp [hval]
    rw [List.getD_ofFn_of_lt _ hidx false]
    have hq : (⟨i.val * n + j.val, hidx⟩ : Fin (t * n)) = q := Fin.ext hval
    have hqInv : finProdFinEquiv.symm q = (i, j) := by
      change finProdFinEquiv.symm (finProdFinEquiv (i, j)) = _
      exact finProdFinEquiv.left_inv (i, j)
    have hdiv : q.divNat = i := congrArg Prod.fst hqInv
    have hmod : q.modNat = j := congrArg Prod.snd hqInv
    simp [BitString.blocksEquiv, hq, hdiv, hmod]
  · intro r i j
    let q := finProdFinEquiv (r, finProdFinEquiv (i, j))
    have hval : r.val * (t * n) + i.val * n + j.val = q.val := by
      simp [q, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.mul_left_comm,
        Nat.add_comm, Nat.add_assoc]
    have hidx : r.val * (t * n) + i.val * n + j.val < m * (t * n) := by
      simp [hval]
    rw [List.getD_ofFn_of_lt _ hidx false]
    have hq :
        (⟨r.val * (t * n) + i.val * n + j.val, hidx⟩ : Fin (m * (t * n))) = q :=
      Fin.ext hval
    have hqInv : finProdFinEquiv.symm q = (r, finProdFinEquiv (i, j)) := by
      change finProdFinEquiv.symm
        (finProdFinEquiv (r, finProdFinEquiv (i, j))) = _
      exact finProdFinEquiv.left_inv _
    have hr : q.divNat = r := congrArg Prod.fst hqInv
    have hinner : q.modNat = finProdFinEquiv (i, j) := congrArg Prod.snd hqInv
    have hinnerInv : finProdFinEquiv.symm (finProdFinEquiv (i, j)) = (i, j) := by
      exact finProdFinEquiv.left_inv (i, j)
    have hdiv : (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst hinnerInv
    have hmod : (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd hinnerInv
    simp [BitString.blocksEquiv, hq, hr, hinner, hdiv, hmod]

open Classical in
/-- With the base and filler blocks fixed, concatenating any compatible pair of sampler words
gives distinct words in the desired decoder fiber. -/
private theorem card_filter_dpSeed_fiber_prefix_pair_count
    {n t m βP βI : ℕ} (ht : 0 < t)
    {sampleP sampleI : List Bool → List ℕ}
    (S : Finset (Fin t)) (base : Fin t → BitString n)
    (trials : Fin m → DirectProduct.Trial (BitString n) t)
    (baseBits : BitString (t * n)) (fillerBits : BitString (m * (t * n)))
    (hbase : ∀ i : Fin t, ∀ j : Fin n,
      (List.ofFn baseBits).getD (i.val * n + j.val) false = base i j)
    (hfiller : ∀ r : Fin m, ∀ i : Fin t, ∀ j : Fin n,
      (List.ofFn fillerBits).getD (r.val * (t * n) + i.val * n + j.val) false =
        (trials r).2 i j) :
    ((Finset.univ.filter fun r : BitString βP =>
        (sampleP (List.ofFn r)).toFinset = S.image Fin.val).card) *
        ((Finset.univ.filter fun r : BitString βI =>
          sampleI (List.ofFn r) = List.ofFn fun i : Fin m => (trials i).1.val).card) ≤
      (Finset.univ.filter fun e : BitString (βP + βI + t * n + m * (t * n)) =>
        dpSeed n t m ht (sampleP ((List.ofFn e).take βP))
          (sampleI (((List.ofFn e).drop βP).take βI))
          (((List.ofFn e).drop (βP + βI)).take (t * n))
          ((List.ofFn e).drop (βP + βI + t * n)) = (S, base, trials)).card := by
  classical
  let source : Finset (BitString βP × BitString βI) :=
    (Finset.univ.filter fun r : BitString βP =>
      (sampleP (List.ofFn r)).toFinset = S.image Fin.val) ×ˢ
    (Finset.univ.filter fun r : BitString βI =>
      sampleI (List.ofFn r) = List.ofFn fun i : Fin m => (trials i).1.val)
  let target : Finset (BitString (βP + βI + t * n + m * (t * n))) :=
    Finset.univ.filter fun e =>
      dpSeed n t m ht (sampleP ((List.ofFn e).take βP))
        (sampleI (((List.ofFn e).drop βP).take βI))
        (((List.ofFn e).drop (βP + βI)).take (t * n))
        ((List.ofFn e).drop (βP + βI + t * n)) = (S, base, trials)
  let encode (p : BitString βP × BitString βI) :
      BitString (βP + βI + t * n + m * (t * n)) :=
    Cslib.BitString.ofList _
      (List.ofFn p.1 ++ (List.ofFn p.2 ++ (List.ofFn baseBits ++ List.ofFn fillerBits)))
  have hencodeList (p : BitString βP × BitString βI) :
      List.ofFn (encode p) =
        List.ofFn p.1 ++ (List.ofFn p.2 ++ (List.ofFn baseBits ++ List.ofFn fillerBits)) := by
    apply Cslib.BitString.ofFn_ofList
    simp only [List.length_append, List.length_ofFn]
    omega
  have hprefix (p : BitString βP × BitString βI) :
      (List.ofFn (encode p)).take βP = List.ofFn p.1 := by
    rw [hencodeList]
    simp
  have hdropPrefix (p : BitString βP × BitString βI) :
      (List.ofFn (encode p)).drop βP =
        List.ofFn p.2 ++ (List.ofFn baseBits ++ List.ofFn fillerBits) := by
    rw [hencodeList]
    rw [List.drop_append_of_le_length (by simp : βP ≤ (List.ofFn p.1).length)]
    simp
  have hpositionBlock (p : BitString βP × BitString βI) :
      ((List.ofFn (encode p)).drop βP).take βI = List.ofFn p.2 := by
    rw [hdropPrefix]
    simp
  have hdropPayload (p : BitString βP × BitString βI) :
      (List.ofFn (encode p)).drop (βP + βI) =
        List.ofFn baseBits ++ List.ofFn fillerBits := by
    rw [← List.drop_drop, hdropPrefix]
    rw [List.drop_append_of_le_length (by simp : βI ≤ (List.ofFn p.2).length)]
    simp
  have hbaseBlock (p : BitString βP × BitString βI) :
      ((List.ofFn (encode p)).drop (βP + βI)).take (t * n) = List.ofFn baseBits := by
    rw [hdropPayload]
    simp
  have hfillerBlock (p : BitString βP × BitString βI) :
      (List.ofFn (encode p)).drop (βP + βI + t * n) = List.ofFn fillerBits := by
    rw [← List.drop_drop, hdropPayload]
    rw [List.drop_append_of_le_length (by simp : t * n ≤ (List.ofFn baseBits).length)]
    simp
  have hseed (rP : BitString βP) (rI : BitString βI)
      (hP : (sampleP (List.ofFn rP)).toFinset = S.image Fin.val)
      (hI : sampleI (List.ofFn rI) = List.ofFn fun i : Fin m => (trials i).1.val) :
      dpSeed n t m ht (sampleP (List.ofFn rP)) (sampleI (List.ofFn rI))
          (List.ofFn baseBits) (List.ofFn fillerBits) = (S, base, trials) := by
    rw [hI]
    unfold dpSeed
    apply Prod.ext
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hm
        have hm' : i.val ∈ (sampleP (List.ofFn rP)).toFinset := by simpa using hm
        have hmImage : i.val ∈ S.image Fin.val := by rw [← hP]; exact hm'
        rcases Finset.mem_image.mp hmImage with ⟨j, hj, hjval⟩
        exact Fin.val_injective hjval ▸ hj
      · intro hiS
        have hmImage : i.val ∈ S.image Fin.val :=
          Finset.mem_image.mpr ⟨i, hiS, rfl⟩
        have hm' : i.val ∈ (sampleP (List.ofFn rP)).toFinset := by rw [hP]; exact hmImage
        simpa using hm'
    · apply Prod.ext
      · funext i j
        exact hbase i j
      · funext r
        apply Prod.ext
        · apply Fin.ext
          change (List.ofFn fun i : Fin m => (trials i).1.val).getD r.val 0 % t =
            (trials r).1.val
          rw [List.getD_ofFn, Nat.mod_eq_of_lt (trials r).1.isLt]
        · funext i j
          exact hfiller r i j
  have hmaps : ∀ p, p ∈ source → encode p ∈ target := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpP, hpI⟩
    rcases Finset.mem_filter.mp hpP with ⟨_, hpP⟩
    rcases Finset.mem_filter.mp hpI with ⟨_, hpI⟩
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hprefix p, hpositionBlock p, hbaseBlock p, hfillerBlock p] using
      hseed p.1 p.2 hpP hpI
  have hinj : Set.InjOn encode source := by
    intro p hp q hq hpq
    apply Prod.ext
    · apply List.ofFn_injective
      have h := congrArg (fun e => (List.ofFn e).take βP) hpq
      rw [hprefix p, hprefix q] at h
      exact h
    · apply List.ofFn_injective
      have h := congrArg (fun e => ((List.ofFn e).drop βP).take βI) hpq
      rw [hpositionBlock p, hpositionBlock q] at h
      exact h
  have hcard : source.card ≤ target.card :=
    Finset.card_le_card_of_injOn encode hmaps hinj
  simpa [source, target, Finset.card_product] using hcard

open Classical in
/-- Each canonical seed has the product lower bound on its fiber obtained from the two sampler
guarantees. The subset and trial
coordinates contribute factors `3 / 4`; the base word and filler blocks specify their seed
coordinates exactly. -/
private theorem card_filter_dpSeed_fiber_ge {n t m s βP βI : ℕ} (ht : 0 < t)
    {sampleP sampleI : List Bool → List ℕ}
    (hP : ∀ S : Finset ℕ, S ⊆ Finset.range t → S.card = s →
      3 * 2 ^ βP ≤ 4 * t.choose s *
        (Finset.univ.filter fun r : BitString βP => (sampleP (List.ofFn r)).toFinset = S).card)
    (hI : ∀ js : Fin m → Fin t, 3 * 2 ^ βI ≤ 4 * t ^ m *
      (Finset.univ.filter fun r : BitString βI =>
        sampleI (List.ofFn r) = List.ofFn fun i => (js i).val).card)
    (S : Finset (Fin t)) (hS : S.card = s) (base : Fin t → BitString n)
    (trials : Fin m → DirectProduct.Trial (BitString n) t) :
    9 * (2 : ℝ) ^ (βP + βI) ≤
      16 * (t.choose s : ℝ) * (t ^ m : ℕ) *
        ((Finset.univ.filter fun e : BitString (βP + βI + t * n + m * (t * n)) =>
          dpSeed n t m ht (sampleP ((List.ofFn e).take βP))
            (sampleI (((List.ofFn e).drop βP).take βI))
            (((List.ofFn e).drop (βP + βI)).take (t * n))
            ((List.ofFn e).drop (βP + βI + t * n)) = (S, base, trials)).card : ℝ) := by
  classical
  let positions : Fin m → Fin t := fun i => (trials i).1
  let subset : Finset ℕ := S.image Fin.val
  let subsetWords : Finset (BitString βP) :=
    Finset.univ.filter fun r => (sampleP (List.ofFn r)).toFinset = subset
  let positionWords : Finset (BitString βI) :=
    Finset.univ.filter fun r => sampleI (List.ofFn r) = List.ofFn fun i => (positions i).val
  have hsubsetRange : subset ⊆ Finset.range t := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr i.isLt
  have hsubsetCard : subset.card = s := by
    dsimp [subset]
    rw [Finset.card_image_of_injective _ Fin.val_injective, hS]
  have hP' := hP subset hsubsetRange hsubsetCard
  have hI' := hI positions
  obtain ⟨baseBits, fillerBits, hbase, hfiller⟩ :=
    card_filter_dpSeed_fiber_payload_words base trials
  have hfiber := card_filter_dpSeed_fiber_prefix_pair_count
    (βP := βP) (βI := βI) ht (sampleP := sampleP) (sampleI := sampleI)
    S base trials baseBits fillerBits hbase hfiller
  have hPReal : (3 : ℝ) * (2 : ℝ) ^ βP ≤
      4 * (t.choose s : ℝ) * (subsetWords.card : ℝ) := by
    dsimp [subsetWords]
    exact_mod_cast hP'
  have hIReal : (3 : ℝ) * (2 : ℝ) ^ βI ≤
      4 * (t ^ m : ℕ) * (positionWords.card : ℝ) := by
    dsimp [positionWords, positions]
    exact_mod_cast hI'
  have hmul := mul_le_mul hPReal hIReal (by positivity) (by positivity)
  have hprod : 9 * (2 : ℝ) ^ (βP + βI) ≤
      16 * (t.choose s : ℝ) * (t ^ m : ℕ) *
        (subsetWords.card : ℝ) * (positionWords.card : ℝ) := by
    calc
      _ = ((3 : ℝ) * (2 : ℝ) ^ βP) * ((3 : ℝ) * (2 : ℝ) ^ βI) := by
        rw [pow_add]
        ring
      _ ≤ (4 * (t.choose s : ℝ) * (subsetWords.card : ℝ)) *
          (4 * (t ^ m : ℕ) * (positionWords.card : ℝ)) := hmul
      _ = _ := by ring
  have hfiberReal :
      (subsetWords.card : ℝ) * (positionWords.card : ℝ) ≤
        ((Finset.univ.filter fun e : BitString (βP + βI + t * n + m * (t * n)) =>
          dpSeed n t m ht (sampleP ((List.ofFn e).take βP))
            (sampleI (((List.ofFn e).drop βP).take βI))
            (((List.ofFn e).drop (βP + βI)).take (t * n))
            ((List.ofFn e).drop (βP + βI + t * n)) = (S, base, trials)).card : ℝ) := by
    exact_mod_cast hfiber
  calc
    _ ≤ 16 * (t.choose s : ℝ) * (t ^ m : ℕ) *
        (subsetWords.card : ℝ) * (positionWords.card : ℝ) := hprod
    _ = 16 * (t.choose s : ℝ) * (t ^ m : ℕ) *
        ((subsetWords.card : ℝ) * (positionWords.card : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfiberReal (by positivity)

open Classical in
/-- Transfer to fair coins. Let the subset sampler return every set of `s ≤ t`
positions below `t` on at least a `(3 / 4) / C(t, s)` fraction of its `βP` coin words, and the
position sampler every tuple of `m` positions below `t` on at least a `(3 / 4) / t ^ m` fraction
of its `βI` coin words. If a property holds for at least a `θ` fraction of the seeds with an
`s`-subset, it holds for the seed read from a uniform word of coins with probability at least
`9 θ / 16`. -/
theorem card_filter_dpSeed_ge {n t m s βP βI : ℕ} (ht : 0 < t) (hst : s ≤ t)
    {sampleP sampleI : List Bool → List ℕ}
    (hP : ∀ S : Finset ℕ, S ⊆ Finset.range t → S.card = s →
      3 * 2 ^ βP ≤ 4 * t.choose s *
        (Finset.univ.filter fun r : BitString βP => (sampleP (List.ofFn r)).toFinset = S).card)
    (hI : ∀ js : Fin m → Fin t, 3 * 2 ^ βI ≤ 4 * t ^ m *
      (Finset.univ.filter fun r : BitString βI =>
        sampleI (List.ofFn r) = List.ofFn fun i => (js i).val).card)
    (Good : Finset (Fin t) × (Fin t → BitString n) ×
      (Fin m → DirectProduct.Trial (BitString n) t) → Prop) {θ : ℝ}
    (hG : θ * ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ) ≤
      (((Finset.univ.powersetCard s ×ˢ Finset.univ).filter Good).card : ℝ)) :
    9 * θ * 2 ^ (βP + βI + t * n + m * (t * n)) ≤ 16 *
      ((Finset.univ.filter fun e : BitString (βP + βI + t * n + m * (t * n)) =>
        Good (dpSeed n t m ht (sampleP ((List.ofFn e).take βP))
          (sampleI (((List.ofFn e).drop βP).take βI))
          (((List.ofFn e).drop (βP + βI)).take (t * n))
          ((List.ofFn e).drop (βP + βI + t * n)))).card : ℝ) := by
  classical
  let GoodSeeds :=
    ((Finset.univ.powersetCard s ×ˢ Finset.univ : Finset
      (Finset (Fin t) × (Fin t → BitString n) ×
        (Fin m → DirectProduct.Trial (BitString n) t))).filter Good)
  let seedOf := fun e : BitString (βP + βI + t * n + m * (t * n)) =>
    dpSeed n t m ht (sampleP ((List.ofFn e).take βP))
      (sampleI (((List.ofFn e).drop βP).take βI))
      (((List.ofFn e).drop (βP + βI)).take (t * n))
      ((List.ofFn e).drop (βP + βI + t * n))
  let goodCoins := Finset.univ.filter fun e : BitString (βP + βI + t * n + m * (t * n)) =>
    seedOf e ∈ GoodSeeds
  have hmaps : Set.MapsTo seedOf (goodCoins : Set _) (GoodSeeds : Set _) := by
    intro e he
    change e ∈ goodCoins at he
    simp only [goodCoins, Finset.mem_filter, Finset.mem_univ, true_and] at he
    change seedOf e ∈ GoodSeeds at he
    change seedOf e ∈ GoodSeeds
    exact he
  have hcount := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ z ∈ GoodSeeds,
      (Finset.filter (fun e : BitString (βP + βI + t * n + m * (t * n)) => seedOf e = z)
        goodCoins).card =
      (Finset.univ.filter fun e : BitString (βP + βI + t * n + m * (t * n)) =>
        seedOf e = z).card := by
    intro z hz
    have hzMem := hz
    have hzGood : Good z := by
      simp only [GoodSeeds, Finset.mem_filter] at hz
      exact hz.2
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodCoins]
    constructor
    · rintro ⟨_, he⟩
      exact he
    · intro he
      refine ⟨?_, he⟩
      rw [he]
      exact hzMem
  have hcountReal : (goodCoins.card : ℝ) =
      ∑ z ∈ GoodSeeds, (((Finset.filter
        (fun e : BitString (βP + βI + t * n + m * (t * n)) => seedOf e = z)
          goodCoins).card) : ℝ) := by
    exact_mod_cast hcount
  have hsumFiber : (goodCoins.card : ℝ) =
      ∑ z ∈ GoodSeeds, ((Finset.univ.filter fun e : BitString
        (βP + βI + t * n + m * (t * n)) => seedOf e = z).card : ℝ) := by
    calc
      _ = ∑ z ∈ GoodSeeds, ((Finset.filter
          (fun e : BitString (βP + βI + t * n + m * (t * n)) => seedOf e = z)
            goodCoins).card : ℝ) :=
        hcountReal
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [hfib z hz]
  have hlocal : ∀ z ∈ GoodSeeds,
      9 * (2 : ℝ) ^ (βP + βI) ≤
        16 * (t.choose s : ℝ) * (t ^ m : ℕ) *
          ((Finset.univ.filter fun e : BitString
            (βP + βI + t * n + m * (t * n)) => seedOf e = z).card : ℝ) := by
    intro z hz
    rcases z with ⟨S, base, trials⟩
    have hS : S.card = s := by
      simp only [GoodSeeds, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.mem_univ] at hz
      exact hz.1.1.2
    simpa [seedOf] using
      (card_filter_dpSeed_fiber_ge ht hP hI S hS base trials)
  let q : ℝ := (t.choose s : ℝ) * (t ^ m : ℕ)
  have hq : 0 < q := by
    dsimp [q]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hst) (by positivity)
  have hsum : (9 * (2 : ℝ) ^ (βP + βI)) * (GoodSeeds.card : ℝ) ≤
      16 * q * (goodCoins.card : ℝ) := by
    calc
      _ = ∑ z ∈ GoodSeeds, 9 * (2 : ℝ) ^ (βP + βI) := by simp [mul_comm]
      _ ≤ ∑ z ∈ GoodSeeds, 16 * q *
          ((Finset.univ.filter fun e : BitString
            (βP + βI + t * n + m * (t * n)) => seedOf e = z).card : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        simpa [q, mul_assoc] using hlocal z hz
      _ = 16 * q * (goodCoins.card : ℝ) := by
        rw [← Finset.mul_sum]
        rw [← hsumFiber]
  have hG' : 9 * (2 : ℝ) ^ (βP + βI) *
      (θ * ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ)) ≤
      9 * (2 : ℝ) ^ (βP + βI) * (GoodSeeds.card : ℝ) := by
    apply mul_le_mul_of_nonneg_left hG
    positivity
  have hcombine := hG'.trans hsum
  have hfactor :
      (2 : ℝ) ^ (βP + βI) *
        ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ) =
      q * (2 : ℝ) ^ (βP + βI + t * n + m * (t * n)) := by
    dsimp [q]
    push_cast
    rw [mul_pow]
    calc
      _ = (t.choose s : ℝ) * (t : ℝ) ^ m *
          ((2 : ℝ) ^ (βP + βI) * 2 ^ (t * n) * (2 ^ (t * n)) ^ m) := by ring
      _ = (t.choose s : ℝ) * (t : ℝ) ^ m *
          (2 : ℝ) ^ (βP + βI + t * n + m * (t * n)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm (t * n) m]
      _ = _ := by ring
  have hfactorθ :
      (2 : ℝ) ^ (βP + βI) *
        (θ * ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ)) =
      q * (θ * (2 : ℝ) ^ (βP + βI + t * n + m * (t * n))) := by
    calc
      _ = θ * ((2 : ℝ) ^ (βP + βI) *
          ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ)) := by ring
      _ = _ := by rw [hfactor]; ring
  have hfinal : q * (9 * θ * (2 : ℝ) ^ (βP + βI + t * n + m * (t * n))) ≤
      q * (16 * (goodCoins.card : ℝ)) := by
    calc
      _ = 9 * q * (θ * (2 : ℝ) ^ (βP + βI + t * n + m * (t * n))) := by ring
      _ = 9 * (2 : ℝ) ^ (βP + βI) *
          (θ * ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ)) := by
        calc
          _ = 9 * (q * (θ * (2 : ℝ) ^ (βP + βI + t * n + m * (t * n)))) := by ring
          _ = 9 * ((2 : ℝ) ^ (βP + βI) *
              (θ * ((t.choose s * 2 ^ (t * n) * (t * 2 ^ (t * n)) ^ m : ℕ) : ℝ))) := by
            rw [← hfactorθ]
          _ = _ := by ring
      _ ≤ 16 * q * (goodCoins.card : ℝ) := hcombine
      _ = _ := by ring
  have hcancel := le_of_mul_le_mul_left hfinal hq
  have hsubset : goodCoins ⊆ Finset.univ.filter fun e : BitString
      (βP + βI + t * n + m * (t * n)) => Good (seedOf e) := by
    intro e he
    simp only [goodCoins, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have heGood : Good (seedOf e) := by
      simp only [GoodSeeds, Finset.mem_filter] at he
      exact he.2
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using heGood
  have hcard := Finset.card_le_card hsubset
  have hlast : 16 * (goodCoins.card : ℝ) ≤
      16 * ((Finset.univ.filter fun e : BitString
        (βP + βI + t * n + m * (t * n)) => Good (seedOf e)).card : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 16 hcard
  have hfinal' := hcancel.trans hlast
  simpa [seedOf, mul_comm, mul_left_comm, mul_assoc] using hfinal'

/-- Nodes 4.7 and 4.7a (direct product step). Let the block width `n ℓ`, the arity `t ℓ`, the
inverse agreement `d ℓ` and the inverse error `a ℓ` be computable in polynomial time in unary,
`d ℓ` and `a ℓ` positive, and let the arity be large enough: `2 s ≤ t ℓ` for some
`s ≥ 64 a ℓ · log (512 a ℓ (d ℓ)²)`. There is a reconstruction procedure that, for every oracle
`D` computing the direct product of `h` on at least a `1 / d ℓ` fraction of the tuples, achieves
a language that differs from `h` on at most a `1 / a ℓ` fraction of the inputs. All trials of the
decoder are queried in advance. -/
theorem exists_directProduct_reconstruction {n t d a : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hdpos : ∀ ℓ, 0 < d ℓ) (hapos : ∀ ℓ, 0 < a ℓ)
    (hs : ∀ ℓ, ∃ s : ℕ, 2 * s ≤ t ℓ ∧
      64 * (a ℓ : ℝ) * Real.log (512 * a ℓ * (d ℓ : ℝ) ^ 2) ≤ s) :
    ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (h : BooleanFunction (n ℓ)),
      ComputesProductOn D h (t ℓ) (d ℓ) →
      R.Achieves D ℓ fun B => ComputesUpTo B h (a ℓ) := by
  classical
  obtain ⟨βP, sampleP, hβP, hsampleP, hPspec⟩ := exists_subsetSampler
  obtain ⟨βI, sampleI, hβI, hsampleI, hIspec⟩ := exists_positionSampler
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℕ, s = fun ℓ => t ℓ / 2 := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ → ℕ, m = fun ℓ => 16 * d ℓ * (a ℓ + 3) := ⟨_, rfl⟩
  have hs' : ComputableInPolyTime s encUnary encUnary :=
    hsdef ▸ ht.unary_div' (ComputableInPolyTime.const 2)
  have hm' : ComputableInPolyTime m encUnary encUnary :=
    hmdef ▸ ((ComputableInPolyTime.const 16).unary_mul' hd).unary_mul'
      (ha.unary_add' (ComputableInPolyTime.const 3))
  obtain ⟨P, hP⟩ := exists_nonadaptive_dpWord hn ht hm' hs' hβP hsampleP hβI hsampleI
  obtain ⟨q, hq⟩ :=
    ((ComputableInPolyTime.const 16).unary_mul' hd).polynomiallyBounded.exists_polynomial_le
  refine ⟨{ proc := P
            coins := fun ℓ => βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ + m ℓ * (t ℓ * n ℓ)
            advice := fun _ => 0
            loss := q
            adviceBound := 1
            coins_polyTime :=
              (((hβP.comp (hs'.prod ht)).unary_add' (hβI.comp (hm'.prod ht))).unary_add'
                (ht.unary_mul' hn)).unary_add' (hm'.unary_mul' (ht.unary_mul' hn))
            advice_polyTime := ComputableInPolyTime.const 0
            two_pow_advice_le := fun ℓ => by simp }, fun D ℓ h hD => ?_⟩
  -- the parameters at `ℓ`
  obtain ⟨s₀, hs₀t, hs₀⟩ := hs ℓ
  have hdℓ : (0 : ℝ) < d ℓ := by exact_mod_cast hdpos ℓ
  have haℓ : (1 : ℝ) ≤ a ℓ := by exact_mod_cast hapos ℓ
  have hlog : 0 < Real.log (512 * a ℓ * (d ℓ : ℝ) ^ 2) := by
    have hd1 : (1 : ℝ) ≤ d ℓ := by exact_mod_cast hdpos ℓ
    have h1 : (1 : ℝ) ≤ a ℓ * (d ℓ : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le haℓ (one_le_pow₀ hd1)
    exact Real.log_pos (by linarith)
  have hs₀pos : 0 < s₀ := by
    have : (0 : ℝ) < s₀ := lt_of_lt_of_le (by positivity) hs₀
    exact_mod_cast this
  have hsℓ : s ℓ = t ℓ / 2 := by rw [hsdef]
  have hmℓ : m ℓ = 16 * d ℓ * (a ℓ + 3) := by rw [hmdef]
  have htpos : 0 < t ℓ := by omega
  have hst : 2 * s ℓ ≤ t ℓ := by omega
  have hsreal : 64 * (a ℓ : ℝ) * Real.log (512 * a ℓ * (d ℓ : ℝ) ^ 2) ≤ s ℓ :=
    hs₀.trans (by exact_mod_cast (show s₀ ≤ s ℓ by omega))
  have hmreal : 16 * (d ℓ : ℝ) * Real.log (8 * (a ℓ : ℝ)) ≤ m ℓ := by
    rw [hmℓ]; exact dp_trials_ge (hapos ℓ) (d ℓ)
  have h1 := card_filter_dpDecode_good D h (hdpos ℓ) (hapos ℓ) hst hsreal hmreal hD
  have h2 := card_filter_dpSeed_ge (n := n ℓ) htpos (by omega : s ℓ ≤ t ℓ)
    (sampleP := fun r => sampleP ((s ℓ, t ℓ), r)) (sampleI := fun r => sampleI ((m ℓ, t ℓ), r))
    (hPspec (s ℓ) (t ℓ) (by omega)).2 (hIspec (m ℓ) (t ℓ) htpos).2 _ h1
  -- from `9 / (8 d)` of the words of coins to `1 / (16 d)`
  have hloss : ∀ c : ℕ, 9 * (1 / (8 * (d ℓ : ℝ))) *
      2 ^ (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ + m ℓ * (t ℓ * n ℓ)) ≤ 16 * (c : ℝ) →
      2 ^ (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ + m ℓ * (t ℓ * n ℓ)) ≤ 16 * d ℓ * c := by
    intro c hc
    have h3 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 8 * d ℓ)
    rw [← mul_assoc, ← mul_assoc, mul_comm (8 * (d ℓ : ℝ)) 9, mul_assoc 9, mul_one_div_cancel
      (by positivity), mul_one] at h3
    have h4 : (2 : ℝ) ^ (βP (s ℓ, t ℓ) + βI (m ℓ, t ℓ) + t ℓ * n ℓ + m ℓ * (t ℓ * n ℓ)) ≤
        16 * d ℓ * c := by
      nlinarith [show (0 : ℝ) ≤ d ℓ * c by positivity]
    exact_mod_cast h4
  refine (hloss _ h2).trans (Nat.mul_le_mul (hq ℓ).2 (Finset.card_le_card fun e he => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  refine ⟨Fin.elim0, ?_⟩
  convert he using 2
  ext y
  change P.run D (ℓ, y, _) = true ↔ _
  rw [hP, dpWord, dite_eq_left htpos]

open Classical in
/-- Nodes 4.6 and 4.7 together. Let the block width `n ℓ`, the inverse error `a ℓ` and the
inverse advantage `g ℓ` be computable in polynomial time in unary, `a ℓ` and `g ℓ` positive, and
let `t ℓ := dpArity (a ℓ) (g ℓ)`. There is a reconstruction procedure that, for every oracle `D`
that agrees with `glAmp h (t ℓ)` on at least a `1 / 2 + 1 / g ℓ` fraction of the inputs,
achieves a language that differs from `h` on at most a `1 / a ℓ` fraction of the inputs. -/
theorem exists_glAmp_reconstruction {n a g : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hg : ComputableInPolyTime g encUnary encUnary)
    (hapos : ∀ ℓ, 0 < a ℓ) (hgpos : ∀ ℓ, 0 < g ℓ) :
    ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (h : BooleanFunction (n ℓ)),
      (1 / 2 + 1 / (g ℓ : ℝ)) *
          2 ^ (dpArity (a ℓ) (g ℓ) * n ℓ + dpArity (a ℓ) (g ℓ)) ≤
        ((Finset.univ.filter fun y : BitString (dpArity (a ℓ) (g ℓ) * n ℓ + dpArity (a ℓ) (g ℓ)) =>
          decide (List.ofFn y ∈ D) = glAmp h (dpArity (a ℓ) (g ℓ)) y).card : ℝ) →
      R.Achieves D ℓ fun B => ComputesUpTo B h (a ℓ) := by
  have ht := computableInPolyTime_dpArity ha hg
  obtain ⟨d, hd, hdb, R₂, hR₂⟩ := exists_goldreichLevin_reconstruction hn ht hg hgpos
  obtain ⟨R₁, hR₁⟩ := exists_directProduct_reconstruction hn ht hd ha (fun ℓ => (hdb ℓ).1) hapos
    (fun ℓ => exists_two_mul_le_dpArity (hapos ℓ) (hgpos ℓ) (hdb ℓ).1 (hdb ℓ).2)
  obtain ⟨R, hR⟩ := Reconstruction.exists_comp R₁ R₂
  exact ⟨R, fun D ℓ h hD => hR D ℓ _ _ (hR₂ D ℓ h hD) fun B hB => hR₁ B ℓ h hB⟩

end Cslib.Complexity
