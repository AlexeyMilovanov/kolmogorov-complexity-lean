/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Ensemble
public import CslibFrontier.Probability.BitString.AffineHash.Word
public import KolmogorovFrontier.ProbKolmogorov.Amplification
-- needs the generated equation theorem for `decodeBitsNat` from Amplification.
import all KolmogorovFrontier.ProbKolmogorov.Amplification
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.PairwiseIndependentHash.SetHitting
import KolmogorovFrontier.Shared.SublinearTwoFrames
import KolmogorovFrontier.Shared.TimeBoundedLifts

/-!
# Optimal coding theorems for probabilistic Kolmogorov complexity

If `x` has probability `δ` under a distribution sampled in polynomial time from `n` and uniform
coins, then `pK^t(x) ≤ log(1 / δ) + 2 size(n) + O(1)` for every `t` above a polynomial in `n`.
The description consists of `n` and a short index `v` of `⌈log(1 / δ)⌉ + 2` bits; the public coins
supply the seed of a pairwise-independent affine hash, and with probability at least two thirds
over the seed some index is hashed to a coin sequence on which the sampler outputs `x`. The
decoders read only a prefix of the coin string whose length is determined by the description.

The same argument gives a conditional version, the version for polynomial-time samplable
ensembles, and a version for samplers with an arbitrary time bound `T(n)`, where the overhead is
`O(log T(n))`.

## Main definitions

* `Cslib.Kolmogorov.polySamplerDecode`, `Cslib.Kolmogorov.condPolySamplerDecode`,
  `Cslib.Kolmogorov.genHashStage`: the decoders.

## Main results

* `Cslib.Kolmogorov.two_thirds_le_card_exists_wordAffineHash_take`: the hitting bound.
* `Cslib.Kolmogorov.samplerLaw_two_pow_bound`.
* `Cslib.Kolmogorov.exists_probTimeBoundedAt_sampler_le`,
  `Cslib.Kolmogorov.exists_condProbTimeBoundedAt_sampler_le`.
* `Cslib.Complexity.Ensemble.PSamp.exists_probTimeBoundedAt_le`.
* `Cslib.Kolmogorov.exists_probTimeBoundedAt_le_of_coinEvaluator`.

## References

* Z. Lu, I. C. Oliveira, M. Zimand, *Optimal coding theorems in time-bounded Kolmogorov
  complexity*, ICALP 2022 (ECCC TR22-056), Theorem 5.
-/

public section

namespace Cslib.Kolmogorov

/-! ### Hitting a dense set with an affine hash -/

/-- Let `G ⊆ {0,1}^L` have density at least `2^(-k)`. For every `t ≥ L (k + 2) + L`, for at least
two thirds of the coin strings `r ∈ {0,1}^t` the affine hash with seed the first `L (k + 2) + L`
bits of `r` maps some index `v ∈ {0,1}^(k+2)` into `G`. -/
theorem two_thirds_le_card_exists_wordAffineHash_take {L k t : ℕ}
    (G : Finset (Cslib.BitString L)) (hG : 2 ^ L ≤ 2 ^ k * G.card)
    (ht : L * (k + 2) + L ≤ t) :
    2 * 2 ^ t ≤ 3 * (Finset.univ.filter fun r : Fin t → Bool =>
      ∃ v : Cslib.BitString (k + 2), ∃ z ∈ G,
        Cslib.BitString.LinearHash.wordAffineHash L
          ((List.ofFn r).take (L * (k + 2) + L)) (List.ofFn v) = List.ofFn z).card := by
  classical
  let m := L * (k + 2) + L
  let X := Cslib.BitString (k + 2)
  let Y := Cslib.BitString L
  let Seed := (Fin L → X) × Y
  let e := Cslib.BitString.LinearHash.affineSeedEquiv L (k + 2)
  let good : List Bool → Prop := fun seed =>
    ∃ v : Cslib.BitString (k + 2), ∃ z ∈ G,
      Cslib.BitString.LinearHash.wordAffineHash L seed (List.ofFn v) = List.ofFn z
  let g : Cslib.BitString m → Prop := fun r => good (List.ofFn r)
  let miss : Finset Seed := Finset.univ.filter fun s =>
    ∀ v : Cslib.BitString (k + 2),
      Cslib.BitString.LinearHash.affineHash s v ∉ G
  have hGpos : 0 < G.card := by
    by_contra h
    have hzero : G.card = 0 := Nat.eq_zero_of_not_pos h
    rw [hzero, Nat.mul_zero] at hG
    have hpow : 0 < 2 ^ L := Nat.pow_pos (by decide)
    omega
  have hGne : G.Nonempty := Finset.card_pos.mp hGpos
  have hpair : Cslib.Probability.IsPairwiseIndependentHash
      (Cslib.BitString.LinearHash.affineHash (k := L) (n := k + 2)) :=
    Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash L (k + 2)
  have hmissDense := hpair.dens_filter_forall_notMem_le (G := G) hGne
  have hCardX : Fintype.card X = 2 ^ (k + 2) := by
    simp [X, Cslib.BitString]
  have hCardY : Fintype.card Y = 2 ^ L := by
    simp [Y, Cslib.BitString]
  have hCardXq : (Fintype.card X : ℚ) = (2 : ℚ) ^ (k + 2) := by
    exact_mod_cast hCardX
  have hCardYq : (Fintype.card Y : ℚ) = (2 : ℚ) ^ L := by
    exact_mod_cast hCardY
  have hCardSeed : Fintype.card Seed = 2 ^ m := by
    calc
      Fintype.card Seed = (2 ^ (k + 2)) ^ L * 2 ^ L := by
        simp [Seed, X, Y, Cslib.BitString, Fintype.card_prod]
      _ = 2 ^ ((k + 2) * L + L) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ m := by
        congr 1
        dsimp [m]
        rw [Nat.mul_comm (k + 2) L]
  have hpow : (2 : ℚ) ^ (k + 2) = 4 * (2 : ℚ) ^ k := by
    rw [pow_add]
    ring
  have hGq : (2 : ℚ) ^ L ≤ (2 : ℚ) ^ k * (G.card : ℚ) := by
    exact_mod_cast hG
  have hratio : (Fintype.card Y : ℚ) /
        ((Fintype.card X : ℚ) * (G.card : ℚ)) ≤ 1 / 4 := by
    rw [hCardYq, hCardXq]
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℚ) ^ (k + 2) * (G.card : ℚ))]
    calc
      (2 : ℚ) ^ L ≤ (2 : ℚ) ^ k * (G.card : ℚ) := hGq
      _ = (1 / 4 : ℚ) * ((2 : ℚ) ^ (k + 2) * (G.card : ℚ)) := by rw [hpow]; ring
  have hmissDenseQ : (Finset.dens miss : ℚ) ≤
      (Fintype.card Y : ℚ) / ((Fintype.card X : ℚ) * (G.card : ℚ)) := by
    exact_mod_cast hmissDense
  have hmissQuarter : (Finset.dens miss : ℚ) ≤ 1 / 4 := hmissDenseQ.trans hratio
  have hmissQuarter' : (miss.card : ℚ) / (2 : ℚ) ^ m ≤ 1 / 4 := by
    simpa [Finset.dens_eq_card_div_card, hCardSeed] using hmissQuarter
  have hfour : 4 * miss.card ≤ 2 ^ m := by
    have hden : 0 < (2 : ℚ) ^ m := by positivity
    rw [div_le_iff₀ hden] at hmissQuarter'
    have hq : (4 : ℚ) * (miss.card : ℚ) ≤ (2 : ℚ) ^ m := by nlinarith
    exact_mod_cast hq
  have hgood (r : Cslib.BitString m) :
      good (List.ofFn r) ↔
        ∃ v : Cslib.BitString (k + 2),
          Cslib.BitString.LinearHash.affineHash (e r) v ∈ G := by
    constructor
    · rintro ⟨v, z, hz, hword⟩
      have hword' : List.ofFn
          (Cslib.BitString.LinearHash.affineHash (e r) v) = List.ofFn z := by
        rw [Cslib.BitString.LinearHash.affineSeedEquiv_apply,
          ← Cslib.BitString.LinearHash.wordAffineHash_eq_ofFn]
        exact hword
      refine ⟨v, ?_⟩
      rw [List.ofFn_injective hword']
      exact hz
    · rintro ⟨v, hv⟩
      refine ⟨v, Cslib.BitString.LinearHash.affineHash (e r) v, hv, ?_⟩
      rw [Cslib.BitString.LinearHash.wordAffineHash_eq_ofFn,
        ← Cslib.BitString.LinearHash.affineSeedEquiv_apply]
  have hmissMembership (r : Cslib.BitString m) :
      ¬ g r ↔ e r ∈ miss := by
    change ¬ good (List.ofFn r) ↔ e r ∈ miss
    rw [hgood r]
    simp [miss]
  have hmissWords : (Finset.univ.filter fun r : Cslib.BitString m => ¬ g r).card = miss.card := by
    apply Finset.card_equiv e
    intro r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmissMembership r
  have hfourWords : 4 * (Finset.univ.filter fun r : Cslib.BitString m => ¬ g r).card ≤ 2 ^ m := by
    rw [hmissWords]
    exact hfour
  have hthree : 2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r : Cslib.BitString m => g r).card :=
    Cslib.BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le g hfourWords
  have ht' : m ≤ t := by
    dsimp [m]
    exact ht
  have hprefix := Cslib.BitString.card_filter_take ht' good
  have hthree' : 2 * 2 ^ m ≤ 3 *
      (Finset.univ.filter fun r : Fin m → Bool => good (List.ofFn r)).card := by
    simpa [g] using hthree
  change 2 * 2 ^ t ≤ 3 *
    (Finset.univ.filter fun r : Fin t → Bool => good ((List.ofFn r).take m)).card
  rw [hprefix]
  calc
    2 * 2 ^ t = (2 * 2 ^ m) * 2 ^ (t - m) := by
      rw [← Nat.add_sub_of_le ht', pow_add]
      simp only [Nat.add_sub_cancel_left]
      ring
    _ ≤ (3 * (Finset.univ.filter fun r : Fin m → Bool => good (List.ofFn r)).card) * 2 ^ (t - m) :=
      Nat.mul_le_mul_right _ hthree'
    _ = 3 * (2 ^ (t - m) *
        (Finset.univ.filter fun r : Fin m → Bool => good (List.ofFn r)).card) := by ring

/-- If `x` has positive probability under `samplerLaw F R n`, then
`k = ⌈-log₂ (samplerLaw F R n x)⌉` satisfies `k ≤ R n` and `2^(R n) ≤ 2^k · #{c | F n c = x}`. -/
theorem samplerLaw_two_pow_bound (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ)
    (n : ℕ) (x : List Bool) (hpos : 0 < samplerLaw F R n x) :
    let k := ⌈-Real.logb 2 ((samplerLaw F R n x).toReal)⌉₊
    k ≤ R n ∧
      2 ^ R n ≤
        2 ^ k * (Finset.univ.filter fun c : Fin (R n) → Bool => F n (List.ofFn c) = x).card := by
  classical
  let L := R n
  let G : Finset (Fin L → Bool) :=
    Finset.univ.filter fun c => F n (List.ofFn c) = x
  let p : ℝ := (samplerLaw F R n x).toReal
  let k : ℕ := ⌈-Real.logb 2 p⌉₊
  change k ≤ L ∧ 2 ^ L ≤ 2 ^ k * G.card
  have hcard_pos : 0 < G.card := by
    by_contra hc
    have hz : G.card = 0 := Nat.eq_zero_of_not_pos hc
    have hsamp : samplerLaw F R n x =
        (G.card : ENNReal) / (2 : ENNReal) ^ L := by
      simpa [G, L] using samplerLaw_apply F R n x
    rw [hsamp, hz] at hpos
    simp at hpos
  have hp_eq : p = (G.card : ℝ) / (2 : ℝ) ^ L := by
    simp [p, G, L, samplerLaw_apply, ENNReal.toReal_div]
  have hp_pos : 0 < p := by
    exact ENNReal.toReal_pos hpos.ne' (PMF.apply_ne_top (samplerLaw F R n) x)
  have hcard_one : (1 : ℝ) ≤ (G.card : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hcard_pos)
  have hden_pos : 0 < (2 : ℝ) ^ L := by positivity
  have hfrac_lower : ((2 : ℝ) ^ L)⁻¹ ≤ p := by
    rw [hp_eq]
    calc
      ((2 : ℝ) ^ L)⁻¹ = (1 : ℝ) / (2 : ℝ) ^ L := by simp
      _ ≤ (G.card : ℝ) / (2 : ℝ) ^ L :=
        div_le_div_of_nonneg_right hcard_one (le_of_lt hden_pos)
  have hlog_inv : Real.logb 2 ((2 : ℝ) ^ L)⁻¹ = -(L : ℝ) := by
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    simp
  have hlog_lower : -(L : ℝ) ≤ Real.logb 2 p := by
    calc
      -(L : ℝ) = Real.logb 2 ((2 : ℝ) ^ L)⁻¹ := hlog_inv.symm
      _ ≤ Real.logb 2 p :=
        Real.logb_le_logb_of_le (by norm_num : 1 < (2 : ℝ))
          (by positivity : 0 < ((2 : ℝ) ^ L)⁻¹) hfrac_lower
  have hk_le : k ≤ L := by
    dsimp [k]
    apply Nat.ceil_le.mpr
    linarith
  have hneg_k_le : -(k : ℝ) ≤ Real.logb 2 p := by
    have hceil : -Real.logb 2 p ≤ (k : ℝ) := by
      exact_mod_cast (Nat.le_ceil (-Real.logb 2 p))
    linarith
  have hpwr : (2 : ℝ) ^ (-(k : ℝ)) ≤ p := by
    calc
      (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ Real.logb 2 p :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg_k_le
      _ = p := Real.rpow_logb (by norm_num) (by norm_num) hp_pos
  have hp_eq_rpow : p = (G.card : ℝ) / (2 : ℝ) ^ (L : ℝ) := by
    calc
      p = (G.card : ℝ) / (2 : ℝ) ^ L := hp_eq
      _ = (G.card : ℝ) / (2 : ℝ) ^ (L : ℝ) := by rw [← Real.rpow_natCast]
  have hmul_card :
      (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (L : ℝ) ≤ (G.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpwr (by positivity : 0 ≤ (2 : ℝ) ^ (L : ℝ))
    calc
      (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (L : ℝ) ≤
          (G.card : ℝ) / (2 : ℝ) ^ (L : ℝ) * (2 : ℝ) ^ (L : ℝ) := by
            simpa only [hp_eq_rpow] using hmul
      _ = (G.card : ℝ) := by
        field_simp [ne_of_gt (show 0 < (2 : ℝ) ^ (L : ℝ) by positivity)]
  have hreal_bound : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (k : ℝ) * (G.card : ℝ) := by
    have hcancel : (2 : ℝ) ^ L =
        (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2) (k : ℝ) (-(k : ℝ))]
      simp
    calc
      (2 : ℝ) ^ L =
          ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) * (2 : ℝ) ^ (L : ℝ) := hcancel
      _ = (2 : ℝ) ^ (k : ℝ) *
          ((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (L : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ (k : ℝ) * (G.card : ℝ) :=
        mul_le_mul_of_nonneg_left hmul_card (by positivity)
  have hreal_bound' : ((2 ^ L : ℕ) : ℝ) ≤ ((2 ^ k * G.card : ℕ) : ℝ) := by
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using hreal_bound
  exact ⟨hk_le, Nat.cast_le.mp hreal_bound'⟩

/-! ### Polynomial-time samplers -/

/-- The decoder for a sampler `S` with coin length `rLen`: from `w = delimit n.bits ++ v` and the
condition `u = withCoins [] r` it hashes `v` with a seed read from `r` to a coin sequence `z` of
length `rLen n`, and outputs `S (n, z)`. -/
def polySamplerDecode (rLen : Polynomial ℕ) (S : ℕ × List Bool → List Bool)
    (inp : List Bool × List Bool) : List Bool :=
  let w := inp.1
  let u := inp.2
  let n := decodeBitsNat (Cslib.Encoding.undelimit w)
  let L := rLen.eval n
  let v' := (Cslib.Encoding.dropDelimited w).take (L + 2)
  let uPref := u.take (L * (L + 3) + 1)
  let seed := (uPref.drop 1).take (L * v'.length + L)
  S (n, Cslib.BitString.LinearHash.wordAffineHash L seed v')

/-- On the description `delimit n.bits ++ v` with `|v| = k + 2 ≤ rLen n + 2` and the condition
`withCoins [] r`, `polySamplerDecode` hashes `v` with the first `rLen n (k + 2) + rLen n` bits of
`r`. -/
theorem polySamplerDecode_withCoins_nil (rLen : Polynomial ℕ) (S : ℕ × List Bool → List Bool)
    {n k : ℕ} (hk : k ≤ rLen.eval n) (v : Cslib.BitString (k + 2)) (r : List Bool) :
    polySamplerDecode rLen S (Cslib.Encoding.delimit n.bits ++ List.ofFn v, withCoins [] r) =
      S (n, Cslib.BitString.LinearHash.wordAffineHash (rLen.eval n)
        (r.take (rLen.eval n * (k + 2) + rLen.eval n)) (List.ofFn v)) := by
  have hvLen : (List.ofFn v).length ≤ rLen.eval n + 2 := by
    simp
    omega
  have hseedLen : rLen.eval n * (k + 2) + rLen.eval n ≤
      rLen.eval n * (rLen.eval n + 3) := by
    calc
      rLen.eval n * (k + 2) + rLen.eval n ≤
          rLen.eval n * (rLen.eval n + 2) + rLen.eval n := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = rLen.eval n * (rLen.eval n + 3) := by
        simp only [Nat.mul_add]
        omega
  simp only [polySamplerDecode, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, decodeBitsNat.eq_def,
    Nat.foldr_bit_bits, withCoins, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.delimit_nil]
  rw [List.take_of_length_le hvLen]
  simp only [List.singleton_append]
  rw [List.take_succ_cons]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.take_take, List.length_ofFn, Nat.min_eq_left hseedLen]

/-- For a polynomial-time sampler `S`, `polySamplerDecode rLen S` is computable in time
polynomial in `n + |w|`, where `n` is decoded from `w`, independently of the condition. -/
theorem exists_computableInO_polySamplerDecode
    {S : ℕ × List Bool → List Bool} (rLen : Polynomial ℕ)
    (hS : Turing.MultiTapeTM.ComputableInPolyTime S
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (q₀ : Polynomial ℕ) (S_sp : List Bool × List Bool → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput (polySamplerDecode rLen S)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits
        (fun inp => q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) + inp.1.length))
        S_sp := by
  let n : List Bool → ℕ := fun w => decodeBitsNat (Cslib.Encoding.undelimit w)
  let sz : List Bool → ℕ := fun w => n w + w.length
  have hN0 : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => Cslib.Encoding.undelimit w)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
      (fun w => w.length) (fun w => w.length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'
      (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := Turing.MultiTapeTM.encBits))
  have hN1 :
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun w : List Bool => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun w => w.length + (Cslib.Encoding.undelimit w).length)
      (fun w => w.length + (Cslib.Encoding.undelimit w).length) := by
    simpa only [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp hN0)
  have hN2 :
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun w : List Bool => Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary
      (fun w => w.length + (Cslib.Encoding.undelimit w).length +
        Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w))
      (fun w => w.length + (Cslib.Encoding.undelimit w).length +
        Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w)) := by
    simpa only [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hN1)
  have hN3 : Turing.MultiTapeTM.ComputableInOWithOutput n Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary
      (fun w => w.length + (Cslib.Encoding.undelimit w).length + n w)
      (fun w => w.length + (Cslib.Encoding.undelimit w).length + n w) := by
    convert hN2 using 1
    all_goals simp [n, decodeBitsNat.eq_def, Turing.MultiTapeTM.ofBits]
  have hN : Turing.MultiTapeTM.ComputableInOWithOutput n Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary sz sz := by
    apply hN3.mono 2 <;> intro w <;> simp [sz] <;>
      have hu := Turing.MultiTapeTM.length_undelimit_le w <;> omega
  have hNpb : Turing.MultiTapeTM.PolyBounded sz n := by
    apply Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1
    intro w
    simp [sz]
    omega
  let g : ℕ → ℕ := fun a => rLen.eval a * (rLen.eval a + 3) + 1
  have hgPT : Turing.MultiTapeTM.ComputableInPolyTime g
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    have he := Turing.MultiTapeTM.ComputableInPolyTime.unary_eval rLen
    have ha := Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (he.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 3))
    have hm := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (he.prod ha)
    simpa [g, Function.comp_def] using Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hm.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  obtain ⟨tG, sG, htG, hsG, hG⟩ := hgPT.exists_computableInO
  have hNenc : Turing.MultiTapeTM.PolyBounded sz
      (fun w => (Turing.MultiTapeTM.encUnary (n w)).length) :=
    Turing.MultiTapeTM.PolyBounded.mono hNpb (by
      intro w
      rw [Turing.MultiTapeTM.encUnary_apply]
      simp)
  have hGTpb : Turing.MultiTapeTM.PolyBounded sz (fun w => tG (n w)) :=
    Turing.MultiTapeTM.PolyBounded.comp htG hNenc
  have hGSpb : Turing.MultiTapeTM.PolyBounded sz (fun w => sG (n w)) :=
    Turing.MultiTapeTM.PolyBounded.comp hsG hNenc
  let tK : List Bool → ℕ := fun w => sz w + tG (n w)
  let sK : List Bool → ℕ := fun w => sz w + sG (n w)
  have hK : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => g (n w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary tK sK := by
    simpa only [Function.comp_def, tK, sK, g] using hG.comp hN
  have hszpb : Turing.MultiTapeTM.PolyBounded sz sz := Turing.MultiTapeTM.PolyBounded.self
  have htKpb : Turing.MultiTapeTM.PolyBounded sz tK := by
    simpa [tK] using hszpb.add hGTpb
  have hsKpb : Turing.MultiTapeTM.PolyBounded sz sK := by
    simpa [sK] using hszpb.add hGSpb
  let stageA : List Bool × List Bool → List Bool × (ℕ × List Bool) := fun inp =>
    (inp.1, (n inp.1, inp.2.take (g (n inp.1))))
  let encA := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
  let inpSz : (List Bool × List Bool) → ℕ := fun inp => n inp.1 + inp.1.length
  have hW : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × List Bool => inp.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits (fun inp => inp.1.length) (fun inp => inp.1.length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame _ _
  have hTake : Turing.MultiTapeTM.ComputableInOWithOutput (fun inp : List Bool × List Bool =>
      inp.2.take (g (n inp.1)))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun inp => inp.1.length + tK inp.1) (fun inp => inp.1.length + sK inp.1) := by
    simpa [g] using (Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterFrame hK)
  have hNpair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × List Bool => n inp.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary
      (fun inp => inp.1.length + sz inp.1) (fun inp => inp.1.length + sz inp.1) := by
    simpa only [Function.comp_def] using hN.comp hW
  have hNP := hNpair.prod hTake
  have hA := hW.prod hNP
  have hAexact : Turing.MultiTapeTM.ComputableInOWithOutput stageA
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) encA
      (fun inp => inp.1.length +
        ((inp.1.length + sz inp.1) + (inp.1.length + tK inp.1)))
      (fun inp => inp.1.length +
        ((inp.1.length + sz inp.1) + (inp.1.length + sK inp.1))) := by
    simpa [stageA, Function.comp_def] using hA
  have hWpairPB : Turing.MultiTapeTM.PolyBounded inpSz
      (fun inp : List Bool × List Bool => inp.1.length) := by
    apply Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1
    intro inp
    simp [inpSz]
    omega
  have hNpairPB : Turing.MultiTapeTM.PolyBounded inpSz
      (fun inp : List Bool × List Bool => sz inp.1) := by
    apply Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1
    intro inp
    simp [inpSz, sz]
  have htKpairPB : Turing.MultiTapeTM.PolyBounded inpSz
      (fun inp : List Bool × List Bool => tK inp.1) :=
    Turing.MultiTapeTM.PolyBounded.comp htKpb (by
      apply Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1
      intro inp
      simp [inpSz, sz])
  have hsKpairPB : Turing.MultiTapeTM.PolyBounded inpSz
      (fun inp : List Bool × List Bool => sK inp.1) :=
    Turing.MultiTapeTM.PolyBounded.comp hsKpb (by
      apply Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1
      intro inp
      simp [inpSz, sz])
  have hATpb : Turing.MultiTapeTM.PolyBounded inpSz (fun inp : List Bool × List Bool =>
      inp.1.length + ((inp.1.length + sz inp.1) + (inp.1.length + tK inp.1))) := by
    simpa using hWpairPB.add
      (hWpairPB.add hNpairPB |>.add (hWpairPB.add htKpairPB))
  have hASpb : Turing.MultiTapeTM.PolyBounded inpSz (fun inp : List Bool × List Bool =>
      inp.1.length + ((inp.1.length + sz inp.1) + (inp.1.length + sK inp.1))) := by
    simpa using hWpairPB.add
      (hWpairPB.add hNpairPB |>.add (hWpairPB.add hsKpairPB))
  have hAoutpb : Turing.MultiTapeTM.PolyBounded inpSz
      (fun inp => (encA (stageA inp)).length) := by
    obtain ⟨c, hc⟩ := hAexact.length_le
    apply Turing.MultiTapeTM.PolyBounded.mono
      ((Turing.MultiTapeTM.PolyBounded.const c).mul
        (hASpb.add (Turing.MultiTapeTM.PolyBounded.const 1)))
    intro inp
    exact hc inp
  let stageB : List Bool × (ℕ × List Bool) → List Bool := fun inp =>
    let n := inp.2.1
    let L := rLen.eval n
    let v := (Cslib.Encoding.dropDelimited inp.1).take (L + 2)
    let seed := (inp.2.2.drop 1).take (L * v.length + L)
    S (n, Cslib.BitString.LinearHash.wordAffineHash L seed v)
  let encB := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
  have hBPT : Turing.MultiTapeTM.ComputableInPolyTime stageB encB Turing.MultiTapeTM.encBits := by
    have hW' := Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    have hNP' := Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    have hN' := (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits).comp hNP'
    have hU' := (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits).comp hNP'
    have hL' := (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval rLen).comp hN'
    have hV' := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.comp hW')
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
        (hL'.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 2)))
    have hSeed' := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hU'
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
          (hL'.prod (Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hV'))).prod hL'))
    have hHash' := Cslib.BitString.LinearHash.computableInPolyTime_wordAffineHash hL' hSeed' hV'
    have hSampler' := hS.comp (hN'.prod hHash')
    simpa only [stageB, Function.comp_def] using hSampler'
  obtain ⟨tB, sB, htB, hsB, hB⟩ := hBPT.exists_computableInO
  let tComp : List Bool × List Bool → ℕ := fun inp =>
    (inp.1.length + ((inp.1.length + sz inp.1) + (inp.1.length + tK inp.1))) +
      tB (stageA inp)
  let sComp : List Bool × List Bool → ℕ := fun inp =>
    (inp.1.length + ((inp.1.length + sz inp.1) + (inp.1.length + sK inp.1))) +
      sB (stageA inp)
  have hCompEq : stageB ∘ stageA = polySamplerDecode rLen S := by
    funext inp
    simp [stageA, stageB, polySamplerDecode, n, g]
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput
      (polySamplerDecode rLen S)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits tComp sComp := by
    simpa only [tComp, sComp, hCompEq] using hB.comp hAexact
  have hTcomp : Turing.MultiTapeTM.PolyBounded inpSz tComp := by
    change Turing.MultiTapeTM.PolyBounded inpSz (fun inp =>
      (inp.1.length + ((inp.1.length + sz inp.1) + (inp.1.length + tK inp.1))) +
        tB (stageA inp))
    apply hATpb.add
    exact Turing.MultiTapeTM.PolyBounded.comp htB hAoutpb
  obtain ⟨c, d, hpoly⟩ := hTcomp.exists_le
  let q₀ : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  refine ⟨q₀, sComp, ?_⟩
  apply hComp.mono_time 1
  intro inp
  have hp := hpoly inp
  change tComp inp ≤ c * (inpSz inp + 1) ^ d at hp
  change tComp inp ≤ 1 * (q₀.eval (inpSz inp) + 1)
  calc
    _ ≤ c * (inpSz inp + 1) ^ d := hp
    _ = q₀.eval (inpSz inp) := by simp [q₀]
    _ ≤ 1 * (q₀.eval (inpSz inp) + 1) := by omega

/-- The optimal coding theorem for polynomial-time samplers: if `x` has positive probability
`D_n(x)` under the sampler `S` on `rLen n` coins, then
`pK^t(x) ≤ 2 size(n) + ⌈-log₂ D_n(x)⌉ + c` for every `t ≥ pT(n)`. -/
theorem exists_probTimeBoundedAt_sampler_le
    {S : ℕ × List Bool → List Bool} {rLen : Polynomial ℕ}
    (hS : Turing.MultiTapeTM.ComputableInPolyTime S
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (pT : Polynomial ℕ) (c : ℕ), ∀ (n t : ℕ) (x : List Bool),
      pT.eval n ≤ t →
      0 < (Cslib.Kolmogorov.samplerLaw (fun m w => S (m, w)) rLen.eval n) x →
      Cslib.Kolmogorov.probTimeBoundedAt t x ≤
        ((2 * Nat.size n + ⌈-Real.logb 2
          ((Cslib.Kolmogorov.samplerLaw (fun m w => S (m, w)) rLen.eval n) x).toReal⌉₊ +
            c : ℕ) : ℕ∞) := by
  obtain ⟨q₀, S_sp, hDecode⟩ := exists_computableInO_polySamplerDecode rLen hS
  obtain ⟨c₁, hLift⟩ := exists_condTimeBoundedAt_le_of_computableInO hDecode
  let c := c₁ + 3
  let growth : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + rLen + Polynomial.C 3
  let pT : Polynomial ℕ :=
    rLen * (rLen + Polynomial.C 2) + rLen +
      Polynomial.C c₁ * (q₀.comp growth + Polynomial.C 1) + Polynomial.C 1
  have hpEval (n : ℕ) :
      rLen.eval n * (rLen.eval n + 2) + rLen.eval n +
        c₁ * (q₀.eval (3 * n + rLen.eval n + 3) + 1) + 1 = pT.eval n := by
    simp [pT, growth, Polynomial.eval_comp]
  have hpStage (n : ℕ) :
      c₁ * (q₀.eval (3 * n + rLen.eval n + 3) + 1) ≤ pT.eval n := by
    rw [← hpEval n]
    omega
  refine ⟨pT, c, ?_⟩
  intro n t x ht hpos
  let L := rLen.eval n
  let k := ⌈-Real.logb 2
    ((Cslib.Kolmogorov.samplerLaw (fun m w => S (m, w)) rLen.eval n) x).toReal⌉₊
  let G : Finset (Cslib.BitString L) :=
    Finset.univ.filter fun z => S (n, List.ofFn z) = x
  have hprob :=
    samplerLaw_two_pow_bound (fun m w => S (m, w)) rLen.eval n x hpos
  have hk : k ≤ L := by simpa [k, L] using hprob.1
  have hGcard : 2 ^ L ≤ 2 ^ k * G.card := by
    simpa [G, k, L] using hprob.2
  have hHashLen : L * (k + 2) + L ≤ t := by
    calc
      L * (k + 2) + L ≤ L * (L + 2) + L := by
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left L (Nat.add_le_add_right hk 2)) L
      _ ≤ pT.eval n := by
        rw [← hpEval n]
        dsimp [L]
        omega
      _ ≤ t := ht
  let H : Finset (Fin t → Bool) := Finset.univ.filter fun r =>
    ∃ v : Cslib.BitString (k + 2), ∃ z ∈ G,
      Cslib.BitString.LinearHash.wordAffineHash L
        ((List.ofFn r).take (L * (k + 2) + L)) (List.ofFn v) = List.ofFn z
  have hHit : 2 * 2 ^ t ≤ 3 * H.card := by
    simpa [H] using
      (two_thirds_le_card_exists_wordAffineHash_take G hGcard hHashLen)
  let Good : Finset (Fin t → Bool) := Finset.univ.filter fun r =>
    condTimeBoundedAt t x (withCoins [] (List.ofFn r)) ≤
      ((2 * Nat.size n + k + c : ℕ) : ℕ∞)
  have hCount : H.card ≤ Good.card := by
    apply Finset.card_le_card
    intro r hr
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with ⟨v, z, hzG, hhash⟩
    let w := Cslib.Encoding.delimit n.bits ++ List.ofFn v
    have hwDecode : decodeBitsNat (Cslib.Encoding.undelimit w) = n := by
      simp [w, decodeBitsNat.eq_def, Cslib.Encoding.undelimit_delimit_append,
        Nat.foldr_bit_bits]
    have hwLength : w.length = 2 * Nat.size n + k + 3 := by
      simp [w, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len];omega
    have hwLengthBound : w.length ≤ 2 * n + L + 3 := by
      rw [hwLength]
      have hnsize := Nat.size_le_self n
      omega
    have hArg : decodeBitsNat (Cslib.Encoding.undelimit w) + w.length ≤
        3 * n + rLen.eval n + 3 := by
      calc
        decodeBitsNat (Cslib.Encoding.undelimit w) + w.length = n + w.length := by
          rw [hwDecode]
        _ ≤ n + (2 * n + L + 3) := by omega
        _ = 3 * n + rLen.eval n + 3 := by dsimp [L]; omega
    let τ := c₁ *
      (q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit w) + w.length) + 1)
    have hτ : τ ≤ t := by
      dsimp [τ]
      calc
        c₁ *
            (q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit w) + w.length) + 1) ≤
            c₁ * (q₀.eval (3 * n + rLen.eval n + 3) + 1) := by
          exact Nat.mul_le_mul_left c₁
            (Nat.add_le_add_right (Polynomial.eval_mono q₀ hArg) 1)
        _ ≤ pT.eval n := hpStage n
        _ ≤ t := ht
    have hRun := hLift w (withCoins [] (List.ofFn r))
    have hz : S (n, List.ofFn z) = x := by
      simpa [G] using (Finset.mem_filter.mp hzG).2
    have hDecodeSpec :=
      polySamplerDecode_withCoins_nil rLen S hk v (List.ofFn r)
    have houtput :
        polySamplerDecode rLen S (w, withCoins [] (List.ofFn r)) = x := by
      rw [hDecodeSpec, hhash]
      exact hz
    have hDescriptionLength : w.length + c₁ = 2 * Nat.size n + k + c := by
      rw [hwLength]
      dsimp [c]
      omega
    calc
      condTimeBoundedAt t x (withCoins [] (List.ofFn r)) =
          condTimeBoundedAt t
            (polySamplerDecode rLen S (w, withCoins [] (List.ofFn r)))
            (withCoins [] (List.ofFn r)) := by rw [houtput]
      _ ≤ condTimeBoundedAt τ
          (polySamplerDecode rLen S (w, withCoins [] (List.ofFn r)))
          (withCoins [] (List.ofFn r)) := condTimeBoundedAt_anti hτ
      _ ≤ ((w.length + c₁ : ℕ) : ℕ∞) := hRun
      _ = ((2 * Nat.size n + k + c : ℕ) : ℕ∞) := by rw [hDescriptionLength]
  have hGood : 2 * 2 ^ t ≤ 3 * Good.card :=
    hHit.trans (Nat.mul_le_mul_left 3 hCount)
  change condProbTimeBoundedAt t x [] ≤ ((2 * Nat.size n + k + c : ℕ) : ℕ∞)
  exact (condProbTimeBoundedAt_le_natCast_iff).2 hGood

/-- The conditional decoder: from `w = delimit n.bits ++ v`, the condition `y` and the coin
string `r` it hashes `v` with a seed read from `r` to a coin sequence `z` of length `rLen n`, and
outputs `S ((n, y), z)`. -/
def condPolySamplerDecode (rLen : Polynomial ℕ) (S : (ℕ × List Bool) × List Bool → List Bool)
    (inp : List Bool × (List Bool × List Bool)) : List Bool :=
  let w := inp.1
  let y := inp.2.1
  let r := inp.2.2
  let n := decodeBitsNat (Cslib.Encoding.undelimit w)
  let L := rLen.eval n
  let v' := (Cslib.Encoding.dropDelimited w).take (L + 2)
  let seed := (r.take (L * (L + 3))).take (L * v'.length + L)
  S ((n, y), Cslib.BitString.LinearHash.wordAffineHash L seed v')

/-- On the description `delimit n.bits ++ v` with `|v| = k + 2 ≤ rLen n + 2`,
`condPolySamplerDecode` hashes `v` with the first `rLen n (k + 2) + rLen n` bits of `r`. -/
theorem condPolySamplerDecode_spec (rLen : Polynomial ℕ)
    (S : (ℕ × List Bool) × List Bool → List Bool) {n k : ℕ} (hk : k ≤ rLen.eval n)
    (v : Cslib.BitString (k + 2)) (y r : List Bool) :
    condPolySamplerDecode rLen S (Cslib.Encoding.delimit n.bits ++ List.ofFn v, (y, r)) =
      S ((n, y), Cslib.BitString.LinearHash.wordAffineHash (rLen.eval n)
        (r.take (rLen.eval n * (k + 2) + rLen.eval n)) (List.ofFn v)) := by
  have hvLen : (List.ofFn v).length ≤ rLen.eval n + 2 := by
    simp
    omega
  have hseedLen : rLen.eval n * (k + 2) + rLen.eval n ≤
      rLen.eval n * (rLen.eval n + 3) := by
    calc
      rLen.eval n * (k + 2) + rLen.eval n ≤
          rLen.eval n * (rLen.eval n + 2) + rLen.eval n := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = rLen.eval n * (rLen.eval n + 3) := by
        simp only [Nat.mul_add]
        omega
  simp only [condPolySamplerDecode, Cslib.Encoding.undelimit_delimit_append,
    decodeBitsNat.eq_def, Nat.foldr_bit_bits, Cslib.Encoding.dropDelimited_delimit_append]
  rw [List.take_of_length_le hvLen]
  rw [List.take_take]
  simp only [List.length_ofFn]
  rw [Nat.min_eq_left hseedLen]

/-- The conditional decoder's preprocessing map is computable with polynomial time and space
bounds in the decoded parameter, condition length, and description length. -/
private theorem exists_computableInO_condPolySamplerDecode_preprocess
    (rLen : Polynomial ℕ) :
    ∃ (T₁ S₁ : List Bool × (List Bool × List Bool) → ℕ),
      Turing.MultiTapeTM.PolyBounded
        (fun inp : List Bool × (List Bool × List Bool) =>
          decodeBitsNat (Cslib.Encoding.undelimit inp.1) + inp.1.length + inp.2.1.length) T₁ ∧
      Turing.MultiTapeTM.PolyBounded
        (fun inp : List Bool × (List Bool × List Bool) =>
          decodeBitsNat (Cslib.Encoding.undelimit inp.1) + inp.1.length + inp.2.1.length) S₁ ∧
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun inp : List Bool × (List Bool × List Bool) =>
          let n := decodeBitsNat (Cslib.Encoding.undelimit inp.1)
          (inp.1, (inp.2.1, (n, inp.2.2.take (rLen.eval n * (rLen.eval n + 3))))))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)))
        T₁ S₁ := by
  let nOfW (w : List Bool) := decodeBitsNat (Cslib.Encoding.undelimit w)
  let nOfInput (inp : List Bool × (List Bool × List Bool)) := nOfW inp.1
  let size (inp : List Bool × (List Bool × List Bool)) :=
    nOfInput inp + inp.1.length + inp.2.1.length
  let inpPairEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    Turing.MultiTapeTM.encBits
  let inpEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let outEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits))
  have hNbin : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => nOfW w) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      List.length List.length := by
    simpa [nOfW, decodeBitsNat.eq_def, Turing.MultiTapeTM.ofBits, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp_linear
        (Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'
          (Turing.MultiTapeTM.ComputableInOWithOutput.id'
            (encMid := Turing.MultiTapeTM.encBits))))
  have hNw : Turing.MultiTapeTM.ComputableInOWithOutput nOfW Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary (fun w => w.length + nOfW w) (fun w => w.length + nOfW w) := by
    simpa [nOfW, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hNbin)
  have hNpair :
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun p : List Bool × List Bool => nOfW p.1)
      inpPairEnc Turing.MultiTapeTM.encUnary
      (fun p => p.1.length + (p.1.length + nOfW p.1))
      (fun p => p.1.length + (p.1.length + nOfW p.1)) := by
    simpa [inpPairEnc, nOfW, Nat.add_assoc, Function.comp_def] using
      hNw.comp (Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  have hMpoly : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => rLen.eval n * (rLen.eval n + 3))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    have hEval := Turing.MultiTapeTM.ComputableInPolyTime.unary_eval rLen
    have hAdd := Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hEval.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 3))
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hEval.prod hAdd)
  obtain ⟨TM, SM, hTM, hSM, hM⟩ := hMpoly.exists_computableInO
  have hTMid : Turing.MultiTapeTM.PolyBounded (fun n : ℕ => n) TM := by
    simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using hTM
  have hSMid : Turing.MultiTapeTM.PolyBounded (fun n : ℕ => n) SM := by
    simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using hSM
  let tNw (w : List Bool) := w.length + nOfW w
  let tNpair (p : List Bool × List Bool) := p.1.length + tNw p.1
  let tMpair (p : List Bool × List Bool) := tNpair p + TM (nOfW p.1)
  let sMpair (p : List Bool × List Bool) := tNpair p + SM (nOfW p.1)
  have hMpair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => rLen.eval (nOfW p.1) * (rLen.eval (nOfW p.1) + 3))
      inpPairEnc Turing.MultiTapeTM.encUnary tMpair sMpair := by
    simpa [inpPairEnc, tMpair, sMpair, tNpair, tNw, nOfW, Function.comp_def] using
      hM.comp hNpair
  let tW (inp : List Bool × (List Bool × List Bool)) := inp.1.length
  let tY (inp : List Bool × (List Bool × List Bool)) := inp.1.length + inp.2.1.length
  let tNfull (inp : List Bool × (List Bool × List Bool)) := tW inp + tNw inp.1
  let tPrefix (inp : List Bool × (List Bool × List Bool)) :=
    tY inp + tMpair (inp.1, inp.2.1)
  let sPrefix (inp : List Bool × (List Bool × List Bool)) :=
    tY inp + sMpair (inp.1, inp.2.1)
  have hW : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => inp.1) inpEnc
      Turing.MultiTapeTM.encBits tW tW := by
    simpa [inpEnc, tW] using Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits)
  have hY : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => inp.2.1) inpEnc
      Turing.MultiTapeTM.encBits tY tY := by
    simpa [inpEnc, tY] using Turing.MultiTapeTM.ComputableInOWithOutput.sndAfterTwoFrames
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hNfull : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => nOfW inp.1) inpEnc
      Turing.MultiTapeTM.encUnary tNfull tNfull := by
    simpa [inpEnc, tNfull, tW, tNw, nOfW, Function.comp_def] using hNw.comp hW
  have hPrefix : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) =>
        inp.2.2.take (rLen.eval (nOfW inp.1) * (rLen.eval (nOfW inp.1) + 3)))
      inpEnc Turing.MultiTapeTM.encBits tPrefix sPrefix := by
    simpa [inpEnc, tPrefix, sPrefix, tY, tMpair, sMpair, tNpair, tNw, nOfW] using
      Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterTwoFrames hMpair
  let T₁ (inp : List Bool × (List Bool × List Bool)) :=
    tW inp + (tY inp + (tNfull inp + tPrefix inp))
  let S₁ (inp : List Bool × (List Bool × List Bool)) :=
    tW inp + (tY inp + (tNfull inp + sPrefix inp))
  have hPrep : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) =>
        (inp.1, (inp.2.1,
          (nOfW inp.1, inp.2.2.take (rLen.eval (nOfW inp.1) * (rLen.eval (nOfW inp.1) + 3))))))
      inpEnc outEnc T₁ S₁ := by
    simpa [inpEnc, outEnc, T₁, S₁, tW, tY, tNfull, tPrefix, sPrefix, tNw, nOfW] using
      hW.prod (hY.prod (hNfull.prod hPrefix))
  have hWlen : Turing.MultiTapeTM.PolyBounded size
      (fun inp : List Bool × (List Bool × List Bool) => inp.1.length) := by
    apply Turing.MultiTapeTM.PolyBounded.mono
      (Turing.MultiTapeTM.PolyBounded.self (size := size))
    intro inp
    simp [size, nOfInput, nOfW]
    omega
  have hYlen : Turing.MultiTapeTM.PolyBounded size
      (fun inp : List Bool × (List Bool × List Bool) => inp.2.1.length) := by
    apply Turing.MultiTapeTM.PolyBounded.mono
      (Turing.MultiTapeTM.PolyBounded.self (size := size))
    intro inp
    simp [size, nOfInput, nOfW]
  have hn : Turing.MultiTapeTM.PolyBounded size nOfInput := by
    apply Turing.MultiTapeTM.PolyBounded.mono
      (Turing.MultiTapeTM.PolyBounded.self (size := size))
    intro inp
    simp [size, nOfInput, nOfW]
    omega
  have hTMn : Turing.MultiTapeTM.PolyBounded size (fun inp => TM (nOfInput inp)) :=
    Turing.MultiTapeTM.PolyBounded.comp hTMid hn
  have hSMn : Turing.MultiTapeTM.PolyBounded size (fun inp => SM (nOfInput inp)) :=
    Turing.MultiTapeTM.PolyBounded.comp hSMid hn
  have hTnw : Turing.MultiTapeTM.PolyBounded size
      (fun inp : List Bool × (List Bool × List Bool) => tNw inp.1) := by
    exact hWlen.add hn
  have hTnfull : Turing.MultiTapeTM.PolyBounded size tNfull := hWlen.add hTnw
  have hTnPair : Turing.MultiTapeTM.PolyBounded size
      (fun inp : List Bool × (List Bool × List Bool) => tNpair (inp.1, inp.2.1)) := by
    exact hWlen.add hTnw
  have hTMpair : Turing.MultiTapeTM.PolyBounded size
      (fun inp : List Bool × (List Bool × List Bool) => tMpair (inp.1, inp.2.1)) :=
    hTnPair.add hTMn
  have hSMpair : Turing.MultiTapeTM.PolyBounded size
      (fun inp : List Bool × (List Bool × List Bool) => sMpair (inp.1, inp.2.1)) :=
    hTnPair.add hSMn
  have hTPrefix : Turing.MultiTapeTM.PolyBounded size tPrefix := by
    simpa [tPrefix, tY, Nat.add_assoc] using hWlen.add (hYlen.add hTMpair)
  have hSPrefix : Turing.MultiTapeTM.PolyBounded size sPrefix := by
    simpa [sPrefix, tY, Nat.add_assoc] using hWlen.add (hYlen.add hSMpair)
  have hT₁ : Turing.MultiTapeTM.PolyBounded size T₁ := by
    simpa [T₁, tW, tY, Nat.add_assoc] using
      hWlen.add (hWlen.add (hYlen.add (hTnfull.add hTPrefix)))
  have hS₁ : Turing.MultiTapeTM.PolyBounded size S₁ := by
    simpa [S₁, tW, tY, Nat.add_assoc] using
      hWlen.add (hWlen.add (hYlen.add (hTnfull.add hSPrefix)))
  exact ⟨T₁, S₁, by simpa [size, nOfInput] using hT₁,
    by simpa [size, nOfInput] using hS₁, hPrep⟩

/-- From the preprocessed input, the affine hash and conditional sampler can be evaluated in
polynomial time. -/
private theorem exists_computableInO_condPolySamplerDecode_postprocess
    {S : (ℕ × List Bool) × List Bool → List Bool} (rLen : Polynomial ℕ)
    (hS : Turing.MultiTapeTM.ComputableInPolyTime S
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) =>
        S ((p.2.2.1, p.2.1), Cslib.BitString.LinearHash.wordAffineHash
          (rLen.eval p.2.2.1)
          (p.2.2.2.take (rLen.eval p.2.2.1 *
            ((Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2)).length +
              rLen.eval p.2.2.1))
          ((Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2))))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)))
      Turing.MultiTapeTM.encBits := by
  let encStage := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits))
  have hW : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) => p.1) encStage
      Turing.MultiTapeTM.encBits := by fun_prop
  have hY : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) => p.2.1) encStage
      Turing.MultiTapeTM.encBits := by fun_prop
  have hN : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) => p.2.2.1) encStage
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hR : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) => p.2.2.2) encStage
      Turing.MultiTapeTM.encBits := by fun_prop
  have hL : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) => rLen.eval p.2.2.1)
      encStage Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval rLen).comp hN
  have hv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) =>
        (Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2))
      encStage Turing.MultiTapeTM.encBits := by
    apply Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput
    · exact (Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.comp hW)
    · exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
        (hL.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
  have hSeedLength : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) =>
        rLen.eval p.2.2.1 *
          ((Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2)).length +
            rLen.eval p.2.2.1)
      encStage Turing.MultiTapeTM.encUnary := by
    have hVLen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hv
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hL.prod hVLen)).prod hL)
  have hSeed : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) =>
        p.2.2.2.take (rLen.eval p.2.2.1 *
          ((Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2)).length +
            rLen.eval p.2.2.1))
      encStage Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hR hSeedLength
  have hHash := Cslib.BitString.LinearHash.computableInPolyTime_wordAffineHash hL hSeed hv
  have hNY : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (List Bool × (ℕ × List Bool)) =>
        (p.2.2.1, p.2.1)) encStage
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.prod hN hY
  exact hS.comp (Turing.MultiTapeTM.ComputableInPolyTime.prod hNY hHash)

/-- For a polynomial-time conditional sampler `S`, `condPolySamplerDecode rLen S` is computable
in time polynomial in `n + |w| + |y|`, where `n` is decoded from `w`, independently of the length
of the coin string. -/
theorem exists_computableInO_condPolySamplerDecode
    {S : (ℕ × List Bool) × List Bool → List Bool} (rLen : Polynomial ℕ)
    (hS : Turing.MultiTapeTM.ComputableInPolyTime S
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (q₀ : Polynomial ℕ) (S_sp : List Bool × (List Bool × List Bool) → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput (condPolySamplerDecode rLen S)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits
        (fun inp => q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
          inp.1.length + inp.2.1.length))
        S_sp := by
  let size (inp : List Bool × (List Bool × List Bool)) :=
    decodeBitsNat (Cslib.Encoding.undelimit inp.1) + inp.1.length + inp.2.1.length
  let prep (inp : List Bool × (List Bool × List Bool)) :=
    (inp.1, (inp.2.1,
      (decodeBitsNat (Cslib.Encoding.undelimit inp.1),
        inp.2.2.take (rLen.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1)) *
          (rLen.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1)) + 3)))))
  let post (p : List Bool × (List Bool × (ℕ × List Bool))) :=
    S ((p.2.2.1, p.2.1), Cslib.BitString.LinearHash.wordAffineHash
      (rLen.eval p.2.2.1)
      (p.2.2.2.take (rLen.eval p.2.2.1 *
        ((Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2)).length +
          rLen.eval p.2.2.1))
      ((Cslib.Encoding.dropDelimited p.1).take (rLen.eval p.2.2.1 + 2)))
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let encStage := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits))
  obtain ⟨TA, SA, hTA, hSA, hPrep⟩ :=
    exists_computableInO_condPolySamplerDecode_preprocess rLen
  have hPrep' : Turing.MultiTapeTM.ComputableInOWithOutput prep encInput encStage TA SA := by
    simpa [prep, encInput, encStage] using hPrep
  have hPostPT : Turing.MultiTapeTM.ComputableInPolyTime post encStage
      Turing.MultiTapeTM.encBits := by
    simpa [post, encStage] using
      exists_computableInO_condPolySamplerDecode_postprocess rLen hS
  obtain ⟨TB, SB, hTB, hSB, hPost⟩ := hPostPT.exists_computableInO
  have hOutLen : Turing.MultiTapeTM.PolyBounded size
      (fun inp => (encStage (prep inp)).length) := by
    obtain ⟨c, hc⟩ := hPrep'.length_le
    have hSplus : Turing.MultiTapeTM.PolyBounded size (fun inp => SA inp + 1) :=
      hSA.add (Turing.MultiTapeTM.PolyBounded.const 1)
    exact ((Turing.MultiTapeTM.PolyBounded.const c).mul hSplus).mono hc
  have hTB' : Turing.MultiTapeTM.PolyBounded size (fun inp => TB (prep inp)) :=
    Turing.MultiTapeTM.PolyBounded.comp hTB hOutLen
  have hSB' : Turing.MultiTapeTM.PolyBounded size (fun inp => SB (prep inp)) :=
    Turing.MultiTapeTM.PolyBounded.comp hSB hOutLen
  have hTtotal : Turing.MultiTapeTM.PolyBounded size
      (fun inp => TA inp + TB (prep inp)) := hTA.add hTB'
  have hStotal : Turing.MultiTapeTM.PolyBounded size
      (fun inp => SA inp + SB (prep inp)) := hSA.add hSB'
  obtain ⟨cT, dT, hcT⟩ := hTtotal.exists_le
  obtain ⟨cS, dS, hcS⟩ := hStotal.exists_le
  let c := max cT cS
  let d := max dT dS
  let q₀ : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hqEval (m : ℕ) : q₀.eval m = c * (m + 1) ^ d := by
    simp [q₀]
  have hComp := hPost.comp hPrep'
  have hDecoder : Turing.MultiTapeTM.ComputableInOWithOutput
      (condPolySamplerDecode rLen S) encInput Turing.MultiTapeTM.encBits
      (fun inp => TA inp + TB (prep inp)) (fun inp => SA inp + SB (prep inp)) := by
    have heq (inp : List Bool × (List Bool × List Bool)) :
        post (prep inp) = condPolySamplerDecode rLen S inp := by
      rfl
    exact hComp.of_enc_eq fun inp => by
      simp only [Function.comp_apply]
      rw [← heq inp]
  refine ⟨q₀, fun inp => q₀.eval (size inp), hDecoder.mono_le ?_ ?_⟩
  · intro inp
    rw [hqEval]
    calc
      TA inp + TB (prep inp) ≤ cT * (size inp + 1) ^ dT := hcT inp
      _ ≤ c * (size inp + 1) ^ d := Nat.mul_le_mul
        (Nat.le_max_left _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  · intro inp
    rw [hqEval]
    calc
      SA inp + SB (prep inp) ≤ cS * (size inp + 1) ^ dS := hcS inp
      _ ≤ c * (size inp + 1) ^ d := Nat.mul_le_mul
        (Nat.le_max_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))

/-- The conditional coding theorem: if `x` has positive probability `D_{n,y}(x)` under the
sampler `S ((n, y), ·)` on `rLen n` coins, then
`pK^t(x | y) ≤ 2 size(n) + ⌈-log₂ D_{n,y}(x)⌉ + c` for every `t ≥ pT(n + |y|)`. -/
theorem exists_condProbTimeBoundedAt_sampler_le
    {S : (ℕ × List Bool) × List Bool → List Bool} {rLen : Polynomial ℕ}
    (hS : Turing.MultiTapeTM.ComputableInPolyTime S
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    ∃ (pT : Polynomial ℕ) (c : ℕ), ∀ (n t : ℕ) (x y : List Bool),
      pT.eval (n + y.length) ≤ t →
      0 < (Cslib.Kolmogorov.samplerLaw (fun m w => S ((m, y), w)) rLen.eval n) x →
      Cslib.Kolmogorov.condProbTimeBoundedAt t x y ≤
        ((2 * Nat.size n + ⌈-Real.logb 2
          ((Cslib.Kolmogorov.samplerLaw (fun m w => S ((m, y), w)) rLen.eval n) x).toReal⌉₊ +
            c : ℕ) : ℕ∞) := by
  obtain ⟨q₀, S_sp, hDecode⟩ := exists_computableInO_condPolySamplerDecode rLen hS
  obtain ⟨c₁, hLift⟩ :=
    exists_condTimeBoundedAt_withCoins_le_of_computableInO hDecode
  let c := c₁ + 3
  let growth : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + rLen + Polynomial.C 3
  let pT : Polynomial ℕ :=
    rLen * (rLen + Polynomial.C 2) + rLen +
      Polynomial.C c₁ * (q₀.comp growth + Polynomial.C 1) + Polynomial.C 1
  have hpEval (N : ℕ) :
      rLen.eval N * (rLen.eval N + 2) + rLen.eval N +
        c₁ * (q₀.eval (4 * N + rLen.eval N + 3) + 1) + 1 = pT.eval N := by
    simp [pT, growth, Polynomial.eval_comp]
  have hpStage (N : ℕ) :
      c₁ * (q₀.eval (4 * N + rLen.eval N + 3) + 1) ≤ pT.eval N := by
    rw [← hpEval N]
    omega
  refine ⟨pT, c, ?_⟩
  intro n t x y ht hpos
  let N := n + y.length
  let L := rLen.eval n
  let k := ⌈-Real.logb 2
    ((Cslib.Kolmogorov.samplerLaw (fun m w => S ((m, y), w)) rLen.eval n) x).toReal⌉₊
  let G : Finset (Cslib.BitString L) :=
    Finset.univ.filter fun z => S ((n, y), List.ofFn z) = x
  have hprob := samplerLaw_two_pow_bound (fun m w => S ((m, y), w)) rLen.eval n x hpos
  have hk : k ≤ L := by simpa [k, L] using hprob.1
  have hGcard : 2 ^ L ≤ 2 ^ k * G.card := by
    simpa [G, k, L] using hprob.2
  have hN : n ≤ N := by dsimp [N]; omega
  have hLN : L ≤ rLen.eval N := by
    dsimp [L]
    exact Polynomial.eval_mono rLen hN
  have hLN' : L ≤ rLen.eval (n + y.length) := by
    simpa [N] using hLN
  have hHashLen : L * (k + 2) + L ≤ t := by
    calc
      L * (k + 2) + L ≤ L * (L + 2) + L := by
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left L (Nat.add_le_add_right hk 2)) L
      _ ≤ rLen.eval N * (rLen.eval N + 2) + rLen.eval N := by
        exact Nat.add_le_add
          (Nat.mul_le_mul hLN (Nat.add_le_add_right hLN 2)) hLN
      _ ≤ pT.eval N := by
        rw [← hpEval N]
        omega
      _ ≤ t := ht
  let H : Finset (Fin t → Bool) := Finset.univ.filter fun r =>
    ∃ v : Cslib.BitString (k + 2), ∃ z ∈ G,
      Cslib.BitString.LinearHash.wordAffineHash L
        ((List.ofFn r).take (L * (k + 2) + L)) (List.ofFn v) = List.ofFn z
  have hHit : 2 * 2 ^ t ≤ 3 * H.card := by
    simpa [H] using
      (two_thirds_le_card_exists_wordAffineHash_take G hGcard hHashLen)
  let Good : Finset (Fin t → Bool) := Finset.univ.filter fun r =>
    condTimeBoundedAt t x (withCoins y (List.ofFn r)) ≤
      ((2 * Nat.size n + k + c : ℕ) : ℕ∞)
  have hCount : H.card ≤ Good.card := by
    apply Finset.card_le_card
    intro r hr
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with ⟨v, z, hzG, hhash⟩
    let w := Cslib.Encoding.delimit n.bits ++ List.ofFn v
    have hwDecode : decodeBitsNat (Cslib.Encoding.undelimit w) = n := by
      simp [w, decodeBitsNat.eq_def, Cslib.Encoding.undelimit_delimit_append,
        Nat.foldr_bit_bits]
    have hwLength : w.length = 2 * Nat.size n + k + 3 := by
      simp [w, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len];omega
    have hwLengthBound : w.length ≤ 2 * n + L + 3 := by
      rw [hwLength]
      have hnsize := Nat.size_le_self n
      omega
    have hArg : decodeBitsNat (Cslib.Encoding.undelimit w) + w.length + y.length ≤
        4 * N + rLen.eval N + 3 := by
      calc
        decodeBitsNat (Cslib.Encoding.undelimit w) + w.length + y.length =
            n + w.length + y.length := by rw [hwDecode]
        _ ≤ n + (2 * n + L + 3) + y.length := by omega
        _ ≤ 4 * N + rLen.eval N + 3 := by
          dsimp [N]
          have hLengthEval : L ≤ rLen.eval (n + y.length) := hLN'
          have := hwLengthBound
          omega
    let τ := c₁ *
      (q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit w) + w.length + y.length) + 1)
    have hτ : τ ≤ t := by
      dsimp [τ]
      calc
        c₁ *
            (q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit w) + w.length + y.length) + 1) ≤
            c₁ * (q₀.eval (4 * N + rLen.eval N + 3) + 1) := by
          exact Nat.mul_le_mul_left c₁
            (Nat.add_le_add_right (Polynomial.eval_mono q₀ hArg) 1)
        _ ≤ pT.eval N := hpStage N
        _ ≤ t := ht
    have hRun := hLift w y (List.ofFn r) τ (by rfl)
    have hz : S ((n, y), List.ofFn z) = x := by
      simpa [G] using (Finset.mem_filter.mp hzG).2
    have hDecodeSpec := condPolySamplerDecode_spec rLen S hk v y (List.ofFn r)
    have houtput : condPolySamplerDecode rLen S (w, (y, List.ofFn r)) = x := by
      rw [hDecodeSpec, hhash]
      exact hz
    have hDescriptionLength : w.length + c₁ = 2 * Nat.size n + k + c := by
      rw [hwLength]
      dsimp [c]
      omega
    calc
      condTimeBoundedAt t x (withCoins y (List.ofFn r)) =
          condTimeBoundedAt t
            (condPolySamplerDecode rLen S (w, (y, List.ofFn r)))
            (withCoins y (List.ofFn r)) := by rw [houtput]
      _ ≤ condTimeBoundedAt τ
          (condPolySamplerDecode rLen S (w, (y, List.ofFn r)))
          (withCoins y (List.ofFn r)) := condTimeBoundedAt_anti hτ
      _ ≤ ((w.length + c₁ : ℕ) : ℕ∞) := hRun
      _ = ((2 * Nat.size n + k + c : ℕ) : ℕ∞) := by rw [hDescriptionLength]
  have hGood : 2 * 2 ^ t ≤ 3 * Good.card :=
    hHit.trans (Nat.mul_le_mul_left 3 hCount)
  exact (condProbTimeBoundedAt_le_natCast_iff).2 hGood

end Cslib.Kolmogorov

namespace Cslib.Complexity

/-- The optimal coding theorem for polynomial-time samplable ensembles: if `D_n(x) > 0`, then
`pK^t(x) ≤ 2 size(n) + ⌈-log₂ D_n(x)⌉ + c` for every `t ≥ pT(n)`. -/
theorem Ensemble.PSamp.exists_probTimeBoundedAt_le
    {D : Ensemble} (hD : D.PSamp) :
    ∃ (pT : Polynomial ℕ) (c : ℕ), ∀ (n t : ℕ) (x : List Bool),
      pT.eval n ≤ t →
      0 < D.dist n x →
      Cslib.Kolmogorov.probTimeBoundedAt t x ≤
        ((2 * Nat.size n + ⌈-Real.logb 2 (D.dist n x).toReal⌉₊ + c : ℕ) : ℕ∞) := by
  obtain ⟨prog, hPPT, hdist⟩ := hD
  obtain ⟨c₀, d₀, evaluate, heval, _, hlaw⟩ :=
    Cslib.Probability.IsPPTOn.exists_total_seeded_evaluator hPPT
  let rLen : Polynomial ℕ := Polynomial.C c₀ * (Polynomial.X + 1) ^ d₀
  have hrLen (n : ℕ) : rLen.eval n = c₀ * (n + 1) ^ d₀ := by
    simp [rLen]
  have hinputLen (n : ℕ) : (Turing.MultiTapeTM.encUnary n).length = n := by
    simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  have hbudget (n : ℕ) :
      c₀ * ((Turing.MultiTapeTM.encUnary n).length + 1) ^ d₀ ≤ rLen.eval n := by
    rw [hinputLen n, hrLen n]
  have hlaw' (n : ℕ) :
      ProbComp.eval (prog n) =
        (Cslib.BitString.uniformList (rLen.eval n)).map (evaluate n) :=
    hlaw n (rLen.eval n) (hbudget n)
  have hdist' (n : ℕ) :
      Cslib.Kolmogorov.samplerLaw evaluate rLen.eval n = D.dist n := by
    calc
      Cslib.Kolmogorov.samplerLaw evaluate rLen.eval n =
          (Cslib.BitString.uniformList (rLen.eval n)).map (evaluate n) := rfl
      _ = ProbComp.eval (prog n) := (hlaw' n).symm
      _ = D.dist n := hdist n
  obtain ⟨pT, c, hbound⟩ :=
    Cslib.Kolmogorov.exists_probTimeBoundedAt_sampler_le
      (S := fun p : ℕ × List Bool => evaluate p.1 p.2) (rLen := rLen) heval
  refine ⟨pT, c, fun n t x ht hpos => ?_⟩
  have hpos' := hpos
  rw [← hdist' n] at hpos'
  have hb := hbound n t x ht hpos'
  rw [← hdist' n]
  exact hb

end Cslib.Complexity

namespace Cslib.Kolmogorov

/-! ### Samplers with an arbitrary time bound -/

/-- The hash stage for general coin evaluators: from `w = delimit n.bits ++ delimit L.bits ++ v`
and the condition `u = withCoins [] r` it hashes `v` with a seed read from `r` to a word `z` of
length `L`, and outputs `(n, z)`. -/
def genHashStage (inp : List Bool × List Bool) : ℕ × List Bool :=
  let w := inp.1
  let u := inp.2
  let n := decodeBitsNat (Cslib.Encoding.undelimit w)
  let L := decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  let v' := (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w)).take (L + 2)
  let uPref := u.take (L * (L + 3) + 1)
  let seed := (uPref.drop 1).take (L * v'.length + L)
  (n, Cslib.BitString.LinearHash.wordAffineHash L seed v')

/-- On the description `delimit n.bits ++ delimit L.bits ++ v` with `|v| = k + 2 ≤ L + 2` and the
condition `withCoins [] r`, `genHashStage` hashes `v` with the first `L (k + 2) + L` bits of `r`. -/
theorem genHashStage_withCoins_nil {n L k : ℕ} (hk : k ≤ L) (v : Cslib.BitString (k + 2))
    (r : List Bool) :
    genHashStage (Cslib.Encoding.delimit n.bits ++ Cslib.Encoding.delimit L.bits ++ List.ofFn v,
        withCoins [] r) =
      (n, Cslib.BitString.LinearHash.wordAffineHash L (r.take (L * (k + 2) + L))
        (List.ofFn v)) := by
  have hvLen : (List.ofFn v).length ≤ L + 2 := by
    simp
    omega
  have hseedLen : L * (k + 2) + L ≤ L * (L + 3) := by
    calc
      L * (k + 2) + L ≤ L * (L + 2) + L := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left L (by omega)) L
      _ = L * (L + 3) := by
        simp only [Nat.mul_add]
        omega
  simp only [genHashStage, List.append_assoc,
    Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, decodeBitsNat.eq_def,
    Nat.foldr_bit_bits, withCoins, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.delimit_nil]
  rw [List.take_of_length_le hvLen]
  simp only [List.singleton_append]
  rw [List.take_succ_cons]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.take_take, List.length_ofFn, Nat.min_eq_left hseedLen]

/-- Composition of a polynomially bounded computation with a polynomial-time map has polynomial
time and space bounds in the original input size. -/
private theorem computableInO_comp_of_polyTime
    {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : β → γ} {N : α → ℕ}
    (q : Polynomial ℕ)
    (hpre : Turing.MultiTapeTM.ComputableInOWithOutput f encA encB
      (fun a => q.eval (N a)) (fun a => q.eval (N a)))
    (hpost : Turing.MultiTapeTM.ComputableInPolyTime g encB encC) :
    ∃ r : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput (g ∘ f) encA encC
        (fun a => r.eval (N a)) (fun a => r.eval (N a)) := by
  obtain ⟨T, S, hT, hS, hO⟩ := hpost.exists_computableInO
  obtain ⟨cT, dT, hTle⟩ := hT.exists_le
  obtain ⟨cS, dS, hSle⟩ := hS.exists_le
  obtain ⟨cL, hLen⟩ := hpre.length_le
  let bT : Polynomial ℕ := Polynomial.C cT * (Polynomial.C cL * (q + 1) + 1) ^ dT
  let bS : Polynomial ℕ := Polynomial.C cS * (Polynomial.C cL * (q + 1) + 1) ^ dS
  have hTb (a : α) : T (f a) ≤ bT.eval (N a) := by
    calc
      T (f a) ≤ cT * ((encB (f a)).length + 1) ^ dT := hTle (f a)
      _ ≤ cT * (cL * (q.eval (N a) + 1) + 1) ^ dT := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have hh := hLen a
        change (encB (f a)).length ≤ cL * (q.eval (N a) + 1) at hh
        omega
      _ = bT.eval (N a) := by
        simp [bT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hSb (a : α) : S (f a) ≤ bS.eval (N a) := by
    calc
      S (f a) ≤ cS * ((encB (f a)).length + 1) ^ dS := hSle (f a)
      _ ≤ cS * (cL * (q.eval (N a) + 1) + 1) ^ dS := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have hh := hLen a
        change (encB (f a)).length ≤ cL * (q.eval (N a) + 1) at hh
        omega
      _ = bS.eval (N a) := by
        simp [bS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hcomp := hO.comp hpre
  let r : Polynomial ℕ := q + bT + bS
  refine ⟨r, ?_⟩
  apply hcomp.mono_le
  · intro a
    have hh := hTb a
    simp [r, Polynomial.eval_add]
    omega
  · intro a
    have hh := hSb a
    simp [r, Polynomial.eval_add]
    omega


/-- The preprocessing map for `genHashStage` decodes its two headers and copies the coin prefix
needed by the hash, with bounds independent of the remaining coin length. -/
private theorem exists_computableInO_genHashStage_preprocess :
    ∃ (q : Polynomial ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun inp : List Bool × List Bool =>
          let n := decodeBitsNat (Cslib.Encoding.undelimit inp.1)
          let L := decodeBitsNat
            (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1))
          (inp.1, (n, (L, inp.2.take (L * (L + 3) + 1)))))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)))
        (fun inp => q.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
          decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1)) +
          inp.1.length))
        (fun inp => q.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
          decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1)) +
          inp.1.length)) := by
  let nD : List Bool → ℕ := fun w => decodeBitsNat (Cslib.Encoding.undelimit w)
  let lD : List Bool → ℕ := fun w =>
    decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  let sizeN (w : List Bool) := nD w + w.length
  let sizeL (w : List Bool) := lD w + w.length
  let qLin : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + 1)
  have hNraw0 := Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp
    (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp
      (Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'
        (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := Turing.MultiTapeTM.encBits))))
  have hNraw : Turing.MultiTapeTM.ComputableInOWithOutput nD Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary
      (fun w => w.length + (Cslib.Encoding.undelimit w).length + nD w)
      (fun w => w.length + (Cslib.Encoding.undelimit w).length + nD w) := by
    convert hNraw0.of_enc_eq (encC := Turing.MultiTapeTM.encUnary) (g := nD)
      (fun w => by simp [nD, decodeBitsNat.eq_def, Turing.MultiTapeTM.ofBits]) using 1 <;>
      simp [nD, decodeBitsNat.eq_def, Turing.MultiTapeTM.ofBits]
  have hN : Turing.MultiTapeTM.ComputableInOWithOutput nD Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary (fun w => qLin.eval (sizeN w))
      (fun w => qLin.eval (sizeN w)) := by
    apply hNraw.mono_le
    · intro w
      have hlen := Turing.MultiTapeTM.length_undelimit_le w
      change w.length + (Cslib.Encoding.undelimit w).length + nD w ≤
        qLin.eval (sizeN w)
      simp [qLin, sizeN]
      omega
    · intro w
      have hlen := Turing.MultiTapeTM.length_undelimit_le w
      change w.length + (Cslib.Encoding.undelimit w).length + nD w ≤
        qLin.eval (sizeN w)
      simp [qLin, sizeN]
      omega
  have hLraw0 := Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp
    (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp
      (Turing.MultiTapeTM.ComputableInOWithOutput.undelimit'
        (Turing.MultiTapeTM.ComputableInOWithOutput.dropDelimited'
          (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := Turing.MultiTapeTM.encBits)))))
  have hLraw : Turing.MultiTapeTM.ComputableInOWithOutput lD Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary
      (fun w => w.length + (Cslib.Encoding.undelimit
        (Cslib.Encoding.dropDelimited w)).length + lD w)
      (fun w => w.length + (Cslib.Encoding.undelimit
        (Cslib.Encoding.dropDelimited w)).length + lD w) := by
    convert hLraw0.of_enc_eq (encC := Turing.MultiTapeTM.encUnary) (g := lD)
      (fun w => by simp [lD, decodeBitsNat.eq_def, Turing.MultiTapeTM.ofBits]) using 1 <;>
      simp [lD, decodeBitsNat.eq_def, Turing.MultiTapeTM.ofBits]
  have hL : Turing.MultiTapeTM.ComputableInOWithOutput lD Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary (fun w => qLin.eval (sizeL w))
      (fun w => qLin.eval (sizeL w)) := by
    apply hLraw.mono_le
    · intro w
      have h1 := Turing.MultiTapeTM.length_undelimit_le (Cslib.Encoding.dropDelimited w)
      have h2 := Turing.MultiTapeTM.length_dropDelimited_le w
      change w.length + (Cslib.Encoding.undelimit
        (Cslib.Encoding.dropDelimited w)).length + lD w ≤ qLin.eval (sizeL w)
      simp [qLin, sizeL]
      omega
    · intro w
      have h1 := Turing.MultiTapeTM.length_undelimit_le (Cslib.Encoding.dropDelimited w)
      have h2 := Turing.MultiTapeTM.length_dropDelimited_le w
      change w.length + (Cslib.Encoding.undelimit
        (Cslib.Encoding.dropDelimited w)).length + lD w ≤ qLin.eval (sizeL w)
      simp [qLin, sizeL]
      omega
  let pM : Polynomial ℕ := Polynomial.X * (Polynomial.X + Polynomial.C 3) + Polynomial.C 1
  let mNat (l : ℕ) := l * (l + 3) + 1
  let m (w : List Bool) := mNat (lD w)
  have hMpoly : Turing.MultiTapeTM.ComputableInPolyTime mNat Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary := by
    have h := Turing.MultiTapeTM.ComputableInPolyTime.unary_eval pM
    simpa [mNat, pM] using h
  obtain ⟨qM, hM⟩ := computableInO_comp_of_polyTime qLin hL hMpoly
  have hW : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × List Bool => inp.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits (fun inp => inp.1.length) (fun inp => inp.1.length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hNpair := hN.comp hW
  have hLpair := hL.comp hW
  have hPrefix := Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterFrame hM
  have hRest := hNpair.prod (hLpair.prod hPrefix)
  have hOut := hW.prod hRest
  let qStage : Polynomial ℕ := Polynomial.C 1 + Polynomial.C 4 * Polynomial.X +
    qLin + qLin + qM
  refine ⟨qStage, ?_⟩
  apply hOut.mono_le
  · intro inp
    have hnle : qLin.eval (sizeN inp.1) ≤ qLin.eval
        (nD inp.1 + lD inp.1 + inp.1.length) :=
      Polynomial.eval_mono qLin (by simp [sizeN])
    have hLle : qLin.eval (sizeL inp.1) ≤ qLin.eval
        (nD inp.1 + lD inp.1 + inp.1.length) :=
      Polynomial.eval_mono qLin (by simp [sizeL])
    have hmle : qM.eval (sizeL inp.1) ≤ qM.eval
        (nD inp.1 + lD inp.1 + inp.1.length) :=
      Polynomial.eval_mono qM (by simp [sizeL])
    simp only [sizeN, nD, lD, sizeL] at hnle hLle hmle
    simp only [eq_natCast, Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Turing.MultiTapeTM.encBits_apply,
      Nat.cast_one, ge_iff_le, sizeN, nD, qLin, sizeL, lD, qStage]
    omega
  · intro inp
    have hnle : qLin.eval (sizeN inp.1) ≤ qLin.eval
        (nD inp.1 + lD inp.1 + inp.1.length) :=
      Polynomial.eval_mono qLin (by simp [sizeN])
    have hLle : qLin.eval (sizeL inp.1) ≤ qLin.eval
        (nD inp.1 + lD inp.1 + inp.1.length) :=
      Polynomial.eval_mono qLin (by simp [sizeL])
    have hmle : qM.eval (sizeL inp.1) ≤ qM.eval
        (nD inp.1 + lD inp.1 + inp.1.length) :=
      Polynomial.eval_mono qM (by simp [sizeL])
    simp only [sizeN, nD, lD, sizeL] at hnle hLle hmle
    simp only [eq_natCast, Nat.cast_ofNat, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Turing.MultiTapeTM.encBits_apply,
      Nat.cast_one, ge_iff_le, sizeN, nD, qLin, sizeL, lD, qStage]
    omega

/-- On the prepared input, the bounded description suffix, affine-hash seed, and hash output can
be computed in polynomial time. -/
private theorem computableInPolyTime_genHashStageCore :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × (ℕ × (ℕ × List Bool)) =>
        let v := (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited p.1)).take
          (p.2.2.1 + 2)
        let seed := (p.2.2.2.drop 1).take (p.2.2.1 * v.length + p.2.2.1)
        (p.2.1, Cslib.BitString.LinearHash.wordAffineHash p.2.2.1 seed v))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
  fun_prop


/-- `genHashStage` is computable in time polynomial in `n + L + |w|`, where `n` and `L` are
decoded from `w`, independently of the condition. -/
theorem exists_computableInO_genHashStage :
    ∃ (q₁ : Polynomial ℕ) (S₁ : List Bool × List Bool → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput genHashStage
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        (fun inp => q₁.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
          decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1)) +
          inp.1.length))
        S₁ := by
  let pre : List Bool × List Bool →
      List Bool × (ℕ × (ℕ × List Bool)) := fun inp =>
    (inp.1,
      (decodeBitsNat (Cslib.Encoding.undelimit inp.1),
        (decodeBitsNat (Cslib.Encoding.undelimit
          (Cslib.Encoding.dropDelimited inp.1)),
          inp.2.take
            (decodeBitsNat (Cslib.Encoding.undelimit
              (Cslib.Encoding.dropDelimited inp.1)) *
              (decodeBitsNat (Cslib.Encoding.undelimit
                (Cslib.Encoding.dropDelimited inp.1)) + 3) + 1))))
  let core : List Bool × (ℕ × (ℕ × List Bool)) → ℕ × List Bool := fun p =>
    let v := (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited p.1)).take
      (p.2.2.1 + 2)
    let seed := (p.2.2.2.drop 1).take (p.2.2.1 * v.length + p.2.2.1)
    (p.2.1, Cslib.BitString.LinearHash.wordAffineHash p.2.2.1 seed v)
  let N (inp : List Bool × List Bool) :=
    decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
      decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1)) +
      inp.1.length
  obtain ⟨q, hpre⟩ := exists_computableInO_genHashStage_preprocess
  obtain ⟨q₁, hcomp⟩ := computableInO_comp_of_polyTime q hpre
    computableInPolyTime_genHashStageCore
  refine ⟨q₁, fun inp => q₁.eval (N inp), ?_⟩
  have hEq : core ∘ pre = genHashStage := by
    funext inp
    rfl
  rw [← hEq]
  simpa only [N] using hcomp

/-- The coding theorem for coin evaluators with an arbitrary time bound: let `A n` run in time
`O(T n)` on coin words of length `L n ≤ T n`, with `n ≤ T n`. If
`2^(L n) ≤ 2^k · #{z ∈ {0,1}^(L n) | A n z = x}`, then
`pK^t(x) ≤ k + 4 size(T n) + c` for every `t ≥ c (T n + 1)^c`. -/
theorem exists_probTimeBoundedAt_le_of_coinEvaluator
    {A : ℕ → List Bool → List Bool} {L T : ℕ → ℕ} {TA SA : ℕ × List Bool → ℕ}
    (hA : Turing.MultiTapeTM.ComputableInOWithOutput (fun q : ℕ × List Bool => A q.1 q.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits TA SA)
    (hTA : ∀ n (z : List Bool), z.length = L n → TA (n, z) ≤ T n)
    (hL : ∀ n, L n ≤ T n) (hn : ∀ n, n ≤ T n) :
    ∃ c : ℕ, ∀ (n k t : ℕ) (x : List Bool),
      c * (T n + 1) ^ c ≤ t →
      2 ^ L n ≤ 2 ^ k * (Finset.univ.filter fun z : Fin (L n) → Bool =>
        A n (List.ofFn z) = x).card →
      probTimeBoundedAt t x ≤ ((k + 4 * Nat.size (T n) + c : ℕ) : ℕ∞) := by
  obtain ⟨q₁, S₁, hStage⟩ := exists_computableInO_genHashStage
  let F : List Bool × List Bool → List Bool := fun p =>
    A (genHashStage p).1 (genHashStage p).2
  let Tcomp : List Bool × List Bool → ℕ := fun p =>
    q₁.eval (decodeBitsNat (Cslib.Encoding.undelimit p.1) +
      decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited p.1)) + p.1.length) +
      TA (genHashStage p)
  let Scomp : List Bool × List Bool → ℕ := fun p => S₁ p + SA (genHashStage p)
  have hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits Tcomp Scomp := by
    simpa [F, Tcomp, Scomp, Function.comp_def] using hA.comp hStage
  obtain ⟨c₁, hLift⟩ := exists_condTimeBoundedAt_le_of_computableInO hF
  let pLin : Polynomial ℕ := Polynomial.C 7 * Polynomial.X + Polynomial.C 4
  let pRun : Polynomial ℕ :=
    Polynomial.C c₁ * ((q₁.comp pLin) + Polynomial.X + Polynomial.C 1)
  have hEvalRun (m : ℕ) : pRun.eval m =
      c₁ * (q₁.eval (7 * m + 4) + m + 1) := by
    simp [pRun, pLin, Polynomial.eval_comp]
  have hRunPoly : Turing.MultiTapeTM.PolyBounded T
      (fun n => c₁ * (q₁.eval (7 * T n + 4) + T n + 1)) := by
    apply Turing.MultiTapeTM.PolyBounded.mono
      (Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded T
        (Cslib.PolynomiallyBounded.polynomial_eval pRun))
    intro n
    rw [hEvalRun]
  obtain ⟨c₂, d₂, hRunPoly⟩ := hRunPoly.exists_le
  let c₂' := max c₂ d₂
  let c₀ := max 2 c₂'
  let c := max (c₁ + 4) c₀
  have hcLen : c₁ + 4 ≤ c := Nat.le_max_left _ _
  have hcTwo : 2 ≤ c := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hcCoeff : c₂ ≤ c :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hcDegree : d₂ ≤ c :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  refine ⟨c, ?_⟩
  intro n k t x ht hCount
  let k' := min k (L n)
  let G : Finset (Cslib.BitString (L n)) :=
    Finset.univ.filter fun z => A n (List.ofFn z) = x
  have hG : 2 ^ L n ≤ 2 ^ k * G.card := by
    simpa [G] using hCount
  have hGpos : 0 < G.card := by
    by_contra h
    have hzero : G.card = 0 := Nat.eq_zero_of_not_pos h
    rw [hzero, Nat.mul_zero] at hG
    have hp : 0 < 2 ^ L n := Nat.pow_pos (by decide)
    omega
  have hk'k : k' ≤ k := Nat.min_le_left _ _
  have hk'L : k' ≤ L n := Nat.min_le_right _ _
  have hG' : 2 ^ L n ≤ 2 ^ k' * G.card := by
    dsimp [k']
    by_cases hk : k ≤ L n
    · rw [Nat.min_eq_left hk]
      exact hG
    · rw [Nat.min_eq_right (Nat.le_of_lt (lt_of_not_ge hk))]
      calc
        2 ^ L n = 2 ^ L n * 1 := by simp
        _ ≤ 2 ^ L n * G.card := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hGpos)
  have hSeedBudget : L n * (k' + 2) + L n ≤ 2 * (T n + 1) ^ 2 := by
    calc
      L n * (k' + 2) + L n ≤ T n * (T n + 2) + T n := by
        apply Nat.add_le_add
        · exact Nat.mul_le_mul (hL n) (Nat.add_le_add_right (hk'L.trans (hL n)) 2)
        · exact hL n
      _ ≤ 2 * (T n + 1) ^ 2 := by nlinarith
  have hSeedTime : L n * (k' + 2) + L n ≤ t := by
    calc
      _ ≤ 2 * (T n + 1) ^ 2 := hSeedBudget
      _ ≤ c * (T n + 1) ^ c := by
        exact Nat.mul_le_mul hcTwo
          (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ t := ht
  let H : Finset (Fin t → Bool) := Finset.univ.filter fun r =>
    ∃ v : Cslib.BitString (k' + 2), ∃ z ∈ G,
      Cslib.BitString.LinearHash.wordAffineHash (L n)
        ((List.ofFn r).take (L n * (k' + 2) + L n)) (List.ofFn v) = List.ofFn z
  have hHit : 2 * 2 ^ t ≤ 3 * H.card := by
    simpa [H] using two_thirds_le_card_exists_wordAffineHash_take G hG' hSeedTime
  let K := k + 4 * Nat.size (T n) + c
  let Good : Finset (Fin t → Bool) := Finset.univ.filter fun r =>
    condTimeBoundedAt t x (withCoins [] (List.ofFn r)) ≤ (K : ℕ∞)
  have hCountGood : H.card ≤ Good.card := by
    apply Finset.card_le_card
    intro r hr
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with ⟨v, z, hzG, hhash⟩
    let w := Cslib.Encoding.delimit n.bits ++ Cslib.Encoding.delimit (L n).bits ++ List.ofFn v
    have hwN : decodeBitsNat (Cslib.Encoding.undelimit w) = n := by
      simp [w, decodeBitsNat.eq_def, Cslib.Encoding.undelimit_delimit_append, Nat.foldr_bit_bits]
    have hwL : decodeBitsNat (Cslib.Encoding.undelimit
        (Cslib.Encoding.dropDelimited w)) = L n := by
      simp [w, decodeBitsNat.eq_def, Cslib.Encoding.undelimit_delimit_append,
        Cslib.Encoding.dropDelimited_delimit_append, Nat.foldr_bit_bits]
    have hwlen : w.length = 2 * Nat.size n + 2 * Nat.size (L n) + k' + 4 := by
      simp [w, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len]
      omega
    have hnsize : Nat.size n ≤ Nat.size (T n) := Nat.size_le_size (hn n)
    have hLsize : Nat.size (L n) ≤ Nat.size (T n) := Nat.size_le_size (hL n)
    have hTsize : Nat.size (T n) ≤ T n := Nat.size_le_self (T n)
    have hk'T : k' ≤ T n := hk'L.trans (hL n)
    have hwlenBound : w.length ≤ 5 * T n + 4 := by
      rw [hwlen]
      omega
    have hnBound := hn n
    have hLBound := hL n
    have harg : decodeBitsNat (Cslib.Encoding.undelimit w) +
        decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w)) + w.length ≤
          7 * T n + 4 := by
      rw [hwN, hwL]
      omega
    let coins := withCoins [] (List.ofFn r)
    let z' := Cslib.BitString.LinearHash.wordAffineHash (L n)
      ((List.ofFn r).take (L n * (k' + 2) + L n)) (List.ofFn v)
    have hSpec : genHashStage (w, coins) = (n, z') := by
      simpa [w, coins, z'] using genHashStage_withCoins_nil hk'L v (List.ofFn r)
    have hz'len : z'.length = L n := by simp [z']
    have hTA' : TA (genHashStage (w, coins)) ≤ T n := by
      rw [hSpec]
      exact hTA n z' hz'len
    have hA' : A n (List.ofFn z) = x := by
      have := (Finset.mem_filter.mp hzG).2
      simpa [G] using this
    have hzEq : z' = List.ofFn z := by
      simpa [z'] using hhash
    have hOut : F (w, coins) = x := by
      calc
        F (w, coins) = A n z' := by simp [F, hSpec]
        _ = A n (List.ofFn z) := by rw [hzEq]
        _ = x := hA'
    have hDesc : w.length + c₁ ≤ K := by
      rw [hwlen]
      dsimp [K]
      omega
    have hInside : Tcomp (w, coins) + 1 ≤
        q₁.eval (7 * T n + 4) + T n + 1 := by
      dsimp [Tcomp]
      have hq := Polynomial.eval_mono q₁ harg
      omega
    have hClock : c₁ * (Tcomp (w, coins) + 1) ≤ t := by
      calc
        _ ≤ c₁ * (q₁.eval (7 * T n + 4) + T n + 1) := Nat.mul_le_mul_left c₁ hInside
        _ ≤ c₂ * (T n + 1) ^ d₂ := hRunPoly n
        _ ≤ c * (T n + 1) ^ c := by
          exact Nat.mul_le_mul hcCoeff
            (Nat.pow_le_pow_right (by omega) hcDegree)
        _ ≤ t := ht
    have hRun := hLift w coins
    have hRun' : condTimeBoundedAt (c₁ * (Tcomp (w, coins) + 1)) x coins ≤
        ((w.length + c₁ : ℕ) : ℕ∞) := by
      simpa [F, hOut] using hRun
    calc
      condTimeBoundedAt t x coins ≤
          condTimeBoundedAt (c₁ * (Tcomp (w, coins) + 1)) x coins :=
        condTimeBoundedAt_anti hClock
      _ ≤ ((w.length + c₁ : ℕ) : ℕ∞) := hRun'
      _ ≤ (K : ℕ∞) := by exact_mod_cast hDesc
  have hGood : 2 * 2 ^ t ≤ 3 * Good.card :=
    hHit.trans (Nat.mul_le_mul_left 3 hCountGood)
  have hProb : condProbTimeBoundedAt t x [] ≤ (K : ℕ∞) :=
    (condProbTimeBoundedAt_le_natCast_iff).2 hGood
  simpa [probTimeBoundedAt, K] using hProb

end Cslib.Kolmogorov
