/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.ProbabilisticMeasures
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Kolmogorov.Incompressibility
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.BitsComputable
import CslibFrontier.Computability.Kolmogorov.MultiTape
public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Expect
import KolmogorovFrontier.ProbKolmogorov.Basic
import KolmogorovFrontier.ProbKolmogorov.Coding

/-!
# Collisions, hashing, modes, and coding for computable samplers

Probabilistic and coding tools for the shadow protocol.

* A law supported on `S` has collision probability at least `1 / |S|`. For a set `A` of
  `s`-bit strings with `2^α ≤ |A|`, a random prefix of a two-universal hash of output length `α`
  and a random target word have a preimage in `A` with probability at least `1 / 2`, and each
  fixed element of `A` is the first preimage with probability at most `2^{-α}`.
* In a rectangle `A × B` on which two key functions disagree on a `δ < 1/3` fraction, both key
  functions agree with a common mode outside a `δ` fraction of each side.
* Coding theorem for computable samplers: every output `y` of positive probability `p` under the
  `n`-th law of a computable sampler has plain complexity at most `|sdNat n| + ⌈log₂ (1/p)⌉ + C`.
* Few strings have plain complexity much below their surprise under a law.
* The dyadic root `rescale m n = 2 ^ (⌊log₂ n⌋ / m)` and its fibers.

## Main definitions

* `Cslib.Kolmogorov.firstHashPreimage`: the first hash preimage in a set.
* `Cslib.Kolmogorov.heavySamplerOutputs`: the outputs of probability at least `2^{-k}`.
* `Cslib.Kolmogorov.rescale`, `Cslib.Kolmogorov.fiberLo`, `Cslib.Kolmogorov.fiberHi`.

## Main results

* `Cslib.Probability.one_le_card_support_mul_collisionProbability`.
* `Cslib.Kolmogorov.prob_isSome_firstHashPreimage_ge_half`,
  `Cslib.Kolmogorov.prob_firstHashPreimage_eq_some_le`.
* `Cslib.Kolmogorov.exists_common_mode_of_rect`.
* `Cslib.Kolmogorov.exists_plain_le_sdNat_add_neg_logb`: the coding theorem.
* `Cslib.Kolmogorov.outerMeasure_plain_lt_le_div_sixteen`,
  `Cslib.Kolmogorov.prob_plain_lt_neg_logb_le`: tail bounds.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055).
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025).
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)

/-- Cauchy–Schwarz: a law supported on a finite set `S` has collision probability at least
`1 / |S|`. -/
theorem Cslib.Probability.one_le_card_support_mul_collisionProbability
    {α : Type*} {p : PMF α} {S : Finset α} (hsupp : p.support ⊆ ↑S) :
    1 ≤ (S.card : ℝ) * Cslib.Probability.PMF.collisionProbability p := by
  classical
  have hzero (a : α) (ha : a ∉ S) : (p a).toReal = 0 := by
    have hnot : a ∉ p.support := fun hp => ha (hsupp hp)
    have hpa : p a = 0 := by
      by_contra hne
      exact hnot ((PMF.mem_support_iff p a).2 hne)
    simp [hpa]
  have hsum : (∑ a ∈ S, (p a).toReal) = 1 := by
    rw [← Cslib.Probability.PMF.tsum_toReal p]
    exact (tsum_eq_sum (s := S) (fun a ha => hzero a ha)).symm
  have hcollision : Cslib.Probability.PMF.collisionProbability p =
      ∑ a ∈ S, (p a).toReal ^ 2 := by
    rw [Cslib.Probability.PMF.collisionProbability]
    exact tsum_eq_sum (s := S) (fun a ha => by rw [hzero a ha]; simp)
  have hcs₀ := Finset.sum_mul_sq_le_sq_mul_sq S (fun a => (p a).toReal) (fun _ => (1 : ℝ))
  have hcs : (∑ a ∈ S, (p a).toReal) ^ 2 ≤
      (S.card : ℝ) * ∑ a ∈ S, (p a).toReal ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hcs₀
  calc
    1 = (∑ a ∈ S, (p a).toReal) ^ 2 := by rw [hsum]; norm_num
    _ ≤ (S.card : ℝ) * ∑ a ∈ S, (p a).toReal ^ 2 := hcs
    _ = (S.card : ℝ) * Cslib.Probability.PMF.collisionProbability p := by
      rw [← hcollision]

namespace Cslib.Kolmogorov

/-- The first element of `A` (in the order of `A.toList`) whose prefix hash of length `α` under
the seed `h` equals `w`. -/
noncomputable def firstHashPreimage {s : ℕ} (A : Finset (Fin s → Bool)) (α : ℕ)
    (h w : List Bool) : Option (Fin s → Bool) :=
  A.toList.find? fun a => Cslib.BitString.LinearHash.wordHash α h (List.ofFn a) == w

private def prob_isSome_firstHashPreimage_ge_half_hash {s α : ℕ}
    (hα : α ≤ s) (r : Fin s → Fin s → Bool) (a : Fin s → Bool) : Fin α → Bool :=
  Cslib.BitString.LinearHash.hash (r ∘ Fin.castLE hα) a

private def prob_isSome_firstHashPreimage_ge_half_seedList {s : ℕ}
    (r : Fin s → Fin s → Bool) : List Bool :=
  List.ofFn ((Cslib.BitString.blocksEquiv (m := s) (k := s)).symm r)

private noncomputable def prob_isSome_firstHashPreimage_ge_half_jointLaw {s α : ℕ}
    (hα : α ≤ s) (A : Finset (Fin s → Bool)) (hA : A.Nonempty) :
    PMF ((Fin s → Fin s → Bool) × (Fin α → Bool)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin s → Fin s → Bool)).bind fun r =>
    (Cslib.Probability.PMF.uniformOfFinset A hA).map fun a =>
      (r, prob_isSome_firstHashPreimage_ge_half_hash hα r a)

private noncomputable def prob_isSome_firstHashPreimage_ge_half_hitPairs {s α : ℕ}
    (A : Finset (Fin s → Bool)) : Finset ((Fin s → Fin s → Bool) × (Fin α → Bool)) :=
  Finset.univ.filter fun p =>
    (firstHashPreimage A α (prob_isSome_firstHashPreimage_ge_half_seedList p.1)
      (List.ofFn p.2)).isSome

private theorem collisionProbability_bind_map_pair_eq_sum
    {Seed Input Output : Type*} [Fintype Seed] [Finite Input] [Finite Output]
    (seed : PMF Seed) (source : PMF Input) (hash : Seed → Input → Output) :
    Cslib.Probability.PMF.collisionProbability
      (seed.bind fun r => (source.map (hash r)).map fun w => (r, w)) =
        ∑ r, (seed r).toReal ^ 2 *
          Cslib.Probability.PMF.collisionProbability (source.map (hash r)) := by
  classical
  let _ := Fintype.ofFinite Input
  let _ := Fintype.ofFinite Output
  change Cslib.Probability.PMF.collisionProbability
      (seed.bind fun r => (source.map (hash r)).bind fun w => PMF.pure (r, w)) = _
  rw [Cslib.Probability.PMF.collisionProbability_eq_sum]
  simp only [Fintype.sum_prod_type, Cslib.Probability.PMF.bind_pair_apply,
    ENNReal.toReal_mul, mul_pow]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Cslib.Probability.PMF.collisionProbability_eq_sum, Finset.mul_sum]

private theorem collisionProbability_uniformOfFinset
    {s : ℕ} (A : Finset (Fin s → Bool)) (hA : A.Nonempty) :
    Cslib.Probability.PMF.collisionProbability
      (Cslib.Probability.PMF.uniformOfFinset A hA) = (A.card : ℝ)⁻¹ := by
  classical
  rw [Cslib.Probability.PMF.collisionProbability_eq_sum]
  have hmass (a : Fin s → Bool) :
      ((Cslib.Probability.PMF.uniformOfFinset A hA a).toReal) =
        if a ∈ A then (A.card : ℝ)⁻¹ else 0 := by
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    by_cases ha : a ∈ A
    · simp [ha, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · simp [ha]
  have hcardne : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hA).ne'
  calc
    _ = ∑ a, if a ∈ A then (A.card : ℝ)⁻¹ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hmass]
      split_ifs <;> simp
    _ = ∑ a ∈ A, (A.card : ℝ)⁻¹ ^ 2 := Finset.sum_ite_mem_eq A _
    _ = (A.card : ℝ)⁻¹ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp [hcardne]

/-- The joint law of a uniform seed and the hash of a uniform point from `A` has collision
probability at most twice the reciprocal size of the joint seed and target space. -/
private theorem collisionProbability_jointLaw_le
    {s α : ℕ} (hα : α ≤ s) (A : Finset (Fin s → Bool))
    (hA : A.Nonempty) (hcard : 2 ^ α ≤ A.card) :
    Cslib.Probability.PMF.collisionProbability
      (prob_isSome_firstHashPreimage_ge_half_jointLaw hα A hA) ≤
        2 / (2 : ℝ) ^ (s * s + α) := by
  classical
  let Seed := Fin s → Fin s → Bool
  let Input := Fin s → Bool
  let Output := Fin α → Bool
  let seed : PMF Seed := Cslib.Probability.PMF.uniformOfFintype Seed
  let source : PMF Input := Cslib.Probability.PMF.uniformOfFinset A hA
  let hash : Seed → Input → Output := prob_isSome_firstHashPreimage_ge_half_hash hα
  have hlaw : prob_isSome_firstHashPreimage_ge_half_jointLaw hα A hA =
      seed.bind fun r => (source.map (hash r)).map fun w => (r, w) := by
    change (Cslib.Probability.PMF.uniformOfFintype Seed).bind
        (fun r => (Cslib.Probability.PMF.uniformOfFinset A hA).map
          (fun a => (r, prob_isSome_firstHashPreimage_ge_half_hash hα r a))) = _
    congr 1
    funext r
    rw [PMF.map_comp]
    rfl
  have hhash : Cslib.Probability.IsTwoUniversal seed hash := by
    change Cslib.Probability.IsTwoUniversal
      (Cslib.Probability.PMF.uniformOfFintype (Fin s → Cslib.BitString s))
      (fun r a => Cslib.BitString.LinearHash.hash (r ∘ Fin.castLE hα) a)
    exact Cslib.BitString.LinearHash.isTwoUniversal_prefix hα
  have havg := hhash.collisionProbability_le source
  have hseedcard : Fintype.card Seed = 2 ^ (s * s) := by
    simp [Seed, Fintype.card_fin, Fintype.card_bool, ← Nat.pow_mul]
  have houtcard : Fintype.card Output = 2 ^ α := by
    simp [Output, Fintype.card_fin, Fintype.card_bool]
  have hsource :=
    collisionProbability_uniformOfFinset A hA
  have hpow : (2 : ℝ) ^ α ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hsource_le : Cslib.Probability.PMF.collisionProbability source ≤
      (2 : ℝ)⁻¹ ^ α := by
    change Cslib.Probability.PMF.collisionProbability
      (Cslib.Probability.PMF.uniformOfFinset A hA) ≤ _
    rw [hsource]
    have hpow_pos : 0 < (2 : ℝ) ^ α := by positivity
    simpa [one_div] using (one_div_le_one_div_of_le hpow_pos hpow)
  have houtcard_real : (Fintype.card Output : ℝ) = (2 : ℝ) ^ α := by
    exact_mod_cast houtcard
  have houtinv : (Fintype.card Output : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ α := by
    rw [houtcard_real, inv_pow]
  have havg' : (∑ r, (seed r).toReal *
      Cslib.Probability.PMF.collisionProbability (source.map (hash r))) ≤
      2 * (2 : ℝ)⁻¹ ^ α := by
    calc
      _ ≤ Cslib.Probability.PMF.collisionProbability source +
          (Fintype.card Output : ℝ)⁻¹ := havg
      _ ≤ (2 : ℝ)⁻¹ ^ α + (2 : ℝ)⁻¹ ^ α := by
        rw [houtinv]
        exact add_le_add hsource_le le_rfl
      _ = 2 * (2 : ℝ)⁻¹ ^ α := by ring
  have hseed_uniform (r : Seed) : (seed r).toReal = (Fintype.card Seed : ℝ)⁻¹ := by
    simp [seed, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hcp : Cslib.Probability.PMF.collisionProbability
      (prob_isSome_firstHashPreimage_ge_half_jointLaw hα A hA) =
      (Fintype.card Seed : ℝ)⁻¹ *
        (∑ r, (seed r).toReal *
          Cslib.Probability.PMF.collisionProbability (source.map (hash r))) := by
    rw [hlaw, collisionProbability_bind_map_pair_eq_sum]
    calc
      _ = ∑ r, (Fintype.card Seed : ℝ)⁻¹ *
          ((seed r).toReal *
            Cslib.Probability.PMF.collisionProbability (source.map (hash r))) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hseed_uniform]
        ring
      _ = _ := by rw [Finset.mul_sum]
  have hseedcard' : (Fintype.card Seed : ℝ) = (2 : ℝ) ^ (s * s) := by
    exact_mod_cast hseedcard
  have hfinal : (Fintype.card Seed : ℝ)⁻¹ *
      (2 * (2 : ℝ)⁻¹ ^ α) ≤ 2 / (2 : ℝ) ^ (s * s + α) := by
    rw [hseedcard', inv_pow]
    have hp : (2 : ℝ) ^ (s * s + α) =
        (2 : ℝ) ^ (s * s) * (2 : ℝ) ^ α := by rw [pow_add]
    rw [hp]
    have hn : (2 : ℝ) ^ (s * s) * (2 : ℝ) ^ α ≠ 0 := by positivity
    field_simp [hn]
    norm_num
  calc
    _ = (Fintype.card Seed : ℝ)⁻¹ *
        (∑ r, (seed r).toReal *
          Cslib.Probability.PMF.collisionProbability (source.map (hash r))) := hcp
    _ ≤ (Fintype.card Seed : ℝ)⁻¹ * (2 * (2 : ℝ)⁻¹ ^ α) :=
      mul_le_mul_of_nonneg_left havg' (by positivity)
    _ ≤ 2 / (2 : ℝ) ^ (s * s + α) := hfinal

/-- Independent uniform list samples hit a fraction of pairs equal to the density of the hit-pair
set in the finite matrix representation. -/
private theorem uniform_hit_probability_eq_hitPairs_density
    {s α : ℕ} (A : Finset (Fin s → Bool)) :
    (((Cslib.BitString.uniformList (s * s)).bind fun h =>
      (Cslib.BitString.uniformList α).map fun w =>
        (firstHashPreimage A α h w).isSome) true).toReal =
      ((prob_isSome_firstHashPreimage_ge_half_hitPairs (α := α) A).card : ℝ) /
        (2 : ℝ) ^ (s * s + α) := by
  classical
  let SeedVec := Fin (s * s) → Bool
  let OutVec := Fin α → Bool
  let Rows := Fin s → Fin s → Bool
  let USeed : PMF SeedVec := Cslib.Probability.PMF.uniformOfFintype SeedVec
  let UOut : PMF OutVec := Cslib.Probability.PMF.uniformOfFintype OutVec
  let UVec : PMF (SeedVec × OutVec) := Cslib.Probability.PMF.uniformOfFintype _
  let URows : PMF (Rows × OutVec) := Cslib.Probability.PMF.uniformOfFintype _
  let eSeed : SeedVec ≃ Rows := Cslib.BitString.blocksEquiv (m := s) (k := s)
  let e : (SeedVec × OutVec) ≃ (Rows × OutVec) := Equiv.prodCongr eSeed (Equiv.refl _)
  let gVec : SeedVec × OutVec → Bool := fun q =>
    (firstHashPreimage A α (List.ofFn q.1) (List.ofFn q.2)).isSome
  let gRows : Rows × OutVec → Bool := fun q =>
    (firstHashPreimage A α (prob_isSome_firstHashPreimage_ge_half_seedList q.1)
      (List.ofFn q.2)).isSome
  have htarget :
      ((Cslib.BitString.uniformList (s * s)).bind fun h =>
        (Cslib.BitString.uniformList α).map fun w =>
          (firstHashPreimage A α h w).isSome) =
        USeed.bind (fun b => UOut.map fun w => gVec (b, w)) := by
    simp only [USeed, UOut, gVec, Cslib.BitString.uniformList,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  have hprod : USeed.bind (fun b => UOut.map fun w => (b, w)) = UVec := by
    simpa [USeed, UOut, UVec] using
      (Cslib.Probability.PMF.uniformOfFintype_prod SeedVec OutVec)
  have hmapProd :
      USeed.bind (fun b => UOut.map fun w => gVec (b, w)) = UVec.map gVec := by
    calc
      _ = (USeed.bind fun b => UOut.map fun w => (b, w)).map gVec := by
        symm
        rw [PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
      _ = _ := congrArg (fun q : PMF (SeedVec × OutVec) => q.map gVec) hprod
  have hrows : URows.map gRows = UVec.map gVec := by
    change (Cslib.Probability.PMF.uniformOfFintype (Rows × OutVec)).map gRows =
      (Cslib.Probability.PMF.uniformOfFintype (SeedVec × OutVec)).map gVec
    calc
      _ = (UVec.map e).map gRows := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
      _ = UVec.map gVec := by
        rw [PMF.map_comp]
        congr 1
        funext q
        simp [gVec, gRows, e, eSeed, prob_isSome_firstHashPreimage_ge_half_seedList]
  have hlaw :
      (((Cslib.BitString.uniformList (s * s)).bind fun h =>
        (Cslib.BitString.uniformList α).map fun w =>
          (firstHashPreimage A α h w).isSome) true).toReal =
        (URows.map gRows true).toReal := by
    rw [htarget, hmapProd, hrows]
  rw [hlaw, Cslib.Probability.PMF.toReal_uniformOfFintype_map_apply_true]
  have hfilter : Finset.univ.filter (fun q : Rows × OutVec => gRows q = true) =
      prob_isSome_firstHashPreimage_ge_half_hitPairs (α := α) A := by
    ext q
    simp [gRows, prob_isSome_firstHashPreimage_ge_half_hitPairs]
  have hcardRows : Fintype.card Rows = 2 ^ (s * s) := by
    calc
      Fintype.card Rows = (Fintype.card (Fin s → Bool)) ^ s := by
        simp [Rows, Fintype.card_fin]
      _ = (2 ^ s) ^ s := by simp [Fintype.card_fin, Fintype.card_bool]
      _ = 2 ^ (s * s) := by rw [← Nat.pow_mul]
  have hcardOut : Fintype.card OutVec = 2 ^ α := by
    simp [OutVec, Fintype.card_fin, Fintype.card_bool]
  have hcards : Fintype.card Rows * Fintype.card OutVec = 2 ^ (s * s + α) := by
    rw [hcardRows, hcardOut, ← Nat.pow_add]
  rw [hfilter]
  rw [Finset.nnratCast_dens, Fintype.card_prod, hcards]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- Every supported seeded hash output is a hit pair for the first-preimage predicate. -/
private theorem jointLaw_support_subset_hitPairs
    {s α : ℕ} (hα : α ≤ s) (A : Finset (Fin s → Bool)) (hA : A.Nonempty) :
    (prob_isSome_firstHashPreimage_ge_half_jointLaw hα A hA).support ⊆
      ↑(prob_isSome_firstHashPreimage_ge_half_hitPairs (α := α) A) := by
  intro p hp
  obtain ⟨r, hr, hp'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨a, ha, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hp'
  have haA : a ∈ A := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hA a).mp ha
  have hblock : Cslib.BitString.block (Cslib.BitString.ofList (α * s)
      (prob_isSome_firstHashPreimage_ge_half_seedList r)) = r ∘ Fin.castLE hα := by
    rw [Cslib.BitString.block_ofList_prefix hα]
    simp [prob_isSome_firstHashPreimage_ge_half_seedList]
  have hword : Cslib.BitString.LinearHash.wordHash α
      (prob_isSome_firstHashPreimage_ge_half_seedList r) (List.ofFn a) =
        List.ofFn (prob_isSome_firstHashPreimage_ge_half_hash hα r a) := by
    rw [Cslib.BitString.LinearHash.wordHash_eq_ofFn, hblock]
    rfl
  have hfind : (A.toList.find? fun a' =>
      Cslib.BitString.LinearHash.wordHash α
        (prob_isSome_firstHashPreimage_ge_half_seedList r) (List.ofFn a') ==
          List.ofFn (prob_isSome_firstHashPreimage_ge_half_hash hα r a)).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨a, (Finset.mem_toList.mpr haA), by simp [hword]⟩
  cases heq
  simpa [prob_isSome_firstHashPreimage_ge_half_hitPairs, firstHashPreimage] using hfind

/-- If `α ≤ s` and `2^α ≤ |A|`, then a uniform seed and a uniform target word of length `α`
have a hash preimage in `A` with probability at least `1 / 2`. -/
theorem prob_isSome_firstHashPreimage_ge_half {s α : ℕ} {A : Finset (Fin s → Bool)}
    (hα : α ≤ s) (hcard : 2 ^ α ≤ A.card) :
    (1 / 2 : ℝ) ≤
      (((Cslib.BitString.uniformList (s * s)).bind fun h =>
        (Cslib.BitString.uniformList α).map fun w =>
          (firstHashPreimage A α h w).isSome) true).toReal := by
  have hA : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by positivity) hcard)
  let V := prob_isSome_firstHashPreimage_ge_half_jointLaw hα A hA
  let H := prob_isSome_firstHashPreimage_ge_half_hitPairs (α := α) A
  have hcollision := collisionProbability_jointLaw_le
    hα A hA hcard
  have hsupport := jointLaw_support_subset_hitPairs hα A hA
  have hsize := Cslib.Probability.one_le_card_support_mul_collisionProbability hsupport
  have hcount := uniform_hit_probability_eq_hitPairs_density (α := α) A
  rw [hcount]
  have hdenpos : 0 < (2 : ℝ) ^ (s * s + α) := by positivity
  have hsize' : 1 ≤ (H.card : ℝ) *
      Cslib.Probability.PMF.collisionProbability V := by
    simpa [V, H] using hsize
  have hbound : (1 : ℝ) ≤ (H.card : ℝ) *
      (2 / (2 : ℝ) ^ (s * s + α)) :=
    le_trans hsize' (mul_le_mul_of_nonneg_left hcollision (by positivity))
  have hbound' : (1 : ℝ) ≤ 2 * (H.card : ℝ) / (2 : ℝ) ^ (s * s + α) := by
    convert hbound using 1
    field_simp [ne_of_gt hdenpos]
  have hbound'' : (1 : ℝ) ≤ 2 * ((H.card : ℝ) /
      (2 : ℝ) ^ (s * s + α)) := by
    convert hbound' using 1
    rw [div_eq_mul_inv]
    ring
  nlinarith [hbound'']

/-- Each fixed element is the first hash preimage with probability at most `2^{-α}`. -/
theorem prob_firstHashPreimage_eq_some_le {s α : ℕ} (A : Finset (Fin s → Bool))
    (a₀ : Fin s → Bool) :
    (((Cslib.BitString.uniformList (s * s)).bind fun h =>
      (Cslib.BitString.uniformList α).map fun w =>
        decide (firstHashPreimage A α h w = some a₀)) true).toReal ≤ (2 : ℝ)⁻¹ ^ α := by
  classical
  let hash (h : List Bool) := Cslib.BitString.LinearHash.wordHash α h (List.ofFn a₀)
  have hinner (h : List Bool) :
      ((Cslib.BitString.uniformList α).map fun w =>
        decide (firstHashPreimage A α h w = some a₀)) true ≤
        (1 : ENNReal) / 2 ^ α := by
    have himp (w : List Bool) (hw : w ∈ (Cslib.BitString.uniformList α).support)
        (he : decide (firstHashPreimage A α h w = some a₀) = true) :
        decide (w = hash h) = true := by
      have hfirst : firstHashPreimage A α h w = some a₀ := of_decide_eq_true he
      change A.toList.find?
        (fun a => Cslib.BitString.LinearHash.wordHash α h (List.ofFn a) == w) = some a₀ at hfirst
      have hmatch := List.find?_some hfirst
      have hmatch' : Cslib.BitString.LinearHash.wordHash α h (List.ofFn a₀) = w := by
        simpa only [beq_iff_eq] using hmatch
      exact decide_eq_true_eq.mpr hmatch'.symm
    have hmono := Cslib.Probability.PMF.map_true_mono
      (Cslib.BitString.uniformList α) himp
    calc
      _ ≤ ((Cslib.BitString.uniformList α).map fun w => decide (w = hash h)) true := hmono
      _ = Cslib.BitString.uniformList α (hash h) := by
        exact Cslib.Probability.PMF.map_decide_eq_apply_true
          (Cslib.BitString.uniformList α) (hash h)
      _ ≤ (1 : ENNReal) / 2 ^ α := Cslib.BitString.uniformList_apply_le α (hash h)
  have hwhole :
      ((Cslib.BitString.uniformList (s * s)).bind fun h =>
        (Cslib.BitString.uniformList α).map fun w =>
          decide (firstHashPreimage A α h w = some a₀)) true ≤ (1 : ENNReal) / 2 ^ α :=
    Cslib.Probability.PMF.bind_apply_le_on_support
      (Cslib.BitString.uniformList (s * s))
      (f := fun h => (Cslib.BitString.uniformList α).map fun w =>
        decide (firstHashPreimage A α h w = some a₀))
      (b := true) (c := (1 : ENNReal) / 2 ^ α)
      (fun h _ => hinner h)
  have hreal :
      (((Cslib.BitString.uniformList (s * s)).bind fun h =>
        (Cslib.BitString.uniformList α).map fun w =>
          decide (firstHashPreimage A α h w = some a₀)) true).toReal ≤
        ((1 : ENNReal) / 2 ^ α).toReal :=
    ENNReal.toReal_mono (by simp) hwhole
  have hbound : ((1 : ENNReal) / 2 ^ α).toReal = (2 : ℝ)⁻¹ ^ α := by
    simp [ENNReal.toReal_pow]
  rw [hbound] at hreal
  exact hreal

/-- Slicing matching pairs by their second coordinate bounds their count by a uniform bound on
the first-side fibers. -/
private theorem card_agree_pairs_le_of_fiber_bound
    {α β γ : Type*} [DecidableEq γ] (A : Finset α) (B : Finset β)
    (X : α → γ) (Y : β → γ) (n : ℕ)
    (hfreq : ∀ m : γ, (A.filter fun a => X a = m).card ≤ n) :
    ((A ×ˢ B).filter fun ab => X ab.1 = Y ab.2).card ≤ B.card * n := by
  classical
  let C := (A ×ˢ B).filter fun ab => X ab.1 = Y ab.2
  have hmap : ∀ z ∈ C, z.2 ∈ B := by
    intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  have hcard : C.card = ∑ b ∈ B, (C.filter fun z => z.2 = b).card := by
    exact Finset.card_eq_sum_card_fiberwise hmap
  have hfiber (b : β) (hb : b ∈ B) :
      (C.filter fun z => z.2 = b).card = (A.filter fun a => X a = Y b).card := by
    have heq : C.filter (fun z => z.2 = b) =
        (A.filter fun a => X a = Y b).image fun a => (a, b) := by
      ext z
      rcases z with ⟨a, b'⟩
      simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq,
        ↓existsAndEq, true_and, and_assoc, and_comm]
      constructor
      · rintro ⟨hbb, hxy, ha, _⟩
        exact ⟨hbb.symm, hxy.trans (congrArg Y hbb), ha⟩
      · rintro ⟨hbb, hxy, ha⟩
        exact ⟨hbb.symm, hxy.trans (congrArg Y hbb), ha, hbb ▸ hb⟩
    rw [heq, Finset.card_image_of_injective _ (by
      intro a a' h
      exact congrArg Prod.fst h)]
  calc
    C.card = ∑ b ∈ B, (C.filter fun z => z.2 = b).card := hcard
    _ ≤ ∑ _b ∈ B, n := Finset.sum_le_sum fun b hb => by
      rw [hfiber b hb]
      exact hfreq (Y b)
    _ = B.card * n := by simp [Nat.mul_comm]

/-- Mode lemma for rectangles: if `X` and `Y` disagree on a `δ` fraction of `A × B`, there is a
value `m` such that `X ≠ m` on at most a `δ` fraction of `A`, and, when `δ < 1/3`, `Y ≠ m` on at
most a `δ` fraction of `B`, and the total of the uniform mass of `{X ≠ m}` and of any weights of
at most twice the uniform weight on `{X ≠ m}` and `{Y ≠ m}` is at most `5 δ`. -/
theorem exists_common_mode_of_rect {α β γ : Type*} [DecidableEq γ]
    {A : Finset α} {B : Finset β} (hA : A.Nonempty) (hB : B.Nonempty)
    (X : α → γ) (Y : β → γ) :
    let δ : ℝ := (((A ×ˢ B).filter fun ab => X ab.1 ≠ Y ab.2).card : ℝ) /
      (A.card * B.card)
    ∃ m : γ,
      ((A.filter fun a => X a ≠ m).card : ℝ) / A.card ≤ δ ∧
      (δ < 1 / 3 → ((B.filter fun b => Y b ≠ m).card : ℝ) / B.card ≤ δ) ∧
        ∀ (pA : α → ℝ) (pB : β → ℝ),
          (δ < 1 / 3) →
          (∀ a ∈ A, 0 ≤ pA a ∧ pA a ≤ 2 / A.card) →
          (∀ b ∈ B, 0 ≤ pB b ∧ pB b ≤ 2 / B.card) →
          ((A.filter fun a => X a ≠ m).card : ℝ) / A.card +
            (∑ a ∈ A.filter (fun a => X a ≠ m), pA a) +
            (∑ b ∈ B.filter (fun b => Y b ≠ m), pB b) ≤ 5 * δ := by
  classical
  dsimp only
  set δ : ℝ := (((A ×ˢ B).filter fun ab => X ab.1 ≠ Y ab.2).card : ℝ) /
    (A.card * B.card) with hδ
  obtain ⟨a₀, ha₀, haMax⟩ :=
    Finset.exists_max_image A (fun a => (A.filter fun a' => X a' = X a).card) hA
  obtain ⟨b₀, hb₀, hbMax⟩ :=
    Finset.exists_max_image B (fun b => (B.filter fun b' => Y b' = Y b).card) hB
  let mA := X a₀
  let mB := Y b₀
  let nA := (A.filter fun a => X a = mA).card
  let nB := (B.filter fun b => Y b = mB).card
  let badA := A.filter fun a => X a ≠ mA
  let badB := B.filter fun b => Y b ≠ mB
  let agrees := (A ×ˢ B).filter fun ab => X ab.1 = Y ab.2
  let disagrees := (A ×ˢ B).filter fun ab => X ab.1 ≠ Y ab.2
  have hfreqA (y : γ) : (A.filter fun a => X a = y).card ≤ nA := by
    by_cases hy : ∃ a ∈ A, X a = y
    · rcases hy with ⟨a, ha, hxy⟩
      subst y
      simpa [nA, mA] using haMax a ha
    · have hempty : (A.filter fun a => X a = y) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro a ha hay
        exact hy ⟨a, ha, hay⟩
      simp [nA, hempty]
  have hfreqB (y : γ) : (B.filter fun b => Y b = y).card ≤ nB := by
    by_cases hy : ∃ b ∈ B, Y b = y
    · rcases hy with ⟨b, hb, hxy⟩
      subst y
      simpa [nB, mB] using hbMax b hb
    · have hempty : (B.filter fun b => Y b = y) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro b hb hby
        exact hy ⟨b, hb, hby⟩
      simp [nB, hempty]
  have hpartA : nA + badA.card = A.card := by
    dsimp [nA, badA]
    simpa using
      (Finset.card_filter_add_card_filter_not (s := A) (p := fun a => X a = mA))
  have hpartB : nB + badB.card = B.card := by
    dsimp [nB, badB]
    simpa using
      (Finset.card_filter_add_card_filter_not (s := B) (p := fun b => Y b = mB))
  have hpartRect : agrees.card + disagrees.card = A.card * B.card := by
    calc
      agrees.card + disagrees.card = (A ×ˢ B).card := by
        dsimp [agrees, disagrees]
        simpa using
          (Finset.card_filter_add_card_filter_not (s := A ×ˢ B)
            (p := fun ab => X ab.1 = Y ab.2))
      _ = A.card * B.card := Finset.card_product _ _
  have hAgreeA : agrees.card ≤ B.card * nA := by
    exact card_agree_pairs_le_of_fiber_bound A B X Y nA hfreqA
  let agreesSwap := (B ×ˢ A).filter fun ab => Y ab.1 = X ab.2
  have hswap : agreesSwap.card = agrees.card := by
    have heq : agreesSwap = agrees.image Prod.swap := by
      ext z
      rcases z with ⟨b, a⟩
      simp [agreesSwap, agrees, eq_comm, and_assoc, and_left_comm, and_comm]
    rw [heq, Finset.card_image_of_injective _ (by
      intro z z' h
      exact Prod.swap_injective h)]
  have hAgreeB : agrees.card ≤ A.card * nB := by
    have hs := card_agree_pairs_le_of_fiber_bound B A Y X nB hfreqB
    change agreesSwap.card ≤ A.card * nB at hs
    rw [hswap] at hs
    exact hs
  have hbadA_mul : badA.card * B.card ≤ disagrees.card := by
    have htotal : agrees.card + disagrees.card = (nA + badA.card) * B.card := by
      calc
        agrees.card + disagrees.card = A.card * B.card := hpartRect
        _ = (nA + badA.card) * B.card := by rw [← hpartA]
    nlinarith [hAgreeA]
  have hbadB_mul : A.card * badB.card ≤ disagrees.card := by
    have htotal : agrees.card + disagrees.card = A.card * (nB + badB.card) := by
      calc
        agrees.card + disagrees.card = A.card * B.card := hpartRect
        _ = A.card * (nB + badB.card) := by rw [← hpartB]
    nlinarith [hAgreeB]
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hbadA_real : (badA.card : ℝ) * B.card ≤ disagrees.card := by
    exact_mod_cast hbadA_mul
  have hbadB_real : (A.card : ℝ) * badB.card ≤ disagrees.card := by
    exact_mod_cast hbadB_mul
  have hrateA : (badA.card : ℝ) / A.card ≤ δ := by
    dsimp [δ, disagrees]
    rw [div_le_div_iff₀ hApos (mul_pos hApos hBpos)]
    have hscaled := mul_le_mul_of_nonneg_right hbadA_real (le_of_lt hApos)
    nlinarith [hscaled]
  have hrateB : (badB.card : ℝ) / B.card ≤ δ := by
    dsimp [δ, disagrees]
    rw [div_le_div_iff₀ hBpos (mul_pos hApos hBpos)]
    have hscaled := mul_le_mul_of_nonneg_right hbadB_real (le_of_lt hBpos)
    nlinarith [hscaled]
  have hδmul : (disagrees.card : ℝ) = δ * (A.card * B.card) := by
    dsimp [δ, disagrees]
    exact (div_mul_cancel₀ _ (ne_of_gt (mul_pos hApos hBpos))).symm
  have hrectReal : (agrees.card : ℝ) + disagrees.card = A.card * B.card := by
    exact_mod_cast hpartRect
  have hbadAprod : (badA.card : ℝ) * B.card ≤ δ * (A.card * B.card) := by
    calc
      (badA.card : ℝ) * B.card = ((badA.card : ℝ) / A.card) * (A.card * B.card) := by
        field_simp [ne_of_gt hApos]
      _ ≤ δ * (A.card * B.card) :=
        mul_le_mul_of_nonneg_right hrateA (by positivity)
  have hbadBprod : (A.card : ℝ) * badB.card ≤ δ * (A.card * B.card) := by
    calc
      (A.card : ℝ) * badB.card = ((badB.card : ℝ) / B.card) * (A.card * B.card) := by
        field_simp [ne_of_gt hBpos]
      _ ≤ δ * (A.card * B.card) :=
        mul_le_mul_of_nonneg_right hrateB (by positivity)
  have hAgreeUpper (hm : mA ≠ mB) :
      agrees.card ≤ badA.card * B.card + A.card * badB.card := by
    have hsubset : agrees ⊆ (badA ×ˢ B) ∪ (A ×ˢ badB) := by
      intro z hz
      rcases z with ⟨a, b⟩
      have hz' : (a, b) ∈ (A ×ˢ B).filter (fun ab => X ab.1 = Y ab.2) := by
        simpa [agrees] using hz
      rcases Finset.mem_filter.mp hz' with ⟨hab, hxy⟩
      rcases Finset.mem_product.mp hab with ⟨haA, hbB⟩
      by_cases hbad : X a ≠ mA
      · apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨haA, hbad⟩, hbB⟩)
      · have hxa : X a = mA := by
          by_contra hxa
          exact hbad hxa
        have hyb : Y b = mA := hxy.symm.trans hxa
        have hbad' : Y b ≠ mB := by
          intro hy
          exact hm (hyb.symm.trans hy)
        apply Finset.mem_union.mpr
        exact Or.inr (Finset.mem_product.mpr ⟨haA, Finset.mem_filter.mpr ⟨hbB, hbad'⟩⟩)
    calc
      agrees.card ≤ ((badA ×ˢ B) ∪ (A ×ˢ badB)).card := Finset.card_le_card hsubset
      _ ≤ (badA ×ˢ B).card + (A ×ˢ badB).card := Finset.card_union_le _ _
      _ = badA.card * B.card + A.card * badB.card := by simp [Finset.card_product]
  have hcommon : δ < 1 / 3 → mA = mB := by
    intro hδsmall
    by_contra hm
    have hupper : (agrees.card : ℝ) ≤
        (badA.card : ℝ) * B.card + A.card * badB.card := by
      exact_mod_cast hAgreeUpper hm
    nlinarith [hrectReal, hδmul, hbadAprod, hbadBprod,
      (mul_pos hApos hBpos), hδsmall]
  refine ⟨mA, ?_, ?_, ?_⟩
  · simpa [badA] using hrateA
  · intro hδsmall
    have hm := hcommon hδsmall
    simpa [badB, hm] using hrateB
  · intro pA pB hδsmall hpA hpB
    have hm := hcommon hδsmall
    have hsumA : (∑ a ∈ badA, pA a) ≤ 2 * ((badA.card : ℝ) / A.card) := by
      calc
        (∑ a ∈ badA, pA a) ≤ ∑ a ∈ badA, (2 / A.card : ℝ) :=
          Finset.sum_le_sum fun a ha => (hpA a (Finset.mem_filter.mp ha).1).2
        _ = (badA.card : ℝ) * (2 / A.card) := by simp
        _ = 2 * ((badA.card : ℝ) / A.card) := by
          field_simp [ne_of_gt hApos]
    have hsumB : (∑ b ∈ badB, pB b) ≤ 2 * ((badB.card : ℝ) / B.card) := by
      calc
        (∑ b ∈ badB, pB b) ≤ ∑ b ∈ badB, (2 / B.card : ℝ) :=
          Finset.sum_le_sum fun b hb => (hpB b (Finset.mem_filter.mp hb).1).2
        _ = (badB.card : ℝ) * (2 / B.card) := by simp
        _ = 2 * ((badB.card : ℝ) / B.card) := by
          field_simp [ne_of_gt hBpos]
    have hsumAδ : (∑ a ∈ badA, pA a) ≤ 2 * δ := by
      calc
        _ ≤ 2 * ((badA.card : ℝ) / A.card) := hsumA
        _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hrateA (by norm_num)
    have hsumBδ : (∑ b ∈ badB, pB b) ≤ 2 * δ := by
      calc
        _ ≤ 2 * ((badB.card : ℝ) / B.card) := hsumB
        _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hrateB (by norm_num)
    have hsumBcommon :
        (∑ b ∈ B.filter (fun b => Y b ≠ mA), pB b) ≤ 2 * δ := by
      simpa [badB, hm] using hsumBδ
    have hrateA' : (badA.card : ℝ) / A.card ≤ δ := hrateA
    linarith

/-- All bit strings of length `m`. -/
def enumBitLists : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (enumBitLists m).map (false :: ·) ++ (enumBitLists m).map (true :: ·)

/-- The enumeration at `k` contains exactly the words of length `k`. -/
theorem mem_enumBitLists {k : ℕ} {w : List Bool} : w ∈ enumBitLists k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [enumBitLists]
  | succ k ih =>
      cases w with
      | nil => simp [enumBitLists]
      | cons b w =>
          cases b <;> simp [enumBitLists, ih]

/-- The enumeration of words of a fixed length has no repetitions. -/
theorem nodup_enumBitLists (k : ℕ) : (enumBitLists k).Nodup := by
  induction k with
  | zero => simp [enumBitLists]
  | succ k ih =>
      simp only [enumBitLists, List.nodup_append']
      refine ⟨?_, ?_, ?_⟩
      · exact ih.map (fun _ _ h => (List.cons.inj h).2)
      · exact ih.map (fun _ _ h => (List.cons.inj h).2)
      · intro w hwFalse hwTrue
        rcases List.mem_map.mp hwFalse with ⟨x, _, hx⟩
        rcases List.mem_map.mp hwTrue with ⟨y, _, hy⟩
        have hheads : false = true := (List.cons.inj (hx.trans hy.symm)).1
        cases hheads

/-- There are exactly `2 ^ k` words in the enumeration at `k`. -/
theorem length_enumBitLists (k : ℕ) : (enumBitLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [enumBitLists, List.length_append, List.length_map, ih,
        pow_succ, Nat.mul_two]

/-- Enumerating all words of a given length is primitive recursive. -/
theorem primrec_enumBitLists : Primrec enumBitLists := by
  have hstep : Primrec₂ (fun (_ : ℕ) (prev : List (List Bool)) =>
      prev.map (false :: ·) ++ prev.map (true :: ·)) := by
    have hmapF : Primrec (fun p : ℕ × List (List Bool) => p.snd.map (false :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
    have hmapT : Primrec (fun p : ℕ × List (List Bool) => p.snd.map (true :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
    exact Primrec.list_append.comp hmapF hmapT
  refine (Primrec.nat_rec₁ ([[]] : List (List Bool)) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [enumBitLists, ih]

/-- The outputs of the sampler `F n` on `R n` coins that occur on at least a `2^{-k}` fraction of
the coin strings, without repetitions, in order of first occurrence. -/
def heavySamplerOutputs (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ) (n k : ℕ) :
    List (List Bool) :=
  let vals := (enumBitLists (R n)).map (F n)
  (vals.foldl (fun acc y => if y ∈ acc then acc else acc ++ [y]) []).filter
    fun y => decide (2 ^ R n ≤ 2 ^ k * vals.count y)

/-- The heavy outputs are listed without repetitions. -/
theorem nodup_heavySamplerOutputs (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ) (n k : ℕ) :
    (heavySamplerOutputs F R n k).Nodup := by
  classical
  dsimp only [heavySamplerOutputs]
  apply List.Nodup.filter
  refine ((enumBitLists (R n)).map (F n)).foldlRecOn
    (motive := List.Nodup) _ List.nodup_nil fun _ hacc y _ => ?_
  split_ifs with hy
  · exact hacc
  · exact List.nodup_append.mpr ⟨hacc, List.nodup_singleton y, fun z hz z' hz' => by
      rintro rfl
      exact hy (by simpa using List.mem_singleton.mp hz' ▸ hz)⟩

/-- There are at most `2^k` outputs of probability at least `2^{-k}`. -/
theorem length_heavySamplerOutputs_le (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ) (n k : ℕ) :
    (heavySamplerOutputs F R n k).length ≤ 2 ^ k := by
  classical
  let vals := (enumBitLists (R n)).map (F n)
  let outputs := heavySamplerOutputs F R n k
  let coinCount := 2 ^ R n
  let threshold := 2 ^ k
  let H := outputs.toFinset
  have hvalsLen : vals.length = coinCount := by
    simp [vals, coinCount, length_enumBitLists]
  have hBEq : (List.instBEq : BEq (List Bool)) =
      @instBEqOfDecidableEq (List Bool) instDecidableEqList := by
    congrm BEq.mk ?_
    funext l₁ l₂
    change (l₁ == l₂) = _
    rw [Bool.eq_iff_iff, @beq_iff_eq _ (_), decide_eq_true_iff]
  have houtputsNodup : outputs.Nodup := nodup_heavySamplerOutputs F R n k
  have hcard : H.card = outputs.length := by
    exact List.toFinset_card_of_nodup houtputsNodup
  have hcondition (y : List Bool) (hy : y ∈ H) :
      coinCount ≤ threshold * vals.count y := by
    have hy' : y ∈ outputs := List.mem_toFinset.mp hy
    change y ∈
      (vals.foldl (fun acc y => if y ∈ acc then acc else acc ++ [y]) []).filter
        (fun y => decide (coinCount ≤ threshold * vals.count y)) at hy'
    exact of_decide_eq_true (List.mem_filter.mp hy').2
  have hHsubset : H ⊆ vals.toFinset := by
    intro y hy
    apply List.mem_toFinset.mpr
    have hcountPos : 0 < vals.count y := by
      by_contra hn
      have hzero : vals.count y = 0 := Nat.eq_zero_of_not_pos hn
      have h := hcondition y hy
      rw [hzero] at h
      simp only [Nat.mul_zero] at h
      have hcoin : 0 < coinCount := by
        dsimp [coinCount]
        positivity
      omega
    exact List.count_pos_iff.mp hcountPos
  have hsumLower : H.card * coinCount ≤
      threshold * (∑ y ∈ H, vals.count y) := by
    calc
      H.card * coinCount = ∑ y ∈ H, coinCount := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ H, threshold * vals.count y :=
        Finset.sum_le_sum fun y hy => hcondition y hy
      _ = threshold * (∑ y ∈ H, vals.count y) := by rw [← Finset.mul_sum]
  have hsumUpper : (∑ y ∈ H, vals.count y) ≤ vals.length := by
    calc
      (∑ y ∈ H, vals.count y) ≤ ∑ y ∈ vals.toFinset, vals.count y :=
        Finset.sum_le_sum_of_subset_of_nonneg hHsubset (by
          intro y _ _
          exact Nat.zero_le _)
      _ = vals.length := by
        have hsum := List.sum_toFinset_count_eq_length vals
        rw [← hBEq] at hsum
        exact hsum
  have htotal : outputs.length * coinCount ≤ threshold * coinCount := by
    calc
      outputs.length * coinCount = H.card * coinCount := by rw [hcard]
      _ ≤ threshold * (∑ y ∈ H, vals.count y) := hsumLower
      _ ≤ threshold * vals.length := Nat.mul_le_mul_left _ hsumUpper
      _ = threshold * coinCount := by rw [hvalsLen]
  change outputs.length ≤ threshold
  exact Nat.le_of_mul_le_mul_right htotal (by positivity)

/-- An output of positive probability `p` is among the outputs of probability at least
`2^{-⌈log₂ (1/p)⌉}`. -/
theorem mem_heavySamplerOutputs_of_samplerLaw (F : ℕ → List Bool → List Bool) (R : ℕ → ℕ)
    {n : ℕ} {y : List Bool} (hy : 0 < samplerLaw F R n y) :
    y ∈ heavySamplerOutputs F R n ⌈-Real.logb 2 (samplerLaw F R n y).toReal⌉₊ := by
  classical
  let k := ⌈-Real.logb 2 (samplerLaw F R n y).toReal⌉₊
  let vals := (enumBitLists (R n)).map (F n)
  let G := Finset.univ.filter fun c : Fin (R n) → Bool => F n (List.ofFn c) = y
  have hmassBound : 2 ^ R n ≤ 2 ^ k * G.card := by
    simpa [k, G] using (samplerLaw_two_pow_bound F R n y hy).2
  have hcount : vals.count y = G.card := by
    let words := enumBitLists (R n)
    have hcard : (words.toFinset.filter fun w => F n w = y).card = G.card := by
      symm
      apply Finset.card_bij (fun c _ => List.ofFn c)
      · intro c hc
        apply Finset.mem_filter.mpr
        refine ⟨List.mem_toFinset.mpr (mem_enumBitLists.mpr (by simp)), ?_⟩
        exact (Finset.mem_filter.mp hc).2
      · intro c hc d hd hcd
        exact List.ofFn_injective hcd
      · intro w hw
        have hlen : w.length = R n :=
          mem_enumBitLists.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)
        have hrep : List.ofFn
            (fun i : Fin (R n) => w.get (Fin.cast hlen.symm i)) = w := by
          exact (List.ofFn_congr hlen w.get).symm.trans (List.ofFn_get w)
        refine ⟨fun i : Fin (R n) => w.get (Fin.cast hlen.symm i), ?_, hrep⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hrep]
        exact (Finset.mem_filter.mp hw).2
    calc
      vals.count y = words.countP (fun w => F n w = y) := by
        dsimp [vals, words]
        simp only [List.count, List.countP_map]
        congr 1
        funext w
        by_cases h : F n w = y <;> simp [h]
      _ = (words.toFinset.filter fun w => F n w = y).card := by
        symm
        exact (nodup_enumBitLists (R n)).card_eq_countP
      _ = G.card := hcard
  have hheavy : 2 ^ R n ≤ 2 ^ k * vals.count y := by
    simpa [hcount] using hmassBound
  have hcountPos : 0 < vals.count y := by
    by_contra hn
    have hz : vals.count y = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz] at hheavy
    have hcoin : 0 < 2 ^ R n := by positivity
    simp only [Nat.mul_zero] at hheavy
    omega
  have hyVals : y ∈ vals := List.count_pos_iff.mp hcountPos
  have hfold : y ∈ vals.foldl
      (fun acc z => if z ∈ acc then acc else acc ++ [z]) [] := by
    have hmem : ∀ (l acc : List (List Bool)) (a : List Bool),
        a ∈ acc ∨ a ∈ l →
          a ∈ l.foldl (fun acc z => if z ∈ acc then acc else acc ++ [z]) acc := by
      intro l
      induction l with
      | nil =>
          intro acc a h
          simpa using h
      | cons z zs ih =>
          intro acc a h
          simp only [List.foldl_cons]
          apply ih
          by_cases hz : z ∈ acc
          · simp only [ite_eq_left hz]
            rcases h with ha | ha
            · exact Or.inl ha
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact Or.inl hz
              · exact Or.inr ha
          · simp only [ite_eq_right hz]
            rcases h with ha | ha
            · exact Or.inl (List.mem_append.mpr (Or.inl ha))
            · simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact Or.inl (List.mem_append.mpr (Or.inr (by simp)))
              · exact Or.inr ha
    exact hmem vals [] y (Or.inr hyVals)
  have hfiltered : y ∈ (vals.foldl
      (fun acc z => if z ∈ acc then acc else acc ++ [z]) []).filter
        (fun z => decide (2 ^ R n ≤ 2 ^ k * vals.count z)) :=
    List.mem_filter.mpr ⟨hfold, by simp [hheavy]⟩
  simpa [heavySamplerOutputs, vals, k] using hfiltered

/-- For a computable sampler and a computable coin length, the heavy outputs are computable. -/
theorem computable_heavySamplerOutputs {F : ℕ → List Bool → List Bool} {R : ℕ → ℕ}
    (hF : Computable fun p : ℕ × List Bool => F p.1 p.2) (hR : Computable R) :
    Computable fun p : ℕ × ℕ => heavySamplerOutputs F R p.1 p.2 := by
  have hEnumPrim : Primrec enumBitLists := by
    let step : List (List Bool) → List (List Bool) := fun xs =>
      xs.map (false :: ·) ++ xs.map (true :: ·)
    have hFalse : Primrec (fun xs : List (List Bool) => xs.map (false :: ·)) := by
      exact Primrec.list_map Primrec.id
        (Primrec.list_cons.comp₂ (Primrec₂.const false) Primrec₂.right)
    have hTrue : Primrec (fun xs : List (List Bool) => xs.map (true :: ·)) := by
      exact Primrec.list_map Primrec.id
        (Primrec.list_cons.comp₂ (Primrec₂.const true) Primrec₂.right)
    have hStep : Primrec step := by
      exact Primrec.list_append.comp hFalse hTrue
    have hIterStep : Primrec₂
        (fun (_ : ℕ) (xs : List (List Bool)) => step xs) := by
      apply Primrec₂.mk
      exact hStep.comp Primrec.snd
    have hIter : Primrec (fun n : ℕ => (fun xs => step xs)^[n] [[]]) := by
      simpa [step] using
        (Primrec.nat_iterate Primrec.id
          (Primrec.const ([[]] : List (List Bool))) hIterStep)
    exact hIter.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          rfl
  let vals : ℕ × ℕ → List (List Bool) := fun p =>
    (enumBitLists (R p.1)).map (F p.1)
  have hVals : Computable vals := by
    apply Cslib.Kolmogorov.computable_list_map
      (hEnumPrim.to_comp.comp (hR.comp Computable.fst))
    apply Computable₂.mk
    exact hF.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hMemRel : PrimrecRel
      (fun (acc : List (List Bool)) (y : List Bool) => y ∈ acc) :=
    (Primrec.eq.exists_mem_list).of_eq (by intro acc y; simp)
  have hMem : PrimrecPred
      (fun z : List (List Bool) × List Bool => z.2 ∈ z.1) :=
    hMemRel.comp Primrec.fst Primrec.snd
  have hStepPrim : Primrec
      (fun z : List (List Bool) × List Bool =>
        if z.2 ∈ z.1 then z.1 else z.1 ++ [z.2]) := by
    exact Primrec.ite hMem Primrec.fst
      (Primrec.list_append.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  have hStepComp : Computable₂
      (fun (_ : ℕ × ℕ) (z : List (List Bool) × List Bool) =>
        if z.2 ∈ z.1 then z.1 else z.1 ++ [z.2]) := by
    apply Computable₂.mk
    exact hStepPrim.to_comp.comp Computable.snd
  have hUnique : Computable fun p : ℕ × ℕ =>
      (vals p).foldl (fun acc y => if y ∈ acc then acc else acc ++ [y]) [] :=
    Cslib.Kolmogorov.computable_list_foldl hVals (Computable.const ([] : List (List Bool)))
      hStepComp
  have hValsAt : Computable fun q : (ℕ × ℕ) × List Bool => vals q.1 :=
    hVals.comp Computable.fst
  have hEq : Computable₂
      (fun q : (ℕ × ℕ) × List Bool => fun y : List Bool => decide (y = q.2)) := by
    apply Computable₂.mk
    have hEqPrim : Primrec
        (fun z : ((ℕ × ℕ) × List Bool) × List Bool => decide (z.2 = z.1.2)) := by
      exact ((Primrec.eq (α := List Bool)).decide).comp
        (Primrec.snd : Primrec (fun z : ((ℕ × ℕ) × List Bool) × List Bool => z.2))
        (Primrec.snd.comp
          (Primrec.fst : Primrec (fun z : ((ℕ × ℕ) × List Bool) × List Bool => z.1)))
    exact hEqPrim.to_comp
  have hCountP := Cslib.Kolmogorov.computable_list_countP hValsAt hEq
  have hCount : Computable
      (fun q : (ℕ × ℕ) × List Bool => (vals q.1).count q.2) := by
    exact hCountP.of_eq fun q => by
      unfold List.count
      congr 1
      funext y
      by_cases hy : y = q.2 <;> simp [hy]
  have hPowTwo : Primrec (fun n : ℕ => 2 ^ n) := by
    apply Primrec.nat_iff.2
    simpa [Nat.unpaired] using
      (Nat.Primrec.pow.comp (Nat.Primrec.pair (Nat.Primrec.const 2) Nat.Primrec.id))
  have hHeavyTestPrim : Primrec
      (fun q : (ℕ × ℕ) × ℕ =>
        decide (2 ^ q.1.1 ≤ 2 ^ q.1.2 * q.2)) := by
    have hLhs : Primrec (fun q : (ℕ × ℕ) × ℕ => 2 ^ q.1.1) :=
      hPowTwo.comp (Primrec.fst.comp Primrec.fst)
    have hPow : Primrec (fun q : (ℕ × ℕ) × ℕ => 2 ^ q.1.2) :=
      hPowTwo.comp (Primrec.snd.comp Primrec.fst)
    have hRhs : Primrec (fun q : (ℕ × ℕ) × ℕ => 2 ^ q.1.2 * q.2) :=
      Primrec.nat_mul.comp hPow Primrec.snd
    exact (Primrec.nat_le.comp hLhs hRhs).decide
  have hTestInput : Computable fun q : (ℕ × ℕ) × List Bool =>
      ((R q.1.1, q.1.2), (vals q.1).count q.2) := by
    exact Computable.pair
      (Computable.pair (hR.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)) hCount
  have hTest : Computable fun q : (ℕ × ℕ) × List Bool =>
      decide (2 ^ R q.1.1 ≤ 2 ^ q.1.2 * (vals q.1).count q.2) :=
    hHeavyTestPrim.to_comp.comp hTestInput
  have hFiltered : Computable fun p : ℕ × ℕ =>
      ((vals p).foldl (fun acc y => if y ∈ acc then acc else acc ++ [y]) []).filter
        (fun y => decide (2 ^ R p.1 ≤ 2 ^ p.2 * (vals p).count y)) := by
    apply Cslib.Kolmogorov.computable_list_filter hUnique
    exact hTest.to₂
  simpa [heavySamplerOutputs, vals] using hFiltered

/-- Coding theorem for computable samplers: there is a constant `C` such that every output `y`
of positive probability under the `n`-th law has plain complexity at most
`|sdNat n| + ⌈-log₂ (samplerLaw F R n y)⌉ + C`. -/
theorem exists_plain_le_sdNat_add_neg_logb
    {F : ℕ → List Bool → List Bool} {R : ℕ → ℕ}
    (hF : Computable fun p : ℕ × List Bool => F p.1 p.2) (hR : Computable R) :
    ∃ C : ℕ, ∀ (n : ℕ) (y : List Bool), 0 < samplerLaw F R n y →
      plain y ≤
        (((sdNat n).length +
          ⌈-Real.logb 2 (samplerLaw F R n y).toReal⌉₊ + C : ℕ) : ℕ∞) := by
  obtain ⟨d, hd, hd_spec⟩ := exists_primrec_decodeSdNat
  have hfold : Computable (fun b : List Bool => b.foldr Nat.bit 0) :=
    Primrec.list_foldr_nat_bit.to_comp
  have hbranch : Computable fun z : List Bool × (ℕ × List Bool) =>
      ((heavySamplerOutputs F R z.2.1 z.2.2.length)[z.2.2.foldr Nat.bit 0]?).getD [] := by
    have hlist : Computable fun z : List Bool × (ℕ × List Bool) =>
        heavySamplerOutputs F R z.2.1 z.2.2.length := by
      exact (computable_heavySamplerOutputs hF hR).comp
        (Computable.pair (Computable.fst.comp Computable.snd)
          (Computable.list_length.comp (Computable.snd.comp Computable.snd)))
    exact Computable.option_getD
      (Computable.list_getElem?.comp hlist
        (hfold.comp (Computable.snd.comp Computable.snd))) (Computable.const [])
  let g : List Bool → List Bool := fun q =>
    Option.casesOn (d q) [] fun p =>
      ((heavySamplerOutputs F R p.1 p.2.length)[p.2.foldr Nat.bit 0]?).getD []
  have hg : Computable g := by
    dsimp [g]
    exact Computable.option_casesOn hd.to_comp (Computable.const []) hbranch.to₂
  have hmachine : Turing.MultiTapeTM.IsComputable g
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)) :=
    Turing.MultiTapeTM.isComputable_of_computable_enc g hg (fun _ => rfl)
  obtain ⟨kMachine, State, hfinite, tm, htm⟩ :=
    Turing.MultiTapeTM.isComputable_iff.mp hmachine
  obtain ⟨C, hC⟩ :=
    DescriptionMethod.exists_ecomplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨C, fun n y hy => ?_⟩
  let k := ⌈-Real.logb 2 (samplerLaw F R n y).toReal⌉₊
  have hmem : y ∈ heavySamplerOutputs F R n k := by
    exact mem_heavySamplerOutputs_of_samplerLaw F R hy
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hmem
  have hindex : i < (heavySamplerOutputs F R n k).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hlen : (heavySamplerOutputs F R n k).length ≤ 2 ^ k :=
    length_heavySamplerOutputs_le F R n k
  have hipow : i < 2 ^ k := hindex.trans_le hlen
  have hibits : i.bits.length ≤ k := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 hipow
  let b := i.bits ++ List.replicate (k - i.bits.length) false
  have hblen : b.length = k := by
    dsimp [b]
    simp only [List.length_append, List.length_replicate]
    omega
  have hbval : b.foldr Nat.bit 0 = i := by
    dsimp [b]
    rw [Nat.foldr_bit_append_replicate_false, Nat.foldr_bit_bits]
  let q := sdNat n ++ b
  have hdq : d q = some (n, b) := by
    apply (hd_spec q n b).2
    rfl
  have hdecode : g q = y := by
    simp [g, q, hdq, hblen, hbval, hget]
  have hcomp : tm.Computes q y := by
    simpa [hdecode] using htm q
  have hmachineBound : (DescriptionMethod.ofMultiTapeTM tm).ecomplexity y ≤ q.length :=
    DescriptionMethod.ecomplexity_ofMultiTapeTM_le hcomp
  calc
    plain y ≤ (DescriptionMethod.ofMultiTapeTM tm).ecomplexity y + C := by
      simpa [plain] using hC y
    _ ≤ (q.length : ℕ∞) + C := add_le_add_left hmachineBound C
    _ = ((q.length + C : ℕ) : ℕ∞) := by simp
    _ = (((sdNat n).length + k + C : ℕ) : ℕ∞) := by
      simp [q, hblen, List.length_append, Nat.add_assoc]

/-- If every string of an event `S` has probability at most `4 μ(S) 2^{-N}`, then the strings of
`S` of plain complexity below `N - 6` have probability at most `μ(S) / 16`. -/
theorem outerMeasure_plain_lt_le_div_sixteen {μ : PMF (List Bool)} {S : Set (List Bool)}
    {N : ℕ} (hN : 6 ≤ N)
    (hub : ∀ y ∈ S, (μ y).toReal ≤ 4 * (μ.toOuterMeasure S).toReal * (2 : ℝ)⁻¹ ^ N) :
    (μ.toOuterMeasure {y ∈ S | plain y < ((N - 6 : ℕ) : ℕ∞)}).toReal ≤
      (μ.toOuterMeasure S).toReal / 16 := by
  classical
  let r := N - 6
  let low : Set (List Bool) := {y | plain y < (r : ℕ∞)}
  have hlow : low.encard < 2 ^ r := by
    simpa [low, plain] using
      (DescriptionMethod.universalTM.encard_setOf_ecomplexity_lt r)
  have hlowFinite : low.Finite :=
    (Set.encard_lt_top_iff).mp (hlow.trans (ENat.natCast_lt_top _))
  let T := hlowFinite.toFinset.filter fun y => y ∈ S
  have hlowCard : hlowFinite.toFinset.card < 2 ^ r := by
    exact_mod_cast (show (hlowFinite.toFinset.card : ℕ∞) < 2 ^ r by
      rw [← hlowFinite.encard_eq_coe_toFinset_card]
      exact hlow)
  have hTcard : T.card ≤ 2 ^ r :=
    (Finset.card_filter_le _ _).trans hlowCard.le
  have hsub : {y ∈ S | plain y < ((N - 6 : ℕ) : ℕ∞)} ⊆ (T : Set (List Bool)) := by
    intro y hy
    have hyLow : y ∈ low := by
      simpa [low, r] using hy.2
    exact Finset.mem_coe.mpr <| Finset.mem_filter.mpr
      ⟨hlowFinite.mem_toFinset.mpr hyLow, hy.1⟩
  let q := (μ.toOuterMeasure S).toReal
  let c := 4 * q * (2 : ℝ)⁻¹ ^ N
  have hc : 0 ≤ c := by positivity
  have hpoint (y : List Bool) (hy : y ∈ T) : (μ y).toReal ≤ c := by
    simpa [c, q] using hub y (Finset.mem_filter.mp hy).2
  have hsum : (μ.toOuterMeasure (T : Set (List Bool))).toReal =
      ∑ y ∈ T, (μ y).toReal := by
    rw [PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ y)]
  have hbound : (μ.toOuterMeasure (T : Set (List Bool))).toReal ≤
      (T.card : ℝ) * c := by
    rw [hsum]
    calc
      (∑ y ∈ T, (μ y).toReal) ≤ ∑ y ∈ T, c :=
        Finset.sum_le_sum fun y hy => hpoint y hy
      _ = (T.card : ℝ) * c := by simp
  have hTcardReal : (T.card : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast hTcard
  have hpow : (2 : ℝ) ^ r * c = q / 16 := by
    have hrN : r + 6 = N := by dsimp [r]; omega
    dsimp [c]
    rw [← hrN]
    rw [inv_pow, pow_add]
    norm_num
    field_simp
    ring
  calc
    (μ.toOuterMeasure {y ∈ S | plain y < ((N - 6 : ℕ) : ℕ∞)}).toReal ≤
        (μ.toOuterMeasure (T : Set (List Bool))).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
    _ ≤ (T.card : ℝ) * c := hbound
    _ ≤ (2 : ℝ) ^ r * c := mul_le_mul_of_nonneg_right hTcardReal hc
    _ = q / 16 := hpow
    _ = (μ.toOuterMeasure S).toReal / 16 := by rfl

/-- For a law on strings of length at most `L`, the strings whose plain complexity is below their
surprise `-log₂ μ(y)` minus `k` have probability at most `(L + copyOverhead + 1) 2^{1-k}`. -/
theorem prob_plain_lt_neg_logb_le {μ : PMF (List Bool)} {L : ℕ}
    (hlen : ∀ y ∈ μ.support, y.length ≤ L) (k : ℕ) :
    (μ.toOuterMeasure {y | (plainNat y : ℝ) < -Real.logb 2 (μ y).toReal - k}).toReal ≤
      (L + copyOverhead + 1 : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
  classical
  let E : Set (List Bool) := {y | (plainNat y : ℝ) < -Real.logb 2 (μ y).toReal - k}
  have hE_support : E ⊆ μ.support := by
    intro y hy
    by_contra hnot
    have hz : μ y = 0 := by
      by_contra hn
      exact hnot ((PMF.mem_support_iff μ y).2 hn)
    have hy' : (plainNat y : ℝ) < -Real.logb 2 (μ y).toReal - k := by
      simpa [E] using hy
    rw [hz] at hy'
    simp only [ENNReal.toReal_zero, Real.logb_zero] at hy'
    have hnonneg : 0 ≤ (plainNat y : ℝ) := Nat.cast_nonneg _
    linarith
  have hfin : μ.support.Finite := (List.finite_length_le Bool L).subset hlen
  let T := hfin.toFinset.filter fun y => y ∈ E
  have hET : E ⊆ (T : Set (List Bool)) := by
    intro y hy
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    exact ⟨hfin.mem_toFinset.mpr (hE_support hy), hy⟩
  have hmeasure : (μ.toOuterMeasure (T : Set (List Bool))).toReal =
      ∑ y ∈ T, (μ y).toReal := by
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum]
    intro y hy
    exact PMF.apply_ne_top μ y
  let M := L + copyOverhead
  have hmap : ∀ y ∈ T, plainNat y ∈ Finset.range (M + 1) := by
    intro y hy
    have hyE : y ∈ E := (Finset.mem_filter.mp hy).2
    have hyS : y ∈ μ.support := hfin.mem_toFinset.mp (Finset.mem_filter.mp hy).1
    have hleny := hlen y hyS
    have hplainE : (plainNat y : ℕ∞) ≤ (y.length + copyOverhead : ℕ∞) := by
      rw [natCast_plainNat]
      exact plain_le_length_add y
    have hplain : plainNat y ≤ y.length + copyOverhead := by exact_mod_cast hplainE
    simp only [Finset.mem_range]
    dsimp [M]
    omega
  have hdecomp :
      (∑ v ∈ Finset.range (M + 1),
        ∑ y ∈ T with plainNat y = v, (μ y).toReal) = ∑ y ∈ T, (μ y).toReal :=
    Finset.sum_fiberwise_of_maps_to hmap _
  let bnd (v : ℕ) : ℝ := (2 : ℝ) ^ (-(v : ℝ) - k)
  have hpow (v : ℕ) : (2 : ℝ) ^ (v + 1) * bnd v = (2 : ℝ) ^ (1 - (k : ℤ)) := by
    dsimp [bnd]
    rw [← Real.rpow_natCast (2 : ℝ) (v + 1), ← Real.rpow_intCast (2 : ℝ) (1 - (k : ℤ))]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hlevel (v : ℕ) (hv : v ∈ Finset.range (M + 1)) :
      (∑ y ∈ T with plainNat y = v, (μ y).toReal) ≤ (2 : ℝ) ^ (1 - (k : ℤ)) := by
    let Fv := T.filter fun y => plainNat y = v
    have hsub : (Fv : Set (List Bool)) ⊆ {y | plain y < ((v + 1 : ℕ) : ℕ∞)} := by
      intro y hy
      have hEq : plainNat y = v := (Finset.mem_filter.mp hy).2
      have hvlt : plainNat y < v + 1 := by omega
      have hvlt' : (plainNat y : ℕ∞) < (v + 1 : ℕ∞) := by exact_mod_cast hvlt
      simpa [natCast_plainNat] using hvlt'
    have hlow : {y | plain y < ((v + 1 : ℕ) : ℕ∞)}.encard < (2 ^ (v + 1) : ℕ∞) := by
      exact DescriptionMethod.universalTM.encard_setOf_ecomplexity_lt (v + 1)
    have henc : (Fv : Set (List Bool)).encard < (2 ^ (v + 1) : ℕ∞) :=
      (Set.encard_le_encard hsub).trans_lt hlow
    have hencEq : (Fv : Set (List Bool)).encard = (Fv.card : ℕ∞) := by
      rw [Set.Finite.encard_eq_coe_toFinset_card (Finset.finite_toSet Fv)]
      simp
    have hcardlt : Fv.card < 2 ^ (v + 1) := by
      exact_mod_cast (hencEq ▸ henc)
    have hcard : (Fv.card : ℝ) ≤ (2 : ℝ) ^ (v + 1) := by exact_mod_cast hcardlt.le
    have hpoint (y : List Bool) (hy : y ∈ Fv) : (μ y).toReal < bnd v := by
      have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
      have hyE : y ∈ E := (Finset.mem_filter.mp hyT).2
      have hyS : y ∈ μ.support := hfin.mem_toFinset.mp (Finset.mem_filter.mp hyT).1
      have hp : 0 < (μ y).toReal :=
        ENNReal.toReal_pos (PMF.mem_support_iff μ y |>.mp hyS) (PMF.apply_ne_top μ y)
      have hevent : (plainNat y : ℝ) < -Real.logb 2 (μ y).toReal - k := by
        simpa [E] using hyE
      have hEq : plainNat y = v := (Finset.mem_filter.mp hy).2
      rw [hEq] at hevent
      have hlog : Real.logb 2 (μ y).toReal < -(v : ℝ) - k := by linarith
      have hpow' : (μ y).toReal < (2 : ℝ) ^ (-(v : ℝ) - k) :=
        (Real.logb_lt_iff_lt_rpow one_lt_two hp).mp hlog
      simpa [bnd] using hpow'
    have hsum :
        (∑ y ∈ T with plainNat y = v, (μ y).toReal) ≤ (Fv.card : ℝ) * bnd v := by
      calc
        (∑ y ∈ T with plainNat y = v, (μ y).toReal) = ∑ y ∈ Fv, (μ y).toReal := by
          simp [Fv, Finset.sum_filter]
        _ ≤ ∑ y ∈ Fv, bnd v := Finset.sum_le_sum fun y hy => (hpoint y hy).le
        _ = (Fv.card : ℝ) * bnd v := by simp [bnd]
    calc
      (∑ y ∈ T with plainNat y = v, (μ y).toReal) ≤ (Fv.card : ℝ) * bnd v := hsum
      _ ≤ (2 : ℝ) ^ (v + 1) * bnd v :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 : ℝ) ^ (1 - (k : ℤ)) := hpow v
  have hsumlevels :
      (∑ v ∈ Finset.range (M + 1),
        ∑ y ∈ T with plainNat y = v, (μ y).toReal) ≤
      (M + 1 : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
    calc
      _ ≤ ∑ _v ∈ Finset.range (M + 1), (2 : ℝ) ^ (1 - (k : ℤ)) :=
        Finset.sum_le_sum fun v hv => hlevel v hv
      _ = _ := by simp
  calc
    (μ.toOuterMeasure E).toReal ≤ (μ.toOuterMeasure (T : Set (List Bool))).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hET
    _ = ∑ y ∈ T, (μ y).toReal := hmeasure
    _ = ∑ v ∈ Finset.range (M + 1),
        ∑ y ∈ T with plainNat y = v, (μ y).toReal := hdecomp.symm
    _ ≤ (M + 1 : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := hsumlevels
    _ = (L + copyOverhead + 1 : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
      simp [M]

/-- The dyadic `m`-th root of `n`: `2 ^ (⌊log₂ n⌋ / m)`. -/
def rescale (m n : ℕ) : ℕ := 2 ^ (Nat.log 2 n / m)

/-- The lower end `2 ^ (m j)` of the `j`-th fiber of `rescale m`. -/
def fiberLo (m j : ℕ) : ℕ := 2 ^ (m * j)

/-- The upper end (exclusive) `2 ^ (m (j + 1))` of the `j`-th fiber of `rescale m`. -/
def fiberHi (m j : ℕ) : ℕ := 2 ^ (m * (j + 1))

/-- For `m, n ≥ 1`, `rescale m n ^ m ≤ n < (2 rescale m n) ^ m`. -/
theorem rescale_pow_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (rescale m n) ^ m ≤ n ∧ n < (2 * rescale m n) ^ m := by
  change (2 ^ (Nat.log 2 n / m)) ^ m ≤ n ∧
    n < (2 * 2 ^ (Nat.log 2 n / m)) ^ m
  have hmpos : 0 < m := by omega
  have hloglt : Nat.log 2 n < m * (Nat.log 2 n / m + 1) := by
    simpa [Nat.mul_comm] using
      (Nat.div_lt_iff_lt_mul hmpos).1 (Nat.lt_succ_self (Nat.log 2 n / m))
  have hexp : Nat.log 2 n + 1 ≤ m * (Nat.log 2 n / m + 1) := by omega
  have hbase : 2 * 2 ^ (Nat.log 2 n / m) =
      2 ^ (Nat.log 2 n / m + 1) := by
    rw [pow_succ]
    exact Nat.mul_comm _ _
  have hupperPow : (2 * 2 ^ (Nat.log 2 n / m)) ^ m =
      2 ^ (m * (Nat.log 2 n / m + 1)) := by
    rw [hbase, ← pow_mul]
    exact congrArg (fun k : ℕ => 2 ^ k) (Nat.mul_comm _ _)
  constructor
  · calc
      (2 ^ (Nat.log 2 n / m)) ^ m =
          2 ^ (m * (Nat.log 2 n / m)) := by
            rw [← pow_mul]
            exact congrArg (fun k : ℕ => 2 ^ k) (Nat.mul_comm _ _)
      _ ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.mul_div_le (Nat.log 2 n) m)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  · calc
      n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      _ ≤ 2 ^ (m * (Nat.log 2 n / m + 1)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      _ = (2 * 2 ^ (Nat.log 2 n / m)) ^ m := hupperPow.symm

/-- `n` lies in the `j`-th fiber if and only if `n ≥ 1` and `⌊log₂ n⌋ / m = j`. -/
theorem mem_rescaleFiber_iff {m j n : ℕ} (hm : 1 ≤ m) :
    (fiberLo m j ≤ n ∧ n < fiberHi m j) ↔ (1 ≤ n ∧ Nat.log 2 n / m = j) := by
  have hmpos : 0 < m := by omega
  constructor
  · rintro ⟨hlo, hhi⟩
    have hnpos : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hlo
    have hloglo : m * j ≤ Nat.log 2 n := by
      apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hnpos.ne').2
      simpa [fiberLo] using hlo
    have hloghi : Nat.log 2 n < m * (j + 1) := by
      apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hnpos.ne').2
      simpa [fiberHi] using hhi
    have hquotlo : j ≤ Nat.log 2 n / m := by
      apply (Nat.le_div_iff_mul_le hmpos).2
      simpa [Nat.mul_comm] using hloglo
    have hquothi : Nat.log 2 n / m < j + 1 := by
      apply (Nat.div_lt_iff_lt_mul hmpos).2
      simpa [Nat.mul_comm] using hloghi
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn, hquot⟩
    have hn0 : n ≠ 0 := by omega
    have hquotlo : j ≤ Nat.log 2 n / m := by rw [hquot]
    have hquothi : Nat.log 2 n / m < j + 1 := by rw [hquot]; omega
    have hloglo : m * j ≤ Nat.log 2 n := by
      have h := (Nat.le_div_iff_mul_le hmpos).1 hquotlo
      simpa [Nat.mul_comm] using h
    have hloghi : Nat.log 2 n < m * (j + 1) := by
      have h := (Nat.div_lt_iff_lt_mul hmpos).1 hquothi
      simpa [Nat.mul_comm] using h
    constructor
    · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).1 hloglo
    · apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn0).1 hloghi

/-- On the `j`-th fiber, `rescale m n = 2 ^ j`. -/
theorem rescale_of_mem_fiber {m j n : ℕ} (hm : 1 ≤ m)
    (hlo : fiberLo m j ≤ n) (hhi : n < fiberHi m j) :
    rescale m n = 2 ^ j := by
  have hq : Nat.log 2 n / m = j :=
    ((mem_rescaleFiber_iff hm).mp ⟨hlo, hhi⟩).2
  change 2 ^ (Nat.log 2 n / m) = 2 ^ j
  rw [hq]

/-- For fixed `m ≥ 1`, `rescale m` is polynomial-time computable in unary. -/
theorem computableInPolyTime_rescale (m : ℕ) (_hm : 1 ≤ m) :
    Turing.MultiTapeTM.ComputableInPolyTime (rescale m)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  have hlog : ComputableInPolyTime (Nat.log 2) encUnary encUnary :=
    ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary
  have hquot : ComputableInPolyTime (fun n : ℕ => Nat.log 2 n / m) encUnary encUnary :=
    (ComputableInPolyTime.unary_div_const m).comp hlog
  have hpow : ComputableInPolyTime
      (fun n : ℕ => 2 ^ (Nat.log 2 n / m)) encUnary encNat := by
    exact ComputableInPolyTime.binary_two_pow.comp hquot
  have hbound : ComputableInPolyTime (fun n : ℕ => max n 1) encUnary encUnary := by
    exact ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  have hle : ∀ n : ℕ, 2 ^ (Nat.log 2 n / m) ≤ max n 1 := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hdiv : Nat.log 2 n / m ≤ Nat.log 2 n := Nat.div_le_self _ _
      calc
        2 ^ (Nat.log 2 n / m) ≤ 2 ^ Nat.log 2 n :=
          Nat.pow_le_pow_right (by omega) hdiv
        _ ≤ n := Nat.pow_log_le_self 2 hn
        _ ≤ max n 1 := le_max_left n 1
  have hresult : ComputableInPolyTime
      (fun n : ℕ => 2 ^ (Nat.log 2 n / m)) encUnary encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hpow hbound hle
  change ComputableInPolyTime (fun n : ℕ => 2 ^ (Nat.log 2 n / m)) encUnary encUnary
  exact hresult

end Cslib.Kolmogorov
