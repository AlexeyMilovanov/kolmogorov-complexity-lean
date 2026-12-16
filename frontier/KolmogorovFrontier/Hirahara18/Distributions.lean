/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Foundations.Data.List.Append
public import Mathlib.Data.Fintype.Fin

/-!
# Hirahara's distribution `D^KT`, the language `MINKT[r]` and dense random tests

The word `1^t 0 x` encodes the pair `(x, 1^t)`. At word length `N ≥ 2` the distribution `D^KT_N`
picks a length `n ∈ {1, …, N − 1}` uniformly, then `x ∈ {0,1}^n` uniformly, and outputs
`1^{N−1−n} 0 x`. The language `MINKT[r]` consists of the words `1^t 0 x` with `K^t(x) < r(|x|)`.
The pair is a distributional problem in `DistNP`: the language is in `NP` and the cumulative
distribution function of `D^KT` has a closed form computable in polynomial time.

A dense random test is a polynomial-time test that accepts only `K^t`-random strings (for the
threshold `r`) and accepts a constant fraction of every large length. An errorless average-case
algorithm for `(MINKT[r], D^KT)` with failure probability `1/(6m)` gives such a test.

## Main definitions

* `Cslib.Kolmogorov.Hirahara18.padWord`, `Cslib.Kolmogorov.Hirahara18.distKT`: the padded words
  and the ensemble `D^KT`.
* `Cslib.Kolmogorov.Hirahara18.randLang`, `Cslib.Kolmogorov.Hirahara18.randDist`: `MINKT[r]` and
  the distributional problem `(MINKT[r], D^KT)`.
* `Cslib.Kolmogorov.Hirahara18.hDelta`: the failure bound `1/(6m)`.
* `Cslib.Kolmogorov.Hirahara18.DenseRandomTest`: a polynomial-time dense subset of the
  `K^t`-random strings.

## Main results

* `Cslib.Kolmogorov.Hirahara18.distKT_pComp`: `D^KT` is polynomial-time computable.
* `Cslib.Kolmogorov.Hirahara18.minkt_distKT_mem_DistNP`: `(MINKT[r], D^KT) ∈ DistNP`.
* `Cslib.Kolmogorov.Hirahara18.exists_denseRandomTest`: an errorless heuristic gives a dense
  random test.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Definitions 4.1, 4.2, 4.13, 4.14, Fact 4.15 and Lemma 4.17.
-/

public section

namespace Cslib.Kolmogorov.Hirahara18

open Cslib.Complexity

/-! ### The distribution `D^KT` -/

/-- The word `1^t 0 x` of the pair `(x, 1^t)`. -/
def padWord (t : ℕ) (x : List Bool) : List Bool := List.replicate t true ++ false :: x

/-- The distribution of `D^KT` on words of length `N` (see `distKT`). -/
noncomputable def distKTAt (N : ℕ) : PMF (List Bool) :=
  if 2 ≤ N then
    (Cslib.Probability.PMF.uniformOfFintype (Fin (N - 2 + 1))).bind fun i =>
      (Cslib.BitString.uniformList (i + 1)).map fun x => padWord (N - 2 - i) x
  else PMF.pure (List.replicate N true)

/-- Every word in the support of `D^KT` at `N` has length `N`. -/
theorem length_eq_of_mem_support_distKTAt (N : ℕ) (w : List Bool)
    (hw : w ∈ (distKTAt N).support) : w.length = N := by
  by_cases hN : 2 ≤ N
  · simp only [distKTAt, ite_eq_left hN] at hw
    obtain ⟨i, hi, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    have hxlen := Cslib.BitString.length_of_mem_support_uniformList hx
    simp only [padWord, List.length_append, List.length_replicate, List.length_cons, hxlen]
    have hi_lt : (i : ℕ) < N - 2 + 1 := i.isLt
    omega
  · simp only [distKTAt, ite_eq_right hN, PMF.mem_support_pure_iff] at hw
    rw [hw]
    simp

/-- Hirahara's ensemble `D^KT`, indexed by the word length `N = m + 1`: for `N ≥ 2` it picks
`i < N − 1` uniformly, then `x ∈ {0,1}^{i+1}` uniformly, and outputs `1^{N−2−i} 0 x`; for `N ≤ 1`
it is the point mass on `1^N`. -/
noncomputable def distKT : Ensemble where
  dist := distKTAt
  length_eq := length_eq_of_mem_support_distKTAt

/-- The length of `1^t 0 x` is `t + 1 + |x|`. -/
theorem length_padWord (t : ℕ) (x : List Bool) : (padWord t x).length = t + 1 + x.length := by
  simp [padWord]; omega

/-- The first `false` of `1^t 0 x` is at position `t`. -/
theorem idxOf_false_padWord (t : ℕ) (x : List Bool) : (padWord t x).idxOf false = t := by
  simp [padWord]

/-- Dropping the first `t + 1` letters of `1^t 0 x` gives `x`. -/
theorem drop_padWord (t : ℕ) (x : List Bool) : (padWord t x).drop (t + 1) = x := by
  simp [padWord, List.drop_append]

/-- The map `(t, x) ↦ 1^t 0 x` is injective. -/
theorem padWord_inj {t t' : ℕ} {x x' : List Bool} (h : padWord t x = padWord t' x') :
    t = t' ∧ x = x' := by
  have hidx := congrArg (fun w : List Bool => w.idxOf false) h
  have ht : t = t' := by
    simpa only [idxOf_false_padWord] using hidx
  refine ⟨ht, ?_⟩
  subst t'
  have hdrop := congrArg (fun w : List Bool => w.drop (t + 1)) h
  simpa only [drop_padWord] using hdrop

/-- Every word `1^t 0 x` with `x` nonempty lies in the support of `D^KT` at its length. -/
theorem padWord_mem_support_distKT {t : ℕ} {x : List Bool} (hx : x ≠ []) :
    padWord t x ∈ (distKT.dist (t + 1 + x.length)).support := by
  classical
  have hxlen : 1 ≤ x.length := by
    cases x with
    | nil => exact (hx rfl).elim
    | cons b xs => simp
  let N := t + 1 + x.length
  have hN : 2 ≤ N := by
    dsimp [N]
    omega
  let i : Fin (N - 2 + 1) := ⟨x.length - 1, by
    dsimp [N]
    omega⟩
  have hi : i ∈
      (Cslib.Probability.PMF.uniformOfFintype (Fin (N - 2 + 1))).support := by
    exact Cslib.Probability.PMF.mem_support_uniformOfFintype i
  have hxmem : x ∈ (Cslib.BitString.uniformList (i + 1)).support := by
    apply Cslib.BitString.mem_support_uniformList_iff.mpr
    dsimp [i]
    omega
  change padWord t x ∈ (distKTAt N).support
  rw [distKTAt, ite_eq_left hN]
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨i, hi, ?_⟩
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨x, hxmem, ?_⟩
  congr 1
  dsimp [N, i]
  omega

/-- At length `N ≥ 2` the support of `D^KT` consists of words `1^t 0 x` with `x` nonempty. -/
theorem exists_padWord_of_mem_support_distKT {N : ℕ} {w : List Bool} (hN : 2 ≤ N)
    (hw : w ∈ (distKT.dist N).support) : ∃ t x, x ≠ [] ∧ w = padWord t x := by
  change w ∈ (distKTAt N).support at hw
  simp only [distKTAt, hN] at hw
  obtain ⟨i, hi, hw⟩ := (PMF.mem_support_bind_iff _ _ w).mp hw
  obtain ⟨x, hx, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  refine ⟨N - 2 - i, x, ?_, hEq.symm⟩
  intro hxnil
  have hxlen := Cslib.BitString.length_of_mem_support_uniformList hx
  rw [hxnil] at hxlen
  simp at hxlen

/-- For `N ≥ 2`, the `D^KT_N`-mass of a set `E` is the average over the lengths `n = i + 1` of
the uniform mass of the strings `x` with `1^{N−2−i} 0 x ∈ E`. -/
theorem distKT_toOuterMeasure {N : ℕ} (hN : 2 ≤ N) (E : Set (List Bool)) :
    (distKT.dist N).toOuterMeasure E =
      ∑ i : Fin (N - 2 + 1), ((N - 1 : ℕ) : ENNReal)⁻¹ *
        (Cslib.BitString.uniformList (i + 1)).toOuterMeasure
          {x | padWord (N - 2 - i) x ∈ E} := by
  classical
  change (distKTAt N).toOuterMeasure E = _
  rw [distKTAt, ite_eq_left hN, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  have hcard : Fintype.card (Fin (N - 2 + 1)) = N - 1 := by
    simp
    omega
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, hcard,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- The uniform mass of a property on `n`-bit lists is the number of `u : Fin n → Bool` with the
property divided by `2^n`. -/
theorem uniformList_toOuterMeasure (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    (Cslib.BitString.uniformList n).toOuterMeasure {x | P x} =
      ((Finset.univ.filter fun u : Fin n → Bool => P (List.ofFn u)).card : ENNReal) /
        ((2 ^ n : ℕ) : ENNReal) := by
  classical
  rw [Cslib.BitString.uniformList, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  rw [hcard, div_eq_mul_inv]

/-- The numerator of the cumulative distribution function of `D^KT` at `w`. -/
def distKTNum (w : List Bool) : ℕ :=
  if w.length < 2 then (if w.idxOf false = w.length then 1 else 0)
  else if w.length ≤ w.idxOf false + 1 then 1
  else w.idxOf false * 2 ^ (w.drop (w.idxOf false + 1)).length +
    Cslib.BitString.binaryValue (w.drop (w.idxOf false + 1)) + 1

/-- The denominator of the cumulative distribution function of `D^KT` at `w`. -/
def distKTDen (w : List Bool) : ℕ :=
  if w.length < 2 ∨ w.length ≤ w.idxOf false + 1 then 1
  else (w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length

/-- The binary value of a padded word plus the weight of its payload block is the value of the
full leading-one block plus the payload value. -/
private theorem binaryValue_padWord_add_payloadWeight (t : ℕ) (x : List Bool) :
    Cslib.BitString.binaryValue (padWord t x) + 2 ^ (x.length + 1) =
      2 ^ (t + 1 + x.length) + Cslib.BitString.binaryValue x := by
  rw [padWord, Cslib.BitString.binaryValue_append, Cslib.BitString.binaryValue_cons]
  simp only [Bool.toNat_false, zero_mul, zero_add, List.length_cons]
  have hrep := Cslib.BitString.binaryValue_replicate_true t
  calc
    (Cslib.BitString.binaryValue (List.replicate t true) * 2 ^ (x.length + 1) +
        Cslib.BitString.binaryValue x) + 2 ^ (x.length + 1) =
      (Cslib.BitString.binaryValue (List.replicate t true) + 1) *
        2 ^ (x.length + 1) + Cslib.BitString.binaryValue x := by ring
    _ = 2 ^ t * 2 ^ (x.length + 1) + Cslib.BitString.binaryValue x := by rw [hrep]
    _ = 2 ^ (t + (x.length + 1)) + Cslib.BitString.binaryValue x := by
      rw [← Nat.pow_add]
    _ = 2 ^ (t + 1 + x.length) + Cslib.BitString.binaryValue x := by
      rw [Nat.add_assoc, Nat.add_comm 1 x.length]

/-- At a fixed total word length, a smaller leading one-run gives a strictly smaller binary
value. -/
private theorem binaryValue_padWord_lt_of_lt_padding (N s t : ℕ) (y x : List Bool)
    (hY : s + 1 + y.length = N) (hX : t + 1 + x.length = N) (hst : s < t) :
    Cslib.BitString.binaryValue (padWord s y) <
      Cslib.BitString.binaryValue (padWord t x) := by
  have hylen : x.length + 1 ≤ y.length := by omega
  let vY := Cslib.BitString.binaryValue (padWord s y)
  let vX := Cslib.BitString.binaryValue (padWord t x)
  let pY := 2 ^ (y.length + 1)
  let pX := 2 ^ (x.length + 1)
  have hValY : vY + pY = 2 ^ N + Cslib.BitString.binaryValue y := by
    simpa [vY, pY, hY] using binaryValue_padWord_add_payloadWeight s y
  have hValX : vX + pX = 2 ^ N + Cslib.BitString.binaryValue x := by
    simpa [vX, pX, hX] using binaryValue_padWord_add_payloadWeight t x
  have hpY : pY = 2 ^ y.length + 2 ^ y.length := by
    dsimp [pY]
    rw [Nat.pow_succ]
    omega
  have hpX : pX ≤ 2 ^ y.length := by
    dsimp [pX]
    gcongr
  have hby := Cslib.BitString.binaryValue_lt_two_pow y
  have hsum : vY + pY + pX < vX + pX + pY := by
    rw [hValY, hValX, hpY]
    omega
  dsimp [vY, vX] at hsum ⊢
  omega

/-- With the same leading one-run and equal payload lengths, comparing padded values is exactly
comparing payload values. -/
private theorem binaryValue_padWord_le_iff (t : ℕ) (y x : List Bool)
    (hlen : y.length = x.length) :
    (Cslib.BitString.binaryValue (padWord t y) ≤
      Cslib.BitString.binaryValue (padWord t x)) ↔
      Cslib.BitString.binaryValue y ≤ Cslib.BitString.binaryValue x := by
  have hValY := binaryValue_padWord_add_payloadWeight t y
  have hValX := binaryValue_padWord_add_payloadWeight t x
  rw [hlen] at hValY
  constructor <;> intro h <;> omega

/-- Among all payloads of a fixed length, exactly `binaryValue x + 1` have value at most
`binaryValue x`. -/
private theorem card_binaryValue_le (n : ℕ) (x : List Bool) (hx : x.length = n) :
    (Finset.univ.filter (fun u : Fin n → Bool =>
      Cslib.BitString.binaryValue (List.ofFn u) ≤ Cslib.BitString.binaryValue x)).card =
      Cslib.BitString.binaryValue x + 1 := by
  rw [← Finset.card_range (Cslib.BitString.binaryValue x + 1)]
  refine Finset.card_bij (fun u _ => Cslib.BitString.binaryValue (List.ofFn u))
    (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2))
    (fun u _ v _ h => List.ofFn_injective
      (Cslib.BitString.binaryValue_injective_of_length_eq (by simp only [List.length_ofFn]) h))
    fun k hk => ?_
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨u, hu⟩ :=
    Cslib.BitString.exists_binaryValue_eq (t := n) (hk'.trans_lt (by
      simpa [hx] using Cslib.BitString.binaryValue_lt_two_pow x))
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.trans_le hk'⟩, hu⟩

/-- The mass of a length slice is determined by comparing its leading one-run with the threshold. -/
private theorem distKT_sliceMass (N t : ℕ) (x : List Bool)
    (i : Fin (N - 2 + 1)) (hN : 2 ≤ N) (ht : t ≤ N - 2)
    (hx : x.length = N - 1 - t) :
    (Cslib.BitString.uniformList (i + 1)).toOuterMeasure
        {y | Cslib.BitString.binaryValue (padWord (N - 2 - i) y) ≤
          Cslib.BitString.binaryValue (padWord t x)} =
      if N - 2 - i < t then 1 else if t < N - 2 - i then 0 else
        ((Cslib.BitString.binaryValue x + 1 : ℕ) : ENNReal) /
          ((2 ^ x.length : ℕ) : ENNReal) := by
  classical
  let s := N - 2 - i
  have hi : (i : ℕ) ≤ N - 2 := by omega
  have hX : t + 1 + x.length = N := by omega
  rw [uniformList_toOuterMeasure]
  by_cases hslt : s < t
  · have hfilter : Finset.univ.filter (fun u : Fin (i + 1) → Bool =>
        Cslib.BitString.binaryValue (padWord s (List.ofFn u)) ≤
          Cslib.BitString.binaryValue (padWord t x)) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hY : s + 1 + (List.ofFn u).length = N := by
        simp only [List.length_ofFn]
        dsimp [s]
        omega
      rw [iff_true]
      exact (Nat.le_of_lt (binaryValue_padWord_lt_of_lt_padding N s t (List.ofFn u) x hY hX hslt))
    rw [hfilter]
    have hslt' : N - 2 - i < t := by simpa [s] using hslt
    have hcard : Fintype.card (Fin ((i : ℕ) + 1) → Bool) = 2 ^ ((i : ℕ) + 1) := by
      simp
    have hden : ((2 ^ ((i : ℕ) + 1) : ℕ) : ENNReal) ≠ 0 := by positivity
    have htop : ((2 ^ ((i : ℕ) + 1) : ℕ) : ENNReal) ≠ ⊤ := by simp
    rw [Finset.card_univ, hcard]
    rw [ENNReal.div_self hden htop]
    simp [hslt']
  · by_cases hgt : t < s
    · have hfilter : Finset.univ.filter (fun u : Fin (i + 1) → Bool =>
          Cslib.BitString.binaryValue (padWord s (List.ofFn u)) ≤
            Cslib.BitString.binaryValue (padWord t x)) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬ (Cslib.BitString.binaryValue (padWord s (List.ofFn u)) ≤
            Cslib.BitString.binaryValue (padWord t x)) := by
          intro hu
          have hY : s + 1 + (List.ofFn u).length = N := by
            simp only [List.length_ofFn]
            dsimp [s]
            omega
          have hlt := binaryValue_padWord_lt_of_lt_padding N t s x (List.ofFn u) hX hY hgt
          exact (not_le_of_gt hlt) hu
        constructor
        · intro hu
          exact False.elim (hnot hu)
        · intro hu
          exact False.elim ((Finset.notMem_empty u) hu)
      have hnst : ¬ N - 2 - i < t := by omega
      have hgt' : t < N - 2 - i := by simpa [s] using hgt
      rw [hfilter]
      simp [hnst, hgt']
    · have hEq : s = t := by omega
      have hlen : x.length = i + 1 := by
        dsimp [s] at hEq
        omega
      have hfilter : Finset.univ.filter (fun u : Fin (i + 1) → Bool =>
          Cslib.BitString.binaryValue (padWord s (List.ofFn u)) ≤
            Cslib.BitString.binaryValue (padWord t x)) =
        Finset.univ.filter (fun u : Fin (i + 1) → Bool =>
          Cslib.BitString.binaryValue (List.ofFn u) ≤ Cslib.BitString.binaryValue x) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hEq]
        exact binaryValue_padWord_le_iff t (List.ofFn u) x (by simp [hlen])
      have hcard : (Finset.univ.filter (fun u : Fin (i + 1) → Bool =>
          Cslib.BitString.binaryValue (padWord s (List.ofFn u)) ≤
            Cslib.BitString.binaryValue (padWord t x))).card =
          Cslib.BitString.binaryValue x + 1 := by
        rw [hfilter]
        exact card_binaryValue_le (i + 1) x hlen
      have hEq' : N - 2 - i = t := by simpa [s] using hEq
      rw [hcard, hlen]
      simp [hEq']

/-- Summing the slice masses over the uniform payload length gives the cumulative mass below a
padded-word threshold. -/
private theorem distKT_cdf_paddedThreshold (N t n b : ℕ) (hN : 2 ≤ N)
    (ht : t ≤ N - 2) :
    ∑ i : Fin (N - 2 + 1), ((N - 1 : ℕ) : ENNReal)⁻¹ *
        (if N - 2 - i < t then 1 else if t < N - 2 - i then 0 else
          ((b + 1 : ℕ) : ENNReal) / ((2 ^ n : ℕ) : ENNReal)) =
      ((t * 2 ^ n + b + 1 : ℕ) : ENNReal) /
        (((N - 1) * 2 ^ n : ℕ) : ENNReal) := by
  classical
  let M := N - 2 + 1
  let P : Fin M → Prop := fun i => N - 2 - i < t
  let c : ENNReal := ((b + 1 : ℕ) : ENNReal) / ((2 ^ n : ℕ) : ENNReal)
  have hrev (i : Fin M) : (Fin.rev i : ℕ) = N - 2 - i := by
    simp [Fin.rev, M]
  have hcard : (Finset.univ.filter P).card = t := by
    calc
      (Finset.univ.filter P).card =
          (Finset.univ.filter fun i : Fin M => (i : ℕ) < t).card := by
        apply Finset.card_bij (fun i _ => Fin.rev i)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hri := hrev i
          omega
        · intro i hi j hj hij
          exact Fin.rev_injective hij
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨Fin.rev j, ?_, by simp⟩
          have hv : N - 2 - (Fin.rev j : ℕ) = (j : ℕ) := by
            simpa using (hrev (Fin.rev j)).symm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      _ = min M t := by
        simpa using (Fin.card_filter_val_lt (n := M) (m := t))
      _ = t := by
        rw [Nat.min_eq_right (by dsimp [M]; omega)]
  have hsumP : ∑ i : Fin M, (if P i then (1 : ENNReal) else 0) = (t : ENNReal) := by
    have hn : (Finset.univ.filter P).card =
        ∑ i : Fin M, (if P i then 1 else 0 : ℕ) := by
      simp
    calc
      ∑ i : Fin M, (if P i then (1 : ENNReal) else 0) =
          ((∑ i : Fin M, (if P i then 1 else 0 : ℕ)) : ENNReal) := by simp
      _ = ((Finset.univ.filter P).card : ENNReal) := by exact_mod_cast hn.symm
      _ = (t : ENNReal) := by exact_mod_cast hcard
  let i₀ : Fin M := ⟨N - 2 - t, by omega⟩
  have heq (i : Fin M) : N - 2 - i = t ↔ i = i₀ := by
    constructor
    · intro hi
      apply Fin.ext
      simp only [i₀]
      omega
    · intro hi
      subst i
      simp only [i₀]
      omega
  have hsumEq :
      ∑ i : Fin M, (if N - 2 - i = t then c else 0) = c := by
    simp [heq, i₀]
  have hsplit (i : Fin M) :
      (if N - 2 - i < t then 1 else if t < N - 2 - i then 0 else c) =
        (if P i then 1 else 0) + (if N - 2 - i = t then c else 0) := by
    by_cases hlt : N - 2 - i < t
    · have hne : N - 2 - i ≠ t := by omega
      simp [P, hlt, hne]
    · by_cases hgt : t < N - 2 - i
      · have hne : N - 2 - i ≠ t := by omega
        simp [P, hlt, hgt, hne]
      · have heq : N - 2 - i = t := by omega
        simp [P, heq]
  have hcore :
      ∑ i : Fin M, (if N - 2 - i < t then 1 else
        if t < N - 2 - i then 0 else c) = (t : ENNReal) + c := by
    calc
      ∑ i : Fin M, (if N - 2 - i < t then 1 else
          if t < N - 2 - i then 0 else c) =
        ∑ i : Fin M, ((if P i then 1 else 0) +
          (if N - 2 - i = t then c else 0)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hsplit i
      _ = (∑ i : Fin M, (if P i then 1 else 0)) +
          ∑ i : Fin M, (if N - 2 - i = t then c else 0) := Finset.sum_add_distrib
      _ = (t : ENNReal) + c := by rw [hsumP, hsumEq]
  let A : ENNReal := ((N - 1 : ℕ) : ENNReal)
  let B : ENNReal := ((2 ^ n : ℕ) : ENNReal)
  let T : ENNReal := (t : ENNReal)
  let C : ENNReal := ((b + 1 : ℕ) : ENNReal)
  have hB0 : B ≠ 0 := by positivity
  have hBtop : B ≠ ⊤ := by simp [B]
  have hT : T = T * B / B := (ENNReal.mul_div_cancel_right hB0 hBtop).symm
  have hinside : T + C / B =
      ((t * 2 ^ n + b + 1 : ℕ) : ENNReal) / B := by
    calc
      T + C / B = (T * B) / B + C / B :=
        congrArg (fun z : ENNReal => z + C / B) hT
      _ = (T * B + C) / B := ENNReal.div_add_div_same
      _ = ((t * 2 ^ n + b + 1 : ℕ) : ENNReal) / B := by
        simp [T, B, C, Nat.cast_mul, Nat.cast_add, add_assoc]
  calc
    (∑ i : Fin (N - 2 + 1), ((N - 1 : ℕ) : ENNReal)⁻¹ *
        (if N - 2 - i < t then 1 else if t < N - 2 - i then 0 else
          ((b + 1 : ℕ) : ENNReal) / ((2 ^ n : ℕ) : ENNReal))) =
      ((N - 1 : ℕ) : ENNReal)⁻¹ *
        ∑ i : Fin (N - 2 + 1), (if N - 2 - i < t then 1 else
          if t < N - 2 - i then 0 else c) := by
            rw [← Finset.mul_sum]
    _ = ((N - 1 : ℕ) : ENNReal)⁻¹ * ((t : ENNReal) + c) := by
      rw [hcore]
    _ = ((t : ENNReal) + C / B) / A := by
      rw [← ENNReal.div_eq_inv_mul]
    _ = (((t * 2 ^ n + b + 1 : ℕ) : ENNReal) / B) / A := by
      rw [hinside]
    _ = ((t * 2 ^ n + b + 1 : ℕ) : ENNReal) / (A * B) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      conv_rhs => rw [ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inr hBtop) (Or.inr hB0)]
      simp [mul_assoc]
    _ = ((t * 2 ^ n + b + 1 : ℕ) : ENNReal) /
        (((N - 1) * 2 ^ n : ℕ) : ENNReal) := by
      simp [A, B, Nat.cast_mul]

/-- Below length two, the CDF is determined by whether `w` is the all-ones word. -/
private theorem cdf_distKT_cdf_short (w : List Bool) (hN : w.length < 2) :
    distKT.cdf w =
      (((if w.idxOf false = w.length then 1 else 0 : ℕ) : ENNReal)) := by
  cases w with
  | nil =>
      simp [Cslib.Complexity.Ensemble.cdf, distKT, distKTAt]
  | cons b w =>
      cases w with
      | nil =>
          cases b <;> simp [Cslib.Complexity.Ensemble.cdf, distKT, distKTAt,
            Cslib.BitString.binaryValue]
      | cons b w => simp at hN

/-- Every threshold with at least `N - 1` leading ones is above the support of `D^KT_N`. -/
private theorem cdf_distKT_cdf_tail (w : List Bool) (hN : 2 ≤ w.length)
    (hcut : w.length ≤ w.idxOf false + 1) : distKT.cdf w = 1 := by
  change (distKT.dist w.length).toOuterMeasure
    {y | Cslib.BitString.binaryValue y ≤ Cslib.BitString.binaryValue w} = 1
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2]
  intro y hy
  change y ∈ (distKTAt w.length).support at hy
  by_cases hfalse : false ∈ w
  · let t := w.idxOf false
    let x := w.drop (w.idxOf false + 1)
    have hw : w = padWord t x := by
      exact (List.eq_replicate_idxOf_false hfalse).trans rfl
    have htlt : t < w.length := by
      dsimp [t]
      exact List.idxOf_lt_length_iff.mpr hfalse
    have ht : t + 1 = w.length := by
      dsimp [t] at htlt ⊢
      omega
    have hxlen : x.length = 0 := by
      dsimp [x]
      rw [List.length_drop]
      omega
    have hx : x = [] := List.length_eq_zero_iff.mp hxlen
    have ht' : t = w.length - 1 := by omega
    have hw' : w = padWord (w.length - 1) [] := by
      rw [ht', hx] at hw
      simpa using hw
    obtain ⟨s, z, hzne, hyEq⟩ :=
      exists_padWord_of_mem_support_distKT hN hy
    have hlen : s + 1 + z.length = w.length := by
      have h := length_eq_of_mem_support_distKTAt w.length y hy
      rw [hyEq, length_padWord] at h
      exact h
    have hzlen : 1 ≤ z.length := by
      cases z with
      | nil => exact (hzne rfl).elim
      | cons b zs => simp
    have hlt : s < w.length - 1 := by omega
    have hltVal := binaryValue_padWord_lt_of_lt_padding w.length s (w.length - 1) z []
      hlen (by simp; omega) hlt
    rw [hyEq, hw']
    exact hltVal.le
  · have hw : w = List.replicate w.length true := by
      apply List.eq_replicate_of_mem
      intro b hb
      cases b with
      | false => exact (hfalse (by simpa using hb)).elim
      | true => rfl
    have hval : Cslib.BitString.binaryValue w + 1 = 2 ^ w.length := by
      rw [hw]
      simpa using Cslib.BitString.binaryValue_replicate_true w.length
    have hylen := length_eq_of_mem_support_distKTAt w.length y hy
    have hvaly := Cslib.BitString.binaryValue_lt_two_pow y
    rw [hylen, ← hval] at hvaly
    change Cslib.BitString.binaryValue y ≤ Cslib.BitString.binaryValue w
    omega

/-- The CDF at a word whose first zero is followed by a nonempty suffix is the sum of its slice
masses. -/
private theorem cdf_distKT_cdf_interior (w : List Bool) (hN : 2 ≤ w.length)
    (hcut : w.idxOf false + 1 < w.length) :
    distKT.cdf w =
      ((w.idxOf false * 2 ^ (w.drop (w.idxOf false + 1)).length +
        Cslib.BitString.binaryValue (w.drop (w.idxOf false + 1)) + 1 : ℕ) : ENNReal) /
        (((w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length : ℕ) : ENNReal) := by
  classical
  let t := w.idxOf false
  let x := w.drop (w.idxOf false + 1)
  have hfalse : false ∈ w := by
    by_contra hn
    have : w.idxOf false = w.length := List.idxOf_eq_length_iff.mpr hn
    omega
  have hw : w = padWord t x := by
    exact (List.eq_replicate_idxOf_false hfalse).trans rfl
  have hx : x.length = w.length - 1 - t := by
    dsimp [x, t]
    simp only [List.length_drop]
    omega
  have hCdf : distKT.cdf w = distKT.cdf (padWord t x) := congrArg distKT.cdf hw
  rw [hCdf]
  change (distKT.dist (padWord t x).length).toOuterMeasure
      {y | Cslib.BitString.binaryValue y ≤ Cslib.BitString.binaryValue (padWord t x)} = _
  rw [length_padWord]
  have hN' : 2 ≤ t + 1 + x.length := by omega
  have ht : t ≤ t + 1 + x.length - 2 := by omega
  rw [distKT_toOuterMeasure hN']
  calc
    (∑ i : Fin (t + 1 + x.length - 2 + 1),
        ((t + 1 + x.length - 1 : ℕ) : ENNReal)⁻¹ *
          (Cslib.BitString.uniformList (i + 1)).toOuterMeasure
            {y | padWord (t + 1 + x.length - 2 - i) y ∈
              {y | Cslib.BitString.binaryValue y ≤
                Cslib.BitString.binaryValue (padWord t x)}}) =
      ∑ i : Fin (t + 1 + x.length - 2 + 1),
        ((t + 1 + x.length - 1 : ℕ) : ENNReal)⁻¹ *
          (if t + 1 + x.length - 2 - i < t then 1 else
            if t < t + 1 + x.length - 2 - i then 0 else
              ((Cslib.BitString.binaryValue x + 1 : ℕ) : ENNReal) /
                ((2 ^ x.length : ℕ) : ENNReal)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        · change (Cslib.BitString.uniformList (i + 1)).toOuterMeasure
            {y | Cslib.BitString.binaryValue (padWord (t + 1 + x.length - 2 - i) y) ≤
              Cslib.BitString.binaryValue (padWord t x)} = _
          exact distKT_sliceMass (t + 1 + x.length) t x i hN' ht (by omega)
    _ = ((t * 2 ^ x.length + Cslib.BitString.binaryValue x + 1 : ℕ) : ENNReal) /
          (((t + 1 + x.length - 1) * 2 ^ x.length : ℕ) : ENNReal) :=
        distKT_cdf_paddedThreshold (t + 1 + x.length) t x.length
          (Cslib.BitString.binaryValue x) hN' ht
    _ = ((w.idxOf false * 2 ^ (w.drop (w.idxOf false + 1)).length +
          Cslib.BitString.binaryValue (w.drop (w.idxOf false + 1)) + 1 : ℕ) : ENNReal) /
          (((w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length : ℕ) : ENNReal) := by
        have hlen : t + 1 + x.length = w.length := by
          rw [hw, length_padWord]
        have hlen' : w.idxOf false + 1 + (w.drop (w.idxOf false + 1)).length = w.length := by
          simpa [t, x] using hlen
        simp only [t, x]
        congr 1
        exact_mod_cast (show
            (w.idxOf false + 1 + (w.drop (w.idxOf false + 1)).length - 1) *
                2 ^ (w.drop (w.idxOf false + 1)).length =
              (w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length by
            rw [show w.idxOf false + 1 + (w.drop (w.idxOf false + 1)).length = w.length by omega])

/-- The cumulative distribution function of `D^KT`: with `t` leading ones and `x` the rest after
the first zero, it is `(t · 2^n + bv x + 1) / ((N − 1) · 2^n)` for `N ≥ 2`, `t ≤ N − 2`. -/
theorem cdf_distKT (w : List Bool) :
    distKT.cdf w = (distKTNum w : ENNReal) / (distKTDen w : ENNReal) := by
  by_cases hN : w.length < 2
  · rw [cdf_distKT_cdf_short w hN]
    simp [distKTNum, distKTDen, hN]
  · have hN' : 2 ≤ w.length := by omega
    by_cases hcut : w.length ≤ w.idxOf false + 1
    · rw [cdf_distKT_cdf_tail w hN' hcut]
      simp [distKTNum, distKTDen, hN, hcut]
    · have hcut' : w.idxOf false + 1 < w.length := by omega
      rw [cdf_distKT_cdf_interior w hN' hcut']
      simp [distKTNum, distKTDen, hN, hcut]

/-- `D^KT` is a polynomial-time computable ensemble. -/
theorem distKT_pComp : distKT.PComp := by
  refine ⟨distKTNum, distKTDen, ?_, ?_, ?_, ?_⟩
  · let t : List Bool → ℕ := fun w => w.idxOf false
    let tail : List Bool → List Bool := fun w => w.drop (t w + 1)
    have ht : Turing.MultiTapeTM.ComputableInPolyTime t
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary := by
      simpa only [t] using Turing.MultiTapeTM.ComputableInPolyTime.idxOfWithInput
        (encA := Turing.MultiTapeTM.encBool) (encIn := Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.ComputableInPolyTime.bitsToList
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encBool) false)
    have hlen : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => w.length) Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.length_bits
    have htwoU : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : List Bool => 2) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const
        (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encUnary) 2
    have hplus : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w => t w + 1) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp ht
    have htail : Turing.MultiTapeTM.ComputableInPolyTime tail
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
      simpa only [tail] using Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (fun _ => rfl)) hplus
    have htailLen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp htail
    have hshort : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => decide (w.length < 2))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hlen.prod htwoU)
    have heq : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => decide (t w = w.length))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq ht hlen
    have hshortVal : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => if t w = w.length then 1 else 0)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.ite_decide heq
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encNat) 1)
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encNat) 0)
    have hle : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => decide (w.length ≤ t w + 1))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_le.comp (hlen.prod hplus)
    have hpow : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => 2 ^ (tail w).length)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp htailLen
    have hbinT := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp ht
    have hmul := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul.comp (hbinT.prod hpow)
    have hbinTail := Turing.MultiTapeTM.ComputableInPolyTime.bitsBinaryValue.comp htail
    have hsum := Turing.MultiTapeTM.ComputableInPolyTime.binary_add.comp (hmul.prod hbinTail)
    have hlongVal : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => t w * 2 ^ (tail w).length +
          Cslib.BitString.binaryValue (tail w) + 1)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.binary_add.comp
        (hsum.prod (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encNat) 1))
    have hlong : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => if w.length ≤ t w + 1 then 1 else
          t w * 2 ^ (tail w).length + Cslib.BitString.binaryValue (tail w) + 1)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hle
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encNat) 1)
        hlongVal
    have hnum : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => if w.length < 2 then
          (if t w = w.length then 1 else 0) else
          if w.length ≤ t w + 1 then 1 else
          t w * 2 ^ (tail w).length + Cslib.BitString.binaryValue (tail w) + 1)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
      simpa only [decide_eq_true_eq] using
        Turing.MultiTapeTM.ComputableInPolyTime.ite hshort hshortVal hlong
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => if w.length < 2 then
        (if w.idxOf false = w.length then 1 else 0) else
        if w.length ≤ w.idxOf false + 1 then 1 else
        w.idxOf false * 2 ^ (w.drop (w.idxOf false + 1)).length +
          Cslib.BitString.binaryValue (w.drop (w.idxOf false + 1)) + 1)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
    simpa only [t, tail] using hnum
  · let t : List Bool → ℕ := fun w => w.idxOf false
    let tail : List Bool → List Bool := fun w => w.drop (t w + 1)
    have ht : Turing.MultiTapeTM.ComputableInPolyTime t
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary := by
      simpa only [t] using Turing.MultiTapeTM.ComputableInPolyTime.idxOfWithInput
        (encA := Turing.MultiTapeTM.encBool) (encIn := Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.ComputableInPolyTime.bitsToList
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encBool) false)
    have hlen : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => w.length) Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.length_bits
    have honeU : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : List Bool => 1) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const
        (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encUnary) 1
    have hplus : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w => t w + 1) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp ht
    have htail : Turing.MultiTapeTM.ComputableInPolyTime tail
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
      simpa only [tail] using Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (fun _ => rfl)) hplus
    have htailLen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp htail
    have hshort : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => decide (w.length < 2))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp (hlen.prod
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encUnary) 2))
    have hle : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => decide (w.length ≤ t w + 1))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_le.comp (hlen.prod hplus)
    have hguard : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => decide (w.length < 2 ∨ w.length ≤ t w + 1))
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.decide_or hshort hle
    have hpow : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => 2 ^ (tail w).length)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp htailLen
    have hlenMinusOne := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp
      (hlen.prod honeU)
    have hbinLenMinusOne :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hlenMinusOne
    have hdenValue := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul.comp
      (hbinLenMinusOne.prod hpow)
    have hden : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => if w.length < 2 ∨ w.length ≤ t w + 1 then 1 else
          (w.length - 1) * 2 ^ (tail w).length)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
      simpa only [decide_eq_true_eq, Function.comp_apply] using
        Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hguard
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encNat) 1)
        hdenValue
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => if w.length < 2 ∨ w.length ≤ w.idxOf false + 1 then 1 else
        (w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
    simpa only [t, tail] using hden
  · intro w
    by_cases h : w.length < 2 ∨ w.length ≤ w.idxOf false + 1
    · change (if w.length < 2 ∨ w.length ≤ w.idxOf false + 1 then 1 else
        (w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length) ≠ 0
      rw [ite_eq_left h]
      norm_num
    · change (if w.length < 2 ∨ w.length ≤ w.idxOf false + 1 then 1 else
        (w.length - 1) * 2 ^ (w.drop (w.idxOf false + 1)).length) ≠ 0
      rw [ite_eq_right h]
      have hN : 0 < w.length - 1 := by omega
      exact Nat.ne_of_gt (Nat.mul_pos hN (pow_pos (by decide) _))
  · exact cdf_distKT

/-! ### `MINKT[r]` -/

/-- `MINKT[r]`: the words `1^t 0 x` with `K^t(x) < r(|x|)`. -/
def randLang (r : ℕ → ℕ) : Set (List Bool) :=
  {w | ∃ t x, w = padWord t x ∧ Cslib.Kolmogorov.timeBoundedAt t x < (r x.length : ℕ∞)}

/-- The distributional problem `(MINKT[r], D^KT)`. -/
noncomputable def randDist (r : ℕ → ℕ) : Cslib.Complexity.DistProblem := ⟨randLang r, distKT⟩

/-- `1^t 0 x ∈ MINKT[r]` iff `K^t(x) < r(|x|)`. -/
theorem padWord_mem_randLang_iff {r : ℕ → ℕ} {t : ℕ} {x : List Bool} :
    padWord t x ∈ randLang r ↔ Cslib.Kolmogorov.timeBoundedAt t x < (r x.length : ℕ∞) := by
  constructor
  · rintro ⟨t', x', hEq, hlt⟩
    have ht : t = t' := by
      have hidx := congrArg (fun w : List Bool => w.idxOf false) hEq
      simpa only [idxOf_false_padWord] using hidx
    have hx : x = x' := by
      have hdrop := congrArg (fun w : List Bool => w.drop (t + 1)) hEq
      rw [drop_padWord t x] at hdrop
      rw [show t + 1 = t' + 1 by omega, drop_padWord t' x'] at hdrop
      exact hdrop
    rw [← ht, ← hx] at hlt
    exact hlt
  · intro hlt
    exact ⟨t, x, rfl, hlt⟩

private def randLang_mem_NP_check (r : ℕ → ℕ) (wp : List Bool × List Bool) : Bool :=
  ((decide (wp.1.idxOf false < wp.1.length) &&
    decide (wp.2.length < r (wp.1.drop (wp.1.idxOf false + 1)).length)) &&
    decide (Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor wp.2
      (wp.1.idxOf false) = some (wp.1.drop (wp.1.idxOf false + 1))))

private theorem randLang_mem_NP_check_polyTime {r : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (randLang_mem_NP_check r)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  open Turing.MultiTapeTM.ComputableInPolyTime in
  have hw := fst Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hp := snd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have ht := idxOfWithInput (bitsToList.comp hw)
    (const (encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits) (encOut := Turing.MultiTapeTM.encBool) false)
  have hx := bitsDropWithInput hw (unary_succ.comp ht)
  have hwlen := (encoding_length Turing.MultiTapeTM.encBits).comp hw
  have hplen := (encoding_length Turing.MultiTapeTM.encBits).comp hp
  have hxlen := (encoding_length Turing.MultiTapeTM.encBits).comp hx
  have hrx := hr.comp hxlen
  have hstart := unary_lt.comp (ht.prod hwlen)
  have hshort := unary_lt.comp (hplen.prod hrx)
  have hrun := Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_universalTMRunFor.comp
    (hp.prod ht)
  have hsome := (optionSome Turing.MultiTapeTM.encBits).comp hx
  have hsim := hrun.decide_eq' hsome
  exact bool_and.comp ((bool_and.comp (hstart.prod hshort)).prod hsim)

/-- For polynomial-time `r` with `r n ≤ n`, `MINKT[r]` is in `NP`. -/
theorem randLang_mem_NP {r : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hrle : ∀ n, r n ≤ n) :
    randLang r ∈ Cslib.Complexity.NP Turing.MultiTapeTM.encBits := by
  have hcheck := randLang_mem_NP_check_polyTime hr
  have sound : ∀ w p, randLang_mem_NP_check r (w, p) = true → w ∈ randLang r := by
    intro w p hc
    simp only [randLang_mem_NP_check, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨ht, hp⟩, hsim⟩
    let t := w.idxOf false
    let x := w.drop (t + 1)
    have hfalse : false ∈ w := List.idxOf_lt_length_iff.mp ht
    have hw : w = padWord t x := by
      dsimp [t, x]
      exact (List.eq_replicate_idxOf_false hfalse).trans rfl
    have hmem : x ∈ Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor p t := by
      dsimp [t, x]
      rw [hsim]
      simp
    have hrun : x ∈ (Cslib.Kolmogorov.DescriptionMethod.universalTM.run p).runFor t := by
      simpa only [Cslib.Kolmogorov.DescriptionMethod.universalTM_runFor] using hmem
    have hbound : Cslib.Kolmogorov.timeBoundedAt t x ≤ (p.length : ℕ∞) :=
      (Cslib.Kolmogorov.timeBoundedAt_le_natCast_iff).2 ⟨p, le_rfl, hrun⟩
    refine ⟨t, x, hw, ?_⟩
    exact hbound.trans_lt (Nat.cast_lt.mpr hp)
  have complete : ∀ w ∈ randLang r, ∃ p,
      randLang_mem_NP_check r (w, p) = true ∧
        (Turing.MultiTapeTM.encBits p).length ≤
          Polynomial.X.eval ((Turing.MultiTapeTM.encBits w).length) := by
    intro w hw
    change ∃ t x, w = padWord t x ∧
      Cslib.Kolmogorov.timeBoundedAt t x < (r x.length : ℕ∞) at hw
    obtain ⟨t, x, rfl, hK⟩ := hw
    obtain ⟨p, hp, hout⟩ :=
      (Cslib.Kolmogorov.timeBoundedAt_lt_natCast_iff (t := t) (x := x)).mp hK
    have hsim : Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor p t = some x := by
      have hmem : x ∈ Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor p t := by
        simpa only [← Cslib.Kolmogorov.DescriptionMethod.universalTM_runFor] using hout
      exact Option.mem_def.mp hmem
    have hidxlen : t < (padWord t x).length := by
      rw [length_padWord]
      omega
    have hbound : p.length ≤ x.length := by
      have h := hrle x.length
      omega
    have hwordbound : p.length ≤ (padWord t x).length := by
      rw [length_padWord]
      omega
    refine ⟨p, ?_, ?_⟩
    · change ((decide ((padWord t x).idxOf false < (padWord t x).length) &&
        decide (p.length < r ((padWord t x).drop
          ((padWord t x).idxOf false + 1)).length)) &&
        decide (Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor p
          ((padWord t x).idxOf false) = some ((padWord t x).drop
            ((padWord t x).idxOf false + 1)))) = true
      rw [idxOf_false_padWord, drop_padWord]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hidxlen, hp⟩, hsim⟩
    · simpa only [Turing.MultiTapeTM.encBits_apply, Polynomial.eval_X] using hwordbound
  exact Cslib.Complexity.mem_NP_of_check
    (D := Turing.MultiTapeTM.Decoder.bits) (enc := Turing.MultiTapeTM.encBits)
    (encW := Turing.MultiTapeTM.encBits) (p := Polynomial.X)
    (check := randLang_mem_NP_check r) hcheck sound complete

/-- For polynomial-time `r` with `r n ≤ n`, `(MINKT[r], D^KT) ∈ DistNP`. -/
theorem minkt_distKT_mem_DistNP {r : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hrle : ∀ n, r n ≤ n) :
    randDist r ∈ Cslib.Complexity.DistNP :=
  Cslib.Complexity.mem_DistNP.mpr ⟨randLang_mem_NP hr hrle, distKT_pComp⟩

/-! ### The failure bound -/

/-- The failure bound `1/(6m)` at word length `N = m + 1`, that is `(6 (N − 1))⁻¹`. -/
noncomputable def hDelta (N : ℕ) : ENNReal := ((6 * (N - 1) : ℕ) : ENNReal)⁻¹

/-- `AvgDeltaP δ` is monotone in the failure bound `δ`. -/
theorem AvgDeltaP_mono {δ δ' : ℕ → ENNReal} (h : ∀ N, δ N ≤ δ' N) :
    Cslib.Complexity.AvgDeltaP δ ⊆ Cslib.Complexity.AvgDeltaP δ' := by
  rintro L ⟨A, hA⟩
  exact ⟨A, hA.polyTime, hA.correct, fun n => (hA.failure_le n).trans (h n)⟩

/-- If `DistNP ⊆ AvgP`, then `(MINKT[r], D^KT)` has an errorless algorithm with failure
probability `1/(6m)`, for polynomial-time `r` with `r n ≤ n`. -/
theorem randDist_mem_AvgDeltaP_of_DistNP_subset_AvgP
    (hAvg : Cslib.Complexity.DistNP ⊆ Cslib.Complexity.AvgP) {r : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hrle : ∀ n, r n ≤ n) :
    randDist r ∈ Cslib.Complexity.AvgDeltaP hDelta := by
  refine AvgDeltaP_mono (fun N => ?_)
    (Cslib.Complexity.AvgP_subset_AvgDeltaP (6 * Polynomial.X)
      (hAvg (minkt_distKT_mem_DistNP hr hrle)))
  simp only [hDelta, Polynomial.eval_mul, Polynomial.eval_X]
  rw [ENNReal.inv_le_inv]
  exact_mod_cast (by
    change 6 * (N - 1) ≤ Polynomial.eval N (6 : Polynomial ℕ) * N + 1
    simp; omega)

/-- `n ↦ n − 1` is polynomial-time in unary. -/
theorem computableInPolyTime_sub_one :
    Turing.MultiTapeTM.ComputableInPolyTime (fun n : ℕ => n - 1)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
    Turing.MultiTapeTM.ComputableInPolyTime.id'
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)

/-- `n ↦ n / 2` is polynomial-time in unary. -/
theorem computableInPolyTime_div_two :
    Turing.MultiTapeTM.ComputableInPolyTime (fun n : ℕ => n / 2)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 2

/-! ### Dense random tests -/

/-- A `δ`-dense test for the `K^t`-random strings with threshold `r`: `T (t, x)` is
polynomial-time with `t` in unary, accepts only `x` with `K^t(x) ≥ r(|x|)`, and for all large `n`
and every `t` accepts at least a `δ` fraction of `{0,1}^n`. -/
structure DenseRandomTest (r : ℕ → ℕ) (δ : ℝ) (T : ℕ × List Bool → Bool) : Prop where
  /-- The test is polynomial-time, with the time parameter in unary. -/
  polyTime : Turing.MultiTapeTM.ComputableInPolyTime T
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBool
  /-- Accepted strings are `K^t`-random. -/
  random : ∀ t x, T (t, x) = true → (r x.length : ℕ∞) ≤ Cslib.Kolmogorov.timeBoundedAt t x
  /-- The test accepts a `δ` fraction of every large length, for every time parameter. -/
  dense : ∀ᶠ n in Filter.atTop, ∀ t,
    δ ≤ ((Finset.univ.filter fun x : Fin n → Bool => T (t, List.ofFn x) = true).dens : ℝ)

/- The test construction combines polynomial-time composition, correctness on the distribution
support, and counting bounds for failures and low-complexity strings. -/

/-- Composing an errorless algorithm with the padded-word encoding and answer check gives a
polynomial-time test. -/
private theorem denseRandomTest_polyTime {A : List Bool → Option Bool}
    (hA : Turing.MultiTapeTM.ComputableInPolyTime A Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool)) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        !p.2.isEmpty && (A (padWord p.1 p.2) == some false))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  let input := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
  have hrep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate p.1 true) input Turing.MultiTapeTM.encBits := by
    refine (Turing.MultiTapeTM.ComputableInPolyTime.fst
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits).of_enc_eq ?_
    intro p
    simp [Turing.MultiTapeTM.encUnary_apply]
  have hcons : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => false :: p.2) input Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
      (Turing.MultiTapeTM.ComputableInPolyTime.const false)
      (Turing.MultiTapeTM.ComputableInPolyTime.snd
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
  have hword : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => padWord p.1 p.2) input Turing.MultiTapeTM.encBits := by
    simpa [padWord] using Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hrep hcons
  have hrun : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => A (padWord p.1 p.2)) input
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool) := hA.comp hword
  have hconst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × List Bool => (some false : Option Bool)) input
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const (some false)
  have hanswer := Turing.MultiTapeTM.ComputableInPolyTime.beq hrun hconst
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.length) input Turing.MultiTapeTM.encUnary := by
    simpa only [Function.comp_def, Turing.MultiTapeTM.encBits_apply] using
      (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
      Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.snd
          Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
  have hzero : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × List Bool => 0) input Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.const 0
  have hisEmpty := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hlen hzero
  have hnonempty : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => !p.2.isEmpty) input Turing.MultiTapeTM.encBool := by
    refine (Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hisEmpty).of_enc_eq ?_
    intro p
    cases hp : p.2 <;> simp [hp]
  exact Turing.MultiTapeTM.ComputableInPolyTime.bool_and' hnonempty hanswer

/-- On the distribution support, a `false` answer certifies that the payload is outside
`MINKT[r]`, so the payload meets the randomness threshold. -/
private theorem denseRandomTest_random {r : ℕ → ℕ}
    {A : List Bool → Option Bool}
    (hA : (randDist r).IsErrorlessAlgorithm hDelta A) :
    ∀ t x,
      (!x.isEmpty && (A (padWord t x) == some false)) = true →
        (r x.length : ℕ∞) ≤ Cslib.Kolmogorov.timeBoundedAt t x := by
  intro t x hT
  rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hT
  rcases hT with ⟨hnotempty, hbeq⟩
  have hx : x ≠ [] := by
    intro he
    simp [he] at hnotempty
  have hfalse : A (padWord t x) = some false := beq_iff_eq.mp hbeq
  have hcorrect := hA.correct (t + 1 + x.length) (padWord t x) false
    (padWord_mem_support_distKT hx) hfalse
  have hnot : padWord t x ∉ randLang r := by
    intro hw
    have : false = true := hcorrect.mpr hw
    cases this
  have hnotlt : ¬ Cslib.Kolmogorov.timeBoundedAt t x < (r x.length : ℕ∞) := by
    intro hlt
    exact hnot (padWord_mem_randLang_iff.mpr hlt)
  exact not_lt.mp hnotlt

/-- The average failure bound limits the number of payloads on which the algorithm returns
`none`. -/
private theorem denseRandomTest_failureCount {r : ℕ → ℕ}
    {A : List Bool → Option Bool}
    (hA : (randDist r).IsErrorlessAlgorithm hDelta A)
    (n t : ℕ) (hn : 1 ≤ n) :
    6 * (Finset.univ.filter fun u : Fin n → Bool =>
      A (padWord t (List.ofFn u)) = none).card ≤ 2 ^ n := by
  classical
  let N := t + 1 + n
  let E : Set (List Bool) := {w | A w = none}
  let F := Finset.univ.filter fun u : Fin n → Bool =>
    A (padWord t (List.ofFn u)) = none
  let m : ℕ := N - 1
  let q : ℕ := 2 ^ n
  have hN : 2 ≤ N := by dsimp [N]; omega
  let i : Fin (N - 2 + 1) := ⟨n - 1, by dsimp [N]; omega⟩
  let f : Fin (N - 2 + 1) → ENNReal := fun j =>
    ((N - 1 : ℕ) : ENNReal)⁻¹ *
      (Cslib.BitString.uniformList (j + 1)).toOuterMeasure
        {x | padWord (N - 2 - j) x ∈ E}
  have hdecomp : (distKT.dist N).toOuterMeasure E =
      ∑ j : Fin (N - 2 + 1), f j := by
    simpa [f] using distKT_toOuterMeasure hN E
  have hsum : f i ≤ ∑ j : Fin (N - 2 + 1), f j := by
    apply Finset.univ.single_le_sum (f := f) (a := i)
    · intro j hj
      positivity
    · exact Finset.mem_univ i
  have hprob : (distKT.dist N).toOuterMeasure E ≤ hDelta N := by
    simpa [randDist, E] using hA.failure_le N
  have hterm : f i ≤ hDelta N := by
    calc
      f i ≤ ∑ j : Fin (N - 2 + 1), f j := hsum
      _ = (distKT.dist N).toOuterMeasure E := hdecomp.symm
      _ ≤ hDelta N := hprob
  have hslice : N - 2 - (n - 1) = t := by dsimp [N]; omega
  have hfi : f i = (m : ENNReal)⁻¹ *
      ((F.card : ENNReal) / (q : ENNReal)) := by
    dsimp [f, i, m, q]
    rw [show n - 1 + 1 = n by omega, hslice]
    rw [uniformList_toOuterMeasure]
    simp [E, F]
  have hmpos : 0 < m := by dsimp [m, N]; omega
  have hmzero : (m : ENNReal) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hmtop : (m : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hqpos : 0 < q := by simp [q]
  have hqzero : (q : ENNReal) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hqtop : (q : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hscaled : (m : ENNReal)⁻¹ * ((F.card : ENNReal) / (q : ENNReal)) ≤
      ((6 * m : ℕ) : ENNReal)⁻¹ := by
    simpa [hfi, hDelta, m, N] using hterm
  have hcancel := (ENNReal.inv_mul_le_iff hmzero hmtop).mp hscaled
  have hfactor : (m : ENNReal) * ((6 : ENNReal) * (m : ENNReal))⁻¹ =
      (6 : ENNReal)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num : (6 : ENNReal) ≠ 0))
      (Or.inr hmzero)]
    calc
      (m : ENNReal) * ((6 : ENNReal)⁻¹ * (m : ENNReal)⁻¹) =
          ((m : ENNReal) * (m : ENNReal)⁻¹) * (6 : ENNReal)⁻¹ := by ac_rfl
      _ = (6 : ENNReal)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hmzero hmtop, one_mul]
  have hfrac : (F.card : ENNReal) / (q : ENNReal) ≤ (6 : ENNReal)⁻¹ := by
    calc
      (F.card : ENNReal) / (q : ENNReal) ≤
          (m : ENNReal) * ((6 : ENNReal) * (m : ENNReal))⁻¹ := by
        simpa [Nat.cast_mul] using hcancel
      _ = (6 : ENNReal)⁻¹ := hfactor
  have hFdiv : (F.card : ENNReal) ≤ (q : ENNReal) / 6 := by
    rw [ENNReal.div_eq_inv_mul]
    exact (ENNReal.div_le_iff hqzero hqtop).mp hfrac
  have hFmul : (F.card : ENNReal) * (6 : ENNReal) ≤ (q : ENNReal) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (6 : ENNReal) ≠ 0))
    (Or.inl (by norm_num : (6 : ENNReal) ≠ ⊤))).mp hFdiv
  have hnat : F.card * 6 ≤ q := by exact_mod_cast hFmul
  have hnat' : 6 * F.card ≤ q := by omega
  simpa [F, q] using hnat'

/-- The counting bound for low `K^t` limits the number of payloads receiving a `true` answer. -/
private theorem denseRandomTest_trueCount {r : ℕ → ℕ}
    {A : List Bool → Option Bool}
    (hA : (randDist r).IsErrorlessAlgorithm hDelta A)
    (n t : ℕ) (hrn : r n < n) :
    2 * (Finset.univ.filter fun u : Fin n → Bool =>
      A (padWord t (List.ofFn u)) = some true).card ≤ 2 ^ n := by
  classical
  by_cases hr0 : r n = 0
  · have hYempty :
        (Finset.univ.filter fun u : Fin n → Bool =>
          A (padWord t (List.ofFn u)) = some true) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro u _ htrue
      have hlen : (List.ofFn u).length = n := by simp
      have hx : List.ofFn u ≠ [] := by
        intro he
        have hzero : n = 0 := by simpa [he] using hlen.symm
        omega
      have hsup : padWord t (List.ofFn u) ∈ ((randDist r).ens.dist (t + 1 + n)).support := by
        change padWord t (List.ofFn u) ∈ (distKT.dist (t + 1 + n)).support
        simpa [hlen] using padWord_mem_support_distKT hx
      have hmem : padWord t (List.ofFn u) ∈ randLang r :=
        (hA.correct (t + 1 + n) (padWord t (List.ofFn u)) true
          hsup htrue).mp rfl
      have hlt : Cslib.Kolmogorov.timeBoundedAt t (List.ofFn u) <
          (r n : ℕ∞) := by
        simpa [padWord_mem_randLang_iff, hlen] using hmem
      have hlt0 : Cslib.Kolmogorov.timeBoundedAt t (List.ofFn u) < 0 := by
        simp [hr0] at hlt
      exact (not_lt_of_ge bot_le) hlt0
    simp [hYempty]
  · have hrpos : 0 < r n := Nat.pos_of_ne_zero hr0
    let k : ℕ := Nat.sub (r n) 1
    have hk : k + 1 = r n := Nat.sub_add_cancel hrpos
    let Y := Finset.univ.filter fun u : Fin n → Bool =>
      A (padWord t (List.ofFn u)) = some true
    let K := Finset.univ.filter fun u : Fin n → Bool =>
      Cslib.Kolmogorov.timeBoundedAt t (List.ofFn u) ≤ (k : ℕ∞)
    have hsubset : Y ⊆ K := by
      intro u hu
      have htrue : A (padWord t (List.ofFn u)) = some true := by
        simpa [Y] using hu
      have hlen : (List.ofFn u).length = n := by simp
      have hx : List.ofFn u ≠ [] := by
        intro he
        have hzero : n = 0 := by simpa [he] using hlen.symm
        omega
      have hsup : padWord t (List.ofFn u) ∈ ((randDist r).ens.dist (t + 1 + n)).support := by
        change padWord t (List.ofFn u) ∈ (distKT.dist (t + 1 + n)).support
        simpa [hlen] using padWord_mem_support_distKT hx
      have hmem : padWord t (List.ofFn u) ∈ randLang r :=
        (hA.correct (t + 1 + n) (padWord t (List.ofFn u)) true
          hsup htrue).mp rfl
      have hlt : Cslib.Kolmogorov.timeBoundedAt t (List.ofFn u) <
          (r n : ℕ∞) := by
        simpa [padWord_mem_randLang_iff, hlen] using hmem
      have hcast : (r n : ℕ∞) = (k : ℕ∞) + 1 := by
        calc
          (r n : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := congrArg (fun q : ℕ => (q : ℕ∞)) hk.symm
          _ = (k : ℕ∞) + 1 := by simp
      rw [hcast] at hlt
      have hle : Cslib.Kolmogorov.timeBoundedAt t (List.ofFn u) ≤
          (k : ℕ∞) := ENat.lt_natCast_add_one_iff.mp hlt
      simpa [K] using hle
    have henc : Function.Injective (List.ofFn : (Fin n → Bool) → List Bool) :=
      List.ofFn_injective
    have hcount := Cslib.Kolmogorov.card_filter_timeBoundedAt_le_lt
      (α := Fin n → Bool) (enc := List.ofFn) henc t k
    have hK : K.card < 2 ^ (k + 1) := by simpa [K] using hcount
    have hY : Y.card < 2 ^ r n := by
      calc
        Y.card ≤ K.card := Finset.card_le_card hsubset
        _ < 2 ^ r n := by simpa [hk] using hK
    have hexp : r n + 1 ≤ n := by omega
    have hpow : 2 ^ (r n + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hexp
    have htwoy : 2 * Y.card < 2 ^ (r n + 1) := by
      simpa [Nat.pow_succ, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hY (by decide : 0 < 2)
    have hresult : 2 * Y.card ≤ 2 ^ n := by omega
    simpa [Y] using hresult

/-- Combining the failure and low-complexity counts leaves at least one third of the length-`n`
payloads accepted. -/
private theorem denseRandomTest_density {A : List Bool → Option Bool}
    (n t : ℕ) (hn : 1 ≤ n)
    (hfail : 6 * (Finset.univ.filter fun u : Fin n → Bool =>
      A (padWord t (List.ofFn u)) = none).card ≤ 2 ^ n)
    (htrue : 2 * (Finset.univ.filter fun u : Fin n → Bool =>
      A (padWord t (List.ofFn u)) = some true).card ≤ 2 ^ n) :
    (1 / 3 : ℝ) ≤
      ((Finset.univ.filter fun u : Fin n → Bool =>
        ! (List.ofFn u).isEmpty &&
          (A (padWord t (List.ofFn u)) == some false)).dens : ℝ) := by
  classical
  let f : (Fin n → Bool) → Option Bool := fun u => A (padWord t (List.ofFn u))
  let F := Finset.univ.filter fun u : Fin n → Bool => f u = none
  let Y := Finset.univ.filter fun u : Fin n → Bool => f u = some true
  let G := Finset.univ.filter fun u : Fin n → Bool => f u = some false
  let Q := 2 ^ n
  have hcard : Fintype.card (Fin n → Bool) = Q := by
    simp [Q]
  have hnonempty (u : Fin n → Bool) : ! (List.ofFn u).isEmpty = true := by
    have hlen : (List.ofFn u).length = n := by simp
    cases hu : List.ofFn u with
    | nil => simp [hu] at hlen; omega
    | cons b bs => simp
  have haccept :
      (Finset.univ.filter fun u : Fin n → Bool =>
        ! (List.ofFn u).isEmpty &&
          (A (padWord t (List.ofFn u)) == some false)) = G := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, f]
    constructor
    · intro h
      rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at h
      exact beq_iff_eq.mp h.2
    · intro h
      rw [Bool.and_eq_true_eq_eq_true_and_eq_true]
      exact ⟨hnonempty u, beq_iff_eq.mpr h⟩
  have hfirst : F.card +
      (Finset.univ.filter fun u : Fin n → Bool => f u ≠ none).card =
      Fintype.card (Fin n → Bool) := by
    simpa [F, f, ne_eq] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Bool)))
        (p := fun u => f u = none))
  have hYeq :
      (Finset.univ.filter fun u : Fin n → Bool => f u ≠ none).filter
        (fun u => f u = some true) = Y := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y, f]
    constructor
    · exact And.right
    · intro h
      exact ⟨by rw [h]; simp, h⟩
  have hGeq :
      (Finset.univ.filter fun u : Fin n → Bool => f u ≠ none).filter
        (fun u => ¬ f u = some true) = G := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, f]
    constructor
    · rintro ⟨hne, hnt⟩
      cases hval : A (padWord t (List.ofFn u)) with
      | none => exact (hne hval).elim
      | some b =>
        cases b
        · rfl
        · exact (hnt hval).elim
    · intro h
      rw [h]
      exact ⟨by simp, by simp⟩
  have hsecond : Y.card + G.card =
      (Finset.univ.filter fun u : Fin n → Bool => f u ≠ none).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ.filter fun u : Fin n → Bool => f u ≠ none))
      (p := fun u => f u = some true)
    rw [hYeq, hGeq] at h
    exact h
  have hpartition : F.card + Y.card + G.card = Q := by
    rw [← hsecond, hcard] at hfirst
    omega
  have hfail' : 6 * F.card ≤ Q := by simpa [F, f, Q] using hfail
  have htrue' : 2 * Y.card ≤ Q := by simpa [Y, f, Q] using htrue
  have hFG : Q ≤ 3 * G.card := by omega
  have hQpos : 0 < Q := by simp [Q]
  rw [haccept, Finset.dens_eq_card_div_card, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast, hcard]
  apply (le_div_iff₀ (by exact_mod_cast hQpos : (0 : ℝ) < (Q : ℝ))).2
  nlinarith [show (Q : ℝ) ≤ 3 * (G.card : ℝ) by exact_mod_cast hFG]

/-- If `r n < n` for all large `n` and `(MINKT[r], D^KT)` has an errorless algorithm with failure
probability `1/(6m)`, then a `1/3`-dense random test for the threshold `r` exists. -/
theorem exists_denseRandomTest {r : ℕ → ℕ}
    (hr : ∀ᶠ n in Filter.atTop, r n < n)
    (h : randDist r ∈ Cslib.Complexity.AvgDeltaP hDelta) :
    ∃ T : ℕ × List Bool → Bool, DenseRandomTest r (1 / 3) T := by
  classical
  obtain ⟨A, hA⟩ := Cslib.Complexity.mem_AvgDeltaP.mp h
  let T : ℕ × List Bool → Bool := fun p =>
    !p.2.isEmpty && (A (padWord p.1 p.2) == some false)
  refine ⟨T, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [T] using denseRandomTest_polyTime hA.polyTime
  · intro t x hT
    exact denseRandomTest_random hA t x (by simpa [T] using hT)
  · filter_upwards [hr, Filter.eventually_ge_atTop 1] with n hrn hn
    intro t
    simpa [T] using denseRandomTest_density n t hn
      (denseRandomTest_failureCount hA n t hn)
      (denseRandomTest_trueCount hA n t hrn)

end Cslib.Kolmogorov.Hirahara18
