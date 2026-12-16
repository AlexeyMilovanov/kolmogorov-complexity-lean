/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.UniformNat
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordListDecoder
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Languages.Probabilistic.BoundedUniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PMFSwap

/-!
# A multi-bit Goldreich–Levin predictor

Let `μ` be a joint law of a public view `y` and a secret `k` of fixed length, and let `dist`
distinguish `(y, r₁, …, r_ℓ, ⟨k, r₁⟩, …, ⟨k, r_ℓ⟩)` from `(y, r₁, …, r_ℓ, u)` with `u` uniform,
with advantage at least `1 / p₀`. By a hybrid argument some position `i` carries advantage
`1 / (ℓ p₀)`; guessing `i`, the sign and the first `i` inner-product bits gives a predictor of
`⟨k, r⟩` from `(y, r)` whose agreement exceeds `1 / 2` by `1 / (2 ℓ p₀)` with probability at
least `2^{1-ℓ} / (ℓ p₀)`, and Goldreich–Levin list decoding then recovers `k` from `y` with
probability `2^{-ℓ} / poly(ℓ, p₀, |k|)`. The guesser runs in probabilistic polynomial time.

## Main definitions

* `Cslib.Crypto.glBits`: the inner-product bits of a secret with a list of masks.
* `Cslib.Crypto.glHybridLaw`, `Cslib.Crypto.glAdvantage`: the hybrids and the advantage.
* `Cslib.Crypto.glDetPred`: the one-query predictor.
* `Cslib.Crypto.glGuess`: the guesser.

## Main results

* `Cslib.Crypto.exists_hybrid_index_glAdvantage`: the hybrid argument.
* `Cslib.Crypto.glSingleBit_good_prob_ge`: good predictors are frequent.
* `Cslib.Crypto.glGuess_success_ge`: the success bound.
* `Cslib.Crypto.isPPTOn_glGuess`: the guesser is probabilistic polynomial-time.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Lemma 2.17.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Lemma B.1.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)

namespace Cslib.Crypto

/-- The inner products over `𝔽₂` of the secret `k` with each mask. -/
def glBits (k : List Bool) (masks : List (List Bool)) : List Bool :=
  masks.map (Cslib.BitString.listDot k)

/-- There is one inner-product bit per mask. -/
@[simp] theorem length_glBits (k : List Bool) (masks : List (List Bool)) :
    (glBits k masks).length = masks.length := by
  simp [glBits]

/-- The inner-product bits of a concatenation of mask lists are concatenated. -/
theorem glBits_append (k : List Bool) (m₁ m₂ : List (List Bool)) :
    glBits k (m₁ ++ m₂) = glBits k m₁ ++ glBits k m₂ := by
  simp [glBits]

/-- The inner-product bits are polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_glBits :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × List (List Bool) => glBits p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits := by
  unfold glBits
  apply Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
  · exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  · exact Turing.MultiTapeTM.ComputableInPolyTime.bitsListDot
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)

/-- `ℓ` independent uniform masks of length `keyLen`. -/
noncomputable def uniformMasks (ℓ keyLen : ℕ) : PMF (List (List Bool)) :=
  (Cslib.BitString.uniformList (ℓ * keyLen)).map (Cslib.BitString.listRows ℓ keyLen)

/-- The `i`-th hybrid: the law of the verdict of `dist` on the view, `ℓ` uniform masks, the first
`i` inner-product bits followed by `ℓ - i` uniform bits, and `coinLen` uniform coins. -/
noncomputable def glHybridLaw
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (keyLen ℓ coinLen i : ℕ) : PMF Bool := do
  let yx ← μ
  let masks ← uniformMasks ℓ keyLen
  let uSuff ← Cslib.BitString.uniformList (ℓ - i)
  let coins ← Cslib.BitString.uniformList coinLen
  pure (dist ((yx.1, masks, glBits yx.2 (masks.take i) ++ uSuff), coins))

/-- The advantage of `dist` in distinguishing the `ℓ` inner-product bits from uniform bits. -/
noncomputable def glAdvantage
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (keyLen ℓ coinLen : ℕ) : ℝ :=
  |((glHybridLaw dist μ keyLen ℓ coinLen ℓ) true).toReal -
   ((glHybridLaw dist μ keyLen ℓ coinLen 0) true).toReal|

/-- Hybrid argument: an advantage of at least `1 / p₀` gives a position `i < ℓ` and a sign
whose signed gap between consecutive hybrids is at least `1 / (ℓ p₀)`. -/
theorem exists_hybrid_index_glAdvantage
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    (hℓ : 0 < ℓ) (hadv : 1 / (p₀ : ℝ) ≤ glAdvantage dist μ keyLen ℓ coinLen) :
    ∃ (i : ℕ) (_ : i < ℓ) (sgn : Bool),
      1 / ((ℓ : ℝ) * p₀) ≤
        (if sgn then -1 else 1) *
          (((glHybridLaw dist μ keyLen ℓ coinLen (i + 1)) true).toReal -
           ((glHybridLaw dist μ keyLen ℓ coinLen i) true).toReal) := by
  classical
  let h (i : ℕ) : ℝ := ((glHybridLaw dist μ keyLen ℓ coinLen i) true).toReal
  let q : ℝ := 1 / ((ℓ : ℝ) * p₀)
  have htel : glAdvantage dist μ keyLen ℓ coinLen ≤
      ∑ i ∈ Finset.range ℓ, |h (i + 1) - h i| := by
    change |h ℓ - h 0| ≤ _
    calc
      |h ℓ - h 0| = |∑ i ∈ Finset.range ℓ, (h (i + 1) - h i)| := by
        congr 1
        rw [Finset.sum_range_sub]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
  have hsumlower : 1 / (p₀ : ℝ) ≤ ∑ i ∈ Finset.range ℓ, |h (i + 1) - h i| :=
    hadv.trans htel
  have hex : ∃ i, i < ℓ ∧ q ≤ |h (i + 1) - h i| := by
    by_contra hnot
    have hlt (i : ℕ) (hi : i < ℓ) : |h (i + 1) - h i| < q := by
      apply lt_of_not_ge
      intro hq
      exact hnot ⟨i, hi, hq⟩
    by_cases hp₀ : p₀ = 0
    · have hq : q = 0 := by simp [q, hp₀]
      have hlt0 := hlt 0 hℓ
      rw [hq] at hlt0
      exact (not_lt_of_ge (abs_nonneg _)) hlt0
    · have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
      have hp₀R : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀
      have hqmul : (ℓ : ℝ) * q = 1 / (p₀ : ℝ) := by
        dsimp [q]
        field_simp
      have hsumlt :
          (∑ i ∈ Finset.range ℓ, |h (i + 1) - h i|) < (ℓ : ℝ) * q := by
        calc
          (∑ i ∈ Finset.range ℓ, |h (i + 1) - h i|) <
              ∑ i ∈ Finset.range ℓ, q :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hℓ.ne')
              (fun i hi => hlt i (Finset.mem_range.mp hi))
          _ = (ℓ : ℝ) * q := by simp
      have : 1 / (p₀ : ℝ) < 1 / (p₀ : ℝ) := by
        calc
          1 / (p₀ : ℝ) ≤ ∑ i ∈ Finset.range ℓ, |h (i + 1) - h i| := hsumlower
          _ < (ℓ : ℝ) * q := hsumlt
          _ = 1 / (p₀ : ℝ) := hqmul
      exact (lt_irrefl _ this)
  obtain ⟨i, hi, hgi⟩ := hex
  let sgn : Bool := decide (h (i + 1) < h i)
  have hsign : (if sgn then -1 else 1) * (h (i + 1) - h i) =
      |h (i + 1) - h i| := by
    by_cases hlt : h (i + 1) < h i
    · simp [sgn, hlt, abs_of_neg (sub_neg.mpr hlt)]
    · have hnonneg : 0 ≤ h (i + 1) - h i := sub_nonneg.mpr (le_of_not_gt hlt)
      simp [sgn, hlt, abs_of_nonneg hnonneg]
  have hresult : q ≤ (if sgn then -1 else 1) * (h (i + 1) - h i) :=
    hgi.trans_eq hsign.symm
  exact ⟨i, hi, sgn, by simpa [q, h] using hresult⟩

/-- For positive `n`, the dyadic size `2 ^ (⌊log₂ n⌋ + 1)` is at most `2 n`. -/
theorem dyadicSize_le_two_mul {n : ℕ} (hn : 0 < n) :
    Cslib.Probability.dyadicSize n ≤ 2 * n := by
  unfold Cslib.Probability.dyadicSize
  rw [pow_succ]
  calc
    2 ^ Nat.log 2 n * 2 = 2 * 2 ^ Nat.log 2 n := Nat.mul_comm _ _
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')

/-- The one-query predictor of `⟨k, r⟩`: place `r` as the next mask and the guess `b` as the
next bit after the prefix `zPref`, run `dist`, and output `b` or its negation according to the
verdict and the sign `sgn`. -/
def glDetPred (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (y : List Bool) (mPref mSuff : List (List Bool)) (zPref wSuff : List Bool)
    (b sgn : Bool) (coins : List Bool) (r : List Bool) : Bool :=
  sgn ^^ !(dist ((y, mPref ++ [r] ++ mSuff, zPref ++ [b] ++ wSuff), coins) ^^ b)

private noncomputable def glCorrelatedPredictorLaw
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (keyLen ℓ coinLen i : ℕ) (sgn : Bool) :
    PMF ((List Bool × List Bool) × (List Bool → Bool)) := do
  let yx ← μ
  let mPref ← uniformMasks i keyLen
  let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
  let wSuff ← Cslib.BitString.uniformList (ℓ - 1 - i)
  let b ← Cslib.Probability.PMF.uniformOfFintype Bool
  let coins ← Cslib.BitString.uniformList coinLen
  pure (yx, glDetPred dist yx.1 mPref mSuff (glBits yx.2 mPref) wSuff b sgn coins)

private noncomputable def glIndependentPredictorLaw
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (keyLen ℓ coinLen i : ℕ) (sgn : Bool) :
    PMF ((List Bool × List Bool) × (List Bool → Bool)) := do
  let yx ← μ
  let mPref ← uniformMasks i keyLen
  let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
  let zPref ← Cslib.BitString.uniformList i
  let wSuff ← Cslib.BitString.uniformList (ℓ - 1 - i)
  let b ← Cslib.Probability.PMF.uniformOfFintype Bool
  let coins ← Cslib.BitString.uniformList coinLen
  pure (yx, glDetPred dist yx.1 mPref mSuff zPref wSuff b sgn coins)

private theorem list_rows_append_of_length_mul
    {a b width : ℕ} {u v : List Bool} (hu : u.length = a * width)
    (hv : v.length = b * width) :
    Cslib.BitString.listRows (a + b) width (u ++ v) =
      Cslib.BitString.listRows a width u ++ Cslib.BitString.listRows b width v := by
  induction a generalizing u v with
  | zero =>
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
      subst u
      simp [Cslib.BitString.listRows]
  | succ a ih =>
      have hle : width ≤ u.length := by
        rw [hu]
        calc
          width = width * 1 := by simp
          _ ≤ width * (a + 1) := Nat.mul_le_mul_left width (by omega)
          _ = (a + 1) * width := Nat.mul_comm _ _
      let head := u.take width
      let tail := u.drop width
      have hhead : head.length = width := by
        simp [head, List.length_take, hle]
      have htail : tail.length = a * width := by
        rw [List.length_drop, hu, Nat.succ_mul]
        omega
      have hspl : u = head ++ tail := by
        dsimp [head, tail]
        exact (List.take_append_drop width u).symm
      rw [hspl, List.append_assoc, show (a + 1) + b = (a + b) + 1 by omega]
      rw [Cslib.BitString.listRows_succ_append (a + b) width hhead (tail ++ v)]
      rw [Cslib.BitString.listRows_succ_append a width hhead tail]
      simp only [List.cons_append]
      rw [ih htail hv]

private theorem uniform_masks_append
    (a b width : ℕ) :
    uniformMasks (a + b) width = (uniformMasks a width).bind fun left =>
      (uniformMasks b width).map (fun right => left ++ right) := by
  classical
  unfold uniformMasks
  rw [Nat.add_mul, Cslib.BitString.uniformList_add, PMF.map_bind, PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro left hleft
  simp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro right hright
  simp only [Function.comp_apply]
  congr 1
  exact list_rows_append_of_length_mul
    (Cslib.BitString.length_of_mem_support_uniformList hleft)
    (Cslib.BitString.length_of_mem_support_uniformList hright)

private theorem uniform_masks_one
    (width : ℕ) :
    uniformMasks 1 width = (Cslib.BitString.uniformList width).map (fun row => [row]) := by
  classical
  unfold uniformMasks
  simp only [one_mul]
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro word hword
  have hlen := Cslib.BitString.length_of_mem_support_uniformList hword
  have hrows : Cslib.BitString.listRows 1 width word = [word] := by
    simp [Cslib.BitString.listRows, Cslib.BitString.listRow, hlen]
  exact congrArg PMF.pure hrows

private theorem uniform_masks_split3
    (a b width : ℕ) :
    uniformMasks (a + 1 + b) width = (uniformMasks a width).bind fun pref =>
      (Cslib.BitString.uniformList width).bind fun row =>
        (uniformMasks b width).map (fun suff => pref ++ [row] ++ suff) := by
  rw [show a + 1 + b = a + (1 + b) by omega,
    uniform_masks_append,
    uniform_masks_append,
    uniform_masks_one]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
  congr 1
  funext pref
  congr 1
  funext row
  simp [List.append_assoc]

private noncomputable def glCorrectHybridLaw
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (keyLen ℓ coinLen i : ℕ) : PMF Bool := do
  let yx ← μ
  let mPref ← uniformMasks i keyLen
  let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
  let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
  let w ← Cslib.BitString.uniformList (ℓ - 1 - i)
  let coins ← Cslib.BitString.uniformList coinLen
  pure (dist ((yx.1, mPref ++ [List.ofFn q] ++ mSuff,
    glBits yx.2 mPref ++ [Cslib.BitString.ofList keyLen yx.2 ⬝ᵥ q] ++ w), coins))

private noncomputable def glUniformHybridLaw
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (keyLen ℓ coinLen i : ℕ) : PMF Bool := do
  let yx ← μ
  let mPref ← uniformMasks i keyLen
  let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
  let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
  let u ← Cslib.Probability.PMF.uniformOfFintype Bool
  let w ← Cslib.BitString.uniformList (ℓ - 1 - i)
  let coins ← Cslib.BitString.uniformList coinLen
  pure (dist ((yx.1, mPref ++ [List.ofFn q] ++ mSuff,
    glBits yx.2 mPref ++ [u] ++ w), coins))

/-- Averaging over the guess bit and query mask expresses predictor success as one half plus the
signed difference between the correct inserted bit and a fresh uniform inserted bit. -/
private theorem average_query_success_eq_signed_gap
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ coinLen i : ℕ} {sgn : Bool}
    (_hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen) :
    ((do
      let p ← glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn
      let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
      pure (p.2 (List.ofFn q) ==
        (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))).toOuterMeasure {true}).toReal =
      1 / 2 + (if sgn then -1 else 1) *
        (((glCorrectHybridLaw
          dist μ keyLen ℓ coinLen i) true).toReal -
         ((glUniformHybridLaw
          dist μ keyLen ℓ coinLen i) true).toReal) := by
  classical
  let Q := Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
  let B := Cslib.Probability.PMF.uniformOfFintype Bool
  let Ctx := (List Bool × List Bool) ×
    (List (List Bool) × (Cslib.BitString keyLen ×
      (List (List Bool) × (List Bool × List Bool))))
  let ρ : PMF Ctx := do
    let yx ← μ
    let mPref ← uniformMasks i keyLen
    let q ← Q
    let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
    let w ← Cslib.BitString.uniformList (ℓ - 1 - i)
    let coins ← Cslib.BitString.uniformList coinLen
    pure (yx, (mPref, (q, (mSuff, (w, coins)))))
  let score := fun (ctx : Ctx) (bit : Bool) =>
    dist ((ctx.1.1, ctx.2.1 ++ [List.ofFn ctx.2.2.1] ++ ctx.2.2.2.1,
      glBits ctx.1.2 ctx.2.1 ++ [bit] ++ ctx.2.2.2.2.1), ctx.2.2.2.2.2)
  let target := fun (ctx : Ctx) =>
    Cslib.BitString.ofList keyLen ctx.1.2 ⬝ᵥ ctx.2.2.1
  let successKernel := fun (ctx : Ctx) => B.map fun b =>
    decide ((sgn ^^ !(score ctx b ^^ b)) = target ctx)
  let correctKernel := fun (ctx : Ctx) => PMF.pure (score ctx (target ctx))
  let uniformKernel := fun (ctx : Ctx) => B.bind fun u => PMF.pure (score ctx u)
  let correctOutput := fun (ctx : Ctx) =>
    dist ((ctx.1.1, ctx.2.1 ++ [List.ofFn ctx.2.2.1] ++ ctx.2.2.2.1,
      glBits ctx.1.2 ctx.2.1 ++
        [Cslib.BitString.ofList keyLen ctx.1.2 ⬝ᵥ ctx.2.2.1] ++ ctx.2.2.2.2.1),
      ctx.2.2.2.2.2)
  have hsuccessLaw : (do
      let p ← glCorrelatedPredictorLaw
        dist μ keyLen ℓ coinLen i sgn
      let q ← Q
      pure (p.2 (List.ofFn q) ==
        (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))) = ρ.bind successKernel := by
    dsimp [ρ, successKernel, score, target, Ctx, Q, B]
    unfold glCorrelatedPredictorLaw glDetPred
    pmf_swap
  have hcorrectLaw :
      glCorrectHybridLaw
        dist μ keyLen ℓ coinLen i = ρ.bind correctKernel := by
    have hbase :
        glCorrectHybridLaw
          dist μ keyLen ℓ coinLen i = ρ.map correctOutput := by
      dsimp [ρ, correctOutput, Ctx, Q]
      unfold glCorrectHybridLaw
      rw [← PMF.bind_pure_comp]
      pmf_swap
      simp
    have hout (ctx : Ctx) (_hctx : ctx ∈ ρ.support) :
        correctOutput ctx = score ctx (target ctx) := by rfl
    rw [hbase, Cslib.Probability.PMF.map_congr_on_support ρ correctOutput
      (fun ctx => score ctx (target ctx)) hout]
    dsimp [correctKernel]
    rfl
  have huniformLaw :
      glUniformHybridLaw
        dist μ keyLen ℓ coinLen i = ρ.bind uniformKernel := by
    dsimp [ρ, uniformKernel, score, target, Ctx, Q, B]
    unfold glUniformHybridLaw
    pmf_swap
  have hpoint (ctx : Ctx) :
      (if sgn then
        successKernel ctx true + correctKernel ctx true =
          uniformKernel ctx true + (2 : ENNReal)⁻¹
       else
        successKernel ctx true + uniformKernel ctx true =
          correctKernel ctx true + (2 : ENNReal)⁻¹) := by
    have hhalf2 : (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 1 := by
      calc
        (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 2 * (2 : ENNReal)⁻¹ := by rw [← two_mul]
        _ = 1 := by
          rw [mul_comm, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    cases hs : sgn <;> cases ht : target ctx <;>
      cases h0 : score ctx false <;> cases h1 : score ctx true <;>
        simp [successKernel, correctKernel, uniformKernel, B, hs, ht, h0, h1,
          PMF.map_apply, PMF.bind_apply, PMF.pure_apply,
          Cslib.Probability.PMF.uniformOfFintype_apply,
          Fintype.card_bool, tsum_fintype]
        <;> simp only [hhalf2]
        <;> ring
  have hprob :
      ((ρ.bind successKernel) true).toReal =
        1 / 2 + (if sgn then -1 else 1) *
          (((ρ.bind correctKernel) true).toReal - ((ρ.bind uniformKernel) true).toReal) := by
    cases sgn
    · have h := Cslib.Probability.PMF.bind_apply_add_of_forall ρ
        (f := successKernel) (g := uniformKernel) (h := correctKernel) (b := true)
        (c := (2 : ENNReal)⁻¹) (fun ctx => hpoint ctx)
      have h' := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp)] at h'
      have hhalf : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
      rw [hhalf] at h'
      simp only [Bool.false_eq_true, ite_false, one_mul] at h' ⊢
      linarith
    · have h := Cslib.Probability.PMF.bind_apply_add_of_forall ρ
        (f := successKernel) (g := correctKernel) (h := uniformKernel) (b := true)
        (c := (2 : ENNReal)⁻¹) (fun ctx => hpoint ctx)
      have h' := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp)] at h'
      have hhalf : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
      rw [hhalf] at h'
      simp only [ite_true, neg_one_mul] at h' ⊢
      linarith
  rw [hsuccessLaw, hcorrectLaw, huniformLaw]
  simpa only [PMF.toOuterMeasure_apply_singleton] using hprob

/-- Inserting a uniform query mask and its true inner-product bit gives the next hybrid law. -/
private theorem correct_inserted_bit_eq_next_hybrid
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ coinLen i : ℕ}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen) (hi : i < ℓ) :
    (glCorrectHybridLaw
      dist μ keyLen ℓ coinLen i true).toReal =
      ((glHybridLaw dist μ keyLen ℓ coinLen (i + 1)) true).toReal := by
  classical
  have hlen : ℓ = i + 1 + (ℓ - 1 - i) := by omega
  have hpmf : glCorrectHybridLaw
      dist μ keyLen ℓ coinLen i = glHybridLaw dist μ keyLen ℓ coinLen (i + 1) := by
    unfold glCorrectHybridLaw glHybridLaw
    conv_rhs => rw [hlen]
    conv_rhs => rw [show i + 1 + (ℓ - 1 - i) - (i + 1) = ℓ - 1 - i by omega]
    conv_rhs => rw [uniform_masks_split3]
    rw [← Cslib.BitString.uniformList_ofList keyLen]
    change PMF.bind μ (fun yx =>
      PMF.bind (uniformMasks i keyLen) (fun mPref =>
        PMF.bind (PMF.map (Cslib.BitString.ofList keyLen)
            (Cslib.BitString.uniformList keyLen)) (fun q =>
          PMF.bind (uniformMasks (ℓ - 1 - i) keyLen) (fun mSuff =>
            PMF.bind (Cslib.BitString.uniformList (ℓ - 1 - i)) (fun w =>
              PMF.bind (Cslib.BitString.uniformList coinLen) (fun coins =>
                PMF.pure (dist ((yx.1, mPref ++ [List.ofFn q] ++ mSuff,
                  glBits yx.2 mPref ++
                    [Cslib.BitString.ofList keyLen yx.2 ⬝ᵥ q] ++ w), coins)))))))) =
      PMF.bind μ (fun yx =>
        PMF.bind
          (PMF.bind (uniformMasks i keyLen) (fun pref =>
            PMF.bind (Cslib.BitString.uniformList keyLen) (fun row =>
              PMF.map (fun suff => pref ++ [row] ++ suff)
                (uniformMasks (ℓ - 1 - i) keyLen))))
          (fun masks =>
            PMF.bind (Cslib.BitString.uniformList (ℓ - 1 - i)) (fun uSuff =>
              PMF.bind (Cslib.BitString.uniformList coinLen) (fun coins =>
                PMF.pure (dist ((yx.1, masks,
                  glBits yx.2 (List.take (i + 1) masks) ++ uSuff), coins))))))
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro yx hyx
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro mPref hmPref
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro row hrow
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro mSuff hmSuff
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro w hw
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro coins hcoins
    have hkey' : yx.2.length = keyLen := hkey yx hyx
    have hmPrefLen : mPref.length = i := by
      obtain ⟨word, hword, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmPref
      simp
    have hrowLen : row.length = keyLen :=
      Cslib.BitString.length_of_mem_support_uniformList hrow
    have htake : (mPref ++ [row] ++ mSuff).take (i + 1) = mPref ++ [row] := by
      rw [List.take_append_of_le_length (by simp [hmPrefLen])]
      simp [hmPrefLen]
    have hdot : Cslib.BitString.ofList keyLen yx.2 ⬝ᵥ
        Cslib.BitString.ofList keyLen row = Cslib.BitString.listDot yx.2 row := by
      rw [← Cslib.BitString.ofFn_ofList hkey', ← Cslib.BitString.ofFn_ofList hrowLen,
        Cslib.BitString.listDot_ofFn]
      simp
    congr 1
    simp only [Cslib.BitString.ofFn_ofList hrowLen]
    rw [htake, glBits_append]
    simp [glBits, hdot]
  rw [hpmf]

/-- Inserting an independent uniform bit and suffix gives the current hybrid law. -/
private theorem uniform_inserted_bit_eq_current_hybrid
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ coinLen i : ℕ}
    (hi : i < ℓ) :
    (glUniformHybridLaw
      dist μ keyLen ℓ coinLen i true).toReal =
      ((glHybridLaw dist μ keyLen ℓ coinLen i) true).toReal := by
  classical
  let n : ℕ := ℓ - 1 - i
  have hmask : uniformMasks ℓ keyLen =
      (uniformMasks i keyLen).bind fun pref =>
        (Cslib.BitString.uniformList keyLen).bind fun row =>
          (uniformMasks n keyLen).map fun suff => pref ++ [row] ++ suff := by
    calc
      uniformMasks ℓ keyLen = uniformMasks (i + 1 + n) keyLen := by
        congr 1
        dsimp [n]
        omega
      _ = (uniformMasks i keyLen).bind fun pref =>
          (Cslib.BitString.uniformList keyLen).bind fun row =>
            (uniformMasks n keyLen).map fun suff => pref ++ [row] ++ suff :=
        uniform_masks_split3 i n keyLen
  have hbits : Cslib.BitString.uniformList (ℓ - i) =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u =>
        (Cslib.BitString.uniformList n).map (List.cons u) := by
    calc
      Cslib.BitString.uniformList (ℓ - i) = Cslib.BitString.uniformList (n + 1) := by
        congr 1
        dsimp [n]
        omega
      _ = (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u =>
          (Cslib.BitString.uniformList n).map (List.cons u) :=
        Cslib.BitString.uniformList_succ n
  have hrow : Cslib.BitString.uniformList keyLen =
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)).map List.ofFn := rfl
  have hmaskBind (k : List (List Bool) → PMF Bool) :
      (uniformMasks ℓ keyLen).bind k =
        (uniformMasks i keyLen).bind fun pref =>
          (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)).bind fun q =>
            (uniformMasks n keyLen).bind fun suff =>
              k (pref ++ [List.ofFn q] ++ suff) := by
    rw [hmask, hrow]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hbitsBind (k : List Bool → PMF Bool) :
      (Cslib.BitString.uniformList (ℓ - i)).bind k =
        (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun u =>
          (Cslib.BitString.uniformList n).bind fun w => k (u :: w) := by
    rw [hbits]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have htake {pref suff : List (List Bool)} {row : List Bool}
      (hpref : pref ∈ (uniformMasks i keyLen).support) :
      (pref ++ (row :: suff)).take i = pref := by
    have hlen : pref.length = i := by
      rw [uniformMasks] at hpref
      obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hpref
      simp
    rw [← hlen, List.take_append_of_le_length (Nat.le_refl _)]
    simp
  have hlaw :
      glUniformHybridLaw
        dist μ keyLen ℓ coinLen i = glHybridLaw dist μ keyLen ℓ coinLen i := by
    unfold glUniformHybridLaw glHybridLaw
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro yx hyx
    change
      (uniformMasks i keyLen).bind (fun mPref =>
        (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)).bind (fun q =>
          (uniformMasks (ℓ - 1 - i) keyLen).bind (fun mSuff =>
            (Cslib.Probability.PMF.uniformOfFintype Bool).bind (fun u =>
              (Cslib.BitString.uniformList n).bind (fun w =>
                (Cslib.BitString.uniformList coinLen).bind (fun coins =>
                  PMF.pure (dist ((yx.1, mPref ++ [List.ofFn q] ++ mSuff,
                    glBits yx.2 mPref ++ [u] ++ w), coins)))))))) =
      (uniformMasks ℓ keyLen).bind (fun masks =>
        (Cslib.BitString.uniformList (ℓ - i)).bind (fun uSuff =>
          (Cslib.BitString.uniformList coinLen).bind (fun coins =>
            PMF.pure (dist ((yx.1, masks,
              glBits yx.2 (masks.take i) ++ uSuff), coins)))))
    conv_rhs => rw [hmaskBind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro pref hpref
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro q hq
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro mSuff hmSuff
    rw [hbitsBind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro u hu
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro w hw
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro coins hcoins
    congr 1
    simp [htake hpref]
  exact congrArg (fun p : PMF Bool => (p true).toReal) hlaw

/-- Averaging query success with the correct prefix gives one half plus the signed hybrid gap. -/
private theorem gl_single_bit_average_eq_signed_gap
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ coinLen i : ℕ} {sgn : Bool}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen) (hi : i < ℓ) :
    ((do
      let p ← glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn
      let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
      pure (p.2 (List.ofFn q) ==
        (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))).toOuterMeasure {true}).toReal =
      1 / 2 + (if sgn then -1 else 1) *
        (((glHybridLaw dist μ keyLen ℓ coinLen (i + 1)) true).toReal -
         ((glHybridLaw dist μ keyLen ℓ coinLen i) true).toReal) := by
  rw [average_query_success_eq_signed_gap hkey,
    correct_inserted_bit_eq_next_hybrid hkey hi,
    uniform_inserted_bit_eq_current_hybrid hi]

/-- Reverse averaging for a finitely supported PMF and a score valued in `[0, 1]`. -/
private theorem reverse_markov_bound_finite
    {α : Type*} [Fintype α] (ρ : PMF α) (f : α → ℝ) {ε : ℝ}
    (hε : 0 < ε)
    (hmean : 1 / 2 + ε ≤ ∑ a, (ρ a).toReal * f a)
    (hf₁ : ∀ a, f a ≤ 1) :
    ε ≤ (ρ.toOuterMeasure {a | 1 / 2 + ε / 2 ≤ f a}).toReal := by
  classical
  let θ : ℝ := 1 / 2 + ε / 2
  have hsumUpper : (∑ a, (ρ a).toReal * f a) ≤ 1 := by
    calc
      (∑ a, (ρ a).toReal * f a) ≤ ∑ a, (ρ a).toReal * 1 :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hf₁ a) ENNReal.toReal_nonneg
      _ = 1 := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal]
        norm_num
  have hεUpper : ε ≤ 1 / 2 := by linarith
  let good : Set α := {a | θ ≤ f a}
  have hpoint (a : α) : f a ≤ θ + (1 - θ) * (if a ∈ good then (1 : ℝ) else 0) := by
    by_cases ha : a ∈ good
    · simp only [good, ha, ↓reduceIte, mul_one]
      calc
        f a ≤ 1 := hf₁ a
        _ = θ + (1 - θ) := by ring
    · have hfa : f a < θ := lt_of_not_ge ha
      simp only [good, ha, ↓reduceIte, mul_zero, add_zero]
      exact hfa.le
  have hlin := Cslib.Probability.PMF.sum_le_affine ρ
    (score := f) (bound := fun a => if a ∈ good then (1 : ℝ) else 0) hpoint
  have hgood : (ρ.toOuterMeasure good).toReal =
      ∑ a, (ρ a).toReal * (if a ∈ good then (1 : ℝ) else 0) := by
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite ρ good
  have hlin' : (∑ a, (ρ a).toReal * f a) ≤ θ + (1 - θ) * (ρ.toOuterMeasure good).toReal := by
    rw [hgood]
    exact hlin
  have hgap : ε / 2 ≤ (1 - θ) * (ρ.toOuterMeasure good).toReal := by
    dsimp [θ] at hlin' ⊢
    linarith [hmean, hlin']
  have hgoodNonneg : 0 ≤ (ρ.toOuterMeasure good).toReal := ENNReal.toReal_nonneg
  have hfactor : 1 - θ ≤ 1 / 2 := by dsimp [θ]; linarith
  have hgap' : ε / 2 ≤ (1 / 2) * (ρ.toOuterMeasure good).toReal :=
    hgap.trans (mul_le_mul_of_nonneg_right hfactor hgoodNonneg)
  have hset : good = {a | 1 / 2 + ε / 2 ≤ f a} := by
    ext a
    simp [good, θ]
  rw [hset] at hgap'
  linarith

/-- An average agreement advantage of `1 / (ℓ p₀)` puts mass at least `1 / (ℓ p₀)` on predictors
with half that advantage. -/
private theorem gl_good_slice_mass_ge
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen i : ℕ} {sgn : Bool}
    (hℓ : 0 < ℓ) (hp₀ : 0 < p₀)
    (hmean : 1 / 2 + 1 / ((ℓ : ℝ) * p₀) ≤
      ((do
        let p ← glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn
        let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
        pure (p.2 (List.ofFn q) ==
          (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))).toOuterMeasure {true}).toReal) :
    1 / ((ℓ : ℝ) * p₀) ≤
      ((glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
        {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
            (Cslib.BitString.ofList keyLen p.1.2)}).toReal := by
  classical
  let ρ := glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn
  let encode (p : (List Bool × List Bool) × (List Bool → Bool)) :
      (Cslib.BitString keyLen → Bool) × Cslib.BitString keyLen :=
    (fun q => p.2 (List.ofFn q), Cslib.BitString.ofList keyLen p.1.2)
  let ν := ρ.map encode
  let Q := Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
  let κ (a : (Cslib.BitString keyLen → Bool) × Cslib.BitString keyLen) : PMF Bool :=
    Q.map (fun q => a.1 q == a.2 ⬝ᵥ q)
  have hlaw : (do
      let p ← ρ
      let q ← Q
      pure (p.2 (List.ofFn q) ==
        (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))) = ν.bind κ := by
    change (ρ.bind fun p => Q.bind (fun q => PMF.pure
      (p.2 (List.ofFn q) == (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q)))) =
      (ρ.map encode).bind κ
    have hleft : ρ.bind (fun p => Q.bind (fun q => PMF.pure
        (p.2 (List.ofFn q) == (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q)))) =
        ρ.bind (fun p => Q.map (fun q =>
          p.2 (List.ofFn q) == (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))) := by
      congr 1
    have hright : (ρ.map encode).bind κ =
        ρ.bind (fun p => Q.map (fun q =>
          p.2 (List.ofFn q) == (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))) := by
      rw [PMF.bind_map]
      congr 1
    exact hleft.trans hright.symm
  have hprob : ((do
      let p ← glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn
      let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
      pure (p.2 (List.ofFn q) ==
        (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))).toOuterMeasure {true}).toReal =
      ∑ a, (ν a).toReal * GoldreichLevin.agreement a.1 a.2 := by
    rw [hlaw, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hi : (((κ a).toOuterMeasure {true}).toReal) =
        GoldreichLevin.agreement a.1 a.2 := by
      rw [PMF.toOuterMeasure_apply_singleton]
      change ((Q.map (fun q => a.1 q == a.2 ⬝ᵥ q)) true).toReal = _
      change ((Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)).map
        (fun q => a.1 q == a.2 ⬝ᵥ q) true).toReal = _
      exact (GoldreichLevin.agreement_eq_probability a.1 a.2).symm
    rw [hi]
  have hε : 0 < 1 / ((ℓ : ℝ) * p₀) := by
    apply one_div_pos.mpr
    exact mul_pos (Nat.cast_pos.mpr hℓ) (Nat.cast_pos.mpr hp₀)
  have hmean' : 1 / 2 + 1 / ((ℓ : ℝ) * p₀) ≤
      ∑ a, (ν a).toReal * GoldreichLevin.agreement a.1 a.2 := by
    rw [← hprob]
    exact hmean
  have hslice := reverse_markov_bound_finite ν
    (fun a => GoldreichLevin.agreement a.1 a.2) hε hmean'
    (fun a => GoldreichLevin.agreement_le_one a.1 a.2)
  have hden : (ℓ : ℝ) * p₀ ≠ 0 := (mul_pos (Nat.cast_pos.mpr hℓ) (Nat.cast_pos.mpr hp₀)).ne'
  have hfrac : 1 / (2 * (ℓ : ℝ) * p₀) = (1 / ((ℓ : ℝ) * p₀)) / 2 := by
    field_simp
  have hmap : (ν.toOuterMeasure
      {a | 1 / 2 + (1 / ((ℓ : ℝ) * p₀)) / 2 ≤
        GoldreichLevin.agreement a.1 a.2}) =
      ρ.toOuterMeasure
        {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
            (Cslib.BitString.ofList keyLen p.1.2)} := by
    change ((ρ.map encode).toOuterMeasure _) = _
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext p
    simp [encode, hfrac]
  rw [← hmap]
  exact hslice

private theorem uniform_list_point_mass
    {n : ℕ} {z : List Bool} (hz : z.length = n) :
    ((Cslib.BitString.uniformList n).toOuterMeasure {z}).toReal = (2 : ℝ)⁻¹ ^ n := by
  classical
  let q₀ : Cslib.BitString n := Cslib.BitString.ofList n z
  have hq₀ : List.ofFn q₀ = z := Cslib.BitString.ofFn_ofList hz
  have hfilter :
      Finset.univ.filter (fun q : Cslib.BitString n => List.ofFn q = z) = {q₀} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact List.ofFn_injective (h.trans hq₀.symm)
    · intro h
      subst q
      exact hq₀
  have hmass : Cslib.BitString.uniformList n z = (1 : ENNReal) / (2 : ENNReal) ^ n := by
    have h := Cslib.BitString.uniformList_map_apply id n z
    simp only [PMF.map_id, id_eq] at h
    rw [hfilter] at h
    simpa using h
  rw [PMF.toOuterMeasure_apply_singleton, hmass]
  simp [ENNReal.toReal_pow]

private theorem uniform_prefix_probability_ge
    {i ℓ : ℕ} (hi : i < ℓ) {z : List Bool} (hz : z.length = i) :
    (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤
      ((Cslib.BitString.uniformList i).toOuterMeasure {z}).toReal := by
  rw [uniform_list_point_mass hz]
  have hi' : i ≤ ℓ - 1 := by omega
  have hpowL : (2 : ℝ) ^ (1 - (ℓ : ℤ)) = ((2 : ℝ) ^ (ℓ - 1))⁻¹ := by
    have hexp : (1 : ℤ) - (ℓ : ℤ) = -(((ℓ - 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  have hpowR : ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) ^ i)⁻¹ := by rw [← inv_pow]
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (ℓ - 1) := by
    gcongr
    norm_num
  rw [hpowL, hpowR]
  exact inv_anti₀ (by positivity) hpow

private theorem uniform_masks_support_length
    {i keyLen : ℕ} {masks : List (List Bool)}
    (hmasks : masks ∈ (uniformMasks i keyLen).support) : masks.length = i := by
  rw [uniformMasks] at hmasks
  obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmasks
  simp

/-- Independently guessing the prefix preserves each correlated good slice with probability at
least `2^(1-ℓ)`. -/
private theorem gl_independent_prefix_good_mass
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen i : ℕ} {sgn : Bool}
    (hi : i < ℓ) :
    ((2 : ℝ) ^ (1 - (ℓ : ℤ)) *
        ((glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
          {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
              (Cslib.BitString.ofList keyLen p.1.2)}).toReal) ≤
      ((glIndependentPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
        {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
            (Cslib.BitString.ofList keyLen p.1.2)}).toReal := by
  classical
  let preLaw : PMF (((List Bool × List Bool) × List (List Bool)) × List (List Bool)) := do
    let yx ← μ
    let mPref ← uniformMasks i keyLen
    let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
    pure ((yx, mPref), mSuff)
  let tailLaw : PMF ((List Bool × Bool) × List Bool) := do
    let wSuff ← Cslib.BitString.uniformList (ℓ - 1 - i)
    let b ← Cslib.Probability.PMF.uniformOfFintype Bool
    let coins ← Cslib.BitString.uniformList coinLen
    pure ((wSuff, b), coins)
  let base := preLaw.bind fun pre => tailLaw.map fun tail => (pre, tail)
  let outZ := fun (pre : ((List Bool × List Bool) × List (List Bool)) × List (List Bool))
      (tail : (List Bool × Bool) × List Bool) (zPref : List Bool) =>
    let yx := pre.1.1
    let mPref := pre.1.2
    let mSuff := pre.2
    let wSuff := tail.1.1
    let b := tail.1.2
    let coins := tail.2
    (yx, glDetPred dist yx.1 mPref mSuff zPref wSuff b sgn coins)
  let corrOut := fun (ctx : (((List Bool × List Bool) × List (List Bool)) × List (List Bool)) ×
      ((List Bool × Bool) × List Bool)) =>
    outZ ctx.1 ctx.2 (glBits ctx.1.1.1.2 ctx.1.1.2)
  let event : Set ((List Bool × List Bool) × (List Bool → Bool)) :=
    {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
      GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
        (Cslib.BitString.ofList keyLen p.1.2)}
  let good : Set ((((List Bool × List Bool) × List (List Bool)) × List (List Bool)) ×
      ((List Bool × Bool) × List Bool)) := {ctx | corrOut ctx ∈ event}
  let indKernel := fun (ctx : (((List Bool × List Bool) × List (List Bool)) × List (List Bool)) ×
      ((List Bool × Bool) × List Bool)) =>
    (Cslib.BitString.uniformList i).map fun z => outZ ctx.1 ctx.2 z
  have hcorr :
      glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn =
        base.map corrOut := by
    simp [glCorrelatedPredictorLaw, base, preLaw, tailLaw, corrOut,
      outZ, PMF.map_bind, PMF.bind_bind]
  have hpreMarg : preLaw.map (fun pre => pre.1.2) = uniformMasks i keyLen := by
    simp [preLaw, PMF.map_bind, PMF.bind_const]
  have hbaseMarg : base.map Prod.fst = preLaw := by
    calc
      base.map Prod.fst = preLaw.bind (fun pre =>
          (tailLaw.map (fun tail => (pre, tail))).map Prod.fst) := by
        simp only [base, PMF.map_bind]
      _ = preLaw.bind (fun pre => tailLaw.map (fun _ => pre)) := by
        congr 1
        funext pre
        rw [PMF.map_comp]
        rfl
      _ = preLaw.bind (fun pre => PMF.pure pre) := by
        congr 1
        funext pre
        exact PMF.map_const tailLaw pre
      _ = preLaw := by simp
  have hswap (pre : ((List Bool × List Bool) × List (List Bool)) × List (List Bool)) :
      (Cslib.BitString.uniformList i).bind (fun z =>
        tailLaw.map (fun tail => outZ pre tail z)) =
      tailLaw.bind (fun tail =>
        (Cslib.BitString.uniformList i).map (fun z => outZ pre tail z)) := by
    calc
      _ = (Cslib.BitString.uniformList i).bind (fun z =>
          tailLaw.bind (fun tail => PMF.pure (outZ pre tail z))) := by
        rfl
      _ = _ := PMF.bind_comm _ _ (fun z tail => PMF.pure (outZ pre tail z))
  have hraw :
      glIndependentPredictorLaw dist μ keyLen ℓ coinLen i sgn =
        preLaw.bind (fun pre => (Cslib.BitString.uniformList i).bind (fun z =>
          tailLaw.map (fun tail => outZ pre tail z))) := by
    simp [glIndependentPredictorLaw, preLaw, tailLaw, outZ,
      PMF.map_bind, PMF.bind_bind]
  have hind :
      glIndependentPredictorLaw dist μ keyLen ℓ coinLen i sgn =
        base.bind indKernel := by
    calc
      _ = preLaw.bind (fun pre => (Cslib.BitString.uniformList i).bind (fun z =>
          tailLaw.map (fun tail => outZ pre tail z))) := hraw
      _ = preLaw.bind (fun pre => tailLaw.bind (fun tail =>
          (Cslib.BitString.uniformList i).map (fun z => outZ pre tail z))) := by
        congr 1
        funext pre
        exact hswap pre
      _ = base.bind indKernel := by
        change preLaw.bind (fun pre => tailLaw.bind (fun tail =>
            (Cslib.BitString.uniformList i).map (fun z => outZ pre tail z))) =
          (preLaw.bind (fun pre => tailLaw.map (fun tail => (pre, tail)))).bind indKernel
        rw [PMF.bind_bind]
        congr 1
        funext pre
        simp [indKernel, Function.comp_def]
  have hgoodEq :
      ((glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
        event).toReal = (base.toOuterMeasure good).toReal := by
    rw [hcorr, PMF.toOuterMeasure_map_apply]
    rfl
  have hfactor : 0 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by positivity
  have hstep : ∀ ctx ∈ base.support, ctx ∈ good →
      (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ ((indKernel ctx).toOuterMeasure event).toReal := by
    intro ctx hctx hctxGood
    change corrOut ctx ∈ event at hctxGood
    have hpre : ctx.1 ∈ preLaw.support := by
      have hm := (PMF.mem_support_map_iff Prod.fst base ctx.1).2 ⟨ctx, hctx, rfl⟩
      rw [hbaseMarg] at hm
      exact hm
    have hmask : ctx.1.1.2 ∈ (uniformMasks i keyLen).support := by
      have hm := (PMF.mem_support_map_iff (fun pre => pre.1.2) preLaw ctx.1.1.2).2
        ⟨ctx.1, hpre, rfl⟩
      rw [hpreMarg] at hm
      exact hm
    have hzlen : (glBits ctx.1.1.1.2 ctx.1.1.2).length = i := by
      rw [length_glBits,
        uniform_masks_support_length hmask]
    have hsubset : ({glBits ctx.1.1.1.2 ctx.1.1.2} : Set (List Bool)) ⊆
        {z | outZ ctx.1 ctx.2 z ∈ event} := by
      intro z hz
      have hzz : z = glBits ctx.1.1.1.2 ctx.1.1.2 := by simpa using hz
      subst z
      simpa [corrOut] using hctxGood
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      (Cslib.BitString.uniformList i) hsubset
    calc
      (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤
          ((Cslib.BitString.uniformList i).toOuterMeasure
            {glBits ctx.1.1.1.2 ctx.1.1.2}).toReal :=
        uniform_prefix_probability_ge hi hzlen
      _ ≤ ((indKernel ctx).toOuterMeasure event).toReal := by
        rw [show indKernel ctx =
          (Cslib.BitString.uniformList i).map (fun z => outZ ctx.1 ctx.2 z) from rfl,
          PMF.toOuterMeasure_map_apply]
        exact hmono
  have hcouple := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    base indKernel good event hfactor (le_rfl : (base.toOuterMeasure good).toReal ≤
      (base.toOuterMeasure good).toReal) hstep
  change (2 : ℝ) ^ (1 - (ℓ : ℤ)) *
      ((glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
        event).toReal ≤
    ((glIndependentPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
      event).toReal
  rw [hgoodEq, hind]
  exact (mul_comm _ _).le.trans hcouple

/-- If position `i` carries a signed gap of at least `1 / (ℓ p₀)`, then with probability at least
`2^{1-ℓ} / (ℓ p₀)` over the view, the masks, an independent guess of the first `i` bits, the
remaining bits, the guess `b` and the coins, the one-query predictor agrees with
`r ↦ ⟨k, r⟩` on at least a `1 / 2 + 1 / (2 ℓ p₀)` fraction of `r`. -/
theorem glSingleBit_good_prob_ge
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen i : ℕ} {sgn : Bool}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen)
    (hi : i < ℓ) (hp₀ : 0 < p₀)
    (hgap : 1 / ((ℓ : ℝ) * p₀) ≤
      (if sgn then -1 else 1) *
        (((glHybridLaw dist μ keyLen ℓ coinLen (i + 1)) true).toReal -
         ((glHybridLaw dist μ keyLen ℓ coinLen i) true).toReal)) :
    (2 : ℝ) ^ (1 - (ℓ : ℤ)) / ((ℓ : ℝ) * p₀) ≤
      ((do
        let yx ← μ
        let mPref ← uniformMasks i keyLen
        let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
        let zPref ← Cslib.BitString.uniformList i
        let wSuff ← Cslib.BitString.uniformList (ℓ - 1 - i)
        let b ← Cslib.Probability.PMF.uniformOfFintype Bool
        let coins ← Cslib.BitString.uniformList coinLen
        pure (yx, glDetPred dist yx.1 mPref mSuff zPref wSuff b sgn coins)).toOuterMeasure
          {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
              (Cslib.BitString.ofList keyLen p.1.2)}).toReal := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by omega)
  have hmeanEq := gl_single_bit_average_eq_signed_gap
    (dist := dist) (μ := μ) (keyLen := keyLen) (ℓ := ℓ) (coinLen := coinLen)
    (i := i) (sgn := sgn) hkey hi
  have hmean : 1 / 2 + 1 / ((ℓ : ℝ) * p₀) ≤
      ((do
        let p ← glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn
        let q ← Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString keyLen)
        pure (p.2 (List.ofFn q) ==
          (Cslib.BitString.ofList keyLen p.1.2 ⬝ᵥ q))).toOuterMeasure {true}).toReal := by
    rw [hmeanEq]
    linarith [hgap]
  have hslice := gl_good_slice_mass_ge hℓ hp₀ hmean
  have hcouple := gl_independent_prefix_good_mass (dist := dist) (μ := μ)
    (keyLen := keyLen) (ℓ := ℓ) (p₀ := p₀) (coinLen := coinLen) (i := i) (sgn := sgn) hi
  have hfactor : 0 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hslice hfactor
  calc
    (2 : ℝ) ^ (1 - (ℓ : ℤ)) / ((ℓ : ℝ) * p₀) =
        (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (1 / ((ℓ : ℝ) * p₀)) := by ring
    _ ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) *
        ((glCorrelatedPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
          {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
              (Cslib.BitString.ofList keyLen p.1.2)}).toReal := hmul
    _ ≤ _ := hcouple

/-- The multi-bit Goldreich–Levin guesser: guess a position, a sign, a bit and the prefix bits,
sample the remaining masks, bits and coins, list-decode the one-query predictor with precision
`2 ℓ p₀`, and output a uniformly chosen candidate (the empty word if `keyLen = 0`). -/
noncomputable def glGuess
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (coinLen keyLen ℓ p₀ : ℕ) (y : List Bool) : Cslib.ProbComp (List Bool) :=
  if keyLen = 0 then pure [] else do
    let iRaw ← Cslib.ProbComp.sampleBoundedIndex ℓ
    let i := if iRaw < ℓ then iRaw else 0
    let sgn ← Cslib.ProbComp.uniform Bool
    let b ← Cslib.ProbComp.uniform Bool
    let mPrefBits ← Cslib.BitString.sampleList (i * keyLen)
    let mSuffBits ← Cslib.BitString.sampleList ((ℓ - 1 - i) * keyLen)
    let zPref ← Cslib.BitString.sampleList i
    let wSuff ← Cslib.BitString.sampleList (ℓ - 1 - i)
    let coins ← Cslib.BitString.sampleList coinLen
    let glMasks ← Cslib.BitString.sampleList
      (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)
    let L := GoldreichLevin.wordListDecode
      (glDetPred dist y (Cslib.BitString.listRows i keyLen mPrefBits)
        (Cslib.BitString.listRows (ℓ - 1 - i) keyLen mSuffBits) zPref wSuff b sgn coins)
      keyLen (2 * ℓ * p₀) glMasks
    let j ← Cslib.ProbComp.sampleBoundedIndex L.length
    pure (L.getD j [])

private noncomputable def glGuess_success_ge_preDist
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (coinLen keyLen ℓ : ℕ) :
    PMF ((List Bool × List Bool) × (List Bool → Bool)) := do
  let yx ← μ
  let iRaw ← Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex ℓ)
  let i := if iRaw < ℓ then iRaw else 0
  let sgn ← Cslib.Probability.PMF.uniformOfFintype Bool
  let b ← Cslib.Probability.PMF.uniformOfFintype Bool
  let mPref ← uniformMasks i keyLen
  let mSuff ← uniformMasks (ℓ - 1 - i) keyLen
  let zPref ← Cslib.BitString.uniformList i
  let wSuff ← Cslib.BitString.uniformList (ℓ - 1 - i)
  let coins ← Cslib.BitString.uniformList coinLen
  pure (yx, glDetPred dist yx.1 mPref mSuff zPref wSuff b sgn coins)

private noncomputable def glGuess_success_ge_decodeDist
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (coinLen keyLen ℓ p₀ : ℕ) :
    PMF (((List Bool × List Bool) × (List Bool → Bool)) × List (List Bool)) :=
  (glGuess_success_ge_preDist dist μ coinLen keyLen ℓ).bind fun p =>
    (Cslib.BitString.uniformList
      (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)).map fun glMasks =>
        (p, GoldreichLevin.wordListDecode p.2 keyLen (2 * ℓ * p₀) glMasks)

private noncomputable def glGuess_success_ge_outputDist
    (dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool)
    (μ : PMF (List Bool × List Bool)) (coinLen keyLen ℓ p₀ : ℕ) :
    PMF ((List Bool × List Bool) × List Bool) :=
  (glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).bind fun q =>
    (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex q.2.length)).map fun j =>
      (q.1.1, q.2.getD j [])

/-- When the secret has length zero, the guesser outputs the empty secret with certainty. -/
private theorem gl_guess_zero_key_success_bound
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen)
    (hℓ : 0 < ℓ) (hp₀ : 0 < p₀) (hkeyLen : keyLen = 0) :
    (2 : ℝ)⁻¹ ^ ℓ / (8 * (ℓ : ℝ) ^ 2 * p₀ *
      (256 * keyLen * (ℓ : ℝ) ^ 4 * p₀ ^ 4 + 2)) ≤
      ((μ.bind fun yx =>
        (Cslib.ProbComp.eval (glGuess dist coinLen keyLen ℓ p₀ yx.1)).map
          (fun g => decide (g = yx.2))) true).toReal := by
  classical
  have hsecret (yx : List Bool × List Bool) (hyx : yx ∈ μ.support) : yx.2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    simpa [hkeyLen] using hkey yx hyx
  have heq : μ.bind (fun yx =>
      (Cslib.ProbComp.eval (glGuess dist coinLen keyLen ℓ p₀ yx.1)).map
        (fun g => decide (g = yx.2))) = μ.bind (fun _ => PMF.pure true) := by
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro yx hyx
    simp [glGuess, hkeyLen, hsecret yx hyx]
  have hprob : ((μ.bind fun yx =>
      (Cslib.ProbComp.eval (glGuess dist coinLen keyLen ℓ p₀ yx.1)).map
        (fun g => decide (g = yx.2))) true).toReal = 1 := by
    rw [heq]
    simp
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hℓ)
  have hp₀R : (1 : ℝ) ≤ (p₀ : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hp₀)
  have hℓsq : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have hprod : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 * p₀ := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ (ℓ : ℝ) ^ 2 * p₀ :=
        mul_le_mul hℓsq hp₀R (by norm_num) (by nlinarith [hℓsq])
  have hden : (1 : ℝ) ≤
      8 * (ℓ : ℝ) ^ 2 * p₀ * (256 * keyLen * (ℓ : ℝ) ^ 4 * p₀ ^ 4 + 2) := by
    rw [hkeyLen]
    ring_nf
    nlinarith [hprod]
  have hnum : (2 : ℝ)⁻¹ ^ ℓ ≤ 1 := by
    calc
      (2 : ℝ)⁻¹ ^ ℓ ≤ 1 ^ ℓ := by gcongr; norm_num
      _ = 1 := by simp
  have hbound : (2 : ℝ)⁻¹ ^ ℓ /
      (8 * (ℓ : ℝ) ^ 2 * p₀ * (256 * keyLen * (ℓ : ℝ) ^ 4 * p₀ ^ 4 + 2)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  exact hbound.trans_eq hprob.symm

/-- A valid hybrid position and sign contribute their sampling mass times the conditional
good-context mass to the pre-decoding experiment. -/
private theorem gl_good_context_branch_mass
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    (i : ℕ) (sgn : Bool) (hi : i < ℓ) :
    1 / (4 * (ℓ : ℝ)) *
      ((glIndependentPredictorLaw dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
        {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement
            (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
            (Cslib.BitString.ofList keyLen p.1.2)}).toReal ≤
      ((glGuess_success_ge_preDist dist μ coinLen keyLen ℓ).toOuterMeasure
        {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement
            (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
            (Cslib.BitString.ofList keyLen p.1.2)}).toReal := by
  classical
  let good : Set ((List Bool × List Bool) × (List Bool → Bool)) :=
    {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
      GoldreichLevin.agreement
        (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
        (Cslib.BitString.ofList keyLen p.1.2)}
  let indexLaw := Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex ℓ)
  let signLaw := Cslib.Probability.PMF.uniformOfFintype Bool
  let fixedLaw (j : ℕ) (s : Bool) :=
    glIndependentPredictorLaw dist μ keyLen ℓ coinLen j s
  have heq : glGuess_success_ge_preDist dist μ coinLen keyLen ℓ =
      indexLaw.bind fun iRaw => signLaw.bind fun s =>
        fixedLaw (if iRaw < ℓ then iRaw else 0) s := by
    dsimp [indexLaw, signLaw, fixedLaw]
    unfold glGuess_success_ge_preDist glIndependentPredictorLaw
    pmf_swap
  have hℓ : 0 < ℓ := by omega
  let fixedMass := ((fixedLaw i sgn).toOuterMeasure good).toReal
  have hsign : (1 / 2 : ℝ) * fixedMass ≤
      ((signLaw.bind fun s => fixedLaw i s).toOuterMeasure good).toReal := by
    refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul signLaw
      (fun s => fixedLaw i s) {sgn} good ENNReal.toReal_nonneg ?_ ?_
    · simp [signLaw]
    · intro s hs hs'
      have hsEq : s = sgn := Set.mem_singleton_iff.mp hs'
      subst s
      exact le_rfl
  have hindex : (1 / (2 * (ℓ : ℝ))) ≤ (indexLaw.toOuterMeasure {i}).toReal := by
    have hsize := dyadicSize_le_two_mul hℓ
    have hsizeR : (Cslib.Probability.dyadicSize ℓ : ℝ) ≤ 2 * (ℓ : ℝ) := by
      exact_mod_cast hsize
    have hsizePos : (0 : ℝ) < Cslib.Probability.dyadicSize ℓ := by
      exact_mod_cast Cslib.Probability.dyadicSize_pos ℓ
    have hpoint : (indexLaw.toOuterMeasure {i}).toReal =
        1 / (Cslib.Probability.dyadicSize ℓ : ℝ) := by
      rw [PMF.toOuterMeasure_apply_singleton]
      change (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex ℓ) i).toReal = _
      rw [Cslib.ProbComp.eval_sampleBoundedIndex_lt ℓ i hi]
      simp
    rw [hpoint]
    apply (div_le_div_iff₀ (by positivity) hsizePos).2
    simpa using hsizeR
  have htotal : (1 / (2 * (ℓ : ℝ))) * ((1 / 2 : ℝ) * fixedMass) ≤
      ((indexLaw.bind fun iRaw => signLaw.bind fun s =>
        fixedLaw (if iRaw < ℓ then iRaw else 0) s).toOuterMeasure good).toReal := by
    refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul indexLaw
      (fun iRaw => signLaw.bind fun s => fixedLaw (if iRaw < ℓ then iRaw else 0) s)
      {i} good (by positivity) hindex ?_
    intro iRaw hiRaw hiSet
    have hiEq : iRaw = i := Set.mem_singleton_iff.mp hiSet
    subst iRaw
    simpa [hi] using hsign
  rw [heq]
  calc
    1 / (4 * (ℓ : ℝ)) * fixedMass =
        (1 / (2 * (ℓ : ℝ))) * ((1 / 2 : ℝ) * fixedMass) := by ring
    _ ≤ _ := htotal

/-- The chosen hybrid position and sign, followed by the single-bit experiment, produce a good
predictor context with the stated mass. -/
private theorem gl_guess_good_context_mass
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen)
    (hℓ : 0 < ℓ) (hp₀ : 0 < p₀)
    (hadv : 1 / (p₀ : ℝ) ≤ glAdvantage dist μ keyLen ℓ coinLen) :
    ((2 : ℝ)⁻¹ ^ ℓ) / (2 * (ℓ : ℝ) ^ 2 * p₀) ≤
      ((glGuess_success_ge_preDist dist μ coinLen keyLen ℓ).toOuterMeasure
        {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement
            (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
            (Cslib.BitString.ofList keyLen p.1.2)}).toReal := by
  classical
  obtain ⟨i, hi, sgn, hgap⟩ := exists_hybrid_index_glAdvantage hℓ hadv
  have hsingle := glSingleBit_good_prob_ge hkey hi hp₀ hgap
  have hsingle' :
      (2 : ℝ) ^ (1 - (ℓ : ℤ)) / ((ℓ : ℝ) * p₀) ≤
        ((glIndependentPredictorLaw
          dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
          {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement
              (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
              (Cslib.BitString.ofList keyLen p.1.2)}).toReal := by
    simpa [glIndependentPredictorLaw] using hsingle
  have hbranch := gl_good_context_branch_mass
    (μ := μ) (keyLen := keyLen) (ℓ := ℓ) (p₀ := p₀) (coinLen := coinLen)
    (dist := dist) i sgn hi
  have hmul := mul_le_mul_of_nonneg_left hsingle' (by positivity : 0 ≤ 1 / (4 * (ℓ : ℝ)))
  have hpow : (2 : ℝ) ^ (1 - (ℓ : ℤ)) = 2 * (2 : ℝ)⁻¹ ^ ℓ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast,
      div_eq_mul_inv, inv_pow]
  calc
    (2 : ℝ)⁻¹ ^ ℓ / (2 * (ℓ : ℝ) ^ 2 * p₀) =
        1 / (4 * (ℓ : ℝ)) * ((2 : ℝ) ^ (1 - (ℓ : ℤ)) / ((ℓ : ℝ) * p₀)) := by
          rw [hpow]
          field_simp; ring
    _ ≤ 1 / (4 * (ℓ : ℝ)) *
        ((glIndependentPredictorLaw
          dist μ keyLen ℓ coinLen i sgn).toOuterMeasure
          {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement
              (fun q : Cslib.BitString keyLen => p.2 (List.ofFn q))
              (Cslib.BitString.ofList keyLen p.1.2)}).toReal := hmul
    _ ≤ _ := hbranch

/-- For a correctly sized secret and a good predictor context, the Goldreich–Levin mask sampler
returns a list containing the secret and satisfying the explicit candidate-count bound with
probability at least one half. -/
private theorem gl_decode_good_context_probability
    {keyLen ℓ p₀ : ℕ} (hℓ : 0 < ℓ) (hp₀ : 0 < p₀)
    {p : (List Bool × List Bool) × (List Bool → Bool)}
    (hlen : p.1.2.length = keyLen)
    (hgood : 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
      GoldreichLevin.agreement (fun x : Cslib.BitString keyLen => p.2 (List.ofFn x))
        (Cslib.BitString.ofList keyLen p.1.2)) :
    (1 / 2 : ℝ) ≤
      (((Cslib.BitString.uniformList
          (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)).map
        (fun glMasks =>
          (p, GoldreichLevin.wordListDecode p.2 keyLen (2 * ℓ * p₀) glMasks))).toOuterMeasure
        {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement
              (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
              (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
          r.1.1.2 ∈ r.2 ∧
          r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}).toReal := by
  have hprecision : 0 < 2 * ℓ * p₀ := by positivity
  have hprecisionR : ((2 * ℓ * p₀ : ℕ) : ℝ) = 2 * (ℓ : ℝ) * p₀ := by
    push_cast
    ring
  have hgood' : 1 / 2 + 1 / ((2 * ℓ * p₀ : ℕ) : ℝ) ≤
      GoldreichLevin.agreement (fun x : Cslib.BitString keyLen => p.2 (List.ofFn x))
        (Cslib.BitString.ofList keyLen p.1.2) := by
    rw [hprecisionR]
    exact hgood
  let successSet : Set (List (List Bool)) :=
    {L | (∀ x : Cslib.BitString keyLen,
          1 / 2 + 1 / ((2 * ℓ * p₀ : ℕ) : ℝ) ≤
            GoldreichLevin.agreement (fun query => p.2 (List.ofFn query)) x →
          List.ofFn x ∈ L) ∧
        L.Nodup ∧ L.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}
  have hdecode := GoldreichLevin.wordListDecode_simultaneous_success_toReal_ge_half
    p.2 keyLen (2 * ℓ * p₀) hprecision
  have hmono :
      ((Cslib.BitString.uniformList
          (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)).map
        (GoldreichLevin.wordListDecode p.2 keyLen (2 * ℓ * p₀))).toOuterMeasure successSet ≤
      ((Cslib.BitString.uniformList
          (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)).map
        (fun glMasks =>
          (p, GoldreichLevin.wordListDecode p.2 keyLen (2 * ℓ * p₀) glMasks))).toOuterMeasure
        {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
            GoldreichLevin.agreement
              (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
              (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
          r.1.1.2 ∈ r.2 ∧
          r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2} := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    apply (Cslib.BitString.uniformList
      (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)).toOuterMeasure.mono
    intro glMasks hmask
    rcases hmask with ⟨hall, hnodup, hlength⟩
    have hsecret :
        List.ofFn (Cslib.BitString.ofList keyLen p.1.2) ∈
          GoldreichLevin.wordListDecode p.2 keyLen (2 * ℓ * p₀) glMasks :=
      hall _ hgood'
    rw [Cslib.BitString.ofFn_ofList hlen] at hsecret
    exact ⟨by simpa using hgood, hsecret, hlength⟩
  have hmonoReal := ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono
  exact hdecode.trans hmonoReal

/-- On good predictor contexts, the Goldreich–Levin mask sampler returns a list containing the
secret and satisfying the candidate-count bound with probability at least one half. -/
private theorem gl_decode_mass_ge
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen)
    (hℓ : 0 < ℓ) (hp₀ : 0 < p₀)
    {q : ℝ}
    (hq : q ≤ ((glGuess_success_ge_preDist dist μ coinLen keyLen ℓ).toOuterMeasure
      {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
        GoldreichLevin.agreement
          (fun x : Cslib.BitString keyLen => p.2 (List.ofFn x))
          (Cslib.BitString.ofList keyLen p.1.2)}).toReal) :
    q / 2 ≤ ((glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).toOuterMeasure
      {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement
            (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
            (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
        r.1.1.2 ∈ r.2 ∧
        r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}).toReal := by
  classical
  let pre := glGuess_success_ge_preDist dist μ coinLen keyLen ℓ
  let kernel := fun p : (List Bool × List Bool) × (List Bool → Bool) =>
    (Cslib.BitString.uniformList
      (GoldreichLevin.listMaskCount keyLen (2 * ℓ * p₀) * keyLen)).map fun glMasks =>
        (p, GoldreichLevin.wordListDecode p.2 keyLen (2 * ℓ * p₀) glMasks)
  let good : Set ((List Bool × List Bool) × (List Bool → Bool)) :=
    {p | 1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
      GoldreichLevin.agreement (fun x : Cslib.BitString keyLen => p.2 (List.ofFn x))
        (Cslib.BitString.ofList keyLen p.1.2)}
  have hmarginal : pre.map Prod.fst = μ := by
    dsimp [pre]
    simp [glGuess_success_ge_preDist, PMF.map_bind, PMF.bind_const]
  have hkeyOnPre : ∀ p ∈ pre.support, p.1 ∈ μ.support := by
    intro p hp
    have hmem : p.1 ∈ (pre.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨p, hp, rfl⟩
    simpa [hmarginal] using hmem
  have hbound :
      q * (1 / 2 : ℝ) ≤
        ((pre.bind kernel).toOuterMeasure
          {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
              GoldreichLevin.agreement
                (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
                (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
            r.1.1.2 ∈ r.2 ∧
            r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}).toReal := by
    apply Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
      (p := pre) (kernel := kernel) (pre := good)
      (event := {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
        GoldreichLevin.agreement
          (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
          (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
        r.1.1.2 ∈ r.2 ∧
        r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2})
      (s₁ := q) (s₂ := (1 / 2 : ℝ)) (by norm_num) hq
    intro p hp hgood
    exact gl_decode_good_context_probability hℓ hp₀
      (hkey p.1 (hkeyOnPre p hp)) hgood
  have hbound' :
      q * (1 / 2 : ℝ) ≤
        ((glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).toOuterMeasure
          {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
              GoldreichLevin.agreement
                (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
                (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
            r.1.1.2 ∈ r.2 ∧
            r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}).toReal := by
    simpa [pre, kernel, glGuess_success_ge_decodeDist] using hbound
  calc
    q / 2 = q * (1 / 2 : ℝ) := by ring
    _ ≤ _ := hbound'

/-- If a decoded list contains the secret and has at most `M` entries, the bounded-index sampler
chooses that secret with probability at least `1 / (2 * M)`. -/
private theorem gl_choose_secret_probability
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {q : ℝ}
    (_hq : 0 ≤ q)
    (hlist : q ≤ ((glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).toOuterMeasure
      {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement
            (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
            (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
        r.1.1.2 ∈ r.2 ∧
        r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}).toReal) :
    q / (2 * (16 * (keyLen : ℝ) * (2 * (ℓ : ℝ) * p₀) ^ 4 + 2)) ≤
      ((glGuess_success_ge_outputDist dist μ coinLen keyLen ℓ p₀).map
        (fun p => decide (p.2 = p.1.2)) true).toReal := by
  classical
  let good : Set (((List Bool × List Bool) × (List Bool → Bool)) × List (List Bool)) :=
    {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
        GoldreichLevin.agreement
          (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
          (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
      r.1.1.2 ∈ r.2 ∧
      r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}
  let success : Set ((List Bool × List Bool) × List Bool) :=
    {p | p.2 = p.1.2}
  let bound : ℕ := 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2
  have hbound : (bound : ℝ) =
      16 * (keyLen : ℝ) * (2 * (ℓ : ℝ) * (p₀ : ℝ)) ^ 4 + 2 := by
    dsimp [bound]
    norm_cast
  have hgood : q ≤
      ((glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).toOuterMeasure good).toReal := by
    simpa only [good] using hlist
  have hstep : ∀ r ∈ (glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).support,
      r ∈ good →
        1 / (2 * (bound : ℝ)) ≤
          (((Cslib.ProbComp.eval
            (Cslib.ProbComp.sampleBoundedIndex r.2.length)).map
              (fun j => (r.1.1, r.2.getD j []))).toOuterMeasure success).toReal := by
    intro r hrSupport hr
    rcases hr with ⟨_, hmem, hlen⟩
    obtain ⟨j, hj, hjval⟩ := List.mem_iff_getElem.mp hmem
    have hget : r.2.getD j [] = r.1.1.2 := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some] using hjval
    let sampler := Cslib.ProbComp.eval
      (Cslib.ProbComp.sampleBoundedIndex r.2.length)
    have hsubset : ({j} : Set ℕ) ⊆
        {k | (r.1.1, r.2.getD k []) ∈ success} := by
      intro k hk
      simp only [Set.mem_singleton_iff] at hk
      subst k
      change r.2.getD j [] = r.1.1.2
      simpa only [List.getD_eq_getElem?_getD] using hget
    have hmass : (sampler.toOuterMeasure {j}).toReal =
        1 / (Cslib.Probability.dyadicSize r.2.length : ℝ) := by
      change ((Cslib.ProbComp.eval
        (Cslib.ProbComp.sampleBoundedIndex r.2.length)).toOuterMeasure {j}).toReal = _
      rw [PMF.toOuterMeasure_apply_singleton,
        Cslib.ProbComp.eval_sampleBoundedIndex_lt r.2.length j hj]
      simp
    have hsizePos : (0 : ℝ) < Cslib.Probability.dyadicSize r.2.length := by
      exact_mod_cast Cslib.Probability.dyadicSize_pos r.2.length
    have hsizeLe : (Cslib.Probability.dyadicSize r.2.length : ℝ) ≤
        2 * (bound : ℝ) := by
      have hsize := dyadicSize_le_two_mul (n := r.2.length) (by omega)
      exact_mod_cast hsize.trans (Nat.mul_le_mul_left 2 hlen)
    have hreal : 1 / (2 * (bound : ℝ)) ≤
        1 / (Cslib.Probability.dyadicSize r.2.length : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hsizePos]
      nlinarith
    have hsource : 1 / (2 * (bound : ℝ)) ≤
        (sampler.toOuterMeasure {k | (r.1.1, r.2.getD k []) ∈ success}).toReal := by
      calc
        1 / (2 * (bound : ℝ)) ≤ 1 / (Cslib.Probability.dyadicSize r.2.length : ℝ) := hreal
        _ = (sampler.toOuterMeasure {j}).toReal := hmass.symm
        _ ≤ (sampler.toOuterMeasure {k | (r.1.1, r.2.getD k []) ∈ success}).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top sampler _)
            (sampler.toOuterMeasure.mono hsubset)
    have hmap : (sampler.map (fun j => (r.1.1, r.2.getD j []))).toOuterMeasure success =
        sampler.toOuterMeasure {k | (r.1.1, r.2.getD k []) ∈ success} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    change 1 / (2 * (bound : ℝ)) ≤
      ((sampler.map (fun j => (r.1.1, r.2.getD j []))).toOuterMeasure success).toReal
    rw [hmap]
    exact hsource
  have hboundPos : 0 ≤ 1 / (2 * (bound : ℝ)) := by positivity
  have hmul := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    (glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀)
    (fun r => (Cslib.ProbComp.eval
      (Cslib.ProbComp.sampleBoundedIndex r.2.length)).map
        (fun j => (r.1.1, r.2.getD j []))) good success hboundPos hgood hstep
  have hout : ((glGuess_success_ge_outputDist dist μ coinLen keyLen ℓ p₀).map
      (fun p => decide (p.2 = p.1.2)) true).toReal =
      (((glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).bind
        (fun r => (Cslib.ProbComp.eval
          (Cslib.ProbComp.sampleBoundedIndex r.2.length)).map
            (fun j => (r.1.1, r.2.getD j [])))).toOuterMeasure success).toReal := by
    have hevent : (fun p : (List Bool × List Bool) × List Bool =>
        decide (p.2 = p.1.2)) ⁻¹' ({true} : Set Bool) = success := by
      ext p
      simp [success]
    rw [glGuess_success_ge_outputDist, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, hevent]
  rw [← hout, hbound] at hmul
  simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using hmul

/-- Evaluating `glGuess` gives the pre-decoding, decoding-mask, and candidate-index distributions
used in the probability estimates. -/
private theorem gl_guess_success_event_eq_output
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    (hkeyLen : keyLen ≠ 0) :
    (μ.bind fun yx =>
      (Cslib.ProbComp.eval (glGuess dist coinLen keyLen ℓ p₀ yx.1)).map
        (fun g => decide (g = yx.2))) =
      (glGuess_success_ge_outputDist dist μ coinLen keyLen ℓ p₀).map
        (fun p => decide (p.2 = p.1.2)) := by
  classical
  simp [glGuess, glGuess_success_ge_outputDist, glGuess_success_ge_decodeDist,
    glGuess_success_ge_preDist, hkeyLen, Cslib.BitString.eval_sampleList,
    uniformMasks, PMF.bind_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Multi-bit Goldreich–Levin: if `dist` has advantage at least `1 / p₀`, then the guesser
recovers the secret from the view with probability at least
`2^{-ℓ} / (8 ℓ² p₀ (256 keyLen ℓ⁴ p₀⁴ + 2))`. -/
theorem glGuess_success_ge
    {μ : PMF (List Bool × List Bool)} {keyLen ℓ p₀ coinLen : ℕ}
    {dist : (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    (hkey : ∀ yx ∈ μ.support, yx.2.length = keyLen)
    (hℓ : 0 < ℓ) (hp₀ : 0 < p₀)
    (hadv : 1 / (p₀ : ℝ) ≤ glAdvantage dist μ keyLen ℓ coinLen) :
    (2 : ℝ)⁻¹ ^ ℓ / (8 * (ℓ : ℝ) ^ 2 * p₀ * (256 * keyLen * (ℓ : ℝ) ^ 4 * p₀ ^ 4 + 2)) ≤
      ((μ.bind fun yx =>
        (Cslib.ProbComp.eval (glGuess dist coinLen keyLen ℓ p₀ yx.1)).map
          (fun g => decide (g = yx.2))) true).toReal := by
  classical
  by_cases hkeyLen : keyLen = 0
  · exact gl_guess_zero_key_success_bound hkey hℓ hp₀ hkeyLen
  · let q : ℝ := ((2 : ℝ)⁻¹ ^ ℓ) / (2 * (ℓ : ℝ) ^ 2 * p₀)
    have hgood := gl_guess_good_context_mass hkey hℓ hp₀ hadv
    have hdecode : q / 2 ≤
        ((glGuess_success_ge_decodeDist dist μ coinLen keyLen ℓ p₀).toOuterMeasure
          {r | (1 / 2 + 1 / (2 * (ℓ : ℝ) * p₀) ≤
          GoldreichLevin.agreement
            (fun x : Cslib.BitString keyLen => r.1.2 (List.ofFn x))
            (Cslib.BitString.ofList keyLen r.1.1.2)) ∧
            r.1.1.2 ∈ r.2 ∧
            r.2.length ≤ 16 * keyLen * (2 * ℓ * p₀) ^ 4 + 2}).toReal := by
      simpa only [q] using gl_decode_mass_ge hkey hℓ hp₀ hgood
    have hchoose := gl_choose_secret_probability (q := q / 2) (by positivity) hdecode
    rw [gl_guess_success_event_eq_output hkeyLen]
    have hM :
        (16 * (keyLen : ℝ) * (2 * (ℓ : ℝ) * p₀) ^ 4 + 2) =
          256 * keyLen * (ℓ : ℝ) ^ 4 * p₀ ^ 4 + 2 := by
      ring
    have hform :
        (2 : ℝ)⁻¹ ^ ℓ / (8 * (ℓ : ℝ) ^ 2 * p₀ *
          (256 * keyLen * (ℓ : ℝ) ^ 4 * p₀ ^ 4 + 2)) =
        (q / 2) / (2 * (16 * (keyLen : ℝ) * (2 * (ℓ : ℝ) * p₀) ^ 4 + 2)) := by
      dsimp [q]
      rw [hM]
      field_simp
      ring
    rw [hform]
    exact hchoose

/-- The decoded word list is polynomial-time computable from an encoded state. -/
private theorem isPPTOn_glGuess_decode {α P : Type} {input : α ↪ List Bool}
    {encP : P ↪ List Bool}
    {dist : α → (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {keyLen ℓ p₀ : α → ℕ} {y : α → List Bool}
    {pa : P → α} {i : P → ℕ} {sgn b : P → Bool}
    {mPref mSuff zPref wSuff coins masks : P → List Bool}
    (hdist : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
        dist q.1 q.2)
      (Turing.MultiTapeTM.encProd input
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
              Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool)
    (hkey : ComputableInPolyTime keyLen input encUnary)
    (hℓ : ComputableInPolyTime ℓ input encUnary)
    (hp₀ : ComputableInPolyTime p₀ input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hpa : ComputableInPolyTime pa encP input)
    (hi : ComputableInPolyTime i encP encUnary)
    (hsgn : ComputableInPolyTime sgn encP encBool)
    (hb : ComputableInPolyTime b encP encBool)
    (hmPref : ComputableInPolyTime mPref encP encBits)
    (hmSuff : ComputableInPolyTime mSuff encP encBits)
    (hzPref : ComputableInPolyTime zPref encP encBits)
    (hwSuff : ComputableInPolyTime wSuff encP encBits)
    (hcoins : ComputableInPolyTime coins encP encBits)
    (hmasks : ComputableInPolyTime masks encP encBits) :
    ComputableInPolyTime (fun p => GoldreichLevin.wordListDecode
      (glDetPred (dist (pa p)) (y (pa p))
        (Cslib.BitString.listRows (i p) (keyLen (pa p)) (mPref p))
        (Cslib.BitString.listRows (ℓ (pa p) - 1 - i p) (keyLen (pa p)) (mSuff p))
        (zPref p) (wSuff p) (b p) (sgn p) (coins p))
      (keyLen (pa p)) (2 * ℓ (pa p) * p₀ (pa p)) (masks p)) encP (encList encBits) := by
  have hkey' : ComputableInPolyTime (fun p => keyLen (pa p)) encP encUnary := hkey.comp hpa
  have hℓ' : ComputableInPolyTime (fun p => ℓ (pa p)) encP encUnary := hℓ.comp hpa
  have hp₀' : ComputableInPolyTime (fun p => p₀ (pa p)) encP encUnary := hp₀.comp hpa
  have hy' : ComputableInPolyTime (fun p => y (pa p)) encP encBits := hy.comp hpa
  have hprec : ComputableInPolyTime (fun p => 2 * ℓ (pa p) * p₀ (pa p)) encP encUnary := by
    fun_prop
  refine GoldreichLevin.polyTime_wordListDecode
    (predictor := fun p r => glDetPred (dist (pa p)) (y (pa p))
        (Cslib.BitString.listRows (i p) (keyLen (pa p)) (mPref p))
        (Cslib.BitString.listRows (ℓ (pa p) - 1 - i p) (keyLen (pa p)) (mSuff p))
        (zPref p) (wSuff p) (b p) (sgn p) (coins p) r) ?_ hkey' hprec hmasks
  have h2 : ComputableInPolyTime (fun q : P × List Bool => q.1) (encProd encP encBits) encP :=
    ComputableInPolyTime.fst _ _
  have harg : ComputableInPolyTime
      (fun q : P × List Bool => (pa q.1, ((y (pa q.1),
        (Cslib.BitString.listRows (i q.1) (keyLen (pa q.1)) (mPref q.1) ++ [q.2] ++
          Cslib.BitString.listRows (ℓ (pa q.1) - 1 - i q.1) (keyLen (pa q.1)) (mSuff q.1),
         zPref q.1 ++ [b q.1] ++ wSuff q.1)), coins q.1)))
      (encProd encP encBits)
      (encProd input
        (encProd
          (encProd encBits
            (encProd (encList encBits) encBits))
          encBits)) := by
    fun_prop
  have hd := hdist.comp harg
  have hs := hsgn.comp h2
  have hbb := hb.comp h2
  have hx : ComputableInPolyTime
      (fun q : P × List Bool => (sgn q.1, (dist (pa q.1) ((y (pa q.1),
        (Cslib.BitString.listRows (i q.1) (keyLen (pa q.1)) (mPref q.1) ++ [q.2] ++
          Cslib.BitString.listRows (ℓ (pa q.1) - 1 - i q.1) (keyLen (pa q.1)) (mSuff q.1),
         zPref q.1 ++ [b q.1] ++ wSuff q.1)), coins q.1), b q.1)))
      (encProd encP encBits)
      (encProd encBool (encProd encBool encBool)) :=
    hs.prod (hd.prod hbb)
  have hc : ComputableInPolyTime
      (fun q : Bool × (Bool × Bool) => q.1 ^^ !(q.2.1 ^^ q.2.2))
      (encProd encBool (encProd encBool encBool)) encBool := by
    fun_prop
  exact hc.comp hx

/-- Choosing a uniformly random element of a polynomial-time computed list is
probabilistic polynomial-time. -/
private theorem isPPTOn_glGuess_final {P : Type} {encP : P ↪ List Bool}
    {L : P → List (List Bool)}
    (hL : ComputableInPolyTime L encP (encList encBits)) :
    Cslib.Probability.IsPPTOn encP encBits (fun p => do
      let j ← Cslib.ProbComp.sampleBoundedIndex (L p).length
      pure ((L p).getD j [])) := by
  have hlen : ComputableInPolyTime (fun p => (L p).length) encP encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hL
  refine Cslib.Probability.IsPPTOn.bind_with
    (Cslib.Probability.isPPTOn_sampleBoundedIndex hlen) ?_
  have hget : ComputableInPolyTime (fun q : P × ℕ => (L q.1).getD q.2 [])
      (encProd encP encUnary) encBits := by
    fun_prop
  exact hget.isPPTOn

/-- The guesser is probabilistic polynomial-time whenever the distinguisher, the unary
parameters and the view are polynomial-time computable. -/
@[program_certificate]
theorem isPPTOn_glGuess {α : Type} {input : α ↪ List Bool}
    {dist : α → (List Bool × List (List Bool) × List Bool) × List Bool → Bool}
    {coinLen keyLen ℓ p₀ : α → ℕ} {y : α → List Bool}
    (hdist : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α × ((List Bool × List (List Bool) × List Bool) × List Bool) =>
        dist q.1 q.2)
      (Turing.MultiTapeTM.encProd input
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
              Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool)
    (hcoin : Turing.MultiTapeTM.ComputableInPolyTime coinLen input Turing.MultiTapeTM.encUnary)
    (hkey : Turing.MultiTapeTM.ComputableInPolyTime keyLen input Turing.MultiTapeTM.encUnary)
    (hℓ : Turing.MultiTapeTM.ComputableInPolyTime ℓ input Turing.MultiTapeTM.encUnary)
    (hp₀ : Turing.MultiTapeTM.ComputableInPolyTime p₀ input Turing.MultiTapeTM.encUnary)
    (hy : Turing.MultiTapeTM.ComputableInPolyTime y input Turing.MultiTapeTM.encBits) :
    Cslib.Probability.IsPPTOn input Turing.MultiTapeTM.encBits
      (fun a => glGuess (dist a) (coinLen a) (keyLen a) (ℓ a) (p₀ a) (y a)) := by
  unfold glGuess
  apply Cslib.Probability.IsPPTOn.ite (condition := fun a => keyLen a = 0)
  · fun_prop
  · exact (Turing.MultiTapeTM.ComputableInPolyTime.const []).isPPTOn
  · refine Cslib.Probability.IsPPTOn.bind_with
      (Cslib.Probability.isPPTOn_sampleBoundedIndex hℓ) ?_
    refine Cslib.Probability.IsPPTOn.bind_with (Cslib.Probability.isPPTOn_uniform_bool _) ?_
    refine Cslib.Probability.IsPPTOn.bind_with (Cslib.Probability.isPPTOn_uniform_bool _) ?_
    refine Cslib.Probability.IsPPTOn.bind_with
      (ComputableInPolyTime.sampleList ?_) ?_
    · fun_prop
    refine Cslib.Probability.IsPPTOn.bind_with
      (ComputableInPolyTime.sampleList ?_) ?_
    · fun_prop
    refine Cslib.Probability.IsPPTOn.bind_with
      (ComputableInPolyTime.sampleList ?_) ?_
    · fun_prop
    refine Cslib.Probability.IsPPTOn.bind_with
      (ComputableInPolyTime.sampleList ?_) ?_
    · fun_prop
    refine Cslib.Probability.IsPPTOn.bind_with
      (ComputableInPolyTime.sampleList ?_) ?_
    · fun_prop
    refine Cslib.Probability.IsPPTOn.bind_with
      (ComputableInPolyTime.sampleList ?_) ?_
    · fun_prop
    refine isPPTOn_glGuess_final (L := fun p => _) ?_
    refine isPPTOn_glGuess_decode hdist hkey hℓ hp₀ hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals fun_prop

end Cslib.Crypto
