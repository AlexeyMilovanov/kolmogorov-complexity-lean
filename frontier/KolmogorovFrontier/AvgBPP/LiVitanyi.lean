/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.AvgBPPDefs
public import CslibFrontier.Computability.Kolmogorov.Basic
public import CslibFrontier.Computability.Kolmogorov.PrefixFree
public import CslibFrontier.Computability.Kolmogorov.LevinCoding
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.WordsOfLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import CslibFrontier.Computability.Complexity.Classes.P
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Kolmogorov.ChaitinOmega
import CslibFrontier.Computability.Kolmogorov.MartinLof
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Foundations.Data.BitString.Primrec

/-!
# Universal ensembles and the theorem of Li and Vitányi

The universal ensemble `Ensemble.universal` conditions the Solomonoff–Levin algorithmic probability
`m(x)` on the length of `x`; the ensemble `Ensemble.universalK` does the same with `2 ^ (-K(x))`,
where `K` is prefix-free Kolmogorov complexity. By the coding theorem the two dominate each other
up to a constant factor. The central fact is a malign lower bound: for every computable sequence
`F` with `|F n| = n`, the universal ensemble gives `F n` probability at least `2 ^ (-c)` at length
`n`, because the whole slice of `m` on length `n` is pushed onto `F n` by the computable map
`y ↦ F |y|`. Applied to the first worst-case input of each length, this gives the theorem of Li and
Vitányi: the expected running time under the universal ensemble is, up to a constant factor, the
worst-case running time.

## Main definitions

* `Cslib.Complexity.Ensemble.universal`, `Cslib.Complexity.Ensemble.universalK`.
* `Cslib.BitString.argmaxOfLength`: a computable worst-case input of each length.
* `Turing.MultiTapeTM.haltingTime`: the running time of an everywhere-halting machine.

## Main results

* `Cslib.Kolmogorov.exists_universalProb_map_le`: computable pushforwards of `m` are dominated by
  `m` and by `2 ^ (-K)`.
* `Cslib.Complexity.Ensemble.exists_two_pow_inv_le_universal_dist`: the malign lower bound.
* `Cslib.Complexity.exists_le_two_pow_mul_expectation_universal`,
  `Cslib.Complexity.exists_haltingTime_le_two_pow_mul_expectation_universal`: the theorem of Li
  and Vitányi.

## References

* M. Li, P. Vitányi, *Average case complexity under the universal distribution equals worst-case
  complexity*, IPL 42(3):145–149, 1992.
* A. Bogdanov, L. Trevisan, *Average-case complexity*, Found. Trends TCS 2(1), 2006,
  Theorem 16.
-/

@[expose] public section

open scoped ENNReal
open Turing.MultiTapeTM

namespace Cslib.Complexity

/-! ### Universal ensembles -/

/-- The universal ensemble: at length `n`, the algorithmic probability `m(x)` of the universal
prefix-free machine, normalized on the words of length `n`. -/
noncomputable def Ensemble.universal : Ensemble :=
  Ensemble.ofWeight
    (fun x => ENNReal.ofReal
      (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb x))
    (fun x => ENNReal.ofReal_pos.mpr
      (Cslib.Kolmogorov.DescriptionMethod.universalProb_universalPrefixBits_pos x) |>.ne')
    (fun _ => ENNReal.ofReal_ne_top)

/-- The universal ensemble of Bogdanov and Trevisan: at length `n`, the weight `2 ^ (-K(x))` of
prefix-free Kolmogorov complexity, normalized on the words of length `n`. -/
noncomputable def Ensemble.universalK : Ensemble :=
  Ensemble.ofWeight
    (fun x =>
      ((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)⁻¹)
    (fun _ => ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num)))
    (fun _ => ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num)))

/-- The probability of a word of length `n` under the universal ensemble is its algorithmic
probability divided by the total algorithmic probability of the words of length `n`. -/
theorem Ensemble.universal_dist_apply (n : ℕ) {x : List Bool} (hx : x.length = n) :
    Ensemble.universal.dist n x =
      ENNReal.ofReal (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb x) /
        ∑' y : List Bool, if y.length = n then
          ENNReal.ofReal (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb y)
        else 0 := by
  simp only [Ensemble.universal, Ensemble.ofWeight, PMF.normalize_apply, ite_eq_left hx,
    div_eq_mul_inv]

/-- The probability of a word of length `n` under `universalK` is `2 ^ (-K(x))` divided by the sum
of `2 ^ (-K(y))` over the words `y` of length `n`. -/
theorem Ensemble.universalK_dist_apply (n : ℕ) {x : List Bool} (hx : x.length = n) :
    Ensemble.universalK.dist n x =
      ((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)⁻¹ /
        ∑' y : List Bool, if y.length = n then
          ((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity y)⁻¹
        else 0 := by
  simp only [Ensemble.universalK, Ensemble.ofWeight, PMF.normalize_apply, ite_eq_left hx,
    div_eq_mul_inv]

/-- The support of the universal ensemble at length `n` is the set of all words of length `n`. -/
theorem Ensemble.mem_support_universal_dist (n : ℕ) (x : List Bool) :
    x ∈ (Ensemble.universal.dist n).support ↔ x.length = n := by
  constructor
  · exact Ensemble.universal.length_eq n x
  · intro hx
    rw [PMF.mem_support_iff, Ensemble.universal_dist_apply n hx]
    apply ENNReal.div_ne_zero.mpr
    constructor
    · exact (ENNReal.ofReal_pos.mpr
        (Cslib.Kolmogorov.DescriptionMethod.universalProb_universalPrefixBits_pos x)).ne'
    · exact Ensemble.tsum_lengthWeight_ne_top
        (fun y => ENNReal.ofReal
          (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb y))
        (fun _ => ENNReal.ofReal_ne_top) n

/-- The support of `universalK` at length `n` is the set of all words of length `n`. -/
theorem Ensemble.mem_support_universalK_dist (n : ℕ) (x : List Bool) :
    x ∈ (Ensemble.universalK.dist n).support ↔ x.length = n := by
  constructor
  · intro hx
    exact Ensemble.universalK.length_eq n x hx
  · intro hx
    rw [PMF.mem_support_iff, Ensemble.universalK_dist_apply n hx]
    apply ENNReal.div_ne_zero.mpr
    constructor
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))
    · exact Ensemble.tsum_lengthWeight_ne_top
        (fun y : List Bool =>
          ((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity y)⁻¹)
        (fun _ => ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num))) n

/-- The universal ensemble is dominated by `universalK` up to a constant factor. -/
theorem Ensemble.exists_universal_dist_le_mul_universalK_dist :
    ∃ c : ℕ, ∀ (n : ℕ) (x : List Bool),
      Ensemble.universal.dist n x ≤ 2 ^ c * Ensemble.universalK.dist n x := by
  obtain ⟨c, hc⟩ := Cslib.Kolmogorov.levin_coding_universalPrefixBits
  let wM (x : List Bool) : ℝ≥0∞ :=
    ENNReal.ofReal (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb x)
  let wK (x : List Bool) : ℝ≥0∞ :=
    ((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)⁻¹
  let ZM (n : ℕ) : ℝ≥0∞ := ∑' y : List Bool, if y.length = n then wM y else 0
  let ZK (n : ℕ) : ℝ≥0∞ := ∑' y : List Bool, if y.length = n then wK y else 0
  have hpow (x : List Bool) :
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^
        Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x) = wK x := by
    rw [inv_pow, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num)]
    simp [wK]
  have hconst : ENNReal.ofReal ((2 : ℝ) ^ c) = (2 : ℝ≥0∞) ^ c := by
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hK_le_m (x : List Bool) : wK x ≤ wM x := by
    rw [← hpow x]
    exact ENNReal.ofReal_le_ofReal (hc x).1
  have hm_le_mul_k (x : List Bool) :
      wM x ≤ (2 : ℝ≥0∞) ^ c * wK x := by
    calc
      wM x ≤ ENNReal.ofReal ((2 : ℝ) ^ c *
          ((2 : ℝ)⁻¹ ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)) :=
        ENNReal.ofReal_le_ofReal (hc x).2
      _ = (2 : ℝ≥0∞) ^ c * wK x := by
        rw [ENNReal.ofReal_mul (by positivity), hconst, hpow]
  have hZK_le_ZM : ∀ n, ZK n ≤ ZM n := by
    intro n
    dsimp [ZK, ZM]
    apply tsum_le_tsum
    intro y
    by_cases hy : y.length = n
    · simp only [ite_eq_left hy]
      exact hK_le_m y
    · simp only [ite_eq_right hy]
      exact le_rfl
  refine ⟨c, ?_⟩
  intro n x
  by_cases hx : x.length = n
  · rw [Ensemble.universal_dist_apply n hx, Ensemble.universalK_dist_apply n hx]
    change wM x / ZM n ≤ (2 : ℝ≥0∞) ^ c * (wK x / ZK n)
    calc
      wM x / ZM n ≤ ((2 : ℝ≥0∞) ^ c * wK x) / ZM n :=
        ENNReal.div_le_div_right (hm_le_mul_k x) (ZM n)
      _ ≤ ((2 : ℝ≥0∞) ^ c * wK x) / ZK n :=
        ENNReal.div_le_div_left (hZK_le_ZM n) ((2 : ℝ≥0∞) ^ c * wK x)
      _ = (2 : ℝ≥0∞) ^ c * (wK x / ZK n) := by
        simp only [div_eq_mul_inv, mul_assoc]
  · have hzero (D : Ensemble) : D.dist n x = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).2
      intro hmem
      exact hx (D.length_eq n x hmem)
    rw [hzero Ensemble.universal, hzero Ensemble.universalK]
    simp

/-- The coding theorem bounds each universal weight by a constant multiple of the other. -/
private lemma exists_universal_weight_comparison :
    ∃ c : ℕ, ∀ x : List Bool,
      (((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)⁻¹ ≤
        2 ^ c * ENNReal.ofReal
          (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb x)) ∧
      (ENNReal.ofReal
          (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb x) ≤
        2 ^ c *
          ((2 : ℝ≥0∞) ^
            Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)⁻¹) := by
  obtain ⟨c, hc⟩ := Cslib.Kolmogorov.levin_coding_universalPrefixBits
  refine ⟨c, fun x => ?_⟩
  rcases hc x with ⟨hlo, hhi⟩
  constructor
  · have hlo' := ENNReal.ofReal_le_ofReal hlo
    have hlow :
        ((2 : ℝ≥0∞) ^
            Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity x)⁻¹ ≤
          ENNReal.ofReal
            (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb x) := by
      simpa [ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.inv_pow] using hlo'
    have hC : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ c := one_le_pow₀ (by norm_num)
    exact hlow.trans (le_mul_of_one_le_left (by positivity) hC)
  · have hhi' := ENNReal.ofReal_le_ofReal hhi
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ c := pow_nonneg (by norm_num) _
    simpa [ENNReal.ofReal_mul hpos, ENNReal.ofReal_pow,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.inv_pow] using hhi'

/-- The ensemble `universalK` is dominated by the universal ensemble up to a constant factor. -/
theorem Ensemble.exists_universalK_dist_le_mul_universal_dist :
    ∃ c : ℕ, ∀ (n : ℕ) (x : List Bool),
      Ensemble.universalK.dist n x ≤ 2 ^ c * Ensemble.universal.dist n x := by
  obtain ⟨c, hc⟩ :=
    exists_universal_weight_comparison
  let C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ c
  have hC0 : C ≠ 0 := by
    dsimp [C]
    exact pow_ne_zero _ (by norm_num)
  have hCtop : C ≠ ⊤ := by
    dsimp [C]
    exact ENNReal.pow_ne_top (by norm_num)
  have hCmul : C * C = (2 : ℝ≥0∞) ^ (2 * c) := by
    dsimp [C]
    rw [← pow_add]
    congr 1
    omega
  refine ⟨2 * c, fun n x => ?_⟩
  by_cases hx : x.length = n
  · let wK : List Bool → ℝ≥0∞ := fun y =>
      ((2 : ℝ≥0∞) ^ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity y)⁻¹
    let wm : List Bool → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.universalProb y)
    let zK : ℝ≥0∞ := ∑' y : List Bool, if y.length = n then wK y else 0
    let zm : ℝ≥0∞ := ∑' y : List Bool, if y.length = n then wm y else 0
    have hw (y : List Bool) : wK y ≤ C * wm y ∧ wm y ≤ C * wK y := by
      simpa [wK, wm, C] using hc y
    have hzm : zm ≤ C * zK := by
      calc
        zm ≤ ∑' y : List Bool, if y.length = n then C * wK y else 0 := by
          apply tsum_le_tsum
          intro y
          by_cases hy : y.length = n
          · simpa [hy] using (hw y).2
          · simp [hy]
        _ = ∑' y : List Bool, C * (if y.length = n then wK y else 0) := by
          congr 1
          funext y
          by_cases hy : y.length = n <;> simp [hy]
        _ = C * zK := ENNReal.tsum_mul_left
    have hwx : wK x ≤ C * wm x := (hw x).1
    rw [Ensemble.universalK_dist_apply n hx, Ensemble.universal_dist_apply n hx]
    change wK x / zK ≤ (2 : ℝ≥0∞) ^ (2 * c) * (wm x / zm)
    calc
      wK x / zK ≤ (C * wm x) / zK := ENNReal.div_le_div_right hwx _
      _ = C * (C * wm x) / (C * zK) := by
        symm
        exact ENNReal.mul_div_mul_left (C * wm x) zK hC0 hCtop
      _ ≤ C * (C * wm x) / zm := ENNReal.div_le_div_left hzm _
      _ = (C * C) * (wm x / zm) := by
        rw [mul_div_assoc, mul_div_assoc, ← mul_assoc]
      _ = (2 : ℝ≥0∞) ^ (2 * c) * (wm x / zm) := by rw [hCmul]
  · have hzero (D : Ensemble) : D.dist n x = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr (fun hmem => hx (D.length_eq n x hmem))
    simp [hzero]

end Cslib.Complexity

namespace Cslib.Kolmogorov

/-! ### Pushforwards of algorithmic probability -/

/-- For a prefix-free description method, the total algorithmic probability of a finite set of
objects that `g` maps to `z` is at most the algorithmic probability of `z` for the mapped method. -/
theorem DescriptionMethod.sum_universalProb_le_map {α β : Type*} {M : DescriptionMethod α}
    (hM : M.IsPrefixFree) (g : α → β) (z : β) (S : Finset α) (hS : ∀ y ∈ S, g y = z) :
    ∑ y ∈ S, M.universalProb y ≤ (M.map g).universalProb z := by
  classical
  let ι : (y : S) × {p : List Bool // M.Produces p y.val} →
      {p : List Bool // (M.map g).Produces p z} := fun yp =>
    ⟨yp.2.val, DescriptionMethod.map_produces_iff.mpr
      ⟨yp.1.val, yp.2.property, hS yp.1.val yp.1.property⟩⟩
  have hι : Function.Injective ι := by
    intro a b hab
    rcases a with ⟨⟨y, hyS⟩, ⟨p, hp⟩⟩
    rcases b with ⟨⟨y', hyS'⟩, ⟨p', hp'⟩⟩
    have hpEq : p = p' := congrArg Subtype.val hab
    subst p'
    have hyEq : y = y' := hp.unique hp'
    subst y'
    rfl
  have hsumTgt : Summable
      (fun q : {p : List Bool // (M.map g).Produces p z} =>
        (2 : ℝ)⁻¹ ^ q.val.length) :=
    (hM.map g).summable_universalProb_program z
  let hsumSrc := hsumTgt.comp_injective hι
  calc
    ∑ y ∈ S, M.universalProb y = ∑' y : S, M.universalProb y.val := by
      rw [tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_attach]
    _ = ∑' yp : (y : S) × {p : List Bool // M.Produces p y.val},
        (2 : ℝ)⁻¹ ^ yp.2.val.length := by
      simpa [ι, DescriptionMethod.universalProb] using
        (hsumSrc.tsum_sigma'
          (fun y => hM.summable_universalProb_program y.val)).symm
    _ ≤ ∑' q : {p : List Bool // (M.map g).Produces p z},
        (2 : ℝ)⁻¹ ^ q.val.length :=
      hsumSrc.tsum_le_tsum_of_inj ι hι (fun _ _ => by positivity)
        (fun _ => le_rfl) hsumTgt
    _ = (M.map g).universalProb z := rfl

/-- For a computable map `g`, the algorithmic probability of the universal prefix-free method
mapped by `g` is dominated, up to constant factors, by the universal algorithmic probability and
by `2 ^ (-K)`. -/
theorem exists_universalProb_map_le {g : List Bool → List Bool} (hg : Computable g) :
    (∃ c : ℕ, ∀ z : List Bool,
      (DescriptionMethod.universalPrefixBits.map g).universalProb z ≤
        (2 : ℝ) ^ c * DescriptionMethod.universalPrefixBits.universalProb z) ∧
    (∃ c' : ℕ, ∀ z : List Bool,
      (DescriptionMethod.universalPrefixBits.map g).universalProb z ≤
        (2 : ℝ) ^ c' * (2 : ℝ)⁻¹ ^ DescriptionMethod.universalPrefixBits.complexity z) := by
  let U := DescriptionMethod.universalPrefixBits
  let M := U.map g
  have hMpf : M.IsPrefixFree := DescriptionMethod.isPrefixFree_universalPrefixBits.map g
  obtain ⟨evalU, hevalU, hprodU⟩ := DescriptionMethod.isPartrec_universalPrefixBits
  let evalM : List Bool →. List Bool := fun p => (evalU p).map g
  have hevalM : Partrec evalM :=
    hevalU.map (hg.comp Computable.snd).to₂
  have hprodM : ∀ p z, M.Produces p z ↔ z ∈ evalM p := by
    intro p z
    change (U.map g).Produces p z ↔ z ∈ (evalU p).map g
    rw [DescriptionMethod.map_produces_iff, Part.mem_map_iff]
    exact exists_congr fun y => and_congr (hprodU p y) Iff.rfl
  have hnonneg : ∀ z, 0 ≤ M.universalProb z := fun z =>
    DescriptionMethod.universalProb_nonneg (M := M) z
  have hsummable : Summable M.universalProb := hMpf.summable_universalProb
  have hle : ∑' z, M.universalProb z ≤ 1 :=
    (hMpf.tsum_universalProb_eq_chaitinOmega).trans_le hMpf.chaitinOmega_le_one
  have hμ : IsLowerSemicomputable M.universalProb :=
    isLowerSemicomputable_universalProb_of_partrec_eval hMpf hevalM hprodM
  obtain ⟨c, hc⟩ := exists_mul_universalProb_universalPrefixBits_ge
    hnonneg hsummable hle hμ
  obtain ⟨c', hc'⟩ := exists_le_two_pow_mul_universalPrefixBits_of_isLowerSemicomputable
    hnonneg hsummable hle hμ
  exact ⟨⟨c, fun z => hc z⟩, ⟨c', fun z => hc' z⟩⟩

end Cslib.Kolmogorov

namespace Cslib.Complexity

/-! ### The malign lower bound -/

/-- Malign lower bound: for a computable sequence `F` with `|F n| = n`, the universal ensemble
gives `F n` probability at least `2 ^ (-c)` at every length `n`. -/
theorem Ensemble.exists_two_pow_inv_le_universal_dist {F : ℕ → List Bool}
    (hF : Computable F) (hlen : ∀ n, (F n).length = n) :
    ∃ c : ℕ, ∀ n : ℕ, ((2 : ℝ≥0∞) ^ c)⁻¹ ≤ Ensemble.universal.dist n (F n) := by
  let U := Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits
  let g : List Bool → List Bool := fun y => F y.length
  have hg : Computable g := hF.comp Computable.list_length
  obtain ⟨c, hc⟩ := (Cslib.Kolmogorov.exists_universalProb_map_le hg).1
  refine ⟨c, fun n => ?_⟩
  let Z : ℝ≥0∞ := ∑' y : List Bool,
    if y.length = n then ENNReal.ofReal (U.universalProb y) else 0
  let a : ℝ≥0∞ := (2 : ℝ≥0∞) ^ c
  have hsumReal :
      (∑ y ∈ Cslib.BitString.wordsOfLength n, U.universalProb y) ≤
        (U.map g).universalProb (F n) := by
    exact Cslib.Kolmogorov.DescriptionMethod.sum_universalProb_le_map
      Cslib.Kolmogorov.DescriptionMethod.isPrefixFree_universalPrefixBits g (F n)
      (Cslib.BitString.wordsOfLength n) (fun y hy => by
        change F y.length = F n
        rw [Cslib.BitString.mem_wordsOfLength.mp hy])
  have hslice : Z ≤ a * ENNReal.ofReal (U.universalProb (F n)) := by
    calc
      Z = ∑ y ∈ Cslib.BitString.wordsOfLength n, ENNReal.ofReal (U.universalProb y) := by
        dsimp [Z]
        rw [tsum_eq_sum (s := Cslib.BitString.wordsOfLength n) (fun y hy => by
          have hne : y.length ≠ n := by
            intro hleny
            exact hy (Cslib.BitString.mem_wordsOfLength.mpr hleny)
          simp [hne])]
        apply Finset.sum_congr rfl
        intro y hy
        simp [Cslib.BitString.mem_wordsOfLength.mp hy]
      _ = ENNReal.ofReal (∑ y ∈ Cslib.BitString.wordsOfLength n, U.universalProb y) := by
        symm
        exact ENNReal.ofReal_sum_of_nonneg (fun y hy => U.universalProb_nonneg y)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ c * U.universalProb (F n)) :=
        ENNReal.ofReal_le_ofReal ((hsumReal.trans (hc (F n))))
      _ = a * ENNReal.ofReal (U.universalProb (F n)) := by
        dsimp [a]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
        norm_num
  have hZ0 : Z ≠ 0 := by
    dsimp [Z]
    exact Ensemble.tsum_lengthWeight_ne_zero
      (fun y => ENNReal.ofReal (U.universalProb y))
      (fun y => (ENNReal.ofReal_pos.mpr
        (Cslib.Kolmogorov.DescriptionMethod.universalProb_universalPrefixBits_pos y)).ne') n
  have hZtop : Z ≠ ⊤ := by
    dsimp [Z]
    exact Ensemble.tsum_lengthWeight_ne_top
      (fun y => ENNReal.ofReal (U.universalProb y))
      (fun _ => ENNReal.ofReal_ne_top) n
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact pow_ne_zero _ (by norm_num)
  have hatop : a ≠ ⊤ := by
    dsimp [a]
    exact ENNReal.pow_ne_top (by norm_num)
  have hmul : a⁻¹ * Z ≤ ENNReal.ofReal (U.universalProb (F n)) := by
    calc
      a⁻¹ * Z ≤ a⁻¹ * (a * ENNReal.ofReal (U.universalProb (F n))) :=
        mul_le_mul_of_nonneg_left hslice (by positivity)
      _ = ENNReal.ofReal (U.universalProb (F n)) := ENNReal.inv_mul_cancel_left ha0 hatop
  have hquot : a⁻¹ ≤ ENNReal.ofReal (U.universalProb (F n)) / Z :=
    (ENNReal.le_div_iff_mul_le (Or.inl hZ0) (Or.inl hZtop)).2 hmul
  rw [Ensemble.universal_dist_apply n (hlen n)]
  simpa [a, Z, U] using hquot

/-- Malign lower bound for `universalK`: for a computable sequence `F` with `|F n| = n`, the
ensemble `universalK` gives `F n` probability at least `2 ^ (-c)` at every length `n`. -/
theorem Ensemble.exists_two_pow_inv_le_universalK_dist {F : ℕ → List Bool}
    (hF : Computable F) (hlen : ∀ n, (F n).length = n) :
    ∃ c : ℕ, ∀ n : ℕ, ((2 : ℝ≥0∞) ^ c)⁻¹ ≤ Ensemble.universalK.dist n (F n) := by
  obtain ⟨c₁, hc₁⟩ := Ensemble.exists_two_pow_inv_le_universal_dist hF hlen
  obtain ⟨c₂, hc₂⟩ := Ensemble.exists_universal_dist_le_mul_universalK_dist
  have h₁zero : (2 : ℝ≥0∞) ^ c₁ ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₁top : (2 : ℝ≥0∞) ^ c₁ ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h₂zero : (2 : ℝ≥0∞) ^ c₂ ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₂top : (2 : ℝ≥0∞) ^ c₂ ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  refine ⟨c₁ + c₂, fun n => ?_⟩
  calc
    ((2 : ℝ≥0∞) ^ (c₁ + c₂))⁻¹ =
        ((2 : ℝ≥0∞) ^ c₂)⁻¹ * ((2 : ℝ≥0∞) ^ c₁)⁻¹ := by
      rw [pow_add, ENNReal.mul_inv (Or.inl h₁zero) (Or.inl h₁top), mul_comm]
    _ ≤ ((2 : ℝ≥0∞) ^ c₂)⁻¹ * Ensemble.universal.dist n (F n) :=
      mul_le_mul_of_nonneg_left (hc₁ n) (by positivity)
    _ ≤ ((2 : ℝ≥0∞) ^ c₂)⁻¹ *
        ((2 : ℝ≥0∞) ^ c₂ * Ensemble.universalK.dist n (F n)) :=
      mul_le_mul_of_nonneg_left (hc₂ n (F n)) (by positivity)
    _ = Ensemble.universalK.dist n (F n) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel h₂zero h₂top, one_mul]

end Cslib.Complexity

namespace Cslib.BitString

/-! ### A computable worst-case input -/

/-- The first word of length `n`, in the order of `enumList n`, at which `t` is maximal (the
all-`false` word is the starting candidate). -/
def argmaxOfLength (t : List Bool → ℕ) (n : ℕ) : List Bool :=
  (Nat.rec (motive := fun _ => List Bool × ℕ)
    (List.replicate n false, t (List.replicate n false))
    (fun i acc =>
      match (enumList n)[i]? with
      | some w => if acc.2 < t w then (w, t w) else acc
      | none => acc)
    (enumList n).length).1

/-- The selected worst-case input of length `n` has length `n`. -/
theorem length_argmaxOfLength (t : List Bool → ℕ) (n : ℕ) :
    (argmaxOfLength t n).length = n := by
  let loop : ℕ → List Bool × ℕ :=
    Nat.rec (motive := fun _ => List Bool × ℕ)
      (List.replicate n false, t (List.replicate n false))
      (fun i acc =>
        match (enumList n)[i]? with
        | some w => if acc.2 < t w then (w, t w) else acc
        | none => acc)
  have hloop (k : ℕ) : (loop k).1.length = n := by
    induction k with
    | zero => simp [loop]
    | succ k ih =>
      change (match (enumList n)[k]? with
        | some w => if (loop k).2 < t w then (w, t w) else loop k
        | none => loop k).1.length = n
      cases hget : (enumList n)[k]? with
      | none => simpa [hget] using ih
      | some w =>
        by_cases hlt : (loop k).2 < t w
        · simpa [hget, hlt] using
            (length_of_mem_enumList (List.mem_of_getElem? hget))
        · simpa [hget, hlt] using ih
  change (loop (enumList n).length).1.length = n
  exact hloop _

/-- The selected input maximizes `t` among the words of length `n`. -/
theorem le_argmaxOfLength (t : List Bool → ℕ) {n : ℕ} {x : List Bool} (hx : x.length = n) :
    t x ≤ t (argmaxOfLength t n) := by
  let step (i : ℕ) (acc : List Bool × ℕ) : List Bool × ℕ :=
    match (enumList n)[i]? with
    | some w => if acc.2 < t w then (w, t w) else acc
    | none => acc
  let loop (k : ℕ) : List Bool × ℕ :=
    Nat.rec (List.replicate n false, t (List.replicate n false)) step k
  have inv : ∀ k, (loop k).2 = t (loop k).1 ∧
      ∀ j < k, ∀ w, (enumList n)[j]? = some w → t w ≤ (loop k).2 := by
    intro k
    induction k with
    | zero =>
      simp [loop]
    | succ k ih =>
      change (step k (loop k)).2 = t (step k (loop k)).1 ∧
        ∀ j < k + 1, ∀ w, (enumList n)[j]? = some w → t w ≤ (step k (loop k)).2
      cases hGet : (enumList n)[k]? with
      | none =>
        simp only [step, hGet]
        refine ⟨?_, ?_⟩
        · exact ih.1
        · intro j hj w hjw
          have hj' : j < k ∨ j = k := by omega
          rcases hj' with hj' | rfl
          · exact ih.2 j hj' w hjw
          · rw [hGet] at hjw
            cases hjw
      | some w =>
        by_cases hlt : (loop k).2 < t w
        · refine ⟨?_, ?_⟩
          · simp only [step, hGet, ite_eq_left hlt]
          · intro j hj w' hjw'
            have hj' : j < k ∨ j = k := by omega
            rcases hj' with hj' | rfl
            · simpa only [step, hGet, ite_eq_left hlt] using
                (ih.2 j hj' w' hjw').trans (Nat.le_of_lt hlt)
            · have hw' : w' = w := (Option.some.inj (hGet.symm.trans hjw')).symm
              simpa only [step, hGet, ite_eq_left hlt, hw'] using (le_rfl : t w ≤ t w)
        · refine ⟨?_, ?_⟩
          · simpa only [step, hGet, ite_eq_right hlt] using ih.1
          · intro j hj w' hjw'
            have hj' : j < k ∨ j = k := by omega
            rcases hj' with hj' | rfl
            · simpa only [step, hGet, ite_eq_right hlt] using ih.2 j hj' w' hjw'
            · have hw' : w' = w := (Option.some.inj (hGet.symm.trans hjw')).symm
              rw [hw']
              simpa only [step, hGet, ite_eq_right hlt] using (Nat.le_of_not_gt hlt)
  have hxmem : x ∈ enumList n := mem_enumList.mpr hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxmem
  have hi_lt : i < (enumList n).length := (List.getElem?_eq_some_iff.mp hi).1
  change t x ≤ t (loop (enumList n).length).1
  calc
    t x ≤ (loop (enumList n).length).2 := (inv _).2 i hi_lt x hi
    _ = t (loop (enumList n).length).1 := (inv _).1

set_option maxHeartbeats 1600000 in
-- The final computation equality expands nested primitive-recursive definitions.
/-- The worst-case input of each length is computable from the length when `t` is computable. -/
theorem computable_argmaxOfLength {t : List Bool → ℕ} (ht : Computable t) :
    Computable (argmaxOfLength t) := by
  have hrep : Computable (fun n : ℕ => List.replicate n false) :=
    (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).to_comp.of_eq
      fun n => by simp
  have hpow : Computable (fun n : ℕ => 2 ^ n) :=
    (Primrec.list_length.comp primrec_enumList).to_comp.of_eq
      fun n => length_enumList n
  have hbase : Computable (fun n : ℕ =>
      (List.replicate n false, t (List.replicate n false))) :=
    hrep.pair (ht.comp hrep)
  have hget : Computable
      (fun p : ℕ × ℕ × (List Bool × ℕ) => (enumList p.1)[p.2.1]?) :=
    (Primrec.list_getElem?.comp (primrec_enumList.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).to_comp
  have hcmp : Computable (fun p : ℕ × List Bool => decide (p.1 < t p.2)) :=
    (PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd).decide.to_comp.comp
      (Computable.fst.pair (ht.comp Computable.snd))
  have hchoose : Computable₂ (fun (acc : List Bool × ℕ) (w : List Bool) =>
      cond (decide (acc.2 < t w)) (w, t w) acc) :=
    Computable.to₂ <| Computable.cond
      (hcmp.comp
        ((Computable.snd.comp Computable.fst).pair Computable.snd))
      (Computable.snd.pair (ht.comp Computable.snd))
      Computable.fst
  have hsome : Computable₂ (fun (p : ℕ × ℕ × (List Bool × ℕ)) (w : List Bool) =>
      cond (decide (p.2.2.2 < t w)) (w, t w) p.2.2) :=
    Computable.to₂ <| hchoose.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hstep : Computable₂ (fun (n : ℕ) (p : ℕ × (List Bool × ℕ)) =>
      match (enumList n)[p.1]? with
      | none => p.2
      | some w => if p.2.2 < t w then (w, t w) else p.2) := by
    apply Computable₂.mk
    exact (Computable.option_casesOn hget
      (Computable.snd.comp Computable.snd) hsome).of_eq fun q => by
        cases h : (enumList q.1)[q.2.1]? with
        | none => rfl
        | some w => simp
  exact (Computable.fst.comp (Computable.nat_rec hpow hbase hstep)).of_eq fun n => by
    unfold argmaxOfLength
    rw [← length_enumList n]
    apply congrArg Prod.fst
    exact congrArg
      (fun step : ℕ → (List Bool × ℕ) → List Bool × ℕ =>
        Nat.rec (motive := fun _ => List Bool × ℕ)
          (List.replicate n false, t (List.replicate n false)) step
          ((enumList n).length)) (by
        funext i acc
        cases h : (enumList n)[i]? with
        | none => rfl
        | some w => by_cases hlt : acc.2 < t w <;> simp [hlt])

end Cslib.BitString

namespace Cslib.Complexity

/-! ### The theorem of Li and Vitányi for computable costs -/

/-- Li–Vitányi: for a computable cost `t`, the cost of every input is at most a constant times the
expected cost under the universal ensemble at its length. -/
theorem exists_le_two_pow_mul_expectation_universal {t : List Bool → ℕ} (ht : Computable t) :
    ∃ c : ℕ, ∀ x : List Bool,
      (t x : ℝ≥0∞) ≤ 2 ^ c * ∑' y, Ensemble.universal.dist x.length y * t y := by
  let F : ℕ → List Bool := Cslib.BitString.argmaxOfLength t
  have hF : Computable F := Cslib.BitString.computable_argmaxOfLength ht
  have hlen : ∀ n, (F n).length = n := Cslib.BitString.length_argmaxOfLength t
  obtain ⟨c, hc⟩ := Ensemble.exists_two_pow_inv_le_universal_dist hF hlen
  let a : ℝ≥0∞ := (2 : ℝ≥0∞) ^ c
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact pow_ne_zero _ (by norm_num)
  have hatop : a ≠ ⊤ := by
    dsimp [a]
    exact ENNReal.pow_ne_top (by norm_num)
  refine ⟨c, fun x => ?_⟩
  let n := x.length
  have hmax : (t x : ℝ≥0∞) ≤ (t (F n) : ℝ≥0∞) :=
    Nat.cast_le.mpr (Cslib.BitString.le_argmaxOfLength t rfl)
  have hterm : (t (F n) : ℝ≥0∞) ≤
      a * (Ensemble.universal.dist n (F n) * (t (F n) : ℝ≥0∞)) := by
    calc
      (t (F n) : ℝ≥0∞) = (a * a⁻¹) * (t (F n) : ℝ≥0∞) := by
        rw [ENNReal.mul_inv_cancel ha0 hatop, one_mul]
      _ = a * (a⁻¹ * (t (F n) : ℝ≥0∞)) := by rw [mul_assoc]
      _ ≤ a * (Ensemble.universal.dist n (F n) * (t (F n) : ℝ≥0∞)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hc n) (by positivity)) (by positivity)
  calc
    (t x : ℝ≥0∞) ≤ (t (F n) : ℝ≥0∞) := hmax
    _ ≤ a * (Ensemble.universal.dist n (F n) * (t (F n) : ℝ≥0∞)) := hterm
    _ ≤ a * ∑' y, Ensemble.universal.dist n y * (t y : ℝ≥0∞) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_tsum (fun y => Ensemble.universal.dist n y * (t y : ℝ≥0∞)) (F n)

/-- Li–Vitányi for `universalK`: for a computable cost `t`, the cost of every input is at most a
constant times the expected cost under `universalK` at its length. -/
theorem exists_le_two_pow_mul_expectation_universalK {t : List Bool → ℕ} (ht : Computable t) :
    ∃ c : ℕ, ∀ x : List Bool,
      (t x : ℝ≥0∞) ≤ 2 ^ c * ∑' y, Ensemble.universalK.dist x.length y * t y := by
  let F := Cslib.BitString.argmaxOfLength t
  have hF : Computable F := Cslib.BitString.computable_argmaxOfLength ht
  have hlen : ∀ n, (F n).length = n := Cslib.BitString.length_argmaxOfLength t
  obtain ⟨c, hc⟩ := Ensemble.exists_two_pow_inv_le_universalK_dist hF hlen
  refine ⟨c, fun x => ?_⟩
  have hmax : t x ≤ t (F x.length) := Cslib.BitString.le_argmaxOfLength t rfl
  have hpow0 : (2 : ℝ≥0∞) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpowtop : (2 : ℝ≥0∞) ^ c ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  calc
    (t x : ℝ≥0∞) ≤ (t (F x.length) : ℝ≥0∞) := Nat.cast_le.mpr hmax
    _ = ((2 : ℝ≥0∞) ^ c * ((2 : ℝ≥0∞) ^ c)⁻¹) * t (F x.length) := by
      rw [ENNReal.mul_inv_cancel hpow0 hpowtop, one_mul]
    _ = (2 : ℝ≥0∞) ^ c * (((2 : ℝ≥0∞) ^ c)⁻¹ * t (F x.length)) := by
      rw [mul_assoc]
    _ ≤ (2 : ℝ≥0∞) ^ c *
        (Ensemble.universalK.dist x.length (F x.length) * t (F x.length)) :=
      by gcongr; exact hc x.length
    _ ≤ (2 : ℝ≥0∞) ^ c *
        ∑' y, Ensemble.universalK.dist x.length y * t y :=
      by
        gcongr
        exact le_tsum
          (fun y => Ensemble.universalK.dist x.length y * (t y : ℝ≥0∞))
          (F x.length)

/-- Under any ensemble, the expected cost at length `n` is at most the worst-case cost over the
words of length `n`. -/
theorem expectation_le_sup_wordsOfLength (D : Ensemble) (t : List Bool → ℕ) (n : ℕ) :
    (∑' y, D.dist n y * (t y : ℝ≥0∞)) ≤ ((Cslib.BitString.wordsOfLength n).sup t : ℕ) := by
  classical
  let M : ℕ := (Cslib.BitString.wordsOfLength n).sup t
  have hbound (y : List Bool) :
      D.dist n y * (t y : ℝ≥0∞) ≤ D.dist n y * (M : ℝ≥0∞) := by
    by_cases hy : y.length = n
    · have hmem : y ∈ Cslib.BitString.wordsOfLength n :=
        Cslib.BitString.mem_wordsOfLength.mpr hy
      have ht : t y ≤ M := Finset.le_sup hmem
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)
    · have hzero : D.dist n y = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).2
        intro hmem
        exact hy (D.length_eq n y hmem)
      simp [hzero]
  calc
    (∑' y, D.dist n y * (t y : ℝ≥0∞)) ≤
        ∑' y, D.dist n y * (M : ℝ≥0∞) := tsum_le_tsum hbound
    _ = (∑' y, D.dist n y) * (M : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ = (M : ℝ≥0∞) := by rw [(D.dist n).tsum_coe, one_mul]

end Cslib.Complexity

namespace Turing.MultiTapeTM

/-! ### Running time of an everywhere-halting machine -/

/-- The running time of a machine that halts on every input: the least number of steps after
which the run on `x` has halted. -/
noncomputable def haltingTime {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) (htm : ∀ x, tm.Halts x) (x : List Symbol) : ℕ := by
  classical exact Nat.find (htm x)

/-- The run on `x` has halted after `haltingTime` steps. -/
theorem runFrom_haltingTime_halted {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) (htm : ∀ x, tm.Halts x) (x : List Symbol) :
    (tm.runFrom (tm.initCfg x) (tm.haltingTime htm x)).Halted := by
  classical exact Nat.find_spec (htm x)

/-- The running time is at most every number of steps after which the run has halted. -/
theorem haltingTime_le_of_halted {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) (htm : ∀ x, tm.Halts x) {x : List Symbol} {t : ℕ}
    (ht : (tm.runFrom (tm.initCfg x) t).Halted) :
    tm.haltingTime htm x ≤ t := by
  classical exact Nat.find_min' (htm x) ht

/-- The running time of an everywhere-halting binary machine with finitely many states is a
computable function of the input. -/
theorem computable_haltingTime {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) (htm : ∀ x, tm.Halts x) :
    Computable (tm.haltingTime htm) := by
  classical
  have hp : Partrec (fun x : List Bool =>
      Nat.rfind fun t => Part.some (tm.runFor x t).isSome) :=
    Partrec.rfind
      ((Primrec.option_isSome.comp₂ tm.primrec_runFor).to_comp.partrec₂)
  apply hp.of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  constructor
  · have hh := tm.runFrom_haltingTime_halted htm x
    have hsome : (tm.runFor x (tm.haltingTime htm x)).isSome = true := by
      change (if (tm.runFrom (tm.initCfg x) (tm.haltingTime htm x)).Halted then
        some (tm.runFrom (tm.initCfg x) (tm.haltingTime htm x)).output else none).isSome = true
      rw [ite_eq_left hh]
      rfl
    exact Part.mem_some_iff.mpr hsome.symm
  · intro m hm
    have hnot : ¬ (tm.runFrom (tm.initCfg x) m).Halted := by
      intro hhalt
      have hle := tm.haltingTime_le_of_halted htm hhalt
      omega
    have hnone : (tm.runFor x m).isSome = false := by
      change (if (tm.runFrom (tm.initCfg x) m).Halted then
        some (tm.runFrom (tm.initCfg x) m).output else none).isSome = false
      rw [ite_eq_right hnot]
      rfl
    exact Part.mem_some_iff.mpr hnone.symm

end Turing.MultiTapeTM

namespace Cslib.Complexity

/-! ### The theorem of Li and Vitányi for machines -/

/-- Li–Vitányi: the running time of an everywhere-halting machine on every input is at most a
constant times its expected running time under the universal ensemble at that length. -/
theorem exists_haltingTime_le_two_pow_mul_expectation_universal
    {k : ℕ} {State : Type} [Finite State]
    (tm : Turing.MultiTapeTM k Bool State) (htm : ∀ x, tm.Halts x) :
    ∃ c : ℕ, ∀ x : List Bool,
      (tm.haltingTime htm x : ℝ≥0∞) ≤
        2 ^ c * ∑' y, Cslib.Complexity.Ensemble.universal.dist x.length y *
          tm.haltingTime htm y :=
  exists_le_two_pow_mul_expectation_universal (tm.computable_haltingTime htm)

/-- Li–Vitányi for `universalK`: the running time of an everywhere-halting machine on every input
is at most a constant times its expected running time under `universalK` at that length. -/
theorem exists_haltingTime_le_two_pow_mul_expectation_universalK
    {k : ℕ} {State : Type} [Finite State]
    (tm : Turing.MultiTapeTM k Bool State) (htm : ∀ x, tm.Halts x) :
    ∃ c : ℕ, ∀ x : List Bool,
      (tm.haltingTime htm x : ℝ≥0∞) ≤
        2 ^ c * ∑' y, Cslib.Complexity.Ensemble.universalK.dist x.length y *
          tm.haltingTime htm y :=
  exists_le_two_pow_mul_expectation_universalK (tm.computable_haltingTime htm)

/-- A language decided by a machine whose expected running time under the universal ensemble is
polynomially bounded is in `P` (Li–Vitányi, Corollary 3). -/
theorem mem_P_of_haltingTime_expectation_universal_le_poly
    {k : ℕ} {State : Type} [Finite State] {L : Set (List Bool)}
    (tm : Turing.MultiTapeTM k Bool State)
    (hdec : ∀ x, tm.Computes x
      (Turing.MultiTapeTM.encBool (Turing.MultiTapeTM.indicator L x)))
    {q : ℕ → ℕ} (hq : Cslib.PolynomiallyBounded q)
    (havg : ∀ n : ℕ,
      (∑' y, Ensemble.universal.dist n y *
        (tm.haltingTime (fun x => (hdec x).halts) y : ℝ≥0∞)) ≤ q n) :
    L ∈ P Turing.MultiTapeTM.encBits := by
  let htm : ∀ x, tm.Halts x := fun x => (hdec x).halts
  obtain ⟨c, hc⟩ :=
    exists_haltingTime_le_two_pow_mul_expectation_universal tm htm
  obtain ⟨C, d, hq'⟩ := Cslib.polynomiallyBounded_iff_le.mp hq
  let t : ℕ → ℕ := fun n => 2 ^ c * q n
  have ht : Cslib.PolynomiallyBounded t := by
    apply Cslib.polynomiallyBounded_iff_le.mpr
    refine ⟨2 ^ c * C, d, ?_⟩
    intro n
    dsimp [t]
    calc
      2 ^ c * q n ≤ 2 ^ c * (C * (n + 1) ^ d) :=
        Nat.mul_le_mul_left (2 ^ c) (hq' n)
      _ = (2 ^ c * C) * (n + 1) ^ d := by rw [Nat.mul_assoc]
  have htime_bound (x : List Bool) :
      (tm.haltingTime htm x : ℝ≥0∞) ≤ (t x.length : ℝ≥0∞) := by
    calc
      (tm.haltingTime htm x : ℝ≥0∞) ≤
          (2 : ℝ≥0∞) ^ c *
            ∑' y, Ensemble.universal.dist x.length y *
              (tm.haltingTime htm y : ℝ≥0∞) := hc x
      _ ≤ (2 : ℝ≥0∞) ^ c * (q x.length : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left (havg x.length) (by positivity)
      _ = (t x.length : ℝ≥0∞) := by simp [t, Nat.cast_mul]
  have hut (x : List Bool) : tm.haltingTime htm x ≤ t x.length := by
    exact_mod_cast htime_bound x
  let s : List Bool → ℕ := fun x =>
    (Turing.MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x)
      (tm.haltingTime htm x)).space
  have hmachine :
      tm.ComputesFunInTimeAndSpace Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool
        (Turing.MultiTapeTM.indicator L)
        (fun x => t (Turing.MultiTapeTM.encBits x).length) s := by
    intro x
    change tm.ComputesInTimeAndSpace x
      (Turing.MultiTapeTM.encBool (Turing.MultiTapeTM.indicator L x))
      (t x.length) (s x)
    have hu := tm.runFrom_haltingTime_halted htm x
    refine ⟨hdec x, (tm.runsInTime_of_halted hu).mono ?_, ?_⟩
    · simpa using hut x
    · exact tm.runsInSpace_of_halted hu le_rfl
  have hdecision :
      Turing.MultiTapeTM.DecidableInTimeAndSpace L Turing.MultiTapeTM.encBits
        (fun x => t (Turing.MultiTapeTM.encBits x).length) s := by
    change Turing.MultiTapeTM.ComputableInTimeAndSpace
      (Turing.MultiTapeTM.indicator L) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool
      (fun x => t (Turing.MultiTapeTM.encBits x).length) s
    exact ⟨k, State, inferInstance, tm, hmachine⟩
  exact mem_P_of_decidableInTimeAndSpace ht hdecision

/-- A language decided by a machine whose expected running time under `universalK` is polynomially
bounded is in `P`. -/
theorem mem_P_of_haltingTime_expectation_universalK_le_poly
    {k : ℕ} {State : Type} [Finite State] {L : Set (List Bool)}
    (tm : Turing.MultiTapeTM k Bool State)
    (hdec : ∀ x, tm.Computes x
      (Turing.MultiTapeTM.encBool (Turing.MultiTapeTM.indicator L x)))
    {q : ℕ → ℕ} (hq : Cslib.PolynomiallyBounded q)
    (havg : ∀ n : ℕ,
      (∑' y, Ensemble.universalK.dist n y *
        (tm.haltingTime (fun x => (hdec x).halts) y : ℝ≥0∞)) ≤ q n) :
    L ∈ P Turing.MultiTapeTM.encBits := by
  let htm : ∀ x, tm.Halts x := fun x => (hdec x).halts
  obtain ⟨c, hc⟩ :=
    exists_haltingTime_le_two_pow_mul_expectation_universalK tm htm
  let t : ℕ → ℕ := fun n => 2 ^ c * q n
  have ht : Cslib.PolynomiallyBounded t := by
    apply (Cslib.polynomiallyBounded_iff_le).2
    obtain ⟨C, d, hq'⟩ := (Cslib.polynomiallyBounded_iff_le).1 hq
    refine ⟨2 ^ c * C, d, ?_⟩
    intro n
    dsimp [t]
    calc
      2 ^ c * q n ≤ 2 ^ c * (C * (n + 1) ^ d) := Nat.mul_le_mul_left _ (hq' n)
      _ = (2 ^ c * C) * (n + 1) ^ d := by rw [Nat.mul_assoc]
  have htime_bound : ∀ x : List Bool,
      tm.haltingTime htm x ≤ t x.length := by
    intro x
    have hcast : (tm.haltingTime htm x : ℝ≥0∞) ≤ (t x.length : ℝ≥0∞) := by
      calc
        (tm.haltingTime htm x : ℝ≥0∞) ≤
            (2 : ℝ≥0∞) ^ c *
              ∑' y, Ensemble.universalK.dist x.length y * (tm.haltingTime htm y : ℝ≥0∞) :=
          hc x
        _ ≤ (2 : ℝ≥0∞) ^ c * q x.length :=
          mul_le_mul_of_nonneg_left (havg x.length) (by positivity)
        _ = (t x.length : ℝ≥0∞) := by
          simp only [t, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast hcast
  let s : List Bool → ℕ := fun x =>
    (Turing.MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x)
      (tm.haltingTime htm x)).space
  have hsys : Turing.MultiTapeTM.DecidableInTimeAndSpace L Turing.MultiTapeTM.encBits
      (fun x => t (Turing.MultiTapeTM.encBits x).length) s := by
    change Turing.MultiTapeTM.ComputableInTimeAndSpace (Turing.MultiTapeTM.indicator L)
      Turing.MultiTapeTM.encBits ⟨fun b => [b], by intro a b h; simpa using h⟩
      (fun x => t (Turing.MultiTapeTM.encBits x).length) s
    refine ⟨k, State, inferInstance, tm, ?_⟩
    intro x
    have hhalt := tm.runFrom_haltingTime_halted htm x
    refine ⟨hdec x, ?_, ?_⟩
    · exact (tm.runsInTime_of_halted hhalt).mono (by simpa [t] using htime_bound x)
    · simpa [s] using tm.runsInSpace_of_halted hhalt le_rfl
  exact Cslib.Complexity.mem_P_of_decidableInTimeAndSpace ht hsys

end Cslib.Complexity
