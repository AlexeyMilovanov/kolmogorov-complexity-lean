/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.AvgBPPDefs
public import KolmogorovFrontier.AvgBPP.LiVitanyi
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import KolmogorovFrontier.AvgBPP.Classes
import KolmogorovFrontier.ProbKolmogorov.Basic
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Foundations.Data.BitString.Primrec

/-!
# Theorem 16 of Bogdanov and Trevisan

For a decidable language `L`, if `L` paired with the universal ensemble has a polynomial-time
heuristic algorithm whose error tends to zero, then `L ∈ P`. The first input of each length on which
the algorithm errs is a computable sequence, so by the malign lower bound it has probability at
least `2 ^ (-c)`; once the error drops below `2 ^ (-c)` the algorithm makes no errors at all, and
the finitely many short inputs are patched. The same argument, with an exhaustive count of the
erring coin strings, shows that `HeurBPP` and `AvgBPP` under the universal ensembles collapse to
`BPP`. Decidability cannot be dropped: a sparse language of incompressible strings is undecidable
but is decided heuristically by the constant algorithm `false` with error `1/n³`.

## Main definitions

* `Cslib.BitString.firstOfLength`: the first word of a given length satisfying a predicate.

## Main results

* `Cslib.Complexity.mem_P_of_mem_HeurDeltaP_universal`: the deterministic collapse for every
  error tending to zero.
* `Cslib.Complexity.mem_P_of_mem_HeurDeltaP_universalK`: Theorem 16 of Bogdanov and Trevisan.
* `Cslib.Complexity.exists_not_isDecidable_and_mem_HeurDeltaP_universalK`: decidability is needed.
* `Cslib.Complexity.mem_BPP_of_mem_HeurDeltaBPP_universal`,
  `Cslib.Complexity.mem_BPP_of_mem_HeurBPP_universal`: the randomized collapse.

## References

* A. Bogdanov, L. Trevisan, *Average-case complexity*, Found. Trends TCS 2(1), 2006,
  Theorem 16.
* M. Li, P. Vitányi, *Average case complexity under the universal distribution equals worst-case
  complexity*, IPL 42(3):145–149, 1992.
-/

@[expose] public section

open scoped ENNReal
open Turing.MultiTapeTM

namespace Cslib.BitString

/-! ### A computable first witness -/

/-- The first word of length `n`, in the order of `enumList n`, satisfying `p`; the all-`false`
word of length `n` if there is none. -/
def firstOfLength (p : List Bool → Bool) (n : ℕ) : List Bool :=
  (Nat.rec (motive := fun _ => Option (List Bool))
    none
    (fun i acc =>
      match acc with
      | some w => some w
      | none =>
        match (enumList n)[i]? with
        | some w => if p w then some w else none
        | none => none)
    (enumList n).length).getD (List.replicate n false)

/-- The first witness of length `n` has length `n`. -/
theorem length_firstOfLength (p : List Bool → Bool) (n : ℕ) :
    (firstOfLength p n).length = n := by
  let step : ℕ → Option (List Bool) → Option (List Bool) := fun i acc =>
    match acc with
    | some w => some w
    | none =>
      match (enumList n)[i]? with
      | some w => if p w then some w else none
      | none => none
  let scan : ℕ → Option (List Bool) := Nat.rec none step
  have hscan : ∀ k w, scan k = some w → w.length = n := by
    intro k
    induction k with
    | zero => simp [scan]
    | succ k ih =>
      intro w hw
      have hs : scan (Nat.succ k) = step k (scan k) := rfl
      rw [hs] at hw
      cases hprev : scan k with
      | some v =>
        have hEq : v = w := Option.some.inj (by
          simpa only [step, hprev] using hw)
        subst w
        exact ih v hprev
      | none =>
        cases hget : (enumList n)[k]? with
        | none => simp [step, hprev, hget] at hw
        | some v =>
          by_cases hp : p v = true
          · have hEq : v = w := Option.some.inj (by
              simpa only [step, hprev, hget, hp, ite_true] using hw)
            subst w
            exact length_of_mem_enumList (List.mem_of_getElem? hget)
          · simp [step, hprev, hget, hp] at hw
  change ((scan (enumList n).length).getD (List.replicate n false)).length = n
  cases hfinal : scan (enumList n).length with
  | none => simp
  | some w =>
    have hw := hscan (enumList n).length w hfinal
    simpa [hfinal] using hw

/-- If some word of length `n` satisfies `p`, then the first witness of length `n` satisfies `p`. -/
theorem firstOfLength_eq_true {p : List Bool → Bool} {n : ℕ}
    (h : ∃ x : List Bool, x.length = n ∧ p x = true) :
    p (firstOfLength p n) = true := by
  obtain ⟨x, hxlen, hpx⟩ := h
  let step : ℕ → Option (List Bool) → Option (List Bool) := fun i acc =>
    match acc with
    | some w => some w
    | none =>
      match (enumList n)[i]? with
      | some w => if p w then some w else none
      | none => none
  let loop : ℕ → Option (List Bool) := Nat.rec none step
  have hinv (k : ℕ) :
      (∀ w, loop k = some w → p w = true) ∧
      (loop k = none → ∀ j < k, ∀ w, (enumList n)[j]? = some w → p w = false) := by
    induction k with
    | zero =>
      constructor
      · intro w hw
        simp [loop] at hw
      · intro hn j hj
        omega
    | succ k ih =>
      rcases ih with ⟨ihSome, ihNone⟩
      constructor
      · intro w hw
        change step k (loop k) = some w at hw
        cases hloop : loop k with
        | some w₀ =>
          have hEq : w₀ = w := Option.some.inj (by
            simpa only [step, hloop] using hw)
          subst w
          exact ihSome w₀ hloop
        | none =>
          cases hidx : (enumList n)[k]? with
          | none => simp [step, hloop, hidx] at hw
          | some z =>
            cases hp : p z with
            | false => simp [step, hloop, hidx, hp] at hw
            | true =>
              simp only [step, hloop, hidx, hp] at hw
              cases hw
              exact hp
      · intro hn j hj w hget
        change step k (loop k) = none at hn
        cases hloop : loop k with
        | some w₀ => simp [step, hloop] at hn
        | none =>
          cases hidx : (enumList n)[k]? with
          | none =>
            rcases (show j < k ∨ j = k by omega) with hj' | rfl
            · exact ihNone hloop j hj' w hget
            · simp [hidx] at hget
          | some z =>
            cases hp : p z with
            | true => simp [step, hloop, hidx, hp] at hn
            | false =>
              rcases (show j < k ∨ j = k by omega) with hj' | rfl
              · exact ihNone hloop j hj' w hget
              · have hwz : w = z := by simpa [hidx] using hget.symm
                simpa [hwz] using hp
  have hxmem : x ∈ enumList n := mem_enumList.mpr hxlen
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hxmem
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, _⟩
  have hfinal := hinv (enumList n).length
  cases hloop : loop (enumList n).length with
  | none =>
    have hpxfalse := hfinal.2 hloop i hi x hget
    rw [hpx] at hpxfalse
    cases hpxfalse
  | some w =>
    have hpw := hfinal.1 w hloop
    have hloop' : loop (enumList n).length = some w := by simpa using hloop
    change p ((loop (enumList n).length).getD (List.replicate n false)) = true
    rw [hloop']
    exact hpw

/-- The first witness of each length is computable from the length when `p` is computable. -/
theorem computable_firstOfLength {p : List Bool → Bool} (hp : Computable p) :
    Computable (firstOfLength p) := by
  have hlen : Computable (fun n : ℕ => (enumList n).length) :=
    (Primrec.list_length.comp primrec_enumList).to_comp
  have hdefault : Computable (fun n : ℕ => List.replicate n false) := by
    exact (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).to_comp.of_eq
      fun n => by simp
  let Q := ℕ × (ℕ × Option (List Bool))
  have hget : Computable (fun q : Q => (enumList q.1)[q.2.1]?) := by
    exact (Primrec.list_getElem?.to_comp).comp
      ((primrec_enumList.to_comp).comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have htestRaw : Computable (fun z : Q × List Bool =>
      if p z.2 = true then some z.2 else none) := by
    have hpred : Computable fun z : Q × List Bool => p z.2 :=
      hp.comp (Computable.snd : Computable (fun z : Q × List Bool => z.2))
    refine (Computable.cond hpred
      (Computable.option_some.comp
        (Computable.snd : Computable (fun z : Q × List Bool => z.2)))
      (Computable.const (none : Option (List Bool)))).of_eq ?_
    intro z
    cases p z.2 <;> rfl
  have htest : Computable₂
      (fun (_ : Q) (w : List Bool) => if p w then some w else none) := htestRaw.to₂
  let lookup (q : Q) : Option (List Bool) :=
      Option.casesOn (motive := fun _ : Option (List Bool) => Option (List Bool))
        ((enumList q.1)[q.2.1]?) (none : Option (List Bool))
        (fun w => if p w then some w else none)
  have hlookup : Computable lookup := by
    exact Computable.option_casesOn hget (Computable.const none) htest
  have hsome : Computable₂ (fun (_ : Q) (w : List Bool) => some w) := by
    exact (Computable.option_some.comp Computable.snd).to₂
  let step : ℕ → ℕ × Option (List Bool) → Option (List Bool) := fun n q =>
    match q.2 with
    | some w => some w
    | none => lookup (n, q)
  have hstepRaw : Computable (fun z : Q =>
      Option.casesOn (motive := fun _ : Option (List Bool) => Option (List Bool))
        z.2.2 (lookup z) (fun w => some w)) :=
    Computable.option_casesOn (Computable.snd.comp Computable.snd) hlookup hsome
  have hstep : Computable₂ step := by
    exact hstepRaw.of_eq fun z => by
      cases z with
      | mk n q => cases q with
        | mk i acc => cases acc <;> simp [step]
  have hloop : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => Option (List Bool)) none
        (fun i acc => match acc with
          | some w => some w
          | none => match (enumList n)[i]? with
            | some w => if p w then some w else none
            | none => none)
        (enumList n).length) := by
    exact (Computable.nat_rec hlen (Computable.const none) hstep).of_eq fun n => by
      congr 1
      funext i acc
      cases acc with
      | some w => simp [step]
      | none => cases h : (enumList n)[i]? <;> simp [step, lookup, h]
  exact Computable.option_getD hloop hdefault

/-- For a computable predicate `g`, the number of words of length `m` satisfying `g (a, ·)` is a
computable function of `(a, m)`. -/
theorem computable_countP_enumList {α : Type*} [Primcodable α]
    {g : α × List Bool → Bool} (hg : Computable g) :
    Computable (fun q : α × ℕ => (enumList q.2).countP (fun w => g (q.1, w))) := by
  have henum : Computable (fun q : ℕ × ℕ => enumList q.2) :=
    (primrec_enumList.comp Primrec.snd).to_comp
  let p : ℕ × ℕ → List Bool → Bool := fun q w =>
    Option.casesOn (Encodable.decode (α := α) q.1) false (fun a => g (a, w))
  have hpred : Computable₂ p := by
    apply Computable₂.mk
    have hdecode : Computable fun v : (ℕ × ℕ) × List Bool =>
        Encodable.decode (α := α) v.1.1 :=
      Computable.decode.comp (Computable.fst.comp Computable.fst)
    have hyes : Computable₂ (fun (v : (ℕ × ℕ) × List Bool) (a : α) => g (a, v.2)) := by
      apply Computable₂.mk
      exact hg.comp (Computable.pair Computable.snd
        (Computable.snd.comp Computable.fst))
    exact Computable.option_casesOn hdecode (Computable.const false) hyes
  have hcount : Computable fun q : ℕ × ℕ => (enumList q.2).countP (p q) :=
    Cslib.Kolmogorov.computable_list_countP henum hpred
  have hmap : Computable (fun q : α × ℕ => (Encodable.encode q.1, q.2)) :=
    Computable.pair (Computable.encode.comp Computable.fst) Computable.snd
  apply (hcount.comp hmap).of_eq
  intro q
  simp [p]

end Cslib.BitString

namespace Cslib.Complexity

/-! ### The deterministic collapse -/

/-- A decidable language that, paired with the universal ensemble, has a polynomial-time heuristic
algorithm with error tending to zero is in `P`. -/
theorem mem_P_of_mem_HeurDeltaP_universal {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    {δ : ℕ → ℝ≥0∞} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (h : (⟨L, Ensemble.universal⟩ : DistProblem) ∈ HeurDeltaP δ) :
    L ∈ P Turing.MultiTapeTM.encBits := by
  classical
  obtain ⟨A, hA⟩ := mem_HeurDeltaP.mp h
  have hAcomp : Computable A := hA.polyTime.isComputable.computable_bool Computable.id
  have hIcomp : Computable (Turing.MultiTapeTM.indicator L) :=
    (Turing.MultiTapeTM.isDecidable_iff_isComputable_indicator.mp hL).computable_bool
      Computable.id
  let err : List Bool → Bool := fun x => Bool.xor (A x) (Turing.MultiTapeTM.indicator L x)
  have herr : Computable err := by
    have hxor : Computable (fun q : Bool × Bool => Bool.xor q.1 q.2) :=
      (Primrec.dom_bool₂ Bool.xor).to_comp
    exact hxor.comp (Computable.pair hAcomp hIcomp)
  have herr_iff (x : List Bool) :
      err x = true ↔ ¬ (A x = true ↔ x ∈ L) := by
    by_cases hAx : A x = true <;> by_cases hx : x ∈ L <;>
      simp [err, hAx, hx, Turing.MultiTapeTM.indicator]
  let F : ℕ → List Bool := Cslib.BitString.firstOfLength err
  have hF : Computable F := Cslib.BitString.computable_firstOfLength herr
  have hFlen : ∀ n, (F n).length = n := Cslib.BitString.length_firstOfLength err
  obtain ⟨c, hc⟩ := Ensemble.exists_two_pow_inv_le_universal_dist hF hFlen
  have hpow_top : (2 : ℝ≥0∞) ^ c ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hinv_pos : 0 < ((2 : ℝ≥0∞) ^ c)⁻¹ := ENNReal.inv_pos.mpr hpow_top
  have hδsmall : ∀ᶠ n : ℕ in Filter.atTop,
      δ n < ((2 : ℝ≥0∞) ^ c)⁻¹ :=
    hδ.eventually (Iio_mem_nhds hinv_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hδsmall
  have hcorrect : ∀ x : List Bool, N ≤ x.length → (A x = true ↔ x ∈ L) := by
    intro x hxN
    by_contra hbad
    let n := x.length
    have herrx : err x = true := (herr_iff x).2 hbad
    have hFerror : err (F n) = true :=
      Cslib.BitString.firstOfLength_eq_true ⟨x, by simp [n], herrx⟩
    have hFbad : ¬ (A (F n) = true ↔ F n ∈ L) := (herr_iff (F n)).1 hFerror
    have hsingleton : ({F n} : Set (List Bool)) ⊆
        {y | ¬ (A y = true ↔ y ∈ L)} := by
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hFbad
    have hmass : (Ensemble.universal.dist n).toOuterMeasure {F n} ≤ δ n := by
      apply (PMF.toOuterMeasure_mono (Ensemble.universal.dist n) ?_).trans (hA.error_le n)
      intro y hy
      exact hsingleton hy.1
    have hlower : ((2 : ℝ≥0∞) ^ c)⁻¹ ≤ δ n := by
      calc
        ((2 : ℝ≥0∞) ^ c)⁻¹ ≤ Ensemble.universal.dist n (F n) := hc n
        _ = (Ensemble.universal.dist n).toOuterMeasure {F n} :=
          (PMF.toOuterMeasure_apply_singleton _ _).symm
        _ ≤ δ n := hmass
    have hstrict := hN n hxN
    exact (not_le_of_gt hstrict) hlower
  let LA : Set (List Bool) := {x | A x = true}
  have hLA : LA ∈ P Turing.MultiTapeTM.encBits :=
    mem_P.mpr ⟨A, hA.polyTime, fun _ => Iff.rfl⟩
  have hsub : symmDiff LA L ⊆
      ⋃ n ∈ (Finset.range N : Set ℕ),
        (Cslib.BitString.wordsOfLength n : Set (List Bool)) := by
    intro x hx
    have hbad : ¬ (A x = true ↔ x ∈ L) := by
      simp only [Set.mem_symmDiff, LA] at hx
      rcases hx with h | h
      · exact fun hcorr => h.2 (hcorr.mp h.1)
      · exact fun hcorr => h.2 (hcorr.mpr h.1)
    have hxlen : x.length < N := by
      by_contra hn
      exact hbad (hcorrect x (Nat.le_of_not_gt hn))
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
      Cslib.BitString.mem_wordsOfLength]
    exact ⟨x.length, hxlen, rfl⟩
  have hfiniteWords :
      (⋃ n ∈ (Finset.range N : Set ℕ),
        (Cslib.BitString.wordsOfLength n : Set (List Bool))).Finite := by
    exact (Finset.range N).finite_toSet.biUnion fun n _ =>
      (Cslib.BitString.wordsOfLength n).finite_toSet
  have hfinite : (symmDiff LA L).Finite := hfiniteWords.subset hsub
  exact closedUnderFiniteVariation_P Turing.MultiTapeTM.encBits hLA hfinite

/-- A decidable language that, paired with `universalK`, has a polynomial-time heuristic algorithm
with error tending to zero is in `P`. -/
theorem mem_P_of_mem_HeurDeltaP_universalK_of_tendsto {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    {δ : ℕ → ℝ≥0∞} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈ HeurDeltaP δ) :
    L ∈ P Turing.MultiTapeTM.encBits := by
  obtain ⟨c, hc⟩ := Ensemble.exists_universal_dist_le_mul_universalK_dist
  let C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ c
  have hCne : C ≠ ⊤ := by
    simp [C]
  have hdist (n : ℕ) (x : List Bool) :
      Ensemble.universal.dist n x ≤ C * Ensemble.universalK.dist n x := by
    simpa [C] using hc n x
  have hmeasure (n : ℕ) (S : Set (List Bool)) :
      (Ensemble.universal.dist n).toOuterMeasure S ≤
        C * (Ensemble.universalK.dist n).toOuterMeasure S := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    calc
      ∑' x, S.indicator (Ensemble.universal.dist n) x ≤
          ∑' x, C * S.indicator (Ensemble.universalK.dist n) x := by
        apply tsum_le_tsum
        intro x
        by_cases hx : x ∈ S
        · simpa only [Set.indicator_of_mem hx] using hdist n x
        · simp [Set.indicator_of_notMem hx]
      _ = C * ∑' x, S.indicator (Ensemble.universalK.dist n) x :=
        ENNReal.tsum_mul_left
  have hδ' :
      Filter.Tendsto (fun n => C * δ n) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul hδ (Or.inr hCne)
  obtain ⟨A, hA⟩ := h
  have h' : (⟨L, Ensemble.universal⟩ : DistProblem) ∈
      HeurDeltaP (fun n => C * δ n) := by
    refine ⟨A, hA.polyTime, ?_⟩
    intro n
    exact (hmeasure n {x | ¬(A x = true ↔ x ∈ L)}).trans <|
      mul_le_mul_of_nonneg_left (hA.error_le n) (by positivity)
  exact mem_P_of_mem_HeurDeltaP_universal hL hδ' h'

/-! ### Theorem 16 -/

/-- Theorem 16 of Bogdanov and Trevisan: a decidable language that, paired with `universalK`, has
a polynomial-time heuristic algorithm with error `1/n³` is in `P`. -/
theorem mem_P_of_mem_HeurDeltaP_universalK {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Cslib.Complexity.Ensemble.universalK⟩ : Cslib.Complexity.DistProblem) ∈
      Cslib.Complexity.HeurDeltaP (fun n => ((n : ℝ≥0∞) ^ 3)⁻¹)) :
    L ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ≥0∞) ^ 3)⁻¹) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp
        (Filter.tendsto_pow_atTop (α := ℕ) (by decide : 3 ≠ 0))
  exact mem_P_of_mem_HeurDeltaP_universalK_of_tendsto hL htend h

/-- There is an ensemble under which every decidable language with a polynomial-time heuristic
algorithm of error `1/n³` is in `P`. -/
theorem exists_ensemble_mem_P_of_mem_HeurDeltaP :
    ∃ D : Ensemble, ∀ L : Set (List Bool),
      Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits →
      (⟨L, D⟩ : DistProblem) ∈ HeurDeltaP (fun n => ((n : ℝ≥0∞) ^ 3)⁻¹) →
      L ∈ P Turing.MultiTapeTM.encBits :=
  ⟨Ensemble.universalK, fun _ hL h => mem_P_of_mem_HeurDeltaP_universalK hL h⟩

/-- A decidable language that, paired with the universal ensemble, is in `HeurP` is in `P`. -/
theorem mem_P_of_mem_HeurP_universal {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universal⟩ : DistProblem) ∈ HeurP) :
    L ∈ P Turing.MultiTapeTM.encBits := by
  have htend : Filter.Tendsto (fun n : ℕ => ((Polynomial.X.eval n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  exact mem_P_of_mem_HeurDeltaP_universal hL htend (HeurP_subset_HeurDeltaP Polynomial.X h)

/-- A decidable language that, paired with `universalK`, is in `HeurP` is in `P`. -/
theorem mem_P_of_mem_HeurP_universalK {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈ HeurP) :
    L ∈ P Turing.MultiTapeTM.encBits := by
  have htend : Filter.Tendsto (fun n : ℕ => ((Polynomial.X.eval n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  exact mem_P_of_mem_HeurDeltaP_universalK_of_tendsto hL htend
    (HeurP_subset_HeurDeltaP Polynomial.X h)

/-- A decidable language that, paired with the universal ensemble, is in `AvgP` is in `P`. -/
theorem mem_P_of_mem_AvgP_universal {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universal⟩ : DistProblem) ∈ AvgP) :
    L ∈ P Turing.MultiTapeTM.encBits :=
  mem_P_of_mem_HeurP_universal hL (AvgP_subset_HeurP h)

/-- A decidable language that, paired with `universalK`, is in `AvgP` is in `P`. -/
theorem mem_P_of_mem_AvgP_universalK {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈ AvgP) :
    L ∈ P Turing.MultiTapeTM.encBits :=
  mem_P_of_mem_HeurP_universalK hL (AvgP_subset_HeurP h)

/-! ### Decidability is necessary -/

/-- There is a sequence with one word of each length `n` whose prefix-free complexity is at
least `n`. -/
private theorem exists_length_eq_le_complexity_sequence :
    ∃ xStar : ℕ → List Bool,
      (∀ n, (xStar n).length = n) ∧
      (∀ n, n ≤ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity (xStar n)) := by
  let U := Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits
  let xStar := fun n : ℕ => Classical.choose (U.exists_length_eq_le_ecomplexity n)
  refine ⟨xStar, ?_, ?_⟩
  · intro n
    exact (Classical.choose_spec (U.exists_length_eq_le_ecomplexity n)).1
  · intro n
    have h := (Classical.choose_spec (U.exists_length_eq_le_ecomplexity n)).2
    change (n : ℕ∞) ≤ U.ecomplexity (xStar n) at h
    have h' : (n : ℕ∞) ≤ (U.complexity (xStar n) : ℕ∞) := by
      simpa only [U,
        Cslib.Kolmogorov.DescriptionMethod.natCast_complexity_universalPrefixBits] using h
    exact ENat.natCast_le_natCast.mp h'

/-- An incompressible selector has exponentially small `universalK` mass at all sufficiently
large lengths. -/
private theorem exists_dist_universalK_le_of_le_complexity
    (xStar : ℕ → List Bool)
    (hlen : ∀ n, (xStar n).length = n)
    (hcomplexity : ∀ n,
      n ≤ Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity (xStar n)) :
    ∃ C : ℕ, ∀ n, 4 * C ≤ n →
      Ensemble.universalK.dist n (xStar n) ≤ ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ := by
  let U := Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits
  let z : ℕ → List Bool := fun n => List.replicate n false
  let b : ℕ → List Bool := fun n =>
    [decide (2 ≤ n % 4), decide (n % 4 % 2 = 1)] ++ List.replicate (n / 4) false
  let g : List Bool → List Bool := fun x =>
    List.replicate (4 * (x.length - 2) + Cslib.BitString.binaryValue (x.take 2)) false
  have hg : Computable g := by
    have hbin : Primrec Cslib.BitString.binaryValue := by
      have hbool : Primrec fun v : Bool => v.toNat :=
        (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun v => by
          cases v <;> rfl
      have hstep : Primrec₂ fun (_ : List Bool) (a : ℕ × Bool) => 2 * a.1 + a.2.toNat := by
        exact Primrec₂.mk <| Primrec.nat_add.comp
          (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
          (hbool.comp (Primrec.snd.comp Primrec.snd))
      exact (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep).of_eq fun _ => rfl
    have hcode : Primrec fun x : List Bool =>
        4 * (x.length - 2) + Cslib.BitString.binaryValue (x.take 2) := by
      exact Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.id) (Primrec.const 2)))
        (hbin.comp (Primrec.list_take.comp (Primrec.const 2) Primrec.id))
    have hrep : Primrec fun k : ℕ => List.replicate k false := by
      exact (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun _ => by
        simp
    exact (hrep.comp hcode).to_comp
  obtain ⟨c₁, hc₁⟩ :=
    Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_universalPrefixBits_le_selfDelimiting
  have hc₂_exists : ∃ c₂ : ℕ, ∀ y : List Bool,
      (U.map g).universalProb y ≤
        (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ U.complexity y := by
    let M := U.map g
    have hMpf : M.IsPrefixFree :=
      Cslib.Kolmogorov.DescriptionMethod.isPrefixFree_universalPrefixBits.map g
    obtain ⟨evalU, hevalU, hprodU⟩ :=
      Cslib.Kolmogorov.DescriptionMethod.isPartrec_universalPrefixBits
    let evalM : List Bool →. List Bool := fun p => (evalU p).map g
    have hevalM : Partrec evalM :=
      hevalU.map (hg.comp Computable.snd).to₂
    have hprodM : ∀ p y, M.Produces p y ↔ y ∈ evalM p := by
      intro p y
      change (U.map g).Produces p y ↔ y ∈ (evalU p).map g
      rw [Cslib.Kolmogorov.DescriptionMethod.map_produces_iff, Part.mem_map_iff]
      exact exists_congr fun x => and_congr (hprodU p x) Iff.rfl
    have hnonneg : ∀ y, 0 ≤ M.universalProb y := fun y =>
      Cslib.Kolmogorov.DescriptionMethod.universalProb_nonneg (M := M) y
    have hsummable : Summable M.universalProb := hMpf.summable_universalProb
    have hle : ∑' y, M.universalProb y ≤ 1 :=
      (hMpf.tsum_universalProb_eq_chaitinOmega).trans_le hMpf.chaitinOmega_le_one
    have hμ : Cslib.Kolmogorov.IsLowerSemicomputable M.universalProb :=
      Cslib.Kolmogorov.isLowerSemicomputable_universalProb_of_partrec_eval
        hMpf hevalM hprodM
    exact Cslib.Kolmogorov.exists_le_two_pow_mul_universalPrefixBits_of_isLowerSemicomputable
      hnonneg hsummable hle hμ
  obtain ⟨c₂, hc₂⟩ := hc₂_exists
  let C := 7 + c₁ + c₂
  refine ⟨C, fun n hn => ?_⟩
  let q := n / 4
  have hqC : C ≤ q := by
    dsimp [q]
    omega
  have hremval : 2 * (decide (2 ≤ n % 4)).toNat +
      (decide (n % 4 % 2 = 1)).toNat = n % 4 := by
    have hrem : n % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases r : n % 4 <;> norm_num [r]
  have hb_len : (b n).length = q + 2 := by
    simp [b, q]
  have hb_take : (b n).take 2 =
      [decide (2 ≤ n % 4), decide (n % 4 % 2 = 1)] := by
    simp [b]
  have hbcode : 4 * ((b n).length - 2) +
      Cslib.BitString.binaryValue ((b n).take 2) = n := by
    rw [hb_len, hb_take]
    have hnmod : 4 * q + n % 4 = n := by
      dsimp [q]
      omega
    simp only [Cslib.BitString.binaryValue, List.foldl_cons, List.foldl_nil]
    simp only [Nat.add_sub_cancel]
    omega
  have hgzero : g (b n) = z n := by
    simp only [g, z]
    rw [hbcode]
  have hk₁cast : (U.complexity (b n) : ℕ∞) ≤
      ((b n).length + 2 * (b n).length.size + 1 + c₁ : ℕ) := by
    simpa only [U, Cslib.Kolmogorov.DescriptionMethod.natCast_complexity_universalPrefixBits]
      using hc₁ (b n)
  have hk₁ : U.complexity (b n) ≤
      (b n).length + 2 * (b n).length.size + 1 + c₁ :=
    ENat.natCast_le_natCast.mp hk₁cast
  have hkbound : U.complexity (b n) ≤ 3 * q + 7 + c₁ := by
    rw [hb_len] at hk₁
    have hsize : (q + 2).size ≤ q + 2 :=
      Nat.size_le.mpr (Nat.lt_two_pow_self (n := q + 2))
    omega
  have hmapmass : U.universalProb (b n) ≤ (U.map g).universalProb (z n) := by
    let ι : {p : List Bool // U.Produces p (b n)} →
        {p : List Bool // (U.map g).Produces p (z n)} := fun p =>
      ⟨p.val, Cslib.Kolmogorov.DescriptionMethod.map_produces_iff.mpr
        ⟨b n, p.property, hgzero⟩⟩
    have hι : Function.Injective ι := by
      intro p q hpq
      exact Subtype.ext <| congrArg
        (fun p : {p : List Bool // (U.map g).Produces p (z n)} => p.val) hpq
    have hmapPF : (U.map g).IsPrefixFree :=
      Cslib.Kolmogorov.DescriptionMethod.isPrefixFree_universalPrefixBits.map g
    have hsumTgt : Summable
        (fun p : {p : List Bool // (U.map g).Produces p (z n)} =>
          (2 : ℝ)⁻¹ ^ p.val.length) :=
      hmapPF.summable_universalProb_program (z n)
    let hsumSrc := hsumTgt.comp_injective hι
    change (∑' p : {p : List Bool // U.Produces p (b n)},
      (2 : ℝ)⁻¹ ^ p.val.length) ≤
      ∑' p : {p : List Bool // (U.map g).Produces p (z n)},
        (2 : ℝ)⁻¹ ^ p.val.length
    exact hsumSrc.tsum_le_tsum_of_inj ι hι (fun _ _ => by positivity)
      (fun _ => le_rfl) hsumTgt
  have hrealmap : (2 : ℝ)⁻¹ ^ U.complexity (b n) ≤
      (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ U.complexity (z n) := by
    calc
      (2 : ℝ)⁻¹ ^ U.complexity (b n) ≤ U.universalProb (b n) :=
        Cslib.Kolmogorov.DescriptionMethod.two_inv_pow_complexity_universalPrefixBits_le _
      _ ≤ (U.map g).universalProb (z n) := hmapmass
      _ ≤ (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ U.complexity (z n) := hc₂ (z n)
  have hENNmap : ((2 : ℝ≥0∞) ^ U.complexity (b n))⁻¹ ≤
      (2 : ℝ≥0∞) ^ c₂ * ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ := by
    have h := ENNReal.ofReal_le_ofReal hrealmap
    simpa [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos,
      ENNReal.ofReal_ofNat, ENNReal.inv_pow] using h
  have hweightb : ((2 : ℝ≥0∞) ^ (3 * q + 7 + c₁))⁻¹ ≤
      ((2 : ℝ≥0∞) ^ U.complexity (b n))⁻¹ := by
    apply ENNReal.inv_le_inv.mpr
    exact pow_le_pow_right' (a := (2 : ℝ≥0∞)) (by norm_num) hkbound
  let d := 3 * q + 7 + c₁
  let a := (2 : ℝ≥0∞) ^ c₂
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact pow_ne_zero _ (by norm_num)
  have hatop : a ≠ ⊤ := by
    dsimp [a]
    exact ENNReal.pow_ne_top (by norm_num)
  have hscaled : a⁻¹ * ((2 : ℝ≥0∞) ^ d)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ := by
    calc
      a⁻¹ * ((2 : ℝ≥0∞) ^ d)⁻¹ ≤
          a⁻¹ * ((2 : ℝ≥0∞) ^ U.complexity (b n))⁻¹ :=
        mul_le_mul_of_nonneg_left hweightb (by positivity)
      _ ≤ a⁻¹ * (a * ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹) :=
        mul_le_mul_of_nonneg_left hENNmap (by positivity)
      _ = ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ := ENNReal.inv_mul_cancel_left ha0 hatop
  have hsumlower : ((2 : ℝ≥0∞) ^ (3 * q + C))⁻¹ ≤
      ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ := by
    have hd : d + c₂ = 3 * q + C := by
      simp [d, C]
      omega
    rw [← hd, pow_add]
    dsimp [a] at hscaled ⊢
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
      (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
    calc
      ((2 : ℝ≥0∞) ^ d)⁻¹ * ((2 : ℝ≥0∞) ^ c₂)⁻¹ =
          ((2 : ℝ≥0∞) ^ c₂)⁻¹ * ((2 : ℝ≥0∞) ^ d)⁻¹ := mul_comm _ _
      _ ≤ ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ := hscaled
  let Z : ℝ≥0∞ := ∑' y : List Bool,
    if y.length = n then ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0
  have hZterm : ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ ≤ Z := by
    calc
      ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ =
          (if (z n).length = n then
            ((2 : ℝ≥0∞) ^ U.complexity (z n))⁻¹ else 0) := by simp [z]
      _ ≤ Z := by
        dsimp [Z]
        exact le_tsum
          (f := fun y : List Bool =>
            if y.length = n then ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0) (z n)
  have hZlower : ((2 : ℝ≥0∞) ^ (3 * q + C))⁻¹ ≤ Z := hsumlower.trans hZterm
  let T : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (q - C))⁻¹
  let L : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (3 * q + C))⁻¹
  have hTL : T * L = ((2 : ℝ≥0∞) ^ (4 * q))⁻¹ := by
    have hexp : 4 * q = (q - C) + (3 * q + C) := by omega
    dsimp [T, L]
    calc
      ((2 : ℝ≥0∞) ^ (q - C))⁻¹ * ((2 : ℝ≥0∞) ^ (3 * q + C))⁻¹ =
          (((2 : ℝ≥0∞) ^ (q - C)) * ((2 : ℝ≥0∞) ^ (3 * q + C)))⁻¹ :=
        (ENNReal.mul_inv
          (Or.inl (pow_ne_zero _ (by norm_num)))
          (Or.inl (ENNReal.pow_ne_top (by norm_num)))).symm
      _ = ((2 : ℝ≥0∞) ^ ((q - C) + (3 * q + C)))⁻¹ :=
        congrArg (fun t : ℝ≥0∞ => t⁻¹)
          (pow_add (2 : ℝ≥0∞) (q - C) (3 * q + C)).symm
      _ = ((2 : ℝ≥0∞) ^ (4 * q))⁻¹ :=
        congrArg (fun k : ℕ => ((2 : ℝ≥0∞) ^ k)⁻¹) hexp.symm
  have hnum : ((2 : ℝ≥0∞) ^ U.complexity (xStar n))⁻¹ ≤
      ((2 : ℝ≥0∞) ^ (4 * q))⁻¹ := by
    have h4q : 4 * q ≤ n := by
      dsimp [q]
      omega
    have hK : 4 * q ≤ U.complexity (xStar n) := h4q.trans (hcomplexity n)
    apply ENNReal.inv_le_inv.mpr
    exact pow_le_pow_right' (a := (2 : ℝ≥0∞)) (by norm_num) hK
  have hratio : ((2 : ℝ≥0∞) ^ U.complexity (xStar n))⁻¹ / Z ≤ T := by
    apply ENNReal.div_le_of_le_mul
    calc
      ((2 : ℝ≥0∞) ^ U.complexity (xStar n))⁻¹ ≤ ((2 : ℝ≥0∞) ^ (4 * q))⁻¹ := hnum
      _ = T * L := hTL.symm
      _ ≤ T * Z := mul_le_mul_of_nonneg_left hZlower (by positivity)
  rw [Ensemble.universalK_dist_apply n (hlen n)]
  simpa [U, Z, T, L, q] using hratio

/-- The exponential mass estimate implies the inverse-cubic bound past a uniform cutoff. -/
private theorem dist_universalK_le_inv_cube_of_le_inv_two_pow
    {xStar : ℕ → List Bool} {C : ℕ}
    (hprob : ∀ n, 4 * C ≤ n →
      Ensemble.universalK.dist n (xStar n) ≤ ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹) :
    ∀ n, 8 * C + 256 ≤ n →
      Ensemble.universalK.dist n (xStar n) ≤ ((n : ℝ≥0∞) ^ 3)⁻¹ := by
  have hexp : ∀ j ≥ 32, 512 * (j + 1) ^ 3 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have hjpow2 : 32 * j ≤ j * j := Nat.mul_le_mul_right j hj
      have hjpos : 1 ≤ j := by omega
      have hjsq : j * j ≤ j * j * j := by
        calc
          j * j = 1 * (j * j) := by simp
          _ ≤ j * (j * j) := Nat.mul_le_mul_right (j * j) hjpos
          _ = j * j * j := by ring
      have hjcube : 7 * j ≤ j ^ 3 := by
        calc
          7 * j ≤ 32 * j := by omega
          _ ≤ j * j := hjpow2
          _ ≤ j ^ 3 := by nlinarith [hjsq]
      have hineq : 6 * j + 6 ≤ j ^ 3 := by omega
      have hpoly : (j + 2) ^ 3 ≤ 2 * (j + 1) ^ 3 := by
        calc
          (j + 2) ^ 3 = j ^ 3 + 6 * j ^ 2 + 12 * j + 8 := by ring
          _ ≤ 2 * (j ^ 3 + 3 * j ^ 2 + 3 * j + 1) := by nlinarith [hineq]
          _ = 2 * (j + 1) ^ 3 := by ring
      calc
        512 * (j + 2) ^ 3 ≤ 512 * (2 * (j + 1) ^ 3) := Nat.mul_le_mul_left _ hpoly
        _ = 2 * (512 * (j + 1) ^ 3) := by ring
        _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 1) := by rw [pow_succ]; ring
  intro n hn
  have h4C : 4 * C ≤ n := by omega
  let q := n / 4
  let j := q / 2
  have hq : 2 * C + 64 ≤ q := by dsimp [q]; omega
  have hj : 32 ≤ j := by dsimp [j]; omega
  have hqj : q + 1 ≤ 2 * (j + 1) := by dsimp [j]; omega
  have hjle : j ≤ q - C := by dsimp [j]; omega
  have hnlt : n < 4 * (q + 1) := by omega
  have hn3 : n ^ 3 ≤ 64 * (q + 1) ^ 3 := by
    calc
      n ^ 3 ≤ (4 * (q + 1)) ^ 3 := Nat.pow_le_pow_left hnlt.le 3
      _ = 64 * (q + 1) ^ 3 := by ring
  have hq3 : 64 * (q + 1) ^ 3 ≤ 512 * (j + 1) ^ 3 := by
    calc
      64 * (q + 1) ^ 3 ≤ 64 * (2 * (j + 1)) ^ 3 :=
        Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hqj 3)
      _ = 512 * (j + 1) ^ 3 := by ring
  have hnat : n ^ 3 ≤ 2 ^ (q - C) := by
    calc
      n ^ 3 ≤ 64 * (q + 1) ^ 3 := hn3
      _ ≤ 512 * (j + 1) ^ 3 := hq3
      _ ≤ 2 ^ j := hexp j hj
      _ ≤ 2 ^ (q - C) := Nat.pow_le_pow_right (by decide) hjle
  have hcast : (n : ℝ≥0∞) ^ 3 ≤ (2 : ℝ≥0∞) ^ (q - C) := by
    exact_mod_cast hnat
  have hinv : ((2 : ℝ≥0∞) ^ (q - C))⁻¹ ≤ ((n : ℝ≥0∞) ^ 3)⁻¹ :=
    ENNReal.inv_le_inv' hcast
  calc
    Ensemble.universalK.dist n (xStar n) ≤ ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ := hprob n h4C
    _ ≤ ((n : ℝ≥0∞) ^ 3)⁻¹ := by simpa [q] using hinv

/-- The constant algorithm `false` is a heuristic algorithm for a language supported on one
selected word per sufficiently large length, whenever that word's mass is below the error
bound. -/
private theorem mem_HeurDeltaP_sparse_of_dist_universalK_le
    {xStar : ℕ → List Bool} {N : ℕ} {δ : ℕ → ℝ≥0∞}
    (hprob : ∀ n, N ≤ n → Ensemble.universalK.dist n (xStar n) ≤ δ n) :
    (⟨{x : List Bool | N ≤ x.length ∧ x = xStar x.length}, Ensemble.universalK⟩ : DistProblem) ∈
      HeurDeltaP δ := by
  rw [mem_HeurDeltaP]
  refine ⟨fun _ => false, ?_⟩
  refine ⟨ComputableInPolyTime.const false, ?_⟩
  intro n
  let μ := Ensemble.universalK.dist n
  have hErr :
      {x : List Bool | ¬ ((false : Bool) = true ↔
        x ∈ {x : List Bool | N ≤ x.length ∧ x = xStar x.length})} =
        {x : List Bool | N ≤ x.length ∧ x = xStar x.length} := by
    ext x
    simp
  rw [hErr]
  by_cases hn : N ≤ n
  · have hsubset :
        ({x : List Bool | N ≤ x.length ∧ x = xStar x.length} ∩ μ.support) ⊆
          ({xStar n} : Set (List Bool)) := by
      rintro x ⟨⟨_, hx⟩, hsupp⟩
      have hxlen := (Ensemble.mem_support_universalK_dist n x).mp hsupp
      rw [hxlen] at hx
      exact Set.mem_singleton_iff.mpr hx
    calc
      μ.toOuterMeasure {x : List Bool | N ≤ x.length ∧ x = xStar x.length} =
          μ.toOuterMeasure
            ({x : List Bool | N ≤ x.length ∧ x = xStar x.length} ∩ μ.support) := by
              rw [PMF.toOuterMeasure_apply_inter_support]
      _ ≤ μ.toOuterMeasure {xStar n} := μ.toOuterMeasure.mono hsubset
      _ = μ (xStar n) := PMF.toOuterMeasure_apply_singleton μ (xStar n)
      _ ≤ δ n := hprob n hn
  · have hempty :
        ({x : List Bool | N ≤ x.length ∧ x = xStar x.length} ∩ μ.support) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨hxN, _⟩, hsupp⟩
      have hxlen := (Ensemble.mem_support_universalK_dist n x).mp hsupp
      omega
    calc
      μ.toOuterMeasure {x : List Bool | N ≤ x.length ∧ x = xStar x.length} =
          μ.toOuterMeasure
            ({x : List Bool | N ≤ x.length ∧ x = xStar x.length} ∩ μ.support) := by
              rw [PMF.toOuterMeasure_apply_inter_support]
      _ = 0 := by rw [hempty]; simp
      _ ≤ δ n := bot_le

/-- The sparse language formed from an incompressible selector is not decidable. -/
private theorem not_isDecidable_sparse_of_dist_universalK_le_inv_two_pow
    {xStar : ℕ → List Bool} {N C : ℕ}
    (hlen : ∀ n, (xStar n).length = n)
    (hprob : ∀ n, 4 * C ≤ n →
      Ensemble.universalK.dist n (xStar n) ≤ ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹) :
    ¬ Turing.MultiTapeTM.IsDecidable
      {x : List Bool | N ≤ x.length ∧ x = xStar x.length} Turing.MultiTapeTM.encBits := by
  intro hdec
  let L : Set (List Bool) := {x : List Bool | N ≤ x.length ∧ x = xStar x.length}
  have hcomp : Computable (Turing.MultiTapeTM.indicator L) :=
    (Turing.MultiTapeTM.isDecidable_iff_isComputable_indicator.mp hdec).computable_bool
      Computable.id
  let F := Cslib.BitString.firstOfLength (Turing.MultiTapeTM.indicator L)
  have hF : Computable F := Cslib.BitString.computable_firstOfLength hcomp
  have hFlen : ∀ n, (F n).length = n := Cslib.BitString.length_firstOfLength _
  obtain ⟨cF, hcF⟩ := Ensemble.exists_two_pow_inv_le_universalK_dist hF hFlen
  let n₀ := N + 4 * (C + cF + 1)
  have hnN : N ≤ n₀ := by dsimp [n₀]; omega
  have hnC : 4 * C ≤ n₀ := by dsimp [n₀]; omega
  have hxL : xStar n₀ ∈ L := by
    change N ≤ (xStar n₀).length ∧ xStar n₀ = xStar (xStar n₀).length
    rw [hlen n₀]
    exact ⟨hnN, rfl⟩
  have hindicator : Turing.MultiTapeTM.indicator L (xStar n₀) = true :=
    Turing.MultiTapeTM.indicator_eq_true_iff.mpr hxL
  have hFtrue : Turing.MultiTapeTM.indicator L (F n₀) = true :=
    Cslib.BitString.firstOfLength_eq_true ⟨xStar n₀, hlen n₀, hindicator⟩
  have hFL : F n₀ ∈ L := Turing.MultiTapeTM.indicator_eq_true_iff.mp hFtrue
  have hFstar : F n₀ = xStar n₀ := by
    change N ≤ (F n₀).length ∧ F n₀ = xStar (F n₀).length at hFL
    rw [hFlen n₀] at hFL
    exact hFL.2
  have hlow := hcF n₀
  have hupp := hprob n₀ hnC
  have hexp : cF < n₀ / 4 - C := by dsimp [n₀]; omega
  have hpowNat : 2 ^ cF < 2 ^ (n₀ / 4 - C) := Nat.pow_lt_pow_right (by decide) hexp
  have hpow : (2 : ℝ≥0∞) ^ cF < (2 : ℝ≥0∞) ^ (n₀ / 4 - C) := by
    exact_mod_cast hpowNat
  have hle : ((2 : ℝ≥0∞) ^ cF)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (n₀ / 4 - C))⁻¹ := by
    calc
      _ ≤ Ensemble.universalK.dist n₀ (F n₀) := hlow
      _ = Ensemble.universalK.dist n₀ (xStar n₀) := by rw [hFstar]
      _ ≤ _ := hupp
  have hpow' : (2 : ℝ≥0∞) ^ (n₀ / 4 - C) ≤ (2 : ℝ≥0∞) ^ cF :=
    ENNReal.inv_le_inv.mp hle
  exact (not_lt_of_ge hpow') hpow

/-- There is an undecidable language that, paired with `universalK`, has a polynomial-time
heuristic algorithm with error `1/n³`. -/
theorem exists_not_isDecidable_and_mem_HeurDeltaP_universalK :
    ∃ L : Set (List Bool), ¬ Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits ∧
      (⟨L, Ensemble.universalK⟩ : DistProblem) ∈
        HeurDeltaP (fun n => ((n : ℝ≥0∞) ^ 3)⁻¹) := by
  obtain ⟨xStar, hlen, hcomplexity⟩ := exists_length_eq_le_complexity_sequence
  obtain ⟨C, hprob⟩ :=
    exists_dist_universalK_le_of_le_complexity xStar hlen hcomplexity
  let N := 8 * C + 256
  have htail := dist_universalK_le_inv_cube_of_le_inv_two_pow hprob
  have hheur :=
    mem_HeurDeltaP_sparse_of_dist_universalK_le
      (fun n hn => htail n hn)
  have hundec :=
    not_isDecidable_sparse_of_dist_universalK_le_inv_two_pow
      (xStar := xStar) (N := N) (C := C) hlen hprob
  exact ⟨{x : List Bool | N ≤ x.length ∧ x = xStar x.length}, hundec, by
    simpa [N] using hheur⟩

/-- There is a sequence with one string of each length `n` whose prefix-free complexity is at
least `n`. -/
private theorem exists_length_eq_le_ecomplexity_sequence :
    ∃ x : ℕ → List Bool, ∀ n,
      (x n).length = n ∧
        (n : ℕ∞) ≤
          Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.ecomplexity (x n) := by
  let x : ℕ → List Bool := fun n =>
    Classical.choose
      (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.exists_length_eq_le_ecomplexity n)
  refine ⟨x, ?_⟩
  intro n
  exact Classical.choose_spec
    (Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.exists_length_eq_le_ecomplexity n)

/-! The denominator of `universalK_dist_apply` has a uniformly compressible word in every
length slice. This is the coding-theorem part of the exponential estimate. -/

/-- The length-`n` normalizing sum is bounded below, by describing the all-`false` word with a
program of length about `n / 4`. -/
private theorem exists_inv_two_pow_le_tsum_slice_complexity :
    ∃ C : ℕ, ∀ n : ℕ,
      ((2 : ℝ≥0∞) ^ (3 * (n / 4) + C))⁻¹ ≤
        ∑' y : List Bool,
          if y.length = n then
          ((2 : ℝ≥0∞) ^
            Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.complexity y)⁻¹
        else 0 := by
  classical
  let U := Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits
  have hmap (r : ℕ) :
      ∃ c : ℕ, ∀ z : List Bool,
        (U.map (fun y : List Bool => List.replicate (4 * y.length + r) false)).universalProb z ≤
          (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ U.complexity z := by
    let g : List Bool → List Bool := fun y => List.replicate (4 * y.length + r) false
    have hrep : Computable (fun k : ℕ => List.replicate k false) := by
      exact (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).to_comp.of_eq
        fun _ => by simp
    have hlen : Computable (fun y : List Bool => 4 * y.length + r) := by
      exact (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.list_length)
        (Computable.const r))
    have hg : Computable g := hrep.comp hlen
    simpa [U, g] using
      (Cslib.Kolmogorov.exists_universalProb_map_le hg).2
  obtain ⟨c₀, hc₀⟩ := hmap 0
  obtain ⟨c₁, hc₁⟩ := hmap 1
  obtain ⟨c₂, hc₂⟩ := hmap 2
  obtain ⟨c₃, hc₃⟩ := hmap 3
  let cMap := c₀ + c₁ + c₂ + c₃
  have hmapAll (r : ℕ) (hr : r < 4) (z : List Bool) :
      (U.map (fun y : List Bool => List.replicate (4 * y.length + r) false)).universalProb z ≤
        (2 : ℝ) ^ cMap * (2 : ℝ)⁻¹ ^ U.complexity z := by
    interval_cases r
    · have hpow : 2 ^ c₀ ≤ 2 ^ cMap := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        _ ≤ (2 : ℝ) ^ c₀ * (2 : ℝ)⁻¹ ^ U.complexity z := hc₀ z
        _ ≤ (2 : ℝ) ^ cMap * (2 : ℝ)⁻¹ ^ U.complexity z := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)
    · have hpow : 2 ^ c₁ ≤ 2 ^ cMap := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        _ ≤ (2 : ℝ) ^ c₁ * (2 : ℝ)⁻¹ ^ U.complexity z := hc₁ z
        _ ≤ (2 : ℝ) ^ cMap * (2 : ℝ)⁻¹ ^ U.complexity z := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)
    · have hpow : 2 ^ c₂ ≤ 2 ^ cMap := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        _ ≤ (2 : ℝ) ^ c₂ * (2 : ℝ)⁻¹ ^ U.complexity z := hc₂ z
        _ ≤ (2 : ℝ) ^ cMap * (2 : ℝ)⁻¹ ^ U.complexity z := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)
    · have hpow : 2 ^ c₃ ≤ 2 ^ cMap := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        _ ≤ (2 : ℝ) ^ c₃ * (2 : ℝ)⁻¹ ^ U.complexity z := hc₃ z
        _ ≤ (2 : ℝ) ^ cMap * (2 : ℝ)⁻¹ ^ U.complexity z := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)
  obtain ⟨cSelf, hcSelf⟩ :=
    Cslib.Kolmogorov.DescriptionMethod.exists_ecomplexity_universalPrefixBits_le_selfDelimiting
  let C := 1 + cSelf + cMap
  refine ⟨C, fun n => ?_⟩
  let q := n / 4
  let r := n % 4
  let w := List.replicate q false
  let z := List.replicate n false
  have hr : r < 4 := by dsimp [r]; exact Nat.mod_lt _ (by norm_num)
  have hwlen : w.length = q := by simp [w]
  have hsize : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have hcompNat : w.length + 2 * w.length.size + 1 + cSelf ≤ 3 * q + 1 + cSelf := by
    rw [hwlen]
    omega
  have hcompCast : (U.complexity w : ℕ∞) ≤ (3 * q + 1 + cSelf : ℕ∞) := by
    rw [Cslib.Kolmogorov.DescriptionMethod.natCast_complexity_universalPrefixBits]
    exact (hcSelf w).trans (by exact_mod_cast hcompNat)
  have hcomp : U.complexity w ≤ 3 * q + 1 + cSelf :=
    ENat.natCast_le_natCast.mp hcompCast
  have hchain : (2 : ℝ)⁻¹ ^ (3 * q + 1 + cSelf) ≤
      (2 : ℝ) ^ cMap * (2 : ℝ)⁻¹ ^ U.complexity z := by
    have hsource : (2 : ℝ)⁻¹ ^ (3 * q + 1 + cSelf) ≤
        (2 : ℝ)⁻¹ ^ U.complexity w :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hcomp
    have hsumMap : U.universalProb w ≤
        (U.map (fun y : List Bool => List.replicate (4 * y.length + r) false)).universalProb z := by
      have hmapw : List.replicate (4 * w.length + r) false = z := by
        have hlength : 4 * w.length + r = n := by
          rw [hwlen]
          dsimp [q, r]
          omega
        dsimp [z]
        exact congrArg (fun k => List.replicate k false) hlength
      calc
        U.universalProb w = ∑ y ∈ ({w} : Finset (List Bool)), U.universalProb y := by simp
        _ ≤ (U.map (fun y : List Bool =>
          List.replicate (4 * y.length + r) false)).universalProb z :=
          Cslib.Kolmogorov.DescriptionMethod.sum_universalProb_le_map
            Cslib.Kolmogorov.DescriptionMethod.isPrefixFree_universalPrefixBits
            (fun y : List Bool => List.replicate (4 * y.length + r) false) z {w}
            (by
              intro y hy
              simp only [Finset.mem_singleton] at hy
              subst y
              exact hmapw)
    have hsum : (2 : ℝ)⁻¹ ^ U.complexity w ≤ U.universalProb w :=
      Cslib.Kolmogorov.DescriptionMethod.two_inv_pow_complexity_universalPrefixBits_le w
    exact hsource.trans <| hsum.trans <| (hsumMap.trans <| hmapAll r hr z)
  have hdyadic {a b c : ℕ}
      (h : (2 : ℝ)⁻¹ ^ a ≤ (2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ b) : b ≤ a + c := by
    have hcancelB : (2 : ℝ)⁻¹ ^ b * (2 : ℝ) ^ b = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    have hmul := mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b)
    have h1 : (2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ c := by
      calc
        _ ≤ ((2 : ℝ) ^ c * (2 : ℝ)⁻¹ ^ b) * (2 : ℝ) ^ b := hmul
        _ = (2 : ℝ) ^ c := by rw [mul_assoc, hcancelB, mul_one]
    have hcancelA : (2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ a = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    have hmul' := mul_le_mul_of_nonneg_right h1
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a)
    have hpow : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (a + c) := by
      calc
        _ = ((2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ a) * (2 : ℝ) ^ b := by rw [hcancelA, one_mul]
        _ = ((2 : ℝ)⁻¹ ^ a * (2 : ℝ) ^ b) * (2 : ℝ) ^ a := by ring
        _ ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ a := hmul'
        _ = (2 : ℝ) ^ (a + c) := by rw [pow_add]; ring
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
  have hcompZ : U.complexity z ≤ 3 * q + 1 + cSelf + cMap := by
    have h := hdyadic hchain
    omega
  have hpowNat :
      2 ^ U.complexity z ≤ 2 ^ (3 * q + C) := by
    apply Nat.pow_le_pow_right (by norm_num)
    dsimp [C]
    omega
  have hpowENN : (2 : ℝ≥0∞) ^ U.complexity z ≤ (2 : ℝ≥0∞) ^ (3 * q + C) := by
    exact_mod_cast hpowNat
  have hweight : ((2 : ℝ≥0∞) ^ (3 * q + C))⁻¹ ≤
      ((2 : ℝ≥0∞) ^ U.complexity z)⁻¹ := ENNReal.inv_le_inv.mpr hpowENN
  have hslice : ((2 : ℝ≥0∞) ^ U.complexity z)⁻¹ ≤
      ∑' y : List Bool, if y.length = n then ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0 := by
    calc
      _ = (if z.length = n then ((2 : ℝ≥0∞) ^ U.complexity z)⁻¹ else 0) := by
        simp [z]
      _ ≤ ∑' y : List Bool, if y.length = n then
          ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0 :=
        le_tsum
          (f := fun y : List Bool => if y.length = n then
            ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0) z
  exact hweight.trans hslice

/-- The universal-K probability of a length-preserving sequence of incompressible strings is
exponentially small. -/
private theorem exists_dist_universalK_le_of_le_ecomplexity
    {x : ℕ → List Bool}
    (hlen : ∀ n, (x n).length = n)
    (hcomplexity : ∀ n : ℕ,
      (n : ℕ∞) ≤
        Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.ecomplexity (x n)) :
    ∃ C : ℕ, ∀ n, 4 * C ≤ n → Ensemble.universalK.dist n (x n) ≤
      ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ := by
  let U := Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits
  obtain ⟨C, hZ⟩ :=
exists_inv_two_pow_le_tsum_slice_complexity
  refine ⟨C, fun n hn => ?_⟩
  let q := n / 4
  have hqC : C ≤ q := by omega
  have hKcast : (n : ℕ∞) ≤ (U.complexity (x n) : ℕ∞) := by
    simpa only [U, Cslib.Kolmogorov.DescriptionMethod.natCast_complexity_universalPrefixBits]
      using hcomplexity n
  have hK : n ≤ U.complexity (x n) := ENat.natCast_le_natCast.mp hKcast
  have hpowNat : 2 ^ n ≤ 2 ^ U.complexity (x n) :=
    Nat.pow_le_pow_right (by norm_num) hK
  have hpowENN : (2 : ℝ≥0∞) ^ n ≤ (2 : ℝ≥0∞) ^ U.complexity (x n) := by
    exact_mod_cast hpowNat
  have hnum :
      ((2 : ℝ≥0∞) ^ U.complexity (x n))⁻¹ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ :=
    ENNReal.inv_le_inv.mpr hpowENN
  let B := 3 * q + C
  have hnB : B ≤ n := by dsimp [B, q]; omega
  have hqBound : q - C ≤ n - B := by dsimp [B, q]; omega
  have hbase0 : (2 : ℝ≥0∞) ^ B ≠ 0 := pow_ne_zero _ (by norm_num)
  have hbaseTop : (2 : ℝ≥0∞) ^ B ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hprodInv :
      ((2 : ℝ≥0∞) ^ B * (2 : ℝ≥0∞) ^ (n - B))⁻¹ =
        ((2 : ℝ≥0∞) ^ B)⁻¹ * ((2 : ℝ≥0∞) ^ (n - B))⁻¹ :=
    ENNReal.mul_inv (Or.inl hbase0) (Or.inl hbaseTop)
  have hratio :
      ((2 : ℝ≥0∞) ^ n)⁻¹ / ((2 : ℝ≥0∞) ^ B)⁻¹ =
        ((2 : ℝ≥0∞) ^ (n - B))⁻¹ := by
    have hnEq : n = B + (n - B) := by omega
    have hpowEq : (2 : ℝ≥0∞) ^ n =
        (2 : ℝ≥0∞) ^ B * (2 : ℝ≥0∞) ^ (n - B) := by
      calc
        (2 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ (B + (n - B)) := congrArg _ hnEq
        _ = (2 : ℝ≥0∞) ^ B * (2 : ℝ≥0∞) ^ (n - B) := pow_add _ _ _
    calc
      ((2 : ℝ≥0∞) ^ n)⁻¹ / ((2 : ℝ≥0∞) ^ B)⁻¹ =
          (2 : ℝ≥0∞) ^ B * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
            simp only [div_eq_mul_inv, inv_inv]
            ac_rfl
      _ = (2 : ℝ≥0∞) ^ B *
          (((2 : ℝ≥0∞) ^ B) * (2 : ℝ≥0∞) ^ (n - B))⁻¹ := by
            rw [hpowEq]
      _ = ((2 : ℝ≥0∞) ^ (n - B))⁻¹ := by
            rw [hprodInv, ← mul_assoc, ENNReal.mul_inv_cancel hbase0 hbaseTop, one_mul]
  have hdist := Ensemble.universalK_dist_apply n (hlen n)
  rw [hdist]
  calc
    ((2 : ℝ≥0∞) ^ U.complexity (x n))⁻¹ /
        (∑' y : List Bool, if y.length = n then
          ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0) ≤
      ((2 : ℝ≥0∞) ^ n)⁻¹ /
        (∑' y : List Bool, if y.length = n then
          ((2 : ℝ≥0∞) ^ U.complexity y)⁻¹ else 0) :=
        ENNReal.div_le_div_right hnum _
    _ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ / ((2 : ℝ≥0∞) ^ B)⁻¹ :=
      ENNReal.div_le_div_left (hZ n) _
    _ = ((2 : ℝ≥0∞) ^ (n - B))⁻¹ := hratio
    _ ≤ ((2 : ℝ≥0∞) ^ (q - C))⁻¹ := by
      apply ENNReal.inv_le_inv.mpr
      have hpow : 2 ^ (q - C) ≤ 2 ^ (n - B) :=
        Nat.pow_le_pow_right (by norm_num) hqBound
      exact_mod_cast hpow

/-- There is a threshold beyond which the universal-K bound transfers to the required bound on
the universal probability. -/
private theorem exists_threshold_dist_universal_le_inv_cube
    {x : ℕ → List Bool} (C : ℕ)
    (hK : ∀ n, 4 * C ≤ n → Ensemble.universalK.dist n (x n) ≤
      ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹) :
    ∃ N : ℕ, 4 * C ≤ N ∧
      (∀ n, N ≤ n →
        Ensemble.universalK.dist n (x n) ≤
        ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹) ∧
      (∀ n, N ≤ n → Ensemble.universal.dist n (x n) ≤ ((n : ℝ≥0∞) ^ 3)⁻¹) := by
  obtain ⟨cL, hdom⟩ := Ensemble.exists_universal_dist_le_mul_universalK_dist
  let N : ℕ := 8 * (C + cL) + 256
  have hNC : 4 * C ≤ N := by
    dsimp [N]
    omega
  refine ⟨N, hNC, ?_, ?_⟩
  · intro n hn
    exact hK n (hNC.trans hn)
  · intro n hn
    have hnat : n ^ 3 * 2 ^ cL ≤ 2 ^ (n / 4 - C) := by
      have hlarge : 8 * (C + cL) + 256 ≤ n := by
        simpa [N] using hn
      have hcube : ∀ j ≥ 32, 512 * (j + 1) ^ 3 ≤ 2 ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h3 : (m + 1 + 1) ^ 3 ≤ 2 * (m + 1) ^ 3 := by
            ring_nf
            nlinarith [hm]
          rw [pow_succ]
          calc
            512 * (m + 1 + 1) ^ 3 ≤ 512 * (2 * (m + 1) ^ 3) := by gcongr
            _ = 512 * (m + 1) ^ 3 * 2 := by ring
            _ ≤ 2 ^ m * 2 := by gcongr
      set q := n / 4 with hq
      set j := q / 2 with hj
      have hj32 : 32 ≤ j := by omega
      have h1 : n ≤ 4 * (q + 1) := by omega
      have h2 : q + 1 ≤ 2 * (j + 1) := by omega
      have h4 : n ^ 3 ≤ 512 * (j + 1) ^ 3 := by
        calc
          n ^ 3 ≤ (4 * (2 * (j + 1))) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 512 * (j + 1) ^ 3 := by ring
      calc
        n ^ 3 * 2 ^ cL ≤ 2 ^ j * 2 ^ cL :=
          Nat.mul_le_mul_right _ (h4.trans (hcube j hj32))
        _ = 2 ^ (j + cL) := by rw [pow_add]
        _ ≤ 2 ^ (q - C) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (n / 4 - C) := by rw [← hq]
    have hnatCast : (n : ℝ≥0∞) ^ 3 * (2 : ℝ≥0∞) ^ cL ≤
        (2 : ℝ≥0∞) ^ (n / 4 - C) := by
      exact_mod_cast hnat
    have hbase0 : (2 : ℝ≥0∞) ^ (n / 4 - C) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have hbaseTop : (2 : ℝ≥0∞) ^ (n / 4 - C) ≠ ⊤ :=
      ENNReal.pow_ne_top (by norm_num)
    have hcancel :
        ((2 : ℝ≥0∞) ^ cL * ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹) *
            (n : ℝ≥0∞) ^ 3 ≤ 1 := by
      calc
        _ = ((n : ℝ≥0∞) ^ 3 * (2 : ℝ≥0∞) ^ cL) *
            ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ := by ac_rfl
        _ ≤ ((2 : ℝ≥0∞) ^ (n / 4 - C)) *
            ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ :=
          mul_le_mul_of_nonneg_right hnatCast (by positivity)
        _ = 1 := ENNReal.mul_inv_cancel hbase0 hbaseTop
    have htransfer : (2 : ℝ≥0∞) ^ cL *
        ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ ≤ ((n : ℝ≥0∞) ^ 3)⁻¹ :=
      (ENNReal.le_inv_iff_mul_le).2 (by simpa [mul_assoc] using hcancel)
    calc
      Ensemble.universal.dist n (x n) ≤
          (2 : ℝ≥0∞) ^ cL * Ensemble.universalK.dist n (x n) := hdom n (x n)
      _ ≤ (2 : ℝ≥0∞) ^ cL * ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹ :=
        mul_le_mul_of_nonneg_left (hK n (hNC.trans hn)) (by positivity)
      _ ≤ ((n : ℝ≥0∞) ^ 3)⁻¹ := htransfer

/-- The sparse language marked by a sequence with low universal mass has a polynomial-time
heuristic algorithm with error `1/n³`. -/
private theorem mem_HeurDeltaP_sparse_of_dist_universal_le
    (N : ℕ) (x : ℕ → List Bool)
    (hprob : ∀ n, N ≤ n →
      Ensemble.universal.dist n (x n) ≤ ((n : ℝ≥0∞) ^ 3)⁻¹) :
    (⟨{w : List Bool | N ≤ w.length ∧ w = x w.length}, Ensemble.universal⟩ : DistProblem) ∈
      HeurDeltaP (fun n => ((n : ℝ≥0∞) ^ 3)⁻¹) := by
  classical
  let L : Set (List Bool) := {w | N ≤ w.length ∧ w = x w.length}
  refine mem_HeurDeltaP.mpr ⟨(fun _ : List Bool => false), ?_⟩
  constructor
  · exact ComputableInPolyTime.const false
  · intro n
    have herr :
        {w : List Bool | ¬ ((fun _ : List Bool => false) w = true ↔ w ∈ L)} = L := by
      ext w
      simp
    change (Ensemble.universal.dist n).toOuterMeasure
      {w : List Bool | ¬ ((fun _ : List Bool => false) w = true ↔ w ∈ L)} ≤ _
    rw [herr, ← PMF.toOuterMeasure_apply_inter_support]
    by_cases hn : N ≤ n
    · calc
      (Ensemble.universal.dist n).toOuterMeasure
          (L ∩ (Ensemble.universal.dist n).support) ≤
          (Ensemble.universal.dist n).toOuterMeasure {x n} := by
        apply PMF.toOuterMeasure_mono
        intro w hw
        rcases hw with ⟨⟨hwL, hws⟩, _⟩
        change N ≤ w.length ∧ w = x w.length at hwL
        rcases hwL with ⟨_, hweq⟩
        have hwlen : w.length = n := Ensemble.universal.length_eq n w hws
        rw [hwlen] at hweq
        exact Set.mem_singleton_iff.mpr hweq
      _ = Ensemble.universal.dist n (x n) := PMF.toOuterMeasure_apply_singleton _ _
      _ ≤ ((n : ℝ≥0∞) ^ 3)⁻¹ := hprob n hn
    · have hempty :
          L ∩ (Ensemble.universal.dist n).support = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hw' : w ∈ L ∧ w ∈ (Ensemble.universal.dist n).support := by
          simpa only [Set.mem_inter_iff] using hw
        rcases hw' with ⟨hwL, hws⟩
        change N ≤ w.length ∧ w = x w.length at hwL
        rcases hwL with ⟨hN, _⟩
        have hwlen : w.length = n := Ensemble.universal.length_eq n w hws
        omega
      rw [hempty]
      simp

/-- An exponentially light selected string at every sufficiently large length rules out
decidability of the language that contains exactly those selected strings. -/
private theorem not_isDecidable_sparse_of_dist_universalK_le
    (N C : ℕ) (x : ℕ → List Bool)
    (hlen : ∀ n, (x n).length = n)
    (hprob : ∀ n, N ≤ n →
      Ensemble.universalK.dist n (x n) ≤ ((2 : ℝ≥0∞) ^ (n / 4 - C))⁻¹) :
    ¬ Turing.MultiTapeTM.IsDecidable
      {w : List Bool | N ≤ w.length ∧ w = x w.length} Turing.MultiTapeTM.encBits := by
  intro hdec
  let L : Set (List Bool) := {w : List Bool | N ≤ w.length ∧ w = x w.length}
  have hcomp : Computable (indicator L) :=
    (isDecidable_iff_isComputable_indicator.mp hdec).computable_bool Computable.id
  let F : ℕ → List Bool := Cslib.BitString.firstOfLength (indicator L)
  have hF : Computable F := by
    exact Cslib.BitString.computable_firstOfLength hcomp
  have hlenF : ∀ n, (F n).length = n := by
    intro n
    exact Cslib.BitString.length_firstOfLength (indicator L) n
  obtain ⟨cF, hfloor⟩ := Ensemble.exists_two_pow_inv_le_universalK_dist hF hlenF
  let n₀ : ℕ := N + 4 * (C + cF + 1)
  have hN₀ : N ≤ n₀ := by
    dsimp [n₀]
    omega
  have hxmem : x n₀ ∈ L := by
    refine ⟨?_, ?_⟩
    · rw [hlen n₀]
      exact hN₀
    · rw [hlen n₀]
  have hxtrue : indicator L (x n₀) = true := indicator_eq_true_iff.mpr hxmem
  have hFtrue : indicator L (F n₀) = true := by
    simpa [F] using
      (Cslib.BitString.firstOfLength_eq_true
        (p := indicator L) (n := n₀) ⟨x n₀, hlen n₀, hxtrue⟩)
  have hFmem : F n₀ ∈ L := indicator_eq_true_iff.mp hFtrue
  have hFeq : F n₀ = x n₀ := by
    rcases hFmem with ⟨_, heq⟩
    change F n₀ = x (F n₀).length at heq
    rw [hlenF n₀] at heq
    exact heq
  have hupper := hprob n₀ hN₀
  rw [← hFeq] at hupper
  have hbetween : ((2 : ℝ≥0∞) ^ cF)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ (n₀ / 4 - C))⁻¹ := (hfloor n₀).trans hupper
  have hexp : cF < n₀ / 4 - C := by
    dsimp [n₀]
    omega
  have hpow : (2 : ℝ≥0∞) ^ cF < (2 : ℝ≥0∞) ^ (n₀ / 4 - C) := by
    exact_mod_cast (Nat.pow_lt_pow_right (by omega : 1 < 2) hexp)
  have hinv : ((2 : ℝ≥0∞) ^ (n₀ / 4 - C))⁻¹ <
      ((2 : ℝ≥0∞) ^ cF)⁻¹ := ENNReal.inv_lt_inv.mpr hpow
  exact (not_le_of_gt hinv) hbetween

/-- There is an undecidable language that, paired with the universal ensemble, has a
polynomial-time heuristic algorithm with error `1/n³`. -/
theorem exists_not_isDecidable_and_mem_HeurDeltaP_universal :
    ∃ L : Set (List Bool), ¬ Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits ∧
      (⟨L, Ensemble.universal⟩ : DistProblem) ∈
        HeurDeltaP (fun n => ((n : ℝ≥0∞) ^ 3)⁻¹) := by
  obtain ⟨x, hx⟩ := exists_length_eq_le_ecomplexity_sequence
  have hlen : ∀ n, (x n).length = n := fun n => (hx n).1
  have hcomplexity : ∀ n : ℕ,
      (n : ℕ∞) ≤
        Cslib.Kolmogorov.DescriptionMethod.universalPrefixBits.ecomplexity (x n) :=
    fun n => (hx n).2
  obtain ⟨C, hKbase⟩ := exists_dist_universalK_le_of_le_ecomplexity hlen hcomplexity
  obtain ⟨N, _, hK, hU⟩ := exists_threshold_dist_universal_le_inv_cube C hKbase
  let L : Set (List Bool) := {w | N ≤ w.length ∧ w = x w.length}
  refine ⟨L, ?_, ?_⟩
  · exact not_isDecidable_sparse_of_dist_universalK_le N C x hlen hK
  · exact mem_HeurDeltaP_sparse_of_dist_universal_le N x hU

/-! ### The randomized collapse -/

/-- The predicate saying that at least one quarter of the verifier's coins give the wrong
answer is computable. -/
private theorem exists_computable_iff_coinFractionGE_ne_indicator
    {L : Set (List Bool)} (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    {ρ : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hVpt : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool) :
    ∃ bad : List Bool → Bool, Computable bad ∧
      ∀ x, bad x = true ↔
        CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· ≠ Turing.MultiTapeTM.indicator L x)
          1 4 := by
  have hVcomp : Computable V :=
    hVpt.isComputable.computable_bool
      (Turing.MultiTapeTM.computable_encProd Computable.id Computable.id)
  have hindComp : Computable (Turing.MultiTapeTM.indicator L) :=
    (Turing.MultiTapeTM.isDecidable_iff_isComputable_indicator.mp hL).computable_bool Computable.id
  let wrongCoin : List Bool × List Bool → Bool := fun p =>
    decide (V p ≠ Turing.MultiTapeTM.indicator L p.1)
  have hwrong : Computable wrongCoin := by
    have hpair : Computable (fun p : List Bool × List Bool =>
        (V p, Turing.MultiTapeTM.indicator L p.1)) :=
      Computable.pair hVcomp (hindComp.comp Computable.fst)
    exact (Primrec.not.comp (Primrec.beq.comp Primrec.fst Primrec.snd)).to_comp.comp hpair
  have hpolyComp : ∀ p : Polynomial ℕ, Computable (fun n : ℕ => p.eval n) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simpa using (Computable.const a)
    | add p q hp hq =>
        exact (Primrec.nat_add.to_comp.comp hp hq).of_eq fun _ => by simp
    | monomial n a ih =>
        exact (Primrec.nat_mul.to_comp.comp ih Computable.id).of_eq fun x => by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_pow, pow_succ]
          change (a * x ^ n) * x = a * (x ^ n * x)
          simp [Nat.mul_assoc]
  have hρ : Computable (fun x : List Bool => ρ.eval (Turing.MultiTapeTM.encBits x).length) :=
    (hpolyComp ρ).comp (Computable.list_length.comp Computable.id)
  let badCount : List Bool → ℕ := fun x =>
    (Cslib.BitString.enumList (ρ.eval (Turing.MultiTapeTM.encBits x).length)).countP
      (fun w => wrongCoin (x, w))
  have hbadCount : Computable badCount := by
    simpa [badCount] using
      (Cslib.BitString.computable_countP_enumList (g := wrongCoin) hwrong).comp
        (Computable.pair Computable.id hρ)
  let totalCount : List Bool → ℕ := fun x =>
    (Cslib.BitString.enumList (ρ.eval (Turing.MultiTapeTM.encBits x).length)).length
  have htotalCount : Computable totalCount := by
    simpa [totalCount] using
      (Primrec.list_length.comp Cslib.BitString.primrec_enumList).to_comp.comp hρ
  let bad : List Bool → Bool := fun x => decide (totalCount x ≤ 4 * badCount x)
  have hbad : Computable bad := by
    have hcompare : Computable (fun q : ℕ × ℕ => decide (q.1 ≤ 4 * q.2)) := by
      exact (Primrec.nat_le.decide.comp Primrec.fst
        (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)).to_comp
    exact hcompare.comp (Computable.pair htotalCount hbadCount)
  refine ⟨bad, hbad, fun x => ?_⟩
  change decide ((Cslib.BitString.enumList (ρ.eval (Turing.MultiTapeTM.encBits x).length)).length ≤
    4 * (Cslib.BitString.enumList (ρ.eval (Turing.MultiTapeTM.encBits x).length)).countP
      (fun w => wrongCoin (x, w))) = true ↔ _
  rw [decide_eq_true_eq, Cslib.BitString.countP_enumList]
  simp [CoinFractionGE, Turing.MultiTapeTM.encBits, Cslib.BitString.length_enumList,
    wrongCoin]

/-- The universal ensemble's lower bound on a computable first bad input rules out every bad
input at all sufficiently large lengths. -/
private theorem exists_boundedErrorAt_of_tendsto_universal
    {L : Set (List Bool)} {δ : ℕ → ℝ≥0∞} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    {ρ : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hVerr : ∀ n, (Ensemble.universal.dist n).toOuterMeasure
      {x | ∃ b : Bool, (b = true ↔ x ∈ L) ∧
        CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· ≠ b) 1 4} ≤ δ n)
    (bad : List Bool → Bool) (hbad : Computable bad)
    (hbad_iff : ∀ x, bad x = true ↔
      CoinFractionGE Turing.MultiTapeTM.encBits ρ V x
        (· ≠ Turing.MultiTapeTM.indicator L x) 1 4) :
    ∃ N, ∀ x, N ≤ x.length →
      BoundedErrorAt Turing.MultiTapeTM.encBits ρ V x
        (Turing.MultiTapeTM.indicator L x) := by
  let F : ℕ → List Bool := Cslib.BitString.firstOfLength bad
  have hF : Computable F := Cslib.BitString.computable_firstOfLength hbad
  have hlen : ∀ n, (F n).length = n := Cslib.BitString.length_firstOfLength bad
  obtain ⟨c, hc⟩ := Ensemble.exists_two_pow_inv_le_universal_dist hF hlen
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ c)⁻¹
  have hεpos : 0 < ε := by
    dsimp [ε]
    exact ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, δ n < ε :=
    hδ.eventually (Iio_mem_nhds hεpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨N, fun x hNx => ?_⟩
  have hnotBad : bad x ≠ true := by
    intro hbx
    have hsel : bad (F x.length) = true := by
      dsimp [F]
      exact Cslib.BitString.firstOfLength_eq_true ⟨x, rfl, hbx⟩
    have hevent : F x.length ∈ {y | ∃ b : Bool, (b = true ↔ y ∈ L) ∧
        CoinFractionGE Turing.MultiTapeTM.encBits ρ V y (· ≠ b) 1 4} := by
      refine ⟨Turing.MultiTapeTM.indicator L (F x.length),
        Turing.MultiTapeTM.indicator_eq_true_iff, ?_⟩
      exact (hbad_iff (F x.length)).mp hsel
    have hsub : ({F x.length} : Set (List Bool)) ⊆
        {y | ∃ b : Bool, (b = true ↔ y ∈ L) ∧
          CoinFractionGE Turing.MultiTapeTM.encBits ρ V y (· ≠ b) 1 4} := by
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hevent
    have hprob : ε ≤ δ x.length := by
      calc
        ε ≤ Ensemble.universal.dist x.length (F x.length) := hc x.length
        _ = (Ensemble.universal.dist x.length).toOuterMeasure {F x.length} :=
          (PMF.toOuterMeasure_apply_singleton _ _).symm
        _ ≤ (Ensemble.universal.dist x.length).toOuterMeasure
            {y | ∃ b : Bool, (b = true ↔ y ∈ L) ∧
              CoinFractionGE Turing.MultiTapeTM.encBits ρ V y (· ≠ b) 1 4} :=
          MeasureTheory.measure_mono hsub
        _ ≤ δ x.length := hVerr x.length
    exact (not_lt_of_ge hprob (hN x.length hNx))
  have hbadFalse : bad x = false := by
    cases hb : bad x with
    | false => rfl
    | true => exact (hnotBad hb).elim
  have hnotCoin : ¬ CoinFractionGE Turing.MultiTapeTM.encBits ρ V x
      (· ≠ Turing.MultiTapeTM.indicator L x) 1 4 := by
    intro hcoin
    have hbt := (hbad_iff x).2 hcoin
    rw [hbadFalse] at hbt
    cases hbt
  let m := ρ.eval (Turing.MultiTapeTM.encBits x).length
  have hnot : ¬ 2 ^ m ≤ 4 *
      (Finset.univ.filter fun r : Fin m → Bool =>
        V (x, List.ofFn r) ≠ Turing.MultiTapeTM.indicator L x).card := by
    simpa [CoinFractionGE, m] using hnotCoin
  have hcount : 4 * (Finset.univ.filter fun r : Fin m → Bool =>
      V (x, List.ofFn r) ≠ Turing.MultiTapeTM.indicator L x).card ≤ 2 ^ m :=
    Nat.le_of_lt (Nat.lt_of_not_ge hnot)
  exact Cslib.BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le
    (m := m) (g := fun r => V (x, List.ofFn r) = Turing.MultiTapeTM.indicator L x) hcount

/-- Patching the finitely many short inputs of a language gives a `BPP` verifier, provided a
polynomial-time verifier has bounded error on all inputs of length at least `N`. -/
private theorem mem_BPP_of_boundedErrorAt_of_le_length
    {L : Set (List Bool)}
    {ρ : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hVpt : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool)
    (N : ℕ) (hbound : ∀ x, N ≤ x.length →
      BoundedErrorAt Turing.MultiTapeTM.encBits ρ V x
        (Turing.MultiTapeTM.indicator L x)) :
    L ∈ BPP Turing.MultiTapeTM.encBits := by
  let short : Set (List Bool) := {x | x.length < N}
  have hshortFinite : short.Finite := by
    let words : Finset (List Bool) :=
      (Finset.range N).biUnion Cslib.BitString.wordsOfLength
    have hwords : (words : Set (List Bool)) = short := by
      ext x
      simp [words, short]
    rw [← hwords]
    exact words.finite_toSet
  obtain ⟨isShort, hshortPT, hshortMem⟩ := Set.Finite.mem_P hshortFinite
  let shortYes : Set (List Bool) := L ∩ short
  have hshortYesFinite : shortYes.Finite := by
    apply hshortFinite.subset
    intro x hx
    exact hx.2
  obtain ⟨isShortYes, hshortYesPT, hshortYesMem⟩ := Set.Finite.mem_P hshortYesFinite
  let V' : List Bool × List Bool → Bool := fun p =>
    if isShort p.1 then isShortYes p.1 else V p
  have hV'PT : Turing.MultiTapeTM.ComputableInPolyTime V'
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    dsimp [V']
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite'
      (hshortPT.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      (hshortYesPT.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) hVpt
  apply (mem_BPP).2
  refine ⟨ρ, V', hV'PT, ?_⟩
  intro x
  change (x ∈ L → BoundedErrorAt Turing.MultiTapeTM.encBits ρ V' x true) ∧
    (x ∉ L → BoundedErrorAt Turing.MultiTapeTM.encBits ρ V' x false)
  have hcorrect : BoundedErrorAt Turing.MultiTapeTM.encBits ρ V' x
      (Turing.MultiTapeTM.indicator L x) := by
    by_cases hx : x.length < N
    · have hshortx : isShort x = true :=
        (hshortMem x).mp (by simpa [short] using hx)
      have hanswer : isShortYes x = Turing.MultiTapeTM.indicator L x := by
        have hshortMember : x ∈ short := (hshortMem x).mpr hshortx
        have hsyL : isShortYes x = true ↔ x ∈ L := by
          rw [← hshortYesMem x]
          change (x ∈ L ∩ short ↔ x ∈ L)
          exact ⟨fun h => h.1, fun hxL => ⟨hxL, hshortMember⟩⟩
        cases hsy : isShortYes x <;> cases hi : Turing.MultiTapeTM.indicator L x <;>
          simp_all [Turing.MultiTapeTM.indicator_eq_true_iff,
            Turing.MultiTapeTM.indicator_eq_false_iff]
      have hVconstant : ∀ r : Fin (ρ.eval (Turing.MultiTapeTM.encBits x).length) → Bool,
          V' (x, List.ofFn r) = Turing.MultiTapeTM.indicator L x := by
        intro r
        simp [V', hshortx, hanswer]
      have hconst : BoundedErrorAt Turing.MultiTapeTM.encBits ρ
          (fun _ : List Bool × List Bool => Turing.MultiTapeTM.indicator L x) x
          (Turing.MultiTapeTM.indicator L x) := by
        simp only [BoundedErrorAt, Finset.filter_true, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        omega
      exact BoundedErrorAt.congr hconst (fun r => (hVconstant r).symm)
    · have hNx : N ≤ x.length := Nat.le_of_not_gt hx
      have hshortx : isShort x = false := by
        cases hs : isShort x with
        | false => rfl
        | true =>
            have hx' : x ∈ short := (hshortMem x).mpr hs
            simp [short] at hx'
            omega
      exact BoundedErrorAt.congr (hbound x hNx) (fun r => by simp [V', hshortx])
  constructor
  · intro hx
    have htrue : Turing.MultiTapeTM.indicator L x = true :=
      Turing.MultiTapeTM.indicator_eq_true_iff.mpr hx
    simpa [htrue] using hcorrect
  · intro hx
    have hfalse : Turing.MultiTapeTM.indicator L x = false :=
      Turing.MultiTapeTM.indicator_eq_false_iff.mpr hx
    simpa [hfalse] using hcorrect

/-- A decidable language that, paired with the universal ensemble, has a randomized heuristic
algorithm with error tending to zero is in `BPP`. -/
theorem mem_BPP_of_mem_HeurDeltaBPP_universal {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    {δ : ℕ → ℝ≥0∞} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (h : (⟨L, Ensemble.universal⟩ : DistProblem) ∈ HeurDeltaBPP δ) :
    L ∈ BPP Turing.MultiTapeTM.encBits := by
  obtain ⟨ρ, V, hV⟩ := h
  obtain ⟨bad, hbadComp, hbadIff⟩ :=
    exists_computable_iff_coinFractionGE_ne_indicator hL hV.polyTime
  obtain ⟨N, hbound⟩ :=
    exists_boundedErrorAt_of_tendsto_universal hδ
      (by simpa using hV.error_le) bad hbadComp hbadIff
  exact mem_BPP_of_boundedErrorAt_of_le_length hV.polyTime N hbound

/-- A decidable language that, paired with `universalK`, has a randomized heuristic algorithm with
error tending to zero is in `BPP`. -/
theorem mem_BPP_of_mem_HeurDeltaBPP_universalK_of_tendsto {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    {δ : ℕ → ℝ≥0∞} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈ HeurDeltaBPP δ) :
    L ∈ BPP Turing.MultiTapeTM.encBits := by
  obtain ⟨c, hc⟩ := Ensemble.exists_universal_dist_le_mul_universalK_dist
  let C : ℝ≥0∞ := (2 : ℝ≥0∞) ^ c
  have hCne : C ≠ ⊤ := by
    simp [C]
  have hdist (n : ℕ) (x : List Bool) :
      Ensemble.universal.dist n x ≤ C * Ensemble.universalK.dist n x := by
    simpa [C] using hc n x
  have hmeasure (n : ℕ) (S : Set (List Bool)) :
      (Ensemble.universal.dist n).toOuterMeasure S ≤
        C * (Ensemble.universalK.dist n).toOuterMeasure S := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    calc
      ∑' x, S.indicator (Ensemble.universal.dist n) x ≤
          ∑' x, C * S.indicator (Ensemble.universalK.dist n) x := by
        apply tsum_le_tsum
        intro x
        by_cases hx : x ∈ S
        · simpa only [Set.indicator_of_mem hx] using hdist n x
        · simp [Set.indicator_of_notMem hx]
      _ = C * ∑' x, S.indicator (Ensemble.universalK.dist n) x :=
        ENNReal.tsum_mul_left
  have hδ' :
      Filter.Tendsto (fun n => C * δ n) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul hδ (Or.inr hCne)
  obtain ⟨ρ, V, hV⟩ := h
  have h' : (⟨L, Ensemble.universal⟩ : DistProblem) ∈
      HeurDeltaBPP (fun n => C * δ n) := by
    refine ⟨ρ, V, hV.polyTime, ?_⟩
    intro n
    calc
      (Ensemble.universal.dist n).toOuterMeasure
          {x | ∃ b : Bool, (b = true ↔ x ∈ L) ∧
            CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· ≠ b) 1 4} ≤
          C * (Ensemble.universalK.dist n).toOuterMeasure
            {x | ∃ b : Bool, (b = true ↔ x ∈ L) ∧
              CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· ≠ b) 1 4} :=
        hmeasure n _
      _ ≤ C * δ n := by
        gcongr
        exact hV.error_le n
  exact mem_BPP_of_mem_HeurDeltaBPP_universal hL hδ' h'

/-- A decidable language that, paired with `universalK`, has a randomized heuristic algorithm with
error `1/n³` is in `BPP`. -/
theorem mem_BPP_of_mem_HeurDeltaBPP_universalK {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈
      HeurDeltaBPP (fun n => ((n : ℝ≥0∞) ^ 3)⁻¹)) :
    L ∈ BPP Turing.MultiTapeTM.encBits := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ≥0∞) ^ 3)⁻¹) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp
        (Filter.tendsto_pow_atTop (α := ℕ) (by decide : 3 ≠ 0))
  exact mem_BPP_of_mem_HeurDeltaBPP_universalK_of_tendsto hL htend h

/-- Randomized Theorem 16: a decidable language that, paired with the universal ensemble, is in
`HeurBPP` is in `BPP`. -/
theorem mem_BPP_of_mem_HeurBPP_universal {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universal⟩ : DistProblem) ∈ HeurBPP) :
    L ∈ BPP Turing.MultiTapeTM.encBits := by
  have htend : Filter.Tendsto (fun n : ℕ => ((Polynomial.X.eval n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  exact mem_BPP_of_mem_HeurDeltaBPP_universal hL htend
    (HeurBPP_subset_HeurDeltaBPP Polynomial.X h)

/-- A decidable language that, paired with `universalK`, is in `HeurBPP` is in `BPP`. -/
theorem mem_BPP_of_mem_HeurBPP_universalK {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈ HeurBPP) :
    L ∈ BPP Turing.MultiTapeTM.encBits := by
  have htend : Filter.Tendsto (fun n : ℕ => ((Polynomial.X.eval n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
  exact mem_BPP_of_mem_HeurDeltaBPP_universalK_of_tendsto hL htend
    (HeurBPP_subset_HeurDeltaBPP Polynomial.X h)

/-- A decidable language that, paired with the universal ensemble, is in `AvgBPP` is in `BPP`. -/
theorem mem_BPP_of_mem_AvgBPP_universal {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universal⟩ : DistProblem) ∈ AvgBPP) :
    L ∈ BPP Turing.MultiTapeTM.encBits :=
  mem_BPP_of_mem_HeurBPP_universal hL (AvgBPP_subset_HeurBPP h)

/-- A decidable language that, paired with `universalK`, is in `AvgBPP` is in `BPP`. -/
theorem mem_BPP_of_mem_AvgBPP_universalK {L : Set (List Bool)}
    (hL : Turing.MultiTapeTM.IsDecidable L Turing.MultiTapeTM.encBits)
    (h : (⟨L, Ensemble.universalK⟩ : DistProblem) ∈ AvgBPP) :
    L ∈ BPP Turing.MultiTapeTM.encBits :=
  mem_BPP_of_mem_HeurBPP_universalK hL (AvgBPP_subset_HeurBPP h)

end Cslib.Complexity
