/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.AvgBPPDefs
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Reduction
import KolmogorovFrontier.AvgBPP.Classes
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Closure of randomized average-case classes under distributional reductions

A distributional reduction `R` from `(L, D)` to `(L', D')` maps a scheme instance `(x, k)` to
`(R.f x, p(|x|) (k + 1))`; running a target verifier there, on a prefix of the coin string, gives
a source verifier. Domination of the image distribution transfers the bound on bad instances,
because `p(n) / (p(n) (k + 1) + 1) ≤ 1/(k + 1)`. This proves Lemma 18 of Bogdanov and Trevisan
for the randomized classes `AvgBPP` and `HeurBPP`, and its quantitative form for `AvgDeltaBPP δ` and
`HeurDeltaBPP δ`.

## Main definitions

* `Cslib.Complexity.DistReduction.schemeMap`: the reduction on scheme instances.

## Main results

* `Cslib.Complexity.DistReduction.exists_scheme_verifier`: the truncated source verifier.
* `Cslib.Complexity.DistReduction.toOuterMeasure_coinFraction_scheme_le`: transfer of bad sets.
* `Cslib.Complexity.DistReduction.mem_AvgBPP`, `Cslib.Complexity.DistReduction.mem_HeurBPP`:
  closure under distributional reductions.

## References

* A. Bogdanov, L. Trevisan, *Average-case complexity*, Found. Trends TCS 2(1), 2006,
  Definition 17 and Lemma 18.
-/

@[expose] public section

namespace Cslib.Complexity

open scoped ENNReal
open Turing.MultiTapeTM

/-! ### Scheme instances along a reduction -/

/-- The reduction on scheme instances: `(x, k) ↦ (f x, p(|x|) (k + 1))`. -/
def DistReduction.schemeMap {L L' : DistProblem} (R : DistReduction L L')
    (q : List Bool × ℕ) : List Bool × ℕ :=
  (R.f q.1, R.p.eval q.1.length * (q.2 + 1))

/-- The domination arithmetic of distributional reductions: `a / (a (k + 1) + 1) ≤ 1/(k + 1)`. -/
theorem DistReduction.mul_inv_mul_succ_le (a k : ℕ) :
    (a : ℝ≥0∞) * ((a * (k + 1) + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, mul_right_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast Nat.le_succ _

/-- The reduction on scheme instances is computable in polynomial time. -/
@[fun_prop]
theorem DistReduction.computableInPolyTime_schemeMap {L L' : DistProblem}
    (R : DistReduction L L') :
    Turing.MultiTapeTM.ComputableInPolyTime R.schemeMap encScheme encScheme := by
  unfold DistReduction.schemeMap encScheme
  have := R.polyTime
  fun_prop

/-- A polynomial-time verifier for scheme instances of the target problem yields a polynomial-time
verifier for scheme instances of the source problem, which runs the target verifier on the image
instance with a prefix of its coin string. -/
theorem DistReduction.exists_scheme_verifier {L L' : DistProblem} {γ : Type}
    {encC : γ ↪ List Bool} (R : DistReduction L L') (ρ' : Polynomial ℕ)
    {V' : (List Bool × ℕ) × List Bool → γ}
    (hV' : Turing.MultiTapeTM.ComputableInPolyTime V'
      (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits) encC) :
    ∃ (ρ : Polynomial ℕ) (V : (List Bool × ℕ) × List Bool → γ),
      Turing.MultiTapeTM.ComputableInPolyTime V
        (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits) encC ∧
      (∀ q, ρ'.eval (encScheme (R.schemeMap q)).length ≤ ρ.eval (encScheme q).length) ∧
      ∀ q w, V (q, w) =
        V' (R.schemeMap q, w.take (ρ'.eval (encScheme (R.schemeMap q)).length)) := by
  exact exists_truncated_verifier R.computableInPolyTime_schemeMap ρ' hV'

/-! ### Transfer of bad sets -/

/-- If the source verifier runs the target verifier along the reduction, then a bound
`1/(k' + 1)` on the target bad set at confidence `k' = p(n) (k + 1)` gives the bound `1/(k + 1)`
on the source bad set at confidence `k`. -/
theorem DistReduction.toOuterMeasure_coinFraction_scheme_le {L L' : DistProblem} {γ : Type}
    (R : DistReduction L L') {ρ ρ' : Polynomial ℕ}
    {V : (List Bool × ℕ) × List Bool → γ} {V' : (List Bool × ℕ) × List Bool → γ}
    (hρ : ∀ q, ρ'.eval (encScheme (R.schemeMap q)).length ≤ ρ.eval (encScheme q).length)
    (hV : ∀ q w, V (q, w) =
      V' (R.schemeMap q, w.take (ρ'.eval (encScheme (R.schemeMap q)).length)))
    (Q : Bool → γ → Prop) [∀ b, DecidablePred (Q b)] (num den n k : ℕ)
    (hB' : (L'.ens.dist (R.m n)).toOuterMeasure
      {y | ∃ b : Bool, (b = true ↔ y ∈ L'.lang) ∧
        CoinFractionGE encScheme ρ' V' (y, R.p.eval n * (k + 1)) (Q b) num den} ≤
      ((R.p.eval n * (k + 1) + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    (L.ens.dist n).toOuterMeasure
      {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        CoinFractionGE encScheme ρ V (x, k) (Q b) num den} ≤
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let B' : Set (List Bool) := {y | ∃ b : Bool, (b = true ↔ y ∈ L'.lang) ∧
    CoinFractionGE encScheme ρ' V' (y, R.p.eval n * (k + 1)) (Q b) num den}
  have hset :
      {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        CoinFractionGE encScheme ρ V (x, k) (Q b) num den} ∩
          (L.ens.dist n).support ⊆ R.f ⁻¹' B' := by
    rintro x ⟨⟨b, hb, hcf⟩, hsupp⟩
    have hlen := L.ens.length_eq n x hsupp
    have hcorrect := R.correct n x hsupp
    have hcf' := (coinFractionGE_take_iff (hρ (x, k)) (hV (x, k)) (Q b) num den).mp hcf
    refine ⟨b, ?_, ?_⟩
    · simpa only [DistReduction.schemeMap, hlen] using hb.trans hcorrect
    · simpa only [DistReduction.schemeMap, hlen] using hcf'
  calc
    (L.ens.dist n).toOuterMeasure
        {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
          CoinFractionGE encScheme ρ V (x, k) (Q b) num den} ≤
        (L.ens.dist n).toOuterMeasure (R.f ⁻¹' B') :=
      PMF.toOuterMeasure_mono _ hset
    _ ≤ ((R.p.eval n : ℕ) : ℝ≥0∞) *
        (L'.ens.dist (R.m n)).toOuterMeasure B' := R.toOuterMeasure_preimage_le n B'
    _ ≤ ((R.p.eval n : ℕ) : ℝ≥0∞) *
        ((R.p.eval n * (k + 1) + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      gcongr
    _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := DistReduction.mul_inv_mul_succ_le (R.p.eval n) k

/-- If the source verifier runs the target verifier along the reduction, then the source bad set
at length `n` has probability at most `p(n)` times that of the target bad set at length `m(n)`. -/
theorem DistReduction.toOuterMeasure_coinFraction_alg_le {L L' : DistProblem} {γ : Type}
    (R : DistReduction L L') {ρ ρ' : Polynomial ℕ}
    {V : List Bool × List Bool → γ} {V' : List Bool × List Bool → γ}
    (hρ : ∀ x, ρ'.eval (R.f x).length ≤ ρ.eval x.length)
    (hV : ∀ x w, V (x, w) = V' (R.f x, w.take (ρ'.eval (R.f x).length)))
    (Q : Bool → γ → Prop) [∀ b, DecidablePred (Q b)] (num den n : ℕ) :
    (L.ens.dist n).toOuterMeasure
      {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (Q b) num den} ≤
      ((R.p.eval n : ℕ) : ℝ≥0∞) * (L'.ens.dist (R.m n)).toOuterMeasure
        {y | ∃ b : Bool, (b = true ↔ y ∈ L'.lang) ∧
          CoinFractionGE Turing.MultiTapeTM.encBits ρ' V' y (Q b) num den} := by
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) (R.toOuterMeasure_preimage_le n _)
  rintro x ⟨⟨b, hb, hcf⟩, hsupp⟩
  refine ⟨b, hb.trans (R.correct n x hsupp), ?_⟩
  exact (coinFractionGE_take_iff (by simpa using hρ x) (hV x) (Q b) num den).mp hcf

/-! ### Closure of the errorless classes -/

/-- `AvgBPP` is closed under distributional reductions (Bogdanov–Trevisan, Lemma 18). -/
theorem DistReduction.mem_AvgBPP {L L' : DistProblem} (R : DistReduction L L')
    (h : L' ∈ AvgBPP) : L ∈ AvgBPP := by
  classical
  obtain ⟨ρ', V', hV'⟩ := h
  obtain ⟨ρ, V, hVpoly, hρ, hV⟩ := R.exists_scheme_verifier ρ' hV'.polyTime
  refine ⟨ρ, V, ⟨hVpoly, ?_, ?_⟩⟩
  · intro n x k b hx hb
    have hb' : b = true ↔ R.f x ∈ L'.lang := hb.trans (R.correct n x hx)
    have hcorrect := hV'.correct (R.m n) (R.f x) (R.p.eval n * (k + 1)) b
      (R.mem_support hx) hb'
    have hcorrect' : CoinFractionGE encScheme ρ' V' (R.schemeMap (x, k))
        (· ≠ some (!b)) 3 4 := by
      simpa only [DistReduction.schemeMap, L.ens.length_eq n x hx] using hcorrect
    exact (coinFractionGE_take_iff (hρ (x, k)) (hV (x, k))
      (· ≠ some (!b)) 3 4).mpr hcorrect'
  · intro n k
    let Q : Bool → Option Bool → Prop := fun _ v => v = none
    have hB' : (L'.ens.dist (R.m n)).toOuterMeasure
        {y | ∃ b : Bool, (b = true ↔ y ∈ L'.lang) ∧
          CoinFractionGE encScheme ρ' V' (y, R.p.eval n * (k + 1))
            (fun v => v = none) 1 4} ≤
        ((R.p.eval n * (k + 1) + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      have hfail := hV'.failure_le (R.m n) (R.p.eval n * (k + 1))
      have hset : {y | ∃ b : Bool, (b = true ↔ y ∈ L'.lang) ∧
          CoinFractionGE encScheme ρ' V' (y, R.p.eval n * (k + 1))
            (fun v => v = none) 1 4} =
          {y | CoinFractionGE encScheme ρ' V' (y, R.p.eval n * (k + 1))
            (fun v => v = none) 1 4} := by
        ext y
        constructor
        · rintro ⟨b, hb, hy⟩
          exact hy
        · intro hy
          exact ⟨decide (y ∈ L'.lang), by simp, hy⟩
      rw [hset]
      exact hfail
    have htransfer := R.toOuterMeasure_coinFraction_scheme_le hρ hV
      Q 1 4 n k hB'
    have hset : {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        CoinFractionGE encScheme ρ V (x, k) (Q b) 1 4} =
        {x | CoinFractionGE encScheme ρ V (x, k) (fun v => v = none) 1 4} := by
      ext x
      constructor
      · rintro ⟨b, hb, hx⟩
        exact hx
      · intro hx
        exact ⟨decide (x ∈ L.lang), by simp, hx⟩
    rw [hset] at htransfer
    exact htransfer

/-- A reduction transfers a randomized errorless algorithm with failure `δ` to one with failure
`p(n) δ(m(n))`. -/
theorem DistReduction.mem_AvgDeltaBPP {L L' : DistProblem} (R : DistReduction L L')
    {δ : ℕ → ℝ≥0∞} (h : L' ∈ AvgDeltaBPP δ) :
    L ∈ AvgDeltaBPP (fun n => (R.p.eval n : ℕ) * δ (R.m n)) := by
  obtain ⟨ρ', V', hV'⟩ := h
  obtain ⟨ρ, V, hVpoly, hρ, hVrun⟩ :=
    exists_truncated_verifier R.polyTime ρ' hV'.polyTime
  refine ⟨ρ, V, hVpoly, ?_, ?_⟩
  · intro n x b hx hb
    have hb' : b = true ↔ R.f x ∈ L'.lang := hb.trans (R.correct n x hx)
    have hρx : ρ'.eval (Turing.MultiTapeTM.encBits (R.f x)).length ≤
        ρ.eval (Turing.MultiTapeTM.encBits x).length := by
      simpa using hρ x
    have hVrunx : ∀ w, V (x, w) = V' (R.f x,
        w.take (ρ'.eval (Turing.MultiTapeTM.encBits (R.f x)).length)) := by
      intro w
      simpa using hVrun x w
    exact (coinFractionGE_take_iff hρx hVrunx (· ≠ some (!b)) 3 4).mpr
      (hV'.correct (R.m n) (R.f x) b (R.mem_support hx) hb')
  · intro n
    refine le_trans (PMF.toOuterMeasure_mono _ ?_)
      ((R.toOuterMeasure_preimage_le n
        {y | CoinFractionGE Turing.MultiTapeTM.encBits ρ' V' y (· = none) 1 4}).trans ?_)
    · rintro x ⟨hx, hsupp⟩
      have hρx : ρ'.eval (Turing.MultiTapeTM.encBits (R.f x)).length ≤
          ρ.eval (Turing.MultiTapeTM.encBits x).length := by
        simpa using hρ x
      have hVrunx : ∀ w, V (x, w) = V' (R.f x,
          w.take (ρ'.eval (Turing.MultiTapeTM.encBits (R.f x)).length)) := by
        intro w
        simpa using hVrun x w
      exact (coinFractionGE_take_iff hρx hVrunx (· = none) 1 4).mp hx
    · exact mul_le_mul' le_rfl (hV'.failure_le (R.m n))

/-- `AvgBPP` is closed under distributional reducibility. -/
theorem DistReducible.mem_AvgBPP {L L' : DistProblem} (h : DistReducible L L')
    (h' : L' ∈ AvgBPP) : L ∈ AvgBPP := by
  obtain ⟨R⟩ := h
  exact R.mem_AvgBPP h'

/-- If a problem hard for a class `C` is in `AvgBPP`, then `C ⊆ AvgBPP`. -/
theorem DistHard.subset_AvgBPP {C : Set DistProblem} {L : DistProblem} (h : DistHard C L)
    (hL : L ∈ AvgBPP) : C ⊆ AvgBPP := fun _ hL' => (h _ hL').mem_AvgBPP hL

/-- A problem complete for `C` is in `AvgBPP` if and only if `C ⊆ AvgBPP`. -/
theorem DistComplete.mem_AvgBPP_iff {C : Set DistProblem} {L : DistProblem}
    (h : DistComplete C L) : L ∈ AvgBPP ↔ C ⊆ AvgBPP :=
  ⟨h.2.subset_AvgBPP, fun hsub => hsub h.1⟩

/-! ### Closure of the heuristic classes -/

/-- `HeurBPP` is closed under distributional reductions (Bogdanov–Trevisan, Lemma 18). -/
theorem DistReduction.mem_HeurBPP {L L' : DistProblem} (R : DistReduction L L')
    (h : L' ∈ HeurBPP) : L ∈ HeurBPP := by
  obtain ⟨ρ', V', hV'⟩ := h
  obtain ⟨ρ, V, hVpoly, hρ, hV⟩ := R.exists_scheme_verifier ρ' hV'.polyTime
  refine ⟨ρ, V, hVpoly, ?_⟩
  intro n k
  exact R.toOuterMeasure_coinFraction_scheme_le hρ hV (fun b v => v ≠ b) 1 4 n k
    (hV'.error_le (R.m n) (R.p.eval n * (k + 1)))

/-- A reduction transfers a randomized heuristic algorithm with error `δ` to one with error
`p(n) δ(m(n))`. -/
theorem DistReduction.mem_HeurDeltaBPP {L L' : DistProblem} (R : DistReduction L L')
    {δ : ℕ → ℝ≥0∞} (h : L' ∈ HeurDeltaBPP δ) :
    L ∈ HeurDeltaBPP (fun n => (R.p.eval n : ℕ) * δ (R.m n)) := by
  obtain ⟨ρ', V', hV'⟩ := h
  obtain ⟨ρ, V, hVpoly, hρ, hV⟩ :=
    exists_truncated_verifier R.polyTime ρ' hV'.polyTime
  refine ⟨ρ, V, hVpoly, ?_⟩
  intro n
  exact (R.toOuterMeasure_coinFraction_alg_le hρ hV (fun b v => v ≠ b) 1 4 n).trans
    (mul_le_mul' le_rfl (hV'.error_le (R.m n)))

/-- `HeurBPP` is closed under distributional reducibility. -/
theorem DistReducible.mem_HeurBPP {L L' : DistProblem} (h : DistReducible L L')
    (h' : L' ∈ HeurBPP) : L ∈ HeurBPP := by
  obtain ⟨R⟩ := h
  exact R.mem_HeurBPP h'

/-- If a problem hard for a class `C` is in `HeurBPP`, then `C ⊆ HeurBPP`. -/
theorem DistHard.subset_HeurBPP {C : Set DistProblem} {L : DistProblem} (h : DistHard C L)
    (hL : L ∈ HeurBPP) : C ⊆ HeurBPP := fun _ hL' => (h _ hL').mem_HeurBPP hL

/-- A problem complete for `C` is in `HeurBPP` if and only if `C ⊆ HeurBPP`. -/
theorem DistComplete.mem_HeurBPP_iff {C : Set DistProblem} {L : DistProblem}
    (h : DistComplete C L) : L ∈ HeurBPP ↔ C ⊆ HeurBPP :=
  ⟨h.2.subset_HeurBPP, fun hsub => hsub h.1⟩

end Cslib.Complexity
