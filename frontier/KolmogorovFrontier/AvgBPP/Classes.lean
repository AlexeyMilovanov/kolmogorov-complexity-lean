/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.AvgBPPDefs
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge

/-!
# Randomized average-case classes: inclusions and amplification

Basic structure of the randomized distributional classes of Bogdanov and Trevisan. Truncating the
coin string of a verifier does not change its coin fractions; deterministic distributional classes
embed into their randomized counterparts, and worst-case `BPP` embeds into `AvgBPP` and `HeurBPP`.
Running a scheme at a polynomial confidence parameter gives a fixed-error algorithm. Majority
repetition amplifies heuristic schemes, so that every instance heavier than `1/(k + 1)` is decided
with bounded error. For errorless schemes, a threshold vote over `200 (q + 1)` independent runs
(outputting `⊥` when a third of the runs do) makes wrong answers occur with probability at most
`2 ^ (-q)`, by a Hoeffding bound for a three-valued score. Consequently `AvgBPP ⊆ HeurBPP` and
`AvgDeltaBPP δ ⊆ HeurDeltaBPP δ`, and `AvgBPP` admits a characterization with thresholds `1/8` and
`2/3`, whose converse uses a strict-majority quorum over `36` runs.

## Main definitions

* `Cslib.Complexity.heavyPromise`: instances of probability at least `1/q(n)`.
* `Cslib.Complexity.thresholdVote`, `Cslib.Complexity.repeatThresholdVote`: threshold voting
  over repeated runs of a three-valued verifier.
* `Cslib.Complexity.quorumVote`, `Cslib.Complexity.repeatQuorumVote`: strict-majority quorum over
  `36` runs.

## Main results

* `Cslib.Complexity.coinFractionGE_take_iff`: coin fractions are invariant under truncation.
* `Cslib.Complexity.AvgP_subset_AvgBPP`, `Cslib.Complexity.mem_AvgBPP_of_mem_BPP`.
* `Cslib.Complexity.HeurBPP_subset_HeurDeltaBPP`.
* `Cslib.Complexity.DistProblem.IsRandHeuristicScheme.amplify`,
  `Cslib.Complexity.heavyPromise_mem_PromiseBPP_of_mem_HeurBPP`.
* `Cslib.Complexity.card_filter_thresholdVote_eq_not_le`: concentration of threshold votes.
* `Cslib.Complexity.IsRandErrorlessScheme.amplify`: exponential amplification of errorless
  schemes (Bogdanov–Trevisan, equations (2.1)–(2.2)).
* `Cslib.Complexity.AvgBPP_subset_HeurBPP`, `Cslib.Complexity.mem_AvgBPP_iff_two_thirds`.

## References

* A. Bogdanov, L. Trevisan, *Average-case complexity*, Found. Trends TCS 2(1), 2006,
  §2.3 and §3.3.2.
-/

@[expose] public section

namespace Cslib.Complexity

open scoped ENNReal
open Turing.MultiTapeTM

/-! ### Truncation of coin strings -/

/-- If `V'` on `a` runs `V` on `b` with the first `q(|encB b|)` coins, and this many coins are
available, then the coin fractions `≥ num / den` of `V'` at `a` and of `V` at `b` agree. -/
theorem coinFractionGE_take_iff {α β γ : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {p q : Polynomial ℕ} {V' : α × List Bool → γ} {V : β × List Bool → γ}
    {a : α} {b : β} (hle : q.eval (encB b).length ≤ p.eval (enc a).length)
    (hV : ∀ w, V' (a, w) = V (b, w.take (q.eval (encB b).length)))
    (P : γ → Prop) [DecidablePred P] (num den : ℕ) :
    CoinFractionGE enc p V' a P num den ↔ CoinFractionGE encB q V b P num den := by
  let m := p.eval (enc a).length
  let k := q.eval (encB b).length
  have hmk : k ≤ m := hle
  have hcount :
      (Finset.univ.filter fun r : Fin m → Bool => P (V' (a, List.ofFn r))).card =
        2 ^ (m - k) *
          (Finset.univ.filter fun r : Fin k → Bool => P (V (b, List.ofFn r))).card := by
    simpa only [hV] using
      (Cslib.BitString.card_filter_take hmk (fun w => P (V (b, w))))
  have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
    rw [← pow_sub_mul_pow 2 hmk]
  change num * 2 ^ m ≤ den *
      (Finset.univ.filter fun r : Fin m → Bool => P (V' (a, List.ofFn r))).card ↔
    num * 2 ^ k ≤ den *
      (Finset.univ.filter fun r : Fin k → Bool => P (V (b, List.ofFn r))).card
  rw [hcount, hpow]
  constructor
  · intro h
    have h' : 2 ^ (m - k) * (num * 2 ^ k) ≤
        2 ^ (m - k) * (den *
          (Finset.univ.filter fun r : Fin k → Bool => P (V (b, List.ofFn r))).card) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    exact Nat.le_of_mul_le_mul_left h' (by positivity)
  · intro h
    have h' := Nat.mul_le_mul_left (2 ^ (m - k)) h
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'

/-- If `V'` on `a` runs `V` on `b` with the first `q(|encB b|)` coins, and this many coins are
available, then the coin fractions `≤ num / den` of `V'` at `a` and of `V` at `b` agree. -/
theorem coinFractionLE_take_iff {α β γ : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {p q : Polynomial ℕ} {V' : α × List Bool → γ} {V : β × List Bool → γ}
    {a : α} {b : β} (hle : q.eval (encB b).length ≤ p.eval (enc a).length)
    (hV : ∀ w, V' (a, w) = V (b, w.take (q.eval (encB b).length)))
    (P : γ → Prop) [DecidablePred P] (num den : ℕ) :
    CoinFractionLE enc p V' a P num den ↔ CoinFractionLE encB q V b P num den := by
  classical
  let k := q.eval (encB b).length
  let K := p.eval (enc a).length
  have hk : k ≤ K := hle
  change den * (Finset.univ.filter fun r : Fin K → Bool =>
      P (V' (a, List.ofFn r))).card ≤ num * 2 ^ K ↔
    den * (Finset.univ.filter fun r : Fin k → Bool =>
      P (V (b, List.ofFn r))).card ≤ num * 2 ^ k
  have hcard : (Finset.univ.filter fun r : Fin K → Bool =>
      P (V' (a, List.ofFn r))).card =
      2 ^ (K - k) * (Finset.univ.filter fun r : Fin k → Bool =>
        P (V (b, List.ofFn r))).card := by
    simpa only [hV] using
      (Cslib.BitString.card_filter_take hk fun w => P (V (b, w)))
  have hpow : 2 ^ (K - k) * 2 ^ k = 2 ^ K := by
    exact pow_sub_mul_pow 2 hk
  have hfactor : 0 < 2 ^ (K - k) := Nat.two_pow_pos _
  constructor
  · intro h
    have h₁ : den * (2 ^ (K - k) *
        (Finset.univ.filter fun r : Fin k → Bool =>
          P (V (b, List.ofFn r))).card) ≤ num * 2 ^ K := by
      simpa only [hcard] using h
    have h₂ : 2 ^ (K - k) *
        (den * (Finset.univ.filter fun r : Fin k → Bool =>
          P (V (b, List.ofFn r))).card) ≤
        2 ^ (K - k) * (num * 2 ^ k) := by
      calc
        _ = den * (2 ^ (K - k) *
            (Finset.univ.filter fun r : Fin k → Bool =>
              P (V (b, List.ofFn r))).card) := by ac_rfl
        _ ≤ num * (2 ^ (K - k) * 2 ^ k) := by simpa only [hpow] using h₁
        _ = _ := by ac_rfl
    have h₃ := (Nat.mul_le_mul_left_iff hfactor).mp h₂
    simpa only using h₃
  · intro h
    have h₁ : 2 ^ (K - k) *
        (den * (Finset.univ.filter fun r : Fin k → Bool =>
          P (V (b, List.ofFn r))).card) ≤
        2 ^ (K - k) * (num * 2 ^ k) :=
      (Nat.mul_le_mul_left_iff hfactor).mpr h
    have h₂ : den * (2 ^ (K - k) *
        (Finset.univ.filter fun r : Fin k → Bool =>
          P (V (b, List.ofFn r))).card) ≤ num * 2 ^ K := by
      calc
        _ = 2 ^ (K - k) *
            (den * (Finset.univ.filter fun r : Fin k → Bool =>
              P (V (b, List.ofFn r))).card) := by ac_rfl
        _ ≤ 2 ^ (K - k) * (num * 2 ^ k) := h₁
        _ = num * 2 ^ K := by rw [← hpow]; ac_rfl
    simpa only [hcard] using h₂

/-- With no coins, a coin fraction `≥ num / den` with `0 < num ≤ den` holds exactly when the
output on the empty coin string satisfies `P`. -/
theorem coinFractionGE_zero_iff {α β : Type} (enc : α ↪ List Bool)
    (V : α × List Bool → β) (a : α) (P : β → Prop) [DecidablePred P]
    {num den : ℕ} (hpos : 0 < num) (hle : num ≤ den) :
    CoinFractionGE enc 0 V a P num den ↔ P (V (a, [])) := by
  classical
  constructor
  · intro h
    by_contra hP
    simp [CoinFractionGE, hP] at h
    omega
  · intro hP
    simpa [CoinFractionGE, hP] using hle

/-- Error probability at most `1/4` implies bounded error (success probability at least `2/3`). -/
theorem boundedErrorAt_of_coinFractionLE_ne {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : CoinFractionLE enc p V a (· ≠ b) 1 4) :
    BoundedErrorAt enc p V a b := by
  classical
  let m := p.eval (enc a).length
  have h' : 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
      V (a, List.ofFn r) ≠ b).card ≤ 2 ^ m := by
    simpa [CoinFractionLE, m] using h
  simpa [BoundedErrorAt, m] using
    Cslib.BitString.two_mul_two_pow_le_of_four_mul_card_filter_not_le
      (m := m) (g := fun r => V (a, List.ofFn r) = b) h'

/-- Error probability below `1/4` implies bounded error (success probability at least `2/3`). -/
theorem boundedErrorAt_of_not_coinFractionGE_ne {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : ¬ CoinFractionGE enc p V a (· ≠ b) 1 4) :
    BoundedErrorAt enc p V a b := by
  have hLE : CoinFractionLE enc p V a (· ≠ b) 1 4 := by
    unfold CoinFractionGE at h
    unfold CoinFractionLE
    exact Nat.le_of_lt (Nat.not_le.mp h)
  exact boundedErrorAt_of_coinFractionLE_ne hLE

/-! ### Basic inclusions -/

/-- A deterministic errorless scheme is a randomized errorless scheme: `AvgP ⊆ AvgBPP`. -/
theorem AvgP_subset_AvgBPP : AvgP ⊆ AvgBPP := by
  classical
  rintro L ⟨A, hA⟩
  let V : (List Bool × ℕ) × List Bool → Option Bool := fun q => A q.1
  refine ⟨0, V, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hA.polyTime.comp (ComputableInPolyTime.fst encScheme encBits)
  · intro n x k b hx hb
    rw [coinFractionGE_zero_iff encScheme V (x, k) (· ≠ some (!b))
      (by decide : 0 < 3) (by decide : 3 ≤ 4)]
    dsimp [V]
    intro hwrong
    have hc := hA.correct n x k (!b) hx hwrong
    cases b <;> simp_all
  · intro n k
    have hs : {x | CoinFractionGE encScheme 0 V (x, k) (· = none) 1 4} =
        {x | A (x, k) = none} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [coinFractionGE_zero_iff encScheme V (x, k) (· = none)
        (by decide : 0 < 1) (by decide : 1 ≤ 4)]
    rw [hs]
    exact hA.failure_le n k

/-- A deterministic heuristic scheme is a randomized heuristic scheme: `HeurP ⊆ HeurBPP`. -/
theorem HeurP_subset_HeurBPP : HeurP ⊆ HeurBPP := by
  classical
  rintro L ⟨A, hA⟩
  refine ⟨0, fun z => A z.1, ?_⟩
  refine ⟨?_, ?_⟩
  · exact hA.polyTime.comp (ComputableInPolyTime.fst encScheme Turing.MultiTapeTM.encBits)
  · intro n k
    refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hA.error_le n k)
    rintro x ⟨hbad, _hsupp⟩
    rcases hbad with ⟨b, hb, hbad⟩
    change ¬ (A (x, k) = true ↔ x ∈ L.lang)
    have hwrong : A (x, k) ≠ b := by
      intro heq
      have hnot : ¬ CoinFractionGE encScheme (0 : Polynomial ℕ)
          (fun z => A z.1) (x, k) (· ≠ b) 1 4 := by
        simp [CoinFractionGE, heq]
      exact hnot hbad
    intro hcorrect
    apply hwrong
    have hbA : b = true ↔ A (x, k) = true := hb.trans hcorrect.symm
    cases b <;> cases A (x, k) <;> simp_all

/-- A deterministic errorless algorithm with failure `δ` is a randomized one:
`AvgDeltaP δ ⊆ AvgDeltaBPP δ`. -/
theorem AvgDeltaP_subset_AvgDeltaBPP (δ : ℕ → ℝ≥0∞) : AvgDeltaP δ ⊆ AvgDeltaBPP δ := by
  rintro L ⟨A, hA⟩
  refine ⟨0, fun q => A q.1, ⟨?_, ?_, ?_⟩⟩
  · exact hA.polyTime.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  · intro n x b hx hb
    apply (coinFractionGE_zero_iff Turing.MultiTapeTM.encBits
      (fun q : List Bool × List Bool => A q.1) x (fun y => y ≠ some (!b))
      (by decide) (by decide)).2
    intro hwrong
    have hcorrect := hA.correct n x (!b) hx hwrong
    cases b <;> simp_all
  · intro n
    have hset :
        {x | CoinFractionGE Turing.MultiTapeTM.encBits 0
          (fun q : List Bool × List Bool => A q.1) x (· = none) 1 4} =
          {x | A x = none} := by
      ext x
      simpa using
        (coinFractionGE_zero_iff Turing.MultiTapeTM.encBits
          (fun q : List Bool × List Bool => A q.1) x (· = none) (by decide) (by decide))
    rw [hset]
    exact hA.failure_le n

/-- A deterministic heuristic algorithm with error `δ` is a randomized one:
`HeurDeltaP δ ⊆ HeurDeltaBPP δ`. -/
theorem HeurDeltaP_subset_HeurDeltaBPP (δ : ℕ → ℝ≥0∞) : HeurDeltaP δ ⊆ HeurDeltaBPP δ := by
  rintro L ⟨A, hA⟩
  refine ⟨0, fun q : List Bool × List Bool => A q.1, ?_, ?_⟩
  · exact hA.polyTime.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  · intro n
    refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hA.error_le n)
    rintro x ⟨⟨b, hb, herr⟩, hsupp⟩
    have herr' : A x ≠ b := by
      intro heq
      subst b
      simp [CoinFractionGE] at herr
    refine ?_
    intro hcorrect
    apply herr'
    by_cases hm : x ∈ L.lang
    · have hb' : b = true := hb.mpr hm
      subst b
      exact hcorrect.mpr hm
    · have hb' : b = false := by cases b <;> simp_all
      subst b
      have ha' : A x = false := by
        cases ha : A x <;> simp_all
      exact ha'

/-- A language in `BPP`, paired with any ensemble, is in `AvgBPP`. -/
theorem mem_AvgBPP_of_mem_BPP {L : DistProblem}
    (h : L.lang ∈ BPP Turing.MultiTapeTM.encBits) : L ∈ AvgBPP := by
  classical
  obtain ⟨p₀, V₀, hV₀, hdec⟩ :=
    (mem_BPP_iff_forall_decidesWithErrorExponent.mp h) 3
  have hdec' : ∀ x, (x ∈ L.lang → ErrorExponentAt Turing.MultiTapeTM.encBits 3 p₀ V₀ x true) ∧
      (x ∉ L.lang → ErrorExponentAt Turing.MultiTapeTM.encBits 3 p₀ V₀ x false) := by
    intro x
    simpa [DecidesWithErrorExponent, PromiseProblem.SolvesWithErrorExponent,
      PromiseProblem.ofSet] using hdec x
  have hgood : ∀ x b, (b = true ↔ x ∈ L.lang) →
      CoinFractionGE Turing.MultiTapeTM.encBits p₀ V₀ x (· = b) 3 4 := by
    intro x b hb
    let m := p₀.eval (Turing.MultiTapeTM.encBits x).length
    have hwrong : ErrorExponentAt Turing.MultiTapeTM.encBits 3 p₀ V₀ x b := by
      cases b with
      | false => exact (hdec' x).2 (by simpa using hb)
      | true => exact (hdec' x).1 (hb.mp rfl)
    have hwrongCount : 8 * (Finset.univ.filter fun r : Fin m → Bool =>
        V₀ (x, List.ofFn r) ≠ b).card ≤ 2 ^ m := by
      cases b <;> simpa [ErrorExponentAt, m, Polynomial.eval_ofNat] using hwrong
    have hpartition :
        (Finset.univ.filter fun r : Fin m → Bool => V₀ (x, List.ofFn r) = b).card +
          (Finset.univ.filter fun r : Fin m → Bool => V₀ (x, List.ofFn r) ≠ b).card =
            2 ^ m := by
      simpa [Fintype.card_fun] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m → Bool)))
          (p := fun r => V₀ (x, List.ofFn r) = b))
    change 3 * 2 ^ m ≤ 4 *
      (Finset.univ.filter fun r : Fin m → Bool => V₀ (x, List.ofFn r) = b).card
    omega
  obtain ⟨ρ, V₁, hV₁, hρ, hV₁run⟩ :=
    exists_truncated_verifier (ComputableInPolyTime.fst encBits encUnary) p₀ hV₀
  refine ⟨ρ, fun z => some (V₁ z), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (ComputableInPolyTime.optionSome encBool).comp hV₁
  · intro n x k b hx hb
    have hle : p₀.eval (encBits x).length ≤ ρ.eval (encScheme (x, k)).length := by
      simpa using hρ (x, k)
    have hrun : ∀ w, V₁ ((x, k), w) = V₀ (x, w.take (p₀.eval (encBits x).length)) := by
      intro w
      simpa using hV₁run (x, k) w
    have hsource : CoinFractionGE encBits p₀ V₀ x
        (fun v => some v ≠ some (!b)) 3 4 := by
      simpa using hgood x b hb
    change CoinFractionGE encScheme ρ V₁ (x, k)
      (fun v => some v ≠ some (!b)) 3 4
    exact (coinFractionGE_take_iff hle hrun (fun v => some v ≠ some (!b)) 3 4).mpr hsource
  · intro n k
    have hset : {x | CoinFractionGE encScheme ρ (fun z => some (V₁ z)) (x, k)
        (· = none) 1 4} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      constructor
      · intro hx
        have hbound : 2 ^ ρ.eval (encScheme (x, k)).length ≤ 0 := by
          simp [CoinFractionGE] at hx
        have hpos : 0 < 2 ^ ρ.eval (encScheme (x, k)).length := Nat.two_pow_pos _
        omega
      · intro hx
        cases hx
    rw [hset]
    simp

/-- A language in `BPP`, paired with any ensemble, is in `HeurBPP`. -/
theorem mem_HeurBPP_of_mem_BPP {L : DistProblem}
    (h : L.lang ∈ BPP Turing.MultiTapeTM.encBits) : L ∈ HeurBPP := by
  classical
  obtain ⟨p, V, hVpoly, hdec⟩ :=
    (mem_BPP_iff_forall_decidesWithErrorExponent.mp h) (3 : Polynomial ℕ)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : List Bool × ℕ => z.1) encScheme Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  obtain ⟨ρ, V', hV'poly, hρ, hV'run⟩ := exists_truncated_verifier hf p hVpoly
  refine ⟨ρ, V', hV'poly, ?_⟩
  intro n k
  have hbad : {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
      CoinFractionGE encScheme ρ V' (x, k) (· ≠ b) 1 4} = ∅ := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨b, hb, hcoin⟩
      have hρx : p.eval (Turing.MultiTapeTM.encBits x).length ≤
          ρ.eval (encScheme (x, k)).length := by
        simpa using hρ (x, k)
      have hrunx : ∀ w, V' ((x, k), w) =
          V (x, w.take (p.eval (Turing.MultiTapeTM.encBits x).length)) := by
        intro w
        simpa using hV'run (x, k) w
      have hbase : ¬ CoinFractionGE Turing.MultiTapeTM.encBits p V x (· ≠ b) 1 4 := by
        intro hlarge
        have hdecx : (x ∈ L.lang → ErrorExponentAt Turing.MultiTapeTM.encBits
            (3 : Polynomial ℕ) p V x true) ∧
            (x ∉ L.lang → ErrorExponentAt Turing.MultiTapeTM.encBits
              (3 : Polynomial ℕ) p V x false) := by
          exact hdec x
        have he : ErrorExponentAt Turing.MultiTapeTM.encBits
            (3 : Polynomial ℕ) p V x b := by
          by_cases hx' : x ∈ L.lang
          · have hb' : b = true := hb.mpr hx'
            subst b
            exact hdecx.1 hx'
          · have hb' : b = false := by
              cases b <;> simp_all
            subst b
            exact hdecx.2 hx'
        have hsmall : 8 * (Finset.univ.filter fun r : Fin
            (p.eval (Turing.MultiTapeTM.encBits x).length) → Bool =>
            V (x, List.ofFn r) = !b).card ≤
            2 ^ p.eval (Turing.MultiTapeTM.encBits x).length := by
          have he' := he
          rw [ErrorExponentAt, Polynomial.eval_ofNat] at he'
          norm_num at he'
          exact he'
        have hcard : (Finset.univ.filter fun r : Fin
            (p.eval (Turing.MultiTapeTM.encBits x).length) → Bool =>
            V (x, List.ofFn r) ≠ b).card =
            (Finset.univ.filter fun r : Fin
              (p.eval (Turing.MultiTapeTM.encBits x).length) → Bool =>
              V (x, List.ofFn r) = !b).card := by
          congr 1
          ext r
          cases b <;> cases V (x, List.ofFn r) <;> simp
        have hlarge' : 2 ^ p.eval (Turing.MultiTapeTM.encBits x).length ≤ 4 *
            (Finset.univ.filter fun r : Fin
              (p.eval (Turing.MultiTapeTM.encBits x).length) → Bool =>
              V (x, List.ofFn r) = !b).card := by
          change 1 * 2 ^ p.eval (Turing.MultiTapeTM.encBits x).length ≤
          4 * (Finset.univ.filter fun r : Fin
            (p.eval (Turing.MultiTapeTM.encBits x).length) → Bool =>
              V (x, List.ofFn r) ≠ b).card at hlarge
          simp only [one_mul] at hlarge
          rw [hcard] at hlarge
          exact hlarge
        have hpow : 0 < 2 ^ p.eval (Turing.MultiTapeTM.encBits x).length :=
          Nat.two_pow_pos _
        omega
      exact hbase ((coinFractionGE_take_iff hρx hrunx (· ≠ b) 1 4).mp hcoin)
    · simp
  rw [hbad]
  simp

/-! ### Schemes at a polynomial confidence parameter -/

/-- Running a randomized heuristic scheme at confidence `k = q(n)` gives a randomized heuristic
algorithm with error `1/(q(n) + 1)`. -/
theorem HeurBPP_subset_HeurDeltaBPP (q : Polynomial ℕ) :
    HeurBPP ⊆ HeurDeltaBPP (fun n => ((q.eval n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  rintro L ⟨ρ, V, hV⟩
  let f : List Bool → List Bool × ℕ := fun x => (x, q.eval x.length)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits encScheme := by
    unfold f encScheme
    fun_prop
  obtain ⟨ρ', V', hV', hρ, hV'run⟩ :=
    exists_truncated_verifier hf ρ hV.polyTime
  refine ⟨ρ', V', hV', ?_⟩
  intro n
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hV.error_le n (q.eval n))
  rintro x ⟨hx, hsupp⟩
  rcases hx with ⟨b, hb, herr⟩
  refine ⟨b, hb, ?_⟩
  have hn : x.length = n := L.ens.length_eq n x hsupp
  have hρ' : ρ.eval (encScheme (x, q.eval n)).length ≤ ρ'.eval x.length := by
    simpa [f, hn] using hρ x
  have hV'run' : ∀ w, V' (x, w) = V ((x, q.eval n),
      w.take (ρ.eval (encScheme (x, q.eval n)).length)) := by
    intro w
    simpa [f, hn] using hV'run x w
  exact (coinFractionGE_take_iff hρ' hV'run' (· ≠ b) 1 4).mp herr

/-- Running a randomized errorless scheme at confidence `k = q(n)` gives a randomized errorless
algorithm with failure `1/(q(n) + 1)`. -/
theorem AvgBPP_subset_AvgDeltaBPP (q : Polynomial ℕ) :
    AvgBPP ⊆ AvgDeltaBPP (fun n => ((q.eval n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  rintro L ⟨ρ, V, hV⟩
  let f : List Bool → List Bool × ℕ := fun x => (x, q.eval x.length)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits encScheme := by
    unfold f encScheme
    fun_prop
  obtain ⟨ρ', V', hV', hρ, hV'run⟩ :=
    exists_truncated_verifier hf ρ hV.polyTime
  refine ⟨ρ', V', hV', ?_, ?_⟩
  · intro n x b hx hb
    have hn : x.length = n := L.ens.length_eq n x hx
    have hρ' : ρ.eval (encScheme (x, q.eval n)).length ≤ ρ'.eval x.length := by
      simpa [f, hn] using hρ x
    have hV'run' : ∀ w, V' (x, w) = V ((x, q.eval n),
        w.take (ρ.eval (encScheme (x, q.eval n)).length)) := by
      intro w
      simpa [f, hn] using hV'run x w
    exact (coinFractionGE_take_iff hρ' hV'run' (· ≠ some (!b)) 3 4).mpr
      (hV.correct n x (q.eval n) b hx hb)
  · intro n
    refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hV.failure_le n (q.eval n))
    rintro x ⟨hx, hsupp⟩
    have hn : x.length = n := L.ens.length_eq n x hsupp
    have hρ' : ρ.eval (encScheme (x, q.eval n)).length ≤ ρ'.eval x.length := by
      simpa [f, hn] using hρ x
    have hV'run' : ∀ w, V' (x, w) = V ((x, q.eval n),
        w.take (ρ.eval (encScheme (x, q.eval n)).length)) := by
      intro w
      simpa [f, hn] using hV'run x w
    exact (coinFractionGE_take_iff hρ' hV'run' (· = none) 1 4).mp hx

/-! ### Amplification of heuristic schemes and heavy instances -/

/-- Majority amplification of a randomized heuristic scheme: there is a polynomial-time verifier
whose error is at most `2 ^ (-q)` on all instances outside a set of probability at most
`1/(k + 1)`. -/
theorem DistProblem.IsRandHeuristicScheme.amplify {L : DistProblem} {ρ : Polynomial ℕ}
    {V : (List Bool × ℕ) × List Bool → Bool} (hV : L.IsRandHeuristicScheme ρ V)
    (q : Polynomial ℕ) :
    ∃ (ρ' : Polynomial ℕ) (V' : (List Bool × ℕ) × List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V'
        (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBool ∧
      ∀ n k, (L.ens.dist n).toOuterMeasure
        {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
          ¬ ErrorExponentAt encScheme q ρ' V' (x, k) b} ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  refine ⟨12 * q * ρ, repeatMajority encScheme (6 * q) ρ V,
    computableInPolyTime_repeatMajority hV.polyTime (6 * q) ρ, ?_⟩
  intro n k
  refine ((L.ens.dist n).toOuterMeasure_mono ?_).trans (hV.error_le n k)
  intro x hx
  rcases hx.1 with ⟨b, hb, hbad⟩
  refine ⟨b, hb, ?_⟩
  have hnotBound : ¬ BoundedErrorAt encScheme ρ V (x, k) b := by
    intro hBound
    exact hbad (hBound.repeatMajority q)
  have hlarge : CoinFractionGE encScheme ρ V (x, k) (· ≠ b) 1 4 := by
    by_contra hsmall
    exact hnotBound (boundedErrorAt_of_not_coinFractionGE_ne hsmall)
  exact hlarge

/-- A randomized heuristic scheme has bounded error at confidence `k` on every instance of
probability greater than `1/(k + 1)`. -/
theorem DistProblem.IsRandHeuristicScheme.boundedErrorAt_of_lt {L : DistProblem}
    {ρ : Polynomial ℕ} {V : (List Bool × ℕ) × List Bool → Bool}
    (hV : L.IsRandHeuristicScheme ρ V) {x : List Bool} {k : ℕ} {b : Bool}
    (hb : b = true ↔ x ∈ L.lang)
    (hx : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < L.ens.dist x.length x) :
    BoundedErrorAt encScheme ρ V (x, k) b := by
  have hnot : ¬ CoinFractionGE encScheme ρ V (x, k) (· ≠ b) 1 4 := by
    intro herr
    have hbad : x ∈ {y | ∃ b' : Bool, (b' = true ↔ y ∈ L.lang) ∧
        CoinFractionGE encScheme ρ V (y, k) (· ≠ b') 1 4} := ⟨b, hb, herr⟩
    have hmass : L.ens.dist x.length x ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      calc
        L.ens.dist x.length x = (L.ens.dist x.length).toOuterMeasure {x} := by
          rw [PMF.toOuterMeasure_apply_singleton]
        _ ≤ (L.ens.dist x.length).toOuterMeasure
            {y | ∃ b' : Bool, (b' = true ↔ y ∈ L.lang) ∧
              CoinFractionGE encScheme ρ V (y, k) (· ≠ b') 1 4} := by
          apply PMF.toOuterMeasure_mono
          intro y hy
          rcases hy with ⟨hyx, _⟩
          subst y
          exact hbad
        _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := hV.error_le x.length k
    exact (not_lt_of_ge hmass) hx
  classical
  let m := ρ.eval (encScheme (x, k)).length
  have herrCount : 4 * (Finset.univ.filter fun r : Fin m → Bool =>
      V ((x, k), List.ofFn r) ≠ b).card < 2 ^ m := by
    by_contra h
    have h' : 2 ^ m ≤ 4 * (Finset.univ.filter fun r : Fin m → Bool =>
        V ((x, k), List.ofFn r) ≠ b).card := by omega
    apply hnot
    simpa [CoinFractionGE, m] using h'
  have hpartition :
      (Finset.univ.filter fun r : Fin m → Bool => V ((x, k), List.ofFn r) = b).card +
        (Finset.univ.filter fun r : Fin m → Bool => V ((x, k), List.ofFn r) ≠ b).card =
          2 ^ m := by
    simpa [Fintype.card_fun] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m → Bool)))
        (p := fun r => V ((x, k), List.ofFn r) = b))
  change 2 * 2 ^ m ≤ 3 *
    (Finset.univ.filter fun r : Fin m → Bool => V ((x, k), List.ofFn r) = b).card
  omega

/-- The promise problem of the `1/q(n)`-heavy instances of a distributional problem: yes-instances
are members of the language, no-instances are non-members, and both have probability at least
`1/q(|x|)` at their length. -/
def heavyPromise (L : DistProblem) (q : Polynomial ℕ) : PromiseProblem (List Bool) where
  yes := {x | x ∈ L.lang ∧ ((q.eval x.length : ℕ) : ℝ≥0∞)⁻¹ ≤ L.ens.dist x.length x}
  no := {x | x ∉ L.lang ∧ ((q.eval x.length : ℕ) : ℝ≥0∞)⁻¹ ≤ L.ens.dist x.length x}
  disjoint := Set.disjoint_left.mpr fun _ hy hn => hn.1 hy.1

/-- For a problem in `HeurBPP`, the heavy instances form a promise problem in `PromiseBPP`. -/
theorem heavyPromise_mem_PromiseBPP_of_mem_HeurBPP {L : DistProblem} (hL : L ∈ HeurBPP)
    (q : Polynomial ℕ) :
    heavyPromise L q ∈ PromiseBPP Turing.MultiTapeTM.encBits := by
  classical
  obtain ⟨ρ, V, hV⟩ := hL
  let f : List Bool → List Bool × ℕ := fun x => (x, q.eval x.length)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits encScheme := by
    unfold f encScheme
    fun_prop
  obtain ⟨P, V', hV'poly, hlen, hrun⟩ := exists_truncated_verifier hf ρ hV.polyTime
  refine ⟨P, V', hV'poly, ?_⟩
  intro x
  constructor
  · intro hx
    have hheavy : ((q.eval x.length : ℕ) : ℝ≥0∞)⁻¹ ≤ L.ens.dist x.length x := hx.2
    have hthreshold : ((q.eval x.length + 1 : ℕ) : ℝ≥0∞)⁻¹ <
        L.ens.dist x.length x := by
      exact (ENNReal.inv_lt_inv' (by exact_mod_cast Nat.lt_succ_self (q.eval x.length))).trans_le
        hheavy
    have hbase := hV.boundedErrorAt_of_lt (x := x) (k := q.eval x.length) (b := true)
      (by simp [hx.1]) hthreshold
    have hlen' : ρ.eval (encScheme (x, q.eval x.length)).length ≤
        P.eval (Turing.MultiTapeTM.encBits x).length := by
      simpa [f] using hlen x
    have hrun' : ∀ w, V' (x, w) = V ((x, q.eval x.length),
        w.take (ρ.eval (encScheme (x, q.eval x.length)).length)) := by
      intro w
      simpa [f] using hrun x w
    rw [boundedErrorAt_iff_coinFractionGE] at hbase ⊢
    exact (coinFractionGE_take_iff hlen' hrun' (· = true) 2 3).mpr hbase
  · intro hx
    have hheavy : ((q.eval x.length : ℕ) : ℝ≥0∞)⁻¹ ≤ L.ens.dist x.length x := hx.2
    have hthreshold : ((q.eval x.length + 1 : ℕ) : ℝ≥0∞)⁻¹ <
        L.ens.dist x.length x := by
      exact (ENNReal.inv_lt_inv' (by exact_mod_cast Nat.lt_succ_self (q.eval x.length))).trans_le
        hheavy
    have hbase := hV.boundedErrorAt_of_lt (x := x) (k := q.eval x.length) (b := false)
      (by simp [hx.1]) hthreshold
    have hlen' : ρ.eval (encScheme (x, q.eval x.length)).length ≤
        P.eval (Turing.MultiTapeTM.encBits x).length := by
      simpa [f] using hlen x
    have hrun' : ∀ w, V' (x, w) = V ((x, q.eval x.length),
        w.take (ρ.eval (encScheme (x, q.eval x.length)).length)) := by
      intro w
      simpa [f] using hrun x w
    rw [boundedErrorAt_iff_coinFractionGE] at hbase ⊢
    exact (coinFractionGE_take_iff hlen' hrun' (· = false) 2 3).mpr hbase

/-! ### Threshold voting -/

/-- The threshold vote of a list of three-valued answers: `⊥` if at least a third of the answers
are `⊥`; otherwise the strictly more frequent Boolean answer, and `⊥` on a tie. -/
def thresholdVote (os : List (Option Bool)) : Option Bool :=
  if decide (os.length ≤ 3 * os.count none) then none
  else if decide (os.count (some false) < os.count (some true)) then some true
  else if decide (os.count (some true) < os.count (some false)) then some false
  else none

/-- The threshold vote is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdVote :
    Turing.MultiTapeTM.ComputableInPolyTime thresholdVote
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
  unfold thresholdVote
  fun_prop

/-- Run `V` on `R(|enc a|)` consecutive rows of width `ρ(|enc a|)` of the coin string and take the
threshold vote of the answers. -/
def repeatThresholdVote {α : Type} (enc : α ↪ List Bool) (R ρ : Polynomial ℕ)
    (V : α × List Bool → Option Bool) (x : α × List Bool) : Option Bool :=
  thresholdVote
    (repeatVotes (R.eval (enc x.1).length) (ρ.eval (enc x.1).length) V x)

/-- Repeated threshold voting of a polynomial-time verifier is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_repeatThresholdVote {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Option Bool}
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
    (R ρ : Polynomial ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (repeatThresholdVote enc R ρ V)
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
  unfold repeatThresholdVote repeatVotes
  fun_prop

/-- On a full coin string, repeated threshold voting is the threshold vote of the answers of `V`
on the blocks of the coin string. -/
theorem repeatThresholdVote_ofFn {α : Type} {enc : α ↪ List Bool} {R ρ : Polynomial ℕ}
    {V : α × List Bool → Option Bool} (a : α)
    (w : Cslib.BitString (R.eval (enc a).length * ρ.eval (enc a).length)) :
    repeatThresholdVote enc R ρ V (a, List.ofFn w) =
      thresholdVote (List.ofFn fun i : Fin (R.eval (enc a).length) =>
        V (a, List.ofFn (Cslib.BitString.block w i))) := by
  rw [repeatThresholdVote, repeatVotes_ofFn]

/-- If the no-answer rate is at least `2/5`, the probability of a wrong threshold vote after
`200 (e + 1)` independent blocks is at most `2 ^ (-e)`. -/
private theorem thresholdVote_wrong_card_le_of_none_rate_ge
    {m e : ℕ} (f : Cslib.BitString m → Option Bool) (b : Bool)
    (hnone : (2 / 5 : ℝ) ≤
      ((Finset.univ.filter fun r : Cslib.BitString m => f r = none).card : ℝ) /
        (2 : ℝ) ^ m) :
    ((Cslib.Probability.PMF.pi
      (fun _ : Fin (200 * (e + 1)) =>
        Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m))).toOuterMeasure
      {ω | thresholdVote (List.ofFn fun i : Fin (200 * (e + 1)) => f (ω i)) = some (!b)}).toReal
        ≤ (1 / 2 : ℝ) ^ e := by
  classical
  let R : ℕ := 200 * (e + 1)
  let Ω := Cslib.BitString m
  let p : Fin R → PMF Ω :=
    fun _ => Cslib.Probability.PMF.uniformOfFintype Ω
  let sN : Ω → ℝ := fun r => if f r = none then 1 else 0
  let beta : ℝ :=
    ((Finset.univ.filter fun r : Ω => f r = none).card : ℝ) / (2 : ℝ) ^ m
  have hsingle : ∀ i : Fin R,
      (∑ r : Ω, (p i r).toReal * sN r) = beta := by
    intro i
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rw [Fintype.expect_eq_sum_div_card]
    simp [Ω, sN, beta, Finset.sum_boole]
  have hmean :
      (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sN r) = (R : ℝ) * beta := by
    simp [hsingle, Fintype.card_fin]
  have hscore : ∀ i : Fin R, ∀ r : Ω, r ∈ (p i).support → sN r ∈ Set.Icc 0 1 := by
    intro i r hr
    simp only [sN]
    split <;> norm_num
  have hrate : (2 / 5 : ℝ) ≤ beta := by
    simpa [beta] using hnone
  have hmeanGap : (R : ℝ) / 3 ≤ (R : ℝ) * beta - (R : ℝ) * (1 / 15 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hrate (by positivity : (0 : ℝ) ≤ (R : ℝ))
    nlinarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    p (fun _ : Fin R => sN) hscore (γ := (1 / 15 : ℝ)) (by norm_num)
  have hsubset : ∀ ω : Fin R → Ω,
      thresholdVote (List.ofFn fun i : Fin R => f (ω i)) = some (!b) →
        (∑ i : Fin R, sN (ω i)) ≤
          (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sN r) -
            Fintype.card (Fin R) * (1 / 15 : ℝ) := by
    intro ω hwrong
    let os := List.ofFn fun i : Fin R => f (ω i)
    have hnot : ¬ os.length ≤ 3 * os.count none := by
      intro hlen
      change thresholdVote os = some (!b) at hwrong
      simp [thresholdVote, hlen] at hwrong
    have hcount : 3 * os.count none < R := by
      have hlt := Nat.lt_of_not_ge hnot
      have hoslen : os.length = R := by
        change (List.ofFn (fun i : Fin R => f (ω i))).length = R
        simp only [List.length_ofFn]
      rw [hoslen] at hlt
      exact hlt
    have hcountR : (os.count none : ℝ) ≤ (R : ℝ) / 3 := by
      have hltR : (3 : ℝ) * (os.count none : ℝ) < (R : ℝ) := by
        exact_mod_cast hcount
      nlinarith
    have hsum : (∑ i : Fin R, sN (ω i)) = (os.count none : ℝ) := by
      have hsum' : (∑ i : Fin R, sN (ω i)) =
          ((Finset.univ.filter fun i : Fin R => f (ω i) = none).card : ℝ) := by
        simp [sN, Finset.sum_boole]
      have hcountEq : os.count none =
          (Finset.univ.filter fun i : Fin R => f (ω i) = none).card := by
        change (List.ofFn (fun i : Fin R => f (ω i))).countP (fun x => x == none) = _
        rw [List.countP_ofFn]
        simp only [beq_iff_eq]
      rw [hcountEq]
      exact hsum'
    calc
      (∑ i : Fin R, sN (ω i)) = (os.count none : ℝ) := hsum
      _ ≤ (R : ℝ) / 3 := hcountR
      _ ≤ (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sN r) -
            Fintype.card (Fin R) * (1 / 15 : ℝ) := by
        rw [hmean, Fintype.card_fin]
        exact hmeanGap
  have hdecay : Real.exp (-2 * (R : ℝ) * (1 / 15 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ e := by
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hhalf : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).2 hexp
      simpa [Real.exp_neg, one_div] using hinv
    have hrateExp : -2 * (R : ℝ) * (1 / 15 : ℝ) ^ 2 ≤ -(e : ℝ) - 1 := by
      have hR : (R : ℝ) = 200 * ((e : ℝ) + 1) := by
        dsimp [R]
        push_cast
        ring
      rw [hR]
      nlinarith
    have hpowExp : Real.exp (-(e : ℝ) - 1) = Real.exp (-1 : ℝ) ^ (e + 1) := by
      have harg : -(e : ℝ) - 1 = ((e + 1 : ℕ) : ℝ) * (-1 : ℝ) := by push_cast; ring
      rw [harg, Real.exp_natCast_mul]
    have hpow : Real.exp (-(e : ℝ) - 1) ≤ (1 / 2 : ℝ) ^ (e + 1) := by
      rw [hpowExp]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hhalf _
    have hdec : (1 / 2 : ℝ) ^ (e + 1) ≤ (1 / 2 : ℝ) ^ e := by
      rw [pow_succ]
      have hpowNonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) hpowNonneg
      simpa using hmul
    exact (Real.exp_le_exp.mpr hrateExp).trans (hpow.trans hdec)
  calc
    ((Cslib.Probability.PMF.pi
        (fun _ : Fin (200 * (e + 1)) =>
          Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m))).toOuterMeasure
        {ω | thresholdVote (List.ofFn fun i : Fin (200 * (e + 1)) => f (ω i)) = some (!b)}).toReal
        ≤ ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | ∑ i : Fin R, sN (ω i) ≤
            (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sN r) -
              Fintype.card (Fin R) * (1 / 15 : ℝ)}).toReal := by
      apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      apply PMF.toOuterMeasure_mono
      intro ω hω
      change (∑ i : Fin R, sN (ω i)) ≤
        (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sN r) -
          Fintype.card (Fin R) * (1 / 15 : ℝ)
      simpa [R, p] using hsubset ω hω.1
    _ ≤ Real.exp (-2 * Fintype.card (Fin R) * (1 / 15 : ℝ) ^ 2) := by
      simpa [Fintype.card_fin] using hhoeff
    _ ≤ (1 / 2 : ℝ) ^ e := by
      simpa [Fintype.card_fin] using hdecay

/-- If the no-answer rate is below `2/5` and the wrong-answer rate is at most `1/4`, the
probability of a wrong threshold vote after `200 (e + 1)` independent blocks is at most
`2 ^ (-e)`. -/
private theorem thresholdVote_wrong_card_le_of_none_rate_lt
    {m e : ℕ} (f : Cslib.BitString m → Option Bool) (b : Bool)
    (hcorr : 3 * 2 ^ m ≤ 4 * (Finset.univ.filter fun r => f r ≠ some (!b)).card)
    (hnone : ((Finset.univ.filter fun r : Cslib.BitString m => f r = none).card : ℝ) /
      (2 : ℝ) ^ m < 2 / 5) :
    ((Cslib.Probability.PMF.pi
      (fun _ : Fin (200 * (e + 1)) =>
        Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m))).toOuterMeasure
      {ω | thresholdVote (List.ofFn fun i : Fin (200 * (e + 1)) => f (ω i)) = some (!b)}).toReal
        ≤ (1 / 2 : ℝ) ^ e := by
  classical
  let R : ℕ := 200 * (e + 1)
  let Ω := Cslib.BitString m
  let p : Fin R → PMF Ω :=
    fun _ => Cslib.Probability.PMF.uniformOfFintype Ω
  let sM : Ω → ℝ := fun r =>
    (if f r ≠ some (!b) then 1 else 0) -
      (if f r = none then (1 / 2 : ℝ) else 0)
  let badCount : ℝ :=
    (Finset.univ.filter fun r : Ω => f r ≠ some (!b)).card
  let noneCount : ℝ :=
    (Finset.univ.filter fun r : Ω => f r = none).card
  let beta : ℝ := (badCount - noneCount / 2) / (2 : ℝ) ^ m
  have hbadPop :
      (∑ r : Ω, if f r ≠ some (!b) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun r : Ω => f r ≠ some (!b)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hnonePop :
      (∑ r : Ω, if f r = none then (1 / 2 : ℝ) else 0) =
        ((Finset.univ.filter fun r : Ω => f r = none).card : ℝ) / 2 := by
    calc
      _ = (∑ r : Ω, if f r = none then (1 : ℝ) else 0) / 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r hr
        split_ifs <;> norm_num
      _ = _ := by simp [Finset.sum_boole]
  have hsumPop :
      (∑ r : Ω, sM r) =
        ((Finset.univ.filter fun r : Ω => f r ≠ some (!b)).card : ℝ) -
          ((Finset.univ.filter fun r : Ω => f r = none).card : ℝ) / 2 := by
    simp only [sM, Finset.sum_sub_distrib]
    rw [hbadPop, hnonePop]
  have hsingle : ∀ i : Fin R,
      (∑ r : Ω, (p i r).toReal * sM r) = beta := by
    intro i
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rw [Fintype.expect_eq_sum_div_card]
    rw [hsumPop]
    simp [beta, badCount, noneCount, Ω, Cslib.BitString,
      Fintype.card_bool, Fintype.card_fin]
  have hmean :
      (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sM r) = (R : ℝ) * beta := by
    simp [hsingle, Fintype.card_fin]
  have hscore : ∀ i : Fin R, ∀ r : Ω, r ∈ (p i).support → sM r ∈ Set.Icc 0 1 := by
    intro i r hr
    cases hfr : f r with
    | none => simp [sM, hfr]; norm_num
    | some v => cases b <;> cases v <;> simp [sM, hfr]
  have htotalPos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcorrR : (3 : ℝ) * (2 : ℝ) ^ m ≤ 4 * badCount := by
    dsimp [badCount, Ω]
    exact_mod_cast hcorr
  have hnoneRate : noneCount / (2 : ℝ) ^ m < 2 / 5 := by
    simpa [noneCount, Ω] using hnone
  have hbadNum : (3 / 4 : ℝ) * (2 : ℝ) ^ m ≤ badCount := by
    nlinarith [hcorrR]
  have hnoneNum : noneCount < (2 / 5 : ℝ) * (2 : ℝ) ^ m :=
    (div_lt_iff₀ htotalPos).mp hnoneRate
  have hrate : (11 / 20 : ℝ) ≤ beta := by
    unfold beta
    rw [le_div_iff₀ htotalPos]
    nlinarith
  have hmeanGap : (R : ℝ) / 2 ≤ (R : ℝ) * beta - (R : ℝ) * (1 / 20 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hrate
      (by positivity : (0 : ℝ) ≤ (R : ℝ))
    nlinarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    p (fun _ : Fin R => sM) hscore (γ := (1 / 20 : ℝ)) (by norm_num)
  have hsubset : ∀ ω : Fin R → Ω,
      thresholdVote (List.ofFn fun i : Fin R => f (ω i)) = some (!b) →
        (∑ i : Fin R, sM (ω i)) ≤
          (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sM r) -
            Fintype.card (Fin R) * (1 / 20 : ℝ) := by
    intro ω hwrong
    let os := List.ofFn fun i : Fin R => f (ω i)
    have hmargin : os.count (some b) < os.count (some (!b)) := by
      cases b with
      | false =>
          change thresholdVote os = some true at hwrong
          by_cases hnone : os.length ≤ 3 * os.count none
          · simp [thresholdVote, hnone] at hwrong
          · by_cases hlt : os.count (some false) < os.count (some true)
            · exact hlt
            · simp [thresholdVote, hnone, hlt] at hwrong
      | true =>
          change thresholdVote os = some false at hwrong
          by_cases hnone : os.length ≤ 3 * os.count none
          · simp [thresholdVote, hnone] at hwrong
          · by_cases hlt : os.count (some false) < os.count (some true)
            · simp [thresholdVote, hnone, hlt] at hwrong
            · by_cases hgt : os.count (some true) < os.count (some false)
              · exact hgt
              · simp [thresholdVote, hnone, hlt, hgt] at hwrong
    have hcountEq (a : Option Bool) :
        os.count a = (Finset.univ.filter fun i : Fin R => f (ω i) = a).card := by
      change (List.ofFn (fun i : Fin R => f (ω i))).countP (fun x => x == a) = _
      rw [List.countP_ofFn]
      simp only [beq_iff_eq]
    have hcorrectSum :
        (∑ i : Fin R, if f (ω i) = some b then (1 : ℝ) else 0) =
          (os.count (some b) : ℝ) := by
      calc
        _ = ((Finset.univ.filter fun i : Fin R => f (ω i) = some b).card : ℝ) := by
          simp [Finset.sum_boole]
        _ = _ := by rw [← hcountEq]
    have hwrongSum :
        (∑ i : Fin R, if f (ω i) = some (!b) then (1 : ℝ) else 0) =
          (os.count (some (!b)) : ℝ) := by
      calc
        _ = ((Finset.univ.filter fun i : Fin R => f (ω i) = some (!b)).card : ℝ) := by
          simp [Finset.sum_boole]
        _ = _ := by rw [← hcountEq]
    have hmarginR :
        (os.count (some b) : ℝ) < (os.count (some (!b)) : ℝ) := by
      exact_mod_cast hmargin
    have hsumScore :
        (∑ i : Fin R, sM (ω i)) =
          (R : ℝ) / 2 + (os.count (some b) : ℝ) / 2 -
            (os.count (some (!b)) : ℝ) / 2 := by
      have hpoint (i : Fin R) : sM (ω i) =
          ((1 : ℝ) + (if f (ω i) = some b then 1 else 0) -
            (if f (ω i) = some (!b) then 1 else 0)) / 2 := by
        cases hfr : f (ω i) with
        | none => simp [sM, hfr]; norm_num
        | some v => cases b <;> cases v <;> simp [sM, hfr]
      calc
        _ = ∑ i : Fin R,
            ((1 : ℝ) + (if f (ω i) = some b then 1 else 0) -
              (if f (ω i) = some (!b) then 1 else 0)) / 2 := by
                apply Finset.sum_congr rfl
                intro i hi
                exact hpoint i
        _ = _ := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            hcorrectSum, hwrongSum]
          simp [Fintype.card_fin]
          ring
    have hsample : (∑ i : Fin R, sM (ω i)) ≤ (R : ℝ) / 2 := by
      rw [hsumScore]
      nlinarith
    calc
      (∑ i : Fin R, sM (ω i)) ≤ (R : ℝ) / 2 := hsample
      _ ≤ (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sM r) -
            Fintype.card (Fin R) * (1 / 20 : ℝ) := by
        rw [hmean, Fintype.card_fin]
        exact hmeanGap
  have hdecay :
      Real.exp (-2 * (R : ℝ) * (1 / 20 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ e := by
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hhalf : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).2 hexp
      simpa [Real.exp_neg, one_div] using hinv
    have hrateExp :
        -2 * (R : ℝ) * (1 / 20 : ℝ) ^ 2 ≤ -(e : ℝ) - 1 := by
      have hR : (R : ℝ) = 200 * ((e : ℝ) + 1) := by
        dsimp [R]
        push_cast
        ring
      rw [hR]
      norm_num
      nlinarith
    have hpowExp : Real.exp (-(e : ℝ) - 1) = Real.exp (-1 : ℝ) ^ (e + 1) := by
      have harg : -(e : ℝ) - 1 = ((e + 1 : ℕ) : ℝ) * (-1 : ℝ) := by
        push_cast
        ring
      rw [harg, Real.exp_natCast_mul]
    have hpow : Real.exp (-(e : ℝ) - 1) ≤ (1 / 2 : ℝ) ^ (e + 1) := by
      rw [hpowExp]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hhalf _
    have hdec : (1 / 2 : ℝ) ^ (e + 1) ≤ (1 / 2 : ℝ) ^ e := by
      rw [pow_succ]
      have hpowNonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) hpowNonneg
      simpa using hmul
    exact (Real.exp_le_exp.mpr hrateExp).trans (hpow.trans hdec)
  calc
    ((Cslib.Probability.PMF.pi
        (fun _ : Fin (200 * (e + 1)) =>
          Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m))).toOuterMeasure
        {ω | thresholdVote (List.ofFn fun i : Fin (200 * (e + 1)) => f (ω i)) = some (!b)}).toReal
        ≤ ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | ∑ i : Fin R, sM (ω i) ≤
            (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sM r) -
              Fintype.card (Fin R) * (1 / 20 : ℝ)}).toReal := by
      apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      apply PMF.toOuterMeasure_mono
      intro ω hω
      change (∑ i : Fin R, sM (ω i)) ≤
        (∑ i : Fin R, ∑ r : Ω, (p i r).toReal * sM r) -
          Fintype.card (Fin R) * (1 / 20 : ℝ)
      simpa [R, p] using hsubset ω hω.1
    _ ≤ Real.exp (-2 * Fintype.card (Fin R) * (1 / 20 : ℝ) ^ 2) := by
      simpa [Fintype.card_fin] using hhoeff
    _ ≤ (1 / 2 : ℝ) ^ e := by
      simpa [Fintype.card_fin] using hdecay

set_option maxHeartbeats 800000 in
-- The concentration proof expands finite product distributions and needs more than the default.
/-- If `f` answers `some (!b)` on at most a quarter of the coin strings, then the threshold vote of
`200 (e + 1)` independent blocks answers `some (!b)` with probability at most `2 ^ (-e)`. -/
theorem card_filter_thresholdVote_eq_not_le {m e : ℕ} (f : Cslib.BitString m → Option Bool)
    (b : Bool)
    (hcorr : 3 * 2 ^ m ≤ 4 * (Finset.univ.filter fun r => f r ≠ some (!b)).card) :
    2 ^ e * (Finset.univ.filter fun w : Cslib.BitString (200 * (e + 1) * m) =>
      thresholdVote (List.ofFn fun i : Fin (200 * (e + 1)) =>
        f (Cslib.BitString.block w i)) = some (!b)).card ≤
      2 ^ (200 * (e + 1) * m) := by
  classical
  let R : ℕ := 200 * (e + 1)
  let P : (Fin R → Cslib.BitString m) → Prop := fun ω =>
    thresholdVote (List.ofFn fun i : Fin R => f (ω i)) = some (!b)
  have hprob :
      ((Cslib.Probability.PMF.pi
        (fun _ : Fin R =>
          Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString m))).toOuterMeasure
        {ω | P ω}).toReal ≤ (1 / 2 : ℝ) ^ e := by
    by_cases hnone : (2 / 5 : ℝ) ≤
        ((Finset.univ.filter fun r : Cslib.BitString m => f r = none).card : ℝ) /
          (2 : ℝ) ^ m
    · exact thresholdVote_wrong_card_le_of_none_rate_ge f b
        (by simpa [R, P] using hnone)
    · exact thresholdVote_wrong_card_le_of_none_rate_lt f b hcorr (by
        have hlt : ((Finset.univ.filter fun r : Cslib.BitString m => f r = none).card : ℝ) /
            (2 : ℝ) ^ m < 2 / 5 := lt_of_not_ge hnone
        simpa [R, P] using hlt)
  have hcount := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le
    (P := P) hprob
  have hcountSet :
      ((Finset.univ.filter P).card : ℝ) ≤
        (Fintype.card (Cslib.BitString m) : ℝ) ^ R * (1 / 2 : ℝ) ^ e := by
    simpa only [P, Fintype.card_fin] using hcount
  have hpow : (Fintype.card (Cslib.BitString m) : ℝ) ^ R =
      (2 : ℝ) ^ (m * R) := by
    simp only [Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul]
  have hcount' :
      ((Finset.univ.filter P).card : ℝ) ≤
        (2 : ℝ) ^ (m * R) * (1 / 2 : ℝ) ^ e := by
    calc
      ((Finset.univ.filter P).card : ℝ) ≤
          (Fintype.card (Cslib.BitString m) : ℝ) ^ R * (1 / 2 : ℝ) ^ e := hcountSet
      _ = (2 : ℝ) ^ (m * R) * (1 / 2 : ℝ) ^ e := by rw [hpow]
  have hblockCount :
      (Finset.univ.filter (fun w : Cslib.BitString (R * m) =>
        thresholdVote (List.ofFn fun i : Fin R =>
          f (Cslib.BitString.block w i)) = some (!b))).card =
        (Finset.univ.filter P).card := by
    apply Finset.card_equiv (Cslib.BitString.blocksEquiv (m := R) (k := m))
    intro w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P,
      Cslib.BitString.blocksEquiv_apply]
  have hmul := mul_le_mul_of_nonneg_left hcount' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
  have hcancel : (2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e = 1 := by
    rw [← mul_pow]
    norm_num
  have hreal : (2 : ℝ) ^ e * ((Finset.univ.filter P).card : ℝ) ≤
      (2 : ℝ) ^ (R * m) := by
    calc
      (2 : ℝ) ^ e * ((Finset.univ.filter P).card : ℝ) ≤
          (2 : ℝ) ^ e * ((2 : ℝ) ^ (m * R) * (1 / 2 : ℝ) ^ e) := hmul
      _ = ((2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e) * (2 : ℝ) ^ (m * R) := by ring
      _ = (2 : ℝ) ^ (R * m) := by rw [hcancel]; simp [Nat.mul_comm m R]
  have hnat :
      2 ^ e * (Finset.univ.filter (fun w : Cslib.BitString (R * m) =>
        thresholdVote (List.ofFn fun i : Fin R =>
          f (Cslib.BitString.block w i)) = some (!b))).card ≤
        2 ^ (R * m) := by
    have hreal' : (2 : ℝ) ^ e *
        ((Finset.univ.filter (fun w : Cslib.BitString (R * m) =>
          thresholdVote (List.ofFn fun i : Fin R =>
            f (Cslib.BitString.block w i)) = some (!b))).card : ℝ) ≤
          (2 : ℝ) ^ (R * m) := by
      rw [hblockCount]
      exact hreal
    exact_mod_cast hreal'
  simpa [R, Nat.mul_comm] using hnat

/-- If at most one quarter of inputs yield no answer, the number of abstentions among
`200 (e + 1)` independent blocks reaches one third with exponentially small probability. -/
private theorem abstain_count_tail_le_of_none_rate
    {m e : ℕ} (f : Cslib.BitString m → Option Bool)
    (hgood : 4 * (Finset.univ.filter fun r => f r = none).card ≤ 2 ^ m) :
    2 ^ (e + 1) * (Finset.univ.filter fun w : Cslib.BitString (200 * (e + 1) * m) =>
      200 * (e + 1) ≤ 3 * (List.ofFn fun i : Fin (200 * (e + 1)) =>
        f (Cslib.BitString.block w i)).count none).card ≤
      2 ^ (200 * (e + 1) * m) := by
  classical
  let R := 200 * (e + 1)
  let Ω := Cslib.BitString m
  let p : Fin R → PMF Ω := fun _ => Cslib.Probability.PMF.uniformOfFintype Ω
  let score : Ω → ℝ := fun r => if f r = none then 1 else 0
  let event (ω : Fin R → Ω) :=
    R ≤ 3 * (List.ofFn fun i : Fin R => f (ω i)).count none
  have hscore (ω : Fin R → Ω) :
      ∑ i : Fin R, score (ω i) = (List.ofFn fun i : Fin R => f (ω i)).count none := by
    have hcard :
        ∑ i : Fin R, score (ω i) =
          (Finset.univ.filter fun i : Fin R => f (ω i) = none).card := by
      simp [score, Finset.sum_boole]
    rw [List.count_eq_countP, List.countP_ofFn]
    have hfilter :
        (Finset.univ.filter fun i : Fin R => (f (ω i) == none) = true) =
          (Finset.univ.filter fun i : Fin R => f (ω i) = none) := by
      ext i
      simp
    rw [hfilter]
    exact hcard
  have hscore_range : ∀ i r, r ∈ (p i).support → score r ∈ Set.Icc 0 1 := by
    intro i r hr
    simp only [score]
    split_ifs <;> norm_num
  let noneCount := (Finset.univ.filter fun r : Ω => f r = none).card
  have hmean_one :
      (∑ r : Ω, ((Cslib.Probability.PMF.uniformOfFintype Ω) r).toReal * score r) =
        (noneCount : ℝ) / (2 ^ m : ℝ) := by
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rw [Fintype.expect_eq_sum_div_card]
    simp [score, noneCount, Finset.sum_boole, Ω, Cslib.BitString,
      Fintype.card_bool, Fintype.card_fin]
  have hmean :
      (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) =
        (R : ℝ) * ((noneCount : ℝ) / (2 ^ m : ℝ)) := by
    calc
      (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) =
          ∑ i : Fin R, (noneCount : ℝ) / (2 ^ m : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            simpa only [p] using hmean_one
      _ = (R : ℝ) * ((noneCount : ℝ) / (2 ^ m : ℝ)) := by simp
  have hgoodR : 4 * (noneCount : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast hgood
  have hratio : (noneCount : ℝ) / (2 ^ m : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)]
    nlinarith
  have hmean_bound :
      (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) ≤ (R : ℝ) / 4 := by
    rw [hmean]
    calc
      (R : ℝ) * ((noneCount : ℝ) / (2 ^ m : ℝ)) ≤
          (R : ℝ) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg R)
      _ = (R : ℝ) / 4 := by ring
  have hconcentration :=
    Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul p (fun _ => score)
      hscore_range (by norm_num : (0 : ℝ) ≤ 1 / 12)
  have hprob :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | event ω}).toReal ≤
        Real.exp (-2 * (R : ℝ) * (1 / 12 : ℝ) ^ 2) := by
    have hmeasure :
        (Cslib.Probability.PMF.pi p).toOuterMeasure {ω | event ω} ≤
          (Cslib.Probability.PMF.pi p).toOuterMeasure {ω |
            (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) +
              (Fintype.card (Fin R) : ℝ) * (1 / 12 : ℝ) ≤
                ∑ i : Fin R, score (ω i)} := by
      apply PMF.toOuterMeasure_mono
      intro ω hω
      have hev : event ω := hω.1
      have hsum : (R : ℝ) / 3 ≤ ∑ i : Fin R, score (ω i) := by
        rw [hscore]
        have hc : (R : ℝ) ≤ 3 * ((List.ofFn fun i : Fin R => f (ω i)).count none : ℝ) :=
          by exact_mod_cast hev
        nlinarith
      have hthreshold :
          (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) +
              (Fintype.card (Fin R) : ℝ) * (1 / 12 : ℝ) ≤
            ∑ i : Fin R, score (ω i) := by
        calc
          (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) +
                (Fintype.card (Fin R) : ℝ) * (1 / 12 : ℝ) ≤
              (R : ℝ) / 4 + (R : ℝ) * (1 / 12 : ℝ) := by
                exact add_le_add hmean_bound (by simp)
          _ = (R : ℝ) / 3 := by ring
          _ ≤ ∑ i : Fin R, score (ω i) := hsum
      exact hthreshold
    calc
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | event ω}).toReal ≤
          ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω |
            (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) +
              (Fintype.card (Fin R) : ℝ) * (1 / 12 : ℝ) ≤
                ∑ i : Fin R, score (ω i)}).toReal :=
        ENNReal.toReal_mono (_root_.Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmeasure
      _ ≤ Real.exp (-2 * (R : ℝ) * (1 / 12 : ℝ) ^ 2) := by
        simpa only [Fintype.card_fin] using hconcentration
  have hexp : Real.exp (-2 * (R : ℝ) * (1 / 12 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ (e + 1) := by
    have hbase : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num) h2
    have hR : (e + 1 : ℝ) ≤ (R : ℝ) / 72 := by
      dsimp [R]
      push_cast
      nlinarith
    have hpow : Real.exp (-(e + 1 : ℝ)) = Real.exp (-1 : ℝ) ^ (e + 1) := by
      rw [← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    calc
      Real.exp (-2 * (R : ℝ) * (1 / 12 : ℝ) ^ 2) ≤ Real.exp (-(e + 1 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hR]
      _ = Real.exp (-1 : ℝ) ^ (e + 1) := hpow
      _ ≤ (1 / 2 : ℝ) ^ (e + 1) := by
        exact pow_le_pow_left₀ (by positivity) hbase _
  let c := (Finset.univ.filter fun ω : Fin R → Ω => event ω).card
  have hcountReal : (c : ℝ) ≤ (Fintype.card Ω : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1) := by
    have h := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le event
      (hprob.trans hexp)
    simpa only [c, Fintype.card_fin] using h
  have hcardEquiv :
      (Finset.univ.filter fun w : Cslib.BitString (R * m) =>
        R ≤ 3 * (List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)).count none).card =
      (Finset.univ.filter fun ω : Fin R → Ω => event ω).card := by
    apply Finset.card_equiv Cslib.BitString.blocksEquiv
    intro w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, event,
      Cslib.BitString.blocksEquiv_apply]
  have hΩcard : Fintype.card Ω = 2 ^ m := by
    simp [Ω, Cslib.BitString, Fintype.card_bool, Fintype.card_fin]
  have hΩcardR : (Fintype.card Ω : ℝ) = (2 ^ m : ℝ) := by
    exact_mod_cast hΩcard
  have hcountNatVec : (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤ (2 ^ (R * m) : ℝ) := by
    have hcard := hcountReal
    rw [hΩcardR] at hcard
    have hmul :
        (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤
          (2 ^ (e + 1) : ℝ) * ((2 ^ m : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1)) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    calc
      (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤
          (2 ^ (e + 1) : ℝ) * ((2 ^ m : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1)) := by
            exact hmul
      _ = (2 ^ m : ℝ) ^ R := by
        calc
          (2 ^ (e + 1) : ℝ) * ((2 ^ m : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1)) =
              (2 ^ m : ℝ) ^ R * ((2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ (e + 1)) := by ring
          _ = (2 ^ m : ℝ) ^ R := by rw [← mul_pow]; norm_num
      _ = (2 ^ (R * m) : ℝ) := by
        rw [← pow_mul, Nat.mul_comm]
  have hcountNat :
      (2 ^ (e + 1) : ℝ) * (Finset.univ.filter fun w : Cslib.BitString (R * m) =>
        R ≤ 3 * (List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)).count none).card ≤
        (2 ^ (R * m) : ℝ) := by
    rw [hcardEquiv]
    change (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤ (2 ^ (R * m) : ℝ)
    exact hcountNatVec
  exact_mod_cast hcountNat

/-- If the correct-answer rate is at least `3/4` and the no-answer rate is at most `1/4`, the
correct-answer count does not exceed the wrong-answer count among `200 (e + 1)` blocks with
exponentially small probability. -/
private theorem answer_margin_tail_le_of_rates
    {m e : ℕ} (f : Cslib.BitString m → Option Bool) (b : Bool)
    (hcorr : 3 * 2 ^ m ≤ 4 * (Finset.univ.filter fun r => f r ≠ some (!b)).card)
    (hgood : 4 * (Finset.univ.filter fun r => f r = none).card ≤ 2 ^ m) :
    2 ^ (e + 1) * (Finset.univ.filter fun w : Cslib.BitString (200 * (e + 1) * m) =>
      (List.ofFn fun i : Fin (200 * (e + 1)) =>
        f (Cslib.BitString.block w i)).count (some b) ≤
        (List.ofFn fun i : Fin (200 * (e + 1)) =>
          f (Cslib.BitString.block w i)).count (some (!b))).card ≤
      2 ^ (200 * (e + 1) * m) := by
  classical
  let R : ℕ := 200 * (e + 1)
  let Ω := Cslib.BitString m
  let p : Fin R → PMF Ω := fun _ => Cslib.Probability.PMF.uniformOfFintype Ω
  let score : Ω → ℝ := fun r =>
    if f r = some b then 1 else if f r = none then 1 / 2 else 0
  let event (ω : Fin R → Ω) :=
    (List.ofFn fun i : Fin R => f (ω i)).count (some b) ≤
      (List.ofFn fun i : Fin R => f (ω i)).count (some (!b))
  let trueCount := (Finset.univ.filter fun r : Ω => f r = some b).card
  let noneCount := (Finset.univ.filter fun r : Ω => f r = none).card
  let wrongCount := (Finset.univ.filter fun r : Ω => f r = some (!b)).card
  let badCount := (Finset.univ.filter fun r : Ω => f r ≠ some (!b)).card
  let mean : ℝ := ((trueCount : ℝ) + (noneCount : ℝ) / 2) / (2 ^ m : ℝ)
  have hΩcard : Fintype.card Ω = 2 ^ m := by
    simp [Ω, Cslib.BitString, Fintype.card_bool, Fintype.card_fin]
  have hΩcardR : (Fintype.card Ω : ℝ) = (2 ^ m : ℝ) := by
    exact_mod_cast hΩcard
  have hwrongNat : 4 * wrongCount ≤ 2 ^ m := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (p := fun r => f r = some (!b))
    have hsplit' : wrongCount + badCount = 2 ^ m := by
      simpa [wrongCount, badCount, Ω, Cslib.BitString, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] using hsplit
    have hcorr' : 3 * 2 ^ m ≤ 4 * badCount := by simpa [badCount] using hcorr
    omega
  have hgoodNat : 4 * noneCount ≤ 2 ^ m := by
    simpa [noneCount, Ω] using hgood
  have htrueSum :
      (∑ r : Ω, if f r = some b then (1 : ℝ) else 0) = (trueCount : ℝ) := by
    simp [trueCount, Finset.sum_boole]
  have hnoneSum :
      (∑ r : Ω, if f r = none then (1 : ℝ) else 0) = (noneCount : ℝ) := by
    simp [noneCount, Finset.sum_boole]
  have hnoneHalfSum :
      (∑ r : Ω, if f r = none then (1 / 2 : ℝ) else 0) = (noneCount : ℝ) / 2 := by
    calc
      _ = ∑ r : Ω, (1 / 2 : ℝ) * (if f r = none then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        split_ifs <;> ring
      _ = (1 / 2 : ℝ) * ∑ r : Ω, (if f r = none then 1 else 0) := by
        rw [Finset.mul_sum]
      _ = (noneCount : ℝ) / 2 := by rw [hnoneSum]; ring
  have hscorePoint (r : Ω) :
      score r = (if f r = some b then (1 : ℝ) else 0) +
        (if f r = none then (1 / 2 : ℝ) else 0) := by
    by_cases ht : f r = some b
    · simp [score, ht]
    · by_cases hn : f r = none
      · simp [score, hn]
      · simp [score, ht, hn]
  have hscoreΩ :
      (∑ r : Ω, score r) = (trueCount : ℝ) + (noneCount : ℝ) / 2 := by
    calc
      _ = ∑ r : Ω,
            ((if f r = some b then (1 : ℝ) else 0) +
              (if f r = none then (1 / 2 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hscorePoint r
      _ = (∑ r : Ω, if f r = some b then (1 : ℝ) else 0) +
            ∑ r : Ω, if f r = none then (1 / 2 : ℝ) else 0 := by
        rw [Finset.sum_add_distrib]
      _ = (trueCount : ℝ) + (noneCount : ℝ) / 2 := by rw [htrueSum, hnoneHalfSum]
  have hpartitionIndex (r : Ω) :
      (if f r = some b then (1 : ℝ) else 0) +
        (if f r = none then (1 : ℝ) else 0) +
        (if f r = some (!b) then (1 : ℝ) else 0) = 1 := by
    cases f r with
    | none => simp
    | some v => cases b <;> cases v <;> simp
  have htrueSumOne :
      (∑ r : Ω, if f r = some b then (1 : ℝ) else 0) = (trueCount : ℝ) := htrueSum
  have hnoneSumOne :
      (∑ r : Ω, if f r = none then (1 : ℝ) else 0) = (noneCount : ℝ) := hnoneSum
  have hwrongSum :
      (∑ r : Ω, if f r = some (!b) then (1 : ℝ) else 0) = (wrongCount : ℝ) := by
    simp [wrongCount, Finset.sum_boole]
  have hpartition :
      (trueCount : ℝ) + (noneCount : ℝ) + (wrongCount : ℝ) = (2 ^ m : ℝ) := by
    calc
      _ = (∑ r : Ω, if f r = some b then (1 : ℝ) else 0) +
            (∑ r : Ω, if f r = none then (1 : ℝ) else 0) +
            (∑ r : Ω, if f r = some (!b) then (1 : ℝ) else 0) := by
        rw [htrueSumOne, hnoneSumOne, hwrongSum]
      _ = ∑ r : Ω, (1 : ℝ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        exact hpartitionIndex r
      _ = (Fintype.card Ω : ℝ) := by simp
      _ = (2 ^ m : ℝ) := by exact_mod_cast hΩcard
  have hdenpos : (0 : ℝ) < 2 ^ m := by positivity
  have hdenne : (2 ^ m : ℝ) ≠ 0 := hdenpos.ne'
  have hwrongReal : (wrongCount : ℝ) / (2 ^ m : ℝ) ≤ 1 / 4 := by
    apply (div_le_iff₀ hdenpos).2
    have h : (4 : ℝ) * (wrongCount : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast hwrongNat
    nlinarith
  have hnoneReal : (noneCount : ℝ) / (2 ^ m : ℝ) ≤ 1 / 4 := by
    apply (div_le_iff₀ hdenpos).2
    have h : (4 : ℝ) * (noneCount : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast hgoodNat
    nlinarith
  have hratioPartition :
      (trueCount : ℝ) / (2 ^ m : ℝ) + (noneCount : ℝ) / (2 ^ m : ℝ) +
        (wrongCount : ℝ) / (2 ^ m : ℝ) = 1 := by
    calc
      _ = ((trueCount : ℝ) + (noneCount : ℝ) + (wrongCount : ℝ)) / (2 ^ m : ℝ) := by ring
      _ = (2 ^ m : ℝ) / (2 ^ m : ℝ) := by rw [hpartition]
      _ = 1 := div_self hdenne
  have hscoreRatio :
      ((trueCount : ℝ) + (noneCount : ℝ) / 2) / (2 ^ m : ℝ) =
        (trueCount : ℝ) / (2 ^ m : ℝ) + ((noneCount : ℝ) / (2 ^ m : ℝ)) / 2 := by
    ring
  have hmeanOneBound :
      5 / 8 ≤ mean := by
    dsimp [mean]
    rw [hscoreRatio]
    linarith
  have hmeanOne :
      (∑ r : Ω, ((Cslib.Probability.PMF.uniformOfFintype Ω) r).toReal * score r) =
        mean := by
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rw [Fintype.expect_eq_sum_div_card]
    rw [hscoreΩ]
    rw [hΩcardR]
  have hmean :
      (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) =
        (R : ℝ) * mean := by
    calc
      _ = ∑ i : Fin R, mean := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [p] using hmeanOne
      _ = (R : ℝ) * mean := by simp
  have hmeanBound :
      (R : ℝ) * (5 / 8 : ℝ) ≤
        ∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r := by
    rw [hmean]
    exact mul_le_mul_of_nonneg_left hmeanOneBound (Nat.cast_nonneg R)
  have hscoreRange : ∀ i r, r ∈ (p i).support → score r ∈ Set.Icc 0 1 := by
    intro i r hr
    simp only [score]
    split_ifs <;> norm_num
  have hscoreSamples (ω : Fin R → Ω) :
      (∑ i : Fin R, score (ω i)) =
        ((List.ofFn fun i : Fin R => f (ω i)).count (some b) : ℝ) +
          ((List.ofFn fun i : Fin R => f (ω i)).count none : ℝ) / 2 := by
    have hcount (a : Option Bool) :
        ((List.ofFn fun i : Fin R => f (ω i)).count a : ℝ) =
          ((Finset.univ.filter fun i : Fin R => f (ω i) = a).card : ℝ) := by
      rw [List.count_eq_countP, List.countP_ofFn]
      have hfilter :
          (Finset.univ.filter fun i : Fin R => (f (ω i) == a) = true) =
            (Finset.univ.filter fun i : Fin R => f (ω i) = a) := by
        ext i
        simp
      rw [hfilter]
    have hindT :
        (∑ i : Fin R, if f (ω i) = some b then (1 : ℝ) else 0) =
          ((List.ofFn fun i : Fin R => f (ω i)).count (some b) : ℝ) := by
      calc
        _ = ((Finset.univ.filter fun i : Fin R => f (ω i) = some b).card : ℝ) := by
          simp [Finset.sum_boole]
        _ = _ := (hcount (some b)).symm
    have hindN :
        (∑ i : Fin R, if f (ω i) = none then (1 : ℝ) else 0) =
          ((List.ofFn fun i : Fin R => f (ω i)).count none : ℝ) := by
      calc
        _ = ((Finset.univ.filter fun i : Fin R => f (ω i) = none).card : ℝ) := by
          simp [Finset.sum_boole]
        _ = _ := (hcount none).symm
    have hindNHalf :
        (∑ i : Fin R, if f (ω i) = none then (1 / 2 : ℝ) else 0) =
          ((List.ofFn fun i : Fin R => f (ω i)).count none : ℝ) / 2 := by
      calc
        _ = ∑ i : Fin R, (1 / 2 : ℝ) *
              (if f (ω i) = none then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          split_ifs <;> ring
        _ = (1 / 2 : ℝ) *
              ∑ i : Fin R, if f (ω i) = none then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
        _ = _ := by rw [hindN]; ring
    have hpoint (i : Fin R) :
        score (ω i) = (if f (ω i) = some b then (1 : ℝ) else 0) +
          (if f (ω i) = none then (1 / 2 : ℝ) else 0) := by
      exact hscorePoint (ω i)
    calc
      _ = ∑ i : Fin R,
            ((if f (ω i) = some b then (1 : ℝ) else 0) +
              (if f (ω i) = none then (1 / 2 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hpoint i
      _ = (∑ i : Fin R, if f (ω i) = some b then (1 : ℝ) else 0) +
            ∑ i : Fin R, if f (ω i) = none then (1 / 2 : ℝ) else 0 := by
        rw [Finset.sum_add_distrib]
      _ = _ := by rw [hindT, hindNHalf]
  have hcountPartition (ω : Fin R → Ω) :
      ((List.ofFn fun i : Fin R => f (ω i)).count (some b) : ℝ) +
        ((List.ofFn fun i : Fin R => f (ω i)).count none : ℝ) +
        ((List.ofFn fun i : Fin R => f (ω i)).count (some (!b)) : ℝ) = (R : ℝ) := by
    have hcount (a : Option Bool) :
        ((List.ofFn fun i : Fin R => f (ω i)).count a : ℝ) =
          ((Finset.univ.filter fun i : Fin R => f (ω i) = a).card : ℝ) := by
      rw [List.count_eq_countP, List.countP_ofFn]
      have hfilter :
          (Finset.univ.filter fun i : Fin R => (f (ω i) == a) = true) =
            (Finset.univ.filter fun i : Fin R => f (ω i) = a) := by
        ext i
        simp
      rw [hfilter]
    have hpartitionIndex (i : Fin R) :
        (if f (ω i) = some b then (1 : ℝ) else 0) +
          (if f (ω i) = none then (1 : ℝ) else 0) +
          (if f (ω i) = some (!b) then (1 : ℝ) else 0) = 1 := by
      cases f (ω i) with
      | none => simp
      | some v => cases b <;> cases v <;> simp
    have hind (a : Option Bool) :
        (∑ i : Fin R, if f (ω i) = a then (1 : ℝ) else 0) =
          ((List.ofFn fun i : Fin R => f (ω i)).count a : ℝ) := by
      have hcount :
          ((List.ofFn fun i : Fin R => f (ω i)).count a : ℝ) =
            ((Finset.univ.filter fun i : Fin R => f (ω i) = a).card : ℝ) := by
        rw [List.count_eq_countP, List.countP_ofFn]
        have hfilter :
            (Finset.univ.filter fun i : Fin R => (f (ω i) == a) = true) =
              (Finset.univ.filter fun i : Fin R => f (ω i) = a) := by
          ext i
          simp
        rw [hfilter]
      calc
        _ = ((Finset.univ.filter fun i : Fin R => f (ω i) = a).card : ℝ) := by
          simp [Finset.sum_boole]
        _ = _ := hcount.symm
    have hsum :
        (∑ i : Fin R, if f (ω i) = some b then (1 : ℝ) else 0) +
          (∑ i : Fin R, if f (ω i) = none then (1 : ℝ) else 0) +
          (∑ i : Fin R, if f (ω i) = some (!b) then (1 : ℝ) else 0) = (R : ℝ) := by
      calc
        _ = ∑ i : Fin R,
              ((if f (ω i) = some b then (1 : ℝ) else 0) +
                (if f (ω i) = none then (1 : ℝ) else 0) +
                (if f (ω i) = some (!b) then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ _i : Fin R, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hpartitionIndex i
        _ = (R : ℝ) := by simp
    rw [hind (some b), hind none, hind (some (!b))] at hsum
    exact hsum
  have hconcentration :=
    Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul p (fun _ => score)
      hscoreRange (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hprob :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | event ω}).toReal ≤
        Real.exp (-2 * (R : ℝ) * (1 / 8 : ℝ) ^ 2) := by
    have hmeasure :
        (Cslib.Probability.PMF.pi p).toOuterMeasure {ω | event ω} ≤
          (Cslib.Probability.PMF.pi p).toOuterMeasure {ω |
            ∑ i : Fin R, score (ω i) ≤
              (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) -
                (Fintype.card (Fin R) : ℝ) * (1 / 8 : ℝ)} := by
      apply PMF.toOuterMeasure_mono
      intro ω hω
      have hev : event ω := hω.1
      have hsum :
          (∑ i : Fin R, score (ω i)) ≤ (R : ℝ) / 2 := by
        rw [hscoreSamples]
        have hctle :
            ((List.ofFn fun i : Fin R => f (ω i)).count (some b) : ℝ) ≤
              ((List.ofFn fun i : Fin R => f (ω i)).count (some (!b)) : ℝ) := by
          exact_mod_cast hev
        have hcounts := hcountPartition ω
        nlinarith
      have hthreshold :
          (∑ i : Fin R, score (ω i)) ≤
            (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) -
              (Fintype.card (Fin R) : ℝ) * (1 / 8 : ℝ) := by
        have hgap : (R : ℝ) / 2 ≤
            (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) -
              (Fintype.card (Fin R) : ℝ) * (1 / 8 : ℝ) := by
          rw [Fintype.card_fin]
          nlinarith [hmeanBound]
        exact hsum.trans hgap
      exact hthreshold
    calc
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | event ω}).toReal ≤
          ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω |
            ∑ i : Fin R, score (ω i) ≤
              (∑ i : Fin R, ∑ r : Ω, ((p i) r).toReal * score r) -
                (Fintype.card (Fin R) : ℝ) * (1 / 8 : ℝ)}).toReal :=
        ENNReal.toReal_mono (_root_.Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmeasure
      _ ≤ Real.exp (-2 * (R : ℝ) * (1 / 8 : ℝ) ^ 2) := by
        simpa only [Fintype.card_fin] using hconcentration
  have hexp : Real.exp (-2 * (R : ℝ) * (1 / 8 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ (e + 1) := by
    have hbase : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num) h2
    have hR : (e + 1 : ℝ) ≤ (R : ℝ) / 32 := by
      dsimp [R]
      push_cast
      nlinarith
    have hpow : Real.exp (-(e + 1 : ℝ)) = Real.exp (-1 : ℝ) ^ (e + 1) := by
      rw [← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    calc
      Real.exp (-2 * (R : ℝ) * (1 / 8 : ℝ) ^ 2) ≤ Real.exp (-(e + 1 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hR]
      _ = Real.exp (-1 : ℝ) ^ (e + 1) := hpow
      _ ≤ (1 / 2 : ℝ) ^ (e + 1) := by
        exact pow_le_pow_left₀ (by positivity) hbase _
  let c := (Finset.univ.filter fun ω : Fin R → Ω => event ω).card
  have hcountReal : (c : ℝ) ≤ (Fintype.card Ω : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1) := by
    have h := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le event
      (hprob.trans hexp)
    simpa only [c, Fintype.card_fin] using h
  have hcardEquiv :
      (Finset.univ.filter fun w : Cslib.BitString (R * m) =>
        (List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)).count (some b) ≤
          (List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)).count (some (!b))).card =
      (Finset.univ.filter fun ω : Fin R → Ω => event ω).card := by
    apply Finset.card_equiv (Cslib.BitString.blocksEquiv (m := R) (k := m))
    intro w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, event,
      Cslib.BitString.blocksEquiv_apply]
  have hcountNatVec : (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤ (2 ^ (R * m) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcountReal (by positivity : (0 : ℝ) ≤ 2 ^ (e + 1))
    rw [hΩcardR] at hmul
    calc
      (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤
          (2 ^ (e + 1) : ℝ) * ((2 ^ m : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1)) := hmul
      _ = (2 ^ m : ℝ) ^ R := by
        calc
          (2 ^ (e + 1) : ℝ) * ((2 ^ m : ℝ) ^ R * (1 / 2 : ℝ) ^ (e + 1)) =
              (2 ^ m : ℝ) ^ R * ((2 : ℝ) ^ (e + 1) * (1 / 2 : ℝ) ^ (e + 1)) := by ring
          _ = (2 ^ m : ℝ) ^ R := by rw [← mul_pow]; norm_num
      _ = (2 ^ (R * m) : ℝ) := by rw [← pow_mul, Nat.mul_comm]
  have hcountNat :
      (2 ^ (e + 1) : ℝ) *
        (Finset.univ.filter fun w : Cslib.BitString (R * m) =>
          (List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)).count (some b) ≤
            (List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)).count (some (!b))).card ≤
        (2 ^ (R * m) : ℝ) := by
    rw [hcardEquiv]
    change (2 ^ (e + 1) : ℝ) * (c : ℝ) ≤ (2 ^ (R * m) : ℝ)
    exact hcountNatVec
  exact_mod_cast hcountNat

/-- If `f` answers `some (!b)` on at most a quarter and `⊥` on at most a quarter of the coin
strings, then the threshold vote of `200 (e + 1)` independent blocks fails to answer `some b` with
probability at most `2 ^ (-e)`. -/
theorem card_filter_thresholdVote_ne_some_le {m e : ℕ} (f : Cslib.BitString m → Option Bool)
    (b : Bool)
    (hcorr : 3 * 2 ^ m ≤ 4 * (Finset.univ.filter fun r => f r ≠ some (!b)).card)
    (hgood : 4 * (Finset.univ.filter fun r => f r = none).card ≤ 2 ^ m) :
    2 ^ e * (Finset.univ.filter fun w : Cslib.BitString (200 * (e + 1) * m) =>
      thresholdVote (List.ofFn fun i : Fin (200 * (e + 1)) =>
        f (Cslib.BitString.block w i)) ≠ some b).card ≤
      2 ^ (200 * (e + 1) * m) := by
  classical
  let R := 200 * (e + 1)
  let Ω := Cslib.BitString (R * m)
  let answers (w : Ω) : List (Option Bool) :=
    List.ofFn fun i : Fin R => f (Cslib.BitString.block w i)
  let abstain : Finset Ω := Finset.univ.filter fun w =>
    R ≤ 3 * (answers w).count none
  let margin : Finset Ω := Finset.univ.filter fun w =>
    (answers w).count (some b) ≤ (answers w).count (some (!b))
  let fails : Finset Ω := Finset.univ.filter fun w => thresholdVote (answers w) ≠ some b
  have hlogic (w : Ω) (hfails : thresholdVote (answers w) ≠ some b) :
      w ∈ abstain ∨ w ∈ margin := by
    have hlen : (answers w).length = R := by
      simp only [answers, List.length_ofFn]
    simp only [abstain, margin, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hn : (answers w).length ≤ 3 * (answers w).count none
    · left
      omega
    · right
      cases b with
      | false =>
          by_cases hft : (answers w).count (some false) <
              (answers w).count (some true)
          · exact Nat.le_of_lt hft
          · by_cases htf : (answers w).count (some true) <
                (answers w).count (some false)
            · have hv : thresholdVote (answers w) = some false := by
                simp [thresholdVote, hn, hft, htf]
              exact False.elim (hfails hv)
            · exact Nat.le_of_not_gt htf
      | true =>
          by_cases hft : (answers w).count (some false) <
              (answers w).count (some true)
          · have hv : thresholdVote (answers w) = some true := by
              simp [thresholdVote, hn, hft]
            exact False.elim (hfails hv)
          · exact Nat.le_of_not_gt hft
  have hsubset : fails ⊆ abstain ∪ margin := by
    intro w hw
    simp only [fails, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hlogic w hw with h | h
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr h)
  have hcard : fails.card ≤ abstain.card + margin.card := by
    calc
      fails.card ≤ (abstain ∪ margin).card := Finset.card_le_card hsubset
      _ ≤ abstain.card + margin.card := Finset.card_union_le _ _
  have habstain : 2 ^ (e + 1) * abstain.card ≤ 2 ^ (R * m) := by
    exact abstain_count_tail_le_of_none_rate f hgood
  have hmargin : 2 ^ (e + 1) * margin.card ≤ 2 ^ (R * m) := by
    exact answer_margin_tail_le_of_rates f b hcorr hgood
  have hsum :
      2 ^ (e + 1) * abstain.card + 2 ^ (e + 1) * margin.card ≤
        2 ^ (R * m) + 2 ^ (R * m) := Nat.add_le_add habstain hmargin
  have hdouble :
      2 * (2 ^ e * (abstain.card + margin.card)) ≤ 2 * 2 ^ (R * m) := by
    calc
      2 * (2 ^ e * (abstain.card + margin.card)) =
          2 ^ (e + 1) * abstain.card + 2 ^ (e + 1) * margin.card := by
            rw [Nat.pow_succ]
            ring
      _ ≤ 2 ^ (R * m) + 2 ^ (R * m) := hsum
      _ = 2 * 2 ^ (R * m) := by omega
  have hhalf : 2 ^ e * (abstain.card + margin.card) ≤ 2 ^ (R * m) :=
    Nat.le_of_mul_le_mul_left hdouble (by decide : 0 < 2)
  calc
    2 ^ e * fails.card ≤ 2 ^ e * (abstain.card + margin.card) :=
      Nat.mul_le_mul_left _ hcard
    _ ≤ 2 ^ (R * m) := hhalf

/-! ### Amplification of errorless schemes -/

/-- Exponential amplification of a randomized errorless scheme: there is a polynomial-time
verifier that answers wrongly with probability at most `2 ^ (-q)` on every instance of the support,
and fails to answer correctly with probability more than `2 ^ (-q)` only on a set of probability at
most `1/(k + 1)`. -/
theorem IsRandErrorlessScheme.amplify {L : DistProblem} {ρ : Polynomial ℕ}
    {V : (List Bool × ℕ) × List Bool → Option Bool} (hV : L.IsRandErrorlessScheme ρ V)
    (q : Polynomial ℕ) :
    ∃ (ρ' : Polynomial ℕ) (V' : (List Bool × ℕ) × List Bool → Option Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V'
        (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) ∧
      (∀ n x k (b : Bool), x ∈ (L.ens.dist n).support → (b = true ↔ x ∈ L.lang) →
        CoinFractionLE encScheme ρ' V' (x, k) (· = some (!b)) 1
          (2 ^ q.eval (encScheme (x, k)).length)) ∧
      ∀ n k, (L.ens.dist n).toOuterMeasure {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        ¬ CoinFractionLE encScheme ρ' V' (x, k) (· ≠ some b) 1
          (2 ^ q.eval (encScheme (x, k)).length)} ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let R : Polynomial ℕ := 200 * (q + 1)
  refine ⟨R * ρ, repeatThresholdVote encScheme R ρ V, ?_, ?_, ?_⟩
  · exact computableInPolyTime_repeatThresholdVote hV.polyTime R ρ
  · intro n x k b hx hb
    let ℓ := (encScheme (x, k)).length
    let m := ρ.eval ℓ
    have hR : R.eval (encScheme (x, k)).length =
        200 * (q.eval (encScheme (x, k)).length + 1) := by
      simp [R, Polynomial.eval_mul, Polynomial.eval_add]
    have hcorr : 3 * 2 ^ m ≤ 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
        V ((x, k), List.ofFn r) ≠ some (!b)).card := by
      simpa [CoinFractionGE, m, ℓ] using hV.correct n x k b hx hb
    have hcorr' : 3 * 2 ^ ρ.eval (encScheme (x, k)).length ≤
        4 * (Finset.univ.filter fun r : Cslib.BitString (ρ.eval (encScheme (x, k)).length) =>
          V ((x, k), List.ofFn r) ≠ some (!b)).card := by
      simpa [m, ℓ] using hcorr
    have hbound := card_filter_thresholdVote_eq_not_le
      (m := ρ.eval (encScheme (x, k)).length) (e := q.eval (encScheme (x, k)).length)
      (fun r => V ((x, k), List.ofFn r)) b hcorr'
    simp only [CoinFractionLE, one_mul]
    change 2 ^ q.eval (encScheme (x, k)).length *
      (Finset.univ.filter fun r : Fin ((R * ρ).eval (encScheme (x, k)).length) → Bool =>
      repeatThresholdVote encScheme R ρ V ((x, k), List.ofFn r) = some (!b)).card ≤
      2 ^ (R * ρ).eval (encScheme (x, k)).length
    rw [Polynomial.eval_mul]
    change 2 ^ q.eval (encScheme (x, k)).length *
      (Finset.univ.filter fun r : Cslib.BitString
        (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length) =>
        repeatThresholdVote encScheme R ρ V ((x, k), List.ofFn r) = some (!b)).card ≤
      2 ^ (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length)
    have hfilter :
        (Finset.univ.filter fun r : Cslib.BitString
          (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length) =>
          repeatThresholdVote encScheme R ρ V ((x, k), List.ofFn r) = some (!b)) =
        (Finset.univ.filter fun r : Cslib.BitString
          (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length) =>
          thresholdVote (List.ofFn fun i : Fin (R.eval (encScheme (x, k)).length) =>
            V ((x, k), List.ofFn (Cslib.BitString.block r i))) = some (!b)) := by
      apply Finset.filter_congr
      intro r hr
      have hout := repeatThresholdVote_ofFn (enc := encScheme) (R := R) (ρ := ρ)
        (V := V) (a := (x, k)) r
      constructor
      · intro h
        exact hout ▸ h
      · intro h
        exact hout.symm ▸ h
    rw [hfilter, hR]
    exact hbound
  · intro n k
    refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hV.failure_le n k)
    intro x hx
    rcases hx with ⟨hx, hsupp⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨b, hb, hbad⟩
    by_contra hbase
    let ℓ := (encScheme (x, k)).length
    let m := ρ.eval ℓ
    have hR : R.eval (encScheme (x, k)).length =
        200 * (q.eval (encScheme (x, k)).length + 1) := by
      simp [R, Polynomial.eval_mul, Polynomial.eval_add]
    have hcorr : 3 * 2 ^ m ≤ 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
        V ((x, k), List.ofFn r) ≠ some (!b)).card := by
      simpa [CoinFractionGE, m, ℓ] using hV.correct n x k b hsupp hb
    have hgood : 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
        V ((x, k), List.ofFn r) = none).card ≤ 2 ^ m := by
      by_contra hnot
      have hge : 2 ^ m ≤ 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
          V ((x, k), List.ofFn r) = none).card := by omega
      exact hbase (by simpa [CoinFractionGE, m, ℓ] using hge)
    have hcorr' : 3 * 2 ^ ρ.eval (encScheme (x, k)).length ≤
        4 * (Finset.univ.filter fun r : Cslib.BitString (ρ.eval (encScheme (x, k)).length) =>
          V ((x, k), List.ofFn r) ≠ some (!b)).card := by
      simpa [m, ℓ] using hcorr
    have hgood' : 4 * (Finset.univ.filter fun r : Cslib.BitString
        (ρ.eval (encScheme (x, k)).length) => V ((x, k), List.ofFn r) = none).card ≤
        2 ^ ρ.eval (encScheme (x, k)).length := by
      simpa [m, ℓ] using hgood
    have hbound := card_filter_thresholdVote_ne_some_le
      (m := ρ.eval (encScheme (x, k)).length) (e := q.eval (encScheme (x, k)).length)
      (fun r => V ((x, k), List.ofFn r)) b hcorr' hgood'
    have hfail : CoinFractionLE encScheme (R * ρ) (repeatThresholdVote encScheme R ρ V)
        (x, k) (· ≠ some b) 1
          (2 ^ q.eval (encScheme (x, k)).length) := by
      simp only [CoinFractionLE, one_mul]
      change 2 ^ q.eval (encScheme (x, k)).length *
        (Finset.univ.filter fun r : Fin ((R * ρ).eval (encScheme (x, k)).length) → Bool =>
        repeatThresholdVote encScheme R ρ V ((x, k), List.ofFn r) ≠ some b).card ≤
        2 ^ (R * ρ).eval (encScheme (x, k)).length
      rw [Polynomial.eval_mul]
      change 2 ^ q.eval (encScheme (x, k)).length *
        (Finset.univ.filter fun r : Cslib.BitString
          (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length) =>
          repeatThresholdVote encScheme R ρ V ((x, k), List.ofFn r) ≠ some b).card ≤
        2 ^ (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length)
      have hfilter :
          (Finset.univ.filter fun r : Cslib.BitString
            (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length) =>
            repeatThresholdVote encScheme R ρ V ((x, k), List.ofFn r) ≠ some b) =
          (Finset.univ.filter fun r : Cslib.BitString
            (R.eval (encScheme (x, k)).length * ρ.eval (encScheme (x, k)).length) =>
            thresholdVote (List.ofFn fun i : Fin (R.eval (encScheme (x, k)).length) =>
              V ((x, k), List.ofFn (Cslib.BitString.block r i))) ≠ some b) := by
        apply Finset.filter_congr
        intro r hr
        have hout := repeatThresholdVote_ofFn (enc := encScheme) (R := R) (ρ := ρ)
          (V := V) (a := (x, k)) r
        constructor
        · intro h
          exact hout ▸ h
        · intro h
          exact hout.symm ▸ h
      rw [hfilter, hR]
      exact hbound
    exact hbad hfail

/-- Exponential amplification of a randomized errorless scheme (dot-notation form). -/
alias DistProblem.IsRandErrorlessScheme.amplify := IsRandErrorlessScheme.amplify

/-- Threshold voting reduces a wrong-answer probability from at most `1/4` to
`2 ^ (-q(|x|))`. -/
private theorem wrong_answer_le_of_correct_rate {ρ q : Polynomial ℕ}
    {V : List Bool × List Bool → Option Bool} (x : List Bool) (b : Bool)
    (hcorr : CoinFractionGE Turing.MultiTapeTM.encBits ρ V x
      (· ≠ some (!b)) 3 4) :
    CoinFractionLE Turing.MultiTapeTM.encBits (200 * (q + 1) * ρ)
      (repeatThresholdVote Turing.MultiTapeTM.encBits (200 * (q + 1)) ρ V) x
      (· = some (!b)) 1 (2 ^ q.eval x.length) := by
  classical
  let R : Polynomial ℕ := 200 * (q + 1)
  let ℓ := (Turing.MultiTapeTM.encBits x).length
  let m := ρ.eval ℓ
  have hR : R.eval ℓ = 200 * (q.eval ℓ + 1) := by
    simp [R, Polynomial.eval_mul, Polynomial.eval_add]
  have hcorr' : 3 * 2 ^ m ≤
      4 * (Finset.univ.filter fun r : Cslib.BitString m =>
        V (x, List.ofFn r) ≠ some (!b)).card := by
    simpa [CoinFractionGE, m, ℓ] using hcorr
  have hbound := card_filter_thresholdVote_eq_not_le
    (m := ρ.eval ℓ) (e := q.eval ℓ)
    (fun r => V (x, List.ofFn r)) b hcorr'
  simp only [CoinFractionLE, one_mul]
  change 2 ^ q.eval ℓ *
    (Finset.univ.filter fun r : Fin ((R * ρ).eval ℓ) → Bool =>
      repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V (x, List.ofFn r) =
        some (!b)).card ≤ 2 ^ (R * ρ).eval ℓ
  rw [Polynomial.eval_mul]
  change 2 ^ q.eval ℓ *
    (Finset.univ.filter fun r : Cslib.BitString
      (R.eval ℓ * ρ.eval ℓ) =>
      repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V (x, List.ofFn r) =
        some (!b)).card ≤ 2 ^ (R.eval ℓ * ρ.eval ℓ)
  have hfilter :
      (Finset.univ.filter fun r : Cslib.BitString
        (R.eval ℓ * ρ.eval ℓ) =>
        repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V (x, List.ofFn r) =
          some (!b)) =
      (Finset.univ.filter fun r : Cslib.BitString
        (R.eval ℓ * ρ.eval ℓ) =>
        thresholdVote (List.ofFn fun i : Fin (R.eval ℓ) =>
          V (x, List.ofFn (Cslib.BitString.block r i))) = some (!b)) := by
    apply Finset.filter_congr
    intro r hr
    have hout := repeatThresholdVote_ofFn (enc := Turing.MultiTapeTM.encBits)
      (R := R) (ρ := ρ) (V := V) (a := x) r
    constructor
    · intro h
      exact hout ▸ h
    · intro h
      exact hout.symm ▸ h
  rw [hfilter, hR]
  exact hbound

/-- If fewer than a quarter of answers are `none` and at least three quarters are non-wrong,
threshold voting makes the probability of not answering correctly at most `2 ^ (-q(|x|))`. -/
private theorem successful_answer_le_of_rates {ρ q : Polynomial ℕ}
    {V : List Bool × List Bool → Option Bool} (x : List Bool) (b : Bool)
    (hcorr : CoinFractionGE Turing.MultiTapeTM.encBits ρ V x
      (· ≠ some (!b)) 3 4)
    (hnone : ¬ CoinFractionGE Turing.MultiTapeTM.encBits ρ V x (· = none) 1 4) :
    CoinFractionLE Turing.MultiTapeTM.encBits (200 * (q + 1) * ρ)
      (repeatThresholdVote Turing.MultiTapeTM.encBits (200 * (q + 1)) ρ V) x
      (· ≠ some b) 1 (2 ^ q.eval x.length) := by
  classical
  let R : Polynomial ℕ := 200 * (q + 1)
  let m := ρ.eval (Turing.MultiTapeTM.encBits x).length
  let f : Cslib.BitString m → Option Bool := fun r => V (x, List.ofFn r)
  have hcorr' : 3 * 2 ^ m ≤
      4 * (Finset.univ.filter fun r : Cslib.BitString m =>
        f r ≠ some (!b)).card := by
    simpa [CoinFractionGE, f, m] using hcorr
  have hnone' : ¬ 2 ^ m ≤
      4 * (Finset.univ.filter fun r : Cslib.BitString m => f r = none).card := by
    intro h
    exact hnone (by simpa [CoinFractionGE, f, m] using h)
  have hgood : 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
      f r = none).card ≤ 2 ^ m := by
    by_contra h
    have hge : 2 ^ m ≤ 4 * (Finset.univ.filter fun r : Cslib.BitString m =>
        f r = none).card := by omega
    exact hnone' hge
  have hbound := card_filter_thresholdVote_ne_some_le
    (m := m) (e := q.eval x.length) f b hcorr' hgood
  have hR : R.eval (Turing.MultiTapeTM.encBits x).length =
      200 * (q.eval x.length + 1) := by
    simp [R, Polynomial.eval_mul, Polynomial.eval_add]
  have hfail : CoinFractionLE Turing.MultiTapeTM.encBits (R * ρ)
      (repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V) x
      (· ≠ some b) 1 (2 ^ q.eval x.length) := by
    simp only [CoinFractionLE, one_mul]
    rw [Polynomial.eval_mul]
    change 2 ^ q.eval x.length *
      (Finset.univ.filter fun r : Cslib.BitString
        (R.eval (Turing.MultiTapeTM.encBits x).length *
          ρ.eval (Turing.MultiTapeTM.encBits x).length) =>
        repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V (x, List.ofFn r) ≠ some b).card ≤
      2 ^ (R.eval (Turing.MultiTapeTM.encBits x).length *
        ρ.eval (Turing.MultiTapeTM.encBits x).length)
    have hfilter :
        (Finset.univ.filter fun r : Cslib.BitString
          (R.eval (Turing.MultiTapeTM.encBits x).length *
            ρ.eval (Turing.MultiTapeTM.encBits x).length) =>
          repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V (x, List.ofFn r) ≠ some b) =
        (Finset.univ.filter fun r : Cslib.BitString
          (R.eval (Turing.MultiTapeTM.encBits x).length *
            ρ.eval (Turing.MultiTapeTM.encBits x).length) =>
          thresholdVote (List.ofFn fun i : Fin (R.eval (Turing.MultiTapeTM.encBits x).length) =>
            V (x, List.ofFn (Cslib.BitString.block r i))) ≠ some b) := by
      apply Finset.filter_congr
      intro r hr
      have hout := repeatThresholdVote_ofFn (enc := Turing.MultiTapeTM.encBits)
        (R := R) (ρ := ρ) (V := V) (a := x) r
      constructor
      · intro h
        exact hout ▸ h
      · intro h
        exact hout.symm ▸ h
    rw [hfilter, hR]
    exact hbound
  simpa [R] using hfail

/-- Exponential amplification of a randomized errorless algorithm with failure `δ`: wrong answers
have probability at most `2 ^ (-q(|x|))` on the support, and the instances on which correct answers
have probability below `1 - 2 ^ (-q(|x|))` have probability at most `δ n`. -/
theorem IsRandErrorlessAlgorithm.amplify {L : DistProblem} {δ : ℕ → ℝ≥0∞}
    {ρ : Polynomial ℕ}
    {V : List Bool × List Bool → Option Bool} (hV : L.IsRandErrorlessAlgorithm δ ρ V)
    (q : Polynomial ℕ) :
    ∃ (ρ' : Polynomial ℕ) (V' : List Bool × List Bool → Option Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V'
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) ∧
      (∀ n x (b : Bool), x ∈ (L.ens.dist n).support → (b = true ↔ x ∈ L.lang) →
        CoinFractionLE Turing.MultiTapeTM.encBits ρ' V' x (· = some (!b)) 1
          (2 ^ q.eval x.length)) ∧
      ∀ n, (L.ens.dist n).toOuterMeasure {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        ¬ CoinFractionLE Turing.MultiTapeTM.encBits ρ' V' x (· ≠ some b) 1
          (2 ^ q.eval x.length)} ≤ δ n := by
  let R : Polynomial ℕ := 200 * (q + 1)
  let V' := repeatThresholdVote Turing.MultiTapeTM.encBits R ρ V
  refine ⟨R * ρ, V', computableInPolyTime_repeatThresholdVote hV.polyTime R ρ, ?_, ?_⟩
  · intro n x b hx hb
    exact wrong_answer_le_of_correct_rate x b (hV.correct n x b hx hb)
  · intro n
    refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hV.failure_le n)
    rintro x ⟨hx, hsupp⟩
    rcases hx with ⟨b, hb, hbad⟩
    by_contra hfailure
    have hnone : ¬ CoinFractionGE Turing.MultiTapeTM.encBits ρ V x
        (· = none) 1 4 := by
      intro h
      exact hfailure (by simpa using h)
    exact hbad (successful_answer_le_of_rates x b
      (hV.correct n x b hsupp hb) hnone)

/-- Exponential amplification of a randomized errorless algorithm (dot-notation form). -/
alias DistProblem.IsRandErrorlessAlgorithm.amplify := IsRandErrorlessAlgorithm.amplify

/-! ### Quorum voting -/

/-- The quorum vote with threshold `r`: `some true` if more than `r` answers are `some true`,
otherwise `some false` if more than `r` answers are `some false`, otherwise `⊥`. -/
def quorumVote (r : ℕ) (os : List (Option Bool)) : Option Bool :=
  if r < os.count (some true) then some true
  else if r < os.count (some false) then some false
  else none

/-- The quorum vote is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_quorumVote (r : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (quorumVote r)
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
  unfold quorumVote
  fun_prop

/-- Run `V` on `36` consecutive rows of width `ρ(|enc a|)` of the coin string and take the quorum
vote with threshold `18` (a strict majority of the runs). -/
def repeatQuorumVote {α : Type} (enc : α ↪ List Bool) (ρ : Polynomial ℕ)
    (V : α × List Bool → Option Bool) (x : α × List Bool) : Option Bool :=
  quorumVote 18 (repeatVotes 36 (ρ.eval (enc x.1).length) V x)

/-- Repeated quorum voting of a polynomial-time verifier is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_repeatQuorumVote {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Option Bool}
    (hV : Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
    (ρ : Polynomial ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (repeatQuorumVote enc ρ V)
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
  unfold repeatQuorumVote quorumVote repeatVotes
  fun_prop

/-- On a full coin string, repeated quorum voting is the quorum vote of the answers of `V` on the
`36` blocks of the coin string. -/
theorem repeatQuorumVote_ofFn {α : Type} {enc : α ↪ List Bool} {ρ : Polynomial ℕ}
    {V : α × List Bool → Option Bool} (a : α)
    (w : Cslib.BitString (36 * ρ.eval (enc a).length)) :
    repeatQuorumVote enc ρ V (a, List.ofFn w) =
      quorumVote 18 (List.ofFn fun i : Fin 36 =>
        V (a, List.ofFn (Cslib.BitString.block w i))) := by
  rw [repeatQuorumVote, repeatVotes_ofFn]

/-- If `f` differs from `some c` on at least two thirds of the coin strings, then the quorum vote
of `36` independent blocks answers `some c` with probability at most `1/8`. -/
theorem card_filter_quorumVote_eq_some_le {m : ℕ} (f : Cslib.BitString m → Option Bool)
    (c : Bool)
    (h : 2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r => f r ≠ some c).card) :
    8 * (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
      quorumVote 18 (List.ofFn fun i : Fin 36 =>
        f (Cslib.BitString.block w i)) = some c).card ≤ 2 ^ (36 * m) := by
  classical
  let g : Cslib.BitString m → Prop := fun r => f r ≠ some c
  have hg : 2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun s : Cslib.BitString m => g s).card := by
    simpa [g] using h
  have hbound := Cslib.BitString.two_pow_mul_card_filter_card_filter_block_le
    (m := m) (e := 3) (R := 18) rfl g hg
  have hsubset :
      (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
        quorumVote 18 (List.ofFn fun i : Fin 36 => f (Cslib.BitString.block w i)) = some c) ⊆
      (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
        (Finset.univ.filter fun i : Fin 36 => g (Cslib.BitString.block w i)).card ≤ 18) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    let F : Fin 36 → Option Bool := fun i => f (Cslib.BitString.block w i)
    let ct : ℕ := (List.ofFn F).count (some true)
    let cf : ℕ := (List.ofFn F).count (some false)
    have hvote : 18 < (List.ofFn F).count (some c) := by
      cases c with
      | false =>
          change (if 18 < ct then some true else if 18 < cf then some false else none) =
            some false at hw
          by_cases htrue : 18 < ct
          · simp [htrue] at hw
          · have hfalse : 18 < cf := by simpa [htrue] using hw
            simpa only [cf] using hfalse
      | true =>
          change (if 18 < ct then some true else if 18 < cf then some false else none) =
            some true at hw
          by_cases htrue : 18 < ct
          · simpa only [ct] using htrue
          · simp [htrue] at hw
    have hcount :
        (List.ofFn F).count (some c) +
          (Finset.univ.filter fun i : Fin 36 => g (Cslib.BitString.block w i)).card = 36 := by
      have hcountList :
          (List.ofFn F).count (some c) =
            (Finset.univ.filter fun i : Fin 36 => F i = some c).card := by
        simp only [List.count_eq_countP, List.countP_ofFn, beq_iff_eq]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 36)))
        (p := fun i : Fin 36 => F i = some c)
      calc
        _ = (Finset.univ.filter fun i : Fin 36 => F i = some c).card +
            (Finset.univ.filter fun i : Fin 36 => F i ≠ some c).card := by
              rw [hcountList]
        _ = 36 := by
              simpa only [ne_eq, Finset.card_univ, Fintype.card_fin] using hpart
    omega
  calc
    8 * (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
      quorumVote 18 (List.ofFn fun i : Fin 36 => f (Cslib.BitString.block w i)) = some c).card
        ≤ 8 * (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
          (Finset.univ.filter fun i : Fin 36 => g (Cslib.BitString.block w i)).card ≤ 18).card :=
            Nat.mul_le_mul_left 8 (Finset.card_le_card hsubset)
    _ ≤ 2 ^ (36 * m) := by
      simpa only [show 2 ^ 3 = 8 by norm_num] using hbound

/-- If `f` answers `some b` on at least two thirds of the coin strings, then the quorum vote of
`36` independent blocks fails to answer `some b` with probability at most `1/8`. -/
theorem card_filter_quorumVote_ne_some_le {m : ℕ} (f : Cslib.BitString m → Option Bool)
    (b : Bool)
    (h : 2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r => f r = some b).card) :
    8 * (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
      quorumVote 18 (List.ofFn fun i : Fin 36 =>
        f (Cslib.BitString.block w i)) ≠ some b).card ≤ 2 ^ (36 * m) := by
  classical
  let g : Cslib.BitString m → Prop := fun r => f r = some b
  have htail := Cslib.BitString.two_pow_mul_card_filter_card_filter_block_le
    (e := 3) (R := 18) rfl g (by simpa [g] using h)
  have hsubset :
      (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
        quorumVote 18 (List.ofFn fun i : Fin 36 =>
          f (Cslib.BitString.block w i)) ≠ some b) ⊆
      (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
        (Finset.univ.filter fun i : Fin 36 =>
          f (Cslib.BitString.block w i) = some b).card ≤ 18) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_contra hle
    have hmany :
        18 < (Finset.univ.filter fun i : Fin 36 =>
          f (Cslib.BitString.block w i) = some b).card := by omega
    have hcountTrue :
        (List.ofFn fun i : Fin 36 => f (Cslib.BitString.block w i)).count (some true) =
          (Finset.univ.filter fun i : Fin 36 =>
            f (Cslib.BitString.block w i) = some true).card := by
      simp only [List.count_eq_countP, List.countP_ofFn, beq_iff_eq]
    have hcountFalse :
        (List.ofFn fun i : Fin 36 => f (Cslib.BitString.block w i)).count (some false) =
          (Finset.univ.filter fun i : Fin 36 =>
            f (Cslib.BitString.block w i) = some false).card := by
      simp only [List.count_eq_countP, List.countP_ofFn, beq_iff_eq]
    have hvote : quorumVote 18 (List.ofFn fun i : Fin 36 =>
        f (Cslib.BitString.block w i)) = some b := by
      cases b with
      | true =>
        have htrue : 18 < (Finset.univ.filter fun i : Fin 36 =>
            f (Cslib.BitString.block w i) = some true).card := by
          simpa using hmany
        rw [quorumVote, hcountTrue]
        simp [htrue]
      | false =>
        have hfalse : 18 < (Finset.univ.filter fun i : Fin 36 =>
            f (Cslib.BitString.block w i) = some false).card := by
          simpa using hmany
        have hpartition :
            (Finset.univ.filter fun i : Fin 36 =>
                f (Cslib.BitString.block w i) = some true).card +
              (Finset.univ.filter fun i : Fin 36 =>
                ¬ f (Cslib.BitString.block w i) = some true).card = 36 := by
          simpa using
            (Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin 36)))
              (p := fun i : Fin 36 =>
                f (Cslib.BitString.block w i) = some true))
        have hfalse_subset :
            (Finset.univ.filter fun i : Fin 36 =>
                f (Cslib.BitString.block w i) = some false) ⊆
              (Finset.univ.filter fun i : Fin 36 =>
                ¬ f (Cslib.BitString.block w i) = some true) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          intro ht
          rw [hi] at ht
          cases ht
        have hfalse_le :
            (Finset.univ.filter fun i : Fin 36 =>
                f (Cslib.BitString.block w i) = some false).card ≤
              (Finset.univ.filter fun i : Fin 36 =>
                ¬ f (Cslib.BitString.block w i) = some true).card :=
          Finset.card_le_card hfalse_subset
        have hnottrue : ¬ 18 < (Finset.univ.filter fun i : Fin 36 =>
            f (Cslib.BitString.block w i) = some true).card := by omega
        rw [quorumVote, hcountTrue, hcountFalse]
        simp [hnottrue, hfalse]
    exact hw hvote
  have hcard := Finset.card_le_card hsubset
  have htail' :
      8 * (Finset.univ.filter fun w : Cslib.BitString (36 * m) =>
        (Finset.univ.filter fun i : Fin 36 =>
          f (Cslib.BitString.block w i) = some b).card ≤ 18).card ≤
        2 ^ (36 * m) := by
    simpa [g] using htail
  exact (Nat.mul_le_mul_left 8 hcard).trans htail'

/-! ### Errorless classes inside heuristic classes -/

/-- Every problem with a randomized errorless scheme has a randomized heuristic scheme:
`AvgBPP ⊆ HeurBPP`. -/
theorem AvgBPP_subset_HeurBPP : AvgBPP ⊆ HeurBPP := by
  classical
  rintro L ⟨ρ, V, hV⟩
  obtain ⟨ρ', V', hV'poly, _, hV'fail⟩ := hV.amplify 3
  let V'' : (List Bool × ℕ) × List Bool → Bool := fun z => (V' z).getD false
  have hV''poly :
      Turing.MultiTapeTM.ComputableInPolyTime V''
        (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBool := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.optionGetD encBool).comp
      (hV'poly.prod (Turing.MultiTapeTM.ComputableInPolyTime.const false))
  refine ⟨ρ', V'', hV''poly, ?_⟩
  intro n k
  have hfail : (L.ens.dist n).toOuterMeasure
      {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
        ¬ CoinFractionLE encScheme ρ' V' (x, k) (· ≠ some b) 1 8} ≤
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa using hV'fail n k
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) hfail
  rintro x ⟨hx, hsupp⟩
  rcases hx with ⟨b, hb, hbad⟩
  refine ⟨b, hb, ?_⟩
  intro hgood
  let m := ρ'.eval (encScheme (x, k)).length
  let sb : Finset (Fin m → Bool) := Finset.univ.filter fun r =>
    V'' ((x, k), List.ofFn r) ≠ b
  let so : Finset (Fin m → Bool) := Finset.univ.filter fun r =>
    V' ((x, k), List.ofFn r) ≠ some b
  have hsubset : sb ⊆ so := by
    intro r hr
    simp only [sb, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [so, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    exact hr (by simp [V'', heq])
  have hcard : sb.card ≤ so.card := Finset.card_le_card hsubset
  have hbad' : 2 ^ m ≤ 4 * sb.card := by
    simpa [CoinFractionGE, m, sb] using hbad
  have hgood' : 8 * so.card ≤ 2 ^ m := by
    simpa [CoinFractionLE, m, so] using hgood
  have hfour : 4 * sb.card ≤ 4 * so.card := Nat.mul_le_mul_left 4 hcard
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

/-- Every problem with a randomized errorless algorithm with failure `δ` has a randomized heuristic
algorithm with error `δ`: `AvgDeltaBPP δ ⊆ HeurDeltaBPP δ`. -/
theorem AvgDeltaBPP_subset_HeurDeltaBPP (δ : ℕ → ℝ≥0∞) : AvgDeltaBPP δ ⊆ HeurDeltaBPP δ := by
  intro L hL
  rcases hL with ⟨ρ, V, hV⟩
  obtain ⟨ρ', V', hpoly, _, hfail⟩ := hV.amplify (3 : Polynomial ℕ)
  refine ⟨ρ', fun x => (V' x).getD false, ?_, ?_⟩
  · exact (ComputableInPolyTime.optionGetD encBool).comp
      (hpoly.prod (ComputableInPolyTime.const false))
  · intro n
    refine (MeasureTheory.OuterMeasure.mono _ ?_).trans (hfail n)
    intro x hx
    rcases hx with ⟨b, hb, hbad⟩
    refine ⟨b, hb, ?_⟩
    intro hgood
    have hcount :
        (Finset.univ.filter fun r : Fin (ρ'.eval (encBits x).length) → Bool =>
          (V' (x, List.ofFn r)).getD false ≠ b).card ≤
        (Finset.univ.filter fun r : Fin (ρ'.eval (encBits x).length) → Bool =>
          V' (x, List.ofFn r) ≠ some b).card := by
      apply Finset.card_le_card
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro hv
      apply hr
      rw [hv]
      rfl
    have hgood' :
        2 ^ (ρ'.eval (encBits x).length) ≤
          4 * (Finset.univ.filter fun r : Fin (ρ'.eval (encBits x).length) → Bool =>
            (V' (x, List.ofFn r)).getD false ≠ b).card := by
      simpa [CoinFractionGE] using hbad
    have hfail' :
        8 * (Finset.univ.filter fun r : Fin (ρ'.eval (encBits x).length) → Bool =>
          V' (x, List.ofFn r) ≠ some b).card ≤ 2 ^ (ρ'.eval (encBits x).length) := by
      simpa [CoinFractionLE] using hgood
    have hpow : 0 < 2 ^ (ρ'.eval (encBits x).length) := by positivity
    omega

private lemma mem_AvgBPP_iff_two_thirds_coinCount_congr {m n : ℕ} (h : m = n)
    (F : List Bool → Option Bool) (P : Option Bool → Prop) [DecidablePred P] :
    (Finset.univ.filter fun r : Fin m → Bool => P (F (List.ofFn r))).card =
      (Finset.univ.filter fun r : Fin n → Bool => P (F (List.ofFn r))).card := by
  classical
  let e : (Fin m → Bool) ≃ (Fin n → Bool) :=
    Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)
  refine Finset.card_equiv e ?_
  intro r
  have hlist : List.ofFn (e r) = List.ofFn r := by
    simpa [e, Equiv.arrowCongr, Function.comp_def, finCongr_symm_apply] using
      (List.ofFn_congr h r).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hlist]

/-- A problem is in `AvgBPP` if and only if it has a polynomial-time three-valued scheme that
answers wrongly with probability at most `1/8` on every instance of the support, and answers
correctly with probability at least `2/3` outside a set of probability at most `1/(k + 1)`. -/
theorem mem_AvgBPP_iff_two_thirds {L : DistProblem} :
    L ∈ AvgBPP ↔
      ∃ (ρ : Polynomial ℕ) (V : (List Bool × ℕ) × List Bool → Option Bool),
        Turing.MultiTapeTM.ComputableInPolyTime V
          (Turing.MultiTapeTM.encProd encScheme Turing.MultiTapeTM.encBits)
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) ∧
        (∀ n x k (b : Bool), x ∈ (L.ens.dist n).support → (b = true ↔ x ∈ L.lang) →
          CoinFractionLE encScheme ρ V (x, k) (· = some (!b)) 1 8) ∧
        ∀ n k, (L.ens.dist n).toOuterMeasure {x | ∃ b : Bool, (b = true ↔ x ∈ L.lang) ∧
          ¬ CoinFractionGE encScheme ρ V (x, k) (· = some b) 2 3} ≤
            ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  constructor
  · rintro ⟨ρ, V, hV⟩
    obtain ⟨ρ', V', hpoly, hwrong, hfail⟩ := hV.amplify (3 : Polynomial ℕ)
    refine ⟨ρ', V', hpoly, ?_, ?_⟩
    · intro n x k b hx hb
      simpa using hwrong n x k b hx hb
    · intro n k
      refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hfail n k)
      intro x hx
      rcases hx with ⟨hx, hsupp⟩
      rcases hx with ⟨b, hb, hbad⟩
      refine ⟨b, hb, ?_⟩
      intro hle
      apply hbad
      let m := ρ'.eval (encScheme (x, k)).length
      let good : Finset (Fin m → Bool) := Finset.univ.filter fun r =>
        V' ((x, k), List.ofFn r) = some b
      let bad : Finset (Fin m → Bool) := Finset.univ.filter fun r =>
        V' ((x, k), List.ofFn r) ≠ some b
      have hpartition : good.card + bad.card = 2 ^ m := by
        dsimp [good, bad]
        simpa [Fintype.card_fun] using
          (Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m → Bool)))
            (p := fun r => V' ((x, k), List.ofFn r) = some b))
      have hbad : 8 * bad.card ≤ 2 ^ m := by
        simpa [CoinFractionLE, m, bad] using hle
      have hsuccess : 2 * 2 ^ m ≤ 3 * good.card := by omega
      exact (by simpa [CoinFractionGE, m, good] using hsuccess)
  · rintro ⟨ρ, V, hpoly, hwrong, hgood⟩
    let ρ' : Polynomial ℕ := 36 * ρ
    let V' : (List Bool × ℕ) × List Bool → Option Bool :=
      repeatQuorumVote encScheme ρ V
    have hpoly' := computableInPolyTime_repeatQuorumVote hpoly ρ
    refine ⟨ρ', V', hpoly', ?_, ?_⟩
    · intro n x k b hx hb
      let m := ρ.eval (encScheme (x, k)).length
      let f : Cslib.BitString m → Option Bool := fun r => V ((x, k), List.ofFn r)
      have hwrongCount :
          8 * (Finset.univ.filter fun r : Cslib.BitString m =>
            f r = some (!b)).card ≤ 2 ^ m := by
        simpa [CoinFractionLE, m, f] using hwrong n x k b hx hb
      have hpartition :
          (Finset.univ.filter fun r : Cslib.BitString m => f r = some (!b)).card +
            (Finset.univ.filter fun r : Cslib.BitString m => f r ≠ some (!b)).card =
              2 ^ m := by
        simpa [Fintype.card_fun] using
          (Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Cslib.BitString m)))
            (p := fun r => f r = some (!b)))
      have hcorr :
          2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r : Cslib.BitString m =>
            f r ≠ some (!b)).card := by omega
      have hbound := card_filter_quorumVote_eq_some_le f (!b) hcorr
      have hR : ρ'.eval (encScheme (x, k)).length = 36 * m := by
        simp [ρ', Polynomial.eval_mul, m]
      have hfilter :
          (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = some (!b)) =
          (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
            quorumVote 18 (List.ofFn fun i : Fin 36 =>
              f (Cslib.BitString.block r i)) = some (!b)) := by
        apply Finset.filter_congr
        intro r hr
        have hout := repeatQuorumVote_ofFn (enc := encScheme) (ρ := ρ)
          (V := V) (a := (x, k)) r
        constructor
        · intro h
          exact hout ▸ h
        · intro h
          exact hout.symm ▸ h
      have hbound' :
          8 * (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = some (!b)).card ≤
              2 ^ (36 * m) := by
        rw [hfilter]
        exact hbound
      have hcountEq := mem_AvgBPP_iff_two_thirds_coinCount_congr hR
        (fun w => repeatQuorumVote encScheme ρ V ((x, k), w)) (fun o => o = some (!b))
      have hwrongCount' :
          8 * (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = some (!b)).card ≤
              2 ^ ρ'.eval (encScheme (x, k)).length := by
        calc
          _ = 8 * (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
              repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = some (!b)).card := by
                rw [hcountEq]
          _ ≤ 2 ^ (36 * m) := hbound'
          _ = _ := by rw [← hR]
      have hpartition' :
          (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = some (!b)).card +
          (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some (!b)).card =
              2 ^ ρ'.eval (encScheme (x, k)).length := by
        simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool] using
          (Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (ρ'.eval (encScheme (x, k)).length) → Bool)))
            (p := fun r =>
              repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = some (!b)))
      have hcorrectCount :
          3 * 2 ^ ρ'.eval (encScheme (x, k)).length ≤
            4 * (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some (!b)).card := by
        omega
      simpa only [CoinFractionGE, V'] using hcorrectCount
    · intro n k
      refine le_trans (PMF.toOuterMeasure_mono _ ?_) (hgood n k)
      intro x hx
      rcases hx with ⟨hx, hsupp⟩
      let b : Bool := decide (x ∈ L.lang)
      have hb : (b = true ↔ x ∈ L.lang) := by simp [b]
      refine ⟨b, hb, ?_⟩
      intro hbase
      let m := ρ.eval (encScheme (x, k)).length
      let f : Cslib.BitString m → Option Bool := fun r => V ((x, k), List.ofFn r)
      have hsuccess :
          2 * 2 ^ m ≤ 3 * (Finset.univ.filter fun r : Cslib.BitString m =>
            f r = some b).card := by
        simpa [CoinFractionGE, m, f] using hbase
      have hbound := card_filter_quorumVote_ne_some_le f b hsuccess
      have hR : ρ'.eval (encScheme (x, k)).length = 36 * m := by
        simp [ρ', Polynomial.eval_mul, m]
      have hnone :
          2 ^ ρ'.eval (encScheme (x, k)).length ≤
            4 * (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = none).card := by
        simpa only [Set.mem_ofPred_eq, CoinFractionGE, V', one_mul] using hx
      have hfilter :
          (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some b) =
          (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
            quorumVote 18 (List.ofFn fun i : Fin 36 =>
              f (Cslib.BitString.block r i)) ≠ some b) := by
        apply Finset.filter_congr
        intro r hr
        have hout := repeatQuorumVote_ofFn (enc := encScheme) (ρ := ρ)
          (V := V) (a := (x, k)) r
        constructor
        · intro h
          exact hout ▸ h
        · intro h
          exact hout.symm ▸ h
      have hbound' :
          8 * (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some b).card ≤
              2 ^ (36 * m) := by
        rw [hfilter]
        exact hbound
      have hcountEq := mem_AvgBPP_iff_two_thirds_coinCount_congr hR
        (fun w => repeatQuorumVote encScheme ρ V ((x, k), w)) (fun o => o ≠ some b)
      have hfailCount :
          8 * (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some b).card ≤
              2 ^ ρ'.eval (encScheme (x, k)).length := by
        calc
          _ = 8 * (Finset.univ.filter fun r : Cslib.BitString (36 * m) =>
              repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some b).card := by
                rw [hcountEq]
          _ ≤ 2 ^ (36 * m) := hbound'
          _ = _ := by rw [← hR]
      have hsubset :
          (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) = none) ⊆
          (Finset.univ.filter fun r : Fin (ρ'.eval (encScheme (x, k)).length) → Bool =>
            repeatQuorumVote encScheme ρ V ((x, k), List.ofFn r) ≠ some b) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [hr]
        simp
      have hcount := Finset.card_le_card hsubset
      have hpow : 0 < 2 ^ ρ'.eval (encScheme (x, k)).length := Nat.two_pow_pos _
      omega

end Cslib.Complexity
