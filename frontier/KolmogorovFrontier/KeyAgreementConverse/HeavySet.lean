/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementConverse.RikProtocol
public import KolmogorovFrontier.Shared.IoPromise
public import CslibFrontier.Crypto.Computational.KeyExchange
import KolmogorovFrontier.Shared.TimeBoundedLifts
import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.InteractiveKC.Model
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Kolmogorov.Conditional
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.BitString.UniformSplit
import KolmogorovFrontier.ProbKolmogorov.Basic
import CslibFrontier.Computability.Kolmogorov.Partrec

/-!
# The decider of the interactive Kolmogorov problem built from a key guesser

A key guesser for the weak replay-and-reconcile protocol gives a probabilistic decider for the
promise problem `RIKtP` restricted to `QDelta`: on an instance `(π, x, y)` it samples a hash seed,
runs the guesser on the canonical transcript of an accepting run with replay transcript `π` and
key `x`, and accepts iff the guess is `x`.

* NO side (soundness). The acceptance probabilities over all `x` of a given length sum to at most
  `2^{hashLen n}`, so few `x` are heavy (accepted with probability `> 1/3`); a heavy `x` is
  described by `π`, its index among the heavy words and a short correction, which contradicts the
  no-condition.
* YES side (completeness). If a yes-instance is accepted with probability `< 2/3`, it lies in the
  computable failure list of its length budget; the guesser fails on the coin events selecting the
  programs of the list, so a small failure probability makes the list short, and then `π` has a
  short description by its index in the list, contradicting the minimality of the budget.

Together with the existence of no-instances of every large length, a guesser that beats the
guessing bound `1 - n^{-β}` infinitely often puts the problem into `IoPromiseBPP`.

## Main definitions

* `Cslib.Crypto.rikDecider`, `Cslib.Crypto.rikAcc`: the decider and its acceptance probability.
* `Cslib.Crypto.failList`: the failure list of a length and a budget.
* `Cslib.Crypto.goodCoinsA`, `Cslib.Crypto.goodCoinsB`: the coin events selecting a program pair
  and a correction.

## Main results

* `Cslib.Crypto.rikDecider_sound`, `Cslib.Crypto.rikDecider_complete`: the two sides of the
  decider.
* `Cslib.Crypto.rikProtocol_guessBound`: hardness of the promise problem gives the weak protocol
  the guessing bound `1 - n^{-β}`.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Lemma 4.4 and
  Algorithm 4.5.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Appendix D.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov

namespace Cslib.Crypto

/-- The decider built from a key guesser `G`: on `(π, x, y)` with `n = |π|` it samples a seed
`h` of `hashLen n · n` bits, runs `G` on `(1^n, rikCanon p n π h (wordHash (hashLen n) h x))` and
accepts iff the guess is `x`. -/
noncomputable def rikDecider (p : RikParams)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool))
    (i : Cslib.Kolmogorov.Triple) : Cslib.ProbComp Bool := do
  let n := i.1.length
  let h ← Cslib.BitString.sampleList (p.hashLen n * n)
  let g ← Turing.MultiTapeTM.encBits <$>
    G n (rikCanon p n i.1 h (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h i.2.1))
  return decide (g = i.2.1)

/-- The acceptance probability of the decider on `(π, x, ·)`. -/
noncomputable def rikAcc (p : RikParams)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (π x : List Bool) : ENNReal :=
  Cslib.ProbComp.eval (rikDecider p G (π, x, x)) true

/-- The decider accepts `(π, x, y)` with probability `rikAcc p G π x` and rejects it with
probability `1 - rikAcc p G π x`. -/
theorem eval_rikDecider (p : RikParams)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (π x y : List Bool) :
    Cslib.ProbComp.eval (rikDecider p G (π, x, y)) true = rikAcc p G π x ∧
      Cslib.ProbComp.eval (rikDecider p G (π, x, y)) false = 1 - rikAcc p G π x := by
  have hignore : rikDecider p G (π, x, y) = rikDecider p G (π, x, x) := rfl
  constructor
  · rw [hignore, rikAcc]
  · rw [hignore]
    have hsum : Cslib.ProbComp.eval (rikDecider p G (π, x, x)) true +
        Cslib.ProbComp.eval (rikDecider p G (π, x, x)) false = 1 := by
      have h := PMF.tsum_coe (Cslib.ProbComp.eval (rikDecider p G (π, x, x)))
      rw [tsum_fintype, Fintype.sum_bool] at h
      simpa [add_comm] using h
    rw [rikAcc]
    apply ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
    simpa [add_comm] using hsum

/-- The acceptance probability is the average over uniform seeds `h` of the probability that `G`
outputs `x` on the canonical transcript of `h`. -/
theorem rikAcc_eq (p : RikParams) (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool))
    (π x : List Bool) :
    rikAcc p G π x = ∑' h : List Bool,
      Cslib.BitString.uniformList (p.hashLen π.length * π.length) h *
        Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
  let A : Cslib.ProbComp Bool := do
    let h ← Cslib.BitString.sampleList (p.hashLen π.length * π.length)
    let g ← Turing.MultiTapeTM.encBits <$>
      G π.length (rikCanon p π.length π h
        (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
    return decide (g = x)
  have henc : (Turing.MultiTapeTM.encBits : List Bool → List Bool) = id := by
    funext w
    exact Turing.MultiTapeTM.encBits_apply w
  have hinner (h : List Bool) :
      Cslib.ProbComp.eval (do
        let g ← Turing.MultiTapeTM.encBits <$>
          G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
        return decide (g = x)) true =
      Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
        (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
    simp only [Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure, PMF.bind_apply,
      PMF.pure_apply]
    rw [tsum_eq_single x]
    · rw [Cslib.ProbComp.eval_map, henc, PMF.map_id]
      simp
    · intro g hg
      simp [hg]
  have hsum : Cslib.ProbComp.eval A true =
      ∑' h : List Bool, Cslib.BitString.uniformList
        (p.hashLen π.length * π.length) h *
          Cslib.ProbComp.eval (do
            let g ← Turing.MultiTapeTM.encBits <$>
              G π.length (rikCanon p π.length π h
                (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
            return decide (g = x)) true := by
    simp only [A, Cslib.ProbComp.eval_bind, Cslib.BitString.eval_sampleList, PMF.bind_apply]
  calc
    rikAcc p G π x = Cslib.ProbComp.eval A true := rfl
    _ = ∑' h : List Bool, Cslib.BitString.uniformList
        (p.hashLen π.length * π.length) h *
          Cslib.ProbComp.eval (do
            let g ← Turing.MultiTapeTM.encBits <$>
              G π.length (rikCanon p π.length π h
                (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
            return decide (g = x)) true := hsum
    _ = ∑' h : List Bool, Cslib.BitString.uniformList
        (p.hashLen π.length * π.length) h *
          Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
      exact tsum_congr fun h => congrArg
        (fun z : ENNReal => Cslib.BitString.uniformList
          (p.hashLen π.length * π.length) h * z) (hinner h)

/-- The decider of a probabilistic polynomial-time guesser is probabilistic polynomial-time on
`encBitsTriple`. -/
theorem isPPTOn_rikDecider (p : RikParams)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG : G.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits)) :
    Cslib.Probability.IsPPTOn Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool
      (rikDecider p G) := by
  have hπlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.Triple => i.1.length)
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hsample : Cslib.Probability.IsPPTOn Cslib.Crypto.encBitsTriple
      Turing.MultiTapeTM.encBits
      (fun i => Cslib.BitString.sampleList (p.hashLen i.1.length * i.1.length)) := by
    apply Turing.MultiTapeTM.ComputableInPolyTime.sampleList
    rcases RikParams.computableInPolyTime_schedules p with ⟨_, hHash, _, _, _, _⟩
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (hHash.comp hπlen) hπlen
  have hG' : Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun a => Turing.MultiTapeTM.encBits <$> G a.1 a.2) := by
    change Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits (fun a => Turing.MultiTapeTM.encBits <$> G a.1 a.2)
      at hG
    exact hG
  have hPrep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Cslib.Kolmogorov.Triple × List Bool =>
        (q.1.1.length,
          rikCanon p q.1.1.length q.1.1 q.2
            (Cslib.BitString.LinearHash.wordHash (p.hashLen q.1.1.length) q.2 q.1.2.1)))
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    rcases RikParams.computableInPolyTime_schedules p with
      ⟨_, hHash, _, _, _, hEqLen⟩
    have hN : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Cslib.Kolmogorov.Triple × List Bool => q.1.1.length)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := by fun_prop
    have hπ : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Cslib.Kolmogorov.Triple × List Bool => q.1.1)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hh : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Cslib.Kolmogorov.Triple × List Bool => q.2)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hx : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : Cslib.Kolmogorov.Triple × List Bool => q.1.2.1)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hHashParam := hHash.comp hN
    have hWord := Cslib.BitString.LinearHash.computableInPolyTime_wordHash
      hHashParam hh hx
    have hTwo : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : Cslib.Kolmogorov.Triple × List Bool => 2)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 2
    have hParity := Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hN hTwo
    have hParityPad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hParity
    have hEqParam := hEqLen.comp hN
    have hOne : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : Cslib.Kolmogorov.Triple × List Bool => 1)
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 1
    have hEqPadCount := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hEqParam hOne
    have hEqPad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hEqPadCount
    have hEnd := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hEqPad
      (Turing.MultiTapeTM.ComputableInPolyTime.const [true])
    have hHashInput := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hh hWord
    have hInterleave := computableInPolyTime_interleave.comp (hHashInput.prod hEnd)
    have hCanon := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hπ hParityPad) hInterleave
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hN hCanon
  have hGuesserOnPrep := hG'.preprocess hPrep
  have hCompare : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (Cslib.Kolmogorov.Triple × List Bool) × List Bool =>
        decide (q.2 = q.1.1.2.1))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    fun_prop
  have hFinish := hGuesserOnPrep.map_with
    (f := fun a b => decide (b = a.1.2.1)) hCompare
  have hPPT := hsample.bind_with
    (right := Turing.MultiTapeTM.encBool)
    (second := fun i h => (fun g => decide (g = i.2.1)) <$>
      (Turing.MultiTapeTM.encBits <$>
        G i.1.length (rikCanon p i.1.length i.1 h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen i.1.length) h i.2.1))))
    (by simpa only [Function.comp_def] using hFinish)
  unfold rikDecider
  simpa only [bind_pure_comp, Turing.MultiTapeTM.encBits_apply] using hPPT

/-- Saved-coin budget for a canonical transcript at protocol parameter `n`. -/
private def exists_rikAcc_count_coinLength (p : RikParams) (c d n : ℕ) : ℕ :=
  c * ((2 * n + 1 + (n + n % 2 + 2 * p.eqLen n)) + 1) ^ d

/-- Common denominator exponent for the hash seed (of `hashLen n * n` bits) and the guesser's
saved coins. -/
private def exists_rikAcc_count_exponent (p : RikParams) (c d n : ℕ) : ℕ :=
  p.hashLen n * n + exists_rikAcc_count_coinLength p c d n

/-- Number of accepting pairs of hash seeds and guesser coins in the explicit enumerations. -/
private def exists_rikAcc_count_numerator (p : RikParams) (c d : ℕ)
    (ev : ((ℕ × List Bool) × List Bool) → List Bool) (π x : List Bool) : ℕ :=
  ((Cslib.Kolmogorov.enumBitLists (p.hashLen π.length * π.length)).map fun h =>
    ((Cslib.Kolmogorov.enumBitLists
        (exists_rikAcc_count_coinLength p c d π.length)).filter fun r =>
      decide (ev ((π.length, rikCanon p π.length π h
        (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x)), r) = x)).length).sum

/-- A PPT guesser has a computable evaluator on a fixed-length saved-coin tape. -/
private theorem exists_rikAcc_count_seededEvaluator
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG : G.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits)) :
    ∃ (c d : ℕ) (ev : ((ℕ × List Bool) × List Bool) → List Bool),
      Computable ev ∧
      ∀ (n : ℕ) (τ : List Bool),
        Cslib.ProbComp.eval (G n τ) =
          (Cslib.BitString.uniformList
            (c * ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits (n, τ)).length + 1) ^ d)).map
            (fun r => ev ((n, τ), r)) := by
  change Cslib.Probability.IsPPTOn
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits
    (fun input => Turing.MultiTapeTM.encBits <$> G input.1 input.2) at hG
  obtain ⟨c, d, evaluate, heff, hlaw⟩ := hG.exists_seeded_evaluator
  let ev : ((ℕ × List Bool) × List Bool) → List Bool := fun q => evaluate q.1 q.2
  have hBits : Computable Turing.MultiTapeTM.encBits :=
    Computable.id.of_eq fun w => (Turing.MultiTapeTM.encBits_apply w).symm
  have hInput : Computable
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.computable_encProd
      (Turing.MultiTapeTM.computable_encProd Turing.MultiTapeTM.computable_encUnary hBits) hBits
  have hEv : Computable ev := by
    have h := heff.isComputable.computable hInput Computable.id
      (fun w => Turing.MultiTapeTM.encBits_apply w)
    exact h.of_eq fun _ => rfl
  refine ⟨c, d, ev, hEv, ?_⟩
  intro n τ
  have henc : (Turing.MultiTapeTM.encBits : List Bool → List Bool) = id := by
    funext w
    exact Turing.MultiTapeTM.encBits_apply w
  have h := hlaw (n, τ)
  rw [Cslib.ProbComp.eval_map, henc, PMF.map_id] at h
  simpa [ev] using h

/-- `uniformList n` gives each word of length `n` probability `2⁻ⁿ` and every other word `0`. -/
private theorem exists_rikAcc_count_aux_uniformList_apply (n : ℕ) (word : List Bool) :
    Cslib.BitString.uniformList n word = if word.length = n then ((2 : ENNReal) ^ n)⁻¹ else 0 := by
  split_ifs with h
  · subst h
    rw [Cslib.BitString.uniformList, PMF.map_apply, tsum_eq_single word.get]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro r hr
      simp only [ite_eq_right_iff]
      exact fun h => absurd (List.ofFn_injective (by rw [← h, List.ofFn_get])) hr
  · exact PMF.apply_eq_zero_iff _ _ |>.2 fun hw =>
      h (Cslib.BitString.length_of_mem_support_uniformList hw)

/-- The probability of an output of a function of a uniform word is the fraction of the
enumerated words giving that output. -/
private theorem exists_rikAcc_count_aux_map_uniformList (L : ℕ) (f : List Bool → List Bool)
    (b : List Bool) :
    ((Cslib.BitString.uniformList L).map f) b =
      (((Cslib.Kolmogorov.enumBitLists L).filter fun r => decide (f r = b)).length : ENNReal) /
        2 ^ L := by
  rw [PMF.map_apply]
  set S : Finset (List Bool) :=
    ((Cslib.Kolmogorov.enumBitLists L).filter fun r => decide (f r = b)).toFinset with hS
  have hterm : ∀ r : List Bool, (if b = f r then
      Cslib.BitString.uniformList L r else 0) = if r ∈ S then ((2 : ENNReal) ^ L)⁻¹ else 0 := by
    intro r
    rw [exists_rikAcc_count_aux_uniformList_apply]
    simp only [hS, List.mem_toFinset, List.mem_filter, Cslib.Kolmogorov.mem_enumBitLists,
      decide_eq_true_eq]
    by_cases h1 : r.length = L
    · by_cases h2 : f r = b
      · simp [h1, h2]
      · have h3 : ¬ b = f r := fun h => h2 h.symm
        simp [h1, h2, h3]
    · simp [h1]
  refine (tsum_congr (fun r => ?_)).trans (b := ∑' r : List Bool,
    if r ∈ S then ((2 : ENNReal) ^ L)⁻¹ else 0) ?_
  · convert hterm r
  refine (tsum_eq_sum (s := S) (fun r hr => by simp [hr])).trans ?_
  rw [Finset.sum_congr rfl (fun r hr => ite_eq_left hr), Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv, hS, List.toFinset_card_of_nodup
      ((Cslib.Kolmogorov.nodup_enumBitLists L).filter _)]

/-- The acceptance probability is the explicit dyadic count of successful seeds and saved coins. -/
private theorem exists_rikAcc_count_dyadicIdentity
    {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {c d : ℕ} {ev : ((ℕ × List Bool) × List Bool) → List Bool}
    (hEval : ∀ (n : ℕ) (τ : List Bool),
      Cslib.ProbComp.eval (G n τ) =
        (Cslib.BitString.uniformList
          (c * ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encBits (n, τ)).length + 1) ^ d)).map
          (fun r => ev ((n, τ), r))) :
    ∀ π x : List Bool,
      rikAcc p G π x =
        (exists_rikAcc_count_numerator p c d ev π x : ENNReal) /
          2 ^ exists_rikAcc_count_exponent p c d π.length := by
  intro π x
  rw [rikAcc_eq]
  set n := π.length with hn
  set T : Finset (List Bool) :=
    (Cslib.Kolmogorov.enumBitLists (p.hashLen n * n)).toFinset with hT
  set R := exists_rikAcc_count_coinLength p c d n with hR
  have hL : 1 ≤ p.eqLen n := by
    have := RikParams.one_le_hashLen hp n
    unfold RikParams.eqLen
    omega
  have hper : ∀ h ∈ T,
      Cslib.ProbComp.eval (G n (rikCanon p n π h
        (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x))) x =
      ((((Cslib.Kolmogorov.enumBitLists R).filter fun r =>
        decide (ev ((n, rikCanon p n π h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x)), r) = x)).length : ℕ) :
          ENNReal) / 2 ^ R := by
    intro h hh
    have hh' : h.length = p.hashLen n * n := by
      simpa [hT, Cslib.Kolmogorov.mem_enumBitLists] using hh
    have hτ := length_rikCanon (p := p) (n := n) (π := π) (h := h)
      (w := Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x) hn.symm hh'
      (Cslib.BitString.LinearHash.length_wordHash _ _ _) hL
    rw [hEval n]
    have hRlen : c * ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encBits (n, rikCanon p n π h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x))).length + 1) ^ d = R := by
      simp [hR, exists_rikAcc_count_coinLength, Turing.MultiTapeTM.encProd_apply,
        Turing.MultiTapeTM.encUnary_apply, Turing.MultiTapeTM.encBits_apply, hτ]
    rw [hRlen]
    exact exists_rikAcc_count_aux_map_uniformList R _ x
  have hnum : (exists_rikAcc_count_numerator p c d ev π x : ENNReal) =
      ∑ h ∈ T, ((((Cslib.Kolmogorov.enumBitLists R).filter fun r =>
        decide (ev ((n, rikCanon p n π h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x)), r) = x)).length : ℕ) :
          ENNReal) := by
    unfold exists_rikAcc_count_numerator
    rw [hT, List.sum_toFinset _ (Cslib.Kolmogorov.nodup_enumBitLists _)]
    rw [Nat.cast_list_sum]
    simp only [List.map_map]
    rfl
  have hsupp : ∀ h ∉ T, Cslib.BitString.uniformList (p.hashLen n * n) h *
      Cslib.ProbComp.eval (G n (rikCanon p n π h
        (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x))) x = 0 := by
    intro h hh
    have : h.length ≠ p.hashLen n * n := by
      intro h'
      exact hh (by simpa [hT, Cslib.Kolmogorov.mem_enumBitLists] using h')
    rw [exists_rikAcc_count_aux_uniformList_apply, ite_eq_right this, zero_mul]
  rw [tsum_eq_sum hsupp, hnum, Finset.sum_congr rfl (fun h hh => by
    rw [hper h hh, exists_rikAcc_count_aux_uniformList_apply, ite_eq_left (by
      simpa [hT, Cslib.Kolmogorov.mem_enumBitLists] using hh)])]
  unfold exists_rikAcc_count_exponent
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, pow_add]
  rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  ring

/-- The explicit numerator is computable when the evaluator and length schedules are computable. -/
private theorem exists_rikAcc_count_numeratorComputable
    (p : RikParams) (c d : ℕ)
    {ev : ((ℕ × List Bool) × List Bool) → List Bool} (hEv : Computable ev) :
    Computable (fun q : List Bool × List Bool =>
      exists_rikAcc_count_numerator p c d ev q.1 q.2) := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, hHash, _, _, _, hEqLen⟩
  have hHashComp : Computable p.hashLen :=
    hHash.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hEqLenComp : Computable p.eqLen :=
    hEqLen.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hMul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hMod : Computable₂ (fun a b : ℕ => a % b) := Primrec.nat_mod.to_comp
  have hPow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hTwoN : Computable (fun n : ℕ => 2 * n) :=
    hMul.comp (Computable.const 2) Computable.id
  have hModTwo : Computable (fun n : ℕ => n % 2) :=
    hMod.comp Computable.id (Computable.const 2)
  have hTwiceEq : Computable (fun n : ℕ => 2 * p.eqLen n) :=
    hMul.comp (Computable.const 2) hEqLenComp
  have hSeedLength : Computable (fun n : ℕ => n + n % 2 + 2 * p.eqLen n) :=
    hAdd.comp (hAdd.comp Computable.id hModTwo) hTwiceEq
  have hInputLength : Computable
      (fun n : ℕ => 2 * n + 1 + (n + n % 2 + 2 * p.eqLen n)) :=
    hAdd.comp (hAdd.comp hTwoN (Computable.const 1)) hSeedLength
  have hBudgetBase : Computable
      (fun n : ℕ => 2 * n + 1 + (n + n % 2 + 2 * p.eqLen n) + 1) :=
    hAdd.comp hInputLength (Computable.const 1)
  have hBudgetPow : Computable (fun n : ℕ =>
      (2 * n + 1 + (n + n % 2 + 2 * p.eqLen n) + 1) ^ d) :=
    hPow.comp hBudgetBase (Computable.const d)
  have hCoinLength : Computable (exists_rikAcc_count_coinLength p c d) := by
    exact (hMul.comp (Computable.const c) hBudgetPow).of_eq fun _ => rfl
  have hListLength : Computable (fun q : List Bool × List Bool => q.1.length) :=
    Computable.list_length.comp Computable.fst
  have hSeedCount : Computable (fun q : List Bool × List Bool =>
      p.hashLen q.1.length * q.1.length) :=
    hMul.comp (hHashComp.comp hListLength) hListLength
  have hOuterEnum : Computable (fun q : List Bool × List Bool =>
      Cslib.Kolmogorov.enumBitLists (p.hashLen q.1.length * q.1.length)) :=
    Cslib.Kolmogorov.primrec_enumBitLists.to_comp.comp hSeedCount
  have hBits : Computable Turing.MultiTapeTM.encBits :=
    Computable.id.of_eq fun w => (Turing.MultiTapeTM.encBits_apply w).symm
  have hTripleEnc : Computable
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.computable_encProd
      (Turing.MultiTapeTM.computable_encProd hBits hBits) hBits
  have hCanonPoly : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((List Bool × List Bool) × List Bool) =>
        rikCanon p z.1.1.length z.1.1 z.2
          (Cslib.BitString.LinearHash.wordHash
            (p.hashLen z.1.1.length) z.2 z.1.2))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
    rcases RikParams.computableInPolyTime_schedules p with
      ⟨_, hHash, _, _, _, hEqLen⟩
    have hN : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) => z.1.1.length)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := by fun_prop
    have hπ : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) => z.1.1)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hh : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) => z.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hx : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ((List Bool × List Bool) × List Bool) => z.1.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := by fun_prop
    have hHashParam := hHash.comp hN
    have hWord := Cslib.BitString.LinearHash.computableInPolyTime_wordHash
      hHashParam hh hx
    have hTwo : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ((List Bool × List Bool) × List Bool) => 2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 2
    have hParity := Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hN hTwo
    have hParityPad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hParity
    have hEqParam := hEqLen.comp hN
    have hOne : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ((List Bool × List Bool) × List Bool) => 1)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 1
    have hEqPadCount := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hEqParam hOne
    have hEqPad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hEqPadCount
    have hEnd := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hEqPad
      (Turing.MultiTapeTM.ComputableInPolyTime.const [true])
    have hHashInput := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hh hWord
    have hInterleave := computableInPolyTime_interleave.comp (hHashInput.prod hEnd)
    have hCanon := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hπ hParityPad) hInterleave
    exact hCanon
  have hCanonComp : Computable (fun z : ((List Bool × List Bool) × List Bool) =>
      rikCanon p z.1.1.length z.1.1 z.2
        (Cslib.BitString.LinearHash.wordHash
          (p.hashLen z.1.1.length) z.2 z.1.2)) := by
    have h := hCanonPoly.isComputable.computable hTripleEnc Computable.id
      (fun w => Turing.MultiTapeTM.encBits_apply w)
    exact h.of_eq fun _ => rfl
  let inner : (List Bool × List Bool) × List Bool → List (List Bool) := fun a =>
    (Cslib.Kolmogorov.enumBitLists
      (exists_rikAcc_count_coinLength p c d a.1.1.length)).filter fun r =>
        decide (ev ((a.1.1.length,
          rikCanon p a.1.1.length a.1.1 a.2
            (Cslib.BitString.LinearHash.wordHash
              (p.hashLen a.1.1.length) a.2 a.1.2)), r) = a.1.2)
  have hEnumInner : Computable (fun a : (List Bool × List Bool) × List Bool =>
      Cslib.Kolmogorov.enumBitLists
        (exists_rikAcc_count_coinLength p c d a.1.1.length)) := by
    have hLen : Computable (fun a : (List Bool × List Bool) × List Bool => a.1.1.length) :=
      Computable.list_length.comp (Computable.fst.comp (Computable.fst.comp Computable.id))
    exact Cslib.Kolmogorov.primrec_enumBitLists.to_comp.comp (hCoinLength.comp hLen)
  have hFilterPred : Computable fun z :
      (((List Bool × List Bool) × List Bool) × List Bool) =>
        decide (ev ((z.1.1.1.length,
          rikCanon p z.1.1.1.length z.1.1.1 z.1.2
            (Cslib.BitString.LinearHash.wordHash
              (p.hashLen z.1.1.1.length) z.1.2 z.1.1.2)), z.2) = z.1.1.2) := by
    have hCanonArg : Computable (fun z :
        (((List Bool × List Bool) × List Bool) × List Bool) =>
          rikCanon p z.1.1.1.length z.1.1.1 z.1.2
            (Cslib.BitString.LinearHash.wordHash
              (p.hashLen z.1.1.1.length) z.1.2 z.1.1.2)) :=
      hCanonComp.comp Computable.fst
    have hN : Computable (fun z :
        (((List Bool × List Bool) × List Bool) × List Bool) => z.1.1.1.length) :=
      Computable.list_length.comp
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.id)))
    have hEvalInput : Computable (fun z :
        (((List Bool × List Bool) × List Bool) × List Bool) =>
          ((z.1.1.1.length,
            rikCanon p z.1.1.1.length z.1.1.1 z.1.2
              (Cslib.BitString.LinearHash.wordHash
                (p.hashLen z.1.1.1.length) z.1.2 z.1.1.2)), z.2)) := by
      exact Computable.pair (Computable.pair hN hCanonArg) Computable.snd
    have hEval : Computable (fun z :
        (((List Bool × List Bool) × List Bool) × List Bool) =>
          ev ((z.1.1.1.length,
            rikCanon p z.1.1.1.length z.1.1.1 z.1.2
              (Cslib.BitString.LinearHash.wordHash
                (p.hashLen z.1.1.1.length) z.1.2 z.1.1.2)), z.2)) :=
      hEv.comp hEvalInput
    have hX : Computable (fun z :
        (((List Bool × List Bool) × List Bool) × List Bool) => z.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.id))
    exact (Primrec.eq.decide.to_comp).comp hEval hX
  have hFilter : Computable inner := by
    exact Cslib.Kolmogorov.computable_list_filter hEnumInner hFilterPred.to₂
  have hInnerLength : Computable (fun a : (List Bool × List Bool) × List Bool =>
      (inner a).length) := Computable.list_length.comp hFilter
  have hMap : Computable (fun q : List Bool × List Bool =>
      (Cslib.Kolmogorov.enumBitLists (p.hashLen q.1.length * q.1.length)).map
        fun h => (inner (q, h)).length) := by
    exact Cslib.Kolmogorov.computable_list_map hOuterEnum hInnerLength.to₂
  have hSum : Computable (fun q : List Bool × List Bool =>
      ((Cslib.Kolmogorov.enumBitLists (p.hashLen q.1.length * q.1.length)).map
        fun h => (inner (q, h)).length).sum) :=
    (Primrec.list_sum Primrec.id).to_comp.comp hMap
  simpa [exists_rikAcc_count_numerator, inner] using hSum

/-- The common coin length and denominator exponents are computable from the unary schedules. -/
private theorem exists_rikAcc_count_exponentComputable (p : RikParams) (c d : ℕ) :
    Computable (exists_rikAcc_count_exponent p c d) := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, hHash, _, _, _, hEq⟩
  have hHashComp : Computable p.hashLen :=
    hHash.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hEqComp : Computable p.eqLen :=
    hEq.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hMul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hMod : Computable₂ (fun a b : ℕ => a % b) := Primrec.nat_mod.to_comp
  have hPow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hTwoN : Computable (fun n : ℕ => 2 * n) :=
    hMul.comp (Computable.const 2) Computable.id
  have hModTwo : Computable (fun n : ℕ => n % 2) :=
    hMod.comp Computable.id (Computable.const 2)
  have hTwiceEq : Computable (fun n : ℕ => 2 * p.eqLen n) :=
    hMul.comp (Computable.const 2) hEqComp
  have hSeedLength : Computable (fun n : ℕ => n + n % 2 + 2 * p.eqLen n) :=
    hAdd.comp (hAdd.comp Computable.id hModTwo) hTwiceEq
  have hInputLength : Computable
      (fun n : ℕ => 2 * n + 1 + (n + n % 2 + 2 * p.eqLen n)) :=
    hAdd.comp (hAdd.comp hTwoN (Computable.const 1)) hSeedLength
  have hBudgetBase : Computable
      (fun n : ℕ => 2 * n + 1 + (n + n % 2 + 2 * p.eqLen n) + 1) :=
    hAdd.comp hInputLength (Computable.const 1)
  have hBudgetPow : Computable (fun n : ℕ =>
      (2 * n + 1 + (n + n % 2 + 2 * p.eqLen n) + 1) ^ d) :=
    hPow.comp hBudgetBase (Computable.const d)
  have hBudget : Computable (exists_rikAcc_count_coinLength p c d) := by
    exact (hMul.comp (Computable.const c) hBudgetPow).of_eq fun _ => rfl
  have hSeedBits : Computable (fun n : ℕ => p.hashLen n * n) :=
    hMul.comp hHashComp Computable.id
  exact (hAdd.comp hSeedBits hBudget).of_eq fun _ => rfl

/-- The finite enumeration bounds the numerator by the size of its dyadic denominator. -/
private theorem exists_rikAcc_count_countBound
    (p : RikParams) (c d : ℕ) (ev : ((ℕ × List Bool) × List Bool) → List Bool)
    (π x : List Bool) :
    exists_rikAcc_count_numerator p c d ev π x ≤
      2 ^ exists_rikAcc_count_exponent p c d π.length := by
  let m := p.hashLen π.length * π.length
  let r := exists_rikAcc_count_coinLength p c d π.length
  have hinner (h : List Bool) :
      (((Cslib.Kolmogorov.enumBitLists r).filter fun z =>
        decide (ev ((π.length, rikCanon p π.length π h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x)), z) = x)).length)
        ≤ 2 ^ r := by
    calc
      _ ≤ (Cslib.Kolmogorov.enumBitLists r).length := List.length_filter_le _ _
      _ = 2 ^ r := Cslib.Kolmogorov.length_enumBitLists r
  have hsum :
      exists_rikAcc_count_numerator p c d ev π x ≤
        ((Cslib.Kolmogorov.enumBitLists m).length) * 2 ^ r := by
    unfold exists_rikAcc_count_numerator
    calc
      _ ≤ ((Cslib.Kolmogorov.enumBitLists m).map fun h => 2 ^ r).sum := by
        apply List.sum_le_sum
        intro h _
        exact hinner h
      _ = ((Cslib.Kolmogorov.enumBitLists m).length) * 2 ^ r := by simp
  calc
    exists_rikAcc_count_numerator p c d ev π x ≤
        ((Cslib.Kolmogorov.enumBitLists m).length) * 2 ^ r := hsum
    _ = 2 ^ (m + r) := by
      rw [Cslib.Kolmogorov.length_enumBitLists]
      exact (Nat.pow_add 2 m r).symm
    _ = 2 ^ exists_rikAcc_count_exponent p c d π.length := by
      simp [exists_rikAcc_count_exponent, m, r]

/-- For a probabilistic polynomial-time guesser, the acceptance probability is an exactly
computable dyadic rational: there are a computable count `cnt` and a computable exponent `e` with
`cnt π x ≤ 2 ^ e |π|` and `rikAcc p G π x = cnt π x / 2 ^ e |π|`. -/
theorem exists_rikAcc_count {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG : G.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits)) :
    ∃ (cnt : List Bool → List Bool → ℕ) (e : ℕ → ℕ),
      Computable (fun q : List Bool × List Bool => cnt q.1 q.2) ∧ Computable e ∧
      ∀ π x : List Bool, cnt π x ≤ 2 ^ e π.length ∧
        rikAcc p G π x = (cnt π x : ENNReal) / 2 ^ e π.length := by
  obtain ⟨c, d, ev, hEv, hEval⟩ := exists_rikAcc_count_seededEvaluator hG
  refine ⟨exists_rikAcc_count_numerator p c d ev, exists_rikAcc_count_exponent p c d,
    ?_, ?_, ?_⟩
  · exact exists_rikAcc_count_numeratorComputable p c d hEv
  · exact exists_rikAcc_count_exponentComputable p c d
  · intro π x
    have hbound := exists_rikAcc_count_countBound p c d ev π x
    have hidentity := exists_rikAcc_count_dyadicIdentity hp hEval π x
    exact ⟨hbound, by rw [hidentity]⟩

/-- For a fixed hash seed, partitioning words by their digest bounds total guessing mass by the
number of possible digests. -/
private lemma sum_rikAcc_le_fixedSeed (p : RikParams)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (π h : List Bool) :
    ∑ x ∈ (Cslib.Kolmogorov.enumBitLists π.length).toFinset,
      Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
        (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x ≤
      2 ^ p.hashLen π.length := by
  classical
  let m := p.hashLen π.length
  let S := (Cslib.Kolmogorov.enumBitLists π.length).toFinset
  let T := (Cslib.Kolmogorov.enumBitLists m).toFinset
  let H : List Bool → List Bool :=
    fun x => Cslib.BitString.LinearHash.wordHash m h x
  let ν : List Bool → List Bool → ENNReal := fun w x =>
    Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h w)) x
  let f : List Bool → ENNReal := fun x => ν (H x) x
  have hmaps : ∀ x ∈ S, H x ∈ T := by
    intro x hx
    simp only [T, H, List.mem_toFinset, Cslib.Kolmogorov.mem_enumBitLists]
    exact Cslib.BitString.LinearHash.length_wordHash m h x
  have hgroup : ∑ x ∈ S, f x =
      ∑ w ∈ T, ∑ x ∈ S with H x = w, f x := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmaps f
  have hreplace (w : List Bool) :
      (∑ x ∈ S with H x = w, f x) =
        ∑ x ∈ S with H x = w, ν w x := by
    apply Finset.sum_congr rfl
    intro x hx
    change ν (H x) x = ν w x
    rw [(Finset.mem_filter.mp hx).2]
  have hfiber (w : List Bool) :
      (∑ x ∈ S with H x = w, ν w x) ≤ 1 := by
    calc
      _ ≤ ∑' x : List Bool, ν w x := by
        exact sum_le_tsum (S.filter fun x => H x = w)
      _ = 1 := by simp [ν]
  have hTcard : (T.card : ENNReal) = 2 ^ m := by
    rw [show T.card = (Cslib.Kolmogorov.enumBitLists m).length by
      exact List.toFinset_card_of_nodup (Cslib.Kolmogorov.nodup_enumBitLists m)]
    rw [Cslib.Kolmogorov.length_enumBitLists]
    norm_cast
  calc
    _ = ∑ w ∈ T, ∑ x ∈ S with H x = w, f x := hgroup
    _ = ∑ w ∈ T, ∑ x ∈ S with H x = w, ν w x := by
      apply Finset.sum_congr rfl
      intro w hw
      exact hreplace w
    _ ≤ ∑ w ∈ T, 1 := Finset.sum_le_sum fun w hw => hfiber w
    _ = (T.card : ENNReal) := by simp
    _ = 2 ^ m := hTcard

/-- Heavy-set bound: the acceptance probabilities of all words `x` of length `|π|` sum to at
most `2 ^ hashLen |π|`. -/
theorem sum_rikAcc_le (p : RikParams)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (π : List Bool) :
    ∑ x ∈ (Cslib.Kolmogorov.enumBitLists π.length).toFinset, rikAcc p G π x ≤
      2 ^ p.hashLen π.length := by
  classical
  let S := (Cslib.Kolmogorov.enumBitLists π.length).toFinset
  let u := Cslib.BitString.uniformList (p.hashLen π.length * π.length)
  calc
    ∑ x ∈ S, rikAcc p G π x =
        ∑ x ∈ S, ∑' h : List Bool,
          u h * Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
      apply Finset.sum_congr rfl
      intro x hx
      exact rikAcc_eq p G π x
    _ = ∑' h : List Bool, ∑ x ∈ S,
          u h * Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
      symm
      exact Summable.tsum_finsetSum (fun x hx => CompleteLattice.summable)
    _ = ∑' h : List Bool, u h * (∑ x ∈ S,
          Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x) := by
      apply tsum_congr
      intro h
      rw [← Finset.mul_sum]
    _ ≤ ∑' h : List Bool, u h * (2 ^ p.hashLen π.length) := by
      apply tsum_le_tsum
      intro h
      exact mul_le_mul_of_nonneg_left (sum_rikAcc_le_fixedSeed p G π h) (by simp)
    _ = 2 ^ p.hashLen π.length := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- At most `3 · 2 ^ hashLen |π|` words `x` of length `|π|` are accepted with probability
`> 1/3`. -/
theorem card_heavy_le (p : RikParams)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (π : List Bool) :
    ((Cslib.Kolmogorov.enumBitLists π.length).toFinset.filter
      fun x => (3 : ENNReal)⁻¹ < rikAcc p G π x).card ≤ 3 * 2 ^ p.hashLen π.length := by
  let S := (Cslib.Kolmogorov.enumBitLists π.length).toFinset
  let H := S.filter fun x => (3 : ENNReal)⁻¹ < rikAcc p G π x
  have hcard : (H.card : ENNReal) * (3 : ENNReal)⁻¹ ≤
      ∑ x ∈ H, rikAcc p G π x := by
    simpa [nsmul_eq_mul] using
      (Finset.card_nsmul_le_sum H (fun x => rikAcc p G π x) ((3 : ENNReal)⁻¹)
        fun x hx => (Finset.mem_filter.mp hx).2.le)
  have hsum : ∑ x ∈ H, rikAcc p G π x ≤ 2 ^ p.hashLen π.length := by
    calc
      ∑ x ∈ H, rikAcc p G π x ≤ ∑ x ∈ S, rikAcc p G π x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          bot_le
      _ ≤ 2 ^ p.hashLen π.length := by
        simpa [S] using sum_rikAcc_le p G π
  have hbound : (H.card : ENNReal) ≤ (3 * 2 ^ p.hashLen π.length : ℕ) := by
    calc
      (H.card : ENNReal) = ((H.card : ENNReal) * (3 : ENNReal)⁻¹) * 3 := by
        rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ (2 ^ p.hashLen π.length : ENNReal) * 3 := by
        exact mul_le_mul_of_nonneg_right (hcard.trans hsum) (by norm_num)
      _ = (3 * 2 ^ p.hashLen π.length : ℕ) := by
        push_cast
        ring
  change H.card ≤ 3 * 2 ^ p.hashLen π.length
  exact_mod_cast hbound

private def rikDecider_sound_heavyList (cnt : List Bool → List Bool → ℕ)
    (e : ℕ → ℕ) (π : List Bool) : List (List Bool) :=
  (Cslib.Kolmogorov.enumBitLists π.length).filter fun x =>
    decide (2 ^ e π.length < 3 * cnt π x)

private def rikDecider_sound_decode (p : RikParams) (cnt : List Bool → List Bool → ℕ)
    (e : ℕ → ℕ) (q : List Bool × List Bool) : List Bool :=
  let π := q.1
  let w := q.2
  let m := p.hashLen π.length
  let xs := rikDecider_sound_heavyList cnt e π
  let x := xs.getD (Cslib.BitString.binaryValue (w.take (m + 2))) []
  let y := if w.getD (m + 2) true then x else
    (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
      (w.drop (m + 3)) x (p.T π.length)).getD x
  Cslib.Crypto.encBitsTriple (π, x, y)

/-- The index function returns a word's position in the heavy list and zero outside that list. -/
private def rikDecider_sound_indexFunction
    (p : RikParams) (cnt : List Bool → List Bool → ℕ) (e : ℕ → ℕ)
    (q : List Bool × List Bool) : List Bool :=
  (rikDecider_sound_heavyList cnt e q.1).getD
    (Cslib.BitString.binaryValue (q.2.take (p.hashLen q.1.length + 2))) []

/-- The equality bit indicates whether the index is below the heavy-list length. -/
private def rikDecider_sound_indexValidFunction
    (p : RikParams) (q : List Bool × List Bool) : Bool :=
  q.2.getD (p.hashLen q.1.length + 2) true

/-- The partial decoder runs the universal machine on an indexed description when its index
is valid. -/
private def rikDecider_sound_condRunFunction
    (p : RikParams) (cnt : List Bool → List Bool → ℕ) (e : ℕ → ℕ)
    (q : List Bool × List Bool) : Option (List Bool) :=
  Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
    (q.2.drop (p.hashLen q.1.length + 3))
    (rikDecider_sound_indexFunction p cnt e q)
    (p.T q.1.length)

/-- The output function selects the decoded key for an in-range index and the index otherwise. -/
private def rikDecider_sound_outputFunction
    (p : RikParams) (cnt : List Bool → List Bool → ℕ) (e : ℕ → ℕ)
    (q : List Bool × List Bool) : List Bool :=
  cond (rikDecider_sound_indexValidFunction p q)
    (rikDecider_sound_indexFunction p cnt e q)
    ((rikDecider_sound_condRunFunction p cnt e q).getD
      (rikDecider_sound_indexFunction p cnt e q))

/-- Every key accepted with probability above one third belongs to the heavy list. -/
private theorem rikDecider_sound_heavyList_membership
    {p : RikParams}
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcount : ∀ π x : List Bool, cnt π x ≤ 2 ^ e π.length ∧
      rikAcc p G π x = (cnt π x : ENNReal) / 2 ^ e π.length) :
    (∀ π x : List Bool, x.length = π.length →
      (1 : ENNReal) / 3 < rikAcc p G π x →
      x ∈ rikDecider_sound_heavyList cnt e π) ∧
    (∀ π : List Bool, (rikDecider_sound_heavyList cnt e π).length ≤
      3 * 2 ^ p.hashLen π.length) := by
  have hthreshold (π x : List Bool) :
      2 ^ e π.length < 3 * cnt π x ↔
        (1 : ENNReal) / 3 < rikAcc p G π x := by
    rw [(hcount π x).2]
    have hD0 : ((2 : ENNReal) ^ e π.length) ≠ 0 := by positivity
    have hDtop : ((2 : ENNReal) ^ e π.length) ≠ ⊤ := by simp
    have hthird0 : (3 : ENNReal) ≠ 0 := by norm_num
    have hthirdtop : (3 : ENNReal) ≠ ⊤ := by norm_num
    have hunit0 : (1 : ENNReal) / 3 ≠ 0 := by norm_num
    have hunittop : (1 : ENNReal) / 3 ≠ ⊤ := by norm_num
    have hthirdMul : ((1 : ENNReal) / 3) * 3 = 1 :=
      ENNReal.div_mul_cancel hthird0 hthirdtop
    have hthreeMul : (3 : ENNReal) * ((1 : ENNReal) / 3) = 1 := by
      rw [div_eq_mul_inv]
      simpa using ENNReal.mul_inv_cancel hthird0 hthirdtop
    constructor
    · intro h
      have hDlt : ((2 : ENNReal) ^ e π.length) <
          3 * (cnt π x : ENNReal) := by exact_mod_cast h
      have hscale := ENNReal.mul_lt_mul_left hunit0 hunittop hDlt
      have hscale' : ((2 : ENNReal) ^ e π.length) * ((1 : ENNReal) / 3) <
          (cnt π x : ENNReal) := by
        calc
          _ < (3 * (cnt π x : ENNReal)) * ((1 : ENNReal) / 3) := hscale
          _ = (cnt π x : ENNReal) *
              (3 * ((1 : ENNReal) / 3)) := by ac_rfl
          _ = (cnt π x : ENNReal) := by rw [hthreeMul, mul_one]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hD0) (Or.inl hDtop)).2
        (by simpa [mul_comm] using hscale')
    · intro h
      have hscale := ENNReal.mul_lt_mul_right hD0 hDtop h
      have hscale' : ((2 : ENNReal) ^ e π.length) * ((1 : ENNReal) / 3) <
          (cnt π x : ENNReal) := by
        calc
          _ < ((2 : ENNReal) ^ e π.length) *
              ((cnt π x : ENNReal) / (2 : ENNReal) ^ e π.length) := hscale
          _ = (cnt π x : ENNReal) := ENNReal.mul_div_cancel hD0 hDtop
      have hscale'' := ENNReal.mul_lt_mul_left hthird0 hthirdtop hscale'
      have hDlt : ((2 : ENNReal) ^ e π.length) <
          3 * (cnt π x : ENNReal) := by
        calc
          (2 : ENNReal) ^ e π.length =
              ((2 : ENNReal) ^ e π.length * ((1 : ENNReal) / 3)) * 3 := by
                rw [mul_assoc, hthirdMul, mul_one]
          _ < (cnt π x : ENNReal) * 3 := hscale''
          _ = 3 * (cnt π x : ENNReal) := mul_comm _ _
      exact_mod_cast hDlt
  constructor
  · intro π x hlen hacc
    apply List.mem_filter.mpr
    refine ⟨Cslib.Kolmogorov.mem_enumBitLists.mpr hlen, ?_⟩
    exact decide_eq_true_eq.mpr ((hthreshold π x).2 hacc)
  · intro π
    let enum := Cslib.Kolmogorov.enumBitLists π.length
    let xs := rikDecider_sound_heavyList cnt e π
    have hnd : xs.Nodup := by
      dsimp [xs, rikDecider_sound_heavyList]
      exact (Cslib.Kolmogorov.nodup_enumBitLists _).filter _
    have hset : xs.toFinset = enum.toFinset.filter fun x =>
        (1 : ENNReal) / 3 < rikAcc p G π x := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ xs := List.mem_toFinset.mp hx
        have hxf : x ∈ enum.filter fun x =>
            decide (2 ^ e π.length < 3 * cnt π x) := by
          simpa [xs, enum, rikDecider_sound_heavyList] using hx'
        have hxf := List.mem_filter.mp hxf
        have hacc : (1 : ENNReal) / 3 < rikAcc p G π x :=
          (hthreshold π x).1 (of_decide_eq_true hxf.2)
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxf.1, hacc⟩
      · intro hx
        rcases Finset.mem_filter.mp hx with ⟨hxenum, hacc⟩
        have hxlist : x ∈ enum := List.mem_toFinset.mp hxenum
        have hthr := (hthreshold π x).2 hacc
        apply List.mem_toFinset.mpr
        apply List.mem_filter.mpr
        exact ⟨by simpa [enum] using hxlist, decide_eq_true_eq.mpr hthr⟩
    calc
      xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (enum.toFinset.filter fun x =>
          (1 : ENNReal) / 3 < rikAcc p G π x).card := by rw [hset]
      _ ≤ 3 * 2 ^ p.hashLen π.length := by
        simpa [enum] using card_heavy_le p G π

/-- The heavy list is computable from its finite enumeration and computable predicate. -/
private theorem rikDecider_sound_heavyListComputable
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : Computable (fun q : List Bool × List Bool => cnt q.1 q.2))
    (he : Computable e) :
    Computable (fun π : List Bool => rikDecider_sound_heavyList cnt e π) := by
  have hLength : Computable (fun π : List Bool => π.length) :=
    Computable.list_length
  have hEnum : Computable (fun π : List Bool =>
      Cslib.Kolmogorov.enumBitLists π.length) :=
    Cslib.Kolmogorov.primrec_enumBitLists.to_comp.comp hLength
  have hPow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hMul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hLhs : Computable (fun q : List Bool × List Bool => 2 ^ e q.1.length) :=
    hPow.comp (Computable.const 2)
      (he.comp (Computable.list_length.comp Computable.fst))
  have hRhs : Computable (fun q : List Bool × List Bool => 3 * cnt q.1 q.2) :=
    hMul.comp (Computable.const 3) hcnt
  have hPred : Computable (fun q : List Bool × List Bool =>
      decide (2 ^ e q.1.length < 3 * cnt q.1 q.2)) :=
    (Primrec.nat_lt.decide.to_comp).comp hLhs hRhs
  have hPred₂ : Computable₂ (fun π : List Bool => fun x : List Bool =>
      decide (2 ^ e π.length < 3 * cnt π x)) := Computable₂.mk hPred
  have hFilter := Cslib.Kolmogorov.computable_list_filter hEnum hPred₂
  simpa [rikDecider_sound_heavyList] using hFilter

/-- The index of a word in the computable heavy list is computable. -/
private theorem rikDecider_sound_indexComputable
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hHeavy : Computable (fun π : List Bool => rikDecider_sound_heavyList cnt e π)) :
    Computable (rikDecider_sound_indexFunction p cnt e) := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, hHash, _, _, _, _⟩
  have hHashComp : Computable p.hashLen :=
    hHash.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hM : Computable (fun q : List Bool × List Bool => p.hashLen q.1.length) :=
    hHashComp.comp (Computable.list_length.comp Computable.fst)
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hTake : Computable (fun q : List Bool × List Bool =>
      q.2.take (p.hashLen q.1.length + 2)) := by
    exact (Primrec.list_take.to_comp).comp
      (hAdd.comp hM (Computable.const 2)) Computable.snd
  have hBoolNat : Primrec fun b : Bool => b.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by
      cases b <;> rfl
  have hStep : Primrec₂ fun (_ : List Bool) (a : ℕ × Bool) =>
      2 * a.1 + a.2.toNat := by
    exact Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
      (hBoolNat.comp (Primrec.snd.comp Primrec.snd))
  have hBinary : Computable Cslib.BitString.binaryValue := by
    have h : Primrec Cslib.BitString.binaryValue :=
      (Primrec.list_foldl Primrec.id (Primrec.const 0) hStep).of_eq fun _ => rfl
    exact h.to_comp
  have hIndex : Computable (fun q : List Bool × List Bool =>
      Cslib.BitString.binaryValue (q.2.take (p.hashLen q.1.length + 2))) :=
    hBinary.comp hTake
  have hList : Computable (fun q : List Bool × List Bool =>
      rikDecider_sound_heavyList cnt e q.1) := hHeavy.comp Computable.fst
  have hX : Computable (fun q : List Bool × List Bool =>
      (rikDecider_sound_heavyList cnt e q.1).getD
        (Cslib.BitString.binaryValue (q.2.take (p.hashLen q.1.length + 2))) []) :=
    Computable.option_getD
      (Computable.list_getElem?.comp hList hIndex) (Computable.const [])
  exact hX.of_eq fun _ => rfl

/-- The decoder's equality-bit lookup is computable. -/
private theorem rikDecider_sound_indexValidComputable
    (p : RikParams) :
    Computable (rikDecider_sound_indexValidFunction p) := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, hHash, _, _, _, _⟩
  have hHashComp : Computable p.hashLen :=
    hHash.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hN : Computable (fun q : List Bool × List Bool => q.1.length) :=
    Computable.list_length.comp Computable.fst
  have hM : Computable (fun q : List Bool × List Bool => p.hashLen q.1.length) :=
    hHashComp.comp hN
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hIndex : Computable (fun q : List Bool × List Bool =>
      p.hashLen q.1.length + 2) := hAdd.comp hM (Computable.const 2)
  have hBits : Computable (fun q : List Bool × List Bool => q.2.getD
      (p.hashLen q.1.length + 2) true) :=
    Computable.option_getD
      (Computable.list_getElem?.comp Computable.snd hIndex) (Computable.const true)
  exact hBits.of_eq fun _ => rfl

/-- The conditional program, auxiliary word, and clock inputs are computable. -/
private theorem rikDecider_sound_condRunInputsComputable
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hX : Computable (rikDecider_sound_indexFunction p cnt e)) :
    Computable (fun q : List Bool × List Bool =>
      (q.2.drop (p.hashLen q.1.length + 3),
        (rikDecider_sound_indexFunction p cnt e q,
          p.T q.1.length))) := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, hHash, _, _, _, _⟩
  have hHashComp : Computable p.hashLen :=
    hHash.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hPow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hTimeComp : Computable p.T := by
    change Computable (fun n : ℕ => n ^ p.timeDeg + p.timeAdd)
    exact hAdd.comp (hPow.comp Computable.id (Computable.const p.timeDeg))
      (Computable.const p.timeAdd)
  have hN : Computable (fun q : List Bool × List Bool => q.1.length) :=
    Computable.list_length.comp Computable.fst
  have hM : Computable (fun q : List Bool × List Bool => p.hashLen q.1.length) :=
    hHashComp.comp hN
  have hTimeQ : Computable (fun q : List Bool × List Bool => p.T q.1.length) :=
    hTimeComp.comp hN
  have hProgram : Computable (fun q : List Bool × List Bool =>
      q.2.drop (p.hashLen q.1.length + 3)) :=
    (Primrec.list_drop.to_comp).comp
      (hAdd.comp hM (Computable.const 3)) Computable.snd
  exact Computable.pair hProgram (Computable.pair hX hTimeQ)

/-- The bounded conditional universal run is computable on its constructed inputs. -/
private theorem rikDecider_sound_condRunComputable
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hX : Computable (rikDecider_sound_indexFunction p cnt e)) :
    Computable (rikDecider_sound_condRunFunction p cnt e) := by
  have hMachine : Computable (fun q : List Bool × (List Bool × ℕ) =>
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q.1 q.2.1 q.2.2) :=
    by
      have hPoly :=
        Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_condUniversalTMRunFor
      exact hPoly.isComputable.computable_option_bits
        (Turing.MultiTapeTM.computable_encProd Computable.id
          (Turing.MultiTapeTM.computable_encProd Computable.id
            Turing.MultiTapeTM.computable_encUnary))
  have hInputs :=
    rikDecider_sound_condRunInputsComputable p hX
  have hRun := hMachine.comp hInputs
  exact hRun.of_eq fun q => rfl

/-- The selected decoder output is computable from the equality bit and conditional run. -/
private theorem rikDecider_sound_outputComputable
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hX : Computable (rikDecider_sound_indexFunction p cnt e)) :
    Computable (rikDecider_sound_outputFunction p cnt e) := by
  have hBit := rikDecider_sound_indexValidComputable p
  have hRun := rikDecider_sound_condRunComputable p hX
  exact Computable.cond hBit hX (Computable.option_getD hRun hX)

/-- The decoder that reads the heavy-word index and conditional program is computable. -/
private theorem rikDecider_sound_decoderComputable
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : Computable (fun q : List Bool × List Bool => cnt q.1 q.2))
    (he : Computable e) :
    Computable (rikDecider_sound_decode p cnt e) := by
  have hHeavy := rikDecider_sound_heavyListComputable hcnt he
  have hX := rikDecider_sound_indexComputable p hHeavy
  have hY := rikDecider_sound_outputComputable p hX
  have hBits : Computable Turing.MultiTapeTM.encBits :=
    Computable.id.of_eq fun w => (Turing.MultiTapeTM.encBits_apply w).symm
  have hEnc : Computable Cslib.Crypto.encBitsTriple :=
    Turing.MultiTapeTM.computable_encProd hBits
      (Turing.MultiTapeTM.computable_encProd hBits hBits)
  have hTriple : Computable (fun q : List Bool × List Bool =>
      (q.1, rikDecider_sound_indexFunction p cnt e q,
        rikDecider_sound_outputFunction p cnt e q)) :=
    Computable.pair Computable.fst (Computable.pair hX hY)
  have hResult : Computable (fun q : List Bool × List Bool =>
      Cslib.Crypto.encBitsTriple
        (q.1, rikDecider_sound_indexFunction p cnt e q,
          rikDecider_sound_outputFunction p cnt e q)) :=
    hEnc.comp hTriple
  refine hResult.of_eq ?_
  intro q
  simp only [rikDecider_sound_decode,
    rikDecider_sound_indexFunction, rikDecider_sound_outputFunction]
  cases hbit : q.2.getD (p.hashLen q.1.length + 2) true with
  | false =>
      have hbit' : q.2[p.hashLen q.1.length + 2]?.getD true = false := by
        simpa only [List.getD_eq_getElem?_getD] using hbit
      simp [rikDecider_sound_indexValidFunction,
        rikDecider_sound_condRunFunction, hbit']
      rfl
  | true =>
      have hbit' : q.2[p.hashLen q.1.length + 2]?.getD true = true := by
        simpa only [List.getD_eq_getElem?_getD] using hbit
      simp [rikDecider_sound_indexValidFunction,
        rikDecider_sound_condRunFunction, hbit']

/-- A heavy key close to the second output has a short decoder input that reconstructs the
triple. -/
private theorem rikDecider_sound_shortIndexCode
    {p : RikParams} {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    {t Δ : ℕ → ℕ} (hT : ∀ n, t n ≤ p.T n) {n : ℕ}
    {i : Cslib.Kolmogorov.Triple}
    (hπ : i.1.length = n) (hy : i.2.2.length = n)
    (hheavy : i.2.1 ∈ rikDecider_sound_heavyList cnt e i.1)
    (hheavyLen : (rikDecider_sound_heavyList cnt e i.1).length ≤
      3 * 2 ^ p.hashLen i.1.length)
    (hQ : i ∈ Cslib.Kolmogorov.QDelta t Δ) :
    ∃ w : List Bool, w.length ≤ p.hashLen n + 3 + Δ n ∧
      rikDecider_sound_decode p cnt e (i.1, w) = Cslib.Crypto.encBitsTriple i := by
  let m := p.hashLen n
  let xs := rikDecider_sound_heavyList cnt e i.1
  let j := xs.idxOf i.2.1
  have hmem : i.2.1 ∈ xs := by
    simpa [xs] using hheavy
  have hj : j < xs.length := List.idxOf_lt_length_of_mem hmem
  have hxsLen : xs.length ≤ 3 * 2 ^ m := by
    simpa [xs, m, hπ] using hheavyLen
  have hjBound : j < 2 ^ (m + 2) := by
    have hpow : 0 < 2 ^ m := Nat.pow_pos (by decide)
    calc
      j < xs.length := hj
      _ ≤ 3 * 2 ^ m := hxsLen
      _ < 4 * 2 ^ m := Nat.mul_lt_mul_of_pos_right (by decide) hpow
      _ = 2 ^ (m + 2) := by rw [Nat.pow_add]; norm_num; ring
  let u := Cslib.BitString.binaryWord (m + 2) j
  have huLen : u.length = m + 2 := by
    exact Cslib.BitString.length_binaryWord hjBound
  have huLenπ : u.length = p.hashLen i.1.length + 2 := by
    simpa [hπ, m] using huLen
  have hidxGet : xs.getD j [] = i.2.1 := by
    rw [List.getD_eq_getElem _ _ hj]
    simp [j]
  have hindex (v : List Bool) :
      xs.getD (Cslib.BitString.binaryValue ((u ++ v).take (m + 2))) [] = i.2.1 := by
    have htake : (m + 2) ≤ u.length := by rw [huLen]
    rw [List.take_append_of_le_length htake]
    rw [← huLen, List.take_length]
    simpa [u, Cslib.BitString.binaryValue_binaryWord] using hidxGet
  change i.2.1 = i.2.2 ∨
    (Cslib.Kolmogorov.condTimeBounded t i.2.1 i.2.2 ≤ (Δ i.1.length : ℕ∞) ∧
      Cslib.Kolmogorov.condTimeBounded t i.2.2 i.2.1 ≤ (Δ i.1.length : ℕ∞)) at hQ
  rcases hQ with hEq | ⟨_, hCond⟩
  · refine ⟨u ++ [true], ?_, ?_⟩
    · simp [u, huLen, m]
    · have hsent : (u ++ [true]).getD (p.hashLen i.1.length + 2) true = true := by
        rw [List.getD_append_right]
        · simp
        · simp [u, huLen, hπ, m]
      have hindex' :
          (rikDecider_sound_heavyList cnt e i.1).getD (Cslib.BitString.binaryValue
            ((u ++ [true]).take (p.hashLen i.1.length + 2))) [] = i.2.1 := by
        simpa [xs, hπ, m] using hindex [true]
      unfold rikDecider_sound_decode
      dsimp only
      apply congrArg Cslib.Crypto.encBitsTriple
      change (i.1,
          ((rikDecider_sound_heavyList cnt e i.1).getD
            (Cslib.BitString.binaryValue ((u ++ [true]).take
              (p.hashLen i.1.length + 2))) [],
            if (u ++ [true]).getD (p.hashLen i.1.length + 2) true then
              (rikDecider_sound_heavyList cnt e i.1).getD
                (Cslib.BitString.binaryValue ((u ++ [true]).take
                  (p.hashLen i.1.length + 2))) []
            else (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
              ((u ++ [true]).drop (p.hashLen i.1.length + 3))
              ((rikDecider_sound_heavyList cnt e i.1).getD
                (Cslib.BitString.binaryValue ((u ++ [true]).take
                  (p.hashLen i.1.length + 2))) [])
              (p.T i.1.length)).getD
                ((rikDecider_sound_heavyList cnt e i.1).getD
                  (Cslib.BitString.binaryValue ((u ++ [true]).take
                    (p.hashLen i.1.length + 2))) []))) =
        (i.1, (i.2.1, i.2.2))
      simp only [Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      constructor
      · exact hindex'
      · rw [hsent]
        simpa [hEq] using hindex'
  · have hCondN : Cslib.Kolmogorov.condTimeBounded t i.2.2 i.2.1 ≤
        (Δ n : ℕ∞) := by
      simpa [hπ] using hCond
    obtain ⟨q, hqLen, hqRun⟩ :=
      (Cslib.Kolmogorov.condTimeBounded_le_natCast_iff
        (t := t) (x := i.2.2) (y := i.2.1) (k := Δ n)).mp hCondN
    have hqAt : i.2.2 ∈
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q i.2.1 (t n) := by
      simpa [Cslib.Kolmogorov.DescriptionMethod.condUniversalTM_runFor, hy] using hqRun
    have hqAtT : i.2.2 ∈
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q i.2.1 (p.T n) :=
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor_mono q i.2.1
        (hT n) hqAt
    have hqEq : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
        q i.2.1 (p.T n) = some i.2.2 := Option.mem_def.mp hqAtT
    have hqEqπ : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
        q i.2.1 (p.T i.1.length) = some i.2.2 := by
      simpa [hπ] using hqEq
    let w := u ++ ([false] ++ q)
    refine ⟨w, ?_, ?_⟩
    · simp [w, u, huLen, m]
      omega
    · have hsent : w.getD (p.hashLen i.1.length + 2) true = false := by
        dsimp [w]
        change (u ++ ([false] ++ q)).getD (p.hashLen i.1.length + 2) true = false
        have hle : u.length ≤ p.hashLen i.1.length + 2 := by omega
        rw [List.getD_append_right u ([false] ++ q) true _ hle]
        have hidx : p.hashLen i.1.length + 2 - u.length = 0 := by omega
        rw [hidx]
        rfl
      have hdrop : w.drop (p.hashLen i.1.length + 3) = q := by
        change (u ++ ([false] ++ q)).drop (p.hashLen i.1.length + 3) = q
        rw [← List.append_assoc]
        have hlen : (u ++ [false]).length = p.hashLen i.1.length + 3 := by
          simp [huLenπ]
        have hle : p.hashLen i.1.length + 3 ≤ (u ++ [false]).length := by omega
        rw [List.drop_append_of_le_length hle]
        rw [List.drop_eq_nil_of_le (by omega)]
        simp
      have hindex' :
          (rikDecider_sound_heavyList cnt e i.1).getD (Cslib.BitString.binaryValue
            (w.take (p.hashLen i.1.length + 2))) [] = i.2.1 := by
        dsimp [w]
        simpa [xs, hπ, m] using hindex ([false] ++ q)
      unfold rikDecider_sound_decode
      dsimp only
      apply congrArg Cslib.Crypto.encBitsTriple
      change (i.1,
          ((rikDecider_sound_heavyList cnt e i.1).getD
            (Cslib.BitString.binaryValue (w.take
              (p.hashLen i.1.length + 2))) [],
            if w.getD (p.hashLen i.1.length + 2) true then
              (rikDecider_sound_heavyList cnt e i.1).getD
                (Cslib.BitString.binaryValue (w.take
                  (p.hashLen i.1.length + 2))) []
            else (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
              (w.drop (p.hashLen i.1.length + 3))
              ((rikDecider_sound_heavyList cnt e i.1).getD
                (Cslib.BitString.binaryValue (w.take
                  (p.hashLen i.1.length + 2))) [])
              (p.T i.1.length)).getD
                ((rikDecider_sound_heavyList cnt e i.1).getD
                  (Cslib.BitString.binaryValue (w.take
                    (p.hashLen i.1.length + 2))) []))) =
        (i.1, (i.2.1, i.2.2))
      simp only [Prod.mk.injEq]
      refine ⟨trivial, ?_⟩
      constructor
      · exact hindex'
      · rw [hsent, hdrop, hindex', hqEqπ]
        simp

/-- Soundness (NO side): if `t ≤ T`, eventually `Δ n ≤ d log₂ n` and `c2 log₂ n ≤ σN n`, and
`hashExp + d < c2`, then eventually every no-instance in `QDelta` with `|π| = n` is rejected with
probability at least `2/3`. -/
theorem rikDecider_sound {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG : G.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits))
    {t σN Δ : ℕ → ℕ} (hT : ∀ n, t n ≤ p.T n) {c2 d : ℝ}
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, c2 * Real.logb 2 n ≤ σN n)
    (hc2 : p.hashExp + d < c2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Cslib.Kolmogorov.Triple, i.1.length = n →
      i ∈ Cslib.Kolmogorov.rikNoRaw σN → i ∈ Cslib.Kolmogorov.QDelta t Δ →
        (2 : ENNReal) / 3 ≤ Cslib.ProbComp.eval (rikDecider p G i) false := by
  obtain ⟨cnt, e, hcntComp, heComp, hcount⟩ := exists_rikAcc_count hp hG
  have hheavy := rikDecider_sound_heavyList_membership hcount
  have hdecode := rikDecider_sound_decoderComputable p hcntComp heComp
  obtain ⟨c, hc⟩ := Cslib.Kolmogorov.exists_plain_le_plain_add_of_computable hdecode
  let gap : ℝ := c2 - p.hashExp - d
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let η : ℝ := min 1 (gap / 4)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηgap : η ≤ gap / 4 := min_le_right _ _
  have hHash := RikParams.eventually_hashLen_le hp hη
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.logb 2 (n : ℝ) :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 1
  have hDeltaAbs : ∀ᶠ n : ℕ in Filter.atTop,
      (Δ n : ℝ) ≤ |d| * Real.logb 2 (n : ℝ) := by
    filter_upwards [hΔ, hlog] with n hn hln
    have hln0 : 0 ≤ Real.logb 2 (n : ℝ) := le_trans (by norm_num) hln
    calc
      (Δ n : ℝ) ≤ d * Real.logb 2 (n : ℝ) := hn
      _ ≤ |d| * Real.logb 2 (n : ℝ) := by
        exact mul_le_mul_of_nonneg_right (le_abs_self d) hln0
  let f : ℕ → ℕ := fun n => p.hashLen n + 3 + Δ n
  let C : ℝ := p.hashExp + |d| + 4
  have hCpos : 0 < C := by
    dsimp [C]
    have hnonneg : 0 ≤ p.hashExp := by
      unfold RikParams.hashExp
      positivity
    positivity
  have hf : ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ C * Real.logb 2 (n : ℝ) := by
    filter_upwards [hHash, hDeltaAbs, hlog] with n hh hd hl
    have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := le_trans (by norm_num) hl
    have hthree : (3 : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) := by nlinarith
    have hcast : (f n : ℝ) = (p.hashLen n : ℝ) + 3 + (Δ n : ℝ) := by
      simp [f]
    rw [hcast]
    dsimp [C]
    calc
      (p.hashLen n : ℝ) + 3 + (Δ n : ℝ) ≤
          (p.hashExp + η) * Real.logb 2 (n : ℝ) +
            3 + |d| * Real.logb 2 (n : ℝ) := by linarith
      _ ≤ (p.hashExp + |d| + 4) * Real.logb 2 (n : ℝ) := by
        nlinarith [hη1, hl0, hthree]
  have hsd := Cslib.Crypto.eventually_length_sdNat_comp_le hf hη
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (4 + c : ℝ) / gap ≤ Real.logb 2 (n : ℝ) :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop |>.eventually_ge_atTop (2 * (4 + c : ℝ) / gap)
  have hmargin : ∀ᶠ n : ℕ in Filter.atTop,
      (p.hashLen n : ℝ) + 3 + Δ n +
        (Cslib.Kolmogorov.sdNat (f n)).length + c < (σN n : ℝ) := by
    filter_upwards [hHash, hΔ, hN, hsd, hlog, hlarge] with n hh hd hn hs hl hb
    have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := le_trans (by norm_num) hl
    have hcoeff : p.hashExp + d + 2 * η ≤ c2 - gap / 2 := by
      dsimp [gap]
      linarith [hηgap]
    have hupper : (p.hashLen n : ℝ) + 3 + Δ n +
        (Cslib.Kolmogorov.sdNat (f n)).length + c ≤
        (p.hashExp + d + 2 * η) * Real.logb 2 (n : ℝ) + 3 + c := by
      linarith
    have hdiff : (gap / 2) * Real.logb 2 (n : ℝ) ≥ 4 + c := by
      calc
        (gap / 2) * Real.logb 2 (n : ℝ) ≥
            (gap / 2) * (2 * (4 + c : ℝ) / gap) := by
              exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 4 + c := by field_simp [ne_of_gt hgap]
    have hstrict : (p.hashExp + d + 2 * η) * Real.logb 2 (n : ℝ) + 3 + c <
        c2 * Real.logb 2 (n : ℝ) := by
      have hcoeff' : p.hashExp + d + 2 * η + gap / 2 ≤ c2 := by linarith [hcoeff]
      nlinarith [hcoeff', hdiff, hl0]
    exact hupper.trans_lt (hstrict.trans_le hn)
  filter_upwards [hmargin] with n hmargin
  intro i hi hno hQ
  have hNo : i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
      Cslib.Kolmogorov.plain i.1 + (σN i.1.length : ℕ∞) ≤
        Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i) := by
    exact hno
  have hpi : i.2.1.length = n := by omega
  have hhy : i.2.2.length = n := by omega
  by_cases hacc : (1 : ENNReal) / 3 < rikAcc p G i.1 i.2.1
  · obtain ⟨w, hwlen, hdecode⟩ := rikDecider_sound_shortIndexCode
      hT hi hhy (hheavy.1 i.1 i.2.1 hNo.1.symm hacc) (hheavy.2 i.1) hQ
    have hplain := hc i.1 w
    rw [hdecode] at hplain
    have hbound : (σN n : ℕ∞) ≤
        ((p.hashLen n + 3 + Δ n + (Cslib.Kolmogorov.sdNat
          (p.hashLen n + 3 + Δ n)).length + c : ℕ) : ℕ∞) := by
      apply (ENat.add_le_add_iff_left
        (Cslib.Kolmogorov.plain_ne_top i.1)).mp
      calc
        Cslib.Kolmogorov.plain i.1 + (σN n : ℕ∞) ≤
            Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i) := by
              simpa [hi] using hNo.2.2
        _ ≤ Cslib.Kolmogorov.plain i.1 +
            ((w.length + (Cslib.Kolmogorov.sdNat w.length).length + c : ℕ) : ℕ∞) := hplain
        _ ≤ Cslib.Kolmogorov.plain i.1 +
            ((p.hashLen n + 3 + Δ n + (Cslib.Kolmogorov.sdNat
              (p.hashLen n + 3 + Δ n)).length + c : ℕ) : ℕ∞) := by
              have hsize := Nat.size_le_size hwlen
              have hsize2 := Nat.size_le_size hsize
              have hsdmono : (Cslib.Kolmogorov.sdNat w.length).length ≤
                  (Cslib.Kolmogorov.sdNat (p.hashLen n + 3 + Δ n)).length := by
                rw [Cslib.Kolmogorov.length_sdNat, Cslib.Kolmogorov.length_sdNat]
                omega
              have hnat : w.length + (Cslib.Kolmogorov.sdNat w.length).length + c ≤
                  p.hashLen n + 3 + Δ n +
                    (Cslib.Kolmogorov.sdNat (p.hashLen n + 3 + Δ n)).length + c := by omega
              apply (ENat.add_le_add_iff_left
                (Cslib.Kolmogorov.plain_ne_top i.1)).2
              exact_mod_cast hnat
    have hboundR : (σN n : ℝ) ≤
        (p.hashLen n : ℝ) + 3 + Δ n +
          (Cslib.Kolmogorov.sdNat (p.hashLen n + 3 + Δ n)).length + c := by
      exact_mod_cast hbound
    exact False.elim (not_lt_of_ge hboundR hmargin)
  · have haccle : rikAcc p G i.1 i.2.1 ≤ (1 : ENNReal) / 3 := le_of_not_gt hacc
    have hfalse := (eval_rikDecider p G i.1 i.2.1 i.2.2).2
    rw [hfalse]
    have haccle1 : rikAcc p G i.1 i.2.1 ≤ 1 := by
      exact haccle.trans (by norm_num)
    apply (ENNReal.le_sub_iff_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top haccle1) haccle1).2
    calc
      (2 : ENNReal) / 3 + rikAcc p G i.1 i.2.1 ≤
          (2 : ENNReal) / 3 + (1 : ENNReal) / 3 :=
        add_le_add_right haccle _
      _ = ((2 : ENNReal) + 1) / 3 := ENNReal.div_add_div_same
      _ = 3 / 3 := by norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)

/-- All program pairs `(u, v)` with `|u| + |v| ≤ ℓ`. -/
def programPairs (ℓ : ℕ) : List (List Bool × List Bool) :=
  (List.range (ℓ + 1)).flatMap fun a => (List.range (ℓ + 1 - a)).flatMap fun b =>
    (Cslib.Kolmogorov.enumBitLists a).flatMap fun u =>
      (Cslib.Kolmogorov.enumBitLists b).map fun v => (u, v)

/-- All programs of length at most `D`. -/
def shortPrograms (D : ℕ) : List (List Bool) :=
  (List.range (D + 1)).flatMap Cslib.Kolmogorov.enumBitLists

/-- The correction test: `x = y`, or some program of length at most `corrLen n` computes `x`
from `y` within `T n` steps. -/
def corrOK (p : RikParams) (n : ℕ) (x y : List Bool) : Bool :=
  decide (x = y) || (shortPrograms (p.corrLen n)).any fun q =>
    decide (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q y (p.T n) = some x)

/-- The failure list of a length `n` and a budget `ℓ`: the duplicate-free list of triples
`(π, x, y)` with all components of length `n` produced within `T n` steps by a program pair of
total length at most `ℓ`, passing the correction test, and with `3 cnt π x < 2 · 2 ^ e n`. -/
def failList (p : RikParams) (cnt : List Bool → List Bool → ℕ) (e : ℕ → ℕ) (n ℓ : ℕ) :
    List Cslib.Kolmogorov.Triple :=
  (((programPairs ℓ).filterMap fun q =>
      Cslib.Kolmogorov.interactiveRunFor q.1 q.2 (p.T n)).dedup).filter fun i =>
    decide (i.1.length = n) && decide (i.2.1.length = n) && decide (i.2.2.length = n) &&
      corrOK p n i.2.1 i.2.2 && decide (3 * cnt i.1 i.2.1 < 2 * 2 ^ e n)

private theorem mem_failList_programPairs {ℓ : ℕ} {u v : List Bool} :
    (u, v) ∈ programPairs ℓ ↔ u.length + v.length ≤ ℓ := by
  unfold programPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map,
    Cslib.Kolmogorov.mem_enumBitLists]
  constructor
  · rintro ⟨a, ha, b, hb, u', hu, v', hv, huv⟩
    cases huv
    omega
  · intro huv
    refine ⟨u.length, by omega, v.length, by omega, u, by simp, v, by simp, rfl⟩

private theorem mem_failList_shortPrograms {D : ℕ} {q : List Bool} :
    q ∈ shortPrograms D ↔ q.length ≤ D := by
  unfold shortPrograms
  simp only [List.mem_flatMap, List.mem_range, Cslib.Kolmogorov.mem_enumBitLists]
  constructor
  · rintro ⟨a, ha, hq⟩
    omega
  · intro hq
    exact ⟨q.length, by omega, rfl⟩

private theorem mem_failList_corrOK (p : RikParams) (n : ℕ) (x y : List Bool) :
    corrOK p n x y = true ↔
      (x = y ∨ ∃ q : List Bool, q.length ≤ p.corrLen n ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q y (p.T n) = some x) := by
  unfold corrOK
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  simp only [mem_failList_shortPrograms]

private theorem mem_failList_generated {p : RikParams} {n ℓ : ℕ}
    {i : Cslib.Kolmogorov.Triple} :
    i ∈ (((programPairs ℓ).filterMap fun q =>
        Cslib.Kolmogorov.interactiveRunFor q.1 q.2 (p.T n)).dedup) ↔
      ∃ pA pB : List Bool, pA.length + pB.length ≤ ℓ ∧
        Cslib.Kolmogorov.interactiveRunFor pA pB (p.T n) = some i := by
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨⟨pA, pB⟩, hpair, hrun⟩
    exact ⟨pA, pB, mem_failList_programPairs.mp hpair, hrun⟩
  · rintro ⟨pA, pB, hlen, hrun⟩
    exact ⟨(pA, pB), mem_failList_programPairs.mpr hlen, hrun⟩

/-- Membership in the failure list. -/
theorem mem_failList {p : RikParams} {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ} {n ℓ : ℕ}
    {i : Cslib.Kolmogorov.Triple} :
    i ∈ failList p cnt e n ℓ ↔
      i.1.length = n ∧ i.2.1.length = n ∧ i.2.2.length = n ∧
      (∃ pA pB : List Bool, pA.length + pB.length ≤ ℓ ∧
        Cslib.Kolmogorov.interactiveRunFor pA pB (p.T n) = some i) ∧
      (i.2.1 = i.2.2 ∨ ∃ q : List Bool, q.length ≤ p.corrLen n ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q i.2.2 (p.T n) = some i.2.1) ∧
      3 * cnt i.1 i.2.1 < 2 * 2 ^ e n := by
  unfold failList
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    mem_failList_generated, mem_failList_corrOK]
  simp only [and_assoc, and_left_comm, and_comm]

/-- The failure list has no duplicates. -/
theorem nodup_failList (p : RikParams) (cnt : List Bool → List Bool → ℕ) (e : ℕ → ℕ) (n ℓ : ℕ) :
    (failList p cnt e n ℓ).Nodup := by
  unfold failList
  exact List.Nodup.filter _ (List.nodup_dedup _)

/-- The protocol clock and correction budget are computable from their unary certificates. -/
private theorem computable_failList_schedules (p : RikParams) :
    Computable p.T ∧ Computable p.corrLen := by
  rcases RikParams.computableInPolyTime_schedules p with ⟨hT, _, hCorr, _, _, _⟩
  constructor
  · exact hT.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; change (List.replicate n true).length = n; simp)
  · exact hCorr.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; change (List.replicate n true).length = n; simp)

/-- The finite program and short-program enumerations are computable from their numeric bounds. -/
private theorem computable_failList_enumerations (p : RikParams) :
    Computable (fun z : ℕ × ℕ => programPairs z.2) ∧
      Computable (fun n : ℕ => shortPrograms (p.corrLen n)) := by
  have hShortPrimrec : Primrec shortPrograms := by
    unfold shortPrograms
    have hRange : Primrec (fun D : ℕ => List.range (D + 1)) :=
      Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
    have hEnum : Primrec₂ (fun D k : ℕ => Cslib.Kolmogorov.enumBitLists k) := by
      apply Primrec₂.mk
      exact Cslib.Kolmogorov.primrec_enumBitLists.comp (Primrec.snd.comp Primrec.id)
    exact Primrec.list_flatMap hRange hEnum
  have hProgramPairsPrimrec : Primrec programPairs := by
    unfold programPairs
    have hRangeA : Primrec (fun l : ℕ => List.range (l + 1)) :=
      Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
    have hRangeB : Primrec (fun q : ℕ × ℕ => List.range (q.1 + 1 - q.2)) :=
      Primrec.list_range.comp
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (Primrec.fst.comp Primrec.id) (Primrec.const 1))
          (Primrec.snd.comp Primrec.id))
    have hRangeB₂ : Primrec₂ (fun l a : ℕ => List.range (l + 1 - a)) :=
      Primrec₂.mk hRangeB
    have hEnumA : Primrec (fun q : ℕ × (ℕ × ℕ) =>
        Cslib.Kolmogorov.enumBitLists q.2.1) :=
      Cslib.Kolmogorov.primrec_enumBitLists.comp (Primrec.fst.comp Primrec.snd)
    have hPairMap : Primrec₂
        (fun q : ℕ × (ℕ × ℕ) => fun u : List Bool =>
          (Cslib.Kolmogorov.enumBitLists q.2.2).map fun v => (u, v)) := by
      apply Primrec₂.mk
      have hEnumB : Primrec (fun z : (ℕ × (ℕ × ℕ)) × List Bool =>
          Cslib.Kolmogorov.enumBitLists z.1.2.2) :=
        Cslib.Kolmogorov.primrec_enumBitLists.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      have hPairUV : Primrec₂
          (fun qu : (ℕ × (ℕ × ℕ)) × List Bool => fun v : List Bool => (qu.2, v)) := by
        apply Primrec₂.mk
        exact Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
      exact Primrec.list_map hEnumB hPairUV
    have hFlatU : Primrec (fun q : ℕ × (ℕ × ℕ) =>
        (Cslib.Kolmogorov.enumBitLists q.2.1).flatMap fun u =>
          (Cslib.Kolmogorov.enumBitLists q.2.2).map fun v => (u, v)) :=
      Primrec.list_flatMap hEnumA hPairMap
    have hRepack : Primrec (fun z : (ℕ × ℕ) × ℕ => (z.1.1, (z.1.2, z.2))) :=
      Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hFlatU₂ : Primrec₂ (fun la : ℕ × ℕ => fun b : ℕ =>
        (Cslib.Kolmogorov.enumBitLists la.2).flatMap fun u =>
          (Cslib.Kolmogorov.enumBitLists b).map fun v => (u, v)) := by
      apply Primrec₂.mk
      exact hFlatU.comp hRepack
    have hFlatB : Primrec (fun q : ℕ × ℕ =>
        (List.range (q.1 + 1 - q.2)).flatMap fun b =>
          (Cslib.Kolmogorov.enumBitLists q.2).flatMap fun u =>
            (Cslib.Kolmogorov.enumBitLists b).map fun v => (u, v)) :=
      Primrec.list_flatMap hRangeB hFlatU₂
    exact Primrec.list_flatMap hRangeA (Primrec₂.mk hFlatB)
  exact ⟨hProgramPairsPrimrec.to_comp.comp Computable.snd,
    hShortPrimrec.to_comp.comp (computable_failList_schedules p).2⟩

/-- The clocked interactive run is computable from the program pair and the time bound. -/
private theorem computable_failList_interactiveRun (p : RikParams) :
    Computable (fun z : (ℕ × ℕ) × (List Bool × List Bool) =>
      Cslib.Kolmogorov.interactiveRunFor z.2.1 z.2.2 (p.T z.1.1)) := by
  let encZ : ((ℕ × ℕ) × (List Bool × List Bool)) ↪ List Bool :=
    Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  rcases RikParams.computableInPolyTime_schedules p with ⟨hT, _, _, _, _, _⟩
  have hN : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × ℕ) × (List Bool × List Bool) => z.1.1)
      encZ Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hTime : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × ℕ) × (List Bool × List Bool) => p.T z.1.1)
      encZ Turing.MultiTapeTM.encUnary := hT.comp hN
  have hPA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × ℕ) × (List Bool × List Bool) => z.2.1)
      encZ Turing.MultiTapeTM.encBits := by
    fun_prop
  have hPB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × ℕ) × (List Bool × List Bool) => z.2.2)
      encZ Turing.MultiTapeTM.encBits := by
    fun_prop
  have hArgs : Turing.MultiTapeTM.IsComputable
      (fun z : (ℕ × ℕ) × (List Bool × List Bool) =>
        (z.2.1, (z.2.2, p.T z.1.1))) encZ
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)) := by
    have hInner : Turing.MultiTapeTM.IsComputable
        (fun z : (ℕ × ℕ) × (List Bool × List Bool) => (z.2.2, p.T z.1.1))
        encZ (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary) :=
      hPB.isComputable.prod (enc := Turing.MultiTapeTM.encProd
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary) hTime.isComputable
    exact hPA.isComputable.prod (enc := Turing.MultiTapeTM.encProd
      Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)) hInner
  have hCert : Turing.MultiTapeTM.IsComputable
      (fun z : List Bool × (List Bool × ℕ) =>
        Cslib.Kolmogorov.interactiveRunFor z.1 z.2.1 z.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary))
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) :=
    Cslib.Kolmogorov.computableInPolyTime_interactiveRunFor.isComputable
  have hFull : Turing.MultiTapeTM.IsComputable
      (fun z : (ℕ × ℕ) × (List Bool × List Bool) =>
        Cslib.Kolmogorov.interactiveRunFor z.2.1 z.2.2 (p.T z.1.1))
      encZ (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) := by
    simpa only [Function.comp_def] using hCert.comp hArgs
  have hB : Computable Turing.MultiTapeTM.encBits :=
    Computable.id.of_eq fun w => (Turing.MultiTapeTM.encBits_apply w).symm
  have hIn : Computable encZ :=
    Turing.MultiTapeTM.computable_encProd
      (Turing.MultiTapeTM.computable_encProd Turing.MultiTapeTM.computable_encUnary
        Turing.MultiTapeTM.computable_encUnary)
      (Turing.MultiTapeTM.computable_encProd hB hB)
  have hUndelimit : Computable Cslib.Encoding.undelimit :=
    Turing.MultiTapeTM.ComputableInPolyTime.undelimit.isComputable.computable_bits
  have hDrop : Computable Cslib.Encoding.dropDelimited :=
    Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.isComputable.computable_bits
  let decOut : List Bool → Cslib.Kolmogorov.Triple := fun u =>
    (Cslib.Encoding.undelimit u,
      Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited u),
      Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited u))
  have hDecOut : Computable decOut := by
    dsimp [decOut]
    exact Computable.pair hUndelimit
      (Computable.pair (hUndelimit.comp hDrop) (hDrop.comp hDrop))
  have hDec : ∀ b : Cslib.Kolmogorov.Triple, decOut (Cslib.Crypto.encBitsTriple b) = b := by
    intro b
    rcases b with ⟨a, c, d⟩
    simp only [decOut, Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append]
  exact Turing.MultiTapeTM.IsComputable.computable_option hFull hIn hDecOut hDec


/-- Compute the fixed-length bit-string enumeration using its recursive list construction. -/
private theorem computable_failList_enumBitLists :
    Computable Cslib.Kolmogorov.enumBitLists := by
  exact Cslib.Kolmogorov.primrec_enumBitLists.to_comp

/-- Compute the finite correction-program enumeration from the recursive bit-string enumeration. -/
private theorem computable_failList_shortPrograms (p : RikParams) :
    Computable (fun n : ℕ => shortPrograms (p.corrLen n)) := by
  have hCorrLen := (computable_failList_schedules p).2
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hRange : Computable (fun n : ℕ => List.range (p.corrLen n + 1)) :=
    Primrec.list_range.to_comp.comp (hAdd.comp hCorrLen (Computable.const 1))
  have hEnum : Computable₂
      (fun (_ : ℕ) (k : ℕ) => Cslib.Kolmogorov.enumBitLists k) := by
    apply Computable₂.mk
    exact computable_failList_enumBitLists.comp Computable.snd
  have hFlat := Cslib.Kolmogorov.computable_list_flatMap hRange hEnum
  exact hFlat.of_eq fun n => rfl

/-- The bounded conditional universal machine and finite correction search are computable. -/
private theorem computable_failList_corrOK (p : RikParams) :
    Computable₂ (fun n : ℕ => fun v : List Bool × List Bool => corrOK p n v.1 v.2) := by
  have hSchedules := computable_failList_schedules p
  have hShort := computable_failList_shortPrograms p
  have hMachine : Computable (fun q : List Bool × (List Bool × ℕ) =>
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q.1 q.2.1 q.2.2) := by
    have hPoly :=
      Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_condUniversalTMRunFor
    exact hPoly.isComputable.computable_option_bits
      (Turing.MultiTapeTM.computable_encProd Computable.id
        (Turing.MultiTapeTM.computable_encProd Computable.id
          Turing.MultiTapeTM.computable_encUnary))
  have hAnyPred : Computable₂
      (fun z : ℕ × (List Bool × List Bool) => fun q : List Bool =>
        decide (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
          q z.2.2 (p.T z.1) = some z.2.1)) := by
    apply Computable₂.mk
    let hQ : Computable (fun w : (ℕ × (List Bool × List Bool)) × List Bool => w.2) :=
      Computable.snd
    let hX : Computable (fun w : (ℕ × (List Bool × List Bool)) × List Bool => w.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    let hY : Computable (fun w : (ℕ × (List Bool × List Bool)) × List Bool => w.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    let hN : Computable (fun w : (ℕ × (List Bool × List Bool)) × List Bool => w.1.1) :=
      Computable.fst.comp Computable.fst
    have hMachineInput : Computable
        (fun w : (ℕ × (List Bool × List Bool)) × List Bool =>
          (w.2, (w.1.2.2, p.T w.1.1))) := by
      exact Computable.pair hQ (Computable.pair hY (hSchedules.1.comp hN))
    have hRun := hMachine.comp hMachineInput
    have hOutput : Computable
        (fun w : (ℕ × (List Bool × List Bool)) × List Bool => some w.1.2.1) :=
      Computable.option_some.comp hX
    exact Primrec.eq.decide.to_comp.comp hRun hOutput
  have hAny : Computable
      (fun z : ℕ × (List Bool × List Bool) =>
        (shortPrograms (p.corrLen z.1)).any fun q =>
          decide (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
            q z.2.2 (p.T z.1) = some z.2.1)) :=
    Cslib.Kolmogorov.computable_list_any (hShort.comp Computable.fst) hAnyPred
  have hEqual : Computable
      (fun z : ℕ × (List Bool × List Bool) => decide (z.2.1 = z.2.2)) := by
    exact Primrec.eq.decide.to_comp.comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have hResult : Computable
      (fun z : ℕ × (List Bool × List Bool) => corrOK p z.1 z.2.1 z.2.2) := by
    unfold corrOK
    exact (Primrec.or.to_comp.comp hEqual hAny).of_eq fun _ => rfl
  exact hResult.to₂

/-- Duplicate removal is a computable fold over the reversed input list. -/
private theorem computable_failList_dedup :
    Computable (fun l : List Cslib.Kolmogorov.Triple => l.dedup) := by
  have hMemRel : PrimrecRel
      (fun (acc : List Cslib.Kolmogorov.Triple) (a : Cslib.Kolmogorov.Triple) => a ∈ acc) :=
    (Primrec.eq.exists_mem_list).of_eq (by intro acc a; simp)
  have hMem : PrimrecPred (fun z : List Cslib.Kolmogorov.Triple × Cslib.Kolmogorov.Triple =>
      z.2 ∈ z.1) := hMemRel.comp Primrec.fst Primrec.snd
  have hStep : Primrec (fun z : List Cslib.Kolmogorov.Triple × Cslib.Kolmogorov.Triple =>
      if z.2 ∈ z.1 then z.1 else z.2 :: z.1) :=
    Primrec.ite hMem Primrec.fst (Primrec.list_cons.comp Primrec.snd Primrec.fst)
  have hStepComp : Computable₂ (fun (_ : List Cslib.Kolmogorov.Triple)
      (z : List Cslib.Kolmogorov.Triple × Cslib.Kolmogorov.Triple) =>
        if z.2 ∈ z.1 then z.1 else z.2 :: z.1) := by
    exact (hStep.to_comp.comp Computable.snd).to₂
  have hFold : Computable (fun l : List Cslib.Kolmogorov.Triple =>
      l.reverse.foldl (fun acc a => if a ∈ acc then acc else a :: acc) []) :=
    Cslib.Kolmogorov.computable_list_foldl Computable.list_reverse
      (Computable.const ([] : List Cslib.Kolmogorov.Triple)) hStepComp
  have hFoldEq : ∀ l : List Cslib.Kolmogorov.Triple,
      l.dedup = l.foldr (fun a acc => if a ∈ acc then acc else a :: acc) [] := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a ∈ l
      · rw [List.dedup_cons_of_mem ha, ih, List.foldr_cons]
        have hm : a ∈ List.foldr (fun a acc => if a ∈ acc then acc else a :: acc) [] l := by
          have hm' : a ∈ l.dedup := List.mem_dedup.mpr ha
          simpa [ih] using hm'
        simp [hm]
      · rw [List.dedup_cons_of_notMem ha, ih, List.foldr_cons]
        have hm : a ∉ List.foldr (fun a acc => if a ∈ acc then acc else a :: acc) [] l := by
          intro hm'
          apply ha
          have hm'' : a ∈ l.dedup := by simpa [ih] using hm'
          exact List.mem_dedup.mp hm''
        simp [hm]
  exact hFold.of_eq fun l => by
    calc
      l.reverse.foldl (fun acc a => if a ∈ acc then acc else a :: acc) [] =
          l.foldr (fun a acc => if a ∈ acc then acc else a :: acc) [] :=
        (List.foldr_eq_foldl_reverse).symm
      _ = l.dedup := (hFoldEq l).symm

/-- The final length, correction, and count-threshold filter is a computable predicate. -/
private theorem computable_failList_filterPredicate (p : RikParams)
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : Computable (fun q : List Bool × List Bool => cnt q.1 q.2)) (he : Computable e)
    (hcorr : Computable₂
      (fun n : ℕ => fun v : List Bool × List Bool => corrOK p n v.1 v.2)) :
    Computable₂ (fun q : ℕ × ℕ => fun i : Cslib.Kolmogorov.Triple =>
      decide (i.1.length = q.1) && decide (i.2.1.length = q.1) &&
        decide (i.2.2.length = q.1) && corrOK p q.1 i.2.1 i.2.2 &&
        decide (3 * cnt i.1 i.2.1 < 2 * 2 ^ e q.1)) := by
  apply Computable₂.mk
  have hMul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hPow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hLt : Computable₂ (fun a b : ℕ => decide (a < b)) :=
    Primrec.nat_lt.decide.to_comp
  have hAnd : Computable₂ (fun a b : Bool => a && b) := Primrec.and.to_comp
  have hLenEq : Computable₂ (fun a b : ℕ => decide (a = b)) := Primrec.eq.decide.to_comp
  let hN : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => z.1.1) :=
    Computable.fst.comp Computable.fst
  let hPi : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => z.2.1) :=
    Computable.fst.comp Computable.snd
  let hX : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => z.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  let hY : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => z.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hLenPi : Computable
      (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => decide (z.2.1.length = z.1.1)) :=
    hLenEq.comp (Computable.list_length.comp hPi) hN
  have hLenX : Computable
      (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => decide (z.2.2.1.length = z.1.1)) :=
    hLenEq.comp (Computable.list_length.comp hX) hN
  have hLenY : Computable
      (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => decide (z.2.2.2.length = z.1.1)) :=
    hLenEq.comp (Computable.list_length.comp hY) hN
  have hCorr : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple =>
      corrOK p z.1.1 z.2.2.1 z.2.2.2) :=
    hcorr.comp hN (Computable.pair hX hY)
  have hCount : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => cnt z.2.1 z.2.2.1) :=
    hcnt.comp (Computable.pair hPi hX)
  have hThreeCount : Computable
      (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => 3 * cnt z.2.1 z.2.2.1) :=
    hMul.comp (Computable.const 3) hCount
  have hExp : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => e z.1.1) := he.comp hN
  have hTwoPow : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => 2 ^ e z.1.1) :=
    hPow.comp (Computable.const 2) hExp
  have hTwoTwoPow : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple => 2 * 2 ^ e z.1.1) :=
    hMul.comp (Computable.const 2) hTwoPow
  have hThreshold : Computable (fun z : (ℕ × ℕ) × Cslib.Kolmogorov.Triple =>
      decide (3 * cnt z.2.1 z.2.2.1 < 2 * 2 ^ e z.1.1)) :=
    hLt.comp hThreeCount hTwoTwoPow
  exact hAnd.comp (hAnd.comp (hAnd.comp (hAnd.comp hLenPi hLenX) hLenY) hCorr) hThreshold

/-- For computable `cnt` and `e`, the failure list is a computable function of `(n, ℓ)`. -/
theorem computable_failList (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : Computable (fun q : List Bool × List Bool => cnt q.1 q.2)) (he : Computable e) :
    Computable (fun q : ℕ × ℕ => failList p cnt e q.1 q.2) := by
  have hPrograms := (computable_failList_enumerations p).1
  have hRun := computable_failList_interactiveRun p
  have hRuns : Computable (fun q : ℕ × ℕ =>
      (programPairs q.2).filterMap fun u =>
        Cslib.Kolmogorov.interactiveRunFor u.1 u.2 (p.T q.1)) := by
    apply Cslib.Kolmogorov.computable_list_filterMap hPrograms
    exact hRun.to₂
  have hDedupRuns : Computable (fun q : ℕ × ℕ =>
      ((programPairs q.2).filterMap fun u =>
        Cslib.Kolmogorov.interactiveRunFor u.1 u.2 (p.T q.1)).dedup) :=
    computable_failList_dedup.comp hRuns
  exact Cslib.Kolmogorov.computable_list_filter hDedupRuns
    (computable_failList_filterPredicate p hcnt he
      (computable_failList_corrOK p))

/-- Alice's phase-1 coin words that select the program `pA`. -/
def goodCoinsA (n : ℕ) (pA : List Bool) : Finset (List Bool) :=
  ((Cslib.Kolmogorov.enumBitLists (2 * n - pA.length)).map fun z =>
    Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ z).toFinset

/-- Bob's phase-1 coin words with program `pB`, correction index `v` and correction-pool
prefix `q`. -/
def goodCoinsB (p : RikParams) (n : ℕ) (pB : List Bool) (v : ℕ) (q : List Bool) :
    Finset (List Bool) :=
  (((Cslib.Kolmogorov.enumBitLists (2 * n - pB.length)).product
      (Cslib.Kolmogorov.enumBitLists (p.corrLen n - q.length))).map fun z =>
    Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z.1 ++
      Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z.2).toFinset

/-- Alice's coins select `pA` with probability `2^{-(idxLen n + |pA|)}`. -/
theorem prob_goodCoinsA {n : ℕ} {pA : List Bool} (hpA : pA.length ≤ 2 * n) :
    (Cslib.BitString.uniformList (RikParams.idxLen n + 2 * n)).toOuterMeasure
        (goodCoinsA n pA : Set (List Bool)) =
      ((2 : ENNReal)⁻¹) ^ (RikParams.idxLen n + pA.length) := by
  classical
  let k := 2 * n - pA.length
  let N := RikParams.idxLen n + 2 * n
  let f : List Bool → List Bool := fun z =>
    Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ z
  have hlt : pA.length < 2 ^ RikParams.idxLen n := by
    exact lt_of_le_of_lt hpA (RikParams.lt_two_pow_idxLen n)
  have hbin : (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length).length =
      RikParams.idxLen n := Cslib.BitString.length_binaryWord hlt
  have hinj : Function.Injective f := by
    intro z z' h
    exact List.append_cancel_left h
  have hnodup : (Cslib.Kolmogorov.enumBitLists k).map f |>.Nodup := by
    exact (Cslib.Kolmogorov.nodup_enumBitLists k).map hinj
  have hcard : (goodCoinsA n pA).card = 2 ^ k := by
    unfold goodCoinsA
    rw [List.toFinset_card_of_nodup hnodup, List.length_map,
      Cslib.Kolmogorov.length_enumBitLists]
  have hwordLen : ∀ r ∈ goodCoinsA n pA, r.length = N := by
    intro r hr
    unfold goodCoinsA at hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    have hzlen := Cslib.Kolmogorov.mem_enumBitLists.mp hz
    dsimp [f, N, k]
    simp only [List.length_append, hbin]
    omega
  rw [PMF.toOuterMeasure_apply_finset]
  calc
    (∑ r ∈ goodCoinsA n pA, Cslib.BitString.uniformList N r) =
        ∑ r ∈ goodCoinsA n pA, ((2 : ENNReal) ^ N)⁻¹ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [exists_rikAcc_count_aux_uniformList_apply, ite_eq_left (hwordLen r hr)]
    _ = ((goodCoinsA n pA).card : ENNReal) * ((2 : ENNReal) ^ N)⁻¹ := by simp
    _ = ((2 : ENNReal)⁻¹) ^ (RikParams.idxLen n + pA.length) := by
      rw [hcard]
      have hN : N = k + (RikParams.idxLen n + pA.length) := by
        dsimp [N, k]
        omega
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [hN, pow_add]
      have hpow0 : (2 : ENNReal) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpowTop : (2 : ENNReal) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowTop), ← mul_assoc,
        ENNReal.mul_inv_cancel hpow0 hpowTop, one_mul, ← ENNReal.inv_pow]

/-- Bob's coins select program `pB`, index `v` and correction-pool prefix `q` with probability
`2^{-(idxLen n + |pB| + corrIdxLen n + |q|)}`. -/
theorem prob_goodCoinsB {p : RikParams} {n v : ℕ} {pB q : List Bool} (hpB : pB.length ≤ 2 * n)
    (hq : q.length ≤ p.corrLen n) (hv : v < 2 ^ p.corrIdxLen n) :
    (Cslib.BitString.uniformList
        (RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n)).toOuterMeasure
        (goodCoinsB p n pB v q : Set (List Bool)) =
      ((2 : ENNReal)⁻¹) ^ (RikParams.idxLen n + pB.length + p.corrIdxLen n + q.length) := by
  classical
  let a := 2 * n - pB.length
  let c := p.corrLen n - q.length
  let N := RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n
  let K := RikParams.idxLen n + pB.length + p.corrIdxLen n + q.length
  let src := (Cslib.Kolmogorov.enumBitLists a).product
    (Cslib.Kolmogorov.enumBitLists c)
  let pre := Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB
  let middle := Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q
  let f : List Bool × List Bool → List Bool := fun z =>
    Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z.1 ++
      Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z.2
  have hidx : pB.length < 2 ^ RikParams.idxLen n :=
    Nat.lt_of_le_of_lt hpB (RikParams.lt_two_pow_idxLen n)
  have hprefixLen := Cslib.BitString.length_binaryWord hidx
  have hmiddleLen := Cslib.BitString.length_binaryWord hv
  have hExp : a + c + K = N := by
    dsimp [a, c, K, N]
    omega
  have hf_assoc (z : List Bool × List Bool) :
      f z = pre ++ (z.1 ++ (middle ++ z.2)) := by
    simp only [f, pre, middle, List.append_assoc]
  have hsource : src.Nodup := by
    dsimp [src]
    exact (Cslib.Kolmogorov.nodup_enumBitLists _).product
      (Cslib.Kolmogorov.nodup_enumBitLists _)
  have hinj : ∀ x ∈ src, ∀ y ∈ src, f x = f y → x = y := by
    intro x hx y hy heq
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    have hxe : x₁ ∈ Cslib.Kolmogorov.enumBitLists a ∧
        x₂ ∈ Cslib.Kolmogorov.enumBitLists c := by simpa [src] using hx
    have hye : y₁ ∈ Cslib.Kolmogorov.enumBitLists a ∧
        y₂ ∈ Cslib.Kolmogorov.enumBitLists c := by simpa [src] using hy
    have hlen : x₁.length = y₁.length := by
      rw [Cslib.Kolmogorov.mem_enumBitLists.mp hxe.1,
        Cslib.Kolmogorov.mem_enumBitLists.mp hye.1]
    have hconcat := (hf_assoc (x₁, x₂)).symm.trans
      (heq.trans (hf_assoc (y₁, y₂)))
    have htail : x₁ ++ (middle ++ x₂) = y₁ ++ (middle ++ y₂) :=
      List.append_right_injective pre hconcat
    obtain ⟨hfirst, hrest⟩ := List.append_inj htail hlen
    have hlast : x₂ = y₂ := List.append_right_injective middle hrest
    exact Prod.ext hfirst hlast
  have hmap : (src.map f).Nodup := hsource.map_on hinj
  have hcard : (goodCoinsB p n pB v q).card = 2 ^ a * 2 ^ c := by
    change ((src.map f).toFinset).card = 2 ^ a * 2 ^ c
    rw [List.toFinset_card_of_nodup hmap]
    rw [List.length_map]
    change ((Cslib.Kolmogorov.enumBitLists a).product
      (Cslib.Kolmogorov.enumBitLists c)).length = 2 ^ a * 2 ^ c
    calc
      ((Cslib.Kolmogorov.enumBitLists a).product
        (Cslib.Kolmogorov.enumBitLists c)).length =
          (Cslib.Kolmogorov.enumBitLists a).length *
            (Cslib.Kolmogorov.enumBitLists c).length := by
              exact List.length_product _ _
      _ = 2 ^ a * 2 ^ c := by
        rw [Cslib.Kolmogorov.length_enumBitLists, Cslib.Kolmogorov.length_enumBitLists]
  have hlength : ∀ w ∈ goodCoinsB p n pB v q, w.length = N := by
    intro w hw
    change w ∈ (src.map f).toFinset at hw
    have hmem : w ∈ src.map f := by simpa using hw
    rcases List.mem_map.mp hmem with ⟨z, hz, rfl⟩
    rcases z with ⟨z₁, z₂⟩
    have hzprod : z₁ ∈ Cslib.Kolmogorov.enumBitLists a ∧
        z₂ ∈ Cslib.Kolmogorov.enumBitLists c := by simpa [src] using hz
    rcases hzprod with ⟨hza, hzc⟩
    have hzaLen := Cslib.Kolmogorov.mem_enumBitLists.mp hza
    have hzcLen := Cslib.Kolmogorov.mem_enumBitLists.mp hzc
    change (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z₁ ++
      Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z₂).length = N
    simp only [List.length_append, hprefixLen, hzaLen, hmiddleLen, hzcLen]
    dsimp [a, c, N]
    omega
  have hpowAC : (2 : ENNReal) ^ a * (2 : ENNReal) ^ c =
      (2 : ENNReal) ^ (a + c) := by rw [← pow_add]
  have hpowN : (2 : ENNReal) ^ N =
      (2 : ENNReal) ^ (a + c) * (2 : ENNReal) ^ K := by
    rw [← hExp, pow_add]
  rw [PMF.toOuterMeasure_apply_finset]
  calc
    ∑ w ∈ goodCoinsB p n pB v q, Cslib.BitString.uniformList N w =
        ∑ _w ∈ goodCoinsB p n pB v q, ((2 : ENNReal) ^ N)⁻¹ := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [exists_rikAcc_count_aux_uniformList_apply, ite_eq_left (hlength w hw)]
    _ = (goodCoinsB p n pB v q).card * ((2 : ENNReal) ^ N)⁻¹ := by
      simp [nsmul_eq_mul]
    _ = ((2 : ENNReal) ^ a * (2 : ENNReal) ^ c) * ((2 : ENNReal) ^ N)⁻¹ := by
      rw [hcard]
      push_cast
      rfl
    _ = ((2 : ENNReal) ^ (a + c)) *
        (((2 : ENNReal) ^ (a + c)) * (2 : ENNReal) ^ K)⁻¹ := by
      rw [hpowAC, hpowN]
    _ = ((2 : ENNReal) ^ K)⁻¹ := by
      have hzero : (2 : ENNReal) ^ (a + c) ≠ 0 := by positivity
      have htop : (2 : ENNReal) ^ (a + c) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.mul_inv (Or.inl hzero) (Or.inl htop), ← mul_assoc,
        ENNReal.mul_inv_cancel hzero htop, one_mul]
    _ = ((2 : ENNReal)⁻¹) ^ K := by rw [← ENNReal.inv_pow]

/-- On coins selecting a program pair that produces `(π, x, y)` within `T n` steps and a
correction that turns `y` into `x`, the replay phase ends with `(π, x, x)`. -/
theorem rikPhase1_run_of_goodCoins {p : RikParams} {n v : ℕ} {pA pB q π x y rA rB : List Bool}
    (hrun : Cslib.Kolmogorov.interactiveRunFor pA pB (p.T n) = some (π, x, y))
    (hπ : π.length = n) (hx : x.length = n)
    (hpA : pA.length ≤ 2 * n) (hpB : pB.length ≤ 2 * n) (hq : q.length ≤ p.corrLen n)
    (hcorr : (v = 0 ∧ x = y) ∨
      (v = q.length + 1 ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q y (p.T n) = some x))
    (hA : rA ∈ goodCoinsA n pA) (hB : rB ∈ goodCoinsB p n pB v q) :
    (rikPhase1 p).run n [] [] rA rB = (π, x, x) := by
  have hAmem : rA ∈ (Cslib.Kolmogorov.enumBitLists (2 * n - pA.length)).map
      (fun z => Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ z) := by
    simpa [goodCoinsA] using hA
  obtain ⟨zA, hzA, hrA⟩ := List.mem_map.mp hAmem
  have hzAlen : zA.length = 2 * n - pA.length :=
    Cslib.Kolmogorov.mem_enumBitLists.mp hzA
  have hBmem : rB ∈
      (((Cslib.Kolmogorov.enumBitLists (2 * n - pB.length)).product
          (Cslib.Kolmogorov.enumBitLists (p.corrLen n - q.length))).map
        fun z => Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z.1 ++
          Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z.2) := by
    simpa [goodCoinsB] using hB
  obtain ⟨zB, hzB, hrB⟩ := List.mem_map.mp hBmem
  have hzB₁len : zB.1.length = 2 * n - pB.length :=
    Cslib.Kolmogorov.mem_enumBitLists.mp (List.mem_product.mp hzB).1
  have hzB₂len : zB.2.length = p.corrLen n - q.length :=
    Cslib.Kolmogorov.mem_enumBitLists.mp (List.mem_product.mp hzB).2
  have hwordB : (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length).length =
      RikParams.idxLen n :=
    Cslib.BitString.length_binaryWord
      (Nat.lt_of_le_of_lt hpB (RikParams.lt_two_pow_idxLen n))
  have hprelen :
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB.1).length =
        RikParams.idxLen n + 2 * n := by
    simp only [List.length_append, hwordB, hzB₁len]
    omega
  have hReplay := rikPhase1_run_of_interactiveRunFor
    (p := p) (n := n) (pA := pA) (pB := pB) (π := π) (x := x) (y := y)
    (zA := zA) (zB := zB.1)
    (rC := Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ zB.2)
    (xA := []) (xB := []) hrun hπ hx hpA hpB hzAlen hzB₁len
  have hReplay' :
      (rikPhase1 p).run n [] [] rA rB =
        (π, x, padTo n (correct p n rB y)) := by
    rw [← hrA, ← hrB]
    simpa [List.append_assoc] using hReplay
  have hcorrect : correct p n rB y = x := by
    rcases hcorr with ⟨hv, hxy⟩ | ⟨hv, hrunq⟩
    · have hzero : correct p n rB y = y := by
        rw [← hrB, hv]
        simpa [List.append_assoc] using
          (correct_coins_zero (p := p) (n := n)
            (pre := Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB.1)
            (rest := q ++ zB.2) (y := y) hprelen)
      simpa [hxy] using hzero
    · rw [← hrB, hv]
      simpa [List.append_assoc] using
        (correct_coins (p := p) (n := n)
          (pre := Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB.1)
          (q := q) (rest := zB.2) (y := y) (x := x) hprelen hq hrunq)
  calc
    (rikPhase1 p).run n [] [] rA rB = (π, x, padTo n (correct p n rB y)) := hReplay'
    _ = (π, x, x) := by rw [hcorrect, padTo_of_length hx]

/-- A coin pair selects at most one program pair. -/
theorem goodCoins_progs {p : RikParams} {n v v' : ℕ} {pA pB q pA' pB' q' rA rB : List Bool}
    (hpA : pA.length ≤ 2 * n) (hpB : pB.length ≤ 2 * n)
    (hpA' : pA'.length ≤ 2 * n) (hpB' : pB'.length ≤ 2 * n)
    (hA : rA ∈ goodCoinsA n pA) (hB : rB ∈ goodCoinsB p n pB v q)
    (hA' : rA ∈ goodCoinsA n pA') (hB' : rB ∈ goodCoinsB p n pB' v' q') :
    pA = pA' ∧ pB = pB' := by
  have hA_mem := hA
  simp only [goodCoinsA, List.mem_toFinset, List.mem_map] at hA_mem
  obtain ⟨zA, _, hrA⟩ := hA_mem
  have hA'_mem := hA'
  simp only [goodCoinsA, List.mem_toFinset, List.mem_map] at hA'_mem
  obtain ⟨zA', _, hrA'⟩ := hA'_mem
  have hB_mem := hB
  simp only [goodCoinsB, List.mem_toFinset, List.mem_map] at hB_mem
  obtain ⟨zB, _, hrB⟩ := hB_mem
  have hB'_mem := hB'
  simp only [goodCoinsB, List.mem_toFinset, List.mem_map] at hB'_mem
  obtain ⟨zB', _, hrB'⟩ := hB'_mem
  have hselA : aliceProg n rA = pA := by
    rw [← hrA]
    exact aliceProg_coins hpA
  have hselA' : aliceProg n rA = pA' := by
    rw [← hrA']
    exact aliceProg_coins hpA'
  have hselB : bobProg n rB = pB := by
    rw [← hrB]
    simpa only [List.append_assoc] using
      (bobProg_coins (n := n) (pB := pB)
        (rest := zB.1 ++ Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ zB.2) hpB)
  have hselB' : bobProg n rB = pB' := by
    rw [← hrB']
    simpa only [List.append_assoc] using
      (bobProg_coins (n := n) (pB := pB')
        (rest := zB'.1 ++ Cslib.BitString.binaryWord (p.corrIdxLen n) v' ++ q' ++ zB'.2) hpB')
  exact ⟨hselA.symm.trans hselA', hselB.symm.trans hselB'⟩

/-- The key-guessing game expands into uniform coin sums for the replay coins and hash seed. -/
private theorem failProb_ge_game_sum {p : RikParams}
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)} (n : ℕ) :
    ((rikProtocol p).toKeyExchange.anonKEGame G n) false =
      ∑' rA : List Bool, Cslib.BitString.uniformList
          (RikParams.idxLen n + 2 * n) rA *
        ∑' rB : List Bool, Cslib.BitString.uniformList
          (RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n) rB *
          ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen n * n) h *
            Cslib.ProbComp.eval (do
              let guess ← G n ((rikProtocol p).run n [] [] (rA ++ h) rB).1
              return decide (guess = ((rikProtocol p).run n [] [] (rA ++ h) rB).2.1)) false := by
  classical
  let μA := Cslib.BitString.uniformList (RikParams.idxLen n + 2 * n)
  let μB := Cslib.BitString.uniformList
    (RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n)
  let μH := Cslib.BitString.uniformList (p.hashLen n * n)
  let H : List Bool → List Bool → KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
    fun tapeA rB =>
      let o := (rikProtocol p).run n [] [] tapeA rB
      ⟨o.1, o.2.1, o.2.2⟩
  let F : List Bool → List Bool → List Bool →
      KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
    fun rA rB h => H (rA ++ h) rB
  have hExec : (rikProtocol p).toKeyExchange.execute n =
      μA.bind fun rA => μB.bind fun rB =>
        μH.bind fun h => PMF.pure (F rA rB h) := by
    rw [rikProtocol, Cslib.Crypto.AltProtocol.execute_seq]
    simp only [μA, μB, μH, eqTest, Cslib.BitString.uniformList_zero,
      PMF.pure_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rA hrA
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rB hrB
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro h hh
    have hrA_len := (Cslib.BitString.mem_support_uniformList_iff).mp hrA
    have hrB_len := (Cslib.BitString.mem_support_uniformList_iff).mp hrB
    have hh_len := (Cslib.BitString.mem_support_uniformList_iff).mp hh
    have hcoinsA : rA.length = (rikPhase1 p).coinsA n := by
      simpa [RikParams.idxLen, rikPhase1] using hrA_len
    have hcoinsB : rB.length = (rikPhase1 p).coinsB n := by
      simpa [rikPhase1] using hrB_len
    have hcoinsH : h.length = (eqTest p).coinsA n := by
      simpa [eqTest] using hh_len
    have hAtake : (rA ++ h).take ((rikPhase1 p).coinsA n) = rA :=
      List.take_left' hcoinsA
    have hAdrop : (rA ++ h).drop ((rikPhase1 p).coinsA n) = h :=
      List.drop_left' hcoinsA
    have hBtake : rB.take ((rikPhase1 p).coinsB n) = rB := by
      rw [← hcoinsB]
      exact List.take_of_length_le le_rfl
    have hBdrop : rB.drop ((rikPhase1 p).coinsB n) = [] := by
      rw [← hcoinsB, List.drop_length]
    simp only [F, H]
    rw [rikProtocol, Cslib.Crypto.AltProtocol.run_seq]
    simp [hAtake, hAdrop, hBtake, hBdrop, eqTest, List.append_assoc]
  let J : KeyExchange.Outcome (List Bool) (fun _ => List Bool) → PMF Bool := fun o =>
    Cslib.ProbComp.eval (do
      let guess ← G n o.transcript
      return decide (guess = o.aliceKey))
  rw [KeyExchange.anonKEGame, Game.withSetup]
  change ((rikProtocol p).toKeyExchange.execute n).bind J false = _
  rw [hExec]
  simp only [PMF.bind_bind, PMF.pure_bind]
  simp only [PMF.bind_apply]
  simp only [J, F, H, μA, μB, μH]

/-- Each failure-list triple has programs and a correction selector that realize it in the
protocol. -/
private theorem failList_witnesses {p : RikParams}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ} {n ℓ : ℕ} :
    ∀ i ∈ failList p cnt e n ℓ,
      ∃ w : (List Bool × List Bool) × (ℕ × List Bool),
        w.1.1.length + w.1.2.length ≤ ℓ ∧
        Cslib.Kolmogorov.interactiveRunFor w.1.1 w.1.2 (p.T n) = some i ∧
        w.2.2.length ≤ p.corrLen n ∧ w.2.1 < 2 ^ p.corrIdxLen n ∧
        ((w.2.1 = 0 ∧ i.2.1 = i.2.2) ∨
          (w.2.1 = w.2.2.length + 1 ∧
            Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor w.2.2 i.2.2
              (p.T n) = some i.2.1)) := by
  intro i hi
  rcases mem_failList.mp hi with
    ⟨_, _, _, ⟨pA, pB, hlen, hrun⟩, hcorr, _⟩
  rcases hcorr with hxy | ⟨q, hq, hrunq⟩
  · refine ⟨((pA, pB), (0, [])), hlen, hrun, by simp, ?_, ?_⟩
    · exact lt_of_le_of_lt (Nat.zero_le _) (RikParams.lt_two_pow_corrIdxLen p n)
    · exact Or.inl ⟨rfl, hxy⟩
  · refine ⟨((pA, pB), (q.length + 1, q)), hlen, hrun, hq, ?_, ?_⟩
    · exact Nat.lt_of_le_of_lt (Nat.succ_le_succ hq)
        (RikParams.lt_two_pow_corrIdxLen p n)
    · exact Or.inr ⟨rfl, hrunq⟩

/-- The integer count threshold gives acceptance probability below two thirds. -/
private theorem failProb_accept_lt_of_count_bound {p : RikParams}
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : ∀ π x : List Bool, rikAcc p G π x =
      (cnt π x : ENNReal) / 2 ^ e π.length)
    {π x : List Bool} (hbad : 3 * cnt π x < 2 * 2 ^ e π.length) :
    rikAcc p G π x < (2 : ENNReal) / 3 := by
  rw [hcnt]
  have hD0 : ((2 : ENNReal) ^ e π.length) ≠ 0 := by positivity
  have hDtop : ((2 : ENNReal) ^ e π.length) ≠ ⊤ := by simp
  have hbadE : (3 : ENNReal) * (cnt π x : ENNReal) <
      (2 : ENNReal) * (2 : ENNReal) ^ e π.length := by
    exact_mod_cast hbad
  have hnum : (cnt π x : ENNReal) <
      ((2 : ENNReal) / 3) * ((2 : ENNReal) ^ e π.length) := by
    calc
      (cnt π x : ENNReal) = (3 : ENNReal)⁻¹ *
          ((3 : ENNReal) * (cnt π x : ENNReal)) := by
        rw [ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]
      _ < (3 : ENNReal)⁻¹ *
          ((2 : ENNReal) * (2 : ENNReal) ^ e π.length) :=
        ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hbadE
      _ = ((2 : ENNReal) / 3) * ((2 : ENNReal) ^ e π.length) := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  exact (ENNReal.div_lt_iff (Or.inl hD0) (Or.inl hDtop)).2 hnum

/-- A triple below the count threshold has failure probability at least one third over the
equality-test seed. -/
private theorem failProb_canonical_of_count_bound {p : RikParams}
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : ∀ π x : List Bool, rikAcc p G π x =
      (cnt π x : ENNReal) / 2 ^ e π.length)
    {π x : List Bool} (hbad : 3 * cnt π x < 2 * 2 ^ e π.length) :
    (1 : ENNReal) / 3 ≤
      ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen π.length * π.length) h *
        Cslib.ProbComp.eval (do
          let guess ← G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
          return decide (guess = x)) false := by
  let A : Cslib.ProbComp Bool := do
    let h ← Cslib.BitString.sampleList (p.hashLen π.length * π.length)
    let guess ← G π.length (rikCanon p π.length π h
      (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
    return decide (guess = x)
  have hfalse : Cslib.ProbComp.eval A false =
      ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen π.length * π.length) h *
        Cslib.ProbComp.eval (do
          let guess ← G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
          return decide (guess = x)) false := by
    simp only [A, Cslib.ProbComp.eval_bind, Cslib.BitString.eval_sampleList, PMF.bind_apply]
  have htrue : Cslib.ProbComp.eval A true = rikAcc p G π x := by
    have hinner (h : List Bool) :
        Cslib.ProbComp.eval (do
          let guess ← G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
          return decide (guess = x)) true =
          Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
      simp only [Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure, PMF.bind_apply,
        PMF.pure_apply]
      rw [tsum_eq_single x]
      · simp
      · intro guess hguess
        simp [hguess]
    calc
      Cslib.ProbComp.eval A true =
          ∑' h : List Bool, Cslib.BitString.uniformList
            (p.hashLen π.length * π.length) h *
            Cslib.ProbComp.eval (do
              let guess ← G π.length (rikCanon p π.length π h
                (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
              return decide (guess = x)) true := by
        simp only [A, Cslib.ProbComp.eval_bind, Cslib.BitString.eval_sampleList,
          PMF.bind_apply]
      _ = ∑' h : List Bool, Cslib.BitString.uniformList
            (p.hashLen π.length * π.length) h *
            Cslib.ProbComp.eval (G π.length (rikCanon p π.length π h
              (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))) x := by
        exact tsum_congr fun h => congrArg
          (fun z : ENNReal => Cslib.BitString.uniformList
            (p.hashLen π.length * π.length) h * z) (hinner h)
      _ = rikAcc p G π x := (rikAcc_eq p G π x).symm
  have htotal : Cslib.ProbComp.eval A true + Cslib.ProbComp.eval A false = 1 := by
    have hs := PMF.tsum_coe (Cslib.ProbComp.eval A)
    rw [tsum_fintype, Fintype.sum_bool] at hs
    simpa [add_comm] using hs
  have htotal' : rikAcc p G π x + Cslib.ProbComp.eval A false = 1 := by
    rw [← htrue]
    exact htotal
  have hcomp : Cslib.ProbComp.eval A false = 1 - rikAcc p G π x :=
    ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (by simpa [add_comm] using htotal')
  have hacc := failProb_accept_lt_of_count_bound hcnt hbad
  have h23 : (2 : ENNReal) / 3 ≤ 1 := by
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
    norm_num
  have haccle : rikAcc p G π x ≤ 1 := hacc.le.trans h23
  have hsum : (1 : ENNReal) / 3 + rikAcc p G π x ≤ 1 := by
    apply le_of_lt
    calc
      (1 : ENNReal) / 3 + rikAcc p G π x < (1 : ENNReal) / 3 + (2 : ENNReal) / 3 :=
        ENNReal.add_lt_add_left (by norm_num) hacc
      _ = ((1 : ENNReal) + 2) / 3 := ENNReal.div_add_div_same
      _ = 1 := by
        rw [show (1 : ENNReal) + 2 = 3 by norm_num]
        exact ENNReal.div_self (by norm_num) (by norm_num)
  have hle : (1 : ENNReal) / 3 ≤ 1 - rikAcc p G π x :=
    (ENNReal.le_sub_iff_add_le_right
      (ne_top_of_le_ne_top ENNReal.one_ne_top haccle) haccle).2 hsum
  rw [← hfalse, hcomp]
  exact hle

/-- Coin words in the selected good-coin events have the phase-1 coin lengths. -/
private theorem goodCoins_have_lengths {p : RikParams} {n : ℕ}
    {pA pB q rA rB : List Bool} {v : ℕ}
    (hpA : pA.length ≤ 2 * n) (hpB : pB.length ≤ 2 * n)
    (hq : q.length ≤ p.corrLen n) (hv : v < 2 ^ p.corrIdxLen n)
    (hA : rA ∈ goodCoinsA n pA) (hB : rB ∈ goodCoinsB p n pB v q) :
    rA.length = RikParams.idxLen n + 2 * n ∧
      rB.length = RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n := by
  have hpAidx : pA.length < 2 ^ RikParams.idxLen n :=
    Nat.lt_of_le_of_lt hpA (RikParams.lt_two_pow_idxLen n)
  have hpBidx : pB.length < 2 ^ RikParams.idxLen n :=
    Nat.lt_of_le_of_lt hpB (RikParams.lt_two_pow_idxLen n)
  have hwordA := Cslib.BitString.length_binaryWord hpAidx
  have hwordB := Cslib.BitString.length_binaryWord hpBidx
  have hwordV := Cslib.BitString.length_binaryWord hv
  constructor
  · have hmem : rA ∈ (Cslib.Kolmogorov.enumBitLists (2 * n - pA.length)).map
        (fun z => Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ z) := by
      simpa [goodCoinsA] using hA
    rcases List.mem_map.mp hmem with ⟨z, hz, hEq⟩
    have hzlen := (Cslib.Kolmogorov.mem_enumBitLists.mp hz)
    rw [← hEq]
    simp only [List.length_append, hwordA, hzlen]
    omega
  · have hmem : rB ∈
        (((Cslib.Kolmogorov.enumBitLists (2 * n - pB.length)).product
            (Cslib.Kolmogorov.enumBitLists (p.corrLen n - q.length))).map
          fun z => Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z.1 ++
            Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z.2) := by
      simpa [goodCoinsB] using hB
    rcases List.mem_map.mp hmem with ⟨z, hz, hEq⟩
    have hzA := (List.mem_product.mp hz).1
    have hzC := (List.mem_product.mp hz).2
    have hzAlen := Cslib.Kolmogorov.mem_enumBitLists.mp hzA
    have hzClen := Cslib.Kolmogorov.mem_enumBitLists.mp hzC
    rw [← hEq]
    simp only [List.length_append, hwordB, hwordV, hzAlen, hzClen]
    omega

/-- Every selected good-coin pair has failure mass at least one third over the hash seed. -/
private theorem goodCoins_fail_of_failureTriple {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : ∀ π x : List Bool, rikAcc p G π x =
      (cnt π x : ENNReal) / 2 ^ e π.length)
    {n : ℕ} {π x y : List Bool} (hπ : π.length = n) (hx : x.length = n)
    (hbad : 3 * cnt π x < 2 * 2 ^ e n)
    {pA pB q : List Bool} {v : ℕ}
    (hpair : pA.length + pB.length ≤ 2 * n)
    (hrun : Cslib.Kolmogorov.interactiveRunFor pA pB (p.T n) = some (π, x, y))
    (hq : q.length ≤ p.corrLen n) (hv : v < 2 ^ p.corrIdxLen n)
    (hcorr : (v = 0 ∧ x = y) ∨
      (v = q.length + 1 ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q y (p.T n) = some x)) :
    ∀ rA ∈ goodCoinsA n pA, ∀ rB ∈ goodCoinsB p n pB v q,
      (1 : ENNReal) / 3 ≤
        ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen n * n) h *
          Cslib.ProbComp.eval (do
            let guess ← G n ((rikProtocol p).run n [] [] (rA ++ h) rB).1
            return decide (guess = ((rikProtocol p).run n [] [] (rA ++ h) rB).2.1)) false := by
  subst n
  intro rA hrA rB hrB
  have hpA : pA.length ≤ 2 * π.length := by omega
  have hpB : pB.length ≤ 2 * π.length := by omega
  have hcoins := goodCoins_have_lengths hpA hpB hq hv hrA hrB
  have hph1 := rikPhase1_run_of_goodCoins hrun rfl hx hpA hpB hq hcorr hrA hrB
  have hsumEq :
      ∑' h : List Bool, Cslib.BitString.uniformList
          (p.hashLen π.length * π.length) h *
        Cslib.ProbComp.eval (do
          let guess ← G π.length ((rikProtocol p).run π.length [] [] (rA ++ h) rB).1
          return decide (guess = ((rikProtocol p).run π.length [] [] (rA ++ h) rB).2.1)) false =
      ∑' h : List Bool, Cslib.BitString.uniformList
          (p.hashLen π.length * π.length) h *
        Cslib.ProbComp.eval (do
          let guess ← G π.length (rikCanon p π.length π h
            (Cslib.BitString.LinearHash.wordHash (p.hashLen π.length) h x))
          return decide (guess = x)) false := by
    apply tsum_congr
    intro h
    by_cases hh : h ∈ (Cslib.BitString.uniformList
        (p.hashLen π.length * π.length)).support
    · have hhLen := (Cslib.BitString.mem_support_uniformList_iff).mp hh
      have hrunGood := rikProtocol_run_good hp hcoins.1 hcoins.2 hph1 rfl hhLen
      rw [hrunGood]
    · have hzero : Cslib.BitString.uniformList
          (p.hashLen π.length * π.length) h = 0 := by
        by_contra hz
        exact hh ((PMF.mem_support_iff _ _).2 hz)
      simp [hzero]
  rw [hsumEq]
  exact failProb_canonical_of_count_bound hcnt hbad

private theorem mem_enumBitLists_iff_length {k : ℕ} {w : List Bool} :
    w ∈ Cslib.Kolmogorov.enumBitLists k ↔ w.length = k := by
  exact Cslib.Kolmogorov.mem_enumBitLists

private theorem enumBitLists_nodup (k : ℕ) :
    Cslib.Kolmogorov.enumBitLists k |>.Nodup := by
  exact Cslib.Kolmogorov.nodup_enumBitLists k

private theorem enumBitLists_length (k : ℕ) :
    (Cslib.Kolmogorov.enumBitLists k).length = 2 ^ k := by
  exact Cslib.Kolmogorov.length_enumBitLists k

private theorem goodCoinsA_prob_sum {n : ℕ} {pA : List Bool}
    (hpA : pA.length ≤ 2 * n) :
    (∑ r ∈ goodCoinsA n pA,
      Cslib.BitString.uniformList (RikParams.idxLen n + 2 * n) r) =
        ((2 : ENNReal)⁻¹) ^ (RikParams.idxLen n + pA.length) := by
  classical
  let k := 2 * n - pA.length
  let N := RikParams.idxLen n + 2 * n
  let f : List Bool → List Bool := fun z =>
    Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ z
  have hlt : pA.length < 2 ^ RikParams.idxLen n :=
    lt_of_le_of_lt hpA (RikParams.lt_two_pow_idxLen n)
  have hbin : (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length).length =
      RikParams.idxLen n := Cslib.BitString.length_binaryWord hlt
  have hinj : Function.Injective f := by
    intro z z' h
    exact List.append_cancel_left h
  have hnodup : (Cslib.Kolmogorov.enumBitLists k).map f |>.Nodup :=
    (enumBitLists_nodup k).map hinj
  have hcard : (goodCoinsA n pA).card = 2 ^ k := by
    unfold goodCoinsA
    rw [List.toFinset_card_of_nodup hnodup, List.length_map,
      enumBitLists_length]
  have hwordLen : ∀ r ∈ goodCoinsA n pA, r.length = N := by
    intro r hr
    unfold goodCoinsA at hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    have hzlen := (mem_enumBitLists_iff_length).mp hz
    dsimp [f, N, k]
    simp only [List.length_append, hbin]
    omega
  calc
    (∑ r ∈ goodCoinsA n pA, Cslib.BitString.uniformList N r) =
        ∑ r ∈ goodCoinsA n pA, ((2 : ENNReal) ^ N)⁻¹ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [exists_rikAcc_count_aux_uniformList_apply, ite_eq_left (hwordLen r hr)]
    _ = ((goodCoinsA n pA).card : ENNReal) * ((2 : ENNReal) ^ N)⁻¹ := by simp
    _ = ((2 : ENNReal)⁻¹) ^ (RikParams.idxLen n + pA.length) := by
      rw [hcard]
      have hN : N = k + (RikParams.idxLen n + pA.length) := by
        dsimp [N, k]
        omega
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [hN, pow_add]
      have hpow0 : (2 : ENNReal) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpowTop : (2 : ENNReal) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowTop), ← mul_assoc,
        ENNReal.mul_inv_cancel hpow0 hpowTop, one_mul, ← ENNReal.inv_pow]

private theorem goodCoinsB_prob_sum {p : RikParams} {n v : ℕ}
    {pB q : List Bool} (hpB : pB.length ≤ 2 * n) (hq : q.length ≤ p.corrLen n)
    (hv : v < 2 ^ p.corrIdxLen n) :
    (∑ w ∈ goodCoinsB p n pB v q,
      Cslib.BitString.uniformList
        (RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n) w) =
        ((2 : ENNReal)⁻¹) ^ (RikParams.idxLen n + pB.length + p.corrIdxLen n + q.length) := by
  classical
  let a := 2 * n - pB.length
  let c := p.corrLen n - q.length
  let N := RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n
  let K := RikParams.idxLen n + pB.length + p.corrIdxLen n + q.length
  let src := (Cslib.Kolmogorov.enumBitLists a).product
    (Cslib.Kolmogorov.enumBitLists c)
  let pre := Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB
  let middle := Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q
  let f : List Bool × List Bool → List Bool := fun z =>
    Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z.1 ++
      Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z.2
  have hidx : pB.length < 2 ^ RikParams.idxLen n :=
    Nat.lt_of_le_of_lt hpB (RikParams.lt_two_pow_idxLen n)
  have hprefixLen := Cslib.BitString.length_binaryWord hidx
  have hmiddleLen := Cslib.BitString.length_binaryWord hv
  have hExp : a + c + K = N := by
    dsimp [a, c, K, N]
    omega
  have hf_assoc (z : List Bool × List Bool) :
      f z = pre ++ (z.1 ++ (middle ++ z.2)) := by
    simp only [f, pre, middle, List.append_assoc]
  have hsource : src.Nodup := by
    dsimp [src]
    exact (enumBitLists_nodup _).product (enumBitLists_nodup _)
  have hinj : ∀ x ∈ src, ∀ y ∈ src, f x = f y → x = y := by
    intro x hx y hy heq
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    have hxe : x₁ ∈ Cslib.Kolmogorov.enumBitLists a ∧
        x₂ ∈ Cslib.Kolmogorov.enumBitLists c := by simpa [src] using hx
    have hye : y₁ ∈ Cslib.Kolmogorov.enumBitLists a ∧
        y₂ ∈ Cslib.Kolmogorov.enumBitLists c := by simpa [src] using hy
    have hlen : x₁.length = y₁.length := by
      rw [(mem_enumBitLists_iff_length).mp hxe.1,
        (mem_enumBitLists_iff_length).mp hye.1]
    have hconcat := (hf_assoc (x₁, x₂)).symm.trans
      (heq.trans (hf_assoc (y₁, y₂)))
    have htail : x₁ ++ (middle ++ x₂) = y₁ ++ (middle ++ y₂) :=
      List.append_right_injective pre hconcat
    obtain ⟨hfirst, hrest⟩ := List.append_inj htail hlen
    have hlast : x₂ = y₂ := List.append_right_injective middle hrest
    exact Prod.ext hfirst hlast
  have hmap : (src.map f).Nodup := hsource.map_on hinj
  have hcard : (goodCoinsB p n pB v q).card = 2 ^ a * 2 ^ c := by
    change ((src.map f).toFinset).card = 2 ^ a * 2 ^ c
    rw [List.toFinset_card_of_nodup hmap, List.length_map]
    change ((Cslib.Kolmogorov.enumBitLists a).product
      (Cslib.Kolmogorov.enumBitLists c)).length = 2 ^ a * 2 ^ c
    calc
      ((Cslib.Kolmogorov.enumBitLists a).product
        (Cslib.Kolmogorov.enumBitLists c)).length =
          (Cslib.Kolmogorov.enumBitLists a).length *
            (Cslib.Kolmogorov.enumBitLists c).length := by
              exact List.length_product _ _
      _ = 2 ^ a * 2 ^ c := by
        rw [enumBitLists_length, enumBitLists_length]
  have hlength : ∀ w ∈ goodCoinsB p n pB v q, w.length = N := by
    intro w hw
    change w ∈ (src.map f).toFinset at hw
    have hmem : w ∈ src.map f := by simpa using hw
    rcases List.mem_map.mp hmem with ⟨z, hz, rfl⟩
    rcases z with ⟨z₁, z₂⟩
    have hzprod : z₁ ∈ Cslib.Kolmogorov.enumBitLists a ∧
        z₂ ∈ Cslib.Kolmogorov.enumBitLists c := by simpa [src] using hz
    rcases hzprod with ⟨hza, hzc⟩
    have hzaLen := (mem_enumBitLists_iff_length).mp hza
    have hzcLen := (mem_enumBitLists_iff_length).mp hzc
    change (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ z₁ ++
      Cslib.BitString.binaryWord (p.corrIdxLen n) v ++ q ++ z₂).length = N
    simp only [List.length_append, hprefixLen, hzaLen, hmiddleLen, hzcLen]
    dsimp [a, c, N]
    omega
  have hpowAC : (2 : ENNReal) ^ a * (2 : ENNReal) ^ c =
      (2 : ENNReal) ^ (a + c) := by rw [← pow_add]
  have hpowN : (2 : ENNReal) ^ N =
      (2 : ENNReal) ^ (a + c) * (2 : ENNReal) ^ K := by
    rw [← hExp, pow_add]
  calc
    ∑ w ∈ goodCoinsB p n pB v q, Cslib.BitString.uniformList N w =
        ∑ _w ∈ goodCoinsB p n pB v q, ((2 : ENNReal) ^ N)⁻¹ := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [exists_rikAcc_count_aux_uniformList_apply, ite_eq_left (hlength w hw)]
    _ = (goodCoinsB p n pB v q).card * ((2 : ENNReal) ^ N)⁻¹ := by
      simp [nsmul_eq_mul]
    _ = ((2 : ENNReal) ^ a * (2 : ENNReal) ^ c) * ((2 : ENNReal) ^ N)⁻¹ := by
      rw [hcard]
      push_cast
      rfl
    _ = ((2 : ENNReal) ^ (a + c)) *
        (((2 : ENNReal) ^ (a + c)) * (2 : ENNReal) ^ K)⁻¹ := by
      rw [hpowAC, hpowN]
    _ = ((2 : ENNReal) ^ K)⁻¹ := by
      have hzero : (2 : ENNReal) ^ (a + c) ≠ 0 := by positivity
      have htop : (2 : ENNReal) ^ (a + c) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.mul_inv (Or.inl hzero) (Or.inl htop), ← mul_assoc,
        ENNReal.mul_inv_cancel hzero htop, one_mul]
    _ = ((2 : ENNReal)⁻¹) ^ K := by rw [← ENNReal.inv_pow]

/-- Disjoint good-coin products contribute their factored probabilities to the nonnegative coin
sum. -/
private theorem failProb_ge_disjoint_coin_sum {p : RikParams}
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {n ℓ : ℕ} (I : Finset Cslib.Kolmogorov.Triple)
    (pA pB : Cslib.Kolmogorov.Triple → List Bool) (v : Cslib.Kolmogorov.Triple → ℕ)
    (q : Cslib.Kolmogorov.Triple → List Bool)
    (hA : ∀ i ∈ I, (pA i).length ≤ 2 * n)
    (hB : ∀ i ∈ I, (pB i).length ≤ 2 * n)
    (hAB : ∀ i ∈ I, (pA i).length + (pB i).length ≤ ℓ)
    (hq : ∀ i ∈ I, (q i).length ≤ p.corrLen n)
    (hv : ∀ i ∈ I, v i < 2 ^ p.corrIdxLen n)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (goodCoinsA n (pA i) ×ˢ goodCoinsB p n (pB i) (v i) (q i))
        (goodCoinsA n (pA j) ×ˢ goodCoinsB p n (pB j) (v j) (q j)))
    (hfail : ∀ i ∈ I, ∀ rA ∈ goodCoinsA n (pA i),
      ∀ rB ∈ goodCoinsB p n (pB i) (v i) (q i),
        (1 : ENNReal) / 3 ≤
          ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen n * n) h *
            Cslib.ProbComp.eval (do
              let guess ← G n ((rikProtocol p).run n [] [] (rA ++ h) rB).1
              return decide (guess = ((rikProtocol p).run n [] [] (rA ++ h) rB).2.1)) false) :
    (I.card : ENNReal) * ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 ≤
      ∑' rA : List Bool, Cslib.BitString.uniformList
          (RikParams.idxLen n + 2 * n) rA *
        ∑' rB : List Bool, Cslib.BitString.uniformList
          (RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n) rB *
          ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen n * n) h *
            Cslib.ProbComp.eval (do
              let guess ← G n ((rikProtocol p).run n [] [] (rA ++ h) rB).1
              return decide (guess = ((rikProtocol p).run n [] [] (rA ++ h) rB).2.1)) false := by
  classical
  let uA : List Bool → ENNReal := Cslib.BitString.uniformList
    (RikParams.idxLen n + 2 * n)
  let uB : List Bool → ENNReal := Cslib.BitString.uniformList
    (RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n)
  let f : List Bool → List Bool → ENNReal := fun rA rB =>
    ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen n * n) h *
      Cslib.ProbComp.eval (do
        let guess ← G n ((rikProtocol p).run n [] [] (rA ++ h) rB).1
        return decide (guess = ((rikProtocol p).run n [] [] (rA ++ h) rB).2.1)) false
  let F : List Bool × List Bool → ENNReal := fun z => uA z.1 * (uB z.2 * f z.1 z.2)
  let E : Cslib.Kolmogorov.Triple → Finset (List Bool × List Bool) := fun i =>
    goodCoinsA n (pA i) ×ˢ goodCoinsB p n (pB i) (v i) (q i)
  let U := I.biUnion E
  have hfactor :
      (∑' rA : List Bool, uA rA * ∑' rB : List Bool, uB rB * f rA rB) =
        ∑' z : List Bool × List Bool, F z := by
    calc
      (∑' rA : List Bool, uA rA * ∑' rB : List Bool, uB rB * f rA rB) =
          ∑' rA : List Bool, ∑' rB : List Bool, uA rA * (uB rB * f rA rB) := by
            apply tsum_congr
            intro rA
            rw [← ENNReal.tsum_mul_left]
      _ = ∑' z : List Bool × List Bool, F z := by
        symm
        rw [tsum_prod']
  have hdisjoint : (I : Set Cslib.Kolmogorov.Triple).PairwiseDisjoint E := by
    intro i hi j hj hij
    exact hdis i hi j hj hij
  have hbiUnion :
      (∑ z ∈ U, F z) = ∑ i ∈ I, ∑ z ∈ E i, F z := by
    exact Finset.sum_biUnion hdisjoint
  have hfinite_le :
      (∑ z ∈ U, F z) ≤ ∑' z : List Bool × List Bool, F z :=
    sum_le_tsum U
  have hcoinSum :
      (∑ i ∈ I, ∑ z ∈ E i, F z) ≤
        ∑' rA : List Bool, uA rA * ∑' rB : List Bool, uB rB * f rA rB := by
    calc
      (∑ i ∈ I, ∑ z ∈ E i, F z) = ∑ z ∈ U, F z := hbiUnion.symm
      _ ≤ ∑' z : List Bool × List Bool, F z := hfinite_le
      _ = ∑' rA : List Bool, uA rA * ∑' rB : List Bool, uB rB * f rA rB := hfactor.symm
  have hEvent (i : Cslib.Kolmogorov.Triple) (hi : i ∈ I) :
      ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 ≤ ∑ z ∈ E i, F z := by
    let A := goodCoinsA n (pA i)
    let B := goodCoinsB p n (pB i) (v i) (q i)
    let a := RikParams.idxLen n + (pA i).length
    let b := RikParams.idxLen n + (pB i).length + p.corrIdxLen n + (q i).length
    have hprobA : (∑ rA ∈ A, uA rA) = ((2 : ENNReal)⁻¹) ^ a := by
      simpa [A, uA, a] using
        goodCoinsA_prob_sum (hA i hi)
    have hprobB : (∑ rB ∈ B, uB rB) = ((2 : ENNReal)⁻¹) ^ b := by
      simpa [B, uB, b] using
        goodCoinsB_prob_sum (hB i hi) (hq i hi) (hv i hi)
    have hexp : a + b ≤ p.costLen n + ℓ := by
      dsimp [a, b]
      have hlen := hAB i hi
      have hcorr := hq i hi
      unfold RikParams.costLen
      omega
    have hbase : ((2 : ENNReal)⁻¹) ≤ 1 := by norm_num
    have hpow : ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) ≤
        ((2 : ENNReal)⁻¹) ^ (a + b) :=
      pow_le_pow_right_of_le_one' hbase hexp
    have hweights : (∑ rA ∈ A, uA rA) * (∑ rB ∈ B, uB rB) =
        ((2 : ENNReal)⁻¹) ^ (a + b) := by
      rw [hprobA, hprobB, ← pow_add]
    have hpoint (z : List Bool × List Bool) (hz : z ∈ A ×ˢ B) :
        (1 : ENNReal) / 3 * (uA z.1 * uB z.2) ≤ F z := by
      rcases Finset.mem_product.mp hz with ⟨hzA, hzB⟩
      have hf := hfail i hi z.1 hzA z.2 hzB
      calc
        (1 : ENNReal) / 3 * (uA z.1 * uB z.2) =
            uA z.1 * (uB z.2 * ((1 : ENNReal) / 3)) := by ring
        _ ≤ uA z.1 * (uB z.2 * f z.1 z.2) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)
    have hproductSum :
        (∑ rA ∈ A, uA rA) * (∑ rB ∈ B, uB rB) =
          ∑ z ∈ A ×ˢ B, uA z.1 * uB z.2 := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hmass : (1 : ENNReal) / 3 *
        ((∑ rA ∈ A, uA rA) * (∑ rB ∈ B, uB rB)) ≤ ∑ z ∈ A ×ˢ B, F z := by
      calc
        (1 : ENNReal) / 3 *
            ((∑ rA ∈ A, uA rA) * (∑ rB ∈ B, uB rB)) =
            ∑ z ∈ A ×ˢ B, (1 : ENNReal) / 3 * (uA z.1 * uB z.2) := by
          rw [hproductSum, Finset.mul_sum]
        _ ≤ ∑ z ∈ A ×ˢ B, F z :=
          Finset.sum_le_sum fun z hz => hpoint z hz
    have hprobBound : ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 ≤
        (1 : ENNReal) / 3 *
          ((∑ rA ∈ A, uA rA) * (∑ rB ∈ B, uB rB) : ENNReal) := by
      calc
        ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 =
            ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) * (3 : ENNReal)⁻¹ := by
              rw [div_eq_mul_inv]
        _ ≤ ((2 : ENNReal)⁻¹) ^ (a + b) * (3 : ENNReal)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (1 : ENNReal) / 3 *
            ((∑ rA ∈ A, uA rA) * (∑ rB ∈ B, uB rB)) := by
              rw [hweights]
              simp [div_eq_mul_inv, mul_comm]
    simpa [E, A, B] using hprobBound.trans hmass
  have hsumEvents :
      (I.card : ENNReal) * ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 ≤
        ∑ i ∈ I, ∑ z ∈ E i, F z := by
    calc
      (I.card : ENNReal) * ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 =
          (I.card : ENNReal) * (((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3) := by
            simp only [div_eq_mul_inv]
            ring
      _ = ∑ i ∈ I, (((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, ∑ z ∈ E i, F z :=
        Finset.sum_le_sum fun i hi => hEvent i hi
  exact hsumEvents.trans hcoinSum


/-- If `rikAcc = cnt / 2^e` and `ℓ ≤ 2 n`, the guesser fails in the key-guessing game at `n` with
probability at least `|failList p cnt e n ℓ| · 2^{-(costLen n + ℓ)} / 3`. -/
theorem failProb_ge {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : ∀ π x : List Bool, rikAcc p G π x = (cnt π x : ENNReal) / 2 ^ e π.length)
    {n ℓ : ℕ} (hℓ : ℓ ≤ 2 * n) :
    ((failList p cnt e n ℓ).length : ENNReal) *
        ((2 : ENNReal)⁻¹) ^ (p.costLen n + ℓ) / 3 ≤
      ((rikProtocol p).toKeyExchange.anonKEGame G n) false := by
  classical
  let F := failList p cnt e n ℓ
  let I := F.toFinset
  have hW : ∀ i, i ∈ F →
      ∃ w : (List Bool × List Bool) × (ℕ × List Bool),
        w.1.1.length + w.1.2.length ≤ ℓ ∧
        Cslib.Kolmogorov.interactiveRunFor w.1.1 w.1.2 (p.T n) = some i ∧
        w.2.2.length ≤ p.corrLen n ∧ w.2.1 < 2 ^ p.corrIdxLen n ∧
        ((w.2.1 = 0 ∧ i.2.1 = i.2.2) ∨
          (w.2.1 = w.2.2.length + 1 ∧
            Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor w.2.2 i.2.2
              (p.T n) = some i.2.1)) :=
    failList_witnesses
  let W : Cslib.Kolmogorov.Triple → (List Bool × List Bool) × (ℕ × List Bool) :=
    fun i => if hi : i ∈ F then Classical.choose (hW i hi) else (([], []), (0, []))
  have hWspec (i : Cslib.Kolmogorov.Triple) (hi : i ∈ F) :
      (W i).1.1.length + (W i).1.2.length ≤ ℓ ∧
      Cslib.Kolmogorov.interactiveRunFor (W i).1.1 (W i).1.2 (p.T n) = some i ∧
      (W i).2.2.length ≤ p.corrLen n ∧ (W i).2.1 < 2 ^ p.corrIdxLen n ∧
      (((W i).2.1 = 0 ∧ i.2.1 = i.2.2) ∨
        ((W i).2.1 = (W i).2.2.length + 1 ∧
          Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (W i).2.2 i.2.2
            (p.T n) = some i.2.1)) := by
    dsimp [W]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hW i hi)
  let pA : Cslib.Kolmogorov.Triple → List Bool := fun i => (W i).1.1
  let pB : Cslib.Kolmogorov.Triple → List Bool := fun i => (W i).1.2
  let v : Cslib.Kolmogorov.Triple → ℕ := fun i => (W i).2.1
  let q : Cslib.Kolmogorov.Triple → List Bool := fun i => (W i).2.2
  have hA : ∀ i ∈ I, (pA i).length ≤ 2 * n := by
    intro i hi
    have himem : i ∈ F := by simpa [I] using hi
    have hsum : (pA i).length + (pB i).length ≤ ℓ := by
      simpa [pA, pB] using (hWspec i himem).1
    omega
  have hB : ∀ i ∈ I, (pB i).length ≤ 2 * n := by
    intro i hi
    have himem : i ∈ F := by simpa [I] using hi
    have hsum : (pA i).length + (pB i).length ≤ ℓ := by
      simpa [pA, pB] using (hWspec i himem).1
    omega
  have hAB : ∀ i ∈ I, (pA i).length + (pB i).length ≤ ℓ := by
    intro i hi
    have himem : i ∈ F := by simpa [I] using hi
    exact (hWspec i himem).1
  have hq : ∀ i ∈ I, (q i).length ≤ p.corrLen n := by
    intro i hi
    have himem : i ∈ F := by simpa [I] using hi
    exact (hWspec i himem).2.2.1
  have hv : ∀ i ∈ I, v i < 2 ^ p.corrIdxLen n := by
    intro i hi
    have himem : i ∈ F := by simpa [I] using hi
    exact (hWspec i himem).2.2.2.1
  have hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (goodCoinsA n (pA i) ×ˢ goodCoinsB p n (pB i) (v i) (q i))
        (goodCoinsA n (pA j) ×ˢ goodCoinsB p n (pB j) (v j) (q j)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hzi' := Finset.mem_product.mp hzi
    have hzj' := Finset.mem_product.mp hzj
    have himem : i ∈ F := by simpa [I] using hi
    have hjmem : j ∈ F := by simpa [I] using hj
    rcases hWspec i himem with ⟨hABi, hRunI, hqi, hvi, _⟩
    rcases hWspec j hjmem with ⟨hABj, hRunJ, hqj, hvj, _⟩
    have hpairI : (pA i).length + (pB i).length ≤ 2 * n := hABi.trans hℓ
    have hpairJ : (pA j).length + (pB j).length ≤ 2 * n := hABj.trans hℓ
    have hpAi : (pA i).length ≤ 2 * n := by omega
    have hpBi : (pB i).length ≤ 2 * n := by omega
    have hpAj : (pA j).length ≤ 2 * n := by omega
    have hpBj : (pB j).length ≤ 2 * n := by omega
    have hprogs := goodCoins_progs hpAi hpBi hpAj hpBj hzi'.1 hzi'.2 hzj'.1 hzj'.2
    have hRunI' : Cslib.Kolmogorov.interactiveRunFor (pA j) (pB j) (p.T n) = some i := by
      rw [← hprogs.1, ← hprogs.2]
      exact hRunI
    exact hij (Option.some.inj (hRunI'.symm.trans hRunJ))
  have hfail : ∀ i ∈ I, ∀ rA ∈ goodCoinsA n (pA i),
      ∀ rB ∈ goodCoinsB p n (pB i) (v i) (q i),
        (1 : ENNReal) / 3 ≤
          ∑' h : List Bool, Cslib.BitString.uniformList (p.hashLen n * n) h *
            Cslib.ProbComp.eval (do
              let guess ← G n ((rikProtocol p).run n [] [] (rA ++ h) rB).1
              return decide (guess = ((rikProtocol p).run n [] [] (rA ++ h) rB).2.1)) false := by
    intro i hi rA hrA rB hrB
    have himem : i ∈ F := by simpa [I] using hi
    rcases mem_failList.mp himem with ⟨hπ, hx, _, _, _, hbad⟩
    rcases hWspec i himem with ⟨hABi, hRunI, hqi, hvi, hcorr⟩
    have hpair : (pA i).length + (pB i).length ≤ 2 * n := hABi.trans hℓ
    exact goodCoins_fail_of_failureTriple hp hcnt hπ hx hbad hpair hRunI hqi hvi hcorr
      rA hrA rB hrB
  have hsum := failProb_ge_disjoint_coin_sum (p := p) (G := G) I pA pB v q
    hA hB hAB hq hv hdis hfail
  rw [failProb_ge_game_sum (p := p) (G := G) n]
  have hcardNat : I.card = F.length := by
    dsimp [I, F]
    exact List.toFinset_card_of_nodup (nodup_failList p cnt e n ℓ)
  have hcard : (I.card : ENNReal) = (F.length : ENNReal) := by exact_mod_cast hcardNat
  simpa [hcard] using hsum

/-- The yes bound and correction witness place the low-acceptance instance in the failure list. -/
private theorem rikDecider_complete_failureListMembership
    {p : RikParams} {t σY Δ : ℕ → ℕ} (hT : ∀ n, t n ≤ p.T n)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : ∀ π x : List Bool,
      rikAcc p G π x = (cnt π x : ENNReal) / 2 ^ e π.length)
    {n : ℕ} {i : Cslib.Kolmogorov.Triple} (hπ : i.1.length = n)
    (hbudget : Cslib.Kolmogorov.plain i.1 + (σY n : ℕ∞) ≤ (2 * n : ℕ∞))
    (hΔ : Δ n ≤ p.corrLen n) (hYes : i ∈ Cslib.Kolmogorov.rikYesRaw t σY)
    (hQ : i ∈ Cslib.Kolmogorov.QDelta t Δ)
    (hbad : rikAcc p G i.1 i.2.1 < (2 : ENNReal) / 3) :
    ∃ ℓ : ℕ, ℓ ≤ 2 * n ∧
      (ℓ : ℕ∞) ≤ Cslib.Kolmogorov.plain i.1 + (σY n : ℕ∞) ∧
      i ∈ failList p cnt e n ℓ := by
  change i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
    Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2 ≤
      Cslib.Kolmogorov.plain i.1 + (σY i.1.length : ℕ∞) at hYes
  rcases hYes with ⟨hπx, hxy, hinteractive⟩
  have hxlen : i.2.1.length = n := hπx.symm.trans hπ
  have hylen : i.2.2.length = n := hxy.symm.trans hxlen
  have hinteractive' : Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2 ≤
      (2 * n : ℕ∞) := by
    exact hinteractive.trans (by simpa [hπ] using hbudget)
  have hIK : Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * n)) hinteractive'
  let ℓ : ℕ := (Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2).toNat
  have hcast : (ℓ : ℕ∞) = Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2 := by
    dsimp [ℓ]
    exact ENat.natCast_toNat hIK
  have hℓ : ℓ ≤ 2 * n := by
    have hle : (ℓ : ℕ∞) ≤ (2 * n : ℕ∞) := by simpa [hcast] using hinteractive'
    exact_mod_cast hle
  have hℓbudget : (ℓ : ℕ∞) ≤ Cslib.Kolmogorov.plain i.1 + (σY n : ℕ∞) := by
    rw [hcast]
    exact hinteractive.trans (by simp [hπ])
  have hinteractiveByℓ : Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2 ≤
      (ℓ : ℕ∞) := by
    rw [hcast]
  have hinteractiveAt : Cslib.Kolmogorov.interactiveAt (t n) i.1 i.2.1 i.2.2 ≤
      (ℓ : ℕ∞) := by
    simpa [Cslib.Kolmogorov.interactive, hπ] using hinteractiveByℓ
  obtain ⟨pA, pB, hrun, hpair⟩ :=
    Cslib.Kolmogorov.interactiveAt_le_natCast_iff.mp hinteractiveAt
  have hrunT : Cslib.Kolmogorov.interactiveRunFor pA pB (p.T n) =
      some i := Cslib.Kolmogorov.interactiveRunFor_mono (hT n) hrun
  change i.2.1 = i.2.2 ∨
    (Cslib.Kolmogorov.condTimeBounded t i.2.1 i.2.2 ≤ (Δ i.1.length : ℕ∞) ∧
      Cslib.Kolmogorov.condTimeBounded t i.2.2 i.2.1 ≤ (Δ i.1.length : ℕ∞)) at hQ
  have hcorrect : i.2.1 = i.2.2 ∨ ∃ q : List Bool,
      q.length ≤ p.corrLen n ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q i.2.2
          (p.T n) = some i.2.1 := by
    rcases hQ with heq | hnear
    · exact Or.inl heq
    · have hcond : Cslib.Kolmogorov.condTimeBoundedAt (t n) i.2.1 i.2.2 ≤
          (p.corrLen n : ℕ∞) := by
        have hcond' : Cslib.Kolmogorov.condTimeBoundedAt (t n) i.2.1 i.2.2 ≤
            (Δ n : ℕ∞) := by
          simpa [Cslib.Kolmogorov.condTimeBounded, hxlen, hπ] using hnear.1
        exact hcond'.trans (by exact_mod_cast hΔ)
      obtain ⟨q, hq, hqrun⟩ :=
        Cslib.Kolmogorov.condTimeBoundedAt_le_natCast_iff.mp hcond
      have hqrun' : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q
          i.2.2 (t n) = some i.2.1 := by
        simpa [Cslib.Kolmogorov.DescriptionMethod.condUniversalTM_runFor] using hqrun
      have hqrunMem : i.2.1 ∈
          Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q i.2.2 (t n) := by
        simp [hqrun']
      have hqrunMemT := Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor_mono
        q i.2.2 (hT n) hqrunMem
      have hqrunT : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q
          i.2.2 (p.T n) = some i.2.1 := by
        simpa [Option.mem_def] using hqrunMemT
      exact Or.inr ⟨q, hq, hqrunT⟩
  have hbadCount : 3 * cnt i.1 i.2.1 < 2 * 2 ^ e n := by
    have hacc : (cnt i.1 i.2.1 : ENNReal) / (2 : ENNReal) ^ e n <
        (2 : ENNReal) / 3 := by
      rw [hcnt i.1 i.2.1, hπ] at hbad
      exact hbad
    have hden0 : (2 : ENNReal) ^ e n ≠ 0 := by positivity
    have hdentop : (2 : ENNReal) ^ e n ≠ ⊤ := by simp
    have hnum := (ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).mp hacc
    have hmul := ENNReal.mul_lt_mul_right (by norm_num : (3 : ENNReal) ≠ 0)
      (by norm_num : (3 : ENNReal) ≠ ⊤) hnum
    have h3inv : (3 : ENNReal) * (3 : ENNReal)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hthree : (3 : ENNReal) * (cnt i.1 i.2.1 : ENNReal) <
        (2 : ENNReal) * (2 : ENNReal) ^ e n := by
      calc
        _ < (3 : ENNReal) * ((2 : ENNReal) / 3 * (2 : ENNReal) ^ e n) := hmul
        _ = (2 : ENNReal) * (2 : ENNReal) ^ e n := by
          rw [div_eq_mul_inv]
          calc
            (3 : ENNReal) * (2 * 3⁻¹ * (2 : ENNReal) ^ e n) =
                (2 : ENNReal) * (2 : ENNReal) ^ e n * ((3 : ENNReal) * (3 : ENNReal)⁻¹) := by ac_rfl
            _ = _ := by rw [h3inv, mul_one]
    exact_mod_cast hthree
  refine ⟨ℓ, hℓ, hℓbudget, ?_⟩
  · apply mem_failList.mpr
    exact ⟨hπ, hxlen, hylen, ⟨pA, pB, hpair, hrunT⟩, hcorrect, hbadCount⟩

/-- The game failure probability and dyadic exponent bound the number of failure-list entries. -/
private theorem rikDecider_complete_listBound
    {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    {cnt : List Bool → List Bool → ℕ} {e : ℕ → ℕ}
    (hcnt : ∀ π x : List Bool,
      rikAcc p G π x = (cnt π x : ENNReal) / 2 ^ e π.length)
    {n ℓ : ℕ} {i : Cslib.Kolmogorov.Triple} (hn : 1 ≤ n) (hℓ : ℓ ≤ 2 * n)
    (hi : i ∈ failList p cnt e n ℓ)
    {bNum bDen : ℕ}
    (hgame : ((rikProtocol p).toKeyExchange.anonKEGame G n) false <
      ENNReal.ofReal ((n : ℝ) ^ (-((bNum : ℝ) / bDen))) )
    (hpow : (2 : ℝ) ^ (bNum * Nat.log 2 n / bDen) ≤
      (n : ℝ) ^ ((bNum : ℝ) / bDen)) :
    bNum * Nat.log 2 n / bDen < p.costLen n + ℓ + 2 ∧
      (failList p cnt e n ℓ).length <
        2 ^ (p.costLen n + ℓ + 2 - bNum * Nat.log 2 n / bDen) := by
  let B : ℕ := bNum * Nat.log 2 n / bDen
  let M : ℕ := p.costLen n + ℓ
  let L : ℕ := (failList p cnt e n ℓ).length
  let β : ℝ := (bNum : ℝ) / bDen
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpowNat : (2 : ℝ) ^ (B : ℝ) ≤ (n : ℝ) ^ β := by
    rw [Real.rpow_natCast]
    simpa [B, β] using hpow
  have hpowInv : ENNReal.ofReal ((n : ℝ) ^ (-β)) ≤ ((2 : ENNReal) ^ B)⁻¹ := by
    have hposN : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hnR β
    have hpos2 : 0 < (2 : ℝ) ^ (B : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hinv := (inv_le_inv₀ hposN hpos2).2 hpowNat
    have hnegrewrite : (n : ℝ) ^ (-β) = ((n : ℝ) ^ β)⁻¹ :=
      Real.rpow_neg hnR.le β
    have htwoCast : ENNReal.ofReal ((2 : ℝ) ^ (B : ℝ)) = (2 : ENNReal) ^ B := by
      rw [Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]
      norm_num
    calc
      ENNReal.ofReal ((n : ℝ) ^ (-β)) = ENNReal.ofReal (((n : ℝ) ^ β)⁻¹) := by
        rw [hnegrewrite]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (B : ℝ))⁻¹) := ENNReal.ofReal_le_ofReal hinv
      _ = ((2 : ENNReal) ^ B)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hpos2, htwoCast]
  have hprob := (failProb_ge hp hcnt hℓ).trans_lt hgame |>.trans_le hpowInv
  have hclear : (L : ENNReal) * ((2 : ENNReal)⁻¹) ^ M <
      ((2 : ENNReal) ^ B)⁻¹ * 3 := by
    have h := (ENNReal.div_lt_iff
      (Or.inl (by norm_num : (3 : ENNReal) ≠ 0))
      (Or.inl (by norm_num : (3 : ENNReal) ≠ ⊤))).mp (by simpa [L, M] using hprob)
    simpa [mul_comm] using h
  have hscale0 : ((2 : ENNReal) ^ (M + B)) ≠ 0 := by positivity
  have hscaleTop : ((2 : ENNReal) ^ (M + B)) ≠ ⊤ := by simp
  have hM0 : ((2 : ENNReal) ^ M) ≠ 0 := by positivity
  have hMtop : ((2 : ENNReal) ^ M) ≠ ⊤ := by simp
  have hB0 : ((2 : ENNReal) ^ B) ≠ 0 := by positivity
  have hBtop : ((2 : ENNReal) ^ B) ≠ ⊤ := by simp
  have hclear' : (L : ENNReal) * (2 : ENNReal) ^ B <
      (3 : ENNReal) * (2 : ENNReal) ^ M := by
    have h := ENNReal.mul_lt_mul_right hscale0 hscaleTop hclear
    have hcancel : ((2 : ENNReal) ^ (M + B)) * ((2 : ENNReal)⁻¹) ^ M =
        (2 : ENNReal) ^ B := by
      rw [← ENNReal.inv_pow, pow_add]
      calc
        ((2 : ENNReal) ^ M) * (2 : ENNReal) ^ B * ((2 : ENNReal) ^ M)⁻¹ =
            (2 : ENNReal) ^ B *
              (((2 : ENNReal) ^ M) * ((2 : ENNReal) ^ M)⁻¹) := by ac_rfl
        _ = (2 : ENNReal) ^ B := by rw [ENNReal.mul_inv_cancel hM0 hMtop, mul_one]
    have hcancel' : ((2 : ENNReal) ^ (M + B)) * (((2 : ENNReal) ^ B)⁻¹) =
        (2 : ENNReal) ^ M := by
      rw [pow_add]
      calc
        ((2 : ENNReal) ^ M) * (2 : ENNReal) ^ B * ((2 : ENNReal) ^ B)⁻¹ =
            (2 : ENNReal) ^ M *
              (((2 : ENNReal) ^ B) * ((2 : ENNReal) ^ B)⁻¹) := by ac_rfl
        _ = (2 : ENNReal) ^ M := by rw [ENNReal.mul_inv_cancel hB0 hBtop, mul_one]
    calc
      (L : ENNReal) * (2 : ENNReal) ^ B =
          ((2 : ENNReal) ^ (M + B)) * ((L : ENNReal) * ((2 : ENNReal)⁻¹) ^ M) := by
        rw [← hcancel]
        ac_rfl
      _ < ((2 : ENNReal) ^ (M + B)) * (((2 : ENNReal) ^ B)⁻¹ * 3) := h
      _ = (3 : ENNReal) * (2 : ENNReal) ^ M := by
        rw [← mul_assoc, hcancel']
        ac_rfl
  have hNat : L * 2 ^ B < 3 * 2 ^ M := by exact_mod_cast hclear'
  have hLpos : 0 < L := by
    dsimp [L]
    cases hF : failList p cnt e n ℓ with
    | nil => simp [hF] at hi
    | cons a as => simp
  have hthree : 3 * 2 ^ M < 2 ^ (M + 2) := by
    calc
      3 * 2 ^ M < 4 * 2 ^ M := Nat.mul_lt_mul_of_pos_right
        (by decide : 3 < 4) (by positivity : 0 < 2 ^ M)
      _ = 2 ^ (M + 2) := by rw [pow_add]; ring
  have hBlt : B < M + 2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact lt_of_le_of_lt
      (by
        have hLone : 1 ≤ L := hLpos
        simpa using Nat.mul_le_mul_right (2 ^ B) hLone)
      (hNat.trans hthree)
  have hpowSplit : 2 ^ (M + 2) = 2 ^ (M + 2 - B) * 2 ^ B := by
    calc
      2 ^ (M + 2) = 2 ^ ((M + 2 - B) + B) := by congr 1; omega
      _ = 2 ^ (M + 2 - B) * 2 ^ B := pow_add _ _ _
  have hcard : L < 2 ^ (M + 2 - B) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ B)
    rw [← hpowSplit]
    exact hNat.trans hthree
  change B < M + 2 ∧ L < 2 ^ (M + 2 - B)
  exact ⟨hBlt, hcard⟩

private def rikDecider_complete_shortDescriptionDecoder (p : RikParams)
    (cnt : List Bool → List Bool → ℕ) (e B : ℕ → ℕ) (w : List Bool) : List Bool :=
  let z := Cslib.Kolmogorov.decodeSelfDelimiting w
  let n := Turing.MultiTapeTM.ofBits z.1
  let u := z.2
  let ell := u.length + B n - p.costLen n - 2
  ((failList p cnt e n ell).getD (Cslib.BitString.binaryValue u) ([], [], [])).1

private theorem rikDecider_complete_shortDescriptionDecoderComputable
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e B : ℕ → ℕ}
    (hF : Computable (fun q : ℕ × ℕ => failList p cnt e q.1 q.2))
    (hB : Computable B) (hE : Computable p.costLen) :
    Computable (rikDecider_complete_shortDescriptionDecoder p cnt e B) := by
  let Parsed : List Bool → ℕ × List Bool := fun w =>
    (Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting w).1,
      (Cslib.Kolmogorov.decodeSelfDelimiting w).2)
  have hParsed : Computable Parsed := by
    have hDecode : Computable Cslib.Kolmogorov.decodeSelfDelimiting :=
      Cslib.Kolmogorov.primrec_decodeSelfDelimiting.to_comp
    have hOfBits : Primrec Turing.MultiTapeTM.ofBits := by
      unfold Turing.MultiTapeTM.ofBits
      exact Primrec.list_foldr_nat_bit
    exact (Computable.pair
      (hOfBits.to_comp.comp (Computable.fst.comp hDecode))
      (Computable.snd.comp hDecode)).of_eq fun _ => rfl
  let Width : List Bool → ℕ := fun w =>
    (Parsed w).2.length + B (Parsed w).1 - p.costLen (Parsed w).1 - 2
  have hWidth : Computable Width := by
    have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
    have hSub : Computable₂ (fun a b : ℕ => a - b) := Primrec.nat_sub.to_comp
    have hN := Computable.fst.comp hParsed
    have hULength := Computable.list_length.comp (Computable.snd.comp hParsed)
    exact (hSub.comp (hSub.comp (hAdd.comp hULength (hB.comp hN)) (hE.comp hN))
      (Computable.const 2)).of_eq fun _ => rfl
  let Args : List Bool → ℕ × ℕ := fun w => ((Parsed w).1, Width w)
  have hArgs : Computable Args :=
    (Computable.pair (Computable.fst.comp hParsed) hWidth).of_eq fun _ => rfl
  let Lists : List Bool → List Cslib.Kolmogorov.Triple := fun w =>
    failList p cnt e (Args w).1 (Args w).2
  have hLists : Computable Lists := (hF.comp hArgs).of_eq fun _ => rfl
  let Index : List Bool → ℕ := fun w => Cslib.BitString.binaryValue (Parsed w).2
  have hBitNat : Computable (fun b : Bool => b.toNat) :=
    (Primrec.dom_bool fun b : Bool => b.toNat).to_comp
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hMul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hFoldStepFun : Computable (fun z : List Bool × (ℕ × Bool) =>
      2 * z.2.1 + z.2.2.toNat) := by
    exact hAdd.comp (hMul.comp (Computable.const 2)
        (Computable.fst.comp Computable.snd))
      (hBitNat.comp (Computable.snd.comp Computable.snd))
  have hFoldStep : Computable₂ (fun _ : List Bool => fun z : ℕ × Bool =>
      2 * z.1 + z.2.toNat) := hFoldStepFun.to₂
  have hBinaryValue : Computable Cslib.BitString.binaryValue := by
    exact (Cslib.Kolmogorov.computable_list_foldl Computable.id (Computable.const 0)
      hFoldStep).of_eq fun _ => rfl
  have hIndex : Computable Index :=
    (hBinaryValue.comp (Computable.snd.comp hParsed)).of_eq fun _ => rfl
  let Selected : List Bool → Cslib.Kolmogorov.Triple := fun w =>
    (Lists w).getD (Index w) ([], [], [])
  have hGetD : Computable₂
      (fun xs : List Cslib.Kolmogorov.Triple => fun j : ℕ => xs.getD j ([], [], [])) :=
    (Primrec.list_getD ([], [], [])).to_comp
  have hSelected : Computable Selected := (hGetD.comp hLists hIndex).of_eq fun _ => rfl
  exact (Computable.fst.comp hSelected).of_eq fun _ => rfl

/-- The transcript is described by its index in the computable failure list. -/
private theorem rikDecider_complete_shortDescription
    (p : RikParams) {cnt : List Bool → List Bool → ℕ} {e B : ℕ → ℕ}
    (hF : Computable (fun q : ℕ × ℕ => failList p cnt e q.1 q.2))
    (hB : Computable B) (hE : Computable p.costLen) :
    ∃ c : ℕ, ∀ (n ℓ : ℕ) (i : Cslib.Kolmogorov.Triple) (σY : ℕ → ℕ),
      B n < p.costLen n + ℓ + 2 →
      (failList p cnt e n ℓ).length < 2 ^ (p.costLen n + ℓ + 2 - B n) →
      i ∈ failList p cnt e n ℓ →
      (ℓ : ℕ∞) ≤ Cslib.Kolmogorov.plain i.1 + (σY n : ℕ∞) →
      (B n : ℕ∞) ≤
        ((Cslib.Kolmogorov.sdNat n).length + p.costLen n + σY n + 2 + c : ℕ∞) := by
  let Dec := rikDecider_complete_shortDescriptionDecoder p cnt e B
  have hDec := rikDecider_complete_shortDescriptionDecoderComputable p hF hB hE
  obtain ⟨c, hc⟩ := Cslib.Kolmogorov.exists_plain_le_length_add_of_computable hDec
  refine ⟨c, fun n ℓ i σY hBlt hCard hMem hBudget => ?_⟩
  let r := p.costLen n + ℓ + 2 - B n
  let F := failList p cnt e n ℓ
  let j := F.idxOf i
  let w := Cslib.Kolmogorov.sdNat n ++ Cslib.BitString.binaryWord r j
  have hjF : j < F.length := List.idxOf_lt_length_of_mem hMem
  have hj : j < 2 ^ r := hjF.trans hCard
  have hBWLength : (Cslib.BitString.binaryWord r j).length = r :=
    Cslib.BitString.length_binaryWord hj
  have hWidth : r + B n - p.costLen n - 2 = ℓ := by
    dsimp [r]
    omega
  have hGet : F.getD j ([], [], []) = i := by
    dsimp [j, F]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hMem)]
    simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem hMem)]
  have hSplit : Cslib.Kolmogorov.decodeSelfDelimiting w =
      (n.bits, Cslib.BitString.binaryWord r j) := by
    dsimp [w]
    simp [Cslib.Kolmogorov.sdNat]
  have hDescribe : Dec w = i.1 := by
    dsimp [Dec, rikDecider_complete_shortDescriptionDecoder, w]
    rw [hSplit]
    simp only [Turing.MultiTapeTM.ofBits_bits, Cslib.BitString.binaryValue_binaryWord]
    rw [hBWLength, hWidth]
    simpa [F, j] using congrArg Prod.fst hGet
  have hWordLength : w.length = (Cslib.Kolmogorov.sdNat n).length + r := by
    simp [w, Cslib.BitString.length_binaryWord hj]
  have hPlain : Cslib.Kolmogorov.plain i.1 ≤
      (((Cslib.Kolmogorov.sdNat n).length + r + c : ℕ) : ℕ∞) := by
    calc
      Cslib.Kolmogorov.plain i.1 = Cslib.Kolmogorov.plain (Dec w) :=
        congrArg Cslib.Kolmogorov.plain hDescribe.symm
      _ ≤ ((w.length + c : ℕ) : ℕ∞) := hc w
      _ = (((Cslib.Kolmogorov.sdNat n).length + r + c : ℕ) : ℕ∞) := by
        simp [hWordLength]
  have hSum : (ℓ : ℕ∞) ≤
      (((Cslib.Kolmogorov.sdNat n).length + r + c + σY n : ℕ) : ℕ∞) := by
    calc
      (ℓ : ℕ∞) ≤ Cslib.Kolmogorov.plain i.1 + (σY n : ℕ∞) := hBudget
      _ ≤ (((Cslib.Kolmogorov.sdNat n).length + r + c : ℕ) : ℕ∞) +
          (σY n : ℕ∞) := by
            simpa [add_comm] using add_le_add_left hPlain (σY n : ℕ∞)
      _ = (((Cslib.Kolmogorov.sdNat n).length + r + c + σY n : ℕ) : ℕ∞) := by
        push_cast
        simp only [add_left_comm, add_comm]
  have hSumNat : ℓ ≤ (Cslib.Kolmogorov.sdNat n).length + r + c + σY n := by
    exact_mod_cast hSum
  have hR : r + B n = p.costLen n + ℓ + 2 := by
    dsimp [r]
    omega
  have hBound : B n ≤ (Cslib.Kolmogorov.sdNat n).length + p.costLen n +
      σY n + 2 + c := by
    omega
  exact_mod_cast hBound

/-- The logarithmic yes-budget eventually makes the interactive description budget at most `2 n`. -/
private theorem rikDecider_complete_sigmaBudget
    {c1 : ℝ} {σY : ℕ → ℕ}
    (hY : ∀ᶠ n : ℕ in Filter.atTop,
      (σY n : ℝ) ≤ c1 * Real.logb 2 n) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ π : List Bool, π.length = n →
      Cslib.Kolmogorov.plain π + (σY n : ℕ∞) ≤ (2 * n : ℕ∞) := by
  have hlogsmall : (fun n : ℕ => Real.logb 2 (n : ℝ)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto tendsto_natCast_atTop_atTop
  let C : ℝ := |c1| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hratio : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.logb 2 (n : ℝ)‖ ≤ (1 / (2 * C)) * ‖(n : ℝ)‖ :=
    hlogsmall.def (by positivity)
  have hconst : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (Cslib.Kolmogorov.copyOverhead : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * (Cslib.Kolmogorov.copyOverhead : ℝ))
  have hpositive : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop 1
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      c1 * Real.logb 2 (n : ℝ) + Cslib.Kolmogorov.copyOverhead ≤ (n : ℝ) := by
    filter_upwards [hratio, hconst, hpositive] with n hr hc hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hlogabs : |Real.logb 2 (n : ℝ)| ≤ (1 / (2 * C)) * (n : ℝ) := by
      calc
        |Real.logb 2 (n : ℝ)| = ‖Real.logb 2 (n : ℝ)‖ := by rw [Real.norm_eq_abs]
        _ ≤ (1 / (2 * C)) * ‖(n : ℝ)‖ := hr
        _ = (1 / (2 * C)) * (n : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_pos hn0]
    have hlogbound : Real.logb 2 (n : ℝ) ≤ (1 / (2 * C)) * (n : ℝ) := by
      calc
        Real.logb 2 (n : ℝ) ≤ |Real.logb 2 (n : ℝ)| := le_abs_self _
        _ ≤ _ := hlogabs
    have hc1 : c1 ≤ C := by dsimp [C]; linarith [le_abs_self c1]
    have hcoeff : c1 * Real.logb 2 (n : ℝ) ≤ C * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_right hc1 hlog0
    have hlogterm : C * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 2 := by
      calc
        C * Real.logb 2 (n : ℝ) ≤ C * ((1 / (2 * C)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogbound hC.le
        _ = (n : ℝ) / 2 := by field_simp [ne_of_gt hC]
    linarith
  filter_upwards [hY, hsmall] with n hy hs π hπ
  have hsigmaR : (σY n : ℝ) + Cslib.Kolmogorov.copyOverhead ≤ (n : ℝ) := by
    calc
      (σY n : ℝ) + Cslib.Kolmogorov.copyOverhead ≤
          c1 * Real.logb 2 (n : ℝ) + Cslib.Kolmogorov.copyOverhead := by linarith
      _ ≤ (n : ℝ) := hs
  have hsigmaNat : σY n + Cslib.Kolmogorov.copyOverhead ≤ n := by exact_mod_cast hsigmaR
  have hplain := Cslib.Kolmogorov.plain_le_length_add π
  calc
    Cslib.Kolmogorov.plain π + (σY n : ℕ∞) ≤
        ((π.length + Cslib.Kolmogorov.copyOverhead : ℕ) : ℕ∞) + (σY n : ℕ∞) :=
      add_le_add_left hplain _
    _ = ((π.length + Cslib.Kolmogorov.copyOverhead + σY n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (2 * n : ℕ∞) := by
      have hnat : π.length + Cslib.Kolmogorov.copyOverhead + σY n ≤ 2 * n := by
        rw [hπ]
        omega
      exact_mod_cast hnat

/-- The strict exponent gap eventually rules out the short-description inequality from the
failure-list index. -/
private theorem rikDecider_complete_noShortDescription
    {p : RikParams} (hp : p.Valid) {c1 : ℝ} {σY : ℕ → ℕ}
    {bNum bDen : ℕ} (hbDen : 0 < bDen)
    (hβ : c1 + p.corrExp + 3 < (bNum : ℝ) / bDen)
    (hY : ∀ᶠ n : ℕ in Filter.atTop,
      (σY n : ℝ) ≤ c1 * Real.logb 2 n) (c : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ((bNum * Nat.log 2 n / bDen : ℕ) : ℕ∞) ≤
        ((Cslib.Kolmogorov.sdNat n).length + p.costLen n + σY n + 2 + c : ℕ∞) := by
  let β : ℝ := (bNum : ℝ) / bDen
  let η : ℝ := (β - c1 - p.corrExp - 3) / 4
  have hη : 0 < η := by dsimp [η, β]; linarith
  have hsd := Cslib.Crypto.eventually_length_sdNat_le (η := η) hη
  have hcost := RikParams.eventually_costLen_le hp hη
  have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩
  have hlarge := hlog.eventually_ge_atTop
    ((β + 3 + c + 1) / (2 * η))
  filter_upwards [hsd, hcost, hY, hn, hlarge] with n hsdn hcostn hyn hnn hln
  have hln' : β + 3 + c + 1 ≤ 2 * η * Real.logb 2 (n : ℝ) := by
    calc
      β + 3 + c + 1 = 2 * η * ((β + 3 + c + 1) / (2 * η)) := by
        field_simp [ne_of_gt hη]
      _ ≤ 2 * η * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hln (by positivity)
  intro hshort
  have hpow := (RikParams.two_pow_secLog_le bNum bDen hbDen hnn).2
  have hfloor : β * Real.logb 2 (n : ℝ) - β - 1 ≤
      ((bNum * Nat.log 2 n / bDen : ℕ) : ℝ) := by
    simpa [β] using hpow
  have hshortR : ((bNum * Nat.log 2 n / bDen : ℕ) : ℝ) ≤
      ((Cslib.Kolmogorov.sdNat n).length : ℝ) + (p.costLen n : ℝ) +
        (σY n : ℝ) + 2 + c := by
    exact_mod_cast hshort
  have hupper : ((bNum * Nat.log 2 n / bDen : ℕ) : ℝ) ≤
      (1 + η) * Real.logb 2 (n : ℝ) +
        (2 + p.corrExp + η) * Real.logb 2 (n : ℝ) +
        c1 * Real.logb 2 (n : ℝ) + 2 + c := by
    calc
      _ ≤ ((Cslib.Kolmogorov.sdNat n).length : ℝ) + (p.costLen n : ℝ) +
          (σY n : ℝ) + 2 + c := hshortR
      _ ≤ _ := by linarith [hsdn, hcostn, hyn]
  have hcontr : 2 * η * Real.logb 2 (n : ℝ) ≤ β + 3 + c := by
    dsimp [η, β] at hfloor hupper ⊢
    linarith
  linarith

/-- Completeness (YES side): under the parameter conditions, eventually in `n`, if the guesser
fails in the key-guessing game at `n` with probability `< n^{-β}`, then every yes-instance in
`QDelta` with `|π| = n` is accepted with probability at least `2/3`. -/
theorem rikDecider_complete {p : RikParams} (hp : p.Valid)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG : G.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits))
    {t σY Δ : ℕ → ℕ} (hT : ∀ n, t n ≤ p.T n) {c1 d : ℝ} {bNum bDen : ℕ} (hbDen : 0 < bDen)
    (hβ : c1 + p.corrExp + 3 < (bNum : ℝ) / bDen)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (σY n : ℝ) ≤ c1 * Real.logb 2 n)
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n) (hd : d < p.corrExp) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((rikProtocol p).toKeyExchange.anonKEGame G n) false <
          ENNReal.ofReal ((n : ℝ) ^ (-((bNum : ℝ) / bDen))) →
        ∀ i : Cslib.Kolmogorov.Triple, i.1.length = n →
          i ∈ Cslib.Kolmogorov.rikYesRaw t σY → i ∈ Cslib.Kolmogorov.QDelta t Δ →
          (2 : ENNReal) / 3 ≤ Cslib.ProbComp.eval (rikDecider p G i) true := by
  obtain ⟨cnt, e, hcntComp, heComp, hcount⟩ := exists_rikAcc_count hp hG
  have hcnt (π x : List Bool) :
      rikAcc p G π x = (cnt π x : ENNReal) / 2 ^ e π.length := (hcount π x).2
  have hF := computable_failList p hcntComp heComp
  have hLog : Computable (fun n : ℕ => Nat.log 2 n) :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two |>.isComputable.computable
      Turing.MultiTapeTM.computable_encUnary Computable.list_length
      (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hMul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hDiv : Computable₂ (fun a b : ℕ => a / b) := Primrec.nat_div.to_comp
  let B : ℕ → ℕ := fun n => bNum * Nat.log 2 n / bDen
  have hB : Computable B := by
    dsimp [B]
    exact (hDiv.comp (hMul.comp (Computable.const bNum) hLog)
      (Computable.const bDen)).of_eq fun _ => rfl
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, _, hCorrLenPT, hIdxPT, hCorrIdxPT, _⟩
  have hCorrLen : Computable p.corrLen :=
    hCorrLenPT.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hIdx : Computable RikParams.idxLen :=
    hIdxPT.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hCorrIdx : Computable p.corrIdxLen :=
    hCorrIdxPT.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      Computable.list_length (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])
  have hAdd : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hTwiceIdx : Computable (fun n : ℕ => 2 * RikParams.idxLen n) :=
    hMul.comp (Computable.const 2) hIdx
  have hCost : Computable p.costLen := by
    unfold RikParams.costLen
    exact (hAdd.comp (hAdd.comp hTwiceIdx hCorrIdx) hCorrLen).of_eq fun _ => rfl
  obtain ⟨c, hDescribe⟩ := rikDecider_complete_shortDescription p hF hB hCost
  have hSigma := rikDecider_complete_sigmaBudget hY
  have hNoShort := rikDecider_complete_noShortDescription hp hbDen hβ hY c
  have hCorr := RikParams.eventually_le_corrLen hp hd hΔ
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩
  filter_upwards [hSigma, hNoShort, hCorr, hn] with n hSigmaN hNoShortN hCorrN hn
  intro hgame i hπ hYes hQ
  have hbudget := hSigmaN i.1 hπ
  by_contra hacc
  have hbadEval : Cslib.ProbComp.eval (rikDecider p G i) true < (2 : ENNReal) / 3 :=
    lt_of_not_ge hacc
  have hbad : rikAcc p G i.1 i.2.1 < (2 : ENNReal) / 3 := by
    rw [(eval_rikDecider p G i.1 i.2.1 i.2.2).1] at hbadEval
    exact hbadEval
  obtain ⟨ℓ, hℓ, hℓbudget, hmem⟩ := rikDecider_complete_failureListMembership hT hcnt
    hπ hbudget hCorrN hYes hQ hbad
  have hpow := (RikParams.two_pow_secLog_le bNum bDen hbDen hn).1
  obtain ⟨hBlt, hCard⟩ := rikDecider_complete_listBound hp hcnt hn hℓ hmem hgame hpow
  have hcompressed := hDescribe n ℓ i σY hBlt hCard hmem hℓbudget
  have hnot := hNoShortN
  apply hnot
  exact_mod_cast hcompressed

private def exists_noInstance_slice_zeroFromCode (w : List Bool) : List Bool :=
  List.replicate (Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting w).1) false

private theorem exists_noInstance_slice_zeroFromCode_computable :
    Computable exists_noInstance_slice_zeroFromCode := by
  have hrep : Primrec (fun k : ℕ => List.replicate k false) := by
    have heq : (fun k : ℕ => List.map (fun _ : ℕ => false) (List.range k)) =
        (fun k => List.replicate k false) := by
      funext k
      simp
    rw [← heq]
    exact Primrec.list_map Primrec.list_range (Primrec.const false).to₂
  have hofbits : Primrec Turing.MultiTapeTM.ofBits := by
    unfold Turing.MultiTapeTM.ofBits
    exact Primrec.list_foldr_nat_bit
  have hnum : Primrec
      (fun w : List Bool => Turing.MultiTapeTM.ofBits
        (Cslib.Kolmogorov.decodeSelfDelimiting w).1) := by
    exact hofbits.comp (Primrec.fst.comp Cslib.Kolmogorov.primrec_decodeSelfDelimiting)
  exact (hrep.comp hnum).to_comp

private theorem exists_noInstance_slice_zeroFromCode_eval (n : ℕ) :
    exists_noInstance_slice_zeroFromCode (Cslib.Kolmogorov.sdNat n) =
      List.replicate n false := by
  simp only [exists_noInstance_slice_zeroFromCode, Cslib.Kolmogorov.sdNat]
  rw [← List.append_nil (Cslib.Kolmogorov.selfDelimitingCode n.bits)]
  rw [Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append]
  simp [Turing.MultiTapeTM.ofBits_bits]

private def exists_noInstance_slice_extract : List Bool × List Bool → List Bool :=
  fun p => Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited p.1)

private theorem exists_noInstance_slice_extract_computable :
    Computable exists_noInstance_slice_extract := by
  have hdrop : Computable Cslib.Encoding.dropDelimited :=
    Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.isComputable.computable_bits
  exact hdrop.comp (hdrop.comp Computable.fst)

private theorem exists_noInstance_slice_extract_eval (π z : List Bool) :
    exists_noInstance_slice_extract (Cslib.Crypto.encBitsTriple (π, z, z), []) = z := by
  simp [exists_noInstance_slice_extract, Cslib.Crypto.encBitsTriple,
    Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
    Cslib.Encoding.dropDelimited_delimit_append]

private theorem exists_noInstance_slice_eventually_log_bound (C D : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((C : ℝ) + 2) * Real.logb 2 (n : ℝ) + D ≤ (n : ℝ) := by
  have hsmall : (fun n : ℕ => Real.logb 2 (n : ℝ)) =o[Filter.atTop]
      fun n : ℕ => (n : ℝ) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto
      (tendsto_natCast_atTop_atTop)
  have hcoef : 0 < (C : ℝ) + 2 := by positivity
  have hratio : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.logb 2 (n : ℝ)‖ ≤ (1 / (2 * ((C : ℝ) + 2))) * ‖(n : ℝ)‖ :=
    hsmall.def (by positivity)
  have hDlarge : ∀ᶠ n : ℕ in Filter.atTop, 2 * (D : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (D : ℝ))
  have hpositive : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop 1
  filter_upwards [hratio, hDlarge, hpositive] with n hratio hn hpos
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hpos
  have hlog : Real.logb 2 (n : ℝ) ≤
      (1 / (2 * ((C : ℝ) + 2))) * (n : ℝ) := by
    calc
      Real.logb 2 (n : ℝ) ≤ ‖Real.logb 2 (n : ℝ)‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ (1 / (2 * ((C : ℝ) + 2))) * ‖(n : ℝ)‖ := hratio
      _ = (1 / (2 * ((C : ℝ) + 2))) * (n : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_pos hnpos]
  have hloghalf : ((C : ℝ) + 2) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 2 := by
    calc
      _ ≤ ((C : ℝ) + 2) *
          ((1 / (2 * ((C : ℝ) + 2))) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog hcoef.le
      _ = (n : ℝ) / 2 := by field_simp [ne_of_gt hcoef]
  have hDhalf : (D : ℝ) ≤ (n : ℝ) / 2 := by linarith
  linarith

/-- If eventually `σN n ≤ C ⌊log₂ n⌋`, then for all large `n` the restricted promise problem has
a no-instance whose `encBitsTriple` encoding has length `5 n + 2`. -/
theorem exists_noInstance_slice {t σY σN Δ : ℕ → ℕ}
    (hNup : ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C * Nat.log 2 n) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ i : Cslib.Kolmogorov.Triple,
      i ∈ ((Cslib.Kolmogorov.RIKtP t σY σN).restrict (Cslib.Kolmogorov.QDelta t Δ)).no ∧
        (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2 := by
  obtain ⟨C, hNup⟩ := hNup
  obtain ⟨cZero, hZero⟩ :=
    Cslib.Kolmogorov.exists_plain_le_length_add_of_computable
      exists_noInstance_slice_zeroFromCode_computable
  obtain ⟨cExtract, hExtract⟩ :=
    Cslib.Kolmogorov.exists_plain_le_plain_add_of_computable
      exists_noInstance_slice_extract_computable
  have hsd0 : (Cslib.Kolmogorov.sdNat 0).length = 1 := by
    simp [Cslib.Kolmogorov.length_sdNat]
  have hsd : ∀ᶠ n : ℕ in Filter.atTop,
      ((Cslib.Kolmogorov.sdNat n).length : ℝ) ≤ 2 * Real.logb 2 n := by
    have h := Cslib.Crypto.eventually_length_sdNat_le (η := 1) (by norm_num)
    filter_upwards [h] with n hn
    norm_num at hn ⊢
    exact hn
  have hlog := exists_noInstance_slice_eventually_log_bound C (cZero + cExtract + 1)
  have hbudget : ∀ᶠ n : ℕ in Filter.atTop,
      (Cslib.Kolmogorov.sdNat n).length + cZero + σN n + 1 + cExtract ≤ n := by
    filter_upwards [hNup, hsd, hlog] with n hn hsdn hlogn
    have hσ : (σN n : ℝ) ≤ (C : ℝ) * Real.logb 2 n := by
      calc
        (σN n : ℝ) ≤ ((C * Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hn
        _ = (C : ℝ) * (Nat.log 2 n : ℝ) := by norm_num
        _ ≤ (C : ℝ) * Real.logb 2 n :=
          mul_le_mul_of_nonneg_left (Real.natLog_le_logb n 2) (by positivity)
    have htotal : ((Cslib.Kolmogorov.sdNat n).length : ℝ) + cZero + σN n +
        1 + cExtract ≤ (n : ℝ) := by
      calc
        _ ≤ 2 * Real.logb 2 n + cZero + (C : ℝ) * Real.logb 2 n + 1 + cExtract := by
          linarith
        _ = ((C : ℝ) + 2) * Real.logb 2 n + (cZero + cExtract + 1) := by ring
        _ ≤ (n : ℝ) := by simpa [Nat.cast_add] using hlogn
    exact_mod_cast htotal
  filter_upwards [hbudget] with n hbudget
  obtain ⟨z, hzlen, hzplain⟩ :=
    Cslib.Kolmogorov.DescriptionMethod.universalTM.exists_length_eq_le_ecomplexity n
  have hzplain' : (n : ℕ∞) ≤ Cslib.Kolmogorov.plain z := by
    simpa [Cslib.Kolmogorov.plain] using hzplain
  let zeroes : List Bool := List.replicate n false
  let i : Cslib.Kolmogorov.Triple := (zeroes, z, z)
  have hzero : Cslib.Kolmogorov.plain zeroes ≤
      ((Cslib.Kolmogorov.sdNat n).length + cZero : ℕ) := by
    simpa [zeroes, exists_noInstance_slice_zeroFromCode_eval] using
      hZero (Cslib.Kolmogorov.sdNat n)
  have hzero' : Cslib.Kolmogorov.plain zeroes ≤
      ((Cslib.Kolmogorov.sdNat n).length : ℕ∞) + cZero := by
    simpa [Nat.cast_add] using hzero
  have hpost0 := hExtract (Cslib.Crypto.encBitsTriple i) []
  change Cslib.Kolmogorov.plain
      (exists_noInstance_slice_extract
        (Cslib.Crypto.encBitsTriple (zeroes, z, z), [])) ≤ _ at hpost0
  rw [exists_noInstance_slice_extract_eval] at hpost0
  have hpost : Cslib.Kolmogorov.plain z ≤
      Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i) + ((1 + cExtract : ℕ) : ℕ∞) := by
    simpa [hsd0] using hpost0
  have hbudget' :
      (Cslib.Kolmogorov.plain zeroes + (σN n : ℕ∞)) + ((1 + cExtract : ℕ) : ℕ∞) ≤
        (n : ℕ∞) := by
    calc
      _ ≤ ((Cslib.Kolmogorov.sdNat n).length : ℕ∞) + cZero +
          (σN n : ℕ∞) + ((1 + cExtract : ℕ) : ℕ∞) := by
        gcongr
      _ = ((Cslib.Kolmogorov.sdNat n).length + cZero + σN n + 1 + cExtract : ℕ∞) := by
        push_cast
        ring
      _ ≤ (n : ℕ∞) := by exact_mod_cast hbudget
  have hnoineq : Cslib.Kolmogorov.plain zeroes + (σN n : ℕ∞) ≤
      Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i) := by
    apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top (1 + cExtract))).mp
    calc
      (Cslib.Kolmogorov.plain zeroes + (σN n : ℕ∞)) + ((1 + cExtract : ℕ) : ℕ∞) ≤
          (n : ℕ∞) := hbudget'
      _ ≤ Cslib.Kolmogorov.plain z := hzplain'
      _ ≤ Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i) +
          ((1 + cExtract : ℕ) : ℕ∞) := hpost
  have hmem : i ∈
      ((Cslib.Kolmogorov.RIKtP t σY σN).restrict (Cslib.Kolmogorov.QDelta t Δ)).no := by
    rw [Cslib.Complexity.PromiseProblem.no_restrict]
    change i ∈ Cslib.Kolmogorov.rikNoRaw σN ∩ Cslib.Kolmogorov.QDelta t Δ
    constructor
    · change i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
        Cslib.Kolmogorov.plain i.1 + (σN i.1.length : ℕ∞) ≤
          Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i)
      exact ⟨by simp [i, zeroes, hzlen], by simp [i], by
        simpa [i, zeroes] using hnoineq⟩
    · change i.2.1 = i.2.2 ∨ _
      exact Or.inl rfl
  have hlength : (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2 := by
    simp [i, zeroes, Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.encBits_apply,
      List.length_replicate]
    omega
  exact ⟨i, hmem, hlength⟩

/-- A strict success bound gives the corresponding strict failure bound for any Boolean game. -/
private theorem game_failure_of_success_bound (g : Cslib.Crypto.Game) {n : ℕ} {β : ℝ}
    (h : (Cslib.Crypto.Game.succProbability g : ℝ) >
      1 - (n : ℝ) ^ (-β)) :
    g false < ENNReal.ofReal ((n : ℝ) ^ (-β)) := by
  have htrue : (g true).toReal > 1 - (n : ℝ) ^ (-β) := by
    simpa only [Cslib.Crypto.Game.coe_succProbability] using h
  apply (ENNReal.lt_ofReal_iff_toReal_lt (PMF.apply_ne_top g false)).2
  rw [Cslib.Probability.PMF.toReal_false_eq_one_sub]
  linarith

/-- Equal component lengths turn the encoding length `5 n + 2` into a bound on the transcript
length. -/
private theorem transcript_length_of_equal_components
    {i : Cslib.Kolmogorov.Triple} {n : ℕ}
    (henc : (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2)
    (heq : i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length) :
    i.1.length = n := by
  have hlen : (Cslib.Crypto.encBitsTriple i).length = 5 * i.1.length + 2 := by
    simp [Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.length_delimit, heq.1, heq.2]
    omega
  omega

/-- Hardness of `RIKtP` restricted to `QDelta` gives the weak protocol the guessing bound
`1 - n^{-β}` for `β = bNum / bDen > c1 + corrExp + 3`, provided `d < corrExp`,
`hashExp + d < c2` and the thresholds satisfy the logarithmic bounds. -/
theorem rikProtocol_guessBound {p : RikParams} (hp : p.Valid)
    {t σY σN Δ : ℕ → ℕ} (hT : ∀ n, t n ≤ p.T n) {c1 c2 d : ℝ} {bNum bDen : ℕ}
    (hbDen : 0 < bDen) (hβ : c1 + p.corrExp + 3 < (bNum : ℝ) / bDen)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (σY n : ℝ) ≤ c1 * Real.logb 2 n)
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n) (hd : d < p.corrExp)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, c2 * Real.logb 2 n ≤ σN n) (hc2 : p.hashExp + d < c2)
    (hNup : ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C * Nat.log 2 n)
    (hhard : (Cslib.Kolmogorov.RIKtP t σY σN).restrict (Cslib.Kolmogorov.QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple) :
    (rikProtocol p).toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun n => 1 - (n : ℝ) ^ (-((bNum : ℝ) / bDen))) := by
  classical
  let Q := (Cslib.Kolmogorov.RIKtP t σY σN).restrict (Cslib.Kolmogorov.QDelta t Δ)
  intro G hG
  by_contra hbound
  have hbad : ∃ᶠ n : ℕ in Filter.atTop,
      ((rikProtocol p).toKeyExchange.anonKEGame G n) false <
        ENNReal.ofReal ((n : ℝ) ^ (-((bNum : ℝ) / bDen))) := by
    have hnot : ¬ ∀ᶠ n : ℕ in Filter.atTop,
        (Cslib.Crypto.Game.succProbability
          ((rikProtocol p).toKeyExchange.anonKEGame G n) : ℝ) ≤
            1 - (n : ℝ) ^ (-((bNum : ℝ) / bDen)) := by
      simpa only [Cslib.Crypto.KeyExchange.GuessBound] using hbound
    have hfrequent := Filter.not_eventually.mp hnot
    exact hfrequent.mono fun n hn =>
      game_failure_of_success_bound _ (not_le.mp hn)
  have hSound := rikDecider_sound hp hG hT hΔ hN hc2
  have hComplete := rikDecider_complete hp hG hT hbDen hβ hY hΔ hd
  have hSlice := exists_noInstance_slice (t := t) (σY := σY) (σN := σN) (Δ := Δ) hNup
  have htail := hSound.and (hComplete.and hSlice)
  have hgood := hbad.and_eventually htail
  have hclassLengths (i : Cslib.Kolmogorov.Triple)
      (hi : i ∈ Q.yes ∨ i ∈ Q.no) :
      i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length := by
    rcases hi with hi | hi
    · change i ∈ ((Cslib.Kolmogorov.RIKtP t σY σN).yes ∩
        Cslib.Kolmogorov.QDelta t Δ) at hi
      have hraw : i ∈ Cslib.Kolmogorov.rikYesRaw t σY := by
        have hdiff : i ∈ Cslib.Kolmogorov.rikYesRaw t σY ∧
            i ∉ Cslib.Kolmogorov.rikNoRaw σN := by
          simpa [Cslib.Kolmogorov.RIKtP] using hi.1
        exact hdiff.1
      have hlen : i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
          Cslib.Kolmogorov.interactive t i.1 i.2.1 i.2.2 ≤
            Cslib.Kolmogorov.plain i.1 + (σY i.1.length : ℕ∞) := by
        simpa [Cslib.Kolmogorov.rikYesRaw] using hraw
      exact ⟨hlen.1, hlen.2.1⟩
    · change i ∈ ((Cslib.Kolmogorov.RIKtP t σY σN).no ∩
        Cslib.Kolmogorov.QDelta t Δ) at hi
      have hraw : i ∈ Cslib.Kolmogorov.rikNoRaw σN := by
        simpa [Cslib.Kolmogorov.RIKtP] using hi.1
      have hlen : i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
          Cslib.Kolmogorov.plain i.1 + (σN i.1.length : ℕ∞) ≤
            Cslib.Kolmogorov.plain (Cslib.Crypto.encBitsTriple i) := by
        simpa [Cslib.Kolmogorov.rikNoRaw] using hraw
      exact ⟨hlen.1, hlen.2.1⟩
  have hyesFacts (i : Cslib.Kolmogorov.Triple) (hi : i ∈ Q.yes) :
      i ∈ Cslib.Kolmogorov.rikYesRaw t σY ∧ i ∈ Cslib.Kolmogorov.QDelta t Δ := by
    change i ∈ ((Cslib.Kolmogorov.RIKtP t σY σN).yes ∩
      Cslib.Kolmogorov.QDelta t Δ) at hi
    have hraw : i ∈ Cslib.Kolmogorov.rikYesRaw t σY ∧
        i ∉ Cslib.Kolmogorov.rikNoRaw σN := by
      simpa [Cslib.Kolmogorov.RIKtP] using hi.1
    exact ⟨hraw.1, hi.2⟩
  have hnoFacts (i : Cslib.Kolmogorov.Triple) (hi : i ∈ Q.no) :
      i ∈ Cslib.Kolmogorov.rikNoRaw σN ∧ i ∈ Cslib.Kolmogorov.QDelta t Δ := by
    change i ∈ ((Cslib.Kolmogorov.RIKtP t σY σN).no ∩
      Cslib.Kolmogorov.QDelta t Δ) at hi
    have hraw : i ∈ Cslib.Kolmogorov.rikNoRaw σN := by
      simpa [Cslib.Kolmogorov.RIKtP] using hi.1
    exact ⟨hraw, hi.2⟩
  have hfrequency : ∃ᶠ m : ℕ in Filter.atTop,
      (∃ i : Cslib.Kolmogorov.Triple, i ∈ Q.promise ∧
        (Cslib.Crypto.encBitsTriple i).length = m) ∧
      ∀ i : Cslib.Kolmogorov.Triple, (Cslib.Crypto.encBitsTriple i).length = m →
        (i ∈ Q.yes → (2 : ENNReal) / 3 ≤ Cslib.ProbComp.eval (rikDecider p G i) true) ∧
        (i ∈ Q.no → (2 : ENNReal) / 3 ≤ Cslib.ProbComp.eval (rikDecider p G i) false) := by
    refine Filter.frequently_atTop.2 fun M => ?_
    obtain ⟨n, hn, hdata⟩ := Filter.frequently_atTop.1 hgood M
    let m := 5 * n + 2
    refine ⟨m, ?_, ?_⟩
    · dsimp [m]
      omega
    · rcases hdata.2.2.2 with ⟨i, hi, henc⟩
      constructor
      · refine ⟨i, ?_, ?_⟩
        · change i ∈ Q.yes ∪ Q.no
          exact Or.inr hi
        · simpa [m] using henc
      · intro a ha
        constructor
        · intro haYes
          have hfacts := hyesFacts a haYes
          have hπ := transcript_length_of_equal_components
            (by simpa [m] using ha) (hclassLengths a (Or.inl haYes))
          exact hdata.2.2.1 hdata.1 a hπ hfacts.1 hfacts.2
        · intro haNo
          have hfacts := hnoFacts a haNo
          have hπ := transcript_length_of_equal_components
            (by simpa [m] using ha) (hclassLengths a (Or.inr haNo))
          exact hdata.2.1 a hπ hfacts.1 hfacts.2
  have hmem : Q ∈ Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
    apply (Cslib.Complexity.mem_IoPromiseBPP_iff_exists_isPPTOn).2
    exact ⟨rikDecider p G, isPPTOn_rikDecider p hG, hfrequency⟩
  exact hhard hmem

end Cslib.Crypto
