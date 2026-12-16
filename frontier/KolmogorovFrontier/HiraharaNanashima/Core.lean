/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hirahara–Nanashima: finite probabilistic semantics

These definitions give the finite probabilistic semantics of predictability in the
Hirahara–Nanashima setting; they do not formalize the main theorem itself.
The machine interface below is abstract and has no built-in universality or runtime
guarantee, so relating it to a concrete machine model is a separate matter.
Sources may have arbitrary real probabilities; no sampling or consistency is required.
-/

@[expose] public section

namespace HiraharaNanashima

/-- A binary word: a finite list of bits. -/
abbrev Word := List Bool

/-- A binary string of fixed length `n`, as a function `Fin n → Bool`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- An arbitrary law on words of one fixed length. -/
structure FiniteLaw (n : ℕ) where
  /-- The probability (a real number) assigned to each string of length `n`. -/
  mass : Bits n → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  sum_mass : ∑ x, mass x = 1

/-- Different lengths need not be marginals of a single infinite process. -/
abbrev SourceFamily := (n : ℕ) → FiniteLaw n

noncomputable section

/-- Expectation of a real-valued function under a finite law. -/
def expectation {n : ℕ} (μ : FiniteLaw n) (f : Bits n → ℝ) : ℝ :=
  ∑ x, μ.mass x * f x

/-- Total mass of words extending the observed prefix. -/
def prefixMass {n : ℕ} (μ : FiniteLaw n) (w : Word) : ℝ :=
  ∑ x, if (List.ofFn x).take w.length = w then μ.mass x else 0

/-- Conditional chance of the next bit being one.

On zero-mass prefixes real division supplies the harmless convention zero.
Such prefixes have zero weight in all source expectations below. -/
def nextOne {n : ℕ} (μ : FiniteLaw n) (w : Word) : ℝ :=
  prefixMass μ (w ++ [true]) / prefixMass μ w

/-- Shannon entropy in bits, with the usual convention at mass zero. -/
def entropyBits {n : ℕ} (μ : FiniteLaw n) : ℝ :=
  -∑ x, μ.mass x * (Real.log (μ.mass x) / Real.log 2)

/-- Uniform probability of a predicate on a fixed number of fair coins. -/
def coinProbability (n : ℕ) (event : Bits n → Prop) : ℝ := by
  classical
  exact (∑ coins, if event coins then (1 : ℝ) else 0) /
    (Fintype.card (Bits n) : ℝ)

/-- Abstract clocked machine semantics.

qEval is the total output observed at the given time when consuming a random
program tape; it does not require the machine to have halted. rEval takes a
fixed program and a separate random tape, and returns none unless that program
has halted by the clock. No operational cost or relation between the two
evaluators is postulated here. In particular, exact q-output mass need not be
monotone in time: the machine may append more output bits later. -/
structure MachineInterface where
  /-- The output observed at the clock `time` for the given advice, when the program tape
  is the coin sequence. -/
  qEval : (time : ℕ) → Word → Bits time → Word
  /-- The output at the clock `time` of a fixed program on the given advice and coin
  sequence, or `none` if it has not halted by then. -/
  rEval : (time : ℕ) → Word → Word → Bits time → Option Word

/-- Probability of the exact output observed at the clock, without a halting test. -/
def qMass (U : MachineInterface) (time : ℕ) (x advice : Word) : ℝ :=
  coinProbability time (fun coins => U.qEval time advice coins = x)

/-- A finite budget formulation of q^t(x | advice) ≤ budget.

Unlike real-valued minus-log, this is false at probability zero for every
finite budget, as an extended-real logarithmic complexity should be. -/
def QBudget (U : MachineInterface) (time : ℕ) (x advice : Word)
    (budget : ℝ) : Prop :=
  (2 : ℝ) ^ (-budget) ≤ qMass U time x advice

/-- Success probability for a fixed probabilistic program. -/
def programSuccess (U : MachineInterface) (time : ℕ)
    (program advice x : Word) : ℝ :=
  coinProbability time (fun coins => U.rEval time program advice coins = some x)

/-- The bounded randomized-description relation; successful output must be exact. -/
def RKBudget (U : MachineInterface) (time : ℕ) (x advice : Word)
    (budget : ℕ) : Prop :=
  ∃ program : Word, program.length ≤ budget ∧
    (2 / 3 : ℝ) ≤ programSuccess U time program advice x

/-- Polynomial majorant, including the empty input; the clock itself may be zero. -/
def PolynomialClock (clock : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, 0 < C ∧ ∀ n, clock n ≤ C * (n + 1) ^ d

/-- A bit sampler represented by one program, with a clock and totality at that clock.

The condition is structural totality only: it does not assert that an arbitrary
abstract evaluator genuinely implements these many machine steps. -/
structure Predictor (U : MachineInterface) where
  /-- The program that samples the next bit. -/
  program : Word
  /-- The running time, as a function of the length of the context word. -/
  clock : ℕ → ℕ
  total : ∀ (w : Word) (coins : Bits (clock w.length)),
    ∃ bit : Bool, U.rEval (clock w.length) program w coins = some [bit]

/-- The probability assigned by a randomized bit predictor to bit one. -/
def Predictor.oneProbability {U : MachineInterface} (L : Predictor U)
    (w : Word) : ℝ :=
  programSuccess U (L.clock w.length) L.program w [true]

/-- Accuracy on one sampled history; binary TV is absolute difference. -/
def GoodAt {U : MachineInterface} {n : ℕ} (L : Predictor U)
    (μ : FiniteLaw n) (x : Bits n) (i : Fin n) (ε : ℝ) : Prop :=
  |L.oneProbability ((List.ofFn x).take i.val) -
    nextOne μ ((List.ofFn x).take i.val)| ≤ ε

/-- Joint probability over the source sample and a uniform prediction round.

The value at length zero is zero. The asymptotic property below starts at N₀ ≥ 1. -/
def goodEventProbability {U : MachineInterface} {n : ℕ}
    (L : Predictor U) (μ : FiniteLaw n) (ε : ℝ) : ℝ := by
  classical
  exact (∑ i : Fin n, ∑ x, μ.mass x *
    if GoodAt L μ x i ε then 1 else 0) / (n : ℝ)

/-- The qualitative HN notion of individual polynomial-time predictability.

Each fixed accuracy may use its own program and polynomial clock. This does not
assert polynomial dependence on inverse accuracy or convergence on every path. -/
def Predictable (U : MachineInterface) (source : SourceFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ L : Predictor U, PolynomialClock L.clock ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → 1 - ε ≤ goodEventProbability L (source N) ε

end

end HiraharaNanashima
