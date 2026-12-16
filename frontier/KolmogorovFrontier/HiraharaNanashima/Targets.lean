/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Core

/-!
# HN compression predicates and theorem targets

All declarations here are definitions of propositions, not theorems.
The budget witnesses are required only on source support, avoiding infinity times zero.
The last block is retained and may be shorter than the chosen block size.
-/

@[expose] public section

namespace HiraharaNanashima

noncomputable section

/-- A positive startup convention, equal to the original monomial at lengths ≥ 2.

The values at input lengths zero and one are an explicit startup modification.
Exact observed q-output mass is not monotone in time, so this convention must not
be justified merely by comparing cofinal polynomial upper bounds. -/
def standardClock (exponent inputLength : ℕ) : ℕ :=
  max (2 ^ (exponent + 1)) (inputLength ^ (exponent + 1))

/-- Ceiling division, used only with a positive block size. -/
def blockCount (length blockSize : ℕ) : ℕ :=
  (length + blockSize - 1) / blockSize

/-- All the complete previous blocks, serving as conditional advice. -/
def blockHistory {N : ℕ} (x : Bits N) (blockSize index : ℕ) : Word :=
  (List.ofFn x).take (index * blockSize)

/-- A block, including the possibly shortened final block. -/
def blockWord {N : ℕ} (x : Bits N) (blockSize index : ℕ) : Word :=
  ((List.ofFn x).drop (index * blockSize)).take blockSize

/-- A support-wise witness for the expected prequential q-code budget: per-block costs that
bound the q-code lengths on the support of `μ`, with expected total at most the entropy of `μ`
plus `excess * N`. -/
def HasQBudget {N : ℕ} (U : MachineInterface) (μ : FiniteLaw N)
    (blockSize exponent : ℕ) (excess : ℝ) : Prop :=
  ∃ cost : Fin (blockCount N blockSize) → Bits N → ℝ,
    (∀ j x, 0 < μ.mass x →
      QBudget U (standardClock exponent (j.val * blockSize))
        (blockWord x blockSize j.val) (blockHistory x blockSize j.val) (cost j x)) ∧
    expectation μ (fun x => ∑ j, cost j x) ≤ entropyBits μ + excess * N

/-- A support-wise witness for the expected prequential rK-code budget.

The clock is based on the whole sample length, as in the relevant HN condition. -/
def HasRKBudget {N : ℕ} (U : MachineInterface) (μ : FiniteLaw N)
    (blockSize exponent : ℕ) (excess : ℝ) : Prop :=
  ∃ cost : Fin (blockCount N blockSize) → Bits N → ℕ,
    (∀ j x, 0 < μ.mass x →
      RKBudget U (standardClock exponent N)
        (blockWord x blockSize j.val) (blockHistory x blockSize j.val) (cost j x)) ∧
    expectation μ (fun x => ∑ j, (cost j x : ℝ)) ≤ entropyBits μ + excess * N

/-- The q-compressibility side, with block size chosen after the fixed accuracy. -/
def QCompressible (U : MachineInterface) (source : SourceFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ blockSize exponent N₀ : ℕ, 0 < blockSize ∧ 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → HasQBudget U (source N) blockSize exponent ε

/-- A weaker rK predicate requiring only one block size for each accuracy.

It is not part of the equivalence proved here: its single block size
need not make the rK-to-q overhead per bit small. -/
def RKCompressibleQualitative (U : MachineInterface) (source : SourceFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ blockSize exponent N₀ : ℕ, 0 < blockSize ∧ 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → HasRKBudget U (source N) blockSize exponent ε

/-- The large-block rK predicate of the equivalence proved here (item 2).

The lower bound on block size may depend on the source and requested accuracy,
thereby allowing description overhead to be amortized and log(n)/n to vanish.
Every block size beyond that lower bound must satisfy the coding condition. -/
def RKCompressibleLargeBlocks (U : MachineInterface) (source : SourceFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ blockThreshold : ℕ, 0 < blockThreshold ∧
      ∀ blockSize : ℕ, blockThreshold ≤ blockSize →
        ∃ exponent N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N → HasRKBudget U (source N) blockSize exponent ε

/-- Condition 2 of Theorem 6.1 of Hirahara and Nanashima with the quantifiers as printed there:
one threshold `n ≥ (1/ε)^1.01` on the block size for all sources.

It is recorded for comparison; the development does not prove it equivalent to
predictability. -/
def RKCompressiblePublished (U : MachineInterface) (source : SourceFamily) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ blockSize : ℕ, 0 < blockSize →
        (1 / ε : ℝ) ^ (101 / 100 : ℝ) ≤ (blockSize : ℝ) →
          ∃ exponent N₀ : ℕ, 1 ≤ N₀ ∧
            ∀ N : ℕ, N₀ ≤ N → HasRKBudget U (source N) blockSize exponent ε

/-- The qualitative equivalence of compressibility and predictability for `U`, as a
proposition. It consists of the first two components of `HNEquivalenceTarget`. -/
def QualitativeHNTarget (U : MachineInterface) : Prop :=
  ∀ source : SourceFamily,
    (QCompressible U source ↔ Predictable U source) ∧
    (RKCompressibleLargeBlocks U source ↔ Predictable U source)

/-- The equivalence with condition 2 as printed (`RKCompressiblePublished`); recorded for
comparison, not proved here. -/
def PublishedHNTarget (U : MachineInterface) : Prop :=
  ∀ source : SourceFamily,
    (QCompressible U source ↔ Predictable U source) ∧
    (RKCompressiblePublished U source ↔ Predictable U source)

/-- A fixed family for all sources, indexed by inverse accuracy and a general code index.

Integer inverse-accuracy indices are sufficient for the qualitative statement.
The second index may encode block size, clock exponent, and other algorithm parameters.
The family is quantified before the source; no efficient uniformity in the indices
is asserted. Mere coverage by a fixed countable family can follow by enumerating all
effectively clocked programs; the HN content is the compression-to-prediction
construction and its bounds. No single fixed universal predictor is asserted. -/
def UniversalFamilyTarget (U : MachineInterface) : Prop :=
  ∃ family : ℕ → ℕ → Predictor U,
    (∀ k c, PolynomialClock (family k c).clock) ∧
    ∀ source : SourceFamily, Predictable U source →
      ∀ k : ℕ, 1 ≤ k →
        ∃ c N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            1 - (1 / (k : ℝ)) ≤
              goodEventProbability (family k c) (source N) (1 / (k : ℝ))

/-- The qualitative equivalence together with the existence of a universal family. -/
def FullQualitativeHNTarget (U : MachineInterface) : Prop :=
  QualitativeHNTarget U ∧ UniversalFamilyTarget U

/-- `PublishedHNTarget` together with a universal family; recorded for comparison, not proved
here. -/
def FullPublishedHNTarget (U : MachineInterface) : Prop :=
  PublishedHNTarget U ∧ UniversalFamilyTarget U

/-- Fixed bounds from the machine's literal-output construction.

These are numerical settings, not assumed correctness certificates. The
realization must prove that each word of length at most n has a persistent
random-program cylinder of mass at least 2^(-literalSlope*n-literalOffset)
by literalTime n steps, independently of the advice length. -/
structure HNRejectionSettings where
  /-- The coefficient of `n` in the exponent of the literal-output mass bound. -/
  literalSlope : ℕ
  /-- The constant term in the exponent of the literal-output mass bound. -/
  literalOffset : ℕ
  /-- The number of steps within which a literal output of length `n` is produced. -/
  literalTime : ℕ → ℕ
  /-- The length of the header of a literal description. -/
  literalHeader : ℕ
  /-- The header of the program that decodes a predictor into a description. -/
  decoderHeader : Word
  /-- The header of the wrapper program that simulates a fixed program. -/
  wrapperHeader : Word
  /-- The degree of the polynomial overhead of the wrapper simulation. -/
  simulationDegree : ℕ
  /-- The coefficient of the polynomial overhead of the wrapper simulation. -/
  wrapperCoefficient : ℕ

/-- Integer precision chosen once before running the algorithm. -/
def hnAccuracyIndex (ε : ℝ) : ℕ :=
  max 1 (⌈2 / min ε (1 / 2)⌉₊)

/-- A concrete finite repetition budget; exponential dependence on fixed n is allowed. -/
def hnRepetitionCount (settings : HNRejectionSettings) (n k : ℕ) : ℕ :=
  2 ^ (settings.literalSlope * n + settings.literalOffset) * (Nat.log2 k + 1)

/-- Accept a raw universal output only if it extends v and has its next bit.

This is the bit-existence convention implicit in HN Lemma 6.1. A trial
with output exactly v must be rejected; no completion or resampling law is
substituted for the raw time-t observed output. -/
def hnAcceptedBit (v raw : Word) : Option Bool :=
  if raw.take v.length = v then (raw.drop v.length).head? else none

/-- The concrete HN bounded rejection algorithm, with false as its fallback.

Trials use independent t-bit programs. Keeping the first accepted trial is
equivalent to stopping there; the list formulation is a finite semantics.
The advice is the complete previous blocks. A finite startup region uses the
fallback without changing the q clock. This is an abstract evaluator: polynomial-time
executability is not a property read off from it. -/
def hnRejectionOutput (U : MachineInterface) (settings : HNRejectionSettings)
    (n c k : ℕ) (history : Word)
    (coins : Fin (hnRepetitionCount settings n k) →
      Bits (standardClock c (history.length / n * n))) : Bool :=
  let start := history.length / n * n
  let advice := history.take start
  let v := history.drop start
  let time := standardClock c start
  if n = 0 ∨ time < settings.literalTime n then false
  else
    let trials := List.ofFn (fun j => hnAcceptedBit v (U.qEval time advice (coins j)))
    (trials.filterMap id).headD false

/-- Probability of one under the specified algorithm's independent trial tapes. -/
def hnRejectionOneProbability (U : MachineInterface) (settings : HNRejectionSettings)
    (n c k : ℕ) (history : Word) : ℝ := by
  classical
  let R := hnRepetitionCount settings n k
  let t := standardClock c (history.length / n * n)
  exact (∑ coins : Fin R → Bits t,
    if hnRejectionOutput U settings n c k history coins then (1 : ℝ) else 0) /
    (Fintype.card (Fin R → Bits t) : ℝ)

/-- Accuracy/confidence of the concrete rejection sampler, averaged over rounds. -/
def hnRejectionGoodProbability {N : ℕ} (U : MachineInterface)
    (settings : HNRejectionSettings) (n c k : ℕ) (μ : FiniteLaw N) (ε : ℝ) : ℝ := by
  classical
  exact (∑ i : Fin N, ∑ x, μ.mass x *
    if |hnRejectionOneProbability U settings n c k ((List.ofFn x).take i.val) -
      nextOne μ ((List.ofFn x).take i.val)| ≤ ε then 1 else 0) / (N : ℝ)

/-- Item 4 of the equivalence: prediction by the rejection algorithm of Hirahara and Nanashima.

The block size is source dependent. The integer k is fixed by the external
tolerance, rather than being a free enumeration index for arbitrary programs. -/
def HNRejectionPredictable (U : MachineInterface) (settings : HNRejectionSettings)
    (source : SourceFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ n c N₀ : ℕ, 0 < n ∧ 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        1 - ε ≤ hnRejectionGoodProbability U settings n c
          (hnAccuracyIndex ε) (source N) ε

/-- The four-way equivalence of Theorem 6.1 of Hirahara and Nanashima in the form proved here
(as a proposition): the block-size threshold of item 2 may depend on the source and the accuracy
(`RKCompressibleLargeBlocks`). The form with the threshold `n ≥ (1/ε)^1.01` is
`RKCompressiblePublished`; it is not proved here.

`U` and its literal settings are fixed before the source. Establishing it for a concrete
machine requires the settings' bounds and polynomial execution of the named
algorithm; this proposition asserts no result for arbitrary interfaces. -/
def HNEquivalenceTarget (U : MachineInterface) (settings : HNRejectionSettings) : Prop :=
  ∀ source : SourceFamily,
    (QCompressible U source ↔ Predictable U source) ∧
    (RKCompressibleLargeBlocks U source ↔ Predictable U source) ∧
    (HNRejectionPredictable U settings source ↔ Predictable U source)

end

end HiraharaNanashima
