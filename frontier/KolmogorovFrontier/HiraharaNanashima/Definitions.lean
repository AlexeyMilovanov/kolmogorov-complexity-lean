/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Targets
public import KolmogorovFrontier.HiraharaNanashima.Semantics
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Definitions for the Hirahara–Nanashima construction

Concrete definitions that the machine realization and the coding argument are stated with:
Elias gamma codes, a finite stream instruction set with an executable semantics, the
information-theoretic quantities (Kullback–Leibler divergence, cross entropy) of bit-predictors,
the grid-shifted rounding of probabilities, the arithmetic coder, and the contract
`HNMachineRealization` that a machine interface must satisfy. No evaluator is postulated here:
the interface `streamInterface M` is defined from a stream machine `M`.
-/

@[expose] public section

namespace HiraharaNanashima

/-- Low-endian arithmetic words; gamma payloads use high-endian fixed width. -/
def wordValue (w : Word) : ℕ := w.foldr (fun b r => (if b then 1 else 0) + 2*r) 0

/-- The `width` low bits of `value`, written high-endian (most significant bit first). -/
def fixedBits (width value : ℕ) : Word :=
  (List.range width).map (fun i => value.testBit (width-1-i))

/-- Length of the Elias gamma code of `j`, namely `2 ⌊log₂ (j+1)⌋ + 1`. -/
def E (j : ℕ) : ℕ := 2 * Nat.log2 (j+1) + 1

/-- The Elias gamma code of `j`: `⌊log₂ (j+1)⌋` ones, a zero, then the low
`⌊log₂ (j+1)⌋` bits of `j+1` high-endian. -/
def gamma (j : ℕ) : Word :=
  List.replicate (Nat.log2 (j+1)) true ++ [false] ++ fixedBits (Nat.log2 (j+1)) (j+1)

/-- The number denoted by a word read high-endian (most significant bit first). -/
def bigValue (w : Word) : ℕ := w.foldl (fun r b => 2*r + if b then 1 else 0) 0

/-- Parses a gamma code at the start of a word, returning the coded number and the remaining
word, or `none` if the word does not begin with a well-formed gamma code. -/
def parseGamma (w : Word) : Option (ℕ × Word) := do
  let l := (w.takeWhile id).length
  let rest := w.drop (l+1)
  if l < w.length ∧ l ≤ rest.length then
    return (2^l + bigValue (rest.take l) - 1, rest.drop l)
  else none

/-- A finite control table with read-only sequential streams and ordinary work tapes. -/
inductive StreamInstruction where
  | halt
  | jump (next : ℕ)
  | program (atEnd zeroBranch oneBranch : ℕ)
  | advice (atEnd zeroBranch oneBranch : ℕ)
  | coin (zeroBranch oneBranch : ℕ)
  | readWork (tape zeroBranch oneBranch : ℕ)
  | writeWork (tape : ℕ) (bit : Bool) (next : ℕ)
  | left (tape next : ℕ)
  | right (tape next : ℕ)
  | emit (bit : Bool) (next : ℕ)
  deriving DecidableEq, Repr

/-- A stream machine: an instruction table, the start states for a random program and for
a fixed program, and the number of work tapes. -/
structure StreamMachine where
  /-- The instruction at each control state; a state outside the table halts. -/
  table : List StreamInstruction
  /-- The start state when the program tape is random (`qEval`). -/
  qStart : ℕ
  /-- The start state when the program is fixed (`rEval`). -/
  rStart : ℕ
  /-- The number of work tapes. -/
  workTapes : ℕ
  deriving DecidableEq, Repr

/-- A configuration of a stream machine: control state, the cursors into the program, advice
and coin streams, the work tapes (each a pair of left and right halves), the output
written so far, and the halting flag. -/
structure StreamCfg where
  /-- The current control state, an index into the instruction table. -/
  state : ℕ
  /-- The number of program-stream bits read so far. -/
  programCursor : ℕ
  /-- The number of advice-stream bits read so far. -/
  adviceCursor : ℕ
  /-- The number of coins read so far. -/
  coinCursor : ℕ
  /-- The work tapes, each a pair of the left half and the right half (the head reads the
  front of the right half). -/
  work : List (Word × Word)
  /-- The bits emitted so far. -/
  output : Word
  /-- Whether the machine has halted. -/
  stopped : Bool
  deriving DecidableEq, Repr

/-- The three read-only input streams of a stream machine: the program (which may end), the
advice word, and the coin sequence. -/
structure StreamInputs where
  /-- The program stream: the bit at each position, or `none` past the end of the program. -/
  program : ℕ → Option Bool
  /-- The advice word. -/
  advice : Word
  /-- The coin sequence. -/
  coins : ℕ → Bool

/-- The initial configuration, starting in the state for a random program or for a fixed
program, with all cursors at zero and empty work tapes. -/
def initialCfg (M : StreamMachine) (randomProgram : Bool) : StreamCfg :=
  ⟨if randomProgram then M.qStart else M.rStart, 0, 0, 0,
    List.replicate M.workTapes ([], []), [], false⟩

/-- Chooses among three next states according to a possibly missing bit: the first if the
stream has ended, the second on `false`, the third on `true`. -/
def streamBranch (x : Option Bool) (e z o : ℕ) : ℕ :=
  match x with
  | none => e
  | some false => z
  | some true => o

/-- One step of a stream machine. A stopped configuration is unchanged, and a state outside
the table halts. -/
def stepFrozen (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) : StreamCfg :=
  if c.stopped then c else
  match M.table[c.state]? |>.getD .halt with
  | .halt => { c with stopped := true }
  | .jump j => { c with state := j }
  | .program e z o =>
      { c with
        state := streamBranch (s.program c.programCursor) e z o,
        programCursor := c.programCursor+1 }
  | .advice e z o =>
      { c with
        state := streamBranch s.advice[c.adviceCursor]? e z o,
        adviceCursor := c.adviceCursor+1 }
  | .coin z o =>
      { c with
        state := if s.coins c.coinCursor then o else z,
        coinCursor := c.coinCursor+1 }
  | .readWork t z o => { c with state := if (c.work[t]?.getD ([],[])).2.headD false then o else z }
  | .writeWork t b j =>
      let p := c.work[t]?.getD ([], [])
      { c with state := j, work := c.work.set t (p.1, b :: p.2.drop 1) }
  | .left t j =>
      let p := c.work[t]?.getD ([], [])
      { c with state := j, work := c.work.set t (p.1.drop 1, p.1.headD false :: p.2) }
  | .right t j =>
      let p := c.work[t]?.getD ([], [])
      { c with state := j, work := c.work.set t (p.2.headD false :: p.1, p.2.drop 1) }
  | .emit b j => { c with state := j, output := c.output ++ [b] }

/-- The configuration reached from `c` after `t` steps of the stream machine. -/
def streamRun (M : StreamMachine) (s : StreamInputs) : ℕ → StreamCfg → StreamCfg
  | 0, c => c
  | t+1, c => stepFrozen M s (streamRun M s t c)

/-- A finite coin tape read as an infinite stream, padded with `false`. -/
def seedStream {t : ℕ} (coins : Bits t) (i : ℕ) : Bool :=
  if h : i < t then coins ⟨i,h⟩ else false

/-- The machine interface of a stream machine: `qEval` runs it from the random-program start
state, reading the coin tape as the program, and returns the output after `t` steps;
`rEval` runs it on a fixed program, reading the coins as random bits, and returns the output
only if it has halted within `t` steps. -/
def streamInterface (M : StreamMachine) : MachineInterface where
  qEval t z coins := (streamRun M ⟨fun i => some (seedStream coins i), z, fun _ => false⟩
    t (initialCfg M true)).output
  rEval t d z coins :=
    let c := streamRun M ⟨fun i => d[i]?, z, seedStream coins⟩ t (initialCfg M false)
    if c.stopped then some c.output else none

/-- A self-delimiting encoding of a word: the gamma code of its length, then the word. -/
def encodeWord (w : Word) : Word := gamma w.length ++ w

/-- Parses a word encoded by `encodeWord` at the start of a word, returning it and the
remaining word. -/
def parseWord (w : Word) : Option (Word × Word) := do
  let (n,r) ← parseGamma w
  if n ≤ r.length then return (r.take n, r.drop n) else none

/-- A self-delimiting encoding of a stream configuration. -/
def encodeCfg (c : StreamCfg) : Word :=
  gamma c.state ++ gamma c.programCursor ++ gamma c.adviceCursor ++ gamma c.coinCursor ++
  gamma c.work.length ++ (c.work.flatMap fun p => encodeWord p.1 ++ encodeWord p.2) ++
  encodeWord c.output ++ [c.stopped]

/-- Parses the given number of encoded work-tape pairs from the start of a word. -/
def parseWork : ℕ → Word → Option (List (Word × Word) × Word)
  | 0, w => some ([], w)
  | n+1, w => do
    let (l,w) ← parseWord w
    let (r,w) ← parseWord w
    let (ps,w) ← parseWork n w
    return ((l,r)::ps,w)

/-- Decodes a configuration encoded by `encodeCfg`; the whole word must be consumed. -/
def decodeCfg (w : Word) : Option StreamCfg := do
  let (q,w) ← parseGamma w
  let (p,w) ← parseGamma w
  let (a,w) ← parseGamma w
  let (r,w) ← parseGamma w
  let (k,w) ← parseGamma w
  let (t,w) ← parseWork k w
  let (o,w) ← parseWord w
  match w with
  | [b] => return ⟨q,p,a,r,t,o,b⟩
  | _ => none

/-- Direct demand-driven coin semantics, branching only at an actual coin instruction. -/
def onDemandMass (M : StreamMachine) (program advice : Word) : ℕ → StreamCfg → Word → ℚ
  | 0, c, w => if c.stopped ∧ c.output = w then 1 else 0
  | t+1, c, w =>
      if c.stopped then (if c.output = w then 1 else 0) else
      match M.table[c.state]?.getD .halt with
      | .coin z o =>
          (onDemandMass M program advice t {c with state := z, coinCursor := c.coinCursor+1} w +
           onDemandMass M program advice t {c with state := o, coinCursor := c.coinCursor+1} w)/2
      | _ => onDemandMass M program advice t
          (stepFrozen M ⟨fun i => program[i]?, advice, fun _ => false⟩ c) w

/-- The first `b` coins of a tape of `t ≥ b` coins. -/
def takeBits {b t : ℕ} (h : b ≤ t) (coins : Bits t) : Bits b :=
  fun i => coins ⟨i.val, lt_of_lt_of_le i.isLt h⟩

/-- Two stream inputs have the same advice and agree on their first `t` program and coin
positions. -/
def AgreeFirst (t : ℕ) (s s' : StreamInputs) : Prop :=
  s.advice = s'.advice ∧ (∀ i < t, s.program i = s'.program i) ∧
    (∀ i < t, s.coins i = s'.coins i)

/-- The coin tape `R` extends the coin tape `r`: they agree on the first `t` positions. -/
def SeedExtends {t T : ℕ} (r : Bits t) (R : Bits T) : Prop :=
  ∀ i (hi : i < t) (hI : i < T), r ⟨i,hi⟩ = R ⟨i,hI⟩

/-- The coin tape begins with the word `p`. -/
def HasWordPrefix (p : Word) {T : ℕ} (coins : Bits T) : Prop :=
  (List.ofFn coins).take p.length = p

/-- The length of the literal description of a word of length at most `n`:
the literal header, the word itself, and its gamma-coded length. -/
def literalLength (s : HNRejectionSettings) (n : ℕ) : ℕ := s.literalHeader + n + E n

/-- The time bound for the wrapper that simulates a fixed program of advice length `d.length`
for `t` steps. -/
def wrapperTime (s : HNRejectionSettings) (t : ℕ) (d z : Word) : ℕ :=
  max (s.wrapperCoefficient * (t+d.length+z.length+1)^s.simulationDegree)
    (s.wrapperHeader.length+E d.length+d.length+t)

/-- The time bound for the wrapper that simulates, for `t` steps, the literal description of
a word of length at most `n`. -/
def comparisonTime (s : HNRejectionSettings) (t n : ℕ) (z : Word) : ℕ :=
  max (s.wrapperCoefficient * (t+literalLength s n+z.length+1)^s.simulationDegree)
    (s.wrapperHeader.length+E (literalLength s n)+literalLength s n+t)

/-- The sum of two low-endian binary numbers, as a low-endian word of length
`x.length + y.length + 1`. -/
def binaryAdd (x y : Word) : Word :=
  (fixedBits (x.length+y.length+1) (wordValue x+wordValue y)).reverse

/-- The product of two low-endian binary numbers, as a low-endian word of length
`x.length + y.length + 1`. -/
def binaryMul (x y : Word) : Word :=
  (fixedBits (x.length+y.length+1) (wordValue x*wordValue y)).reverse

/-- Adds the two words of a framed pair (an encoded word followed by a word); the empty word
if the pair is malformed. -/
def binaryAddFramed (w : Word) : Word :=
  match parseWord w with | none => [] | some (x,y) => binaryAdd x y

/-- Multiplies the two words of a framed pair (an encoded word followed by a word); the
empty word if the pair is malformed. -/
def binaryMulFramed (w : Word) : Word :=
  match parseWord w with | none => [] | some (x,y) => binaryMul x y

/-- Drops from a word the number of leading bits given by its gamma-coded prefix; the empty
word if the prefix is malformed. -/
def binaryShiftFramed (w : Word) : Word :=
  match parseGamma w with | none => [] | some (s,x) => x.drop s

noncomputable section

/-- The binary logarithm of a real number. -/
def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- The dyadic number `2⁻ᵃ`. -/
def dyadic (a : ℕ) : ℝ := 1 / (2:ℝ)^a

/-- Smoothing of a probability `r` towards one half: `α + (1 - 2α) r`, which lies in
`[α, 1 - α]` when `0 ≤ r ≤ 1`. -/
def smooth (α r : ℝ) : ℝ := α + (1-2*α)*r

/-- The function `α ↦ (2α⁴ + 4α²) / (α (1 - α) ln 2)` of the smoothing parameter `α`. -/
def g (α : ℝ) : ℝ := (2*α^4+4*α^2)/(α*(1-α)*Real.log 2)

/-- A kernel assigns to each context word a real number, the probability of the next bit
being one. -/
abbrev Kernel := Word → ℝ

/-- The probability of the bit `b` when the bit one has probability `p`. -/
def bitProb (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- A kernel is valid if all its values are probabilities, lying in `[0, 1]`. -/
def ValidKernel (K : Kernel) : Prop := ∀ z, K z ∈ Set.Icc 0 1

/-- The probability that the kernel `K` generates the word `w` after the context `z`, the
product of the probabilities of its bits. -/
def wordProbability (K : Kernel) (z w : Word) : ℝ :=
  ∏ i : Fin w.length, bitProb (K (z ++ w.take i.val)) (w.get i)

/-- The support of the Bernoulli law with parameter `p` is contained in that with
parameter `q`: `p > 0` implies `q > 0` and `p < 1` implies `q < 1`. -/
def BernSupport (p q : ℝ) : Prop := (0 < p → 0 < q) ∧ (p < 1 → q < 1)

/-- The Kullback–Leibler divergence, in bits, of the Bernoulli law with parameter `p` from
that with parameter `q`, with real-division conventions at the boundary. -/
def binaryKLBits (p q : ℝ) : ℝ :=
  p*log2 (p/q) + (1-p)*log2 ((1-p)/(1-q))

/-- Every word of positive mass under the finite law `μ` has positive probability under
the kernel `K`. -/
def SupportDominates {N : ℕ} (μ : FiniteLaw N) (K : Kernel) : Prop :=
  ∀ x, 0 < μ.mass x → 0 < wordProbability K [] (List.ofFn x)

/-- The per-bit average, over the positions of a word drawn from `μ`, of the expected
Kullback–Leibler divergence (in bits) of the conditional next-bit law of `μ` from that of the
kernel `K`. -/
def avgKL {N : ℕ} (μ : FiniteLaw N) (K : Kernel) : ℝ :=
  (∑ i : Fin N, expectation μ fun x => binaryKLBits
    (nextOne μ ((List.ofFn x).take i.val)) (K ((List.ofFn x).take i.val))) / N

/-- The expected code length `-log₂` of the probability that the kernel `K` assigns to a
word drawn from `μ`. -/
def crossEntropy {N : ℕ} (μ : FiniteLaw N) (K : Kernel) : ℝ :=
  expectation μ (fun x => -log2 (wordProbability K [] (List.ofFn x)))

/-- The average, over positions of a word drawn from `μ`, of the probability that the kernel
`K` differs from the conditional next-bit probability of `μ` by more than `ε`. -/
def badProbability {N : ℕ} (μ : FiniteLaw N) (K : Kernel) (ε : ℝ) : ℝ := by
  classical
  exact (∑ i : Fin N, expectation μ fun x =>
    if ε < |K ((List.ofFn x).take i.val)-nextOne μ ((List.ofFn x).take i.val)| then 1 else 0) / N

/-- The average, over positions of a word drawn from `μ`, of the expected squared difference
between the kernel `K` and the conditional next-bit probability of `μ`. -/
def squareError {N : ℕ} (μ : FiniteLaw N) (K : Kernel) : ℝ :=
  (∑ i : Fin N, expectation μ fun x =>
    (K ((List.ofFn x).take i.val)-nextOne μ ((List.ofFn x).take i.val))^2) / N

/-- The history `h` lies in the startup region: the clock at the start of its block
(blocks of length `n`, clock exponent `c`) is below the literal time `s.literalTime n`. -/
def startup (s : HNRejectionSettings) (n c : ℕ) (h : Word) : Prop :=
  standardClock c (h.length/n*n) < s.literalTime n

/-- The fraction of the history lengths `0, …, N-1` that lie in the startup region. -/
def startupMass (s : HNRejectionSettings) (n c N : ℕ) : ℝ := by
  classical
  exact (∑ i : Fin N, if standardClock c (i.val/n*n) < s.literalTime n then (1:ℝ) else 0) / N

/-- The kernels `l` and `b` differ by at most `ρ` on every history outside the startup
region. -/
def OffStartupClose (s : HNRejectionSettings) (n c : ℕ) (l b : Kernel) (ρ : ℝ) : Prop :=
  ∀ h, ¬startup s n c h → |l h-b h| ≤ ρ

/-- The probability that the `t`-step output of the machine `U`, for a random program tape
and advice `z`, begins with the word `v`. -/
def prefixQ (U : MachineInterface) (t : ℕ) (z v : Word) : ℝ :=
  coinProbability t (fun r => (U.qEval t z r).take v.length = v)

/-- The probability that the `t`-step output of `U` on advice `z` is accepted for the prefix
`v`, i.e. extends `v` by a next bit. -/
def acceptedMass (U : MachineInterface) (t : ℕ) (z v : Word) : ℝ :=
  coinProbability t (fun r => (hnAcceptedBit v (U.qEval t z r)).isSome)

/-- Among the outputs of `U` that extend `v` by one bit, the conditional probability that
the bit is one; one half if there are none. -/
def survivorOne (U : MachineInterface) (t : ℕ) (z v : Word) : ℝ :=
  let a := prefixQ U t z (v++[false]) + prefixQ U t z (v++[true])
  if 0 < a then prefixQ U t z (v++[true])/a else 1/2

/-- The kernel of surviving outputs of `U`: the history is split into the advice formed by
its complete blocks of length `n` and the current block, and `survivorOne` is taken at the
standard clock of the block start. -/
def survivorKernel (U : MachineInterface) (n c : ℕ) (h : Word) : ℝ :=
  let j := h.length/n*n
  survivorOne U (standardClock c j) (h.take j) (h.drop j)

/-- The fraction of the elements of a finite type that satisfy `P`. -/
def uniformProbability {α : Type} [Fintype α] (P : α → Prop) : ℝ := by
  classical
  exact (∑ a, if P a then (1:ℝ) else 0) / Fintype.card α

/-- The bit produced by the rejection sampler from `R` independent trial tapes: the next bit
of the first accepted trial, and `false` if no trial is accepted. -/
def rejectionBit (U : MachineInterface) (t R : ℕ) (z v : Word)
    (coins : Fin R → Bits t) : Bool :=
  ((List.ofFn fun i => hnAcceptedBit v (U.qEval t z (coins i))).filterMap id).headD false

/-- The predictor `L` is `η`-accurate on the source family `X` for all large lengths: the
probability of a good event is at least `1 - η` from some `N₀ ≥ 1` on. -/
def PredictsAt {U : MachineInterface} (L : Predictor U) (X : SourceFamily) (η : ℝ) : Prop :=
  ∃ N₀, 1 ≤ N₀ ∧ ∀ N, N₀ ≤ N → 1-η ≤ goodEventProbability L (X N) η

/-- The least budget `k` for which `RKBudget U t w z k` holds, or zero if there is none. -/
def rkCost (U : MachineInterface) (t : ℕ) (w z : Word) : ℕ :=
  by
    classical
    exact if h : ∃ k, RKBudget U t w z k then Nat.find h else 0

/-- The additive description-length overhead, in bits, of the compressor built from the
predictor `L` at block size `n` and smoothing exponent `a`. -/
def overhead (s : HNRejectionSettings) {U : MachineInterface} (L : Predictor U) (n a : ℕ) : ℝ :=
  L.program.length + E L.program.length + s.decoderHeader.length +
    64*log2 ((n:ℝ)*2^a+2) + 67

/-- The explicit length threshold, depending on the predictor `L`, the exponent `a` and the
accuracy `δ`, beyond which the overhead is small in comparison with the length. -/
def overheadThreshold (s : HNRejectionSettings) {U : MachineInterface}
    (L : Predictor U) (a : ℕ) (δ : ℝ) : ℕ :=
  ⌈max 1 (max (8*(L.program.length+E L.program.length+s.decoderHeader.length+64*a+67:ℝ)/δ)
    ((1024/δ)^2))⌉₊

/-- The additive overhead, in bits, of the comparison with the literal description of a word
of length at most `n`. -/
def comparisonOverhead (s : HNRejectionSettings) (n : ℕ) : ℝ :=
  s.wrapperHeader.length + E (literalLength s n) + 1

/-- The literal header bound gives K_lit(n)≤3n+literalHeader+1. -/
def comparisonThreshold (s : HNRejectionSettings) (δ : ℝ) : ℕ :=
  ⌈max 1 (max (8*(s.wrapperHeader.length+2*log2 (s.literalHeader+5)+2:ℝ)/δ)
    ((32/δ)^2))⌉₊

end

/-- The next power of two, total at zero. -/
def nextPower (x : ℕ) : ℕ := if x ≤ 1 then 1 else 2^(Nat.log2 (x-1)+1)

/-- The numerical parameters of the coding scheme: the block size `ell`, the resolution `R`,
the number `G` of grid points, the number `M` of shifts, the sample accuracy `K` and the
sample count `S`. -/
structure CodingParams where
  /-- The block size `ℓ`, a power of two. -/
  ell : ℕ
  /-- The resolution `R`. -/
  R : ℕ
  /-- The number `G` of grid points of the rounding grid. -/
  G : ℕ
  /-- The number `M` of shifts of the rounding grid. -/
  M : ℕ
  /-- The accuracy `K` of the probability estimate; the tolerance is `1 / K`. -/
  K : ℕ
  /-- The number `S` of coins drawn for each probability estimate. -/
  S : ℕ
  deriving DecidableEq, Repr

/-- The coding parameters for block size `n` and smoothing exponent `a`: all are built from
powers of two. -/
def codingParams (n a : ℕ) : CodingParams :=
  let l := nextPower n
  let r := nextPower (max 16 (max (4*n) (4*2^a)))
  ⟨l,r,4*r^2,2*l*r,32*l*r^3,(32*l*r^3)^3⟩
noncomputable section

/-- The spacing `1 / (8 ℓ R³)` between consecutive shifts of the rounding grid. -/
def gridStep (p : CodingParams) : ℝ := 1 / (8*p.ell*p.R^3:ℝ)

/-- The sampling tolerance `1 / K`. -/
def tolerance (p : CodingParams) : ℝ := 1/(p.K:ℝ)

/-- The arithmetic relations between the coding parameters for block size `n` and smoothing
exponent `a`. -/
def ValidCodingParams (n a : ℕ) (p : CodingParams) : Prop :=
  n ≤ p.ell ∧ p.ell < 2*n ∧ 16 ≤ p.R ∧ 4*n ≤ p.R ∧ 4*2^a ≤ p.R ∧
  p.R ≤ 8*n*2^a ∧ p.M = 2*p.ell*p.R ∧ p.G = 4*p.R^2 ∧
  p.K = 32*p.ell*p.R^3 ∧ p.S = p.K^3 ∧
  (p.M:ℝ)*gridStep p = 1/(p.G:ℝ) ∧ 2*tolerance p = gridStep p/2

/-- The probability of the coin sequence `coins` of length `S` when each coin is one with
probability `θ`. -/
def bernoulliWeight (S : ℕ) (θ : ℝ) (coins : Bits S) : ℝ := ∏ i, bitProb θ (coins i)

/-- The fraction of ones in a coin sequence of length `S`. -/
def empiricalMean {S : ℕ} (coins : Bits S) : ℝ :=
  (∑ i, if coins i then (1:ℝ) else 0)/S

/-- The expected squared deviation of the empirical mean of `S` Bernoulli(`θ`) coins from
`θ`. -/
def empiricalVariance (S : ℕ) (θ : ℝ) : ℝ :=
  ∑ coins : Bits S, bernoulliWeight S θ coins * (empiricalMean coins-θ)^2

/-- The probability that the empirical mean of `S` Bernoulli(`θ`) coins deviates from `θ` by
more than `ξ`. -/
def empiricalBad (S : ℕ) (θ ξ : ℝ) : ℝ := by
  classical
  exact ∑ coins : Bits S, bernoulliWeight S θ coins * if ξ < |empiricalMean coins-θ| then 1 else 0

/-- The shift `s` of the rounding grid is good for `θ`: no grid point `(j + 1/2) / G` lies in
the tolerance interval around `θ`, shifted by `s` grid steps. -/
def GoodShiftAt (p : CodingParams) (θ : ℝ) (s : Fin p.M) : Prop :=
  ∀ j : Fin p.G, ¬ ((j.val+1/2:ℝ)/(p.G:ℝ) ∈ Set.Icc
    (max 0 (θ-tolerance p)+s.val*gridStep p)
    (min 1 (θ+tolerance p)+s.val*gridStep p))

/-- The set of shifts that are not good for `θ`. -/
def badShifts (p : CodingParams) (θ : ℝ) : Finset (Fin p.M) := by
  classical
  exact Finset.univ.filter (fun s => ¬GoodShiftAt p θ s)

/-- The index of the grid point to which `v`, shifted by `s` grid steps, is rounded; it is
clamped to the range `1, …, G - 1`. -/
def roundIndex (p : CodingParams) (s : ℕ) (v : ℝ) : ℕ :=
  max 1 (min (p.G-1) ⌈(p.G:ℝ)*(v+s*gridStep p)-1/2⌉₊)

/-- The rounded value of `v` under the shift `s`: the grid point `roundIndex p s v / G`. -/
def roundClamp (p : CodingParams) (s : ℕ) (v : ℝ) : ℝ := roundIndex p s v / (p.G:ℝ)

/-- The kernel of the predictor `L` smoothed with parameter `2⁻ᵃ`. -/
def smoothKernel {U : MachineInterface} (L : Predictor U) (a : ℕ) : Kernel :=
  fun z => smooth (dyadic a) (L.oneProbability z)

/-- The shift `s` is good at every position of the word `w` after the context `z`, for the
smoothed kernel of the predictor `L`. -/
def GoodShift {U : MachineInterface} (L : Predictor U) (n a : ℕ) (z w : Word)
    (s : Fin (codingParams n a).M) : Prop :=
  ∀ i : Fin w.length, GoodShiftAt (codingParams n a) (smoothKernel L a (z++w.take i.val)) s

end

/-- Integer interval: [lo/G^depth, (lo+width)/G^depth). -/
structure ArithmeticState where
  /-- The numerator of the left endpoint of the interval. -/
  lo : ℕ
  /-- The numerator of the length of the interval. -/
  width : ℕ
  /-- The exponent of the common denominator `G ^ depth`. -/
  depth : ℕ
  deriving DecidableEq, Repr

/-- One step of the integer arithmetic coder over a `G`-ary grid, where the bit one has
probability `q1 / G`: the interval is narrowed to the part belonging to `bit`. -/
def intervalStep (G q1 : ℕ) (bit : Bool) (st : ArithmeticState) : ArithmeticState :=
  if bit then ⟨st.lo*G+st.width*(G-q1), st.width*q1, st.depth+1⟩
  else ⟨st.lo*G, st.width*(G-q1), st.depth+1⟩

/-- The interval of the word `w` under the integer kernel `q`, obtained by narrowing the
unit interval bit by bit. -/
def arithmeticState (G : ℕ) (q : Word → ℕ) (w : Word) : ArithmeticState :=
  ((List.range w.length).foldl (fun st i =>
    intervalStep G (q (w.take i)) (w[i]?.getD false) st) ⟨0,1,0⟩)

/-- The number of payload bits: the least `k` below a bound with `2 G^depth ≤ width 2^k`,
or zero if there is none. -/
def payloadSize (G : ℕ) (st : ArithmeticState) : ℕ :=
  ((List.range (st.depth*(Nat.log2 G+1)+3)).find?
    (fun k => 2*G^st.depth ≤ st.width*2^k)).getD 0

/-- The payload: the midpoint of the interval, rounded down to a fraction with denominator
`2 ^ payloadSize`. -/
def payloadNumerator (G : ℕ) (st : ArithmeticState) : ℕ :=
  ((2*st.lo+st.width)*2^(payloadSize G st))/(2*G^st.depth)

/-- Decodes `m` further bits of the arithmetic code `num / den` from the interval `st`,
appending them to the word `w` decoded so far. -/
def arithmeticDecodeAux (G : ℕ) (q : Word → ℕ) (num den : ℕ) : ℕ → ArithmeticState → Word → Word
  | 0, _, w => w
  | m+1, st, w =>
    let j := q w
    let b : Bool := decide (¬ (num*G^(st.depth+1) < (st.lo*G+st.width*(G-j))*den))
    arithmeticDecodeAux G q num den m (intervalStep G j b st) (w++[b])

/-- Decodes `m` bits from the arithmetic code `num / den` under the integer kernel `q`. -/
def arithmeticDecode (G : ℕ) (q : Word → ℕ) (m num den : ℕ) : Word :=
  arithmeticDecodeAux G q num den m ⟨0,1,0⟩ []

/-- The total clock time of the predictor `L` over the contexts of lengths
`z.length, …, z.length + n`. -/
def sampleClock {U : MachineInterface} (L : Predictor U) (z : Word) (n : ℕ) : ℕ :=
  ∑ i : Fin (n+1), L.clock (z.length+i.val)

/-- The number of coins used by the coding scheme for a word of length at most `n` after the
context `z`. -/
def codingCoinCount {U : MachineInterface} (L : Predictor U) (n a : ℕ) (z : Word) : ℕ :=
  n*(codingParams n a).S*(a+sampleClock L z n)

/-- One sample of the smoothed predictor from a coin stream: if the first `a - 1` coins are
all zero, the next coin is the bit; otherwise the predictor `L` is run on the history `z` with
the remaining coins and its output bit is taken. -/
def sampleSmooth {U : MachineInterface} (L : Predictor U) (a : ℕ) (z : Word)
    (coins : ℕ → Bool) : Bool :=
  if (List.range (a-1)).all (fun i => !(coins i)) then coins (a-1)
  else (U.rEval (L.clock z.length) L.program z (fun i => coins (a+i.val))).getD [] |>.headD false

/-- The number of ones among the `S` samples of the smoothed predictor at the history `h`
in the given round, each drawn from its own disjoint segment of the coin stream. -/
def estimatorCount {U : MachineInterface} (L : Predictor U) (n a : ℕ) (z h : Word)
    (round : ℕ) (coins : ℕ → Bool) : ℕ :=
  ((List.range (codingParams n a).S).filter fun j =>
    sampleSmooth L a h
      (fun i => coins ((round*(codingParams n a).S+j)*(a+sampleClock L z n)+i))).length

/-- All denominators are powers of two. The quotient below is an integer right shift. -/
def roundedCountExact (p : CodingParams) (s count : ℕ) : ℕ :=
  max 1 (min (p.G-1) ⌈(p.G:ℚ)*((count:ℚ)/p.S + (s:ℚ)/(8*p.ell*p.R^3))-1/2⌉₊)

/-- The grid index that the coder uses as the probability of a one at the history `h`: the
rounded sample count shifted by `s`. -/
def estimateIndex {U : MachineInterface} (L : Predictor U) (n a s : ℕ) (z h : Word)
    (coins : ℕ → Bool) : ℕ :=
  roundedCountExact (codingParams n a) s (estimatorCount L n a z h (h.length-z.length) coins)

/-- The code of the word `w` after the context `z`: a literal code (tag `false`) if `w` is
empty or the payload would not be shorter than `w`, otherwise the arithmetic code (tag `true`)
with the parameters needed to decode it. -/
def encodeData {U : MachineInterface} (L : Predictor U) (n a s : ℕ) (z w : Word)
    (coins : ℕ → Bool) : Word :=
  let p := codingParams n a
  let st := arithmeticState p.G (fun v => estimateIndex L n a s z (z++v) coins) w
  let k := payloadSize p.G st
  if w = [] ∨ w.length < k then [false] ++ gamma w.length ++ w
  else [true] ++ gamma w.length ++ gamma n ++ gamma a ++ gamma s ++ gamma k ++
    fixedBits k (payloadNumerator p.G st)

/-- Parses a code word into its tag, its fields `m, n, a, s, k` and its payload, or `none`
if it is malformed. -/
def parseCode (code : Word) : Option (Bool × ℕ × ℕ × ℕ × ℕ × ℕ × Word) := do
  let tag ← code.head?
  let (m,c) ← parseGamma (code.drop 1)
  if !tag then
    if c.length = m then return (false,m,0,0,0,m,c) else none
  else
    let (n,c) ← parseGamma c
    let (a,c) ← parseGamma c
    let (s,c) ← parseGamma c
    let (k,c) ← parseGamma c
    if m ≤ n ∧ 2 ≤ a ∧ s < (codingParams n a).M ∧ k ≤ m ∧ c.length = k then
      return (true,m,n,a,s,k,c)
    else none

/-- The word that the decoder reconstructs from a code word, the context `z` and a coin
stream: the payload of a literal code, or the arithmetic decoding of the payload under the
estimated kernel. -/
def decoderOutput {U : MachineInterface} (L : Predictor U) (code z : Word)
    (coins : ℕ → Bool) : Option Word := do
  let (tag,m,n,a,s,k,payload) ← parseCode code
  if !tag then return payload
  else return (arithmeticDecode (codingParams n a).G
    (fun v => estimateIndex L n a s z (z++v) coins) m (bigValue payload) (2^k))

noncomputable section

/-- The coins of the encoder are accurate: at every position of `w`, the sample frequency is
within the tolerance of the smoothed kernel of `L`. -/
def AccurateEncoder {U : MachineInterface} (L : Predictor U) (n a : ℕ) (z w : Word)
    (coins : Bits (codingCoinCount L n a z)) : Prop :=
  ∀ i : Fin w.length,
    |(estimatorCount L n a z (z++w.take i.val) i.val (seedStream coins):ℝ)/(codingParams n a).S -
      smoothKernel L a (z++w.take i.val)| ≤ tolerance (codingParams n a)

/-- The probability, over the coins of the decoder, that decoding `code` after the context `z`
returns the word `w`. -/
def privateSuccess {U : MachineInterface} (L : Predictor U) (n a : ℕ) (code z w : Word) : ℝ :=
  coinProbability (codingCoinCount L n a z)
    (fun r => decoderOutput L code z (seedStream r) = some w)

/-- The code word has the shape produced by `encodeData`, either a literal code or an
arithmetic code, with parameters in range for block size `n` and exponent `a`. -/
def ConstructedCode (n a : ℕ) (code : Word) : Prop :=
  (∃ m w, m ≤ n ∧ w.length = m ∧ code = [false]++gamma m++w) ∨
  ∃ m s k payload, m ≤ n ∧ s < (codingParams n a).M ∧ k ≤ m ∧ payload.length = k ∧
    code = [true]++gamma m++gamma n++gamma a++gamma s++gamma k++payload

/-- The length of the metadata of an arithmetic code: the tag bit and the gamma codes of
`m, n, a, s, k`. -/
def metadata (m n a s k : ℕ) : ℕ := 1+E m+E n+E a+E s+E k

/-- The program of the decoder for the predictor `L` and the code word `code`: the decoder
header, the gamma-coded length of the program of `L`, that program, and the code. -/
def compiledDecoder (s : HNRejectionSettings) {U : MachineInterface}
    (L : Predictor U) (code : Word) : Word :=
  s.decoderHeader ++ gamma L.program.length ++ L.program ++ code

/-- Polynomial numeric resource certificate. It is a cost bound, never executable advice. -/
def DecoderRuntime {U : MachineInterface} (s : HNRejectionSettings) (L : Predictor U)
    (D e : ℕ) : Prop :=
  0 < D ∧ 1 ≤ e ∧ ∀ n a code z, 0 < n → 2 ≤ a → ConstructedCode n a code →
    codingCoinCount L n a z ≤ D*(z.length+n+2^a+2)^e ∧
    ∀ T, D*(z.length+n+2^a+2)^e ≤ T →
      (∀ r : Bits T, ∃ w, U.rEval T (compiledDecoder s L code) z r = some w) ∧
      ∀ w, programSuccess U T (compiledDecoder s L code) z w = privateSuccess L n a code z w

/-- Two-layer contract. Every field is operational or a numerical/cost specification.
There is no compression, prediction-accuracy, entropy or coding-length conclusion here. -/
structure HNMachineRealization (U : MachineInterface) (s : HNRejectionSettings) : Prop where
  operational : ∃ M : StreamMachine, U = streamInterface M
  literal_bounds : ∀ n, literalLength s n ≤ s.literalSlope*n+s.literalOffset ∧
    literalLength s n ≤ s.literalTime n
  degrees : 1 ≤ s.simulationDegree ∧ 0 < s.wrapperCoefficient
  persistence : ∀ t T d z (r : Bits t) (R : Bits T) w,
    t ≤ T → SeedExtends r R → U.rEval t d z r = some w → U.rEval T d z R = some w
  literals : ∀ n w, w.length ≤ n → ∃ p d : Word,
    p.length ≤ literalLength s n ∧ d.length ≤ literalLength s n ∧
    ∀ T, s.literalTime n ≤ T → ∀ z,
      (∀ r : Bits T, HasWordPrefix p r → U.qEval T z r = w) ∧
      (∀ r : Bits T, U.rEval T d z r = some w)
  compiler : ∀ M : StreamMachine, ∃ header : Word, ∃ B : ℕ, 0 < B ∧
    ∀ t d z w T (r : Bits t) (R : Bits T),
      B*(t+d.length+z.length+1)^s.simulationDegree ≤ T → SeedExtends r R →
      (streamInterface M).rEval t d z r = some w →
      U.rEval T (header++d) z R = some w
  guessing : ∀ t T d z w (r : Bits t) (R : Bits T),
    wrapperTime s t d z ≤ T →
    HasWordPrefix (s.wrapperHeader++gamma d.length++d++List.ofFn r) R →
    U.rEval t d z r = some w → U.qEval T z R = w
  rejection_ppt : ∀ n c k, 0 < n → ∃ L : Predictor U,
    PolynomialClock L.clock ∧ ∀ h,
      L.oneProbability h = hnRejectionOneProbability U s n c k h
  decoder_ppt : ∀ L : Predictor U, PolynomialClock L.clock → ∃ D e, DecoderRuntime s L D e
  budget_attainment : ∀ t w z k, RKBudget U t w z k →
    RKBudget U t w z (rkCost U t w z) ∧ rkCost U t w z ≤ k

end
end HiraharaNanashima
