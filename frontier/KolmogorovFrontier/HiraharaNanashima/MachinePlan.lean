/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Definitions

/-!
# Machine plan for the Hirahara–Nanashima construction

Faithful stream encodings, the compiled-input interface, the padded decoder driver and the
specifications of the source decoder and rejection observer.
-/

@[expose] public section

namespace HiraharaNanashima

/-- Boundary representation with recovery and observable correspondence.
Validity includes initial source configurations and is closed under source steps.
Physical internal states are only compared at simulation boundaries. -/
structure FaithfulStreamEncoding (V M : StreamMachine) where
  /-- The word that the compiled program starts with, before the source program. -/
  header : Word
  /-- The configuration of `V` that represents a valid configuration of `M`. -/
  encode : StreamCfg → StreamCfg
  /-- The partial inverse of `encode`: the source configuration represented by a
  configuration of `V`, if any. -/
  recover : StreamCfg → Option StreamCfg
  /-- The source configurations that the encoding represents. -/
  valid : StreamCfg → Prop
  initial_valid : ∀ mode, valid (initialCfg M mode)
  step_valid : ∀ s c, valid c → valid (stepFrozen M s c)
  recovery : ∀ c, valid c → recover (encode c) = some c
  program_cursor : ∀ c, valid c → (encode c).programCursor = header.length+c.programCursor
  advice_cursor : ∀ c, valid c → (encode c).adviceCursor = c.adviceCursor
  coin_cursor : ∀ c, valid c → (encode c).coinCursor = c.coinCursor
  output_eq : ∀ c, valid c → (encode c).output = c.output
  halt_eq : ∀ c, valid c → (encode c).stopped = c.stopped

/-- The inputs seen by a compiled client: the program tape is the compiler header followed by
the original program tape, while advice and coins are unchanged. -/
def compiledInputs (header : Word) (s : StreamInputs) : StreamInputs :=
  ⟨fun i => if i < header.length then header[i]? else s.program (i-header.length),
    s.advice, s.coins⟩

/-- The size of a configuration: the length of its encoding plus one. -/
def cfgSize (c : StreamCfg) : ℕ := (encodeCfg c).length+1

/-- A faithful initialized compiler specification, including both entry modes. -/
def StreamInterpreterReady (V : StreamMachine) (u : ℕ) : Prop :=
  ∀ M, ∃ F : FaithfulStreamEncoding V M, ∃ B C : ℕ,
    0 < B ∧ 0 < C ∧
    (∀ s c, F.valid c → ∃ steps : ℕ,
      (c.stopped = false → 0 < steps) ∧ steps ≤ B*(cfgSize c)^2 ∧
      streamRun V (compiledInputs F.header s) steps (F.encode c) = F.encode (stepFrozen M s c)) ∧
    (∀ s t c, F.valid c → ∃ steps : ℕ, steps ≤ B*(t+cfgSize c)^u ∧
      streamRun V (compiledInputs F.header s) steps (F.encode c) = F.encode (streamRun M s t c)) ∧
    (∀ s mode, ∃ steps : ℕ, steps ≤ C*(cfgSize (initialCfg M mode))^u ∧
      streamRun V (compiledInputs F.header s) steps (initialCfg V mode) =
        F.encode (initialCfg M mode))

/-- The input word of the padded decoder driver: the self-delimiting encodings of the program,
the code, the advice and the coins, followed by the self-delimiting encodings of the all-zero
pads of lengths `n`, `power` and `sampleBound`. -/
def decoderPaddedInput (program code advice coins : Word) (n power sampleBound : ℕ) : Word :=
  encodeWord program ++ encodeWord code ++ encodeWord advice ++ encodeWord coins ++
    encodeWord (List.replicate n false) ++ encodeWord (List.replicate power false) ++
    encodeWord (List.replicate sampleBound false)

/-- Parses a padded decoder input into its program, code, advice and coins together with the
lengths of the three pads; it fails unless the word is consumed exactly. -/
def paddedFields (w : Word) : Option (Word × Word × Word × Word × ℕ × ℕ × ℕ) := do
  let (program,w) ← parseWord w
  let (code,w) ← parseWord w
  let (advice,w) ← parseWord w
  let (coins,w) ← parseWord w
  let (n,w) ← parseWord w
  let (power,w) ← parseWord w
  let (bound,w) ← parseWord w
  if w = [] then return (program,code,advice,coins,n.length,power.length,bound.length) else none

/-- Re-encodes a padded decoder input in compact form, writing the three pad lengths in Elias
gamma code; the empty word if the input is malformed. -/
def paddedParser (w : Word) : Word :=
  match paddedFields w with
  | none => []
  | some (program,code,advice,coins,n,power,bound) =>
    encodeWord program ++ encodeWord code ++ encodeWord advice ++ encodeWord coins ++
      gamma n ++ gamma power ++ gamma bound

/-- The smoothed bit of the predictor with program `program` on input `z`, using coins from
the stream `coins`: the first `a - 1` coins all zero select the next coin, otherwise the first
output bit of the program run with resource bound `bound` (default `false`). -/
def numericSmooth (V : StreamMachine) (program : Word) (a bound : ℕ) (z : Word)
    (coins : ℕ → Bool) : Bool :=
  if (List.range (a-1)).all (fun i => !(coins i)) then coins (a-1)
  else ((streamInterface V).rEval bound program z (fun i => coins (a+i.val))).getD [] |>.headD false

/-- The decoder with all numeric resources given explicitly: it parses the code, returns the
payload of an uncompressed code, and otherwise arithmetic-decodes the payload against the
rounded sample counts obtained from `numericSmooth`. -/
def numericDecoder (V : StreamMachine) (program code z : Word) (bound : ℕ)
    (coins : ℕ → Bool) : Option Word := do
  let (tag,m,n,a,s,k,payload) ← parseCode code
  if !tag then return payload
  else
    let p := codingParams n a
    let q := fun v => roundedCountExact p s
      ((List.range p.S).filter fun j => numericSmooth V program a bound (z++v)
        (fun i => coins ((v.length*p.S+j)*(a+bound)+i))).length
    return arithmeticDecode p.G q m (bigValue payload) (2^k)

/-- Validate numeric resources before constructing a coding parameter or loop. -/
def parseCodeWithPads (nBound powerBound : ℕ) (code : Word) :
    Option (Bool × ℕ × ℕ × ℕ × ℕ × ℕ × Word) := do
  let tag ← code.head?
  let (m,c) ← parseGamma (code.drop 1)
  if !tag then
    if c.length = m then return (false,m,0,0,0,m,c) else none
  else
    let (n,c) ← parseGamma c
    let (a,c) ← parseGamma c
    let (s,c) ← parseGamma c
    let (k,c) ← parseGamma c
    if 0 < n ∧ n ≤ nBound ∧ 2 ≤ a ∧ a ≤ Nat.log2 powerBound then
      if m ≤ n ∧ s < (codingParams n a).M ∧ k ≤ m ∧ c.length = k then
        return (true,m,n,a,s,k,c)
      else none
    else none

/-- The padded decoder driver: parses the padded input, rejects codes whose numeric parameters
exceed the pads, and otherwise runs `numericDecoder` with the given coins (empty output on
any failure). -/
def decoderPaddedDriver (V : StreamMachine) (w : Word) : Word :=
  match paddedFields w with
  | none => []
  | some (program,code,z,coins,n,power,bound) =>
    match parseCodeWithPads n power code with
    | none => []
    | some (tag,_,n',a,_,_,_) =>
      if tag && (n' > n || 2^a > power) then []
      else (numericDecoder V program code z bound
        (fun i => coins[i]?.getD false)).getD []

noncomputable section

/-- One function, with all parameters and numeric resources encoded in its input. -/
def decoderPaddedSpec (V : StreamMachine) (f : Word → Word) : Prop :=
  ∀ (L : Predictor (streamInterface V)) n a code z (r : Bits (codingCoinCount L n a z)),
    0 < n → 2 ≤ a → ConstructedCode n a code →
    f (decoderPaddedInput L.program code z (List.ofFn r) n (2^a) (sampleClock L z n)) =
      (decoderOutput L code z (seedStream r)).getD []

/-- Runtime and coin law of the one uncompiled stream client, before any universal
header is chosen. Program input is exactly gamma(|L|)++L++code. -/
def SourceDecoderRuntime (V decoder : StreamMachine) (L : Predictor (streamInterface V))
    (D e : ℕ) : Prop :=
  0 < D ∧ 1 ≤ e ∧ ∀ n a code z, 0 < n → 2 ≤ a → ConstructedCode n a code →
    codingCoinCount L n a z ≤ D*(z.length+n+2^a+2)^e ∧
    ∀ T, D*(z.length+n+2^a+2)^e ≤ T →
      (∀ r : Bits T, ∃ w, (streamInterface decoder).rEval T
        (gamma L.program.length++L.program++code) z r = some w) ∧
      ∀ w, programSuccess (streamInterface decoder) T
        (gamma L.program.length++L.program++code) z w = privateSuccess L n a code z w

/-- The particular source decoder uses this fixed compiler header. -/
def DecoderHeaderCorrect (V decoder : StreamMachine) (s : HNRejectionSettings) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∀ t payload z w T (r : Bits t) (R : Bits T),
    B*(t+payload.length+z.length+1)^s.simulationDegree ≤ T → SeedExtends r R →
    (streamInterface decoder).rEval t payload z r = some w →
    (streamInterface V).rEval T (s.decoderHeader++payload) z R = some w

/-- Exact source observer finite semantics, including nonhalting virtual runs. -/
def SourceRejectionReady (V observer : StreamMachine) : Prop :=
  ∀ s : HNRejectionSettings, ∀ n c k, 0 < n →
    ∃ program : Word, ∃ clock : ℕ → ℕ, PolynomialClock clock ∧
      (∀ h (r : Bits (clock h.length)), ∃ b : Bool,
        (streamInterface observer).rEval (clock h.length) program h r = some [b]) ∧
      ∀ h, programSuccess (streamInterface observer) (clock h.length) program h [true] =
        hnRejectionOneProbability (streamInterface V) s n c k h

end
end HiraharaNanashima
