/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderRegs

/-!
# The decoder specification and the machine's fragments

* the functions of the polynomial-time hypotheses of `rm_decoder_demand_machine`;
* `evalD`: the evaluator of the statement, with its sample (`dSample`) and round
  (`dRound`) as separate definitions;
* the fragments of the decoder register machine.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## The hypothesis functions -/

/-- Parses `w` as an encoded word followed by a remainder `rest`, and returns
`true :: pair x rest` for the parsed word `x`; the empty word if `w` is malformed. -/
def decParseFn (w : Word) : Word :=
  match parseWord w with
  | none => []
  | some (x, rest) => true :: Complexity.pair x rest

/-- Parses the code `v 0` with the padding bounds `|v 1|` and `|v 2|`: for a tagged code
returns the tag followed by the unary fields `m, n, a, s` and the payload (the empty word if
a bound is exceeded), for an untagged one `false` followed by the payload. -/
def decFrontFn (v : Fin 3 → Word) : Word :=
  match parseCodeWithPads (v 1).length (v 2).length (v 0) with
  | none => []
  | some (tag,m,n,a,s,_k,payload) =>
    if tag && (n > (v 1).length || 2^a > (v 2).length) then []
    else if tag then
      true :: Complexity.Cobham.encodeVec
        ![List.replicate m false,List.replicate n false,
          List.replicate a false,List.replicate s false,payload]
    else false :: payload

/-- The base `G` of the coding parameters for the lengths `|v 1|` and `|v 2|`, as a bit
string preceded by `true`, if the lengths satisfy the size conditions; otherwise `false`
followed by the bits of `2`. -/
def decBaseFn (v : Fin 4 → Word) : Word :=
  if 0 < (v 1).length ∧ 2 ≤ (v 2).length ∧
      (v 2).length ≤ Nat.log2 (v 3).length ∧ (v 0).length ≤ (v 1).length then
    true :: (codingParams (v 1).length (v 2).length).G.bits
  else false :: (2 : ℕ).bits

/-- A word of `S` copies of `false` after a leading `true`, where `S` is the number of
samples per round for the lengths `|v 0|` and `|v 1|`, if they satisfy the size conditions;
the empty word otherwise. -/
def decRulerFn (v : Fin 3 → Word) : Word :=
  if 0 < (v 0).length ∧ 2 ≤ (v 1).length ∧ (v 1).length ≤ Nat.log2 (v 2).length then
    true :: List.replicate (codingParams (v 0).length (v 1).length).S false
  else []

/-- The bits of the length of `v 0` plus one. -/
def decCountFn (v : Fin 1 → Word) : Word := ((v 0).length + 1).bits

/-- The bits of the rounded count `roundedCountExact` for the block size `|v 0|`, the
exponent `|v 1|`, the shift `|v 3|` and the number of true samples `wordValue (v 4)`, if the
size conditions hold; the bits of `1` otherwise. -/
def decRoundFn (v : Fin 5 → Word) : Word :=
  let n := (v 0).length
  let a := (v 1).length
  if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 2).length then
    (roundedCountExact (codingParams n a) (v 3).length (wordValue (v 4))).bits
  else (1 : ℕ).bits

/-- One step of the arithmetic decoder on the registers `G, j, payload, lo, width, scale,
output`: decodes the next bit by comparing the payload with the cut point, and returns the
extended output together with the new `lo`, `width` and `scale`, each encoded as a pair. -/
def decStepFn (v : Fin 7 → Word) : Word :=
  let G := wordValue (v 0)
  let j := wordValue (v 1)
  let lo := wordValue (v 3)
  let width := wordValue (v 4)
  let scale := wordValue (v 5) * G
  let cut := lo * G + width * (G-j)
  let bit := decide (¬ (bigValue (v 2) * scale < cut * 2^(v 2).length))
  Complexity.pair (v 6 ++ [bit])
    (Complexity.pair (if bit then cut.bits else (lo * G).bits)
      (Complexity.pair (if bit then (width * j).bits else (width * (G-j)).bits)
        scale.bits))

/-! ## The evaluator -/

/-- One sample of the specification. -/
noncomputable def dSample (V : StreamMachine) (program z : Word) (coins : ℕ → Bool) (a : ℕ)
    (v : Word) (cursor : ℕ) : Bool × ℕ :=
  if (List.range (a-1)).all (fun i => !(coins (cursor+i))) then
    (coins (cursor+(a-1)), cursor+a)
  else
    let inputs : StreamInputs :=
      ⟨fun i => program[i]?, z++v, fun i => coins (cursor+a+i)⟩
    letI : Decidable (∃ t : ℕ,
      (streamRun V inputs t (initialCfg V false)).stopped = true) :=
      Classical.propDecidable _
    if h : ∃ t : ℕ,
        (streamRun V inputs t (initialCfg V false)).stopped = true then
      let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
      (cfg.output.headD false, cursor+a+cfg.coinCursor)
    else (false, cursor+a)

/-- One draw: count a true sample and advance the cursor. -/
noncomputable def dDraw (V : StreamMachine) (program z : Word) (coins : ℕ → Bool) (a : ℕ)
    (v : Word) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let draw := dSample V program z coins a v acc.2
  (acc.1 + (if draw.1 then 1 else 0), draw.2)

/-- One round of decoding. -/
noncomputable def dRound (V : StreamMachine) (program z : Word) (coins : ℕ → Bool)
    (n a s k : ℕ) (payload : Word) (st : ArithmeticState × Word × ℕ) :
    ArithmeticState × Word × ℕ :=
  let p := codingParams n a
  let draws := (List.range p.S).foldl (fun acc _ => dDraw V program z coins a st.2.1 acc)
    (0, st.2.2)
  let j := roundedCountExact p s draws.1
  let bit := decide (¬ (bigValue payload*p.G^(st.1.depth+1) <
    (st.1.lo*p.G+st.1.width*(p.G-j))*2^k))
  (intervalStep p.G j bit st.1, st.2.1++[bit], draws.2)

/-- The evaluator of the statement. -/
noncomputable def evalD (V : StreamMachine) : Word → Word → Word → (ℕ → Bool) → Word :=
  fun program code z coins =>
    match parseCode code with
    | none => []
    | some (tag,m,n,a,s,k,payload) =>
      if !tag then payload else
      let p := codingParams n a
      let sample : Word → ℕ → Bool × ℕ := fun v cursor =>
        if (List.range (a-1)).all (fun i => !(coins (cursor+i))) then
          (coins (cursor+(a-1)), cursor+a)
        else
          let inputs : StreamInputs :=
            ⟨fun i => program[i]?, z++v, fun i => coins (cursor+a+i)⟩
          letI : Decidable (∃ t : ℕ,
            (streamRun V inputs t (initialCfg V false)).stopped = true) :=
            Classical.propDecidable _
          if h : ∃ t : ℕ,
              (streamRun V inputs t (initialCfg V false)).stopped = true then
            let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
            (cfg.output.headD false, cursor+a+cfg.coinCursor)
          else (false, cursor+a)
      ((List.range m).foldl
        (fun (st : ArithmeticState × Word × ℕ) _ =>
          let draws := (List.range p.S).foldl
            (fun (acc : ℕ × ℕ) _ =>
              let draw := sample st.2.1 acc.2
              (acc.1 + (if draw.1 then 1 else 0), draw.2))
            (0, st.2.2)
          let j := roundedCountExact p s draws.1
          let bit := decide (¬ (bigValue payload*p.G^(st.1.depth+1) <
            (st.1.lo*p.G+st.1.width*(p.G-j))*2^k))
          (intervalStep p.G j bit st.1, st.2.1++[bit], draws.2))
        (⟨0,1,0⟩, [], 0)).2.1

/-- A code that parses as untagged (literal) evaluates to its payload. -/
theorem evalD_lit (V : StreamMachine) (program code z : Word) (coins : ℕ → Bool) (m : ℕ)
    (w : Word) (h : parseCode code = some (false, m, 0, 0, 0, m, w)) :
    evalD V program code z coins = w := by
  unfold evalD
  rw [h]
  rfl

/-- A code that parses as tagged evaluates to the output of `m` rounds of decoding
(`dRound`) started from the initial interval, the empty output and the cursor `0`. -/
theorem evalD_tag (V : StreamMachine) (program code z : Word) (coins : ℕ → Bool)
    (m n a s k : ℕ) (payload : Word) (h : parseCode code = some (true, m, n, a, s, k, payload)) :
    evalD V program code z coins =
      ((List.range m).foldl (fun st _ => dRound V program z coins n a s k payload st)
        (⟨0,1,0⟩, [], 0)).2.1 := by
  unfold evalD
  rw [h]
  rfl

/-! ## Counting true coins -/

/-- The number of true coins among `coins q, …, coins (q + i - 1)`. -/
def nTrue (coins : ℕ → Bool) (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => nTrue coins q i + (if coins (q + i) then 1 else 0)

/-- Among `i` coins at most `i` are true. -/
theorem nTrue_le (coins : ℕ → Bool) (q i : ℕ) : nTrue coins q i ≤ i := by
  induction i with
  | zero => simp [nTrue]
  | succ i ih => simp only [nTrue]; split <;> omega

/-- No coin among `coins q, …, coins (q + i - 1)` is true iff all of them are false. -/
theorem nTrue_eq_zero_iff (coins : ℕ → Bool) (q i : ℕ) :
    nTrue coins q i = 0 ↔ (List.range i).all (fun j => !coins (q + j)) = true := by
  induction i with
  | zero => simp [nTrue]
  | succ i ih =>
    simp only [nTrue, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true]
    rw [← ih]
    cases coins (q + i) <;> simp

/-! ## The arithmetic state -/

/-- A step of the arithmetic coder keeps the interval inside the unit interval:
`lo + width ≤ G ^ depth` is preserved. -/
theorem intervalStep_inv (G j : ℕ) (bit : Bool) (st : ArithmeticState) (hj : j ≤ G)
    (h : st.lo + st.width ≤ G ^ st.depth) :
    (intervalStep G j bit st).lo + (intervalStep G j bit st).width ≤
      G ^ (intervalStep G j bit st).depth := by
  have hw : st.width * (G - j) + st.width * j = st.width * G := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  have hG : (st.lo + st.width) * G ≤ G ^ st.depth * G := Nat.mul_le_mul_right _ h
  cases bit
  · simp only [intervalStep, Bool.false_eq_true, ↓reduceIte, pow_succ]
    have : st.width * (G - j) ≤ st.width * G := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  · simp only [intervalStep, ↓reduceIte, pow_succ]
    nlinarith

/-- A step of the arithmetic coder increases the depth by one. -/
theorem intervalStep_depth (G j : ℕ) (bit : Bool) (st : ArithmeticState) :
    (intervalStep G j bit st).depth = st.depth + 1 := by
  cases bit <;> rfl

/-! ## The fragments -/

/-- The simulator layout: program 25, advice 26, output 27, fuel 20, tapes from 29. -/
def decLay (W : ℕ) : SimLayout := ⟨25, 26, 27, 20, 29, 29 + W⟩

/-- Real coins, raw program stream, unbounded. -/
def decMode : SimMode := ⟨false, true, false⟩

/-- Read one coin; record a true coin in register 21. -/
def Frag.coinStep : Frag := Frag.ifCoin Frag.empty (Frag.push 21 true)

/-- Read the last coin of a sample and count it if true. -/
def Frag.lastCoin : Frag := Frag.ifCoin Frag.empty (Frag.push 22 true)

/-- Count the first emitted bit (register 28 holds the output) and clear register 28. -/
def Frag.headBit : Frag := Frag.ifPop 28 Frag.empty Frag.empty (Frag.push 22 true) ;; Frag.clear 28

/-- Clear the simulator registers. -/
def Frag.simClean (W : ℕ) : Frag := Frag.clear 25 ;; Frag.clear 26 ;; Frag.clearRange 29 (2 * W)

/-- Prepare the simulator, run it, count its first output bit, clean up. -/
def Frag.simPart (V : StreamMachine) : Frag :=
  Frag.clear 21 ;; Frag.ifCoin Frag.empty Frag.empty ;; Frag.copy 17 26 28 ;; Frag.copy 1 26 28 ;;
    Frag.copy 2 25 28 ;;
    Frag.sim V (decLay V.workTapes) decMode (if false then V.qStart else V.rStart) ;;
    Frag.moveRev 27 28 ;; Frag.headBit ;; Frag.simClean V.workTapes

/-- One sample. -/
def Frag.sample (V : StreamMachine) : Frag :=
  Frag.copy 13 20 28 ;; Frag.forPop 20 Frag.coinStep Frag.empty ;;
    Frag.ifPop 21 Frag.lastCoin Frag.empty (Frag.simPart V)

end RM
end HiraharaNanashima
