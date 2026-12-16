/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import KolmogorovFrontier.Shared.SublinearTwoFrames

/-!
# Random-access and oracle machine descriptions

A random-access description extends a clocked multi-tape description by write-only query buffers
over three channels: a random-access description word, a random-access condition word, and a
language oracle. A query on the description or condition channel reads the bit at the address
written in binary in the buffer; a query on the oracle channel asks for membership of the buffer.

## Main definitions

* `Turing.MultiTapeTM.Universal.RADesc`: random-access and oracle descriptions.
* `Turing.MultiTapeTM.Universal.RADesc.step`, `Turing.MultiTapeTM.Universal.RADesc.runFor`: one
  step and clocked runs.
* `Turing.MultiTapeTM.Universal.eRADesc`, `Turing.MultiTapeTM.Universal.decodeRADesc`: the
  encoding of descriptions and its total decoder.
* `Turing.MultiTapeTM.Universal.raPlainPrefix`: a constant prefix turning a plain description into
  a random-access description without queries.

## Main results

* `Turing.MultiTapeTM.Universal.RADesc.runFor_congr_take`: a `t`-step run reads only the first `t`
  symbols of its sequential input.
* `Turing.MultiTapeTM.Universal.decodeRADesc_eRADesc`: decoding inverts the encoding.
* `Turing.MultiTapeTM.Universal.decodeRADesc_raPlainPrefix_append`: plain descriptions.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

/-- The three query channels: the random-access description word, the random-access condition
word, and the language oracle. -/
inductive RAChannel where
  | desc | cond | lang
  deriving DecidableEq, Repr, Fintype

/-- Query instructions: append a bit to the buffer of a channel and go to a state, or submit the
buffer of a channel and branch on the answer `false`, `true`, or blank. -/
inductive RAInstr where
  | push (ch : RAChannel) (bit : Bool) (next : ℕ)
  | submit (ch : RAChannel) (onFalse onTrue onBlank : ℕ)
  deriving DecidableEq, Repr

/-- A random-access description: two flags enabling the oracle and the condition channels, a table
of query instructions keyed like ordinary transitions, and an ordinary description. -/
structure RADesc where
  useOracle : Bool
  useCond : Bool
  extra : List (Key × RAInstr)
  base : Desc

/-- Configurations of random-access descriptions: an ordinary configuration, the three query
buffers, and the output written so far. -/
structure RAConfig where
  ordinary : SCfg
  buffers : RAChannel → List Bool
  output : List ℕ

/-- The initial configuration: the initial configuration of the base description, empty buffers
and empty output. -/
def RADesc.init (D : RADesc) : RAConfig where
  ordinary := Universal.init D.base
  buffers := fun _ => []
  output := []

/-- One step of a random-access description with description word `d`, condition word `y`,
oracle `A`, and sequential input `x`. A query instruction matching the current key either appends
a bit to a buffer or submits it and branches on the answer; otherwise the base description makes
an ordinary step and its emitted symbol is appended to the output. Halted configurations are
fixed. -/
noncomputable def RADesc.step (D : RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) (c : RAConfig) : RAConfig := by
  classical
  exact match c.ordinary.state with
  | none => c
  | some q =>
    let k := c.ordinary.key x q
    match D.extra.find? (·.1 = k) with
    | some (_, .push ch b next) =>
      { c with
        ordinary := { c.ordinary with state := some next }
        buffers := Function.update c.buffers ch (c.buffers ch ++ [b]) }
    | some (_, .submit ch onF onT onB) =>
      let w := c.buffers ch
      let ans : Option Bool := match ch with
        | .desc => d[w.foldr Nat.bit 0]?
        | .cond => if D.useCond then y[w.foldr Nat.bit 0]? else none
        | .lang => some (if D.useOracle then decide (w ∈ A) else false)
      let next := match ans with
        | some false => onF
        | some true  => onT
        | none       => onB
      { c with
        ordinary := { c.ordinary with state := some next }
        buffers := Function.update c.buffers ch [] }
    | none =>
      let (cfg', o) := Universal.step D.base x c.ordinary
      { c with ordinary := cfg', output := c.output ++ o.toList }

/-- The configuration of a random-access description after `t` steps. -/
noncomputable def RADesc.runFor (D : RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) (t : ℕ) : RAConfig :=
  (D.step d y A x)^[t] D.init

/-- Halted configurations are fixed points of a step. -/
theorem RADesc.step_of_state_eq_none (D : RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) {c : RAConfig} (h : c.ordinary.state = none) :
    D.step d y A x c = c := by
  simp [RADesc.step, h]

/-- Once a run has halted, running longer does not change the configuration. -/
theorem RADesc.runFor_mono_halted (D : RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) {t₁ t₂ : ℕ} (h : (D.runFor d y A x t₁).ordinary.state = none)
    (ht : t₁ ≤ t₂) :
    D.runFor d y A x t₂ = D.runFor d y A x t₁ := by
  let f := D.step d y A x
  have hfixed : f (f^[t₁] (D.init)) = f^[t₁] (D.init) := by
    change D.step d y A x (D.runFor d y A x t₁) = D.runFor d y A x t₁
    exact RADesc.step_of_state_eq_none D d y A x h
  change f^[t₂] (D.init) = f^[t₁] (D.init)
  have htime : t₂ = (t₂ - t₁) + t₁ := by omega
  rw [htime, Function.iterate_add_apply, Function.iterate_fixed hfixed]

/-- A random-access description without query instructions and with both flags off runs exactly
as its base description, with the same output. -/
theorem RADesc.runFor_of_extra_nil (b : Desc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) (t : ℕ) :
    (((⟨false, false, [], b⟩ : RADesc).runFor d y A x t).ordinary,
      ((⟨false, false, [], b⟩ : RADesc).runFor d y A x t).output) =
      (stepOut b x)^[t] (Universal.init b, []) := by
  let D : RADesc := ⟨false, false, [], b⟩
  have hstep (c : RAConfig) :
      ((D.step d y A x c).ordinary, (D.step d y A x c).output) =
        stepOut b x (c.ordinary, c.output) := by
    cases hs : c.ordinary.state with
    | none =>
        simp [RADesc.step, Universal.stepOut, Universal.step, hs]
    | some q =>
        simp [RADesc.step, Universal.stepOut, Universal.step, D, hs]
  have hrun (n : ℕ) :
      (((D.step d y A x)^[n] D.init).ordinary,
        ((D.step d y A x)^[n] D.init).output) =
        (stepOut b x)^[n] (Universal.init b, []) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [Function.iterate_succ_apply']
        rw [hstep]
        rw [ih]
  simpa [RADesc.runFor, RADesc.init, D] using hrun t

/-- A description with the oracle flag off does not depend on the oracle. -/
theorem RADesc.runFor_useOracle_false {D : RADesc} (h : D.useOracle = false)
    (d y : List Bool) (A : Set (List Bool)) (x : List ℕ) (t : ℕ) :
    D.runFor d y A x t = D.runFor d y ∅ x t := by
  have hstep : D.step d y A x = D.step d y ∅ x := by
    funext c
    simp [RADesc.step, h]
  simpa only [RADesc.runFor] using
    congrArg (fun f : RAConfig → RAConfig => f^[t] D.init) hstep

/-- A description with the condition flag off does not depend on the condition word. -/
theorem RADesc.runFor_useCond_false {D : RADesc} (h : D.useCond = false)
    (d y : List Bool) (A : Set (List Bool)) (x : List ℕ) (t : ℕ) :
    D.runFor d y A x t = D.runFor d [] A x t := by
  classical
  have hstep : D.step d y A x = D.step d [] A x := by
    funext c
    simp [RADesc.step, h]
  simpa only [RADesc.runFor] using
    congrArg (fun f : RAConfig → RAConfig => f^[t] D.init) hstep

private lemma runFor_congr_take_inputSymbol (x : List ℕ) {p t : ℕ} (hp : p ≤ t) :
    inputSymbol x p = inputSymbol (x.take t) p := by
  by_cases hzero : p = 0
  · simp [inputSymbol, hzero]
  · have hidx : p - 1 < t := by omega
    simp only [inputSymbol, ite_eq_right hzero, List.head?_drop]
    exact (List.getElem?_take_of_lt hidx).symm

private lemma runFor_congr_take_moveInput (p : ℕ) (a : Option ℕ) (m : SignType) :
    moveInput p a m ≤ p + 1 := by
  cases m with
  | zero => simp [moveInput]
  | neg => simp [moveInput]; omega
  | pos => simp only [moveInput]; split_ifs <;> omega

private lemma runFor_congr_take_step_inputPos (b : Desc) (x : List ℕ) (c : SCfg) :
    (step b x c).1.inputPos ≤ c.inputPos + 1 := by
  rw [step_eq_stepWith]
  cases hs : c.state with
  | none => simp [stepWith, hs]
  | some q =>
    simp only [stepWith, hs]
    split <;> simp [runFor_congr_take_moveInput]

private lemma runFor_congr_take_RADesc_step_inputPos (D : RADesc)
    (d y : List Bool) (A : Set (List Bool)) (x : List ℕ) (c : RAConfig) :
    (D.step d y A x c).ordinary.inputPos ≤ c.ordinary.inputPos + 1 := by
  classical
  cases hs : c.ordinary.state with
  | none => simp [RADesc.step, hs]
  | some q =>
    simp only [RADesc.step, hs]
    split <;> simp [runFor_congr_take_step_inputPos]

private lemma runFor_congr_take_RADesc_step_congr (D : RADesc)
    (d y : List Bool) (A : Set (List Bool)) (x : List ℕ) (t : ℕ) (c : RAConfig)
    (hp : c.ordinary.inputPos ≤ t) :
    D.step d y A x c = D.step d y A (x.take t) c := by
  classical
  have hsym := runFor_congr_take_inputSymbol x hp
  cases hs : c.ordinary.state with
  | none => simp [RADesc.step, hs]
  | some q =>
    simp only [RADesc.step, hs, SCfg.key, hsym, step_eq_stepWith]
    rfl

private theorem runFor_congr_take_iterate_inv (D : RADesc)
    (d y : List Bool) (A : Set (List Bool)) (x : List ℕ) (t k : ℕ) :
    k ≤ t →
      (D.step d y A x)^[k] D.init = (D.step d y A (x.take t))^[k] D.init ∧
        ((D.step d y A x)^[k] D.init).ordinary.inputPos ≤ k + 1 := by
  induction k with
  | zero =>
      intro _
      simp [RADesc.init, Universal.init]
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      constructor
      · have hstep :
            D.step d y A x ((D.step d y A x)^[k] D.init) =
              D.step d y A (x.take t) ((D.step d y A (x.take t))^[k] D.init) := by
          rw [← hprev.1]
          exact runFor_congr_take_RADesc_step_congr D d y A x t _ (by omega)
        calc
          (D.step d y A x)^[k + 1] D.init =
              D.step d y A x ((D.step d y A x)^[k] D.init) :=
            Function.iterate_succ_apply' _ _ _
          _ = D.step d y A (x.take t) ((D.step d y A (x.take t))^[k] D.init) := hstep
          _ = (D.step d y A (x.take t))^[k + 1] D.init :=
            (Function.iterate_succ_apply' _ _ _).symm
      · have hpos := runFor_congr_take_RADesc_step_inputPos D d y A x
            ((D.step d y A x)^[k] D.init)
        have hle : ((D.step d y A x)^[k] D.init).ordinary.inputPos + 1 ≤ k + 1 + 1 := by
          omega
        simpa only [Function.iterate_succ_apply'] using hpos.trans hle

/-- A `t`-step run of a random-access description depends only on the first `t` symbols of its
sequential input. -/
theorem RADesc.runFor_congr_take
    (D : Turing.MultiTapeTM.Universal.RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) (t : ℕ) :
    D.runFor d y A x t = D.runFor d y A (x.take t) t := by
  simpa [RADesc.runFor] using
    (runFor_congr_take_iterate_inv D d y A x t t (Nat.le_refl t)).1

/-- The encoding of channels as a three-way sum of units. -/
def eRAChannel : RAChannel ↪ List Bool :=
  (Equiv.toEmbedding
    { toFun := fun
        | .desc => Sum.inl () | .cond => Sum.inr (Sum.inl ()) | .lang => Sum.inr (Sum.inr ())
      invFun := fun
        | Sum.inl () => .desc | Sum.inr (Sum.inl ()) => .cond | Sum.inr (Sum.inr ()) => .lang
      left_inv := by intro c; cases c <;> rfl
      right_inv := by intro s; rcases s with (_ | _ | _) <;> rfl }).trans
    (Turing.MultiTapeTM.encSum Turing.MultiTapeTM.encUnit
      (Turing.MultiTapeTM.encSum Turing.MultiTapeTM.encUnit Turing.MultiTapeTM.encUnit))

/-- Query instructions as a sum of tuples. -/
def RAInstr.toSum : RAInstr → (RAChannel × Bool × ℕ) ⊕ (RAChannel × ℕ × ℕ × ℕ)
  | .push ch b n => Sum.inl (ch, b, n)
  | .submit ch f t b => Sum.inr (ch, f, t, b)

/-- Query instructions from a sum of tuples. -/
def RAInstr.ofSum : (RAChannel × Bool × ℕ) ⊕ (RAChannel × ℕ × ℕ × ℕ) → RAInstr
  | Sum.inl (ch, b, n) => .push ch b n
  | Sum.inr (ch, f, t, b) => .submit ch f t b

/-- Query instructions are equivalent to a sum of tuples. -/
def RAInstr.equivSum : RAInstr ≃ (RAChannel × Bool × ℕ) ⊕ (RAChannel × ℕ × ℕ × ℕ) where
  toFun := RAInstr.toSum
  invFun := RAInstr.ofSum
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro s; rcases s with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> rfl

/-- The encoding of query instructions, with states in unary. -/
def eRAInstr : RAInstr ↪ List Bool :=
  RAInstr.equivSum.toEmbedding.trans
    (Turing.MultiTapeTM.encSum
      (Turing.MultiTapeTM.encProd eRAChannel
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encUnary))
      (Turing.MultiTapeTM.encProd eRAChannel
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))))

/-- Random-access descriptions are equivalent to tuples of their fields. -/
def RADesc.equivTuple : RADesc ≃ Bool × Bool × List (Key × RAInstr) × Desc where
  toFun D := (D.useOracle, D.useCond, D.extra, D.base)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of random-access descriptions: the two flags, the framed list of query
instructions, and the unframed encoding of the base description at the end. -/
def eRADesc : RADesc ↪ List Bool :=
  RADesc.equivTuple.toEmbedding.trans
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encProd eKey eRAInstr)) eDesc)))

/-- The decoder of channels. -/
def raChannelDecoder : Turing.MultiTapeTM.Decoder eRAChannel :=
  (Turing.MultiTapeTM.Decoder.sum .unit (.sum .unit .unit)).map
    (fun | Sum.inl () => .desc | Sum.inr (Sum.inl ()) => .cond | Sum.inr (Sum.inr ()) => .lang)
    (fun | .desc => Sum.inl () | .cond => Sum.inr (Sum.inl ()) | .lang => Sum.inr (Sum.inr ()))
    (fun c => by cases c <;> rfl) (fun s => by rcases s with (_ | _ | _) <;> rfl)

/-- The decoder of query instructions. -/
def raInstrDecoder : Turing.MultiTapeTM.Decoder eRAInstr :=
  (Turing.MultiTapeTM.Decoder.sum (.pair raChannelDecoder (.pair .bool .unary))
    (.pair raChannelDecoder (.pair .unary (.pair .unary .unary)))).map
    RAInstr.ofSum RAInstr.toSum (fun i => by cases i <;> rfl)
    (fun s => by rcases s with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> rfl)

/-- The decoder of random-access descriptions. -/
def raDescDecoder : Turing.MultiTapeTM.Decoder eRADesc :=
  (Turing.MultiTapeTM.Decoder.pair .bool
    (.pair .bool (.pair (.list (.pair keyDecoder raInstrDecoder)) descDecoder))).map
    RADesc.equivTuple.symm RADesc.equivTuple (fun _ => rfl) (fun _ => rfl)

/-- The random-access description decoded from a word; every word decodes to some description. -/
def decodeRADesc (w : List Bool) : RADesc := raDescDecoder.decode w

/-- Decoding inverts the encoding of random-access descriptions. -/
theorem decodeRADesc_eRADesc (D : RADesc) : decodeRADesc (eRADesc D) = D :=
  raDescDecoder.decode_enc D

/-- Decoding random-access descriptions is computable within bounds of fixed degrees, and decoded
descriptions have encoded length polynomial in the length of the word. -/
theorem exists_computableInDegree_decodeRADesc :
    ∃ d e, Turing.MultiTapeTM.ComputableInDegree decodeRADesc
      Turing.MultiTapeTM.encBits eRADesc d e :=
  raDescDecoder.computable

/-- The constant prefix encoding both flags off and an empty list of query instructions; followed
by the encoding of an ordinary description it encodes that description without queries. -/
def raPlainPrefix : List Bool :=
  Cslib.Encoding.delimit (Turing.MultiTapeTM.encBool false) ++
    Cslib.Encoding.delimit (Turing.MultiTapeTM.encBool false) ++
    Cslib.Encoding.delimit (Turing.MultiTapeTM.encList
      (Turing.MultiTapeTM.encProd eKey eRAInstr) [])

/-- After the prefix `raPlainPrefix`, any word `c` decodes to the description without queries
whose base is `decodeDesc c`. -/
theorem decodeRADesc_raPlainPrefix_append (c : List Bool) :
    decodeRADesc (raPlainPrefix ++ c) = ⟨false, false, [], decodeDesc c⟩ := by
  simp [decodeRADesc, raDescDecoder, raPlainPrefix, Decoder.map, Decoder.pair, Decoder.list,
    Decoder.bool, RADesc.equivTuple, decodeDesc]

end Turing.MultiTapeTM.Universal
