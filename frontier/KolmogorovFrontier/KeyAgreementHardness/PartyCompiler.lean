/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.Activation
import KolmogorovFrontier.Shared.InteractiveModel
-- needs the non-public lemma `Turing.MultiTapeTM.Universal.holds_desc`
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Map
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Compiling activation step functions into party descriptions

A party given by an initial state `I w` and a step function `F (w, (s, ev)) = (s', act)`, both
computable in polynomial time, is realized by a single universal description: on every
activation the description resumes in a reserved state, writes the incoming event on a tape,
runs a fixed body machine that computes `F` on the stored state, and then dispatches to a send
state or halts. The compiled description realizes the party (with halts absorbed) with
activation costs polynomial in the input and the state, and two realized parties interact
exactly as the abstract parties do.

## Main definitions

* `Cslib.Kolmogorov.encPartyAct`: the binary encoding of party actions.
* `Cslib.Kolmogorov.PartyCtrlState`, `Cslib.Kolmogorov.ePartyCtrl`: control states of the party
  machine and their numbering, which keeps the reserved states `1`–`5`.
* `Cslib.Kolmogorov.partyTM`: the party machine around a body machine.
* `Cslib.Kolmogorov.PartyStep.haltCost`: the cost of a replay up to the first halt.

## Main results

* `Cslib.Kolmogorov.exists_partyBodyTM`: the body machine of one activation.
* `Cslib.Kolmogorov.partyRun_of_tm_activation`: one activation of the party machine is one
  activation of its universal description.
* `Cslib.Kolmogorov.exists_partyDesc_realizing`: the compiler.
* `Cslib.Kolmogorov.jointRunFor_eq_stepRun_of_realized`: realized parties interact as the
  abstract parties do.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055).
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025).
-/

@[expose] public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)

namespace Cslib.Kolmogorov

/-- The bits of a party action: `[true]` for being stuck, `[false, false, b]` for sending `b`,
and `false :: true :: out` for halting with output `out`. -/
def encPartyActFun : PartyAct → List Bool
  | .stuck => [true]
  | .send b => [false, false, b]
  | .halt out => false :: true :: out

/-- The encoding of party actions is injective. -/
theorem encPartyActFun_injective : Function.Injective encPartyActFun := by
  intro a b h
  cases a <;> cases b <;> simp_all [encPartyActFun]

/-- The binary encoding of party actions. -/
def encPartyAct : PartyAct ↪ List Bool :=
  ⟨encPartyActFun, encPartyActFun_injective⟩

/-- Total decoding of party actions (every unrecognized word decodes to `.stuck`). -/
def decodePartyAct : List Bool → PartyAct
  | false :: false :: b :: _ => .send b
  | false :: true :: out => .halt out
  | _ => .stuck

/-- Decoding inverts the encoding of party actions. -/
theorem decodePartyAct_encPartyAct (a : PartyAct) : decodePartyAct (encPartyAct a) = a := by
  cases a <;> rfl

/-- Decoding party actions is computable with polynomial cost and output bounds. -/
theorem exists_computableInDegree_decodePartyAct :
    ∃ d e, Turing.MultiTapeTM.ComputableInDegree decodePartyAct Turing.MultiTapeTM.encBits
      encPartyAct d e := by
  let bits : List Bool → List Bool := fun w =>
    if w.getD 0 true then [true]
    else if w.getD 1 false then false :: true :: w.drop 2
    else if (w.drop 2).isEmpty then [true]
    else [false, false, w.getD 2 false]
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime bits encBits encBits := by
    dsimp [bits]
    fun_prop
  have henc : ∀ w, bits w = encPartyAct (decodePartyAct w) := by
    intro w
    cases w with
    | nil => simp [bits, decodePartyAct, encPartyAct, encPartyActFun]
    | cons a w =>
      cases a with
      | true => simp [bits, decodePartyAct, encPartyAct, encPartyActFun]
      | false =>
        cases w with
        | nil => simp [bits, decodePartyAct, encPartyAct, encPartyActFun]
        | cons b w =>
          cases b with
          | true => simp [bits, decodePartyAct, encPartyAct, encPartyActFun]
          | false =>
            cases w with
            | nil => simp [bits, decodePartyAct, encPartyAct, encPartyActFun]
            | cons c w => simp [bits, decodePartyAct, encPartyAct, encPartyActFun]
  have hdecode : Turing.MultiTapeTM.ComputableInPolyTime decodePartyAct encBits encPartyAct :=
    hbits.of_enc_eq (encD := encPartyAct) (g := decodePartyAct) fun w => by
      simpa using (henc w).symm
  obtain ⟨d, e, hdegree⟩ := hdecode.exists_degree
  exact ⟨d, e, hdegree⟩

/-- The polynomial-time total decoder of party actions. -/
def partyActDecoder : Turing.MultiTapeTM.Decoder encPartyAct where
  decode := decodePartyAct
  decode_enc := decodePartyAct_encPartyAct
  computable := exists_computableInDegree_decodePartyAct

/-- Sending a polynomial-time computable bit is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_partyActSend {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => PartyAct.send (f a)) enc encPartyAct := by
  simpa only [Function.comp_def] using
    (Turing.MultiTapeTM.ComputableInPolyTime.of_finite
      (fun b : Bool => PartyAct.send b)).comp hf

/-- Halting with a polynomial-time computable output is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_partyActHalt {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => PartyAct.halt (f a)) enc encPartyAct := by
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime (fun a => false :: true :: f a)
      enc Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
      (Turing.MultiTapeTM.ComputableInPolyTime.const false)
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
        (Turing.MultiTapeTM.ComputableInPolyTime.const true) hf)
  exact hbits.of_enc_eq (encD := encPartyAct) (g := fun a => PartyAct.halt (f a))
    (fun _ => rfl)

/-- The constant action `.stuck` is polynomial-time computable. -/
theorem computableInPolyTime_partyActStuck {α : Type} {enc : α ↪ List Bool} :
    Turing.MultiTapeTM.ComputableInPolyTime (fun _ : α => PartyAct.stuck) enc encPartyAct := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.const PartyAct.stuck

/-- Case analysis on a polynomial-time computable party action is polynomial-time computable
when each branch is. -/
theorem computableInPolyTime_partyActElim {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {act : α → PartyAct} {onSend : α × Bool → β}
    {onHalt : α × List Bool → β} {onStuck : α → β}
    (hact : Turing.MultiTapeTM.ComputableInPolyTime act encA encPartyAct)
    (hsend : Turing.MultiTapeTM.ComputableInPolyTime onSend
      (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBool) encB)
    (hhalt : Turing.MultiTapeTM.ComputableInPolyTime onHalt
      (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits) encB)
    (hstuck : Turing.MultiTapeTM.ComputableInPolyTime onStuck encA encB) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => match act a with
        | .send b => onSend (a, b)
        | .halt out => onHalt (a, out)
        | .stuck => onStuck a) encA encB := by
  let bits : α → List Bool := fun a => encPartyAct (act a)
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime bits encA encBits := by
    simpa [bits] using hact.encoding_comp
  have hsendBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (bits a).getD 2 false) encA encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hbits
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) false
  have hsendInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (a, (bits a).getD 2 false)) encA
        (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBool) :=
    Turing.MultiTapeTM.ComputableInPolyTime.id'.prod hsendBit
  have hsendBranch : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => onSend (a, (bits a).getD 2 false)) encA encB := hsend.comp hsendInput
  have hhaltOut : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (bits a).drop 2) encA Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hbits
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hhaltInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (a, (bits a).drop 2)) encA
        (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.id'.prod hhaltOut
  have hhaltBranch : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => onHalt (a, (bits a).drop 2)) encA encB := hhalt.comp hhaltInput
  have hstuckTag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (bits a).getD 0 true) encA Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hbits
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0) true
  have hsendOrHaltTag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (bits a).getD 1 false) encA Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hbits
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1) false
  have hcases := hstuckTag.ite hstuck (hsendOrHaltTag.ite hhaltBranch hsendBranch)
  refine hcases.of_enc_eq ?_
  intro a
  cases h : act a <;> simp [bits, encPartyAct, encPartyActFun, h]

/-- Control states of the party machine: the two send states, the three resume states, the
dispatch state, and the states of a body machine with state type `Q`. -/
inductive PartyCtrlState (Q : Type) where
  | sendFalse
  | sendTrue
  | resume (ev : Option Bool)
  | dispatch
  | body (q : Q)
  deriving DecidableEq

/-- There are finitely many control states over a finite body state type. -/
instance {Q : Type} [Fintype Q] : Fintype (PartyCtrlState Q) :=
  Fintype.ofEquiv (Bool ⊕ Option Bool ⊕ Unit ⊕ Q)
    { toFun := fun
        | .inl false => .sendFalse
        | .inl true => .sendTrue
        | .inr (.inl ev) => .resume ev
        | .inr (.inr (.inl _)) => .dispatch
        | .inr (.inr (.inr q)) => .body q
      invFun := fun
        | .sendFalse => .inl false
        | .sendTrue => .inl true
        | .resume ev => .inr (.inl ev)
        | .dispatch => .inr (.inr (.inl ()))
        | .body q => .inr (.inr (.inr q))
      left_inv := by
        intro x
        rcases x with b | ev | u | q
        · cases b <;> rfl
        · rfl
        · rfl
        · rfl
      right_inv := by
        intro x
        cases x <;> rfl }

/-- The number of a control state (see `ePartyCtrl`). -/
def ePartyCtrlFun {Q : Type} (eQ : Q ↪ ℕ) : PartyCtrlState Q → ℕ
  | .sendFalse => 1
  | .sendTrue => 2
  | .resume (some false) => 3
  | .resume (some true) => 4
  | .resume none => 5
  | .dispatch => 6
  | .body q => 7 + eQ q

/-- The numbering of control states is injective. -/
theorem ePartyCtrlFun_injective {Q : Type} (eQ : Q ↪ ℕ) :
    Function.Injective (ePartyCtrlFun eQ) := by
  intro a b h
  cases a <;> cases b
  all_goals simp only [ePartyCtrlFun] at h
  all_goals repeat' split at h
  all_goals simp_all
  all_goals omega

/-- The numbering of control states: `sendFalse ↦ 1`, `sendTrue ↦ 2`, `resume (some false) ↦ 3`,
`resume (some true) ↦ 4`, `resume none ↦ 5`, `dispatch ↦ 6`, and `body q ↦ 7 + eQ q`. -/
def ePartyCtrl {Q : Type} (eQ : Q ↪ ℕ) : PartyCtrlState Q ↪ ℕ :=
  ⟨ePartyCtrlFun eQ, ePartyCtrlFun_injective eQ⟩

/-- The send control states are numbered by the reserved send states. -/
@[simp] theorem ePartyCtrl_send {Q : Type} (eQ : Q ↪ ℕ) (b : Bool) :
    ePartyCtrl eQ (if b then .sendTrue else .sendFalse) = sendState b := by
  cases b <;> rfl

/-- The resume control states are numbered by the reserved resume states. -/
@[simp] theorem ePartyCtrl_resume {Q : Type} (eQ : Q ↪ ℕ) (ev : Option Bool) :
    ePartyCtrl eQ (.resume ev) = resumeState ev := by
  cases ev with
  | none => rfl
  | some b => cases b <;> rfl

/-- The number of a control state is a handoff state exactly for the two send states. -/
theorem isHandoffState_some_ePartyCtrl {Q : Type} (eQ : Q ↪ ℕ) (st : PartyCtrlState Q) :
    isHandoffState (some (ePartyCtrl eQ st)) =
      (match st with | .sendFalse | .sendTrue => true | _ => false) := by
  cases st with
  | sendFalse => rfl
  | sendTrue => rfl
  | resume ev => cases ev with
    | none => rfl
    | some b => cases b <;> rfl
  | dispatch => rfl
  | body q =>
    have h1 : 7 + eQ q ≠ 1 := by omega
    have h2 : 7 + eQ q ≠ 2 := by omega
    simp [isHandoffState, ePartyCtrl, ePartyCtrlFun, h1, h2]

/-- The universal description of a finite machine contains the transition of every state and
read symbols: the description `desc eS eSym tm` holds for the renamed machine at every state. -/
theorem universal_holds_desc {k : ℕ} {Symbol State : Type} [Fintype Symbol] [Fintype State]
    (eS : State ↪ ℕ) (eSym : Symbol ↪ ℕ) (tm : Turing.MultiTapeTM k Symbol State)
    (q : State) (inp : Option Symbol) (work : Fin k → Option Symbol) :
    (Turing.MultiTapeTM.Universal.desc eS eSym tm).Holds
      (tm.map eS eSym) (eS q) (inp.map eSym) (Option.map eSym ∘ work) := by
  exact Turing.MultiTapeTM.Universal.holds_desc eS eSym tm q inp work

/-- Construct a configuration with the indicated words on absolute work tapes (the word of tape
`i` starts at cell `0`), the indicated head positions and the output tape. -/
private def packCallTM_cfg (input : List Bool) (p : Fin (input.length + 2))
    (q : Option (Fin 9)) (ws : Fin 4 → List Bool) (heads : Fin 4 → ℤ)
    (out : List Bool) : Turing.Cfg 4 Bool (Fin 9) input :=
  ⟨q, p, fun i => Turing.tapeOfList (ws i), heads, out⟩

/-- The finite transition table used by `packCallTM`: states `0`–`8` copy and erase the three
source words, skip the state tag, and rewind the call head. -/
private def packCallTM_machine : Turing.MultiTapeTM 4 Bool (Fin 9) :=
  Turing.MultiTapeTM.ofTr 0 fun q _ work =>
    match q.val with
    | 0 =>
      match work 2 with
      | none => ⟨0, fun i => if i.val = 2 then (none, -1) else (none, 0), none, some 1⟩
      | some b => ⟨0, fun i =>
          if i.val = 2 then (none, 1) else
          if i.val = 3 then (some (some b), 1) else (none, 0), none, some 0⟩
    | 1 =>
      match work 2 with
      | none => ⟨0, fun i => if i.val = 2 then (none, 1) else (none, 0), none, some 2⟩
      | some _ => ⟨0, fun i => if i.val = 2 then (some none, -1) else (none, 0), none,
          some 1⟩
    | 2 => ⟨0, fun i => if i.val = 0 then (none, 1) else (none, 0), none, some 3⟩
    | 3 =>
      match work 0 with
      | none => ⟨0, fun i => if i.val = 0 then (none, -1) else (none, 0), none, some 4⟩
      | some b => ⟨0, fun i =>
          if i.val = 0 then (none, 1) else
          if i.val = 3 then (some (some b), 1) else (none, 0), none, some 3⟩
    | 4 =>
      match work 0 with
      | none => ⟨0, fun i => if i.val = 0 then (none, 1) else (none, 0), none, some 5⟩
      | some _ => ⟨0, fun i => if i.val = 0 then (some none, -1) else (none, 0), none,
          some 4⟩
    | 5 =>
      match work 1 with
      | none => ⟨0, fun i => if i.val = 1 then (none, -1) else (none, 0), none, some 6⟩
      | some b => ⟨0, fun i =>
          if i.val = 1 then (none, 1) else
          if i.val = 3 then (some (some b), 1) else (none, 0), none, some 5⟩
    | 6 =>
      match work 1 with
      | none => ⟨0, fun i => if i.val = 1 then (none, 1) else (none, 0), none, some 7⟩
      | some _ => ⟨0, fun i => if i.val = 1 then (some none, -1) else (none, 0), none,
          some 6⟩
    | 7 => ⟨0, fun i => if i.val = 3 then (none, -1) else (none, 0), none, some 8⟩
    | 8 =>
      match work 3 with
      | none => ⟨0, fun i => if i.val = 3 then (none, 1) else (none, 0), none, none⟩
      | some _ => ⟨0, fun i => if i.val = 3 then (none, -1) else (none, 0), none, some 8⟩
    | _ => ⟨0, fun _ => (none, 0), none, none⟩

/-- The forward-copy and reverse-erase pass
moves `delimit w` from tape 2 to the end of the (empty) call tape and restores both heads. -/
private theorem packCallTM_copyEraseW_copy
    (input : List Bool) (p : Fin (input.length + 2)) (tag ev l : List Bool)
    (out : List Bool) :
    ∀ j ≤ l.length,
      packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 0) ![tag, ev, l, []]
          ![(0 : ℤ), 0, 0, 0] out) j =
      packCallTM_cfg input p (some 0) ![tag, ev, l, List.take j l]
        ![(0 : ℤ), 0, j, j] out := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
      have hj' : j < l.length := by omega
      have hread : Turing.tapeOfList l (j : ℤ) = some l[j] := by
        rw [show (j : ℤ) = (j : ℕ) by rfl, Turing.tapeOfList_ofNat,
          List.getElem?_eq_getElem hj']
      have hcall : Turing.tapeOfList (List.take (j + 1) l) =
          Function.update (Turing.tapeOfList (List.take j l)) (j : ℤ) (some l[j]) := by
        rw [← List.take_append_getElem hj', Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left hj'.le]
      rw [Turing.MultiTapeTM.runFrom_succ, ih (by omega),
        Turing.MultiTapeTM.step_of_state rfl]
      apply Turing.Cfg.ext
      · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
      · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
      · funext i
        fin_cases i
        · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
        · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
        · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
        · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, hcall]
      · funext i
        fin_cases i <;>
          simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
      · have hout : (packCallTM_machine.tr 0
            (packCallTM_cfg input p (some 0) ![tag, ev, l, List.take j l]
              ![(0 : ℤ), 0, j, j] out).inputSymbol
            (packCallTM_cfg input p (some 0) ![tag, ev, l, List.take j l]
              ![(0 : ℤ), 0, j, j] out).workTapeSymbols).output = none := by
          cases hs : (packCallTM_cfg input p (some 0) ![tag, ev, l, List.take j l]
              ![(0 : ℤ), 0, j, j] out).workTapeSymbols 2 <;>
            simp [packCallTM_machine, Turing.MultiTapeTM.tr_ofTr, hs]
        simpa [packCallTM_cfg, Turing.Action.apply] using hout

private theorem packCallTM_copyEraseW_q1_output
    (inp : Option Bool) (work : Fin 4 → Option Bool) :
    (packCallTM_machine.tr 1 inp work).output = none := by
  dsimp only [packCallTM_machine]
  rw [Turing.MultiTapeTM.tr_ofTr]
  cases hw : work 2 <;> rfl

private theorem packCallTM_copyEraseW_erase
    (input : List Bool) (p : Fin (input.length + 2)) (tag ev l : List Bool)
    (out : List Bool) :
    ∀ j ≤ l.length,
      packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 1) ![tag, ev, List.take j l, l]
          ![(0 : ℤ), 0, (j : ℤ) - 1, l.length] out) j =
      packCallTM_cfg input p (some 1) ![tag, ev, [], l]
        ![(0 : ℤ), 0, -1, l.length] out := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
      have hj' : j < l.length := by omega
      have hread : Turing.tapeOfList (List.take (j + 1) l) (j : ℤ) = some l[j] := by
        rw [← List.take_append_getElem hj', Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left hj'.le]
      have herase : Turing.tapeOfList (List.take j l) =
          Function.update (Turing.tapeOfList (List.take (j + 1) l)) (j : ℤ) none := by
        rw [← List.take_append_getElem hj', Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left hj'.le]
      rw [show j + 1 = 1 + j by omega, Turing.MultiTapeTM.runFrom_add,
        Turing.MultiTapeTM.runFrom_one]
      have hpos : ((1 + j : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      have htake : List.take (1 + j) l = List.take (j + 1) l := by
        congr 1; omega
      have hfirst : packCallTM_machine.step
          (packCallTM_cfg input p (some 1) ![tag, ev, List.take (1 + j) l, l]
            ![(0 : ℤ), 0, ((1 + j : ℕ) : ℤ) - 1, l.length] out) =
          packCallTM_cfg input p (some 1) ![tag, ev, List.take j l, l]
            ![(0 : ℤ), 0, (j : ℤ) - 1, l.length] out := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, htake]
        · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, htake]
        · funext i
          fin_cases i <;>
            simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, herase, htake]
        · funext i
          fin_cases i <;>
            simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, htake, sub_eq_add_neg,
              add_assoc]
        · simpa [packCallTM_cfg, Turing.Action.apply] using
            (packCallTM_copyEraseW_q1_output
              (packCallTM_cfg input p (some 1) ![tag, ev, List.take (1 + j) l, l]
                ![(0 : ℤ), 0, (1 + j : ℤ) - 1, l.length] out).inputSymbol
              (packCallTM_cfg input p (some 1) ![tag, ev, List.take (1 + j) l, l]
                ![(0 : ℤ), 0, (1 + j : ℤ) - 1, l.length] out).workTapeSymbols)
      rw [hfirst, ih (by omega)]

private theorem packCallTM_copyEraseW (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
        ![true :: Cslib.Encoding.delimit u,
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          Cslib.Encoding.delimit w, []] out)
      (2 * (Cslib.Encoding.delimit w).length + 2) =
    packCallTM_cfg input p (some 2)
      ![true :: Cslib.Encoding.delimit u,
        Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], Cslib.Encoding.delimit w]
      ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length] out := by
  let wWord := Cslib.Encoding.delimit w
  let tag := true :: Cslib.Encoding.delimit u
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let L := wWord.length
  let cfg0 := packCallTM_cfg input p (some 0) ![tag, evWord, wWord, []]
    ![(0 : ℤ), 0, 0, 0] out
  let cfg1 := packCallTM_cfg input p (some 1) ![tag, evWord, wWord, wWord]
    ![(0 : ℤ), 0, (L : ℤ) - 1, L] out
  let cfg2 := packCallTM_cfg input p (some 2) ![tag, evWord, [], wWord]
    ![(0 : ℤ), 0, 0, L] out
  have hblank : wWord[L]? = none := by simp [L]
  have hstart : Turing.MultiTapeTM.wordsCfgAt input p
        (some packCallTM_machine.q₀) ![tag, evWord, wWord, []] out = cfg0 := by
    dsimp [cfg0, packCallTM_cfg, Turing.MultiTapeTM.wordsCfgAt, packCallTM_machine]
    apply Turing.Cfg.ext
    · rfl
    · rfl
    · funext i
      rfl
    · funext i
      fin_cases i <;> rfl
    · rfl
  have hcopy : packCallTM_machine.runFrom cfg0 L =
      packCallTM_cfg input p (some 0) ![tag, evWord, wWord, wWord]
        ![(0 : ℤ), 0, L, L] out := by
    simpa [cfg0, L, packCallTM_cfg, List.take_length] using
      (packCallTM_copyEraseW_copy input p tag evWord wWord out L le_rfl)
  have hfront : packCallTM_machine.runFrom cfg0 (L + 1) = cfg1 := by
    rw [Turing.MultiTapeTM.runFrom_succ, hcopy, Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg1, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, hblank]
    · simp [cfg1, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, hblank]
    · funext i
      fin_cases i <;>
        simp [cfg1, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, hblank]
    · funext i
      fin_cases i <;>
        simp [cfg1, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, hblank, sub_eq_add_neg]
    · simp [cfg1, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, hblank]
  have herase : packCallTM_machine.runFrom cfg1 L =
      packCallTM_cfg input p (some 1) ![tag, evWord, [], wWord]
        ![(0 : ℤ), 0, -1, L] out := by
    simpa [cfg1, L, packCallTM_cfg, List.take_length] using
      (packCallTM_copyEraseW_erase input p tag evWord wWord out L le_rfl)
  have hback : packCallTM_machine.runFrom cfg1 (L + 1) = cfg2 := by
    rw [Turing.MultiTapeTM.runFrom_succ, herase, Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg2, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · simp [cfg2, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · funext i
      fin_cases i <;>
        simp [cfg2, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · funext i
      fin_cases i <;>
        simp [cfg2, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · simp [cfg2, packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
  have htotal : L + 1 + (L + 1) = 2 * L + 2 := by omega
  calc
    packCallTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
          ![tag, evWord, wWord, []] out) (2 * L + 2) =
        packCallTM_machine.runFrom cfg0 ((L + 1) + (L + 1)) := by
          rw [← htotal, hstart]
    _ = packCallTM_machine.runFrom
          (packCallTM_machine.runFrom cfg0 (L + 1)) (L + 1) := by
          rw [Turing.MultiTapeTM.runFrom_add]
    _ = cfg2 := by rw [hfront, hback]
    _ = packCallTM_cfg input p (some 2)
          ![tag, evWord, [], wWord] ![(0 : ℤ), 0, 0, L] out := rfl

private theorem packCallTM_skipCopyEraseU_copyStep (input : List Bool)
    (p : Fin (input.length + 2)) (srcPrefix : List Bool) (b : Bool) (tail : List Bool)
    (ev : List Bool) (dst : List Bool) (out : List Bool) :
    packCallTM_machine.step
      (packCallTM_cfg input p (some 3)
        ![srcPrefix ++ b :: tail, ev, [], dst]
        ![(srcPrefix.length : ℤ), 0, 0, dst.length] out) =
    packCallTM_cfg input p (some 3)
      ![srcPrefix ++ [b] ++ tail, ev, [], dst ++ [b]]
      ![(srcPrefix.length : ℤ) + 1, 0, 0, dst.length + 1] out := by
  rw [Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i z
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply, Turing.tapeOfList_append_single,
        List.append_assoc]
  · funext i
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]

private theorem packCallTM_skipCopyEraseU_copyBlankStep (input : List Bool)
    (p : Fin (input.length + 2)) (srcPrefix : List Bool) (ev dst : List Bool)
    (out : List Bool) :
    packCallTM_machine.step
      (packCallTM_cfg input p (some 3) ![srcPrefix, ev, [], dst]
        ![(srcPrefix.length : ℤ), 0, 0, dst.length] out) =
    packCallTM_cfg input p (some 4) ![srcPrefix, ev, [], dst]
      ![(srcPrefix.length : ℤ) - 1, 0, 0, dst.length] out := by
  rw [Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i z
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply]
    ring
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]

private theorem packCallTM_skipCopyEraseU_copyLoop (input : List Bool)
    (p : Fin (input.length + 2)) (srcPrefix src : List Bool) (ev : List Bool)
    (dst : List Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 3) ![srcPrefix ++ src, ev, [], dst]
        ![(srcPrefix.length : ℤ), 0, 0, dst.length] out)
      (src.length + 1) =
    packCallTM_cfg input p (some 4) ![srcPrefix ++ src, ev, [], dst ++ src]
      ![(srcPrefix.length : ℤ) + src.length - 1, 0, 0,
        (dst ++ src).length] out := by
  induction src generalizing srcPrefix dst with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.append_nil]
      rw [Turing.MultiTapeTM.runFrom_one,
        packCallTM_skipCopyEraseU_copyBlankStep]
      simp
  | cons b tail ih =>
      rw [show (b :: tail).length + 1 = 1 + (tail.length + 1) by
          simp only [List.length_cons]; omega,
        Turing.MultiTapeTM.runFrom_add, Turing.MultiTapeTM.runFrom_one,
        packCallTM_skipCopyEraseU_copyStep]
      have hstart :
          packCallTM_cfg input p (some 3)
            ![srcPrefix ++ [b] ++ tail, ev, [], dst ++ [b]]
            ![(srcPrefix.length : ℤ) + 1, 0, 0, dst.length + 1] out =
          packCallTM_cfg input p (some 3)
            ![(srcPrefix ++ [b]) ++ tail, ev, [], dst ++ [b]]
            ![((srcPrefix ++ [b]).length : ℤ), 0, 0, (dst ++ [b]).length] out := by
        apply Turing.Cfg.ext
        · rfl
        · rfl
        · funext i z
          fin_cases i <;> simp [packCallTM_cfg, List.append_assoc]
        · funext i
          fin_cases i <;> simp [packCallTM_cfg, List.length_append]
        · rfl
      rw [hstart, ih (srcPrefix ++ [b]) (dst ++ [b])]
      apply Turing.Cfg.ext
      · rfl
      · rfl
      · funext i z
        fin_cases i <;> simp [packCallTM_cfg, List.append_assoc]
      · funext i
        fin_cases i <;> simp [packCallTM_cfg, List.length_append]
        ring
      · rfl

private theorem packCallTM_skipCopyEraseU_eraseStep (input : List Bool)
    (p : Fin (input.length + 2)) (srcPrefix : List Bool) (b : Bool) (ev : List Bool)
    (dst : List Bool) (out : List Bool) :
    packCallTM_machine.step
      (packCallTM_cfg input p (some 4)
        ![srcPrefix ++ [b], ev, [], dst]
        ![(srcPrefix.length : ℤ), 0, 0, dst.length] out) =
    packCallTM_cfg input p (some 4) ![srcPrefix, ev, [], dst]
      ![(srcPrefix.length : ℤ) - 1, 0, 0, dst.length] out := by
  have hblank : Turing.tapeOfList srcPrefix (srcPrefix.length : ℤ) = none := by
    rw [Turing.tapeOfList_eq_none_iff]
    omega
  have herase : Function.update (Turing.tapeOfList (srcPrefix ++ [b]))
      (srcPrefix.length : ℤ) (none : Option Bool) = Turing.tapeOfList srcPrefix := by
    funext z
    rw [Turing.tapeOfList_append_single]
    by_cases hz : z = (srcPrefix.length : ℤ)
    · subst z
      simp [hblank]
    · simp [Function.update_of_ne hz]
  rw [Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i z
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply, herase]
  · funext i
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply]
    ring
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]

private theorem packCallTM_skipCopyEraseU_eraseBlankStep (input : List Bool)
    (p : Fin (input.length + 2)) (ev dst : List Bool) (out : List Bool) :
    packCallTM_machine.step
      (packCallTM_cfg input p (some 4) ![[], ev, [], dst]
        ![(-1 : ℤ), 0, 0, dst.length] out) =
    packCallTM_cfg input p (some 5) ![[], ev, [], dst]
      ![(0 : ℤ), 0, 0, dst.length] out := by
  rw [Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i z
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i
    fin_cases i <;>
      simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]

private theorem packCallTM_skipCopyEraseU_eraseLoop (input : List Bool)
    (p : Fin (input.length + 2)) (src : List Bool) (ev : List Bool)
    (dst : List Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 4) ![src, ev, [], dst]
        ![(src.length : ℤ) - 1, 0, 0, dst.length] out)
      (src.length + 1) =
    packCallTM_cfg input p (some 5) ![[], ev, [], dst]
      ![(0 : ℤ), 0, 0, dst.length] out := by
  induction src using List.reverseRecOn generalizing dst with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Nat.cast_zero, zero_sub]
      rw [Turing.MultiTapeTM.runFrom_one,
        packCallTM_skipCopyEraseU_eraseBlankStep]
  | append_singleton srcPrefix b ih =>
      rw [show (srcPrefix ++ [b]).length + 1 = 1 + (srcPrefix.length + 1) by
          simp only [List.length_append, List.length_singleton]; omega,
        Turing.MultiTapeTM.runFrom_add, Turing.MultiTapeTM.runFrom_one]
      simp only [List.length_append, List.length_singleton, Nat.cast_add]
      simp only [Int.natCast_one, add_sub_cancel_right]
      rw [packCallTM_skipCopyEraseU_eraseStep]
      rw [ih dst]

private theorem packCallTM_skipCopyEraseU_skipTag (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 2)
        ![true :: Cslib.Encoding.delimit u,
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          [], Cslib.Encoding.delimit w]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length] out) 1 =
    packCallTM_cfg input p (some 3)
      ![true :: Cslib.Encoding.delimit u,
        Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], Cslib.Encoding.delimit w]
      ![(1 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length] out := by
  rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Action.apply]
  · funext i z
    fin_cases i <;> simp [packCallTM_machine, packCallTM_cfg,
      Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
  · funext i
    fin_cases i <;> simp [packCallTM_machine, packCallTM_cfg,
      Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
  · simp [packCallTM_machine, packCallTM_cfg, Turing.MultiTapeTM.tr_ofTr,
      Turing.Action.apply]

/-- Skipping the leading state tag, then copying and erasing `delimit u`, leaves it after
`delimit w` on the call tape. -/
private theorem packCallTM_skipCopyEraseU (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 2)
        ![true :: Cslib.Encoding.delimit u,
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          [], Cslib.Encoding.delimit w]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length] out)
      (2 * (Cslib.Encoding.delimit u).length + 4) =
    packCallTM_cfg input p (some 5)
      ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
      ![(0 : ℤ), 0, 0,
        (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length] out := by
  let uWord := Cslib.Encoding.delimit u
  let wWord := Cslib.Encoding.delimit w
  have hsource : (true :: uWord).length = uWord.length + 1 := by simp
  have htime : 2 * uWord.length + 4 =
      1 + ((uWord.length + 1) + ((true :: uWord).length + 1)) := by omega
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let cfg0 := packCallTM_cfg input p (some 2)
    ![true :: uWord, evWord, [], wWord] ![(0 : ℤ), 0, 0, wWord.length] out
  let cfg1 := packCallTM_cfg input p (some 3)
    ![true :: uWord, evWord, [], wWord] ![(1 : ℤ), 0, 0, wWord.length] out
  let cfg2 := packCallTM_cfg input p (some 4)
    ![true :: uWord, evWord, [], wWord ++ uWord]
    ![(uWord.length : ℤ), 0, 0, (wWord ++ uWord).length] out
  let cfg3 := packCallTM_cfg input p (some 5)
    ![[], evWord, [], wWord ++ uWord]
    ![(0 : ℤ), 0, 0, (wWord ++ uWord).length] out
  have hskip : packCallTM_machine.runFrom cfg0 1 = cfg1 := by
    simpa [cfg0, cfg1, evWord, uWord, wWord] using
      (packCallTM_skipCopyEraseU_skipTag input p u w ev out)
  have hcopy : packCallTM_machine.runFrom cfg1 (uWord.length + 1) = cfg2 := by
    simpa [cfg1, cfg2, evWord, uWord, wWord, List.singleton_append,
      List.length_append] using
      (packCallTM_skipCopyEraseU_copyLoop input p [true] uWord evWord wWord out)
  have herase : packCallTM_machine.runFrom cfg2 ((true :: uWord).length + 1) = cfg3 := by
    simpa [cfg2, cfg3, evWord, uWord, wWord] using
      (packCallTM_skipCopyEraseU_eraseLoop input p (true :: uWord) evWord
        (wWord ++ uWord) out)
  calc
    packCallTM_machine.runFrom cfg0 (2 * uWord.length + 4) =
        packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 1)
          ((uWord.length + 1) + ((true :: uWord).length + 1)) := by
      rw [htime, Turing.MultiTapeTM.runFrom_add]
    _ = packCallTM_machine.runFrom
          (packCallTM_machine.runFrom cfg1 (uWord.length + 1))
          ((true :: uWord).length + 1) := by rw [hskip, Turing.MultiTapeTM.runFrom_add]
    _ = cfg3 := by rw [hcopy, herase]
    _ = packCallTM_cfg input p (some 5)
        ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          [], Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
        ![(0 : ℤ), 0, 0,
          (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length] out := by
      simp [cfg3, evWord, uWord, wWord, packCallTM_cfg]

/-- Copying and erasing the encoded event places it after the two delimited words on the call
tape. -/
private theorem packCallTM_copyEraseEvent (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 5)
        ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [],
          Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
        ![(0 : ℤ), 0, 0,
          (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length] out)
      (2 * (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length + 2) =
    packCallTM_cfg input p (some 7)
      ![[], [], [], Cslib.Encoding.delimit w ++
        (Cslib.Encoding.delimit u ++
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
      ![(0 : ℤ), 0, 0,
        (Cslib.Encoding.delimit w ++
          (Cslib.Encoding.delimit u ++
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length] out := by
  cases ev with
  | none =>
      let preCall := Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u
      let c0 := packCallTM_cfg input p (some 5) ![[], [], [], preCall]
        ![(0 : ℤ), 0, 0, preCall.length] out
      let c1 := packCallTM_cfg input p (some 6) ![[], [], [], preCall]
        ![(0 : ℤ), Int.negSucc 0, 0, preCall.length] out
      let c2 := packCallTM_cfg input p (some 7) ![[], [], [], preCall]
        ![(0 : ℤ), 0, 0, preCall.length] out
      have h1 : packCallTM_machine.step c0 = c1 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · funext i z
          fin_cases i <;> simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · funext i
          fin_cases i <;> simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
      have h2 : packCallTM_machine.step c1 = c2 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · funext i z
          fin_cases i <;> simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · funext i
          fin_cases i <;> simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
      have hrun : packCallTM_machine.runFrom c0 2 = c2 := by
        change packCallTM_machine.runFrom c0 (1 + 1) = c2
        rw [Turing.MultiTapeTM.runFrom_add]
        change packCallTM_machine.step (packCallTM_machine.step c0) = c2
        rw [h1, h2]
      simpa [c0, c2, preCall, List.append_nil] using hrun
  | some b =>
      let preCall := Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u
      let c0 := packCallTM_cfg input p (some 5) ![[], [true, b], [], preCall]
        ![(0 : ℤ), 0, 0, preCall.length] out
      let c1 := packCallTM_cfg input p (some 5) ![[], [true, b], [], preCall ++ [true]]
        ![(0 : ℤ), 1, 0, (preCall.length : ℤ) + 1] out
      let c2 := packCallTM_cfg input p (some 5) ![[], [true, b], [], preCall ++ [true, b]]
        ![(0 : ℤ), 2, 0, (preCall.length : ℤ) + 2] out
      let c3 := packCallTM_cfg input p (some 6) ![[], [true, b], [], preCall ++ [true, b]]
        ![(0 : ℤ), 1, 0, (preCall.length : ℤ) + 2] out
      let c4 := packCallTM_cfg input p (some 6) ![[], [true], [], preCall ++ [true, b]]
        ![(0 : ℤ), 0, 0, (preCall.length : ℤ) + 2] out
      let c5 := packCallTM_cfg input p (some 6) ![[], [], [], preCall ++ [true, b]]
        ![(0 : ℤ), Int.negSucc 0, 0, (preCall.length : ℤ) + 2] out
      let c6 := packCallTM_cfg input p (some 7) ![[], [], [], preCall ++ [true, b]]
        ![(0 : ℤ), 0, 0, (preCall.length : ℤ) + 2] out
      have hblank : Turing.tapeOfList ([] : List Bool) (Int.negSucc 0) = none := rfl
      have h1 : packCallTM_machine.step c0 = c1 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c0, c1, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_zero]
        · simp [c0, c1, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_zero]
        · funext i
          fin_cases i
          · simp [c0, c1, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList_zero]
          · simp [c0, c1, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList_zero]
          · simp [c0, c1, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList_zero]
          · simp [c0, c1, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList_zero]
            simpa [c0, c1, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList_zero, List.append_assoc,
              List.length_append] using
              (Turing.tapeOfList_append_single preCall true).symm
        · funext i
          fin_cases i <;> simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList, List.append_assoc, List.length_append]
        · simp [c0, c1, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList, List.append_assoc, List.length_append]
      have h2 : packCallTM_machine.step c1 = c2 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · funext i
          fin_cases i
          · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
            simpa [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList, List.append_assoc,
              List.length_append, Int.natCast_add, Int.add_assoc] using
              (Turing.tapeOfList_append_single (preCall ++ [true]) b).symm
        · funext i
          fin_cases i <;> simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
          omega
        · simp [c1, c2, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
      have h3 : packCallTM_machine.step c2 = c3 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c2, c3, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c2, c3, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · funext i z
          fin_cases i <;> simp [c2, c3, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · funext i
          fin_cases i <;> simp [c2, c3, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c2, c3, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
      have h4 : packCallTM_machine.step c3 = c4 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · funext i z
          fin_cases i
          · simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · cases z with
            | negSucc n => simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
                Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                Turing.Action.apply, Turing.tapeOfList, Function.update]
            | ofNat n =>
              cases n with
              | zero => simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
                  Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                  Turing.Action.apply, Turing.tapeOfList, Function.update]
              | succ n =>
                cases n with
                | zero => simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
                    Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                    Turing.Action.apply, Turing.tapeOfList, Function.update]
                | succ n =>
                  have hn : (↑n + 1 + 1 : ℤ) ≠ 1 := by omega
                  simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
                    Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                    Turing.Action.apply, Turing.tapeOfList, Function.update, hn]
                  have hz : (↑n + 1 + 1 : ℤ) = ↑(n + 2) := by omega
                  simp only [hz]
                  simp
          · simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
        · funext i
          fin_cases i <;> simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c3, c4, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
      have h5 : packCallTM_machine.step c4 = c5 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · funext i z
          fin_cases i
          · simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · cases z with
            | negSucc n => simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
                Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                Turing.Action.apply, Turing.tapeOfList, Function.update]
            | ofNat n =>
              cases n with
              | zero => simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
                  Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                  Turing.Action.apply, Turing.tapeOfList, Function.update]
              | succ n =>
                have hn : (↑n + 1 : ℤ) ≠ 0 := by omega
                simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
                  Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                  Turing.Action.apply, Turing.tapeOfList, Function.update, hn]
                have hz : (↑n + 1 : ℤ) = ↑(n + 1) := by omega
                simp only [hz]
                simp
          · simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
          · simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
              Turing.Action.apply, Turing.tapeOfList]
        · funext i
          fin_cases i <;> simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
        · simp [c4, c5, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList]
      have h6 : packCallTM_machine.step c5 = c6 := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [c5, c6, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · simp [c5, c6, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · funext i z
          fin_cases i <;> simp [c5, c6, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · funext i
          fin_cases i <;> simp [c5, c6, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
        · simp [c5, c6, preCall, packCallTM_cfg, packCallTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
            Turing.Action.apply, Turing.tapeOfList_nil]
      have hrun : packCallTM_machine.runFrom c0 6 = c6 := by
        change packCallTM_machine.runFrom c0 (1 + 5) = c6
        rw [Turing.MultiTapeTM.runFrom_add]
        change packCallTM_machine.runFrom (packCallTM_machine.step c0) 5 = c6
        rw [h1]
        change packCallTM_machine.runFrom c1 (1 + 4) = c6
        rw [Turing.MultiTapeTM.runFrom_add]
        change packCallTM_machine.runFrom (packCallTM_machine.step c1) 4 = c6
        rw [h2]
        change packCallTM_machine.runFrom c2 (1 + 3) = c6
        rw [Turing.MultiTapeTM.runFrom_add]
        change packCallTM_machine.runFrom (packCallTM_machine.step c2) 3 = c6
        rw [h3]
        change packCallTM_machine.runFrom c3 (1 + 2) = c6
        rw [Turing.MultiTapeTM.runFrom_add]
        change packCallTM_machine.runFrom (packCallTM_machine.step c3) 2 = c6
        rw [h4]
        change packCallTM_machine.runFrom c4 (1 + 1) = c6
        rw [Turing.MultiTapeTM.runFrom_add]
        change packCallTM_machine.runFrom (packCallTM_machine.step c4) 1 = c6
        rw [h5, Turing.MultiTapeTM.runFrom_one, h6]
      have hfinal : c6 = packCallTM_cfg input p (some 7)
          ![[], [], [], Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++ [true, b])]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++ [true, b])).length] out := by
        apply Turing.Cfg.ext
        · rfl
        · rfl
        · funext i z
          fin_cases i <;> simp [c6, preCall, packCallTM_cfg, List.append_assoc]
        · funext i
          fin_cases i <;> simp [c6, preCall, packCallTM_cfg, List.length_append]
          omega
        · rfl
      simpa [c0, preCall, Turing.MultiTapeTM.encSilentOption,
        Cslib.Encoding.encBool, List.length_append] using hrun.trans hfinal

/-- The call head rewinds over its framed word and the machine halts with every head at the
start. -/
private theorem packCallTM_rewindCall (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 7)
        ![[], [], [], Cslib.Encoding.delimit w ++
          (Cslib.Encoding.delimit u ++
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
        ![(0 : ℤ), 0, 0,
          (Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length] out)
      ((Cslib.Encoding.delimit w ++
        (Cslib.Encoding.delimit u ++
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length + 2) =
    Turing.MultiTapeTM.wordsCfgAt input p none
      ![[], [], [], Cslib.Encoding.delimit w ++
        (Cslib.Encoding.delimit u ++
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)] out := by
  let payload := Cslib.Encoding.delimit w ++
    (Cslib.Encoding.delimit u ++
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)
  let L := payload.length
  let cfg₇ := packCallTM_cfg input p (some 7) ![[], [], [], payload]
    ![(0 : ℤ), 0, 0, L] out
  let cfg₈ := packCallTM_cfg input p (some 8) ![[], [], [], payload]
    ![(0 : ℤ), 0, 0, (L : ℤ) - 1] out
  have hfirst : packCallTM_machine.runFrom cfg₇ 1 = cfg₈ := by
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    simp only [packCallTM_machine, Turing.MultiTapeTM.tr_ofTr]
    apply Turing.Cfg.ext
    · simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
    · simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
    · funext i z
      by_cases hi : i.val = 3 <;>
        simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply, hi]
    · funext i
      fin_cases i <;> simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
      omega
    · simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
  have hscan : ∀ n ≤ L,
      packCallTM_machine.runFrom cfg₈ n =
        packCallTM_cfg input p (some 8) ![[], [], [], payload]
          ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - n] out := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [cfg₈, Turing.MultiTapeTM.runFrom]
    | succ n ih =>
        intro hn
        have hnL : n < L := by omega
        have hsym : Turing.tapeOfList payload ((L : ℤ) - 1 - n) =
            some (payload[L - 1 - n]'(by omega)) := by
          rw [show (L : ℤ) - 1 - n = ((L - 1 - n : ℕ) : ℤ) by omega,
            Turing.tapeOfList_ofNat]
          exact List.getElem?_eq_getElem (by omega)
        have hread :
            (packCallTM_cfg input p (some 8) ![[], [], [], payload]
              ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - n] out).workTapeSymbols 3 =
              some (payload[L - 1 - n]'(by omega)) := by
          simp [packCallTM_cfg, Turing.Cfg.workTapeSymbols, hsym]
        rw [Turing.MultiTapeTM.runFrom_succ, ih (by omega),
          Turing.MultiTapeTM.step_of_state rfl]
        simp only [packCallTM_machine, Turing.MultiTapeTM.tr_ofTr]
        rw [hread]
        apply Turing.Cfg.ext
        · simp [packCallTM_cfg, Turing.Action.apply]
        · simp [packCallTM_cfg, Turing.Action.apply]
        · funext i z
          by_cases hi : i.val = 3 <;>
            simp [packCallTM_cfg, Turing.Action.apply, hi]
        · funext i
          fin_cases i <;> simp [packCallTM_cfg, Turing.Action.apply]
          omega
        · simp [packCallTM_cfg, Turing.Action.apply]
  have hlast : packCallTM_machine.runFrom
      (packCallTM_cfg input p (some 8) ![[], [], [], payload]
        ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - L] out) 1 =
      Turing.MultiTapeTM.wordsCfgAt input p none ![[], [], [], payload] out := by
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    have hpos : (L : ℤ) - 1 - L = -1 := by omega
    have hread :
        (packCallTM_cfg input p (some 8) ![[], [], [], payload]
          ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - L] out).workTapeSymbols 3 = none := by
      change Turing.tapeOfList payload ((L : ℤ) - 1 - L) = none
      exact (Turing.tapeOfList_eq_none_iff payload _).2 (Or.inl (by omega))
    simp only [packCallTM_machine, Turing.MultiTapeTM.tr_ofTr]
    rw [hread]
    apply Turing.Cfg.ext
    · simp [packCallTM_cfg, Turing.Action.apply, Turing.MultiTapeTM.wordsCfgAt, hpos]
    · simp [packCallTM_cfg, Turing.Action.apply, Turing.MultiTapeTM.wordsCfgAt, hpos]
    · funext i z
      by_cases hi : i.val = 3 <;>
        simp [packCallTM_cfg, Turing.Action.apply, Turing.MultiTapeTM.wordsCfgAt, hpos,
          Turing.tapeOfList, hi]
    · funext i
      fin_cases i <;> simp [packCallTM_cfg, Turing.Action.apply,
        Turing.MultiTapeTM.wordsCfgAt, hpos]
    · simp [packCallTM_cfg, Turing.Action.apply, Turing.MultiTapeTM.wordsCfgAt, hpos]
  have hscanLast := hscan L le_rfl
  have htime : L + 2 = 1 + (L + 1) := by omega
  rw [htime, Turing.MultiTapeTM.runFrom_add, hfirst,
    Turing.MultiTapeTM.runFrom_add, hscanLast, hlast]

/-- During reverse erasure, each step removes the final remaining source cell. -/
private theorem packCallTM_headRanges_w_erase_profile
    (input : List Bool) (p : Fin (input.length + 2)) (tag ev l : List Bool)
    (out : List Bool) (j : ℕ) (hj : j ≤ l.length) :
    ∀ n ≤ j,
      packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 1) ![tag, ev, List.take j l, l]
          ![(0 : ℤ), 0, (j : ℤ) - 1, l.length] out) n =
      packCallTM_cfg input p (some 1) ![tag, ev, List.take (j - n) l, l]
        ![(0 : ℤ), 0, ((j - n : ℕ) : ℤ) - 1, l.length] out := by
  induction j with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst n
      rfl
  | succ j ih =>
      intro n hn
      cases n with
      | zero => rfl
      | succ n =>
        have hn' : n ≤ j := by omega
        have hj' : j < l.length := by omega
        have hread : Turing.tapeOfList (List.take (j + 1) l) (j : ℤ) = some l[j] := by
          rw [← List.take_append_getElem hj', Turing.tapeOfList_append_single]
          simp [List.length_take, Nat.min_eq_left hj'.le]
        have herase : Turing.tapeOfList (List.take j l) =
            Function.update (Turing.tapeOfList (List.take (j + 1) l)) (j : ℤ) none := by
          rw [← List.take_append_getElem hj', Turing.tapeOfList_append_single]
          simp [List.length_take, Nat.min_eq_left hj'.le]
        have hfirst : packCallTM_machine.step
            (packCallTM_cfg input p (some 1) ![tag, ev, List.take (j + 1) l, l]
              ![(0 : ℤ), 0, (j : ℤ), l.length] out) =
            packCallTM_cfg input p (some 1) ![tag, ev, List.take j l, l]
              ![(0 : ℤ), 0, (j : ℤ) - 1, l.length] out := by
          rw [Turing.MultiTapeTM.step_of_state rfl]
          apply Turing.Cfg.ext
          · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
          · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
          · funext i
            fin_cases i <;>
              simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
                Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, herase]
          · funext i
            fin_cases i <;>
              simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
                Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, sub_eq_add_neg]
          · simpa [packCallTM_cfg, Turing.Action.apply] using
              (packCallTM_copyEraseW_q1_output
                (packCallTM_cfg input p (some 1) ![tag, ev, List.take (j + 1) l, l]
                  ![(0 : ℤ), 0, (j : ℤ), l.length] out).inputSymbol
                (packCallTM_cfg input p (some 1) ![tag, ev, List.take (j + 1) l, l]
                  ![(0 : ℤ), 0, (j : ℤ), l.length] out).workTapeSymbols)
        have htime : n + 1 = 1 + n := by omega
        have hpos : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
        have hfirst' : packCallTM_machine.step
            (packCallTM_cfg input p (some 1) ![tag, ev, List.take (j + 1) l, l]
              ![(0 : ℤ), 0, ((j + 1 : ℕ) : ℤ) - 1, l.length] out) =
            packCallTM_cfg input p (some 1) ![tag, ev, List.take j l, l]
              ![(0 : ℤ), 0, (j : ℤ) - 1, l.length] out := by
          simpa [hpos] using hfirst
        rw [htime, Turing.MultiTapeTM.runFrom_add, Turing.MultiTapeTM.runFrom_one,
          hfirst']
        have hsub : j + 1 - (1 + n) = j - n := by omega
        rw [hsub]
        exact ih (by omega) n hn'

/-- During the copy-and-erase
pass over `delimit w`, every work head stays in its final allotted interval. -/
private theorem packCallTM_headRanges_w (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    ∀ n ≤ 2 * (Cslib.Encoding.delimit w).length + 2,
      (packCallTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            Cslib.Encoding.delimit w, []] out) n).workTapePos 0 ∈
          Finset.Icc (-1 : ℤ) ((true :: Cslib.Encoding.delimit u).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            Cslib.Encoding.delimit w, []] out) n).workTapePos 1 ∈
          Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
      (packCallTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            Cslib.Encoding.delimit w, []] out) n).workTapePos 2 ∈
          Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit w).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            Cslib.Encoding.delimit w, []] out) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length : ℤ) := by
  let wWord := Cslib.Encoding.delimit w
  let uWord := Cslib.Encoding.delimit u
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let tag := true :: uWord
  let payload := wWord ++ (uWord ++ evWord)
  let L := wWord.length
  let cfg0 := Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
    ![tag, evWord, wWord, []] out
  let inRange := fun (c : Turing.Cfg 4 Bool (Fin 9) input) =>
    c.workTapePos 0 ∈ Finset.Icc (-1 : ℤ) (tag.length : ℤ) ∧
    c.workTapePos 1 ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
    c.workTapePos 2 ∈ Finset.Icc (-1 : ℤ) (L : ℤ) ∧
    c.workTapePos 3 ∈ Finset.Icc (-1 : ℤ) (payload.length : ℤ)
  have hcfg0 : cfg0 = packCallTM_cfg input p (some 0) ![tag, evWord, wWord, []]
      ![(0 : ℤ), 0, 0, 0] out := by
    dsimp [cfg0, packCallTM_cfg, Turing.MultiTapeTM.wordsCfgAt, packCallTM_machine]
    apply Turing.Cfg.ext
    · rfl
    · rfl
    · rfl
    · funext i
      fin_cases i <;> rfl
    · rfl
  have hL : 0 < L := by simp [L, wWord]
  have hpayload : L ≤ payload.length := by
    simp [payload, L, List.length_append]
  have hcopy : ∀ k ≤ L,
      packCallTM_machine.runFrom cfg0 k =
        packCallTM_cfg input p (some 0) ![tag, evWord, wWord, List.take k wWord]
          ![(0 : ℤ), 0, k, k] out := by
    intro k hk
    rw [hcfg0]
    simpa [L] using
      (packCallTM_copyEraseW_copy input p tag evWord wWord out k hk)
  have hblankStep : packCallTM_machine.step
      (packCallTM_cfg input p (some 0) ![tag, evWord, wWord, wWord]
        ![(0 : ℤ), 0, L, L] out) =
      packCallTM_cfg input p (some 1) ![tag, evWord, wWord, wWord]
        ![(0 : ℤ), 0, (L : ℤ) - 1, L] out := by
    have hread : Turing.tapeOfList wWord (L : ℤ) = none := by
      rw [show (L : ℤ) = (L : ℕ) by rfl, Turing.tapeOfList_ofNat]
      simp [L]
    rw [Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
    · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
    · funext i
      fin_cases i <;>
        simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
    · funext i
      fin_cases i <;>
        simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread, sub_eq_add_neg]
    · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, hread]
  have hcopyLast : packCallTM_machine.runFrom cfg0 L =
      packCallTM_cfg input p (some 0) ![tag, evWord, wWord, wWord]
        ![(0 : ℤ), 0, L, L] out := by
    simpa [L, List.take_length] using hcopy L le_rfl
  have hphaseStart : packCallTM_machine.runFrom cfg0 (L + 1) =
      packCallTM_cfg input p (some 1) ![tag, evWord, wWord, wWord]
        ![(0 : ℤ), 0, (L : ℤ) - 1, L] out := by
    rw [Turing.MultiTapeTM.runFrom_add, hcopyLast,
      Turing.MultiTapeTM.runFrom_one, hblankStep]
  have herase : ∀ k ≤ L,
      packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 1) ![tag, evWord, wWord, wWord]
          ![(0 : ℤ), 0, (L : ℤ) - 1, L] out) k =
        packCallTM_cfg input p (some 1) ![tag, evWord, List.take (L - k) wWord, wWord]
          ![(0 : ℤ), 0, ((L - k : ℕ) : ℤ) - 1, L] out := by
    intro k hk
    simpa [L, List.take_length] using
      (packCallTM_headRanges_w_erase_profile
        input p tag evWord wWord out L le_rfl k hk)
  have hfinishStep : packCallTM_machine.step
      (packCallTM_cfg input p (some 1) ![tag, evWord, [], wWord]
        ![(0 : ℤ), 0, -1, L] out) =
      packCallTM_cfg input p (some 2) ![tag, evWord, [], wWord]
        ![(0 : ℤ), 0, 0, L] out := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · funext i
      fin_cases i <;>
        simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · funext i
      fin_cases i <;>
        simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
    · simp [packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
  have hlast : packCallTM_machine.runFrom cfg0 (2 * L + 2) =
      packCallTM_cfg input p (some 2) ![tag, evWord, [], wWord]
        ![(0 : ℤ), 0, 0, L] out := by
    have htime : 2 * L + 2 = (L + 1) + (L + 1) := by omega
    have heraseLast : packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 1) ![tag, evWord, wWord, wWord]
          ![(0 : ℤ), 0, (L : ℤ) - 1, L] out) L =
        packCallTM_cfg input p (some 1) ![tag, evWord, [], wWord]
          ![(0 : ℤ), 0, -1, L] out := by
      simpa using herase L le_rfl
    rw [htime, Turing.MultiTapeTM.runFrom_add, hphaseStart,
      Turing.MultiTapeTM.runFrom_add, heraseLast,
      Turing.MultiTapeTM.runFrom_one, hfinishStep]
  intro n hn
  change inRange (packCallTM_machine.runFrom cfg0 n)
  have hnBound : n ≤ 2 * L + 2 := by simpa [L, wWord] using hn
  by_cases hnCopy : n ≤ L
  · rw [hcopy n hnCopy]
    simp [inRange, packCallTM_cfg, Finset.mem_Icc, payload, L]; omega
  · by_cases hnFinal : 2 * L + 2 ≤ n
    · have hne : 2 * L + 2 = n := by omega
      rw [← hne, hlast]
      simp [inRange, packCallTM_cfg, Finset.mem_Icc, payload, L]; omega
    · have hnPhase : L + 1 ≤ n := by omega
      have hnPhase' : n ≤ (L + 1) + L := by omega
      let k := n - (L + 1)
      have hk : k ≤ L := by dsimp [k]; omega
      have htime : n = (L + 1) + k := by dsimp [k]; omega
      rw [htime, Turing.MultiTapeTM.runFrom_add, hphaseStart, herase k hk]
      simp [inRange, packCallTM_cfg, Finset.mem_Icc, payload, L]; omega

/-- The first `j` symbols of a source list have been copied in state 3. -/
private theorem packCallTM_headRanges_u_copyPrefix (input : List Bool)
    (p : Fin (input.length + 2)) (srcPrefix src : List Bool) (ev dst : List Bool)
    (out : List Bool) :
    ∀ j ≤ src.length,
      packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 3) ![srcPrefix ++ src, ev, [], dst]
          ![(srcPrefix.length : ℤ), 0, 0, dst.length] out) j =
      packCallTM_cfg input p (some 3) ![srcPrefix ++ src, ev, [], dst ++ List.take j src]
        ![(srcPrefix.length : ℤ) + j, 0, 0, dst.length + j] out := by
  intro j hj
  induction src generalizing srcPrefix dst j with
  | nil =>
      have hj0 : j = 0 := by simpa using hj
      subst j
      simp [Turing.MultiTapeTM.runFrom, packCallTM_cfg]
  | cons b tail ih =>
      cases j with
      | zero => simp [Turing.MultiTapeTM.runFrom, packCallTM_cfg]
      | succ j =>
          have hj' : j ≤ tail.length := by simpa using hj
          rw [show j + 1 = 1 + j by omega, Turing.MultiTapeTM.runFrom_add,
            Turing.MultiTapeTM.runFrom_one,
            packCallTM_skipCopyEraseU_copyStep]
          have hstart :
              packCallTM_cfg input p (some 3)
                ![srcPrefix ++ [b] ++ tail, ev, [], dst ++ [b]]
                ![(srcPrefix.length : ℤ) + 1, 0, 0, dst.length + 1] out =
              packCallTM_cfg input p (some 3)
                ![(srcPrefix ++ [b]) ++ tail, ev, [], dst ++ [b]]
                ![((srcPrefix ++ [b]).length : ℤ), 0, 0, (dst ++ [b]).length] out := by
            apply Turing.Cfg.ext
            · rfl
            · rfl
            · funext i z
              fin_cases i <;> simp [packCallTM_cfg, List.append_assoc]
            · funext i
              fin_cases i <;> simp [packCallTM_cfg, List.length_append]
            · rfl
          have htake : List.take (1 + j) (b :: tail) = b :: List.take j tail := by
            rw [show 1 + j = j + 1 by omega]
            simp
          rw [hstart, ih (srcPrefix ++ [b]) (dst ++ [b]) j hj']
          apply Turing.Cfg.ext
          · rfl
          · rfl
          · funext i z
            fin_cases i <;> simp [packCallTM_cfg, List.append_assoc, htake]
          · funext i
            fin_cases i <;> simp [packCallTM_cfg, List.length_append] <;> omega
          · rfl

/-- After erasing `j` symbols from the right, the source consists of its remaining prefix. -/
private theorem packCallTM_headRanges_u_erasePrefix (input : List Bool)
    (p : Fin (input.length + 2)) (src : List Bool) (ev dst : List Bool) (out : List Bool) :
    ∀ j ≤ src.length,
      packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 4) ![src, ev, [], dst]
          ![(src.length : ℤ) - 1, 0, 0, dst.length] out) j =
      packCallTM_cfg input p (some 4) ![List.take (src.length - j) src, ev, [], dst]
        ![(src.length : ℤ) - 1 - j, 0, 0, dst.length] out := by
  intro j hj
  induction src using List.reverseRecOn generalizing j with
  | nil =>
      have hj0 : j = 0 := by simpa using hj
      subst j
      simp [Turing.MultiTapeTM.runFrom, packCallTM_cfg]
  | append_singleton pre b ih =>
      by_cases hj0 : j = 0
      · subst j
        simp only [Turing.MultiTapeTM.runFrom, Function.iterate_zero_apply,
          Nat.sub_zero, List.take_length]
        apply Turing.Cfg.ext
        · rfl
        · rfl
        · rfl
        · funext i
          fin_cases i <;> simp
        · rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hk : k ≤ pre.length := by
          simpa [List.length_append] using hj
        have hpos : ((pre ++ [b]).length : ℤ) - 1 = (pre.length : ℤ) := by
          simp only [List.length_append, List.length_singleton, Int.natCast_add]
          omega
        rw [show Nat.succ k = 1 + k by omega, Turing.MultiTapeTM.runFrom_add,
          Turing.MultiTapeTM.runFrom_one, hpos,
          packCallTM_skipCopyEraseU_eraseStep]
        rw [ih k hk]
        have htake' :
            List.take ((pre ++ [b]).length - (1 + k)) (pre ++ [b]) =
              List.take (pre.length - k) pre := by
          rw [List.length_append, List.length_singleton]
          have hlen : pre.length + 1 - (1 + k) = pre.length - k := by omega
          rw [hlen, List.take_append_of_le_length (by omega : pre.length - k ≤ pre.length)]
        rw [htake']
        apply Turing.Cfg.ext
        · rfl
        · rfl
        · funext i z
          fin_cases i <;> simp [packCallTM_cfg]
        · funext i
          fin_cases i <;>
            simp [packCallTM_cfg]; omega
        · rfl

/-- While skipping the state tag
and copying and erasing `delimit u`, every work head stays in its final allotted interval. -/
private theorem packCallTM_headRanges_u (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    ∀ n ≤ 2 * (Cslib.Encoding.delimit u).length + 4,
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 2)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], Cslib.Encoding.delimit w]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length]
                out) n).workTapePos 0
          ∈ Finset.Icc (-1 : ℤ) ((true :: Cslib.Encoding.delimit u).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 2)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], Cslib.Encoding.delimit w]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length]
                out) n).workTapePos 1
          ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 2)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], Cslib.Encoding.delimit w]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length]
                out) n).workTapePos 2
          ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit w).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 2)
          ![true :: Cslib.Encoding.delimit u,
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], Cslib.Encoding.delimit w]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit w).length]
                out) n).workTapePos 3
          ∈ Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length : ℤ) := by
  let uWord := Cslib.Encoding.delimit u
  let wWord := Cslib.Encoding.delimit w
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let src := true :: uWord
  let m := uWord.length
  let l := wWord.length
  let payload := wWord ++ (uWord ++ evWord)
  let cfg0 := packCallTM_cfg input p (some 2) ![src, evWord, [], wWord]
    ![(0 : ℤ), 0, 0, l] out
  let cfg1 := packCallTM_cfg input p (some 3) ![src, evWord, [], wWord]
    ![(1 : ℤ), 0, 0, l] out
  let cfg2 := packCallTM_cfg input p (some 4) ![src, evWord, [], wWord ++ uWord]
    ![(m : ℤ), 0, 0, (wWord ++ uWord).length] out
  let cfg3 := packCallTM_cfg input p (some 5) ![[], evWord, [], wWord ++ uWord]
    ![(0 : ℤ), 0, 0, (wWord ++ uWord).length] out
  have htaglen : src.length = m + 1 := by simp [src, m]
  have hprefLen : (wWord ++ uWord).length = l + m := by
    simp [l, m, List.length_append]
  have hpayloadLen : payload.length = l + m + evWord.length := by
    simp [payload, l, m, List.length_append, Nat.add_assoc]
  have hprefLe : (wWord ++ uWord).length ≤ payload.length := by
    rw [hprefLen, hpayloadLen]
    omega
  have hprefCast : ((wWord ++ uWord).length : ℤ) ≤ (payload.length : ℤ) := by
    exact_mod_cast hprefLe
  have hLM : (l : ℤ) + (m : ℤ) ≤ (payload.length : ℤ) := by
    simpa [hprefLen, Int.natCast_add] using hprefCast
  have hLLe : (l : ℤ) ≤ (payload.length : ℤ) := by omega
  have hskip : packCallTM_machine.runFrom cfg0 1 = cfg1 := by
    simpa [cfg0, cfg1, src, evWord, wWord, l] using
      (packCallTM_skipCopyEraseU_skipTag input p u w ev out)
  have hcopy : packCallTM_machine.runFrom cfg1 (m + 1) = cfg2 := by
    simpa [cfg1, cfg2, src, m, l, evWord, wWord, List.singleton_append,
      List.length_append] using
      (packCallTM_skipCopyEraseU_copyLoop input p [true] uWord evWord wWord out)
  have herase : packCallTM_machine.runFrom cfg2 (m + 2) = cfg3 := by
    simpa [cfg2, cfg3, src, m, evWord, wWord, List.length_cons] using
      (packCallTM_skipCopyEraseU_eraseLoop input p src evWord
        (wWord ++ uWord) out)
  have hcopyEnd : packCallTM_machine.runFrom cfg0 (m + 2) = cfg2 := by
    calc
      packCallTM_machine.runFrom cfg0 (m + 2) =
          packCallTM_machine.runFrom cfg0 (1 + (m + 1)) := by congr 1; omega
      _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 1) (m + 1) :=
        by rw [Turing.MultiTapeTM.runFrom_add]
      _ = packCallTM_machine.runFrom cfg1 (m + 1) := by rw [hskip]
      _ = cfg2 := hcopy
  change ∀ n ≤ 2 * m + 4,
    (packCallTM_machine.runFrom cfg0 n).workTapePos 0 ∈
        Finset.Icc (-1 : ℤ) (src.length : ℤ) ∧
      (packCallTM_machine.runFrom cfg0 n).workTapePos 1 ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
      (packCallTM_machine.runFrom cfg0 n).workTapePos 2 ∈ Finset.Icc (-1 : ℤ) (l : ℤ) ∧
      (packCallTM_machine.runFrom cfg0 n).workTapePos 3 ∈
        Finset.Icc (-1 : ℤ) (payload.length : ℤ)
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    have hrun : packCallTM_machine.runFrom cfg0 0 = cfg0 := by
      simp [Turing.MultiTapeTM.runFrom]
    rw [hrun]
    simp [cfg0, packCallTM_cfg, Finset.mem_Icc, src, l, payload, wWord, uWord,
      List.length_append]; omega
  · have hnpos : 1 ≤ n := by omega
    by_cases hncopy : n ≤ m + 1
    · let j := n - 1
      have hj : j ≤ m := by dsimp [j]; omega
      have hntime : n = 1 + j := by dsimp [j]; omega
      have hrun1 : packCallTM_machine.runFrom cfg1 j =
          packCallTM_cfg input p (some 3) ![src, evWord, [], wWord ++ List.take j uWord]
            ![(1 : ℤ) + j, 0, 0, l + j] out := by
        simpa [cfg1, src, evWord, wWord, l] using
          (packCallTM_headRanges_u_copyPrefix input p [true] uWord
            evWord wWord out j hj)
      have hrun : packCallTM_machine.runFrom cfg0 n =
          packCallTM_cfg input p (some 3) ![src, evWord, [], wWord ++ List.take j uWord]
            ![(1 : ℤ) + j, 0, 0, l + j] out := by
        calc
          packCallTM_machine.runFrom cfg0 n =
              packCallTM_machine.runFrom cfg0 (1 + j) := by rw [hntime]
          _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 1) j :=
            by rw [Turing.MultiTapeTM.runFrom_add]
          _ = packCallTM_machine.runFrom cfg1 j := by rw [hskip]
          _ = _ := hrun1
      rw [hrun]
      simp only [Int.reduceNeg, packCallTM_cfg, Fin.isValue, Matrix.cons_val_zero,
        Finset.mem_Icc, Matrix.cons_val_one, Left.neg_nonpos_iff, zero_le_one,
        Nat.ofNat_nonneg, and_self, Matrix.cons_val, Nat.cast_nonneg, true_and]
      have hsrc : (src.length : ℤ) = (m : ℤ) + 1 := by
        simp [src, m]
      have hjCast : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hj
      have hL : (l : ℤ) + (j : ℤ) ≤ (payload.length : ℤ) := by omega
      omega
    · have hnotcopy : m + 1 < n := by omega
      by_cases hnEndCopy : n = m + 2
      · subst n
        rw [hcopyEnd]
        simp only [Int.reduceNeg, packCallTM_cfg, Fin.isValue, List.length_append,
          Nat.cast_add, Matrix.cons_val_zero, Finset.mem_Icc, Int.neg_ofNat_le_natCast,
          Nat.cast_le, true_and, Matrix.cons_val_one, Left.neg_nonpos_iff, zero_le_one,
          Nat.ofNat_nonneg, and_self, Matrix.cons_val, Nat.cast_nonneg, cfg2]
        have hsrc : (src.length : ℤ) = (m : ℤ) + 1 := by
          simp [src, m]
        omega
      · by_cases hnEnd : n = 2 * m + 4
        · subst n
          have htime : 2 * m + 4 = (m + 2) + (m + 2) := by omega
          rw [htime, Turing.MultiTapeTM.runFrom_add, hcopyEnd, herase]
          simp only [Int.reduceNeg, packCallTM_cfg, Fin.isValue, List.length_append,
            Nat.cast_add, Matrix.cons_val_zero, Finset.mem_Icc, Left.neg_nonpos_iff,
            zero_le_one, Nat.cast_nonneg, and_self, Matrix.cons_val_one, Nat.ofNat_nonneg,
            Matrix.cons_val, true_and, cfg3]
          have hsrc : (src.length : ℤ) = (m : ℤ) + 1 := by
            simp [src, m]
          omega
        · let j := n - (m + 2)
          have hjpos : 1 ≤ j := by dsimp [j]; omega
          have hj : j ≤ m + 1 := by dsimp [j]; omega
          have hntime : n = (m + 2) + j := by dsimp [j]; omega
          have hrun1 : packCallTM_machine.runFrom cfg2 j =
              packCallTM_cfg input p (some 4)
                ![List.take (src.length - j) src, evWord, [], wWord ++ uWord]
                ![(src.length : ℤ) - 1 - j, 0, 0, (wWord ++ uWord).length] out := by
            have hjSrc : j ≤ src.length := by simpa [src, m] using hj
            simpa [cfg2, src, m, List.length_cons, Int.natCast_add] using
              (packCallTM_headRanges_u_erasePrefix input p src evWord
                (wWord ++ uWord) out j hjSrc)
          have hrun : packCallTM_machine.runFrom cfg0 n =
              packCallTM_cfg input p (some 4)
                ![List.take (src.length - j) src, evWord, [], wWord ++ uWord]
                ![(src.length : ℤ) - 1 - j, 0, 0, (wWord ++ uWord).length] out := by
            calc
              packCallTM_machine.runFrom cfg0 n =
                  packCallTM_machine.runFrom cfg0 ((m + 2) + j) := by rw [hntime]
              _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 (m + 2)) j :=
                by rw [Turing.MultiTapeTM.runFrom_add]
              _ = packCallTM_machine.runFrom cfg2 j := by rw [hcopyEnd]
              _ = _ := hrun1
          rw [hrun]
          simp only [Int.reduceNeg, packCallTM_cfg, Fin.isValue, List.length_append,
            Nat.cast_add, Matrix.cons_val_zero, Finset.mem_Icc, neg_le_sub_iff_le_add,
            sub_add_cancel, Nat.cast_le, tsub_le_iff_right, Matrix.cons_val_one,
            Left.neg_nonpos_iff, zero_le_one, Nat.ofNat_nonneg, and_self, Matrix.cons_val,
            Nat.cast_nonneg, true_and]
          have hsrc : (src.length : ℤ) = (m : ℤ) + 1 := by
            simp [src, m]
          have hjCast : (j : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast hj
          omega

/-- While copying and erasing
the encoded event, every work head stays in its final allotted interval. -/
private theorem packCallTM_headRanges_event (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    ∀ n ≤ 2 * (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length + 2,
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 5)
          ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [],
            Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length]
                out) n).workTapePos 0
          ∈ Finset.Icc (-1 : ℤ) ((true :: Cslib.Encoding.delimit u).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 5)
          ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [],
            Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length]
                out) n).workTapePos 1
          ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 5)
          ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [],
            Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length]
                out) n).workTapePos 2
          ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit w).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 5)
          ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [],
            Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++ Cslib.Encoding.delimit u).length]
                out) n).workTapePos 3
          ∈ Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length : ℤ) := by
  cases ev with
  | none =>
      intro n hn
      have hn' : n ≤ 2 := by simpa using hn
      interval_cases n <;>
        simp [Turing.MultiTapeTM.runFrom,
          Turing.MultiTapeTM.encSilentOption, Turing.MultiTapeTM.step_of_state,
          Turing.tapeOfList_zero,
          packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols] <;> omega
  | some b =>
      intro n hn
      have hlen : (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool
          (some b)).length = 2 := by simp
      have hn' : n ≤ 6 := by simpa [hlen] using hn
      have hread0 : Turing.tapeOfList [true, b] 0 = some true := by simp [Turing.tapeOfList]
      have hread1 : Turing.tapeOfList [true, b] 1 = some b := by simp [Turing.tapeOfList]
      have hread2 : Turing.tapeOfList [true, b] 2 = none := by simp [Turing.tapeOfList]
      have hreadNeg : Turing.tapeOfList [true, b] (-1 : ℤ) = none := by
        change Turing.tapeOfList [true, b] (Int.negSucc 0) = none
        exact Turing.tapeOfList_negSucc _ _
      interval_cases n <;>
        simp [Turing.MultiTapeTM.runFrom,
          Turing.MultiTapeTM.encSilentOption,
          Turing.MultiTapeTM.encBool_apply, Turing.MultiTapeTM.step_of_state,
          hread0, hread1, hread2, hreadNeg,
          packCallTM_cfg, packCallTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.Cfg.workTapeSymbols] <;> omega

/-- While rewinding the completed
call word, every work head stays in its final allotted interval. -/
private theorem packCallTM_headRanges_rewind (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    ∀ n ≤ (Cslib.Encoding.delimit w ++
      (Cslib.Encoding.delimit u ++
        Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length + 2,
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 7)
          ![[], [], [], Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length]
                out) n).workTapePos 0
          ∈ Finset.Icc (-1 : ℤ) ((true :: Cslib.Encoding.delimit u).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 7)
          ![[], [], [], Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length]
                out) n).workTapePos 1
          ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 7)
          ![[], [], [], Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length]
                out) n).workTapePos 2
          ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit w).length : ℤ) ∧
      (packCallTM_machine.runFrom
        (packCallTM_cfg input p (some 7)
          ![[], [], [], Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
          ![(0 : ℤ), 0, 0,
            (Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length]
                out) n).workTapePos 3
          ∈ Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit w ++
              (Cslib.Encoding.delimit u ++
                Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length : ℤ) := by
  let wWord := Cslib.Encoding.delimit w
  let uWord := Cslib.Encoding.delimit u
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let payload := wWord ++ (uWord ++ evWord)
  let L := payload.length
  let cfg₇ := packCallTM_cfg input p (some 7) ![[], [], [], payload]
    ![(0 : ℤ), 0, 0, L] out
  let cfg₈ := packCallTM_cfg input p (some 8) ![[], [], [], payload]
    ![(0 : ℤ), 0, 0, (L : ℤ) - 1] out
  change ∀ n ≤ L + 2,
    (packCallTM_machine.runFrom cfg₇ n).workTapePos 0 ∈
        Finset.Icc (-1 : ℤ) ((true :: uWord).length : ℤ) ∧
    (packCallTM_machine.runFrom cfg₇ n).workTapePos 1 ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
    (packCallTM_machine.runFrom cfg₇ n).workTapePos 2 ∈ Finset.Icc (-1 : ℤ) (wWord.length : ℤ) ∧
    (packCallTM_machine.runFrom cfg₇ n).workTapePos 3 ∈ Finset.Icc (-1 : ℤ) (L : ℤ)
  have hfirst : packCallTM_machine.runFrom cfg₇ 1 = cfg₈ := by
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    simp only [packCallTM_machine, Turing.MultiTapeTM.tr_ofTr]
    apply Turing.Cfg.ext
    · simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
    · simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
    · funext i z
      by_cases hi : i.val = 3 <;>
        simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply, hi]
    · funext i
      fin_cases i <;> simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
      omega
    · simp [cfg₇, cfg₈, packCallTM_cfg, Turing.Action.apply]
  have hscan : ∀ n ≤ L,
      packCallTM_machine.runFrom cfg₈ n =
        packCallTM_cfg input p (some 8) ![[], [], [], payload]
          ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - n] out := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [cfg₈, Turing.MultiTapeTM.runFrom]
    | succ n ih =>
        intro hn
        have hnL : n < L := by omega
        have hsym : Turing.tapeOfList payload ((L : ℤ) - 1 - n) =
            some (payload[L - 1 - n]'(by omega)) := by
          rw [show (L : ℤ) - 1 - n = ((L - 1 - n : ℕ) : ℤ) by omega,
            Turing.tapeOfList_ofNat]
          exact List.getElem?_eq_getElem (by omega)
        have hread :
            (packCallTM_cfg input p (some 8) ![[], [], [], payload]
              ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - n] out).workTapeSymbols 3 =
              some (payload[L - 1 - n]'(by omega)) := by
          simp [packCallTM_cfg, Turing.Cfg.workTapeSymbols, hsym]
        rw [Turing.MultiTapeTM.runFrom_succ, ih (by omega),
          Turing.MultiTapeTM.step_of_state rfl]
        simp only [packCallTM_machine, Turing.MultiTapeTM.tr_ofTr]
        rw [hread]
        apply Turing.Cfg.ext
        · simp [packCallTM_cfg, Turing.Action.apply]
        · simp [packCallTM_cfg, Turing.Action.apply]
        · funext i z
          by_cases hi : i.val = 3 <;>
            simp [packCallTM_cfg, Turing.Action.apply, hi]
        · funext i
          fin_cases i <;> simp [packCallTM_cfg, Turing.Action.apply]
          omega
        · simp [packCallTM_cfg, Turing.Action.apply]
  intro n hn
  have hnL : n ≤ L + 2 := by simpa [L, payload, wWord, uWord, evWord] using hn
  by_cases hn0 : n = 0
  · subst n
    simp [cfg₇, packCallTM_cfg, Finset.mem_Icc, Turing.MultiTapeTM.runFrom]
    omega
  · by_cases hlast : n = L + 2
    · subst n
      have hfinal := packCallTM_rewindCall input p u w ev out
      have hfinal' : packCallTM_machine.runFrom cfg₇ (L + 2) =
          Turing.MultiTapeTM.wordsCfgAt input p none ![[], [], [], payload] out := by
        simpa [cfg₇, payload, L, wWord, uWord, evWord] using hfinal
      rw [hfinal']
      simp [Finset.mem_Icc, Turing.MultiTapeTM.wordsCfgAt]; omega
    · have hmid : n ≤ L + 1 := by omega
      have hnpos : 1 ≤ n := by omega
      let j := n - 1
      have hnEq : n = 1 + j := by dsimp [j]; omega
      have hrun : packCallTM_machine.runFrom cfg₇ n =
          packCallTM_cfg input p (some 8) ![[], [], [], payload]
            ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - j] out := by
        calc
          packCallTM_machine.runFrom cfg₇ n =
              packCallTM_machine.runFrom cfg₇ (1 + j) := by rw [hnEq]
          _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg₇ 1) j := by
            rw [Turing.MultiTapeTM.runFrom_add]
          _ = packCallTM_machine.runFrom cfg₈ j := by rw [hfirst]
          _ = packCallTM_cfg input p (some 8) ![[], [], [], payload]
              ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - j] out := hscan j (by dsimp [j]; omega)
      rw [hrun]
      simp [packCallTM_cfg, Finset.mem_Icc]; dsimp [j]; omega

/-- All four heads stay in their respective
intervals throughout the complete run, which gives the summed space bound. -/
private theorem packCallTM_headRanges (input : List Bool)
    (p : Fin (input.length + 2)) (u w : List Bool) (ev : Option Bool) (out : List Bool) :
    ∀ c ∈ (Turing.MultiTapeNTM.RunPath.ofDeterministic packCallTM_machine
      (Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
        ![true :: Cslib.Encoding.delimit u,
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          Cslib.Encoding.delimit w, []] out)
      (12 * (w.length + u.length + 4))),
      c.workTapePos 0 ∈ Finset.Icc (-1 : ℤ) ((true :: Cslib.Encoding.delimit u).length : ℤ) ∧
      c.workTapePos 1 ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
      c.workTapePos 2 ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit w).length : ℤ) ∧
      c.workTapePos 3 ∈ Finset.Icc (-1 : ℤ)
        ((Cslib.Encoding.delimit w ++
          (Cslib.Encoding.delimit u ++
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)).length : ℤ) := by
  let wWord := Cslib.Encoding.delimit w
  let uWord := Cslib.Encoding.delimit u
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let payload := wWord ++ (uWord ++ evWord)
  let cfg0 := Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
    ![true :: uWord, evWord, wWord, []] out
  let cfg1 := packCallTM_cfg input p (some 2)
    ![true :: uWord, evWord, [], wWord] ![(0 : ℤ), 0, 0, wWord.length] out
  let callPrefix := wWord ++ uWord
  let cfg2 := packCallTM_cfg input p (some 5)
    ![[], evWord, [], callPrefix] ![(0 : ℤ), 0, 0, callPrefix.length] out
  let cfg3 := packCallTM_cfg input p (some 7)
    ![[], [], [], payload] ![(0 : ℤ), 0, 0, payload.length] out
  let cfg4 := Turing.MultiTapeTM.wordsCfgAt input p (none : Option (Fin 9))
    ![[], [], [], payload] out
  let t1 := 2 * wWord.length + 2
  let t2 := 2 * uWord.length + 4
  let t3 := 2 * evWord.length + 2
  let t4 := payload.length + 2
  let total := t1 + (t2 + (t3 + t4))
  let base := t1 + (t2 + t3)
  let inRange := fun (c : Turing.Cfg 4 Bool (Fin 9) input) =>
    c.workTapePos 0 ∈ Finset.Icc (-1 : ℤ) ((true :: uWord).length : ℤ) ∧
    c.workTapePos 1 ∈ Finset.Icc (-1 : ℤ) (2 : ℤ) ∧
    c.workTapePos 2 ∈ Finset.Icc (-1 : ℤ) (wWord.length : ℤ) ∧
    c.workTapePos 3 ∈ Finset.Icc (-1 : ℤ) (payload.length : ℤ)
  have h1 := packCallTM_copyEraseW input p u w ev out
  have h2 := packCallTM_skipCopyEraseU input p u w ev out
  have h3 := packCallTM_copyEraseEvent input p u w ev out
  have h4 := packCallTM_rewindCall input p u w ev out
  have h1run : packCallTM_machine.runFrom cfg0 t1 = cfg1 := by
    simpa [cfg0, cfg1, t1, wWord, uWord, evWord] using h1
  have h2run : packCallTM_machine.runFrom cfg1 t2 = cfg2 := by
    simpa [cfg1, cfg2, t2, callPrefix, wWord, uWord, evWord] using h2
  have h3run : packCallTM_machine.runFrom cfg2 t3 = cfg3 := by
    simpa [cfg2, cfg3, t3, callPrefix, wWord, uWord, evWord, payload] using h3
  have h4run : packCallTM_machine.runFrom cfg3 t4 = cfg4 := by
    simpa [cfg3, cfg4, t4, wWord, uWord, evWord, payload] using h4
  have htotal : total ≤ 12 * (w.length + u.length + 4) := by
    have he : evWord.length ≤ 2 := by
      cases ev <;> simp [evWord]
    have hw : wWord.length = 2 * w.length + 1 := by simp [wWord]
    have hu : uWord.length = 2 * u.length + 1 := by simp [uWord]
    have hpay : payload.length = wWord.length + uWord.length + evWord.length := by
      simp [payload, List.length_append, Nat.add_assoc]
    dsimp [total, t1, t2, t3, t4]
    rw [hw, hu, hpay]
    omega
  have htotalrun : packCallTM_machine.runFrom cfg0 total = cfg4 := by
    calc
      packCallTM_machine.runFrom cfg0 total =
          packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 t1)
            (t2 + (t3 + t4)) := by
          change packCallTM_machine.runFrom cfg0 (t1 + (t2 + (t3 + t4))) = _
          rw [Turing.MultiTapeTM.runFrom_add]
      _ = packCallTM_machine.runFrom cfg1 (t2 + (t3 + t4)) := by rw [h1run]
      _ = packCallTM_machine.runFrom
            (packCallTM_machine.runFrom cfg1 t2) (t3 + t4) := by
          rw [Turing.MultiTapeTM.runFrom_add]
      _ = packCallTM_machine.runFrom cfg2 (t3 + t4) := by rw [h2run]
      _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg2 t3) t4 := by
          rw [Turing.MultiTapeTM.runFrom_add]
      _ = packCallTM_machine.runFrom cfg3 t4 := by rw [h3run]
      _ = cfg4 := h4run
  have hbound : ∀ n ≤ 12 * (w.length + u.length + 4),
      inRange (packCallTM_machine.runFrom cfg0 n) := by
    intro n hn
    have hphase1 := packCallTM_headRanges_w input p u w ev out
    have hphase2 := packCallTM_headRanges_u input p u w ev out
    have hphase3 := packCallTM_headRanges_event input p u w ev out
    have hphase4 := packCallTM_headRanges_rewind input p u w ev out
    by_cases hn1 : n ≤ t1
    · simpa [inRange, cfg0, wWord, uWord, evWord, payload] using hphase1 n hn1
    · by_cases hn2 : n ≤ t1 + t2
      · have hnEq : n = t1 + (n - t1) := by omega
        have hm : n - t1 ≤ t2 := by omega
        rw [hnEq, Turing.MultiTapeTM.runFrom_add, h1run]
        simpa [inRange, cfg1, wWord, uWord, evWord, payload] using hphase2 (n - t1) hm
      · by_cases hn3 : n ≤ base
        · have hnEq : n = t1 + (t2 + (n - (t1 + t2))) := by omega
          have hm : n - (t1 + t2) ≤ t3 := by dsimp [base] at hn3; omega
          rw [hnEq, Turing.MultiTapeTM.runFrom_add, h1run,
            Turing.MultiTapeTM.runFrom_add, h2run]
          simpa [inRange, cfg2, callPrefix, wWord, uWord, evWord, payload] using
            hphase3 (n - (t1 + t2)) hm
        · by_cases hn4 : n ≤ total
          · have hnEq : n = t1 + (t2 + (t3 + (n - base))) := by
              dsimp [base]
              omega
            have hm : n - base ≤ t4 := by
              dsimp [base, total] at hn4 ⊢
              omega
            rw [hnEq, Turing.MultiTapeTM.runFrom_add, h1run,
              Turing.MultiTapeTM.runFrom_add, h2run,
              Turing.MultiTapeTM.runFrom_add, h3run]
            simpa [inRange, cfg3, wWord, uWord, evWord, payload] using hphase4 (n - base) hm
          · have hnTotal : total ≤ n := by omega
            have hfinal : packCallTM_machine.runFrom cfg0 n = cfg4 := by
              calc
                packCallTM_machine.runFrom cfg0 n =
                    packCallTM_machine.runFrom cfg0 total :=
                  Turing.MultiTapeTM.runFrom_eq_of_halt packCallTM_machine cfg0
                    hnTotal (by rw [htotalrun]; simp [cfg4])
                _ = cfg4 := htotalrun
            rw [hfinal]
            simp [inRange, cfg4, payload, Finset.mem_Icc]; omega
  intro c hc
  rcases RelSeries.mem_def.mp hc with ⟨i, hi⟩
  have hci : c = packCallTM_machine.runFrom cfg0 i.val := by
    rw [← hi]
    exact Turing.MultiTapeTM.runPath_apply_eq_runFrom _ i
  rw [hci]
  have hiBound : i.val ≤ 12 * (w.length + u.length + 4) := by
    have hiLt : i.val < 12 * (w.length + u.length + 4) + 1 := by
      simpa [Turing.MultiTapeNTM.RunPath.ofDeterministic] using i.isLt
    omega
  exact hbound i.val hiBound

/-- The input-framing gadget: a finite-state four-tape machine that moves `delimit w`, then
`delimit u` (after its leading tag), then the encoded event onto the call tape, clearing the
three source tapes and returning all heads to `0`, in linear time and space. -/
theorem packCallTM : ∃ (PackState : Type) (_ : Fintype PackState)
    (tm : Turing.MultiTapeTM 4 Bool PackState),
    ∀ {inp : List Bool} (u w : List Bool) (ev : Option Bool) (pos : ℕ),
      Turing.MultiTapeTM.TransformsWordsAt tm inp pos pos
        ![true :: Cslib.Encoding.delimit u,
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          Cslib.Encoding.delimit w, []]
        ![[], [], [],
          Cslib.Encoding.delimit w ++
            (Cslib.Encoding.delimit u ++
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)]
        []
        (12 * (w.length + u.length + 4))
        (4 * (w.length + u.length + 5)) := by
  refine ⟨Fin 9, inferInstance, packCallTM_machine, ?_⟩
  intro inp u w ev pos
  unfold Turing.MultiTapeTM.TransformsWordsAt
  intro input p ws out hpre
  rcases hpre with ⟨rfl, hp, rfl⟩
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let wWord := Cslib.Encoding.delimit w
  let uWord := Cslib.Encoding.delimit u
  let callPrefix := wWord ++ uWord
  let payload := wWord ++ (uWord ++ evWord)
  let cfg0 := Turing.MultiTapeTM.wordsCfgAt input p (some packCallTM_machine.q₀)
    ![true :: uWord, evWord, wWord, []] out
  let cfg1 := packCallTM_cfg input p (some 2)
    ![true :: uWord, evWord, [], wWord]
    ![(0 : ℤ), 0, 0, wWord.length] out
  let cfg2 := packCallTM_cfg input p (some 5)
    ![[], evWord, [], callPrefix]
    ![(0 : ℤ), 0, 0, callPrefix.length] out
  let cfg3 := packCallTM_cfg input p (some 7)
    ![[], [], [], payload]
    ![(0 : ℤ), 0, 0, payload.length] out
  let cfg4 := Turing.MultiTapeTM.wordsCfgAt input p (none : Option (Fin 9))
    ![[], [], [], payload] out
  let t1 := 2 * wWord.length + 2
  let t2 := 2 * uWord.length + 4
  let t3 := 2 * evWord.length + 2
  let t4 := payload.length + 2
  have h1 := packCallTM_copyEraseW input p u w ev out
  have h2 := packCallTM_skipCopyEraseU input p u w ev out
  have h3 := packCallTM_copyEraseEvent input p u w ev out
  have h4 := packCallTM_rewindCall input p u w ev out
  have htotal : t1 + (t2 + (t3 + t4)) ≤ 12 * (w.length + u.length + 4) := by
    have he : evWord.length ≤ 2 := by
      cases ev <;> simp [evWord]
    have hw : wWord.length = 2 * w.length + 1 := by simp [wWord]
    have hu : uWord.length = 2 * u.length + 1 := by simp [uWord]
    have hpay : payload.length = wWord.length + uWord.length + evWord.length := by
      simp [payload, List.length_append, Nat.add_assoc]
    dsimp [t1, t2, t3, t4]
    rw [hw, hu, hpay]
    omega
  have hrun : packCallTM_machine.runFrom cfg0
      (12 * (w.length + u.length + 4)) = cfg4 := by
    have hrun' : packCallTM_machine.runFrom cfg0 (t1 + (t2 + (t3 + t4))) = cfg4 := by
      calc
        packCallTM_machine.runFrom cfg0 (t1 + (t2 + (t3 + t4))) =
            packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 t1)
              (t2 + (t3 + t4)) := by rw [Turing.MultiTapeTM.runFrom_add]
        _ = packCallTM_machine.runFrom cfg1 (t2 + (t3 + t4)) := by
          have h1' : packCallTM_machine.runFrom cfg0 t1 = cfg1 := by
            simpa [cfg0, cfg1, t1, wWord, uWord, evWord] using h1
          rw [h1']
        _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg1 t2)
              (t3 + t4) := by rw [Turing.MultiTapeTM.runFrom_add]
        _ = packCallTM_machine.runFrom cfg2 (t3 + t4) := by
          have h2' : packCallTM_machine.runFrom cfg1 t2 = cfg2 := by
            simpa [cfg1, cfg2, t2, callPrefix, wWord, uWord, evWord] using h2
          rw [h2']
        _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg2 t3) t4 := by
              rw [Turing.MultiTapeTM.runFrom_add]
        _ = packCallTM_machine.runFrom cfg3 t4 := by
          have h3' : packCallTM_machine.runFrom cfg2 t3 = cfg3 := by
            simpa [cfg2, cfg3, t3, callPrefix, wWord, uWord, evWord, payload] using h3
          rw [h3']
        _ = cfg4 := by
          have h4' : packCallTM_machine.runFrom cfg3 t4 = cfg4 := by
            simpa [cfg3, cfg4, t4, wWord, uWord, evWord, payload] using h4
          exact h4'
    rw [Turing.MultiTapeTM.runFrom_eq_of_halt packCallTM_machine cfg0 htotal
      (by rw [hrun']; rfl)]
    exact hrun'
  have hranges := packCallTM_headRanges input p u w ev out
  let path := Turing.MultiTapeNTM.RunPath.ofDeterministic packCallTM_machine cfg0
    (12 * (w.length + u.length + 4))
  have hpositions : ∀ c ∈ path, ∀ i, c.workTapePos i ∈ (fun i : Fin 4 =>
      if i.val = 0 then Finset.Icc (-1) ((true :: uWord).length : ℤ)
      else if i.val = 1 then Finset.Icc (-1) (2 : ℤ)
      else if i.val = 2 then Finset.Icc (-1 : ℤ) (wWord.length : ℤ)
      else Finset.Icc (-1 : ℤ) (payload.length : ℤ)) i := by
    intro c hc i
    have hh := hranges c (by simpa [path, cfg0, wWord, uWord, evWord] using hc)
    rcases hh with ⟨h0, h1, h2, h3⟩
    fin_cases i
    · simpa [uWord] using h0
    · exact h1
    · simpa [wWord] using h2
    · simpa [payload, wWord, uWord, evWord] using h3
  have hspace := path.space_le_sum_card hpositions
  have hspaceBound : (∑ i : Fin 4, (if i.val = 0 then
        Finset.Icc (-1) ((true :: uWord).length : ℤ) else if i.val = 1 then
        Finset.Icc (-1) (2 : ℤ) else if i.val = 2 then
        Finset.Icc (-1) (wWord.length : ℤ) else
        Finset.Icc (-1) (payload.length : ℤ)).card) ≤
      4 * (w.length + u.length + 5) := by
    have he : evWord.length ≤ 2 := by
      cases ev <;> simp [evWord]
    have hw : wWord.length = 2 * w.length + 1 := by simp [wWord]
    have hu : uWord.length = 2 * u.length + 1 := by simp [uWord]
    have htag : (true :: uWord).length = uWord.length + 1 := by simp
    have hpay : payload.length = wWord.length + uWord.length + evWord.length := by
      simp [payload, List.length_append, Nat.add_assoc]
    rw [show (∑ i : Fin 4, (if i.val = 0 then
          Finset.Icc (-1 : ℤ) ((true :: uWord).length : ℤ) else if i.val = 1 then
          Finset.Icc (-1 : ℤ) (2 : ℤ) else if i.val = 2 then
          Finset.Icc (-1 : ℤ) (wWord.length : ℤ) else
          Finset.Icc (-1 : ℤ) (payload.length : ℤ)).card) =
        (Finset.Icc (-1 : ℤ) ((true :: uWord).length : ℤ)).card +
          (Finset.Icc (-1 : ℤ) (2 : ℤ)).card +
          (Finset.Icc (-1 : ℤ) (wWord.length : ℤ)).card +
          (Finset.Icc (-1 : ℤ) (payload.length : ℤ)).card by
        simp [Fin.sum_univ_succ]; ac_rfl]
    simp [Int.card_Icc, htag, hw, hu, hpay]
    omega
  have hspace' : path.space ≤ 4 * (w.length + u.length + 5) := hspace.trans hspaceBound
  refine ⟨p, ![[], [], [], payload], [], ?_, ?_, ?_⟩
  · simpa [cfg0, cfg4, List.append_nil, wWord, uWord, evWord, payload,
      packCallTM_machine] using hrun
  · exact ⟨rfl, hp, rfl, rfl⟩
  · simpa [path, cfg0, wWord, uWord, evWord, packCallTM_machine] using hspace'

private def unpackResTM_cfg (input : List Bool) (p : Fin (input.length + 2))
    (q : Option (Fin 9)) (ws : Fin 4 → List Bool) (heads : Fin 4 → ℤ)
    (out : List Bool) : Turing.Cfg 4 Bool (Fin 9) input :=
  ⟨q, p, fun i => Turing.tapeOfList (ws i), heads, out⟩

/-- The finite transition table used by `unpackResTM`: it frames the state, dispatches the
send/halt encodings, streams a halt output, and clears the result tape. -/
private def unpackResTM_machine : Turing.MultiTapeTM 4 Bool (Fin 9) :=
  Turing.MultiTapeTM.ofTr 0 fun q _ work =>
    match q.val with
    | 0 => ⟨0, fun i => if i.val = 0 then (some (some true), 1) else (none, 0), none,
        some 1⟩
    | 1 =>
      match work 3 with
      | some true => ⟨0, fun i =>
          if i.val = 0 then (some (some true), 1) else
          if i.val = 3 then (none, 1) else (none, 0), none, some 2⟩
      | some false => ⟨0, fun i =>
          if i.val = 0 then (some (some false), 0) else
          if i.val = 3 then (none, 1) else (none, 0), none, some 3⟩
      | none => ⟨0, fun _ => (none, 0), none, none⟩
    | 2 =>
      match work 3 with
      | some b => ⟨0, fun i =>
          if i.val = 0 then (some (some b), 1) else
          if i.val = 3 then (none, 1) else (none, 0), none, some 1⟩
      | none => ⟨0, fun _ => (none, 0), none, none⟩
    | 3 =>
      match work 0 with
      | some _ => ⟨0, fun i => if i.val = 0 then (none, -1) else (none, 0), none,
          some 3⟩
      | none => ⟨0, fun i => if i.val = 0 then (none, 1) else (none, 0), none,
          some 4⟩
    | 4 => ⟨0, fun i => if i.val = 3 then (none, 1) else (none, 0), none, some 5⟩
    | 5 =>
      match work 3 with
      | some false => ⟨0, fun i => if i.val = 3 then (none, 1) else (none, 0), none,
          some 6⟩
      | some true => ⟨0, fun i =>
          if i.val = 1 then (some (some true), 0) else
          if i.val = 3 then (none, 1) else (none, 0), none, some 7⟩
      | none => ⟨0, fun _ => (none, 0), none, none⟩
    | 6 =>
      match work 3 with
      | some b => ⟨0, fun i =>
          if i.val = 2 then (some (some b), 0) else
          if i.val = 3 then (some none, -1) else (none, 0), none, some 8⟩
      | none => ⟨0, fun _ => (none, 0), none, none⟩
    | 7 =>
      match work 3 with
      | some b => ⟨0, fun i => if i.val = 3 then (none, 1) else (none, 0), some b,
          some 7⟩
      | none => ⟨0, fun i => if i.val = 3 then (none, -1) else (none, 0), none,
          some 8⟩
    | 8 =>
      match work 3 with
      | some _ => ⟨0, fun i => if i.val = 3 then (some none, -1) else (none, 0), none,
          some 8⟩
      | none => ⟨0, fun i => if i.val = 3 then (none, 1) else (none, 0), none, none⟩
    | _ => ⟨0, fun _ => (none, 0), none, none⟩

/-- Copy one tagged data bit from the result tape to the framed state tape. -/
private theorem unpackResTM_copyDelimit_pair (input : List Bool)
    (p : Fin (input.length + 2)) (copied : List Bool) (b : Bool) (tail action : List Bool)
    (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 1)
        ![true :: copied, [], [], copied ++ Cslib.Encoding.delimit (b :: tail) ++ action]
        ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out)
      2 =
    unpackResTM_cfg input p (some 1)
      ![true :: (copied ++ [true, b]), [], [],
        copied ++ [true, b] ++ Cslib.Encoding.delimit tail ++ action]
      ![(((copied ++ [true, b]).length + 1 : ℕ) : ℤ), 0, 0,
        ((copied ++ [true, b]).length : ℤ)] out := by
  let src := copied ++ (Cslib.Encoding.delimit (b :: tail) ++ action)
  have hread₀ : Turing.tapeOfList src (copied.length : ℤ) = some true := by
    change (copied ++ (Cslib.Encoding.delimit (b :: tail) ++ action))[copied.length]? = some true
    rw [List.getElem?_append_right (by simp)]
    simp [Cslib.Encoding.delimit_cons]
  have hread₁ : Turing.tapeOfList src ((copied.length : ℤ) + 1) = some b := by
    change (copied ++ (Cslib.Encoding.delimit (b :: tail) ++ action))[
      copied.length + 1]? = some b
    rw [List.getElem?_append_right (by omega)]
    simp [Cslib.Encoding.delimit_cons]
  have hwrite₀ : Function.update (Turing.tapeOfList (true :: copied))
      ((copied.length : ℤ) + 1) (some true) =
      Turing.tapeOfList (true :: (copied ++ [true])) := by
    rw [show (copied.length : ℤ) + 1 = ((copied.length + 1 : ℕ) : ℤ) by simp]
    change Function.update (Turing.tapeOfList (true :: copied))
        ((true :: copied).length : ℤ) (some true) =
      Turing.tapeOfList ((true :: copied) ++ [true])
    exact (Turing.tapeOfList_append_single (true :: copied) true).symm
  have hwrite₁ : Function.update (Turing.tapeOfList (true :: (copied ++ [true])))
      ((copied.length : ℤ) + 2) (some b) =
      Turing.tapeOfList (true :: (copied ++ [true, b])) := by
    have hlen : (true :: (copied ++ [true])).length = copied.length + 2 := by
      simp [List.length_append]
    have hpos : (copied.length : ℤ) + 2 =
        ((true :: (copied ++ [true])).length : ℤ) := by rw [hlen]; norm_num
    rw [hpos]
    simpa [List.append_assoc] using
      (Turing.tapeOfList_append_single (true :: (copied ++ [true])) b).symm
  let cfg₀ := unpackResTM_cfg input p (some 1)
    ![true :: copied, [], [], src]
    ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out
  let cfg₁ := unpackResTM_cfg input p (some 2)
    ![true :: (copied ++ [true]), [], [], src]
    ![((copied.length + 2 : ℕ) : ℤ), 0, 0, ((copied.length + 1 : ℕ) : ℤ)] out
  let cfg₂ := unpackResTM_cfg input p (some 1)
    ![true :: (copied ++ [true, b]), [], [], src]
    ![(((copied ++ [true, b]).length + 1 : ℕ) : ℤ), 0, 0,
      ((copied ++ [true, b]).length : ℤ)] out
  have hstep₀ : unpackResTM_machine.step cfg₀ = cfg₁ := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]
    · funext i
      fin_cases i
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₀, hwrite₀, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]
    · funext i
      fin_cases i <;>
        simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]; omega
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, hread₀, Turing.Action.apply]
  have hstep₁ : unpackResTM_machine.step cfg₁ = cfg₂ := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]
    · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]
    · funext i
      fin_cases i
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₁, hwrite₁, Turing.Action.apply]
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]
    · funext i
      fin_cases i <;>
        simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
          Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]; omega
    · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Cfg.workTapeSymbols, hread₁, Turing.Action.apply]
  have htwo : unpackResTM_machine.runFrom cfg₀ 2 = cfg₂ := by
    calc
      unpackResTM_machine.runFrom cfg₀ 2 = unpackResTM_machine.runFrom cfg₀ (1 + 1) := rfl
      _ = unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg₀ 1) 1 := by
        rw [Turing.MultiTapeTM.runFrom_add]
      _ = unpackResTM_machine.step (unpackResTM_machine.step cfg₀) := by
        rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.runFrom_one]
      _ = cfg₂ := by rw [hstep₀, hstep₁]
  simpa [cfg₀, cfg₂, unpackResTM_cfg, src, Cslib.Encoding.delimit_cons,
    List.append_assoc] using htwo

private theorem unpackResTM_copyDelimit_loop (input : List Bool)
    (p : Fin (input.length + 2)) (copied remaining action : List Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 1)
        ![true :: copied, [], [], copied ++ Cslib.Encoding.delimit remaining ++ action]
        ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out)
      (2 * remaining.length + 1) =
    unpackResTM_cfg input p (some 3)
      ![true :: (copied ++ Cslib.Encoding.delimit remaining), [], [],
        copied ++ Cslib.Encoding.delimit remaining ++ action]
      ![((copied ++ Cslib.Encoding.delimit remaining).length : ℤ), 0, 0,
        ((copied ++ Cslib.Encoding.delimit remaining).length : ℤ)] out := by
  induction remaining generalizing copied with
  | nil =>
      let src := copied ++ ([false] ++ action)
      let cfg₀ := unpackResTM_cfg input p (some 1)
        ![true :: copied, [], [], src]
        ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out
      let cfg₁ := unpackResTM_cfg input p (some 3)
        ![true :: (copied ++ [false]), [], [], src]
        ![((copied.length + 1 : ℕ) : ℤ), 0, 0, ((copied.length + 1 : ℕ) : ℤ)] out
      have hread : Turing.tapeOfList src (copied.length : ℤ) = some false := by
        change (copied ++ ([false] ++ action))[copied.length]? = some false
        rw [List.getElem?_append_right (by simp)]
        simp
      have hwrite : Function.update (Turing.tapeOfList (true :: copied))
          ((copied.length : ℤ) + 1) (some false) =
          Turing.tapeOfList (true :: (copied ++ [false])) := by
        rw [show (copied.length : ℤ) + 1 = ((copied.length + 1 : ℕ) : ℤ) by simp]
        change Function.update (Turing.tapeOfList (true :: copied))
            ((true :: copied).length : ℤ) (some false) =
          Turing.tapeOfList ((true :: copied) ++ [false])
        exact (Turing.tapeOfList_append_single (true :: copied) false).symm
      have hstep : unpackResTM_machine.step cfg₀ = cfg₁ := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, Turing.Action.apply]
        · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, Turing.Action.apply]
        · funext i
          fin_cases i
          · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, hwrite,
              Turing.Action.apply]
          · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, Turing.Action.apply]
          · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, Turing.Action.apply]
          · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, Turing.Action.apply]
        · funext i
          fin_cases i <;>
            simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
              Turing.Action.apply]
        · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread, Turing.Action.apply]
      simpa [cfg₀, cfg₁, src, unpackResTM_cfg, Cslib.Encoding.delimit_nil,
        Turing.MultiTapeTM.runFrom_one, hstep, List.append_assoc]
  | cons b tail ih =>
      have hpair := unpackResTM_copyDelimit_pair input p copied b tail action out
      rw [show 2 * (b :: tail).length + 1 = 2 + (2 * tail.length + 1) by simp; omega,
        Turing.MultiTapeTM.runFrom_add, hpair]
      simpa [unpackResTM_cfg, Cslib.Encoding.delimit_cons, List.append_assoc] using
        ih (copied := copied ++ [true, b])

/-- The machine writes the leading state tag and copies `delimit u'` from the result tape,
stopping at the first action bit. -/
private theorem unpackResTM_copyDelimit (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (act : PartyAct) (out : List Bool) :
    unpackResTM_machine.runFrom
      (Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
        ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out)
      (1 + (Cslib.Encoding.delimit u').length) =
    unpackResTM_cfg input p (some 3)
      ![true :: Cslib.Encoding.delimit u', [], [],
        Cslib.Encoding.delimit u' ++ encPartyAct act]
      ![(Cslib.Encoding.delimit u').length, 0, 0,
        (Cslib.Encoding.delimit u').length] out := by
  let cfg₀ := Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
    ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out
  let cfg₁ := unpackResTM_cfg input p (some 1)
    ![[true], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act]
    ![(1 : ℤ), 0, 0, 0] out
  have hwriteStart : Function.update (Turing.tapeOfList ([] : List Bool)) 0 (some true) =
      Turing.tapeOfList [true] :=
    (Turing.tapeOfList_append_single ([] : List Bool) true).symm
  have hstart : unpackResTM_machine.runFrom cfg₀ 1 = cfg₁ := by
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · funext i
      fin_cases i
      · simpa [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.tapeOfList_nil] using hwriteStart
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · funext i
      fin_cases i <;>
        simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
  have hloop := unpackResTM_copyDelimit_loop input p [] u'
    (encPartyAct act) out
  calc
    unpackResTM_machine.runFrom cfg₀ (1 + (Cslib.Encoding.delimit u').length) =
        unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg₀ 1)
          (2 * u'.length + 1) := by
          rw [show 1 + (Cslib.Encoding.delimit u').length = 1 + (2 * u'.length + 1) by
            simp [Cslib.Encoding.length_delimit], Turing.MultiTapeTM.runFrom_add]
    _ = unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 1)
          ![[true], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act]
          ![(1 : ℤ), 0, 0, 0] out) (2 * u'.length + 1) := by rw [hstart]
    _ = unpackResTM_cfg input p (some 3)
        ![true :: Cslib.Encoding.delimit u', [], [],
          Cslib.Encoding.delimit u' ++ encPartyAct act]
        ![(Cslib.Encoding.delimit u').length, 0, 0,
          (Cslib.Encoding.delimit u').length] out := by
          simpa [unpackResTM_cfg, Cslib.Encoding.length_delimit] using hloop

private theorem unpackResTM_rewindState_moveLeft (input : List Bool)
    (p : Fin (input.length + 2)) (left right result : List Bool) (b : Bool)
    (resultPos : ℤ) (out : List Bool) :
    unpackResTM_machine.step
      (unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
        ![(left.length : ℤ), 0, 0, resultPos] out) =
    unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
      ![(left.length : ℤ) - 1, 0, 0, resultPos] out := by
  rw [Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols]
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i z
    fin_cases i <;> simp [unpackResTM_cfg, unpackResTM_machine,
      Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply]
  · funext i
    fin_cases i <;> simp [unpackResTM_cfg, unpackResTM_machine,
      Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply]; ring
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply]

private theorem unpackResTM_rewindState_blankStep (input : List Bool)
    (p : Fin (input.length + 2)) (src result : List Bool) (resultPos : ℤ)
    (out : List Bool) :
    unpackResTM_machine.step
      (unpackResTM_cfg input p (some 3) ![src, [], [], result]
        ![(-1 : ℤ), 0, 0, resultPos] out) =
    unpackResTM_cfg input p (some 4) ![src, [], [], result]
      ![(0 : ℤ), 0, 0, resultPos] out := by
  have hsymbols :
      Turing.tapeOfList src (-1 : ℤ) = none := by
    change Turing.tapeOfList src (Int.negSucc 0) = none
    exact Turing.tapeOfList_negSucc src 0
  rw [Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, hsymbols]
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply, hsymbols]
  · funext i z
    fin_cases i <;> simp [unpackResTM_cfg, unpackResTM_machine,
      Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
      hsymbols]
  · funext i
    fin_cases i <;> simp [unpackResTM_cfg, unpackResTM_machine,
      Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
      hsymbols]
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.Action.apply, hsymbols]

private theorem unpackResTM_rewindState_scan (input : List Bool)
    (p : Fin (input.length + 2)) (left : List Bool) (b : Bool) (right result : List Bool)
    (resultPos : ℤ) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
        ![(left.length : ℤ), 0, 0, resultPos] out)
      (left.length + 2) =
    unpackResTM_cfg input p (some 4) ![left ++ (b :: right), [], [], result]
      ![(0 : ℤ), 0, 0, resultPos] out := by
  induction left using List.reverseRecOn generalizing b right result resultPos with
  | nil =>
      simp only [List.length_nil, Nat.cast_zero, List.nil_append]
      have hmove :
          unpackResTM_machine.step
            (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
              ![(0 : ℤ), 0, 0, resultPos] out) =
          unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
            ![(-1 : ℤ), 0, 0, resultPos] out := by
        simpa only [List.nil_append, List.length_nil, Nat.cast_zero, zero_sub] using
          (unpackResTM_rewindState_moveLeft input p [] right result b resultPos out)
      calc
        unpackResTM_machine.runFrom
            (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
              ![(0 : ℤ), 0, 0, resultPos] out) 2 =
            unpackResTM_machine.runFrom
              (unpackResTM_machine.runFrom
                (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
                  ![(0 : ℤ), 0, 0, resultPos] out) 1) 1 := by
                change unpackResTM_machine.runFrom
                  (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
                    ![(0 : ℤ), 0, 0, resultPos] out) (1 + 1) = _
                rw [Turing.MultiTapeTM.runFrom_add]
        _ = unpackResTM_machine.runFrom
              (unpackResTM_machine.step
                (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
                  ![(0 : ℤ), 0, 0, resultPos] out)) 1 := by
                rfl
        _ = unpackResTM_machine.runFrom
              (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
                ![(-1 : ℤ), 0, 0, resultPos] out) 1 := by rw [hmove]
        _ = unpackResTM_machine.step
              (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
                ![(-1 : ℤ), 0, 0, resultPos] out) := by
                rfl
        _ = unpackResTM_cfg input p (some 4) ![b :: right, [], [], result]
              ![(0 : ℤ), 0, 0, resultPos] out :=
                unpackResTM_rewindState_blankStep input p (b :: right) result
                  resultPos out
  | append_singleton srcPrefix a ih =>
      rw [show (srcPrefix ++ [a]).length + 2 = 1 + (srcPrefix.length + 2) by
          simp only [List.length_append, List.length_singleton]
          omega,
        Turing.MultiTapeTM.runFrom_add]
      calc
        unpackResTM_machine.runFrom
            (unpackResTM_machine.runFrom
              (unpackResTM_cfg input p (some 3)
                ![(srcPrefix ++ [a]) ++ (b :: right), [], [], result]
                ![((srcPrefix ++ [a]).length : ℤ), 0, 0, resultPos] out) 1)
            (srcPrefix.length + 2) =
          unpackResTM_machine.runFrom
            (unpackResTM_machine.step
              (unpackResTM_cfg input p (some 3)
                ![(srcPrefix ++ [a]) ++ (b :: right), [], [], result]
                ![((srcPrefix ++ [a]).length : ℤ), 0, 0, resultPos] out))
            (srcPrefix.length + 2) := by rfl
        _ = unpackResTM_machine.runFrom
              (unpackResTM_cfg input p (some 3)
                ![(srcPrefix ++ [a]) ++ (b :: right), [], [], result]
                ![((srcPrefix ++ [a]).length : ℤ) - 1, 0, 0, resultPos] out)
              (srcPrefix.length + 2) := by
                rw [unpackResTM_rewindState_moveLeft input p
                  (srcPrefix ++ [a]) right result b resultPos out]
      simp only [List.length_append, List.length_singleton, Nat.cast_add,
        Int.natCast_one, add_sub_cancel_right]
      simpa [List.append_assoc] using ih a (b :: right) result resultPos

private theorem unpackResTM_rewindState_framed (input : List Bool)
    (p : Fin (input.length + 2)) (D result : List Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 3) ![true :: D, [], [], result]
        ![(D.length : ℤ), 0, 0, (D.length : ℤ)] out)
      ((true :: D).length + 1) =
    unpackResTM_cfg input p (some 4) ![true :: D, [], [], result]
      ![(0 : ℤ), 0, 0, (D.length : ℤ)] out := by
  induction D using List.reverseRecOn with
  | nil =>
      simpa [unpackResTM_cfg] using
        (unpackResTM_rewindState_scan input p [] true [] result 0 out)
  | append_singleton srcPrefix b ih =>
      simpa [unpackResTM_cfg, List.append_assoc] using
        (unpackResTM_rewindState_scan input p (true :: srcPrefix) b [] result
          (srcPrefix ++ [b]).length out)

/-- The framed state tape is rewound to zero while the result tape stays at the action
encoding. -/
private theorem unpackResTM_rewindState (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (act : PartyAct) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 3)
        ![true :: Cslib.Encoding.delimit u', [], [],
          Cslib.Encoding.delimit u' ++ encPartyAct act]
        ![(Cslib.Encoding.delimit u').length, 0, 0,
          (Cslib.Encoding.delimit u').length] out)
      ((true :: Cslib.Encoding.delimit u').length + 1) =
    unpackResTM_cfg input p (some 4)
      ![true :: Cslib.Encoding.delimit u', [], [],
        Cslib.Encoding.delimit u' ++ encPartyAct act]
      ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length] out := by
  simpa [unpackResTM_cfg] using
    (unpackResTM_rewindState_framed input p (Cslib.Encoding.delimit u')
      (Cslib.Encoding.delimit u' ++ encPartyAct act) out)

/-- A send action is dispatched, its tag bit is recorded, and that final encoded bit is erased
as the reverse result-tape pass begins. -/
private theorem unpackResTM_parseSend (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (b : Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 4)
        ![true :: Cslib.Encoding.delimit u', [], [],
          Cslib.Encoding.delimit u' ++ [false, false, b]]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length] out)
      3 =
    unpackResTM_cfg input p (some 8)
      ![true :: Cslib.Encoding.delimit u', [], [b],
        Cslib.Encoding.delimit u' ++ [false, false]]
      ![(0 : ℤ), 0, 0,
        ((Cslib.Encoding.delimit u' ++ [false, false]).length : ℤ) - 1] out := by
  let d := Cslib.Encoding.delimit u'
  let w := d ++ [false, false, b]
  let c0 := unpackResTM_cfg input p (some 4)
    ![true :: d, [], [], w] ![(0 : ℤ), 0, 0, d.length] out
  let c1 := unpackResTM_cfg input p (some 5)
    ![true :: d, [], [], w] ![(0 : ℤ), 0, 0, (d.length : ℤ) + 1] out
  let c2 := unpackResTM_cfg input p (some 6)
    ![true :: d, [], [], w] ![(0 : ℤ), 0, 0, (d.length : ℤ) + 2] out
  let c3 := unpackResTM_cfg input p (some 8)
    ![true :: d, [], [b], d ++ [false, false]]
    ![(0 : ℤ), 0, 0, ((d ++ [false, false]).length : ℤ) - 1] out
  have h0 : unpackResTM_machine.step c0 = c1 := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    tm_step [c0, c1, unpackResTM_cfg, unpackResTM_machine]
  have hread1 : Turing.tapeOfList (![true :: d, [], [], w] 3)
      (![0, 0, 0, (d.length : ℤ) + 1] 3) = some false := by
    change Turing.tapeOfList w ((d.length : ℤ) + 1) = some false
    rw [show (d.length : ℤ) + 1 = ((d.length + 1 : ℕ) : ℤ) by omega,
      Turing.tapeOfList_ofNat]
    change (d ++ [false, false, b])[d.length + 1]? = some false
    rw [List.getElem?_append_right (by omega)]
    simp
  have h1 : unpackResTM_machine.step c1 = c2 := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    tm_step [c1, c2, unpackResTM_cfg, unpackResTM_machine, hread1]
  have hread2 : Turing.tapeOfList (![true :: d, [], [], w] 3)
      (![0, 0, 0, (d.length : ℤ) + 2] 3) = some b := by
    change Turing.tapeOfList w ((d.length : ℤ) + 2) = some b
    rw [show (d.length : ℤ) + 2 = ((d.length + 2 : ℕ) : ℤ) by omega,
      Turing.tapeOfList_ofNat]
    change (d ++ [false, false, b])[d.length + 2]? = some b
    rw [List.getElem?_append_right (by omega)]
    simp
  have hread2Simple : Turing.tapeOfList w ((d.length : ℤ) + 2) = some b := by
    simpa using hread2
  have htape : Function.update (Turing.tapeOfList w)
      ((d.length : ℤ) + 2) none = Turing.tapeOfList (d ++ [false, false]) := by
    have hw : w = (d ++ [false, false]) ++ [b] := by
      simp [w, d, List.append_assoc]
    rw [hw, Turing.tapeOfList_append_single]
    have hlen : (d ++ [false, false]).length = d.length + 2 := by simp
    funext z
    by_cases hz : z = (d.length : ℤ) + 2
    · subst z
      have hblank : Turing.tapeOfList (d ++ [false, false])
          ((d.length : ℤ) + 2) = none := by
        rw [Turing.tapeOfList_eq_none_iff]
        right
        omega
      simp [hblank]
    · simp [hz]
  have htagTape : Function.update (Turing.tapeOfList ([] : List Bool))
      (0 : ℤ) (some b) = Turing.tapeOfList [b] := by
    simpa using (Turing.tapeOfList_append_single ([] : List Bool) b).symm
  have h2 : unpackResTM_machine.step c2 = c3 := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread2Simple]
    · simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread2Simple]
    · funext i z
      fin_cases i
      · simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
          hread2Simple]
      · simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
          hread2Simple]
      · simpa [c2, c3, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
          hread2Simple, Turing.tapeOfList_nil] using congrFun htagTape z
      · simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
          hread2Simple, htape]
    · funext i
      fin_cases i <;> simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread2Simple]; omega
    · simp [c2, c3, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread2Simple]
  change unpackResTM_machine.runFrom c0 3 = c3
  change unpackResTM_machine.runFrom c0 (1 + 2) = c3
  rw [Turing.MultiTapeTM.runFrom_add]
  change unpackResTM_machine.runFrom (unpackResTM_machine.step c0) 2 = c3
  rw [h0]
  change unpackResTM_machine.runFrom c1 (1 + 1) = c3
  rw [Turing.MultiTapeTM.runFrom_add]
  change unpackResTM_machine.runFrom (unpackResTM_machine.step c1) 1 = c3
  rw [h1, Turing.MultiTapeTM.runFrom_one, h2]

/-- The remaining output bits are streamed from state 7; then the head moves left onto the final
encoded cell and the machine enters state 8. -/
private theorem unpackResTM_parseHalt_streamOutput (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) :
    ∀ (pref output out : List Bool),
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 7)
        ![true :: Cslib.Encoding.delimit u', [true], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: (pref ++ output))]
        ![(0 : ℤ), 0, 0, 2 * (u'.length : ℤ) + 1 + 2 + pref.length] out)
      (output.length + 1) =
    unpackResTM_cfg input p (some 8)
      ![true :: Cslib.Encoding.delimit u', [true], [],
        Cslib.Encoding.delimit u' ++ (false :: true :: (pref ++ output))]
      ![(0 : ℤ), 0, 0,
        ((Cslib.Encoding.delimit u' ++
          (false :: true :: (pref ++ output))).length : ℤ) - 1]
      (out ++ output) := by
  intro pref output out
  induction output generalizing pref out with
  | nil =>
      let word := Cslib.Encoding.delimit u' ++ (false :: true :: pref)
      let cfg := unpackResTM_cfg input p (some 7)
        ![true :: Cslib.Encoding.delimit u', [true], [], word]
        ![(0 : ℤ), 0, 0, 2 * (u'.length : ℤ) + 1 + 2 + pref.length] out
      let cfg' := unpackResTM_cfg input p (some 8)
        ![true :: Cslib.Encoding.delimit u', [true], [], word]
        ![(0 : ℤ), 0, 0, (word.length : ℤ) - 1] out
      have hpos : 2 * (u'.length : ℤ) + 1 + 2 + pref.length = (word.length : ℤ) := by
        simp [word, Cslib.Encoding.length_delimit, List.length_append]
        omega
      have hread : Turing.tapeOfList word
          (2 * (u'.length : ℤ) + 1 + 2 + pref.length) = none := by
        rw [Turing.tapeOfList_eq_none_iff]
        exact Or.inr (by omega)
      have hstep : unpackResTM_machine.step cfg = cfg' := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread]
        · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply]
        · funext i z
          fin_cases i <;> simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply]
        · funext i
          fin_cases i <;> simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply]; omega
        · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply]
      have hrun : unpackResTM_machine.runFrom cfg 1 = cfg' := by
        rw [Turing.MultiTapeTM.runFrom_one, hstep]
      simpa [cfg, cfg', unpackResTM_cfg, word, List.append_nil] using hrun
  | cons b rest ih =>
      let word := Cslib.Encoding.delimit u' ++ (false :: true :: (pref ++ (b :: rest)))
      let cfg := unpackResTM_cfg input p (some 7)
        ![true :: Cslib.Encoding.delimit u', [true], [], word]
        ![(0 : ℤ), 0, 0, 2 * (u'.length : ℤ) + 1 + 2 + pref.length] out
      let cfg' := unpackResTM_cfg input p (some 7)
        ![true :: Cslib.Encoding.delimit u', [true], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: ((pref ++ [b]) ++ rest))]
        ![(0 : ℤ), 0, 0,
          2 * (u'.length : ℤ) + 1 + 2 + (pref ++ [b]).length] (out ++ [b])
      let beforeBit := Cslib.Encoding.delimit u' ++ (false :: true :: pref)
      have hreadWord : word = beforeBit ++ (b :: rest) := by
        simp [word, beforeBit, List.append_assoc]
      have hreadPos : 2 * (u'.length : ℤ) + 1 + 2 + pref.length =
          (beforeBit.length : ℤ) := by
        simp [beforeBit, Cslib.Encoding.length_delimit, List.length_append]; omega
      have hread : Turing.tapeOfList word
          (2 * (u'.length : ℤ) + 1 + 2 + pref.length) = some b := by
        rw [hreadWord, hreadPos, Turing.tapeOfList_ofNat]
        rw [List.getElem?_append_right (by simp)]
        simp
      have hword : word = Cslib.Encoding.delimit u' ++
          (false :: true :: ((pref ++ [b]) ++ rest)) := by
        simp [word, List.append_assoc]
      have hstep : unpackResTM_machine.step cfg = cfg' := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        apply Turing.Cfg.ext
        · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread]
        · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply]
        · funext i z
          fin_cases i
          · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
              Turing.Action.apply]
          · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
              Turing.Action.apply]
          · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
              Turing.Action.apply]
          · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
              Turing.Action.apply]; simp [hword]
        · funext i
          fin_cases i <;> simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply]; omega
        · simp [cfg, cfg', unpackResTM_cfg, unpackResTM_machine,
            Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread,
            Turing.Action.apply, List.append_assoc]
      have hlen : (b :: rest).length + 1 = 1 + (rest.length + 1) := by
        simp; omega
      rw [hlen, Turing.MultiTapeTM.runFrom_add]
      change unpackResTM_machine.runFrom
        (unpackResTM_machine.runFrom cfg 1) (rest.length + 1) = _
      rw [Turing.MultiTapeTM.runFrom_one, hstep]
      simpa [cfg', unpackResTM_cfg, List.append_assoc, Cslib.Encoding.length_delimit] using
        (ih (pref ++ [b]) (out ++ [b]))

/-- The two halt markers are consumed and the output streaming state is entered with the halted
flag set. -/
private theorem unpackResTM_parseHalt_dispatchFlag (input : List Bool)
    (p : Fin (input.length + 2)) (u' output : List Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 4)
        ![true :: Cslib.Encoding.delimit u', [], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: output)]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length] out)
      2 =
    unpackResTM_cfg input p (some 7)
      ![true :: Cslib.Encoding.delimit u', [true], [],
        Cslib.Encoding.delimit u' ++ (false :: true :: output)]
      ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 2] out := by
  let d := Cslib.Encoding.delimit u'
  let word := d ++ (false :: true :: output)
  let cfg₀ := unpackResTM_cfg input p (some 4)
    ![true :: d, [], [], word] ![(0 : ℤ), 0, 0, d.length] out
  let cfg₁ := unpackResTM_cfg input p (some 5)
    ![true :: d, [], [], word] ![(0 : ℤ), 0, 0, (d.length : ℤ) + 1] out
  let cfg₂ := unpackResTM_cfg input p (some 7)
    ![true :: d, [true], [], word] ![(0 : ℤ), 0, 0, (d.length : ℤ) + 2] out
  have h0 : unpackResTM_machine.step cfg₀ = cfg₁ := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    tm_step [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine]
  have hread : Turing.tapeOfList word ((d.length : ℤ) + 1) = some true := by
    change Turing.tapeOfList (d ++ (false :: true :: output))
      ((d.length : ℤ) + 1) = some true
    rw [show (d.length : ℤ) + 1 = ((d.length + 1 : ℕ) : ℤ) by omega,
      Turing.tapeOfList_ofNat]
    rw [List.getElem?_append_right (by simp)]
    simp
  have htagTape : Function.update (Turing.tapeOfList ([] : List Bool))
      (0 : ℤ) (some true) = Turing.tapeOfList [true] := by
    simpa using (Turing.tapeOfList_append_single ([] : List Bool) true).symm
  have h1 : unpackResTM_machine.step cfg₁ = cfg₂ := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread]
    · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread]
    · funext i z
      fin_cases i
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply, hread]
      · simpa [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply,
          hread, Turing.tapeOfList_nil] using congrFun htagTape z
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply, hread]
      · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, Turing.Action.apply, hread]
    · funext i
      fin_cases i <;>
        simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread]; omega
    · simp [cfg₁, cfg₂, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols, hread]
  calc
    unpackResTM_machine.runFrom cfg₀ 2 =
        unpackResTM_machine.runFrom cfg₀ (1 + 1) := rfl
    _ = unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg₀ 1) 1 := by
      rw [Turing.MultiTapeTM.runFrom_add]
    _ = unpackResTM_machine.step (unpackResTM_machine.step cfg₀) := by
      rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.runFrom_one]
    _ = cfg₂ := by rw [h0, h1]


/-- A halt action is dispatched, its output is streamed, and the result head is positioned at
the last encoded cell. -/
private theorem unpackResTM_parseHalt (input : List Bool)
    (p : Fin (input.length + 2)) (u' output : List Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 4)
        ![true :: Cslib.Encoding.delimit u', [], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: output)]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length] out)
      (output.length + 3) =
    unpackResTM_cfg input p (some 8)
      ![true :: Cslib.Encoding.delimit u', [true], [],
        Cslib.Encoding.delimit u' ++ (false :: true :: output)]
      ![(0 : ℤ), 0, 0,
        ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
      (out ++ output) := by
  let word := Cslib.Encoding.delimit u' ++ (false :: true :: output)
  let cfg₀ := unpackResTM_cfg input p (some 4)
    ![true :: Cslib.Encoding.delimit u', [], [], word]
    ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length] out
  let cfg₂ := unpackResTM_cfg input p (some 7)
    ![true :: Cslib.Encoding.delimit u', [true], [], word]
    ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 2] out
  have hdispatch : unpackResTM_machine.runFrom cfg₀ 2 = cfg₂ := by
    simpa [cfg₀, cfg₂, word, unpackResTM_machine] using
      unpackResTM_parseHalt_dispatchFlag input p u' output out
  calc
    unpackResTM_machine.runFrom cfg₀ (output.length + 3) =
        unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg₀ 2)
          (output.length + 1) := by
      rw [show output.length + 3 = 2 + (output.length + 1) by omega,
        Turing.MultiTapeTM.runFrom_add]
    _ = unpackResTM_machine.runFrom cfg₂ (output.length + 1) := by rw [hdispatch]
    _ = unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [true], [], word]
          ![(0 : ℤ), 0, 0, ((word.length : ℤ) - 1)] (out ++ output) := by
      simpa [cfg₂, word, Cslib.Encoding.length_delimit, List.length_append] using
        unpackResTM_parseHalt_streamOutput input p u' [] output out

/-- A sent action's remaining encoding is erased right-to-left and the result head returns to
cell zero. -/
private theorem unpackResTM_eraseSend (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (b : Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 8)
        ![true :: Cslib.Encoding.delimit u', [], [b],
          Cslib.Encoding.delimit u' ++ [false, false]]
        ![(0 : ℤ), 0, 0,
          ((Cslib.Encoding.delimit u' ++ [false, false]).length : ℤ) - 1] out)
      ((Cslib.Encoding.delimit u' ++ [false, false]).length + 1) =
    Turing.MultiTapeTM.wordsCfgAt input p none
      ![true :: Cslib.Encoding.delimit u', [], [b], []] out := by
  let frame := true :: Cslib.Encoding.delimit u'
  let remain := Cslib.Encoding.delimit u' ++ [false, false]
  let L := remain.length
  have hloop : ∀ j ≤ L,
      unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8) ![frame, [], [b], remain]
          ![(0 : ℤ), 0, 0, (L : ℤ) - 1] out) j =
      unpackResTM_cfg input p (some 8)
        ![frame, [], [b], List.take (L - j) remain]
        ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - j] out := by
    intro j hj
    induction j with
    | zero =>
      simp [Turing.MultiTapeTM.runFrom, unpackResTM_cfg, frame, remain, L,
        List.take_of_length_le]
    | succ j ih =>
      have hpos : (L : ℤ) - 1 - j = ((L - (j + 1) : ℕ) : ℤ) := by omega
      have hcursor : (L : ℤ) + (-1 + -(j : ℤ)) =
          ((L - (j + 1) : ℕ) : ℤ) := by omega
      have hread : Turing.tapeOfList (List.take (L - j) remain)
          ((L - (j + 1) : ℕ) : ℤ) = some remain[L - (j + 1)] := by
        rw [show L - j = (L - (j + 1)) + 1 by omega,
          ← List.take_append_getElem (by omega : L - (j + 1) < remain.length),
          Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left (by omega : L - (j + 1) ≤ remain.length)]
      have hget : (List.take (L - j) remain)[L - (j + 1)]? =
          some remain[L - (j + 1)] := by
        simpa only [Turing.tapeOfList_ofNat] using hread
      have herase : Turing.tapeOfList (List.take (L - (j + 1)) remain) =
          Function.update (Turing.tapeOfList (List.take (L - j) remain))
            ((L - (j + 1) : ℕ) : ℤ) none := by
        rw [show L - j = (L - (j + 1)) + 1 by omega,
          ← List.take_append_getElem (by omega : L - (j + 1) < remain.length),
          Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left (by omega : L - (j + 1) ≤ remain.length)]
      have heraseAt : Turing.tapeOfList (List.take (L - (j + 1)) remain) =
          Function.update (Turing.tapeOfList (List.take (L - j) remain))
            ((L : ℤ) + (-1 + -(j : ℤ))) none := by
        rw [hcursor]
        exact herase
      have hstep : unpackResTM_machine.step
          (unpackResTM_cfg input p (some 8)
            ![frame, [], [b], List.take (L - j) remain]
            ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - j] out) =
          unpackResTM_cfg input p (some 8)
            ![frame, [], [b], List.take (L - (j + 1)) remain]
            ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - (j + 1)] out := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        rw [hpos]
        apply Turing.Cfg.ext
        · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
        · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
        · funext i
          fin_cases i
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget, hcursor, heraseAt]
        · funext i
          fin_cases i <;>
            simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget, sub_eq_add_neg,
              add_assoc]; omega
        · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
      rw [Turing.MultiTapeTM.runFrom_succ, ih (by omega), hstep]
      apply Turing.Cfg.ext
      · rfl
      · rfl
      · rfl
      · funext i
        fin_cases i <;> rfl
      · rfl
  have hhead : (L : ℤ) - 1 - (L : ℤ) = -1 := by omega
  rw [Turing.MultiTapeTM.runFrom_succ, hloop L le_rfl]
  rw [show L - L = 0 by omega, List.take_zero, hhead,
    Turing.MultiTapeTM.step_of_state rfl]
  apply Turing.Cfg.ext
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Action.apply, Turing.Cfg.workTapeSymbols, frame,
      Turing.MultiTapeTM.wordsCfgAt, Turing.tapeOfList_nil]
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Action.apply, Turing.Cfg.workTapeSymbols, frame,
      Turing.MultiTapeTM.wordsCfgAt, Turing.tapeOfList_nil]
  · funext i
    fin_cases i <;>
      simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, frame,
        Turing.MultiTapeTM.wordsCfgAt, Turing.tapeOfList_nil]
  · funext i
    fin_cases i <;>
      simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
        Turing.Action.apply, Turing.Cfg.workTapeSymbols, frame,
        Turing.MultiTapeTM.wordsCfgAt, Turing.tapeOfList_nil]
  · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
      Turing.Action.apply, Turing.Cfg.workTapeSymbols, frame,
      Turing.MultiTapeTM.wordsCfgAt, Turing.tapeOfList_nil]

private theorem unpackResTM_eraseHalt_erase_word (input : List Bool)
    (p : Fin (input.length + 2)) (state halt tag : List Bool) (out w : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
        ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out)
      (w.length + 1) =
    Turing.MultiTapeTM.wordsCfgAt input p none ![state, halt, tag, []] out := by
  induction w using List.reverseRecOn with
  | nil =>
      simp only [List.length_nil, Nat.cast_zero, zero_sub]
      let c := unpackResTM_cfg input p (some 8) ![state, halt, tag, []]
        ![(0 : ℤ), 0, 0, -1] out
      change unpackResTM_machine.runFrom c 1 = _
      have hread :
          c.workTapeSymbols 3 = none := by
        simp [c, unpackResTM_cfg, Turing.Cfg.workTapeSymbols, Turing.tapeOfList_nil]
      rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
      simp only [unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr]
      rw [hread]
      apply Turing.Cfg.ext
      · simp [c, unpackResTM_cfg, Turing.Action.apply]
      · simp [c, unpackResTM_cfg, Turing.Action.apply]
      · funext i z
        fin_cases i <;>
          simp [c, unpackResTM_cfg, Turing.Action.apply, Turing.tapeOfList_nil]
      · funext i
        fin_cases i <;>
          simp [c, unpackResTM_cfg, Turing.Action.apply]
      · simp [c, unpackResTM_cfg, Turing.Action.apply]
  | append_singleton w b ih =>
      let c := unpackResTM_cfg input p (some 8) ![state, halt, tag, w ++ [b]]
        ![(0 : ℤ), 0, 0, ((w ++ [b]).length : ℤ) - 1] out
      change unpackResTM_machine.runFrom c ((w ++ [b]).length + 1) = _
      have hread :
          c.workTapeSymbols 3 = some b := by
        simp [c, unpackResTM_cfg, Turing.Cfg.workTapeSymbols]
      have hstep : unpackResTM_machine.runFrom
          c 1 =
          unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
            ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out := by
        rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
        simp only [unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr]
        rw [hread]
        apply Turing.Cfg.ext
        · simp [c, unpackResTM_cfg, Turing.Action.apply]
        · simp [c, unpackResTM_cfg, Turing.Action.apply]
        · funext i z
          fin_cases i
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
          · simp [c, unpackResTM_cfg, Turing.Action.apply,
              Turing.tapeOfList_append_single, Function.update]
            by_cases hz : z = (w.length : ℤ)
            · subst z
              simp
            · simp [hz]
        · funext i
          fin_cases i
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
          · simp [c, unpackResTM_cfg, Turing.Action.apply]
            omega
        · simp [c, unpackResTM_cfg, Turing.Action.apply]
      rw [show (w ++ [b]).length + 1 = 1 + (w.length + 1) by
            simp only [List.length_append, List.length_singleton]; omega,
        Turing.MultiTapeTM.runFrom_add, hstep, ih]

/-- A halted action's remaining encoding is erased right-to-left and the result head returns to
cell zero. -/
private theorem unpackResTM_eraseHalt (input : List Bool)
    (p : Fin (input.length + 2)) (u' output : List Bool) (out : List Bool) :
    unpackResTM_machine.runFrom
      (unpackResTM_cfg input p (some 8)
        ![true :: Cslib.Encoding.delimit u', [true], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: output)]
        ![(0 : ℤ), 0, 0,
          ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
        (out ++ output))
      ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length + 1) =
    Turing.MultiTapeTM.wordsCfgAt input p none
      ![true :: Cslib.Encoding.delimit u', [true], [], []] (out ++ output) := by
  simpa [unpackResTM_cfg] using
    unpackResTM_eraseHalt_erase_word input p (true :: Cslib.Encoding.delimit u')
      [true] [] (out ++ output) (Cslib.Encoding.delimit u' ++ (false :: true :: output))

/-
The phase lemmas below record the head bounds on the six individual scans.  Their ranges are
restricted to one scan each; `unpackResTM_headRanges_join` assembles them into the
complete run path.
-/
private theorem unpackResTM_headRanges_copyScan_loop (input : List Bool)
    (p : Fin (input.length + 2)) (copied remaining action out : List Bool) :
    ∀ n ≤ (Cslib.Encoding.delimit remaining).length,
      let cfg := unpackResTM_cfg input p (some 1)
        ![true :: copied, [], [], copied ++ Cslib.Encoding.delimit remaining ++ action]
        ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out
      (unpackResTM_machine.runFrom cfg n).workTapePos 0 ∈
          Finset.Icc (0 : ℤ) ((copied ++ Cslib.Encoding.delimit remaining).length : ℤ) ∧
      (unpackResTM_machine.runFrom cfg n).workTapePos 1 ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom cfg n).workTapePos 2 ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom cfg n).workTapePos 3 ∈
          Finset.Icc (0 : ℤ) ((copied ++ Cslib.Encoding.delimit remaining).length : ℤ) := by
  induction remaining generalizing copied with
  | nil =>
      intro n hn
      dsimp only
      have hn' : n = 0 ∨ n = 1 := by
        simp [Cslib.Encoding.delimit_nil] at hn
        omega
      rcases hn' with rfl | rfl
      · simp [unpackResTM_cfg, Cslib.Encoding.delimit_nil, Finset.mem_Icc,
          Turing.MultiTapeTM.runFrom]
        omega
      · let src := copied ++ ([false] ++ action)
        let cfg := unpackResTM_cfg input p (some 1)
          ![true :: copied, [], [], src]
          ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out
        have hpos : (unpackResTM_machine.runFrom cfg 1).workTapePos =
            ![((copied.length + 1 : ℕ) : ℤ), 0, 0,
              ((copied.length + 1 : ℕ) : ℤ)] := by
          funext i
          rw [Turing.MultiTapeTM.runFrom_one,
            Turing.MultiTapeTM.step_workTapePos_of_state rfl]
          fin_cases i <;>
            simp [cfg, src, unpackResTM_cfg, unpackResTM_machine,
              Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols]
        simp only [Cslib.Encoding.delimit_nil, List.append_assoc]
        rw [hpos]
        simp [Finset.mem_Icc, List.length_append]
        omega
  | cons b tail ih =>
      intro n hn
      dsimp only
      by_cases hn0 : n = 0
      · subst n
        simp [unpackResTM_cfg, Finset.mem_Icc, Cslib.Encoding.delimit_cons,
          List.length_append, Turing.MultiTapeTM.runFrom]
        omega
      · by_cases hn1 : n = 1
        · subst n
          let src := copied ++ (Cslib.Encoding.delimit (b :: tail) ++ action)
          let cfg := unpackResTM_cfg input p (some 1)
            ![true :: copied, [], [], src]
            ![((copied.length + 1 : ℕ) : ℤ), 0, 0, (copied.length : ℤ)] out
          have hread : Turing.tapeOfList src (copied.length : ℤ) = some true := by
            change (copied ++ (Cslib.Encoding.delimit (b :: tail) ++ action))[
              copied.length]? = some true
            rw [List.getElem?_append_right (by simp)]
            simp [Cslib.Encoding.delimit_cons]
          have hpos : (unpackResTM_machine.runFrom cfg 1).workTapePos =
              ![((copied.length + 2 : ℕ) : ℤ), 0, 0,
                ((copied.length + 1 : ℕ) : ℤ)] := by
            funext i
            rw [Turing.MultiTapeTM.runFrom_one,
              Turing.MultiTapeTM.step_workTapePos_of_state rfl]
            fin_cases i <;>
              simp [cfg, src, unpackResTM_cfg, unpackResTM_machine,
                Turing.MultiTapeTM.tr_ofTr, Turing.Cfg.workTapeSymbols,
                Cslib.Encoding.delimit_cons]; omega
          simp only [List.append_assoc]
          rw [hpos]
          simp [Finset.mem_Icc, Cslib.Encoding.delimit_cons, List.length_append]
          omega
        · have hn2 : 2 ≤ n := by omega
          let m := n - 2
          have hlen : (Cslib.Encoding.delimit (b :: tail)).length =
              2 + (Cslib.Encoding.delimit tail).length := by
            simp [Cslib.Encoding.delimit_cons]
            omega
          have hn' : n ≤ 2 + (Cslib.Encoding.delimit tail).length := by
            rw [← hlen]
            exact hn
          have hm : m ≤ (Cslib.Encoding.delimit tail).length := by
            dsimp [m]
            omega
          have hpair := unpackResTM_copyDelimit_pair input p copied b tail
            action out
          have hsplit : n = 2 + m := by dsimp [m]; omega
          rw [hsplit, Turing.MultiTapeTM.runFrom_add, hpair]
          simpa [m, unpackResTM_cfg, Cslib.Encoding.delimit_cons,
            List.append_assoc, List.length_append] using
              ih (copied := copied ++ [true, b]) m hm

private theorem unpackResTM_headRanges_copyScan (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (act : PartyAct) (out : List Bool) :
    ∀ n ≤ 1 + (Cslib.Encoding.delimit u').length,
      (unpackResTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
          ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out) n).workTapePos 0 ∈
          Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
          ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out) n).workTapePos 1 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
          ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out) n).workTapePos 2 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
          ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit u' ++ encPartyAct act).length : ℤ) := by
  let cfg₀ := Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
    ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out
  let cfg₁ := unpackResTM_cfg input p (some 1)
    ![[true], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act]
    ![(1 : ℤ), 0, 0, 0] out
  have hwriteStart : Function.update (Turing.tapeOfList ([] : List Bool)) 0 (some true) =
      Turing.tapeOfList [true] :=
    (Turing.tapeOfList_append_single ([] : List Bool) true).symm
  have hstart : unpackResTM_machine.runFrom cfg₀ 1 = cfg₁ := by
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · funext i
      fin_cases i
      · simpa [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr,
          Turing.Action.apply, Turing.tapeOfList_nil] using hwriteStart
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
      · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · funext i
      fin_cases i <;>
        simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · simp [cfg₀, cfg₁, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.wordsCfgAt, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    simp [Turing.MultiTapeTM.runFrom, Finset.mem_Icc]
    omega
  · have hn1 : 1 ≤ n := by omega
    let m := n - 1
    have hm : m ≤ (Cslib.Encoding.delimit u').length := by omega
    have hrun : unpackResTM_machine.runFrom cfg₀ n =
        unpackResTM_machine.runFrom cfg₁ m := by
      have hsum : n = 1 + m := by dsimp [m]; omega
      rw [hsum, Turing.MultiTapeTM.runFrom_add, hstart]
    have hloop := unpackResTM_headRanges_copyScan_loop
      input p [] u' (encPartyAct act) out m hm
    have hloop' :
        (unpackResTM_machine.runFrom cfg₁ m).workTapePos 0 ∈
            Finset.Icc (0 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
        (unpackResTM_machine.runFrom cfg₁ m).workTapePos 1 ∈ Finset.Icc (0 : ℤ) 0 ∧
        (unpackResTM_machine.runFrom cfg₁ m).workTapePos 2 ∈ Finset.Icc (0 : ℤ) 0 ∧
        (unpackResTM_machine.runFrom cfg₁ m).workTapePos 3 ∈
            Finset.Icc (0 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) := by
      simpa [cfg₁, unpackResTM_cfg, List.nil_append] using hloop
    rw [hrun]
    rcases hloop' with ⟨h0, h1, h2, h3⟩
    have hlen : (Cslib.Encoding.delimit u').length ≤
        (Cslib.Encoding.delimit u' ++ encPartyAct act).length := by
      simp [List.length_append]
    constructor
    · rw [Finset.mem_Icc] at h0 ⊢
      simp only [cfg₁, unpackResTM_cfg] at h0 ⊢
      omega
    constructor
    · simpa [cfg₁, unpackResTM_cfg] using h1
    constructor
    · simpa [cfg₁, unpackResTM_cfg] using h2
    · rw [Finset.mem_Icc] at h3 ⊢
      simp only [cfg₁, unpackResTM_cfg] at h3 ⊢
      omega

/-- Bound on the heads while the
state tape is rewound to cell zero. -/
private theorem unpackResTM_headRanges_rewindScan_scan (input : List Bool)
    (p : Fin (input.length + 2)) (left : List Bool) (b : Bool) (right result : List Bool)
    (resultPos : ℤ) (out : List Bool) (hresultLow : -1 ≤ resultPos)
    (hresultHigh : resultPos ≤ result.length) :
    ∀ n ≤ left.length + 2,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
          ![(left.length : ℤ), 0, 0, resultPos] out) n).workTapePos 0 ∈
          Finset.Icc (-1 : ℤ) (left.length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
          ![(left.length : ℤ), 0, 0, resultPos] out) n).workTapePos 1 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
          ![(left.length : ℤ), 0, 0, resultPos] out) n).workTapePos 2 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![left ++ (b :: right), [], [], result]
          ![(left.length : ℤ), 0, 0, resultPos] out) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ) (result.length : ℤ) := by
  induction left using List.reverseRecOn generalizing b right with
  | nil =>
      intro n hn
      have hnCases : n = 0 ∨ n = 1 ∨ n = 2 := by simp at hn; omega
      rcases hnCases with h0 | h1 | h2
      · subst n
        simp [unpackResTM_cfg, Turing.MultiTapeTM.runFrom, Finset.mem_Icc]
        omega
      · subst n
        have hmove := unpackResTM_rewindState_moveLeft input p [] right result b
          resultPos out
        rw [Turing.MultiTapeTM.runFrom_one, hmove]
        simp [unpackResTM_cfg, Finset.mem_Icc]
        omega
      · subst n
        have hfinish : unpackResTM_machine.runFrom
            (unpackResTM_cfg input p (some 3) ![b :: right, [], [], result]
              ![(0 : ℤ), 0, 0, resultPos] out) 2 =
            unpackResTM_cfg input p (some 4) ![b :: right, [], [], result]
              ![(0 : ℤ), 0, 0, resultPos] out := by
          simpa [unpackResTM_cfg] using
            (unpackResTM_rewindState_scan input p [] b right result resultPos out)
        simp only [List.nil_append, List.length_nil, Nat.cast_zero]
        rw [hfinish]
        simp [unpackResTM_cfg, Finset.mem_Icc]
        omega
  | append_singleton srcPrefix a ih =>
      intro n hn
      cases n with
      | zero =>
          simp [unpackResTM_cfg, Turing.MultiTapeTM.runFrom, Finset.mem_Icc]
          omega
      | succ k =>
          have hk : k ≤ srcPrefix.length + 2 := by
            simp only [List.length_append, List.length_singleton] at hn
            omega
          let cfg := unpackResTM_cfg input p (some 3)
            ![(srcPrefix ++ [a]) ++ (b :: right), [], [], result]
            ![((srcPrefix ++ [a]).length : ℤ), 0, 0, resultPos] out
          let cfg' := unpackResTM_cfg input p (some 3)
            ![srcPrefix ++ (a :: b :: right), [], [], result]
            ![(srcPrefix.length : ℤ), 0, 0, resultPos] out
          have hmove : unpackResTM_machine.runFrom cfg 1 = cfg' := by
            rw [Turing.MultiTapeTM.runFrom_one]
            simpa [cfg, cfg', List.append_assoc] using
              (unpackResTM_rewindState_moveLeft input p (srcPrefix ++ [a]) right
                result b resultPos out)
          have hrun : unpackResTM_machine.runFrom cfg (k + 1) =
              unpackResTM_machine.runFrom cfg' k := by
            calc
              unpackResTM_machine.runFrom cfg (k + 1) =
                  unpackResTM_machine.runFrom cfg (1 + k) := by congr 1; omega
              _ = unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg 1) k := by
                rw [Turing.MultiTapeTM.runFrom_add]
              _ = unpackResTM_machine.runFrom cfg' k := by rw [hmove]
          have hbounds := ih a (b :: right) k hk
          rw [hrun]
          simp only [cfg']
          rcases hbounds with ⟨h0, h1, h2, h3⟩
          refine ⟨?_, h1, h2, h3⟩
          have h0' := Finset.mem_Icc.mp h0
          apply Finset.mem_Icc.mpr
          constructor
          · exact h0'.1
          · have hlen : ((srcPrefix ++ [a]).length : ℤ) =
                (srcPrefix.length : ℤ) + 1 := by simp
            omega

private theorem unpackResTM_headRanges_rewindScan_framed
    (input : List Bool) (p : Fin (input.length + 2)) (D result : List Bool)
    (resultPos : ℤ) (out : List Bool) (hresultLow : -1 ≤ resultPos)
    (hresultHigh : resultPos ≤ result.length) :
    ∀ n ≤ (true :: D).length + 1,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![true :: D, [], [], result]
          ![(D.length : ℤ), 0, 0, resultPos] out) n).workTapePos 0 ∈
          Finset.Icc (-1 : ℤ) (D.length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![true :: D, [], [], result]
          ![(D.length : ℤ), 0, 0, resultPos] out) n).workTapePos 1 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![true :: D, [], [], result]
          ![(D.length : ℤ), 0, 0, resultPos] out) n).workTapePos 2 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3) ![true :: D, [], [], result]
          ![(D.length : ℤ), 0, 0, resultPos] out) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ) (result.length : ℤ) := by
  induction D using List.reverseRecOn with
  | nil =>
      intro n hn
      have h := unpackResTM_headRanges_rewindScan_scan input p [] true []
        result resultPos out hresultLow hresultHigh n (by simpa using hn)
      simpa [unpackResTM_cfg] using h
  | append_singleton srcPrefix a ih =>
      intro n hn
      have h := unpackResTM_headRanges_rewindScan_scan input p
        (true :: srcPrefix) a [] result resultPos out hresultLow hresultHigh n (by
          simp only [List.length_cons, List.length_append] at hn ⊢
          omega)
      simpa [unpackResTM_cfg, List.append_assoc, List.length_cons, List.length_append,
        List.length_singleton] using h

private theorem unpackResTM_headRanges_rewindScan (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (act : PartyAct) (out : List Bool) :
    ∀ n ≤ (true :: Cslib.Encoding.delimit u').length + 1,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ encPartyAct act]
          ![(Cslib.Encoding.delimit u').length, 0, 0,
            (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 0
          ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ encPartyAct act]
          ![(Cslib.Encoding.delimit u').length, 0, 0,
            (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 1
          ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ encPartyAct act]
          ![(Cslib.Encoding.delimit u').length, 0, 0,
            (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 2
          ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 3)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ encPartyAct act]
          ![(Cslib.Encoding.delimit u').length, 0, 0,
            (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 3
          ∈ Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit u' ++ encPartyAct act).length : ℤ) := by
  let D := Cslib.Encoding.delimit u'
  let result := D ++ encPartyAct act
  have hlow : (-1 : ℤ) ≤ (D.length : ℤ) := by omega
  have hhigh : (D.length : ℤ) ≤ (result.length : ℤ) := by
    simp only [result, List.length_append, Nat.cast_add]
    omega
  intro n hn
  simpa [D, result] using
    (unpackResTM_headRanges_rewindScan_framed input p D result
      (D.length : ℤ) out hlow hhigh n hn)

/-- Bound on the heads during the
three-step parse of a send action. -/
private theorem unpackResTM_headRanges_parseSend (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (b : Bool) (out : List Bool) :
    ∀ n ≤ 3,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ [false, false, b]]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 0
          ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ [false, false, b]]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 1
          ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ [false, false, b]]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 2
          ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ [false, false, b]]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 3
          ∈ Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit u' ++ [false, false, b]).length : ℤ) := by
  intro n hn
  let d := Cslib.Encoding.delimit u'
  let w := d ++ [false, false, b]
  let c0 := unpackResTM_cfg input p (some 4)
    ![true :: d, [], [], w] ![(0 : ℤ), 0, 0, d.length] out
  let c1 := unpackResTM_cfg input p (some 5)
    ![true :: d, [], [], w] ![(0 : ℤ), 0, 0, (d.length : ℤ) + 1] out
  let c2 := unpackResTM_cfg input p (some 6)
    ![true :: d, [], [], w] ![(0 : ℤ), 0, 0, (d.length : ℤ) + 2] out
  let c3 := unpackResTM_cfg input p (some 8)
    ![true :: d, [], [b], d ++ [false, false]]
    ![(0 : ℤ), 0, 0, ((d ++ [false, false]).length : ℤ) - 1] out
  have h0 : unpackResTM_machine.step c0 = c1 := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    tm_step [c0, c1, unpackResTM_cfg, unpackResTM_machine]
  have hread1 : Turing.tapeOfList (![true :: d, [], [], w] 3)
      (![0, 0, 0, (d.length : ℤ) + 1] 3) = some false := by
    change Turing.tapeOfList w ((d.length : ℤ) + 1) = some false
    rw [show (d.length : ℤ) + 1 = ((d.length + 1 : ℕ) : ℤ) by omega,
      Turing.tapeOfList_ofNat]
    change (d ++ [false, false, b])[d.length + 1]? = some false
    rw [List.getElem?_append_right (by omega)]
    simp
  have h1 : unpackResTM_machine.step c1 = c2 := by
    rw [Turing.MultiTapeTM.step_of_state rfl]
    tm_step [c1, c2, unpackResTM_cfg, unpackResTM_machine, hread1]
  have hrun1 : unpackResTM_machine.runFrom c0 1 = c1 := by
    rw [Turing.MultiTapeTM.runFrom_one, h0]
  have hrun2 : unpackResTM_machine.runFrom c0 2 = c2 := by
    calc
      unpackResTM_machine.runFrom c0 2 =
          unpackResTM_machine.runFrom c0 (1 + 1) := by norm_num
      _ = unpackResTM_machine.runFrom (unpackResTM_machine.runFrom c0 1) 1 :=
        Turing.MultiTapeTM.runFrom_add c0 1 1
      _ = unpackResTM_machine.runFrom c1 1 := by rw [hrun1]
      _ = unpackResTM_machine.step c1 := Turing.MultiTapeTM.runFrom_one _
      _ = c2 := h1
  have hrun3 : unpackResTM_machine.runFrom c0 3 = c3 := by
    simpa [c0, c3, d, w] using
      (unpackResTM_parseSend input p u' b out)
  interval_cases n
  · simp [unpackResTM_cfg, Turing.MultiTapeTM.runFrom,
      Finset.mem_Icc]; omega
  · rw [hrun1]
    simp [c1, d, w, unpackResTM_cfg, Finset.mem_Icc]; omega
  · rw [hrun2]
    simp [c2, d, w, unpackResTM_cfg, Finset.mem_Icc]; omega
  · rw [hrun3]
    simp [c3, d, unpackResTM_cfg, Finset.mem_Icc, List.length_append]; omega

/-- Bound on the heads while the
halt parser streams the encoded output. -/
private theorem unpackResTM_headRanges_parseHalt_stream_prefix
    (input : List Bool) (p : Fin (input.length + 2)) (u' output : List Bool)
    (out : List Bool) :
    ∀ j ≤ output.length,
      unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 7)
          ![true :: Cslib.Encoding.delimit u', [true], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 2] out) j =
      unpackResTM_cfg input p (some 7)
        ![true :: Cslib.Encoding.delimit u', [true], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: output)]
        ![(0 : ℤ), 0, 0,
          (Cslib.Encoding.delimit u').length + 2 + j]
        (out ++ output.take j) := by
  intro j hj
  induction j with
  | zero => simp [Turing.MultiTapeTM.runFrom]
  | succ j ih =>
    have hjlt : j < output.length := by omega
    have htake : output.take (j + 1) = output.take j ++ [output[j]] :=
      List.take_succ_eq_append_getElem hjlt
    let c := unpackResTM_cfg input p (some 7)
      ![true :: Cslib.Encoding.delimit u', [true], [],
        Cslib.Encoding.delimit u' ++ (false :: true :: output)]
      ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 2 + j]
      (out ++ output.take j)
    let c' := unpackResTM_cfg input p (some 7)
      ![true :: Cslib.Encoding.delimit u', [true], [],
        Cslib.Encoding.delimit u' ++ (false :: true :: output)]
      ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 2 + j + 1]
      (out ++ output.take j ++ [output[j]])
    have hread :
        c.workTapeSymbols 3 = some output[j] := by
      change Turing.tapeOfList
        (Cslib.Encoding.delimit u' ++ (false :: true :: output))
        (((Cslib.Encoding.delimit u').length : ℤ) + 2 + (j : ℤ)) = some output[j]
      rw [show ((Cslib.Encoding.delimit u').length : ℤ) + 2 + (j : ℤ) =
          ((Cslib.Encoding.delimit u').length + 2 + j : ℕ) by omega,
        Turing.tapeOfList_ofNat]
      rw [List.getElem?_append_right (by omega)]
      rw [show (Cslib.Encoding.delimit u').length + 2 + j -
          (Cslib.Encoding.delimit u').length = j + 2 by omega]
      simp [hjlt]
    have htr : unpackResTM_machine.tr 7 c.inputSymbol c.workTapeSymbols =
        ⟨0, fun i => if i.val = 3 then (none, 1) else (none, 0),
          some (output[j]), some 7⟩ := by
      simp [unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr, hread]
    have hstep : unpackResTM_machine.step c = c' := by
      rw [Turing.MultiTapeTM.step_of_state rfl, htr]
      apply Turing.Cfg.ext
      · rfl
      · simp [Turing.Action.apply, c, c', unpackResTM_cfg]
      · funext i z
        fin_cases i <;> simp [Turing.Action.apply] <;> rfl
      · funext i
        fin_cases i <;>
          simp [Turing.Action.apply, c, c', unpackResTM_cfg]
      · simp [Turing.Action.apply, c, c', unpackResTM_cfg,
          List.append_assoc]
    rw [Turing.MultiTapeTM.runFrom_succ, ih (by omega)]
    change unpackResTM_machine.step c = _
    rw [hstep]
    apply Turing.Cfg.ext
    · rfl
    · rfl
    · funext i z
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> simp [c', unpackResTM_cfg]; omega
    · calc
        (out ++ output.take j) ++ [output[j]] =
            out ++ (output.take j ++ [output[j]]) := by rw [List.append_assoc]
        _ = out ++ output.take (j + 1) := congrArg (List.append out) htake.symm

private theorem unpackResTM_headRanges_parseHalt (input : List Bool)
    (p : Fin (input.length + 2)) (u' output : List Bool) (out : List Bool) :
    ∀ n ≤ output.length + 3,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 0
          ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 1
          ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 2
          ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 4)
          ![true :: Cslib.Encoding.delimit u', [], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length]
                out) n).workTapePos 3
          ∈ Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) := by
  let cfg₀ := unpackResTM_cfg input p (some 4)
    ![true :: Cslib.Encoding.delimit u', [], [],
      Cslib.Encoding.delimit u' ++ (false :: true :: output)]
    ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length] out
  have hstep₁ : unpackResTM_machine.runFrom cfg₀ 1 =
      unpackResTM_cfg input p (some 5)
        ![true :: Cslib.Encoding.delimit u', [], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: output)]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 1] out := by
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    apply Turing.Cfg.ext
    · simp [cfg₀, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr]
    · simp [cfg₀, unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr]
    · funext i z
      fin_cases i <;>
        simp [cfg₀, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · funext i
      fin_cases i <;>
        simp [cfg₀, unpackResTM_cfg, unpackResTM_machine,
          Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
    · simp [cfg₀, unpackResTM_cfg, unpackResTM_machine,
        Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply]
  have hdispatch : unpackResTM_machine.runFrom cfg₀ 2 =
      unpackResTM_cfg input p (some 7)
        ![true :: Cslib.Encoding.delimit u', [true], [],
          Cslib.Encoding.delimit u' ++ (false :: true :: output)]
        ![(0 : ℤ), 0, 0, (Cslib.Encoding.delimit u').length + 2] out := by
    simpa [cfg₀] using
      unpackResTM_parseHalt_dispatchFlag input p u' output out
  intro n hn
  change (unpackResTM_machine.runFrom cfg₀ n).workTapePos 0 ∈
      Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
    (unpackResTM_machine.runFrom cfg₀ n).workTapePos 1 ∈ Finset.Icc (0 : ℤ) 0 ∧
    (unpackResTM_machine.runFrom cfg₀ n).workTapePos 2 ∈ Finset.Icc (0 : ℤ) 0 ∧
    (unpackResTM_machine.runFrom cfg₀ n).workTapePos 3 ∈
      Finset.Icc (-1 : ℤ)
        ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ)
  by_cases hnSmall : n < 2
  · cases n with
    | zero => simp [cfg₀, unpackResTM_cfg, Finset.mem_Icc,
        Turing.MultiTapeTM.runFrom]; omega
    | succ n =>
      cases n with
      | zero => rw [hstep₁]; simp [unpackResTM_cfg, Finset.mem_Icc]; omega
      | succ n => omega
  · by_cases hnLast : n = output.length + 3
    · subst n
      have hfinal : unpackResTM_machine.runFrom cfg₀ (output.length + 3) =
          unpackResTM_cfg input p (some 8)
            ![true :: Cslib.Encoding.delimit u', [true], [],
              Cslib.Encoding.delimit u' ++ (false :: true :: output)]
            ![(0 : ℤ), 0, 0,
              ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
            (out ++ output) := by
        simpa [cfg₀] using unpackResTM_parseHalt input p u' output out
      rw [hfinal]
      simp [unpackResTM_cfg, Finset.mem_Icc, List.length_append]; omega
    · have hnPrefix : n ≤ output.length + 2 := by omega
      have hnEq : n = 2 + (n - 2) := by omega
      have hprefix := unpackResTM_headRanges_parseHalt_stream_prefix
        input p u' output out (n - 2) (by omega)
      rw [hnEq, Turing.MultiTapeTM.runFrom_add, hdispatch, hprefix]
      simp [unpackResTM_cfg, Finset.mem_Icc, List.length_append]; omega

/-- Bound on the heads during the
right-to-left erase of a send action. -/
private theorem unpackResTM_headRanges_eraseSend (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (b : Bool) (out : List Bool) :
    ∀ n ≤ (Cslib.Encoding.delimit u' ++ [false, false]).length + 1,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [], [b],
            Cslib.Encoding.delimit u' ++ [false, false]]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ [false, false]).length : ℤ) - 1] out) n).workTapePos 0 ∈
          Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [], [b],
            Cslib.Encoding.delimit u' ++ [false, false]]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ [false, false]).length : ℤ) - 1] out) n).workTapePos 1 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [], [b],
            Cslib.Encoding.delimit u' ++ [false, false]]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ [false, false]).length : ℤ) - 1] out) n).workTapePos 2 ∈
          Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [], [b],
            Cslib.Encoding.delimit u' ++ [false, false]]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ [false, false]).length : ℤ) - 1] out) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit u' ++ [false, false, b]).length : ℤ) := by
  let frame := true :: Cslib.Encoding.delimit u'
  let remain := Cslib.Encoding.delimit u' ++ [false, false]
  let L := remain.length
  have hLen : L = 2 * u'.length + 3 := by
    simp [L, remain, List.length_append]
  have hloop : ∀ j ≤ L,
      unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8) ![frame, [], [b], remain]
          ![(0 : ℤ), 0, 0, (L : ℤ) - 1] out) j =
      unpackResTM_cfg input p (some 8)
        ![frame, [], [b], List.take (L - j) remain]
        ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - j] out := by
    intro j hj
    induction j with
    | zero =>
      simp [Turing.MultiTapeTM.runFrom, unpackResTM_cfg, frame, remain, L,
        List.take_of_length_le]
    | succ j ih =>
      have hpos : (L : ℤ) - 1 - j = ((L - (j + 1) : ℕ) : ℤ) := by omega
      have hcursor : (L : ℤ) + (-1 + -(j : ℤ)) =
          ((L - (j + 1) : ℕ) : ℤ) := by omega
      have hread : Turing.tapeOfList (List.take (L - j) remain)
          ((L - (j + 1) : ℕ) : ℤ) = some remain[L - (j + 1)] := by
        rw [show L - j = (L - (j + 1)) + 1 by omega,
          ← List.take_append_getElem (by omega : L - (j + 1) < remain.length),
          Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left (by omega : L - (j + 1) ≤ remain.length)]
      have hget : (List.take (L - j) remain)[L - (j + 1)]? =
          some remain[L - (j + 1)] := by
        simpa only [Turing.tapeOfList_ofNat] using hread
      have herase : Turing.tapeOfList (List.take (L - (j + 1)) remain) =
          Function.update (Turing.tapeOfList (List.take (L - j) remain))
            ((L - (j + 1) : ℕ) : ℤ) none := by
        rw [show L - j = (L - (j + 1)) + 1 by omega,
          ← List.take_append_getElem (by omega : L - (j + 1) < remain.length),
          Turing.tapeOfList_append_single]
        simp [List.length_take, Nat.min_eq_left (by omega : L - (j + 1) ≤ remain.length)]
      have heraseAt : Turing.tapeOfList (List.take (L - (j + 1)) remain) =
          Function.update (Turing.tapeOfList (List.take (L - j) remain))
            ((L : ℤ) + (-1 + -(j : ℤ))) none := by
        rw [hcursor]
        exact herase
      have hstep : unpackResTM_machine.step
          (unpackResTM_cfg input p (some 8)
            ![frame, [], [b], List.take (L - j) remain]
            ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - j] out) =
          unpackResTM_cfg input p (some 8)
            ![frame, [], [b], List.take (L - (j + 1)) remain]
            ![(0 : ℤ), 0, 0, (L : ℤ) - 1 - (j + 1)] out := by
        rw [Turing.MultiTapeTM.step_of_state rfl]
        rw [hpos]
        apply Turing.Cfg.ext
        · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
        · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
        · funext i
          fin_cases i
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
          · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget, hcursor, heraseAt]
        · funext i
          fin_cases i <;>
            simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
              Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget, sub_eq_add_neg,
              add_assoc]; omega
        · simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols, hget]
      rw [Turing.MultiTapeTM.runFrom_succ, ih (by omega), hstep]
      apply Turing.Cfg.ext
      · rfl
      · rfl
      · rfl
      · funext i
        fin_cases i <;> rfl
      · rfl
  intro n hn
  by_cases hnL : n ≤ L
  · have hnL' : n ≤ (Cslib.Encoding.delimit u' ++ [false, false]).length := by
      simpa [L, remain] using hnL
    have hmax : (L : ℤ) - 1 ≤
        (Cslib.Encoding.delimit u' ++ [false, false, b]).length := by
      simp [L, remain, List.length_append]; omega
    have hnL'' : n ≤ 2 * u'.length + 3 := by
      rw [← hLen]
      exact hnL
    have hnLcast : (n : ℤ) ≤ 2 * (u'.length : ℤ) + 3 := by exact_mod_cast hnL''
    have hlow : (-1 : ℤ) ≤ 2 * (u'.length : ℤ) + 2 - (n : ℤ) := by omega
    have hhigh : (L : ℤ) - 1 - (n : ℤ) ≤
        (Cslib.Encoding.delimit u' ++ [false, false, b]).length := by omega
    rw [hloop n hnL]
    simp [unpackResTM_cfg, Finset.mem_Icc, L, remain, List.length_append]
    omega
  · have hnot : ¬ n ≤ (Cslib.Encoding.delimit u' ++ [false, false]).length := by
      intro h
      apply hnL
      simpa [L, remain] using h
    have hn' : n = (Cslib.Encoding.delimit u' ++ [false, false]).length + 1 := by omega
    have hn'' : n = L + 1 := by simpa [L, remain] using hn'
    rw [hn'']
    have hfinal := unpackResTM_eraseSend input p u' b out
    rw [show L + 1 = remain.length + 1 by rfl, hfinal]
    simp [Turing.MultiTapeTM.wordsCfgAt, Finset.mem_Icc]; omega

/-- Tracking of the heads for a general state-8 erase. -/
private theorem unpackResTM_headRanges_eraseHalt_wordHeads
    (input : List Bool) (p : Fin (input.length + 2))
    (state halt tag w : List Bool) (out : List Bool) :
    ∀ n ≤ w.length + 1,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
          ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out) n).workTapePos 0 = 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
          ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out) n).workTapePos 1 = 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
          ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out) n).workTapePos 2 = 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
          ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ) (w.length : ℤ) := by
  induction w using List.reverseRecOn with
  | nil =>
      intro n hn
      cases n with
      | zero =>
          simp [Turing.MultiTapeTM.runFrom, unpackResTM_cfg]
      | succ n =>
          have hn0 : n = 0 := by
            simp only [List.length_nil] at hn
            omega
          subst n
          rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
          simp [unpackResTM_cfg, unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr,
            Turing.Action.apply, Turing.Cfg.workTapeSymbols,
            Turing.tapeOfList_nil]
  | append_singleton w b ih =>
      intro n hn
      cases n with
      | zero =>
          simp [Turing.MultiTapeTM.runFrom, unpackResTM_cfg, List.length_append]
      | succ k =>
          let c := unpackResTM_cfg input p (some 8) ![state, halt, tag, w ++ [b]]
            ![(0 : ℤ), 0, 0, ((w ++ [b]).length : ℤ) - 1] out
          have hread : c.workTapeSymbols 3 = some b := by
            simp [c, unpackResTM_cfg, Turing.Cfg.workTapeSymbols]
          have hstep : unpackResTM_machine.runFrom c 1 =
              unpackResTM_cfg input p (some 8) ![state, halt, tag, w]
                ![(0 : ℤ), 0, 0, (w.length : ℤ) - 1] out := by
            rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
            simp only [unpackResTM_machine, Turing.MultiTapeTM.tr_ofTr]
            rw [hread]
            apply Turing.Cfg.ext
            · simp [c, unpackResTM_cfg, Turing.Action.apply]
            · simp [c, unpackResTM_cfg, Turing.Action.apply]
            · funext i z
              fin_cases i
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
              · simp [c, unpackResTM_cfg, Turing.Action.apply,
                  Turing.tapeOfList_append_single, Function.update]
                by_cases hz : z = (w.length : ℤ)
                · subst z
                  simp
                · simp [hz]
            · funext i
              fin_cases i
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
              · simp [c, unpackResTM_cfg, Turing.Action.apply]
                omega
            · simp [c, unpackResTM_cfg, Turing.Action.apply]
          have hk : k ≤ w.length + 1 := by
            simp only [List.length_append, List.length_singleton] at hn
            omega
          rw [show k + 1 = 1 + k by omega, Turing.MultiTapeTM.runFrom_add, hstep]
          rcases ih k hk with ⟨h0, h1, h2, h3⟩
          refine ⟨h0, h1, h2, ?_⟩
          rw [Finset.mem_Icc] at h3 ⊢
          constructor
          · exact h3.1
          · have hlen : (w.length : ℤ) ≤ ((w ++ [b]).length : ℤ) := by simp
            omega

/-- Bound on the heads during the
right-to-left erase of a halt action. -/
private theorem unpackResTM_headRanges_eraseHalt (input : List Bool)
    (p : Fin (input.length + 2)) (u' output : List Bool) (out : List Bool) :
    ∀ n ≤ (Cslib.Encoding.delimit u' ++ (false :: true :: output)).length + 1,
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [true], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
          (out ++ output)) n).workTapePos 0 ∈
          Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [true], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
          (out ++ output)) n).workTapePos 1 ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [true], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
          (out ++ output)) n).workTapePos 2 ∈ Finset.Icc (0 : ℤ) 0 ∧
      (unpackResTM_machine.runFrom
        (unpackResTM_cfg input p (some 8)
          ![true :: Cslib.Encoding.delimit u', [true], [],
            Cslib.Encoding.delimit u' ++ (false :: true :: output)]
          ![(0 : ℤ), 0, 0,
            ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) - 1]
          (out ++ output)) n).workTapePos 3 ∈
          Finset.Icc (-1 : ℤ)
            ((Cslib.Encoding.delimit u' ++ (false :: true :: output)).length : ℤ) := by
  intro n hn
  have hrange := unpackResTM_headRanges_eraseHalt_wordHeads
    input p (true :: Cslib.Encoding.delimit u') [true] []
    (Cslib.Encoding.delimit u' ++ (false :: true :: output)) (out ++ output) n hn
  rcases hrange with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, h3⟩
  · rw [h0]
    simp only [Finset.mem_Icc]
    omega
  · rw [h1]
    simp
  · rw [h2]
    simp

/-- Combining the six phase bounds, using determinism to handle every time index and the fixed
configuration after halting, bounds the heads throughout the run. -/
private theorem unpackResTM_headRanges_join {input : List Bool}
    (tm : Turing.MultiTapeTM 4 Bool (Fin 9))
    (cfg₀ cfg₁ cfg₂ cfg₃ final : Turing.Cfg 4 Bool (Fin 9) input)
    (P : Turing.Cfg 4 Bool (Fin 9) input → Prop) (fuel t₁ t₂ t₃ t₄ : ℕ)
    (h₁ : tm.runFrom cfg₀ t₁ = cfg₁) (h₂ : tm.runFrom cfg₁ t₂ = cfg₂)
    (h₃ : tm.runFrom cfg₂ t₃ = cfg₃) (h₄ : tm.runFrom cfg₃ t₄ = final)
    (r₁ : ∀ n ≤ t₁, P (tm.runFrom cfg₀ n))
    (r₂ : ∀ n ≤ t₂, P (tm.runFrom cfg₁ n))
    (r₃ : ∀ n ≤ t₃, P (tm.runFrom cfg₂ n))
    (r₄ : ∀ n ≤ t₄, P (tm.runFrom cfg₃ n))
    (hfinal : P final) (hhalt : final.state = none) :
    ∀ c ∈ Turing.MultiTapeNTM.RunPath.ofDeterministic tm cfg₀ fuel, P c := by
  let τ := t₁ + (t₂ + (t₃ + t₄))
  have hend : tm.runFrom cfg₀ τ = final := by
    dsimp [τ]
    calc
      tm.runFrom cfg₀ (t₁ + (t₂ + (t₃ + t₄))) =
          tm.runFrom (tm.runFrom cfg₀ t₁) (t₂ + (t₃ + t₄)) := by
            rw [Turing.MultiTapeTM.runFrom_add]
      _ = tm.runFrom cfg₁ (t₂ + (t₃ + t₄)) := by rw [h₁]
      _ = tm.runFrom (tm.runFrom cfg₁ t₂) (t₃ + t₄) := by
            rw [Turing.MultiTapeTM.runFrom_add]
      _ = tm.runFrom cfg₂ (t₃ + t₄) := by rw [h₂]
      _ = tm.runFrom (tm.runFrom cfg₂ t₃) t₄ := by
            rw [Turing.MultiTapeTM.runFrom_add]
      _ = tm.runFrom cfg₃ t₄ := by rw [h₃]
      _ = final := h₄
  have hhalt' : (tm.runFrom cfg₀ τ).state = none := by rw [hend, hhalt]
  have h₁₂ : tm.runFrom cfg₀ (t₁ + t₂) = cfg₂ := by
    rw [Turing.MultiTapeTM.runFrom_add, h₁, h₂]
  have h₁₂₃ : tm.runFrom cfg₀ (t₁ + (t₂ + t₃)) = cfg₃ := by
    rw [Turing.MultiTapeTM.runFrom_add, h₁, Turing.MultiTapeTM.runFrom_add, h₂, h₃]
  intro c hc
  let path := Turing.MultiTapeNTM.RunPath.ofDeterministic tm cfg₀ fuel
  rcases hc with ⟨n, rfl⟩
  have hnrun : path n = tm.runFrom cfg₀ n.val := by
    calc
      path n = tm.runFrom path.head n.val :=
        Turing.MultiTapeTM.runPath_apply_eq_runFrom path n
      _ = tm.runFrom cfg₀ n.val := by congr 1
  change P (path n)
  rw [hnrun]
  by_cases hlate : τ ≤ n.val
  · rw [Turing.MultiTapeTM.runFrom_eq_of_halt tm cfg₀ hlate hhalt', hend]
    exact hfinal
  · have hbefore : n.val < τ := by dsimp [τ] at hlate ⊢; omega
    by_cases hcopy : n.val ≤ t₁
    · exact r₁ n.val hcopy
    · by_cases hrewind : n.val ≤ t₁ + t₂
      · have hn : n.val = t₁ + (n.val - t₁) := by omega
        rw [hn, Turing.MultiTapeTM.runFrom_add, h₁]
        exact r₂ (n.val - t₁) (by omega)
      · by_cases hparse : n.val ≤ t₁ + (t₂ + t₃)
        · have hn : n.val = (t₁ + t₂) + (n.val - (t₁ + t₂)) := by omega
          rw [hn, Turing.MultiTapeTM.runFrom_add, h₁₂]
          exact r₃ (n.val - (t₁ + t₂)) (by omega)
        · have hn : n.val = (t₁ + (t₂ + t₃)) +
              (n.val - (t₁ + (t₂ + t₃))) := by omega
          rw [hn, Turing.MultiTapeTM.runFrom_add, h₁₂₃]
          exact r₄ (n.val - (t₁ + (t₂ + t₃))) (by omega)

/-- Bound on the four work-head ranges throughout
the complete run, which gives the summed space bound. -/
private theorem unpackResTM_headRanges (input : List Bool)
    (p : Fin (input.length + 2)) (u' : List Bool) (act : PartyAct) (out : List Bool)
    (hact : act ≠ .stuck) :
    ∀ c ∈ (Turing.MultiTapeNTM.RunPath.ofDeterministic unpackResTM_machine
      (Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
        ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act] out)
      (12 * (u'.length + (encPartyAct act).length + 4))),
      c.workTapePos 0 ∈ Finset.Icc (-1 : ℤ) ((Cslib.Encoding.delimit u').length : ℤ) ∧
      c.workTapePos 1 ∈ Finset.Icc (0 : ℤ) 0 ∧
      c.workTapePos 2 ∈ Finset.Icc (0 : ℤ) 0 ∧
      c.workTapePos 3 ∈ Finset.Icc (-1 : ℤ)
        ((Cslib.Encoding.delimit u' ++ encPartyAct act).length : ℤ) := by
  let uWord := Cslib.Encoding.delimit u'
  let frame := true :: uWord
  let inputWord := uWord ++ encPartyAct act
  let cfg0 := Turing.MultiTapeTM.wordsCfgAt input p (some unpackResTM_machine.q₀)
    ![[], [], [], inputWord] out
  let cfg1 := unpackResTM_cfg input p (some 3)
    ![frame, [], [], inputWord]
    ![(uWord.length : ℤ), 0, 0, (uWord.length : ℤ)] out
  let cfg4 := unpackResTM_cfg input p (some 4)
    ![frame, [], [], inputWord]
    ![(0 : ℤ), 0, 0, (uWord.length : ℤ)] out
  let tCopy := 1 + uWord.length
  let tRewind := frame.length + 1
  let P : Turing.Cfg 4 Bool (Fin 9) input → Prop := fun c =>
    c.workTapePos 0 ∈ Finset.Icc (-1 : ℤ) (uWord.length : ℤ) ∧
    c.workTapePos 1 ∈ Finset.Icc (0 : ℤ) 0 ∧
    c.workTapePos 2 ∈ Finset.Icc (0 : ℤ) 0 ∧
    c.workTapePos 3 ∈ Finset.Icc (-1 : ℤ) (inputWord.length : ℤ)
  have hcopy : unpackResTM_machine.runFrom cfg0 tCopy = cfg1 := by
    simpa [cfg0, cfg1, tCopy, uWord, frame, inputWord, unpackResTM_machine] using
      unpackResTM_copyDelimit input p u' act out
  have hrewind : unpackResTM_machine.runFrom cfg1 tRewind = cfg4 := by
    simpa [cfg1, cfg4, tRewind, uWord, frame, inputWord, unpackResTM_machine] using
      unpackResTM_rewindState input p u' act out
  have hcopyRanges : ∀ n ≤ tCopy, P (unpackResTM_machine.runFrom cfg0 n) := by
    intro n hn
    simpa [P, cfg0, tCopy, uWord, frame, inputWord] using
      unpackResTM_headRanges_copyScan input p u' act out n hn
  have hrewindRanges : ∀ n ≤ tRewind, P (unpackResTM_machine.runFrom cfg1 n) := by
    intro n hn
    simpa [P, cfg1, tRewind, uWord, frame, inputWord] using
      unpackResTM_headRanges_rewindScan input p u' act out n hn
  cases act with
  | stuck => exact (hact rfl).elim
  | send b =>
    let remain := uWord ++ [false, false]
    let cfg3 := unpackResTM_cfg input p (some 8)
      ![frame, [], [b], remain]
      ![(0 : ℤ), 0, 0, (remain.length : ℤ) - 1] out
    let final := Turing.MultiTapeTM.wordsCfgAt input p (none : Option (Fin 9))
      ![frame, [], [b], []] out
    let tParse := 3
    let tErase := remain.length + 1
    have hparse : unpackResTM_machine.runFrom cfg4 tParse = cfg3 := by
      simpa [cfg3, cfg4, tParse, remain, frame, uWord, inputWord,
        encPartyAct, encPartyActFun] using
          unpackResTM_parseSend input p u' b out
    have herase : unpackResTM_machine.runFrom cfg3 tErase = final := by
      simpa [cfg3, final, tErase, remain, frame, uWord, unpackResTM_machine] using
        unpackResTM_eraseSend input p u' b out
    have hparseRanges : ∀ n ≤ tParse, P (unpackResTM_machine.runFrom cfg4 n) := by
      intro n hn
      simpa [P, cfg4, tParse, frame, uWord, inputWord, encPartyAct, encPartyActFun] using
        unpackResTM_headRanges_parseSend input p u' b out n hn
    have heraseRanges : ∀ n ≤ tErase, P (unpackResTM_machine.runFrom cfg3 n) := by
      intro n hn
      simpa [P, cfg3, tErase, remain, frame, uWord, inputWord, encPartyAct,
        encPartyActFun] using
        unpackResTM_headRanges_eraseSend input p u' b out n hn
    have hfinal : P final := by simp [P, final, inputWord, uWord]; omega
    exact unpackResTM_headRanges_join unpackResTM_machine cfg0 cfg1 cfg4 cfg3 final P _
      tCopy tRewind tParse tErase hcopy hrewind hparse herase hcopyRanges hrewindRanges
      hparseRanges heraseRanges hfinal (by rfl)
  | halt output =>
    let remain := uWord ++ (false :: true :: output)
    let cfg3 := unpackResTM_cfg input p (some 8)
      ![frame, [true], [], remain]
      ![(0 : ℤ), 0, 0, (remain.length : ℤ) - 1] (out ++ output)
    let final := Turing.MultiTapeTM.wordsCfgAt input p (none : Option (Fin 9))
      ![frame, [true], [], []]
      (out ++ output)
    let tParse := output.length + 3
    let tErase := remain.length + 1
    have hparse : unpackResTM_machine.runFrom cfg4 tParse = cfg3 := by
      simpa [cfg3, cfg4, tParse, remain, frame, uWord, inputWord,
        encPartyAct, encPartyActFun] using
          unpackResTM_parseHalt input p u' output out
    have herase : unpackResTM_machine.runFrom cfg3 tErase = final := by
      simpa [cfg3, final, tErase, remain, frame, uWord, unpackResTM_machine] using
        unpackResTM_eraseHalt input p u' output out
    have hparseRanges : ∀ n ≤ tParse, P (unpackResTM_machine.runFrom cfg4 n) := by
      intro n hn
      simpa [P, cfg4, tParse, frame, uWord, inputWord, encPartyAct, encPartyActFun] using
        unpackResTM_headRanges_parseHalt input p u' output out n hn
    have heraseRanges : ∀ n ≤ tErase, P (unpackResTM_machine.runFrom cfg3 n) := by
      intro n hn
      simpa [P, cfg3, tErase, remain, frame, uWord, inputWord, encPartyAct,
        encPartyActFun] using
        unpackResTM_headRanges_eraseHalt input p u' output out n hn
    have hfinal : P final := by simp [P, final, inputWord, uWord]; omega
    exact unpackResTM_headRanges_join unpackResTM_machine cfg0 cfg1 cfg4 cfg3 final P _
      tCopy tRewind tParse tErase hcopy hrewind hparse herase hcopyRanges hrewindRanges
      hparseRanges heraseRanges hfinal (by rfl)

/-- The result-splitting gadget: a finite-state four-tape machine that parses
`delimit u' ++ encPartyAct act` (for `act ≠ .stuck`) into the framed state `true :: delimit u'`,
a halted flag, a sent bit, and the output of a halt, in linear time and space. -/
theorem unpackResTM : ∃ (UnpackState : Type) (_ : Fintype UnpackState)
    (tm : Turing.MultiTapeTM 4 Bool UnpackState),
    ∀ {inp : List Bool} (u' : List Bool) (act : PartyAct) (pos : ℕ),
      act ≠ .stuck →
      Turing.MultiTapeTM.TransformsWordsAt tm inp pos pos
        ![[], [], [], Cslib.Encoding.delimit u' ++ encPartyAct act]
        ![true :: Cslib.Encoding.delimit u',
          match act with | .halt _ => [true] | _ => [],
          match act with | .send b => [b] | _ => [],
          []]
        (match act with | .halt out => out | _ => [])
        (12 * (u'.length + (encPartyAct act).length + 4))
        (4 * (u'.length + (encPartyAct act).length + 4)) := by
  refine ⟨Fin 9, inferInstance, unpackResTM_machine, ?_⟩
  intro inp u' act pos hact
  unfold Turing.MultiTapeTM.TransformsWordsAt
  intro input p ws out hpre
  rcases hpre with ⟨rfl, hp, rfl⟩
  let uWord := Cslib.Encoding.delimit u'
  let frame := true :: uWord
  let actionWord := encPartyAct act
  let inputWord := uWord ++ actionWord
  let stateWord := frame
  let haltWord := match act with | .halt _ => [true] | _ => []
  let tagWord := match act with | .send b => [b] | _ => []
  let outputWord := match act with | .halt output => output | _ => []
  let outputWords : Fin 4 → List Bool := ![stateWord, haltWord, tagWord, []]
  let cfg0 := Turing.MultiTapeTM.wordsCfgAt input p
    (some unpackResTM_machine.q₀) ![[], [], [], inputWord] out
  let cfg1 := unpackResTM_cfg input p (some 3)
    ![frame, [], [], inputWord] ![(uWord.length : ℤ), 0, 0, (uWord.length : ℤ)] out
  let tCopy := 1 + uWord.length
  have hcopy : unpackResTM_machine.runFrom cfg0 tCopy = cfg1 := by
    simpa [cfg0, cfg1, tCopy, uWord, frame, inputWord, actionWord,
      unpackResTM_machine] using unpackResTM_copyDelimit input p u' act out
  have hrun : unpackResTM_machine.runFrom cfg0
      (12 * (u'.length + (encPartyAct act).length + 4)) =
      Turing.MultiTapeTM.wordsCfgAt input p none outputWords (out ++ outputWord) := by
    cases act with
    | stuck => exact (hact rfl).elim
    | send b =>
      let remain := uWord ++ [false, false]
      let cfg2 := unpackResTM_cfg input p (some 8)
        ![frame, [], [b], remain]
        ![(0 : ℤ), 0, 0, (remain.length : ℤ) - 1] out
      let tParse := frame.length + 1 + 3
      let tErase := remain.length + 1
      have hrewind : unpackResTM_machine.runFrom cfg1 (frame.length + 1) =
          unpackResTM_cfg input p (some 4) ![frame, [], [], inputWord]
            ![(0 : ℤ), 0, 0, (uWord.length : ℤ)] out := by
        simpa [cfg1, frame, uWord, inputWord, actionWord, encPartyAct, encPartyActFun] using
          unpackResTM_rewindState input p u' (.send b) out
      have hparse : unpackResTM_machine.runFrom cfg1 tParse = cfg2 := by
        calc
          unpackResTM_machine.runFrom cfg1 tParse =
              unpackResTM_machine.runFrom
                (unpackResTM_machine.runFrom cfg1 (frame.length + 1)) 3 := by
            simp only [tParse]
            rw [Turing.MultiTapeTM.runFrom_add]
          _ = unpackResTM_machine.runFrom
                (unpackResTM_cfg input p (some 4)
                  ![frame, [], [], inputWord]
                  ![(0 : ℤ), 0, 0, (uWord.length : ℤ)] out) 3 := by
            rw [hrewind]
          _ = cfg2 := by
            simpa [cfg2, frame, uWord, inputWord, actionWord, remain,
              encPartyAct, encPartyActFun] using
                unpackResTM_parseSend input p u' b out
      have herase : unpackResTM_machine.runFrom cfg2 tErase =
          Turing.MultiTapeTM.wordsCfgAt input p none
            ![frame, [], [b], []] out := by
        simpa [cfg2, tErase, remain, frame, uWord, unpackResTM_machine] using
          unpackResTM_eraseSend input p u' b out
      have hrun' : unpackResTM_machine.runFrom cfg0 (tCopy + (tParse + tErase)) =
          Turing.MultiTapeTM.wordsCfgAt input p none
            ![frame, [], [b], []] out := by
        calc
          unpackResTM_machine.runFrom cfg0 (tCopy + (tParse + tErase)) =
              unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg0 tCopy)
                (tParse + tErase) := by rw [Turing.MultiTapeTM.runFrom_add]
          _ = unpackResTM_machine.runFrom cfg1 (tParse + tErase) := by rw [hcopy]
          _ = unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg1 tParse)
                tErase := by rw [Turing.MultiTapeTM.runFrom_add]
          _ = unpackResTM_machine.runFrom cfg2 tErase := by rw [hparse]
          _ = Turing.MultiTapeTM.wordsCfgAt input p none ![frame, [], [b], []] out := herase
      have htime : tCopy + (tParse + tErase) ≤
          12 * (u'.length + (encPartyAct (.send b)).length + 4) := by
        have hu : uWord.length = 2 * u'.length + 1 := by simp [uWord]
        dsimp [tCopy, tParse, tErase, remain, frame]
        simp [hu, encPartyAct, encPartyActFun, List.length_append]
        omega
      rw [Turing.MultiTapeTM.runFrom_eq_of_halt unpackResTM_machine cfg0 htime
        (by rw [hrun']; rfl)]
      simpa [outputWords, outputWord, frame, stateWord, haltWord, tagWord] using hrun'
    | halt output =>
      let remain := uWord ++ (false :: true :: output)
      let cfg2 := unpackResTM_cfg input p (some 8)
        ![frame, [true], [], remain]
        ![(0 : ℤ), 0, 0, (remain.length : ℤ) - 1] (out ++ output)
      let tParse := frame.length + 1 + output.length + 3
      let tErase := remain.length + 1
      have hparse : unpackResTM_machine.runFrom cfg1 tParse = cfg2 := by
        have hrewind : unpackResTM_machine.runFrom cfg1 (frame.length + 1) =
            unpackResTM_cfg input p (some 4) ![frame, [], [], inputWord]
              ![(0 : ℤ), 0, 0, (uWord.length : ℤ)] out := by
          simpa [cfg1, frame, uWord, inputWord, actionWord, encPartyAct, encPartyActFun] using
            unpackResTM_rewindState input p u' (.halt output) out
        calc
          unpackResTM_machine.runFrom cfg1 tParse =
              unpackResTM_machine.runFrom
                (unpackResTM_machine.runFrom cfg1 (frame.length + 1))
                (output.length + 3) := by
            rw [show tParse = (frame.length + 1) + (output.length + 3) by
              dsimp [tParse]
              omega, Turing.MultiTapeTM.runFrom_add]
          _ = unpackResTM_machine.runFrom
                (unpackResTM_cfg input p (some 4)
                  ![frame, [], [], inputWord]
                  ![(0 : ℤ), 0, 0, (uWord.length : ℤ)] out)
                (output.length + 3) := by
            rw [hrewind]
          _ = cfg2 := by
            simpa [cfg2, frame, uWord, inputWord, actionWord, remain,
              encPartyAct, encPartyActFun] using
                unpackResTM_parseHalt input p u' output out
      have herase : unpackResTM_machine.runFrom cfg2 tErase =
          Turing.MultiTapeTM.wordsCfgAt input p none
            ![frame, [true], [], []] (out ++ output) := by
        simpa [cfg2, tErase, remain, frame, uWord, unpackResTM_machine] using
          unpackResTM_eraseHalt input p u' output out
      have hrun' : unpackResTM_machine.runFrom cfg0 (tCopy + (tParse + tErase)) =
          Turing.MultiTapeTM.wordsCfgAt input p none
            ![frame, [true], [], []] (out ++ output) := by
        calc
          unpackResTM_machine.runFrom cfg0 (tCopy + (tParse + tErase)) =
              unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg0 tCopy)
                (tParse + tErase) := by rw [Turing.MultiTapeTM.runFrom_add]
          _ = unpackResTM_machine.runFrom cfg1 (tParse + tErase) := by rw [hcopy]
          _ = unpackResTM_machine.runFrom (unpackResTM_machine.runFrom cfg1 tParse)
                tErase := by rw [Turing.MultiTapeTM.runFrom_add]
          _ = unpackResTM_machine.runFrom cfg2 tErase := by rw [hparse]
          _ = Turing.MultiTapeTM.wordsCfgAt input p none ![frame, [true], [], []]
                (out ++ output) :=
            herase
      have htime : tCopy + (tParse + tErase) ≤
          12 * (u'.length + (encPartyAct (.halt output)).length + 4) := by
        have hu : uWord.length = 2 * u'.length + 1 := by simp [uWord]
        dsimp [tCopy, tParse, tErase, remain, frame]
        simp [hu, encPartyAct, encPartyActFun, List.length_append]
        omega
      rw [Turing.MultiTapeTM.runFrom_eq_of_halt unpackResTM_machine cfg0 htime
        (by rw [hrun']; rfl)]
      simpa [outputWords, outputWord, frame, stateWord, haltWord, tagWord] using hrun'
  let path := Turing.MultiTapeNTM.RunPath.ofDeterministic unpackResTM_machine cfg0
    (12 * (u'.length + (encPartyAct act).length + 4))
  have hranges := unpackResTM_headRanges input p u' act out hact
  have hpositions : ∀ c ∈ path, ∀ i, c.workTapePos i ∈ (fun i : Fin 4 =>
      if i.val = 0 then Finset.Icc (-1) (uWord.length : ℤ)
      else if i.val = 1 then Finset.Icc (0 : ℤ) 0
      else if i.val = 2 then Finset.Icc (0 : ℤ) 0
      else Finset.Icc (-1 : ℤ) (inputWord.length : ℤ)) i := by
    intro c hc i
    have hh := hranges c (by simpa [path, cfg0, uWord, inputWord, unpackResTM_machine] using hc)
    rcases hh with ⟨h0, h1, h2, h3⟩
    fin_cases i
    · simpa [uWord] using h0
    · exact h1
    · exact h2
    · simpa [inputWord, uWord] using h3
  have hspace := path.space_le_sum_card hpositions
  have hspaceBound : (∑ i : Fin 4, (if i.val = 0 then
        Finset.Icc (-1) (uWord.length : ℤ) else if i.val = 1 then
        Finset.Icc (0 : ℤ) 0 else if i.val = 2 then
        Finset.Icc (0 : ℤ) 0 else Finset.Icc (-1 : ℤ) (inputWord.length : ℤ)).card) ≤
      4 * (u'.length + (encPartyAct act).length + 4) := by
    have hu : uWord.length = 2 * u'.length + 1 := by simp [uWord]
    have hinput : inputWord.length = uWord.length + (encPartyAct act).length := by
      simp [inputWord, actionWord, uWord, List.length_append]
    rw [show (∑ i : Fin 4, (if i.val = 0 then
          Finset.Icc (-1 : ℤ) (uWord.length : ℤ) else if i.val = 1 then
          Finset.Icc (0 : ℤ) 0 else if i.val = 2 then
          Finset.Icc (0 : ℤ) 0 else Finset.Icc (-1 : ℤ) (inputWord.length : ℤ)).card) =
        (Finset.Icc (-1 : ℤ) (uWord.length : ℤ)).card +
          (Finset.Icc (0 : ℤ) (0 : ℤ)).card +
          (Finset.Icc (0 : ℤ) (0 : ℤ)).card +
          (Finset.Icc (-1 : ℤ) (inputWord.length : ℤ)).card by
        simp [Fin.sum_univ_succ]; ac_rfl]
    simp [Int.card_Icc, hu, hinput]
    omega
  have hspace' : path.space ≤ 4 * (u'.length + (encPartyAct act).length + 4) :=
    hspace.trans hspaceBound
  refine ⟨p, outputWords, outputWord, ?_, ?_, ?_⟩
  · simpa [cfg0, outputWords, outputWord, stateWord, haltWord, tagWord, frame, uWord,
      inputWord, List.append_assoc] using hrun
  · exact ⟨rfl, hp, rfl, rfl⟩
  · simpa [path, cfg0, uWord, inputWord] using hspace'

/-- Normalize the initial-state
computation and retain the output-length bound supplied by `ComputableInOWithOutput`. -/
private theorem exists_partyBodyTM_normalize_initial {σ : Type}
    {encS : σ ↪ List Bool} {I : List Bool → σ} {TI SI : List Bool → ℕ}
    (hI : Turing.MultiTapeTM.ComputableInOWithOutput I Turing.MultiTapeTM.encBits encS TI SI) :
    ∃ (cI kI : ℕ) (QI : Type) (_ : Finite QI)
      (tmI : Turing.MultiTapeTM kI Bool QI),
      (∀ w, tmI.ComputesTidilyInTimeAndSpace (Turing.MultiTapeTM.encBits w)
        (encS (I w)) (cI * (TI w + 1)) (cI * (SI w + 1))) ∧
      (∀ w, (encS (I w)).length ≤ cI * (SI w + 1)) := by
  obtain ⟨cI, ⟨kI, QI, hQI, tmI, htmI⟩, houtI⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hI
  exact ⟨cI, kI, QI, hQI, tmI, htmI, houtI⟩

/-- Normalize `F` once, with its
encoded-output length bound, so the resulting machine can be embedded on the call registers. -/
private theorem exists_partyBodyTM_normalize_transition {σ : Type}
    {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encS
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encS encPartyAct) TF SF) :
    ∃ (cF kF : ℕ) (QF : Type) (_ : Finite QF)
      (tmF : Turing.MultiTapeTM kF Bool QF),
      (∀ p, tmF.ComputesTidilyInTimeAndSpace
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encS
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) p)
        (Turing.MultiTapeTM.encProd encS encPartyAct (F p))
        (cF * (TF p + 1)) (cF * (SF p + 1))) ∧
      (∀ p, (Turing.MultiTapeTM.encProd encS encPartyAct (F p)).length ≤
        cF * (SF p + 1)) := by
  obtain ⟨cF, ⟨kF, QF, hQF, tmF, htmF⟩, houtF⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hF
  exact ⟨cF, kF, QF, hQF, tmF, htmF, houtF⟩

/-- There is a tidy linear-time machine for framing an input word as `delimit w`; it supplies the
word port of the shared transition machine. -/
private theorem exists_partyBodyTM_normalize_delimit :
    ∃ (cD kD : ℕ) (QD : Type) (_ : Finite QD)
      (tmD : Turing.MultiTapeTM kD Bool QD),
      ∀ w, tmD.ComputesTidilyInTimeAndSpace (Turing.MultiTapeTM.encBits w)
        (Cslib.Encoding.delimit w) (cD * (w.length + 1)) (cD * (w.length + 1)) := by
  obtain ⟨cD, kD, QD, hQD, tmD, htmD⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.linear
      (Turing.MultiTapeTM.ComputableInDegree.of_delimit
        (encIn := Turing.MultiTapeTM.encBits) (encMid := Turing.MultiTapeTM.encBits)
        (fun _ => rfl))
  exact ⟨cD, kD, QD, hQD, tmD, htmD⟩

/-- Write
`delimit w` onto the dedicated word port while preserving the state and event registers. -/
private theorem exists_partyBodyTM_sharedPipeline_frameInput
    {σ : Type} {encS : σ ↪ List Bool}
    (cD kD : ℕ) (QD : Type) [Finite QD] (tmD : Turing.MultiTapeTM kD Bool QD)
    (hDrun : ∀ w, tmD.ComputesTidilyInTimeAndSpace (Turing.MultiTapeTM.encBits w)
      (Cslib.Encoding.delimit w) (cD * (w.length + 1)) (cD * (w.length + 1)))
    (Kp : ℕ) (hK : kD + 3 ≤ Kp) :
    ∃ (PortQ : Type) (_ : Fintype PortQ)
      (portTM : Turing.MultiTapeTM (4 + Kp) Bool PortQ),
      ∀ (w : List Bool) (s : σ) (ev : Option Bool),
        ∃ t ≤ (cD + 5) * (w.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt portTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ : Fin Kp => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (Function.update (fun _ : Fin Kp => []) (⟨0, by omega⟩ : Fin Kp)
                (Cslib.Encoding.delimit w))) [] t sp := by
  let :Fintype QD := Fintype.ofFinite QD
  let port0 : Fin Kp := ⟨0, by omega⟩
  let dest : Fin (4 + Kp) := ⟨4, by omega⟩
  let slot (j : Fin (kD + 1)) : Fin Kp :=
    ⟨if j.val = kD then 0 else j.val + 1, by
      by_cases hj : j.val = kD
      · simp [hj]
        omega
      · have : j.val < kD := by omega
        simp [hj]
        omega⟩
  let e : Fin (kD + 1) ↪ Fin (4 + Kp) :=
    ⟨fun j => ⟨4 + (slot j).val, by have := (slot j).isLt; omega⟩, by
      intro i j hij
      have hh := congrArg Fin.val hij
      change 4 + (slot i).val = 4 + (slot j).val at hh
      have hslot : (slot i).val = (slot j).val := by
        omega
      apply Fin.ext
      by_cases hi : i.val = kD
      · by_cases hj : j.val = kD
        · omega
        · simp [slot, hi, hj] at hslot
      · by_cases hj : j.val = kD
        · simp [slot, hi, hj] at hslot
        · simp [slot, hi, hj] at hslot
          omega⟩
  have he (j : Fin (kD + 1)) : e j = Fin.natAdd 4 (slot j) := by
    apply Fin.ext
    rfl
  have hdest : e (Fin.last kD) = dest := by
    apply Fin.ext
    change 4 + (slot (Fin.last kD)).val = 4
    simp [slot]
  let :Fintype (QD ⊕ Turing.MultiTapeTM.RewindWorkState) := inferInstance
  let portTM := tmD.outputToWord.extendTapes e
  refine ⟨QD ⊕ Turing.MultiTapeTM.RewindWorkState, inferInstance, portTM, ?_⟩
  intro w s ev
  let ws (s : σ) (ev : Option Bool) : Fin (4 + Kp) → List Bool :=
    Fin.append ![true :: Cslib.Encoding.delimit (encS s),
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
      (fun _ : Fin Kp => [])
  let out := Cslib.Encoding.delimit w
  have hblank : ∀ j : Fin (kD + 1), ws s ev (e j) = [] := by
    intro j
    rw [he j]
    change (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
      (fun _ : Fin Kp => [])) (Fin.natAdd 4 (slot j)) = []
    rw [Fin.append_right]
  have hbase := (hDrun w).outputToWord_extendTapes e
  have hspec : Turing.MultiTapeTM.TransformsWordsAt portTM w 1 1 (ws s ev)
      (Function.update (ws s ev) dest out) []
      (cD * (w.length + 1) + out.length + 2)
      (cD * (w.length + 1) + 2 * out.length + kD + 4 + (4 + Kp - (kD + 1))) := by
    have hAt := hbase.transformsTapesAt
    apply hAt.wordsAt (p := 1) (p' := 1) (ws := ws s ev)
      (ws' := Function.update (ws s ev) dest out) (e := [])
    · intro q hq
      have hq1 : q = 1 := Fin.ext hq
      subst q
      exact ⟨rfl, rfl, hblank⟩
    · intro q q' v em hq hQ
      rcases hQ with ⟨hq', hws, hem⟩
      refine ⟨congrArg Fin.val hq', ?_, hem⟩
      simpa only [hdest, out] using hws
  have htime : cD * (w.length + 1) + out.length + 2 ≤
      (cD + 5) * (w.length + 1) := by
    have hout : out.length = 2 * w.length + 1 := by simp [out]
    rw [hout, Nat.add_mul]
    omega
  have hupdate : Function.update (ws s ev) dest out =
      Fin.append ![true :: Cslib.Encoding.delimit (encS s),
        Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
        (Function.update (fun _ : Fin Kp => []) port0 out) := by
    have hport0 : Fin.natAdd 4 port0 = dest := by
      apply Fin.ext
      simp [port0, dest]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hne : Fin.castAdd Kp j ≠ dest := by
        intro h
        have hh := congrArg Fin.val h
        simp [dest] at hh
        omega
      change Function.update
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ : Fin Kp => [])) dest out (Fin.castAdd Kp j) =
        Fin.append ![true :: Cslib.Encoding.delimit (encS s),
          Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
          (Function.update (fun _ : Fin Kp => []) port0 out) (Fin.castAdd Kp j)
      rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
    · by_cases hj : j = port0
      · subst j
        change Function.update
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ : Fin Kp => [])) dest out (Fin.natAdd 4 port0) =
          Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (Function.update (fun _ : Fin Kp => []) port0 out) (Fin.natAdd 4 port0)
        rw [← hport0]
        simp only [Function.update_self, Fin.append_right]
      · have hne : Fin.natAdd 4 j ≠ dest := by
          intro h
          have hji : j = port0 := by
            apply Fin.ext
            have hh := congrArg Fin.val (h.trans hport0.symm)
            change 4 + j.val = 4 + port0.val at hh
            omega
          exact (hj hji).elim
        change Function.update
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ : Fin Kp => [])) dest out (Fin.natAdd 4 j) =
          Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (Function.update (fun _ : Fin Kp => []) port0 out) (Fin.natAdd 4 j)
        simp only [Function.update_of_ne hne, Fin.append_right, Function.update_of_ne hj]
  refine ⟨cD * (w.length + 1) + out.length + 2, htime,
    cD * (w.length + 1) + 2 * out.length + kD + 4 + (4 + Kp - (kD + 1)), ?_⟩
  exact hspec.congr rfl rfl rfl (by simpa [port0, out] using hupdate) rfl

/-- Use `packCallTM` to consume the state, event and framed-input ports and put their product
encoding on the call port. -/
private theorem exists_partyBodyTM_sharedPipeline_packCall
    (Kp : ℕ) (hK : 2 ≤ Kp) :
    ∃ (PackPortQ : Type) (_ : Fintype PackPortQ)
      (packPortTM : Turing.MultiTapeTM (4 + Kp) Bool PackPortQ),
      ∀ (w u : List Bool) (ev : Option Bool),
        ∃ t ≤ 12 * (w.length + u.length + 4), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt packPortTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit u,
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (Function.update (fun _ : Fin Kp => []) (⟨0, by omega⟩ : Fin Kp)
                (Cslib.Encoding.delimit w)))
            (Fin.append ![[], [], [], []]
              (Function.update (fun _ : Fin Kp => []) (⟨1, by omega⟩ : Fin Kp)
                (Cslib.Encoding.delimit w ++ (Cslib.Encoding.delimit u ++
                  Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev)))) [] t sp := by
  let portW : Fin Kp := ⟨0, by omega⟩
  let portCall : Fin Kp := ⟨1, by omega⟩
  let e : Fin 4 ↪ Fin (4 + Kp) :=
    ⟨fun i => ⟨if i.val < 2 then i.val else i.val + 2, by
      by_cases h : i.val < 2 <;> simp [h] <;> omega⟩, by
      intro i j hij
      apply Fin.ext
      have hval := congrArg Fin.val hij
      have hi := i.isLt
      have hj := j.isLt
      change (if i.val < 2 then i.val else i.val + 2) =
        (if j.val < 2 then j.val else j.val + 2) at hval
      by_cases hi' : i.val < 2 <;> by_cases hj' : j.val < 2 <;>
        simp [hi', hj'] at hval <;> omega⟩
  refine ⟨Fin 9, inferInstance, packCallTM_machine.extendTapes e, ?_⟩
  intro w u ev
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let wWord := Cslib.Encoding.delimit w
  let uWord := Cslib.Encoding.delimit u
  let payload := Cslib.Encoding.delimit w ++
    (Cslib.Encoding.delimit u ++ evWord)
  have hpack : Turing.MultiTapeTM.TransformsWordsAt packCallTM_machine w 1 1
      ![true :: uWord, evWord, wWord, []] ![[], [], [], payload] []
      (12 * (w.length + u.length + 4))
      (4 * (12 * (w.length + u.length + 4) + 1)) := by
    unfold Turing.MultiTapeTM.TransformsWordsAt
    intro input p ws out hpre
    rcases hpre with ⟨hin, hp, hws⟩
    subst input
    subst ws
    let callPrefix := wWord ++ uWord
    let cfg0 := Turing.MultiTapeTM.wordsCfgAt w p (some packCallTM_machine.q₀)
      ![true :: uWord, evWord, wWord, []] out
    let cfg1 := packCallTM_cfg w p (some 2)
      ![true :: uWord, evWord, [], wWord] ![(0 : ℤ), 0, 0, wWord.length] out
    let cfg2 := packCallTM_cfg w p (some 5)
      ![[], evWord, [], callPrefix] ![(0 : ℤ), 0, 0, callPrefix.length] out
    let cfg3 := packCallTM_cfg w p (some 7)
      ![[], [], [], payload] ![(0 : ℤ), 0, 0, payload.length] out
    let cfg4 := Turing.MultiTapeTM.wordsCfgAt w p (none : Option (Fin 9))
      ![[], [], [], payload] out
    let t1 := 2 * wWord.length + 2
    let t2 := 2 * uWord.length + 4
    let t3 := 2 * evWord.length + 2
    let t4 := payload.length + 2
    have h1 := packCallTM_copyEraseW w p u w ev out
    have h2 := packCallTM_skipCopyEraseU w p u w ev out
    have h3 := packCallTM_copyEraseEvent w p u w ev out
    have h4 := packCallTM_rewindCall w p u w ev out
    have htotal : t1 + (t2 + (t3 + t4)) ≤ 12 * (w.length + u.length + 4) := by
      have he : evWord.length ≤ 2 := by
        cases ev <;> simp [evWord]
      have hw : wWord.length = 2 * w.length + 1 := by simp [wWord]
      have hu : uWord.length = 2 * u.length + 1 := by simp [uWord]
      have hpay : payload.length = wWord.length + uWord.length + evWord.length := by
        simp [payload, wWord, uWord, List.length_append, Nat.add_assoc]
      dsimp [t1, t2, t3, t4]
      rw [hw, hu, hpay]
      omega
    have hrun' : packCallTM_machine.runFrom cfg0 (t1 + (t2 + (t3 + t4))) = cfg4 := by
      calc
        packCallTM_machine.runFrom cfg0 (t1 + (t2 + (t3 + t4))) =
            packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg0 t1)
              (t2 + (t3 + t4)) := by rw [Turing.MultiTapeTM.runFrom_add]
        _ = packCallTM_machine.runFrom cfg1 (t2 + (t3 + t4)) := by
          have h1' : packCallTM_machine.runFrom cfg0 t1 = cfg1 := by
            simpa [cfg0, cfg1, t1, wWord, uWord, evWord] using h1
          rw [h1']
        _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg1 t2)
              (t3 + t4) := by rw [Turing.MultiTapeTM.runFrom_add]
        _ = packCallTM_machine.runFrom cfg2 (t3 + t4) := by
          have h2' : packCallTM_machine.runFrom cfg1 t2 = cfg2 := by
            simpa [cfg1, cfg2, t2, callPrefix, wWord, uWord, evWord] using h2
          rw [h2']
        _ = packCallTM_machine.runFrom (packCallTM_machine.runFrom cfg2 t3) t4 := by
          rw [Turing.MultiTapeTM.runFrom_add]
        _ = packCallTM_machine.runFrom cfg3 t4 := by
          have h3' : packCallTM_machine.runFrom cfg2 t3 = cfg3 := by
            simpa [cfg2, cfg3, t3, callPrefix, wWord, uWord, evWord, payload] using h3
          rw [h3']
        _ = cfg4 := by
          have h4' : packCallTM_machine.runFrom cfg3 t4 = cfg4 := by
            simpa [cfg3, cfg4, t4, wWord, uWord, evWord, payload] using h4
          exact h4'
    have hrun : packCallTM_machine.runFrom cfg0
        (12 * (w.length + u.length + 4)) = cfg4 := by
      rw [Turing.MultiTapeTM.runFrom_eq_of_halt packCallTM_machine cfg0 htotal
        (by rw [hrun']; rfl)]
      exact hrun'
    let path := Turing.MultiTapeNTM.RunPath.ofDeterministic packCallTM_machine cfg0
      (12 * (w.length + u.length + 4))
    refine ⟨p, ![[], [], [], payload], [], ?_, ⟨rfl, hp, rfl, rfl⟩, ?_⟩
    · simpa [cfg0, cfg4, List.append_nil, wWord, uWord, evWord, payload,
        packCallTM_machine] using hrun
    · have htime : path.time = 12 * (w.length + u.length + 4) := rfl
      simpa [htime] using
        (Turing.MultiTapeNTM.RunPath.space_le_mul_time_add_one path)
  let before := Fin.append ![true :: Cslib.Encoding.delimit u, evWord, [], []]
    (Function.update (fun _ : Fin Kp => []) (⟨0, by omega⟩ : Fin Kp)
      (Cslib.Encoding.delimit w))
  let after := Fin.append ![[], [], [], []]
    (Function.update (fun _ : Fin Kp => []) (⟨1, by omega⟩ : Fin Kp) payload)
  have hbefore (i : Fin 4) : before (e i) =
      ![true :: Cslib.Encoding.delimit u, evWord, Cslib.Encoding.delimit w, []] i := by
    fin_cases i
    · change Fin.append ![true :: Cslib.Encoding.delimit u, evWord, [], []]
        (Function.update (fun _ : Fin Kp => []) portW (Cslib.Encoding.delimit w))
        (Fin.castAdd Kp (0 : Fin 4)) = _
      rw [Fin.append_left]
      rfl
    · change Fin.append ![true :: Cslib.Encoding.delimit u, evWord, [], []]
        (Function.update (fun _ : Fin Kp => []) portW (Cslib.Encoding.delimit w))
        (Fin.castAdd Kp (1 : Fin 4)) = _
      rw [Fin.append_left]
      rfl
    · change Fin.append ![true :: Cslib.Encoding.delimit u, evWord, [], []]
        (Function.update (fun _ : Fin Kp => []) portW (Cslib.Encoding.delimit w))
        (Fin.natAdd 4 portW) = _
      rw [Fin.append_right]
      simp [portW]
    · change Fin.append ![true :: Cslib.Encoding.delimit u, evWord, [], []]
        (Function.update (fun _ : Fin Kp => []) portW (Cslib.Encoding.delimit w))
        (Fin.natAdd 4 portCall) = _
      rw [Fin.append_right]
      simp [portCall, portW]
  have hafter (i : Fin 4) : after (e i) = ![[], [], [], payload] i := by
    fin_cases i
    · change Fin.append ![[], [], [], []]
        (Function.update (fun _ : Fin Kp => []) portCall payload)
        (Fin.castAdd Kp (0 : Fin 4)) = _
      rw [Fin.append_left]
      rfl
    · change Fin.append ![[], [], [], []]
        (Function.update (fun _ : Fin Kp => []) portCall payload)
        (Fin.castAdd Kp (1 : Fin 4)) = _
      rw [Fin.append_left]
      rfl
    · change Fin.append ![[], [], [], []]
        (Function.update (fun _ : Fin Kp => []) portCall payload)
        (Fin.natAdd 4 portW) = _
      rw [Fin.append_right]
      simp [portW, portCall]
    · change Fin.append ![[], [], [], []]
        (Function.update (fun _ : Fin Kp => []) portCall payload)
        (Fin.natAdd 4 portCall) = _
      rw [Fin.append_right]
      simp [portCall]
  have hframe (i : Fin (4 + Kp)) (hi : i ∉ Set.range e) : after i = before i := by
    cases i using Fin.addCases with
    | left j =>
      fin_cases j
      · exact (hi ⟨⟨0, by omega⟩, by
          apply Fin.ext
          simp [e]⟩).elim
      · exact (hi ⟨⟨1, by omega⟩, by
          apply Fin.ext
          simp [e]⟩).elim
      · simp [after, before, Fin.append_left]
      · simp [after, before, Fin.append_left]
    | right j =>
      have hjW : j ≠ (⟨0, by omega⟩ : Fin Kp) := by
        intro hj
        apply hi
        refine ⟨⟨2, by omega⟩, ?_⟩
        apply Fin.ext
        simp [e, hj]
      have hjCall : j ≠ (⟨1, by omega⟩ : Fin Kp) := by
        intro hj
        apply hi
        refine ⟨⟨3, by omega⟩, ?_⟩
        apply Fin.ext
        simp [e, hj]
      simp [after, before, Fin.append_right, hjW, hjCall]
  have htrans := hpack.extendTapes e hbefore hafter hframe
  exact ⟨12 * (w.length + u.length + 4), le_rfl,
    4 * (12 * (w.length + u.length + 4) + 1) + (4 + Kp - 4), by
      simpa [before, after, evWord, payload] using htrans⟩

/-- Run `tmF` on
the call port with the result port selected as its output register, preserving the call. -/
private theorem exists_partyBodyTM_sharedPipeline_runTransition
    {σ : Type} {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (cF kF : ℕ) (QF : Type) [Finite QF] (tmF : Turing.MultiTapeTM kF Bool QF)
    (hFrun : ∀ p, tmF.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encS
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) p)
      (Turing.MultiTapeTM.encProd encS encPartyAct (F p))
      (cF * (TF p + 1)) (cF * (SF p + 1)))
    (hFout : ∀ p, (Turing.MultiTapeTM.encProd encS encPartyAct (F p)).length ≤
      cF * (SF p + 1))
    (Kp : ℕ) (hK : kF + 4 ≤ Kp) :
    ∃ (RunPortQ : Type) (_ : Fintype RunPortQ)
      (runPortTM : Turing.MultiTapeTM (4 + Kp) Bool RunPortQ),
      ∀ (w : List Bool) (s : σ) (ev : Option Bool),
        let p := (w, (s, ev))
        let call := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encS
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) p
        let result := Turing.MultiTapeTM.encProd encS encPartyAct (F p)
        ∃ t ≤ (2 * cF + 6) * (TF p + SF p + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt runPortTM w 1 1
            (Fin.append ![[], [], [], []]
              (Function.update (fun _ : Fin Kp => []) (⟨1, by omega⟩ : Fin Kp) call))
            (Fin.append ![[], [], [], []]
              (Function.update
                (Function.update (fun _ : Fin Kp => []) (⟨1, by omega⟩ : Fin Kp) call)
                (⟨2, by omega⟩ : Fin Kp) result)) [] t sp := by
  let :Fintype QF := Fintype.ofFinite QF
  let callPort : Fin Kp := ⟨1, by omega⟩
  let resultPort : Fin Kp := ⟨2, by omega⟩
  let sparePort : Fin Kp := ⟨0, by omega⟩
  let scratch : Fin kF ↪ Fin (4 + Kp) :=
    (Fin.natAddEmb 7).trans (Fin.castLEEmb (by omega))
  let ports : Fin 3 ↪ Fin (4 + Kp) :=
    ⟨![Fin.natAdd 4 resultPort, Fin.natAdd 4 callPort, Fin.natAdd 4 sparePort], by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Fin.natAdd, callPort, resultPort, sparePort]⟩
  have hscratch (i : Fin kF) : 7 ≤ (scratch i).val := by
    simp [scratch]
  have hports (i : Fin 3) : (ports i).val < 7 := by
    fin_cases i <;> simp [ports, callPort, resultPort, sparePort]
  have hdis : Disjoint (Set.range scratch) (Set.range ports) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have hv := congrArg Fin.val h
    have hsi := hscratch i
    have hpj := hports j
    omega
  let e : Fin (kF + 3) ↪ Fin (4 + Kp) :=
    Fin.Embedding.append (x := scratch) (y := ports) hdis
  have hcallPort : e (Fin.natAdd (kF + 1) (0 : Fin 2)) = Fin.natAdd 4 callPort := by
    have hidx : Fin.natAdd (kF + 1) (0 : Fin 2) = Fin.natAdd kF (1 : Fin 3) := by
      apply Fin.ext
      rfl
    rw [hidx]
    apply Fin.ext
    simp [e, Fin.Embedding.coe_append, ports, callPort, resultPort, sparePort]
  have hresultPort : e ((Fin.last kF).castAdd 2) = Fin.natAdd 4 resultPort := by
    have hidx : (Fin.last kF).castAdd 2 = Fin.natAdd kF (0 : Fin 3) := by
      apply Fin.ext
      rfl
    rw [hidx]
    apply Fin.ext
    simp [e, Fin.Embedding.coe_append, ports, callPort, resultPort, sparePort]
  let RunPortQ := MarkWorkState ⊕ (QF ⊕ RewindWorkState) ⊕ MarkWorkState
  let runPortTM : Turing.MultiTapeTM (4 + Kp) Bool RunPortQ :=
    (tmF.onWords true).freezeInput.extendTapes e
  refine ⟨RunPortQ, inferInstance, runPortTM, ?_⟩
  intro w s ev
  let p := (w, (s, ev))
  let call := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encS
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) p
  let result := Turing.MultiTapeTM.encProd encS encPartyAct (F p)
  let initial : Fin (4 + Kp) → List Bool :=
    Function.update (fun _ => []) (Fin.natAdd 4 callPort) call
  let dest := e ((Fin.last kF).castAdd 2)
  have hwords : ∀ i : Fin (kF + 3),
      initial (e i) = Function.update (fun _ : Fin (kF + 3) => [])
        (Fin.natAdd (kF + 1) (0 : Fin 2)) call i := by
    intro i
    by_cases hi : i = Fin.natAdd (kF + 1) (0 : Fin 2)
    · subst i
      simp [initial, hcallPort]
    · have hnot : e i ≠ Fin.natAdd 4 callPort := by
        intro heq
        apply hi
        exact e.injective (heq.trans hcallPort.symm)
      simp [initial, hnot, hi]
  have htidy : tmF.ComputesTidilyInTimeAndSpace call result
      (cF * (TF p + 1)) (cF * (SF p + 1)) := by
    simpa [call, result] using hFrun p
  have hrun : Turing.MultiTapeTM.TransformsWordsAt runPortTM w 1 1 initial
      (Function.update initial dest result) []
      (cF * (TF p + 1) + result.length + 6)
      (cF * (SF p + 1) + 2 * call.length + 2 * result.length +
        3 * kF + 18 + (4 + Kp - (kF + 3))) := by
    rintro input pos tapes out ⟨rfl, hp, hws⟩
    subst tapes
    let c := wordsCfgAt input pos (none : Option Unit) initial out
    have hr := htidy.runsBetween_onWords true e c
      (fun i => congrArg Turing.tapeOfList (hwords i)) (fun _ => rfl)
    refine ⟨pos, Function.update initial dest result, [], ?_, ⟨rfl, hp, rfl, rfl⟩, hr.2⟩
    rw [List.append_nil]
    exact hr.1.trans
      (Turing.Cfg.ext rfl rfl
        (Function.comp_update Turing.tapeOfList initial dest result).symm rfl rfl)
  have htime : cF * (TF p + 1) + result.length + 6 ≤
      (2 * cF + 6) * (TF p + SF p + 1) := by
    have hout := hFout p
    nlinarith
  have hbefore : initial = Fin.append ![[], [], [], []]
      (Function.update (fun _ : Fin Kp => []) callPort call) := by
    have hblank : (fun _ : Fin (4 + Kp) => ([] : List Bool)) =
        Fin.append ![[], [], [], []] (fun _ : Fin Kp => ([] : List Bool)) := by
      funext i
      cases i using Fin.addCases with
      | left j => fin_cases j <;> simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    dsimp [initial]
    rw [hblank]
    rw [← Fin.append_update_right]
  have hafter : Function.update initial dest result =
      Fin.append ![[], [], [], []]
        (Function.update (Function.update (fun _ : Fin Kp => []) callPort call)
          resultPort result) := by
    rw [hbefore, show dest = Fin.natAdd 4 resultPort from hresultPort]
    rw [← Fin.append_update_right]
  refine ⟨cF * (TF p + 1) + result.length + 6, htime, ?_, ?_⟩
  · exact cF * (SF p + 1) + 2 * call.length + 2 * result.length +
      3 * kF + 18 + (4 + Kp - (kF + 3))
  · have hrunFinal := hrun.congr rfl rfl hbefore.symm hafter rfl
    simpa [runPortTM, p, call, result, callPort, resultPort] using hrunFinal

/-- Clear the
call register after `tmF` has finished, preserving the result register. -/
private theorem exists_partyBodyTM_sharedPipeline_clearCall
    (Kp : ℕ) (hK : 3 ≤ Kp) :
    ∃ (ClearPortQ : Type) (_ : Fintype ClearPortQ)
      (clearPortTM : Turing.MultiTapeTM (4 + Kp) Bool ClearPortQ),
      ∀ (input call result : List Bool),
        ∃ t ≤ 3 * (call.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt clearPortTM input 1 1
            (Fin.append ![[], [], [], []]
              (Function.update
                (Function.update (fun _ : Fin Kp => []) (⟨1, by omega⟩ : Fin Kp) call)
                (⟨2, by omega⟩ : Fin Kp) result))
            (Fin.append ![[], [], [], []]
              (Function.update (fun _ : Fin Kp => []) (⟨2, by omega⟩ : Fin Kp) result))
            [] t sp := by
  let ClearPortQ := Unit ⊕ Turing.MultiTapeTM.RewindWorkState
  let p1 : Fin Kp := ⟨1, by omega⟩
  let p2 : Fin Kp := ⟨2, by omega⟩
  let i1 : Fin (4 + Kp) := Fin.natAdd 4 p1
  let clearBase : Turing.MultiTapeTM (4 + Kp) Bool ClearPortQ :=
    (Turing.MultiTapeTM.clearWork Bool).extendTapes (Turing.MultiTapeTM.tapeEmb i1)
  let clearPortTM := clearBase.freezeInput
  let :Fintype ClearPortQ := inferInstance
  refine ⟨ClearPortQ, inferInstance, clearPortTM, ?_⟩
  intro input call result
  let ws := Fin.append ![[], [], [], []]
    (Function.update (Function.update (fun _ : Fin Kp => []) p1 call) p2 result)
  let ws' := Fin.append ![[], [], [], []] (Function.update (fun _ : Fin Kp => []) p2 result)
  have hp12 : p1 ≠ p2 := by
    intro h
    have := congrArg Fin.val h
    simp [p1, p2] at this
  have hclear : Turing.MultiTapeTM.TransformsTapes clearBase
      (fun _ tapes => tapes i1 = call)
      (fun _ tapes tapes' emitted => tapes' = Function.update tapes i1 [] ∧ emitted = [])
      (3 * (call.length + 1)) (call.length + 1 + (4 + Kp)) :=
    Turing.MultiTapeTM.transformsTapes_clearWork_tapeEmb i1 call
  have hwords : Turing.MultiTapeTM.TransformsWords clearBase ws ws' []
      (3 * (call.length + 1)) (call.length + 1 + (4 + Kp)) := by
    apply hclear.words (ws := ws) (ws' := ws') (e := [])
    · intro _
      change Fin.append ![[], [], [], []]
        (Function.update (Function.update (fun _ : Fin Kp => []) p1 call) p2 result)
        (Fin.natAdd 4 p1) = call
      rw [Fin.append_right]
      simp [Function.update_of_ne hp12]
    · intro _ tapes' emitted ⟨hupdate, hemitted⟩
      constructor
      · have hwsUpdate : Function.update ws i1 [] = ws' := by
          funext j
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · have hne : Fin.castAdd Kp j ≠ Fin.natAdd 4 p1 := by
              intro h
              have hval := congrArg Fin.val h
              have hv : j.val = 4 + p1.val := by simpa using hval
              omega
            change Function.update (Fin.append ![[], [], [], []]
                (Function.update (Function.update (fun _ : Fin Kp => []) p1 call) p2 result))
                (Fin.natAdd 4 p1) [] (Fin.castAdd Kp j) =
              Fin.append ![[], [], [], []]
                (Function.update (fun _ : Fin Kp => []) p2 result) (Fin.castAdd Kp j)
            rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
          · by_cases hj1 : j = p1
            · subst j
              change Function.update (Fin.append ![[], [], [], []]
                  (Function.update (Function.update (fun _ : Fin Kp => []) p1 call) p2 result))
                  (Fin.natAdd 4 p1) [] (Fin.natAdd 4 p1) =
                Fin.append ![[], [], [], []]
                  (Function.update (fun _ : Fin Kp => []) p2 result) (Fin.natAdd 4 p1)
              rw [Function.update_self, Fin.append_right]
              simp [Function.update_of_ne hp12]
            · have hne : Fin.natAdd 4 j ≠ Fin.natAdd 4 p1 := by
                intro h
                have hval := congrArg Fin.val h
                have hv : j.val = p1.val := by simpa using hval
                exact hj1 (Fin.ext hv)
              change Function.update (Fin.append ![[], [], [], []]
                  (Function.update (Function.update (fun _ : Fin Kp => []) p1 call) p2 result))
                  (Fin.natAdd 4 p1) [] (Fin.natAdd 4 j) =
                Fin.append ![[], [], [], []]
                  (Function.update (fun _ : Fin Kp => []) p2 result) (Fin.natAdd 4 j)
              rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]
              by_cases hj2 : j = p2
              · subst j
                simp [Function.update_self]
              · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
        rw [hwsUpdate] at hupdate
        exact hupdate
      · exact hemitted
  have hwordsAt := hwords.freezeInput input 1
  refine ⟨3 * (call.length + 1), le_rfl, call.length + 1 + (4 + Kp), ?_⟩
  simpa [clearPortTM, clearBase, ws, ws', p1, p2, i1] using hwordsAt

/-- Parse the
result encoding and place the persistent state, tag, halted flag, and halting output on their
dedicated registers. -/
private theorem exists_partyBodyTM_sharedPipeline_unpackResult
    {σ : Type} {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    (Kp : ℕ) (hK : 3 ≤ Kp)
    (hns : ∀ w s ev, (F (w, (s, ev))).2 ≠ .stuck) :
    ∃ (UnpackPortQ : Type) (_ : Fintype UnpackPortQ)
      (unpackPortTM : Turing.MultiTapeTM (4 + Kp) Bool UnpackPortQ),
      ∀ (w : List Bool) (s : σ) (ev : Option Bool),
        ∃ t ≤ 12 * ((encS (F (w, (s, ev))).1).length +
          (encPartyAct (F (w, (s, ev))).2).length + 4), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt unpackPortTM w 1 1
            (Fin.append ![[], [], [], []]
              (Function.update (fun _ : Fin Kp => []) (⟨2, by omega⟩ : Fin Kp)
                (Turing.MultiTapeTM.encProd encS encPartyAct (F (w, (s, ev))))))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS (F (w, (s, ev))).1), [],
              match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
              match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
              (fun _ : Fin Kp => []))
            (match (F (w, (s, ev))).2 with | .halt out => out | _ => []) t sp := by
  classical
  obtain ⟨UnpackState, hUnpackState, unpackTM, hunpack⟩ := unpackResTM
  let e : Fin 4 ↪ Fin (4 + Kp) :=
    ⟨fun i =>
      ⟨if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 2 else 6,
        by split_ifs <;> omega⟩,
      fun a b hab => by
        apply Fin.ext
        have hv := congrArg Fin.val hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
  refine ⟨UnpackState, hUnpackState, unpackTM.extendTapes e, ?_⟩
  intro w s ev
  let port2 : Fin Kp := ⟨2, by omega⟩
  let u := encS (F (w, (s, ev))).1
  let inWords : Fin (4 + Kp) → List Bool :=
    Fin.append ![[], [], [], []] (Function.update (fun _ : Fin Kp => []) port2
      (Turing.MultiTapeTM.encProd encS encPartyAct (F (w, (s, ev)))))
  let outWords : Fin (4 + Kp) → List Bool :=
    Fin.append ![true :: Cslib.Encoding.delimit (encS (F (w, (s, ev))).1), [],
      match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
      match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []] (fun _ => [])
  have e0 : e 0 = Fin.castAdd Kp 0 := by apply Fin.ext; simp [e]
  have e1 : e 1 = Fin.castAdd Kp 3 := by apply Fin.ext; simp [e]
  have e2 : e 2 = Fin.castAdd Kp 2 := by apply Fin.ext; simp [e]
  have e3 : e 3 = Fin.natAdd 4 port2 := by apply Fin.ext; simp [e, port2]
  have ho : ∀ i : Fin 4,
      outWords (e i) = ![true :: Cslib.Encoding.delimit u,
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [], []] i := by
    intro i
    fin_cases i
    · change outWords (e 0) = _
      rw [e0]
      change Fin.append ![true :: Cslib.Encoding.delimit u, [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
        (fun _ : Fin Kp => []) (Fin.castAdd Kp 0) = _
      rw [Fin.append_left]
      rfl
    · change outWords (e 1) = _
      rw [e1]
      change Fin.append ![true :: Cslib.Encoding.delimit u, [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
        (fun _ : Fin Kp => []) (Fin.castAdd Kp 3) = _
      rw [Fin.append_left]
      rfl
    · change outWords (e 2) = _
      rw [e2]
      change Fin.append ![true :: Cslib.Encoding.delimit u, [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
        (fun _ : Fin Kp => []) (Fin.castAdd Kp 2) = _
      rw [Fin.append_left]
      rfl
    · change outWords (e 3) = _
      rw [e3]
      change Fin.append ![true :: Cslib.Encoding.delimit u, [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
        (fun _ : Fin Kp => []) (Fin.natAdd 4 port2) = _
      rw [Fin.append_right]
      rfl
  have hsmall := hunpack (inp := w) u (F (w, (s, ev))).2 1 (hns w s ev)
  have hi : ∀ i : Fin 4,
      inWords (e i) = ![[], [], [], Cslib.Encoding.delimit u ++
        encPartyAct (F (w, (s, ev))).2] i := by
    intro i
    fin_cases i
    · change inWords (e 0) = _
      rw [e0]
      rfl
    · change inWords (e 1) = _
      rw [e1]
      rfl
    · change inWords (e 2) = _
      rw [e2]
      rfl
    · change inWords (e 3) = _
      dsimp only [inWords]
      rw [e3, Fin.append_right, Function.update_self]
      change Turing.MultiTapeTM.encProd encS encPartyAct (F (w, (s, ev))) =
        Cslib.Encoding.delimit u ++ encPartyAct (F (w, (s, ev))).2
      rw [Turing.MultiTapeTM.encProd_apply]
  have hextra : ∀ i ∉ Set.range e, outWords i = inWords i := by
    intro i hi
    cases i using Fin.addCases with
    | left i =>
      fin_cases i
      · exact (hi ⟨0, e0⟩).elim
      · rfl
      · exact (hi ⟨2, e2⟩).elim
      · exact (hi ⟨1, e1⟩).elim
    | right i =>
      by_cases h : i = port2
      · subst i
        exact (hi ⟨3, e3⟩).elim
      · simp [outWords, inWords, Fin.append, Function.update_of_ne h]
  have hlift := Turing.MultiTapeTM.TransformsWordsAt.extendTapes hsmall e hi ho hextra
  let t := 12 * (u.length + (encPartyAct (F (w, (s, ev))).2).length + 4)
  refine ⟨t, ?_, 4 * (u.length + (encPartyAct (F (w, (s, ev))).2).length + 4) +
    ((4 + Kp) - 4), ?_⟩
  · simp [t, u]
  · exact hlift

/-- Construct the shared transition machine that
frames the call, runs the tidy transition machine on its registers, clears the call tape, and
splits the result into persistent state, tag, halted flag, and output. -/
private theorem exists_partyBodyTM_sharedPipeline
    {σ : Type} {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (cF kF : ℕ) (QF : Type) [Finite QF] (tmF : Turing.MultiTapeTM kF Bool QF)
    (hFrun : ∀ p, tmF.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encS
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) p)
      (Turing.MultiTapeTM.encProd encS encPartyAct (F p))
      (cF * (TF p + 1)) (cF * (SF p + 1)))
    (hFout : ∀ p, (Turing.MultiTapeTM.encProd encS encPartyAct (F p)).length ≤
      cF * (SF p + 1))
    (hns : ∀ w s ev, (F (w, (s, ev))).2 ≠ .stuck) :
    ∃ (Kp : ℕ) (PipeQ : Type) (_ : Fintype PipeQ)
      (pipeTM : Turing.MultiTapeTM (4 + Kp) Bool PipeQ) (Cp : ℕ),
      ∀ (w : List Bool) (s : σ) (ev : Option Bool),
        let (s', act) := F (w, (s, ev))
        ∃ t ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
          (encS s).length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt pipeTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp := by
  obtain ⟨cD, kD, QD, hQD, tmD, hDrun⟩ :=
    exists_partyBodyTM_normalize_delimit
  let :Finite QD := hQD
  let :Fintype QD := Fintype.ofFinite QD
  let Kp := kD + kF + 10
  have hKD : kD + 3 ≤ Kp := by dsimp [Kp]; omega
  have hKF : kF + 4 ≤ Kp := by dsimp [Kp]; omega
  have hK3 : 3 ≤ Kp := by dsimp [Kp]; omega
  obtain ⟨DQ, hDQ, dPortTM, hdPort⟩ :=
    exists_partyBodyTM_sharedPipeline_frameInput
      cD kD QD tmD hDrun Kp hKD
  obtain ⟨PQ, hPQ, packPortTM, hpack⟩ :=
    exists_partyBodyTM_sharedPipeline_packCall Kp (by omega)
  obtain ⟨FQ, hFQ, runPortTM, hrun⟩ :=
    exists_partyBodyTM_sharedPipeline_runTransition
      cF kF QF tmF hFrun hFout Kp hKF
  obtain ⟨CQ, hCQ, clearPortTM, hclear⟩ :=
    exists_partyBodyTM_sharedPipeline_clearCall Kp hK3
  obtain ⟨UQ, hUQ, unpackPortTM, hunpack⟩ :=
    exists_partyBodyTM_sharedPipeline_unpackResult
      (σ := σ) (encS := encS) (F := F) Kp hK3 hns
  let :Fintype DQ := hDQ
  let :Fintype PQ := hPQ
  let :Fintype FQ := hFQ
  let :Fintype CQ := hCQ
  let :Fintype UQ := hUQ
  let pipeTM := dPortTM.seq (packPortTM.seq (runPortTM.seq
    (clearPortTM.seq unpackPortTM)))
  let Cp := cD + 14 * cF + 122
  refine ⟨Kp, _, inferInstance, pipeTM, Cp, ?_⟩
  intro w s ev
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let p := (w, (s, ev))
  let call := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encS
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) p
  let y := F p
  let s' := y.1
  let act := y.2
  let result := Turing.MultiTapeTM.encProd encS encPartyAct (F p)
  obtain ⟨t1, ht1, sp1, h1⟩ := hdPort w s ev
  obtain ⟨t2, ht2, sp2, h2⟩ := hpack w (encS s) ev
  obtain ⟨t3, ht3, sp3, h3⟩ := hrun w s ev
  obtain ⟨t4, ht4, sp4, h4⟩ := hclear w
    (Cslib.Encoding.delimit w ++ (Cslib.Encoding.delimit (encS s) ++ evWord)) result
  obtain ⟨t5, ht5, sp5, h5⟩ := hunpack w s ev
  have hseq : Turing.MultiTapeTM.TransformsWordsAt pipeTM w 1 1
      (Fin.append ![true :: Cslib.Encoding.delimit (encS s), evWord, [], []]
        (fun _ : Fin Kp => []))
      (Fin.append ![true :: Cslib.Encoding.delimit (encS (F p).1), [],
        match (F p).2 with | .send b => [b] | _ => [],
        match (F p).2 with | .halt _ => [true] | _ => []]
        (fun _ : Fin Kp => []))
      (match (F p).2 with | .halt out => out | _ => [])
      (t1 + (t2 + (t3 + (t4 + t5))))
      (sp1 + (sp2 + (sp3 + (sp4 + sp5)))) := by
    have h45 := h4.seq h5
    have h345 := h3.seq h45
    have h2345 := h2.seq h345
    have h12345 := h1.seq h2345
    simpa [pipeTM, p, call, result, evWord, Turing.MultiTapeTM.encProd,
      Turing.MultiTapeTM.encBits, List.append_assoc] using h12345
  have hw : w.length + 1 ≤
      TF p + SF p + w.length + (encS s).length + 1 := by omega
  have hwu : w.length + (encS s).length + 1 ≤
      TF p + SF p + w.length + (encS s).length + 1 := by omega
  have htf : TF p + SF p + 1 ≤
      TF p + SF p + w.length + (encS s).length + 1 := by omega
  have hs : SF p + 1 ≤ TF p + SF p + w.length + (encS s).length + 1 := by omega
  have h1' : t1 ≤ (cD + 5) * (TF p + SF p + w.length + (encS s).length + 1) :=
    ht1.trans (Nat.mul_le_mul_left (cD + 5) hw)
  have h2' : t2 ≤ 48 * (TF p + SF p + w.length + (encS s).length + 1) := by
    have hbase : 12 * (w.length + (encS s).length + 4) ≤
        48 * (w.length + (encS s).length + 1) := by omega
    exact ht2.trans (hbase.trans (Nat.mul_le_mul_left 48 hwu))
  have h3' : t3 ≤ (2 * cF + 6) *
      (TF p + SF p + w.length + (encS s).length + 1) :=
    ht3.trans (Nat.mul_le_mul_left (2 * cF + 6) htf)
  have hcallLen : (Cslib.Encoding.delimit w ++
      (Cslib.Encoding.delimit (encS s) ++ evWord)).length ≤
      2 * w.length + 2 * (encS s).length + 4 := by
    have he : evWord.length ≤ 2 := by cases ev <;> simp [evWord]
    have hw : (Cslib.Encoding.delimit w).length = 2 * w.length + 1 := by simp
    have hu : (Cslib.Encoding.delimit (encS s)).length = 2 * (encS s).length + 1 := by simp
    have hlen : (Cslib.Encoding.delimit w ++
        (Cslib.Encoding.delimit (encS s) ++ evWord)).length =
        (Cslib.Encoding.delimit w).length +
          (Cslib.Encoding.delimit (encS s)).length + evWord.length := by
      simp [List.length_append, Nat.add_assoc]
    rw [hlen, hw, hu]
    omega
  have h4base : 3 * ((Cslib.Encoding.delimit w ++
      (Cslib.Encoding.delimit (encS s) ++ evWord)).length + 1) ≤
      15 * (w.length + (encS s).length + 1) := by omega
  have h4' : t4 ≤ 15 *
      (TF p + SF p + w.length + (encS s).length + 1) :=
    (ht4.trans h4base).trans (Nat.mul_le_mul_left 15 hwu)
  have hresultLen : result.length ≤ cF * (SF p + 1) := by
    simpa [p, result] using hFout p
  have h5base : 12 * ((encS (F p).1).length + (encPartyAct (F p).2).length + 4) ≤
      (12 * cF + 48) * (SF p + 1) := by
    have hsum : (encS (F p).1).length + (encPartyAct (F p).2).length ≤ result.length := by
      simp [result, Turing.MultiTapeTM.encProd_apply, List.length_append,
        Cslib.Encoding.length_delimit]
      omega
    calc
      _ ≤ 12 * (result.length + 4) := Nat.mul_le_mul_left 12
        (Nat.add_le_add_right hsum 4)
      _ ≤ 12 * (cF * (SF p + 1) + 4) := Nat.mul_le_mul_left 12
        (Nat.add_le_add_right hresultLen 4)
      _ ≤ (12 * cF + 48) * (SF p + 1) := by nlinarith [Nat.zero_le (SF p)]
  have h5' : t5 ≤ (12 * cF + 48) *
      (TF p + SF p + w.length + (encS s).length + 1) :=
    (ht5.trans h5base).trans (Nat.mul_le_mul_left (12 * cF + 48) hs)
  let N := TF p + SF p + w.length + (encS s).length + 1
  have hsumBounds : t1 + (t2 + (t3 + (t4 + t5))) ≤
      (cD + 5) * N + (48 * N + ((2 * cF + 6) * N + (15 * N + (12 * cF + 48) * N))) := by
    exact Nat.add_le_add h1' (Nat.add_le_add h2'
      (Nat.add_le_add h3' (Nat.add_le_add h4' h5')))
  have htotal : t1 + (t2 + (t3 + (t4 + t5))) ≤ Cp * N := by
    calc
      _ ≤ (cD + 5) * N + (48 * N + ((2 * cF + 6) * N + (15 * N + (12 * cF + 48) * N))) :=
        hsumBounds
      _ = Cp * N := by simp [Cp]; ring
  have htotalFinal : t1 + (t2 + (t3 + (t4 + t5))) ≤
      Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1) := by
    simpa [N, p] using htotal
  exact ⟨t1 + (t2 + (t3 + (t4 + t5))), htotalFinal,
    sp1 + (sp2 + (sp3 + (sp4 + sp5))), by simpa [p] using hseq⟩

/-- Run the initial-state machine with its output redirected to a reserved work tape. -/
private theorem exists_partyBodyTM_initialPipeline_computeState
    {σ : Type} {encS : σ ↪ List Bool}
    {I : List Bool → σ} {TI SI : List Bool → ℕ}
    (cI kI : ℕ) (QI : Type) [Finite QI] (tmI : Turing.MultiTapeTM kI Bool QI)
    (hIrun : ∀ w, tmI.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (encS (I w))
      (cI * (TI w + 1)) (cI * (SI w + 1)))
    (hIout : ∀ w, (encS (I w)).length ≤ cI * (SI w + 1))
    (K : ℕ) (hK : kI + 1 ≤ K) :
    ∃ (InitStateQ : Type) (_ : Fintype InitStateQ)
      (initStateTM : Turing.MultiTapeTM (4 + K) Bool InitStateQ),
      ∀ (w : List Bool) (ev : Option Bool),
        let u := encS (I w)
        ∃ t ≤ (2 * cI + 2) * (TI w + SI w + w.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt initStateTM w 1 1
            (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Function.update
              (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                [], []] (fun _ : Fin K => []))
              (Fin.natAdd 4 (⟨kI, by omega⟩ : Fin K)) u) [] t sp := by
  let :Fintype QI := Fintype.ofFinite QI
  let dest : Fin K := ⟨kI, by omega⟩
  let e : Fin (kI + 1) ↪ Fin (4 + K) :=
    (Fin.natAddEmb 4).trans (Fin.castLEEmb (by omega))
  let ws (ev : Option Bool) : Fin (4 + K) → List Bool :=
    Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
      [], []] (fun _ => [])
  have he (j : Fin (kI + 1)) : e j = Fin.natAdd 4 (⟨j.val, by omega⟩ : Fin K) := by
    apply Fin.ext
    rfl
  let :Fintype (QI ⊕ Turing.MultiTapeTM.RewindWorkState) := inferInstance
  refine ⟨QI ⊕ Turing.MultiTapeTM.RewindWorkState, inferInstance,
    tmI.outputToWord.extendTapes e, ?_⟩
  intro w ev
  let u := encS (I w)
  have hbase := (hIrun w).outputToWord_extendTapes e
  have hblank : ∀ j : Fin (kI + 1), ws ev (e j) = [] := by
    intro j
    rw [he]
    change (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
      [], []] (fun _ : Fin K => [])) (Fin.natAdd 4 (⟨j.val, by omega⟩ : Fin K)) = []
    rw [Fin.append_right]
  -- The selected-tape specification also permits the event tape to retain its input word.
  have hspec : Turing.MultiTapeTM.TransformsWordsAt
      (tmI.outputToWord.extendTapes e) w 1 1 (ws ev)
      (Function.update (ws ev) (Fin.natAdd 4 dest) u) []
      (cI * (TI w + 1) + u.length + 2)
      (cI * (SI w + 1) + 2 * u.length + kI + 4 + (4 + K - (kI + 1))) := by
    have hAt := hbase.transformsTapesAt
    apply hAt.wordsAt (p := 1) (p' := 1) (ws := ws ev)
      (ws' := Function.update (ws ev) (Fin.natAdd 4 dest) u) (e := [])
    · intro q hq
      have hq1 : q = 1 := Fin.ext hq
      subst q
      refine ⟨rfl, rfl, ?_⟩
      exact hblank
    · intro q q' v em hq hQ
      rcases hQ with ⟨hq', hws, hem⟩
      refine ⟨congrArg Fin.val hq', ?_, hem⟩
      have hdest : e (Fin.last kI) = Fin.natAdd 4 dest := by
        apply Fin.ext
        rfl
      simpa [ws, hdest] using hws
  have htime : cI * (TI w + 1) + u.length + 2 ≤
      (2 * cI + 2) * (TI w + SI w + w.length + 1) := by
    have hu : u.length ≤ cI * (SI w + 1) := by simpa [u] using hIout w
    nlinarith [Nat.zero_le (TI w), Nat.zero_le (SI w), Nat.zero_le w.length]
  exact ⟨cI * (TI w + 1) + u.length + 2, htime,
    cI * (SI w + 1) + 2 * u.length + kI + 4 + (4 + K - (kI + 1)),
    by simpa [dest, ws] using hspec⟩

/-- Run the delimiter machine from the state register into tape zero, preserving the source
register. -/
private theorem exists_partyBodyTM_frameState_runDelimiter
    (cD kD : ℕ) (QD : Type) [Finite QD] (tmD : Turing.MultiTapeTM kD Bool QD)
    (hDrun : ∀ w, tmD.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (Cslib.Encoding.delimit w)
      (cD * (w.length + 1)) (cD * (w.length + 1)))
    (K : ℕ) (hK : kD + 4 ≤ K) (statePort : Fin K) :
    ∃ (Q : Type) (_ : Fintype Q) (tm : Turing.MultiTapeTM (4 + K) Bool Q) (C : ℕ),
      ∀ (input u : List Bool) (ev : Option Bool),
        ∃ t ≤ C * (u.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt tm input 1 1
            (Function.update
              (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                [], []] (fun _ : Fin K => []))
              (Fin.natAdd 4 statePort) u)
            (Function.update
              (Function.update
                (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                  [], []] (fun _ : Fin K => []))
                0 (Cslib.Encoding.delimit u))
              (Fin.natAdd 4 statePort) u) [] t sp := by
  classical
  let :Fintype QD := Fintype.ofFinite QD
  let statePort' : Fin (K - 1 + 1) := ⟨statePort.val, by omega⟩
  let available : Fin (kD + 1) ↪ Fin K :=
    (Fin.castLEEmb (by omega : kD + 1 ≤ K - 1)).trans
      ((Fin.succAboveEmb statePort').trans (Fin.castLEEmb (by omega : K - 1 + 1 ≤ K)))
  have havailable (i : Fin (kD + 1)) : available i ≠ statePort := by
    intro h
    have h' : (Fin.succAboveEmb statePort')
        (Fin.castLEEmb (by omega : kD + 1 ≤ K - 1) i) = statePort' := by
      apply Fin.ext
      have hv := congrArg Fin.val h
      simpa [available, statePort'] using hv
    exact Fin.succAbove_ne statePort' _ h'
  let stateTape : Fin (4 + K) := Fin.natAdd 4 statePort
  let spareTape : Fin (4 + K) := Fin.natAdd 4 (available 0)
  let scratch : Fin kD ↪ Fin (4 + K) :=
    ((Fin.succEmb kD).trans available).trans (Fin.natAddEmb 4)
  have hzeroState : (0 : Fin (4 + K)) ≠ stateTape := by
    intro h
    have hv := congrArg Fin.val h
    simp [stateTape, Fin.natAdd] at hv
    omega
  have hzeroSpare : (0 : Fin (4 + K)) ≠ spareTape := by
    intro h
    have hv := congrArg Fin.val h
    simp [spareTape, Fin.natAdd] at hv
    omega
  have hstateSpare : stateTape ≠ spareTape := by
    intro h
    have h' : statePort = available 0 := Fin.natAddEmb 4 |>.injective h
    exact (havailable 0) h'.symm
  let ports : Fin 3 ↪ Fin (4 + K) :=
    ⟨![0, stateTape, spareTape], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all⟩
  have hportsState : ports 1 = stateTape := rfl
  have hportsSpare : ports 2 = spareTape := rfl
  have hscratchState (i : Fin kD) : scratch i ≠ stateTape := by
    intro h
    have h' : available (Fin.succEmb kD i) = statePort :=
      Fin.natAddEmb 4 |>.injective h
    exact havailable _ h'
  have hscratchSpare (i : Fin kD) : scratch i ≠ spareTape := by
    intro h
    have h' : available (Fin.succEmb kD i) = available 0 :=
      Fin.natAddEmb 4 |>.injective h
    have hi : Fin.succEmb kD i = 0 := available.injective h'
    have hv := congrArg Fin.val hi
    simp [Fin.succEmb] at hv
  have hscratchZero (i : Fin kD) : scratch i ≠ (0 : Fin (4 + K)) := by
    intro h
    have hv := congrArg Fin.val h
    simp [scratch, Fin.natAdd, Fin.succEmb] at hv
  have hdis : Disjoint (Set.range scratch) (Set.range ports) := by
    rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    fin_cases j
    · exact hscratchZero i hj.symm
    · exact hscratchState i hj.symm
    · exact hscratchSpare i hj.symm
  let e : Fin (kD + 3) ↪ Fin (4 + K) :=
    Fin.Embedding.append (x := scratch) (y := ports) hdis
  have hsource : e (Fin.natAdd (kD + 1) (0 : Fin 2)) = stateTape := by
    have hidx : Fin.natAdd (kD + 1) (0 : Fin 2) = Fin.natAdd kD (1 : Fin 3) := by
      apply Fin.ext
      rfl
    rw [hidx]
    simpa only [e, Fin.Embedding.coe_append, Fin.append_right] using
      (show ports 1 = stateTape by rfl)
  have hdest : e ((Fin.last kD).castAdd 2) = 0 := by
    have hidx : (Fin.last kD).castAdd 2 = Fin.natAdd kD (0 : Fin 3) := by
      apply Fin.ext
      rfl
    rw [hidx]
    simpa only [e, Fin.Embedding.coe_append, Fin.append_right] using
      (show ports 0 = 0 by rfl)
  let Q := MarkWorkState ⊕ (QD ⊕ RewindWorkState) ⊕ MarkWorkState
  let tm : Turing.MultiTapeTM (4 + K) Bool Q :=
    (tmD.onWords true).freezeInput.extendTapes e
  let C := cD + 9
  refine ⟨Q, inferInstance, tm, C, ?_⟩
  intro input u ev
  let result := Cslib.Encoding.delimit u
  let time := cD * (u.length + 1) + result.length + 6
  have htidy : tmD.ComputesTidilyInTimeAndSpace u result
      (cD * (u.length + 1)) (cD * (u.length + 1)) := by
    simpa [result] using hDrun u
  have htime : time ≤ C * (u.length + 1) := by
    dsimp [time, C, result]
    rw [Cslib.Encoding.length_delimit]
    nlinarith [Nat.zero_le u.length]
  let base : Fin (4 + K) → List Bool :=
    Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
      [], []] (fun _ => [])
  let initial : Fin (4 + K) → List Bool := Function.update base stateTape u
  have hbaseBlank : ∀ i : Fin (kD + 3), base (e i) = [] := by
    intro i
    cases i using Fin.addCases with
    | left j =>
        have hblank : base (scratch j) = [] := by
          change base (Fin.natAdd 4 (available (Fin.succEmb kD j))) = []
          simp [base]
        simpa only [e, Fin.Embedding.coe_append, Fin.append_left] using hblank
    | right j =>
        have hblank : base (ports j) = [] := by
          fin_cases j
          · simp only [ports]
            change base (0 : Fin (4 + K)) = []
            rw [show (0 : Fin (4 + K)) = Fin.castAdd K (0 : Fin 4) by
              apply Fin.ext
              rfl]
            simp [base]
          · change base (ports (1 : Fin 3)) = []
            rw [hportsState]
            simp [base, stateTape]
          · change base (ports (2 : Fin 3)) = []
            rw [hportsSpare]
            simp [base, spareTape]
        simpa only [e, Fin.Embedding.coe_append, Fin.append_right] using hblank
  have hwords : ∀ i : Fin (kD + 3),
      initial (e i) = Turing.MultiTapeTM.onWordsRegisters kD u i := by
    intro i
    by_cases hi : i = Fin.natAdd (kD + 1) (0 : Fin 2)
    · subst i
      simp [initial, hsource, Turing.MultiTapeTM.onWordsRegisters]
    · have hnot : e i ≠ stateTape := by
        intro heq
        exact hi (e.injective (heq.trans hsource.symm))
      simp [initial, hbaseBlank i, hnot, hi, Turing.MultiTapeTM.onWordsRegisters]
  let after := Function.update initial (e ((Fin.last kD).castAdd 2)) result
  have hrun : Turing.MultiTapeTM.TransformsWordsAt tm input 1 1 initial after [] time
      (cD * (u.length + 1) + 2 * u.length + 2 * result.length + 3 * kD + 18 +
        (4 + K - (kD + 3))) := by
    rintro input' pos tapes out ⟨rfl, hp, hws⟩
    subst tapes
    let c := Turing.MultiTapeTM.wordsCfgAt input' pos (none : Option Unit) initial out
    have hr := htidy.runsBetween_onWords true e c
      (fun i => congrArg Turing.tapeOfList (hwords i)) (fun _ => rfl)
    refine ⟨pos, Function.update initial (e ((Fin.last kD).castAdd 2)) result, [], ?_,
      ⟨rfl, hp, rfl, rfl⟩, hr.2⟩
    rw [List.append_nil]
    exact hr.1.trans
      (Turing.Cfg.ext rfl rfl
        (Function.comp_update Turing.tapeOfList initial (e ((Fin.last kD).castAdd 2)) result).symm
        rfl rfl)
  have hfinal : after =
      Function.update (Function.update base (0 : Fin (4 + K)) result) stateTape u := by
    have hsourceNonzero : stateTape ≠ (0 : Fin (4 + K)) := hzeroState.symm
    funext i
    by_cases his : i = stateTape
    · subst i
      simp [after, initial, hdest, hsourceNonzero]
    · by_cases hi0 : i = (0 : Fin (4 + K))
      · subst i
        simp [after, initial, hdest, his]
      · simp [after, initial, hdest, his, hi0]
  rw [hfinal] at hrun
  refine ⟨time, htime, cD * (u.length + 1) + 2 * u.length + 2 * result.length + 3 * kD + 18 +
      (4 + K - (kD + 3)), ?_⟩
  simpa [initial, base, stateTape] using hrun

/-- Clear the temporary source state register after the delimiter machine has copied its result. -/
private theorem exists_partyBodyTM_frameState_clearState
    (K : ℕ) (statePort : Fin K) :
    ∃ (Q : Type) (_ : Fintype Q) (tm : Turing.MultiTapeTM (4 + K) Bool Q) (C : ℕ),
      ∀ (input u : List Bool) (ev : Option Bool),
        ∃ t ≤ C * (u.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt tm input 1 1
            (Function.update
              (Function.update
                (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                  [], []] (fun _ : Fin K => []))
                0 (Cslib.Encoding.delimit u))
              (Fin.natAdd 4 statePort) u)
            (Function.update
              (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                [], []] (fun _ : Fin K => []))
              0 (Cslib.Encoding.delimit u)) [] t sp := by
  let ClearStateQ := Unit ⊕ Turing.MultiTapeTM.RewindWorkState
  let stateTape : Fin (4 + K) := Fin.natAdd 4 statePort
  let clearBase : Turing.MultiTapeTM (4 + K) Bool ClearStateQ :=
    (Turing.MultiTapeTM.clearWork Bool).extendTapes (Turing.MultiTapeTM.tapeEmb stateTape)
  let tm := clearBase.freezeInput
  let :Fintype ClearStateQ := inferInstance
  refine ⟨ClearStateQ, inferInstance, tm, 3, ?_⟩
  intro input u ev
  let before := Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
    [], []] (fun _ : Fin K => [])
  let copied := Function.update before 0 (Cslib.Encoding.delimit u)
  let ws := Function.update copied stateTape u
  let ws' := copied
  have hstate0 : stateTape ≠ (0 : Fin (4 + K)) := by
    intro h
    have hval := congrArg Fin.val h
    simp [stateTape] at hval
  have hcopied : copied stateTape = [] := by
    simp [copied, before, stateTape, Fin.append_right,
      Function.update_of_ne hstate0]
  have hclear : Turing.MultiTapeTM.TransformsTapes clearBase
      (fun _ tapes => tapes stateTape = u)
      (fun _ tapes tapes' emitted =>
        tapes' = Function.update tapes stateTape [] ∧ emitted = [])
      (3 * (u.length + 1)) (u.length + 1 + (4 + K)) := by
    exact Turing.MultiTapeTM.transformsTapes_clearWork_tapeEmb stateTape u
  have hwords : Turing.MultiTapeTM.TransformsWords clearBase ws ws' []
      (3 * (u.length + 1)) (u.length + 1 + (4 + K)) := by
    apply hclear.words (ws := ws) (ws' := ws') (e := [])
    · intro _
      simp [ws]
    · intro _ tapes' emitted ⟨hupdate, hemitted⟩
      constructor
      · have hreset : Function.update ws stateTape [] = ws' := by
          funext j
          by_cases hj : j = stateTape
          · subst j
            simp [ws, ws', hcopied]
          · simp [ws, ws', hj]
        exact hupdate.trans hreset
      · exact hemitted
  have hwordsAt := hwords.freezeInput input 1
  refine ⟨3 * (u.length + 1), le_rfl, u.length + 1 + (4 + K), ?_⟩
  simpa [tm, clearBase, ws, ws', copied, before, stateTape] using hwordsAt

private lemma singleTapePrefix_tape_of_list_set (xs : List Bool) (i : ℕ) (b : Bool)
    (hi : i < xs.length) :
    Turing.tapeOfList (xs.set i b) = Function.update (Turing.tapeOfList xs) i (some b) := by
  funext z
  cases z with
  | negSucc n => simp [Turing.tapeOfList]
  | ofNat n =>
    simp only [Function.update_apply]
    by_cases h : n = i
    · subst n
      simp [hi]
    · have h' : i ≠ n := fun h' => h h'.symm
      simp [h, h']

private def singleTapePrefixCarryScanTM : Turing.MultiTapeTM 1 Bool Bool :=
  Turing.MultiTapeTM.ofTr true fun carry _ work =>
    match work 0 with
    | some b => ⟨0, fun _ => (some carry, 1), none, some b⟩
    | none => ⟨0, fun _ => (some carry, 0), none, none⟩

private def singleTapePrefixScanCfg (x : List Bool) (i : ℕ) (q : Option Bool) (w : List Bool)
    (out : List Bool) : Turing.Cfg 1 Bool Bool x :=
  ⟨q, ⟨1, by simp⟩, fun _ => Turing.tapeOfList w, fun _ => i, out⟩

/-- The carry scan sweeps over the unread suffix, writing the carry bit into each cell and
carrying its former bit to the next cell. -/
private theorem singleTapePrefix_carryScan (x w pref : List Bool) (carry : Bool) (out : List Bool) :
    singleTapePrefixCarryScanTM.runFrom
        (singleTapePrefixScanCfg x pref.length (some carry) (pref ++ w) out) (w.length + 1) =
      singleTapePrefixScanCfg x (pref.length + w.length) none (pref ++ carry :: w) out := by
  induction w generalizing pref carry with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
    rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
    have hblank : Turing.tapeOfList pref (pref.length : ℤ) = none := by
      rw [Turing.tapeOfList_eq_none_iff]
      omega
    have hblank' :
        (singleTapePrefixScanCfg x pref.length (some carry) pref out).workTapes 0
          ((singleTapePrefixScanCfg x pref.length (some carry) pref out).workTapePos 0) = none := by
      change Turing.tapeOfList pref (pref.length : ℤ) = none
      exact hblank
    tm_step [singleTapePrefixCarryScanTM, singleTapePrefixScanCfg, hblank',
      Turing.tapeOfList_append_single]
  | cons b tail ih =>
    have hset : (pref ++ b :: tail).set pref.length carry = pref ++ carry :: tail := by
      simp [List.set_eq_take_append_cons_drop]
    have hread : Turing.tapeOfList (pref ++ b :: tail) pref.length = some b := by
      rw [Turing.tapeOfList_ofNat]
      simp
    have hstep : singleTapePrefixCarryScanTM.runFrom
          (singleTapePrefixScanCfg x pref.length (some carry) (pref ++ b :: tail) out) 1 =
        singleTapePrefixScanCfg x (pref.length + 1) (some b) (pref ++ carry :: tail) out := by
      rw [Turing.MultiTapeTM.runFrom_one, Turing.MultiTapeTM.step_of_state rfl]
      have hread' :
          (singleTapePrefixScanCfg x pref.length (some carry) (pref ++ b :: tail) out).workTapes 0
            ((singleTapePrefixScanCfg x pref.length (some carry) (pref ++ b :: tail) out
              ).workTapePos 0) = some b := by
        change Turing.tapeOfList (pref ++ b :: tail) (pref.length : ℤ) = some b
        exact hread
      have hpos : pref.length < (pref ++ b :: tail).length := by simp
      have htape : Function.update (Turing.tapeOfList (pref ++ b :: tail))
          (pref.length : ℤ) (some carry) = Turing.tapeOfList (pref ++ carry :: tail) := by
        rw [← singleTapePrefix_tape_of_list_set (pref ++ b :: tail) pref.length carry hpos, hset]
      tm_step [singleTapePrefixCarryScanTM, singleTapePrefixScanCfg, hread', htape]
    calc
      _ = singleTapePrefixCarryScanTM.runFrom
          (singleTapePrefixScanCfg x pref.length (some carry) (pref ++ b :: tail) out)
          (1 + (tail.length + 1)) := by
            simp only [List.length_cons]
            exact congrArg (fun n => singleTapePrefixCarryScanTM.runFrom
              (singleTapePrefixScanCfg x pref.length (some carry) (pref ++ b :: tail) out) n)
              (by omega)
      _ = singleTapePrefixCarryScanTM.runFrom
          (singleTapePrefixCarryScanTM.runFrom
            (singleTapePrefixScanCfg x pref.length (some carry) (pref ++ b :: tail) out) 1)
          (tail.length + 1) := by rw [Turing.MultiTapeTM.runFrom_add]
      _ = singleTapePrefixCarryScanTM.runFrom
          (singleTapePrefixScanCfg x (pref.length + 1) (some b) (pref ++ carry :: tail) out)
          (tail.length + 1) := by rw [hstep]
      _ = singleTapePrefixScanCfg x (pref.length + (tail.length + 1)) none
          (pref ++ carry :: b :: tail) out := by
            have hcfg :
                singleTapePrefixScanCfg x (pref.length + 1) (some b) (pref ++ carry :: tail) out =
                singleTapePrefixScanCfg x (pref ++ [carry]).length (some b)
                  ((pref ++ [carry]) ++ tail) out := by
              simp [singleTapePrefixScanCfg, List.length_append, List.append_assoc]
            rw [hcfg]
            have hlen : (pref ++ [carry]).length + tail.length =
                pref.length + (tail.length + 1) := by
              simp [List.length_append]
              omega
            have htape : (pref ++ [carry]) ++ b :: tail = pref ++ carry :: b :: tail := by
              simp [List.append_assoc]
            have hfinish : singleTapePrefixScanCfg x ((pref ++ [carry]).length + tail.length) none
                ((pref ++ [carry]) ++ b :: tail) out =
                singleTapePrefixScanCfg x (pref.length + (tail.length + 1)) none
                  (pref ++ carry :: b :: tail) out := by
              rw [← hlen, htape]
            calc
              _ = singleTapePrefixScanCfg x ((pref ++ [carry]).length + tail.length) none
                  ((pref ++ [carry]) ++ b :: tail) out :=
                    ih (pref := pref ++ [carry]) (carry := b)
              _ = singleTapePrefixScanCfg x (pref.length + (tail.length + 1)) none
                  (pref ++ carry :: b :: tail) out := hfinish

private theorem singleTapePrefix_run_carryScan_and_rewind (x w : List Bool) (out : List Bool) :
    (singleTapePrefixCarryScanTM.seq (Turing.MultiTapeTM.rewindWork Bool)).runFrom
      (Turing.wordsCfg x
        (some (singleTapePrefixCarryScanTM.seq (Turing.MultiTapeTM.rewindWork Bool)).q₀) ![w] out)
      (2 * w.length + 3) = Turing.wordsCfg x none ![true :: w] out := by
  let scanCfg : Turing.Cfg 1 Bool Bool x :=
    Turing.wordsCfg x (some singleTapePrefixCarryScanTM.q₀) ![w] out
  let mid : Turing.Cfg 1 Bool Bool x :=
    ⟨none, ⟨1, by simp⟩, fun _ => Turing.tapeOfList (true :: w), fun _ => w.length, out⟩
  let fin : Turing.Cfg 1 Bool Turing.MultiTapeTM.RewindWorkState x :=
    ⟨none, ⟨1, by simp⟩, fun _ => Turing.tapeOfList (true :: w), fun _ => 0, out⟩
  have hscan : singleTapePrefixCarryScanTM.runFrom scanCfg (w.length + 1) = mid := by
    simpa [scanCfg, mid, singleTapePrefixScanCfg, Turing.wordsCfg, singleTapePrefixCarryScanTM,
      Turing.MultiTapeTM.q₀_ofTr] using singleTapePrefix_carryScan x w [] true out
  have hmid : mid.Halted := by simp [mid, Turing.Cfg.Halted]
  have hrewind : (Turing.MultiTapeTM.rewindWork Bool).runFrom
      (mid.withState (some (Turing.MultiTapeTM.rewindWork Bool).q₀)) (w.length + 2) = fin := by
    change (Turing.MultiTapeTM.rewindWork Bool).runFrom
      ⟨some (Turing.MultiTapeTM.rewindWork Bool).q₀, ⟨1, by simp⟩,
        fun _ => Turing.tapeOfList (true :: w), fun _ => (w.length : ℤ), out⟩ _ = _
    exact Turing.MultiTapeTM.runFrom_rewindWork_none (Symbol := Bool) ⟨1, by simp⟩
      (Turing.tapeOfList (true :: w)) out rfl (by simp)
  have hfin : fin.Halted := by simp [fin, Turing.Cfg.Halted]
  have hstart :
      Turing.wordsCfg x
          (some (singleTapePrefixCarryScanTM.seq (Turing.MultiTapeTM.rewindWork Bool)).q₀)
          ![w] out =
        (Turing.wordsCfg x (some singleTapePrefixCarryScanTM.q₀) ![w] out).mapState
          (Turing.MultiTapeTM.handOver (Turing.MultiTapeTM.rewindWork Bool).q₀) := rfl
  have hrun := Turing.MultiTapeTM.runFrom_seq hscan hmid hrewind hfin
  rw [hstart, ← show w.length + 1 + (w.length + 2) = 2 * w.length + 3 by omega, hrun]
  simp [Turing.Cfg.mapState, fin, Turing.wordsCfg]

/-- Construct a one-tape routine that prepends a leading `true` to any word in linear time. -/
private theorem exists_partyBodyTM_singleTapePrefix :
    ∃ (Q : Type) (_ : Fintype Q) (tm : Turing.MultiTapeTM 1 Bool Q) (c : ℕ),
      ∀ (input word : List Bool),
        ∃ t ≤ c * (word.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt tm input 1 1
            ![word] ![true :: word] [] t sp := by
  let Q := Bool ⊕ Turing.MultiTapeTM.RewindWorkState
  let :Fintype Q := inferInstance
  let tm : Turing.MultiTapeTM 1 Bool Q :=
    singleTapePrefixCarryScanTM.seq (Turing.MultiTapeTM.rewindWork Bool)
  refine ⟨Q, inferInstance, tm.freezeInput, 3, ?_⟩
  intro input word
  let sp := 2 * word.length + 5
  have hwords : Turing.MultiTapeTM.TransformsWords tm ![word] ![true :: word] []
      (2 * word.length + 3) sp := by
    apply (Turing.MultiTapeTM.transformsTapes_iff_runFrom).mpr
    intro x ws out hws
    subst ws
    refine ⟨![true :: word], [], ?_, ?_, ?_⟩
    · simpa [tm] using singleTapePrefix_run_carryScan_and_rewind x word out
    · simp
    · let path := Turing.MultiTapeNTM.RunPath.ofDeterministic tm
        (Turing.wordsCfg x (some tm.q₀) ![word] out) (2 * word.length + 3)
      have hspace := Turing.MultiTapeNTM.RunPath.space_le_mul_time_add_one path
      have htimePath : path.time = 2 * word.length + 3 := rfl
      calc
        path.space ≤ 1 * (path.time + 1) := hspace
        _ = 2 * word.length + 4 := by rw [htimePath]; omega
        _ ≤ sp := by change 2 * word.length + 4 ≤ 2 * word.length + 5; omega
  have hAt := hwords.freezeInput input 1
  refine ⟨2 * word.length + 3, ?_, sp, ?_⟩
  · omega
  · simpa [tm] using hAt

/-- Write the leading tag and prepend it to the framed delimiter word. -/
private theorem exists_partyBodyTM_prefixDelimiter
    (K : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (tm : Turing.MultiTapeTM (4 + K) Bool Q) (C : ℕ),
      ∀ (input u : List Bool) (ev : Option Bool),
        ∃ t ≤ C * (u.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt tm input 1 1
            (Function.update
              (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                [], []] (fun _ : Fin K => []))
              0 (Cslib.Encoding.delimit u))
            (Fin.append ![true :: Cslib.Encoding.delimit u,
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ => [])) [] t sp := by
  obtain ⟨Q, hQ, tm, c, hprefix⟩ :=
    exists_partyBodyTM_singleTapePrefix
  let e : Fin 1 ↪ Fin (4 + K) :=
    ⟨fun _ => 0, by intro i j _; exact Subsingleton.elim i j⟩
  have he0 : e (0 : Fin 1) = (0 : Fin (4 + K)) := by
    apply Fin.ext
    rfl
  let before (u : List Bool) (ev : Option Bool) : Fin (4 + K) → List Bool :=
    Function.update
      (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], []] (fun _ : Fin K => [])) 0 (Cslib.Encoding.delimit u)
  let after (u : List Bool) (ev : Option Bool) : Fin (4 + K) → List Bool :=
    Fin.append ![true :: Cslib.Encoding.delimit u,
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
      (fun _ : Fin K => [])
  refine ⟨Q, hQ, tm.extendTapes e, 2 * c, ?_⟩
  intro input u ev
  let word := Cslib.Encoding.delimit u
  obtain ⟨t, ht, sp, htm⟩ := hprefix input word
  have hbefore (i : Fin 1) : before u ev (e i) = ![word] i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [he0]
    simp [before, word]
  have hafter (i : Fin 1) : after u ev (e i) = ![true :: word] i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [he0]
    change Fin.append ![true :: Cslib.Encoding.delimit u,
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
      (fun _ : Fin K => []) (Fin.castAdd K (0 : Fin 4)) = true :: word
    rw [Fin.append_left]
    rfl
  have hextra : ∀ i ∉ Set.range e, after u ev i = before u ev i := by
    intro i hi
    cases i using Fin.addCases with
    | left j =>
      fin_cases j
      · apply False.elim
        apply hi
        refine ⟨(⟨0, by omega⟩ : Fin 1), ?_⟩
        apply Fin.ext
        rfl
      · simp only [after, before, Fin.append_left]
        have hne : Fin.castAdd K (1 : Fin 4) ≠ (0 : Fin (4 + K)) := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [Function.update, hne]
      · simp only [after, before, Fin.append_left]
        have hne : Fin.castAdd K (2 : Fin 4) ≠ (0 : Fin (4 + K)) := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [Function.update, hne]
      · simp only [after, before, Fin.append_left]
        have hne : Fin.castAdd K (3 : Fin 4) ≠ (0 : Fin (4 + K)) := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [Function.update, hne]
    | right j =>
      have hne : Fin.natAdd 4 j ≠ (0 : Fin (4 + K)) := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
      simp [after, before, Fin.append_right, hne]
  have hlift := htm.extendTapes e hbefore hafter hextra
  have hlen : word.length + 1 = 2 * (u.length + 1) := by
    simp [word, Cslib.Encoding.length_delimit]
    omega
  have htime : t ≤ (2 * c) * (u.length + 1) := by
    calc
      t ≤ c * (word.length + 1) := ht
      _ = (2 * c) * (u.length + 1) := by rw [hlen]; ring
  exact ⟨t, htime, sp + ((4 + K) - 1), by
    simpa [before, after, word] using hlift⟩

/-- Frame a computed state by running the delimiter machine, adding its leading tag, and
clearing the temporary state register. -/
private theorem exists_partyBodyTM_frameState
    (cD kD : ℕ) (QD : Type) [Finite QD] (tmD : Turing.MultiTapeTM kD Bool QD)
    (hDrun : ∀ w, tmD.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (Cslib.Encoding.delimit w)
      (cD * (w.length + 1)) (cD * (w.length + 1)))
    (K : ℕ) (hK : kD + 4 ≤ K) (statePort : Fin K) :
    ∃ (FrameStateQ : Type) (_ : Fintype FrameStateQ)
      (frameStateTM : Turing.MultiTapeTM (4 + K) Bool FrameStateQ) (C : ℕ),
      ∀ (input u : List Bool) (ev : Option Bool),
        ∃ t ≤ C * (u.length + 1), ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt frameStateTM input 1 1
            (Function.update
              (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
                [], []] (fun _ : Fin K => []))
              (Fin.natAdd 4 statePort) u)
            (Fin.append ![true :: Cslib.Encoding.delimit u,
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ => [])) [] t sp := by
  classical
  obtain ⟨Q₁, hQ₁, tm₁, C₁, h₁⟩ :=
    exists_partyBodyTM_frameState_runDelimiter
      cD kD QD tmD hDrun K hK statePort
  obtain ⟨Q₂, hQ₂, tm₂, C₂, h₂⟩ :=
    exists_partyBodyTM_frameState_clearState
      K statePort
  obtain ⟨Q₃, hQ₃, tm₃, C₃, h₃⟩ :=
    exists_partyBodyTM_prefixDelimiter
      K
  let Q := Q₁ ⊕ (Q₂ ⊕ Q₃)
  let C := C₁ + C₂ + C₃
  let tm := tm₁.seq (tm₂.seq tm₃)
  let :Fintype Q₁ := hQ₁
  let :Fintype Q₂ := hQ₂
  let :Fintype Q₃ := hQ₃
  let :Fintype Q := inferInstance
  refine ⟨Q, inferInstance, tm, C, ?_⟩
  intro input u ev
  obtain ⟨t₁, ht₁, sp₁, r₁⟩ := h₁ input u ev
  obtain ⟨t₂, ht₂, sp₂, r₂⟩ := h₂ input u ev
  obtain ⟨t₃, ht₃, sp₃, r₃⟩ := h₃ input u ev
  refine ⟨t₁ + (t₂ + t₃), ?_, sp₁ + (sp₂ + sp₃), ?_⟩
  · calc
      t₁ + (t₂ + t₃) ≤ C₁ * (u.length + 1) +
          (C₂ * (u.length + 1) + C₃ * (u.length + 1)) := by omega
      _ = (C₁ + C₂ + C₃) * (u.length + 1) := by ring
      _ = C * (u.length + 1) := by rfl
  · have hr := r₁.seq (r₂.seq r₃)
    simpa [tm] using hr

private theorem exists_partyBodyTM_extendPipeline
    {σ : Type} {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (Kp : ℕ) (PipeQ : Type) [Finite PipeQ]
    (pipeTM : Turing.MultiTapeTM (4 + Kp) Bool PipeQ) (Cp : ℕ)
    (hPipe : ∀ (w : List Bool) (s : σ) (ev : Option Bool),
      let (s', act) := F (w, (s, ev))
      ∃ t ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt pipeTM w 1 1
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp)
    (K : ℕ) (hK : 4 + Kp ≤ 4 + K) :
    ∀ (w : List Bool) (s : σ) (ev : Option Bool),
      let (s', act) := F (w, (s, ev))
      ∃ t ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt
          (pipeTM.extendTapes (Fin.castLEEmb hK)) w 1 1
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ : Fin K => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ : Fin K => []))
          (match act with | .halt out => out | _ => []) t sp := by
  let : Fintype PipeQ := Fintype.ofFinite PipeQ
  intro w s ev
  let e : Fin (4 + Kp) ↪ Fin (4 + K) := Fin.castLEEmb hK
  let hk : Kp ≤ K := by omega
  let beforeSmall := Fin.append
    ![true :: Cslib.Encoding.delimit (encS s),
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
    (fun _ : Fin Kp => [])
  let afterSmall := Fin.append
    ![true :: Cslib.Encoding.delimit (encS ((F (w, (s, ev))).1)), [],
      match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
      match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
    (fun _ : Fin Kp => [])
  let beforeBig := Fin.append
    ![true :: Cslib.Encoding.delimit (encS s),
      Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
    (fun _ : Fin K => [])
  let afterBig := Fin.append
    ![true :: Cslib.Encoding.delimit (encS ((F (w, (s, ev))).1)), [],
      match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
      match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
    (fun _ : Fin K => [])
  obtain ⟨t, ht, sp, hsmall⟩ := hPipe w s ev
  have hleft (j : Fin 4) : e (Fin.castAdd Kp j) = Fin.castAdd K j := by
    apply Fin.ext
    simp [e, Fin.castLEEmb, Fin.val_castLE, Fin.val_castAdd]
  have hright (j : Fin Kp) :
      e (Fin.natAdd 4 j) = Fin.natAdd 4 (Fin.castLE hk j) := by
    apply Fin.ext
    simp [e, Fin.castLEEmb, Fin.val_castLE, Fin.val_natAdd]
  have hin : ∀ i : Fin (4 + Kp), beforeBig (e i) = beforeSmall i := by
    intro i
    induction i using Fin.addCases with
    | left j =>
        rw [hleft j]
        simp only [beforeBig, beforeSmall, Fin.append_left]
    | right j =>
        rw [hright j]
        simp only [beforeBig, beforeSmall, Fin.append_right]
  have hout : ∀ i : Fin (4 + Kp), afterBig (e i) = afterSmall i := by
    intro i
    induction i using Fin.addCases with
    | left j =>
        rw [hleft j]
        simp only [afterBig, afterSmall, Fin.append_left]
    | right j =>
        rw [hright j]
        simp only [afterBig, afterSmall, Fin.append_right]
  have hout' : ∀ i : Fin (4 + Kp), afterBig (e i) =
      Fin.append ![true :: Cslib.Encoding.delimit (encS ((F (w, (s, ev))).1)), [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
        (fun _ : Fin Kp => []) i := by
    intro i
    simpa only [afterSmall] using hout i
  have hextra : ∀ i ∉ Set.range e, afterBig i = beforeBig i := by
    intro i hi
    cases i using Fin.addCases with
    | left j =>
        have hm : Fin.castAdd K j ∈ Set.range e := by
          refine ⟨Fin.castAdd Kp j, ?_⟩
          exact hleft j
        exact (hi hm).elim
    | right j =>
        simp [afterBig, beforeBig, Fin.append_right]
  have hlift := Turing.MultiTapeTM.TransformsWordsAt.extendTapes hsmall e hin hout' hextra
  refine ⟨t, ht, sp + ((4 + K) - (4 + Kp)), ?_⟩
  simpa only [beforeBig, afterBig, e] using hlift

/-- Compose the initial-state computation and input delimiter with the shared transition
machine. -/
private theorem exists_partyBodyTM_initialPipeline
    {σ : Type} {encS : σ ↪ List Bool}
    {I : List Bool → σ} {TI SI : List Bool → ℕ}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (cI kI : ℕ) (QI : Type) [Finite QI] (tmI : Turing.MultiTapeTM kI Bool QI)
    (hIrun : ∀ w, tmI.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (encS (I w))
      (cI * (TI w + 1)) (cI * (SI w + 1)))
    (hIout : ∀ w, (encS (I w)).length ≤ cI * (SI w + 1))
    (cD kD : ℕ) (QD : Type) [Finite QD] (tmD : Turing.MultiTapeTM kD Bool QD)
    (hDrun : ∀ w, tmD.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (Cslib.Encoding.delimit w)
      (cD * (w.length + 1)) (cD * (w.length + 1)))
    (Kp : ℕ) (PipeQ : Type) [Finite PipeQ]
    (pipeTM : Turing.MultiTapeTM (4 + Kp) Bool PipeQ) (Cp : ℕ)
    (hPipe : ∀ (w : List Bool) (s : σ) (ev : Option Bool),
      let (s', act) := F (w, (s, ev))
      ∃ t ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt pipeTM w 1 1
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp) :
    ∃ (K : ℕ) (InitQ : Type) (_ : Fintype InitQ)
      (initTM : Turing.MultiTapeTM (4 + K) Bool InitQ) (C : ℕ),
      ∀ (w : List Bool) (ev : Option Bool),
        let (s', act) := F (w, (I w, ev))
        ∃ t ≤ C * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
          w.length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt initTM w 1 1
            (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp := by
  let : Fintype PipeQ := Fintype.ofFinite PipeQ
  let K := Kp + kI + kD + 4
  have hKInit : kI + 1 ≤ K := by dsimp [K]; omega
  have hKFrame : kD + 4 ≤ K := by dsimp [K]; omega
  have hKPipe : 4 + Kp ≤ 4 + K := by dsimp [K]; omega
  obtain ⟨InitStateQ, hInitStateQ, initStateTM, hCompute⟩ :=
    exists_partyBodyTM_initialPipeline_computeState
      cI kI QI tmI hIrun hIout K hKInit
  let statePort : Fin K := ⟨kI, by omega⟩
  obtain ⟨FrameStateQ, hFrameStateQ, frameStateTM, CFrame, hFrame⟩ :=
    exists_partyBodyTM_frameState
      cD kD QD tmD hDrun K hKFrame statePort
  let pipeExt := pipeTM.extendTapes (Fin.castLEEmb hKPipe)
  let C := (2 * cI + 2) + CFrame * (cI + 1) + Cp * (cI + 1)
  let initTM := initStateTM.seq (frameStateTM.seq pipeExt)
  let :Fintype InitStateQ := hInitStateQ
  let :Fintype FrameStateQ := hFrameStateQ
  let :Fintype (InitStateQ ⊕ (FrameStateQ ⊕ PipeQ)) := inferInstance
  refine ⟨K, InitStateQ ⊕ (FrameStateQ ⊕ PipeQ), inferInstance, initTM, C, ?_⟩
  intro w ev
  let u := encS (I w)
  let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
  let pair := F (w, (I w, ev))
  let s' := pair.1
  let act := pair.2
  obtain ⟨t₁, ht₁, sp₁, h₁⟩ := hCompute w ev
  obtain ⟨t₂, ht₂, sp₂, h₂⟩ := hFrame w u ev
  obtain ⟨t₃, ht₃, sp₃, hPipeExt⟩ :=
    exists_partyBodyTM_extendPipeline
      Kp PipeQ pipeTM Cp hPipe K hKPipe w (I w) ev
  let N := TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1
  have huLen : u.length ≤ cI * (SI w + 1) := by simpa [u] using hIout w
  have hInitArg : TI w + SI w + w.length + 1 ≤ N := by dsimp [N]; omega
  have hSIArg : SI w + 1 ≤ N := by dsimp [N]; omega
  have hUPlus : u.length + 1 ≤ (cI + 1) * (SI w + 1) := by
    calc
      u.length + 1 ≤ cI * (SI w + 1) + 1 := by omega
      _ ≤ (cI + 1) * (SI w + 1) := by nlinarith [Nat.zero_le (SI w)]
  have hFrameArg : u.length + 1 ≤ (cI + 1) * N := by
    exact hUPlus.trans (Nat.mul_le_mul_left (cI + 1) hSIArg)
  have hPipeArg : TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + u.length + 1 ≤
      (cI + 1) * N := by
    have hbase : TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1 ≤ N := by
      dsimp [N]
      omega
    calc
      _ ≤ TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length +
          cI * (SI w + 1) + 1 := by omega
      _ ≤ N + cI * N := by
        have hc : cI * (SI w + 1) ≤ cI * N := Nat.mul_le_mul_left cI hSIArg
        omega
      _ = (cI + 1) * N := by ring
  have htotal : t₁ + (t₂ + t₃) ≤ C * N := by
    calc
      _ ≤ (2 * cI + 2) * N +
          (CFrame * (cI + 1) * N + Cp * (cI + 1) * N) := by
        have h₁' : t₁ ≤ (2 * cI + 2) * N := ht₁.trans
          (Nat.mul_le_mul_left _ hInitArg)
        have h₂' : t₂ ≤ CFrame * (cI + 1) * N := by
          calc
            t₂ ≤ CFrame * (u.length + 1) := ht₂
            _ ≤ CFrame * ((cI + 1) * N) := Nat.mul_le_mul_left CFrame hFrameArg
            _ = CFrame * (cI + 1) * N := by ring
        have h₃' : t₃ ≤ Cp * (cI + 1) * N := by
          calc
            t₃ ≤ Cp * (TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + u.length + 1) := by
              simpa [u] using ht₃
            _ ≤ Cp * ((cI + 1) * N) := Nat.mul_le_mul_left Cp hPipeArg
            _ = Cp * (cI + 1) * N := by ring
        omega
      _ = C * N := by simp [C]; ring
  have hrun := h₁.seq (h₂.seq hPipeExt)
  refine ⟨t₁ + (t₂ + t₃), ?_, sp₁ + (sp₂ + sp₃), ?_⟩
  · simpa [N] using htotal
  · simpa [initTM, pipeExt, u, evWord, pair, s', act] using hrun

/-- Branch on whether the persistent state tape is empty, using the initial machine on the
first activation and the shared transition machine when a state is already present. -/
private theorem exists_partyBodyTM_stateBranch
    {σ : Type} {encS : σ ↪ List Bool}
    {I : List Bool → σ} {TI SI : List Bool → ℕ}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (K₀ : ℕ) (InitQ : Type) [Finite InitQ]
    (initTM : Turing.MultiTapeTM (4 + K₀) Bool InitQ) (C₀ : ℕ)
    (hInit : ∀ (w : List Bool) (ev : Option Bool),
      let (s', act) := F (w, (I w, ev))
      ∃ t ≤ C₀ * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
        w.length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt initTM w 1 1
          (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], []] (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp)
    (Kp : ℕ) (PipeQ : Type) [Finite PipeQ]
    (pipeTM : Turing.MultiTapeTM (4 + Kp) Bool PipeQ) (Cp : ℕ)
    (hPipe : ∀ (w : List Bool) (s : σ) (ev : Option Bool),
      let (s', act) := F (w, (s, ev))
      ∃ t ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt pipeTM w 1 1
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp) :
    ∃ (K : ℕ) (BodyQ : Type) (_ : Fintype BodyQ)
      (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ) (C : ℕ),
      (∀ (w : List Bool) (ev : Option Bool),
        let (s', act) := F (w, (I w, ev))
        ∃ t ≤ C * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
          w.length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) ∧
      (∀ (w : List Bool) (s : σ) (ev : Option Bool),
        let (s', act) := F (w, (s, ev))
        ∃ t ≤ C * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
          (encS s).length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) := by
  let : Fintype InitQ := Fintype.ofFinite InitQ
  let : Fintype PipeQ := Fintype.ofFinite PipeQ
  let K := max K₀ Kp
  let eInit : Fin (4 + K₀) ↪ Fin (4 + K) :=
    Fin.castLEEmb (Nat.add_le_add_left (le_max_left K₀ Kp) 4)
  let ePipe : Fin (4 + Kp) ↪ Fin (4 + K) :=
    Fin.castLEEmb (Nat.add_le_add_left (le_max_right K₀ Kp) 4)
  let init' := initTM.extendTapes eInit
  let pipe' := pipeTM.extendTapes ePipe
  let idx : Fin (4 + K) := ⟨0, by omega⟩
  let BodyQ := Option (PipeQ ⊕ InitQ)
  let bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ :=
    Turing.MultiTapeTM.branch idx pipe' init'
  let C := max C₀ Cp + 1
  have hLift : ∀ {m : ℕ} (hm : m ≤ K) (a b c d : List Bool) (i : Fin (4 + m)),
      (Fin.append ![a, b, c, d] (fun _ : Fin K => []))
          (Fin.castLEEmb (Nat.add_le_add_left hm 4) i) =
        (Fin.append ![a, b, c, d] (fun _ : Fin m => [])) i := by
    intro m hm a b c d i
    induction i using Fin.addCases with
    | left j =>
      have he : Fin.castLE (Nat.add_le_add_left hm 4) (Fin.castAdd m j) = Fin.castAdd K j := by
        apply Fin.ext
        simp only [Fin.val_castLE, Fin.val_castAdd]
      rw [show Fin.castLEEmb (Nat.add_le_add_left hm 4) (Fin.castAdd m j) = Fin.castAdd K j
        by simpa [Fin.castLEEmb] using he]
      rw [Fin.append_left, Fin.append_left]
    | right j =>
      have he : Fin.castLE (Nat.add_le_add_left hm 4) (Fin.natAdd 4 j) =
          Fin.natAdd 4 (Fin.castLE hm j) := by
        apply Fin.ext
        simp only [Fin.val_castLE, Fin.val_natAdd]
      rw [show Fin.castLEEmb (Nat.add_le_add_left hm 4) (Fin.natAdd 4 j) =
          Fin.natAdd 4 (Fin.castLE hm j) by simpa [Fin.castLEEmb] using he]
      rw [Fin.append_right, Fin.append_right]
  have hLiftFrame : ∀ {m : ℕ} (hm : m ≤ K) (a b c d a' b' c' d' : List Bool)
      (i : Fin (4 + K)),
      i ∉ Set.range (Fin.castLEEmb (Nat.add_le_add_left hm 4) : Fin (4 + m) ↪ Fin (4 + K)) →
      (Fin.append ![a', b', c', d'] (fun _ : Fin K => [])) i =
        (Fin.append ![a, b, c, d] (fun _ : Fin K => [])) i := by
    intro m hm a b c d a' b' c' d' i hi
    cases i using Fin.addCases with
    | left j =>
      have himem : Fin.castAdd K j ∈
          Set.range (Fin.castLEEmb (Nat.add_le_add_left hm 4) : Fin (4 + m) ↪ Fin (4 + K)) := by
        refine ⟨Fin.castAdd m j, ?_⟩
        apply Fin.ext
        simp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.val_castAdd]
      exact (hi himem).elim
    | right j =>
      simp only [Fin.append_right]
  have hWordsToTapes {N : ℕ} {Q : Type} {tm : Turing.MultiTapeTM N Bool Q}
      {x : List Bool} {before after : Fin N → List Bool} {emitted : List Bool} {t s : ℕ}
      (h : Turing.MultiTapeTM.TransformsWordsAt tm x 1 1 before after emitted t s) :
      Turing.MultiTapeTM.TransformsTapes tm
        (fun input ws => input = x ∧ ws = before)
        (fun input ws ws' e => input = x ∧ ws' = after ∧ e = emitted) t s := by
    simpa [Turing.MultiTapeTM.TransformsWordsAt] using
      (Turing.MultiTapeTM.TransformsTapesAt.transformsTapes h (by
        intro input p ws p' ws' e hQ
        exact Fin.ext hQ.2.1))
  refine ⟨K, BodyQ, inferInstance, bodyTM, C, ?_, ?_⟩
  · intro w ev
    obtain ⟨t, ht, sp, hRun⟩ := hInit w ev
    let emitted := match (F (w, (I w, ev))).2 with
      | .halt out => out
      | _ => []
    let before := Fin.append
      ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
      (fun _ : Fin K => [])
    let after := Fin.append
      ![true :: Cslib.Encoding.delimit (encS (F (w, (I w, ev))).1), [],
        match (F (w, (I w, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (I w, ev))).2 with | .halt _ => [true] | _ => []]
      (fun _ : Fin K => [])
    have hRunSmallT := hWordsToTapes hRun
    have hRunExtRaw := hRunSmallT.extendTapes eInit
    have hRunExtT : Turing.MultiTapeTM.TransformsTapes init'
        (fun input ws => input = w ∧ ws = before)
        (fun input ws ws' e => input = w ∧ ws' = after ∧ e = emitted) t
        (sp + ((4 + K) - (4 + K₀))) := by
      refine hRunExtRaw.imp ?_ ?_ le_rfl le_rfl
      · intro input ws ⟨hinput, hws⟩
        refine ⟨hinput, ?_⟩
        funext j
        rw [hws]
        exact hLift (le_max_left K₀ Kp) []
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev) [] [] j
      · intro input ws ws' e ⟨hinput, hws⟩ hQ
        rcases hQ with ⟨⟨hinput', hsel, hemitted⟩, hframe⟩
        refine ⟨hinput', ?_, hemitted⟩
        funext i
        by_cases hmem : i ∈ Set.range eInit
        · rcases hmem with ⟨j, rfl⟩
          exact (congrFun hsel j).trans (hLift (le_max_left K₀ Kp)
            (true :: Cslib.Encoding.delimit (encS (F (w, (I w, ev))).1)) []
            (match (F (w, (I w, ev))).2 with | .send b => [b] | _ => [])
            (match (F (w, (I w, ev))).2 with | .halt _ => [true] | _ => []) j).symm
        · exact (hframe i hmem).trans ((congrFun hws i).trans
            (hLiftFrame (le_max_left K₀ Kp) []
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev) [] []
              (true :: Cslib.Encoding.delimit (encS (F (w, (I w, ev))).1)) []
              (match (F (w, (I w, ev))).2 with | .send b => [b] | _ => [])
              (match (F (w, (I w, ev))).2 with | .halt _ => [true] | _ => []) i hmem).symm)
    have hRunExt : Turing.MultiTapeTM.TransformsWordsAt init' w 1 1 before after emitted t
        (sp + ((4 + K) - (4 + K₀))) := by
      apply hRunExtT.transformsTapesAt.wordsAt
      · intro q hq
        exact ⟨Fin.ext hq, rfl, rfl⟩
      · intro q q' ws' e hq hQ
        rcases hQ with ⟨hq', ⟨_, ⟨hws', hemitted⟩⟩⟩
        exact ⟨by simpa using congrArg Fin.val hq', hws', hemitted⟩
    have hRunT := hWordsToTapes hRunExt
    let P : List Bool → (Fin (4 + K) → List Bool) → Prop :=
      fun input ws => input = w ∧ ws = before
    let Q : List Bool → (Fin (4 + K) → List Bool) → (Fin (4 + K) → List Bool) →
        List Bool → Prop :=
      fun input _ ws' e => input = w ∧ ws' = after ∧ e = emitted
    have hPipeImpossible : Turing.MultiTapeTM.TransformsTapes pipe'
        (fun input ws => P input ws ∧ ws idx ≠ []) Q t (sp + ((4 + K) - (4 + K₀))) := by
      intro input ws out ⟨⟨_, hws⟩, hnonempty⟩
      have hempty : ws idx = [] := by
        rw [hws]
        change Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          [], []] (fun _ : Fin K => []) (Fin.castAdd K (⟨0, by omega⟩ : Fin 4)) = []
        rw [Fin.append_left]
        rfl
      exact (hnonempty hempty).elim
    have hInitBranch : Turing.MultiTapeTM.TransformsTapes init'
        (fun input ws => P input ws ∧ ws idx = []) Q t (sp + ((4 + K) - (4 + K₀))) := by
      refine hRunT.imp ?_ ?_ le_rfl le_rfl
      · intro input ws ⟨hP, _⟩
        exact hP
      · intro input ws ws' e hP hQ
        exact hQ
    have hBodyT : Turing.MultiTapeTM.TransformsTapes bodyTM P Q (t + 1)
        (sp + ((4 + K) - (4 + K₀)) + (4 + K)) := by
      simpa [bodyTM] using
        (Turing.MultiTapeTM.transformsTapes_branch idx hPipeImpossible hInitBranch)
    have hBodyWords : Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1 before after emitted
        (t + 1) (sp + ((4 + K) - (4 + K₀)) + (4 + K)) := by
      apply hBodyT.transformsTapesAt.wordsAt
      · intro q hq
        exact ⟨Fin.ext hq, rfl, rfl⟩
      · intro q q' ws' e hq hQ
        dsimp [Q] at hQ
        rcases hQ with ⟨hq', _, hws', he⟩
        exact ⟨by simpa using congrArg Fin.val hq', hws', he⟩
    refine ⟨t + 1, ?_, sp + ((4 + K) - (4 + K₀)) + (4 + K), ?_⟩
    · have hM : 1 ≤ TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
        w.length + 1 := by omega
      have hC : C₀ + 1 ≤ C := by dsimp [C]; omega
      calc
        t + 1 ≤ t + (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
            w.length + 1) := Nat.add_le_add_left hM t
        _ ≤ C₀ * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
            w.length + 1) + (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
            w.length + 1) := Nat.add_le_add_right ht _
        _ = (C₀ + 1) * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
            w.length + 1) := by ring
        _ ≤ C * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
            w.length + 1) := Nat.mul_le_mul_right _ hC
    · simpa [before, after, emitted] using hBodyWords
  · intro w s ev
    obtain ⟨t, ht, sp, hRun⟩ := hPipe w s ev
    let emitted := match (F (w, (s, ev))).2 with
      | .halt out => out
      | _ => []
    let before := Fin.append
      ![true :: Cslib.Encoding.delimit (encS s),
        Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
      (fun _ : Fin K => [])
    let after := Fin.append
      ![true :: Cslib.Encoding.delimit (encS (F (w, (s, ev))).1), [],
        match (F (w, (s, ev))).2 with | .send b => [b] | _ => [],
        match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []]
      (fun _ : Fin K => [])
    have hRunSmallT := hWordsToTapes hRun
    have hRunExtRaw := hRunSmallT.extendTapes ePipe
    have hRunExtT : Turing.MultiTapeTM.TransformsTapes pipe'
        (fun input ws => input = w ∧ ws = before)
        (fun input ws ws' e => input = w ∧ ws' = after ∧ e = emitted) t
        (sp + ((4 + K) - (4 + Kp))) := by
      refine hRunExtRaw.imp ?_ ?_ le_rfl le_rfl
      · intro input ws ⟨hinput, hws⟩
        refine ⟨hinput, ?_⟩
        funext j
        rw [hws]
        exact hLift (le_max_right K₀ Kp)
          (true :: Cslib.Encoding.delimit (encS s))
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev) [] [] j
      · intro input ws ws' e ⟨hinput, hws⟩ hQ
        rcases hQ with ⟨⟨hinput', hsel, hemitted⟩, hframe⟩
        refine ⟨hinput', ?_, hemitted⟩
        funext i
        by_cases hmem : i ∈ Set.range ePipe
        · rcases hmem with ⟨j, rfl⟩
          exact (congrFun hsel j).trans (hLift (le_max_right K₀ Kp)
            (true :: Cslib.Encoding.delimit (encS (F (w, (s, ev))).1)) []
            (match (F (w, (s, ev))).2 with | .send b => [b] | _ => [])
            (match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []) j).symm
        · exact (hframe i hmem).trans ((congrFun hws i).trans
            (hLiftFrame (le_max_right K₀ Kp)
              (true :: Cslib.Encoding.delimit (encS s))
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev) [] []
              (true :: Cslib.Encoding.delimit (encS (F (w, (s, ev))).1)) []
              (match (F (w, (s, ev))).2 with | .send b => [b] | _ => [])
              (match (F (w, (s, ev))).2 with | .halt _ => [true] | _ => []) i hmem).symm)
    have hRunExt : Turing.MultiTapeTM.TransformsWordsAt pipe' w 1 1 before after emitted t
        (sp + ((4 + K) - (4 + Kp))) := by
      apply hRunExtT.transformsTapesAt.wordsAt
      · intro q hq
        exact ⟨Fin.ext hq, rfl, rfl⟩
      · intro q q' ws' e hq hQ
        rcases hQ with ⟨hq', ⟨_, ⟨hws', hemitted⟩⟩⟩
        exact ⟨by simpa using congrArg Fin.val hq', hws', hemitted⟩
    have hRunT := hWordsToTapes hRunExt
    let P : List Bool → (Fin (4 + K) → List Bool) → Prop :=
      fun input ws => input = w ∧ ws = before
    let Q : List Bool → (Fin (4 + K) → List Bool) → (Fin (4 + K) → List Bool) →
        List Bool → Prop :=
      fun input _ ws' e => input = w ∧ ws' = after ∧ e = emitted
    have hPipeBranch : Turing.MultiTapeTM.TransformsTapes pipe'
        (fun input ws => P input ws ∧ ws idx ≠ []) Q t (sp + ((4 + K) - (4 + Kp))) := by
      refine hRunT.imp ?_ ?_ le_rfl le_rfl
      · intro input ws ⟨hP, _⟩
        exact hP
      · intro input ws ws' e hP hQ
        exact hQ
    have hInitImpossible : Turing.MultiTapeTM.TransformsTapes init'
        (fun input ws => P input ws ∧ ws idx = []) Q t (sp + ((4 + K) - (4 + Kp))) := by
      intro input ws out ⟨⟨_, hws⟩, hblank⟩
      have hnonempty : ws idx ≠ [] := by
        rw [hws]
        change Fin.append
          ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
          (fun _ : Fin K => []) (Fin.castAdd K (⟨0, by omega⟩ : Fin 4)) ≠ []
        rw [Fin.append_left]
        exact List.cons_ne_nil _ _
      exact (hnonempty hblank).elim
    have hBodyT : Turing.MultiTapeTM.TransformsTapes bodyTM P Q (t + 1)
        (sp + ((4 + K) - (4 + Kp)) + (4 + K)) := by
      simpa [bodyTM] using
        (Turing.MultiTapeTM.transformsTapes_branch idx hPipeBranch hInitImpossible)
    have hBodyWords : Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1 before after emitted
        (t + 1) (sp + ((4 + K) - (4 + Kp)) + (4 + K)) := by
      apply hBodyT.transformsTapesAt.wordsAt
      · intro q hq
        exact ⟨Fin.ext hq, rfl, rfl⟩
      · intro q q' ws' e hq hQ
        dsimp [Q] at hQ
        rcases hQ with ⟨hq', _, hws', he⟩
        exact ⟨by simpa using congrArg Fin.val hq', hws', he⟩
    refine ⟨t + 1, ?_, sp + ((4 + K) - (4 + Kp)) + (4 + K), ?_⟩
    · have hM : 1 ≤ TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1 := by omega
      have hC : Cp + 1 ≤ C := by dsimp [C]; omega
      calc
        t + 1 ≤ t + (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
            (encS s).length + 1) := Nat.add_le_add_left hM t
        _ ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
            (encS s).length + 1) + (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
            (encS s).length + 1) := Nat.add_le_add_right ht _
        _ = (Cp + 1) * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
            (encS s).length + 1) := by ring
        _ ≤ C * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
            (encS s).length + 1) := Nat.mul_le_mul_right _ hC
    · simpa [before, after, emitted] using hBodyWords


private theorem exists_partyBodyTM_postHalt_wordsAt_to_tapes
    {k : ℕ} {State : Type} {tm : Turing.MultiTapeTM k Bool State}
    {x : List Bool} {ws ws' : Fin k → List Bool} {e : List Bool} {t s : ℕ}
    (h : Turing.MultiTapeTM.TransformsWordsAt tm x 1 1 ws ws' e t s) :
    Turing.MultiTapeTM.TransformsTapes tm
      (fun input tapes => input = x ∧ tapes = ws)
      (fun input _ tapes' emitted => input = x ∧ tapes' = ws' ∧ emitted = e) t s := by
  have h' := Turing.MultiTapeTM.TransformsTapesAt.transformsTapes h (by
    intro input p tapes p' tapes' emitted hq
    exact Fin.ext hq.2.1)
  simpa [Turing.MultiTapeTM.TransformsWordsAt,
    Turing.MultiTapeTM.TransformsTapesAt] using h'

private theorem exists_partyBodyTM_postHalt_tapes_to_wordsAt
    {k : ℕ} {State : Type} {tm : Turing.MultiTapeTM k Bool State}
    {x : List Bool} {ws ws' : Fin k → List Bool} {e : List Bool} {t s : ℕ}
    (h : Turing.MultiTapeTM.TransformsTapes tm
      (fun input tapes => input = x ∧ tapes = ws)
      (fun input _ tapes' emitted => input = x ∧ tapes' = ws' ∧ emitted = e) t s) :
    Turing.MultiTapeTM.TransformsWordsAt tm x 1 1 ws ws' e t s := by
  exact h.transformsTapesAt.wordsAt
    (by
      intro p hp
      exact ⟨Fin.ext hp, rfl, rfl⟩)
    (by
      intro p p' tapes' emitted hp hq
      rcases hq with ⟨hp', hin, ht, he⟩
      exact ⟨by simpa using congrArg Fin.val hp', ht, he⟩)

/-- Put the
post-halt clear branch around a body machine that already handles first and later activations. -/
private theorem exists_partyBodyTM_postHalt
    {σ : Type} {encS : σ ↪ List Bool}
    {I : List Bool → σ} {TI SI : List Bool → ℕ}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (K₀ : ℕ) (BodyQ : Type) [Finite BodyQ]
    (baseTM : Turing.MultiTapeTM (4 + K₀) Bool BodyQ) (C₀ : ℕ)
    (hInit : ∀ (w : List Bool) (ev : Option Bool),
      let (s', act) := F (w, (I w, ev))
      ∃ t ≤ C₀ * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
        w.length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt baseTM w 1 1
          (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], []] (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp)
    (hState : ∀ (w : List Bool) (s : σ) (ev : Option Bool),
      let (s', act) := F (w, (s, ev))
      ∃ t ≤ C₀ * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt baseTM w 1 1
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp) :
    ∃ (K : ℕ) (BodyQ' : Type) (_ : Fintype BodyQ')
      (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ') (C : ℕ),
      (∀ (w : List Bool) (u : List Bool) (ev : Option Bool),
        ∃ t ≤ 12, ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], [true]] (fun _ => []))
            (Fin.append ![u, [], [], [true]] (fun _ => []))
            [] t sp) ∧
      (∀ (w : List Bool) (ev : Option Bool),
        let (s', act) := F (w, (I w, ev))
        ∃ t ≤ C * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) +
          w.length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) ∧
      (∀ (w : List Bool) (s : σ) (ev : Option Bool),
        let (s', act) := F (w, (s, ev))
        ∃ t ≤ C * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
          (encS s).length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
              (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) := by
  let : Fintype BodyQ := Fintype.ofFinite BodyQ
  let clearTM : Turing.MultiTapeTM (4 + K₀) Bool
      (Unit ⊕ Turing.MultiTapeTM.RewindWorkState) :=
    (Turing.MultiTapeTM.clearWork Bool).extendTapes
      (Turing.MultiTapeTM.tapeEmb (1 : Fin (4 + K₀)))
  let BodyQ' := Option ((Unit ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ BodyQ)
  let bodyTM : Turing.MultiTapeTM (4 + K₀) Bool BodyQ' :=
    Turing.MultiTapeTM.branch (3 : Fin (4 + K₀)) clearTM baseTM
  let C := C₀ + 1
  let :Fintype BodyQ' := inferInstance
  refine ⟨K₀, BodyQ', inferInstance, bodyTM, C, ?_, ?_, ?_⟩
  · intro w u ev
    let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
    let inputWs := Fin.append ![u, evWord, [], [true]] (fun _ : Fin K₀ => [])
    let outputWs := Fin.append ![u, [], [], [true]] (fun _ : Fin K₀ => [])
    have hidx1 : (1 : Fin (4 + K₀)) = Fin.castAdd K₀ (1 : Fin 4) := by
      apply Fin.ext
      change 1 % (4 + K₀) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hidx3 : (3 : Fin (4 + K₀)) = Fin.castAdd K₀ (3 : Fin 4) := by
      apply Fin.ext
      change 3 % (4 + K₀) = 3
      exact Nat.mod_eq_of_lt (by omega)
    have hcastNe : ∀ j : Fin 4, j ≠ 1 →
        Fin.castAdd K₀ j ≠ (1 : Fin (4 + K₀)) := by
      intro j hj heq
      have heq' : Fin.castAdd K₀ j = Fin.castAdd K₀ (1 : Fin 4) := heq.trans hidx1
      apply hj
      apply Fin.ext
      simpa using congrArg Fin.val heq'
    have hUpdate : Function.update inputWs (1 : Fin (4 + K₀)) [] = outputWs := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j
        · have hne := hcastNe 0 (by decide)
          simp [inputWs, outputWs, Function.update, hne]
        · have hquery : Fin.castAdd K₀ (1 : Fin 4) = (1 : Fin (4 + K₀)) :=
            hidx1.symm
          change Function.update inputWs (1 : Fin (4 + K₀)) []
            (Fin.castAdd K₀ (1 : Fin 4)) = outputWs (Fin.castAdd K₀ (1 : Fin 4))
          rw [hquery]
          rw [Function.update_self]
          rw [hidx1]
          simp [outputWs]
        · have hne := hcastNe 2 (by decide)
          simp [inputWs, outputWs, Function.update, hne]
        · have hne := hcastNe 3 (by decide)
          simp [inputWs, outputWs, Function.update, hne]
      · have hne : Fin.natAdd 4 j ≠ (1 : Fin (4 + K₀)) := by
          intro h
          have h' : Fin.natAdd 4 j = Fin.castAdd K₀ (1 : Fin 4) := h.trans hidx1
          have hval := congrArg Fin.val h'
          have hval' : 4 + j.val = 1 := by simpa using hval
          omega
        simp [inputWs, outputWs, Function.update, hne]
    have hclearBase : Turing.MultiTapeTM.TransformsTapes clearTM
        (fun _ tapes => tapes (1 : Fin (4 + K₀)) = evWord)
        (fun _ tapes tapes' emitted =>
          tapes' = Function.update tapes (1 : Fin (4 + K₀)) [] ∧ emitted = [])
        (3 * (evWord.length + 1)) (evWord.length + 1 + (4 + K₀)) :=
      Turing.MultiTapeTM.transformsTapes_clearWork_tapeEmb
        (1 : Fin (4 + K₀)) evWord
    have hinputEvent : inputWs (1 : Fin (4 + K₀)) = evWord := by
      rw [hidx1]
      simp [inputWs]
    have hhaltMarker : inputWs (3 : Fin (4 + K₀)) = [true] := by
      rw [hidx3]
      simp [inputWs]
    have hclearPost : Turing.MultiTapeTM.TransformsTapes clearTM
        (fun input tapes => (input = w ∧ tapes = inputWs) ∧
          tapes (3 : Fin (4 + K₀)) ≠ [])
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = [])
        (3 * (evWord.length + 1)) (evWord.length + 1 + (4 + K₀)) := by
      refine hclearBase.imp ?_ ?_ le_rfl le_rfl
      · intro input tapes hp
        rcases hp with ⟨⟨hin, htapes⟩, hguard⟩
        have hval : tapes (1 : Fin (4 + K₀)) = inputWs 1 :=
          congrArg (fun v => v (1 : Fin (4 + K₀))) htapes
        exact hval.trans hinputEvent
      · intro input tapes tapes' emitted hp hq
        rcases hp with ⟨⟨hin, htapes⟩, hguard⟩
        rcases hq with ⟨hresult, hemitted⟩
        subst tapes
        rw [hUpdate] at hresult
        exact ⟨hin, hresult, hemitted⟩
    have hbaseEmpty : Turing.MultiTapeTM.TransformsTapes baseTM
        (fun input tapes => (input = w ∧ tapes = inputWs) ∧
          tapes (3 : Fin (4 + K₀)) = [])
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = [])
        0 0 := by
      intro input tapes emitted hp
      rcases hp with ⟨⟨hin, htapes⟩, hblank⟩
      subst input
      subst tapes
      have hhalt : inputWs (3 : Fin (4 + K₀)) ≠ [] := by rw [hhaltMarker]; simp
      exact (hhalt hblank).elim
    have hbranch := Turing.MultiTapeTM.transformsTapes_branch
      (3 : Fin (4 + K₀)) hclearPost hbaseEmpty
    have hbranch' : Turing.MultiTapeTM.TransformsTapes bodyTM
        (fun input tapes => input = w ∧ tapes = inputWs)
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = [])
        (3 * (evWord.length + 1) + 1)
        (evWord.length + 1 + (4 + K₀) + (4 + K₀)) := by
      simpa [bodyTM, Nat.zero_max] using hbranch
    have hwords :=
      exists_partyBodyTM_postHalt_tapes_to_wordsAt hbranch'
    have hev : evWord.length ≤ 2 := by
      cases ev <;> simp [evWord]
    have htime : 3 * (evWord.length + 1) + 1 ≤ 12 := by
      omega
    exact ⟨3 * (evWord.length + 1) + 1, htime,
      evWord.length + 1 + (4 + K₀) + (4 + K₀), by
        simpa [bodyTM, inputWs, outputWs, evWord] using hwords⟩
  · intro w ev
    let s' := (F (w, (I w, ev))).1
    let act := (F (w, (I w, ev))).2
    obtain ⟨t, ht, sp, hbase⟩ := hInit w ev
    let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
    let inputWs := Fin.append ![[], evWord, [], []] (fun _ : Fin K₀ => [])
    let outputWs := Fin.append ![true :: Cslib.Encoding.delimit (encS s'), [],
      match act with | .send b => [b] | _ => [],
      match act with | .halt _ => [true] | _ => []] (fun _ : Fin K₀ => [])
    let out := match act with | .halt out => out | _ => []
    have hbaseTapes : Turing.MultiTapeTM.TransformsTapes baseTM
        (fun input tapes => input = w ∧ tapes = inputWs)
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        t sp := by
      exact exists_partyBodyTM_postHalt_wordsAt_to_tapes
        (by simpa [evWord, inputWs, outputWs, out, s', act] using hbase)
    have hclearEmpty : Turing.MultiTapeTM.TransformsTapes clearTM
        (fun input tapes => (input = w ∧ tapes = inputWs) ∧
          tapes (3 : Fin (4 + K₀)) ≠ [])
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        0 0 := by
      intro input tapes emitted hp
      rcases hp with ⟨⟨hin, htapes⟩, hguard⟩
      subst input
      subst tapes
      have hblank : inputWs (3 : Fin (4 + K₀)) = [] := by
        rw [show (3 : Fin (4 + K₀)) = Fin.castAdd K₀ (3 : Fin 4) by
          apply Fin.ext
          change 3 % (4 + K₀) = 3
          exact Nat.mod_eq_of_lt (by omega)]
        simp [inputWs]
      exact (hguard hblank).elim
    have hbaseEmpty : Turing.MultiTapeTM.TransformsTapes baseTM
        (fun input tapes => (input = w ∧ tapes = inputWs) ∧
          tapes (3 : Fin (4 + K₀)) = [])
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        t sp := by
      exact hbaseTapes.imp
        (by intro input tapes hp; exact hp.1)
        (by intro input tapes tapes' emitted hp hq; exact hq)
        le_rfl le_rfl
    have hbranch := Turing.MultiTapeTM.transformsTapes_branch
      (3 : Fin (4 + K₀)) hclearEmpty hbaseEmpty
    have hbranch' : Turing.MultiTapeTM.TransformsTapes bodyTM
        (fun input tapes => input = w ∧ tapes = inputWs)
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        (t + 1) (sp + (4 + K₀)) := by
      simpa [bodyTM, Nat.zero_max] using hbranch
    have hwords :=
      exists_partyBodyTM_postHalt_tapes_to_wordsAt hbranch'
    have hN : 1 ≤ TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1 := by
      omega
    have htime : t + 1 ≤ (C₀ + 1) *
        (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1) := by
      calc
        t + 1 ≤ C₀ *
            (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1) + 1 :=
          Nat.add_le_add_right ht 1
        _ ≤ C₀ *
            (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1) +
            (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1) :=
          Nat.add_le_add_left hN _
        _ = (C₀ + 1) *
            (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1) := by
          rw [Nat.add_mul, one_mul]
    exact ⟨t + 1, by simpa [C] using htime, sp + (4 + K₀), by
      simpa [bodyTM, inputWs, outputWs, out, evWord] using hwords⟩
  · intro w s ev
    let s' := (F (w, (s, ev))).1
    let act := (F (w, (s, ev))).2
    obtain ⟨t, ht, sp, hbase⟩ := hState w s ev
    let evWord := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev
    let inputWs := Fin.append ![true :: Cslib.Encoding.delimit (encS s), evWord, [], []]
      (fun _ : Fin K₀ => [])
    let outputWs := Fin.append ![true :: Cslib.Encoding.delimit (encS s'), [],
      match act with | .send b => [b] | _ => [],
      match act with | .halt _ => [true] | _ => []] (fun _ : Fin K₀ => [])
    let out := match act with | .halt out => out | _ => []
    have hbaseTapes : Turing.MultiTapeTM.TransformsTapes baseTM
        (fun input tapes => input = w ∧ tapes = inputWs)
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        t sp := by
      exact exists_partyBodyTM_postHalt_wordsAt_to_tapes
        (by simpa [evWord, inputWs, outputWs, out, s', act] using hbase)
    have hclearEmpty : Turing.MultiTapeTM.TransformsTapes clearTM
        (fun input tapes => (input = w ∧ tapes = inputWs) ∧
          tapes (3 : Fin (4 + K₀)) ≠ [])
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        0 0 := by
      intro input tapes emitted hp
      rcases hp with ⟨⟨hin, htapes⟩, hguard⟩
      subst input
      subst tapes
      have hblank : inputWs (3 : Fin (4 + K₀)) = [] := by
        rw [show (3 : Fin (4 + K₀)) = Fin.castAdd K₀ (3 : Fin 4) by
          apply Fin.ext
          change 3 % (4 + K₀) = 3
          exact Nat.mod_eq_of_lt (by omega)]
        simp [inputWs]
      exact (hguard hblank).elim
    have hbaseEmpty : Turing.MultiTapeTM.TransformsTapes baseTM
        (fun input tapes => (input = w ∧ tapes = inputWs) ∧
          tapes (3 : Fin (4 + K₀)) = [])
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        t sp := by
      exact hbaseTapes.imp
        (by intro input tapes hp; exact hp.1)
        (by intro input tapes tapes' emitted hp hq; exact hq)
        le_rfl le_rfl
    have hbranch := Turing.MultiTapeTM.transformsTapes_branch
      (3 : Fin (4 + K₀)) hclearEmpty hbaseEmpty
    have hbranch' : Turing.MultiTapeTM.TransformsTapes bodyTM
        (fun input tapes => input = w ∧ tapes = inputWs)
        (fun input _ tapes' emitted => input = w ∧ tapes' = outputWs ∧ emitted = out)
        (t + 1) (sp + (4 + K₀)) := by
      simpa [bodyTM, Nat.zero_max] using hbranch
    have hwords :=
      exists_partyBodyTM_postHalt_tapes_to_wordsAt hbranch'
    have hN : 1 ≤ TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1 := by
      omega
    have htime : t + 1 ≤ (C₀ + 1) *
        (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length + (encS s).length + 1) := by
      calc
        t + 1 ≤ C₀ *
            (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length + (encS s).length + 1) + 1 :=
          Nat.add_le_add_right ht 1
        _ ≤ C₀ *
            (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length + (encS s).length + 1) +
            (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length + (encS s).length + 1) :=
          Nat.add_le_add_left hN _
        _ = (C₀ + 1) *
            (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length + (encS s).length + 1) := by
          rw [Nat.add_mul, one_mul]
    exact ⟨t + 1, by simpa [C] using htime, sp + (4 + K₀), by
      simpa [bodyTM, inputWs, outputWs, out, evWord] using hwords⟩


/-- Put the shared transition machine
behind the state and post-halt branches, and compose the initial-state computation with it. -/
private theorem exists_partyBodyTM_branchAssembly
    {σ : Type} {encS : σ ↪ List Bool}
    {I : List Bool → σ} {TI SI : List Bool → ℕ}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (cI kI : ℕ) (QI : Type) [Finite QI] (tmI : Turing.MultiTapeTM kI Bool QI)
    (hIrun : ∀ w, tmI.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (encS (I w))
      (cI * (TI w + 1)) (cI * (SI w + 1)))
    (hIout : ∀ w, (encS (I w)).length ≤ cI * (SI w + 1))
    (cD kD : ℕ) (QD : Type) [Finite QD] (tmD : Turing.MultiTapeTM kD Bool QD)
    (hDrun : ∀ w, tmD.ComputesTidilyInTimeAndSpace
      (Turing.MultiTapeTM.encBits w) (Cslib.Encoding.delimit w)
      (cD * (w.length + 1)) (cD * (w.length + 1)))
    (Kp : ℕ) (PipeQ : Type) [Finite PipeQ]
    (pipeTM : Turing.MultiTapeTM (4 + Kp) Bool PipeQ) (Cp : ℕ)
    (hPipe : ∀ (w : List Bool) (s : σ) (ev : Option Bool),
      let (s', act) := F (w, (s, ev))
      ∃ t ≤ Cp * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
        (encS s).length + 1),
        ∃ sp, Turing.MultiTapeTM.TransformsWordsAt pipeTM w 1 1
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
            Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev, [], []]
            (fun _ => []))
          (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
            [], match act with | .send b => [b] | _ => [],
            match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp) :
    ∃ (K : ℕ) (BodyQ : Type) (_ : Fintype BodyQ)
      (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ) (C : ℕ),
      (∀ (w : List Bool) (u : List Bool) (ev : Option Bool),
        ∃ t ≤ 12, ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], [true]] (fun _ => []))
            (Fin.append ![u, [], [], [true]] (fun _ => []))
            [] t sp) ∧
      (∀ (w : List Bool) (ev : Option Bool),
        let (s', act) := F (w, (I w, ev))
        ∃ t ≤ C * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) ∧
      (∀ (w : List Bool) (s : σ) (ev : Option Bool),
        let (s', act) := F (w, (s, ev))
        ∃ t ≤ C * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length +
          (encS s).length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
          (match act with | .halt out => out | _ => []) t sp) := by
  let : Fintype PipeQ := Fintype.ofFinite PipeQ
  obtain ⟨K₀, InitQ, hInitQ, initTM, C₀, hInit⟩ :=
    exists_partyBodyTM_initialPipeline
      cI kI QI tmI hIrun hIout cD kD QD tmD hDrun Kp PipeQ pipeTM Cp hPipe
  obtain ⟨K₁, BodyQ, hBodyQ, baseTM, C₁, hFirst, hState⟩ :=
    exists_partyBodyTM_stateBranch
      K₀ InitQ initTM C₀ hInit Kp PipeQ pipeTM Cp hPipe
  exact exists_partyBodyTM_postHalt
    K₁ BodyQ baseTM C₁ hFirst hState

/-- The body machine of one activation: on the state, event, tag and halted tapes it handles a
post-halt activation in at most `12` steps, and otherwise computes `F` on the input, the stored
state (or `I w` on the first activation) and the event, leaving the new state, the sent bit or
the halted flag, and the output of a halt, within time linear in the resource bounds of `I` and
`F`. -/
theorem exists_partyBodyTM {σ : Type} {encS : σ ↪ List Bool}
    {I : List Bool → σ} {TI SI : List Bool → ℕ}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (hI : Turing.MultiTapeTM.ComputableInOWithOutput I Turing.MultiTapeTM.encBits encS TI SI)
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encS
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encS encPartyAct) TF SF)
    (hns : ∀ w s ev, (F (w, (s, ev))).2 ≠ .stuck) :
    ∃ (K : ℕ) (BodyQ : Type) (_ : Fintype BodyQ)
      (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ) (C : ℕ),
      (∀ (w : List Bool) (u : List Bool) (ev : Option Bool),
        ∃ t ≤ 12, ∃ sp,
          Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], [true]] (fun _ => []))
            (Fin.append ![u, [], [], [true]] (fun _ => []))
            [] t sp) ∧
      (∀ (w : List Bool) (ev : Option Bool),
        let (s', act) := F (w, (I w, ev))
        ∃ t ≤ C * (TI w + SI w + TF (w, (I w, ev)) + SF (w, (I w, ev)) + w.length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![[], Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) ∧
      (∀ (w : List Bool) (s : σ) (ev : Option Bool),
        let (s', act) := F (w, (s, ev))
        ∃ t ≤ C * (TF (w, (s, ev)) + SF (w, (s, ev)) + w.length + (encS s).length + 1),
          ∃ sp, Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s),
              Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], match act with | .send b => [b] | _ => [],
              match act with | .halt _ => [true] | _ => []] (fun _ => []))
            (match act with | .halt out => out | _ => []) t sp) := by
  obtain ⟨cI, kI, QI, hQI, tmI, hIrun, hIout⟩ :=
    exists_partyBodyTM_normalize_initial hI
  obtain ⟨cD, kD, QD, hQD, tmD, hDrun⟩ :=
    exists_partyBodyTM_normalize_delimit
  obtain ⟨cF, kF, QF, hQF, tmF, hFrun, hFout⟩ :=
    exists_partyBodyTM_normalize_transition hF
  let :Finite QI := hQI
  let :Finite QD := hQD
  let :Finite QF := hQF
  obtain ⟨Kp, PipeQ, hPipeQ, pipeTM, Cp, hPipe⟩ :=
    exists_partyBodyTM_sharedPipeline cF kF QF tmF hFrun hFout hns
  let :Fintype PipeQ := hPipeQ
  exact exists_partyBodyTM_branchAssembly
    cI kI QI tmI hIrun hIout cD kD QD tmD hDrun Kp PipeQ pipeTM Cp hPipe

/-- The party machine around a body machine (same tapes; tape `1` holds the event, tape `2` the
sent bit): a send state stutters; `resume none` enters the body; `resume (some b)` first writes
`[true, b]` on the event tape and rewinds it; the body runs with its halt redirected to
`dispatch`; `dispatch` clears the sent bit and moves to the corresponding send state, or halts
if no bit was sent. -/
noncomputable def partyTM {K : ℕ} {BodyQ : Type} (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ) :
    Turing.MultiTapeTM (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) :=
  Turing.MultiTapeTM.ofTr (.resume none) fun q inp ws =>
    match q with
    | .sendFalse => ⟨0, fun _ => (none, 0), none, some .sendFalse⟩
    | .sendTrue => ⟨0, fun _ => (none, 0), none, some .sendTrue⟩
    | .resume none => ⟨0, fun _ => (none, 0), none, some (.body (.inl bodyTM.q₀))⟩
    | .resume (some b) =>
        ⟨0, fun i => if i.val = 1 then (some (some true), 1) else (none, 0), none,
          some (.body (.inr b))⟩
    | .body (.inr b) =>
        ⟨0, fun i => if i.val = 1 then (some (some b), -1) else (none, 0), none,
          some (.body (.inl bodyTM.q₀))⟩
    | .body (.inl bq) =>
        let a := bodyTM.tr bq inp ws
        ⟨a.inputTape, a.workTapes, a.output,
          a.state.elim (some .dispatch) (fun bq' => some (.body (.inl bq')))⟩
    | .dispatch =>
        match ws ⟨2, by omega⟩ with
        | none => ⟨0, fun _ => (none, 0), none, none⟩
        | some b =>
            ⟨0, fun i => if i.val = 2 then (some none, 0) else (none, 0), none,
              some (if b then .sendTrue else .sendFalse)⟩

/-- Enter the body start state,
writing the encoded event on its tape when the incoming event is present. -/
private theorem partyTM_activation_run_entry {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w u : List Bool} {ev : Option Bool} {hFlag : List Bool} :
    let c := Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
      (Fin.append ![u, [], [], hFlag] (fun _ => [])) []
    (partyTM bodyTM).step^[(if ev.isSome then 2 else 1)] c =
      Turing.wordsCfg w (some (PartyCtrlState.body (.inl bodyTM.q₀)))
        (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
          [], hFlag] (fun _ => [])) [] := by
  cases ev with
  | none =>
      simp [partyTM, Turing.MultiTapeTM.step_of_state, Turing.Action.apply, Turing.wordsCfg]
  | some b =>
      simp only [Option.isSome_some, ↓reduceIte]
      simp only [Function.iterate_succ_apply]
      simp only [partyTM, Turing.wordsCfg, Nat.succ_eq_add_one, Nat.reduceAdd,
        Option.some.injEq, Turing.MultiTapeTM.step_of_state, Turing.Action.apply,
        Turing.MultiTapeTM.tr_ofTr, Turing.moveInputPos_zero, zero_add, Option.toList_none,
        List.append_nil, Function.iterate_zero, id_eq, Turing.MultiTapeTM.encOption_some,
        Turing.MultiTapeTM.encBool_apply, Turing.Cfg.mk.injEq, and_true, true_and]
      constructor
      · funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · fin_cases j
          · simp [Fin.append_left]
          · funext z
            cases z with
            | negSucc n => simp
            | ofNat n =>
                have h : Function.update (Function.update (Turing.tapeOfList ([] : List Bool))
                    0 (some true)) 1 (some b) = Turing.tapeOfList [true, b] := by
                  calc
                    _ = Function.update (Turing.tapeOfList [true]) 1 (some b) := by
                      congr 2
                      simpa using (Turing.tapeOfList_append_single ([] : List Bool) true).symm
                    _ = Turing.tapeOfList [true, b] := by
                      simpa using (Turing.tapeOfList_append_single [true] b).symm
                simpa [Turing.tapeOfList] using congrFun h (n : ℤ)
          · simp [Fin.append_left]
          · simp [Fin.append_left]
        · have hj : 4 + (j : ℕ) ≠ 1 := by omega
          simp [hj]
      · funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · fin_cases j <;> simp
        · have hj : 4 + (j : ℕ) ≠ 1 := by omega
          simp [hj]

/-- Express one live body transition
as the corresponding transition in the party machine. -/
private lemma partyTM_activation_run_bodyStep {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w : List Bool} (c : Turing.Cfg (4 + K) Bool BodyQ w) (q : BodyQ)
    (hc : c.state = some q) :
    let φ : Option BodyQ → Option (PartyCtrlState (BodyQ ⊕ Bool)) :=
      fun s => s.elim (some .dispatch) (fun q => some (.body (Sum.inl q)))
    (partyTM bodyTM).step (c.mapState φ) = (bodyTM.step c).mapState φ := by
  let φ : Option BodyQ → Option (PartyCtrlState (BodyQ ⊕ Bool)) :=
    fun s => s.elim (some .dispatch) (fun q => some (.body (Sum.inl q)))
  have hcfg : c.mapState φ = c.withState (some (.body (Sum.inl q))) := by
    ext <;> simp [Turing.Cfg.mapState, Turing.Cfg.withState, φ, hc]
  change (partyTM bodyTM).step (c.mapState φ) = (bodyTM.step c).mapState φ
  rw [hcfg]
  let st : PartyCtrlState (BodyQ ⊕ Bool) := .body (.inl q)
  have hp : (c.withState (some st)).state = some st := rfl
  have hinput : (c.withState (some st)).inputSymbol = c.inputSymbol := rfl
  have hwork : (c.withState (some st)).workTapeSymbols = c.workTapeSymbols := rfl
  change (partyTM bodyTM).step (c.withState (some st)) =
    (bodyTM.step c).mapState φ
  rw [Turing.MultiTapeTM.step_of_state hp, Turing.MultiTapeTM.step_of_state hc]
  simp only [partyTM, Turing.MultiTapeTM.tr_ofTr, st]
  rw [hinput, hwork]
  simp [φ, Turing.Cfg.mapState, Turing.Cfg.withState, Turing.Action.apply]
/-- Iterate the live body transition
simulation through any prefix before the first halt. -/
private theorem partyTM_activation_run_bodyRun {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w : List Bool} (c : Turing.Cfg (4 + K) Bool BodyQ w) (n : ℕ)
    (hlive : ∀ j < n, (bodyTM.runFrom c j).state ≠ none) :
    let φ : Option BodyQ → Option (PartyCtrlState (BodyQ ⊕ Bool)) :=
      fun s => s.elim (some .dispatch) (fun q => some (.body (Sum.inl q)))
    (partyTM bodyTM).runFrom (c.mapState φ) n = (bodyTM.runFrom c n).mapState φ := by
  let φ : Option BodyQ → Option (PartyCtrlState (BodyQ ⊕ Bool)) :=
    fun s => s.elim (some .dispatch) (fun q => some (.body (Sum.inl q)))
  induction n with
  | zero => rfl
  | succ n ih =>
      change (partyTM bodyTM).runFrom (c.mapState φ) (n + 1) =
        (bodyTM.runFrom c (n + 1)).mapState φ
      rw [Turing.MultiTapeTM.runFrom_succ, Turing.MultiTapeTM.runFrom_succ,
        ih (by intro j hj; exact hlive j (by omega))]
      have hn := hlive n (by omega)
      cases hq : (bodyTM.runFrom c n).state with
      | none => exact (hn hq).elim
      | some q => exact partyTM_activation_run_bodyStep bodyTM (bodyTM.runFrom c n) q hq

/-- Obtain the first body halt, its
configuration, and the safety of all earlier body states from `TransformsWordsAt`. -/
private theorem partyTM_activation_run_body {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w u u' out : List Bool} {ev : Option Bool} {tag' hFlag hFlag' : List Bool}
    {tb sb : ℕ}
    (hbody : Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
      (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], hFlag] (fun _ => []))
      (Fin.append ![u', [], tag', hFlag'] (fun _ => [])) out tb sb) :
    ∃ t ≤ tb,
      (∀ j < t,
        ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀)))
            (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], hFlag] (fun _ => [])) [])).state ≠ none ∧
        ∀ st,
        ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀)))
            (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], hFlag] (fun _ => [])) [])).state = some st →
        st ≠ .sendFalse ∧ st ≠ .sendTrue) ∧
      (partyTM bodyTM).step^[t]
        (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀)))
          (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
            [], hFlag] (fun _ => [])) []) =
        Turing.wordsCfg w (some .dispatch)
          (Fin.append ![u', [], tag', hFlag'] (fun _ => [])) out := by
  let ws := Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
    [], hFlag] (fun _ : Fin K => ([] : List Bool))
  let ws' := Fin.append ![u', [], tag', hFlag'] (fun _ : Fin K => ([] : List Bool))
  let c : Turing.Cfg (4 + K) Bool BodyQ w :=
    Turing.wordsCfg w (some bodyTM.q₀) ws []
  have hrunTB : bodyTM.runFrom c tb = Turing.wordsCfg w none ws' out := by
    have hh := hbody
    unfold Turing.MultiTapeTM.TransformsWordsAt Turing.MultiTapeTM.TransformsTapesAt at hh
    let p : Fin (w.length + 2) := ⟨1, by omega⟩
    have hp : p.val = 1 := rfl
    obtain ⟨p', ws0, emitted, hrun, hpost, _⟩ := hh w p ws [] ⟨rfl, hp, rfl⟩
    rcases hpost with ⟨_, hp', hws0, he⟩
    have hp'1 : p' = (⟨1, by omega⟩ : Fin (w.length + 2)) := Fin.ext hp'
    rw [hp'1] at hrun
    rw [hws0, he] at hrun
    simpa [c, ws, ws', p, Turing.MultiTapeTM.wordsCfgAt_one] using hrun
  have hhalt : (bodyTM.runFrom c tb).state = none := by rw [hrunTB]; rfl
  obtain ⟨t, htle, hAt⟩ := bodyTM.exists_haltsAt hhalt
  have hrunT : bodyTM.runFrom c t = Turing.wordsCfg w none ws' out := by
    calc
      bodyTM.runFrom c t = bodyTM.runFrom c tb :=
        (bodyTM.runFrom_eq_of_halt c htle hAt.1).symm
      _ = Turing.wordsCfg w none ws' out := hrunTB
  have hlive : ∀ j < t, (bodyTM.runFrom c j).state ≠ none := by
    intro j hj hq
    exact hAt.2 j hj (by simpa [Turing.Cfg.Halted] using hq)
  let φ : Option BodyQ → Option (PartyCtrlState (BodyQ ⊕ Bool)) :=
    fun s => s.elim (some .dispatch) (fun q => some (.body (Sum.inl q)))
  have hstart : c.mapState φ =
      Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀))) ws [] := by
    simp [c, φ, ws, Turing.Cfg.mapState, Turing.wordsCfg]
  refine ⟨t, htle, ?_, ?_⟩
  · intro j hj
    have hrunj : (partyTM bodyTM).runFrom
        (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀))) ws []) j =
        (bodyTM.runFrom c j).mapState φ := by
      rw [← hstart]
      exact partyTM_activation_run_bodyRun bodyTM c j (fun i hi => hlive i (by omega))
    constructor
    · change ((partyTM bodyTM).runFrom
          (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀))) ws []) j).state ≠ none
      rw [hrunj]
      cases hs : (bodyTM.runFrom c j).state with
      | none => exact (hlive j hj hs).elim
      | some q => simp [Turing.Cfg.mapState, φ, hs]
    · intro st hst
      change ((partyTM bodyTM).runFrom
          (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀))) ws []) j).state =
            some st at hst
      rw [hrunj] at hst
      cases hs : (bodyTM.runFrom c j).state with
      | none => exact (hlive j hj hs).elim
      | some q =>
        simp only [Turing.Cfg.mapState, hs, Option.elim_some, Option.some.injEq, φ] at hst
        subst st
        exact ⟨by simp, by simp⟩
  · change (partyTM bodyTM).runFrom
        (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀))) ws []) t =
        Turing.wordsCfg w (some .dispatch) ws' out
    have hrunT' : (partyTM bodyTM).runFrom
        (Turing.wordsCfg w (some (PartyCtrlState.body (Sum.inl bodyTM.q₀))) ws []) t =
        (bodyTM.runFrom c t).mapState φ := by
      rw [← hstart]
      exact partyTM_activation_run_bodyRun bodyTM c t hlive
    rw [hrunT] at hrunT'
    simpa [Turing.Cfg.mapState, φ, Turing.wordsCfg, ws, ws'] using hrunT'

/-- Dispatch a valid tag to the
corresponding send state or halted state, clearing the tag tape. -/
private theorem partyTM_activation_run_dispatch {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w u hFlag : List Bool} {tag : List Bool} {out : List Bool}
    (htag : tag = [] ∨ tag = [false] ∨ tag = [true]) :
    (partyTM bodyTM).step
      (Turing.wordsCfg w (some (PartyCtrlState.dispatch : PartyCtrlState (BodyQ ⊕ Bool)))
        (Fin.append ![u, [], tag, hFlag] (fun _ : Fin K => ([] : List Bool))) out) =
      { (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none))
          (Fin.append ![u, [], [], hFlag] (fun _ : Fin K => ([] : List Bool))) out) with
        state := match tag with
          | [] => none
          | [false] => some PartyCtrlState.sendFalse
          | [true] => some PartyCtrlState.sendTrue
          | _ => none } := by
  have hidx : (⟨2, by omega⟩ : Fin (4 + K)) = Fin.castAdd K (2 : Fin 4) := by
    apply Fin.ext
    rfl
  have hclear (b : Bool) :
      Function.update (Turing.tapeOfList [b]) 0 (none : Option Bool) =
        Turing.tapeOfList ([] : List Bool) := by
    funext z
    cases z with
    | negSucc n => simp [Function.update, Turing.tapeOfList]
    | ofNat n =>
        by_cases hn : n = 0
        · subst n
          simp [Function.update, Turing.tapeOfList]
        · simp [Function.update, Turing.tapeOfList, hn]
  rcases htag with rfl | rfl | rfl
  · simp [partyTM, Turing.MultiTapeTM.step_of_state, Turing.Action.apply, Turing.wordsCfg,
      Turing.Cfg.workTapeSymbols, Turing.Cfg.inputSymbol, Turing.tapeOfList, hidx]
  · simp only [partyTM, hidx, Fin.isValue, Turing.wordsCfg, Option.some.injEq,
      Turing.MultiTapeTM.step_of_state, Turing.Action.apply, Turing.Cfg.inputSymbol,
      one_ne_zero, ↓reduceDIte, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.right_eq_add,
      List.length_eq_zero_iff, tsub_self, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.tapeOfList, Fin.append_left, Matrix.cons_val,
      List.length_cons, List.length_nil, zero_add, Order.lt_one_iff, getElem?_pos,
      List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte, Turing.moveInputPos_zero,
      Option.toList_none, List.append_nil, Nat.succ_eq_add_one, Nat.reduceAdd,
      Turing.Cfg.mk.injEq, and_true, true_and]
    constructor
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j
        · simp [Fin.append_left]
        · simp [Fin.append_left]
        · simpa [Fin.append_left] using hclear false
        · simp [Fin.append_left]
      · have hj : 4 + (j : ℕ) ≠ 2 := by omega
        simp [hj, Fin.append_right]
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j <;> simp
      · have hj : 4 + (j : ℕ) ≠ 2 := by omega
        simp [hj]
  · simp only [partyTM, hidx, Fin.isValue, Turing.wordsCfg, Option.some.injEq,
      Turing.MultiTapeTM.step_of_state, Turing.Action.apply, Turing.Cfg.inputSymbol,
      one_ne_zero, ↓reduceDIte, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.right_eq_add,
      List.length_eq_zero_iff, tsub_self, Turing.MultiTapeTM.tr_ofTr,
      Turing.Cfg.workTapeSymbols, Turing.tapeOfList, Fin.append_left, Matrix.cons_val,
      List.length_cons, List.length_nil, zero_add, Order.lt_one_iff, getElem?_pos,
      List.getElem_cons_zero, ↓reduceIte, Turing.moveInputPos_zero, Option.toList_none,
      List.append_nil, Nat.succ_eq_add_one, Nat.reduceAdd, Turing.Cfg.mk.injEq, and_true,
      true_and]
    constructor
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j
        · simp [Fin.append_left]
        · simp [Fin.append_left]
        · simpa [Fin.append_left] using hclear true
        · simp [Fin.append_left]
      · have hj : 4 + (j : ℕ) ≠ 2 := by omega
        simp [hj, Fin.append_right]
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j <;> simp
      · have hj : 4 + (j : ℕ) ≠ 2 := by omega
        simp [hj]

/-- One activation of the party machine: if the body machine transforms the tapes within `tb`
steps, then from a resume state the party machine reaches, within `tb + 3` steps and without
passing through a halted or a send state, the configuration with the new tapes and the send
state of the sent bit (or the halted state if no bit was sent). -/
theorem partyTM_activation_run {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w u u' out : List Bool} {ev : Option Bool} {tag' hFlag hFlag' : List Bool}
    {tb sb : ℕ}
    (hbody : Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
      (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], hFlag] (fun _ => []))
      (Fin.append ![u', [], tag', hFlag'] (fun _ => []))
      out tb sb)
    (htag : tag' = [] ∨ tag' = [false] ∨ tag' = [true]) :
    ∃ k ≤ tb + 3,
      (∀ j < k,
        ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ => [])) [])).state ≠ none ∧
        ∀ st,
        ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ => [])) [])).state = some st →
          st ≠ .sendFalse ∧ st ≠ .sendTrue) ∧
      (partyTM bodyTM).step^[k]
        (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
          (Fin.append ![u, [], [], hFlag] (fun _ => [])) []) =
        { (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none))
            (Fin.append ![u', [], [], hFlag'] (fun _ => [])) out) with
          state := match tag' with
            | [] => none
            | [false] => some .sendFalse
            | [true] => some .sendTrue
            | _ => none } := by
  let cStart : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w := Turing.wordsCfg w
    (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
    (Fin.append ![u, [], [], hFlag] (fun _ : Fin K => ([] : List Bool))) []
  let cBody : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w := Turing.wordsCfg w
    (some (PartyCtrlState.body (Sum.inl bodyTM.q₀)))
    (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
      [], hFlag] (fun _ : Fin K => ([] : List Bool))) []
  let cDispatch : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w :=
    Turing.wordsCfg w (some (PartyCtrlState.dispatch : PartyCtrlState (BodyQ ⊕ Bool)))
      (Fin.append ![u', [], tag', hFlag'] (fun _ : Fin K => ([] : List Bool))) out
  let r := if ev.isSome then 2 else 1
  let f : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w →
      Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w :=
    fun c => (partyTM bodyTM).step c
  have hrle : r ≤ 2 := by simp [r]; split <;> omega
  have henter : f^[r] cStart = cBody := by
    simpa [r, cStart, cBody, f] using partyTM_activation_run_entry bodyTM
  obtain ⟨t, htle, hbodyMid, hbodyEnd⟩ :=
    partyTM_activation_run_body bodyTM hbody
  have hdispatch : (partyTM bodyTM).step cDispatch =
      { (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none))
          (Fin.append ![u', [], [], hFlag'] (fun _ : Fin K => ([] : List Bool))) out) with
        state := match tag' with
          | [] => none
          | [false] => some PartyCtrlState.sendFalse
          | [true] => some PartyCtrlState.sendTrue
          | _ => none } := by
    rcases htag with ht | ht | ht
    · subst tag'
      simpa [cDispatch] using (partyTM_activation_run_dispatch
        (K := K) (BodyQ := BodyQ) bodyTM (w := w) (u := u') (hFlag := hFlag')
        (tag := []) (out := out) (by simp))
    · subst tag'
      simpa [cDispatch] using (partyTM_activation_run_dispatch
        (K := K) (BodyQ := BodyQ) bodyTM (w := w) (u := u') (hFlag := hFlag')
        (tag := [false]) (out := out) (by simp))
    · subst tag'
      simpa [cDispatch] using (partyTM_activation_run_dispatch
        (K := K) (BodyQ := BodyQ) bodyTM (w := w) (u := u') (hFlag := hFlag')
        (tag := [true]) (out := out) (by simp))
  have hconcat (m : ℕ) : f^[r + m] cStart = f^[m] cBody := by
    calc
      f^[r + m] cStart = f^[m] (f^[r] cStart) := by
        rw [show r + m = m + r by omega, Function.iterate_add_apply]
      _ = f^[m] cBody := congrArg (f^[m]) henter
  have hpre : f^[r + t] cStart = cDispatch := by
    rw [hconcat, hbodyEnd]
  refine ⟨r + t + 1, ?_, ?_⟩
  · omega
  · constructor
    · intro j hj
      by_cases hjr : j < r
      · cases ev with
        | none =>
          have hj0 : j = 0 := by simpa [r] using hjr
          subst j
          simp
        | some b =>
          have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with hj0 | hj1
          · subst j
            simp
          · subst j
            have hs : (f^[1] cStart).state =
                some (PartyCtrlState.body (Sum.inr b)) := by
              simp [f, cStart, partyTM, Turing.MultiTapeTM.step_of_state,
                Turing.Action.apply, Turing.wordsCfg]
            constructor
            · exact fun h => by rw [hs] at h; cases h
            · intro st hst
              rw [hs] at hst
              cases hst
              exact ⟨by simp, by simp⟩
      · have hjr' : r ≤ j := by omega
        by_cases hjrt : j < r + t
        · let m := j - r
          have hjEq : j = r + m := by dsimp [m]; omega
          have hm : m < t := by dsimp [m]; omega
          rw [hjEq, hconcat m]
          exact hbodyMid m hm
        · have hjEq : j = r + t := by omega
          rw [hjEq, hpre]
          constructor
          · simp [cDispatch]
          · intro st hst
            simp only [Turing.wordsCfg_state, Option.some.injEq, cDispatch] at hst
            subst st
            exact ⟨by simp, by simp⟩
    · have hfinal : f^[r + t + 1] cStart = f (cDispatch) := by
        calc
          f^[r + t + 1] cStart = f^[1] (f^[r + t] cStart) := by
            rw [show r + t + 1 = 1 + (r + t) by omega, Function.iterate_add_apply]
          _ = f (cDispatch) := by rw [hpre]; rfl
      rcases htag with ht | ht | ht
      · subst tag'
        simpa [cDispatch, f] using hfinal.trans hdispatch
      · subst tag'
        simpa [cDispatch, f] using hfinal.trans hdispatch
      · subst tag'
        simpa [cDispatch, f] using hfinal.trans hdispatch


/-- Overwriting the state of a universal configuration keeps it well shaped. -/
theorem scfg_wellShaped_setState {M : ℕ} {x : List ℕ} {c : Turing.MultiTapeTM.Universal.SCfg}
    (h : c.WellShaped M x) (st : Option ℕ) :
    ({ c with state := st } : Turing.MultiTapeTM.Universal.SCfg).WellShaped M x := by
  exact ⟨by simpa using h.length_workTapes, by simpa using h.inputPos_le⟩

/-- Supporting recurrence fact: `partyRun` remains fixed after it reaches a handoff state. -/
private lemma partyRun_of_tm_activation_handoff (d : PartyDesc) (x : List ℕ)
    (n : ℕ) (p : PartyState) (h : isHandoffState p.cfg.state = true) :
    partyRun d x n p = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases hs : p.cfg.state with
      | none => simp [partyRun, hs]
      | some q =>
          by_cases hq1 : q = 1
          · subst q
            simp [partyRun, hs]
          · by_cases hq2 : q = 2
            · subst q
              simp [partyRun, hs]
            · have hf : False := by
                simp [isHandoffState, hs, hq1, hq2] at h
              exact hf.elim

/-- Supporting recurrence fact: consecutive `partyRun` lengths compose additively. -/
private lemma partyRun_of_tm_activation_add (d : PartyDesc) (x : List ℕ)
    (j k : ℕ) (p : PartyState) :
    partyRun d x (j + k) p = partyRun d x k (partyRun d x j p) := by
  induction j generalizing p with
  | zero => simp [partyRun]
  | succ j ih =>
      have hsum : (j + 1) + k = (j + k) + 1 := by omega
      rw [hsum]
      cases hs : p.cfg.state with
      | none =>
          have hfix := partyRun_of_tm_activation_handoff d x k p
            (by simp [isHandoffState, hs])
          simp [partyRun, hs, hfix]
      | some q =>
          by_cases hq1 : q = 1
          · have hfix := partyRun_of_tm_activation_handoff d x k p
              (by simp [isHandoffState, hs, hq1])
            simp [partyRun, hs, hq1, hfix]
          · by_cases hq2 : q = 2
            · have hfix := partyRun_of_tm_activation_handoff d x k p
                (by simp [isHandoffState, hs, hq2])
              simp [partyRun, hs, hq2, hfix]
            · simpa [partyRun, hs, hq1, hq2] using
                (ih ⟨(Turing.MultiTapeTM.Universal.step d x p.cfg).1,
                  p.out ++ (Turing.MultiTapeTM.Universal.step d x p.cfg).2.toList,
                  p.used + 1⟩)

/-- Inductively lift the
`partyTM` run to the universal description, preserving the represented configuration and the
well-shapedness of its simulation state at every prefix before handoff. -/
private theorem partyRun_of_tm_activation_iterate {K : ℕ} {BodyQ : Type}
    [Fintype BodyQ] (eQ : (BodyQ ⊕ Bool) ↪ ℕ)
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ) (w : List Bool)
    (ps0 : PartyState)
    (c0 : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w) (k : ℕ)
    (hws : ps0.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit))
    (hcfg : ps0.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps0.out =
      c0.map (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit)
    (hmid : ∀ j < k,
      ((partyTM bodyTM).step^[j] c0).state ≠ none ∧
      ∀ st,
      ((partyTM bodyTM).step^[j] c0).state = some st →
        st ≠ .sendFalse ∧ st ≠ .sendTrue) :
    let d : PartyDesc := Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ)
      Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM)
    (partyRun d (w.map Turing.MultiTapeTM.Universal.eBit) k ps0).used = ps0.used + k ∧
    (partyRun d (w.map Turing.MultiTapeTM.Universal.eBit) k ps0).cfg.WellShaped
      (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ∧
    (partyRun d (w.map Turing.MultiTapeTM.Universal.eBit) k ps0).cfg.toCfg
      (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit)
      (partyRun d (w.map Turing.MultiTapeTM.Universal.eBit) k ps0).out =
      ((partyTM bodyTM).step^[k] c0).map (ePartyCtrl eQ)
        Turing.MultiTapeTM.Universal.eBit := by
  let d : PartyDesc := Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ)
    Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM)
  let x := w.map Turing.MultiTapeTM.Universal.eBit
  have aux : ∀ n (p : PartyState)
      (c : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w),
      p.cfg.WellShaped (4 + K) x →
      p.cfg.toCfg (4 + K) x p.out = c.map (ePartyCtrl eQ)
        Turing.MultiTapeTM.Universal.eBit →
      (∀ j < n, ((partyTM bodyTM).step^[j] c).state ≠ none ∧
        ∀ st, ((partyTM bodyTM).step^[j] c).state = some st →
          st ≠ .sendFalse ∧ st ≠ .sendTrue) →
      (partyRun d x n p).used = p.used + n ∧
      (partyRun d x n p).cfg.WellShaped (4 + K) x ∧
      (partyRun d x n p).cfg.toCfg (4 + K) x (partyRun d x n p).out =
        ((partyTM bodyTM).step^[n] c).map (ePartyCtrl eQ)
          Turing.MultiTapeTM.Universal.eBit := by
    intro n
    induction n with
    | zero =>
        intro p c hp hc hmid
        simp only [partyRun, Nat.add_zero]
        exact ⟨True.intro, hp, hc⟩
    | succ n ih =>
        intro p c hp hc hmid
        have hmid0 := hmid 0 (by omega)
        have hstateMap := congrArg Turing.Cfg.state hc
        have hpstate : p.cfg.state = c.state.map (ePartyCtrl eQ) := hstateMap
        cases hstart : c.state with
        | none => exact False.elim (hmid0.1 hstart)
        | some st =>
            have hnot := hmid0.2 st hstart
            have hpstate' : p.cfg.state = some (ePartyCtrl eQ st) := by
              simpa [hstart] using hpstate
            have hnum : ePartyCtrl eQ st ≠ 1 ∧ ePartyCtrl eQ st ≠ 2 := by
              cases st with
              | sendFalse => exact False.elim (hnot.1 rfl)
              | sendTrue => exact False.elim (hnot.2 rfl)
              | resume ev =>
                  cases ev with
                  | none => constructor <;> simp [ePartyCtrl, ePartyCtrlFun]
                  | some b => cases b <;> constructor <;> simp [ePartyCtrl, ePartyCtrlFun]
              | dispatch => simp [ePartyCtrl, ePartyCtrlFun]
              | body q => constructor <;> simp [ePartyCtrl, ePartyCtrlFun] <;> omega
            let u := Turing.MultiTapeTM.Universal.step d x p.cfg
            let p' : PartyState := ⟨u.1, p.out ++ u.2.toList, p.used + 1⟩
            have hin : (p.cfg.toCfg (4 + K) x p.out).inputSymbol =
                c.inputSymbol.map Turing.MultiTapeTM.Universal.eBit := by
              simpa using congrArg Turing.Cfg.inputSymbol hc
            have hwork : (p.cfg.toCfg (4 + K) x p.out).workTapeSymbols =
                Option.map Turing.MultiTapeTM.Universal.eBit ∘ c.workTapeSymbols := by
              funext i
              simpa using congrArg (fun z : Turing.Cfg (4 + K) ℕ ℕ x =>
                z.workTapeSymbols i) hc
            have hd : ∀ q, (p.cfg.toCfg (4 + K) x p.out).state = some q →
                d.Holds ((partyTM bodyTM).map (ePartyCtrl eQ)
                  Turing.MultiTapeTM.Universal.eBit) q
                  (p.cfg.toCfg (4 + K) x p.out).inputSymbol
                  (p.cfg.toCfg (4 + K) x p.out).workTapeSymbols := by
              intro q hq
              have hq' : q = ePartyCtrl eQ st :=
                Option.some.inj (hq.symm.trans hpstate')
              subst q
              rw [hin, hwork]
              exact Turing.MultiTapeTM.Universal.holds_desc (ePartyCtrl eQ)
                Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM) st
                c.inputSymbol c.workTapeSymbols
            have hstep := Turing.MultiTapeTM.Universal.toCfg_step
              (x := x) (s := p.cfg) (out := p.out) hp hd
            have hcfg' : p'.cfg.toCfg (4 + K) x p'.out =
                ((partyTM bodyTM).step c).map (ePartyCtrl eQ)
                  Turing.MultiTapeTM.Universal.eBit := by
              rw [hc, Turing.MultiTapeTM.step_map] at hstep
              simpa [p', u] using hstep.1
            have hws' : p'.cfg.WellShaped (4 + K) x := by
              exact hstep.2
            have hmid' : ∀ j < n,
                ((partyTM bodyTM).step^[j] ((partyTM bodyTM).step c)).state ≠ none ∧
                ∀ st, ((partyTM bodyTM).step^[j] ((partyTM bodyTM).step c)).state = some st →
                  st ≠ .sendFalse ∧ st ≠ .sendTrue := by
              intro j hj
              have h := hmid (j + 1) (by omega)
              have hiteratej : (partyTM bodyTM).step^[j + 1] c =
                  (partyTM bodyTM).step^[j] ((partyTM bodyTM).step c) := by
                rw [Function.iterate_succ_apply]
              rw [hiteratej] at h
              exact h
            obtain ⟨hused', hws'', hcfg''⟩ := ih p' ((partyTM bodyTM).step c)
              hws' hcfg' hmid'
            have hrun : partyRun d x (n + 1) p = partyRun d x n p' := by
              simp [partyRun, hpstate', hnum.1, hnum.2, p', u]
            have hiterate : (partyTM bodyTM).step^[n + 1] c =
                (partyTM bodyTM).step^[n] ((partyTM bodyTM).step c) := by
              rw [Function.iterate_succ_apply]
            have hp'used : p'.used = p.used + 1 := rfl
            rw [hp'used] at hused'
            rw [hrun, Nat.add_succ, hiterate]
            refine ⟨by omega, hws'', hcfg''⟩
  exact aux k ps0 c0 hws hcfg hmid

/-- One activation of the universal description of the party machine simulates one activation
of the party machine: if the party state represents a configuration of the party machine and the
machine runs `k` steps from the resume state to a handoff state, then the activation of the
description takes exactly `k` steps, represents the final configuration, and reports the
corresponding action. -/
theorem partyRun_of_tm_activation {K : ℕ} {BodyQ : Type} [Fintype BodyQ]
    (eQ : (BodyQ ⊕ Bool) ↪ ℕ) (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    (w : List Bool) (t : ℕ) (ps : PartyState) (ev : Option Bool)
    (q_prev : Option (PartyCtrlState (BodyQ ⊕ Bool))) (ws ws' : Fin (4 + K) → List Bool)
    (prevOut out : List Bool) (st_end : Option (PartyCtrlState (BodyQ ⊕ Bool))) (k : ℕ)
    (hws : ps.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit))
    (hcfg : ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out =
      (Turing.wordsCfg w q_prev ws prevOut).map (ePartyCtrl eQ)
        Turing.MultiTapeTM.Universal.eBit)
    (hk_le : ps.used + k ≤ t)
    (hmid : ∀ j < k,
      ((partyTM bodyTM).step^[j]
        (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev)) ws
          prevOut)).state ≠ none ∧
      ∀ st,
      ((partyTM bodyTM).step^[j]
        (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev)) ws
          prevOut)).state = some st →
        st ≠ .sendFalse ∧ st ≠ .sendTrue)
    (hend : (partyTM bodyTM).step^[k]
        (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev)) ws prevOut) =
      { Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none)) ws'
          (prevOut ++ out) with state := st_end })
    (hst : st_end = none ∨ st_end = some .sendFalse ∨ st_end = some .sendTrue) :
    let d : PartyDesc := Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ)
      Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM)
    let (ps', act) := (d.toPartyStep (w.map Turing.MultiTapeTM.Universal.eBit) t).step ps ev
    ps'.used = ps.used + k ∧
    ps'.out = (prevOut ++ out).map Turing.MultiTapeTM.Universal.eBit ∧
    ps'.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ∧
    ps'.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps'.out =
      ({ Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none)) ws'
          (prevOut ++ out) with state := st_end }).map (ePartyCtrl eQ)
        Turing.MultiTapeTM.Universal.eBit ∧
    (act = match st_end with
      | none => .halt (prevOut ++ out)
      | some .sendFalse => .send false
      | some .sendTrue => .send true
      | _ => .stuck) := by
  let d : PartyDesc := Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ)
    Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM)
  let ps0 : PartyState := { ps with cfg := { ps.cfg with
    state := some (resumeState ev) } }
  let c₀ : Turing.Cfg (4 + K) Bool (PartyCtrlState (BodyQ ⊕ Bool)) w :=
    Turing.wordsCfg w (some (.resume ev)) ws prevOut
  have hresume : resumeState ev = ePartyCtrl eQ (.resume ev) := by
    cases ev with
    | none => rfl
    | some b => cases b <;> rfl
  have hws0 : ps0.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) := by
    exact ⟨hws.length_workTapes, hws.inputPos_le⟩
  have hcfg0 : ps0.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps0.out =
      c₀.map (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit := by
    calc
      ps0.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps0.out =
          { ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out with
            state := some (resumeState ev) } := rfl
      _ = { (Turing.wordsCfg w q_prev ws prevOut).map (ePartyCtrl eQ)
          Turing.MultiTapeTM.Universal.eBit with state := some (resumeState ev) } := by
            rw [hcfg]
      _ = c₀.map (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit := by
            apply Turing.Cfg.ext
            · change some (resumeState ev) = some (ePartyCtrl eQ (.resume ev))
              exact congrArg some hresume
            · rfl
            · rfl
            · rfl
            · rfl
  have hrun := partyRun_of_tm_activation_iterate eQ bodyTM w ps0 c₀ k
    hws0 hcfg0 hmid
  let run : PartyState := partyRun d (w.map Turing.MultiTapeTM.Universal.eBit) k ps0
  have hrun_used : run.used = ps.used + k := by
    simpa [run, ps0] using hrun.1
  have hrun_ws : run.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) := by
    exact hrun.2.1
  have hrun_cfg : run.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) run.out =
      ((partyTM bodyTM).step^[k] c₀).map (ePartyCtrl eQ)
          Turing.MultiTapeTM.Universal.eBit := hrun.2.2
  have hrun_end : run.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) run.out =
      ({ Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none)) ws'
          (prevOut ++ out) with state := st_end }).map (ePartyCtrl eQ)
        Turing.MultiTapeTM.Universal.eBit := by
    simpa only [c₀, hend] using hrun_cfg
  have hrun_out : run.out = (prevOut ++ out).map Turing.MultiTapeTM.Universal.eBit := by
    have hout' := congrArg Turing.Cfg.output hrun_end
    change run.out = (prevOut ++ out).map Turing.MultiTapeTM.Universal.eBit at hout'
    exact hout'
  have hrun_state : run.cfg.state = st_end.map (ePartyCtrl eQ) := by
    have hs := congrArg Turing.Cfg.state hrun_end
    simpa [Turing.Cfg.map, Turing.MultiTapeTM.Universal.SCfg.toCfg] using hs
  have hh : isHandoffState run.cfg.state = true := by
    rw [hrun_state]
    rcases hst with h | h | h
    · simp [h, isHandoffState]
    · subst st_end
      simp [isHandoffState, ePartyCtrl, ePartyCtrlFun]
    · subst st_end
      simp [isHandoffState, ePartyCtrl, ePartyCtrlFun]
  have hk_budget : k ≤ t - ps.used := by omega
  have hsplit : t - ps.used = k + (t - ps.used - k) := by omega
  have hfull : partyRun d (w.map Turing.MultiTapeTM.Universal.eBit) (t - ps.used) ps0 = run := by
    rw [hsplit, partyRun_of_tm_activation_add]
    simp only [run]
    exact partyRun_of_tm_activation_handoff d (w.map Turing.MultiTapeTM.Universal.eBit)
      (t - ps.used - k) run hh
  have hdecode : run.out.map (· != 0) = prevOut ++ out := by
    rw [hrun_out]
    rw [List.map_map]
    change List.map (fun b : Bool =>
      (Turing.MultiTapeTM.Universal.eBit b != 0)) (prevOut ++ out) = prevOut ++ out
    have hfun : (fun b : Bool => (Turing.MultiTapeTM.Universal.eBit b != 0)) = id := by
      funext b
      cases b <;> rfl
    rw [hfun, List.map_id]
  dsimp only [d, PartyDesc.toPartyStep, PartyStep.step, ps0]
  rw [hfull]
  rcases hst with hnone | hfalse | htrue
  · subst st_end
    have hrunstate_none : run.cfg.state = none := by simp [hrun_state]
    rw [hrunstate_none]
    refine ⟨hrun_used, hrun_out, hrun_ws, hrun_end, ?_⟩
    simp [hdecode]
  · subst st_end
    have hrunstate_false : run.cfg.state = some 1 := by
      simp [hrun_state, ePartyCtrl, ePartyCtrlFun]
    rw [hrunstate_false]
    exact ⟨hrun_used, hrun_out, hrun_ws, hrun_end, rfl⟩
  · subst st_end
    have hrunstate_true : run.cfg.state = some 2 := by
      simp [hrun_state, ePartyCtrl, ePartyCtrlFun]
    rw [hrunstate_true]
    exact ⟨hrun_used, hrun_out, hrun_ws, hrun_end, rfl⟩

/-- Prepending output to a configuration commutes with a machine step. -/
private lemma exists_partyDesc_realizing_inO_step_output {k : ℕ} {Symbol State : Type}
    (tm : Turing.MultiTapeTM k Symbol State) {input : List Symbol}
    (c : Turing.Cfg k Symbol State input) (pre : List Symbol) :
    tm.step { c with output := pre ++ c.output } =
      { tm.step c with output := pre ++ (tm.step c).output } := by
  obtain hs | ⟨q, hs⟩ : c.state = none ∨ ∃ q, c.state = some q := by
    cases c.state <;> simp
  · have h2 : ({ c with output := pre ++ c.output } : Turing.Cfg k Symbol State input).state =
      none := hs
    rw [Turing.MultiTapeTM.step_of_halt (cfg := { c with output := pre ++ c.output }) h2,
      Turing.MultiTapeTM.step_of_halt (cfg := c) hs]
  · have h2 : ({ c with output := pre ++ c.output } : Turing.Cfg k Symbol State input).state =
      some q := hs
    rw [Turing.MultiTapeTM.step_of_state (cfg := { c with output := pre ++ c.output }) h2,
      Turing.MultiTapeTM.step_of_state (cfg := c) hs]
    refine Turing.Cfg.ext rfl rfl rfl rfl ?_
    simp only [Turing.Action.apply, List.append_assoc, List.append_cancel_left_eq]
    rfl

/-- The final state of an activation of the party machine, from the tag tape. -/
private def exists_partyDesc_realizing_inO_endState {Q : Type} :
    List Bool → Option (PartyCtrlState Q)
  | [] => none
  | [false] => some .sendFalse
  | [true] => some .sendTrue
  | _ => none

/-- The action reported by an activation of the party machine, from the tag tape. -/
private def exists_partyDesc_realizing_inO_endAct (out : List Bool) : List Bool → PartyAct
  | [] => .halt out
  | [false] => .send false
  | [true] => .send true
  | _ => .halt out

/-- Prepending output to a configuration commutes with iterated machine steps. -/
private lemma exists_partyDesc_realizing_inO_iterate_output {k : ℕ} {Symbol State : Type}
    (tm : Turing.MultiTapeTM k Symbol State) {input : List Symbol}
    (pre : List Symbol) (j : ℕ) (c : Turing.Cfg k Symbol State input) :
    tm.step^[j] { c with output := pre ++ c.output } =
      { tm.step^[j] c with output := pre ++ (tm.step^[j] c).output } := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      exists_partyDesc_realizing_inO_step_output, ih]

/-- The activation run of the party machine also holds from a configuration that already carries
the output `prevOut`. -/
private lemma exists_partyDesc_realizing_inO_activation_run_prev {K : ℕ} {BodyQ : Type}
    (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    {w u u' out : List Bool} {ev : Option Bool} {tag' hFlag hFlag' : List Bool}
    {tb sb : ℕ} (prevOut : List Bool)
    (hbody : Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
      (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], hFlag] (fun _ => []))
      (Fin.append ![u', [], tag', hFlag'] (fun _ => []))
      out tb sb)
    (htag : tag' = [] ∨ tag' = [false] ∨ tag' = [true]) :
    ∃ k ≤ tb + 3,
      (∀ j < k,
        ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ => [])) prevOut)).state ≠ none ∧
        ∀ st,
        ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ => [])) prevOut)).state = some st →
          st ≠ .sendFalse ∧ st ≠ .sendTrue) ∧
      (partyTM bodyTM).step^[k]
        (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
          (Fin.append ![u, [], [], hFlag] (fun _ => [])) prevOut) =
        { (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none))
            (Fin.append ![u', [], [], hFlag'] (fun _ => [])) (prevOut ++ out)) with
          state := exists_partyDesc_realizing_inO_endState tag' } := by
  obtain ⟨k, hk, hmid, hend⟩ := partyTM_activation_run bodyTM hbody htag
  have hend' : (partyTM bodyTM).step^[k]
      (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
        (Fin.append ![u, [], [], hFlag] (fun _ => [])) []) =
      { (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) none))
            (Fin.append ![u', [], [], hFlag'] (fun _ => [])) out) with
          state := exists_partyDesc_realizing_inO_endState tag' } := by
    rcases htag with rfl | rfl | rfl <;> exact hend
  have hrel : ∀ j, (partyTM bodyTM).step^[j]
      (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
        (Fin.append ![u, [], [], hFlag] (fun _ => [])) prevOut) =
      { (partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ => [])) []) with
        output := prevOut ++ ((partyTM bodyTM).step^[j]
          (Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ => [])) [])).output } := by
    intro j
    have e : Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
        (Fin.append ![u, [], [], hFlag] (fun _ : Fin K => ([] : List Bool))) prevOut =
        { Turing.wordsCfg w (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
          (Fin.append ![u, [], [], hFlag] (fun _ : Fin K => ([] : List Bool))) [] with
          output := prevOut ++ (Turing.wordsCfg w
            (some (PartyCtrlState.resume (Q := BodyQ ⊕ Bool) ev))
            (Fin.append ![u, [], [], hFlag] (fun _ : Fin K => ([] : List Bool))) []).output } :=
      by simp only [Turing.wordsCfg, List.append_nil]
    rw [e]
    exact exists_partyDesc_realizing_inO_iterate_output (partyTM bodyTM) prevOut j _
  refine ⟨k, hk, ?_, ?_⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := hmid j hj
    rw [hrel j]
    exact ⟨h1, h2⟩
  · rw [hrel k, hend']
    rfl

/-- The activation of the universal description of the party machine, from a configuration
carrying the output `prevOut`: one activation of the body machine gives one activation of the
description, with the cost bound `tb + 3`, the new configuration, and the reported action. -/
private lemma exists_partyDesc_realizing_inO_activation {K : ℕ} {BodyQ : Type} [Fintype BodyQ]
    (eQ : (BodyQ ⊕ Bool) ↪ ℕ) (bodyTM : Turing.MultiTapeTM (4 + K) Bool BodyQ)
    (w : List Bool) (t : ℕ) (ps : PartyState) (ev : Option Bool)
    (q_prev : Option (PartyCtrlState (BodyQ ⊕ Bool)))
    {u u' out : List Bool} {tag' hFlag hFlag' : List Bool} {tb sb : ℕ} (prevOut : List Bool)
    (hws : ps.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit))
    (hcfg : ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out =
      (Turing.wordsCfg w q_prev (Fin.append ![u, [], [], hFlag] (fun _ => [])) prevOut).map
        (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit)
    (hbudget : ps.used + (tb + 3) ≤ t)
    (hbody : Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
      (Fin.append ![u, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
        [], hFlag] (fun _ => []))
      (Fin.append ![u', [], tag', hFlag'] (fun _ => []))
      out tb sb)
    (htag : tag' = [] ∨ tag' = [false] ∨ tag' = [true]) :
    ∃ (ps' : PartyState) (act : PartyAct),
      (PartyDesc.toPartyStep (Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ)
        Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM))
        (w.map Turing.MultiTapeTM.Universal.eBit) t).step ps ev = (ps', act) ∧
      ps'.used ≤ ps.used + (tb + 3) ∧
      ps'.out = (prevOut ++ out).map Turing.MultiTapeTM.Universal.eBit ∧
      ps'.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ∧
      ps'.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps'.out =
        (Turing.wordsCfg w (exists_partyDesc_realizing_inO_endState tag')
          (Fin.append ![u', [], [], hFlag'] (fun _ => [])) (prevOut ++ out)).map
          (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit ∧
      act = exists_partyDesc_realizing_inO_endAct (prevOut ++ out) tag' := by
  obtain ⟨k, hk, hmid, hend⟩ :=
    exists_partyDesc_realizing_inO_activation_run_prev bodyTM prevOut hbody htag
  have hst : (exists_partyDesc_realizing_inO_endState tag' :
      Option (PartyCtrlState (BodyQ ⊕ Bool))) = none ∨
      (exists_partyDesc_realizing_inO_endState tag' :
      Option (PartyCtrlState (BodyQ ⊕ Bool))) = some .sendFalse ∨
      (exists_partyDesc_realizing_inO_endState tag' :
      Option (PartyCtrlState (BodyQ ⊕ Bool))) = some .sendTrue := by
    rcases htag with rfl | rfl | rfl <;> simp [exists_partyDesc_realizing_inO_endState]
  have h := partyRun_of_tm_activation eQ bodyTM w t ps ev q_prev
    (Fin.append ![u, [], [], hFlag] (fun _ => []))
    (Fin.append ![u', [], [], hFlag'] (fun _ => [])) prevOut out
    (exists_partyDesc_realizing_inO_endState tag') k hws hcfg (by omega) hmid hend hst
  rcases hq : (PartyDesc.toPartyStep (Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ)
      Turing.MultiTapeTM.Universal.eBit (partyTM bodyTM))
      (w.map Turing.MultiTapeTM.Universal.eBit) t).step ps ev with
    ⟨ps', act⟩
  simp only [hq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨ps', act, rfl, by omega, h2, h3, h4, ?_⟩
  rw [h5]
  rcases htag with rfl | rfl | rfl <;> rfl

/-- The tape words with four named tapes and `K` empty ones are all empty if the four are. -/
private lemma exists_partyDesc_realizing_inO_append_nil (K : ℕ) :
    (Fin.append ![([] : List Bool), [], [], []] (fun _ : Fin K => ([] : List Bool))) =
      fun _ => [] := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [Fin.append_left]
  · simp [Fin.append_right]

/-- The tag tape of the body machine after an activation with the action `a`. -/
private def exists_partyDesc_realizing_inO_tag : PartyAct → List Bool
  | .send b => [b]
  | _ => []

/-- The halted-flag tape of the body machine after an activation with the action `a`. -/
private def exists_partyDesc_realizing_inO_flag : PartyAct → List Bool
  | .halt _ => [true]
  | _ => []

/-- The output of the body machine after an activation with the action `a`. -/
private def exists_partyDesc_realizing_inO_outp : PartyAct → List Bool
  | .halt out => out
  | _ => []

/-- The simulation relation between abstract states of a party with halts absorbed and the
states of the universal description of its party machine. -/
private def exists_partyDesc_realizing_inO_R {σ : Type} (encS : σ ↪ List Bool)
    (I : List Bool → σ) (K : ℕ) {BodyQ : Type} (eQ : (BodyQ ⊕ Bool) ↪ ℕ) (w : List Bool) :
    σ ⊕ List Bool → PartyState → Prop
  | .inl s₀, ps =>
      ps.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ∧ ps.out = [] ∧
      ∃ q_prev : Option (PartyCtrlState (BodyQ ⊕ Bool)),
        (s₀ = I w ∧
          ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out =
            (Turing.wordsCfg w q_prev
              (Fin.append ![([] : List Bool), [], [], []] (fun _ : Fin K => ([] : List Bool)))
              []).map (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit) ∨
        (ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out =
            (Turing.wordsCfg w q_prev
              (Fin.append ![true :: delimit (encS s₀), [], [], []]
                (fun _ : Fin K => ([] : List Bool))) []).map
              (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit)
  | .inr out, ps =>
      ps.cfg.WellShaped (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ∧
      ps.out = out.map Turing.MultiTapeTM.Universal.eBit ∧
      ∃ (q_prev : Option (PartyCtrlState (BodyQ ⊕ Bool))) (u : List Bool),
        ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out =
          (Turing.wordsCfg w q_prev
            (Fin.append ![u, [], [], [true]] (fun _ : Fin K => ([] : List Bool))) out).map
            (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit

/-- The compiler for parties with explicit resource bounds: a party whose initial state and
step function are computable within `O(TI)`, `O(SI)` and `O(TF)`, `O(SF)` and which never gets
stuck is realized, with halts absorbed, by one universal description with activation cost
`C * (TI w + SI w + TF + SF + |w| + |encS s₀| + 1)` before the halt and `15` afterwards. -/
theorem exists_partyDesc_realizing_inO {σ : Type} {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {I : List Bool → σ}
    {TI SI : List Bool → ℕ}
    {TF SF : List Bool × (σ × Option Bool) → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encS
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encS encPartyAct) TF SF)
    (hI : Turing.MultiTapeTM.ComputableInOWithOutput I Turing.MultiTapeTM.encBits encS TI SI)
    (hns : ∀ w s ev, (F (w, (s, ev))).2 ≠ .stuck) :
    ∃ (d : PartyDesc) (C : ℕ), ∀ w : List Bool,
      (PartyStep.absorbHalt ⟨I w, fun s ev => F (w, (s, ev))⟩).RealizedBy
        d (w.map Turing.MultiTapeTM.Universal.eBit)
        (fun s ev => match s with
          | .inl s₀ => C * (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
              w.length + (encS s₀).length + 1)
          | .inr _ => 15) := by
  obtain ⟨K, BodyQ, hBodyQ, bodyTM, C₀, hpost, hfirst, hnext⟩ := exists_partyBodyTM hI hF hns
  let :Fintype BodyQ := hBodyQ
  let eQ : (BodyQ ⊕ Bool) ↪ ℕ :=
    (Fintype.equivFin (BodyQ ⊕ Bool)).toEmbedding.trans Fin.valEmbedding
  refine ⟨Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit
    (partyTM bodyTM), C₀ + 3, fun w => ?_⟩
  refine ⟨exists_partyDesc_realizing_inO_R encS I K eQ w, ?_, ?_⟩
  · have h := Turing.MultiTapeTM.Universal.toCfg_init (k := 4 + K)
      (d := Turing.MultiTapeTM.Universal.desc (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit
        (partyTM bodyTM)) (x := w.map Turing.MultiTapeTM.Universal.eBit) rfl
    refine ⟨h.2, rfl, some (PartyCtrlState.resume none), Or.inl ⟨rfl, ?_⟩⟩
    change (Turing.MultiTapeTM.Universal.init _).toCfg (4 + K) _ [] = _
    rw [h.1, exists_partyDesc_realizing_inO_append_nil, ← Turing.Cfg.init_eq_wordsCfg,
      Turing.Cfg.map_init]
    rfl
  · intro t s ps ev hR hbudget
    cases s with
    | inr out =>
      obtain ⟨hws, _, q_prev, u, hcfg⟩ := hR
      obtain ⟨tb, htb, sp, hbody⟩ := hpost w u ev
      have hb : ps.used + 15 ≤ t := hbudget
      obtain ⟨ps', act, hq, hused, hout', hws', hcfg', hact⟩ :=
        exists_partyDesc_realizing_inO_activation eQ bodyTM w t ps ev q_prev out hws hcfg
          (by omega) hbody (Or.inl rfl)
      simp only [PartyStep.absorbHalt, hq]
      simp only [exists_partyDesc_realizing_inO_endState, exists_partyDesc_realizing_inO_endAct,
        List.append_nil] at hcfg' hact hout'
      refine ⟨hact, by omega, hws', hout', none, u, hcfg'⟩
    | inl s₀ =>
      obtain ⟨hws, _, q_prev, hdisj⟩ := hR
      rcases hFeq : F (w, (s₀, ev)) with ⟨s', act⟩
      have hne : act ≠ .stuck := by
        have := hns w s₀ ev
        rw [hFeq] at this
        exact this
      have hb : ps.used + (C₀ + 3) * (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
          w.length + (encS s₀).length + 1) ≤ t := hbudget
      obtain ⟨u0, tb, sp, q_prev', hle, hcfg, hbody⟩ : ∃ (u0 : List Bool) (tb sp : ℕ)
          (q : Option (PartyCtrlState (BodyQ ⊕ Bool))),
          tb ≤ C₀ * (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) + w.length +
            (encS s₀).length + 1) ∧
          ps.cfg.toCfg (4 + K) (w.map Turing.MultiTapeTM.Universal.eBit) ps.out =
            (Turing.wordsCfg w q (Fin.append ![u0, [], [], []]
              (fun _ : Fin K => ([] : List Bool))) []).map
              (ePartyCtrl eQ) Turing.MultiTapeTM.Universal.eBit ∧
          Turing.MultiTapeTM.TransformsWordsAt bodyTM w 1 1
            (Fin.append ![u0, Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev,
              [], []] (fun _ => []))
            (Fin.append ![true :: Cslib.Encoding.delimit (encS s'),
              [], exists_partyDesc_realizing_inO_tag act,
              exists_partyDesc_realizing_inO_flag act] (fun _ => []))
            (exists_partyDesc_realizing_inO_outp act) tb sp := by
        rcases hdisj with ⟨rfl, hc⟩ | hc
        · have h1 := hfirst w ev
          rw [hFeq] at h1
          obtain ⟨tb, htb, sp, hbd⟩ := h1
          cases act <;>
            exact ⟨[], tb, sp, q_prev, htb.trans (Nat.mul_le_mul_left _ (by omega)), hc, hbd⟩
        · have h1 := hnext w s₀ ev
          rw [hFeq] at h1
          obtain ⟨tb, htb, sp, hbd⟩ := h1
          cases act <;>
            exact ⟨_, tb, sp, q_prev, htb.trans (Nat.mul_le_mul_left _ (by omega)), hc, hbd⟩
      have hcost : tb + 3 ≤ (C₀ + 3) * (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
          w.length + (encS s₀).length + 1) := by
        have h1 : 1 ≤ TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
          w.length + (encS s₀).length + 1 := by omega
        generalize (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
          w.length + (encS s₀).length + 1) = N at hle h1 ⊢
        nlinarith
      have htag : exists_partyDesc_realizing_inO_tag act = [] ∨
          exists_partyDesc_realizing_inO_tag act = [false] ∨
          exists_partyDesc_realizing_inO_tag act = [true] := by
        cases act with
        | send b => cases b <;> simp [exists_partyDesc_realizing_inO_tag]
        | halt o => simp [exists_partyDesc_realizing_inO_tag]
        | stuck => simp [exists_partyDesc_realizing_inO_tag]
      obtain ⟨ps', actM, hq, hused, hout', hws', hcfg', hact⟩ :=
        exists_partyDesc_realizing_inO_activation eQ bodyTM w t ps ev q_prev' [] hws hcfg
          (by omega) hbody htag
      have hu : ps'.used ≤ ps.used + (C₀ + 3) * (TI w + SI w + TF (w, (s₀, ev)) +
          SF (w, (s₀, ev)) + w.length + (encS s₀).length + 1) := by omega
      simp only [PartyStep.absorbHalt, hFeq, hq]
      cases act with
      | send b =>
        cases b <;>
        · simp only [exists_partyDesc_realizing_inO_tag, exists_partyDesc_realizing_inO_outp,
            exists_partyDesc_realizing_inO_endState, exists_partyDesc_realizing_inO_endAct,
            List.nil_append, List.map_nil] at hcfg' hact hout'
          exact ⟨hact, hu, hws', hout', _, Or.inr hcfg'⟩
      | halt o =>
        simp only [exists_partyDesc_realizing_inO_tag, exists_partyDesc_realizing_inO_outp,
          exists_partyDesc_realizing_inO_flag,
          exists_partyDesc_realizing_inO_endState, exists_partyDesc_realizing_inO_endAct,
          List.nil_append] at hcfg' hact hout'
        exact ⟨hact, hu, hws', hout', none, true :: delimit (encS s'), hcfg'⟩
      | stuck => exact absurd rfl hne

/-- The compiler for polynomial-time parties: a party whose initial state and step function are
polynomial-time computable and which never gets stuck is realized, with halts absorbed, by one
universal description with activation cost polynomial in `|w| + |encS s₀|` before the halt and
`15` afterwards. -/
theorem exists_partyDesc_realizing {σ : Type} {encS : σ ↪ List Bool}
    {F : List Bool × (σ × Option Bool) → σ × PartyAct}
    {I : List Bool → σ}
    (hF : Turing.MultiTapeTM.ComputableInPolyTime F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encS
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encS encPartyAct))
    (hI : Turing.MultiTapeTM.ComputableInPolyTime I Turing.MultiTapeTM.encBits encS)
    (hns : ∀ w s ev, (F (w, (s, ev))).2 ≠ .stuck) :
    ∃ (d : PartyDesc) (q : Polynomial ℕ), ∀ w : List Bool,
      (PartyStep.absorbHalt ⟨I w, fun s ev => F (w, (s, ev))⟩).RealizedBy
        d (w.map Turing.MultiTapeTM.Universal.eBit)
        (fun s _ => match s with
          | .inl s₀ => q.eval (w.length + (encS s₀).length)
          | .inr _ => 15) := by
  obtain ⟨TI, SI, hTI, hSI, hI⟩ := hI.exists_computableInO
  obtain ⟨TF, SF, hTF, hSF, hF⟩ := hF.exists_computableInO
  obtain ⟨d, C, hreal⟩ := exists_partyDesc_realizing_inO hF hI hns
  have hTI' : PolyBounded (fun w : List Bool => w.length) TI := by
    simpa only [encBits_apply] using hTI
  have hSI' : PolyBounded (fun w : List Bool => w.length) SI := by
    simpa only [encBits_apply] using hSI
  obtain ⟨cI, dI, hTIbound⟩ := PolyBounded.exists_le hTI'
  obtain ⟨cS, dS, hSIbound⟩ := PolyBounded.exists_le hSI'
  obtain ⟨cF, dF, hTFbound⟩ := PolyBounded.exists_le hTF
  obtain ⟨cG, dG, hSFbound⟩ := PolyBounded.exists_le hSF
  have hInputLen : ∀ w s ev,
      ((encProd encBits (encProd encS (encOption encBool)))
        (w, (s, ev))).length + 1 ≤ 5 * (w.length + (encS s).length + 1) := by
    intro w s ev
    cases ev with
    | none =>
        simp only [length_encProd, encBits_apply, encOption_none, List.length_nil]
        omega
    | some b =>
        simp only [length_encProd, encBits_apply, encOption_some, List.length_cons,
          List.length_nil, encBool_apply]
        omega
  let α : Type := List Bool × ((σ ⊕ List Bool) × Option Bool)
  let N : α → ℕ := fun a => match a.2.1 with
    | .inl s => a.1.length + (encS s).length
    | .inr _ => 0
  let iT : α → ℕ := fun a => match a.2.1 with
    | .inl _ => TI a.1
    | .inr _ => 0
  let iS : α → ℕ := fun a => match a.2.1 with
    | .inl _ => SI a.1
    | .inr _ => 0
  let fT : α → ℕ := fun a => match a.2.1 with
    | .inl s => TF (a.1, (s, a.2.2))
    | .inr _ => 0
  let fS : α → ℕ := fun a => match a.2.1 with
    | .inl s => SF (a.1, (s, a.2.2))
    | .inr _ => 0
  let one : α → ℕ := fun a => match a.2.1 with
    | .inl _ => 1
    | .inr _ => 0
  let core : α → ℕ := ((((iT + iS) + fT) + fS) + N) + one
  have hTIterm : PolyBounded N iT := by
    refine PolyBounded.of_forall_le cI dI ?_
    intro a
    cases hs : a.2.1 with
    | inl s =>
        have hn : a.1.length + 1 ≤ N a + 1 := by simp [N, hs]
        calc
          iT a = TI a.1 := by simp [iT, hs]
          _ ≤ cI * (a.1.length + 1) ^ dI := hTIbound a.1
          _ ≤ cI * (N a + 1) ^ dI :=
            Nat.mul_le_mul_left cI (Nat.pow_le_pow_left hn dI)
    | inr _ => simp [iT, N, hs]
  have hSIterm : PolyBounded N iS := by
    refine PolyBounded.of_forall_le cS dS ?_
    intro a
    cases hs : a.2.1 with
    | inl s =>
        have hn : a.1.length + 1 ≤ N a + 1 := by simp [N, hs]
        calc
          iS a = SI a.1 := by simp [iS, hs]
          _ ≤ cS * (a.1.length + 1) ^ dS := hSIbound a.1
          _ ≤ cS * (N a + 1) ^ dS :=
            Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hn dS)
    | inr _ => simp [iS, N, hs]
  have hTFterm : PolyBounded N fT := by
    refine PolyBounded.of_forall_le (cF * 5 ^ dF) dF ?_
    intro a
    cases hs : a.2.1 with
    | inl s =>
        have hlen := hInputLen a.1 s a.2.2
        calc
          fT a = TF (a.1, (s, a.2.2)) := by simp [fT, hs]
          _ ≤ cF * (((encProd encBits (encProd encS (encOption encBool)))
                (a.1, (s, a.2.2))).length + 1) ^ dF := hTFbound _
          _ ≤ cF * (5 * (a.1.length + (encS s).length + 1)) ^ dF :=
            Nat.mul_le_mul_left cF (Nat.pow_le_pow_left hlen dF)
          _ = (cF * 5 ^ dF) * (N a + 1) ^ dF := by
            simp [N, hs, Nat.mul_pow, Nat.mul_assoc]
    | inr _ => simp [fT, N, hs]
  have hSFterm : PolyBounded N fS := by
    refine PolyBounded.of_forall_le (cG * 5 ^ dG) dG ?_
    intro a
    cases hs : a.2.1 with
    | inl s =>
        have hlen := hInputLen a.1 s a.2.2
        calc
          fS a = SF (a.1, (s, a.2.2)) := by simp [fS, hs]
          _ ≤ cG * (((encProd encBits (encProd encS (encOption encBool)))
                (a.1, (s, a.2.2))).length + 1) ^ dG := hSFbound _
          _ ≤ cG * (5 * (a.1.length + (encS s).length + 1)) ^ dG :=
            Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hlen dG)
          _ = (cG * 5 ^ dG) * (N a + 1) ^ dG := by
            simp [N, hs, Nat.mul_pow, Nat.mul_assoc]
    | inr _ => simp [fS, N, hs]
  have hOne : PolyBounded N one := by
    apply (PolyBounded.const 1).mono
    intro a
    cases hs : a.2.1 <;> simp [one, hs]
  have hCore : PolyBounded N core := by
    dsimp only [core]
    exact (((((hTIterm.add hSIterm).add hTFterm).add hSFterm).add
      (PolyBounded.self (size := N))).add hOne)
  obtain ⟨c, e, hcost⟩ := PolyBounded.exists_le ((PolyBounded.const C).mul hCore)
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ e
  have hqeval (n : ℕ) : q.eval n = c * (n + 1) ^ e := by
    simp [q]
  refine ⟨d, q, ?_⟩
  intro w
  let costO : (σ ⊕ List Bool) → Option Bool → ℕ := fun s ev => match s with
    | .inl s₀ => C * (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
        w.length + (encS s₀).length + 1)
    | .inr _ => 15
  let costTarget : (σ ⊕ List Bool) → Option Bool → ℕ := fun s _ => match s with
    | .inl s₀ => q.eval (w.length + (encS s₀).length)
    | .inr _ => 15
  rcases hreal w with ⟨R, hinit, hstep⟩
  refine ⟨R, hinit, ?_⟩
  intro t s ps ev hR hbudget
  have hcost' : costO s ev ≤ costTarget s ev := by
    cases s with
    | inl s₀ =>
        have h := hcost (w, (.inl s₀, ev))
        calc
          C * (TI w + SI w + TF (w, (s₀, ev)) + SF (w, (s₀, ev)) +
              w.length + (encS s₀).length + 1) ≤
              c * (w.length + (encS s₀).length + 1) ^ e := by
                simpa [core, iT, iS, fT, fS, N, one, Nat.add_assoc] using h
          _ = q.eval (w.length + (encS s₀).length) := (hqeval _).symm
    | inr out => rfl
  have hbudget' : ps.used + costO s ev ≤ t :=
    (Nat.add_le_add_left hcost' ps.used).trans hbudget
  obtain ⟨hact, hused, hrel⟩ := hstep t s ps ev hR hbudget'
  refine ⟨hact, ?_, hrel⟩
  exact hused.trans (Nat.add_le_add_left hcost' ps.used)

/-- The total cost of the activations of a party along a list of events, with at most `k`
activations, up to and including its first halt. -/
def PartyStep.haltCost {σ : Type} (P : PartyStep σ) (cost : σ → Option Bool → ℕ) :
    ℕ → σ → List (Option Bool) → ℕ
  | 0, _, _ => 0
  | _, _, [] => 0
  | k + 1, s, ev :: evs =>
      let (s', act) := P.step s ev
      match act with
      | .halt _ => cost s ev
      | _ => cost s ev + P.haltCost cost k s' evs

private theorem jointRunFor_abstractReplays_replayState_append
    {σ : Type} (P : PartyStep σ)
    (s : σ) (evs₁ evs₂ : List (Option Bool)) :
    P.replayState s (evs₁ ++ evs₂) = P.replayState (P.replayState s evs₁) evs₂ := by
  induction evs₁ generalizing s with
  | nil => simp [PartyStep.replayState]
  | cons ev evs ih =>
      simp only [List.cons_append, PartyStep.replayState]
      exact ih (P.step s ev).1

private theorem jointRunFor_abstractReplays_evenBits_append_odd
    (π : List Bool) (b : Bool)
    (h : π.length % 2 = 1) : evenBits (π ++ [b]) = evenBits π := by
  induction π using List.twoStepInduction with
  | nil => simp at h
  | singleton a => simp [evenBits]
  | cons_cons a c rest ihRest ihSingleton =>
      have hrest : rest.length % 2 = 1 := by
        simp only [List.length_cons] at h
        omega
      change a :: evenBits (rest ++ [b]) = a :: evenBits rest
      exact congrArg (List.cons a) (ihRest hrest)

private theorem jointRunFor_abstractReplays_oddBits_append_odd
    (π : List Bool) (b : Bool)
    (h : π.length % 2 = 1) : oddBits (π ++ [b]) = oddBits π ++ [b] := by
  induction π using List.twoStepInduction with
  | nil => simp at h
  | singleton a => simp [oddBits]
  | cons_cons a c rest ihRest ihSingleton =>
      have hrest : rest.length % 2 = 1 := by
        simp only [List.length_cons] at h
        omega
      change c :: oddBits (rest ++ [b]) = c :: (oddBits rest ++ [b])
      exact congrArg (List.cons c) (ihRest hrest)

private theorem jointRunFor_abstractReplays_replay_snoc
    {σ : Type} (P : PartyStep σ) (s : σ)
    (evs : List (Option Bool)) (ev : Option Bool) :
    P.replay s (evs ++ [ev]) = P.replay s evs ++ [(P.step (P.replayState s evs) ev).2] := by
  rw [PartyStep.replay_append]
  simp [PartyStep.replay]

private theorem jointRunFor_abstractReplays_append_prefix
    (l : List Bool) (rest : List PartyAct) (k : ℕ) (a : PartyAct)
    (ha : rest[k]? = some a) (hs : ∀ i < k, ∃ b, rest[i]? = some (.send b)) :
    ((l.map PartyAct.send) ++ rest)[l.length + k]? = some a ∧
      ∀ i < l.length + k, ∃ b, ((l.map PartyAct.send) ++ rest)[i]? = some (.send b) := by
  constructor
  · rw [List.getElem?_append_right (by simp)]
    simpa using ha
  · intro i hi
    by_cases hil : i < l.length
    · exact ⟨l[i], by
        rw [List.getElem?_append_left (by simpa using hil)]
        simp [hil]⟩
    · rw [List.getElem?_append_right (by simpa using hil)]
      have := hs (i - l.length) (by omega)
      simpa using this

private theorem jointRunFor_abstractReplays_tailAlice
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (outA : List Bool) (sB : τ) {π x y : List Bool} (tr : List Bool) (n : ℕ)
    (hn : fuel ≤ n)
    (h : stepRunAux A B fuel sA (some outA) sB none false none tr = some (π, x, y)) :
    π = tr ∧ x = outA ∧
      ∃ k, k + 1 < fuel ∧ (B.replay sB (List.replicate n none))[k]? = some (.halt y) ∧
        ∀ i < k, ∃ b, (B.replay sB (List.replicate n none))[i]? = some (.send b) := by
  induction fuel generalizing sB n with
  | zero => simp [stepRunAux] at h
  | succ fuel ih =>
      rcases hb : B.step sB none with ⟨sB', act⟩
      conv at h =>
        lhs
        rw [stepRunAux]
      rw [hb] at h
      cases n with
      | zero => omega
      | succ m =>
        cases act with
        | stuck => simp at h
        | send b =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            obtain ⟨h1, h2, k, hk, hh, hs⟩ := ih sB' m (by omega) h
            refine ⟨h1, h2, k + 1, by omega, ?_, ?_⟩
            · simpa [PartyStep.replay, hb, List.replicate_succ] using hh
            · intro i hi
              cases i with
              | zero => exact ⟨b, by simp [PartyStep.replay, hb, List.replicate_succ]⟩
              | succ i =>
                  have := hs i (by omega)
                  simpa [PartyStep.replay, hb, List.replicate_succ] using this
        | halt outB =>
            cases fuel with
            | zero => simp [stepRunAux] at h
            | succ fuel =>
                simp only [Option.isSome_some, ↓reduceIte, stepRunAux, Option.some.injEq,
                  Prod.mk.injEq] at h
                rcases h with ⟨htr, hx, hy⟩
                refine ⟨htr.symm, hx.symm, 0, by omega, ?_, by simp⟩
                subst hy
                simp [PartyStep.replay, hb, List.replicate_succ]

private theorem jointRunFor_abstractReplays_tailBob
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (sB : τ) (outB : List Bool) {π x y : List Bool} (tr : List Bool) (n : ℕ)
    (hn : fuel ≤ n)
    (h : stepRunAux A B fuel sA none sB (some outB) true none tr = some (π, x, y)) :
    π = tr ∧ y = outB ∧
      ∃ k, k + 1 < fuel ∧ (A.replay sA (List.replicate n none))[k]? = some (.halt x) ∧
        ∀ i < k, ∃ b, (A.replay sA (List.replicate n none))[i]? = some (.send b) := by
  induction fuel generalizing sA n with
  | zero => simp [stepRunAux] at h
  | succ fuel ih =>
      rcases ha : A.step sA none with ⟨sA', act⟩
      conv at h =>
        lhs
        rw [stepRunAux]
      rw [ha] at h
      cases n with
      | zero => omega
      | succ m =>
        cases act with
        | stuck => simp at h
        | send b =>
            simp only [Option.isSome_some, ↓reduceIte] at h
            obtain ⟨h1, h2, k, hk, hh, hs⟩ := ih sA' m (by omega) h
            refine ⟨h1, h2, k + 1, by omega, ?_, ?_⟩
            · simpa [PartyStep.replay, ha, List.replicate_succ] using hh
            · intro i hi
              cases i with
              | zero => exact ⟨b, by simp [PartyStep.replay, ha, List.replicate_succ]⟩
              | succ i =>
                  have := hs i (by omega)
                  simpa [PartyStep.replay, ha, List.replicate_succ] using this
        | halt outA =>
            cases fuel with
            | zero => simp [stepRunAux] at h
            | succ fuel =>
                simp only [Option.isSome_some, ↓reduceIte, stepRunAux, Option.some.injEq,
                  Prod.mk.injEq] at h
                rcases h with ⟨htr, hx, hy⟩
                refine ⟨htr.symm, hy.symm, 0, by omega, ?_, by simp⟩
                subst hx
                simp [PartyStep.replay, ha, List.replicate_succ]

private theorem jointRunFor_abstractReplays_live
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (pad fuel : ℕ)
    (hfuel : fuel + 1 ≤ pad)
    (sA : σ) (sB : τ) (turn : Bool) (ev : Option Bool) (tr : List Bool)
    (evsA evsB : List (Option Bool))
    (hsA : sA = A.replayState A.init evsA) (hsB : sB = B.replayState B.init evsB)
    (hRA : A.replay A.init evsA = (evenBits tr).map PartyAct.send)
    (hRB : B.replay B.init evsB = (oddBits tr).map PartyAct.send)
    (hphase :
      (if turn then
        tr.length % 2 = 0 ∧ evsA ++ [ev] = none :: (oddBits tr).map some ∧
          evsB = (evenBits tr).map some
      else
        tr.length % 2 = 1 ∧ evsA = none :: (oddBits tr).map some ∧
          evsB ++ [ev] = (evenBits tr).map some))
    {π x y : List Bool}
    (h : stepRunAux A B (fuel + 1) sA none sB none turn ev tr = some (π, x, y)) :
    ∃ kA kB, kA + kB + 3 ≤ evsA.length + evsB.length + (fuel + 1) ∧
      (evenBits π).length ≤ kA ∧ (oddBits π).length ≤ kB ∧
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate pad none))[kA]? =
        some (.halt x) ∧
      (∀ i < kA, ∃ b,
        (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate pad none))[i]? =
          some (.send b)) ∧
      (B.replay B.init (((evenBits π).map some) ++ List.replicate pad none))[kB]? =
        some (.halt y) ∧
      (∀ i < kB, ∃ b,
        (B.replay B.init (((evenBits π).map some) ++ List.replicate pad none))[i]? =
          some (.send b)) := by
  induction fuel generalizing sA sB turn ev tr evsA evsB π x y with
  | zero =>
      cases turn with
      | true =>
          rcases hstep : A.step sA ev with ⟨sA', act⟩
          cases act <;> simp [stepRunAux, hstep] at h
      | false =>
          rcases hstep : B.step sB ev with ⟨sB', act⟩
          cases act <;> simp [stepRunAux, hstep] at h
  | succ fuel ih =>
      cases turn with
      | true =>
          rcases hphase with ⟨hpar, hAevents, hBevents⟩
          rcases hstep : A.step sA ev with ⟨sA', actA⟩
          conv at h =>
            lhs
            rw [stepRunAux]
          rw [hstep] at h
          cases actA with
          | stuck => simp at h
          | send b =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
              have hsA' : sA' = A.replayState A.init (evsA ++ [ev]) := by
                calc
                  sA' = (A.step sA ev).1 := by rw [hstep]
                  _ = (A.step (A.replayState A.init evsA) ev).1 := by rw [hsA]
                  _ = A.replayState A.init (evsA ++ [ev]) := by
                    rw [
                  jointRunFor_abstractReplays_replayState_append]
                    simp [PartyStep.replayState]
              have hRA' : A.replay A.init (evsA ++ [ev]) =
                  (evenBits (tr ++ [b])).map PartyAct.send := by
                rw [jointRunFor_abstractReplays_replay_snoc,
                  hRA, ← hsA, hstep, evenBits_append_even tr b hpar]
                simp
              have hphase' :
                  (if false then
                    (tr ++ [b]).length % 2 = 0 ∧ (evsA ++ [ev]) ++ [some b] =
                      none :: (oddBits (tr ++ [b])).map some ∧
                      evsB = (evenBits (tr ++ [b])).map some
                  else
                    (tr ++ [b]).length % 2 = 1 ∧ (evsA ++ [ev]) =
                      none :: (oddBits (tr ++ [b])).map some ∧
                      evsB ++ [some b] = (evenBits (tr ++ [b])).map some) := by
                constructor
                · simp only [List.length_append, List.length_singleton]
                  omega
                constructor
                · rw [oddBits_append_even tr b hpar]
                  exact hAevents
                · rw [evenBits_append_even tr b hpar]
                  rw [hBevents]
                  simp
              obtain ⟨kA, kB, hl, hkA, hkB, hA1, hA2, hB1, hB2⟩ :=
                ih (by omega) sA' sB false (some b) (tr ++ [b]) (evsA ++ [ev]) evsB hsA' hsB
                  hRA' (by rw [oddBits_append_even tr b hpar]; exact hRB) hphase' h
              refine ⟨kA, kB, ?_, hkA, hkB, hA1, hA2, hB1, hB2⟩
              simp only [List.length_append, List.length_singleton] at hl
              omega
          | halt out =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
              have htail :
                  stepRunAux A B (fuel + 1) sA' (some out) sB none false none tr =
                    some (π, x, y) := h
              obtain ⟨hπ, hx, kt, hkt, hBh, hBs⟩ :=
                jointRunFor_abstractReplays_tailAlice A B
                  (fuel + 1) sA' out sB tr pad (by omega) htail
              subst π
              subst x
              have hAacts : A.replay A.init
                  ((none :: (oddBits tr).map some) ++ List.replicate pad none) =
                  (evenBits tr).map PartyAct.send ++
                    (PartyAct.halt out :: A.replay sA' (List.replicate pad none)) := by
                rw [← hAevents]
                have hassoc : (evsA ++ [ev]) ++ List.replicate pad none =
                    evsA ++ (ev :: List.replicate pad none) := by simp
                rw [hassoc, A.replay_append, hRA, ← hsA]
                simp [PartyStep.replay, hstep]
              have hBacts : B.replay B.init
                  (((evenBits tr).map some) ++ List.replicate pad none) =
                  (oddBits tr).map PartyAct.send ++ B.replay sB (List.replicate pad none) := by
                rw [← hBevents, B.replay_append, hRB, ← hsB]
              have hlA := congrArg List.length hAevents
              have hlB := congrArg List.length hBevents
              simp only [List.length_append, List.length_cons, List.length_map,
                length_oddBits, length_evenBits, List.length_nil] at hlA hlB
              obtain ⟨hA1, hA2⟩ :=
                jointRunFor_abstractReplays_append_prefix
                  (evenBits tr) (PartyAct.halt out :: A.replay sA' (List.replicate pad none)) 0
                  (.halt out) (by simp) (by simp)
              obtain ⟨hB1, hB2⟩ :=
                jointRunFor_abstractReplays_append_prefix
                  (oddBits tr) (B.replay sB (List.replicate pad none)) kt (.halt y) hBh hBs
              refine ⟨(evenBits tr).length + 0, (oddBits tr).length + kt,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [length_oddBits, length_evenBits]
                omega
              · omega
              · omega
              · rw [hAacts]; exact hA1
              · rw [hAacts]; exact hA2
              · rw [hBacts]; exact hB1
              · rw [hBacts]; exact hB2
      | false =>
          rcases hphase with ⟨hpar, hAevents, hBevents⟩
          rcases hstep : B.step sB ev with ⟨sB', actB⟩
          conv at h =>
            lhs
            rw [stepRunAux]
          rw [hstep] at h
          cases actB with
          | stuck => simp at h
          | send b =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
              have hsB' : sB' = B.replayState B.init (evsB ++ [ev]) := by
                calc
                  sB' = (B.step sB ev).1 := by rw [hstep]
                  _ = (B.step (B.replayState B.init evsB) ev).1 := by rw [hsB]
                  _ = B.replayState B.init (evsB ++ [ev]) := by
                    rw [
                  jointRunFor_abstractReplays_replayState_append]
                    simp [PartyStep.replayState]
              have hRB' : B.replay B.init (evsB ++ [ev]) =
                  (oddBits (tr ++ [b])).map PartyAct.send := by
                rw [jointRunFor_abstractReplays_replay_snoc,
                  hRB, ← hsB, hstep,
                  jointRunFor_abstractReplays_oddBits_append_odd
                    tr b hpar]
                simp
              have hphase' :
                  (if true then
                    (tr ++ [b]).length % 2 = 0 ∧ evsA ++ [some b] =
                      none :: (oddBits (tr ++ [b])).map some ∧
                      (evsB ++ [ev]) = (evenBits (tr ++ [b])).map some
                  else
                    (tr ++ [b]).length % 2 = 1 ∧ evsA =
                      none :: (oddBits (tr ++ [b])).map some ∧
                      (evsB ++ [ev]) ++ [none] = (evenBits (tr ++ [b])).map some) := by
                constructor
                · simp only [List.length_append, List.length_singleton]
                  omega
                constructor
                · rw [
                    jointRunFor_abstractReplays_oddBits_append_odd
                    tr b hpar]
                  rw [hAevents]
                  simp
                · rw [
                    jointRunFor_abstractReplays_evenBits_append_odd
                    tr b hpar]
                  exact hBevents
              obtain ⟨kA, kB, hl, hkA, hkB, hA1, hA2, hB1, hB2⟩ :=
                ih (by omega) sA sB' true (some b) (tr ++ [b]) evsA (evsB ++ [ev]) hsA hsB'
                  (by
                    rw [
                  jointRunFor_abstractReplays_evenBits_append_odd
                      tr b hpar]
                    exact hRA) hRB' hphase' h
              refine ⟨kA, kB, ?_, hkA, hkB, hA1, hA2, hB1, hB2⟩
              simp only [List.length_append, List.length_singleton] at hl
              omega
          | halt out =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
              have htail :
                  stepRunAux A B (fuel + 1) sA none sB' (some out) true none tr =
                    some (π, x, y) := h
              obtain ⟨hπ, hy, kt, hkt, hAh, hAs⟩ :=
                jointRunFor_abstractReplays_tailBob A B
                  (fuel + 1) sA sB' out tr pad (by omega) htail
              subst π
              subst y
              have hBacts : B.replay B.init
                  (((evenBits tr).map some) ++ List.replicate pad none) =
                  (oddBits tr).map PartyAct.send ++
                    (PartyAct.halt out :: B.replay sB' (List.replicate pad none)) := by
                rw [← hBevents]
                have hassoc : (evsB ++ [ev]) ++ List.replicate pad none =
                    evsB ++ (ev :: List.replicate pad none) := by simp
                rw [hassoc, B.replay_append, hRB, ← hsB]
                simp [PartyStep.replay, hstep]
              have hAacts : A.replay A.init
                  ((none :: (oddBits tr).map some) ++ List.replicate pad none) =
                  (evenBits tr).map PartyAct.send ++ A.replay sA (List.replicate pad none) := by
                rw [← hAevents, A.replay_append, hRA, ← hsA]
              have hlA := congrArg List.length hAevents
              have hlB := congrArg List.length hBevents
              simp only [List.length_append, List.length_cons, List.length_map,
                length_oddBits, length_evenBits, List.length_nil] at hlA hlB
              obtain ⟨hA1, hA2⟩ :=
                jointRunFor_abstractReplays_append_prefix
                  (evenBits tr) (A.replay sA (List.replicate pad none)) kt (.halt x) hAh hAs
              obtain ⟨hB1, hB2⟩ :=
                jointRunFor_abstractReplays_append_prefix
                  (oddBits tr) (PartyAct.halt out :: B.replay sB' (List.replicate pad none)) 0
                  (.halt out) (by simp) (by simp)
              refine ⟨(evenBits tr).length + kt, (oddBits tr).length + 0,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [length_oddBits, length_evenBits]
                omega
              · omega
              · omega
              · rw [hAacts]; exact hA1
              · rw [hAacts]; exact hA2
              · rw [hBacts]; exact hB1
              · rw [hBacts]; exact hB2

/-- A successful
abstract run has replay traces whose transcript sends precede a first halt for each party. -/
private theorem jointRunFor_abstractReplays
    {σ τ : Type} {A : PartyStep σ} {B : PartyStep τ} {fuel : ℕ}
    {π x y : List Bool}
    (hstep : stepRun A B fuel = some (π, x, y)) :
    aliceConsistentWith A fuel π ∧ bobConsistentWith B fuel π ∧
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none)).findSome?
        PartyAct.haltOut? = some x ∧
      (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none)).findSome?
        PartyAct.haltOut? = some y ∧
      (∃ k < fuel,
        (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[k]? =
          some (.halt x) ∧
        (∀ i < k, ∃ b,
          (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[i]? =
            some (.send b)) ∧
        (∀ j, 2 * j < π.length → j < k)) ∧
      (∃ k < fuel,
        (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[k]? =
          some (.halt y) ∧
        (∀ i < k, ∃ b,
          (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[i]? =
            some (.send b)) ∧
        (∀ j, 2 * j + 1 < π.length → j < k)) := by
  have htrace := stepRun_trace hstep fuel (by omega)
  dsimp only at htrace
  rcases htrace with ⟨hASend, hBSend, hFindA, hFindB⟩
  have hFirst := stepRun_firstHalt hstep
  rcases hFirst with ⟨hAFirst, hBFirst⟩
  have hlive : ∃ kA kB, kA + kB + 3 ≤ fuel ∧
      (evenBits π).length ≤ kA ∧ (oddBits π).length ≤ kB ∧
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[kA]? =
        some (.halt x) ∧
      (∀ i < kA, ∃ b,
        (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[i]? =
          some (.send b)) ∧
      (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[kB]? =
        some (.halt y) ∧
      (∀ i < kB, ∃ b,
        (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[i]? =
          some (.send b)) := by
    cases fuel with
    | zero => simp [stepRun, stepRunAux] at hstep
    | succ f =>
        have := jointRunFor_abstractReplays_live A B (f + 1) f
          le_rfl A.init B.init true none [] [] [] (by simp [PartyStep.replayState])
          (by simp [PartyStep.replayState]) (by simp [PartyStep.replay, evenBits])
          (by simp [PartyStep.replay, oddBits]) (by simp [evenBits, oddBits])
          (by simpa [stepRun] using hstep)
        simpa using this
  obtain ⟨kA, kB, hl, hkA, hkB, hA1, hA2, hB1, hB2⟩ := hlive
  have hPrefA : ∃ k < fuel,
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[k]? =
        some (.halt x) ∧
      (∀ i < k, ∃ b,
        (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[i]? =
          some (.send b)) ∧
      (∀ j, 2 * j < π.length → j < k) := by
    refine ⟨kA, by omega, hA1, hA2, ?_⟩
    intro j hj
    rw [length_evenBits] at hkA
    omega
  have hPrefB : ∃ k < fuel,
      (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[k]? =
        some (.halt y) ∧
      (∀ i < k, ∃ b,
        (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[i]? =
          some (.send b)) ∧
      (∀ j, 2 * j + 1 < π.length → j < k) := by
    refine ⟨kB, by omega, hB1, hB2, ?_⟩
    intro j hj
    rw [length_oddBits] at hkB
    omega
  have hAFirstPadded (hpar : π.length % 2 = 0) :
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none))[
        π.length / 2]? = some (.halt x) := by
    rw [PartyStep.replay_append]
    have hlen : (A.replay A.init (none :: (oddBits π).map some)).length =
        π.length / 2 + 1 := by simp [PartyStep.length_replay, length_oddBits]
    rw [List.getElem?_append_left (by omega)]
    simpa using hAFirst hpar
  have hBFirstPadded (hpar : π.length % 2 = 1) :
      (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none))[
        π.length / 2]? = some (.halt y) := by
    rw [PartyStep.replay_append]
    have hlen : (B.replay B.init ((evenBits π).map some)).length =
        π.length / 2 + 1 := by
      simp [PartyStep.length_replay, length_evenBits]
      omega
    rw [List.getElem?_append_left (by omega)]
    simpa using hBFirst hpar
  have hFindA' :
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none)).findSome?
        PartyAct.haltOut? = some x := by
    change (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate fuel none)).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = some x
    exact hFindA
  have hFindACons :
      (A.replay A.init (none :: ((oddBits π).map some ++ List.replicate fuel none))).findSome?
        PartyAct.haltOut? = some x := by
    simpa only [List.cons_append] using hFindA'
  have hFindB' :
      (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none)).findSome?
        PartyAct.haltOut? = some y := by
    change (B.replay B.init (((evenBits π).map some) ++ List.replicate fuel none)).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = some y
    exact hFindB
  have hAc : aliceConsistentWith A fuel π := by
    dsimp [aliceConsistentWith]
    refine ⟨hASend, ?_, ?_⟩
    · intro hpar
      rw [hFindACons]
      simpa only [List.cons_append, Option.getD_some] using hAFirstPadded hpar
    · obtain ⟨k, hk, hhalt, hbefore, _⟩ := hPrefA
      exact ⟨k, Nat.le_of_lt hk, x, hhalt, hbefore⟩
  have hBc : bobConsistentWith B fuel π := by
    dsimp [bobConsistentWith]
    refine ⟨hBSend, ?_, ?_⟩
    · intro hpar
      rw [hFindB']
      simpa only [Option.getD_some] using hBFirstPadded hpar
    · obtain ⟨k, hk, hhalt, hbefore, _⟩ := hPrefB
      exact ⟨k, Nat.le_of_lt hk, y, hhalt, hbefore⟩
  exact ⟨hAc, hBc, hFindA', hFindB', hPrefA, hPrefB⟩

/-! The replay transfer separates the action-by-action simulation from the strict budget bound;
the last list fact then identifies the first halt. -/

/-- The realization relation and halt-cost bound transfer the send prefix, preserving both the
simulation relation and the remaining budget at its endpoint. -/
private theorem jointRunFor_replayPrefix_sendPrefix
    {σ : Type} {A : PartyStep σ} {d : PartyDesc} {x : List ℕ}
    {cost : σ → Option Bool → ℕ} {R : σ → PartyState → Prop}
    {t : ℕ}
    (hRstep : ∀ (t : ℕ) (s : σ) (ps : PartyState) (ev : Option Bool),
      R s ps → ps.used + cost s ev ≤ t →
        let (s', act) := A.step s ev
        let (ps', actM) := (d.toPartyStep x t).step ps ev
        actM = act ∧ ps'.used ≤ ps.used + cost s ev ∧ R s' ps')
    (hprogress : ∀ (ps ps' : PartyState) (ev : Option Bool) (act : PartyAct),
      (d.toPartyStep x t).step ps ev = (ps', act) → act ≠ .stuck →
        ps.used + 1 ≤ ps'.used)
    {fuel k : ℕ} {s : σ} {ps : PartyState} {evs evsM : List (Option Bool)}
    (hR : R s ps)
    (hbudget : ps.used + A.haltCost cost fuel s evs ≤ t)
    (hk : k ≤ fuel)
    (hEv : evs.take k = evsM.take k)
    (hbefore : ∀ i < k, ∃ b, (A.replay s evs)[i]? = some (.send b)) :
    (∀ i < k,
      ((d.toPartyStep x t).replay ps evsM)[i]? = (A.replay s evs)[i]?) ∧
      R (A.replayState s (evs.take k))
        ((d.toPartyStep x t).replayState ps (evsM.take k)) ∧
      ps.used + k ≤ ((d.toPartyStep x t).replayState ps (evsM.take k)).used ∧
      ((d.toPartyStep x t).replayState ps (evsM.take k)).used +
        A.haltCost cost (fuel - k) (A.replayState s (evs.take k)) (evs.drop k) ≤ t := by
  induction k generalizing fuel s ps evs evsM with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        omega
      · change R s ps
        exact hR
      · change ps.used ≤ ps.used
        omega
      · change ps.used + A.haltCost cost fuel s evs ≤ t
        exact hbudget
  | succ k ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases evs with
          | nil =>
              obtain ⟨b, hb⟩ := hbefore 0 (by omega)
              simp [PartyStep.replay] at hb
          | cons ev rest =>
              cases evsM with
              | nil =>
                  simp only [List.take_succ_cons] at hEv
                  simp at hEv
              | cons evM restM =>
                  have htakeEq : ev :: rest.take k = evM :: restM.take k := by
                    simpa only [List.take_succ_cons] using hEv
                  rcases List.cons.inj htakeEq with ⟨heq, hEvTail⟩
                  subst evM
                  obtain ⟨b, hb⟩ := hbefore 0 (by omega)
                  rcases hstepA : A.step s ev with ⟨s', act⟩
                  have hactA : act = .send b := by
                    simpa [PartyStep.replay, hstepA] using hb
                  have hbudget' :
                      ps.used + (cost s ev + A.haltCost cost fuel s' rest) ≤ t := by
                    simpa [PartyStep.haltCost, hstepA, hactA] using hbudget
                  have hcost : ps.used + cost s ev ≤ t := by omega
                  have hreal := hRstep t s ps ev hR hcost
                  rcases hm : (d.toPartyStep x t).step ps ev with ⟨ps', actM⟩
                  have hactM : actM = .send b := by
                    simpa [hstepA, hactA, hm] using hreal.1
                  have hused' : ps'.used ≤ ps.used + cost s ev := by
                    simpa [hstepA, hactA, hm] using hreal.2.1
                  have hrel' : R s' ps' := by
                    simpa [hstepA, hactA, hm] using hreal.2.2
                  have hprogress' := hprogress ps ps' ev actM hm (by simp [hactM])
                  have hbudgetTail :
                      ps'.used + A.haltCost cost fuel s' rest ≤ t := by omega
                  have hbeforeTail : ∀ i < k, ∃ b',
                      (A.replay s' rest)[i]? = some (.send b') := by
                    intro i hi
                    obtain ⟨b', hb'⟩ := hbefore (i + 1) (by omega)
                    exact ⟨b', by simpa [PartyStep.replay, hstepA,
                      List.getElem?_cons_succ] using hb'⟩
                  obtain ⟨hEqTail, hRtail, husedTail, hbudgetTail'⟩ :=
                    ih hrel' hbudgetTail (by omega) hEvTail hbeforeTail
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro i hi
                    cases i with
                    | zero =>
                        simp [PartyStep.replay, hm, hstepA, hactM, hactA]
                    | succ i =>
                        simpa only [PartyStep.replay, hm, hstepA,
                          List.getElem?_cons_succ] using hEqTail i (by omega)
                  · simpa [List.take_succ_cons, PartyStep.replayState, hm, hstepA] using hRtail
                  · calc
                      ps.used + (k + 1) ≤ ps'.used + k := by omega
                      _ ≤ ((d.toPartyStep x t).replayState ps'
                        (restM.take k)).used := husedTail
                      _ = ((d.toPartyStep x t).replayState ps
                        ((ev :: restM).take (k + 1))).used := by
                          simp [List.take_succ_cons, PartyStep.replayState, hm]
                  · simpa [Nat.succ_sub_succ_eq_sub, List.drop_succ_cons,
                      List.take_succ_cons, PartyStep.replayState, hm, hstepA] using hbudgetTail'

/-- One nonstuck activation from a resume state consumes at least one unit of the machine budget. -/
private theorem jointRunFor_replayPrefix_nonStuckProgress
    {d : PartyDesc} {x : List ℕ}
    {t : ℕ} {ps ps' : PartyState} {ev : Option Bool} {act : PartyAct}
    (hstep : (d.toPartyStep x t).step ps ev = (ps', act))
    (hact : act ≠ .stuck) :
    ps.used + 1 ≤ ps'.used := by
  by_cases hz : t - ps.used = 0
  · have hs : act = .stuck := by
      cases ev with
      | none =>
          simp only [PartyDesc.toPartyStep, resumeState, hz, partyRun, Prod.mk.injEq] at hstep
          exact hstep.2.symm
      | some b =>
          cases b <;>
            simp only [PartyDesc.toPartyStep, resumeState, hz, partyRun,
              Prod.mk.injEq] at hstep <;>
            exact hstep.2.symm
    exact (hact hs).elim
  · have hpos : 1 ≤ t - ps.used := by omega
    have hused := used_partyRun_resumeState_pos d x hpos ps ev
    have hproj : ((d.toPartyStep x t).step ps ev).1 =
        partyRun d x (t - ps.used)
          { ps with cfg := { ps.cfg with state := some (resumeState ev) } } := by
      simp only [PartyDesc.toPartyStep]
      split <;> rfl
    have hstepF := congrArg Prod.fst hstep
    rw [hproj] at hstepF
    have hstepState :
        partyRun d x (t - ps.used)
          { ps with cfg := { ps.cfg with state := some (resumeState ev) } } = ps' := by
      simpa using hstepF
    have husedEq := congrArg PartyState.used hstepState
    omega

/-- A halt after sends at every earlier index is the first halt found by `findSome?`. -/
private theorem jointRunFor_replayPrefix_findHalt
    {acts : List PartyAct} {k : ℕ} {out : List Bool}
    (hhalt : acts[k]? = some (.halt out))
    (hsend : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    acts.findSome? PartyAct.haltOut? = some out := by
  induction k generalizing acts with
  | zero =>
      cases acts with
      | nil => simp at hhalt
      | cons a rest =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hhalt
          subst a
          rfl
  | succ k ih =>
      cases acts with
      | nil => simp at hhalt
      | cons a rest =>
          obtain ⟨b0, hsend0⟩ := hsend 0 (by omega)
          have ha : a = .send b0 := by simpa using hsend0
          have hsend' : ∀ i < k, ∃ b, rest[i]? = some (.send b) := by
            intro i hi
            obtain ⟨b, hb⟩ := hsend (i + 1) (by omega)
            exact ⟨b, by simpa only [List.getElem?_cons_succ] using hb⟩
          have hhalt' : rest[k]? = some (.halt out) := by
            simpa only [List.getElem?_cons_succ] using hhalt
          cases a with
          | stuck => simp at ha
          | send b =>
              change List.findSome? PartyAct.haltOut? rest = some out
              exact ih hhalt' hsend'
          | halt o => simp at ha

/-- An indexed replay action is the step action from the state after the preceding events. -/
private theorem jointRunFor_replayPrefix_replayAction
    {σ : Type} (P : PartyStep σ) (s : σ) (events : List (Option Bool)) (i : ℕ)
    (hi : i < events.length) :
    (P.replay s events)[i]? =
      some ((P.step (P.replayState s (events.take i)) events[i]).2) := by
  induction i generalizing s events with
  | zero =>
      cases events with
      | nil => simp at hi
      | cons ev events => simp [PartyStep.replay, PartyStep.replayState]
  | succ i ih =>
      cases events with
      | nil => simp at hi
      | cons ev events =>
          simp only [PartyStep.replay, PartyStep.replayState, List.getElem?_cons_succ,
            List.take_succ_cons]
          exact ih (P.step s ev).1 events (by simpa using hi)

/-- Transfer one party's
replay through its first halt using the realization relation and the accumulated halt-cost bound.
The machine-side event list may use a different padding length as long as it agrees through the
halt activation. -/
private theorem jointRunFor_replayPrefix
    {σ : Type} {A : PartyStep σ} {d : PartyDesc} {x : List ℕ}
    {cost : σ → Option Bool → ℕ}
    (hRA : A.RealizedBy d x cost)
    {fuel t k : ℕ} {evs evsM : List (Option Bool)} {out : List Bool}
    (hbudget : A.haltCost cost fuel A.init evs ≤ t)
    (hk : k < fuel)
    (hEv : evs.take (k + 1) = evsM.take (k + 1))
    (hhalt : (A.replay A.init evs)[k]? = some (.halt out))
    (hbefore : ∀ i < k, ∃ b, (A.replay A.init evs)[i]? = some (.send b)) :
    (∀ i ≤ k,
      ((d.toPartyStep x t).replay (d.toPartyStep x t).init evsM)[i]? =
        (A.replay A.init evs)[i]?) ∧
      k < t ∧
      ((d.toPartyStep x t).replay (d.toPartyStep x t).init evsM).findSome?
        PartyAct.haltOut? = some out := by
  rcases hRA with ⟨R, hR0, hRstep⟩
  let M := d.toPartyStep x t
  have hRInit : R A.init M.init := by
    simpa [M, PartyDesc.toPartyStep] using hR0
  have hbudgetInit : M.init.used + A.haltCost cost fuel A.init evs ≤ t := by
    simpa [M, PartyDesc.toPartyStep] using hbudget
  have hEvK : evs.take k = evsM.take k := by
    have h := congrArg (fun es : List (Option Bool) => es.take k) hEv
    simpa only [List.take_take, Nat.min_eq_left (by omega : k ≤ k + 1)] using h
  have hprogress : ∀ (ps ps' : PartyState) (ev : Option Bool) (act : PartyAct),
      M.step ps ev = (ps', act) → act ≠ .stuck → ps.used + 1 ≤ ps'.used := by
    intro ps ps' ev act hstep hact
    exact jointRunFor_replayPrefix_nonStuckProgress
      (d := d) (x := x) (t := t) (by simpa [M] using hstep) hact
  obtain ⟨hEqBefore, hRk, husedK, hbudgetK⟩ :=
    jointRunFor_replayPrefix_sendPrefix
      hRstep hprogress hRInit hbudgetInit (by omega) hEvK hbefore
  let sK := A.replayState A.init (evs.take k)
  let psK := M.replayState M.init (evsM.take k)
  have hkUsed : k ≤ psK.used := by
    change M.init.used + k ≤ psK.used at husedK
    simpa [M, PartyDesc.toPartyStep] using husedK
  have hkEv : k < evs.length := by
    have hlen := (List.getElem?_eq_some_iff.mp hhalt).1
    simpa only [PartyStep.length_replay] using hlen
  have hkEvM : k < evsM.length := by
    have hlen := congrArg List.length hEv
    simp only [List.length_take] at hlen
    have hka : k + 1 ≤ evs.length := by omega
    rw [Nat.min_eq_left hka] at hlen
    have hmin : min (k + 1) evsM.length = k + 1 := hlen.symm
    omega
  let evA := evs[k]'hkEv
  let evM := evsM[k]'hkEvM
  have hEvent : evA = evM := by
    have hq := congrArg (fun es : List (Option Bool) => es[k]?) hEv
    have hq' : some evA = some evM := by
      simpa [evA, evM, List.getElem?_take,
        Nat.min_eq_left (by omega : k + 1 ≤ evs.length),
        Nat.min_eq_left (by omega : k + 1 ≤ evsM.length)] using hq
    exact Option.some.inj hq'
  have hActA : (A.step sK evA).2 = .halt out := by
    have hidx := jointRunFor_replayPrefix_replayAction
      A A.init evs k hkEv
    rw [hhalt] at hidx
    exact Option.some.inj hidx.symm
  have hDrop : evs.drop k = evA :: evs.drop (k + 1) := by
    simp [evA]
  have hcostBudget : psK.used + cost sK evA ≤ t := by
    change psK.used + A.haltCost cost (fuel - k) sK (evs.drop k) ≤ t at hbudgetK
    rw [hDrop] at hbudgetK
    rcases hstepA : A.step sK evA with ⟨s', act⟩
    have hactA' : act = .halt out := by
      simpa [hstepA] using hActA
    cases hrem : fuel - k with
    | zero => omega
    | succ rem =>
        simpa [PartyStep.haltCost, hrem, hstepA, hactA'] using hbudgetK
  have hreal := hRstep t sK psK evA hRk hcostBudget
  rcases hm : M.step psK evA with ⟨psNext, actM⟩
  have hactM : actM = .halt out := by
    simpa [M, hActA, hm] using hreal.1
  have husedM : psNext.used ≤ psK.used + cost sK evA := by
    simpa [M, hActA, hm] using hreal.2.1
  have hidxM := jointRunFor_replayPrefix_replayAction
    M M.init evsM k hkEvM
  change (M.replay M.init evsM)[k]? = some ((M.step psK evM).2) at hidxM
  rw [← hEvent] at hidxM
  have hhaltM : (M.replay M.init evsM)[k]? = some (.halt out) := by
    simpa [hm, hactM] using hidxM
  have hEq : ∀ i ≤ k, (M.replay M.init evsM)[i]? = (A.replay A.init evs)[i]? := by
    intro i hi
    by_cases hip : i < k
    · exact hEqBefore i hip
    · have hieq : i = k := by omega
      subst i
      exact hhaltM.trans hhalt.symm
  have hprogressK := hprogress psK psNext evA actM hm (by simp [hactM])
  have hklt : k < t := by omega
  have hbeforeM : ∀ i < k, ∃ b, (M.replay M.init evsM)[i]? = some (.send b) := by
    intro i hi
    obtain ⟨b, hb⟩ := hbefore i hi
    exact ⟨b, (hEq i (by omega)).trans hb⟩
  have hfind := jointRunFor_replayPrefix_findHalt
    hhaltM hbeforeM
  exact ⟨hEq, hklt, hfind⟩

/-- The replay inputs
padded by different numbers of empty events agree through the halt activation. -/
private theorem jointRunFor_replayPrefix_events
    {α : Type} (pre : List α) (a : α) {k n m : ℕ}
    (hn : k < n) (hm : k < m) :
    (pre ++ List.replicate n a).take (k + 1) =
      (pre ++ List.replicate m a).take (k + 1) := by
  rw [List.take_append, List.take_append, List.take_replicate, List.take_replicate]
  by_cases hpre : k + 1 ≤ pre.length
  · simp [Nat.sub_eq_zero_of_le hpre]
  · have hsub : k + 1 - pre.length ≤ n := by omega
    have hsub' : k + 1 - pre.length ≤ m := by omega
    rw [min_eq_left hsub, min_eq_left hsub']
/-- Realized parties interact as the abstract parties do: if the abstract run produces
`(π, x, y)` with fuel at most `4 t + 4` and each party's cost up to its first halt along its
replay is at most `t`, then the interaction of the descriptions with budget `t` produces
`(π, x, y)`. -/
theorem jointRunFor_eq_stepRun_of_realized {σ τ : Type}
    {A : PartyStep σ} {B : PartyStep τ}
    {dA dB : PartyDesc} {xA xB : List ℕ}
    {costA : σ → Option Bool → ℕ} {costB : τ → Option Bool → ℕ}
    {fuel t : ℕ} {π x y : List Bool}
    (hRA : A.RealizedBy dA xA costA) (hRB : B.RealizedBy dB xB costB)
    (hstep : stepRun A B fuel = some (π, x, y))
    (htA : A.haltCost costA fuel A.init
      ((none :: (oddBits π).map some) ++ List.replicate fuel none) ≤ t)
    (htB : B.haltCost costB fuel B.init
      (((evenBits π).map some) ++ List.replicate fuel none) ≤ t) :
    jointRunFor dA xA dB xB t = some (π, x, y) := by
  rcases hRA with ⟨RA, hRA₀, hRAs⟩
  rcases hRB with ⟨RB, hRB₀, hRBs⟩
  have hRealA : A.RealizedBy dA xA costA := ⟨RA, hRA₀, hRAs⟩
  have hRealB : B.RealizedBy dB xB costB := ⟨RB, hRB₀, hRBs⟩
  obtain ⟨hAc, hBc, hFindA, hFindB, hFirstA, hFirstB⟩ :=
    jointRunFor_abstractReplays hstep
  obtain ⟨kA, hkA, hhaltA, hbeforeA, hmsgA⟩ := hFirstA
  obtain ⟨kB, hkB, hhaltB, hbeforeB, hmsgB⟩ := hFirstB
  let evsA := (none :: (oddBits π).map some) ++ List.replicate fuel none
  let evsB := ((evenBits π).map some) ++ List.replicate fuel none
  let evsAt := (none :: (oddBits π).map some) ++ List.replicate t none
  let evsBt := ((evenBits π).map some) ++ List.replicate t none
  have hpreA0 := jointRunFor_replayPrefix
    (cost := costA) hRealA (t := t) (fuel := fuel) (k := kA) (evs := evsA)
    (evsM := evsA) (out := x) (by simpa [evsA] using htA) hkA rfl hhaltA hbeforeA
  have hpreB0 := jointRunFor_replayPrefix
    (cost := costB) hRealB (t := t) (fuel := fuel) (k := kB) (evs := evsB)
    (evsM := evsB) (out := y) (by simpa [evsB] using htB) hkB rfl hhaltB hbeforeB
  have hEvA : evsA.take (kA + 1) = evsAt.take (kA + 1) := by
    simpa [evsA, evsAt] using
      jointRunFor_replayPrefix_events
        (none :: (oddBits π).map some) none hkA (by omega)
  have hEvB : evsB.take (kB + 1) = evsBt.take (kB + 1) := by
    simpa [evsB, evsBt] using
      jointRunFor_replayPrefix_events
        ((evenBits π).map some) none hkB (by omega)
  have hpreA := jointRunFor_replayPrefix
    (cost := costA) hRealA (t := t) (fuel := fuel) (k := kA) (evs := evsA)
    (evsM := evsAt) (out := x) (by simpa [evsA] using htA) hkA hEvA hhaltA hbeforeA
  have hpreB := jointRunFor_replayPrefix
    (cost := costB) hRealB (t := t) (fuel := fuel) (k := kB) (evs := evsB)
    (evsM := evsBt) (out := y) (by simpa [evsB] using htB) hkB hEvB hhaltB hbeforeB
  rcases hpreA with ⟨heqA, hkAt, hfindA⟩
  rcases hpreB with ⟨heqB, hkBt, hfindB⟩
  have hFindAAbstract : (A.replay A.init evsA).findSome? PartyAct.haltOut? = some x := by
    simpa [evsA] using hFindA
  have hFindBAbstract : (B.replay B.init evsB).findSome? PartyAct.haltOut? = some y := by
    simpa [evsB] using hFindB
  have hFindABudget :
      List.findSome? PartyAct.haltOut?
        ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init evsAt) = some x := by
    simpa [evsAt] using hfindA
  have hFindBBudget :
      List.findSome? PartyAct.haltOut?
        ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init evsBt) = some y := by
    simpa [evsBt] using hfindB
  have hAcParts := hAc
  have hBcParts := hBc
  dsimp [aliceConsistentWith] at hAcParts
  dsimp [bobConsistentWith] at hBcParts
  rcases hAcParts with ⟨hASend, hAParity, _⟩
  rcases hBcParts with ⟨hBSend, hBParity, _⟩
  have hAc' : aliceConsistentWith (dA.toPartyStep xA t) t π := by
    change
      (∀ j (hj : 2 * j < π.length),
        ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init evsAt)[j]? =
          some (.send π[2 * j])) ∧
      (π.length % 2 = 0 →
        ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init evsAt)[π.length / 2]? =
          some (.halt ((List.findSome? PartyAct.haltOut?
            ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init evsAt)).getD []))) ∧
      (∃ k ≤ t, ∃ out,
        ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init evsAt)[k]? = some (.halt out) ∧
        ∀ i < k, ∃ b,
          ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init evsAt)[i]? = some (.send b))
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hjk := hmsgA j hj
      have h := heqA j (by omega)
      exact h.trans (by simpa [evsA] using hASend j hj)
    · intro hpar
      have hidx : π.length / 2 ≤ kA := by
        have hdiv := Nat.mod_add_div π.length 2
        have hlen : π.length = 2 * (π.length / 2) := by omega
        by_cases hz : π.length / 2 = 0
        · omega
        · have hpos : 1 ≤ π.length / 2 := by omega
          have hlast : 2 * (π.length / 2 - 1) < π.length := by omega
          have hmsg := hmsgA (π.length / 2 - 1) hlast
          omega
      have hEq := heqA (π.length / 2) (by omega)
      have hparity := hAParity hpar
      have hhalt : (A.replay A.init evsA)[π.length / 2]? = some (.halt x) := by
        have hparity' :
            (A.replay A.init evsA)[π.length / 2]? =
              some (.halt ((A.replay A.init evsA).findSome? PartyAct.haltOut? |>.getD [])) := by
          simpa [evsA] using hparity
        simp only [hFindAAbstract] at hparity'
        simpa using hparity'
      simpa [hFindABudget] using hEq.trans hhalt
    · refine ⟨kA, (by omega), x, ?_, ?_⟩
      · exact heqA kA (by omega) |>.trans hhaltA
      · intro i hi
        obtain ⟨b, hb⟩ := hbeforeA i hi
        exact ⟨b, (heqA i (by omega)).trans hb⟩
  have hBc' : bobConsistentWith (dB.toPartyStep xB t) t π := by
    change
      (∀ j (hj : 2 * j + 1 < π.length),
        ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init evsBt)[j]? =
          some (.send π[2 * j + 1])) ∧
      (π.length % 2 = 1 →
        ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init evsBt)[π.length / 2]? =
          some (.halt ((List.findSome? PartyAct.haltOut?
            ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init evsBt)).getD []))) ∧
      (∃ k ≤ t, ∃ out,
        ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init evsBt)[k]? = some (.halt out) ∧
        ∀ i < k, ∃ b,
          ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init evsBt)[i]? = some (.send b))
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hjk := hmsgB j hj
      have h := heqB j (by omega)
      exact h.trans (by simpa [evsB] using hBSend j hj)
    · intro hpar
      have hidx : π.length / 2 ≤ kB := by
        have hdiv := Nat.mod_add_div π.length 2
        have hlen : π.length = 2 * (π.length / 2) + 1 := by omega
        by_cases hz : π.length / 2 = 0
        · omega
        · have hpos : 1 ≤ π.length / 2 := by omega
          have hlast : 2 * (π.length / 2 - 1) + 1 < π.length := by omega
          have hmsg := hmsgB (π.length / 2 - 1) hlast
          omega
      have hEq := heqB (π.length / 2) (by omega)
      have hparity := hBParity hpar
      have hhalt : (B.replay B.init evsB)[π.length / 2]? = some (.halt y) := by
        have hparity' :
            (B.replay B.init evsB)[π.length / 2]? =
              some (.halt ((B.replay B.init evsB).findSome? PartyAct.haltOut? |>.getD [])) := by
          simpa [evsB] using hparity
        simp only [hFindBAbstract] at hparity'
        simpa using hparity'
      simpa [hFindBBudget] using hEq.trans hhalt
    · refine ⟨kB, (by omega), y, ?_, ?_⟩
      · exact heqB kB (by omega) |>.trans hhaltB
      · intro i hi
        obtain ⟨b, hb⟩ := hbeforeB i hi
        exact ⟨b, (heqB i (by omega)).trans hb⟩
  have hrun := stepRun_of_consistent (dA.toPartyStep xA t) (dB.toPartyStep xB t)
    (fuel := 4 * t + 4) (boundA := t) (boundB := t) (by omega) hAc' hBc'
  have hFindAForRun :
      List.findSome? PartyAct.haltOut?
        ((dA.toPartyStep xA t).replay (dA.toPartyStep xA t).init
          ((none :: (oddBits π).map some) ++ List.replicate t none)) = some x := by
    simpa [evsAt] using hFindABudget
  have hFindBForRun :
      List.findSome? PartyAct.haltOut?
        ((dB.toPartyStep xB t).replay (dB.toPartyStep xB t).init
          ((evenBits π).map some ++ List.replicate t none)) = some y := by
    simpa [evsBt] using hFindBBudget
  have hrun' : stepRun (dA.toPartyStep xA t) (dB.toPartyStep xB t) (4 * t + 4) =
      some (π, x, y) := by
    simpa only [hFindAForRun, hFindBForRun, Option.getD_some] using hrun
  rw [jointRunFor_eq_stepRun]
  exact hrun'


end Cslib.Kolmogorov
