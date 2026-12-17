/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.PartyCompiler
public import KolmogorovFrontier.InteractiveKC.Interpreter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import KolmogorovFrontier.Shared.IoPromise
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

/-!
# Normalization of key-agreement protocols

Two-way translation between machine-level protocols (`MachineProtocol`) and functional
alternating protocols (`AltProtocol`), preserving efficiency, keys, disagreement and security.

* A polynomial-time alternating protocol is compiled into a machine-level protocol with the same
  key exchange (and the same outcome on every coin pair).
* A machine-level protocol is turned into an alternating protocol by replaying each party alone
  on the bits received so far. Every message pair of the machine protocol becomes one frame of six
  bits (an activity flag, a zero and the bit, for each party), all frames after the first halt
  are zero, and keys are padded as `k ++ 1 0^(T - |k|)`. The new transcript is a fixed function of
  the old one, so key guessers transfer, and the keys have a fixed length.

Together these give a fixed-length polynomial-time protocol with negligible disagreement and
security whenever key agreement exists. The replay of a fixed party description is computable in
polynomial time; this uses that one computing step enlarges an encoded party state by at most a
constant.

## Main definitions

* `Cslib.Crypto.frameTranscript`, `Cslib.Crypto.padKey`: six-bit framing and key padding.
* `Cslib.Crypto.MachineProtocol.toAlt`: the alternating protocol of a machine protocol.

## Main results

* `Cslib.Kolmogorov.computableInPolyTime_partyDescReplay`: polynomial-time replay.
* `Cslib.Crypto.AltProtocol.exists_machineProtocol`: alternating protocols are machine
  protocols.
* `Cslib.Crypto.MachineProtocol.run_toAlt_eq`, `Cslib.Crypto.MachineProtocol.isPoly_toAlt`,
  `Cslib.Crypto.MachineProtocol.keyLength_toAlt`,
  `Cslib.Crypto.MachineProtocol.disagreement_toAlt`,
  `Cslib.Crypto.MachineProtocol.guessBound_toAlt`: properties of the translation.
* `Cslib.Crypto.KeyAgreementExists.exists_fixedLength`: a fixed-length protocol exists.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055).
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025).
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- A polynomial bound in the description length for the growth of a party-state encoding
in one computing step. -/
def partyGrowth (d : PartyDesc) : ℕ :=
  16 * (Turing.MultiTapeTM.Universal.descLen d + 4) ^ 2

private lemma length_ePartyState_partyComputeStep_le_partyGrowth_tape
    (D : ℕ) (t : Turing.MultiTapeTM.Universal.Tape)
    (a : Turing.MultiTapeTM.Universal.TapeAct)
    (hread : t.read.getD 0 ≤ D) (hwrite : (a.1.getD none).getD 0 ≤ D) :
    (Turing.MultiTapeTM.Universal.eTape (t.apply a)).length ≤
      (Turing.MultiTapeTM.Universal.eTape t).length + 4 * (D + 2) + 4 := by
  obtain ⟨head, left, right⟩ := t
  obtain ⟨write, move⟩ := a
  have hhead₁ := Turing.MultiTapeTM.length_encIntUnary_add_one_le head
  have hhead₂ := Turing.MultiTapeTM.length_encIntUnary_sub_one_le head
  have hhead₃ : (Turing.MultiTapeTM.encIntUnary head).length ≤
      (Turing.MultiTapeTM.encIntUnary (head - 1)).length + 1 := by
    simpa using Turing.MultiTapeTM.length_encIntUnary_add_one_le (head - 1)
  have hhead₄ : (Turing.MultiTapeTM.encIntUnary head).length ≤
      (Turing.MultiTapeTM.encIntUnary (head + 1)).length + 1 := by
    simpa using Turing.MultiTapeTM.length_encIntUnary_sub_one_le (head + 1)
  have hreadLen := Turing.MultiTapeTM.Universal.length_eSym_le hread
  have hwriteLen := Turing.MultiTapeTM.Universal.length_eSym_le hwrite
  cases write <;> cases move <;> cases left <;> cases right <;>
    simp only [Turing.MultiTapeTM.Universal.Tape.apply,
      Turing.MultiTapeTM.Universal.Tape.move,
      Turing.MultiTapeTM.Universal.Tape.write,
      Turing.MultiTapeTM.Universal.Tape.read, Option.elim,
      Turing.MultiTapeTM.Universal.eTape_apply, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encList_cons, List.length_append, Cslib.Encoding.length_delimit,
      Turing.MultiTapeTM.encList_nil, List.append_nil,
      Option.getD_some, Option.getD_none,
      Turing.MultiTapeTM.Universal.eSym, Turing.MultiTapeTM.encSilentOption_none,
      List.length_nil, List.tail_cons, List.tail_nil,
      List.headD_cons, List.headD_nil] at * <;> omega

private lemma length_ePartyState_partyComputeStep_le_partyGrowth_input
    (x : List ℕ) (p : ℕ) (m : SignType) :
    (Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.Universal.moveInput p
        (Turing.MultiTapeTM.Universal.inputSymbol x p) m)).length ≤
      (Turing.MultiTapeTM.encNat p).length + 1 := by
  rcases m with _ | _ | _
  · simp [Turing.MultiTapeTM.Universal.moveInput]
  · exact (Turing.MultiTapeTM.length_encNat_mono (Nat.sub_le p 1)).trans
      (Nat.le_add_right _ _)
  · simp only [Turing.MultiTapeTM.Universal.moveInput]
    split_ifs
    · exact Turing.MultiTapeTM.length_encNat_add_le p 1
    · omega

private lemma length_ePartyState_partyComputeStep_le_partyGrowth_tapes
    (D : ℕ) (ts : List Turing.MultiTapeTM.Universal.Tape)
    (as : List Turing.MultiTapeTM.Universal.TapeAct)
    (hread : ∀ t ∈ ts, t.read.getD 0 ≤ D)
    (hwrite : ∀ a ∈ as, (a.1.getD none).getD 0 ≤ D) :
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.Universal.eTape
      (Turing.MultiTapeTM.Universal.applyTapes ts as)).length ≤
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.Universal.eTape ts).length +
        2 * as.length * (4 * (D + 2) + 4) := by
  induction ts generalizing as with
  | nil => simp [Turing.MultiTapeTM.Universal.applyTapes]
  | cons t ts ih =>
    cases as with
    | nil => simp [Turing.MultiTapeTM.Universal.applyTapes]
    | cons a as =>
      have htape :=
        length_ePartyState_partyComputeStep_le_partyGrowth_tape D t a
          (hread t (by simp)) (hwrite a (by simp))
      have htail := ih as
        (fun t ht => hread t (List.mem_cons_of_mem _ ht))
        (fun a ha => hwrite a (List.mem_cons_of_mem _ ha))
      simp only [Turing.MultiTapeTM.Universal.applyTapes,
        Turing.MultiTapeTM.encList_cons, List.length_append, Cslib.Encoding.length_delimit]
        at htape htail ⊢
      simp only [List.length_cons] at htail ⊢
      nlinarith

private lemma length_ePartyState_partyComputeStep_le_partyGrowth_cfg
    (D : ℕ) (x : List ℕ) (c : Turing.MultiTapeTM.Universal.SCfg)
    (a : Turing.MultiTapeTM.Universal.Act)
    (hstate : a.state.getD 0 ≤ D)
    (hacts : a.workTapes.length ≤ D)
    (hread : ∀ t ∈ c.workTapes, t.read.getD 0 ≤ D)
    (hwrite : ∀ ta ∈ a.workTapes, (ta.1.getD none).getD 0 ≤ D) :
    (Turing.MultiTapeTM.Universal.eCfg (a.apply x c)).length ≤
      (Turing.MultiTapeTM.Universal.eCfg c).length +
        2 * (D + 1) + 2 + 2 * D * (4 * (D + 2) + 4) := by
  have hstateLen := Turing.MultiTapeTM.Universal.length_eSym_le hstate
  have hinput := length_ePartyState_partyComputeStep_le_partyGrowth_input
    x c.inputPos a.inputTape
  have htapes := length_ePartyState_partyComputeStep_le_partyGrowth_tapes
    D c.workTapes a.workTapes hread hwrite
  simp only [Turing.MultiTapeTM.Universal.Act.apply,
    Turing.MultiTapeTM.Universal.eCfg_apply, Turing.MultiTapeTM.length_encProd]
    at hstateLen hinput htapes ⊢
  nlinarith

private lemma length_ePartyState_partyComputeStep_le_partyGrowth_append
    {α : Type} (enc : α ↪ List Bool) (l : List α) (a : α) :
    (Turing.MultiTapeTM.encList enc (l ++ [a])).length ≤
      (Turing.MultiTapeTM.encList enc l).length + 2 * (enc a).length + 1 := by
  induction l with
  | nil => simp [Turing.MultiTapeTM.encList_cons, Turing.MultiTapeTM.encList_nil,
      Cslib.Encoding.length_delimit]
  | cons b l ih =>
    simp only [List.cons_append, Turing.MultiTapeTM.encList_cons, List.length_append,
      Cslib.Encoding.length_delimit] at ih ⊢
    omega

/-- One computing step enlarges an arbitrary party-state encoding by at most `partyGrowth d`. -/
theorem length_ePartyState_partyComputeStep_le_partyGrowth (d : PartyDesc) (x : List ℕ)
    (ps : PartyState) :
    (ePartyState (partyComputeStep d x ps)).length ≤ (ePartyState ps).length + partyGrowth d := by
  let D := Turing.MultiTapeTM.Universal.descLen d
  have hG : 1 ≤ partyGrowth d := by
    unfold partyGrowth
    nlinarith [Nat.zero_le (Turing.MultiTapeTM.Universal.descLen d)]
  cases hs : ps.cfg.state with
  | none =>
      simp [partyComputeStep, Turing.MultiTapeTM.Universal.step, hs,
        ePartyState_apply,
        Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      omega
  | some q =>
    cases hf : d.table.find? (fun entry => entry.1 = ps.cfg.key x q) with
    | none =>
        simp [partyComputeStep, Turing.MultiTapeTM.Universal.step, hs, hf,
          ePartyState_apply, Turing.MultiTapeTM.Universal.eCfg_apply,
          Turing.MultiTapeTM.Universal.eSym,
          Turing.MultiTapeTM.encSilentOption_none,
          Turing.MultiTapeTM.encSilentOption_some, Turing.MultiTapeTM.encUnary_apply,
          List.length_replicate]
        omega
    | some e =>
      have he : e ∈ d.table := List.mem_of_find?_eq_some hf
      have hpred := (List.find?_eq_some_iff_getElem.mp hf).1
      have hkey : e.1 = ps.cfg.key x q := by simpa using hpred
      have hkeyLen : (Turing.MultiTapeTM.Universal.eKey e.1).length ≤ D := by
        calc
          _ ≤ (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eKey
              Turing.MultiTapeTM.Universal.eAct (e.1, e.2)).length :=
                Turing.MultiTapeTM.length_le_encProd_left _ _ _
          _ ≤ (Turing.MultiTapeTM.encList
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eKey
                Turing.MultiTapeTM.Universal.eAct) d.table).length :=
                Turing.MultiTapeTM.length_le_encList_of_mem _ he
          _ ≤ D := by
                change _ ≤ Turing.MultiTapeTM.Universal.descLen d
                exact Turing.MultiTapeTM.Universal.eDesc_table_length_le d
      have hworkEq : e.1.work = ps.cfg.workTapes.map Turing.MultiTapeTM.Universal.Tape.read := by
        simpa [Turing.MultiTapeTM.Universal.SCfg.key] using
          congrArg Turing.MultiTapeTM.Universal.Key.work hkey
      have hworkLen :=
        (Turing.MultiTapeTM.Universal.eKey_work_length_le e.1).trans hkeyLen
      have hread : ∀ t ∈ ps.cfg.workTapes, t.read.getD 0 ≤ D := by
        intro t ht
        have hmem : t.read ∈ e.1.work := by
          rw [hworkEq]
          exact List.mem_map.mpr ⟨t, ht, rfl⟩
        exact (Turing.MultiTapeTM.Universal.getD_le_length_eSym t.read).trans
          ((Turing.MultiTapeTM.length_le_encList_of_mem
            Turing.MultiTapeTM.Universal.eSym hmem).trans hworkLen)
      have hwrite : ∀ ta ∈ e.2.workTapes, (ta.1.getD none).getD 0 ≤ D := by
        intro ta hta
        exact Turing.MultiTapeTM.Universal.write_le he hta
      have hacts : e.2.workTapes.length ≤ D := by
        calc
          _ ≤ (Turing.MultiTapeTM.encList Turing.MultiTapeTM.Universal.eTA
              e.2.workTapes).length :=
                Turing.MultiTapeTM.length_le_length_encList _ _
          _ ≤ (Turing.MultiTapeTM.Universal.eAct e.2).length :=
                Turing.MultiTapeTM.Universal.eAct_workTapes_length_le _
          _ ≤ D := by simpa [D] using Turing.MultiTapeTM.Universal.length_act_le he
      have hcfg := length_ePartyState_partyComputeStep_le_partyGrowth_cfg
        D x ps.cfg e.2 (Turing.MultiTapeTM.Universal.state_le he) hacts hread hwrite
      have hout : e.2.output.getD 0 ≤ D := Turing.MultiTapeTM.Universal.output_le he
      have houtAppend :
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
            (ps.out ++ e.2.output.elim [] (fun v => [v]))).length ≤
            (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary ps.out).length +
              2 * D + 1 := by
        have hAppend :
            (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
              (ps.out ++ e.2.output.elim [] (fun v => [v]))).length ≤
              (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary ps.out).length +
                2 * e.2.output.getD 0 + 1 := by
          cases ho : e.2.output with
          | none => simp
          | some v =>
              have h := length_ePartyState_partyComputeStep_le_partyGrowth_append
                Turing.MultiTapeTM.encUnary ps.out v
              simpa [ho, Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using h
        omega
      have hmain :
          (ePartyState (partyComputeStep d x ps)).length ≤
            (ePartyState ps).length +
              2 * (2 * (D + 1) + 2 + 2 * D * (4 * (D + 2) + 4)) +
                2 * (2 * D + 1) + 1 := by
        simp only [partyComputeStep, Turing.MultiTapeTM.Universal.step, hs, hf,
          ePartyState_apply, Turing.MultiTapeTM.length_encProd,
          Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
        nlinarith [hcfg, houtAppend]
      have hpoly :
          2 * (2 * (D + 1) + 2 + 2 * D * (4 * (D + 2) + 4)) +
              2 * (2 * D + 1) + 1 ≤ partyGrowth d := by
        unfold partyGrowth
        nlinarith [Nat.zero_le D]
      nlinarith [hmain, hpoly]

/-- One computing step of a fixed description enlarges the encoding of an arbitrary party state
by at most a constant. -/
theorem exists_length_ePartyState_partyComputeStep_le (d : PartyDesc) :
    ∃ G : ℕ, ∀ (x : List ℕ) (ps : PartyState),
      (ePartyState (partyComputeStep d x ps)).length ≤ (ePartyState ps).length + G :=
  ⟨partyGrowth d, length_ePartyState_partyComputeStep_le_partyGrowth d⟩

/-- The loop's guarded computing step is polynomial-time on the encoded input and an arbitrary
encoded party state. -/
private theorem computableInPolyTime_toPartyStep_guardedStep (d : PartyDesc) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState =>
        if isHandoffState p.2.cfg.state then p.2 else partyComputeStep d p.1 p.2)
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        ePartyState) ePartyState := by
  let enc := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) ePartyState
  have hstate : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState => p.2.cfg.state) enc
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encUnary) := by
    fun_prop
  have hnone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState => p.2.cfg.state.isNone) enc
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionIsNone hstate
  have hval : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState => p.2.cfg.state.getD 0) enc
      Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hstate
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have hone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState => p.2.cfg.state.getD 0 == 1) enc
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hval
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have htwo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState => p.2.cfg.state.getD 0 == 2) enc
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hval
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hcond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState =>
        p.2.cfg.state.isNone ||
          ((p.2.cfg.state.getD 0 == 1) || (p.2.cfg.state.getD 0 == 2)))
      enc Turing.MultiTapeTM.encBool := by
    exact hnone.bool_or' (hone.bool_or' htwo)
  have hcompute : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × PartyState => partyComputeStep d p.1 p.2) enc ePartyState := by
    exact computableInPolyTime_partyComputeStep
      (Turing.MultiTapeTM.ComputableInPolyTime.const d)
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hbranches := hcond.ite'
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _) hcompute
  refine hbranches.of_enc_eq ?_
  intro p
  cases h : p.2.cfg.state with
  | none => simp [isHandoffState]
  | some n =>
    cases n with
    | zero => simp [isHandoffState]
    | succ n =>
      cases n with
      | zero => simp [isHandoffState]
      | succ n =>
        cases n with
        | zero => simp [isHandoffState]
        | succ n => simp [isHandoffState]

/-- One guarded loop step increases the encoded party-state length by at most the fixed growth
bound. -/
private theorem computableInPolyTime_toPartyStep_guardedGrowth (d : PartyDesc)
    (x : List ℕ) (ps : PartyState) :
    (ePartyState (if isHandoffState ps.cfg.state then ps else partyComputeStep d x ps)).length ≤
      (ePartyState ps).length + partyGrowth d := by
  by_cases h : isHandoffState ps.cfg.state = true
  · simp only [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    exact length_ePartyState_partyComputeStep_le_partyGrowth d x ps

/-- Bounded growth computes the full universal-machine loop up to the remaining unary budget,
starting from the state with the event's resume state installed. -/
private theorem computableInPolyTime_toPartyStep_runState (d : PartyDesc) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ℕ × (List Bool × (PartyState × Option Bool)) =>
        partyRun d (inp.2.1.map Turing.MultiTapeTM.Universal.eBit)
          (inp.1 - inp.2.2.1.used)
          (setPartyStateVal inp.2.2.1 (resumeState inp.2.2.2)))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd ePartyState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))
      ePartyState := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd ePartyState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
  let par := fun inp : ℕ × (List Bool × (PartyState × Option Bool)) =>
    inp.2.1.map Turing.MultiTapeTM.Universal.eBit
  let count := fun inp : ℕ × (List Bool × (PartyState × Option Bool)) =>
    inp.1 - inp.2.2.1.used
  let init := fun inp : ℕ × (List Bool × (PartyState × Option Bool)) =>
    setPartyStateVal inp.2.2.1 (resumeState inp.2.2.2)
  let body := fun p : List ℕ × PartyState =>
    if isHandoffState p.2.cfg.state then p.2 else partyComputeStep d p.1 p.2
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime par encInput
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact Turing.MultiTapeTM.Universal.computableInPolyTime_map_eBit.comp (by fun_prop)
  have hcount : Turing.MultiTapeTM.ComputableInPolyTime count encInput
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hevent : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ℕ × (List Bool × (PartyState × Option Bool)) => inp.2.2.2)
      encInput (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
    fun_prop
  have hresume : Turing.MultiTapeTM.ComputableInPolyTime resumeState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.of_finite resumeState
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime init encInput ePartyState := by
    exact computableInPolyTime_setPartyStateVal (by fun_prop) (hresume.comp hevent)
  have hstep := computableInPolyTime_toPartyStep_guardedStep d
  have hgrowth : ∀ inp state,
      (ePartyState (body (par inp, state))).length ≤
        (ePartyState state).length + partyGrowth d := by
    intro inp state
    exact computableInPolyTime_toPartyStep_guardedGrowth d (par inp) state
  have hloop := Turing.MultiTapeTM.ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := par) (count := count) (init := init) (step := fun x ps => body (x, ps))
    hpar hcount hinit hstep (Turing.MultiTapeTM.PolyBounded.const (partyGrowth d)) hgrowth
  have hrunIter (x : List ℕ) (k : ℕ) (ps : PartyState) :
      partyRun d x k ps = (fun p => body (x, p))^[k] ps := by
    induction k generalizing ps with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      rw [show partyRun d x (k + 1) ps = partyRun d x k (body (x, ps)) by
        cases hs : ps.cfg.state with
        | none =>
          have hstay : ∀ j, partyRun d x j ps = ps := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih => simp [partyRun, hs]
          simp [partyRun, body, isHandoffState, hs, hstay]
        | some n =>
          cases n with
          | zero =>
            cases hres : (Turing.MultiTapeTM.Universal.step d x ps.cfg).2 <;>
              simp [partyRun, body, isHandoffState, hs, partyComputeStep, hres]
          | succ n =>
            cases n with
            | zero =>
              have hstay : ∀ j, partyRun d x j ps = ps := by
                intro j
                induction j with
                | zero => rfl
                | succ j ih => simp [partyRun, hs]
              simp [partyRun, body, isHandoffState, hs, hstay]
            | succ n =>
              cases n with
              | zero =>
                have hstay : ∀ j, partyRun d x j ps = ps := by
                  intro j
                  induction j with
                  | zero => rfl
                  | succ j ih => simp [partyRun, hs]
                simp [partyRun, body, isHandoffState, hs, hstay]
              | succ n =>
                cases hres : (Turing.MultiTapeTM.Universal.step d x ps.cfg).2 <;>
                  simp [partyRun, body, isHandoffState, hs, partyComputeStep, hres]]
      exact ih (body (x, ps))
  refine hloop.of_enc_eq ?_
  intro inp
  simpa only [par, count, init, body] using
    congrArg ePartyState (hrunIter (par inp) (count inp) (init inp))

/-- The action selected from a final party state is polynomial-time computable, including the
halt-output conversion. -/
private theorem computableInPolyTime_toPartyStep_action :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState =>
        match ps.cfg.state with
        | none => PartyAct.halt (ps.out.map (· != 0))
        | some 1 => PartyAct.send false
        | some 2 => PartyAct.send true
        | some _ => PartyAct.stuck)
      ePartyState encPartyAct := by
  let encState := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encUnary
  have hstate : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state) ePartyState encState := by
    fun_prop
  have hnone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state.isNone) ePartyState Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionIsNone hstate
  have hval : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state.getD 0) ePartyState Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hstate
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have hone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state.getD 0 == 1) ePartyState
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hval
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have htwo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state.getD 0 == 2) ePartyState
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hval
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.out.map (· != 0)) ePartyState Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.Universal.computableInPolyTime_map_ne_zero.comp (by fun_prop)
  have hhalt := computableInPolyTime_partyActHalt hout
  have hsendF := computableInPolyTime_partyActSend
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encIn := ePartyState) false)
  have hsendT := computableInPolyTime_partyActSend
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encIn := ePartyState) true)
  have hstuck : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : PartyState => PartyAct.stuck) ePartyState encPartyAct :=
    computableInPolyTime_partyActStuck
  have hrest := hone.ite' hsendF (htwo.ite' hsendT hstuck)
  have hresult := hnone.ite' hhalt hrest
  refine hresult.of_enc_eq ?_
  intro ps
  cases h : ps.cfg.state with
  | none => simp
  | some n =>
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ n => simp

/-- One activation of a fixed description, as a function of the budget, the binary input, the
party state and the event, is computable in polynomial time. -/
theorem computableInPolyTime_toPartyStep_step (d : PartyDesc) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ℕ × (List Bool × (PartyState × Option Bool)) =>
        (d.toPartyStep (inp.2.1.map Turing.MultiTapeTM.Universal.eBit) inp.1).step
          inp.2.2.1 inp.2.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd ePartyState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd ePartyState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
  have hrun := computableInPolyTime_toPartyStep_runState d
  have hact := computableInPolyTime_toPartyStep_action
  have hpair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ℕ × (List Bool × (PartyState × Option Bool)) =>
        (partyRun d (inp.2.1.map Turing.MultiTapeTM.Universal.eBit)
          (inp.1 - inp.2.2.1.used)
          (setPartyStateVal inp.2.2.1 (resumeState inp.2.2.2)),
         match (partyRun d (inp.2.1.map Turing.MultiTapeTM.Universal.eBit)
           (inp.1 - inp.2.2.1.used)
           (setPartyStateVal inp.2.2.1 (resumeState inp.2.2.2))).cfg.state with
         | none => PartyAct.halt ((partyRun d (inp.2.1.map Turing.MultiTapeTM.Universal.eBit)
             (inp.1 - inp.2.2.1.used)
             (setPartyStateVal inp.2.2.1 (resumeState inp.2.2.2))).out.map (· != 0))
         | some 1 => PartyAct.send false
         | some 2 => PartyAct.send true
         | some _ => PartyAct.stuck))
      encInput (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    exact hrun.prod (hact.comp hrun)
  refine hpair.of_enc_eq ?_
  intro inp
  apply congrArg (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
  let ps' := partyRun d (inp.2.1.map Turing.MultiTapeTM.Universal.eBit)
      (inp.1 - inp.2.2.1.used)
      (setPartyStateVal inp.2.2.1 (resumeState inp.2.2.2))
  change
    (match ps'.cfg.state with
      | none => (ps', PartyAct.halt (ps'.out.map (· != 0)))
      | some 1 => (ps', PartyAct.send false)
      | some 2 => (ps', PartyAct.send true)
      | some _ => (ps', PartyAct.stuck)) =
    (ps', match ps'.cfg.state with
      | none => PartyAct.halt (ps'.out.map (· != 0))
      | some 1 => PartyAct.send false
      | some 2 => PartyAct.send true
      | some _ => PartyAct.stuck)
  cases hs : ps'.cfg.state with
  | none => simp
  | some n =>
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ n => simp

private abbrev partyDescReplayInputEnc :
    (ℕ × (List Bool × List (Option Bool))) ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) )

private def partyDescReplayFoldInit (d : PartyDesc)
    (inp : ℕ × (List Bool × List (Option Bool))) : PartyState × List PartyAct :=
  ((d.toPartyStep (inp.2.1.map Turing.MultiTapeTM.Universal.eBit) inp.1).init, [])

private def partyDescReplayFoldStep (d : PartyDesc) (par : ℕ × List Bool)
    (acc : PartyState × List PartyAct) (ev : Option Bool) : PartyState × List PartyAct :=
  let (ps', act) :=
    (d.toPartyStep (par.2.map Turing.MultiTapeTM.Universal.eBit) par.1).step acc.1 ev
  (ps', acc.2 ++ [act])

private def partyDescReplayInv (d : PartyDesc)
    (inp : ℕ × (List Bool × List (Option Bool)))
    (consumed : List (Option Bool)) (acc : PartyState × List PartyAct) : Prop :=
  PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5)
      (inp.2.1.map Turing.MultiTapeTM.Universal.eBit).length
      (acc.1.used + consumed.length) acc.1 ∧
    acc.1.used ≤ inp.1 ∧
    acc.2.length = consumed.length ∧
    ∀ a ∈ acc.2, (encPartyAct a).length ≤ acc.1.out.length + 3

/-- The fold's single-event transition is polynomial-time, using the arbitrary-state activation
certificate and appending its action to the accumulated trace. -/
private theorem computableInPolyTime_partyDescReplay_transition (d : PartyDesc) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ((ℕ × List Bool) × (PartyState × List PartyAct)) × Option Bool =>
        partyDescReplayFoldStep d inp.1.1 inp.1.2 inp.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          (Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)))
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)) := by
  let encFoldIn := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)))
    (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
  let activationInput := fun inp : ((ℕ × List Bool) × (PartyState × List PartyAct)) × Option Bool =>
    (inp.1.1.1, (inp.1.1.2, (inp.1.2.1, inp.2)))
  have hroute : Turing.MultiTapeTM.ComputableInPolyTime activationInput encFoldIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd ePartyState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) := by
    fun_prop
  have hact := (computableInPolyTime_toPartyStep_step d).comp hroute
  have hstate : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ((ℕ × List Bool) × (PartyState × List PartyAct)) × Option Bool =>
        ((d.toPartyStep (inp.1.1.2.map Turing.MultiTapeTM.Universal.eBit) inp.1.1.1).step
          inp.1.2.1 inp.2).1) encFoldIn ePartyState := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst ePartyState encPartyAct).comp hact
  have hactVal : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ((ℕ × List Bool) × (PartyState × List PartyAct)) × Option Bool =>
        ((d.toPartyStep (inp.1.1.2.map Turing.MultiTapeTM.Universal.eBit) inp.1.1.1).step
          inp.1.2.1 inp.2).2) encFoldIn encPartyAct := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState encPartyAct).comp hact
  have hold : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ((ℕ × List Bool) × (PartyState × List PartyAct)) × Option Bool => inp.1.2.2)
      encFoldIn (Turing.MultiTapeTM.encList encPartyAct) := by
    fun_prop
  have hsingleton : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ((ℕ × List Bool) × (PartyState × List PartyAct)) × Option Bool =>
        [((d.toPartyStep (inp.1.1.2.map Turing.MultiTapeTM.Universal.eBit) inp.1.1.1).step
          inp.1.2.1 inp.2).2]) encFoldIn (Turing.MultiTapeTM.encList encPartyAct) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.cons'
      hactVal (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  have hacts := Turing.MultiTapeTM.ComputableInPolyTime.listAppend' hold hsingleton
  simpa [partyDescReplayFoldStep, encFoldIn] using
    (Turing.MultiTapeTM.ComputableInPolyTime.pair hstate hacts)

/-- Starting from a prefix satisfying `PartyInv`, one activation preserves the invariant with the
used-step count and consumed-prefix length advanced together. -/
private theorem computableInPolyTime_partyDescReplay_prefixInvariant (d : PartyDesc)
    (inp : ℕ × (List Bool × List (Option Bool)))
    (consumed : List (Option Bool)) (acc : PartyState × List PartyAct) (ev : Option Bool)
    (hprefix : consumed ++ [ev] <+: inp.2.2)
    (hinv : partyDescReplayInv d inp consumed acc) :
    partyDescReplayInv d inp (consumed ++ [ev])
      (partyDescReplayFoldStep d (inp.1, inp.2.1) acc ev) := by
  rcases hinv with ⟨hInv, hUsed, hActsLen, hActs⟩
  let x := inp.2.1.map Turing.MultiTapeTM.Universal.eBit
  let ps₀ : PartyState :=
    { acc.1 with cfg := { acc.1.cfg with state := some (resumeState ev) } }
  let n := inp.1 - acc.1.used
  let off := consumed.length + 1
  let ps' := partyRun d x n ps₀
  let act := match ps'.cfg.state with
    | none => PartyAct.halt (ps'.out.map (· != 0))
    | some 1 => PartyAct.send false
    | some 2 => PartyAct.send true
    | some _ => PartyAct.stuck
  have hopt : ∀ o : Option ℕ, o.elim [] (fun v => [v]) = o.toList := by
    intro o
    cases o <;> rfl
  have hresume : resumeState ev ≤ max (Turing.MultiTapeTM.Universal.descLen d) 5 := by
    cases ev with
    | none => exact le_trans le_rfl (Nat.le_max_right (Turing.MultiTapeTM.Universal.descLen d) 5)
    | some b =>
        cases b with
        | false => exact le_trans (by decide) (Nat.le_max_right
            (Turing.MultiTapeTM.Universal.descLen d) 5)
        | true => exact le_trans (by decide) (Nat.le_max_right
            (Turing.MultiTapeTM.Universal.descLen d) 5)
  have hStart : PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5)
      x.length (ps₀.used + off) ps₀ := by
    simpa [ps₀, x, off, Nat.add_assoc, setPartyStateVal] using
      partyInv_setState hresume hInv
  have hRunInv : ∀ (steps : ℕ) (s : PartyState),
      PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5) x.length
        (s.used + off) s →
      PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5) x.length
        ((partyRun d x steps s).used + off) (partyRun d x steps s) := by
    intro steps
    induction steps with
    | zero =>
        intro s hs
        simpa [partyRun] using hs
    | succ steps ih =>
        intro s hs
        cases hstate : s.cfg.state with
        | none => simpa [partyRun, hstate] using hs
        | some v =>
            cases v with
            | zero =>
                have hnext₀ := partyInv_computeStep (d := d)
                  (D := max (Turing.MultiTapeTM.Universal.descLen d) 5)
                  (Nat.le_max_left _ _) hs
                have hnext : PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5)
                    x.length ((partyComputeStep d x s).used + off)
                    (partyComputeStep d x s) := by
                  convert hnext₀ using 1; simp [partyComputeStep, hopt]; omega
                have hrec := ih (partyComputeStep d x s) hnext
                simpa [partyRun, hstate, partyComputeStep, hopt] using hrec
            | succ v =>
                cases v with
                | zero => simpa [partyRun, hstate] using hs
                | succ v =>
                    cases v with
                    | zero => simpa [partyRun, hstate] using hs
                    | succ v =>
                        have hnext₀ := partyInv_computeStep (d := d)
                          (D := max (Turing.MultiTapeTM.Universal.descLen d) 5)
                          (Nat.le_max_left _ _) hs
                        have hnext : PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5)
                            x.length ((partyComputeStep d x s).used + off)
                            (partyComputeStep d x s) := by
                          convert hnext₀ using 1; simp [partyComputeStep, hopt]; omega
                        have hrec := ih (partyComputeStep d x s) hnext
                        simpa [partyRun, hstate, partyComputeStep, hopt] using hrec
  have hRun := hRunInv n ps₀ hStart
  have hUsedRun := used_partyRun_le d x n ps₀
  have hUsed' : ps'.used ≤ inp.1 := by
    dsimp [ps', n] at hUsedRun ⊢
    have hsub : acc.1.used + (inp.1 - acc.1.used) = inp.1 := Nat.add_sub_of_le hUsed
    simpa [ps₀, hsub] using hUsedRun.2
  have hInv' : PartyInv (max (Turing.MultiTapeTM.Universal.descLen d) 5)
      x.length (ps'.used + (consumed ++ [ev]).length) ps' := by
    simpa [ps', off, List.length_append] using hRun
  have hOutMono : acc.1.out.length ≤ ps'.out.length := by
    have hmono : ∀ (steps : ℕ) (s : PartyState),
        s.out.length ≤ (partyRun d x steps s).out.length := by
      intro steps
      induction steps with
      | zero => intro s; simp [partyRun]
      | succ steps ih =>
          intro s
          cases hstate : s.cfg.state with
          | none => simp [partyRun, hstate]
          | some v =>
              cases v with
              | zero =>
                  have happend : s.out.length ≤ (partyComputeStep d x s).out.length := by
                    simp [partyComputeStep]
                  simpa [partyRun, hstate, partyComputeStep, hopt] using
                    happend.trans (ih (partyComputeStep d x s))
              | succ v =>
                  cases v with
                  | zero => simp [partyRun, hstate]
                  | succ v =>
                      cases v with
                      | zero => simp [partyRun, hstate]
                      | succ v =>
                          have happend : s.out.length ≤ (partyComputeStep d x s).out.length := by
                            simp [partyComputeStep]
                          simpa [partyRun, hstate, partyComputeStep, hopt] using
                            happend.trans (ih (partyComputeStep d x s))
    have h := hmono n ps₀
    simpa [ps', ps₀] using h
  have hActLen : (encPartyAct act).length ≤ ps'.out.length + 3 := by
    cases hstate : ps'.cfg.state with
    | none => simp [act, encPartyAct, encPartyActFun, hstate]
    | some v =>
        cases v with
        | zero => simp [act, encPartyAct, encPartyActFun, hstate]
        | succ v =>
            cases v with
            | zero => simp [act, encPartyAct, encPartyActFun, hstate]
            | succ v =>
                cases v with
                | zero => simp [act, encPartyAct, encPartyActFun, hstate]
                | succ v => simp [act, encPartyAct, encPartyActFun, hstate]
  have htransition :
      partyDescReplayFoldStep d (inp.1, inp.2.1) acc ev = (ps', acc.2 ++ [act]) := by
    cases hstate : ps'.cfg.state with
    | none => simp [partyDescReplayFoldStep, PartyDesc.toPartyStep, x, n, ps₀, ps', act, hstate]
    | some v =>
        cases v with
        | zero =>
            simp [partyDescReplayFoldStep, PartyDesc.toPartyStep, x, n, ps₀,
              ps', act, hstate]
        | succ v =>
            cases v with
            | zero =>
                simp [partyDescReplayFoldStep, PartyDesc.toPartyStep, x, n, ps₀,
                  ps', act, hstate]
            | succ v =>
                cases v with
                | zero =>
                    simp [partyDescReplayFoldStep, PartyDesc.toPartyStep, x, n, ps₀,
                      ps', act, hstate]
                | succ v =>
                    simp [partyDescReplayFoldStep, PartyDesc.toPartyStep, x, n, ps₀,
                      ps', act, hstate]
  rw [htransition]
  refine ⟨hInv', hUsed', ?_, ?_⟩
  · simp [hActsLen]
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact (hActs a ha).trans (Nat.add_le_add_right hOutMono 3)
    · exact hActLen

/-- The invariant bounds the encoded accumulator by one polynomial in the encoded replay input,
including the accumulated action list. -/
private theorem computableInPolyTime_partyDescReplay_accumulatorSize (d : PartyDesc) :
    ∃ q : Polynomial ℕ, ∀ (inp : ℕ × (List Bool × List (Option Bool)))
      (consumed : List (Option Bool)) (acc : PartyState × List PartyAct),
      consumed <+: inp.2.2 → partyDescReplayInv d inp consumed acc →
      (Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct) acc).length
        ≤ q.eval (partyDescReplayInputEnc inp).length := by
  let D := max (Turing.MultiTapeTM.Universal.descLen d) 5
  let C := 10000 * (D + 1) ^ 3
  let q : Polynomial ℕ := Polynomial.C C * (Polynomial.X + 1) ^ 2
  refine ⟨q, ?_⟩
  intro inp consumed acc hprefix hinv
  rcases hinv with ⟨hInv, hUsed, hActsLen, hActLen⟩
  let N := (partyDescReplayInputEnc inp).length
  let k := acc.1.used + consumed.length
  have hT : inp.1 ≤ N := by
    calc
      inp.1 = (Turing.MultiTapeTM.encUnary inp.1).length := by simp
      _ ≤ (partyDescReplayInputEnc inp).length :=
        Turing.MultiTapeTM.length_le_encProd_left _ _ inp
  have hW : inp.2.1.length ≤ N := by
    calc
      inp.2.1.length = (Turing.MultiTapeTM.encBits inp.2.1).length := by simp
      _ ≤ (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) inp.2).length :=
        Turing.MultiTapeTM.length_le_encProd_left _ _ inp.2
      _ ≤ (partyDescReplayInputEnc inp).length :=
        Turing.MultiTapeTM.length_le_encProd_right _ _ inp
  have hEvs : inp.2.2.length ≤ N := by
    calc
      inp.2.2.length ≤
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) inp.2.2).length :=
        Turing.MultiTapeTM.SizedListEncoding.length_le
          (encA := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
          (encL := Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) inp.2.2
      _ ≤ (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) inp.2).length :=
        Turing.MultiTapeTM.length_le_encProd_right _ _ inp.2
      _ ≤ (partyDescReplayInputEnc inp).length :=
        Turing.MultiTapeTM.length_le_encProd_right _ _ inp
  have hConsumed : consumed.length ≤ N := hprefix.length_le.trans hEvs
  have hX : (inp.2.1.map Turing.MultiTapeTM.Universal.eBit).length ≤ N := by
    simpa using hW
  have hk : k ≤ 2 * N := by dsimp [k]; omega
  have hStateLen := length_ePartyState_le hInv
  have hStateBound : (ePartyState acc.1).length ≤ 1000 * (D + 1) ^ 2 * (N + 1) := by
    calc
      (ePartyState acc.1).length ≤
          2 * cfgBound D (inp.2.1.map Turing.MultiTapeTM.Universal.eBit).length k + 1 +
            2 * (k * (2 * D + 1)) + 1 + k := by simpa [D, k] using hStateLen
      _ ≤ 2 * cfgBound D N (2 * N) + 1 + 2 * (2 * N * (2 * D + 1)) + 1 + 2 * N := by
        have hTape : tapeBound D k ≤ tapeBound D (2 * N) := by
          have hk2 := Nat.mul_le_mul_left 2 hk
          have hmul := Nat.mul_le_mul_right (2 * D + 3) hk2
          unfold tapeBound
          nlinarith
        have hcfg : cfgBound D (inp.2.1.map Turing.MultiTapeTM.Universal.eBit).length k ≤
            cfgBound D N (2 * N) := by
          unfold cfgBound
          gcongr
        gcongr
      _ ≤ 1000 * (D + 1) ^ 2 * (N + 1) := by
        simp only [cfgBound, tapeBound]
        nlinarith [Nat.zero_le (D ^ 2 * N), Nat.zero_le (D * N)]
  have hEachAct : ∀ a ∈ acc.2, (encPartyAct a).length ≤ k + 3 := by
    intro a ha
    have h := hActLen a ha
    have ho := hInv.out_len
    dsimp [k] at *
    omega
  have hActsEnc := Turing.MultiTapeTM.length_encList_le encPartyAct acc.2
    (b := k + 3) hEachAct
  have hActsBound :
      (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤ 20 * (N + 1) ^ 2 := by
    calc
      (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤ acc.2.length * (2 * (k + 3) + 1) :=
        hActsEnc
      _ ≤ N * (2 * (2 * N + 3) + 1) := by
        exact Nat.mul_le_mul (by simpa [hActsLen] using hConsumed) (by omega)
      _ ≤ 20 * (N + 1) ^ 2 := by nlinarith
  have hPairBound :
      (Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct) acc).length
        ≤ C * (N + 1) ^ 2 := by
    simp only [Turing.MultiTapeTM.length_encProd]
    have hL : 1 ≤ N + 1 := by omega
    have hD : 1 ≤ D + 1 := by omega
    have hDpow : (D + 1) ^ 2 ≤ (D + 1) ^ 3 := by
      calc
        (D + 1) ^ 2 = (D + 1) ^ 2 * 1 := by simp
        _ ≤ (D + 1) ^ 2 * (D + 1) := Nat.mul_le_mul_left _ hD
        _ = (D + 1) ^ 3 := by simp [pow_succ]
    have hNpow : N + 1 ≤ (N + 1) ^ 2 := by
      calc
        N + 1 = 1 * (N + 1) := by simp
        _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_right _ hL
        _ = (N + 1) ^ 2 := by simp [pow_succ]
    have hScaled := Nat.mul_le_mul hDpow hNpow
    have hScaled' := Nat.mul_le_mul_left 1000 hScaled
    have hDpow1 : 1 ≤ (D + 1) ^ 3 := one_le_pow_of_one_le hD 3
    have hNscaled := Nat.mul_le_mul_right ((N + 1) ^ 2) hDpow1
    have hNscaled' : (N + 1) ^ 2 ≤ (D + 1) ^ 3 * (N + 1) ^ 2 := by
      simpa using hNscaled
    calc
      2 * (ePartyState acc.1).length + 1 +
          (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
        2 * (1000 * (D + 1) ^ 2 * (N + 1)) + 1 + 20 * (N + 1) ^ 2 := by
          nlinarith [hStateBound, hActsBound]
      _ ≤ 2021 * (D + 1) ^ 3 * (N + 1) ^ 2 := by
          nlinarith [hScaled', hNscaled']
      _ ≤ C * (N + 1) ^ 2 := by
          dsimp [C]
          nlinarith [hDpow1]
  simpa [q, C, N, Polynomial.eval_mul, Polynomial.eval_pow] using hPairBound

/-- The replay of a fixed description on a list of events, as a function of the budget, the
binary input and the events, is computable in polynomial time. -/
theorem computableInPolyTime_partyDescReplay (d : PartyDesc) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ℕ × (List Bool × List (Option Bool)) =>
        let P := d.toPartyStep (inp.2.1.map Turing.MultiTapeTM.Universal.eBit) inp.1
        P.replay P.init inp.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))
      (Turing.MultiTapeTM.encList encPartyAct) := by
  let encIn := partyDescReplayInputEnc
  let encAcc := Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)
  let par := fun inp : ℕ × (List Bool × List (Option Bool)) => (inp.1, inp.2.1)
  let events := fun inp : ℕ × (List Bool × List (Option Bool)) => inp.2.2
  let init := partyDescReplayFoldInit d
  let step := fun (p : ℕ × List Bool) (acc : PartyState × List PartyAct)
      (ev : Option Bool) => partyDescReplayFoldStep d p acc ev
  let invariant := fun inp consumed acc => partyDescReplayInv d inp consumed acc
  obtain ⟨q, hq⟩ := computableInPolyTime_partyDescReplay_accumulatorSize d
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime par encIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    fun_prop
  have hevents : Turing.MultiTapeTM.ComputableInPolyTime events encIn
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
    fun_prop
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime init encIn encAcc := by
    unfold init partyDescReplayFoldInit
    have hc : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ℕ × (List Bool × List (Option Bool)) =>
          ((⟨Turing.MultiTapeTM.Universal.init d, [], 0⟩ : PartyState),
            ([] : List PartyAct)))
        encIn encAcc := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.pair
        (enc₁ := ePartyState) (enc₂ := Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (⟨Turing.MultiTapeTM.Universal.init d, [], 0⟩ : PartyState))
        (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List PartyAct))
    simpa [PartyDesc.toPartyStep] using hc
  have hstep := computableInPolyTime_partyDescReplay_transition d
  have hsize : Turing.MultiTapeTM.PolyBounded (fun inp => (encIn inp).length)
      (fun inp => q.eval (encIn inp).length) := by
    exact Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded
      (fun inp => (encIn inp).length)
      (Cslib.PolynomiallyBounded.polynomial_eval q)
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := par) (list := events) (init := init) (step := step) (invariant := invariant)
    (size := fun inp => q.eval (encIn inp).length)
    hpar hevents hinit hstep
    (by
      intro inp
      change partyDescReplayInv d inp [] (partyDescReplayFoldInit d inp)
      refine ⟨?_, by simp [partyDescReplayFoldInit, PartyDesc.toPartyStep],
        by simp [partyDescReplayFoldInit, PartyDesc.toPartyStep], ?_⟩
      · refine ⟨?_, by simp [partyDescReplayFoldInit, PartyDesc.toPartyStep],
          by simp [partyDescReplayFoldInit, PartyDesc.toPartyStep],
          by simp [partyDescReplayFoldInit, PartyDesc.toPartyStep]⟩
        exact Turing.MultiTapeTM.Universal.inv_mono_D (Nat.le_max_left _ _) le_rfl
          (Turing.MultiTapeTM.Universal.inv_init d
            (inp.2.1.map Turing.MultiTapeTM.Universal.eBit))
      · simp [partyDescReplayFoldInit, PartyDesc.toPartyStep]
    )
    (by
      intro inp consumed acc ev hprefix hinv
      exact computableInPolyTime_partyDescReplay_prefixInvariant d inp consumed acc ev
        hprefix hinv
    ) hsize
    (by
      intro inp consumed acc hprefix hinv
      exact hq inp consumed acc hprefix hinv
    )
  have hresult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp =>
        ((events inp).foldl (fun acc ev => step (par inp) acc ev) (init inp)).2)
      encIn (Turing.MultiTapeTM.encList encPartyAct) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState
      (Turing.MultiTapeTM.encList encPartyAct)).comp hfold.1
  have hfoldReplay : ∀ (P : PartyStep PartyState) (s : PartyState)
      (evs : List (Option Bool)) (acts : List PartyAct),
      (evs.foldl (fun (acc : PartyState × List PartyAct) ev =>
        let (s', act) := P.step acc.1 ev
        (s', acc.2 ++ [act])) (s, acts)).2 = acts ++ P.replay s evs := by
    intro P s evs
    induction evs generalizing s with
    | nil => intro acts; simp [PartyStep.replay]
    | cons ev evs ih =>
        intro acts
        simp only [List.foldl_cons]
        rw [ih (P.step s ev).1 (acts ++ [(P.step s ev).2])]
        simp [PartyStep.replay, List.append_assoc]
  refine hresult.of_enc_eq fun inp => ?_
  simpa [events, par, init, step, partyDescReplayFoldInit, partyDescReplayFoldStep] using
    congrArg (Turing.MultiTapeTM.encList encPartyAct)
      (hfoldReplay
        (d.toPartyStep (inp.2.1.map Turing.MultiTapeTM.Universal.eBit) inp.1)
        (d.toPartyStep (inp.2.1.map Turing.MultiTapeTM.Universal.eBit) inp.1).init
        inp.2.2 []).symm

/-- The self-delimiting code of a number is polynomial-time computable from its unary
encoding. -/
@[fun_prop]
theorem computableInPolyTime_sdNat_unary :
    Turing.MultiTapeTM.ComputableInPolyTime Cslib.Kolmogorov.sdNat
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => n.bits) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.natBits.comp
      Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => n.bits.length) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hbits
  have hlenBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => n.bits.length.bits) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.natBits.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hlen)
  have hsize : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => n.bits.length.bits.length)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hlenBits
  have hprefix : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => List.replicate (n.bits.length.bits.length) true)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact hsize.of_enc_eq fun n => by simp [Turing.MultiTapeTM.encUnary_apply]
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => false :: (n.bits.length.bits ++ n.bits))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
      (Turing.MultiTapeTM.ComputableInPolyTime.const false)
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hlenBits hbits)
  have hcode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => List.replicate (n.bits.length.bits.length) true ++
        false :: (n.bits.length.bits ++ n.bits))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hprefix hbody
  exact hcode.of_enc_eq fun n => by
    simp [Cslib.Kolmogorov.sdNat, Cslib.Kolmogorov.selfDelimitingCode,
      Nat.size_eq_bits_len]

end Cslib.Kolmogorov

namespace Cslib.Crypto

private abbrev exists_machineProtocol_full_State : Type :=
  (ℕ × List Bool) × List Bool

private def exists_machineProtocol_full_stateEnc :
    exists_machineProtocol_full_State ↪ List Bool :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits

private def exists_machineProtocol_full_init (w : List Bool) :
    exists_machineProtocol_full_State :=
  let (kBits, r) := Cslib.Kolmogorov.decodeSelfDelimiting w
  ((Turing.MultiTapeTM.ofBits kBits, r), [])

private def exists_machineProtocol_full_aliceF (Q : AltProtocol)
    (z : List Bool × (exists_machineProtocol_full_State × Option Bool)) :
    exists_machineProtocol_full_State × Cslib.Kolmogorov.PartyAct := by
  let s := z.2.1
  let κ := s.1.1
  let r := s.1.2
  let tr := s.2
  let tr' := match z.2.2 with | none => tr | some b => tr ++ [b]
  if h : tr'.length < Q.rounds κ then
    let b := Q.msgA κ [] r tr'
    exact (((κ, r), tr' ++ [b]), .send b)
  else
    exact (((κ, r), tr'), .halt (Q.outA κ [] r tr'))

private def exists_machineProtocol_full_bobF (Q : AltProtocol)
    (z : List Bool × (exists_machineProtocol_full_State × Option Bool)) :
    exists_machineProtocol_full_State × Cslib.Kolmogorov.PartyAct := by
  let s := z.2.1
  let κ := s.1.1
  let r := s.1.2
  let tr := s.2
  let tr' := match z.2.2 with | none => tr | some b => tr ++ [b]
  if h : tr'.length < Q.rounds κ then
    let b := Q.msgB κ [] r tr'
    exact (((κ, r), tr' ++ [b]), .send b)
  else
    exact (((κ, r), tr'), .halt (Q.outB κ [] r tr'))

private def exists_machineProtocol_full_aliceParty (Q : AltProtocol) (w : List Bool) :
    Cslib.Kolmogorov.PartyStep exists_machineProtocol_full_State where
  init := exists_machineProtocol_full_init w
  step s ev := exists_machineProtocol_full_aliceF Q (w, (s, ev))

private def exists_machineProtocol_full_bobParty (Q : AltProtocol) (w : List Bool) :
    Cslib.Kolmogorov.PartyStep exists_machineProtocol_full_State where
  init := exists_machineProtocol_full_init w
  step s ev := exists_machineProtocol_full_bobF Q (w, (s, ev))

private def exists_machineProtocol_full_aliceCost (p : Polynomial ℕ) (κ : ℕ)
    (r : List Bool) : (exists_machineProtocol_full_State ⊕ List Bool) →
      Option Bool → ℕ
  | .inl s, _ => p.eval (κ + r.length + (exists_machineProtocol_full_stateEnc s).length)
  | .inr _, _ => 15

private def exists_machineProtocol_full_bobCost (p : Polynomial ℕ) (κ : ℕ)
    (r : List Bool) : (exists_machineProtocol_full_State ⊕ List Bool) →
      Option Bool → ℕ
  | .inl s, _ => p.eval (κ + r.length + (exists_machineProtocol_full_stateEnc s).length)
  | .inr _, _ => 15

/-- The even-positioned bits of the alternating transcript are Alice's messages on the preceding
transcript prefix. -/
private theorem exists_machineProtocol_alice_replay_transcript
    (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) :
    let π := Q.transcript κ [] [] rA rB
    ∀ j (hj : 2 * j < π.length),
      π[2 * j]'(by omega) = Q.msgA κ [] rA (π.take (2 * j)) := by
  let step : List Bool → ℕ → List Bool := fun t i =>
    t ++ [if i % 2 = 0 then Q.msgA κ [] rA t else Q.msgB κ [] rB t]
  let F : ℕ → List Bool := fun n => (List.range n).foldl step []
  have hsucc (n : ℕ) : F (n + 1) = F n ++
      [if n % 2 = 0 then Q.msgA κ [] rA (F n) else Q.msgB κ [] rB (F n)] := by
    dsimp [F, step]
    rw [List.range_succ, List.foldl_append]
    simp
  have hlen (n : ℕ) : (F n).length = n := by
    induction n with
    | zero => simp [F, step]
    | succ n ih => rw [hsucc]; simp [ih]
  have hprefix : ∀ {n m : ℕ}, n ≤ m → F n <+: F m := by
    intro n m hnm
    induction m generalizing n with
    | zero =>
        have hn : n = 0 := by omega
        subst n
        exact List.prefix_refl _
    | succ m ih =>
        rw [hsucc]
        by_cases hle : n ≤ m
        · exact (ih hle).trans (List.prefix_append _ _)
        · have hn : n = m + 1 := by omega
          subst n
          rw [hsucc]
  change ∀ j (hj : 2 * j < (F (Q.rounds κ)).length),
    (F (Q.rounds κ))[2 * j]'(by omega) =
      Q.msgA κ [] rA ((F (Q.rounds κ)).take (2 * j))
  intro j hj
  have hjRounds : 2 * j < Q.rounds κ := by rw [hlen] at hj; exact hj
  have hjNext : 2 * j + 1 ≤ Q.rounds κ := by omega
  have hpre := hprefix hjNext
  have hjIdx : 2 * j < (F (2 * j + 1)).length := by rw [hlen]; omega
  have hget : (F (2 * j + 1))[2 * j]'hjIdx =
      (F (Q.rounds κ))[2 * j]'(by rw [hlen]; exact hjRounds) :=
    List.IsPrefix.getElem hpre hjIdx
  have hbit : (F (2 * j + 1))[2 * j]'hjIdx =
      Q.msgA κ [] rA (F (2 * j)) := by
    simp only [hsucc]
    rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  have htake : F (2 * j) = (F (Q.rounds κ)).take (2 * j) := by
    have h := List.prefix_iff_eq_take.mp (hprefix (Nat.le_of_lt hjRounds))
    rw [hlen] at h
    exact h
  calc
    (F (Q.rounds κ))[2 * j]'(by rw [hlen]; exact hjRounds) =
        (F (2 * j + 1))[2 * j]'hjIdx := hget.symm
    _ = Q.msgA κ [] rA (F (2 * j)) := hbit
    _ = Q.msgA κ [] rA ((F (Q.rounds κ)).take (2 * j)) := by rw [htake]

/-- Before Alice's activation `j`, her cached transcript is the prefix ending just before the
incoming Bob bit, with the final odd-round state included at the padding activation. -/
private theorem exists_machineProtocol_alice_replay_state
    (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) :
    let π := Q.transcript κ [] [] rA rB
    let R := Q.rounds κ
    let A := exists_machineProtocol_full_aliceParty Q
      (Cslib.Kolmogorov.sdNat κ ++ rA)
    let events := none :: (Cslib.Kolmogorov.oddBits π).map some
    (∀ j (hj : 2 * j < π.length),
      π[2 * j]'(by omega) = Q.msgA κ [] rA (π.take (2 * j))) →
    ∀ j, j ≤ (R + 1) / 2 →
      A.replayState A.init (events.take j) =
        ((κ, rA), π.take (min R (2 * j - 1))) := by
  intro π R A events hAlice
  have hlen : π.length = R := by
    dsimp [π, R]
    exact Q.length_transcript κ [] [] rA rB
  have hinit : A.init = ((κ, rA), []) := by
    change exists_machineProtocol_full_init (Cslib.Kolmogorov.sdNat κ ++ rA) = _
    simp [exists_machineProtocol_full_init, Cslib.Kolmogorov.sdNat,
      Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
      Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits]
  have heventsLen : events.length = 1 + π.length / 2 := by
    simp [events]
    omega
  have happend (s : exists_machineProtocol_full_State) (xs ys : List (Option Bool)) :
      A.replayState s (xs ++ ys) = A.replayState (A.replayState s xs) ys := by
    induction xs generalizing s with
    | nil => rfl
    | cons ev xs ih => exact ih ((A.step s ev).1)
  intro j
  induction j with
  | zero =>
      intro hj
      simp [hinit, Cslib.Kolmogorov.PartyStep.replayState]
  | succ j ih =>
      intro hj
      have hjprev : j ≤ (R + 1) / 2 := by omega
      have hjbound : j < (R + 1) / 2 := by omega
      have hround : 2 * j + 1 ≤ R := by omega
      have hidx : j < events.length := by
        rw [heventsLen, hlen]
        omega
      have htakeEvents : events.take (j + 1) = events.take j ++ [events[j]] :=
        List.take_succ_eq_append_getElem hidx
      rw [htakeEvents, happend A.init (events.take j) [events[j]], ih hjprev]
      cases j with
      | zero =>
          have hRpos : 0 < R := by omega
          have hπpos : 0 < π.length := by rw [hlen]; exact hRpos
          have hmsg := hAlice 0 (by omega : 2 * 0 < π.length)
          have hstep : A.step ((κ, rA), []) none =
              (((κ, rA), [π[0]]), .send π[0]) := by
            change exists_machineProtocol_full_aliceF Q
              (Cslib.Kolmogorov.sdNat κ ++ rA, (((κ, rA), []), none)) = _
            have hcond : ([] : List Bool).length < Q.rounds κ := by
              change 0 < R
              exact hRpos
            dsimp only [exists_machineProtocol_full_aliceF]
            rw [dite_eq_left hcond]
            simp [hmsg]
          have hprefix : π.take (min R 1) = [π[0]] := by
            rw [Nat.min_eq_right (by omega : 1 ≤ R)]
            have h := List.take_succ_eq_append_getElem hπpos
            simpa using h
          simpa [Cslib.Kolmogorov.PartyStep.replayState, events, hinit, hprefix] using
            congrArg Prod.fst hstep
      | succ m =>
          let j := m + 1
          have hmid : 2 * j - 1 ≤ R := by omega
          have htakeMid : min R (2 * j - 1) = 2 * j - 1 :=
            Nat.min_eq_right hmid
          have htakeNext : min R (2 * (j + 1) - 1) = 2 * j + 1 := by
            apply Nat.min_eq_right
            omega
          have hodd : m < (Cslib.Kolmogorov.oddBits π).length := by
            rw [Cslib.Kolmogorov.length_oddBits, hlen]
            omega
          have hoddIdx : 2 * m + 1 < π.length := by
            rw [hlen]
            omega
          have hEvent : events[j]'hidx = some π[2 * j - 1] := by
            have hget : events[j]'hidx = some π[2 * j - 1] := by
              simp only [j, events, List.getElem_cons_succ, List.getElem_map]
              rw [Cslib.Kolmogorov.getElem_oddBits π m hoddIdx]
              congr 2
            exact hget
          have htakeIn : π.take (2 * j - 1) ++ [π[2 * j - 1]] = π.take (2 * j) := by
            have hbit : 2 * j - 1 < π.length := by rw [hlen]; omega
            have h := List.take_succ_eq_append_getElem hbit
            rw [show (2 * j - 1) + 1 = 2 * j by omega] at h
            exact h.symm
          have htakeOut : π.take (2 * j) ++ [π[2 * j]] = π.take (2 * j + 1) := by
            have hbit : 2 * j < π.length := by rw [hlen]; omega
            have h := List.take_succ_eq_append_getElem hbit
            exact h.symm
          have hmsg := hAlice j (by rw [hlen]; omega)
          have hcond : (π.take (2 * j - 1) ++ [π[2 * j - 1]]).length <
              Q.rounds κ := by
            rw [htakeIn, List.length_take,
              Nat.min_eq_left (by rw [hlen]; omega)]
            change 2 * j < R
            omega
          have hstep : A.step ((κ, rA), π.take (2 * j - 1)) (some π[2 * j - 1]) =
              (((κ, rA), π.take (2 * j + 1)), .send π[2 * j]) := by
            change exists_machineProtocol_full_aliceF Q
              (Cslib.Kolmogorov.sdNat κ ++ rA,
                (((κ, rA), π.take (2 * j - 1)), some π[2 * j - 1])) = _
            dsimp only [exists_machineProtocol_full_aliceF]
            rw [dite_eq_left hcond, htakeIn, ← hmsg, htakeOut]
          rw [htakeMid, hEvent]
          simp only [Cslib.Kolmogorov.PartyStep.replayState]
          rw [hstep, htakeNext]

/-- For a fixed activation index, Alice reads the next odd transcript bit, sends the next even bit
when one remains, and otherwise halts with her output. -/
private theorem exists_machineProtocol_alice_activation
    (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) :
    let π := Q.transcript κ [] [] rA rB
    let R := Q.rounds κ
    let A := exists_machineProtocol_full_aliceParty Q
      (Cslib.Kolmogorov.sdNat κ ++ rA)
    let events := none :: (Cslib.Kolmogorov.oddBits π).map some
    let bound := (R + 1) / 2
    ∀ (i : ℕ) (hi : i ≤ bound),
    (∀ j (hj : 2 * j < π.length),
      π[2 * j]'(by omega) = Q.msgA κ [] rA (π.take (2 * j))) →
    (∀ j, j ≤ bound →
      A.replayState A.init (events.take j) =
        ((κ, rA), π.take (min R (2 * j - 1)))) →
      (A.replay A.init (events ++ List.replicate bound none))[i]? =
        if h : 2 * i < π.length then some (.send π[2 * i])
        else some (.halt (Q.outA κ [] rA π)) := by
  dsimp only
  intro i hi hAlice hState
  let π := Q.transcript κ [] [] rA rB
  let R := Q.rounds κ
  let A := exists_machineProtocol_full_aliceParty Q
    (Cslib.Kolmogorov.sdNat κ ++ rA)
  let events := none :: (Cslib.Kolmogorov.oddBits π).map some
  let bound := (R + 1) / 2
  have hlen : π.length = Q.rounds κ := by
    dsimp [π]
    exact Q.length_transcript κ [] [] rA rB
  have hEventsLen : events.length = 1 + π.length / 2 := by
    simp [events]
    omega
  have hReplayAction : ∀ (s : exists_machineProtocol_full_State)
      (evs : List (Option Bool)) (j : ℕ) (hj : j < evs.length),
      (A.replay s evs)[j]? =
        some ((A.step (A.replayState s (evs.take j)) (evs.get ⟨j, hj⟩)).2) := by
    intro s evs j hj
    induction j generalizing s evs with
    | zero =>
        cases evs with
        | nil => simp at hj
        | cons ev evs => simp [PartyStep.replay, PartyStep.replayState]
    | succ j ih =>
        cases evs with
        | nil => simp at hj
        | cons ev evs =>
            simp only [PartyStep.replay, PartyStep.replayState,
              List.getElem?_cons_succ, List.take_succ_cons]
            exact ih (A.step s ev).1 evs (by simpa using hj)
  have hPrefixAction (j : ℕ) (hj : j < events.length) :
      (A.replay A.init (events ++ List.replicate bound none))[j]? =
        some ((A.step (A.replayState A.init (events.take j)) (events.get ⟨j, hj⟩)).2) := by
    rw [PartyStep.replay_append]
    rw [List.getElem?_append_left (by simpa using hj)]
    exact hReplayAction A.init events j hj
  by_cases hiEvent : i < events.length
  · have hAct := hPrefixAction i hiEvent
    by_cases hi0 : i = 0
    · subst i
      have hstate : A.replayState A.init (events.take 0) = ((κ, rA), []) := by
        simpa using hState 0 (by omega)
      rw [hstate] at hAct
      have hget0 : events.get ⟨0, hiEvent⟩ = none := by simp [events]
      rw [hget0] at hAct
      have hstep : (A.step ((κ, rA), []) none).2 =
          if h : 0 < π.length then .send π[0]
          else .halt (Q.outA κ [] rA π) := by
        by_cases h : 0 < π.length
        · have hm := hAlice 0 h
          have hr : 0 < Q.rounds κ := by rw [← hlen]; exact h
          have hm' : Q.msgA κ [] rA [] = π[0] := by simpa [π] using hm.symm
          change (exists_machineProtocol_full_aliceF Q
            (Cslib.Kolmogorov.sdNat κ ++ rA, (((κ, rA), []), none))).2 = _
          rw [dite_eq_left h]
          simp [exists_machineProtocol_full_aliceF, hr, hm']
        · have hzero : π.length = 0 := by omega
          have hr : ¬ 0 < Q.rounds κ := by rw [← hlen]; exact h
          have hπnil : π = [] := List.eq_nil_of_length_eq_zero hzero
          change (exists_machineProtocol_full_aliceF Q
            (Cslib.Kolmogorov.sdNat κ ++ rA, (((κ, rA), []), none))).2 = _
          rw [dite_eq_right h]
          simp [exists_machineProtocol_full_aliceF, hr, hπnil]
      change (A.replay A.init (events ++ List.replicate bound none))[0]? =
        if h : 0 < π.length then some (.send π[0])
        else some (.halt (Q.outA κ [] rA π))
      have hsome : some (if h : 0 < π.length then .send π[0]
          else .halt (Q.outA κ [] rA π)) =
          if h : 0 < π.length then some (PartyAct.send π[0])
          else some (PartyAct.halt (Q.outA κ [] rA π)) := by
        by_cases h : 0 < π.length <;> simp [h]
      exact hAct.trans ((congrArg some hstep).trans hsome)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hjEvent : j + 1 < events.length := hiEvent
      have hjOdd : 2 * j + 1 < π.length := by
        rw [hEventsLen, hlen] at hjEvent
        omega
      have hbit : events[j + 1] = some π[2 * j + 1] := by
        simp only [events, List.getElem_cons_succ, List.getElem_map]
        rw [Cslib.Kolmogorov.getElem_oddBits π j hjOdd]
      have hgetbit : events.get ⟨j + 1, hjEvent⟩ = some π[2 * j + 1] := by
        simpa [List.get_eq_getElem] using hbit
      have hstate : A.replayState A.init (events.take (j + 1)) =
          ((κ, rA), π.take (2 * j + 1)) := by
        have h := hState (j + 1) (by omega)
        have hidx : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [hidx] at h
        have hmin : min (Q.rounds κ) (2 * j + 1) = 2 * j + 1 := by
          apply Nat.min_eq_right
          rw [← hlen]
          omega
        rw [hmin] at h
        simpa [A, π, events] using h
      have htake : π.take (2 * j + 1) ++ [π[2 * j + 1]] =
          π.take (2 * (j + 1)) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
          List.take_succ_eq_append_getElem hjOdd]
      rw [hstate, hgetbit] at hAct
      have hstep : (A.step (((κ, rA), π.take (2 * j + 1)))
          (some π[2 * j + 1])).2 =
          if h : 2 * (j + 1) < π.length then
            .send π[2 * (j + 1)]
          else .halt (Q.outA κ [] rA π) := by
        by_cases hsend : 2 * (j + 1) < π.length
        · have hm := hAlice (j + 1) hsend
          have hr : 2 * (j + 1) < Q.rounds κ := by rw [← hlen]; exact hsend
          change (exists_machineProtocol_full_aliceF Q
            (Cslib.Kolmogorov.sdNat κ ++ rA,
              (((κ, rA), π.take (2 * j + 1)), some π[2 * j + 1]))).2 = _
          have hm' : Q.msgA κ [] rA (π.take (2 * (j + 1))) = π[2 * (j + 1)] := by
            simpa [π] using hm.symm
          rw [dite_eq_left hsend]
          simp [exists_machineProtocol_full_aliceF, htake, hr, hm']
        · have hidx : 2 * (j + 1) = π.length := by omega
          have hr : 2 * (j + 1) = Q.rounds κ := by rw [← hlen]; exact hidx
          have htakeRound : π.take (Q.rounds κ) = π := by
            rw [← hlen]
            exact List.take_length
          change (exists_machineProtocol_full_aliceF Q
            (Cslib.Kolmogorov.sdNat κ ++ rA,
              (((κ, rA), π.take (2 * j + 1)), some π[2 * j + 1]))).2 = _
          rw [dite_eq_right hsend]
          simp [exists_machineProtocol_full_aliceF, htake, hidx, hlen,
            htakeRound]
      change (A.replay A.init (events ++ List.replicate bound none))[j + 1]? =
        if h : 2 * (j + 1) < π.length then some (.send π[2 * (j + 1)])
        else some (.halt (Q.outA κ [] rA π))
      have hsome : some (if h : 2 * (j + 1) < π.length then
          PartyAct.send π[2 * (j + 1)] else PartyAct.halt (Q.outA κ [] rA π)) =
          if h : 2 * (j + 1) < π.length then some (PartyAct.send π[2 * (j + 1)])
          else some (PartyAct.halt (Q.outA κ [] rA π)) := by
        by_cases h : 2 * (j + 1) < π.length <;> simp [h]
      exact hAct.trans ((congrArg some hstep).trans hsome)
  · have hiEq : i = events.length := by
      have hnot : events.length ≤ i := Nat.le_of_not_gt hiEvent
      rw [hEventsLen, hlen] at hnot
      rw [← hlen] at hi
      omega
    have hlenOdd : π.length = 2 * i - 1 := by
      have hEqLen : i = 1 + π.length / 2 := hiEq.trans hEventsLen
      rw [← hlen] at hi
      omega
    have hStateEnd : A.replayState A.init events = ((κ, rA), π) := by
      have h := hState i (by omega)
      have hilen : i = (none :: (Cslib.Kolmogorov.oddBits π).map some).length := by
        simpa [events] using hiEq
      have hidx : min (Q.rounds κ) (2 * i - 1) = π.length := by
        rw [← hlen]
        omega
      rw [hidx, hilen, List.take_length] at h
      simpa [A, π, events] using h
    have hiPos : 0 < i := by rw [hiEq, hEventsLen]; omega
    have hboundPos : 0 < bound := lt_of_lt_of_le hiPos hi
    have hPadAction :
        (A.replay (A.replayState A.init events) (List.replicate bound none))[0]? =
          some ((A.step (A.replayState A.init events) none).2) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hboundPos)
      rw [hm]
      rfl
    have hfull :
        (A.replay A.init (events ++ List.replicate bound none))[i]? =
          some ((A.step (A.replayState A.init events) none).2) := by
      rw [PartyStep.replay_append]
      rw [List.getElem?_append_right (by simp [PartyStep.length_replay, hiEq])]
      rw [show i - (A.replay A.init events).length = 0 by
        simp [hiEq, PartyStep.length_replay]]
      exact hPadAction
    rw [hStateEnd] at hfull
    have hstep : (A.step ((κ, rA), π) none).2 =
        .halt (Q.outA κ [] rA π) := by
      change (exists_machineProtocol_full_aliceF Q
        (Cslib.Kolmogorov.sdNat κ ++ rA, (((κ, rA), π), none))).2 = _
      simp [exists_machineProtocol_full_aliceF, hlen]
    have hnot : ¬ 2 * i < π.length := by omega
    simpa [π, events, bound, R, A, hnot] using hfull.trans (congrArg some hstep)

/-- If a replay has only sends before a halt at index `k`, its first halting output is the output
at that index. -/
private theorem exists_machineProtocol_alice_first_halt
    {acts : List Cslib.Kolmogorov.PartyAct} {k : ℕ} {out : List Bool}
    (hhalt : acts[k]? = some (.halt out))
    (hsend : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    acts.findSome? Cslib.Kolmogorov.PartyAct.haltOut? = some out := by
  induction k generalizing acts with
  | zero =>
      cases acts with
      | nil => simp at hhalt
      | cons a acts =>
          have ha : a = .halt out := by simpa using hhalt
          subst a
          rfl
  | succ k ih =>
      cases acts with
      | nil => simp at hhalt
      | cons a acts =>
          obtain ⟨b, hb⟩ := hsend 0 (by omega)
          have ha : a = .send b := by simpa using hb
          subst a
          have hhalt' : acts[k]? = some (.halt out) := by simpa using hhalt
          have hsend' : ∀ i < k, ∃ b, acts[i]? = some (.send b) := by
            intro i hi
            obtain ⟨b, hb⟩ := hsend (i + 1) (by omega)
            exact ⟨b, by simpa using hb⟩
          simpa [Cslib.Kolmogorov.PartyAct.haltOut?, List.findSome?] using ih hhalt' hsend'

/-- Alice's cached activation party replays her messages of the alternating transcript and halts
with her output. -/
private theorem exists_machineProtocol_alice_replay
    (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) :
    let π := Q.transcript κ [] [] rA rB
    let R := Q.rounds κ
    let A := exists_machineProtocol_full_aliceParty Q
      (Cslib.Kolmogorov.sdNat κ ++ rA)
    let bound := (R + 1) / 2
    Cslib.Kolmogorov.aliceConsistentWith A bound π ∧
      (A.replay A.init ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
        List.replicate bound none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? =
          some (Q.outA κ [] rA π) := by
  let π := Q.transcript κ [] [] rA rB
  let R := Q.rounds κ
  let A := exists_machineProtocol_full_aliceParty Q
    (Cslib.Kolmogorov.sdNat κ ++ rA)
  let bound := (R + 1) / 2
  let acts := A.replay A.init
    ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++ List.replicate bound none)
  have hlen : π.length = R := by
    dsimp [π, R]
    exact Q.length_transcript κ [] [] rA rB
  have hAlice :=
    exists_machineProtocol_alice_replay_transcript
      Q κ rA rB
  have hState :=
    exists_machineProtocol_alice_replay_state
      Q κ rA rB hAlice
  have hAct : ∀ i, i ≤ bound →
      acts[i]? = if h : 2 * i < π.length then some (.send π[2 * i])
        else some (.halt (Q.outA κ [] rA π)) := by
    intro i hi
    simpa [acts, A, bound, R, π] using
      exists_machineProtocol_alice_activation
        Q κ rA rB i (by simpa [bound, R] using hi) hAlice
        (by simpa [bound, R] using hState)
  have hhalt : acts[bound]? = some (.halt (Q.outA κ [] rA π)) := by
    have hnot : ¬ 2 * bound < π.length := by
      rw [hlen]
      dsimp [bound]
      omega
    have h := hAct bound le_rfl
    simpa only [dite_eq_right hnot] using h
  have hprior : ∀ i < bound, ∃ b, acts[i]? = some (.send b) := by
    intro i hi
    have hlt : 2 * i < π.length := by
      rw [hlen]
      dsimp [bound] at hi
      omega
    have h := hAct i (by omega)
    simp only [dite_eq_left hlt] at h
    exact ⟨π[2 * i]'hlt, h⟩
  have hfind :=
    exists_machineProtocol_alice_first_halt
      hhalt hprior
  have hcons : Cslib.Kolmogorov.aliceConsistentWith A bound π := by
    change
      (∀ j (hj : 2 * j < π.length), acts[j]? = some (.send π[2 * j])) ∧
      (π.length % 2 = 0 →
        acts[π.length / 2]? =
          some (.halt (acts.findSome? Cslib.Kolmogorov.PartyAct.haltOut? |>.getD []))) ∧
      ∃ k ≤ bound, ∃ out, acts[k]? = some (.halt out) ∧
        ∀ i < k, ∃ b, acts[i]? = some (.send b)
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have hjb : j ≤ bound := by
        rw [hlen] at hj
        dsimp [bound]
        omega
      have h := hAct j hjb
      simpa only [dite_eq_left hj] using h
    · intro heven
      have hindex : π.length / 2 = bound := by
        rw [hlen]
        dsimp [bound]
        omega
      rw [hindex, hfind]
      exact hhalt
    · exact ⟨bound, le_rfl, Q.outA κ [] rA π, by simpa [acts] using hhalt, hprior⟩
  change Cslib.Kolmogorov.aliceConsistentWith A bound π ∧
    acts.findSome? Cslib.Kolmogorov.PartyAct.haltOut? = some (Q.outA κ [] rA π)
  exact ⟨hcons, hfind⟩

private theorem exists_machineProtocol_bob_transcript_bit
    (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) (p : ℕ)
    (hp : p < (Q.transcript κ [] [] rA rB).length) :
    (Q.transcript κ [] [] rA rB)[p] =
      if p % 2 = 0 then Q.msgA κ [] rA ((Q.transcript κ [] [] rA rB).take p)
      else Q.msgB κ [] rB ((Q.transcript κ [] [] rA rB).take p) := by
  let step : List Bool → ℕ → List Bool := fun t i =>
    t ++ [if i % 2 = 0 then Q.msgA κ [] rA t else Q.msgB κ [] rB t]
  let F : ℕ → List Bool := fun n => (List.range n).foldl step []
  have hsucc (n : ℕ) : F (n + 1) = F n ++
      [if n % 2 = 0 then Q.msgA κ [] rA (F n) else Q.msgB κ [] rB (F n)] := by
    dsimp [F, step]
    rw [List.range_succ, List.foldl_append]
    simp
  have hlen (n : ℕ) : (F n).length = n := by
    induction n with
    | zero => simp [F, step]
    | succ n ih => rw [hsucc]; simp [ih]
  have hprefix : ∀ {n m : ℕ}, n ≤ m → F n <+: F m := by
    intro n m hnm
    induction m generalizing n with
    | zero =>
        have hn : n = 0 := by omega
        subst n
        exact List.prefix_refl _
    | succ m ih =>
        rw [hsucc]
        by_cases hle : n ≤ m
        · exact (ih hle).trans (List.prefix_append _ _)
        · have hn : n = m + 1 := by omega
          subst n
          rw [hsucc]
  change p < (F (Q.rounds κ)).length at hp
  have hpRounds : p < Q.rounds κ := by rw [hlen] at hp; exact hp
  change (F (Q.rounds κ))[p] =
    if p % 2 = 0 then Q.msgA κ [] rA ((F (Q.rounds κ)).take p)
    else Q.msgB κ [] rB ((F (Q.rounds κ)).take p)
  have hpnext : p + 1 ≤ Q.rounds κ := by omega
  have hpre : F (p + 1) <+: F (Q.rounds κ) := hprefix hpnext
  have hpidx : p < (F (p + 1)).length := by rw [hlen]; omega
  have hTidx : p < (F (Q.rounds κ)).length := by rw [hlen]; exact hpRounds
  have hget : (F (p + 1))[p]'hpidx = (F (Q.rounds κ))[p]'hTidx :=
    List.IsPrefix.getElem hpre hpidx
  have hbit : (F (p + 1))[p]'hpidx =
      if p % 2 = 0 then Q.msgA κ [] rA (F p) else Q.msgB κ [] rB (F p) := by
    simp only [hsucc]
    rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  have htake : F p = (F (Q.rounds κ)).take p := by
    have h := List.prefix_iff_eq_take.mp (hprefix (Nat.le_of_lt hpRounds))
    rw [hlen] at h
    exact h
  calc
    (F (Q.rounds κ))[p]'hTidx = (F (p + 1))[p]'hpidx := hget.symm
    _ = if p % 2 = 0 then Q.msgA κ [] rA (F p) else Q.msgB κ [] rB (F p) := hbit
    _ = if p % 2 = 0 then Q.msgA κ [] rA ((F (Q.rounds κ)).take p)
        else Q.msgB κ [] rB ((F (Q.rounds κ)).take p) := by rw [htake]

private theorem exists_machineProtocol_bob_replay_state_append
    {σ : Type} (P : Cslib.Kolmogorov.PartyStep σ) (s : σ)
    (evs₁ evs₂ : List (Option Bool)) :
    P.replayState s (evs₁ ++ evs₂) =
      P.replayState (P.replayState s evs₁) evs₂ := by
  induction evs₁ generalizing s with
  | nil => simp [Cslib.Kolmogorov.PartyStep.replayState]
  | cons ev evs ih =>
      simp only [List.cons_append, Cslib.Kolmogorov.PartyStep.replayState]
      exact ih (P.step s ev).1

private theorem exists_machineProtocol_bob_replay_action
    {σ : Type} (P : Cslib.Kolmogorov.PartyStep σ) (s : σ)
    (events : List (Option Bool)) (i : ℕ) (hi : i < events.length) :
    (P.replay s events)[i]? =
      some ((P.step (P.replayState s (events.take i)) events[i]).2) := by
  induction i generalizing s events with
  | zero =>
      cases events with
      | nil => simp at hi
      | cons ev events => simp [Cslib.Kolmogorov.PartyStep.replay,
          Cslib.Kolmogorov.PartyStep.replayState]
  | succ i ih =>
      cases events with
      | nil => simp at hi
      | cons ev events =>
          simp only [Cslib.Kolmogorov.PartyStep.replay,
            Cslib.Kolmogorov.PartyStep.replayState, List.getElem?_cons_succ,
            List.take_succ_cons]
          exact ih (P.step s ev).1 events (by simpa using hi)

private theorem exists_machineProtocol_bob_find_some
    {acts : List Cslib.Kolmogorov.PartyAct} {k : ℕ} {out : List Bool}
    (hhalt : acts[k]? = some (.halt out))
    (hsend : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    acts.findSome? Cslib.Kolmogorov.PartyAct.haltOut? = some out := by
  induction acts generalizing k with
  | nil => simp at hhalt
  | cons act acts ih =>
      cases k with
      | zero =>
          have h : act = .halt out := by simpa using hhalt
          subst act
          simp [List.findSome?_cons, Cslib.Kolmogorov.PartyAct.haltOut?]
      | succ k =>
          have hfirst : ∃ b, some act = some (.send b) := by
            simpa using hsend 0 (by omega)
          obtain ⟨b, hb⟩ := hfirst
          have hact : act = .send b := by simpa using hb
          have htailHalt : acts[k]? = some (.halt out) := by simpa using hhalt
          have htailSend : ∀ i < k, ∃ b, acts[i]? = some (.send b) := by
            intro i hi
            obtain ⟨b, h⟩ := hsend (i + 1) (by omega)
            exact ⟨b, by simpa using h⟩
          simpa [List.findSome?_cons, Cslib.Kolmogorov.PartyAct.haltOut?, hact] using
            ih htailHalt htailSend

/-- When the transcript has positive length, Bob's cached activation party replays his messages
and halts with his output. -/
private theorem exists_machineProtocol_bob_replay
    (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) (hR : 0 < Q.rounds κ) :
    let π := Q.transcript κ [] [] rA rB
    let R := Q.rounds κ
    let B := exists_machineProtocol_full_bobParty Q
      (Cslib.Kolmogorov.sdNat κ ++ rB)
    let bound := R / 2
    Cslib.Kolmogorov.bobConsistentWith B bound π ∧
      (B.replay B.init (((Cslib.Kolmogorov.evenBits π).map some) ++
        List.replicate bound none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? =
          some (Q.outB κ [] rB π) := by
  let π := Q.transcript κ [] [] rA rB
  let R := Q.rounds κ
  let B := exists_machineProtocol_full_bobParty Q
    (Cslib.Kolmogorov.sdNat κ ++ rB)
  let bound := R / 2
  let events := ((Cslib.Kolmogorov.evenBits π).map some) ++
    List.replicate bound none
  let acts := B.replay B.init events
  have hπlen : π.length = R := by
    dsimp [π, R]
    exact Cslib.Crypto.AltProtocol.length_transcript Q κ [] [] rA rB
  have hRoundEq : R = Q.rounds κ := rfl
  have hboundLt : bound < R := by change R / 2 < R; omega
  have hEventsLen : events.length = R := by
    dsimp [events]
    rw [List.length_append, List.length_map, Cslib.Kolmogorov.length_evenBits, hπlen]
    simp only [List.length_replicate]
    change (R + 1) / 2 + R / 2 = R
    omega
  have hEvenIndex : ∀ j, j < bound → j < (Cslib.Kolmogorov.evenBits π).length := by
    intro j hj
    rw [Cslib.Kolmogorov.length_evenBits, hπlen]
    omega
  have hEvent : ∀ j (hj : j < bound),
      events[j]'(by
        rw [hEventsLen]
        change j < R / 2 at hj
        omega) = some π[2 * j] := by
    intro j hj
    have hidx := hEvenIndex j hj
    have hidxEvents : j < events.length := by rw [hEventsLen]; omega
    have hbitIdx : 2 * j < π.length := by
      rw [hπlen]
      change j < R / 2 at hj
      omega
    have hget : events[j]? = some (some π[2 * j]) := by
      dsimp [events]
      rw [List.getElem?_append_left (by simpa using hidx)]
      simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some]
      rw [Cslib.Kolmogorov.getElem_evenBits π j hbitIdx]
    rw [List.getElem?_eq_getElem hidxEvents] at hget
    exact Option.some.inj hget
  have hState : ∀ j, j ≤ bound →
      B.replayState B.init (events.take j) = ((κ, rB), π.take (2 * j)) := by
    intro j
    induction j with
    | zero =>
        intro hj
        change exists_machineProtocol_full_init (Cslib.Kolmogorov.sdNat κ ++ rB) =
          ((κ, rB), [])
        simp [exists_machineProtocol_full_init, Cslib.Kolmogorov.sdNat,
          Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
          Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits]
    | succ j ih =>
        intro hj
        have hjbound : j < bound := by omega
        have hjR : 2 * j + 1 < R := by change j < R / 2 at hjbound; omega
        have hjπ : 2 * j < π.length := by rw [hπlen]; omega
        have hj1π : 2 * j + 1 < π.length := by rw [hπlen]; exact hjR
        have htakeBit : π.take (2 * j) ++ [π[2 * j]] = π.take (2 * j + 1) := by
          rw [← List.take_succ_eq_append_getElem hjπ]
        have hmsg : π[2 * j + 1] = Q.msgB κ [] rB (π.take (2 * j + 1)) := by
          have h := exists_machineProtocol_bob_transcript_bit
            Q κ rA rB (2 * j + 1) hj1π
          have hpar : (2 * j + 1) % 2 ≠ 0 := by omega
          simpa [hpar] using h
        have htakeBit' : π.take (2 * j + 1) ++ [π[2 * j + 1]] = π.take (2 * j + 2) := by
          rw [← List.take_succ_eq_append_getElem (by omega : 2 * j + 1 < π.length)]
        have hsendCond : (π.take (2 * j + 1)).length < Q.rounds κ := by
          rw [List.length_take, Nat.min_eq_left (by omega : 2 * j + 1 ≤ π.length)]
          change 2 * j + 1 < R
          exact hjR
        have hstep : B.step (((κ, rB), π.take (2 * j))) (some π[2 * j]) =
            (((κ, rB), π.take (2 * j + 2)), .send π[2 * j + 1]) := by
          change exists_machineProtocol_full_bobF Q
            (Cslib.Kolmogorov.sdNat κ ++ rB,
              (((κ, rB), π.take (2 * j)), some π[2 * j])) = _
          have hcond : (π.take (2 * j) ++ [π[2 * j]]).length < Q.rounds κ := by
            rw [htakeBit]
            exact hsendCond
          dsimp only [exists_machineProtocol_full_bobF]
          rw [dite_eq_left hcond, htakeBit, ← hmsg, htakeBit']
        have htakeEvents : events.take (j + 1) = events.take j ++ [events[j]] :=
          List.take_succ_eq_append_getElem (by
            rw [hEventsLen]
            change j < R / 2 at hjbound
            omega)
        rw [htakeEvents,
          exists_machineProtocol_bob_replay_state_append]
        rw [ih (by omega), hEvent j hjbound]
        simp [Cslib.Kolmogorov.PartyStep.replayState, Nat.mul_succ, hstep]
  have hsend : ∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      acts[j]? = some (.send π[2 * j + 1]) := by
    intro j hj
    have hjbound : j < bound := by
      have h' : 2 * j + 1 < R := by simpa [hπlen] using hj
      change j < R / 2
      omega
    have hidx : j < events.length := by rw [hEventsLen]; omega
    have hact := exists_machineProtocol_bob_replay_action
      B B.init events j hidx
    rw [hState j (by omega), hEvent j hjbound] at hact
    have hjR : 2 * j + 1 < R := by rw [hπlen] at hj; exact hj
    have hjπ : 2 * j < π.length := by omega
    have hj1π : 2 * j + 1 < π.length := by omega
    have htakeBit : π.take (2 * j) ++ [π[2 * j]] = π.take (2 * j + 1) := by
      rw [← List.take_succ_eq_append_getElem hjπ]
    have hmsg : π[2 * j + 1] = Q.msgB κ [] rB (π.take (2 * j + 1)) := by
      have h := exists_machineProtocol_bob_transcript_bit
        Q κ rA rB (2 * j + 1) hj1π
      have hpar : (2 * j + 1) % 2 ≠ 0 := by omega
      simpa [hpar] using h
    have htakeBit' : π.take (2 * j + 1) ++ [π[2 * j + 1]] = π.take (2 * j + 2) := by
      rw [← List.take_succ_eq_append_getElem (by omega : 2 * j + 1 < π.length)]
    have hsendCond : (π.take (2 * j + 1)).length < Q.rounds κ := by
      rw [List.length_take, Nat.min_eq_left (by omega : 2 * j + 1 ≤ π.length)]
      change 2 * j + 1 < R
      exact hjR
    have hstep : B.step (((κ, rB), π.take (2 * j))) (some π[2 * j]) =
        (((κ, rB), π.take (2 * j + 2)), .send π[2 * j + 1]) := by
      change exists_machineProtocol_full_bobF Q
        (Cslib.Kolmogorov.sdNat κ ++ rB,
          (((κ, rB), π.take (2 * j)), some π[2 * j])) = _
      have hcond : (π.take (2 * j) ++ [π[2 * j]]).length < Q.rounds κ := by
        rw [htakeBit]
        exact hsendCond
      dsimp only [exists_machineProtocol_full_bobF]
      rw [dite_eq_left hcond, htakeBit, ← hmsg, htakeBit']
    simpa [acts, hstep] using hact
  have hhalt : acts[bound]? = some (.halt (Q.outB κ [] rB π)) := by
    have hidx : bound < events.length := by rw [hEventsLen]; exact hboundLt
    have hact := exists_machineProtocol_bob_replay_action
      B B.init events bound hidx
    rw [hState bound le_rfl] at hact
    by_cases hodd : R % 2 = 1
    · have hlast : π.take (2 * bound) ++ [π[2 * bound]] = π := by
        have hidxπ : 2 * bound < π.length := by
          rw [hπlen]
          change 2 * (R / 2) < R
          omega
        rw [← List.take_succ_eq_append_getElem hidxπ]
        have hlen : 2 * bound + 1 = π.length := by
          rw [hπlen]
          change 2 * (R / 2) + 1 = R
          omega
        rw [hlen, List.take_length]
      have hlastEvent : events[bound] = some π[2 * bound] := by
        have hprefixLen : ((Cslib.Kolmogorov.evenBits π).map some).length = bound + 1 := by
          rw [List.length_map, Cslib.Kolmogorov.length_evenBits, hπlen]
          change (R + 1) / 2 = R / 2 + 1
          omega
        have hgetIdx : bound < (Cslib.Kolmogorov.evenBits π).length := by
          rw [Cslib.Kolmogorov.length_evenBits, hπlen]
          change R / 2 < (R + 1) / 2
          omega
        have hbitIdx : 2 * bound < π.length := by rw [hπlen]; omega
        dsimp [events]
        rw [List.getElem_append_left (by simpa using hgetIdx)]
        simp only [List.getElem_map]
        exact congrArg some (Cslib.Kolmogorov.getElem_evenBits π bound hbitIdx)
      rw [hlastEvent] at hact
      have hstep : B.step (((κ, rB), π.take (2 * bound))) (some π[2 * bound]) =
          (((κ, rB), π), .halt (Q.outB κ [] rB π)) := by
        simp [B, exists_machineProtocol_full_bobParty, exists_machineProtocol_full_bobF,
          hlast, hπlen, R]
      simpa [acts, hodd, hstep] using hact
    · have heven : R % 2 = 0 := by omega
      have hlastEvent : events[bound] = none := by
        have hprefixLen : ((Cslib.Kolmogorov.evenBits π).map some).length = bound := by
          rw [List.length_map, Cslib.Kolmogorov.length_evenBits, hπlen]
          change (R + 1) / 2 = R / 2
          omega
        dsimp [events]
        rw [List.getElem_append_right (by simp [hprefixLen])]
        simp [hprefixLen]
      rw [hlastEvent] at hact
      have htake : π.take (2 * bound) = π := by
        have : 2 * bound = π.length := by rw [hπlen]; change 2 * (R / 2) = R; omega
        rw [this, List.take_length]
      have hstep : B.step (((κ, rB), π.take (2 * bound))) none =
          (((κ, rB), π), .halt (Q.outB κ [] rB π)) := by
        simp [B, exists_machineProtocol_full_bobParty, exists_machineProtocol_full_bobF,
          htake, hπlen, R]
      simpa [acts, hodd, heven, hstep] using hact
  have hprior : ∀ i < bound, ∃ b, acts[i]? = some (.send b) := by
    intro i hi
    have hisend : 2 * i + 1 < π.length := by
      have : 2 * i + 1 < R := by change i < R / 2 at hi; omega
      rw [hπlen]
      exact this
    exact ⟨π[2 * i + 1], hsend i hisend⟩
  have hfind : acts.findSome? Cslib.Kolmogorov.PartyAct.haltOut? =
      some (Q.outB κ [] rB π) := by
    exact exists_machineProtocol_bob_find_some
      hhalt hprior
  have hconsistent : Cslib.Kolmogorov.bobConsistentWith B bound π := by
    dsimp [Cslib.Kolmogorov.bobConsistentWith]
    refine ⟨hsend, ?_, ?_⟩
    · intro hodd
      have hbound : π.length / 2 = bound := by rw [hπlen]
      rw [hbound, hhalt, hfind]
      simp
    · exact ⟨bound, le_rfl, Q.outB κ [] rB π, hhalt, hprior⟩
  exact ⟨hconsistent, hfind⟩

/-- The two explicit activation parties replay the alternating transcript and halt with the outputs
of `Q.run`, including when
`Q.rounds κ = 0`. (`stepRun` needs one unit of fuel per activation, `Q.rounds κ` sends and two
halts, plus one unit to read off the result: `Q.rounds κ + 3`.) -/
private theorem exists_machineProtocol_simulate (Q : AltProtocol) (κ : ℕ)
    (rA rB : List Bool) :
    Cslib.Kolmogorov.stepRun
        (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))
        (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))
        (Q.rounds κ + 3) = some (Q.run κ [] [] rA rB) := by
  let π := Q.transcript κ [] [] rA rB
  let R := Q.rounds κ
  let A := exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA)
  let B := exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB)
  let boundA := (R + 1) / 2
  let boundB := R / 2
  by_cases hR : R = 0
  · simp [Cslib.Kolmogorov.stepRun, Cslib.Kolmogorov.stepRunAux,
      exists_machineProtocol_full_aliceParty, exists_machineProtocol_full_bobParty,
      exists_machineProtocol_full_init, exists_machineProtocol_full_aliceF,
      exists_machineProtocol_full_bobF, Cslib.Kolmogorov.sdNat,
      Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
      Turing.MultiTapeTM.ofBits, Nat.foldr_bit_bits, Cslib.Crypto.AltProtocol.run,
      Cslib.Crypto.AltProtocol.transcript, R, hR]
  · have hpos : 0 < Q.rounds κ := by dsimp [R] at hR ⊢; omega
    have hA := exists_machineProtocol_alice_replay Q κ rA rB
    have hB := exists_machineProtocol_bob_replay Q κ rA rB hpos
    have hsum : boundA + boundB = R := by
      dsimp [boundA, boundB]
      omega
    have hrun := Cslib.Kolmogorov.stepRun_of_consistent
      (A := A) (B := B) (boundA := boundA) (boundB := boundB)
      (fuel := R + 3) (π := π) (by omega) hA.1 hB.1
    change Cslib.Kolmogorov.stepRun A B (R + 3) = some
        (π,
          ((A.replay A.init ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
            List.replicate boundA none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? |>.getD []),
          ((B.replay B.init (((Cslib.Kolmogorov.evenBits π).map some) ++
            List.replicate boundB none)).findSome?
              Cslib.Kolmogorov.PartyAct.haltOut? |>.getD [])) at hrun
    rw [hA.2, hB.2] at hrun
    simpa [A, B, R, π, Cslib.Crypto.AltProtocol.run] using hrun

private theorem exists_machineProtocol_length_sdNat_le (n : ℕ) :
    (Cslib.Kolmogorov.sdNat n).length ≤ 3 * n + 1 := by
  rw [Cslib.Kolmogorov.length_sdNat]
  have h1 : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have h2 : n.size.size ≤ n.size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n.size))
  omega

open Turing.MultiTapeTM in
private theorem exists_machineProtocol_decode_poly :
    ComputableInPolyTime Cslib.Kolmogorov.decodeSelfDelimiting encBits
      (encProd encBits encBits) := by
  let k : List Bool → ℕ := fun q => q.idxOf false
  let r : List Bool → List Bool := fun q => q.drop (k q + 1)
  let rest : List Bool → List Bool := fun q => (r q).drop (k q)
  let pref : List Bool → List Bool := fun q => (r q).take (k q)
  let value : List Bool → ℕ := fun q => ofBits (pref q)
  let m : List Bool → ℕ := fun q => min (rest q).length (value q)
  let capped : List Bool → List Bool × List Bool := fun q =>
    ((rest q).take (m q), (rest q).drop (m q))
  have hk : ComputableInPolyTime k encBits encUnary := by
    fun_prop
  have hkSucc : ComputableInPolyTime (fun q => k q + 1) encBits encUnary :=
    ComputableInPolyTime.unary_succ.comp hk
  have hId : ComputableInPolyTime (fun q : List Bool => q) encBits encBits :=
    ComputableInPolyTime.id'
  have hR : ComputableInPolyTime r encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput hId hkSucc
  have hPrefix : ComputableInPolyTime pref encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput hR hk
  have hRest : ComputableInPolyTime rest encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput hR hk
  have hOfBits : ComputableInPolyTime ofBits encBits encNat :=
    ComputableInOWithOutput.bitsToNat.computableInPolyTime PolyBounded.self PolyBounded.self
  have hValue : ComputableInPolyTime value encBits encNat := hOfBits.comp hPrefix
  have hLength : ComputableInPolyTime (fun q => (rest q).length) encBits encUnary :=
    ComputableInPolyTime.length_bits.comp hRest
  have hMin : ComputableInPolyTime m encBits encUnary :=
    ComputableInPolyTime.binary_min_unary' hLength hValue
  have hTake : ComputableInPolyTime (fun q => (rest q).take (m q)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput hRest hMin
  have hDrop : ComputableInPolyTime (fun q => (rest q).drop (m q)) encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput hRest hMin
  have hcapped : ComputableInPolyTime capped encBits (encProd encBits encBits) := by
    change ComputableInPolyTime
      (fun q => ((rest q).take (m q), (rest q).drop (m q)))
      encBits (encProd encBits encBits)
    exact hTake.prod hDrop
  refine hcapped.of_enc_eq fun q => congrArg (encProd encBits encBits) ?_
  dsimp only [capped, m, rest, r, k, value, pref, Cslib.Kolmogorov.decodeSelfDelimiting,
    ofBits]
  set rest := (q.drop (q.idxOf false + 1)).drop (q.idxOf false)
  set n := ((q.drop (q.idxOf false + 1)).take (q.idxOf false)).foldr Nat.bit 0
  rcases le_total rest.length n with hle | hle
  · rw [Nat.min_eq_left hle, List.take_length, List.drop_length,
      List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
  · rw [Nat.min_eq_right hle]

private theorem exists_machineProtocol_decode_sdNat (κ : ℕ)
    (r : List Bool) :
    Cslib.Kolmogorov.decodeSelfDelimiting (Cslib.Kolmogorov.sdNat κ ++ r) = (κ.bits, r) := by
  simp [Cslib.Kolmogorov.sdNat, Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append]

open Turing.MultiTapeTM in
/-- The initializer of the cached-parameter parties (`decodeSelfDelimiting`, then `bitsToNat` and
`natToUnary`, then the pairing with the coins and the empty transcript) is computable within time
`TI` and space `SI` (in the sense of `ComputableInOWithOutput`), and on words `sdNat κ ++ r` the
bounds are polynomial in `κ + |r|`. (The initializer is not polynomial time in `|w|`, since it
writes `κ` in unary.) -/
private theorem exists_machineProtocol_compile_init :
    ∃ (TI SI : List Bool → ℕ) (c d : ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput exists_machineProtocol_full_init
        Turing.MultiTapeTM.encBits exists_machineProtocol_full_stateEnc TI SI ∧
      ∀ κ r, TI (Cslib.Kolmogorov.sdNat κ ++ r) + SI (Cslib.Kolmogorov.sdNat κ ++ r) ≤
        c * (κ + r.length + 1) ^ d := by
  have hdec := exists_machineProtocol_decode_poly
  have hk : ComputableInPolyTime
      (fun w : List Bool => ofBits (Cslib.Kolmogorov.decodeSelfDelimiting w).1)
      encBits encNat :=
    ComputableInPolyTime.bitsToNat.comp ((ComputableInPolyTime.fst encBits encBits).comp hdec)
  have hr : ComputableInPolyTime
      (fun w : List Bool => (Cslib.Kolmogorov.decodeSelfDelimiting w).2) encBits encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp hdec
  obtain ⟨Tk, Sk, hTk, hSk, hkO⟩ := hk.exists_computableInO
  obtain ⟨Tr, Sr, hTr, hSr, hrO⟩ := hr.exists_computableInO
  have hku := ComputableInOWithOutput.comp ComputableInOWithOutput.natToUnary hkO
  have hpair := (hku.prod hrO).prod
    (ComputableInOWithOutput.const (encIn := encBits) (encMid := encBits) ([] : List Bool))
  have hI := hpair.of_enc_eq (g := exists_machineProtocol_full_init)
    (encC := exists_machineProtocol_full_stateEnc) (fun w => rfl)
  obtain ⟨TI, SI, hI', hTS⟩ : ∃ TI SI : List Bool → ℕ,
      ComputableInOWithOutput exists_machineProtocol_full_init encBits
        exists_machineProtocol_full_stateEnc TI SI ∧
      ∀ w, TI w + SI w ≤ Tk w + Sk w + Tr w + Sr w +
        2 * ofBits (Cslib.Kolmogorov.decodeSelfDelimiting w).1 + 2 * w.length :=
    ⟨_, _, hI, fun w => by simp only [encBits_apply]; omega⟩
  obtain ⟨c1, d1, h1⟩ := hTk.exists_le
  obtain ⟨c2, d2, h2⟩ := hSk.exists_le
  obtain ⟨c3, d3, h3⟩ := hTr.exists_le
  obtain ⟨c4, d4, h4⟩ := hSr.exists_le
  refine ⟨TI, SI, c1 * 3 ^ d1 + c2 * 3 ^ d2 + c3 * 3 ^ d3 + c4 * 3 ^ d4 + 8,
    d1 + d2 + d3 + d4 + 1, hI', fun κ r => ?_⟩
  set m : ℕ := κ + r.length + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hpow : ∀ a, a ≤ d1 + d2 + d3 + d4 + 1 → m ^ a ≤ m ^ (d1 + d2 + d3 + d4 + 1) :=
    fun a ha => Nat.pow_le_pow_right hm ha
  have hw : (Cslib.Kolmogorov.sdNat κ ++ r).length ≤ 3 * κ + 1 + r.length := by
    rw [List.length_append]
    have := exists_machineProtocol_length_sdNat_le κ
    omega
  have hw3 : (Cslib.Kolmogorov.sdNat κ ++ r).length + 1 ≤ 3 * m := by omega
  have hdecode := exists_machineProtocol_decode_sdNat κ r
  have hκ : ofBits (Cslib.Kolmogorov.decodeSelfDelimiting
      (Cslib.Kolmogorov.sdNat κ ++ r)).1 = κ := by
    rw [hdecode]
    unfold Turing.MultiTapeTM.ofBits
    exact Nat.foldr_bit_bits κ
  have hb : ∀ (T : List Bool → ℕ) (c d : ℕ),
      T (Cslib.Kolmogorov.sdNat κ ++ r) ≤
        c * ((encBits (Cslib.Kolmogorov.sdNat κ ++ r)).length + 1) ^ d →
      d ≤ d1 + d2 + d3 + d4 + 1 →
      T (Cslib.Kolmogorov.sdNat κ ++ r) ≤ c * 3 ^ d * m ^ (d1 + d2 + d3 + d4 + 1) := by
    intro T c d h hd
    refine h.trans ?_
    rw [encBits_apply]
    calc c * ((Cslib.Kolmogorov.sdNat κ ++ r).length + 1) ^ d ≤ c * (3 * m) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hw3 d)
      _ = c * 3 ^ d * m ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ c * 3 ^ d * m ^ (d1 + d2 + d3 + d4 + 1) :=
          Nat.mul_le_mul_left _ (hpow d hd)
  have b1 := hb Tk c1 d1 (h1 _) (by omega)
  have b2 := hb Sk c2 d2 (h2 _) (by omega)
  have b3 := hb Tr c3 d3 (h3 _) (by omega)
  have b4 := hb Sr c4 d4 (h4 _) (by omega)
  have hm1 : m ^ 1 ≤ m ^ (d1 + d2 + d3 + d4 + 1) := hpow 1 (by omega)
  rw [pow_one] at hm1
  refine (hTS _).trans ?_
  rw [hκ]
  calc _ ≤ c1 * 3 ^ d1 * m ^ (d1 + d2 + d3 + d4 + 1) + c2 * 3 ^ d2 * m ^ (d1 + d2 + d3 + d4 + 1) +
        c3 * 3 ^ d3 * m ^ (d1 + d2 + d3 + d4 + 1) + c4 * 3 ^ d4 * m ^ (d1 + d2 + d3 + d4 + 1) +
        8 * m ^ (d1 + d2 + d3 + d4 + 1) := by omega
    _ = _ := by ring

/-- The generic step function of a cached-parameter party built from a round-count function
`rounds`, a message function `msg` and an output function `out`. -/
private def exists_machineProtocol_compile_step (rounds : ℕ → ℕ)
    (msg : ℕ → List Bool → List Bool → List Bool → Bool)
    (out : ℕ → List Bool → List Bool → List Bool → List Bool)
    (z : List Bool × (exists_machineProtocol_full_State × Option Bool)) :
    exists_machineProtocol_full_State × Cslib.Kolmogorov.PartyAct :=
  if decide ((z.2.1.2 ++ z.2.2.toList).length < rounds z.2.1.1.1) then
    (((z.2.1.1.1, z.2.1.1.2),
      (z.2.1.2 ++ z.2.2.toList) ++
        [msg z.2.1.1.1 [] z.2.1.1.2 (z.2.1.2 ++ z.2.2.toList)]),
      Cslib.Kolmogorov.PartyAct.send (msg z.2.1.1.1 [] z.2.1.1.2 (z.2.1.2 ++ z.2.2.toList)))
  else
    (((z.2.1.1.1, z.2.1.1.2), z.2.1.2 ++ z.2.2.toList),
      Cslib.Kolmogorov.PartyAct.halt
        (out z.2.1.1.1 [] z.2.1.1.2 (z.2.1.2 ++ z.2.2.toList)))

open Turing.MultiTapeTM in
/-- The generic step function built from polynomial-time computable `rounds`, `msg` and `out` is
computable in
polynomial time (in the length of the encoded input `(w, s, ev)`) under the state encoding
`encProd (encProd encUnary encBits) encBits`: it reads `κ`, `r` and the transcript off the state,
appends the event, compares the length with `rounds κ`, and evaluates `msg` or `out`. -/
private theorem exists_machineProtocol_compile_step_poly {rounds : ℕ → ℕ}
    {msg : ℕ → List Bool → List Bool → List Bool → Bool}
    {out : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hrounds : Turing.MultiTapeTM.ComputableInPolyTime rounds
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => msg p.1 p.2.1 p.2.2.1 p.2.2.2) AltProtocol.encPartyIn
      Turing.MultiTapeTM.encBool)
    (hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => out p.1 p.2.1 p.2.2.1 p.2.2.2) AltProtocol.encPartyIn
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (exists_machineProtocol_compile_step rounds msg out)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
        Cslib.Kolmogorov.encPartyAct) := by
  unfold exists_machineProtocol_compile_step
  have hκ : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => z.2.1.1.1)
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) encUnary := by
    fun_prop
  have hr : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => z.2.1.1.2)
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) encBits := by
    fun_prop
  have htr0 : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => z.2.1.2)
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) encBits := by
    fun_prop
  have hev : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => z.2.2.toList)
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) encBits := by
    have h1 : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
        Option Bool) => z.2.2)
        (encProd encBits (encProd exists_machineProtocol_full_stateEnc
          (encSilentOption encBool))) (encSilentOption encBool) := by
      fun_prop
    exact (ComputableInPolyTime.of_finite (Option.toList : Option Bool → List Bool)
      (encIn := encSilentOption encBool) (encOut := encBits)).comp h1
  have htr : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => z.2.1.2 ++ z.2.2.toList)
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) encBits :=
    ComputableInPolyTime.bitsAppend htr0 hev
  have hlen : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => (z.2.1.2 ++ z.2.2.toList).length)
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) encUnary :=
    ComputableInPolyTime.length_bits.comp htr
  have hrk := hrounds.comp hκ
  have hc := ComputableInPolyTime.unary_lt.comp (hlen.prod hrk)
  have hargs : ComputableInPolyTime (fun z : List Bool × (exists_machineProtocol_full_State ×
      Option Bool) => (z.2.1.1.1, ([] : List Bool), z.2.1.1.2, z.2.1.2 ++ z.2.2.toList))
      (encProd encBits (encProd exists_machineProtocol_full_stateEnc
        (encSilentOption encBool))) AltProtocol.encPartyIn :=
    hκ.prod ((ComputableInPolyTime.const ([] : List Bool)).prod (hr.prod htr))
  have hm := hmsg.comp hargs
  have ho := hout.comp hargs
  have hf := (((hκ.prod hr).prod (ComputableInPolyTime.bitsAppend htr
    (ComputableInPolyTime.bitsCons hm (ComputableInPolyTime.const ([] : List Bool))))).prod
    (Cslib.Kolmogorov.computableInPolyTime_partyActSend hm))
  have hg := (((hκ.prod hr).prod htr).prod
    (Cslib.Kolmogorov.computableInPolyTime_partyActHalt ho))
  exact ComputableInPolyTime.ite' hc hf hg

/-- The step function of Alice's cached-parameter party is computable in polynomial time (in the
length of the
encoded input `(w, s, ev)`) under the state encoding
`encProd (encProd encUnary encBits) encBits`. It computes `Q.rounds κ` from the unary `κ`,
compares it with the length of the updated transcript and evaluates `Q.msgA` or `Q.outA` (the
inputs of which are read off the state), so this follows from `Q.IsPoly`. -/
private theorem exists_machineProtocol_aliceF_poly {Q : AltProtocol}
    (hQ : Q.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime (exists_machineProtocol_full_aliceF Q)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
        Cslib.Kolmogorov.encPartyAct) := by
  have h : exists_machineProtocol_full_aliceF Q =
      exists_machineProtocol_compile_step Q.rounds Q.msgA Q.outA := by
    funext z
    obtain ⟨w, ⟨⟨⟨κ, r⟩, tr⟩, ev⟩⟩ := z
    unfold exists_machineProtocol_full_aliceF exists_machineProtocol_compile_step
    cases ev <;> simp
  rw [h]
  exact exists_machineProtocol_compile_step_poly hQ.1 hQ.2.2.2.1 hQ.2.2.2.2.2.1

/-- The step function of Bob's cached-parameter party is computable in polynomial time; the same
argument as for
Alice's with `Q.msgB`, `Q.outB`. -/
private theorem exists_machineProtocol_bobF_poly {Q : AltProtocol}
    (hQ : Q.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime (exists_machineProtocol_full_bobF Q)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
        Cslib.Kolmogorov.encPartyAct) := by
  have h : exists_machineProtocol_full_bobF Q =
      exists_machineProtocol_compile_step Q.rounds Q.msgB Q.outB := by
    funext z
    obtain ⟨w, ⟨⟨⟨κ, r⟩, tr⟩, ev⟩⟩ := z
    unfold exists_machineProtocol_full_bobF exists_machineProtocol_compile_step
    cases ev <;> simp
  rw [h]
  exact exists_machineProtocol_compile_step_poly hQ.1 hQ.2.2.2.2.1 hQ.2.2.2.2.2.2

private theorem exists_machineProtocol_aliceF_ne_stuck (Q : AltProtocol)
    (w : List Bool) (s : exists_machineProtocol_full_State) (ev : Option Bool) :
    (exists_machineProtocol_full_aliceF Q (w, (s, ev))).2 ≠ Cslib.Kolmogorov.PartyAct.stuck := by
  unfold exists_machineProtocol_full_aliceF
  dsimp only
  split <;> split <;> simp

private theorem exists_machineProtocol_bobF_ne_stuck (Q : AltProtocol)
    (w : List Bool) (s : exists_machineProtocol_full_State) (ev : Option Bool) :
    (exists_machineProtocol_full_bobF Q (w, (s, ev))).2 ≠ Cslib.Kolmogorov.PartyAct.stuck := by
  unfold exists_machineProtocol_full_bobF
  dsimp only
  split <;> split <;> simp

/-- A party with the cached-parameter initializer and a polynomial-time never-stuck
step function. -/
private theorem exists_machineProtocol_compile_generic
    {F : List Bool × (exists_machineProtocol_full_State × Option Bool) →
      exists_machineProtocol_full_State × Cslib.Kolmogorov.PartyAct}
    (hF : Turing.MultiTapeTM.ComputableInPolyTime F
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
        Cslib.Kolmogorov.encPartyAct))
    (hns : ∀ w s ev, (F (w, (s, ev))).2 ≠ Cslib.Kolmogorov.PartyAct.stuck) :
    ∃ (d : Cslib.Kolmogorov.PartyDesc) (p : Polynomial ℕ), ∀ κ r,
      (Cslib.Kolmogorov.PartyStep.absorbHalt
        (⟨exists_machineProtocol_full_init (Cslib.Kolmogorov.sdNat κ ++ r),
          fun s ev => F (Cslib.Kolmogorov.sdNat κ ++ r, (s, ev))⟩ :
          Cslib.Kolmogorov.PartyStep exists_machineProtocol_full_State)).RealizedBy
        d ((Cslib.Kolmogorov.sdNat κ ++ r).map Turing.MultiTapeTM.Universal.eBit)
        (fun s _ => match s with
          | .inl s₀ => p.eval (κ + r.length + (exists_machineProtocol_full_stateEnc s₀).length)
          | .inr _ => 15) := by
  obtain ⟨TI, SI, c0, d0, hI, hIb⟩ := exists_machineProtocol_compile_init
  obtain ⟨TF, SF, hTF, hSF, hFO⟩ := hF.exists_computableInO
  obtain ⟨d, C, hreal⟩ := Cslib.Kolmogorov.exists_partyDesc_realizing_inO hFO hI hns
  obtain ⟨cF, dF, hTFb⟩ := Turing.MultiTapeTM.PolyBounded.exists_le hTF
  obtain ⟨cG, dG, hSFb⟩ := Turing.MultiTapeTM.PolyBounded.exists_le hSF
  have hInputLen : ∀ (w : List Bool) (s : exists_machineProtocol_full_State) (ev : Option Bool),
      ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (w, (s, ev))).length + 1 ≤
        5 * (w.length + (exists_machineProtocol_full_stateEnc s).length + 1) := by
    intro w s ev
    cases ev with
    | none =>
        simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encBits_apply,
          Turing.MultiTapeTM.encSilentOption_none, List.length_nil]
        omega
    | some b =>
        simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encBits_apply,
          Turing.MultiTapeTM.encSilentOption_some, List.length_cons,
          List.length_nil, Turing.MultiTapeTM.encBool_apply]
        omega
  let E : ℕ := d0 + dF + dG + 1
  let K : ℕ := C * (c0 + cF * 15 ^ dF + cG * 15 ^ dG + 3)
  have key : ∀ (κ : ℕ) (r : List Bool) (s : exists_machineProtocol_full_State)
      (ev : Option Bool),
      C * (TI (Cslib.Kolmogorov.sdNat κ ++ r) + SI (Cslib.Kolmogorov.sdNat κ ++ r) +
        TF (Cslib.Kolmogorov.sdNat κ ++ r, (s, ev)) +
        SF (Cslib.Kolmogorov.sdNat κ ++ r, (s, ev)) +
        (Cslib.Kolmogorov.sdNat κ ++ r).length +
        (exists_machineProtocol_full_stateEnc s).length + 1) ≤
      K * (κ + r.length + (exists_machineProtocol_full_stateEnc s).length + 1) ^ E := by
    intro κ r s ev
    set m : ℕ := κ + r.length + (exists_machineProtocol_full_stateEnc s).length + 1 with hmdef
    have hm : 1 ≤ m := by omega
    have hpow : ∀ a, a ≤ E → m ^ a ≤ m ^ E := fun a ha => Nat.pow_le_pow_right hm ha
    have hw : (Cslib.Kolmogorov.sdNat κ ++ r).length ≤ 3 * κ + 1 + r.length := by
      rw [List.length_append]
      have := exists_machineProtocol_length_sdNat_le κ
      omega
    have h1 : TI (Cslib.Kolmogorov.sdNat κ ++ r) + SI (Cslib.Kolmogorov.sdNat κ ++ r) ≤
        c0 * m ^ E := by
      refine (hIb κ r).trans (Nat.mul_le_mul_left c0 ?_)
      refine le_trans (Nat.pow_le_pow_left (by omega) d0) (hpow d0 (by omega))
    have hlen := hInputLen (Cslib.Kolmogorov.sdNat κ ++ r) s ev
    have hlen' : ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd exists_machineProtocol_full_stateEnc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Cslib.Kolmogorov.sdNat κ ++ r, (s, ev))).length + 1 ≤ 15 * m := by
      omega
    have h2 : TF (Cslib.Kolmogorov.sdNat κ ++ r, (s, ev)) ≤ cF * 15 ^ dF * m ^ E := by
      refine (hTFb _).trans ?_
      calc _ ≤ cF * (15 * m) ^ dF := Nat.mul_le_mul_left cF (Nat.pow_le_pow_left hlen' dF)
        _ = cF * 15 ^ dF * m ^ dF := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ cF * 15 ^ dF * m ^ E :=
          Nat.mul_le_mul_left _ (hpow dF (by omega))
    have h3 : SF (Cslib.Kolmogorov.sdNat κ ++ r, (s, ev)) ≤ cG * 15 ^ dG * m ^ E := by
      refine (hSFb _).trans ?_
      calc _ ≤ cG * (15 * m) ^ dG := Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hlen' dG)
        _ = cG * 15 ^ dG * m ^ dG := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ cG * 15 ^ dG * m ^ E :=
          Nat.mul_le_mul_left _ (hpow dG (by omega))
    have h4 : (Cslib.Kolmogorov.sdNat κ ++ r).length +
        (exists_machineProtocol_full_stateEnc s).length + 1 ≤ 3 * m ^ E := by
      have : m ^ 1 ≤ m ^ E := hpow 1 (by omega)
      rw [pow_one] at this
      omega
    calc _ ≤ C * (c0 * m ^ E + cF * 15 ^ dF * m ^ E + cG * 15 ^ dG * m ^ E + 3 * m ^ E) := by
          apply Nat.mul_le_mul_left
          omega
      _ = K * m ^ E := by
          simp only [K]
          ring
  refine ⟨d, Polynomial.C K * (Polynomial.X + 1) ^ E, fun κ r => ?_⟩
  have hqeval (n : ℕ) : (Polynomial.C K * (Polynomial.X + 1) ^ E).eval n = K * (n + 1) ^ E := by
    simp
  rcases hreal (Cslib.Kolmogorov.sdNat κ ++ r) with ⟨R, hinit, hstep⟩
  refine ⟨R, hinit, ?_⟩
  intro t s ps ev hR hbudget
  let costO : (exists_machineProtocol_full_State ⊕ List Bool) → Option Bool → ℕ :=
    fun s ev => match s with
      | .inl s₀ => C * (TI (Cslib.Kolmogorov.sdNat κ ++ r) + SI (Cslib.Kolmogorov.sdNat κ ++ r) +
          TF (Cslib.Kolmogorov.sdNat κ ++ r, (s₀, ev)) +
          SF (Cslib.Kolmogorov.sdNat κ ++ r, (s₀, ev)) +
          (Cslib.Kolmogorov.sdNat κ ++ r).length +
          (exists_machineProtocol_full_stateEnc s₀).length + 1)
      | .inr _ => 15
  let costT : (exists_machineProtocol_full_State ⊕ List Bool) → Option Bool → ℕ :=
    fun s _ => match s with
      | .inl s₀ => (Polynomial.C K * (Polynomial.X + 1) ^ E).eval
          (κ + r.length + (exists_machineProtocol_full_stateEnc s₀).length)
      | .inr _ => 15
  have hcost' : ∀ s ev, costO s ev ≤ costT s ev := by
    intro s ev
    cases s with
    | inl s₀ =>
        refine (key κ r s₀ ev).trans ?_
        change _ ≤ (Polynomial.C K * (Polynomial.X + 1) ^ E).eval _
        rw [hqeval]
    | inr out => exact le_rfl
  cases s with
  | inl s₀ =>
      have hb : ps.used + costO (.inl s₀) ev ≤ t :=
        (Nat.add_le_add_left (hcost' (.inl s₀) ev) ps.used).trans hbudget
      obtain ⟨hact, hused, hrel⟩ := hstep t (.inl s₀) ps ev hR hb
      exact ⟨hact, hused.trans (Nat.add_le_add_left (hcost' (.inl s₀) ev) ps.used), hrel⟩
  | inr out =>
      obtain ⟨hact, hused, hrel⟩ := hstep t (.inr out) ps ev hR hbudget
      exact ⟨hact, hused, hrel⟩

/-- Polynomially computable alternating message and output functions give two descriptions
realizing the cached-parameter
activation parties. Their per-activation costs are bounded by polynomials in the unary parameter,
the coin length, and the encoded cached state. -/
private theorem exists_machineProtocol_compile {Q : AltProtocol}
    (hQ : Q.IsPoly) :
    ∃ (dA dB : Cslib.Kolmogorov.PartyDesc) (pA pB : Polynomial ℕ),
      (∀ κ rA, (Cslib.Kolmogorov.PartyStep.absorbHalt
        (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))).RealizedBy
          dA ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
          (exists_machineProtocol_full_aliceCost pA κ rA)) ∧
      (∀ κ rB, (Cslib.Kolmogorov.PartyStep.absorbHalt
        (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))).RealizedBy
          dB ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
          (exists_machineProtocol_full_bobCost pB κ rB)) := by
  obtain ⟨dA, pA, hA⟩ := exists_machineProtocol_compile_generic
    (exists_machineProtocol_aliceF_poly hQ)
    (exists_machineProtocol_aliceF_ne_stuck Q)
  obtain ⟨dB, pB, hB⟩ := exists_machineProtocol_compile_generic
    (exists_machineProtocol_bobF_poly hQ)
    (exists_machineProtocol_bobF_ne_stuck Q)
  refine ⟨dA, dB, pA, pB, fun κ rA => ?_, fun κ rB => ?_⟩
  · convert hA κ rA using 1
    all_goals first | rfl | (funext s ev; cases s <;> rfl)
  · convert hB κ rB using 1
    all_goals first | rfl | (funext s ev; cases s <;> rfl)

/-- Bound a bounded-cost replay by the number of activations times its per-activation bound. -/
private theorem exists_machineProtocol_clock_haltCost_le
    {σ : Type} (P : Cslib.Kolmogorov.PartyStep σ)
    (cost : σ → Option Bool → ℕ) (good : σ → Prop) (C fuel : ℕ)
    (s : σ) (evs : List (Option Bool)) (hgood : good s)
    (hstep : ∀ s ev, good s → good (P.step s ev).1)
    (hcost : ∀ s ev, good s → cost s ev ≤ C) :
    P.haltCost cost fuel s evs ≤ fuel * C := by
  induction fuel generalizing s evs with
  | zero => simp [Cslib.Kolmogorov.PartyStep.haltCost]
  | succ fuel ih =>
      cases evs with
      | nil => simp [Cslib.Kolmogorov.PartyStep.haltCost]
      | cons ev evs =>
          cases h : P.step s ev with
          | mk s' act =>
              cases act with
              | halt out =>
                  simp only [Cslib.Kolmogorov.PartyStep.haltCost, h]
                  rw [Nat.succ_mul]
                  exact (hcost s ev hgood).trans (Nat.le_add_left C (fuel * C))
              | send b =>
                  simp only [Cslib.Kolmogorov.PartyStep.haltCost, h]
                  have hgood' : good s' := by simpa [h] using hstep s ev hgood
                  calc
                    cost s ev + P.haltCost cost fuel s' evs ≤ C + fuel * C :=
                      Nat.add_le_add (hcost s ev hgood) (ih s' evs hgood')
                    _ = (fuel + 1) * C := by rw [Nat.succ_mul]; omega
              | stuck =>
                  simp only [Cslib.Kolmogorov.PartyStep.haltCost, h]
                  have hgood' : good s' := by simpa [h] using hstep s ev hgood
                  calc
                    cost s ev + P.haltCost cost fuel s' evs ≤ C + fuel * C :=
                      Nat.add_le_add (hcost s ev hgood) (ih s' evs hgood')
                    _ = (fuel + 1) * C := by rw [Nat.succ_mul]; omega

/-- The compiled activation costs along a transcript of `Q.rounds κ` bits fit in a polynomially
bounded common machine clock; the replays have `Q.rounds κ + 3` activations. -/
private theorem exists_machineProtocol_clock {Q : AltProtocol}
    (hQ : Q.IsPoly) (pA pB : Polynomial ℕ) :
    ∃ T : ℕ → ℕ, Cslib.PolynomiallyBounded T ∧
      (∀ κ rA rB π,
        rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
        π.length = Q.rounds κ →
        (Cslib.Kolmogorov.PartyStep.absorbHalt
            (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))).haltCost
            (exists_machineProtocol_full_aliceCost pA κ rA) (Q.rounds κ + 3)
            ((Cslib.Kolmogorov.PartyStep.absorbHalt
              (exists_machineProtocol_full_aliceParty Q
                (Cslib.Kolmogorov.sdNat κ ++ rA))).init)
            ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
              List.replicate (Q.rounds κ + 3) none) ≤ T κ ∧
        (Cslib.Kolmogorov.PartyStep.absorbHalt
            (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))).haltCost
            (exists_machineProtocol_full_bobCost pB κ rB) (Q.rounds κ + 3)
            ((Cslib.Kolmogorov.PartyStep.absorbHalt
              (exists_machineProtocol_full_bobParty Q
                (Cslib.Kolmogorov.sdNat κ ++ rB))).init)
            (((Cslib.Kolmogorov.evenBits π).map some) ++
              List.replicate (Q.rounds κ + 3) none) ≤ T κ) ∧
      (∀ κ, Q.rounds κ ≤ T κ) := by
  let stateBound : ℕ → ℕ := fun κ =>
    20 * (κ + Q.rounds κ + Q.coinsA κ + Q.coinsB κ + 1)
  let stepBound : ℕ → ℕ := fun κ =>
    max (pA.eval (stateBound κ) + 15) (pB.eval (stateBound κ) + 15)
  let T : ℕ → ℕ := fun κ => (Q.rounds κ + 3) * stepBound κ + Q.rounds κ
  have hround : Cslib.PolynomiallyBounded Q.rounds := by
    rcases hQ.1.polyBounded with ⟨bound, hbound, hle⟩
    exact hbound.mono_of_le (fun κ => by
      simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using hle κ)
  have hcoinsA : Cslib.PolynomiallyBounded Q.coinsA := by
    rcases hQ.2.1.polyBounded with ⟨bound, hbound, hle⟩
    exact hbound.mono_of_le (fun κ => by
      simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using hle κ)
  have hcoinsB : Cslib.PolynomiallyBounded Q.coinsB := by
    rcases hQ.2.2.1.polyBounded with ⟨bound, hbound, hle⟩
    exact hbound.mono_of_le (fun κ => by
      simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using hle κ)
  have hstateBound : Cslib.PolynomiallyBounded stateBound := by
    dsimp [stateBound]
    fun_prop
  have hpA : Cslib.PolynomiallyBounded (fun κ => pA.eval (stateBound κ)) :=
    (Cslib.PolynomiallyBounded.polynomial_eval pA).comp hstateBound
  have hpB : Cslib.PolynomiallyBounded (fun κ => pB.eval (stateBound κ)) :=
    (Cslib.PolynomiallyBounded.polynomial_eval pB).comp hstateBound
  have hstepBound : Cslib.PolynomiallyBounded stepBound := by
    dsimp [stepBound]
    exact (hpA.add (Cslib.PolynomiallyBounded.const 15)).max
      (hpB.add (Cslib.PolynomiallyBounded.const 15))
  have hT : Cslib.PolynomiallyBounded T := by
    dsimp [T]
    exact (hround.add (Cslib.PolynomiallyBounded.const 3)).mul hstepBound |>.add hround
  refine ⟨T, hT, ?_, ?_⟩
  · intro κ rA rB π hA hB hπ
    let goodA : (exists_machineProtocol_full_State ⊕ List Bool) → Prop := fun s =>
      match s with
      | .inl st => st.1.1 = κ ∧ st.1.2 = rA ∧ st.2.length ≤ Q.rounds κ + 1
      | .inr _ => True
    let goodB : (exists_machineProtocol_full_State ⊕ List Bool) → Prop := fun s =>
      match s with
      | .inl st => st.1.1 = κ ∧ st.1.2 = rB ∧ st.2.length ≤ Q.rounds κ + 1
      | .inr _ => True
    let A := Cslib.Kolmogorov.PartyStep.absorbHalt
      (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))
    let B := Cslib.Kolmogorov.PartyStep.absorbHalt
      (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))
    have hinitA : goodA A.init := by
      simp [goodA, A, Cslib.Kolmogorov.PartyStep.absorbHalt,
        exists_machineProtocol_full_aliceParty, exists_machineProtocol_full_init,
        Cslib.Kolmogorov.sdNat,
        Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
        Turing.MultiTapeTM.ofBits_bits]
    have hinitB : goodB B.init := by
      simp [goodB, B, Cslib.Kolmogorov.PartyStep.absorbHalt,
        exists_machineProtocol_full_bobParty, exists_machineProtocol_full_init,
        Cslib.Kolmogorov.sdNat,
        Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
        Turing.MultiTapeTM.ofBits_bits]
    have hpresA : ∀ s ev, goodA s → goodA (A.step s ev).1 := by
      intro s ev hs
      cases s with
      | inr out => simp [goodA, A, Cslib.Kolmogorov.PartyStep.absorbHalt]
      | inl st =>
          rcases st with ⟨⟨κ', coins⟩, tr⟩
          simp only [goodA] at hs
          rcases hs with ⟨hκ, hcoins, htr⟩
          subst κ'
          subst coins
          by_cases hlt :
              (match ev with | none => tr | some b => tr ++ [b]).length < Q.rounds κ
          · simp [goodA, A, Cslib.Kolmogorov.PartyStep.absorbHalt,
              exists_machineProtocol_full_aliceParty,
              exists_machineProtocol_full_aliceF, hlt]
            omega
          · simp [goodA, A, Cslib.Kolmogorov.PartyStep.absorbHalt,
              exists_machineProtocol_full_aliceParty,
              exists_machineProtocol_full_aliceF, hlt]
    have hpresB : ∀ s ev, goodB s → goodB (B.step s ev).1 := by
      intro s ev hs
      cases s with
      | inr out => simp [goodB, B, Cslib.Kolmogorov.PartyStep.absorbHalt]
      | inl st =>
          rcases st with ⟨⟨κ', coins⟩, tr⟩
          simp only [goodB] at hs
          rcases hs with ⟨hκ, hcoins, htr⟩
          subst κ'
          subst coins
          by_cases hlt :
              (match ev with | none => tr | some b => tr ++ [b]).length < Q.rounds κ
          · simp [goodB, B, Cslib.Kolmogorov.PartyStep.absorbHalt,
              exists_machineProtocol_full_bobParty,
              exists_machineProtocol_full_bobF, hlt]
            omega
          · simp [goodB, B, Cslib.Kolmogorov.PartyStep.absorbHalt,
              exists_machineProtocol_full_bobParty,
              exists_machineProtocol_full_bobF, hlt]
    have hargA : ∀ st, st.1.1 = κ → st.1.2 = rA → st.2.length ≤ Q.rounds κ + 1 →
        κ + rA.length + (exists_machineProtocol_full_stateEnc st).length ≤ stateBound κ := by
      intro st hκ hcoins htr
      rcases st with ⟨⟨k, r⟩, tr⟩
      simp only at hκ hcoins htr
      subst k
      subst r
      rw [hA]
      dsimp [stateBound]
      simp only [exists_machineProtocol_full_stateEnc, Turing.MultiTapeTM.length_encProd,
        Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
        Turing.MultiTapeTM.encBits_apply]
      omega
    have hargB : ∀ st, st.1.1 = κ → st.1.2 = rB → st.2.length ≤ Q.rounds κ + 1 →
        κ + rB.length + (exists_machineProtocol_full_stateEnc st).length ≤ stateBound κ := by
      intro st hκ hcoins htr
      rcases st with ⟨⟨k, r⟩, tr⟩
      simp only at hκ hcoins htr
      subst k
      subst r
      rw [hB]
      dsimp [stateBound]
      simp only [exists_machineProtocol_full_stateEnc, Turing.MultiTapeTM.length_encProd,
        Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
        Turing.MultiTapeTM.encBits_apply]
      omega
    have hcostA : ∀ s ev, goodA s →
        exists_machineProtocol_full_aliceCost pA κ rA s ev ≤ stepBound κ := by
      intro s ev hs
      cases s with
      | inr out =>
          dsimp [exists_machineProtocol_full_aliceCost, stepBound]
          exact (by omega : 15 ≤ pA.eval (stateBound κ) + 15).trans (Nat.le_max_left _ _)
      | inl st =>
          simp only [goodA] at hs
          rcases hs with ⟨hκ, hcoins, htr⟩
          have harg := hargA st hκ hcoins htr
          dsimp [exists_machineProtocol_full_aliceCost]
          exact (Polynomial.eval_mono pA harg).trans
            ((Nat.le_add_right _ _).trans (Nat.le_max_left _ _))
    have hcostB : ∀ s ev, goodB s →
        exists_machineProtocol_full_bobCost pB κ rB s ev ≤ stepBound κ := by
      intro s ev hs
      cases s with
      | inr out =>
          dsimp [exists_machineProtocol_full_bobCost, stepBound]
          exact (by omega : 15 ≤ pB.eval (stateBound κ) + 15).trans (Nat.le_max_right _ _)
      | inl st =>
          simp only [goodB] at hs
          rcases hs with ⟨hκ, hcoins, htr⟩
          have harg := hargB st hκ hcoins htr
          dsimp [exists_machineProtocol_full_bobCost]
          exact (Polynomial.eval_mono pB harg).trans
            ((Nat.le_add_right _ _).trans (Nat.le_max_right _ _))
    have hcostA' := exists_machineProtocol_clock_haltCost_le
      A (exists_machineProtocol_full_aliceCost pA κ rA) goodA (stepBound κ)
      (Q.rounds κ + 3) A.init
      ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
        List.replicate (Q.rounds κ + 3) none)
      hinitA hpresA hcostA
    have hcostB' := exists_machineProtocol_clock_haltCost_le
      B (exists_machineProtocol_full_bobCost pB κ rB) goodB (stepBound κ)
      (Q.rounds κ + 3) B.init
      (((Cslib.Kolmogorov.evenBits π).map some) ++
        List.replicate (Q.rounds κ + 3) none)
      hinitB hpresB hcostB
    constructor
    · change A.haltCost (exists_machineProtocol_full_aliceCost pA κ rA)
        (Q.rounds κ + 3) A.init
        ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
          List.replicate (Q.rounds κ + 3) none) ≤ T κ
      calc
        _ ≤ (Q.rounds κ + 3) * stepBound κ := hcostA'
        _ ≤ T κ := by
          dsimp [T]
          exact Nat.le_add_right _ _
    · change B.haltCost (exists_machineProtocol_full_bobCost pB κ rB)
        (Q.rounds κ + 3) B.init
        (((Cslib.Kolmogorov.evenBits π).map some) ++
          List.replicate (Q.rounds κ + 3) none) ≤ T κ
      calc
        _ ≤ (Q.rounds κ + 3) * stepBound κ := hcostB'
        _ ≤ T κ := by
          dsimp [T]
          exact Nat.le_add_right _ _
  · intro κ
    dsimp [T]
    exact Nat.le_add_left (Q.rounds κ) ((Q.rounds κ + 3) * stepBound κ)

/-- Two realized parties, their exact alternating run, and a polynomial clock determine a machine
protocol. -/
private theorem exists_machineProtocol_package {Q : AltProtocol}
    (hQ : Q.IsPoly) (dA dB : Cslib.Kolmogorov.PartyDesc) (pA pB : Polynomial ℕ)
    (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T)
    (hRA : ∀ κ rA, (Cslib.Kolmogorov.PartyStep.absorbHalt
      (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))).RealizedBy
        dA ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
        (exists_machineProtocol_full_aliceCost pA κ rA))
    (hRB : ∀ κ rB, (Cslib.Kolmogorov.PartyStep.absorbHalt
      (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))).RealizedBy
        dB ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
        (exists_machineProtocol_full_bobCost pB κ rB))
    (hstep : ∀ κ rA rB,
      Cslib.Kolmogorov.stepRun
        (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))
        (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))
        (Q.rounds κ + 3) = some (Q.run κ [] [] rA rB))
    (hcost : ∀ κ rA rB,
      rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
      (Cslib.Kolmogorov.PartyStep.absorbHalt
          (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))).haltCost
          (exists_machineProtocol_full_aliceCost pA κ rA) (Q.rounds κ + 3)
          ((Cslib.Kolmogorov.PartyStep.absorbHalt
            (exists_machineProtocol_full_aliceParty Q
              (Cslib.Kolmogorov.sdNat κ ++ rA))).init)
          ((none :: (Cslib.Kolmogorov.oddBits (Q.run κ [] [] rA rB).1).map some) ++
            List.replicate (Q.rounds κ + 3) none) ≤ T κ ∧
      (Cslib.Kolmogorov.PartyStep.absorbHalt
          (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))).haltCost
          (exists_machineProtocol_full_bobCost pB κ rB) (Q.rounds κ + 3)
          ((Cslib.Kolmogorov.PartyStep.absorbHalt
            (exists_machineProtocol_full_bobParty Q
              (Cslib.Kolmogorov.sdNat κ ++ rB))).init)
          (((Cslib.Kolmogorov.evenBits (Q.run κ [] [] rA rB).1).map some) ++
            List.replicate (Q.rounds κ + 3) none) ≤ T κ)
    (hround : ∀ κ, Q.rounds κ ≤ T κ) :
    ∃ M : MachineProtocol, M.IsPoly ∧ M.coinsA = Q.coinsA ∧ M.coinsB = Q.coinsB ∧
      (∀ κ rA rB, rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
        M.outcome κ rA rB = Q.run κ [] [] rA rB) ∧
      M.toKeyExchange = Q.toKeyExchange ∧
      (∀ L : ℕ → ℕ, Q.KeyLength L → M.FixedLength) := by
  have hComplete : ∀ κ rA rB, rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
      Cslib.Kolmogorov.jointRunFor dA
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
        dB ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
        (T κ) = some (Q.run κ [] [] rA rB) := by
    intro κ rA rB hA hB
    let A := Cslib.Kolmogorov.PartyStep.absorbHalt
      (exists_machineProtocol_full_aliceParty Q (Cslib.Kolmogorov.sdNat κ ++ rA))
    let B := Cslib.Kolmogorov.PartyStep.absorbHalt
      (exists_machineProtocol_full_bobParty Q (Cslib.Kolmogorov.sdNat κ ++ rB))
    have hs : Cslib.Kolmogorov.stepRun A B (Q.rounds κ + 3) =
        some (Q.run κ [] [] rA rB) := by
      dsimp [A, B]
      rw [Cslib.Kolmogorov.stepRun_absorbHalt]
      exact hstep κ rA rB
    obtain ⟨hcostA, hcostB⟩ := hcost κ rA rB hA hB
    have hroundκ := hround κ
    exact Cslib.Kolmogorov.jointRunFor_eq_stepRun_of_realized
      (hRA κ rA) (hRB κ rB) hs hcostA hcostB
  let M : MachineProtocol := {
    alice := dA
    bob := dB
    coinsA := Q.coinsA
    coinsB := Q.coinsB
    time := T
    completes := by
      intro κ rA rB hA hB
      rw [hComplete κ rA rB hA hB]
      rfl
  }
  have hout : ∀ κ rA rB, rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
      M.outcome κ rA rB = Q.run κ [] [] rA rB := by
    intro κ rA rB hA hB
    change (Cslib.Kolmogorov.jointRunFor dA
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
        dB ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
        (T κ)).getD ([], [], []) = Q.run κ [] [] rA rB
    rw [hComplete κ rA rB hA hB]
    rfl
  refine ⟨M, ?_, rfl, rfl, hout, ?_, ?_⟩
  · exact ⟨hT, hQ.2.1, hQ.2.2.1⟩
  · apply congrArg (fun f =>
      ({ execute := f } : Cslib.Crypto.KeyExchange (List Bool) (fun _ => List Bool)))
    funext κ
    change
      (Cslib.BitString.uniformList (Q.coinsA κ)).bind
        (fun rA => (Cslib.BitString.uniformList (Q.coinsB κ)).bind
          (fun rB => PMF.pure
            (⟨(M.outcome κ rA rB).1, (M.outcome κ rA rB).2.1,
              (M.outcome κ rA rB).2.2⟩ :
              Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)))) =
      (Cslib.BitString.uniformList (Q.coinsA κ)).bind
        (fun rA => (Cslib.BitString.uniformList (Q.coinsB κ)).bind
          (fun rB => PMF.pure
            (⟨(Q.run κ [] [] rA rB).1, (Q.run κ [] [] rA rB).2.1,
              (Q.run κ [] [] rA rB).2.2⟩ :
              Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))))
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rA hrA
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rB hrB
    have hA := (Cslib.BitString.mem_support_uniformList_iff).mp hrA
    have hB := (Cslib.BitString.mem_support_uniformList_iff).mp hrB
    simp [hout κ rA rB hA hB]
  · intro L hL κ rA rB rA' rB' hA hB hA' hB'
    rw [hout κ rA rB hA hB, hout κ rA' rB' hA' hB']
    constructor
    · have hπ := AltProtocol.length_transcript Q κ [] [] rA rB
      have hπ' := AltProtocol.length_transcript Q κ [] [] rA' rB'
      simpa [AltProtocol.run] using hπ.trans hπ'.symm
    · exact (hL κ rA rB hA hB).1.trans (hL κ rA' rB' hA' hB').1.symm

/-- A polynomial-time alternating protocol is realized by a polynomial-time machine protocol
with the same coin lengths, the same outcome on every coin pair of the prescribed lengths, the
same key exchange, and fixed lengths whenever the keys have a fixed length. -/
theorem AltProtocol.exists_machineProtocol_full {Q : AltProtocol} (hQ : Q.IsPoly) :
    ∃ M : MachineProtocol, M.IsPoly ∧ M.coinsA = Q.coinsA ∧ M.coinsB = Q.coinsB ∧
      (∀ κ rA rB, rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
        M.outcome κ rA rB = Q.run κ [] [] rA rB) ∧
      M.toKeyExchange = Q.toKeyExchange ∧
      (∀ L : ℕ → ℕ, Q.KeyLength L → M.FixedLength) := by
  obtain ⟨dA, dB, pA, pB, hRA, hRB⟩ :=
    exists_machineProtocol_compile hQ
  obtain ⟨T, hT, hCosts, hround⟩ :=
    exists_machineProtocol_clock hQ pA pB
  apply exists_machineProtocol_package hQ dA dB pA pB T hT hRA hRB
  · intro κ rA rB
    exact exists_machineProtocol_simulate Q κ rA rB
  · intro κ rA rB hA hB
    have hπ : (Q.run κ [] [] rA rB).1.length = Q.rounds κ := by
      simpa [AltProtocol.run] using
        AltProtocol.length_transcript Q κ [] [] rA rB
    exact hCosts κ rA rB (Q.run κ [] [] rA rB).1 hA hB hπ
  · exact hround

/-- A polynomial-time alternating protocol is realized by a polynomial-time machine protocol
with the same key exchange. -/
theorem AltProtocol.exists_machineProtocol {Q : AltProtocol} (hQ : Q.IsPoly) :
    ∃ M : MachineProtocol, M.IsPoly ∧ M.toKeyExchange = Q.toKeyExchange := by
  obtain ⟨M, hM, _, _, _, hEq, _⟩ := AltProtocol.exists_machineProtocol_full hQ
  exact ⟨M, hM, hEq⟩

/-- The `i`-th six-bit frame of a transcript `π`: Alice's activity flag, `false`, Alice's bit
`π[2 i]`, then Bob's activity flag, `false`, Bob's bit `π[2 i + 1]` (flags and bits are `false`
past the end of `π`). -/
def framePair (π : List Bool) (i : ℕ) : List Bool :=
  let aAct := decide (2 * i < π.length)
  let aBit := if h : 2 * i < π.length then π[2 * i] else false
  let bAct := decide (2 * i + 1 < π.length)
  let bBit := if h : 2 * i + 1 < π.length then π[2 * i + 1] else false
  [aAct, false, aBit, bAct, false, bBit]

/-- The transcript `π` framed into `R` six-bit frames. -/
def frameTranscript (R : ℕ) (π : List Bool) : List Bool :=
  (List.range R).flatMap (framePair π)

/-- Recovers a transcript from its six-bit frames. -/
def unframeTranscript : List Bool → List Bool
  | aAct :: _ :: aBit :: bAct :: _ :: bBit :: rest =>
      (if aAct then [aBit] else []) ++
      (if bAct then [bBit] else []) ++
      unframeTranscript rest
  | _ => []

/-- Appends `true :: 0^(T - |k|)` to `k`, giving length `T + 1` when `|k| ≤ T`. -/
def padKey (T : ℕ) (k : List Bool) : List Bool :=
  k ++ true :: List.replicate (T - k.length) false

/-- Removes the padding `true :: 0^*` from the end of a word. -/
def unpadKey (k' : List Bool) : List Bool :=
  ((k'.reverse.dropWhile (!·)).tail).reverse

/-- A framed transcript has six bits per frame. -/
@[simp] theorem length_frameTranscript (R : ℕ) (π : List Bool) :
    (frameTranscript R π).length = 6 * R := by
  simp [frameTranscript, framePair, List.length_flatMap]
  omega

private theorem unframeTranscript_frameTranscript_framePair_drop_two (π : List Bool)
    (i : ℕ) : framePair π (i + 1) = framePair (π.drop 2) i := by
  cases π with
  | nil => simp [framePair]
  | cons a xs =>
    cases xs with
    | nil => simp [framePair]
    | cons b rest =>
      have h : 2 * i + 2 ≤ rest.length ↔ 2 * i + 1 < rest.length := by omega
      simp only [framePair, Nat.mul_succ, List.length_cons, Order.lt_add_one_iff,
        Nat.reduceLeDiff, Order.add_one_le_iff, List.getElem_cons_succ,
        add_le_add_iff_right, List.drop_succ_cons, List.drop_zero, List.cons.injEq,
        decide_eq_decide, and_true, true_and]
      constructor
      · omega
      · simp [h]

private theorem unframeTranscript_frameTranscript_split (R : ℕ) (π : List Bool) :
    frameTranscript (R + 1) π = framePair π 0 ++ frameTranscript R (π.drop 2) := by
  have hsucc (R : ℕ) (π : List Bool) :
      frameTranscript (R + 1) π = frameTranscript R π ++ framePair π R := by
    simp [frameTranscript, List.range_succ, List.flatMap_append]
  induction R with
  | zero => simp [frameTranscript]
  | succ R ih =>
    rw [hsucc, ih, hsucc]
    rw [unframeTranscript_frameTranscript_framePair_drop_two, List.append_assoc]

/-- Unframing inverts framing on transcripts of length at most `2 R`. -/
theorem unframeTranscript_frameTranscript {R : ℕ} {π : List Bool} (hπ : π.length ≤ 2 * R) :
    unframeTranscript (frameTranscript R π) = π := by
  induction R generalizing π with
  | zero =>
    have hnil : π = [] := by simpa using hπ
    subst π
    rfl
  | succ R ih =>
    rw [unframeTranscript_frameTranscript_split]
    have hdrop : (π.drop 2).length ≤ 2 * R := by
      simp only [List.length_drop]
      omega
    have ihdrop := ih hdrop
    cases π with
    | nil => simpa [framePair, unframeTranscript] using ihdrop
    | cons a rest =>
      cases rest with
      | nil => simpa [framePair, unframeTranscript] using ihdrop
      | cons b rest =>
        have hih : unframeTranscript (frameTranscript R rest) = rest := by
          simpa using ihdrop
        simp [framePair, unframeTranscript, hih]

/-- A padded key of length at most `T` has length `T + 1`. -/
theorem length_padKey {T : ℕ} {k : List Bool} (hk : k.length ≤ T) :
    (padKey T k).length = T + 1 := by
  simp [padKey]
  omega

/-- A run of false bits is dropped until the true delimiter. -/
private theorem unpadKey_padKey_dropWhile_false_replicate_append (m : ℕ) (l : List Bool) :
    (List.replicate m false ++ true :: l).dropWhile (!·) = true :: l := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, List.dropWhile,
      Bool.not_false, ih]

/-- Unpadding inverts padding. -/
theorem unpadKey_padKey (T : ℕ) (k : List Bool) :
    unpadKey (padKey T k) = k := by
  simp only [unpadKey, padKey, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.singleton_append]
  rw [unpadKey_padKey_dropWhile_false_replicate_append]
  simp only [List.tail, List.reverse_reverse]

/-- Framing is polynomial-time computable from the unary number of frames and the
transcript. -/
@[fun_prop]
theorem computableInPolyTime_frameTranscript :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => frameTranscript p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => List.range p.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.range).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encBits)
  have hframe : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => framePair q.1.2 q.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits := by
    have hraw : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          [decide (2 * q.2 < q.1.2.length), false,
            q.1.2.getD (2 * q.2) false,
            decide (2 * q.2 + 1 < q.1.2.length), false,
            q.1.2.getD (2 * q.2 + 1) false])
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits := by
      fun_prop
    apply hraw.of_enc_eq
    intro q
    rcases q with ⟨⟨R, π⟩, i⟩
    unfold framePair
    by_cases h1 : 2 * i < π.length <;> by_cases h2 : 2 * i + 1 < π.length <;>
      simp [h1, h2, List.getD_eq_getElem?_getD]
  simpa only [frameTranscript] using
    (Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
      (list := fun p : ℕ × List Bool => List.range p.1)
      (f := fun p i => framePair p.2 i)
      hrange hframe)

/-- Key padding is polynomial-time computable from the unary target length and the key. -/
@[fun_prop]
theorem computableInPolyTime_padKey :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => padKey p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  have hT : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hk : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.length)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hk
  have hzerosCount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.1 - p.2.length)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp (hT.prod hlen)
  have hzeros : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (p.1 - p.2.length) false)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hzerosCount
  have hmarker : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × List Bool => [true])
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.const _
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => true :: List.replicate (p.1 - p.2.length) false)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
    simpa only [List.cons_append, List.nil_append] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hmarker hzeros
  simpa only [padKey] using
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hk htail

/-- Unpadding is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_unpadKey :
    Turing.MultiTapeTM.ComputableInPolyTime unpadKey
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
  have hrev : Turing.MultiTapeTM.ComputableInPolyTime List.reverse
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsReverse
  have hrevList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => w.reverse) Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).1.comp hrev
  have hidx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => w.reverse.idxOf true) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.idxOfWithInput hrevList
      (Turing.MultiTapeTM.ComputableInPolyTime.const true)
  have hdrop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => w.reverse.drop (w.reverse.idxOf true))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hrev hidx
  have htail := Turing.MultiTapeTM.ComputableInPolyTime.bitsTail.comp hdrop
  have hfinal : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => (w.reverse.drop (w.reverse.idxOf true)).tail.reverse)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := hrev.comp htail
  exact hfinal.of_enc_eq (fun w => by
    simp [unpadKey, List.dropWhile_eq_drop_findIdx_not, List.idxOf])

/-- Alice's liveness flag (all of her activity flags in frames `0, …, i` are set) and her bits
in these frames, read from a framed transcript prefix. -/
def extractAliceBits (τ : List Bool) (i : ℕ) : Bool × List Bool :=
  ((List.range (i + 1)).all (fun j => τ.getD (6 * j) false),
   (List.range (i + 1)).filterMap
     (fun j => if τ.getD (6 * j) false then some (τ.getD (6 * j + 2) false) else none))

/-- Bob's liveness flag (all of his activity flags in frames `0, …, i - 1` are set) and his bits
in these frames, read from a framed transcript prefix. -/
def extractBobBits (τ : List Bool) (i : ℕ) : Bool × List Bool :=
  ((List.range i).all (fun j => τ.getD (6 * j + 3) false),
   (List.range i).filterMap
     (fun j => if τ.getD (6 * j + 3) false then some (τ.getD (6 * j + 5) false) else none))

/-- Whether an optional action is a send. -/
def actSendFlag : Option Cslib.Kolmogorov.PartyAct → Bool
  | some (.send _) => true
  | _ => false

/-- The bit of an optional send action (`false` otherwise). -/
def actSendBit : Option Cslib.Kolmogorov.PartyAct → Bool
  | some (.send b) => b
  | _ => false

open Cslib.Kolmogorov in
/-- The alternating protocol of a machine protocol with clock `κ ^ D + C`: `κ ^ D + C + 1`
six-bit frames; in frame `i` each party replays its activation party on the bits received in the
previous frames and sends its activity flag and its bit; the keys are the padded outputs of the
replays on the whole framed transcript. -/
def MachineProtocol.toAlt (P : MachineProtocol) (D C : ℕ) : AltProtocol where
  rounds κ := 6 * (κ ^ D + C + 1)
  coinsA := P.coinsA
  coinsB := P.coinsB
  msgA κ _ rA τ :=
    let PA := P.alice.toPartyStep ((sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      (κ ^ D + C)
    let i := τ.length / 6
    let prevB := extractBobBits τ i
    let acts := PA.replay PA.init (none :: prevB.2.map some)
    match τ.length % 6 with
    | 0 => prevB.1 && actSendFlag acts[i]?
    | 2 => τ.getD (6 * i) false && actSendBit acts[i]?
    | _ => false
  msgB κ _ rB τ :=
    let PB := P.bob.toPartyStep ((sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (κ ^ D + C)
    let i := τ.length / 6
    let prevA := extractAliceBits τ i
    let acts := PB.replay PB.init (prevA.2.map some)
    match τ.length % 6 with
    | 3 => prevA.1 && actSendFlag acts[i]?
    | 5 => τ.getD (6 * i + 3) false && actSendBit acts[i]?
    | _ => false
  outA κ _ rA τ :=
    let T := κ ^ D + C
    let PA := P.alice.toPartyStep ((sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) T
    padKey T ((PA.replay PA.init ((none :: (extractBobBits τ (T + 1)).2.map some) ++
      List.replicate (4 * T + 4) none)).findSome? PartyAct.haltOut? |>.getD [])
  outB κ _ rB τ :=
    let T := κ ^ D + C
    let PB := P.bob.toPartyStep ((sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) T
    padKey T ((PB.replay PB.init (((extractAliceBits τ T).2.map some) ++
      List.replicate (4 * T + 4) none)).findSome? PartyAct.haltOut? |>.getD [])

private lemma run_toAlt_eq_framePair_eq (π : List Bool) (j : ℕ) :
    framePair π j = [decide (2 * j < π.length), false, π.getD (2 * j) false,
      decide (2 * j + 1 < π.length), false, π.getD (2 * j + 1) false] := by
  unfold framePair
  by_cases h1 : 2 * j < π.length <;> by_cases h2 : 2 * j + 1 < π.length <;>
    simp [h1, h2, List.getD_eq_getElem?_getD]

private lemma run_toAlt_eq_frameTranscript_succ (π : List Bool) (R : ℕ) :
    frameTranscript (R + 1) π = frameTranscript R π ++ framePair π R := by
  simp [frameTranscript, List.range_succ]

private lemma run_toAlt_eq_getD_fT (π : List Bool) (R : ℕ) :
    ∀ (s : List Bool) (j k : ℕ), j < R → k < 6 →
      (frameTranscript R π ++ s).getD (6 * j + k) false = (framePair π j).getD k false := by
  induction R with
  | zero => intro s j k hj hk; omega
  | succ R ih =>
    intro s j k hj hk
    rw [run_toAlt_eq_frameTranscript_succ, List.append_assoc]
    by_cases h : j < R
    · exact ih _ j k h hk
    · have hjR : j = R := by omega
      subst hjR
      have hlen : (frameTranscript j π).length = 6 * j := length_frameTranscript j π
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have : 6 * j + k - (frameTranscript j π).length = k := by omega
      rw [this, List.getD_append]
      rw [run_toAlt_eq_framePair_eq]; simp; omega

private lemma run_toAlt_eq_getD_fT_s (π : List Bool) (i : ℕ) (s : List Bool) (k : ℕ) :
    (frameTranscript i π ++ s).getD (6 * i + k) false = s.getD k false := by
  have hlen : (frameTranscript i π).length = 6 * i := length_frameTranscript i π
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

private lemma run_toAlt_eq_oddBits_eq (π : List Bool) :
    Cslib.Kolmogorov.oddBits π =
      (List.range (π.length / 2)).map (fun j => π.getD (2 * j + 1) false) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have h3 : 2 * n + 1 < π.length := by simp at h1; omega
    rw [Cslib.Kolmogorov.getElem_oddBits π n h3]
    simp [List.getD_eq_getElem?_getD, h3]

private lemma run_toAlt_eq_evenBits_eq (π : List Bool) :
    Cslib.Kolmogorov.evenBits π =
      (List.range ((π.length + 1) / 2)).map (fun j => π.getD (2 * j) false) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have h3 : 2 * n < π.length := by simp at h1; omega
    rw [Cslib.Kolmogorov.getElem_evenBits π n h3]
    simp [List.getD_eq_getElem?_getD, h3]

private lemma run_toAlt_eq_filterMap_odd (π : List Bool) (n : ℕ) :
    (List.range n).filterMap (fun j => if decide (2 * j + 1 < π.length) then
      some (π.getD (2 * j + 1) false) else none) = (Cslib.Kolmogorov.oddBits π).take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one,
      run_toAlt_eq_oddBits_eq]
    by_cases h : 2 * n + 1 < π.length
    · have h' : n < π.length / 2 := by omega
      simp [h, h']
    · have h' : ¬ n < π.length / 2 := by omega
      simp [h, h']

private lemma run_toAlt_eq_filterMap_even (π : List Bool) (n : ℕ) :
    (List.range n).filterMap (fun j => if decide (2 * j < π.length) then
      some (π.getD (2 * j) false) else none) = (Cslib.Kolmogorov.evenBits π).take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one,
      run_toAlt_eq_evenBits_eq]
    by_cases h : 2 * n < π.length
    · have h' : n < (π.length + 1) / 2 := by omega
      simp [h, h']
    · have h' : ¬ n < (π.length + 1) / 2 := by omega
      simp [h, h']

private lemma run_toAlt_eq_extB {π τ : List Bool} {i : ℕ}
    (h : ∀ j < i, τ.getD (6 * j + 3) false = decide (2 * j + 1 < π.length) ∧
      τ.getD (6 * j + 5) false = π.getD (2 * j + 1) false) :
    extractBobBits τ i = (decide (2 * i ≤ π.length), (Cslib.Kolmogorov.oddBits π).take i) := by
  unfold extractBobBits
  refine Prod.ext ?_ ?_
  · simp only
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro hall
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · omega
      · have := hall (i - 1) (List.mem_range.2 (by omega))
        rw [(h (i - 1) (by omega)).1] at this
        simp at this; omega
    · intro hle j hj
      have hj' := List.mem_range.1 hj
      rw [(h j hj').1]; simp; omega
  · simp only
    rw [← run_toAlt_eq_filterMap_odd]
    apply List.filterMap_congr
    · rfl
    · intro j hj
      have hj' := List.mem_range.1 hj
      rw [(h j hj').1, (h j hj').2]

private lemma run_toAlt_eq_extA {π τ : List Bool} {i : ℕ}
    (h : ∀ j < i + 1, τ.getD (6 * j) false = decide (2 * j < π.length) ∧
      τ.getD (6 * j + 2) false = π.getD (2 * j) false) :
    extractAliceBits τ i =
      (decide (2 * i < π.length), (Cslib.Kolmogorov.evenBits π).take (i + 1)) := by
  unfold extractAliceBits
  refine Prod.ext ?_ ?_
  · simp only
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro hall
      have := hall i (List.mem_range.2 (by omega))
      rw [(h i (by omega)).1] at this
      simpa using this
    · intro hle j hj
      have hj' := List.mem_range.1 hj
      rw [(h j hj').1]; simp; omega
  · simp only
    rw [← run_toAlt_eq_filterMap_even]
    apply List.filterMap_congr
    · rfl
    · intro j hj
      have hj' := List.mem_range.1 hj
      rw [(h j hj').1, (h j hj').2]

private lemma run_toAlt_eq_replay_prefix {σ : Type} (P : Cslib.Kolmogorov.PartyStep σ) (s : σ)
    {l₁ l₂ : List (Option Bool)} (h : l₁ <+: l₂) {k : ℕ} (hk : k < l₁.length) :
    (P.replay s l₂)[k]? = (P.replay s l₁)[k]? := by
  obtain ⟨r, rfl⟩ := h
  rw [Cslib.Kolmogorov.PartyStep.replay_append,
    List.getElem?_append_left (by simpa using hk)]

private lemma run_toAlt_eq_alice_acts {σ τ' : Type} {A : Cslib.Kolmogorov.PartyStep σ}
    {B : Cslib.Kolmogorov.PartyStep τ'} {fuel : ℕ} {π x y : List Bool}
    (h : Cslib.Kolmogorov.stepRun A B fuel = some (π, x, y)) {i : ℕ} (hi : 2 * i ≤ π.length) :
    actSendFlag ((A.replay A.init
        (none :: ((Cslib.Kolmogorov.oddBits π).take i).map some))[i]?) =
      decide (2 * i < π.length) ∧
    actSendBit ((A.replay A.init
        (none :: ((Cslib.Kolmogorov.oddBits π).take i).map some))[i]?) = π.getD (2 * i) false := by
  have hlen : ((Cslib.Kolmogorov.oddBits π).take i).length = i := by
    simp; omega
  by_cases hlt : 2 * i < π.length
  · obtain ⟨htr, -, -, -⟩ := Cslib.Kolmogorov.stepRun_trace h fuel le_rfl
    have h1 := htr i hlt
    have hpre : (none :: ((Cslib.Kolmogorov.oddBits π).take i).map some) <+:
        (none :: (Cslib.Kolmogorov.oddBits π).map some) ++ List.replicate fuel none := by
      refine ⟨((Cslib.Kolmogorov.oddBits π).drop i).map some ++ List.replicate fuel none, ?_⟩
      simp only [List.cons_append, ← List.append_assoc, ← List.map_append,
        List.take_append_drop]
    rw [← run_toAlt_eq_replay_prefix A A.init hpre (k := i)
      (by simp only [List.length_cons, List.length_map, hlen]; omega)]
    rw [h1]
    simp [actSendFlag, actSendBit, hlt, List.getD_eq_getElem?_getD]
  · have heq : 2 * i = π.length := by omega
    have hfh := (Cslib.Kolmogorov.stepRun_firstHalt h).1 (by omega)
    have hi2 : π.length / 2 = i := by omega
    have htake : (Cslib.Kolmogorov.oddBits π).take i = Cslib.Kolmogorov.oddBits π := by
      apply List.take_of_length_le; simp; omega
    rw [hi2] at hfh
    rw [htake, hfh]
    simp [actSendFlag, actSendBit, hlt, List.getD_eq_getElem?_getD]

private lemma run_toAlt_eq_bob_acts {σ τ' : Type} {A : Cslib.Kolmogorov.PartyStep σ}
    {B : Cslib.Kolmogorov.PartyStep τ'} {fuel : ℕ} {π x y : List Bool}
    (h : Cslib.Kolmogorov.stepRun A B fuel = some (π, x, y)) {i : ℕ} (hi : 2 * i + 1 ≤ π.length) :
    actSendFlag ((B.replay B.init
        (((Cslib.Kolmogorov.evenBits π).take (i + 1)).map some))[i]?) =
      decide (2 * i + 1 < π.length) ∧
    actSendBit ((B.replay B.init
        (((Cslib.Kolmogorov.evenBits π).take (i + 1)).map some))[i]?) =
      π.getD (2 * i + 1) false := by
  have hlen : ((Cslib.Kolmogorov.evenBits π).take (i + 1)).length = i + 1 := by
    simp; omega
  by_cases hlt : 2 * i + 1 < π.length
  · obtain ⟨-, htr, -, -⟩ := Cslib.Kolmogorov.stepRun_trace h fuel le_rfl
    have h1 := htr i hlt
    have hpre : (((Cslib.Kolmogorov.evenBits π).take (i + 1)).map some) <+:
        ((Cslib.Kolmogorov.evenBits π).map some) ++ List.replicate fuel none := by
      refine ⟨((Cslib.Kolmogorov.evenBits π).drop (i + 1)).map some ++
        List.replicate fuel none, ?_⟩
      simp only [← List.append_assoc, ← List.map_append, List.take_append_drop]
    rw [← run_toAlt_eq_replay_prefix B B.init hpre (k := i)
      (by simp only [List.length_map, hlen]; omega)]
    rw [h1]
    simp [actSendFlag, actSendBit, hlt, List.getD_eq_getElem?_getD]
  · have heq : 2 * i + 1 = π.length := by omega
    have hfh := (Cslib.Kolmogorov.stepRun_firstHalt h).2 (by omega)
    have hi2 : π.length / 2 = i := by omega
    have htake : (Cslib.Kolmogorov.evenBits π).take (i + 1) = Cslib.Kolmogorov.evenBits π := by
      apply List.take_of_length_le; simp; omega
    rw [htake]
    rw [hi2] at hfh
    rw [hfh]
    simp [actSendFlag, actSendBit, hlt, List.getD_eq_getElem?_getD]

private lemma run_toAlt_eq_msgA_zero {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (π, kA, kB))
    {τ : List Bool} {i : ℕ} (hlen : τ.length = 6 * i)
    (hB : ∀ j < i, τ.getD (6 * j + 3) false = decide (2 * j + 1 < π.length) ∧
      τ.getD (6 * j + 5) false = π.getD (2 * j + 1) false) :
    (P.toAlt D C).msgA κ [] rA τ = decide (2 * i < π.length) := by
  have hdiv : τ.length / 6 = i := by omega
  have hmod : τ.length % 6 = 0 := by omega
  simp only [MachineProtocol.toAlt, hdiv, hmod]
  rw [run_toAlt_eq_extB hB]
  by_cases hi : 2 * i ≤ π.length
  · have h1 := (run_toAlt_eq_alice_acts hstep hi).1
    simp only [hi, decide_true, Bool.true_and]
    exact h1
  · simp [hi]
    omega

private lemma run_toAlt_eq_msgA_two {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (π, kA, kB))
    {τ : List Bool} {i : ℕ} (hlen : τ.length = 6 * i + 2)
    (hB : ∀ j < i, τ.getD (6 * j + 3) false = decide (2 * j + 1 < π.length) ∧
      τ.getD (6 * j + 5) false = π.getD (2 * j + 1) false)
    (h0 : τ.getD (6 * i) false = decide (2 * i < π.length)) :
    (P.toAlt D C).msgA κ [] rA τ = π.getD (2 * i) false := by
  have hdiv : τ.length / 6 = i := by omega
  have hmod : τ.length % 6 = 2 := by omega
  simp only [MachineProtocol.toAlt, hdiv, hmod]
  rw [run_toAlt_eq_extB hB, h0]
  by_cases hi : 2 * i < π.length
  · have h1 := (run_toAlt_eq_alice_acts hstep (i := i) (by omega)).2
    simp only [hi, decide_true, Bool.true_and]
    exact h1
  · have h2 : π.getD (2 * i) false = false := List.getD_eq_default _ _ (by omega)
    simp [hi]

private lemma run_toAlt_eq_msgA_four {P : MachineProtocol} {D C κ : ℕ} {rA : List Bool}
    {τ : List Bool} (hmod : τ.length % 6 = 4) :
    (P.toAlt D C).msgA κ [] rA τ = false := by
  simp only [MachineProtocol.toAlt, hmod]

private lemma run_toAlt_eq_msgB_one {P : MachineProtocol} {D C κ : ℕ} {rB : List Bool}
    {τ : List Bool} (hmod : τ.length % 6 = 1) :
    (P.toAlt D C).msgB κ [] rB τ = false := by
  simp only [MachineProtocol.toAlt, hmod]

private lemma run_toAlt_eq_msgB_three {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (π, kA, kB))
    {τ : List Bool} {i : ℕ} (hlen : τ.length = 6 * i + 3)
    (hA : ∀ j < i + 1, τ.getD (6 * j) false = decide (2 * j < π.length) ∧
      τ.getD (6 * j + 2) false = π.getD (2 * j) false) :
    (P.toAlt D C).msgB κ [] rB τ = decide (2 * i + 1 < π.length) := by
  have hdiv : τ.length / 6 = i := by omega
  have hmod : τ.length % 6 = 3 := by omega
  simp only [MachineProtocol.toAlt, hdiv, hmod]
  rw [run_toAlt_eq_extA hA]
  by_cases hi : 2 * i + 1 ≤ π.length
  · have h1 := (run_toAlt_eq_bob_acts hstep hi).1
    have h2 : 2 * i < π.length := by omega
    simp only [h2, decide_true, Bool.true_and]
    exact h1
  · have h2 : ¬ 2 * i < π.length := by omega
    have h3 : ¬ 2 * i + 1 < π.length := by omega
    simp [h2, h3]

private lemma run_toAlt_eq_msgB_five {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (π, kA, kB))
    {τ : List Bool} {i : ℕ} (hlen : τ.length = 6 * i + 5)
    (hA : ∀ j < i + 1, τ.getD (6 * j) false = decide (2 * j < π.length) ∧
      τ.getD (6 * j + 2) false = π.getD (2 * j) false)
    (h3 : τ.getD (6 * i + 3) false = decide (2 * i + 1 < π.length)) :
    (P.toAlt D C).msgB κ [] rB τ = π.getD (2 * i + 1) false := by
  have hdiv : τ.length / 6 = i := by omega
  have hmod : τ.length % 6 = 5 := by omega
  simp only [MachineProtocol.toAlt, hdiv, hmod]
  rw [run_toAlt_eq_extA hA, h3]
  by_cases hi : 2 * i + 1 < π.length
  · have h1 := (run_toAlt_eq_bob_acts hstep (i := i) (by omega)).2
    simp only [hi, decide_true, Bool.true_and]
    exact h1
  · simp [hi]

private def run_toAlt_eq_S (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) (n : ℕ) : List Bool :=
  (List.range n).foldl
    (fun t i => t ++ [if i % 2 = 0 then Q.msgA κ [] rA t else Q.msgB κ [] rB t]) []

private lemma run_toAlt_eq_S_succ (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) (n : ℕ) :
    run_toAlt_eq_S Q κ rA rB (n + 1) = run_toAlt_eq_S Q κ rA rB n ++
      [if n % 2 = 0 then Q.msgA κ [] rA (run_toAlt_eq_S Q κ rA rB n)
        else Q.msgB κ [] rB (run_toAlt_eq_S Q κ rA rB n)] := by
  simp [run_toAlt_eq_S, List.range_succ, List.foldl_append]

private lemma run_toAlt_eq_S_length (Q : AltProtocol) (κ : ℕ) (rA rB : List Bool) (n : ℕ) :
    (run_toAlt_eq_S Q κ rA rB n).length = n := by
  induction n with
  | zero => simp [run_toAlt_eq_S]
  | succ n ih => rw [run_toAlt_eq_S_succ]; simp [ih]

private lemma run_toAlt_eq_fT_agree (π : List Bool) (R : ℕ) (s : List Bool) (j : ℕ)
    (hj : j < R) :
    (frameTranscript R π ++ s).getD (6 * j) false = decide (2 * j < π.length) ∧
    (frameTranscript R π ++ s).getD (6 * j + 2) false = π.getD (2 * j) false ∧
    (frameTranscript R π ++ s).getD (6 * j + 3) false = decide (2 * j + 1 < π.length) ∧
    (frameTranscript R π ++ s).getD (6 * j + 5) false = π.getD (2 * j + 1) false := by
  have h0 := run_toAlt_eq_getD_fT π R s j 0 hj (by omega)
  have h2 := run_toAlt_eq_getD_fT π R s j 2 hj (by omega)
  have h3 := run_toAlt_eq_getD_fT π R s j 3 hj (by omega)
  have h5 := run_toAlt_eq_getD_fT π R s j 5 hj (by omega)
  rw [run_toAlt_eq_framePair_eq] at h0 h2 h3 h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h2
  · simpa using h3
  · simpa using h5

private lemma run_toAlt_eq_agreeB (π : List Bool) (i : ℕ) (s : List Bool) :
    ∀ j < i, (frameTranscript i π ++ s).getD (6 * j + 3) false = decide (2 * j + 1 < π.length) ∧
      (frameTranscript i π ++ s).getD (6 * j + 5) false = π.getD (2 * j + 1) false := by
  intro j hj
  have := run_toAlt_eq_fT_agree π i s j hj
  exact ⟨this.2.2.1, this.2.2.2⟩

private lemma run_toAlt_eq_agreeA (π : List Bool) (i : ℕ) (s : List Bool)
    (h0 : s.getD 0 false = decide (2 * i < π.length)) (h2 : s.getD 2 false = π.getD (2 * i) false) :
    ∀ j < i + 1, (frameTranscript i π ++ s).getD (6 * j) false = decide (2 * j < π.length) ∧
      (frameTranscript i π ++ s).getD (6 * j + 2) false = π.getD (2 * j) false := by
  intro j hj
  by_cases hji : j < i
  · have := run_toAlt_eq_fT_agree π i s j hji
    exact ⟨this.1, this.2.1⟩
  · have hj' : j = i := by omega
    subst hj'
    have e0 := run_toAlt_eq_getD_fT_s π j s 0
    have e2 := run_toAlt_eq_getD_fT_s π j s 2
    rw [Nat.add_zero] at e0
    rw [e0, e2, h0, h2]
    exact ⟨rfl, rfl⟩

private lemma run_toAlt_eq_S_frame {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (π, kA, kB)) (i : ℕ)
    (hS : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i) = frameTranscript i π) :
    run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * (i + 1)) = frameTranscript (i + 1) π := by
  set F := frameTranscript i π with hF
  have hFlen : F.length = 6 * i := length_frameTranscript i π
  set a0 : Bool := decide (2 * i < π.length) with ha0
  set a2 : Bool := π.getD (2 * i) false with ha2
  set a3 : Bool := decide (2 * i + 1 < π.length) with ha3
  set a5 : Bool := π.getD (2 * i + 1) false with ha5
  have e1 : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i + 1) = F ++ [a0] := by
    rw [run_toAlt_eq_S_succ, hS]
    have hpar : (6 * i) % 2 = 0 := by omega
    have hm := run_toAlt_eq_msgA_zero (D := D) (C := C) (rA := rA) hstep (τ := F) (i := i)
      hFlen (by simpa [hF] using run_toAlt_eq_agreeB π i [])
    simp [hpar, hm, ha0]
  have e2 : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i + 2) = F ++ [a0, false] := by
    rw [run_toAlt_eq_S_succ, e1]
    have hpar : (6 * i + 1) % 2 = 1 := by omega
    have hm := run_toAlt_eq_msgB_one (P := P) (D := D) (C := C) (κ := κ) (rB := rB)
      (τ := F ++ [a0]) (by simp [hFlen])
    simp [hpar, hm]
  have e3 : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i + 3) = F ++ [a0, false, a2] := by
    rw [run_toAlt_eq_S_succ, e2]
    have hpar : (6 * i + 2) % 2 = 0 := by omega
    have hm := run_toAlt_eq_msgA_two (D := D) (C := C) (rA := rA) hstep
      (τ := F ++ [a0, false]) (i := i) (by simp [hFlen])
      (run_toAlt_eq_agreeB π i [a0, false])
      (by
        have := run_toAlt_eq_getD_fT_s π i [a0, false] 0
        rw [Nat.add_zero] at this
        rw [hF, this]
        simp [ha0])
    simp [hpar, hm, ha2]
  have e4 : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i + 4) = F ++ [a0, false, a2, a3] := by
    rw [run_toAlt_eq_S_succ, e3]
    have hpar : (6 * i + 3) % 2 = 1 := by omega
    have hm := run_toAlt_eq_msgB_three (D := D) (C := C) (rA := rA) (rB := rB) hstep
      (τ := F ++ [a0, false, a2]) (i := i) (by simp [hFlen])
      (run_toAlt_eq_agreeA π i [a0, false, a2] (by simp [ha0]) (by simp [ha2]))
    simp [hpar, hm, ha3]
  have e5 : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i + 5) =
      F ++ [a0, false, a2, a3, false] := by
    rw [run_toAlt_eq_S_succ, e4]
    have hpar : (6 * i + 4) % 2 = 0 := by omega
    have hm := run_toAlt_eq_msgA_four (P := P) (D := D) (C := C) (κ := κ) (rA := rA)
      (τ := F ++ [a0, false, a2, a3]) (by simp [hFlen])
    simp [hpar, hm]
  have e6 : run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * i + 6) =
      F ++ [a0, false, a2, a3, false, a5] := by
    rw [run_toAlt_eq_S_succ, e5]
    have hpar : (6 * i + 5) % 2 = 1 := by omega
    have hm := run_toAlt_eq_msgB_five (D := D) (C := C) (rA := rA) (rB := rB) hstep
      (τ := F ++ [a0, false, a2, a3, false]) (i := i) (by simp [hFlen])
      (run_toAlt_eq_agreeA π i [a0, false, a2, a3, false] (by simp [ha0]) (by simp [ha2]))
      (by
        have := run_toAlt_eq_getD_fT_s π i [a0, false, a2, a3, false] 3
        rw [hF, this]
        simp [ha3])
    simp [hpar, hm, ha5]
  have : 6 * (i + 1) = 6 * i + 6 := by ring
  rw [this, e6, run_toAlt_eq_frameTranscript_succ, run_toAlt_eq_framePair_eq]

private lemma run_toAlt_eq_S_all {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (π, kA, kB)) (n : ℕ) :
    run_toAlt_eq_S (P.toAlt D C) κ rA rB (6 * n) = frameTranscript n π := by
  induction n with
  | zero => simp [run_toAlt_eq_S, frameTranscript]
  | succ n ih => exact run_toAlt_eq_S_frame hstep n ih

/-- The completed machine run persists at a larger clock, and its activation-party run has the
same outcome and transcript bound. -/
private theorem run_toAlt_eq_completed_run {P : MachineProtocol} {κ T : ℕ}
    {rA rB : List Bool} (hT : P.time κ ≤ T)
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    let o := P.outcome κ rA rB
    Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) T)
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) T)
      (4 * T + 4) = some o ∧ o.1.length ≤ 2 * T := by
  let o := P.outcome κ rA rB
  have hrun := MachineProtocol.some_outcome_of_length P hA hB
  have hrun' := Cslib.Kolmogorov.jointRunFor_mono (t' := T) hT hrun
  have hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) T)
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) T)
      (4 * T + 4) = some o := by
    exact (Cslib.Kolmogorov.jointRunFor_eq_stepRun P.alice
      ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) T).symm
      |>.trans hrun'
  have hlen := MachineProtocol.length_transcript_outcome_le_time P κ hA hB
  exact ⟨hstep, by simpa [o] using hlen.trans (Nat.mul_le_mul_left 2 hT)⟩

private theorem run_toAlt_eq_replay_keys {P : MachineProtocol} {D C κ : ℕ}
    {rA rB π : List Bool} {kA kB : List Bool}
    (hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
        (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
        (κ ^ D + C)) (4 * (κ ^ D + C) + 4) = some (π, kA, kB))
    (hEven : (extractAliceBits (frameTranscript (κ ^ D + C + 1) π)
      (κ ^ D + C)).2 = Cslib.Kolmogorov.evenBits π)
    (hOdd : (extractBobBits (frameTranscript (κ ^ D + C + 1) π)
      (κ ^ D + C + 1)).2 = Cslib.Kolmogorov.oddBits π) :
    (P.toAlt D C).outA κ [] rA (frameTranscript (κ ^ D + C + 1) π) =
        padKey (κ ^ D + C) kA ∧
      (P.toAlt D C).outB κ [] rB (frameTranscript (κ ^ D + C + 1) π) =
        padKey (κ ^ D + C) kB := by
  let T := κ ^ D + C
  let PA := P.alice.toPartyStep
    ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) T
  let PB := P.bob.toPartyStep
    ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) T
  have htrace := Cslib.Kolmogorov.stepRun_trace hstep (4 * T + 4) (by omega)
  rcases htrace with ⟨_, _, hOutA, hOutB⟩
  have hOutA' :
      (PA.replay PA.init ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
        List.replicate (4 * T + 4) none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? =
        some kA := by
    change (PA.replay PA.init ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
      List.replicate (4 * T + 4) none)).findSome? (fun a =>
        match a with
        | .halt out => some out
        | _ => none) = some kA
    exact hOutA
  have hOutB' :
      (PB.replay PB.init (((Cslib.Kolmogorov.evenBits π).map some) ++
        List.replicate (4 * T + 4) none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? =
        some kB := by
    change (PB.replay PB.init (((Cslib.Kolmogorov.evenBits π).map some) ++
      List.replicate (4 * T + 4) none)).findSome? (fun a =>
        match a with
        | .halt out => some out
        | _ => none) = some kB
    exact hOutB
  constructor
  · change padKey T ((PA.replay PA.init
      ((none :: (extractBobBits (frameTranscript (T + 1) π) (T + 1)).2.map some) ++
        List.replicate (4 * T + 4) none)).findSome?
          Cslib.Kolmogorov.PartyAct.haltOut? |>.getD []) = padKey T kA
    rw [hOdd, hOutA']
    rfl
  · change padKey T ((PB.replay PB.init
      (((extractAliceBits (frameTranscript (T + 1) π) T).2.map some) ++
        List.replicate (4 * T + 4) none)).findSome?
          Cslib.Kolmogorov.PartyAct.haltOut? |>.getD []) = padKey T kB
    rw [hEven, hOutB']
    rfl

/-- When the clock `κ ^ D + C` covers the time of the protocol, the run of `P.toAlt D C` on
coins of the prescribed lengths is the framed transcript and the padded keys of `P`. -/
theorem MachineProtocol.run_toAlt_eq {P : MachineProtocol} {D C κ : ℕ}
    (hT : P.time κ ≤ κ ^ D + C) {rA rB : List Bool}
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    let o := P.outcome κ rA rB
    (P.toAlt D C).run κ [] [] rA rB =
      (frameTranscript (κ ^ D + C + 1) o.1,
       padKey (κ ^ D + C) o.2.1,
       padKey (κ ^ D + C) o.2.2) := by
  intro o
  have hdata := run_toAlt_eq_completed_run hT hA hB
  have hstep : Cslib.Kolmogorov.stepRun
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit) (κ ^ D + C))
      (4 * (κ ^ D + C) + 4) = some (o.1, o.2.1, o.2.2) := hdata.1
  have hπ : o.1.length ≤ 2 * (κ ^ D + C) := hdata.2
  have htr : (P.toAlt D C).transcript κ [] [] rA rB = frameTranscript (κ ^ D + C + 1) o.1 :=
    run_toAlt_eq_S_all hstep (κ ^ D + C + 1)
  have hEven : (extractAliceBits (frameTranscript (κ ^ D + C + 1) o.1)
      (κ ^ D + C)).2 = Cslib.Kolmogorov.evenBits o.1 := by
    rw [run_toAlt_eq_extA]
    · simp only
      apply List.take_of_length_le
      simp; omega
    · intro j hj
      have := run_toAlt_eq_fT_agree o.1 (κ ^ D + C + 1) [] j hj
      simp only [List.append_nil] at this
      exact ⟨this.1, this.2.1⟩
  have hOdd : (extractBobBits (frameTranscript (κ ^ D + C + 1) o.1)
      (κ ^ D + C + 1)).2 = Cslib.Kolmogorov.oddBits o.1 := by
    rw [run_toAlt_eq_extB]
    · simp only
      apply List.take_of_length_le
      simp; omega
    · intro j hj
      have := run_toAlt_eq_fT_agree o.1 (κ ^ D + C + 1) [] j hj
      simp only [List.append_nil] at this
      exact ⟨this.2.2.1, this.2.2.2⟩
  have hkeys := run_toAlt_eq_replay_keys hstep hEven hOdd
  change
    ((P.toAlt D C).transcript κ [] [] rA rB,
      (P.toAlt D C).outA κ [] rA ((P.toAlt D C).transcript κ [] [] rA rB),
      (P.toAlt D C).outB κ [] rB ((P.toAlt D C).transcript κ [] [] rA rB)) =
    (frameTranscript (κ ^ D + C + 1) o.1, padKey (κ ^ D + C) o.2.1,
      padKey (κ ^ D + C) o.2.2)
  rw [htr, hkeys.1, hkeys.2]

private theorem isPoly_toAlt_msgA_filterMap_if_some {α β : Type}
    (l : List α) (test : α → Bool) (f : α → β) :
    l.filterMap (fun a => if test a then some (f a) else none) =
      (l.filter test).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : test a <;> simp [h, ih]

private theorem isPoly_toAlt_msgA_extract_bob_bits :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => extractBobBits p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBits) := by
  let encPair := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary
  let flag := fun q : List Bool × ℕ => fun j => q.1.getD (6 * j + 3) false
  let bit := fun q : List Bool × ℕ => fun j => q.1.getD (6 * j + 5) false
  have htrans : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => p.1) encPair Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hcount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => p.2) encPair Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hrange := Turing.MultiTapeTM.ComputableInPolyTime.range.comp hcount
  have hpindex : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => 6 * q.2 + 3)
      (Turing.MultiTapeTM.encProd encPair Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary := by
    have hmul := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const 6).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.snd encPair Turing.MultiTapeTM.encUnary))
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hmul.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 3))
  have hpindex' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => 6 * q.2 + 5)
      (Turing.MultiTapeTM.encProd encPair Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary := by
    have hmul := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const 6).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.snd encPair Turing.MultiTapeTM.encUnary))
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hmul.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 5))
  have htrans' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => q.1.1)
      (Turing.MultiTapeTM.encProd encPair Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hflag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => flag q.1 q.2)
      (Turing.MultiTapeTM.encProd encPair Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput htrans' hpindex false
  have hbit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => bit q.1 q.2)
      (Turing.MultiTapeTM.encProd encPair Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput htrans' hpindex' false
  have hall := Turing.MultiTapeTM.ComputableInPolyTime.allWithInput
    (test := flag) hrange hflag
  have hfiltered := Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput
    (test := flag) hrange hflag
  have hselectedFramed :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hfiltered hbit
  have hselected := (Turing.MultiTapeTM.bits_encList_polyTime
    Turing.MultiTapeTM.encBool).2.comp hselectedFramed
  have hselected' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (List.range p.2).filterMap
          (fun j => if flag p j then some (bit p j) else none))
      encPair Turing.MultiTapeTM.encBits := by
    convert hselected using 1
    funext p
    exact isPoly_toAlt_msgA_filterMap_if_some _ _ _
  have hparts := hall.prod hselected'
  simpa only [Function.comp_apply, extractBobBits, flag, bit] using hparts

private theorem isPoly_toAlt_msgA_action_projection
    (acts : List Cslib.Kolmogorov.PartyAct) (i : ℕ) :
    actSendFlag (acts[i]?) =
        (!(Cslib.Kolmogorov.encPartyAct
          (acts.getD i Cslib.Kolmogorov.PartyAct.stuck)).getD 0 true &&
          !(Cslib.Kolmogorov.encPartyAct
            (acts.getD i Cslib.Kolmogorov.PartyAct.stuck)).getD 1 true) ∧
      actSendBit (acts[i]?) =
        ((!(Cslib.Kolmogorov.encPartyAct
            (acts.getD i Cslib.Kolmogorov.PartyAct.stuck)).getD 0 true &&
          !(Cslib.Kolmogorov.encPartyAct
            (acts.getD i Cslib.Kolmogorov.PartyAct.stuck)).getD 1 true) &&
          (Cslib.Kolmogorov.encPartyAct
            (acts.getD i Cslib.Kolmogorov.PartyAct.stuck)).getD 2 false) := by
  have hget : acts.getD i Cslib.Kolmogorov.PartyAct.stuck =
      (acts[i]?).getD Cslib.Kolmogorov.PartyAct.stuck := by
    simp [List.getD_eq_getElem?_getD]
  cases h : acts[i]? with
  | none => simp [actSendFlag, actSendBit, h, Cslib.Kolmogorov.encPartyAct,
      Cslib.Kolmogorov.encPartyActFun]
  | some a => cases a <;> simp [actSendFlag, actSendBit, h,
      Cslib.Kolmogorov.encPartyAct, Cslib.Kolmogorov.encPartyActFun]

/-- Alice's alternating message function is polynomial-time on the protocol's encoded input. -/
private theorem isPoly_toAlt_msgA (P : MachineProtocol) (D C : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (P.toAlt D C).msgA p.1 p.2.1 p.2.2.1 p.2.2.2)
      AltProtocol.encPartyIn Turing.MultiTapeTM.encBool := by
  classical
  let Input := ℕ × (List Bool × (List Bool × List Bool))
  let encInput := AltProtocol.encPartyIn
  let idx : Input → ℕ := fun p => p.2.2.2.length / 6
  let PA : Input → Cslib.Kolmogorov.PartyStep Cslib.Kolmogorov.PartyState := fun p =>
    P.alice.toPartyStep ((Cslib.Kolmogorov.sdNat p.1 ++ p.2.2.1).map
      Turing.MultiTapeTM.Universal.eBit) (p.1 ^ D + C)
  let acts : Input → List Cslib.Kolmogorov.PartyAct := fun p =>
    (PA p).replay (PA p).init (none :: (extractBobBits p.2.2.2 (idx p)).2.map some)
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => p.1) encInput Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun p : Input => p.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))
      Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => p.2)
      encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun p : Input => p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))) _
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hrA := hrest.snd'.fst'
  have hτ := hrest.snd'.snd'
  have hT : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => p.1 ^ D + C) encInput Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).comp hκ)
      (Turing.MultiTapeTM.ComputableInPolyTime.const C)
  have hword : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => Cslib.Kolmogorov.sdNat p.1 ++ p.2.2.1)
      encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Cslib.Kolmogorov.computableInPolyTime_sdNat_unary.comp hκ) hrA
  have hτlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hτ
  have hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encInput Turing.MultiTapeTM.encUnary := by
    dsimp [idx]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 6).comp hτlen
  have hprev : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => extractBobBits p.2.2.2 (idx p)) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBits) := by
    exact isPoly_toAlt_msgA_extract_bob_bits.comp (hτ.prod hidx)
  have hprevList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => (extractBobBits p.2.2.2 (idx p)).2)
      encInput (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) := by
    exact (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).1.comp
      hprev.snd'
  have hsome : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Input × Bool => some q.2)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBool)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.optionSome
      Turing.MultiTapeTM.encBool).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encInput Turing.MultiTapeTM.encBool)
  have hprevSome := Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
    (f := fun (_ : Input) b => some b) hprevList hsome
  have hevents : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => none :: ((extractBobBits p.2.2.2 (idx p)).2.map some))
      encInput (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.cons
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const (none : Option Bool)).prod hprevSome)
  have hReplayInput := hT.prod (hword.prod hevents)
  have hActs : Turing.MultiTapeTM.ComputableInPolyTime acts encInput
      (Turing.MultiTapeTM.encList Cslib.Kolmogorov.encPartyAct) := by
    have h := (Cslib.Kolmogorov.computableInPolyTime_partyDescReplay P.alice).comp
      hReplayInput
    convert h using 1; funext p; simp [acts, PA, idx,
      Cslib.Kolmogorov.PartyDesc.toPartyStep]
  have hGetAction : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => (acts p).getD (idx p) Cslib.Kolmogorov.PartyAct.stuck)
      encInput Cslib.Kolmogorov.encPartyAct :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hActs hidx
      Cslib.Kolmogorov.PartyAct.stuck
  have hActionWord := Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp hGetAction
  have hword0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hActionWord
    (Turing.MultiTapeTM.ComputableInPolyTime.const 0) true
  have hword1 := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hActionWord
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1) true
  have hword2 := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hActionWord
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2) false
  have hSendFlag := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    ((Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hword0).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hword1))
  have hSendBit := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hSendFlag.prod hword2)
  have hFlag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => actSendFlag ((acts p)[idx p]?)) encInput Turing.MultiTapeTM.encBool := by
    convert hSendFlag using 1
    funext p
    exact (isPoly_toAlt_msgA_action_projection (acts p) (idx p)).1
  have hBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => actSendBit ((acts p)[idx p]?)) encInput Turing.MultiTapeTM.encBool := by
    convert hSendBit using 1
    funext p
    exact (isPoly_toAlt_msgA_action_projection (acts p) (idx p)).2
  have hAlive := hprev.fst'
  have hAt := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hτ
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const 6).prod hidx)) false
  have hrem := Turing.MultiTapeTM.ComputableInPolyTime.unary_mod'
    hτlen (Turing.MultiTapeTM.ComputableInPolyTime.const 6)
  have hrem0 := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hrem
    (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have hrem2 := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hrem
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hmsg0 := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hAlive.prod hFlag)
  have hmsg2 := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hAt.prod hBit)
  have hfinal := hrem0.ite' hmsg0 (hrem2.ite' hmsg2
    (Turing.MultiTapeTM.ComputableInPolyTime.const false))
  convert hfinal using 1
  funext p
  dsimp only [Function.comp_apply, MachineProtocol.toAlt, idx, PA, acts]
  by_cases h0 : p.2.2.2.length % 6 = 0
  · simp [h0]
  · by_cases h2 : p.2.2.2.length % 6 = 2 <;> simp [h0, h2]

/-- Bob's alternating message function is polynomial-time on the protocol's encoded input. -/
private theorem isPoly_toAlt_msgB_extract_alice :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        extractAliceBits p.2.2.2 (p.2.2.2.length / 6))
      AltProtocol.encPartyIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBits) := by
  let enc := AltProtocol.encPartyIn
  have hτ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2) enc
      Turing.MultiTapeTM.encBits := by fun_prop
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length) enc
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hτ
  have hi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length / 6) enc
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 6).comp hlen
  have hcount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length / 6 + 1) enc
      Turing.MultiTapeTM.encUnary := hi.unary_add' (.const 1)
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        List.range (p.2.2.2.length / 6 + 1)) enc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hcount
  have htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × ℕ =>
        q.1.2.2.2.getD (6 * q.2) false)
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by fun_prop
  have hlive : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (List.range (p.2.2.2.length / 6 + 1)).all
          (fun j => p.2.2.2.getD (6 * j) false)) enc Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.allWithInput hrange htest
  have hflag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × ℕ =>
        q.1.2.2.2.getD (6 * q.2) false)
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := htest
  have hbit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × ℕ =>
        q.1.2.2.2.getD (6 * q.2 + 2) false)
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by fun_prop
  have hsome : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × ℕ =>
        some (q.1.2.2.2.getD (6 * q.2 + 2) false))
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.optionSome Turing.MultiTapeTM.encBool).comp hbit
  have hopt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × ℕ =>
        if q.1.2.2.2.getD (6 * q.2) false then
          some (q.1.2.2.2.getD (6 * q.2 + 2) false) else none)
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) :=
    hflag.ite' hsome (.const none)
  have hopts : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (List.range (p.2.2.2.length / 6 + 1)).map fun j =>
          if p.2.2.2.getD (6 * j) false then
            some (p.2.2.2.getD (6 * j + 2) false) else none)
      enc (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hrange hopt
  have hvalue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × Option Bool => q.2)
      (Turing.MultiTapeTM.encProd enc
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by fun_prop
  have hfallback : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : (ℕ × (List Bool × (List Bool × List Bool))) × Option Bool => ([] : List Bool))
      (Turing.MultiTapeTM.encProd enc
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) := .const []
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (((ℕ × (List Bool × (List Bool × List Bool))) × Option Bool) × Bool) => [q.2])
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd enc
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
        Turing.MultiTapeTM.encBool)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) := by fun_prop
  have htoList0 := Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
      (value := fun q : (ℕ × (List Bool × (List Bool × List Bool))) × Option Bool => q.2)
      (fallback := fun _ => ([] : List Bool))
      (body := fun _ b => [b]) hvalue hfallback hbody
  have htoList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × Option Bool => q.2.toList)
      (Turing.MultiTapeTM.encProd enc
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    htoList0.of_enc_eq fun q => by cases q.2 <;> rfl
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (List.range (p.2.2.2.length / 6 + 1)).filterMap
          (fun j => if p.2.2.2.getD (6 * j) false then
            some (p.2.2.2.getD (6 * j + 2) false) else none))
      enc (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) := by
    simpa only [List.flatMap_map, List.filterMap_eq_flatMap_toList,
      Function.comp_apply] using
      (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput
        (encIn := enc) (encA := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
        (encB := Turing.MultiTapeTM.encBool)
        (f := fun (_ : ℕ × (List Bool × (List Bool × List Bool))) (o : Option Bool) => o.toList)
        hopts htoList)
  have hbitsRaw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (extractAliceBits p.2.2.2 (p.2.2.2.length / 6)).2)
      enc Turing.MultiTapeTM.encBits := by
    have htmp := Turing.MultiTapeTM.ComputableInPolyTime.listToBits.comp hbits
    exact htmp.of_enc_eq fun p => by rfl
  have hlive' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (extractAliceBits p.2.2.2 (p.2.2.2.length / 6)).1)
      enc Turing.MultiTapeTM.encBool := by simpa [extractAliceBits] using hlive
  exact Turing.MultiTapeTM.ComputableInPolyTime.pair hlive' hbitsRaw

private theorem isPoly_toAlt_msgB_replay_bob (P : MachineProtocol) (D C : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        let PB := P.bob.toPartyStep
          ((Cslib.Kolmogorov.sdNat p.1 ++ p.2.2.1).map Turing.MultiTapeTM.Universal.eBit)
          (p.1 ^ D + C)
        PB.replay PB.init
          ((extractAliceBits p.2.2.2 (p.2.2.2.length / 6)).2.map some))
      AltProtocol.encPartyIn (Turing.MultiTapeTM.encList Cslib.Kolmogorov.encPartyAct) := by
  let enc := AltProtocol.encPartyIn
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1) enc
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hbudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1 ^ D + C) enc
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).comp hκ |>.unary_add' (.const C)
  have hcoins : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.1) enc
      Turing.MultiTapeTM.encBits := by fun_prop
  have hsd := Cslib.Kolmogorov.computableInPolyTime_sdNat_unary.comp hκ
  have hword := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hsd hcoins
  have hExtract := isPoly_toAlt_msgB_extract_alice
  have hAliceBits := (Turing.MultiTapeTM.ComputableInPolyTime.snd
    Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBits).comp hExtract
  have hAliceList := Turing.MultiTapeTM.ComputableInPolyTime.bitsToList.comp hAliceBits
  have hEvents := (Turing.MultiTapeTM.ComputableInPolyTime.map
    (Turing.MultiTapeTM.ComputableInPolyTime.optionSome Turing.MultiTapeTM.encBool)).comp hAliceList
  have hReplayInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (p.1 ^ D + C,
          (Cslib.Kolmogorov.sdNat p.1 ++ p.2.2.1,
            ((extractAliceBits p.2.2.2 (p.2.2.2.length / 6)).2.map some))))
      enc
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) :=
    hbudget.prod (hword.prod hEvents)
  have hReplay := (Cslib.Kolmogorov.computableInPolyTime_partyDescReplay P.bob).comp hReplayInput
  exact hReplay.of_enc_eq fun p => by rfl

private theorem isPoly_toAlt_msgB (P : MachineProtocol) (D C : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (P.toAlt D C).msgB p.1 p.2.1 p.2.2.1 p.2.2.2)
      AltProtocol.encPartyIn Turing.MultiTapeTM.encBool := by
  let enc := AltProtocol.encPartyIn
  have hτ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2) enc
      Turing.MultiTapeTM.encBits := by fun_prop
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length) enc
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hτ
  have hi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length / 6) enc
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 6).comp hlen
  have hmod : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length % 6) enc
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hlen (.const 6)
  have hExtract := isPoly_toAlt_msgB_extract_alice
  have hLive := (Turing.MultiTapeTM.ComputableInPolyTime.fst
    Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBits).comp hExtract
  let bobActions : (ℕ × (List Bool × (List Bool × List Bool))) →
      List Cslib.Kolmogorov.PartyAct := fun p =>
    let PB := P.bob.toPartyStep
      ((Cslib.Kolmogorov.sdNat p.1 ++ p.2.2.1).map Turing.MultiTapeTM.Universal.eBit)
      (p.1 ^ D + C)
    PB.replay PB.init
      ((extractAliceBits p.2.2.2 (p.2.2.2.length / 6)).2.map some)
  let bobAction : (ℕ × (List Bool × (List Bool × List Bool))) →
      Option Cslib.Kolmogorov.PartyAct := fun p =>
    (bobActions p)[p.2.2.2.length / 6]?
  have hActions : Turing.MultiTapeTM.ComputableInPolyTime bobActions enc
      (Turing.MultiTapeTM.encList Cslib.Kolmogorov.encPartyAct) := by
    dsimp [bobActions]
    exact isPoly_toAlt_msgB_replay_bob P D C
  have hAt : Turing.MultiTapeTM.ComputableInPolyTime bobAction enc
      (Turing.MultiTapeTM.encSilentOption Cslib.Kolmogorov.encPartyAct) := by
    dsimp [bobAction]
    exact Turing.MultiTapeTM.ComputableInPolyTime.getElem? hActions hi
  let sendFlagAct : Cslib.Kolmogorov.PartyAct → Bool
    | .send _ => true
    | _ => false
  let sendBitAct : Cslib.Kolmogorov.PartyAct → Bool
    | .send b => b
    | _ => false
  let rawSendFlag : List Bool → Bool := fun w => !(w.getD 0 true) && !(w.getD 1 true)
  let rawSendBit : List Bool → Bool := fun w => rawSendFlag w && w.getD 2 false
  have hrawSendFlag : Turing.MultiTapeTM.ComputableInPolyTime rawSendFlag
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool := by fun_prop
  have hrawSendBit : Turing.MultiTapeTM.ComputableInPolyTime rawSendBit
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool := by fun_prop
  have hPartyWordId := Turing.MultiTapeTM.ComputableInPolyTime.id'
    (encIn := Cslib.Kolmogorov.encPartyAct)
  have hPartyWord : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : Cslib.Kolmogorov.PartyAct => Cslib.Kolmogorov.encPartyAct a)
      Cslib.Kolmogorov.encPartyAct Turing.MultiTapeTM.encBits :=
    hPartyWordId.of_enc_eq (fun _ => rfl)
  have hSendFlagAct : Turing.MultiTapeTM.ComputableInPolyTime sendFlagAct
      Cslib.Kolmogorov.encPartyAct Turing.MultiTapeTM.encBool :=
    (hrawSendFlag.comp hPartyWord).of_enc_eq fun a => by
      cases a <;> simp [sendFlagAct, rawSendFlag, Cslib.Kolmogorov.encPartyAct,
        Cslib.Kolmogorov.encPartyActFun]
  have hSendBitAct : Turing.MultiTapeTM.ComputableInPolyTime sendBitAct
      Cslib.Kolmogorov.encPartyAct Turing.MultiTapeTM.encBool :=
    (hrawSendBit.comp hPartyWord).of_enc_eq fun a => by
      cases a <;> simp [sendBitAct, rawSendFlag, rawSendBit, Cslib.Kolmogorov.encPartyAct,
        Cslib.Kolmogorov.encPartyActFun]
  have hSendFlagBody := hSendFlagAct.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.snd enc Cslib.Kolmogorov.encPartyAct)
  have hSendBitBody := hSendBitAct.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.snd enc Cslib.Kolmogorov.encPartyAct)
  have hActionFlag0 := Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
      (value := bobAction) (fallback := fun _ => false)
      (body := fun _ a => sendFlagAct a) hAt (.const false) hSendFlagBody
  have hActionBit0 := Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
      (value := bobAction) (fallback := fun _ => false)
      (body := fun _ a => sendBitAct a) hAt (.const false) hSendBitBody
  have hActionFlag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => Cslib.Crypto.actSendFlag (bobAction p)) enc Turing.MultiTapeTM.encBool :=
    hActionFlag0.of_enc_eq fun p => by
      cases h : bobAction p with
      | none => rfl
      | some a => cases a <;> rfl
  have hActionBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => Cslib.Crypto.actSendBit (bobAction p)) enc Turing.MultiTapeTM.encBool :=
    hActionBit0.of_enc_eq fun p => by
      cases h : bobAction p with
      | none => rfl
      | some a => cases a <;> rfl
  have hBranch3 := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hLive.prod hActionFlag)
  have hTranscriptBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.2.getD (6 * (p.2.2.2.length / 6) + 3) false)
      enc Turing.MultiTapeTM.encBool := by fun_prop
  have hBranch5 := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hTranscriptBit.prod hActionBit)
  have heq3 := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hmod (.const 3)
  have heq5 := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hmod (.const 5)
  have hresult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        if p.2.2.2.length % 6 == 3 then
          (extractAliceBits p.2.2.2 (p.2.2.2.length / 6)).1 &&
            Cslib.Crypto.actSendFlag (bobAction p)
        else if p.2.2.2.length % 6 == 5 then
          p.2.2.2.getD (6 * (p.2.2.2.length / 6) + 3) false &&
            Cslib.Crypto.actSendBit (bobAction p)
        else false)
      enc Turing.MultiTapeTM.encBool :=
    heq3.ite' hBranch3 (heq5.ite' hBranch5 (.const false))
  apply hresult.of_enc_eq
  intro p
  simp only [Turing.MultiTapeTM.encBool_apply]
  unfold MachineProtocol.toAlt
  dsimp [bobAction, bobActions]
  by_cases h3 : p.2.2.2.length % 6 = 3
  · simp [h3]
  · by_cases h5 : p.2.2.2.length % 6 = 5 <;> simp [h3, h5]

/-- Alice's padded output function is polynomial-time on the protocol's encoded input. -/
private theorem isPoly_toAlt_outA (P : MachineProtocol) (D C : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (P.toAlt D C).outA p.1 p.2.1 p.2.2.1 p.2.2.2)
      AltProtocol.encPartyIn Turing.MultiTapeTM.encBits := by
  let encIn := AltProtocol.encPartyIn
  let T : (ℕ × (List Bool × (List Bool × List Bool))) → ℕ := fun p => p.1 ^ D + C
  let extract : (ℕ × (List Bool × (List Bool × List Bool))) → List Bool := fun p =>
    (extractBobBits p.2.2.2 (T p + 1)).2
  let events : (ℕ × (List Bool × (List Bool × List Bool))) → List (Option Bool) := fun p =>
    none :: ((extract p).map some ++ List.replicate (4 * T p + 4) none)
  let word : (ℕ × (List Bool × (List Bool × List Bool))) → List Bool := fun p =>
    Cslib.Kolmogorov.sdNat p.1 ++ p.2.2.1
  let acts : (ℕ × (List Bool × (List Bool × List Bool))) → List PartyAct := fun p =>
    let A := P.alice.toPartyStep ((word p).map Turing.MultiTapeTM.Universal.eBit) (T p)
    A.replay A.init (events p)
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1)
      encIn Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hTpow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1 ^ D)
      encIn Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).comp hκ
  have hT : Turing.MultiTapeTM.ComputableInPolyTime T encIn Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hTpow.prod (Turing.MultiTapeTM.ComputableInPolyTime.const C))
  have hr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.1)
      encIn Turing.MultiTapeTM.encBits := by
    fun_prop
  have hword : Turing.MultiTapeTM.ComputableInPolyTime word encIn Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Cslib.Kolmogorov.computableInPolyTime_sdNat_unary.comp hκ) hr
  have hExtract : Turing.MultiTapeTM.ComputableInPolyTime extract encIn
      Turing.MultiTapeTM.encBits := by
    have hcount : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ℕ × (List Bool × (List Bool × List Bool)) => T p + 1)
        encIn Turing.MultiTapeTM.encUnary := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
        (hT.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
    have hrange := Turing.MultiTapeTM.ComputableInPolyTime.range.comp hcount
    let emit : (ℕ × (List Bool × (List Bool × List Bool))) → ℕ → List Bool :=
      fun p j =>
          if p.2.2.2.getD (6 * j + 3) false then
            [p.2.2.2.getD (6 * j + 5) false]
          else []
    have hbody : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × ℕ => emit q.1 q.2)
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits := by
      fun_prop
    have hflat := Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
      (f := emit) hrange hbody
    have hfilterFlat (p : ℕ × (List Bool × (List Bool × List Bool)))
        (l : List ℕ) :
        l.filterMap (fun j =>
          if p.2.2.2.getD (6 * j + 3) false then
            some (p.2.2.2.getD (6 * j + 5) false)
          else none) = l.flatMap (emit p) := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        have ih' := by
          simpa only [List.getD_eq_getElem?_getD] using ih
        by_cases h : p.2.2.2.getD (6 * j + 3) false
        · have h' : (p.2.2.2[6 * j + 3]?).getD false = true := by
            simpa only [List.getD_eq_getElem?_getD] using h
          simp [h', emit, ih', List.getD_eq_getElem?_getD]
        · have h' : ¬(p.2.2.2[6 * j + 3]?).getD false = true := by
            simpa only [List.getD_eq_getElem?_getD] using h
          simp [h', emit, ih', List.getD_eq_getElem?_getD]
    refine hflat.of_enc_eq (encD := Turing.MultiTapeTM.encBits) (g := extract) ?_
    intro p
    dsimp [extract, extractBobBits]
    exact hfilterFlat p _
  have hextractList : Turing.MultiTapeTM.ComputableInPolyTime extract encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).1.comp hExtract
  have hmap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => (extract p).map some)
      encIn (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
    apply Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hextractList
    fun_prop
  have hzeros : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        List.replicate (4 * T p + 4) (none : Option Bool))
      encIn (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
    fun_prop
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => (extract p).map some ++
        List.replicate (4 * T p + 4) (none : Option Bool))
      encIn (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listAppend' hmap hzeros
  have hEvents : Turing.MultiTapeTM.ComputableInPolyTime events encIn
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
    simpa only [events, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.cons
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.const none).prod htail)
  have hwordEvents := Turing.MultiTapeTM.ComputableInPolyTime.pair
    (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))) hword hEvents
  have hpre : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => (T p, (word p, events p))) encIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) hT hwordEvents
  have hReplay := (computableInPolyTime_partyDescReplay P.alice).comp hpre
  have hcode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : PartyAct => encPartyAct a) encPartyAct Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.id' :
      Turing.MultiTapeTM.ComputableInPolyTime id encPartyAct encPartyAct).of_enc_eq
        (encD := Turing.MultiTapeTM.encBits) (g := encPartyAct) (by intro a; rfl)
  let rawHalt : List Bool → Option (List Bool) := fun w =>
    if !w.getD 0 true && w.getD 1 false then some (w.drop 2) else none
  have hrawHalt : Turing.MultiTapeTM.ComputableInPolyTime rawHalt
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    dsimp [rawHalt]
    fun_prop
  have hhaltOut : Turing.MultiTapeTM.ComputableInPolyTime PartyAct.haltOut? encPartyAct
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    have h := hrawHalt.comp hcode
    refine h.of_enc_eq (encD := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits)
      (g := PartyAct.haltOut?) ?_
    intro a
    cases a <;> simp [rawHalt, encPartyAct, encPartyActFun, PartyAct.haltOut?]
  have hflag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : PartyAct => (PartyAct.haltOut? a).isSome) encPartyAct
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionIsSome hhaltOut
  let test : (ℕ × (List Bool × (List Bool × List Bool))) → PartyAct → Bool :=
    fun _ a => (PartyAct.haltOut? a).isSome
  have htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × PartyAct => test q.1 q.2)
      (Turing.MultiTapeTM.encProd encIn encPartyAct) Turing.MultiTapeTM.encBool := by
    simpa only [Function.comp_def, test] using
      hflag.comp (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn encPartyAct)
  have hfirst := Turing.MultiTapeTM.ComputableInPolyTime.findWithInput hReplay htest
  let bodyOut : (ℕ × (List Bool × (List Bool × List Bool))) → PartyAct →
      Option (List Bool) := fun _ a => PartyAct.haltOut? a
  have hbodyOut : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × (List Bool × (List Bool × List Bool))) × PartyAct =>
        bodyOut q.1 q.2)
      (Turing.MultiTapeTM.encProd encIn encPartyAct)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    simpa only [Function.comp_def, bodyOut] using hhaltOut.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn encPartyAct)
  have hopt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        ((acts p).find? (fun a => (PartyAct.haltOut? a).isSome)).elim
        none PartyAct.haltOut?) encIn
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
    hfirst.optionElimWithInput (body := bodyOut)
      (Turing.MultiTapeTM.ComputableInPolyTime.const none) hbodyOut
  have hfind (l : List PartyAct) :
      ((l.find? (fun a => (PartyAct.haltOut? a).isSome)).elim none PartyAct.haltOut?) =
        l.findSome? PartyAct.haltOut? := by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : PartyAct.haltOut? a <;> simp [h, ih]
  have hkey : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        ((acts p).findSome? PartyAct.haltOut?).getD []) encIn
      Turing.MultiTapeTM.encBits := by
    refine (Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hopt
      (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool))).of_enc_eq
      (encD := Turing.MultiTapeTM.encBits)
      (g := fun p => ((acts p).findSome? PartyAct.haltOut?).getD []) ?_
    intro p
    rw [hfind]
  have hpad := computableInPolyTime_padKey.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.pair hT hkey)
  simpa [MachineProtocol.toAlt, T, word, events, extract, acts, Function.comp_def] using hpad

private theorem isPoly_toAlt_outB_first_halt_eq (acts : List PartyAct) :
    ((acts.find? (fun a => (PartyAct.haltOut? a).isSome)).map
      (fun a => (PartyAct.haltOut? a).getD [])).getD [] =
      (acts.findSome? PartyAct.haltOut?).getD [] := by
  induction acts with
  | nil => simp
  | cons a acts ih =>
      cases a with
      | send b =>
          rw [List.find?_cons_of_neg (p := fun a => (PartyAct.haltOut? a).isSome)
            (by simp [PartyAct.haltOut?])]
          simpa [PartyAct.haltOut?, List.findSome?_cons] using ih
      | halt out =>
          rw [List.find?_cons_of_pos (p := fun a => (PartyAct.haltOut? a).isSome)
            (by simp [PartyAct.haltOut?])]
          simp [PartyAct.haltOut?, List.findSome?_cons]
      | stuck =>
          rw [List.find?_cons_of_neg (p := fun a => (PartyAct.haltOut? a).isSome)
            (by simp [PartyAct.haltOut?])]
          simpa [PartyAct.haltOut?, List.findSome?_cons] using ih

/-- Bob's padded output function is polynomial-time on the protocol's encoded input. -/
private theorem isPoly_toAlt_outB (P : MachineProtocol) (D C : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (P.toAlt D C).outB p.1 p.2.1 p.2.2.1 p.2.2.2)
      AltProtocol.encPartyIn Turing.MultiTapeTM.encBits := by
  classical
  let Input := ℕ × (List Bool × (List Bool × List Bool))
  let T : Input → ℕ := fun p => p.1 ^ D + C
  let events : Input → List (Option Bool) := fun p =>
    ((extractAliceBits p.2.2.2 (T p)).2.map some) ++
      List.replicate (4 * T p + 4) none
  let partyInput : Input → List Bool := fun p => sdNat p.1 ++ p.2.2.1
  let acts : Input → List PartyAct := fun p =>
    (P.bob.toPartyStep ((partyInput p).map Turing.MultiTapeTM.Universal.eBit) (T p)).replay
      (P.bob.toPartyStep ((partyInput p).map Turing.MultiTapeTM.Universal.eBit) (T p)).init
      (events p)
  let payload : PartyAct → List Bool := fun a => (PartyAct.haltOut? a).getD []
  let firstOut : Input → List Bool := fun p =>
    (((acts p).find? (fun a => (PartyAct.haltOut? a).isSome)).map payload).getD []
  have hT : Turing.MultiTapeTM.ComputableInPolyTime T AltProtocol.encPartyIn
      Turing.MultiTapeTM.encUnary := by
    have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun p : Input => p.1)
        AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hpow := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).comp hκ
    have hC : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : Input => C)
        AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const C
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp (hpow.prod hC))
      |>.of_enc_eq (fun p => rfl)
  have hRange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => List.range (T p + 1)) AltProtocol.encPartyIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    fun_prop
  have hEvents : Turing.MultiTapeTM.ComputableInPolyTime events AltProtocol.encPartyIn
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
    have hMapped : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : Input => ((extractAliceBits p.2.2.2 (T p)).2.map some))
        AltProtocol.encPartyIn
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encSilentOption
          Turing.MultiTapeTM.encBool)) := by
      have hEventStep : Turing.MultiTapeTM.ComputableInPolyTime
          (fun q : Input × ℕ =>
            if q.1.2.2.2.getD (6 * q.2) false then
              [some (q.1.2.2.2.getD (6 * q.2 + 2) false)] else [])
          (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) := by
        dsimp only [Input]
        fun_prop
      have hMappedRaw := Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput
        (f := fun p j => if p.2.2.2.getD (6 * j) false then
          [some (p.2.2.2.getD (6 * j + 2) false)] else []) hRange hEventStep
      exact hMappedRaw.of_enc_eq (fun p => by
        dsimp only [extractAliceBits]
        rw [List.filterMap_eq_flatMap_toList, List.map_flatMap]
        apply congrArg (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
        apply List.flatMap_congr
        intro j hj
        by_cases h : p.2.2.2[6 * j]?.getD false = true <;> simp [h])
    have hPadding : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : Input => List.replicate (4 * T p + 4) none) AltProtocol.encPartyIn
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encSilentOption
          Turing.MultiTapeTM.encBool)) := by
      have hCount : Turing.MultiTapeTM.ComputableInPolyTime
          (fun p : Input => 4 * T p + 4) AltProtocol.encPartyIn
          Turing.MultiTapeTM.encUnary := by
        have hFour : Turing.MultiTapeTM.ComputableInPolyTime
            (fun _ : Input => 4) AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
          Turing.MultiTapeTM.ComputableInPolyTime.const 4
        have hMul := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
          (hFour.prod hT)
        have hMul' : Turing.MultiTapeTM.ComputableInPolyTime
            (fun p : Input => 4 * T p) AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
          hMul.of_enc_eq (fun _ => rfl)
        exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
          (hMul'.prod hFour)).of_enc_eq (fun _ => rfl)
      have hNone : Turing.MultiTapeTM.ComputableInPolyTime
          (fun _ : Input => (none : Option Bool)) AltProtocol.encPartyIn
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) :=
        Turing.MultiTapeTM.ComputableInPolyTime.const none
      exact Turing.MultiTapeTM.ComputableInPolyTime.replicate hCount hNone
    have hAppend := Turing.MultiTapeTM.ComputableInPolyTime.listAppend' hMapped hPadding
    exact hAppend.of_enc_eq (fun p => rfl)
  have hPartyInput : Turing.MultiTapeTM.ComputableInPolyTime partyInput AltProtocol.encPartyIn
      Turing.MultiTapeTM.encBits := by
    have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun p : Input => p.1)
        AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hsd := Cslib.Kolmogorov.computableInPolyTime_sdNat_unary.comp hκ
    have hr : Turing.MultiTapeTM.ComputableInPolyTime (fun p : Input => p.2.2.1)
        AltProtocol.encPartyIn Turing.MultiTapeTM.encBits := by
      fun_prop
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hsd hr).of_enc_eq
      (fun p => rfl)
  have hReplayInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => (T p, (partyInput p, events p))) AltProtocol.encPartyIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) :=
    hT.prod (hPartyInput.prod hEvents)
  have hActs : Turing.MultiTapeTM.ComputableInPolyTime acts AltProtocol.encPartyIn
      (Turing.MultiTapeTM.encList encPartyAct) := by
    exact ((Cslib.Kolmogorov.computableInPolyTime_partyDescReplay P.bob).comp
      hReplayInput).of_enc_eq (fun p => rfl)
  have hTest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Input × PartyAct => (PartyAct.haltOut? q.2).isSome)
      (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn encPartyAct)
      Turing.MultiTapeTM.encBool := by
    let act : Input × PartyAct → PartyAct := fun q => q.2
    have hact : Turing.MultiTapeTM.ComputableInPolyTime act
        (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn encPartyAct)
        encPartyAct := Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
    have hsend : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : (Input × PartyAct) × Bool => false)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn encPartyAct)
          Turing.MultiTapeTM.encBool) Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.const false
    have hhalt : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : (Input × PartyAct) × List Bool => true)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn encPartyAct)
          Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.const true
    have hstuck : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : Input × PartyAct => false)
        (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn encPartyAct)
        Turing.MultiTapeTM.encBool := Turing.MultiTapeTM.ComputableInPolyTime.const false
    exact (Cslib.Kolmogorov.computableInPolyTime_partyActElim hact hsend hhalt hstuck)
      |>.of_enc_eq (fun q => by
        dsimp [act, PartyAct.haltOut?, Option.isSome]
        cases q.2 <;> rfl)
  have hFound : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => (acts p).find? (fun a => (PartyAct.haltOut? a).isSome))
      AltProtocol.encPartyIn (Turing.MultiTapeTM.encSilentOption encPartyAct) :=
    Turing.MultiTapeTM.ComputableInPolyTime.findWithInput hActs hTest
  have hPayload : Turing.MultiTapeTM.ComputableInPolyTime payload encPartyAct
      Turing.MultiTapeTM.encBits := by
    have hact : Turing.MultiTapeTM.ComputableInPolyTime (fun a : PartyAct => a)
        encPartyAct encPartyAct := Turing.MultiTapeTM.ComputableInPolyTime.id'
    have hsend : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : PartyAct × Bool => ([] : List Bool))
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
        Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.const []
    have hhalt : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : PartyAct × List Bool => p.2)
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
    have hstuck : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : PartyAct => ([] : List Bool)) encPartyAct Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    exact (Cslib.Kolmogorov.computableInPolyTime_partyActElim hact hsend hhalt hstuck)
      |>.of_enc_eq (fun a => by cases a <;> rfl)
  have hPayloadWithInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input × PartyAct => payload p.2)
      (Turing.MultiTapeTM.encProd AltProtocol.encPartyIn encPartyAct)
      Turing.MultiTapeTM.encBits :=
    hPayload.comp (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hFirstOut : Turing.MultiTapeTM.ComputableInPolyTime firstOut AltProtocol.encPartyIn
      Turing.MultiTapeTM.encBits := by
    have hMap := Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput
      (f := fun _ a => payload a) hFound hPayloadWithInput
    have hDefault : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : Input => ([] : List Bool)) AltProtocol.encPartyIn Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    simpa only [firstOut, payload] using hMap.optionGetDWithInput hDefault
  have hPadded : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Input => padKey (T p) (firstOut p)) AltProtocol.encPartyIn
      Turing.MultiTapeTM.encBits := by
    exact (computableInPolyTime_padKey.comp (hT.prod hFirstOut)).of_enc_eq (fun p => rfl)
  refine hPadded.of_enc_eq ?_
  intro p
  unfold MachineProtocol.toAlt
  dsimp only [T, partyInput, acts, firstOut, payload, events]
  exact congrArg (padKey (p.1 ^ D + C)) ((isPoly_toAlt_outB_first_halt_eq
    ((P.bob.toPartyStep ((sdNat p.1 ++ p.2.2.1).map Turing.MultiTapeTM.Universal.eBit)
      (p.1 ^ D + C)).replay
      (P.bob.toPartyStep ((sdNat p.1 ++ p.2.2.1).map Turing.MultiTapeTM.Universal.eBit)
        (p.1 ^ D + C)).init
      (((extractAliceBits p.2.2.2 (p.1 ^ D + C)).2.map some) ++
        List.replicate (4 * (p.1 ^ D + C) + 4) none))).symm)

/-- The alternating protocol of a polynomial-time machine protocol is polynomial-time. -/
theorem MachineProtocol.isPoly_toAlt {P : MachineProtocol} (hP : P.IsPoly) (D C : ℕ) :
    (P.toAlt D C).IsPoly := by
  rcases hP with ⟨_, hCoinsA, hCoinsB⟩
  have hRounds : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => 6 * (κ ^ D + C + 1))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  exact ⟨hRounds, hCoinsA, hCoinsB,
    isPoly_toAlt_msgA P D C, isPoly_toAlt_msgB P D C,
    isPoly_toAlt_outA P D C, isPoly_toAlt_outB P D C⟩

/-- When the clock covers the time of the protocol, the keys of `P.toAlt D C` have length
`κ ^ D + C + 1`. -/
theorem MachineProtocol.keyLength_toAlt (P : MachineProtocol) {D C : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D + C) :
    (P.toAlt D C).KeyLength (fun κ => κ ^ D + C + 1) := by
  intro κ rA rB hA hB
  have hrun := MachineProtocol.run_toAlt_eq (P := P) (D := D) (C := C)
    (κ := κ) (hT κ) hA hB
  have hkeys := MachineProtocol.length_keys_outcome_le_time P κ hA hB
  constructor
  · rw [hrun]
    exact length_padKey (hkeys.1.trans (hT κ))
  · rw [hrun]
    exact length_padKey (hkeys.2.trans (hT κ))

/-- When the clock covers the time of the protocol, `P.toAlt D C` has the same disagreement
probability as `P`. -/
theorem MachineProtocol.disagreement_toAlt (P : MachineProtocol) {D C : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D + C) :
    (P.toAlt D C).toKeyExchange.disagreement = P.toKeyExchange.disagreement := by
  classical
  funext κ
  let T := κ ^ D + C
  let frame (o : KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :=
    (⟨frameTranscript (T + 1) o.transcript,
      padKey T o.aliceKey, padKey T o.bobKey⟩ :
        KeyExchange.Outcome (List Bool) (fun _ => List Bool))
  have hexec : (P.toAlt D C).toKeyExchange.execute κ =
      (P.toKeyExchange.execute κ).map frame := by
    change
      (Cslib.BitString.uniformList (P.coinsA κ)).bind (fun rA =>
        (Cslib.BitString.uniformList (P.coinsB κ)).bind (fun rB =>
          PMF.pure
            (⟨((P.toAlt D C).run κ [] [] rA rB).1,
              ((P.toAlt D C).run κ [] [] rA rB).2.1,
              ((P.toAlt D C).run κ [] [] rA rB).2.2⟩ :
                KeyExchange.Outcome (List Bool) (fun _ => List Bool)))) =
      PMF.map frame ((Cslib.BitString.uniformList (P.coinsA κ)).bind (fun rA =>
        (Cslib.BitString.uniformList (P.coinsB κ)).bind (fun rB =>
          PMF.pure
            (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
              (P.outcome κ rA rB).2.2⟩ :
                KeyExchange.Outcome (List Bool) (fun _ => List Bool)))))
    rw [PMF.map_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rA hrA
    rw [PMF.map_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro rB hrB
    have hA := (Cslib.BitString.mem_support_uniformList_iff).mp hrA
    have hB := (Cslib.BitString.mem_support_uniformList_iff).mp hrB
    have hr := MachineProtocol.run_toAlt_eq (hT κ) hA hB
    rw [hr, PMF.pure_map]
  rw [KeyExchange.disagreement, KeyExchange.disagreement, hexec,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext o
  simp only [Set.mem_preimage]
  change padKey T o.aliceKey ≠ padKey T o.bobKey ↔ o.aliceKey ≠ o.bobKey
  have hInjective : Function.Injective (padKey T) := by
    intro a b hab
    calc
      a = unpadKey (padKey T a) := (unpadKey_padKey T a).symm
      _ = unpadKey (padKey T b) := congrArg unpadKey hab
      _ = b := unpadKey_padKey T b
  exact hInjective.ne_iff

/-- Every eventual bound on the success of polynomial-time key guessers against `P` holds
against `P.toAlt D C`. -/
theorem MachineProtocol.guessBound_toAlt {P : MachineProtocol} (_hP : P.IsPoly) {D C : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D + C) {b : ℕ → ℝ}
    (h : P.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) b) :
    (P.toAlt D C).toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) b := by
  intro G' hG'
  let G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool) := fun κ π =>
    unpadKey <$> G' κ (frameTranscript (κ ^ D + C + 1) π)
  have hpre : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ℕ × List Bool => (z.1, frameTranscript (z.1 ^ D + C + 1) z.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    let encPair := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits
    have hparam : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ℕ × List Bool => z.1 ^ D + C + 1) encPair Turing.MultiTapeTM.encUnary := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
          ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).comp
            (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits))
          (Turing.MultiTapeTM.ComputableInPolyTime.const C))
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
    have harg : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ℕ × List Bool => (z.1 ^ D + C + 1, z.2)) encPair
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) :=
      hparam.prod (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encBits)
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encBits).prod (computableInPolyTime_frameTranscript.comp harg)
  have hpost : Turing.MultiTapeTM.ComputableInPolyTime
      (fun k : List Bool => Turing.MultiTapeTM.encBits (unpadKey k))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa [Turing.MultiTapeTM.encBits] using computableInPolyTime_unpadKey
  have hG : G.IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) := by
    change Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun z => Turing.MultiTapeTM.encBits <$> G z.1 z.2)
    simpa [G, Turing.MultiTapeTM.encBits, Functor.map_map, Function.comp_def] using
      (hG'.preprocess hpre).map hpost
  have hbound := h G hG
  filter_upwards [hbound] with κ hboundκ
  have hgame : Game.succProbability
      ((P.toAlt D C).toKeyExchange.anonKEGame G' κ) ≤
      Game.succProbability (P.toKeyExchange.anonKEGame G κ) := by
    let F : KeyExchange.Outcome (List Bool) (fun _ => List Bool) →
        KeyExchange.Outcome (List Bool) (fun _ => List Bool) := fun o =>
      ⟨frameTranscript (κ ^ D + C + 1) o.transcript,
        padKey (κ ^ D + C) o.aliceKey, padKey (κ ^ D + C) o.bobKey⟩
    have hexec : (P.toAlt D C).toKeyExchange.execute κ =
        (P.toKeyExchange.execute κ).map F := by
      dsimp [MachineProtocol.toKeyExchange, AltProtocol.toKeyExchange, F]
      rw [PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rA hrA => ?_
      rw [PMF.map_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rB hrB => ?_
      have hA := (Cslib.BitString.mem_support_uniformList_iff).mp hrA
      have hB := (Cslib.BitString.mem_support_uniformList_iff).mp hrB
      rw [MachineProtocol.run_toAlt_eq (hT κ) hA hB]
      simp [PMF.map, Function.comp_def]
    apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    simp only [KeyExchange.anonKEGame, Game.withSetup, ProbComp.eval_bind,
      ProbComp.eval_pure]
    rw [hexec, PMF.bind_map]
    apply Cslib.Probability.PMF.bind_apply_mono_on_support _ true
    intro o ho
    have hinner :
        ((G' κ (frameTranscript (κ ^ D + C + 1) o.transcript)).eval.map
          (fun g => decide (g = padKey (κ ^ D + C) o.aliceKey))) true ≤
        ((G' κ (frameTranscript (κ ^ D + C + 1) o.transcript)).eval.map
          (fun g => decide (unpadKey g = o.aliceKey))) true := by
      apply Cslib.Probability.PMF.map_true_mono
      intro g hg hwin
      have hwin' : g = padKey (κ ^ D + C) o.aliceKey := of_decide_eq_true hwin
      have hunpad := congrArg unpadKey hwin'
      exact decide_eq_true_eq.mpr (by simpa only [unpadKey_padKey] using hunpad)
    simpa [F, G, ProbComp.eval_map, PMF.map_comp, Function.comp_def] using hinner
  calc
    (↑(Game.succProbability ((P.toAlt D C).toKeyExchange.anonKEGame G' κ)) : ℝ) ≤
        ↑(Game.succProbability (P.toKeyExchange.anonKEGame G κ)) := by exact_mod_cast hgame
    _ ≤ b κ := hboundκ

/-- With prescribed coin lengths, the alternating execution outcome is the deterministic framing
and padding of the machine outcome. -/
private theorem anonKESecure_toAlt_outcome_map {P : MachineProtocol} {D C κ : ℕ}
    (hTκ : P.time κ ≤ κ ^ D + C) :
    (P.toAlt D C).toKeyExchange.execute κ =
      (P.toKeyExchange.execute κ).map
        (fun o : KeyExchange.Outcome (List Bool) (fun _ => List Bool) =>
        ({ transcript := frameTranscript (κ ^ D + C + 1) o.transcript,
           aliceKey := padKey (κ ^ D + C) o.aliceKey,
           bobKey := padKey (κ ^ D + C) o.bobKey } :
          KeyExchange.Outcome (List Bool) (fun _ => List Bool))) := by
  simp only [MachineProtocol.toKeyExchange, AltProtocol.toKeyExchange]
  change
    (Cslib.BitString.uniformList (P.coinsA κ)).bind (fun rA =>
      (Cslib.BitString.uniformList (P.coinsB κ)).bind (fun rB =>
        PMF.pure (⟨((P.toAlt D C).run κ [] [] rA rB).1,
          ((P.toAlt D C).run κ [] [] rA rB).2.1,
          ((P.toAlt D C).run κ [] [] rA rB).2.2⟩ :
          KeyExchange.Outcome (List Bool) (fun _ => List Bool)))) =
    PMF.map (fun o : KeyExchange.Outcome (List Bool) (fun _ => List Bool) =>
        ({ transcript := frameTranscript (κ ^ D + C + 1) o.transcript,
           aliceKey := padKey (κ ^ D + C) o.aliceKey,
           bobKey := padKey (κ ^ D + C) o.bobKey } :
          KeyExchange.Outcome (List Bool) (fun _ => List Bool)))
      ((Cslib.BitString.uniformList (P.coinsA κ)).bind (fun rA =>
        (Cslib.BitString.uniformList (P.coinsB κ)).bind (fun rB =>
          PMF.pure (⟨(P.outcome κ rA rB).1,
            (P.outcome κ rA rB).2.1,
            (P.outcome κ rA rB).2.2⟩ :
            KeyExchange.Outcome (List Bool) (fun _ => List Bool)))))
  simp only [PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro rA hrA
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro rB hrB
  have hA := (Cslib.BitString.mem_support_uniformList_iff).mp hrA
  have hB := (Cslib.BitString.mem_support_uniformList_iff).mp hrB
  rw [MachineProtocol.run_toAlt_eq hTκ hA hB]
  simp only [PMF.pure_map]

/-- Pointwise success bounds are preserved when averaging a family of games over a common setup
distribution. -/
private theorem anonKESecure_toAlt_success_bind_mono {α : Type} (μ : PMF α)
    (f g : α → Game) (hfg : ∀ a, f a true ≤ g a true) :
    Game.succProbability (μ.bind f) ≤ Game.succProbability (μ.bind g) := by
  simp only [Game.succProbability, PMF.bind_apply]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top (μ.bind g) true)
    (_root_.tsum_le_tsum fun a =>
      mul_le_mul_of_nonneg_left (hfg a) (by positivity))

/-- For each adversary, unpadding its framed-protocol guess gives an original-protocol adversary
whose game succeeds at least as often. -/
private theorem anonKESecure_toAlt_game_bound {P : MachineProtocol} {D C κ : ℕ}
    (hTκ : P.time κ ≤ κ ^ D + C)
    (G' : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) :
    Game.succProbability ((P.toAlt D C).toKeyExchange.anonKEGame G' κ) ≤
      Game.succProbability (P.toKeyExchange.anonKEGame
        (fun n π => unpadKey <$> G' n (frameTranscript (n ^ D + C + 1) π)) κ) := by
  let F : KeyExchange.Outcome (List Bool) (fun _ => List Bool) →
      KeyExchange.Outcome (List Bool) (fun _ => List Bool) := fun o =>
        ⟨frameTranscript (κ ^ D + C + 1) o.transcript,
          padKey (κ ^ D + C) o.aliceKey,
          padKey (κ ^ D + C) o.bobKey⟩
  let μ := P.toKeyExchange.execute κ
  let targetExp : KeyExchange.Outcome (List Bool) (fun _ => List Bool) → Game := fun o =>
    ProbComp.eval (do
      let g ← G' κ o.transcript
      pure (decide (g = o.aliceKey)))
  let sourceExp : KeyExchange.Outcome (List Bool) (fun _ => List Bool) → Game := fun o =>
    ProbComp.eval (do
      let g ← unpadKey <$> G' κ (frameTranscript (κ ^ D + C + 1) o.transcript)
      pure (decide (g = o.aliceKey)))
  simp only [KeyExchange.anonKEGame, Game.withSetup]
  change Game.succProbability (((P.toAlt D C).toKeyExchange.execute κ).bind targetExp) ≤
    Game.succProbability (μ.bind sourceExp)
  rw [show (P.toAlt D C).toKeyExchange.execute κ = μ.map F from
    anonKESecure_toAlt_outcome_map hTκ]
  rw [PMF.bind_map]
  apply anonKESecure_toAlt_success_bind_mono
  intro o
  dsimp only [targetExp, sourceExp, F, Function.comp_def]
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure, ProbComp.eval_map]
  rw [PMF.bind_map]
  rw [PMF.bind_apply, PMF.bind_apply]
  apply _root_.tsum_le_tsum
  intro a
  by_cases ha : a = padKey (κ ^ D + C) o.aliceKey
  · subst a
    simp [unpadKey_padKey]
  · simp [ha]

/-- Framing a transcript before a key guesser and unpadding its output preserve polynomial-time
computability. -/
private theorem anonKESecure_toAlt_reduction_ppt {D C : ℕ}
    (G' : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool))
    (hG' : KeyExchange.KeyGuesser.IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) G') :
    KeyExchange.KeyGuesser.IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits)
      (fun n π => unpadKey <$> G' n (frameTranscript (n ^ D + C + 1) π)) := by
  change Cslib.Probability.IsPPTOn
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits
    (fun input => Turing.MultiTapeTM.encBits <$> (unpadKey <$> G' input.1
      (frameTranscript (input.1 ^ D + C + 1) input.2)))
  have hprep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : ℕ × List Bool =>
        (input.1, frameTranscript (input.1 ^ D + C + 1) input.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    fun_prop
  have hpost : Turing.MultiTapeTM.ComputableInPolyTime unpadKey
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    computableInPolyTime_unpadKey
  have h₁ := hG'.preprocess hprep
  have h₂ := h₁.map hpost
  refine h₂.congr fun input => ?_
  simp only [ProbComp.eval_map, PMF.map_comp]
  rfl

/-- Security against key guessers transfers from `P` to `P.toAlt D C`. -/
theorem MachineProtocol.anonKESecure_toAlt {P : MachineProtocol} {D C : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D + C)
    (h : P.toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits)) :
    (P.toAlt D C).toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) := by
  constructor
  · obtain ⟨G', hG'⟩ := h.1
    let G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool) := fun n π =>
      unpadKey <$> G' n (frameTranscript (n ^ D + C + 1) π)
    exact ⟨G, anonKESecure_toAlt_reduction_ppt G' hG'⟩
  · intro G' hG'
    let G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool) := fun n π =>
      unpadKey <$> G' n (frameTranscript (n ^ D + C + 1) π)
    have hGppt : KeyExchange.KeyGuesser.IsPPT Turing.MultiTapeTM.encBits
        (fun _ => Turing.MultiTapeTM.encBits) G :=
      anonKESecure_toAlt_reduction_ppt G' hG'
    have hGsec := h.2 G hGppt
    exact negligible_of_le hGsec fun κ =>
      anonKESecure_toAlt_game_bound (hT κ) G'

/-- If key agreement exists, it is achieved by a polynomial-time fixed-length machine protocol
with negligible disagreement that is secure against polynomial-time key guessers. -/
theorem KeyAgreementExists.exists_fixedLength (hKA : KeyAgreementExists) :
    ∃ P : MachineProtocol, P.IsPoly ∧ P.FixedLength ∧
      Negligible (fun κ => (P.toKeyExchange.disagreement κ).toNNReal) ∧
      P.toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
        (fun _ => Turing.MultiTapeTM.encBits) := by
  obtain ⟨P, hP, hDis, hSec⟩ := hKA
  obtain ⟨D, C, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  let Q := P.toAlt D C
  have hQpoly : Q.IsPoly := MachineProtocol.isPoly_toAlt hP D C
  have hQlength : Q.KeyLength (fun κ => κ ^ D + C + 1) :=
    MachineProtocol.keyLength_toAlt P hT
  have hQdis : Negligible (fun κ => (Q.toKeyExchange.disagreement κ).toNNReal) := by
    rw [MachineProtocol.disagreement_toAlt P hT]
    exact hDis
  have hQsec := MachineProtocol.anonKESecure_toAlt hT hSec
  obtain ⟨P', hP', _, _, _, hEq, hFixed⟩ := AltProtocol.exists_machineProtocol_full hQpoly
  refine ⟨P', hP', hFixed _ hQlength, ?_, ?_⟩
  · rw [hEq]
    exact hQdis
  · rw [hEq]
    exact hQsec

/-- The transcript length of a polynomial-time machine protocol is polynomial-time computable
in unary. -/
theorem MachineProtocol.computableInPolyTime_msgLen {P : MachineProtocol} (hP : P.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime P.msgLen
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  obtain ⟨D, C, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  let zA : ℕ → List Bool := fun κ => List.replicate (P.coinsA κ) false
  let zB : ℕ → List Bool := fun κ => List.replicate (P.coinsB κ) false
  let run : ℕ → Option Cslib.Kolmogorov.Triple := fun κ =>
    Cslib.Kolmogorov.jointRunFor P.alice
      ((Cslib.Kolmogorov.sdNat κ ++ zA κ).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat κ ++ zB κ).map Turing.MultiTapeTM.Universal.eBit)
      (κ ^ D + C)
  have hclock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => κ ^ D + C) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.const C))
  have hwordA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => Cslib.Kolmogorov.sdNat κ ++ zA κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      Cslib.Kolmogorov.computableInPolyTime_sdNat_unary
      ((Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hP.2.1)
  have hwordB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => Cslib.Kolmogorov.sdNat κ ++ zB κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      Cslib.Kolmogorov.computableInPolyTime_sdNat_unary
      ((Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hP.2.2)
  have harg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => (P.alice, (Cslib.Kolmogorov.sdNat κ ++ zA κ,
        (P.bob, (Cslib.Kolmogorov.sdNat κ ++ zB κ, κ ^ D + C)))))
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              Turing.MultiTapeTM.encUnary)))) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.const P.alice).prod
      (hwordA.prod ((Turing.MultiTapeTM.ComputableInPolyTime.const P.bob).prod
        (hwordB.prod hclock)))
  have hrun : Turing.MultiTapeTM.ComputableInPolyTime run Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) := by
    exact Cslib.Kolmogorov.computableInPolyTime_jointRunFor.comp harg
  have htriple : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => (run κ).getD ([], [], [])) Turing.MultiTapeTM.encUnary
      Cslib.Crypto.encBitsTriple :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hrun
      (Turing.MultiTapeTM.ComputableInPolyTime.const ([], [], []))
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => ((run κ).getD ([], [], [])).1.length)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).comp
        htriple)
  have hrun_eq (κ : ℕ) : run κ = some (P.outcome κ (zA κ) (zB κ)) := by
    have hA : (zA κ).length = P.coinsA κ := by simp [zA]
    have hB : (zB κ).length = P.coinsB κ := by simp [zB]
    have hcomplete : Cslib.Kolmogorov.jointRunFor P.alice
        ((Cslib.Kolmogorov.sdNat κ ++ zA κ).map Turing.MultiTapeTM.Universal.eBit)
        P.bob ((Cslib.Kolmogorov.sdNat κ ++ zB κ).map Turing.MultiTapeTM.Universal.eBit)
        (P.time κ) = some (P.outcome κ (zA κ) (zB κ)) := by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp
        (P.completes κ (zA κ) (zB κ) hA hB)
      simp only [MachineProtocol.outcome, ho, Option.getD_some]
    dsimp [run]
    exact Cslib.Kolmogorov.jointRunFor_mono (hT κ) hcomplete
  apply hlen.of_enc_eq
  intro κ
  simp [MachineProtocol.msgLen, hrun_eq, zA, zB]

/-- The key length of a polynomial-time machine protocol is polynomial-time computable in
unary. -/
theorem MachineProtocol.computableInPolyTime_keyLen {P : MachineProtocol} (hP : P.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime P.keyLen
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  obtain ⟨D, C, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  let clock : ℕ → ℕ := fun κ => κ ^ D + C
  let zA : ℕ → List Bool := fun κ => List.replicate (P.coinsA κ) false
  let zB : ℕ → List Bool := fun κ => List.replicate (P.coinsB κ) false
  have hclock : Turing.MultiTapeTM.ComputableInPolyTime clock
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    dsimp [clock]
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encUnary)
          (encOut := Turing.MultiTapeTM.encUnary) C))
  have hzA : Turing.MultiTapeTM.ComputableInPolyTime zA
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hP.2.1
  have hzB : Turing.MultiTapeTM.ComputableInPolyTime zB
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hP.2.2
  have hxA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => Cslib.Kolmogorov.sdNat κ ++ zA κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      Cslib.Kolmogorov.computableInPolyTime_sdNat_unary hzA
  have hxB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => Cslib.Kolmogorov.sdNat κ ++ zB κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      Cslib.Kolmogorov.computableInPolyTime_sdNat_unary hzB
  have hAlice : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => P.alice)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.Universal.eDesc :=
    Turing.MultiTapeTM.ComputableInPolyTime.const P.alice
  have hBob : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => P.bob)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.Universal.eDesc :=
    Turing.MultiTapeTM.ComputableInPolyTime.const P.bob
  have hInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => (P.alice, (Cslib.Kolmogorov.sdNat κ ++ zA κ,
        (P.bob, (Cslib.Kolmogorov.sdNat κ ++ zB κ, clock κ)))))
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              Turing.MultiTapeTM.encUnary)))) := by
    exact hAlice.prod (hxA.prod (hBob.prod (hxB.prod hclock)))
  have hrun : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => Cslib.Kolmogorov.jointRunFor P.alice
        ((Cslib.Kolmogorov.sdNat κ ++ zA κ).map Turing.MultiTapeTM.Universal.eBit)
        P.bob ((Cslib.Kolmogorov.sdNat κ ++ zB κ).map Turing.MultiTapeTM.Universal.eBit)
        (clock κ))
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) := by
    exact Cslib.Kolmogorov.computableInPolyTime_jointRunFor.comp hInput
  have hdefault : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ => (([], [], []) : Cslib.Kolmogorov.Triple))
      Turing.MultiTapeTM.encUnary Cslib.Crypto.encBitsTriple :=
    Turing.MultiTapeTM.ComputableInPolyTime.const
      (encIn := Turing.MultiTapeTM.encUnary)
      (encOut := Cslib.Crypto.encBitsTriple) _
  have hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => (Cslib.Kolmogorov.jointRunFor P.alice
        ((Cslib.Kolmogorov.sdNat κ ++ zA κ).map Turing.MultiTapeTM.Universal.eBit)
        P.bob ((Cslib.Kolmogorov.sdNat κ ++ zB κ).map Turing.MultiTapeTM.Universal.eBit)
        (clock κ)).getD (([], [], []) : Cslib.Kolmogorov.Triple))
      Turing.MultiTapeTM.encUnary Cslib.Crypto.encBitsTriple := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.optionGetD Cslib.Crypto.encBitsTriple).comp
      (hrun.prod hdefault)
  have hproject : Turing.MultiTapeTM.ComputableInPolyTime
      (fun o : Cslib.Kolmogorov.Triple => o.2.1.length)
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits)))
  have hcomputable := hproject.comp hout
  apply hcomputable.of_enc_eq
  intro κ
  have hA : (zA κ).length = P.coinsA κ := by simp [zA]
  have hB : (zB κ).length = P.coinsB κ := by simp [zB]
  have hrun_eq := Cslib.Kolmogorov.jointRunFor_mono (hT κ)
    (MachineProtocol.some_outcome_of_length P hA hB)
  have hvalue : P.keyLen κ =
      ((Cslib.Kolmogorov.jointRunFor P.alice
        ((Cslib.Kolmogorov.sdNat κ ++ zA κ).map Turing.MultiTapeTM.Universal.eBit)
        P.bob ((Cslib.Kolmogorov.sdNat κ ++ zB κ).map Turing.MultiTapeTM.Universal.eBit)
        (clock κ)).getD (([], [], []) : Cslib.Kolmogorov.Triple)).2.1.length := by
    dsimp [MachineProtocol.keyLen, MachineProtocol.outcome, clock]
    rw [hrun_eq]
    simp [MachineProtocol.outcome, zA, zB]
  exact congrArg Turing.MultiTapeTM.encUnary hvalue

end Cslib.Crypto
