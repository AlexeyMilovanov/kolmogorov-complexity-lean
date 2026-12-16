/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation

/-!
# Replaying a finite oracle machine with answers taken from a list

The run of a finite oracle machine with every coin `false`, whose `i`-th request is answered by
the `i`-th bit of a list, is the iteration of one instruction on the configuration, the remaining
answers and the requests made so far. The instruction is computable in polynomial time.

## Main definitions

* `Cslib.Complexity.answerReplayStep`: one instruction with answers from a list.

## Main results

* `Cslib.Complexity.computableInPolyTime_answerReplayStep`: the instruction is polynomial time.
* `Cslib.Complexity.interpret_run_answerReplayStep`: the clocked run, interpreted with answers
  from a list, is the iteration of the instruction.
-/

@[expose] public section

open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

namespace Cslib.Complexity

variable {k : ℕ} {Control : Type}

/-- One instruction of a finite oracle machine, with every coin `false`, whose requests are
answered from a list: a pending request receives the head of the list (`false` when the list is
empty) and is recorded; any other instruction is local. -/
def answerReplayStep (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (st : FiniteConfig k Bool Control Unit × List Bool × List (List Bool)) :
    FiniteConfig k Bool Control Unit × List Bool × List (List Bool) :=
  match st with
  | (cfg, answers, requests) =>
    if (machine.pendingQuery cfg).isSome then
      (machine.receiveBit (cfg, answers.headD false), answers.tail,
        requests ++ [machine.pendingRequest cfg])
    else (machine.localStep cfg, answers, requests)

/-- An instruction with answers from a list is computable in polynomial time in the encoded
configuration, list of answers and list of requests. -/
theorem computableInPolyTime_answerReplayStep [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) :
    ComputableInPolyTime (answerReplayStep machine)
      (encProd encFiniteConfig (encProd encBits (encList encBits)))
      (encProd encFiniteConfig (encProd encBits (encList encBits))) := by
  classical
  let encIn : (FiniteConfig k Bool Control Unit × (List Bool × List (List Bool))) ↪ List Bool :=
    encProd encFiniteConfig (encProd encBits (encList encBits))
  have hcfg : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) => st.1)
      encIn encFiniteConfig := ComputableInPolyTime.fst _ _
  have hstate : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) => st.2)
      encIn (encProd encBits (encList encBits)) := ComputableInPolyTime.snd _ _
  have hanswers : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) => st.2.1)
      encIn encBits := (ComputableInPolyTime.fst _ _).comp hstate
  have hrequests : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) => st.2.2)
      encIn (encList encBits) := (ComputableInPolyTime.snd _ _).comp hstate
  have hquery : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        (machine.pendingQuery st.1).isSome) encIn encBool :=
    (ComputableInPolyTime.of_finite Option.isSome).comp
      (machine.pendingQuery_pt.comp hcfg)
  have hhead : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        st.2.1.headD false) encIn encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hanswers
  have htail : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        st.2.1.tail) encIn encBits := ComputableInPolyTime.bitsTail.comp hanswers
  have hreceive : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        machine.receiveBit (st.1, st.2.1.headD false)) encIn encFiniteConfig :=
    machine.receiveBit_pt.comp (hcfg.prod hhead)
  have hrequest : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        machine.pendingRequest st.1) encIn encBits := machine.pendingRequest_pt.comp hcfg
  have hrequestSingleton : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        [machine.pendingRequest st.1]) encIn (encList encBits) :=
    hrequest.cons' (ComputableInPolyTime.const [])
  have happended : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        st.2.2 ++ [machine.pendingRequest st.1]) encIn (encList encBits) :=
    ComputableInPolyTime.listAppend' hrequests hrequestSingleton
  have hyes : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        (machine.receiveBit (st.1, st.2.1.headD false),
          (st.2.1.tail, st.2.2 ++ [machine.pendingRequest st.1])))
      encIn (encProd encFiniteConfig (encProd encBits (encList encBits))) :=
    hreceive.prod (htail.prod happended)
  have hno : ComputableInPolyTime
      (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
        (machine.localStep st.1, (st.2.1, st.2.2)))
      encIn (encProd encFiniteConfig (encProd encBits (encList encBits))) :=
    (machine.localStep_pt.comp hcfg).prod (hanswers.prod hrequests)
  change ComputableInPolyTime
    (fun st : FiniteConfig k Bool Control Unit × (List Bool × List (List Bool)) =>
      if (machine.pendingQuery st.1).isSome then
        (machine.receiveBit (st.1, st.2.1.headD false),
          (st.2.1.tail, st.2.2 ++ [machine.pendingRequest st.1]))
      else (machine.localStep st.1, (st.2.1, st.2.2)))
    encIn (encProd encFiniteConfig (encProd encBits (encList encBits)))
  exact ComputableInPolyTime.ite hquery hyes hno

/-- Interpreting one finite instruction performs one `answerReplayStep`. -/
private theorem interpret_finiteStep_eq_answerReplayStep
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (cfg : FiniteConfig k Bool Control Unit) (s : List Bool × List (List Bool)) :
    (OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
      (fun q : Unit × List Bool => (fun s => ([s.1.headD false], (s.1.tail, s.2 ++ [q.2])) :
        StateM (List Bool × List (List Bool)) (List Bool)))
      (machine.finiteStep (fun choices => choices <$> (pure false : OracleComp _ Bool))
        (fun op word => OracleComp.query (op, word)) cfg)).run s =
      answerReplayStep machine (cfg, s) := by
  cases hs : cfg.tapes.state with
  | none =>
    simp [Turing.MultiTapeMachine.finiteStep, hs, answerReplayStep,
      Turing.MultiTapePTM.pendingQuery, Turing.MultiTapePTM.localStep]; rfl
  | some control =>
    cases ht : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols false with
    | step action symbol move =>
      simp [Turing.MultiTapeMachine.finiteStep, hs, ht, answerReplayStep,
        Turing.MultiTapePTM.pendingQuery, Turing.MultiTapePTM.localStep]; rfl
    | query op next =>
      simp [Turing.MultiTapeMachine.finiteStep, hs, ht, answerReplayStep,
        Turing.MultiTapePTM.pendingQuery, Turing.MultiTapePTM.pendingRequest,
        Turing.MultiTapePTM.receiveBit, StateT.run]; rfl

/-- Interpreting `fuel` iterations of a finite instruction is the `fuel`-fold iterate of
`answerReplayStep`. -/
private theorem interpret_iterate_finiteStep_eq_iterate
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (fuel : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) (s : List Bool × List (List Bool)) :
    (OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
      (fun q : Unit × List Bool => (fun s => ([s.1.headD false], (s.1.tail, s.2 ++ [q.2])) :
        StateM (List Bool × List (List Bool)) (List Bool)))
      (OracleComp.iterate fuel
        (machine.finiteStep (fun choices => choices <$> (pure false : OracleComp _ Bool))
          (fun op word => OracleComp.query (op, word))) cfg)).run s =
      (answerReplayStep machine)^[fuel] (cfg, s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, StateT.run_bind]
    rw [ih]
    apply Id.ext
    simp only [Id.run_bind]
    rw [interpret_finiteStep_eq_answerReplayStep]
    rw [Function.iterate_succ_apply']
    simp only [Id.run]

/-- The clocked run of a finite oracle machine with every coin `false`, interpreted in the state
monad whose state is the list of the remaining answers and the list of the requests made (a
request receives the head of the remaining answers, `false` when none is left, and is recorded),
is the iteration of `answerReplayStep` from the initial configuration: its output is the output
tape and its final state is the final remaining answers and requests. -/
theorem interpret_run_answerReplayStep (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (fuel : ℕ) (input : List Bool) (s : List Bool × List (List Bool)) :
    (OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
        (fun q : Unit × List Bool => (fun s => ([s.1.headD false], (s.1.tail, s.2 ++ [q.2])) :
          StateM (List Bool × List (List Bool)) (List Bool)))
        (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel input)).run s =
      let r := (answerReplayStep machine)^[fuel] (FiniteConfig.init machine.initial input, s)
      (r.1.tapes.output, r.2) := by
  change (OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
      (fun q : Unit × List Bool => (fun s => ([s.1.headD false], (s.1.tail, s.2 ++ [q.2])) :
        StateM (List Bool × List (List Bool)) (List Bool)))
      (_root_.Turing.MultiTapeMachine.run machine
        (fun choices => choices <$> (pure false : OracleComp _ Bool))
        (fun op word => OracleComp.query (op, word)) fuel input)).run s = _
  rw [← _root_.Turing.MultiTapeMachine.finiteRunFrom_init,
    _root_.Turing.MultiTapeMachine.finiteRunFrom,
    OracleComp.interpret_map]
  rw [StateT.run_map]
  rw [interpret_iterate_finiteStep_eq_iterate]
  rfl

end Cslib.Complexity
