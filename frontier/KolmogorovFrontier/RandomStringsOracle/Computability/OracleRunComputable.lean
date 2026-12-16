/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
public import Mathlib.Computability.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec

/-!
# Oracle runs against a computable answer function are computable

A deterministic polynomial-time word-query program is realized by one finite machine that reads
the raw input word. Hence, against an answer function that is computable (uniformly in a
parameter), the encoded output of the program is a computable function of the parameter and of the
raw input word. Nothing is assumed about the type of instances or about its encoding: the
statement is about raw words.

## Main results

* `Cslib.Complexity.exists_computable_evalRaw`: the raw-word evaluator.
-/

public section

namespace Turing.MultiTapeTM

/-- A function computable in polynomial time has a primitive recursive extension to raw words:
run the machine of the certificate with its polynomial clock on an arbitrary word. No decoder of
the input encoding is needed. -/
theorem ComputableInPolyTime.exists_primrec_raw {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f input output) :
    ∃ F : List Bool → List Bool, Primrec F ∧ ∀ a, F (input a) = output (f a) := by
  obtain ⟨t, s, ht, _hs, h⟩ := hf.exists_bounds
  obtain ⟨c, d, hc⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨k, State, hState, tm, htm⟩ := h
  let clock : ℕ → ℕ := fun n => c * (n + 1) ^ d
  let F : List Bool → List Bool := fun w => (tm.runFor w (clock w.length)).getD []
  have hclock : Primrec (fun w : List Bool => clock w.length) := by
    dsimp [clock]
    exact Primrec.nat_mul.comp (Primrec.const c)
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
        (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1))
        (Primrec.const d))
  refine ⟨F, ?_, ?_⟩
  · change Primrec (fun w : List Bool => (tm.runFor w (clock w.length)).getD [])
    exact Primrec.option_getD.comp (tm.primrec_runFor.comp Primrec.id hclock)
      (Primrec.const [])
  · intro a
    have hbound : t (input a).length ≤ clock (input a).length := by
      simpa [clock] using hc (input a).length
    have htime := (htm a).2.1.mono hbound
    have hhalt : (tm.runFrom (tm.initCfg (input a)) (clock (input a).length)).Halted := by
      let p := MultiTapeNTM.ComputationPath.ofDeterministic tm (input a)
        (clock (input a).length)
      have hpath := htime p (by rfl)
      rw [MultiTapeTM.computationPath_last_eq_runFrom p] at hpath
      simpa only [p, MultiTapeNTM.ComputationPath.time, MultiTapeNTM.RunPath.time,
        MultiTapeNTM.ComputationPath.ofDeterministic, MultiTapeNTM.RunPath.ofDeterministic]
        using hpath
    obtain ⟨u, hhalt_u, hout⟩ := (htm a).1
    have heq : tm.runFrom (tm.initCfg (input a)) (clock (input a).length) =
        tm.runFrom (tm.initCfg (input a)) u := by
      rcases le_total (clock (input a).length) u with hle | hle
      · exact (tm.runFrom_eq_of_halt (tm.initCfg (input a)) hle hhalt).symm
      · exact tm.runFrom_eq_of_halt (tm.initCfg (input a)) hle hhalt_u
    have hout_clock :
        (tm.runFrom (tm.initCfg (input a)) (clock (input a).length)).output = output (f a) := by
      rw [heq]
      exact hout
    have hrun : tm.runFor (input a) (clock (input a).length) = some (output (f a)) := by
      apply Option.mem_def.mp
      exact tm.mem_runFor_iff.mpr ⟨hhalt, hout_clock⟩
    change (tm.runFor (input a) (clock (input a).length)).getD [] = _
    rw [hrun]
    rfl

end Turing.MultiTapeTM

namespace Turing.MultiTapePTM

open Cslib MultiTapeTM MultiTapeMachine

/-- One instruction of the deterministic run of a machine with finite control, against answers
computable uniformly in a parameter, is a computable function of the parameter and of the encoded
configuration. -/
theorem exists_computable_answerStepRaw {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {P : Type} [Primcodable P] {g : P → List Bool → Bool} (hg : Computable₂ g) :
    ∃ stepRaw : P × List Bool → List Bool, Computable stepRaw ∧
      ∀ (π : P) (cfg : FiniteConfig k Bool (Fin m) Unit),
        stepRaw (π, encFiniteConfig cfg) =
          encFiniteConfig (machine.answerStep (fun q => [g π q.2]) cfg) := by
  have hflag : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool (Fin m) Unit => (machine.pendingQuery cfg).isSome)
      encFiniteConfig encBool :=
    (ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt
  obtain ⟨rawFlag, hrawFlag, hflag_spec⟩ := hflag.exists_primrec_raw
  obtain ⟨rawRequest, hrawRequest, hrequest_spec⟩ := machine.pendingRequest_pt.exists_primrec_raw
  obtain ⟨rawLocal, hrawLocal, hlocal_spec⟩ := machine.localStep_pt.exists_primrec_raw
  obtain ⟨rawReceive, hrawReceive, hreceive_spec⟩ := machine.receiveBit_pt.exists_primrec_raw
  have hrawFlagComp : Computable rawFlag := hrawFlag.to_comp
  have hrawRequestComp : Computable rawRequest := hrawRequest.to_comp
  have hrawLocalComp : Computable rawLocal := hrawLocal.to_comp
  have hrawReceiveComp : Computable rawReceive := hrawReceive.to_comp
  have hdecodeBool : Computable (fun w : List Bool => w.headD false) :=
    ((Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)).to_comp).of_eq
      fun w => by cases w <;> rfl
  have hencBool : Computable (encBool : Bool → List Bool) := by
    change Computable (fun b : Bool => [b])
    exact Computable.list_cons.comp Computable.id (Computable.const ([] : List Bool))
  have hencPair : Computable (encProd encBits encBool : List Bool × Bool → List Bool) :=
    computable_encProd Computable.id hencBool
  have hflagZ : Computable (fun z : P × List Bool => (rawFlag z.2).headD false) :=
    hdecodeBool.comp (hrawFlagComp.comp Computable.snd)
  have hrequestZ : Computable (fun z : P × List Bool => rawRequest z.2) :=
    hrawRequestComp.comp Computable.snd
  have hanswerZ : Computable (fun z : P × List Bool => g z.1 (rawRequest z.2)) :=
    hg.comp Computable.fst hrequestZ
  have hreceiveInput : Computable
      (fun z : P × List Bool => encProd encBits encBool
        (z.2, g z.1 (rawRequest z.2))) :=
    hencPair.comp (Computable.snd.pair hanswerZ)
  have hreceiveZ : Computable
      (fun z : P × List Bool => rawReceive
        (encProd encBits encBool (z.2, g z.1 (rawRequest z.2)))) :=
    hrawReceiveComp.comp hreceiveInput
  have hlocalZ : Computable (fun z : P × List Bool => rawLocal z.2) :=
    hrawLocalComp.comp Computable.snd
  let stepRaw : P × List Bool → List Bool := fun z =>
    bif (rawFlag z.2).headD false then
      rawReceive (encProd encBits encBool (z.2, g z.1 (rawRequest z.2)))
    else rawLocal z.2
  have hstepRaw : Computable stepRaw := by
    dsimp only [stepRaw]
    exact Computable.cond hflagZ hreceiveZ hlocalZ
  refine ⟨stepRaw, hstepRaw, ?_⟩
  intro π cfg
  dsimp only [stepRaw]
  rw [hflag_spec cfg]
  simp only [encBool_apply]
  rw [hrequest_spec cfg, hlocal_spec cfg]
  simp only [encBits_apply]
  have hpair : encProd encBits encBool
      (encFiniteConfig cfg, g π (machine.pendingRequest cfg)) =
        encProd encFiniteConfig encBool (cfg, g π (machine.pendingRequest cfg)) := rfl
  rw [hpair, hreceive_spec (cfg, g π (machine.pendingRequest cfg))]
  have hdecodeFlag :
      ([((machine.pendingQuery cfg).isSome)] : List Bool).headD false =
        (machine.pendingQuery cfg).isSome := by
    cases (machine.pendingQuery cfg).isSome <;> rfl
  rw [hdecodeFlag]
  rw [machine.answerStep_bit]
  cases (machine.pendingQuery cfg).isSome <;> rfl

/-- The clocked deterministic run of a machine with finite control, against answers computable
uniformly in a parameter, is a computable function of the parameter and of the raw input word. -/
theorem computable_clocked_run {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {P : Type} [Primcodable P] {g : P → List Bool → Bool} (hg : Computable₂ g) (c d : ℕ) :
    Computable fun z : P × List Bool =>
      Id.run (OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g z.1 q.2])
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * (z.2.length + 1) ^ d) z.2)) := by
  obtain ⟨stepRaw, hstepRaw, hstep⟩ := machine.exists_computable_answerStepRaw hg
  have hnext : Computable₂
      (fun z : P × List Bool => fun r : ℕ × List Bool => stepRaw (z.1, r.2)) := by
    apply Computable₂.mk
    exact hstepRaw.comp <| Computable.pair
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)
  have hword : ComputableInPolyTime (fun w : List Bool => w) encBits encBits := by
    fun_prop
  have hinitPT : ComputableInPolyTime
      (fun w : List Bool => FiniteConfig.init (k := k) (Oracle := Unit) machine.initial w)
      encBits encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init (Oracle := Unit) hword machine.initial
  obtain ⟨initRaw, hinitRaw, hinitRaw_spec⟩ :=
    ComputableInPolyTime.exists_primrec_raw hinitPT
  have houtPT : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output)
      encFiniteConfig encBits := by
    fun_prop
  obtain ⟨outRaw, houtRaw, houtRaw_spec⟩ :=
    ComputableInPolyTime.exists_primrec_raw houtPT
  have hinit : Computable (fun z : P × List Bool => initRaw z.2) :=
    hinitRaw.to_comp.comp Computable.snd
  have hclock : Computable (fun z : P × List Bool => c * (z.2.length + 1) ^ d) := by
    apply Primrec.to_comp
    have hbase : Primrec (fun z : P × List Bool => z.2.length + 1) :=
      Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
    have hpow (e : ℕ) : Primrec (fun z : P × List Bool => (z.2.length + 1) ^ e) := by
      induction e with
      | zero => simpa using (Primrec.const 1 : Primrec (fun _ : P × List Bool => 1))
      | succ e ih =>
        change Primrec (fun z : P × List Bool =>
          (z.2.length + 1) ^ e * (z.2.length + 1))
        exact Primrec.nat_mul.comp ih hbase
    exact Primrec.nat_mul.comp (Primrec.const c) (hpow d)
  let stateIter : (P × List Bool) → ℕ → List Bool := fun z =>
    Nat.rec (initRaw z.2) (fun _ s => stepRaw (z.1, s))
  have hstate : Computable (fun z : P × List Bool => stateIter z (c * (z.2.length + 1) ^ d)) := by
    dsimp only [stateIter]
    exact Computable.nat_rec hclock hinit hnext
  have hrunState (z : P × List Bool) (n : ℕ) :
      stateIter z n = encFiniteConfig
        ((machine.answerStep (fun q => [g z.1 q.2]))^[n]
          (FiniteConfig.init machine.initial z.2)) := by
    induction n with
    | zero =>
      change initRaw z.2 = encFiniteConfig (FiniteConfig.init machine.initial z.2)
      exact hinitRaw_spec z.2
    | succ n ih =>
      change stepRaw (z.1, stateIter z n) = _
      rw [ih, Function.iterate_succ_apply']
      exact hstep z.1 _
  have hfinal : Computable (fun z : P × List Bool => outRaw (stateIter z
      (c * (z.2.length + 1) ^ d))) := houtRaw.to_comp.comp hstate
  refine hfinal.of_eq fun z => ?_
  dsimp only [Id.run]
  rw [hrunState z, houtRaw_spec]
  simp only [encBits_apply]
  exact (machine.interpret_run_pure_false
    (fun q => [g z.1 q.2]) (c * (z.2.length + 1) ^ d) z.2).symm

end Turing.MultiTapePTM

namespace Cslib.Complexity

open Probability

/-- Node 1.8(b). Let `program` be a deterministic word-query program with the polynomial-time
certificate used in `ComputableInPolyTimeWithOracle`, and let `g π` be a family of answer functions,
computable uniformly in the parameter `π`. Then there is a computable function of the parameter
and of the raw input word that returns the encoded output of the program run against the answers
`g π`. -/
theorem exists_computable_evalRaw {α β P : Type} [Primcodable P]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → WordQueryComp Unit β}
    (hprogram : IsOraclePPTOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a)))
    {g : P → List Bool → Bool} (hg : Computable₂ g) :
    ∃ evalRaw : P × List Bool → List Bool, Computable evalRaw ∧
      ∀ (π : P) (a : α), evalRaw (π, input a) =
        output (OracleComp.interpret (m := Id)
          (fun q : Unit × List Bool => [g π q.2]) (program a)) := by
  obtain ⟨k, m, machine, c, d, hrun⟩ := hprogram.exists_fin_run_pure_false
  refine ⟨fun z : P × List Bool => Id.run (OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [g z.1 q.2])
      (machine.run (pure false) (fun op word => OracleComp.query (op, word))
        (c * (z.2.length + 1) ^ d) z.2)), machine.computable_clocked_run hg c d, ?_⟩
  intro π a
  simpa only [Id.run] using hrun a (fun q => [g π q.2])

end Cslib.Complexity
