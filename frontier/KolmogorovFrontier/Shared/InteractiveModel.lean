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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import Mathlib.Data.ENat.Lattice

/-!
# Clocked interacting machines and interactive Kolmogorov complexity

Two universal descriptions, Alice and Bob, interact through reserved states: a party in state `1`
or `2` sends the bit `false` or `true`, and a party is resumed in state `3`, `4` or `5` after
receiving `false`, `true`, or nothing. Each party has its own budget of `t` computing steps;
exhausting it times the interaction out. A successful interaction yields the transcript and the
two outputs.

Interactive Kolmogorov complexity `IK^t(π, x, y)` is the least total length of two programs whose
`t`-step interaction produces the transcript `π` with outputs `x` for Alice and `y` for Bob.

An activation-level view abstracts a party to a state machine that maps an incoming event to a new
state and an action (send a bit, halt with an output, or get stuck).

## Main definitions

* `Cslib.Kolmogorov.jointStep`, `Cslib.Kolmogorov.jointRunFor`,
  `Cslib.Kolmogorov.interactiveRunFor`: clocked interaction.
* `Cslib.Kolmogorov.JointCfg.Final`: timed-out or both-halted configurations.
* `Cslib.Kolmogorov.PartyStep`, `Cslib.Kolmogorov.stepRun`, `Cslib.Kolmogorov.partyRun`,
  `Cslib.Kolmogorov.PartyDesc.toPartyStep`, `Cslib.Kolmogorov.PartyStep.RealizedBy`: the
  activation view.
* `Cslib.Kolmogorov.interactiveAt`, `Cslib.Kolmogorov.interactive`,
  `Cslib.Kolmogorov.interactivePair`: interactive Kolmogorov complexity.

## Main results

* `Cslib.Kolmogorov.jointStep_iterate_final`: `4 t + 1` micro-steps reach a final configuration.
* `Cslib.Kolmogorov.interactiveAt_le_natCast_iff`: witness characterization of `IK^t`.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055).
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025).
-/

@[expose] public section

namespace Cslib.Kolmogorov

/-- Triples of bitstrings: a transcript and the two outputs. -/
abbrev Triple : Type := List Bool × List Bool × List Bool

/-- A party is a universal description. -/
abbrev PartyDesc : Type := Turing.MultiTapeTM.Universal.Desc

/-- The reserved state in which a party sends the bit `b`: `1` for `false`, `2` for `true`. -/
def sendState (b : Bool) : ℕ := if b then 2 else 1

/-- The reserved state in which a party is resumed after an event: `3` after receiving `false`,
`4` after receiving `true`, `5` after no message. -/
def resumeState : Option Bool → ℕ
  | some false => 3
  | some true  => 4
  | none       => 5

/-- The state of a party: its configuration, its output, and the number of computing steps used. -/
structure PartyState where
  cfg : Turing.MultiTapeTM.Universal.SCfg
  out : List ℕ
  used : ℕ

/-- Joint configurations: both parties, which one is active, the transcript, and the time-out
flag. -/
structure JointCfg where
  alice : PartyState
  bob : PartyState
  aliceActive : Bool
  transcript : List Bool
  timedOut : Bool

/-- The initial joint configuration: Alice active and resumed without a message, Bob waiting. -/
def jointInit (dA dB : PartyDesc) : JointCfg where
  alice := ⟨{ Turing.MultiTapeTM.Universal.init dA with state := some (resumeState none) }, [], 0⟩
  bob   := ⟨{ Turing.MultiTapeTM.Universal.init dB with state := some (sendState false) }, [], 0⟩
  aliceActive := true
  transcript := []
  timedOut := false

/-- One micro-step of the interaction with per-party budget `t`: a halted active party hands over
to the other; a party in a send state appends its bit to the transcript and resumes the other
party (or drops the bit if the other party has halted); a computing party times out when its
budget is exhausted, and otherwise makes one step of its description. -/
def jointStep (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ) (t : ℕ)
    (c : JointCfg) : JointCfg :=
  if c.timedOut then c else
  let P := if c.aliceActive then c.alice else c.bob
  let Q := if c.aliceActive then c.bob else c.alice
  let dP := if c.aliceActive then dA else dB
  let xP := if c.aliceActive then xA else xB
  let setPQ (P' Q' : PartyState) (act' : Bool) (tr' : List Bool) (to' : Bool) : JointCfg :=
    if c.aliceActive then ⟨P', Q', act', tr', to'⟩ else ⟨Q', P', act', tr', to'⟩
  match P.cfg.state with
  | none =>
      if Q.cfg.state.isNone then c
      else setPQ P { Q with cfg := { Q.cfg with state := some (resumeState none) } }
        (!c.aliceActive) c.transcript false
  | some 1 | some 2 =>
      let b := decide (P.cfg.state = some 2)
      if Q.cfg.state.isNone then
        setPQ { P with cfg := { P.cfg with state := some (resumeState none) } } Q
          c.aliceActive c.transcript false
      else
        setPQ P { Q with cfg := { Q.cfg with state := some (resumeState (some b)) } }
          (!c.aliceActive) (c.transcript ++ [b]) false
  | some _ =>
      if P.used = t then setPQ P Q c.aliceActive c.transcript true
      else
        let (cfg', o) := Turing.MultiTapeTM.Universal.step dP xP P.cfg
        setPQ ⟨cfg', P.out ++ o.toList, P.used + 1⟩ Q c.aliceActive c.transcript false

/-- The `t`-budget interaction of two descriptions on their inputs: the transcript and the two
outputs if both parties halt without timing out, and `none` otherwise. -/
def jointRunFor (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ) (t : ℕ) :
    Option Triple :=
  let c := (jointStep dA xA dB xB t)^[4 * t + 4] (jointInit dA dB)
  if !c.timedOut ∧ c.alice.cfg.state.isNone ∧ c.bob.cfg.state.isNone then
    some (c.transcript, c.alice.out.map (· != 0), c.bob.out.map (· != 0))
  else none

/-- The interaction of two binary programs, each split into a framed description and an input. -/
def interactiveRunFor (pA pB : List Bool) (t : ℕ) : Option Triple :=
  jointRunFor
    (Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit pA))
    ((Cslib.Encoding.dropDelimited pA).map Turing.MultiTapeTM.Universal.eBit)
    (Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit pB))
    ((Cslib.Encoding.dropDelimited pB).map Turing.MultiTapeTM.Universal.eBit) t

/-- Timed-out configurations are fixed points of a micro-step. -/
theorem jointStep_timedOut {dA : PartyDesc} {xA : List ℕ} {dB : PartyDesc} {xB : List ℕ}
    {t : ℕ} {c : JointCfg} (hto : c.timedOut = true) :
    jointStep dA xA dB xB t c = c := by
  simp [jointStep, hto]

/-- Configurations in which both parties have halted are fixed points of a micro-step. -/
theorem jointStep_both_halted {dA : PartyDesc} {xA : List ℕ} {dB : PartyDesc} {xB : List ℕ}
    {t : ℕ} {c : JointCfg}
    (hA : c.alice.cfg.state = none) (hB : c.bob.cfg.state = none) :
    jointStep dA xA dB xB t c = c := by
  unfold jointStep
  by_cases hto : c.timedOut
  · simp [hto]
  · cases c.aliceActive <;> simp [hto, hA, hB]

/-- A joint configuration is final if it has timed out or both parties have halted. -/
def JointCfg.Final (c : JointCfg) : Prop :=
  c.timedOut = true ∨ (c.alice.cfg.state = none ∧ c.bob.cfg.state = none)

/-- Final configurations are fixed points of a micro-step. -/
theorem jointStep_of_final {dA : PartyDesc} {xA : List ℕ} {dB : PartyDesc} {xB : List ℕ}
    {t : ℕ} {c : JointCfg} (hc : c.Final) : jointStep dA xA dB xB t c = c := by
  rcases hc with hto | ⟨hA, hB⟩
  · unfold jointStep
    simp [hto]
  · exact jointStep_both_halted hA hB

private def jointStep_iterate_final_handoff (c : JointCfg) : Bool :=
  match (if c.aliceActive then c.alice else c.bob).cfg.state with
  | none | some 1 | some 2 => true
  | some _ => false

private def jointStep_iterate_final_potential (c : JointCfg) : ℕ :=
  2 * (c.alice.used + c.bob.used) +
    (if jointStep_iterate_final_handoff c then 0 else 1)

private lemma jointStep_iterate_final_step_bounds (dA : PartyDesc) (xA : List ℕ)
    (dB : PartyDesc) (xB : List ℕ) (t : ℕ) (c : JointCfg)
    (hA : c.alice.used ≤ t) (hB : c.bob.used ≤ t) :
    (jointStep dA xA dB xB t c).alice.used ≤ t ∧
      (jointStep dA xA dB xB t c).bob.used ≤ t := by
  cases hto : c.timedOut with
  | true => simp [jointStep, hto, hA, hB]
  | false =>
    cases ha : c.aliceActive with
    | false =>
      cases hs : c.bob.cfg.state with
      | none => simp [jointStep, hto, ha, hs]; split_ifs <;> simp_all
      | some q =>
        by_cases hq1 : q = 1
        · subst q
          simp [jointStep, hto, ha, hs]; split_ifs <;> simp_all
        · by_cases hq2 : q = 2
          · subst q
            simp [jointStep, hto, ha, hs]; split_ifs <;> simp_all
          · simp only [jointStep, hto, Bool.false_eq_true, ↓reduceIte, ha, hs]
            split_ifs
            all_goals simp_all
            omega
    | true =>
      cases hs : c.alice.cfg.state with
      | none => simp [jointStep, hto, ha, hs]; split_ifs <;> simp_all
      | some q =>
        by_cases hq1 : q = 1
        · subst q
          simp [jointStep, hto, ha, hs]; split_ifs <;> simp_all
        · by_cases hq2 : q = 2
          · subst q
            simp [jointStep, hto, ha, hs]; split_ifs <;> simp_all
          · simp only [jointStep, hto, Bool.false_eq_true, ↓reduceIte, ha, hs]
            split_ifs
            all_goals simp_all
            omega

private lemma jointStep_iterate_final_iterate_bounds (dA : PartyDesc) (xA : List ℕ)
    (dB : PartyDesc) (xB : List ℕ) (t n : ℕ) :
    (((jointStep dA xA dB xB t)^[n]) (jointInit dA dB)).alice.used ≤ t ∧
      (((jointStep dA xA dB xB t)^[n]) (jointInit dA dB)).bob.used ≤ t := by
  induction n with
  | zero => simp [jointInit]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact jointStep_iterate_final_step_bounds dA xA dB xB t _ ih.1 ih.2

private lemma jointStep_iterate_final_potential_bound (t : ℕ) (c : JointCfg)
    (hA : c.alice.used ≤ t) (hB : c.bob.used ≤ t) :
    jointStep_iterate_final_potential c ≤ 4 * t + 1 := by
  unfold jointStep_iterate_final_potential
  cases jointStep_iterate_final_handoff c <;> simp <;> omega

private lemma jointStep_iterate_final_step_progress (dA : PartyDesc) (xA : List ℕ)
    (dB : PartyDesc) (xB : List ℕ) (t : ℕ) (c : JointCfg) (hn : ¬ c.Final) :
    (jointStep dA xA dB xB t c).Final ∨
      jointStep_iterate_final_potential (jointStep dA xA dB xB t c) ≥
        jointStep_iterate_final_potential c + 1 := by
  have hto : c.timedOut = false := by
    cases ht : c.timedOut with
    | false => rfl
    | true => exact False.elim (hn (Or.inl ht))
  have hnotboth : ¬ (c.alice.cfg.state = none ∧ c.bob.cfg.state = none) :=
    fun h => hn (Or.inr h)
  cases ha : c.aliceActive with
  | false =>
    cases hs : c.bob.cfg.state with
    | none =>
      have hQ : c.alice.cfg.state.isNone = false := by
        cases hq : c.alice.cfg.state <;> simp_all
      right
      simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
        jointStep_iterate_final_handoff, resumeState]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        by_cases hQ : c.alice.cfg.state.isNone
        · right
          simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
            jointStep_iterate_final_handoff, resumeState]
        · right
          simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
            jointStep_iterate_final_handoff, resumeState]
      · by_cases hq2 : q = 2
        · subst q
          by_cases hQ : c.alice.cfg.state.isNone
          · right
            simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
              jointStep_iterate_final_handoff, resumeState]
          · right
            simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
              jointStep_iterate_final_handoff, resumeState]
        · by_cases hu : c.bob.used = t
          · left
            simp [jointStep, hto, ha, hs, hu, JointCfg.Final]
          · right
            simp [jointStep, hto, ha, hs, hu,
              jointStep_iterate_final_potential, jointStep_iterate_final_handoff]
            omega
  | true =>
    cases hs : c.alice.cfg.state with
    | none =>
      have hQ : c.bob.cfg.state.isNone = false := by
        cases hq : c.bob.cfg.state <;> simp_all
      right
      simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
        jointStep_iterate_final_handoff, resumeState]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        by_cases hQ : c.bob.cfg.state.isNone
        · right
          simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
            jointStep_iterate_final_handoff, resumeState]
        · right
          simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
            jointStep_iterate_final_handoff, resumeState]
      · by_cases hq2 : q = 2
        · subst q
          by_cases hQ : c.bob.cfg.state.isNone
          · right
            simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
              jointStep_iterate_final_handoff, resumeState]
          · right
            simp [jointStep, hto, ha, hs, hQ, jointStep_iterate_final_potential,
              jointStep_iterate_final_handoff, resumeState]
        · by_cases hu : c.alice.used = t
          · left
            simp [jointStep, hto, ha, hs, hu, JointCfg.Final]
          · right
            simp [jointStep, hto, ha, hs, hu,
              jointStep_iterate_final_potential, jointStep_iterate_final_handoff]
            omega

private lemma jointStep_iterate_final_iterate_stable (dA : PartyDesc) (xA : List ℕ)
    (dB : PartyDesc) (xB : List ℕ) (t i k : ℕ) (hik : i ≤ k)
    (hc : ((jointStep dA xA dB xB t)^[i] (jointInit dA dB)).Final) :
    (jointStep dA xA dB xB t)^[k] (jointInit dA dB) =
      (jointStep dA xA dB xB t)^[i] (jointInit dA dB) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hik
  rw [hm, Function.iterate_add_apply]
  exact Function.iterate_fixed (jointStep_of_final hc) m

/-- From the initial configuration, `4 t + 1` micro-steps reach a final configuration. -/
theorem jointStep_iterate_final (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) : ((jointStep dA xA dB xB t)^[4 * t + 1] (jointInit dA dB)).Final := by
  by_contra hn
  have hnot (i : ℕ) (hi : i ≤ 4 * t + 1) :
      ¬ ((jointStep dA xA dB xB t)^[i] (jointInit dA dB)).Final := by
    intro hfinal
    have hstable := jointStep_iterate_final_iterate_stable dA xA dB xB t i (4 * t + 1)
      hi hfinal
    rw [← hstable] at hfinal
    exact hn hfinal
  have hpotential : ∀ i, i ≤ 4 * t + 1 →
      jointStep_iterate_final_potential
        ((jointStep dA xA dB xB t)^[i] (jointInit dA dB)) ≥ i + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [jointStep_iterate_final_potential, jointStep_iterate_final_handoff,
        jointInit, resumeState]
    | succ i ih =>
      intro hi
      have hi' : i ≤ 4 * t + 1 := by omega
      have hprev := ih hi'
      have hprogress := jointStep_iterate_final_step_progress dA xA dB xB t _ (hnot i hi')
      have hnext_not := hnot (i + 1) hi
      rcases hprogress with hfinal | hinc
      · exact False.elim (hnext_not (by simpa only [Function.iterate_succ_apply'] using hfinal))
      · have hinc' :
          jointStep_iterate_final_potential
              ((jointStep dA xA dB xB t)^[i + 1] (jointInit dA dB)) ≥
            jointStep_iterate_final_potential
              ((jointStep dA xA dB xB t)^[i] (jointInit dA dB)) + 1 := by
          simpa only [Function.iterate_succ_apply'] using hinc
        omega
  have hupper := jointStep_iterate_final_potential_bound t
    ((jointStep dA xA dB xB t)^[4 * t + 1] (jointInit dA dB))
    (jointStep_iterate_final_iterate_bounds dA xA dB xB t (4 * t + 1)).1
    (jointStep_iterate_final_iterate_bounds dA xA dB xB t (4 * t + 1)).2
  have hlower := hpotential (4 * t + 1) le_rfl
  omega

/-- Every iterate with at least `4 t + 1` micro-steps equals the one with `4 t + 1`. -/
theorem jointStep_iterate_final_of_le (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc)
    (xB : List ℕ) (t k : ℕ) (hk : 4 * t + 1 ≤ k) :
    (jointStep dA xA dB xB t)^[k] (jointInit dA dB) =
      (jointStep dA xA dB xB t)^[4 * t + 1] (jointInit dA dB) := by
  let f := jointStep dA xA dB xB t
  have hc : (f^[4 * t + 1] (jointInit dA dB)).Final := by
    dsimp [f]
    exact jointStep_iterate_final dA xA dB xB t
  have hfixed : f (f^[4 * t + 1] (jointInit dA dB)) =
      f^[4 * t + 1] (jointInit dA dB) := by
    change jointStep dA xA dB xB t (f^[4 * t + 1] (jointInit dA dB)) = _
    rcases hc with hto | ⟨hA, hB⟩
    · simp only [jointStep, hto, ite_eq_left]
    · exact jointStep_both_halted hA hB
  have hiter : ∀ m, f^[m] (f^[4 * t + 1] (jointInit dA dB)) =
      f^[4 * t + 1] (jointInit dA dB) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfixed]
  calc
    f^[k] (jointInit dA dB) = f^[k - (4 * t + 1)] (f^[4 * t + 1] (jointInit dA dB)) := by
      conv_lhs =>
        rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply]
    _ = f^[4 * t + 1] (jointInit dA dB) := hiter _

/-- Actions of an activated party: send a bit, halt with an output, or get stuck. -/
inductive PartyAct where
  | send (b : Bool)
  | halt (out : List Bool)
  | stuck
  deriving DecidableEq, Repr

/-- An abstract party: an initial state and a map from a state and an incoming event to a new
state and an action. -/
structure PartyStep (σ : Type) where
  init : σ
  step : σ → Option Bool → σ × PartyAct

/-- Alternating activations of two abstract parties with fuel, given the current states, the
outputs of the parties that have halted, whose turn it is, the pending event, and the transcript
so far. -/
def stepRunAux {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) :
    ℕ → σ → Option (List Bool) → τ → Option (List Bool) → Bool → Option Bool → List Bool →
      Option Triple
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, some outA, _, some outB, _, _, tr => some (tr, outA, outB)
  | fuel + 1, sA, none, sB, hB, true, ev, tr =>
      let (sA', act) := A.step sA ev
      match act with
      | .stuck => none
      | .halt outA =>
          if hB.isSome then stepRunAux A B fuel sA' (some outA) sB hB true none tr
          else stepRunAux A B fuel sA' (some outA) sB hB false none tr
      | .send b =>
          if hB.isSome then stepRunAux A B fuel sA' none sB hB true none tr
          else stepRunAux A B fuel sA' none sB hB false (some b) (tr ++ [b])
  | fuel + 1, sA, hA, sB, none, false, ev, tr =>
      let (sB', act) := B.step sB ev
      match act with
      | .stuck => none
      | .halt outB =>
          if hA.isSome then stepRunAux A B fuel sA hA sB' (some outB) false none tr
          else stepRunAux A B fuel sA hA sB' (some outB) true none tr
      | .send b =>
          if hA.isSome then stepRunAux A B fuel sA hA sB' none false none tr
          else stepRunAux A B fuel sA hA sB' none true (some b) (tr ++ [b])
  | _ + 1, _, some _, _, none, true, _, _ => none
  | _ + 1, _, none, _, some _, false, _, _ => none

/-- The run of two abstract parties with `fuel` activations, Alice first: the transcript and both
outputs if both halt. -/
def stepRun {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ) : Option Triple :=
  stepRunAux A B fuel A.init none B.init none true none []

/-- Run the computing steps of one party: at most `k` steps of `Universal.step d x`, stopping
early at a halted state or a send state (`some 1`, `some 2`). -/
def partyRun (d : PartyDesc) (x : List ℕ) : ℕ → PartyState → PartyState
  | 0, ps => ps
  | k + 1, ps =>
    match ps.cfg.state with
    | none | some 1 | some 2 => ps
    | some _ =>
      let r := Turing.MultiTapeTM.Universal.step d x ps.cfg
      partyRun d x k ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩

/-- The abstract party of a description with budget `t`: on an event it resumes in the
corresponding reserved state, computes until it halts, sends, or exhausts the budget, and reports
the action. -/
def PartyDesc.toPartyStep (d : PartyDesc) (x : List ℕ) (t : ℕ) : PartyStep PartyState where
  init := ⟨Turing.MultiTapeTM.Universal.init d, [], 0⟩
  step ps ev :=
    let ps' := partyRun d x (t - ps.used)
      { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
    match ps'.cfg.state with
    | none => (ps', .halt (ps'.out.map (· != 0)))
    | some 1 => (ps', .send false)
    | some 2 => (ps', .send true)
    | some _ => (ps', .stuck)

/-- The description `d` on input `x` realizes the abstract party `A` with activation costs
`cost`: there is a simulation relation under which, whenever the budget `t` covers the cost used
so far plus the cost of the activation, the description performs the same action at no greater
cost, and the relation is preserved. -/
def PartyStep.RealizedBy {σ : Type} (A : PartyStep σ) (d : PartyDesc) (x : List ℕ)
    (cost : σ → Option Bool → ℕ) : Prop :=
  ∃ R : σ → PartyState → Prop, R A.init (d.toPartyStep x 0).init ∧
    ∀ (t : ℕ) (s : σ) (ps : PartyState) (ev : Option Bool),
      R s ps → ps.used + cost s ev ≤ t →
      let (s', act) := A.step s ev
      let (ps', actM) := (d.toPartyStep x t).step ps ev
      actM = act ∧ ps'.used ≤ ps.used + cost s ev ∧ R s' ps'

/-- Interactive Kolmogorov complexity `IK^t(π, x, y)`: the least `|pA| + |pB|` over program pairs
whose `t`-budget interaction produces the transcript `π` with outputs `x` and `y`. -/
noncomputable def interactiveAt (t : ℕ) (π x y : List Bool) : ℕ∞ :=
  ⨅ (pA : List Bool) (pB : List Bool) (_ : interactiveRunFor pA pB t = some (π, x, y)),
    ((pA.length + pB.length : ℕ) : ℕ∞)

/-- Interactive complexity with the budget evaluated at the transcript length. -/
noncomputable def interactive (t : ℕ → ℕ) (π x y : List Bool) : ℕ∞ :=
  interactiveAt (t π.length) π x y

/-- Interactive complexity of a transcript with equal outputs `x`, with the budget evaluated at
`|π| + |x|`. -/
noncomputable def interactivePair (t : ℕ → ℕ) (π x : List Bool) : ℕ∞ :=
  interactiveAt (t (π.length + x.length)) π x x

/-- `IK^t(π, x, y) ≤ k` if and only if some program pair of total length at most `k` produces
`(π, x, y)` within budget `t`. -/
theorem interactiveAt_le_natCast_iff {t : ℕ} {π x y : List Bool} {k : ℕ} :
    interactiveAt t π x y ≤ (k : ℕ∞) ↔
      ∃ pA pB : List Bool, interactiveRunFor pA pB t = some (π, x, y) ∧
        pA.length + pB.length ≤ k := by
  rw [interactiveAt, ← ENat.lt_add_one_iff (ENat.natCast_ne_top k)]
  simp only [iInf_lt_iff, exists_prop]
  refine exists_congr fun pA => exists_congr fun pB => and_congr_right fun _ => ?_
  rw [← Nat.cast_one, ← Nat.cast_add, ENat.natCast_lt_natCast, Nat.lt_add_one_iff]

end Cslib.Kolmogorov
