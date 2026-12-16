/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.Activation
public import KolmogorovFrontier.KeyAgreementHardness.PartyCompiler
public import KolmogorovFrontier.InteractiveKC.Interpreter
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
-- Needs the body of `partyGrowth` from `Normalization` in the polynomial-time proofs.
import all KolmogorovFrontier.KeyAgreementHardness.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Single-party replay of a program

A binary program `p` is run by the interactive model as the universal description
`decodeDesc (undelimit p)` on the input `dropDelimited p`. Cutting this description into
activations gives an abstract party `progParty p t`; replaying it alone on the bits received
from the other party reproduces its messages and its output in any run of a program pair. The
replay is computable in polynomial time with the program itself as part of the input: one
activation is a bounded-growth loop of computing steps, and the replay is a fold of activations
whose state size grows by a polynomial in the description length per step taken.

## Main definitions

* `Cslib.Kolmogorov.progParty`, `Cslib.Kolmogorov.progReplay`: the party of a program and its
  replay on a list of events.
* `Cslib.Kolmogorov.sentBit`, `Cslib.Kolmogorov.firstHalt`: the bit sent at an activation and the
  output of the first halt.
* `Cslib.Kolmogorov.aliceEvents`, `Cslib.Kolmogorov.bobEvents`: the events of each party on a
  transcript.
* `Cslib.Kolmogorov.partyRunBody`: one iteration of the computing loop of a party.

## Main results

* `Cslib.Kolmogorov.progReplay_trace`: replays reproduce a run of a program pair.
* `Cslib.Kolmogorov.computableInPolyTime_toPartyStep_step_uniform`,
  `Cslib.Kolmogorov.computableInPolyTime_toPartyStep_replay_uniform`: activations and replays are
  polynomial-time with the description as part of the input.
* `Cslib.Kolmogorov.computableInPolyTime_progReplay`: replay of a program, its sent bits and its
  first output are polynomial-time.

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

namespace Cslib.Kolmogorov

/-- The activation-level party that the interactive model runs for the program `p` with budget
`t`: the description `decodeDesc (undelimit p)` on the input `(dropDelimited p).map eBit`. -/
def progParty (p : List Bool) (t : ℕ) : PartyStep PartyState :=
  PartyDesc.toPartyStep (Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit p))
    ((Cslib.Encoding.dropDelimited p).map Turing.MultiTapeTM.Universal.eBit) t

/-- The list of actions of the party of `p`, replayed alone from its initial state on the events
`evs`. -/
def progReplay (p : List Bool) (t : ℕ) (evs : List (Option Bool)) : List PartyAct :=
  (progParty p t).replay (progParty p t).init evs

/-- The bit sent at the `k`-th action of `acts`, or `false` if that action is not a send. -/
def sentBit (acts : List PartyAct) (k : ℕ) : Bool :=
  match acts[k]? with
  | some (.send b) => b
  | _ => false

/-- The output of the first halting action of `acts`, or `[]` if there is none. -/
def firstHalt (acts : List PartyAct) : List Bool :=
  (acts.findSome? PartyAct.haltOut?).getD []

/-- Alice's events on a transcript prefix `τ`: the start event `none`, followed by Bob's bits
(the odd positions of `τ`). -/
def aliceEvents (τ : List Bool) : List (Option Bool) := none :: (oddBits τ).map some

/-- Bob's events on a transcript prefix `τ`: Alice's bits (the even positions of `τ`). -/
def bobEvents (τ : List Bool) : List (Option Bool) := (evenBits τ).map some

/-- Replays are prefix-stable: the first `|evs₁|` actions on an extension of `evs₁` are those on
`evs₁`. -/
theorem getElem?_progReplay_of_prefix {p : List Bool} {t : ℕ} {evs₁ evs₂ : List (Option Bool)}
    (h : evs₁ <+: evs₂) {k : ℕ} (hk : k < evs₁.length) :
    (progReplay p t evs₂)[k]? = (progReplay p t evs₁)[k]? := by
  obtain ⟨r, rfl⟩ := h
  rw [progReplay, PartyStep.replay_append]
  rw [List.getElem?_append_left (by simpa only [PartyStep.length_replay] using hk)]
  rfl

/-- A program pair runs as the activation-level run of the two program parties with fuel
`4 t + 4`. -/
theorem interactiveRunFor_eq_stepRun_progParty (pA pB : List Bool) (t : ℕ) :
    interactiveRunFor pA pB t = stepRun (progParty pA t) (progParty pB t) (4 * t + 4) := by
  unfold interactiveRunFor progParty
  exact jointRunFor_eq_stepRun _ _ _ _ t

/-- `PartyAct.haltOut?` returns the payload of a halt and `none` otherwise. -/
theorem PartyAct.haltOut?_eq :
    PartyAct.haltOut? = fun a => match a with | .halt o => some o | _ => none := by
  funext a; cases a <;> rfl

/-- Taking an even prefix `2 j` of a list takes the first `j` bits at odd positions. -/
theorem oddBits_take_two_mul (l : List Bool) (j : ℕ) :
    oddBits (l.take (2 * j)) = (oddBits l).take j := by
  induction j generalizing l with
  | zero => simp [oddBits]
  | succ j ih =>
      have hn : 2 * (j + 1) = 2 * j + 2 := by omega
      cases l with
      | nil => simp [oddBits]
      | cons a l =>
          cases l with
          | nil => simp [hn, oddBits]
          | cons b l => simp [hn, oddBits, ih]

/-- Taking an odd prefix `2 j + 1` of a list takes the first `j + 1` bits at even positions. -/
theorem evenBits_take_two_mul_add_one (l : List Bool) (j : ℕ) :
    evenBits (l.take (2 * j + 1)) = (evenBits l).take (j + 1) := by
  induction j generalizing l with
  | zero =>
      cases l with
      | nil => simp only [List.take_nil, evenBits]
      | cons a l =>
          cases l with
          | nil => simp only [Nat.mul_zero, List.take_succ_cons, List.take_zero, evenBits]
          | cons b l => simp only [Nat.mul_zero, List.take_succ_cons, List.take_zero, evenBits]
  | succ j ih =>
      cases l with
      | nil => simp only [List.take_nil, evenBits]
      | cons a l =>
          cases l with
          | nil => simp only [List.take_succ_cons, List.take_nil, evenBits]
          | cons b l =>
              have h : 2 * (j + 1) = 2 * j + 2 := by omega
              simp only [h, List.take_succ_cons, evenBits, ih]

/-- Alice's events on the prefix of length `2 j` are the first `j + 1` of her events. -/
theorem aliceEvents_take (τ : List Bool) (j : ℕ) :
    aliceEvents (τ.take (2 * j)) = (aliceEvents τ).take (j + 1) := by
  have hodd : oddBits (τ.take (2 * j)) = (oddBits τ).take j := by
    induction j generalizing τ with
    | zero => simp [oddBits]
    | succ j ih =>
      have hn : 2 * (j + 1) = 2 * j + 2 := by omega
      cases τ with
      | nil => simp [oddBits]
      | cons a τ =>
        cases τ with
        | nil => simp [hn, oddBits]
        | cons b τ => simp [hn, oddBits, ih]
  simp [aliceEvents, hodd, List.map_take]

/-- Bob's events on the prefix of length `2 j + 1` are the first `j + 1` of his events. -/
theorem bobEvents_take (τ : List Bool) (j : ℕ) :
    bobEvents (τ.take (2 * j + 1)) = (bobEvents τ).take (j + 1) := by
  simp only [bobEvents, evenBits_take_two_mul_add_one, List.map_take]

/-- Replays reproduce a run of a program pair: if `interactiveRunFor pA pB t = some (π, x, y)`,
then Alice's replay on her events of `π.take (2 j)` sends `π[2 j]` as its `j`-th action, Bob's
replay on his events of `π.take (2 j + 1)` sends `π[2 j + 1]`, and the replays on the full events
padded with `4 t + 4` empty events first halt with `x` and `y`. -/
theorem progReplay_trace {pA pB : List Bool} {t : ℕ} {π x y : List Bool}
    (h : interactiveRunFor pA pB t = some (π, x, y)) :
    (∀ (j : ℕ) (hj : 2 * j < π.length),
      sentBit (progReplay pA t (aliceEvents (π.take (2 * j)))) j = π[2 * j]) ∧
    (∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      sentBit (progReplay pB t (bobEvents (π.take (2 * j + 1)))) j = π[2 * j + 1]) ∧
    firstHalt (progReplay pA t (aliceEvents π ++ List.replicate (4 * t + 4) none)) = x ∧
    firstHalt (progReplay pB t (bobEvents π ++ List.replicate (4 * t + 4) none)) = y := by
  rw [interactiveRunFor_eq_stepRun_progParty] at h
  have htrace := stepRun_trace h (4 * t + 4) le_rfl
  rcases htrace with ⟨hAtrace, hBtrace, hAhalt, hBhalt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hAevents : j + 1 ≤ (aliceEvents π).length := by
      simp [aliceEvents, length_oddBits]
      omega
    have hAshort : j < (aliceEvents (π.take (2 * j))).length := by
      rw [aliceEvents_take, List.length_take]
      rw [Nat.min_eq_left hAevents]
      omega
    have hAprefix : aliceEvents (π.take (2 * j)) <+:
        aliceEvents π ++ List.replicate (4 * t + 4) none := by
      rw [aliceEvents_take]
      exact (List.take_prefix _ _).trans (List.prefix_append _ _)
    have hAget := getElem?_progReplay_of_prefix (p := pA) (t := t) hAprefix
      (k := j) hAshort
    have hAfull : (progReplay pA t (aliceEvents π ++ List.replicate (4 * t + 4) none))[j]? =
        some (.send π[2 * j]) := by
      change ((progParty pA t).replay (progParty pA t).init
        ((none :: (oddBits π).map some) ++ List.replicate (4 * t + 4) none))[j]? = _
      exact hAtrace j hj
    have hAsend : (progReplay pA t (aliceEvents (π.take (2 * j))))[j]? =
        some (.send π[2 * j]) := hAget.symm.trans hAfull
    simp only [sentBit, hAsend]
  · intro j hj
    have hBevents : j + 1 ≤ (bobEvents π).length := by
      simp [bobEvents, length_evenBits]
      omega
    have hBshort : j < (bobEvents (π.take (2 * j + 1))).length := by
      rw [bobEvents_take, List.length_take]
      rw [Nat.min_eq_left hBevents]
      omega
    have hBprefix : bobEvents (π.take (2 * j + 1)) <+:
        bobEvents π ++ List.replicate (4 * t + 4) none := by
      rw [bobEvents_take]
      exact (List.take_prefix _ _).trans (List.prefix_append _ _)
    have hBget := getElem?_progReplay_of_prefix (p := pB) (t := t) hBprefix
      (k := j) hBshort
    have hBfull : (progReplay pB t (bobEvents π ++ List.replicate (4 * t + 4) none))[j]? =
        some (.send π[2 * j + 1]) := by
      change ((progParty pB t).replay (progParty pB t).init
        ((evenBits π).map some ++ List.replicate (4 * t + 4) none))[j]? = _
      exact hBtrace j hj
    have hBsend : (progReplay pB t (bobEvents (π.take (2 * j + 1))))[j]? =
        some (.send π[2 * j + 1]) := hBget.symm.trans hBfull
    simp only [sentBit, hBsend]
  · change (List.findSome? (fun a => match a with
      | .halt o => some o
      | _ => none)
      ((progParty pA t).replay (progParty pA t).init
        ((none :: (oddBits π).map some) ++ List.replicate (4 * t + 4) none))).getD [] = x
    have hAout := congrArg (fun o : Option (List Bool) => o.getD []) hAhalt
    exact hAout
  · change (List.findSome? (fun a => match a with
      | .halt o => some o
      | _ => none)
      ((progParty pB t).replay (progParty pB t).init
        ((evenBits π).map some ++ List.replicate (4 * t + 4) none))).getD [] = y
    have hBout := congrArg (fun o : Option (List Bool) => o.getD []) hBhalt
    exact hBout

/-- One iteration of the computing loop of a party: a halted or sending state is left unchanged,
any other state performs one computing step. -/
def partyRunBody (d : PartyDesc) (x : List ℕ) (ps : PartyState) : PartyState :=
  if isHandoffState ps.cfg.state then ps else partyComputeStep d x ps

/-- `k` steps of `partyRun` are the `k`-th iterate of `partyRunBody`. -/
theorem partyRun_eq_iterate (d : PartyDesc) (x : List ℕ) (k : ℕ) (ps : PartyState) :
    partyRun d x k ps = (partyRunBody d x)^[k] ps := by
  induction k generalizing ps with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [show partyRun d x (k + 1) ps = partyRun d x k (partyRunBody d x ps) by
      cases hs : ps.cfg.state with
      | none =>
        have hstay : ∀ j, partyRun d x j ps = ps := by
          intro j
          cases j <;> simp [partyRun, hs]
        simp [partyRun, partyRunBody, isHandoffState, hs, hstay]
      | some n =>
        cases n with
        | zero =>
          cases hres : (Turing.MultiTapeTM.Universal.step d x ps.cfg).2 <;>
            simp [partyRun, partyRunBody, isHandoffState, hs, partyComputeStep, hres]
        | succ n =>
          cases n with
          | zero =>
            have hstay : ∀ j, partyRun d x j ps = ps := by
              intro j
              cases j <;> simp [partyRun, hs]
            simp [partyRun, partyRunBody, isHandoffState, hs, hstay]
          | succ n =>
            cases n with
            | zero =>
              have hstay : ∀ j, partyRun d x j ps = ps := by
                intro j
                cases j <;> simp [partyRun, hs]
              simp [partyRun, partyRunBody, isHandoffState, hs, hstay]
            | succ n =>
              cases hres : (Turing.MultiTapeTM.Universal.step d x ps.cfg).2 <;>
                simp [partyRun, partyRunBody, isHandoffState, hs,
                  partyComputeStep, hres]]
    exact ih (partyRunBody d x ps)

/-- Along `partyRun`, the encoded party state grows by at most `partyGrowth d` per step taken. -/
theorem length_ePartyState_partyRun_le (d : PartyDesc) (x : List ℕ) (k : ℕ) (ps : PartyState) :
    (ePartyState (partyRun d x k ps)).length ≤
      (ePartyState ps).length + ((partyRun d x k ps).used - ps.used) * partyGrowth d := by
  induction k generalizing ps with
  | zero => simp [partyRun]
  | succ k ih =>
    cases hstate : ps.cfg.state with
    | none => simp [partyRun, hstate]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [partyRun, hstate]
      · by_cases hq2 : q = 2
        · subst q
          simp [partyRun, hstate]
        · let ps' := partyComputeStep d x ps
          have htoList (o : Option ℕ) : o.toList = o.elim [] (fun v => [v]) := by
            cases o <;> rfl
          have hrun : partyRun d x (k + 1) ps = partyRun d x k ps' := by
            simp [partyRun, hstate, ps', partyComputeStep, htoList]
          rw [hrun]
          have hstep := length_ePartyState_partyComputeStep_le_partyGrowth d x ps
          have hused : ps.used + 1 ≤ (partyRun d x k ps').used := by
            simpa [ps', partyComputeStep] using (used_partyRun_le d x k ps').1
          have hdelta : (partyRun d x k ps').used - ps.used =
              ((partyRun d x k ps').used - (ps.used + 1)) + 1 := by omega
          calc
            (ePartyState (partyRun d x k ps')).length ≤
                (ePartyState ps').length +
                  ((partyRun d x k ps').used - ps'.used) * partyGrowth d := ih ps'
            _ ≤ ((ePartyState ps).length + partyGrowth d) +
                  ((partyRun d x k ps').used - (ps.used + 1)) * partyGrowth d := by
              exact Nat.add_le_add_right hstep _
            _ = (ePartyState ps).length +
                  (((partyRun d x k ps').used - (ps.used + 1)) + 1) * partyGrowth d := by
              rw [Nat.succ_mul]
              omega
            _ = (ePartyState ps).length +
                  ((partyRun d x k ps').used - ps.used) * partyGrowth d := by
              rw [hdelta]

/-- One activation `(d, t, x, ps, ev) ↦ (d.toPartyStep x t).step ps ev` is computable in
polynomial time, with the description as part of the input and for arbitrary party states. -/
theorem computableInPolyTime_toPartyStep_step_uniform :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) =>
        (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).step inp.2.2.2.1 inp.2.2.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
            (Turing.MultiTapeTM.encProd ePartyState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))))
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd ePartyState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))
  let encPar := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
  let par : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) →
      PartyDesc × List ℕ := fun inp => (inp.1, inp.2.2.1)
  let count : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) → ℕ :=
    fun inp => inp.2.1 - inp.2.2.2.1.used
  let init : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) → PartyState :=
    fun inp => setPartyStateVal inp.2.2.2.1 (resumeState inp.2.2.2.2)
  let body : (PartyDesc × List ℕ) → PartyState → PartyState :=
    fun p ps => partyRunBody p.1 p.2 ps
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime par encIn encPar := by
    dsimp [par, encIn, encPar]
    fun_prop
  have ht : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) => inp.2.1)
      encIn Turing.MultiTapeTM.encUnary := by
    dsimp [encIn]
    fun_prop
  have hused : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) =>
        inp.2.2.2.1.used) encIn Turing.MultiTapeTM.encUnary := by
    dsimp [encIn]
    fun_prop
  have hcount : Turing.MultiTapeTM.ComputableInPolyTime count encIn
      Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' ht hused
  have hps : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) => inp.2.2.2.1)
      encIn ePartyState := by
    dsimp [encIn]
    fun_prop
  have hresume : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) =>
        resumeState inp.2.2.2.2) encIn Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.of_finite resumeState).comp (by
      dsimp [encIn]
      fun_prop)
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime init encIn ePartyState := by
    exact computableInPolyTime_setPartyStateVal hps hresume
  let hjoined := Turing.MultiTapeTM.encProd encPar ePartyState
  have hparty : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2) hjoined ePartyState :=
    by simpa only [hjoined] using
      Turing.MultiTapeTM.ComputableInPolyTime.snd encPar ePartyState
  have hcfg := ePartyState_cfg_polyTime hparty
  have hcfgstate : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2.cfg.state) hjoined
      Turing.MultiTapeTM.Universal.eSym := Turing.MultiTapeTM.Universal.eCfg_state_polyTime hcfg
  have hnone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2.cfg.state.isNone) hjoined
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionIsNone hcfgstate
  have hget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2.cfg.state.getD 0) hjoined
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hcfgstate
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have heq1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2.cfg.state.getD 0 == 1) hjoined
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hget
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have heq2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2.cfg.state.getD 0 == 2) hjoined
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hget
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hhandoff : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => isHandoffState p.2.cfg.state) hjoined
      Turing.MultiTapeTM.encBool := by
    have hor := Turing.MultiTapeTM.ComputableInPolyTime.bool_or' hnone heq1
    have hor := Turing.MultiTapeTM.ComputableInPolyTime.bool_or' hor heq2
    exact hor.of_enc_eq (fun p => by
      cases hs : p.2.cfg.state with
      | none => simp [isHandoffState]
      | some q =>
          by_cases h1 : q = 1
          · subst q; simp [isHandoffState]
          · by_cases h2 : q = 2
            · subst q; simp [isHandoffState]
            · simp [isHandoffState, h1, h2])
  have hparfst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.1) hjoined encPar :=
    by simpa only [hjoined] using
      Turing.MultiTapeTM.ComputableInPolyTime.fst encPar ePartyState
  have hd := (Turing.MultiTapeTM.ComputableInPolyTime.fst
    Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)).comp
      hparfst
  have hx := (Turing.MultiTapeTM.ComputableInPolyTime.snd
    Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)).comp
      hparfst
  have hp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => p.2) hjoined ePartyState :=
    hparty
  have hcompute : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => partyComputeStep p.1.1 p.1.2 p.2)
      hjoined ePartyState :=
    computableInPolyTime_partyComputeStep hd hx hp
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => partyRunBody p.1.1 p.1.2 p.2)
      hjoined ePartyState := by
    exact hhandoff.ite' hp hcompute
  have hdescLen : Turing.MultiTapeTM.PolyBounded (fun inp => (encIn inp).length)
      (fun inp => Turing.MultiTapeTM.Universal.descLen inp.1) := by
    apply Turing.MultiTapeTM.PolyBounded.self.mono
    intro inp
    change (Turing.MultiTapeTM.Universal.eDesc inp.1).length ≤ (encIn inp).length
    exact Turing.MultiTapeTM.length_le_encProd_left _ _ inp
  have hpolyGrowth : Turing.MultiTapeTM.PolyBounded (fun inp => (encIn inp).length)
      (fun inp => partyGrowth inp.1) := by
    unfold partyGrowth
    exact (Turing.MultiTapeTM.PolyBounded.const 16).mul
      ((hdescLen.add (Turing.MultiTapeTM.PolyBounded.const 4)).pow 2)
  have hgrowth : ∀ inp state, (ePartyState (body (par inp) state)).length ≤
      (ePartyState state).length + partyGrowth inp.1 := by
    intro inp state
    change (ePartyState (partyRunBody inp.1 inp.2.2.1 state)).length ≤
      (ePartyState state).length + partyGrowth inp.1
    by_cases h : isHandoffState state.cfg.state = true
    · rw [partyRunBody, ite_eq_left h]
      exact Nat.le_add_right _ _
    · rw [partyRunBody, ite_eq_right h]
      exact length_ePartyState_partyComputeStep_le_partyGrowth inp.1 inp.2.2.1 state
  have hstep' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (PartyDesc × List ℕ) × PartyState => body p.1 p.2) hjoined ePartyState := by
    simpa only [body] using hstep
  have hloop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => (body (par inp))^[count inp] (init inp)) encIn ePartyState := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.iterateWith_of_bounded_growth
      hpar hcount hinit hstep' hpolyGrowth hgrowth
  let state : PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool))) → PartyState :=
    fun inp => ((PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).step
      inp.2.2.2.1 inp.2.2.2.2).1
  have hstateEq : ∀ inp, state inp = (body (par inp))^[count inp] (init inp) := by
    intro inp
    change ((PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).step
      inp.2.2.2.1 inp.2.2.2.2).1 =
      (partyRunBody inp.1 inp.2.2.1)^[inp.2.1 - inp.2.2.2.1.used]
        (setPartyStateVal inp.2.2.2.1 (resumeState inp.2.2.2.2))
    simp only [PartyDesc.toPartyStep]
    rw [partyRun_eq_iterate]
    simp only [setPartyStateVal]
    let ps' := (partyRunBody inp.1 inp.2.2.1)^[inp.2.1 - inp.2.2.2.1.used]
      { inp.2.2.2.1 with cfg := { inp.2.2.2.1.cfg with
        state := some (resumeState inp.2.2.2.2) } }
    change (match ps'.cfg.state with
      | none => (ps', PartyAct.halt (ps'.out.map (· != 0)))
      | some 1 => (ps', PartyAct.send false)
      | some 2 => (ps', PartyAct.send true)
      | some _ => (ps', PartyAct.stuck)).1 = ps'
    cases ps'.cfg.state with
    | none => rfl
    | some n =>
        cases n with
        | zero => rfl
        | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
                cases n with
                | zero => rfl
                | succ n => rfl
  have hstate : Turing.MultiTapeTM.ComputableInPolyTime state encIn ePartyState := by
    exact hloop.of_enc_eq (fun inp => congrArg ePartyState (hstateEq inp))
  have hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.out.map (· != 0)) ePartyState Turing.MultiTapeTM.encBits := by
    have hpout : Turing.MultiTapeTM.ComputableInPolyTime
        (fun ps : PartyState => ps.out) ePartyState
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by fun_prop
    exact Turing.MultiTapeTM.Universal.computableInPolyTime_map_ne_zero.comp hpout
  have hhalt := computableInPolyTime_partyActHalt hout
  have hsendFalse : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : PartyState => PartyAct.send false) ePartyState encPartyAct :=
    computableInPolyTime_partyActSend
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encIn := ePartyState) false)
  have hsendTrue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : PartyState => PartyAct.send true) ePartyState encPartyAct :=
    computableInPolyTime_partyActSend
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encIn := ePartyState) true)
  have hstuck : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : PartyState => PartyAct.stuck) ePartyState encPartyAct :=
    computableInPolyTime_partyActStuck
  have hpartyId : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps) ePartyState ePartyState :=
    Turing.MultiTapeTM.ComputableInPolyTime.id'
  have hcfg' := ePartyState_cfg_polyTime hpartyId
  have hcfgstate' := Turing.MultiTapeTM.Universal.eCfg_state_polyTime hcfg'
  have hnone' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state.isNone) ePartyState Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionIsNone hcfgstate'
  have hget' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ps : PartyState => ps.cfg.state.getD 0) ePartyState Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hcfgstate'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have heq1' := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hget'
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have heq2' := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hget'
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  let partyAction (ps : PartyState) : PartyAct :=
    if ps.cfg.state.isNone then .halt (ps.out.map (· != 0))
    else if ps.cfg.state.getD 0 == 1 then .send false
    else if ps.cfg.state.getD 0 == 2 then .send true
    else .stuck
  have htail := heq2'.ite' hsendTrue hstuck
  have hmid := heq1'.ite' hsendFalse htail
  have haction : Turing.MultiTapeTM.ComputableInPolyTime partyAction ePartyState encPartyAct := by
    exact hnone'.ite' hhalt hmid
  have hpairEq (ps : PartyState) :
      (match ps.cfg.state with
        | none => (ps, PartyAct.halt (ps.out.map (· != 0)))
        | some 1 => (ps, PartyAct.send false)
        | some 2 => (ps, PartyAct.send true)
        | some _ => (ps, PartyAct.stuck)) = (ps, partyAction ps) := by
    cases hs : ps.cfg.state with
    | none => simp [partyAction, hs]
    | some q =>
        by_cases h1 : q = 1
        · subst q; simp [partyAction, hs]
        · by_cases h2 : q = 2
          · subst q; simp [partyAction, hs]
          · simp [partyAction, hs, h1, h2]
  have hresult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => (state inp, partyAction (state inp))) encIn
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) :=
    hstate.prod (haction.comp hstate)
  exact hresult.of_enc_eq (fun inp => by
    let ps₀ : PartyState := ⟨⟨some (resumeState inp.2.2.2.2),
      inp.2.2.2.1.cfg.inputPos, inp.2.2.2.1.cfg.workTapes⟩,
      inp.2.2.2.1.out, inp.2.2.2.1.used⟩
    let ps' : PartyState := partyRun inp.1 inp.2.2.1
      (inp.2.1 - inp.2.2.2.1.used) ps₀
    have hpair : (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).step
        inp.2.2.2.1 inp.2.2.2.2 = (ps', partyAction ps') := by
      change (match ps'.cfg.state with
        | none => (ps', PartyAct.halt (ps'.out.map (· != 0)))
        | some 1 => (ps', PartyAct.send false)
        | some 2 => (ps', PartyAct.send true)
        | some _ => (ps', PartyAct.stuck)) = (ps', partyAction ps')
      exact hpairEq ps'
    have hfst : state inp = ps' := congrArg Prod.fst hpair
    have hwhole : (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).step
        inp.2.2.2.1 inp.2.2.2.2 = (state inp, partyAction (state inp)) := by
      apply Prod.ext
      · exact (congrArg Prod.fst hpair).trans hfst.symm
      · rw [hfst]
        exact congrArg Prod.snd hpair
    exact congrArg (Turing.MultiTapeTM.encProd ePartyState encPartyAct) hwhole)

private abbrev computableInPolyTime_toPartyStep_replay_uniform_Input :=
  PartyDesc × (ℕ × (List ℕ × List (Option Bool)))

private abbrev computableInPolyTime_toPartyStep_replay_uniform_Par :=
  PartyDesc × (ℕ × List ℕ)

private abbrev computableInPolyTime_toPartyStep_replay_uniform_Acc :=
  PartyState × List PartyAct

private abbrev computableInPolyTime_toPartyStep_replay_uniform_EncInput :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))

private abbrev computableInPolyTime_toPartyStep_replay_uniform_EncPar :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))

private abbrev computableInPolyTime_toPartyStep_replay_uniform_EncAcc :=
  Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)

private def computableInPolyTime_toPartyStep_replay_uniform_parameter
    (inp : computableInPolyTime_toPartyStep_replay_uniform_Input) :
    computableInPolyTime_toPartyStep_replay_uniform_Par :=
  (inp.1, (inp.2.1, inp.2.2.1))

private def computableInPolyTime_toPartyStep_replay_uniform_events
    (inp : computableInPolyTime_toPartyStep_replay_uniform_Input) : List (Option Bool) :=
  inp.2.2.2

private def computableInPolyTime_toPartyStep_replay_uniform_initial
    (p : computableInPolyTime_toPartyStep_replay_uniform_Par) :
    computableInPolyTime_toPartyStep_replay_uniform_Acc :=
  ((PartyDesc.toPartyStep p.1 p.2.2 p.2.1).init, [])

private def computableInPolyTime_toPartyStep_replay_uniform_rstep
    (p : computableInPolyTime_toPartyStep_replay_uniform_Par)
    (acc : computableInPolyTime_toPartyStep_replay_uniform_Acc) (ev : Option Bool) :
    computableInPolyTime_toPartyStep_replay_uniform_Acc :=
  let (s', a) := (PartyDesc.toPartyStep p.1 p.2.2 p.2.1).step acc.1 ev
  (s', acc.2 ++ [a])

private def computableInPolyTime_toPartyStep_replay_uniform_prefixAcc
    (inp : computableInPolyTime_toPartyStep_replay_uniform_Input)
    (consumed : List (Option Bool)) : computableInPolyTime_toPartyStep_replay_uniform_Acc :=
  consumed.foldl
    (computableInPolyTime_toPartyStep_replay_uniform_rstep
      (computableInPolyTime_toPartyStep_replay_uniform_parameter inp))
    (computableInPolyTime_toPartyStep_replay_uniform_initial
      (computableInPolyTime_toPartyStep_replay_uniform_parameter inp))

private def computableInPolyTime_toPartyStep_replay_uniform_prefixInv
    (inp : computableInPolyTime_toPartyStep_replay_uniform_Input)
    (consumed : List (Option Bool))
    (acc : computableInPolyTime_toPartyStep_replay_uniform_Acc) : Prop :=
  let p := computableInPolyTime_toPartyStep_replay_uniform_parameter inp
  let s₀ := (computableInPolyTime_toPartyStep_replay_uniform_initial p).1
  acc.1.used ≤ p.2.1 ∧
  (ePartyState acc.1).length ≤ (ePartyState s₀).length +
    acc.1.used * partyGrowth p.1 + 32 * consumed.length ∧
  acc.1.out.length ≤ acc.1.used ∧
  acc.2.length = consumed.length ∧
  ∀ a ∈ acc.2, (encPartyAct a).length ≤ acc.1.used + 3

/-- One activation preserves the replay-fold invariant and appends one bounded action. -/
private lemma replay_prefix_invariant_of_activation
    (inp : computableInPolyTime_toPartyStep_replay_uniform_Input)
    (consumed : List (Option Bool))
    (acc : computableInPolyTime_toPartyStep_replay_uniform_Acc)
    (ev : Option Bool)
    (hinv : computableInPolyTime_toPartyStep_replay_uniform_prefixInv inp consumed acc) :
    computableInPolyTime_toPartyStep_replay_uniform_prefixInv inp (consumed ++ [ev])
      (computableInPolyTime_toPartyStep_replay_uniform_rstep
        (computableInPolyTime_toPartyStep_replay_uniform_parameter inp) acc ev) := by
  let p := computableInPolyTime_toPartyStep_replay_uniform_parameter inp
  let s := acc.1
  let acts := acc.2
  have hinv' : s.used ≤ p.2.1 ∧
      (ePartyState s).length ≤
        (ePartyState (computableInPolyTime_toPartyStep_replay_uniform_initial p).1).length +
          s.used * partyGrowth p.1 + 32 * consumed.length ∧
      s.out.length ≤ s.used ∧ acts.length = consumed.length ∧
      ∀ a ∈ acts, (encPartyAct a).length ≤ s.used + 3 := by
    simpa [computableInPolyTime_toPartyStep_replay_uniform_prefixInv, p, s, acts] using hinv
  rcases hinv' with ⟨hused, hsize, hout, hactsLen, hacts⟩
  let resumed : PartyState :=
    { s with cfg := { s.cfg with state := some (resumeState ev) } }
  let s' : PartyState := partyRun p.1 p.2.2 (p.2.1 - s.used) resumed
  let a : PartyAct := match s'.cfg.state with
    | none => .halt (s'.out.map (· != 0))
    | some 1 => .send false
    | some 2 => .send true
    | some _ => .stuck
  have hrunUsed := used_partyRun_le p.1 p.2.2 (p.2.1 - s.used) resumed
  have husedMono : s.used ≤ s'.used := by
    simpa [s', resumed] using hrunUsed.1
  have hused' : s'.used ≤ p.2.1 := by
    have h : s'.used ≤ s.used + (p.2.1 - s.used) := by
      simpa [s', resumed] using hrunUsed.2
    omega
  have hrunOut := length_out_partyRun_le p.1 p.2.2 (p.2.1 - s.used) resumed
  have hout' : s'.out.length ≤ s'.used := by
    have hrun : s'.out.length ≤ s.out.length + (s'.used - s.used) := by
      simpa [s', resumed] using hrunOut
    calc
      s'.out.length ≤ s.out.length + (s'.used - s.used) := hrun
      _ ≤ s.used + (s'.used - s.used) := Nat.add_le_add_right hout _
      _ = s'.used := by omega
  have hresumeSize : (ePartyState resumed).length ≤ (ePartyState s).length + 24 := by
    have hr : (encOption encUnary (some (resumeState ev))).length ≤ 6 := by
      simp only [encOption_some, encUnary_apply, List.length_cons, List.length_replicate]
      have hv : resumeState ev ≤ 5 := by
        cases ev with
        | none => simp [resumeState]
        | some b => cases b <;> simp [resumeState]
      omega
    cases hacc : acc.1 with
    | mk cfg out used =>
      cases hcfg : cfg with
      | mk state inputPos workTapes =>
        simp only [s, hacc, hcfg, resumed, ePartyState_apply, ePartyStateFields,
          Turing.MultiTapeTM.Universal.eCfg_apply,
          Turing.MultiTapeTM.Universal.eCfgFields,
          Turing.MultiTapeTM.Universal.eSym, length_encProd, encOption_some,
          encUnary_apply, List.length_cons, List.length_replicate] at hr ⊢
        omega
  have hrunSize := length_ePartyState_partyRun_le p.1 p.2.2
    (p.2.1 - s.used) resumed
  have hsize' : (ePartyState s').length ≤
      (ePartyState (computableInPolyTime_toPartyStep_replay_uniform_initial p).1).length +
        s'.used * partyGrowth p.1 + 32 * (consumed ++ [ev]).length := by
    have hrun : (ePartyState s').length ≤
        (ePartyState resumed).length + (s'.used - s.used) * partyGrowth p.1 := by
      simpa [s', resumed] using hrunSize
    have hmul : s.used * partyGrowth p.1 +
        (s'.used - s.used) * partyGrowth p.1 = s'.used * partyGrowth p.1 := by
      rw [← Nat.add_mul]
      congr 1
      omega
    calc
      (ePartyState s').length ≤ (ePartyState resumed).length +
          (s'.used - s.used) * partyGrowth p.1 := hrun
      _ ≤ (ePartyState s).length + 24 +
          (s'.used - s.used) * partyGrowth p.1 := by
        exact Nat.add_le_add_right hresumeSize _
      _ ≤ (ePartyState (computableInPolyTime_toPartyStep_replay_uniform_initial p).1).length +
          s'.used * partyGrowth p.1 + 32 * (consumed ++ [ev]).length := by
        rw [List.length_append, List.length_singleton]
        omega
  have hnewAct : (encPartyAct a).length ≤ s'.used + 3 := by
    dsimp [a]
    cases hstate : s'.cfg.state with
    | none =>
      simp [encPartyAct, encPartyActFun, List.length_map]
      omega
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [encPartyAct, encPartyActFun]
      · by_cases hq2 : q = 2
        · subst q
          simp [encPartyAct, encPartyActFun]
        · simp [encPartyAct, encPartyActFun]
  have hresult :
      computableInPolyTime_toPartyStep_replay_uniform_prefixInv inp (consumed ++ [ev])
        (s', acts ++ [a]) := by
    simp only [computableInPolyTime_toPartyStep_replay_uniform_prefixInv]
    refine ⟨hused', hsize', hout', ?_, ?_⟩
    · simp [hactsLen]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hacts b hb).trans (Nat.add_le_add_right husedMono 3)
      · simp only [List.mem_singleton] at hb
        subst b
        exact hnewAct
  have hrstep :
      computableInPolyTime_toPartyStep_replay_uniform_rstep p acc ev = (s', acts ++ [a]) := by
    cases hstate : s'.cfg.state with
    | none =>
      simp [computableInPolyTime_toPartyStep_replay_uniform_rstep, p, s, acts, a, s',
        resumed, PartyDesc.toPartyStep, hstate]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [computableInPolyTime_toPartyStep_replay_uniform_rstep, p, s, acts, a, s',
          resumed, PartyDesc.toPartyStep, hstate]
      · by_cases hq2 : q = 2
        · subst q
          simp [computableInPolyTime_toPartyStep_replay_uniform_rstep, p, s, acts, a, s',
            resumed, PartyDesc.toPartyStep, hstate]
        · simp [computableInPolyTime_toPartyStep_replay_uniform_rstep, p, s, acts, a, s',
            resumed, PartyDesc.toPartyStep, hstate]
  rw [show computableInPolyTime_toPartyStep_replay_uniform_rstep
      (computableInPolyTime_toPartyStep_replay_uniform_parameter inp) acc ev =
      (s', acts ++ [a]) by simpa [p] using hrstep]
  exact hresult

/-- Every prefix fold satisfies the used-counter, state-size, output-size, and action-size
invariant. -/
private theorem replay_prefix_invariant :
    ∀ inp consumed,
      consumed <+: computableInPolyTime_toPartyStep_replay_uniform_events inp →
      computableInPolyTime_toPartyStep_replay_uniform_prefixInv inp consumed
        (computableInPolyTime_toPartyStep_replay_uniform_prefixAcc inp consumed) := by
  intro inp consumed
  induction consumed using List.reverseRecOn generalizing inp with
  | nil =>
      intro hprefix
      simp [computableInPolyTime_toPartyStep_replay_uniform_prefixInv,
        computableInPolyTime_toPartyStep_replay_uniform_prefixAcc,
        computableInPolyTime_toPartyStep_replay_uniform_initial, PartyDesc.toPartyStep]
  | append_singleton consumed ev ih =>
      intro hprefix
      have hshort : consumed <+:
          computableInPolyTime_toPartyStep_replay_uniform_events inp :=
        (List.prefix_append _ _).trans hprefix
      have hinv := ih inp hshort
      have hfold :
          computableInPolyTime_toPartyStep_replay_uniform_prefixAcc inp (consumed ++ [ev]) =
            computableInPolyTime_toPartyStep_replay_uniform_rstep
              (computableInPolyTime_toPartyStep_replay_uniform_parameter inp)
              (computableInPolyTime_toPartyStep_replay_uniform_prefixAcc inp consumed) ev := by
        simp [computableInPolyTime_toPartyStep_replay_uniform_prefixAcc,
          computableInPolyTime_toPartyStep_replay_uniform_rstep, List.foldl_append]
      rw [hfold]
      exact replay_prefix_invariant_of_activation inp consumed _ ev hinv

/-- The prefix invariant bounds the encoded state and action accumulator by a fixed polynomial in
the encoded replay input size. -/
private theorem replay_prefix_acc_size_bound
    (inp : computableInPolyTime_toPartyStep_replay_uniform_Input)
    (consumed : List (Option Bool))
    (hprefix : consumed <+: computableInPolyTime_toPartyStep_replay_uniform_events inp)
    (hinv : computableInPolyTime_toPartyStep_replay_uniform_prefixInv inp consumed
      (computableInPolyTime_toPartyStep_replay_uniform_prefixAcc inp consumed)) :
    (computableInPolyTime_toPartyStep_replay_uniform_EncAcc
      (computableInPolyTime_toPartyStep_replay_uniform_prefixAcc inp consumed)).length ≤
      2 * (30 * (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length + 30 +
        (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length *
          (16 * ((computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length + 4) ^ 2) +
        32 * (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length) + 1 +
      (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length *
        (2 * ((computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length + 3) + 1) := by
  let n := (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length
  let p := computableInPolyTime_toPartyStep_replay_uniform_parameter inp
  let acc := computableInPolyTime_toPartyStep_replay_uniform_prefixAcc inp consumed
  have hdesc : Turing.MultiTapeTM.Universal.descLen p.1 ≤ n := by
    change (Turing.MultiTapeTM.Universal.eDesc inp.1).length ≤
      (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length
    exact Turing.MultiTapeTM.length_le_encProd_left
      Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) inp
  have hbudget : p.2.1 ≤ n := by
    change inp.2.1 ≤ n
    have h₁ := Turing.MultiTapeTM.length_le_encProd_left
      Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))) inp.2
    have h₂ := Turing.MultiTapeTM.length_le_encProd_right
      Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) inp
    simpa [n, computableInPolyTime_toPartyStep_replay_uniform_parameter,
      computableInPolyTime_toPartyStep_replay_uniform_EncInput,
      Turing.MultiTapeTM.encUnary_apply] using h₁.trans h₂
  have hevents : consumed.length ≤ n := by
    have h₁ := hprefix.length_le
    have h₂ := Turing.MultiTapeTM.length_le_length_encList
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
      (computableInPolyTime_toPartyStep_replay_uniform_events inp)
    have h₃ := Turing.MultiTapeTM.length_le_encProd_right
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encList
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) inp.2.2
    have h₄ := Turing.MultiTapeTM.length_le_encProd_right Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))) inp.2
    have h₅ := Turing.MultiTapeTM.length_le_encProd_right Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) inp
    dsimp [n, computableInPolyTime_toPartyStep_replay_uniform_events,
      computableInPolyTime_toPartyStep_replay_uniform_EncInput] at *
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  have hused : acc.1.used ≤ n := hinv.1.trans hbudget
  have hstate0 : (ePartyState
      (computableInPolyTime_toPartyStep_replay_uniform_initial p).1).length ≤ 30 * n + 30 := by
    have hi := Turing.MultiTapeTM.Universal.length_eCfg_init_le p.1
    simp [computableInPolyTime_toPartyStep_replay_uniform_initial,
      PartyDesc.toPartyStep, ePartyState_apply] at hi ⊢
    omega
  have hgrowth : partyGrowth p.1 ≤ 16 * (n + 4) ^ 2 := by
    dsimp [partyGrowth]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
  have hterm : acc.1.used * partyGrowth p.1 ≤ n * (16 * (n + 4) ^ 2) := by
    calc
      acc.1.used * partyGrowth p.1 ≤ n * partyGrowth p.1 :=
        Nat.mul_le_mul_right _ hused
      _ ≤ n * (16 * (n + 4) ^ 2) := Nat.mul_le_mul_left _ hgrowth
  have hlenState : (ePartyState acc.1).length ≤
      30 * n + 30 + n * (16 * (n + 4) ^ 2) + 32 * n := by
    have hcons : consumed.length ≤ n := hevents
    have hInvState := hinv.2.1
    change (ePartyState acc.1).length ≤
      (ePartyState (computableInPolyTime_toPartyStep_replay_uniform_initial p).1).length +
        acc.1.used * partyGrowth p.1 + 32 * consumed.length at hInvState
    have hcons' : 32 * consumed.length ≤ 32 * n := Nat.mul_le_mul_left 32 hcons
    exact (hInvState.trans (Nat.add_le_add (Nat.add_le_add hstate0 hterm) hcons'))
  have hlenActions : acc.2.length ≤ n := by
    have this := hinv.2.2.2.1
    change acc.2.length = consumed.length at this
    omega
  have hencActions :
      (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
        n * (2 * (n + 3) + 1) := by
    apply (Turing.MultiTapeTM.length_encList_le encPartyAct acc.2
      (b := n + 3) ?_).trans
    · exact Nat.mul_le_mul_right _ hlenActions
    · intro a ha
      have h := hinv.2.2.2.2 a ha
      exact h.trans (Nat.add_le_add_right hused 3)
  have hfinal :
      2 * (ePartyState acc.1).length + 1 +
        (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
      2 * (30 * n + 30 + n * (16 * (n + 4) ^ 2) + 32 * n) + 1 +
        n * (2 * (n + 3) + 1) := by
    nlinarith [hlenState, hencActions]
  simpa [n, computableInPolyTime_toPartyStep_replay_uniform_EncAcc,
    Turing.MultiTapeTM.length_encProd] using hfinal

/-- The replay `(d, t, x, evs) ↦ (d.toPartyStep x t).replay init evs` is computable in polynomial
time, with the description as part of the input. -/
theorem computableInPolyTime_toPartyStep_replay_uniform :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : PartyDesc × (ℕ × (List ℕ × List (Option Bool))) =>
        (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).replay
          (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).init inp.2.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
            (Turing.MultiTapeTM.encList
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))))
      (Turing.MultiTapeTM.encList encPartyAct) := by
  let encInput := computableInPolyTime_toPartyStep_replay_uniform_EncInput
  let encPar := computableInPolyTime_toPartyStep_replay_uniform_EncPar
  let encAcc := computableInPolyTime_toPartyStep_replay_uniform_EncAcc
  let encEvent := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool
  let encEvents := Turing.MultiTapeTM.encList encEvent
  let encListNat := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let parameter := computableInPolyTime_toPartyStep_replay_uniform_parameter
  let events := computableInPolyTime_toPartyStep_replay_uniform_events
  let initial := computableInPolyTime_toPartyStep_replay_uniform_initial
  let rstep := computableInPolyTime_toPartyStep_replay_uniform_rstep
  let prefixAcc := computableInPolyTime_toPartyStep_replay_uniform_prefixAcc
  let prefixInv := computableInPolyTime_toPartyStep_replay_uniform_prefixInv
  have hdesc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input => inp.1)
      encInput Turing.MultiTapeTM.Universal.eDesc := by
    dsimp [encInput, computableInPolyTime_toPartyStep_replay_uniform_EncInput]
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input => inp.2)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat encEvents)) := by
    dsimp [encInput, computableInPolyTime_toPartyStep_replay_uniform_EncInput, encEvents,
      encEvent, encListNat]
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hbudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input => inp.2.1)
      encInput Turing.MultiTapeTM.encUnary := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat encEvents)).comp hrest
  have hinput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input => inp.2.2.1)
      encInput encListNat := by
    have htail := (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd encListNat encEvents)).comp hrest
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encListNat encEvents).comp htail
  have hevents : Turing.MultiTapeTM.ComputableInPolyTime events encInput encEvents := by
    have htail := (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd encListNat encEvents)).comp hrest
    have hlast := (Turing.MultiTapeTM.ComputableInPolyTime.snd encListNat encEvents).comp htail
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input => inp.2.2.2)
      encInput encEvents
    simpa [Function.comp_def] using hlast
  have hparameter : Turing.MultiTapeTM.ComputableInPolyTime parameter encInput encPar := by
    dsimp [parameter, computableInPolyTime_toPartyStep_replay_uniform_parameter,
      encPar, computableInPolyTime_toPartyStep_replay_uniform_EncPar]
    exact hdesc.prod (hbudget.prod hinput)
  have hcfg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input =>
        Turing.MultiTapeTM.Universal.init inp.1)
      encInput Turing.MultiTapeTM.Universal.eCfg :=
    (Turing.MultiTapeTM.Universal.computableInPolyTime_init).comp hdesc
  have hstate : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input =>
        (⟨Turing.MultiTapeTM.Universal.init inp.1, [], 0⟩ : PartyState))
      encInput ePartyState := by
    exact ePartyState_mk_polyTime hcfg
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => initial (parameter inp)) encInput encAcc := by
    dsimp [initial, parameter, computableInPolyTime_toPartyStep_replay_uniform_initial,
      computableInPolyTime_toPartyStep_replay_uniform_parameter, encAcc,
      computableInPolyTime_toPartyStep_replay_uniform_EncAcc]
    simpa [PartyDesc.toPartyStep] using
      hstate.prod (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List PartyAct))
  let encStepInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encPar encAcc) encEvent
  have htoStepInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
          computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) =>
        (z.1.1.1, (z.1.1.2.1, (z.1.1.2.2, (z.1.2.1, z.2)))))
      encStepInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd encListNat
            (Turing.MultiTapeTM.encProd ePartyState encEvent)))) := by
    dsimp [encStepInput, encPar, encAcc, encEvent, encListNat,
      computableInPolyTime_toPartyStep_replay_uniform_EncPar,
      computableInPolyTime_toPartyStep_replay_uniform_EncAcc]
    fun_prop
  have hstepBase := computableInPolyTime_toPartyStep_step_uniform.comp htoStepInput
  have hnewState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
          computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) =>
        ((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2 z.1.1.2.1).step z.1.2.1 z.2).1)
      encStepInput ePartyState := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst ePartyState encPartyAct).comp hstepBase
  have hnewAct : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
          computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) =>
        ((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2 z.1.1.2.1).step z.1.2.1 z.2).2)
      encStepInput encPartyAct := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState encPartyAct).comp hstepBase
  have holdActs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
          computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) => z.1.2.2)
      encStepInput (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encStepInput, encPar, encAcc, encEvent, encListNat,
      computableInPolyTime_toPartyStep_replay_uniform_EncPar,
      computableInPolyTime_toPartyStep_replay_uniform_EncAcc]
    fun_prop
  have hnewActList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
          computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) =>
        [((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2 z.1.1.2.1).step z.1.2.1 z.2).2])
      encStepInput (Turing.MultiTapeTM.encList encPartyAct) := by
    have hempty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
            computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) =>
          ([] : List PartyAct)) encStepInput (Turing.MultiTapeTM.encList encPartyAct) :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    have hpair := hnewAct.prod hempty
    have hcons := (Turing.MultiTapeTM.ComputableInPolyTime.cons encPartyAct).comp hpair
    simpa [Function.comp_def] using hcons
  have happend := Turing.MultiTapeTM.ComputableInPolyTime.listAppend' holdActs hnewActList
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((computableInPolyTime_toPartyStep_replay_uniform_Par ×
          computableInPolyTime_toPartyStep_replay_uniform_Acc) × Option Bool) =>
        rstep z.1.1 z.1.2 z.2)
      encStepInput encAcc := by
    dsimp [rstep, computableInPolyTime_toPartyStep_replay_uniform_rstep,
      encStepInput, encAcc, computableInPolyTime_toPartyStep_replay_uniform_EncAcc]
    exact hnewState.prod happend
  let q : ℕ → ℕ := fun n =>
    2 * (30 * n + 30 + n * (16 * (n + 4) ^ 2) + 32 * n) + 1 + n * (2 * (n + 3) + 1)
  have hpoly : Turing.MultiTapeTM.PolyBounded
      (fun inp : computableInPolyTime_toPartyStep_replay_uniform_Input =>
        (computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length)
      (fun inp => q ((computableInPolyTime_toPartyStep_replay_uniform_EncInput inp).length)) := by
    apply Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded
    fun_prop
  have hprefixInv := replay_prefix_invariant
  let invariant := fun inp consumed state =>
    state = prefixAcc inp consumed ∧ prefixInv inp consumed state
  have hbase : ∀ inp, invariant inp [] (initial (parameter inp)) := by
    intro inp
    constructor
    · simp [prefixAcc, initial, parameter,
        computableInPolyTime_toPartyStep_replay_uniform_prefixAcc]
    · exact hprefixInv inp []
        (by simp [computableInPolyTime_toPartyStep_replay_uniform_events])
  have hpreserve : ∀ inp consumed state value,
      consumed ++ [value] <+: events inp → invariant inp consumed state →
        invariant inp (consumed ++ [value]) (rstep (parameter inp) state value) := by
    intro inp consumed state value hp hi
    have hacc : rstep (parameter inp) (prefixAcc inp consumed) value =
        prefixAcc inp (consumed ++ [value]) := by
      simp [prefixAcc, List.foldl_append, rstep, parameter,
        computableInPolyTime_toPartyStep_replay_uniform_prefixAcc,
        computableInPolyTime_toPartyStep_replay_uniform_parameter,
        computableInPolyTime_toPartyStep_replay_uniform_rstep]
    refine ⟨?_, ?_⟩
    · rw [hi.1]
      exact hacc
    · rw [hi.1]
      rw [hacc]
      exact hprefixInv inp (consumed ++ [value]) hp
  have hbound : ∀ inp consumed state, consumed <+: events inp → invariant inp consumed state →
      (encAcc state).length ≤ q ((encInput inp).length) := by
    intro inp consumed state hp hi
    have hInv := hi.2
    rw [hi.1] at hInv
    rw [hi.1]
    simpa [q, encInput, computableInPolyTime_toPartyStep_replay_uniform_EncInput,
      encAcc, computableInPolyTime_toPartyStep_replay_uniform_EncAcc] using
      replay_prefix_acc_size_bound inp consumed hp hInv
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := parameter) (list := events) (init := fun inp => initial (parameter inp))
    (step := rstep) hparameter hevents hinit hstep invariant hbase hpreserve
    hpoly hbound
  have hfoldActs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => ((events inp).foldl (rstep (parameter inp)) (initial (parameter inp))).2)
      encInput (Turing.MultiTapeTM.encList encPartyAct) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState
      (Turing.MultiTapeTM.encList encPartyAct)).comp hfold.1
  apply hfoldActs.of_enc_eq
  intro inp
  dsimp [encInput, computableInPolyTime_toPartyStep_replay_uniform_EncInput,
    events, parameter, initial, rstep,
    computableInPolyTime_toPartyStep_replay_uniform_events,
    computableInPolyTime_toPartyStep_replay_uniform_parameter,
    computableInPolyTime_toPartyStep_replay_uniform_initial,
    computableInPolyTime_toPartyStep_replay_uniform_rstep]
  have hfold (P : PartyStep PartyState) (s : PartyState) (acts : List PartyAct)
      (evs : List (Option Bool)) :
      (evs.foldl (fun (acc : PartyState × List PartyAct) ev =>
        let (s', a) := P.step acc.1 ev
        (s', acc.2 ++ [a])) (s, acts)).2 = acts ++ P.replay s evs := by
    induction evs generalizing s acts with
    | nil => simp [PartyStep.replay]
    | cons ev evs ih =>
        simp [List.foldl_cons, PartyStep.replay, ih, List.append_assoc]
  exact congrArg (Turing.MultiTapeTM.encList encPartyAct)
    (hfold (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1)
      ((PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).init) [] inp.2.2.2).symm

/-- The replay `(p, t, evs) ↦ progReplay p t evs` of a program is computable in polynomial
time. -/
theorem computableInPolyTime_progReplay :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) => progReplay inp.1 inp.2.1 inp.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))
      (Turing.MultiTapeTM.encList encPartyAct) := by
  let encEvents := Turing.MultiTapeTM.encList
    (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encEvents)
  let encReplayInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        encEvents))
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) => inp.2)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encEvents) :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hbudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) => inp.2.1)
      encInput Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp htail
  have hevs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) => inp.2.2)
      encInput encEvents :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp htail
  have hdesc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) =>
        Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit inp.1))
      encInput Turing.MultiTapeTM.Universal.eDesc := by
    exact Turing.MultiTapeTM.Universal.computableInPolyTime_decodeDesc.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.undelimit.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
  have hprogramInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) =>
        (Cslib.Encoding.dropDelimited inp.1).map Turing.MultiTapeTM.Universal.eBit)
      encInput (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact Turing.MultiTapeTM.Universal.computableInPolyTime_map_eBit.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
  have hconverted : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ℕ × List (Option Bool)) =>
        (Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit inp.1),
          (inp.2.1,
            ((Cslib.Encoding.dropDelimited inp.1).map Turing.MultiTapeTM.Universal.eBit,
              inp.2.2))))
      encInput encReplayInput := by
    exact hdesc.prod (hbudget.prod (hprogramInput.prod hevs))
  have hUniform := computableInPolyTime_toPartyStep_replay_uniform
  unfold progReplay progParty
  exact hUniform.comp hconverted

/-- The sent bit `(acts, k) ↦ sentBit acts k`, with `k` in unary, is computable in polynomial
time. -/
theorem computableInPolyTime_sentBit :
    Turing.MultiTapeTM.ComputableInPolyTime (fun inp : List PartyAct × ℕ => sentBit inp.1 inp.2)
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList encPartyAct)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool := by
  let encInput := Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList encPartyAct)
    Turing.MultiTapeTM.encUnary
  have hacts : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List PartyAct × ℕ => inp.1) encInput
      (Turing.MultiTapeTM.encList encPartyAct) :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hindex : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List PartyAct × ℕ => inp.2) encInput Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hact : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List PartyAct × ℕ => inp.1.getD inp.2 PartyAct.stuck)
      encInput encPartyAct :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hacts hindex PartyAct.stuck
  have hsend : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List PartyAct × ℕ) × Bool => p.2)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hhalt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : (List PartyAct × ℕ) × List Bool => false)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.const false
  have hstuck : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : List PartyAct × ℕ => false) encInput Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.const false
  have hmatch := computableInPolyTime_partyActElim hact hsend hhalt hstuck
  have hsentBit (acts : List PartyAct) (k : ℕ) :
      sentBit acts k = match acts.getD k PartyAct.stuck with
        | .send b => b
        | .halt _ => false
        | .stuck => false := by
    cases h : acts[k]? with
    | none => simp [sentBit, List.getD_eq_getElem?_getD, h]
    | some a => cases a <;> simp [sentBit, List.getD_eq_getElem?_getD, h]
  have heq : (fun inp : List PartyAct × ℕ => sentBit inp.1 inp.2) =
      fun inp => match inp.1.getD inp.2 PartyAct.stuck with
        | .send b => b
        | .halt _ => false
        | .stuck => false := by
    funext inp
    exact hsentBit inp.1 inp.2
  rw [heq]
  exact hmatch

/-- The first output `firstHalt` of a list of actions is computable in polynomial time. -/
theorem computableInPolyTime_firstHalt :
    Turing.MultiTapeTM.ComputableInPolyTime firstHalt
      (Turing.MultiTapeTM.encList encPartyAct) Turing.MultiTapeTM.encBits := by
  let step : Option (List Bool) → PartyAct → Option (List Bool) :=
    fun r a => if r.isSome then r else a.haltOut?
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Option (List Bool) × PartyAct => step p.1 p.2)
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits)
        (encPartyAct))
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    let encA := Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits)
      encPartyAct
    have hact : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : Option (List Bool) × PartyAct => p.2) encA encPartyAct :=
      Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
    have hsend : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (Option (List Bool) × PartyAct) × Bool => p.1.1)
        (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBool)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
    have hstuck : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : Option (List Bool) × PartyAct => p.1) encA
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hacc : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (Option (List Bool) × PartyAct) × List Bool => p.1.1)
        (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
    have hsome := Turing.MultiTapeTM.ComputableInPolyTime.optionIsSome hacc
    have hpayload : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (Option (List Bool) × PartyAct) × List Bool => some p.2)
        (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
      (Turing.MultiTapeTM.ComputableInPolyTime.optionSome Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
    have hhalt : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (Option (List Bool) × PartyAct) × List Bool =>
          if p.1.1.isSome then p.1.1 else some p.2)
        (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
      hsome.ite hacc hpayload
    have helim := computableInPolyTime_partyActElim
      (act := fun p : Option (List Bool) × PartyAct => p.2)
      (onSend := fun p => p.1.1)
      (onHalt := fun p => if p.1.1.isSome then p.1.1 else some p.2)
      (onStuck := fun p => p.1)
      hact hsend hhalt hstuck
    have heq : (fun p : Option (List Bool) × PartyAct => step p.1 p.2) = fun p =>
        match p.2 with
        | .send _ => p.1
        | .halt out => if p.1.isSome then p.1 else some out
        | .stuck => p.1 := by
      funext p
      rcases p with ⟨r, a⟩
      cases a <;> cases r <;> rfl
    rw [heq]
    exact helim
  let inv : List PartyAct → Option (List Bool) → Prop := fun acts state =>
    state = none ∨ ∃ out, state = some out ∧ PartyAct.halt out ∈ acts
  have hfold : Turing.MultiTapeTM.ComputableInPolyTime
      (fun acts : List PartyAct => acts.foldl step none)
      (Turing.MultiTapeTM.encList encPartyAct)
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    have hlist : Turing.MultiTapeTM.ComputableInPolyTime
        (fun acts : List PartyAct => acts)
        (Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct) :=
      Turing.MultiTapeTM.ComputableInPolyTime.id'
    have hinit : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : List PartyAct => (none : Option (List Bool)))
        (Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
      Turing.MultiTapeTM.ComputableInPolyTime.const none
    exact (Turing.MultiTapeTM.ComputableInPolyTime.foldl_spec
      (list := fun acts : List PartyAct => acts)
      (init := fun _ : List PartyAct => (none : Option (List Bool)))
      (step := step) (hlist := hlist) (hinit := hinit) (hstep := hstep)
      (invariant := fun acts _ state => inv acts state)
      (hbase := by intro acts; simp [inv])
      (hpreserve := by
        intro acts consumed state value hprefix hs
        change state = none ∨ ∃ out, state = some out ∧ PartyAct.halt out ∈ acts at hs
        change step state value = none ∨
          ∃ out, step state value = some out ∧ PartyAct.halt out ∈ acts
        rcases hs with hnone | ⟨out, hstate, hmem⟩
        · subst state
          cases value with
          | stuck => left; simp [step, PartyAct.haltOut?]
          | halt out =>
              right
              exact ⟨out, by simp [step, PartyAct.haltOut?],
                by simpa using hprefix.subset (by simp)⟩
          | send b => left; simp [step, PartyAct.haltOut?]
        · right
          refine ⟨out, ?_, hmem⟩
          simp [step, hstate])
      (size := fun acts =>
        (Turing.MultiTapeTM.encList encPartyAct acts).length)
      (hsize := Turing.MultiTapeTM.PolyBounded.self)
      (hbound := by
        intro acts consumed state hprefix hs
        change state = none ∨ ∃ out, state = some out ∧ PartyAct.halt out ∈ acts at hs
        rcases hs with hnone | ⟨out, hstate, hmem⟩
        · subst state
          simp [Turing.MultiTapeTM.encSilentOption]
        · have hlen := Turing.MultiTapeTM.length_le_encList_of_mem
            encPartyAct hmem
          rw [hstate]
          change (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits
            (some out)).length ≤ _
          simp only [Turing.MultiTapeTM.encSilentOption_some, List.length_cons,
            Turing.MultiTapeTM.encBits_apply]
          simp [encPartyAct, encPartyActFun] at hlen ⊢
          omega)).1
  have hkeep (out : List Bool) (acts : List PartyAct) :
      acts.foldl step (some out) = some out := by
    induction acts with
    | nil => rfl
    | cons a acts ih => simp [step, ih]
  have hfold_eq (acts : List PartyAct) :
      firstHalt acts = (acts.foldl step none).getD [] := by
    induction acts with
    | nil => simp [firstHalt]
    | cons a acts ih =>
        cases a with
        | stuck =>
            simpa [firstHalt, List.findSome?_cons, step, PartyAct.haltOut?] using ih
        | send b =>
            simpa [firstHalt, List.findSome?_cons, step, PartyAct.haltOut?] using ih
        | halt out =>
            simp only [List.foldl_cons]
            have hnone : step none (PartyAct.halt out) = some out := by
              simp [step, PartyAct.haltOut?]
            rw [hnone, hkeep]
            rfl
  have hget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun acts : List PartyAct => (acts.foldl step none).getD [])
      (Turing.MultiTapeTM.encList encPartyAct)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hfold
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  have hfirst : firstHalt = fun acts => (acts.foldl step none).getD [] := by
    funext acts
    exact hfold_eq acts
  simpa only [hfirst] using hget

end Cslib.Kolmogorov
