/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.InteractiveModel
public import KolmogorovFrontier.Shared.Protocols
import KolmogorovFrontier.Shared.InteractiveModel
import CslibFrontier.Probability.PMF.Uniform

/-!
# Activations of interacting parties, replay traces and the rectangle law

The clocked interaction `jointRunFor` of two universal descriptions coincides with the run
`stepRun` of the two abstract parties `toPartyStep` obtained by cutting each description into
activations (resume, compute until a send, a halt, or the end of the budget). A run of two
abstract parties is recovered party by party: each party, replayed alone on the bits that the
other party sent, reproduces its own messages and its output. Conversely, two parties that are
separately consistent with a transcript produce it together, so the set of coin pairs producing
a given transcript is a combinatorial rectangle. For a machine-level protocol with uniform coins
this gives the factorization of transcript probabilities and of the disagreement probability
over the rectangles.

## Main definitions

* `Cslib.Kolmogorov.isHandoffState`: halted or sending states.
* `Cslib.Kolmogorov.PartyStep.absorbHalt`: a party that stays halted after its first halt.
* `Cslib.Kolmogorov.PartyStep.replay`, `Cslib.Kolmogorov.evenBits`,
  `Cslib.Kolmogorov.oddBits`: single-party replay and the two halves of a transcript.
* `Cslib.Kolmogorov.aliceConsistentWith`, `Cslib.Kolmogorov.bobConsistentWith`: consistency of
  one party with a transcript.
* `Cslib.Crypto.MachineProtocol.aliceCoins`, `Cslib.Crypto.MachineProtocol.bobCoins`: the coin
  rectangle of a transcript.

## Main results

* `Cslib.Kolmogorov.jointRunFor_eq_stepRun`: the interaction is the run of the activation
  parties.
* `Cslib.Kolmogorov.stepRun_trace`, `Cslib.Kolmogorov.stepRun_firstHalt`: replay
  characterization of a run.
* `Cslib.Kolmogorov.toPartyStep_consistent_iff`: the rectangle characterization of transcripts.
* `Cslib.Crypto.MachineProtocol.transcript_prob_eq_card_rect`,
  `Cslib.Crypto.MachineProtocol.disagreement_eq_sum_rect`: the rectangle law.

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

/-- A configuration state is a handoff state if the party has halted (`none`) or is in one of
the two send states `1`, `2`. -/
def isHandoffState : Option ℕ → Bool
  | none | some 1 | some 2 => true
  | _ => false

/-- `partyRun` does nothing from a handoff state. -/
theorem partyRun_of_handoff (d : PartyDesc) (x : List ℕ) (k : ℕ) (ps : PartyState)
    (h : isHandoffState ps.cfg.state = true) :
    partyRun d x k ps = ps := by
  cases k with
  | zero => rfl
  | succ k =>
      cases hs : ps.cfg.state with
      | none => simp [partyRun, hs]
      | some q =>
          by_cases hq1 : q = 1
          · subst q
            simp [partyRun, hs]
          · by_cases hq2 : q = 2
            · subst q
              simp [partyRun, hs]
            · simp [isHandoffState, hs, hq1, hq2] at h

/-- `partyRun` composes additively in the number of steps. -/
theorem partyRun_add (d : PartyDesc) (x : List ℕ) (j k : ℕ) (ps : PartyState) :
    partyRun d x (j + k) ps = partyRun d x k (partyRun d x j ps) := by
  induction j generalizing ps with
  | zero => simp [partyRun]
  | succ j ih =>
      cases hs : ps.cfg.state with
      | none =>
          have hh : isHandoffState ps.cfg.state = true := by simp [isHandoffState, hs]
          rw [partyRun_of_handoff d x (Nat.succ j + k) ps hh,
            partyRun_of_handoff d x (Nat.succ j) ps hh,
            partyRun_of_handoff d x k ps hh]
      | some q =>
          by_cases hq1 : q = 1
          · subst q
            have hh : isHandoffState ps.cfg.state = true := by simp [isHandoffState, hs]
            rw [partyRun_of_handoff d x (Nat.succ j + k) ps hh,
              partyRun_of_handoff d x (Nat.succ j) ps hh,
              partyRun_of_handoff d x k ps hh]
          · by_cases hq2 : q = 2
            · subst q
              have hh : isHandoffState ps.cfg.state = true := by simp [isHandoffState, hs]
              rw [partyRun_of_handoff d x (Nat.succ j + k) ps hh,
                partyRun_of_handoff d x (Nat.succ j) ps hh,
                partyRun_of_handoff d x k ps hh]
            · let r := Turing.MultiTapeTM.Universal.step d x ps.cfg
              let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
              simpa [partyRun, hs, hq2, ps', Nat.succ_add] using ih ps'

/-- `k` steps of `partyRun` increase the step counter by at most `k`. -/
theorem used_partyRun_le (d : PartyDesc) (x : List ℕ) (k : ℕ) (ps : PartyState) :
    ps.used ≤ (partyRun d x k ps).used ∧ (partyRun d x k ps).used ≤ ps.used + k := by
  induction k generalizing ps with
  | zero => simp [partyRun]
  | succ k ih =>
      cases hs : ps.cfg.state with
      | none => simp [partyRun, hs]
      | some q =>
          by_cases hq1 : q = 1
          · subst q
            simp [partyRun, hs]
          · by_cases hq2 : q = 2
            · subst q
              simp [partyRun, hs]
            · let r := Turing.MultiTapeTM.Universal.step d x ps.cfg
              let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
              have hi := ih ps'
              have hstep : ps.used ≤ ps'.used := by simp [ps']
              have hstep' : ps'.used ≤ ps.used + 1 := by simp [ps']
              simp only [partyRun, hs]
              constructor
              · exact hstep.trans hi.1
              · calc
                  (partyRun d x k ps').used ≤ ps'.used + k := hi.2
                  _ ≤ ps.used + 1 + k := Nat.add_le_add_right hstep' k
                  _ = ps.used + (k + 1) := by omega

private lemma length_out_partyRun_le_used_mono (d : PartyDesc) (x : List ℕ) (k : ℕ)
    (ps : PartyState) : ps.used ≤ (partyRun d x k ps).used := by
  induction k generalizing ps with
  | zero => simp [partyRun]
  | succ k ih =>
    cases hs : ps.cfg.state with
    | none => simp [partyRun, hs]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [partyRun, hs]
      · by_cases hq2 : q = 2
        · subst q
          simp [partyRun, hs]
        · let r := Turing.MultiTapeTM.Universal.step d x ps.cfg
          let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
          have hih := ih ps'
          have hstep : ps.used ≤ ps'.used := by simp [ps']
          simp only [partyRun, hs]
          change ps.used ≤ (partyRun d x k ps').used
          exact hstep.trans hih

/-- `partyRun` appends at most one output symbol per step taken. -/
theorem length_out_partyRun_le (d : PartyDesc) (x : List ℕ) (k : ℕ) (ps : PartyState) :
    (partyRun d x k ps).out.length ≤ ps.out.length + ((partyRun d x k ps).used - ps.used) := by
  induction k generalizing ps with
  | zero => simp [partyRun]
  | succ k ih =>
    cases hs : ps.cfg.state with
    | none => simp [partyRun, hs]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [partyRun, hs]
      · by_cases hq2 : q = 2
        · subst q
          simp [partyRun, hs]
        · let r := Turing.MultiTapeTM.Universal.step d x ps.cfg
          let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
          have hih := ih ps'
          have hused := length_out_partyRun_le_used_mono d x k ps'
          have hused' : ps.used + 1 ≤ (partyRun d x k ps').used := by
            simpa [ps'] using hused
          have hrlen : r.2.toList.length ≤ 1 := by
            cases r.2 <;> simp
          simp only [partyRun, hs]
          change (partyRun d x k ps').out.length ≤
            ps.out.length + ((partyRun d x k ps').used - ps.used)
          calc
            (partyRun d x k ps').out.length ≤
                ps'.out.length + ((partyRun d x k ps').used - ps'.used) := hih
            _ = ps.out.length + r.2.toList.length +
                ((partyRun d x k ps').used - (ps.used + 1)) := by simp [ps']
            _ ≤ ps.out.length + 1 +
                ((partyRun d x k ps').used - (ps.used + 1)) := by omega
            _ = ps.out.length + ((partyRun d x k ps').used - ps.used) := by omega

/-- From a resume state, `k ≥ 1` steps of `partyRun` take at least one step. -/
theorem used_partyRun_resumeState_pos (d : PartyDesc) (x : List ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ps : PartyState) (ev : Option Bool) :
    ps.used + 1 ≤
      (partyRun d x k { ps with cfg := { ps.cfg with state := some (resumeState ev) } }).used := by
  cases k with
  | zero => omega
  | succ k =>
      cases ev with
      | none =>
          let r := Turing.MultiTapeTM.Universal.step d x
            { ps.cfg with state := some 5 }
          let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
          have h := length_out_partyRun_le_used_mono d x k ps'
          simpa only [resumeState, partyRun, r, ps'] using h
      | some b =>
          cases b with
          | false =>
              let r := Turing.MultiTapeTM.Universal.step d x
                { ps.cfg with state := some 3 }
              let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
              have h := length_out_partyRun_le_used_mono d x k ps'
              simpa only [resumeState, partyRun, r, ps'] using h
          | true =>
              let r := Turing.MultiTapeTM.Universal.step d x
                { ps.cfg with state := some 4 }
              let ps' : PartyState := ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
              have h := length_out_partyRun_le_used_mono d x k ps'
              simpa only [resumeState, partyRun, r, ps'] using h

/-- If `k` steps of `partyRun` end outside a handoff state, then all `k` steps were taken and the
starting state was not a handoff state either. -/
theorem used_partyRun_of_not_isHandoffState (d : PartyDesc) (x : List ℕ) (k : ℕ)
    (ps : PartyState) (h : isHandoffState (partyRun d x k ps).cfg.state = false) :
    (partyRun d x k ps).used = ps.used + k ∧ isHandoffState ps.cfg.state = false := by
  induction k generalizing ps with
  | zero =>
      constructor
      · simp [partyRun]
      · simpa [partyRun] using h
  | succ k ih =>
      cases hs : ps.cfg.state with
      | none =>
          have hh : isHandoffState ps.cfg.state = true := by
            simp [isHandoffState, hs]
          rw [partyRun_of_handoff d x (k + 1) ps hh] at h
          simp [isHandoffState, hs] at h
      | some q =>
          by_cases hq1 : q = 1
          · subst q
            have hh : isHandoffState ps.cfg.state = true := by
              simp [isHandoffState, hs]
            rw [partyRun_of_handoff d x (k + 1) ps hh] at h
            simp [isHandoffState, hs] at h
          · by_cases hq2 : q = 2
            · subst q
              have hh : isHandoffState ps.cfg.state = true := by
                simp [isHandoffState, hs]
              rw [partyRun_of_handoff d x (k + 1) ps hh] at h
              simp [isHandoffState, hs] at h
            · let r := Turing.MultiTapeTM.Universal.step d x ps.cfg
              let ps' : PartyState :=
                ⟨r.1, ps.out ++ r.2.toList, ps.used + 1⟩
              have hfinal :
                  isHandoffState (partyRun d x k ps').cfg.state = false := by
                simpa [partyRun, hs, hq2, ps'] using h
              have hih := ih ps' hfinal
              constructor
              · calc
                  (partyRun d x (k + 1) ps).used = (partyRun d x k ps').used := by
                    simp [partyRun, hs, ps', r]
                  _ = ps'.used + k := hih.1
                  _ = ps.used + (k + 1) := by
                    simp [ps']; omega
              · simp [isHandoffState, hq1, hq2]

private theorem stepRunAux_mono {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ)
    {f₁ f₂ : ℕ} {sA : σ} {hA : Option (List Bool)} {sB : τ}
    {hB : Option (List Bool)} {turn : Bool} {ev : Option Bool} {tr : List Bool}
    {o : Triple}
    (h : stepRunAux A B f₁ sA hA sB hB turn ev tr = some o) (hf : f₁ ≤ f₂) :
    stepRunAux A B f₂ sA hA sB hB turn ev tr = some o := by
  induction f₁ generalizing f₂ sA hA sB hB turn ev tr with
  | zero => simp [stepRunAux] at h
  | succ f ih =>
    cases f₂ with
    | zero => omega
    | succ g =>
      have hfg : f ≤ g := by omega
      cases hA with
      | some outA =>
        cases hB with
        | some outB => exact h
        | none =>
          cases turn with
          | true => simp [stepRunAux] at h
          | false =>
            cases hstep : B.step sB ev with
            | mk sB' act =>
              cases act with
              | stuck => simp [stepRunAux, hstep] at h
              | halt outB =>
                have hrec :
                    stepRunAux A B f sA (some outA) sB' (some outB) false none tr = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
              | send b =>
                have hrec : stepRunAux A B f sA (some outA) sB' none false none tr = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
      | none =>
        cases hB with
        | some outB =>
          cases turn with
          | false => simp [stepRunAux] at h
          | true =>
            cases hstep : A.step sA ev with
            | mk sA' act =>
              cases act with
              | stuck => simp [stepRunAux, hstep] at h
              | halt outA =>
                have hrec :
                    stepRunAux A B f sA' (some outA) sB (some outB) true none tr = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
              | send b =>
                have hrec : stepRunAux A B f sA' none sB (some outB) true none tr = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
        | none =>
          cases turn with
          | false =>
            cases hstep : B.step sB ev with
            | mk sB' act =>
              cases act with
              | stuck => simp [stepRunAux, hstep] at h
              | halt outB =>
                have hrec : stepRunAux A B f sA none sB' (some outB) true none tr = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
              | send b =>
                have hrec :
                    stepRunAux A B f sA none sB' none true (some b) (tr ++ [b]) = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
          | true =>
            cases hstep : A.step sA ev with
            | mk sA' act =>
              cases act with
              | stuck => simp [stepRunAux, hstep] at h
              | halt outA =>
                have hrec : stepRunAux A B f sA' (some outA) sB none false none tr = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'
              | send b =>
                have hrec :
                    stepRunAux A B f sA' none sB none false (some b) (tr ++ [b]) = some o := by
                  simpa [stepRunAux, hstep] using h
                have hrec' := ih hrec hfg
                simpa [stepRunAux, hstep] using hrec'

/-- `stepRun` is monotone in the fuel: a result obtained with fuel `f₁` is also obtained with any
larger fuel. -/
theorem stepRun_mono {σ τ : Type} {A : PartyStep σ} {B : PartyStep τ} {f₁ f₂ : ℕ} {o : Triple}
    (h : stepRun A B f₁ = some o) (hf : f₁ ≤ f₂) :
    stepRun A B f₂ = some o := by
  exact stepRunAux_mono A B h hf

/-- While the active party stays outside handoff states and within its budget, `k` micro-steps of
the interaction are `k` computing steps of the active party. -/
theorem jointStep_computing_iterate (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t k : ℕ) (c : JointCfg) (hto : c.timedOut = false)
    (hused : (if c.aliceActive then c.alice.used else c.bob.used) + k ≤ t)
    (hnh : ∀ j < k, isHandoffState
      (partyRun (if c.aliceActive then dA else dB) (if c.aliceActive then xA else xB) j
        (if c.aliceActive then c.alice else c.bob)).cfg.state = false) :
    (jointStep dA xA dB xB t)^[k] c =
      if c.aliceActive then
        { c with alice := partyRun dA xA k c.alice }
      else
        { c with bob := partyRun dB xB k c.bob } := by
  revert c hto hused hnh
  induction k with
  | zero =>
      intro c hto hused hnh
      simp [partyRun]
  | succ k ih =>
      intro c hto hused hnh
      have husedK : (if c.aliceActive then c.alice.used else c.bob.used) + k ≤ t := by
        omega
      have hnhK : ∀ j < k, isHandoffState
          (partyRun (if c.aliceActive then dA else dB)
            (if c.aliceActive then xA else xB) j
            (if c.aliceActive then c.alice else c.bob)).cfg.state = false := by
        intro j hj
        exact hnh j (by omega)
      have hnhk := hnh k (by omega)
      have hiter := ih c hto husedK hnhK
      rw [Function.iterate_succ_apply', hiter]
      cases hactive : c.aliceActive with
      | true =>
          have husedActive : c.alice.used + (k + 1) ≤ t := by
            simpa [hactive] using hused
          have hstate : isHandoffState (partyRun dA xA k c.alice).cfg.state = false := by
            simpa [hactive] using hnhk
          rcases used_partyRun_of_not_isHandoffState dA xA k c.alice hstate with
            ⟨hrunUsed, _⟩
          have hlt : (partyRun dA xA k c.alice).used < t := by
            rw [hrunUsed]
            omega
          have hne : (partyRun dA xA k c.alice).used ≠ t := by
            omega
          cases hcfg : (partyRun dA xA k c.alice).cfg.state with
          | none =>
              simp [isHandoffState, hcfg] at hstate
          | some q =>
              have hq1 : q ≠ 1 := by
                intro hq
                subst q
                simp [isHandoffState, hcfg] at hstate
              have hq2 : q ≠ 2 := by
                intro hq
                subst q
                simp [isHandoffState, hcfg] at hstate
              rw [partyRun_add dA xA k 1 c.alice]
              simp [jointStep, hto, hcfg, hne, partyRun]
      | false =>
          have husedActive : c.bob.used + (k + 1) ≤ t := by
            simpa [hactive] using hused
          have hstate : isHandoffState (partyRun dB xB k c.bob).cfg.state = false := by
            simpa [hactive] using hnhk
          rcases used_partyRun_of_not_isHandoffState dB xB k c.bob hstate with
            ⟨hrunUsed, _⟩
          have hlt : (partyRun dB xB k c.bob).used < t := by
            rw [hrunUsed]
            omega
          have hne : (partyRun dB xB k c.bob).used ≠ t := by
            omega
          cases hcfg : (partyRun dB xB k c.bob).cfg.state with
          | none =>
              simp [isHandoffState, hcfg] at hstate
          | some q =>
              have hq1 : q ≠ 1 := by
                intro hq
                subst q
                simp [isHandoffState, hcfg] at hstate
              have hq2 : q ≠ 2 := by
                intro hq
                subst q
                simp [isHandoffState, hcfg] at hstate
              rw [partyRun_add dB xB k 1 c.bob]
              simp [jointStep, hto, hcfg, hne, partyRun]

private lemma jointStep_activation_alice_prefix_used (d : PartyDesc) (x : List ℕ)
    (k : ℕ) (ps : PartyState)
    (hnh : ∀ j < k, isHandoffState (partyRun d x j ps).cfg.state = false) :
    (partyRun d x k ps).used = ps.used + k := by
  induction k generalizing ps with
  | zero => simp [partyRun]
  | succ k ih =>
      have h0 := hnh 0 (by omega)
      have h0' : isHandoffState ps.cfg.state = false := by
        simpa [partyRun] using h0
      cases hs : ps.cfg.state with
      | none => simp [isHandoffState, hs] at h0'
      | some q =>
          have hq1 : q ≠ 1 := by
            intro h
            subst q
            simp [isHandoffState, hs] at h0'
          have hq2 : q ≠ 2 := by
            intro h
            subst q
            simp [isHandoffState, hs] at h0'
          let ps₁ : PartyState :=
            ⟨Turing.MultiTapeTM.Universal.step d x ps.cfg |>.1,
              ps.out ++ (Turing.MultiTapeTM.Universal.step d x ps.cfg).2.toList,
              ps.used + 1⟩
          have htail : ∀ j < k, isHandoffState (partyRun d x j ps₁).cfg.state = false := by
            intro j hj
            have hj' := hnh (j + 1) (by omega)
            simpa [partyRun, hs, hq1, hq2, ps₁] using hj'
          have hi := ih ps₁ htail
          simp [partyRun, hs, ps₁, hi]
          omega

private lemma jointStep_activation_alice_used_progress (d : PartyDesc) (x : List ℕ)
    (k : ℕ) (ps : PartyState) (hk : 0 < k)
    (hnh : isHandoffState ps.cfg.state = false) :
    ps.used < (partyRun d x k ps).used := by
  cases k with
  | zero => omega
  | succ k =>
      cases hs : ps.cfg.state with
      | none => simp [isHandoffState, hs] at hnh
      | some q =>
          have hq1 : q ≠ 1 := by
            intro h
            subst q
            simp [isHandoffState, hs] at hnh
          have hq2 : q ≠ 2 := by
            intro h
            subst q
            simp [isHandoffState, hs] at hnh
          let ps₁ : PartyState :=
            ⟨Turing.MultiTapeTM.Universal.step d x ps.cfg |>.1,
              ps.out ++ (Turing.MultiTapeTM.Universal.step d x ps.cfg).2.toList,
              ps.used + 1⟩
          have hused := (used_partyRun_le d x k ps₁).1
          simp [partyRun, hs, ps₁] at hused ⊢
          omega

/-- One activation of Alice inside the interaction: after `Δ` micro-steps (`Δ` the number of
computing steps of the activation) the interaction reaches Alice's post-activation state, or, if
the activation gets stuck, one more micro-step times the interaction out. -/
theorem jointStep_activation_alice (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) (ps : PartyState) (bob : PartyState) (ev : Option Bool) (tr : List Bool)
  (_hused : ps.used ≤ t) :
    let c₀ : JointCfg :=
      ⟨{ ps with cfg := { ps.cfg with state := some (resumeState ev) } }, bob, true, tr, false⟩
    let (ps', act) := (dA.toPartyStep xA t).step ps ev
    let Δ := ps'.used - ps.used
    match act with
    | .stuck =>
        Δ = t - ps.used ∧ ((jointStep dA xA dB xB t)^[Δ + 1] c₀).timedOut = true
    | .halt out =>
        1 ≤ Δ ∧ ps'.cfg.state = none ∧ ps'.out.map (· != 0) = out ∧
          (jointStep dA xA dB xB t)^[Δ] c₀ = ⟨ps', bob, true, tr, false⟩
    | .send b =>
        1 ≤ Δ ∧ ps'.cfg.state = some (sendState b) ∧
          (jointStep dA xA dB xB t)^[Δ] c₀ = ⟨ps', bob, true, tr, false⟩ := by
  dsimp only [PartyDesc.toPartyStep]
  let p₀ : PartyState :=
    { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
  set p' := partyRun dA xA (t - ps.used)
    { ps with cfg := { ps.cfg with state := some (resumeState ev) } } with hp'
  let R := t - ps.used
  let Δ := p'.used - ps.used
  let c₀ : JointCfg := ⟨p₀, bob, true, tr, false⟩
  have hp₀ : p₀.used = ps.used := by simp [p₀]
  have husedLo : ps.used ≤ p'.used := by
    have h := (used_partyRun_le dA xA R p₀).1
    simpa [p', R, p₀] using h
  have husedHi : p'.used ≤ ps.used + R := by
    have h := (used_partyRun_le dA xA R p₀).2
    simpa [p', R, p₀] using h
  have hΔcalc : p'.used = ps.used + Δ := by
    dsimp [Δ]
    omega
  have hΔle : Δ ≤ R := by omega
  have hbudget : ps.used + Δ ≤ t := by omega
  have hnh : ∀ j < Δ, isHandoffState (partyRun dA xA j p₀).cfg.state = false := by
    intro j hj
    have hjR : j ≤ R := by omega
    have hsplitNat : j + (R - j) = R := Nat.add_sub_of_le hjR
    have hsplit : partyRun dA xA R p₀ =
        partyRun dA xA (R - j) (partyRun dA xA j p₀) := by
      calc
        partyRun dA xA R p₀ = partyRun dA xA (j + (R - j)) p₀ := by rw [hsplitNat]
        _ = partyRun dA xA (R - j) (partyRun dA xA j p₀) := by rw [partyRun_add]
    cases hv : isHandoffState (partyRun dA xA j p₀).cfg.state with
    | false => rfl
    | true =>
        have hfull : p' = partyRun dA xA j p₀ := by
          calc
            p' = partyRun dA xA R p₀ := by simp [p', R, p₀]
            _ = partyRun dA xA (R - j) (partyRun dA xA j p₀) := hsplit
            _ = partyRun dA xA j p₀ := partyRun_of_handoff dA xA (R - j)
              (partyRun dA xA j p₀) hv
        have hle : (partyRun dA xA j p₀).used ≤ ps.used + j := by
          have h := (used_partyRun_le dA xA j p₀).2
          simpa [p₀] using h
        rw [hfull] at hΔcalc
        omega
  have hprefixUsed := jointStep_activation_alice_prefix_used dA xA Δ p₀ hnh
  have hinterUsed : (partyRun dA xA Δ p₀).used = ps.used + Δ := by
    simpa [p₀] using hprefixUsed
  let rem := R - Δ
  have hRsplit : R = Δ + rem := by
    dsimp [rem]
    omega
  have hrunSplit : p' = partyRun dA xA rem (partyRun dA xA Δ p₀) := by
    calc
      p' = partyRun dA xA R p₀ := by simp [p', R, p₀]
      _ = partyRun dA xA (Δ + rem) p₀ := by rw [hRsplit]
      _ = partyRun dA xA rem (partyRun dA xA Δ p₀) := by rw [partyRun_add]
  have hpartyEq : partyRun dA xA Δ p₀ = p' := by
    by_cases hhandoff : isHandoffState (partyRun dA xA Δ p₀).cfg.state = true
    · have h := hrunSplit
      rw [partyRun_of_handoff dA xA rem (partyRun dA xA Δ p₀) hhandoff] at h
      exact h.symm
    · have hnot : isHandoffState (partyRun dA xA Δ p₀).cfg.state = false := by
        cases hstate : isHandoffState (partyRun dA xA Δ p₀).cfg.state <;> simp_all
      by_cases hrem : rem = 0
      · rw [hrem] at hrunSplit
        simpa [partyRun] using hrunSplit.symm
      · have hprog := jointStep_activation_alice_used_progress dA xA rem
          (partyRun dA xA Δ p₀) (Nat.pos_of_ne_zero hrem) hnot
        have heqused : (partyRun dA xA Δ p₀).used = p'.used := by
          rw [hinterUsed, hΔcalc]
        have hlt : (partyRun dA xA Δ p₀).used < p'.used := by
          rw [hrunSplit]
          exact hprog
        omega
  have hiter : (jointStep dA xA dB xB t)^[Δ] c₀ = ⟨p', bob, true, tr, false⟩ := by
    have h := jointStep_computing_iterate dA xA dB xB t Δ c₀ rfl (by
      simpa [c₀, p₀] using hbudget) hnh
    simpa [c₀, hpartyEq] using h
  cases hstate : p'.cfg.state with
  | none =>
      have hRpos : 0 < R := by
        by_contra hn
        have hRzero : R = 0 := by omega
        have hp'zero : p' = p₀ := by simp [p', R, p₀, hRzero, partyRun]
        rw [hp'zero] at hstate
        cases ev with
        | none => simp [p₀, resumeState] at hstate
        | some b => cases b <;> simp [p₀, resumeState] at hstate
      have hstepPos := used_partyRun_resumeState_pos dA xA hRpos ps ev
      have hΔpos : 1 ≤ Δ := by
        have h' : ps.used + 1 ≤ p'.used := by
          simpa [p', R, p₀] using hstepPos
        omega
      simp only [hstate]
      exact ⟨hΔpos, trivial, trivial, hiter⟩
  | some q =>
      by_cases hq1 : q = 1
      · subst q
        have hRpos : 0 < R := by
          by_contra hn
          have hRzero : R = 0 := by omega
          have hp'zero : p' = p₀ := by simp [p', R, p₀, hRzero, partyRun]
          rw [hp'zero] at hstate
          cases ev with
          | none => simp [p₀, resumeState] at hstate
          | some b => cases b <;> simp [p₀, resumeState] at hstate
        have hstepPos := used_partyRun_resumeState_pos dA xA hRpos ps ev
        have hΔpos : 1 ≤ Δ := by
          have h' : ps.used + 1 ≤ p'.used := by
            simpa [p', R, p₀] using hstepPos
          omega
        simp only [hstate, sendState]
        exact ⟨(by simpa [Δ] using hΔpos), (by simpa [Δ, c₀, p₀] using hiter)⟩
      · by_cases hq2 : q = 2
        · subst q
          have hRpos : 0 < R := by
            by_contra hn
            have hRzero : R = 0 := by omega
            have hp'zero : p' = p₀ := by simp [p', R, p₀, hRzero, partyRun]
            rw [hp'zero] at hstate
            cases ev with
            | none => simp [p₀, resumeState] at hstate
            | some b => cases b <;> simp [p₀, resumeState] at hstate
          have hstepPos := used_partyRun_resumeState_pos dA xA hRpos ps ev
          have hΔpos : 1 ≤ Δ := by
            have h' : ps.used + 1 ≤ p'.used := by
              simpa [p', R, p₀] using hstepPos
            omega
          simp only [hstate, sendState]
          exact ⟨(by simpa [Δ] using hΔpos), (by simpa [Δ, c₀, p₀] using hiter)⟩
        · have hnot : isHandoffState (some q) = false := by
            simp [isHandoffState, hq1, hq2]
          have hrunUsed :=
            (used_partyRun_of_not_isHandoffState dA xA R p₀
              (by simpa [p', R, p₀, hstate] using hnot)).1
          have hΔeq : Δ = R := by
            have h' : p'.used = ps.used + R := by simpa [p', R, p₀] using hrunUsed
            omega
          have hpt : p'.used = t := by
            dsimp [R] at hΔeq ⊢
            omega
          have htimeout : (jointStep dA xA dB xB t ⟨p', bob, true, tr, false⟩).timedOut = true := by
            simp [jointStep, hstate, hpt]
          simp only
          refine ⟨hΔeq, ?_⟩
          rw [Nat.add_one, Function.iterate_succ_apply', hiter]
          exact htimeout

private lemma jointStep_activation_bob_used_succ (d : PartyDesc) (x : List ℕ)
    (k : ℕ) (ps : PartyState) (h : isHandoffState ps.cfg.state = false) :
    ps.used + 1 ≤ (partyRun d x (k + 1) ps).used := by
  cases hs : ps.cfg.state with
  | none => simp [isHandoffState, hs] at h
  | some n =>
    by_cases hn1 : n = 1
    · subst n
      simp [isHandoffState, hs] at h
    · by_cases hn2 : n = 2
      · subst n
        simp [isHandoffState, hs] at h
      · have hbase := (used_partyRun_le d x k
          ⟨(Turing.MultiTapeTM.Universal.step d x ps.cfg).1,
            ps.out ++ (Turing.MultiTapeTM.Universal.step d x ps.cfg).2.toList,
            ps.used + 1⟩).1
        simpa only [partyRun, hs, hn1, hn2] using hbase

/-- The first `Δ` steps of Bob's solo activation are exactly the steps the joint run performs
before Bob reaches its first handoff state. -/
private lemma jointStep_activation_bob_prefix (d : PartyDesc) (x : List ℕ)
    (t : ℕ) (ps : PartyState) (ev : Option Bool) (_hused : ps.used ≤ t) :
    let p₀ := { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
    let m := t - ps.used
    let q := partyRun d x m p₀
    let Δ := q.used - ps.used
    (∀ j < Δ, isHandoffState (partyRun d x j p₀).cfg.state = false) ∧
      partyRun d x Δ p₀ = q := by
  let p₀ : PartyState := { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
  let m := t - ps.used
  let q := partyRun d x m p₀
  let Δ := q.used - ps.used
  have hp₀ : p₀.used = ps.used := rfl
  have hqlo : ps.used ≤ q.used := by
    dsimp [q]
    exact (used_partyRun_le d x m p₀).1
  have hqhi : q.used ≤ ps.used + m := by
    dsimp [q]
    simpa [hp₀] using (used_partyRun_le d x m p₀).2
  have hΔle : Δ ≤ m := by
    dsimp [Δ]
    omega
  have hqΔ : q.used = ps.used + Δ := by
    dsimp [Δ]
    omega
  have hnh : ∀ j < Δ, isHandoffState (partyRun d x j p₀).cfg.state = false := by
    intro j hj
    by_contra hnot
    have hhandoff : isHandoffState (partyRun d x j p₀).cfg.state = true := by
      cases hh : isHandoffState (partyRun d x j p₀).cfg.state <;> simp_all
    have hsplit : j + (m - j) = m := by omega
    have hrun : q = partyRun d x (m - j) (partyRun d x j p₀) := by
      dsimp [q]
      have hrun' := partyRun_add d x j (m - j) p₀
      conv_lhs at hrun' => rw [hsplit]
      exact hrun'
    have hfix := partyRun_of_handoff d x (m - j) (partyRun d x j p₀) hhandoff
    rw [hfix] at hrun
    have husedj := (used_partyRun_le d x j p₀).2
    have hqeq : q.used = (partyRun d x j p₀).used := congrArg PartyState.used hrun
    omega
  constructor
  · exact hnh
  · by_cases hΔ0 : Δ = 0
    · have hmzero : m = 0 := by
        by_contra hm
        have hmpos : 1 ≤ m := by omega
        have hresume : isHandoffState p₀.cfg.state = false := by
          cases ev with
          | none => simp [p₀, isHandoffState, resumeState]
          | some b => cases b <;> simp [p₀, isHandoffState, resumeState]
        have hinc := jointStep_activation_bob_used_succ d x (m - 1) p₀ hresume
        have hmrepr : m - 1 + 1 = m := by omega
        rw [hmrepr] at hinc
        change ps.used + 1 ≤ q.used at hinc
        omega
      have hΔexp : q.used - ps.used = 0 := by
        dsimp [Δ] at hΔ0
        exact hΔ0
      change partyRun d x (q.used - ps.used) p₀ = q
      rw [hΔexp]
      change partyRun d x 0 p₀ = partyRun d x m p₀
      rw [hmzero]
    · have hΔpos : 1 ≤ Δ := by omega
      have hprev : Δ - 1 < Δ := by omega
      have hprevNH : isHandoffState (partyRun d x (Δ - 1) p₀).cfg.state = false := hnh (Δ - 1) hprev
      have hprevUsed := used_partyRun_of_not_isHandoffState d x (Δ - 1) p₀ hprevNH
      have hΔsplit : Δ - 1 + 1 = Δ := by omega
      have hstep : partyRun d x Δ p₀ = partyRun d x 1 (partyRun d x (Δ - 1) p₀) := by
        calc
          partyRun d x Δ p₀ = partyRun d x ((Δ - 1) + 1) p₀ := by rw [hΔsplit]
          _ = partyRun d x 1 (partyRun d x (Δ - 1) p₀) := partyRun_add d x (Δ - 1) 1 p₀
      have hprevUsed' : (partyRun d x (Δ - 1) p₀).used = ps.used + (Δ - 1) := by
        simpa [hp₀] using hprevUsed.1
      have hprefixUsed : (partyRun d x Δ p₀).used = ps.used + Δ := by
        rw [hstep]
        cases hs : (partyRun d x (Δ - 1) p₀).cfg.state with
        | none => simp [isHandoffState, hs] at hprevNH
        | some n =>
          have hn1 : n ≠ 1 := by
            intro hn
            subst n
            simp [isHandoffState, hs] at hprevNH
          have hn2 : n ≠ 2 := by
            intro hn
            subst n
            simp [isHandoffState, hs] at hprevNH
          have hstepUsed :
              (partyRun d x 1 (partyRun d x (Δ - 1) p₀)).used =
                (partyRun d x (Δ - 1) p₀).used + 1 := by
            simp [partyRun, hs]
          rw [hstepUsed, hprevUsed']
          omega
      have hrem : Δ + (m - Δ) = m := Nat.add_sub_of_le hΔle
      have htail : q = partyRun d x (m - Δ) (partyRun d x Δ p₀) := by
        dsimp [q]
        have htail' := partyRun_add d x Δ (m - Δ) p₀
        rw [hrem] at htail'
        exact htail'
      by_cases hrem0 : m - Δ = 0
      · have hzero : partyRun d x (m - Δ) (partyRun d x Δ p₀) = partyRun d x Δ p₀ := by
          rw [hrem0]
          rfl
        exact (htail.trans hzero).symm
      · have htailUsed : q.used = (partyRun d x (m - Δ) (partyRun d x Δ p₀)).used :=
          congrArg PartyState.used htail
        have hprefixUsed' : (partyRun d x Δ p₀).used = q.used := by
          rw [hprefixUsed, hqΔ]
        have hsame :
            (partyRun d x (m - Δ) (partyRun d x Δ p₀)).used =
              (partyRun d x Δ p₀).used := by omega
        have hhandoff : isHandoffState (partyRun d x Δ p₀).cfg.state = true := by
          cases hs : isHandoffState (partyRun d x Δ p₀).cfg.state with
          | true => rfl
          | false =>
            have hinc := jointStep_activation_bob_used_succ d x (m - Δ - 1)
              (partyRun d x Δ p₀) hs
            have hremrepr : m - Δ - 1 + 1 = m - Δ := by omega
            rw [hremrepr] at hinc
            change (partyRun d x Δ p₀).used + 1 ≤
              (partyRun d x (m - Δ) (partyRun d x Δ p₀)).used at hinc
            omega
        have hfix := partyRun_of_handoff d x (m - Δ) (partyRun d x Δ p₀) hhandoff
        exact (htail.trans hfix).symm

/-- One activation of Bob inside the interaction (the mirror image of
`jointStep_activation_alice`). -/
theorem jointStep_activation_bob (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) (alice : PartyState) (ps : PartyState) (ev : Option Bool) (tr : List Bool)
    (hused : ps.used ≤ t) :
    let c₀ : JointCfg :=
      ⟨alice, { ps with cfg := { ps.cfg with state := some (resumeState ev) } }, false, tr, false⟩
    let (ps', act) := (dB.toPartyStep xB t).step ps ev
    let Δ := ps'.used - ps.used
    match act with
    | .stuck =>
        Δ = t - ps.used ∧ ((jointStep dA xA dB xB t)^[Δ + 1] c₀).timedOut = true
    | .halt out =>
        1 ≤ Δ ∧ ps'.cfg.state = none ∧ ps'.out.map (· != 0) = out ∧
          (jointStep dA xA dB xB t)^[Δ] c₀ = ⟨alice, ps', false, tr, false⟩
    | .send b =>
        1 ≤ Δ ∧ ps'.cfg.state = some (sendState b) ∧
          (jointStep dA xA dB xB t)^[Δ] c₀ = ⟨alice, ps', false, tr, false⟩ := by
  let p₀ : PartyState := { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
  let m := t - ps.used
  let ps' := partyRun dB xB m p₀
  let Δ := ps'.used - ps.used
  have hp₀ : p₀.used = ps.used := rfl
  have hused' : ps.used ≤ ps'.used ∧ ps'.used ≤ t := by
    have h := used_partyRun_le dB xB m p₀
    constructor
    · simpa [ps', hp₀] using h.1
    · have hupper : ps'.used ≤ ps.used + m := by
        simpa [ps', hp₀] using h.2
      have hm : m = t - ps.used := rfl
      rw [hm] at hupper
      omega
  have hΔle : Δ ≤ m := by
    change ps'.used - ps.used ≤ m
    omega
  have hΔeq : ps'.used = ps.used + Δ := by
    change ps'.used = ps.used + (ps'.used - ps.used)
    omega
  have hprefix := jointStep_activation_bob_prefix dB xB t ps ev hused
  have hprefixRun : partyRun dB xB Δ p₀ = ps' := by
    simpa only [ps', m] using hprefix.2
  have hprefixNH : ∀ j < Δ, isHandoffState (partyRun dB xB j p₀).cfg.state = false := by
    simpa only [ps', m] using hprefix.1
  have hbudget : p₀.used + Δ ≤ t := by
    rw [hp₀]
    omega
  have hrun : (jointStep dA xA dB xB t)^[Δ] ⟨alice, p₀, false, tr, false⟩ =
      ⟨alice, ps', false, tr, false⟩ := by
    have h := jointStep_computing_iterate dA xA dB xB t Δ
      ⟨alice, p₀, false, tr, false⟩ (by rfl) hbudget hprefixNH
    simpa [hprefixRun] using h
  have hstep : (dB.toPartyStep xB t).step ps ev =
      (ps', match ps'.cfg.state with
        | none => PartyAct.halt (ps'.out.map (· != 0))
        | some 1 => PartyAct.send false
        | some 2 => PartyAct.send true
        | some _ => PartyAct.stuck) := by
    cases hs : ps'.cfg.state with
    | none => simp [PartyDesc.toPartyStep, ps', m, p₀, hs]
    | some n =>
      by_cases hn1 : n = 1
      · subst n
        simp [PartyDesc.toPartyStep, ps', m, p₀, hs]
      · by_cases hn2 : n = 2
        · subst n
          simp [PartyDesc.toPartyStep, ps', m, p₀, hs]
        · simp [PartyDesc.toPartyStep, ps', m, p₀, hs]
  rw [hstep]
  cases hs : ps'.cfg.state with
  | none =>
    simp only [hs]
    have hΔpos : 1 ≤ Δ := by
      have hmpos : 1 ≤ m := by
        by_contra hm
        have hmzero : m = 0 := by omega
        have hresume : ps'.cfg.state = some (resumeState ev) := by
          change t - ps.used = 0 at hmzero
          change (partyRun dB xB (t - ps.used) p₀).cfg.state = some (resumeState ev)
          rw [hmzero]
          rfl
        rw [hs] at hresume
        cases ev with
        | none => simp [resumeState] at hresume
        | some b => cases b <;> simp [resumeState] at hresume
      have hresume : isHandoffState p₀.cfg.state = false := by
        cases ev with
        | none => simp [p₀, isHandoffState, resumeState]
        | some b => cases b <;> simp [p₀, isHandoffState, resumeState]
      have hpos := used_partyRun_resumeState_pos dB xB hmpos ps ev
      have hpos' : ps.used + 1 ≤ ps'.used := by simpa only [ps', m] using hpos
      omega
    exact ⟨hΔpos, by simp, by simp, hrun⟩
  | some n =>
    by_cases hn1 : n = 1
    · subst n
      simp only [hs]
      have hΔpos : 1 ≤ Δ := by
        have hmpos : 1 ≤ m := by
          by_contra hm
          have hmzero : m = 0 := by omega
          have hresume : ps'.cfg.state = some (resumeState ev) := by
            change t - ps.used = 0 at hmzero
            change (partyRun dB xB (t - ps.used) p₀).cfg.state = some (resumeState ev)
            rw [hmzero]
            rfl
          rw [hs] at hresume
          cases ev with
          | none => simp [resumeState] at hresume
          | some b => cases b <;> simp [resumeState] at hresume
        have hpos := used_partyRun_resumeState_pos dB xB hmpos ps ev
        have hpos' : ps.used + 1 ≤ ps'.used := by simpa only [ps', m] using hpos
        omega
      exact ⟨hΔpos, by simp [sendState], hrun⟩
    · by_cases hn2 : n = 2
      · subst n
        simp only [hs]
        have hΔpos : 1 ≤ Δ := by
          have hmpos : 1 ≤ m := by
            by_contra hm
            have hmzero : m = 0 := by omega
            have hresume : ps'.cfg.state = some (resumeState ev) := by
              change t - ps.used = 0 at hmzero
              change (partyRun dB xB (t - ps.used) p₀).cfg.state = some (resumeState ev)
              rw [hmzero]
              rfl
            rw [hs] at hresume
            cases ev with
            | none => simp [resumeState] at hresume
            | some b => cases b <;> simp [resumeState] at hresume
          have hpos := used_partyRun_resumeState_pos dB xB hmpos ps ev
          have hpos' : ps.used + 1 ≤ ps'.used := by simpa only [ps', m] using hpos
          omega
        exact ⟨hΔpos, by simp [sendState], hrun⟩
      · simp only
        have hnon : isHandoffState ps'.cfg.state = false := by
          simp [isHandoffState, hs, hn1, hn2]
        have husedEnd : ps'.used = ps.used + m := by
          simpa [ps', hp₀] using
            (used_partyRun_of_not_isHandoffState dB xB m p₀ hnon).1
        have hΔeq : Δ = t - ps.used := by
          change ps'.used - ps.used = t - ps.used
          rw [husedEnd]
          dsimp [m]
          omega
        have hpsused : ps'.used = t := by
          rw [husedEnd]
          dsimp [m]
          omega
        have htimeout :
            ((jointStep dA xA dB xB t)^[Δ + 1] ⟨alice, p₀, false, tr, false⟩).timedOut = true := by
          rw [Function.iterate_succ_apply', hrun]
          simp [jointStep, hs, hpsused]
        exact ⟨hΔeq, htimeout⟩

/-- Read-off of the result of a joint configuration. -/
private def jointRunFor_eq_stepRun_ro (c : JointCfg) : Option Triple :=
  if !c.timedOut ∧ c.alice.cfg.state.isNone ∧ c.bob.cfg.state.isNone then
    some (c.transcript, c.alice.out.map (· != 0), c.bob.out.map (· != 0))
  else none

/-- The post-activation party state of `toPartyStep` is the `partyRun` of the resumed state. -/
private theorem jointRunFor_eq_stepRun_step_fst (d : PartyDesc) (x : List ℕ) (t : ℕ)
    (ps : PartyState) (ev : Option Bool) :
    ((d.toPartyStep x t).step ps ev).1 =
      partyRun d x (t - ps.used)
        { ps with cfg := { ps.cfg with state := some (resumeState ev) } } := by
  simp only [PartyDesc.toPartyStep]
  split <;> rfl

/-- An activation keeps the used steps within the budget. -/
private theorem jointRunFor_eq_stepRun_used_le (d : PartyDesc) (x : List ℕ) (t : ℕ)
    (ps : PartyState) (ev : Option Bool) (h : ps.used ≤ t) :
    ((d.toPartyStep x t).step ps ev).1.used ≤ t := by
  rw [jointRunFor_eq_stepRun_step_fst]
  refine le_trans (used_partyRun_le d x (t - ps.used) _).2 ?_
  change ps.used + (t - ps.used) ≤ t
  omega

/-- A timed-out configuration reads off as `none`. -/
private theorem jointRunFor_eq_stepRun_ro_of_timedOut (c : JointCfg) (h : c.timedOut = true) :
    jointRunFor_eq_stepRun_ro c = none := by
  simp [jointRunFor_eq_stepRun_ro, h]

/-- A party state equals itself with its own state field re-set. -/
private theorem jointRunFor_eq_stepRun_eta (p : PartyState) (s : Option ℕ)
    (h : p.cfg.state = s) :
    p = { p with cfg := { p.cfg with state := s } } := by
  obtain ⟨⟨st, ip, wt⟩, out, used⟩ := p
  simp only at h
  subst h
  rfl

private def jointRunFor_eq_stepRun_aliceStmt (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc)
    (xB : List ℕ) (t : ℕ) (fuel : ℕ) : Prop :=
  ∀ (sA sB : PartyState) (hB : Option (List Bool)) (bob : PartyState) (ev : Option Bool)
    (tr : List Bool), sA.used ≤ t → sB.used ≤ t →
    (∀ o, hB = some o → bob = sB ∧ sB.cfg.state = none ∧ sB.out.map (· != 0) = o) →
    (hB = none → ∃ st, st ≠ none ∧ bob = { sB with cfg := { sB.cfg with state := st } }) →
    (2 * t + 1) - (sA.used + sB.used) ≤ fuel →
    ∃ K, ((jointStep dA xA dB xB t)^[K]
        ⟨{ sA with cfg := { sA.cfg with state := some (resumeState ev) } }, bob, true, tr,
          false⟩).Final ∧
      jointRunFor_eq_stepRun_ro ((jointStep dA xA dB xB t)^[K]
        ⟨{ sA with cfg := { sA.cfg with state := some (resumeState ev) } }, bob, true, tr,
          false⟩) =
        stepRunAux (dA.toPartyStep xA t) (dB.toPartyStep xB t) fuel sA none sB hB true ev tr

private def jointRunFor_eq_stepRun_bobStmt (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc)
    (xB : List ℕ) (t : ℕ) (fuel : ℕ) : Prop :=
  ∀ (sA sB : PartyState) (hA : Option (List Bool)) (alice : PartyState) (ev : Option Bool)
    (tr : List Bool), sA.used ≤ t → sB.used ≤ t →
    (∀ o, hA = some o → alice = sA ∧ sA.cfg.state = none ∧ sA.out.map (· != 0) = o) →
    (hA = none → ∃ st, st ≠ none ∧ alice = { sA with cfg := { sA.cfg with state := st } }) →
    (2 * t + 1) - (sA.used + sB.used) ≤ fuel →
    ∃ K, ((jointStep dA xA dB xB t)^[K]
        ⟨alice, { sB with cfg := { sB.cfg with state := some (resumeState ev) } }, false, tr,
          false⟩).Final ∧
      jointRunFor_eq_stepRun_ro ((jointStep dA xA dB xB t)^[K]
        ⟨alice, { sB with cfg := { sB.cfg with state := some (resumeState ev) } }, false, tr,
          false⟩) =
        stepRunAux (dA.toPartyStep xA t) (dB.toPartyStep xB t) fuel sA hA sB none false ev tr

private theorem jointRunFor_eq_stepRun_sim (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc)
    (xB : List ℕ) (t : ℕ) (fuel : ℕ) :
    jointRunFor_eq_stepRun_aliceStmt dA xA dB xB t fuel ∧
      jointRunFor_eq_stepRun_bobStmt dA xA dB xB t fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro sA sB hB bob ev tr h1 h2 _ _ hf
      omega
    · intro sA sB hA alice ev tr h1 h2 _ _ hf
      omega
  | succ f ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨?_, ?_⟩
    · intro sA sB hB bob ev tr hsA hsB hbob hbobn hfuel
      have hact := jointStep_activation_alice dA xA dB xB t sA bob ev tr hsA
      have hul := jointRunFor_eq_stepRun_used_le dA xA t sA ev hsA
      rcases hstep : (dA.toPartyStep xA t).step sA ev with ⟨sA', act⟩
      rw [hstep] at hact hul
      simp only at hact hul
      cases act with
      | stuck =>
          obtain ⟨_, hto⟩ := hact
          refine ⟨sA'.used - sA.used + 1, Or.inl hto, ?_⟩
          have h0 : stepRunAux (dA.toPartyStep xA t) (dB.toPartyStep xB t) (f + 1) sA none sB hB
              true ev tr = none := by
            simp [stepRunAux, hstep]
          rw [h0]
          exact jointRunFor_eq_stepRun_ro_of_timedOut _ hto
      | halt out =>
          obtain ⟨h1, hst, hout, hiter⟩ := hact
          have hused'' : sA.used + 1 ≤ sA'.used := by omega
          cases hB with
          | some outB =>
              obtain ⟨hb1, hb2, hb3⟩ := hbob outB rfl
              subst hb1
              obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
              refine ⟨sA'.used - sA.used, ?_, ?_⟩
              · rw [hiter]
                exact Or.inr ⟨hst, hb2⟩
              · rw [hiter]
                simp [stepRunAux, hstep, jointRunFor_eq_stepRun_ro, hst, hb2, hout, hb3]
          | none =>
              obtain ⟨st, hst0, hbobeq⟩ := hbobn rfl
              have hst1 : st.isNone = false := by cases st <;> simp_all
              have hJ : jointStep dA xA dB xB t ⟨sA', bob, true, tr, false⟩ =
                  ⟨sA', { sB with cfg := { sB.cfg with state := some (resumeState none) } },
                    false, tr, false⟩ := by
                subst hbobeq
                simp [jointStep, hst, hst1]
              obtain ⟨K', hF, hr⟩ := ihB sA' sB (some out) sA' none tr hul hsB
                (fun o ho => by cases ho; exact ⟨rfl, hst, hout⟩) (fun h => by cases h)
                (by omega)
              have key : (jointStep dA xA dB xB t)^[K' + (sA'.used - sA.used + 1)]
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState ev) } }, bob, true,
                    tr, false⟩ =
                  (jointStep dA xA dB xB t)^[K']
                  ⟨sA', { sB with cfg := { sB.cfg with state := some (resumeState none) } },
                    false, tr, false⟩ := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply', hiter, hJ]
              refine ⟨K' + (sA'.used - sA.used + 1), ?_, ?_⟩
              · rw [key]; exact hF
              · rw [key, hr]
                simp [stepRunAux, hstep]
      | send b =>
          obtain ⟨h1, hst, hiter⟩ := hact
          have hused'' : sA.used + 1 ≤ sA'.used := by omega
          cases hB with
          | some outB =>
              obtain ⟨hb1, hb2, hb3⟩ := hbob outB rfl
              subst hb1
              have hJ : jointStep dA xA dB xB t ⟨sA', bob, true, tr, false⟩ =
                  ⟨{ sA' with cfg := { sA'.cfg with state := some (resumeState none) } }, bob,
                    true, tr, false⟩ := by
                cases b <;> simp [jointStep, hst, sendState, hb2]
              obtain ⟨K', hF, hr⟩ := ihA sA' bob (some outB) bob none tr hul hsB hbob
                (fun h => by cases h) (by omega)
              have key : (jointStep dA xA dB xB t)^[K' + (sA'.used - sA.used + 1)]
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState ev) } }, bob, true,
                    tr, false⟩ =
                  (jointStep dA xA dB xB t)^[K']
                  ⟨{ sA' with cfg := { sA'.cfg with state := some (resumeState none) } }, bob,
                    true, tr, false⟩ := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply', hiter, hJ]
              refine ⟨K' + (sA'.used - sA.used + 1), ?_, ?_⟩
              · rw [key]; exact hF
              · rw [key, hr]
                simp [stepRunAux, hstep]
          | none =>
              obtain ⟨st, hst0, hbobeq⟩ := hbobn rfl
              have hst1 : st.isNone = false := by cases st <;> simp_all
              have hJ : jointStep dA xA dB xB t ⟨sA', bob, true, tr, false⟩ =
                  ⟨sA', { sB with cfg := { sB.cfg with state := some (resumeState (some b)) } },
                    false, tr ++ [b], false⟩ := by
                subst hbobeq
                cases b <;> simp [jointStep, hst, sendState, hst1]
              obtain ⟨K', hF, hr⟩ := ihB sA' sB none sA' (some b) (tr ++ [b]) hul hsB
                (fun o ho => by cases ho)
                (fun _ => ⟨some (sendState b), by simp,
                  jointRunFor_eq_stepRun_eta sA' _ hst⟩)
                (by omega)
              have key : (jointStep dA xA dB xB t)^[K' + (sA'.used - sA.used + 1)]
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState ev) } }, bob, true,
                    tr, false⟩ =
                  (jointStep dA xA dB xB t)^[K']
                  ⟨sA', { sB with cfg := { sB.cfg with state := some (resumeState (some b)) } },
                    false, tr ++ [b], false⟩ := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply', hiter, hJ]
              refine ⟨K' + (sA'.used - sA.used + 1), ?_, ?_⟩
              · rw [key]; exact hF
              · rw [key, hr]
                simp [stepRunAux, hstep]
    · intro sA sB hA alice ev tr hsA hsB halice haliceN hfuel
      have hact := jointStep_activation_bob dA xA dB xB t alice sB ev tr hsB
      have hul := jointRunFor_eq_stepRun_used_le dB xB t sB ev hsB
      rcases hstep : (dB.toPartyStep xB t).step sB ev with ⟨sB', act⟩
      rw [hstep] at hact hul
      simp only at hact hul
      cases act with
      | stuck =>
          obtain ⟨_, hto⟩ := hact
          refine ⟨sB'.used - sB.used + 1, Or.inl hto, ?_⟩
          have h0 : stepRunAux (dA.toPartyStep xA t) (dB.toPartyStep xB t) (f + 1) sA hA sB none
              false ev tr = none := by
            simp [stepRunAux, hstep]
          rw [h0]
          exact jointRunFor_eq_stepRun_ro_of_timedOut _ hto
      | halt out =>
          obtain ⟨h1, hst, hout, hiter⟩ := hact
          have hused'' : sB.used + 1 ≤ sB'.used := by omega
          cases hA with
          | some outA =>
              obtain ⟨hb1, hb2, hb3⟩ := halice outA rfl
              subst hb1
              obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
              refine ⟨sB'.used - sB.used, ?_, ?_⟩
              · rw [hiter]
                exact Or.inr ⟨hb2, hst⟩
              · rw [hiter]
                simp [stepRunAux, hstep, jointRunFor_eq_stepRun_ro, hst, hb2, hout, hb3]
          | none =>
              obtain ⟨st, hst0, haliceeq⟩ := haliceN rfl
              have hst1 : st.isNone = false := by cases st <;> simp_all
              have hJ : jointStep dA xA dB xB t ⟨alice, sB', false, tr, false⟩ =
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState none) } }, sB',
                    true, tr, false⟩ := by
                subst haliceeq
                simp [jointStep, hst, hst1]
              obtain ⟨K', hF, hr⟩ := ihA sA sB' (some out) sB' none tr hsA hul
                (fun o ho => by cases ho; exact ⟨rfl, hst, hout⟩) (fun h => by cases h)
                (by omega)
              have key : (jointStep dA xA dB xB t)^[K' + (sB'.used - sB.used + 1)]
                  ⟨alice, { sB with cfg := { sB.cfg with state := some (resumeState ev) } },
                    false, tr, false⟩ =
                  (jointStep dA xA dB xB t)^[K']
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState none) } }, sB',
                    true, tr, false⟩ := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply', hiter, hJ]
              refine ⟨K' + (sB'.used - sB.used + 1), ?_, ?_⟩
              · rw [key]; exact hF
              · rw [key, hr]
                simp [stepRunAux, hstep]
      | send b =>
          obtain ⟨h1, hst, hiter⟩ := hact
          have hused'' : sB.used + 1 ≤ sB'.used := by omega
          cases hA with
          | some outA =>
              obtain ⟨hb1, hb2, hb3⟩ := halice outA rfl
              subst hb1
              have hJ : jointStep dA xA dB xB t ⟨alice, sB', false, tr, false⟩ =
                  ⟨alice, { sB' with cfg := { sB'.cfg with state := some (resumeState none) } },
                    false, tr, false⟩ := by
                cases b <;> simp [jointStep, hst, sendState, hb2]
              obtain ⟨K', hF, hr⟩ := ihB alice sB' (some outA) alice none tr hsA hul halice
                (fun h => by cases h) (by omega)
              have key : (jointStep dA xA dB xB t)^[K' + (sB'.used - sB.used + 1)]
                  ⟨alice, { sB with cfg := { sB.cfg with state := some (resumeState ev) } },
                    false, tr, false⟩ =
                  (jointStep dA xA dB xB t)^[K']
                  ⟨alice, { sB' with cfg := { sB'.cfg with state := some (resumeState none) } },
                    false, tr, false⟩ := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply', hiter, hJ]
              refine ⟨K' + (sB'.used - sB.used + 1), ?_, ?_⟩
              · rw [key]; exact hF
              · rw [key, hr]
                simp [stepRunAux, hstep]
          | none =>
              obtain ⟨st, hst0, haliceeq⟩ := haliceN rfl
              have hst1 : st.isNone = false := by cases st <;> simp_all
              have hJ : jointStep dA xA dB xB t ⟨alice, sB', false, tr, false⟩ =
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState (some b)) } }, sB',
                    true, tr ++ [b], false⟩ := by
                subst haliceeq
                cases b <;> simp [jointStep, hst, sendState, hst1]
              obtain ⟨K', hF, hr⟩ := ihA sA sB' none sB' (some b) (tr ++ [b]) hsA hul
                (fun o ho => by cases ho)
                (fun _ => ⟨some (sendState b), by simp,
                  jointRunFor_eq_stepRun_eta sB' _ hst⟩)
                (by omega)
              have key : (jointStep dA xA dB xB t)^[K' + (sB'.used - sB.used + 1)]
                  ⟨alice, { sB with cfg := { sB.cfg with state := some (resumeState ev) } },
                    false, tr, false⟩ =
                  (jointStep dA xA dB xB t)^[K']
                  ⟨{ sA with cfg := { sA.cfg with state := some (resumeState (some b)) } }, sB',
                    true, tr ++ [b], false⟩ := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply', hiter, hJ]
              refine ⟨K' + (sB'.used - sB.used + 1), ?_, ?_⟩
              · rw [key]; exact hF
              · rw [key, hr]
                simp [stepRunAux, hstep]

/-- The clocked interaction of two descriptions with budget `t` is the run of their activation
parties with fuel `4 t + 4`. -/
theorem jointRunFor_eq_stepRun (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) :
    jointRunFor dA xA dB xB t =
      stepRun (dA.toPartyStep xA t) (dB.toPartyStep xB t) (4 * t + 4) := by
  obtain ⟨hA, -⟩ := jointRunFor_eq_stepRun_sim dA xA dB xB t (4 * t + 4)
  obtain ⟨K, hF, hr⟩ := hA (dA.toPartyStep xA t).init (dB.toPartyStep xB t).init none
    { (dB.toPartyStep xB t).init with
      cfg := { (dB.toPartyStep xB t).init.cfg with state := some (sendState false) } }
    none [] (by simp [PartyDesc.toPartyStep]) (by simp [PartyDesc.toPartyStep])
    (fun o h => by cases h) (fun _ => ⟨some (sendState false), by simp, rfl⟩)
    (by simp [PartyDesc.toPartyStep]; omega)
  have hc : (⟨{ (dA.toPartyStep xA t).init with
        cfg := { (dA.toPartyStep xA t).init.cfg with state := some (resumeState none) } },
      { (dB.toPartyStep xB t).init with
        cfg := { (dB.toPartyStep xB t).init.cfg with state := some (sendState false) } },
      true, [], false⟩ : JointCfg) = jointInit dA dB := rfl
  rw [hc] at hF hr
  have hM : (jointStep dA xA dB xB t)^[4 * t + 4] (jointInit dA dB) =
      (jointStep dA xA dB xB t)^[K] (jointInit dA dB) := by
    have h3 : (jointStep dA xA dB xB t)^[max K (4 * t + 4)] (jointInit dA dB) =
        (jointStep dA xA dB xB t)^[K] (jointInit dA dB) := by
      obtain ⟨m, hm⟩ : ∃ m, max K (4 * t + 4) = m + K := ⟨max K (4 * t + 4) - K, by omega⟩
      rw [hm, Function.iterate_add_apply]
      exact Function.iterate_fixed (jointStep_of_final hF) m
    rw [← h3, jointStep_iterate_final_of_le dA xA dB xB t (4 * t + 4) (by omega),
      jointStep_iterate_final_of_le dA xA dB xB t (max K (4 * t + 4)) (by omega)]
  have hj : jointRunFor dA xA dB xB t = jointRunFor_eq_stepRun_ro
      ((jointStep dA xA dB xB t)^[4 * t + 4] (jointInit dA dB)) := rfl
  rw [hj, hM, hr]
  rfl

/-- The party that behaves as `A` until its first halt with output `out`, and from then on
answers every activation by halting again with `out`. -/
def PartyStep.absorbHalt {σ : Type} (A : PartyStep σ) : PartyStep (σ ⊕ List Bool) where
  init := .inl A.init
  step s ev := match s with
    | .inr out => (.inr out, .halt out)
    | .inl s₀ =>
        let (s₁, act) := A.step s₀ ev
        match act with
        | .halt out => (.inr out, .halt out)
        | _ => (.inl s₁, act)

private lemma stepRun_absorbHalt_step_inl {σ : Type} (A : PartyStep σ) (s : σ)
    (ev : Option Bool) :
    A.absorbHalt.step (Sum.inl s) ev =
      let (s', act) := A.step s ev
      match act with
      | .halt out => (Sum.inr out, .halt out)
      | _ => (Sum.inl s', act) := by
  rfl

private theorem stepRunAux_absorbHalt {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ)
    (fuel : ℕ) (sA : σ) (hA : Option (List Bool)) (sB : τ)
    (hB : Option (List Bool)) (turn : Bool) (ev : Option Bool) (tr : List Bool) :
    stepRunAux A.absorbHalt B.absorbHalt fuel
      (match hA with | none => Sum.inl sA | some out => Sum.inr out) hA
      (match hB with | none => Sum.inl sB | some out => Sum.inr out) hB turn ev tr =
    stepRunAux A B fuel sA hA sB hB turn ev tr := by
  induction fuel generalizing sA hA sB hB turn ev tr with
  | zero => rfl
  | succ fuel ih =>
      cases hA with
      | none =>
          cases hB with
          | none =>
              cases turn with
              | false =>
                  cases hs : B.step sB ev with
                  | mk sB' act =>
                      cases act with
                      | stuck => simp [stepRunAux, stepRun_absorbHalt_step_inl, hs]
                      | halt out =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA none sB' (some out) true none tr
                      | send b =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA none sB' none true (some b) (tr ++ [b])
              | true =>
                  cases hs : A.step sA ev with
                  | mk sA' act =>
                      cases act with
                      | stuck => simp [stepRunAux, stepRun_absorbHalt_step_inl, hs]
                      | halt out =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA' (some out) sB none false none tr
                      | send b =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA' none sB none false (some b) (tr ++ [b])
          | some outB =>
              cases turn with
              | false => rfl
              | true =>
                  cases hs : A.step sA ev with
                  | mk sA' act =>
                      cases act with
                      | stuck => simp [stepRunAux, stepRun_absorbHalt_step_inl, hs]
                      | halt out =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA' (some out) sB (some outB) true none tr
                      | send b =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA' none sB (some outB) true none tr
      | some outA =>
          cases hB with
          | none =>
              cases turn with
              | false =>
                  cases hs : B.step sB ev with
                  | mk sB' act =>
                      cases act with
                      | stuck => simp [stepRunAux, stepRun_absorbHalt_step_inl, hs]
                      | halt out =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA (some outA) sB' (some out) false none tr
                      | send b =>
                          simpa [stepRunAux, stepRun_absorbHalt_step_inl, hs] using
                            ih sA (some outA) sB' none false none tr
              | true => rfl
          | some outB => simp [stepRunAux]

/-- Absorbing halts does not change the run of two parties. -/
theorem stepRun_absorbHalt {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ) :
    stepRun A.absorbHalt B.absorbHalt fuel = stepRun A B fuel := by
  change stepRunAux A.absorbHalt B.absorbHalt fuel (Sum.inl A.init) none
    (Sum.inl B.init) none true none [] = _
  exact stepRunAux_absorbHalt A B fuel A.init none B.init none true none []

/-- The actions of a party replayed alone on a list of incoming events. -/
def PartyStep.replay {σ : Type} (P : PartyStep σ) : σ → List (Option Bool) → List PartyAct
  | _, [] => []
  | s, ev :: evs =>
      let (s', act) := P.step s ev
      act :: P.replay s' evs

/-- The state of a party after being replayed alone on a list of incoming events. -/
def PartyStep.replayState {σ : Type} (P : PartyStep σ) : σ → List (Option Bool) → σ
  | s, [] => s
  | s, ev :: evs => P.replayState (P.step s ev).1 evs

/-- The bits at even positions of a list (Alice's messages in an alternating transcript). -/
def evenBits : List Bool → List Bool
  | b₀ :: _ :: rest => b₀ :: evenBits rest
  | [b₀] => [b₀]
  | [] => []

/-- The bits at odd positions of a list (Bob's messages in an alternating transcript). -/
def oddBits : List Bool → List Bool
  | _ :: b₁ :: rest => b₁ :: oddBits rest
  | _ => []

/-- A replay produces one action per event. -/
@[simp] theorem PartyStep.length_replay {σ : Type} (P : PartyStep σ) (s : σ)
    (evs : List (Option Bool)) : (P.replay s evs).length = evs.length := by
  induction evs generalizing s with
  | nil => rfl
  | cons ev evs ih => simp [PartyStep.replay, ih]

/-- Replaying on a concatenation replays the second part from the state reached after the
first. -/
theorem PartyStep.replay_append {σ : Type} (P : PartyStep σ) (s : σ)
    (evs₁ evs₂ : List (Option Bool)) :
    P.replay s (evs₁ ++ evs₂) = P.replay s evs₁ ++ P.replay (P.replayState s evs₁) evs₂ := by
  induction evs₁ generalizing s with
  | nil => simp [PartyStep.replay, PartyStep.replayState]
  | cons ev evs ih =>
      simp only [List.cons_append, PartyStep.replay, PartyStep.replayState]
      exact congrArg (fun acts => (P.step s ev).2 :: acts) (ih (P.step s ev).1)

/-- A list of length `n` has `⌈n / 2⌉` bits at even positions. -/
@[simp] theorem length_evenBits (π : List Bool) : (evenBits π).length = (π.length + 1) / 2 := by
  induction π using List.twoStepInduction with
  | nil => simp [evenBits]
  | singleton b => simp [evenBits]
  | cons_cons b₀ b₁ rest ihRest ihSingleton =>
      simp only [evenBits, List.length_cons, ihRest]
      omega

/-- A list of length `n` has `⌊n / 2⌋` bits at odd positions. -/
@[simp] theorem length_oddBits (π : List Bool) : (oddBits π).length = π.length / 2 := by
  induction π using List.twoStepInduction with
  | nil => rfl
  | singleton b => simp [oddBits]
  | cons_cons b₀ b₁ rest ihRest ihSingleton =>
      simp only [oddBits, List.length_cons, ihRest]
      omega

/-- The `j`-th bit at an even position is `π[2 j]`. -/
theorem getElem_evenBits (π : List Bool) (j : ℕ) (hj : 2 * j < π.length) :
    (evenBits π)[j]'(by rw [length_evenBits]; omega) = π[2 * j] := by
  induction π using List.twoStepInduction generalizing j with
  | nil => simp at hj
  | singleton a =>
      have hj0 : j = 0 := by simp at hj; omega
      subst j
      simp [evenBits]
  | cons_cons a b rest ihRest ihOdd =>
      cases j with
      | zero => simp [evenBits]
      | succ j =>
          have hj' : 2 * j < rest.length := by simp at hj; omega
          simpa [evenBits, Nat.mul_succ, List.getElem_cons_succ] using ihRest j hj'

/-- The `j`-th bit at an odd position is `π[2 j + 1]`. -/
theorem getElem_oddBits (π : List Bool) (j : ℕ) (hj : 2 * j + 1 < π.length) :
    (oddBits π)[j]'(by rw [length_oddBits]; omega) = π[2 * j + 1] := by
  induction π using List.twoStepInduction generalizing j with
  | nil => simp at hj
  | singleton a => simp at hj
  | cons_cons a b rest ihRest ihSingleton =>
      cases j with
      | zero => simp [oddBits]
      | succ j =>
          have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
          simpa only [oddBits, hidx, List.getElem_cons_succ] using
            ihRest j (by simp at hj ⊢; omega)

/-- Appending a bit to a list of even length appends it to the even-position bits. -/
theorem evenBits_append_even (π : List Bool) (b : Bool) (h : π.length % 2 = 0) :
    evenBits (π ++ [b]) = evenBits π ++ [b] := by
  induction π using List.twoStepInduction with
  | nil => simp [evenBits]
  | singleton a => simp at h
  | cons_cons a c rest ihRest ihOdd =>
      have hrest : rest.length % 2 = 0 := by
        simp only [List.length_cons] at h
        omega
      change a :: evenBits (rest ++ [b]) = a :: (evenBits rest ++ [b])
      exact congrArg (List.cons a) (ihRest hrest)

/-- Appending a bit to a list of even length leaves the odd-position bits unchanged. -/
theorem oddBits_append_even (π : List Bool) (b : Bool) (h : π.length % 2 = 0) :
    oddBits (π ++ [b]) = oddBits π := by
  induction π using List.twoStepInduction with
  | nil => simp [oddBits]
  | singleton a => simp at h
  | cons_cons a c rest ihRest ihSingleton =>
      have hrest : rest.length % 2 = 0 := by
        simp only [List.length_cons] at h
        omega
      change c :: oddBits (rest ++ [b]) = c :: oddBits rest
      exact congrArg (List.cons c) (ihRest hrest)

private theorem stepRun_trace_replayState_append {σ : Type} (P : PartyStep σ)
    (s : σ) (evs₁ evs₂ : List (Option Bool)) :
    P.replayState s (evs₁ ++ evs₂) = P.replayState (P.replayState s evs₁) evs₂ := by
  induction evs₁ generalizing s with
  | nil => simp [PartyStep.replayState]
  | cons ev evs ih =>
      simp only [List.cons_append, PartyStep.replayState]
      exact ih (P.step s ev).1

private theorem stepRun_trace_evenBits_append_odd (π : List Bool) (b : Bool)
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

private theorem stepRun_trace_oddBits_append_odd (π : List Bool) (b : Bool)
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

private theorem stepRun_trace_findSome_sends (l : List Bool) :
    (l.map PartyAct.send).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = none := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa using ih

private theorem stepRun_trace_getElem_sends (l : List Bool) (rest : List PartyAct) (j : ℕ)
    (hj : j < l.length) :
    ((l.map PartyAct.send) ++ rest)[j]? = some (.send l[j]) := by
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

private theorem stepRun_trace_findSome_append_halt (l : List Bool) (out : List Bool)
    (rest : List PartyAct) :
    ((l.map PartyAct.send) ++ (PartyAct.halt out :: rest)).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = some out := by
  rw [List.findSome?_append, stepRun_trace_findSome_sends]
  simp

private theorem stepRun_trace_findSome_append_of {l : List Bool} {rest : List PartyAct}
    {y : List Bool}
    (h : rest.findSome? (fun a => match a with | .halt o => some o | _ => none) = some y) :
    ((l.map PartyAct.send) ++ rest).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = some y := by
  rw [List.findSome?_append, stepRun_trace_findSome_sends]
  simpa using h

private theorem stepRun_trace_replay_snoc {σ : Type} (P : PartyStep σ) (s : σ)
    (evs : List (Option Bool)) (ev : Option Bool) :
    P.replay s (evs ++ [ev]) = P.replay s evs ++ [(P.step (P.replayState s evs) ev).2] := by
  rw [PartyStep.replay_append]
  simp [PartyStep.replay]

private theorem stepRun_trace_tailAlice
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (outA : List Bool) (sB : τ) {π x y : List Bool} (tr : List Bool) (n : ℕ)
    (hn : fuel ≤ n)
    (h : stepRunAux A B fuel sA (some outA) sB none false none tr = some (π, x, y)) :
    π = tr ∧ x = outA ∧
      (B.replay sB (List.replicate n none)).findSome?
        (fun a => match a with | .halt o => some o | _ => none) = some y := by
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
            obtain ⟨h1, h2, h3⟩ := ih sB' m (by omega) h
            refine ⟨h1, h2, ?_⟩
            simpa [PartyStep.replay, hb, List.replicate_succ] using h3
        | halt outB =>
            cases fuel with
            | zero => simp [stepRunAux] at h
            | succ fuel =>
                have h' := by simpa [stepRunAux] using h
                rcases h' with ⟨htr, hx, hy⟩
                refine ⟨htr.symm, hx.symm, ?_⟩
                subst hy
                simp [PartyStep.replay, hb, List.replicate_succ]

private theorem stepRun_trace_tailBob
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (sB : τ) (outB : List Bool) {π x y : List Bool} (tr : List Bool) (n : ℕ)
    (hn : fuel ≤ n)
    (h : stepRunAux A B fuel sA none sB (some outB) true none tr = some (π, x, y)) :
    π = tr ∧ y = outB ∧
      (A.replay sA (List.replicate n none)).findSome?
        (fun a => match a with | .halt o => some o | _ => none) = some x := by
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
            obtain ⟨h1, h2, h3⟩ := ih sA' m (by omega) h
            refine ⟨h1, h2, ?_⟩
            simpa [PartyStep.replay, ha, List.replicate_succ] using h3
        | halt outA =>
            cases fuel with
            | zero => simp [stepRunAux] at h
            | succ fuel =>
                have h' := by simpa [stepRunAux] using h
                rcases h' with ⟨htr, hx, hy⟩
                refine ⟨htr.symm, hy.symm, ?_⟩
                subst hx
                simp [PartyStep.replay, ha, List.replicate_succ]

private theorem stepRun_trace_live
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
    (∀ (j : ℕ) (hj : 2 * j < π.length),
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate pad none))[j]? =
        some (.send π[2 * j])) ∧
    (∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      (B.replay B.init (((evenBits π).map some) ++ List.replicate pad none))[j]? =
        some (.send π[2 * j + 1])) ∧
    (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate pad none)).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = some x ∧
    (B.replay B.init (((evenBits π).map some) ++ List.replicate pad none)).findSome?
      (fun a => match a with | .halt o => some o | _ => none) = some y := by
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
              have hsA' : sA' = A.replayState A.init (evsA ++ [ev]) := by
                calc
                  sA' = (A.step sA ev).1 := by rw [hstep]
                  _ = (A.step (A.replayState A.init evsA) ev).1 := by rw [hsA]
                  _ = A.replayState A.init (evsA ++ [ev]) := by
                    rw [stepRun_trace_replayState_append]
                    simp [PartyStep.replayState]
              have hRA' : A.replay A.init (evsA ++ [ev]) =
                  (evenBits (tr ++ [b])).map PartyAct.send := by
                rw [stepRun_trace_replay_snoc, hRA, ← hsA, hstep,
                  evenBits_append_even tr b hpar]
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
              exact ih (by omega) sA' sB false (some b) (tr ++ [b]) (evsA ++ [ev]) evsB hsA' hsB
                hRA' (by rw [oddBits_append_even tr b hpar]; exact hRB) hphase' h
          | halt out =>
              have htail :
                  stepRunAux A B (fuel + 1) sA' (some out) sB none false none tr =
                    some (π, x, y) := by simpa [stepRunAux] using h
              obtain ⟨hπ, hx, hBhalt⟩ := stepRun_trace_tailAlice A B (fuel + 1)
                sA' out sB tr pad (by omega) htail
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
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro j hj
                rw [hAacts]
                exact stepRun_trace_getElem_sends (evenBits tr) _ j
                  (by rw [length_evenBits]; omega) |>.trans (by rw [getElem_evenBits tr j hj])
              · intro j hj
                rw [hBacts]
                exact stepRun_trace_getElem_sends (oddBits tr) _ j
                  (by rw [length_oddBits]; omega) |>.trans (by rw [getElem_oddBits tr j hj])
              · rw [hAacts]
                exact stepRun_trace_findSome_append_halt _ _ _
              · rw [hBacts]
                exact stepRun_trace_findSome_append_of hBhalt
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
              have hsB' : sB' = B.replayState B.init (evsB ++ [ev]) := by
                calc
                  sB' = (B.step sB ev).1 := by rw [hstep]
                  _ = (B.step (B.replayState B.init evsB) ev).1 := by rw [hsB]
                  _ = B.replayState B.init (evsB ++ [ev]) := by
                    rw [stepRun_trace_replayState_append]
                    simp [PartyStep.replayState]
              have hRB' : B.replay B.init (evsB ++ [ev]) =
                  (oddBits (tr ++ [b])).map PartyAct.send := by
                rw [stepRun_trace_replay_snoc, hRB, ← hsB, hstep,
                  stepRun_trace_oddBits_append_odd tr b hpar]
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
                · rw [stepRun_trace_oddBits_append_odd tr b hpar]
                  rw [hAevents]
                  simp
                · rw [stepRun_trace_evenBits_append_odd tr b hpar]
                  exact hBevents
              exact ih (by omega) sA sB' true (some b) (tr ++ [b]) evsA (evsB ++ [ev]) hsA hsB'
                (by rw [stepRun_trace_evenBits_append_odd tr b hpar]; exact hRA) hRB'
                hphase' h
          | halt out =>
              have htail :
                  stepRunAux A B (fuel + 1) sA none sB' (some out) true none tr =
                    some (π, x, y) := by simpa [stepRunAux] using h
              obtain ⟨hπ, hy, hAhalt⟩ := stepRun_trace_tailBob A B (fuel + 1)
                sA sB' out tr pad (by omega) htail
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
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro j hj
                rw [hAacts]
                exact stepRun_trace_getElem_sends (evenBits tr) _ j
                  (by rw [length_evenBits]; omega) |>.trans (by rw [getElem_evenBits tr j hj])
              · intro j hj
                rw [hBacts]
                exact stepRun_trace_getElem_sends (oddBits tr) _ j
                  (by rw [length_oddBits]; omega) |>.trans (by rw [getElem_oddBits tr j hj])
              · rw [hAacts]
                exact stepRun_trace_findSome_append_of hAhalt
              · rw [hBacts]
                exact stepRun_trace_findSome_append_halt _ _ _

/-- Replay trace of a run: if `stepRun A B fuel` produces `(π, x, y)` and `fuel ≤ pad`, then
Alice replayed alone on `none` followed by Bob's bits (and `pad` empty events) sends `π[2 j]` at
her `j`-th activation and first halts with `x`; likewise Bob, replayed on Alice's bits, sends
`π[2 j + 1]` and first halts with `y`. -/
theorem stepRun_trace {σ τ : Type} {A : PartyStep σ} {B : PartyStep τ}
    {fuel : ℕ} {π x y : List Bool}
    (h : stepRun A B fuel = some (π, x, y)) (pad : ℕ) (hfuel : fuel ≤ pad) :
    let actsA := A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate pad none)
    let actsB := B.replay B.init (((evenBits π).map some) ++ List.replicate pad none)
    (∀ (j : ℕ) (hj : 2 * j < π.length), actsA[j]? = some (.send π[2 * j])) ∧
    (∀ (j : ℕ) (hj : 2 * j + 1 < π.length), actsB[j]? = some (.send π[2 * j + 1])) ∧
    actsA.findSome? (fun a => match a with | .halt o => some o | _ => none) = some x ∧
    actsB.findSome? (fun a => match a with | .halt o => some o | _ => none) = some y := by
  cases fuel with
  | zero => simp [stepRun, stepRunAux] at h
  | succ fuel =>
      dsimp only
      exact stepRun_trace_live A B pad fuel hfuel A.init B.init true none [] [] []
        (by simp [PartyStep.replayState]) (by simp [PartyStep.replayState])
        (by simp [PartyStep.replay, evenBits]) (by simp [PartyStep.replay, oddBits])
        (by simp [evenBits, oddBits]) (by simpa [stepRun] using h)

private theorem replayState_append {σ : Type} (P : PartyStep σ)
    (s : σ) (evs₁ evs₂ : List (Option Bool)) :
    P.replayState s (evs₁ ++ evs₂) = P.replayState (P.replayState s evs₁) evs₂ := by
  induction evs₁ generalizing s with
  | nil => simp [PartyStep.replayState]
  | cons ev evs ih =>
      simp only [List.cons_append, PartyStep.replayState]
      exact ih (P.step s ev).1

private theorem evenBits_append_odd (π : List Bool) (b : Bool)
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

private theorem oddBits_append_odd (π : List Bool) (b : Bool)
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

private theorem stepRunAux_haltAlice_tail
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (outA : List Bool) (sB : τ) {π x y : List Bool} (tr : List Bool)
    (h : stepRunAux A B fuel sA (some outA) sB none false none tr = some (π, x, y)) :
    π = tr ∧ x = outA := by
  induction fuel generalizing sB π x y with
  | zero => simp [stepRunAux] at h
  | succ fuel ih =>
      rcases hb : B.step sB none with ⟨sB', act⟩
      conv at h =>
        lhs
        rw [stepRunAux]
      rw [hb] at h
      cases act with
      | stuck => simp at h
      | send b =>
          exact ih sB' h
      | halt outB =>
          cases fuel with
          | zero => simp [stepRunAux] at h
          | succ fuel =>
              have h' := by simpa [stepRunAux] using h
              rcases h' with ⟨htr, hxy⟩
              rcases hxy with ⟨hx, _⟩
              exact ⟨htr.symm, hx.symm⟩

private theorem stepRunAux_haltBob_tail
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (sB : τ) (outB : List Bool) {π x y : List Bool} (tr : List Bool)
    (h : stepRunAux A B fuel sA none sB (some outB) true none tr = some (π, x, y)) :
    π = tr ∧ y = outB := by
  induction fuel generalizing sA π x y with
  | zero => simp [stepRunAux] at h
  | succ fuel ih =>
      rcases ha : A.step sA none with ⟨sA', act⟩
      conv at h =>
        lhs
        rw [stepRunAux]
      rw [ha] at h
      cases act with
      | stuck => simp at h
      | send b =>
          exact ih sA' h
      | halt outA =>
          cases fuel with
          | zero => simp [stepRunAux] at h
          | succ fuel =>
              have h' := by simpa [stepRunAux] using h
              rcases h' with ⟨htr, hxy⟩
              rcases hxy with ⟨_, hy⟩
              exact ⟨htr.symm, hy.symm⟩

private theorem stepRun_firstHalt_live
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (fuel : ℕ)
    (sA : σ) (sB : τ) (turn : Bool) (ev : Option Bool) (tr : List Bool)
    (evsA evsB : List (Option Bool))
    (hsA : sA = A.replayState A.init evsA) (hsB : sB = B.replayState B.init evsB)
    (hphase :
      (if turn then
        tr.length % 2 = 0 ∧ evsA ++ [ev] = none :: (oddBits tr).map some ∧
          evsB = (evenBits tr).map some
      else
        tr.length % 2 = 1 ∧ evsA = none :: (oddBits tr).map some ∧
          evsB ++ [ev] = (evenBits tr).map some))
    {π x y : List Bool}
    (h : stepRunAux A B (fuel + 1) sA none sB none turn ev tr = some (π, x, y)) :
    (π.length % 2 = 0 →
      (A.replay A.init (none :: (oddBits π).map some))[π.length / 2]? = some (.halt x)) ∧
    (π.length % 2 = 1 →
      (B.replay B.init ((evenBits π).map some))[π.length / 2]? = some (.halt y)) := by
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
              have hsA' : sA' = A.replayState A.init (evsA ++ [ev]) := by
                calc
                  sA' = (A.step sA ev).1 := by rw [hstep]
                  _ = (A.step (A.replayState A.init evsA) ev).1 := by rw [hsA]
                  _ = A.replayState A.init (evsA ++ [ev]) := by
                    rw [replayState_append]
                    simp [PartyStep.replayState]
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
              exact ih sA' sB false (some b) (tr ++ [b]) (evsA ++ [ev]) evsB hsA' hsB
                hphase' h
          | halt out =>
              have htail :
                  stepRunAux A B (fuel + 1) sA' (some out) sB none false none tr =
                    some (π, x, y) := by simpa [stepRunAux] using h
              obtain ⟨hπ, hx⟩ := stepRunAux_haltAlice_tail A B (fuel + 1)
                sA' out sB tr htail
              subst π
              subst x
              have hReplay :
                  A.replay A.init (none :: (oddBits tr).map some) =
                    A.replay A.init evsA ++ [.halt out] := by
                rw [← hAevents, A.replay_append]
                simp [PartyStep.replay, hsA.symm, hstep]
              have hlen : (A.replay A.init evsA).length = tr.length / 2 := by
                have hl := congrArg List.length hAevents
                simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
                  List.length_map, length_oddBits, Nat.add_right_cancel_iff] at hl
                rw [A.length_replay]
                omega
              have hget :
                  (A.replay A.init (none :: (oddBits tr).map some))[tr.length / 2]? =
                    some (.halt out) := by
                rw [hReplay, ← hlen]
                simp
              refine ⟨?_, ?_⟩
              · intro _
                exact hget
              · intro hodd
                omega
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
              have hsB' : sB' = B.replayState B.init (evsB ++ [ev]) := by
                calc
                  sB' = (B.step sB ev).1 := by rw [hstep]
                  _ = (B.step (B.replayState B.init evsB) ev).1 := by rw [hsB]
                  _ = B.replayState B.init (evsB ++ [ev]) := by
                    rw [replayState_append]
                    simp [PartyStep.replayState]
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
                · rw [oddBits_append_odd tr b hpar]
                  rw [hAevents]
                  simp
                · rw [evenBits_append_odd tr b hpar]
                  exact hBevents
              exact ih sA sB' true (some b) (tr ++ [b]) evsA (evsB ++ [ev]) hsA hsB'
                hphase' h
          | halt out =>
              have htail :
                  stepRunAux A B (fuel + 1) sA none sB' (some out) true none tr =
                    some (π, x, y) := by simpa [stepRunAux] using h
              obtain ⟨hπ, hy⟩ := stepRunAux_haltBob_tail A B (fuel + 1)
                sA sB' out tr htail
              subst π
              subst y
              have hReplay :
                  B.replay B.init ((evenBits tr).map some) =
                    B.replay B.init evsB ++ [.halt out] := by
                rw [← hBevents, B.replay_append]
                simp [PartyStep.replay, hsB.symm, hstep]
              have hlen : (B.replay B.init evsB).length = tr.length / 2 := by
                have hl := congrArg List.length hBevents
                simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
                  List.length_map, length_evenBits] at hl
                rw [B.length_replay]
                omega
              have hget :
                  (B.replay B.init ((evenBits tr).map some))[tr.length / 2]? =
                    some (.halt out) := by
                rw [hReplay, ← hlen]
                simp
              refine ⟨?_, ?_⟩
              · intro heven
                omega
              · intro _
                exact hget

/-- First-halt parity of a run: if the transcript has even length, Alice halts at activation
`|π| / 2` of her replay; if it has odd length, Bob halts at activation `|π| / 2` of his. -/
theorem stepRun_firstHalt {σ τ : Type} {A : PartyStep σ} {B : PartyStep τ}
    {fuel : ℕ} {π x y : List Bool} (h : stepRun A B fuel = some (π, x, y)) :
    (π.length % 2 = 0 →
      (A.replay A.init (none :: (oddBits π).map some))[π.length / 2]? = some (.halt x)) ∧
    (π.length % 2 = 1 →
      (B.replay B.init ((evenBits π).map some))[π.length / 2]? = some (.halt y)) := by
  cases fuel with
  | zero => simp [stepRun, stepRunAux] at h
  | succ fuel =>
      apply stepRun_firstHalt_live A B fuel A.init B.init true none [] [] []
      · simp [PartyStep.replayState]
      · simp [PartyStep.replayState]
      · simp [evenBits, oddBits]
      · simpa [stepRun] using h

/-- The output of a halting action, if any. -/
def PartyAct.haltOut? : PartyAct → Option (List Bool)
  | .halt o => some o
  | _ => none

/-- Alice is consistent with the transcript `π` within `bound` extra empty events: replayed alone
on `none` followed by Bob's bits of `π`, she sends her bits of `π`, halts at activation
`|π| / 2` when `|π|` is even, and halts within `bound` activations after only sends. -/
def aliceConsistentWith {σ : Type} (P : PartyStep σ) (bound : ℕ) (π : List Bool) : Prop :=
  let acts := P.replay P.init ((none :: (oddBits π).map some) ++ List.replicate bound none)
  (∀ (j : ℕ) (hj : 2 * j < π.length), acts[j]? = some (.send π[2 * j])) ∧
  (π.length % 2 = 0 →
    acts[π.length / 2]? = some (.halt (acts.findSome? PartyAct.haltOut? |>.getD []))) ∧
  ∃ k ≤ bound, ∃ out, acts[k]? = some (.halt out) ∧ ∀ i < k, ∃ b, acts[i]? = some (.send b)

/-- Bob is consistent with the transcript `π` within `bound` extra empty events: replayed alone
on Alice's bits of `π`, he sends his bits of `π`, halts at activation `|π| / 2` when `|π|` is
odd, and halts within `bound` activations after only sends. -/
def bobConsistentWith {τ : Type} (P : PartyStep τ) (bound : ℕ) (π : List Bool) : Prop :=
  let acts := P.replay P.init (((evenBits π).map some) ++ List.replicate bound none)
  (∀ (j : ℕ) (hj : 2 * j + 1 < π.length), acts[j]? = some (.send π[2 * j + 1])) ∧
  (π.length % 2 = 1 →
    acts[π.length / 2]? = some (.halt (acts.findSome? PartyAct.haltOut? |>.getD []))) ∧
  ∃ k ≤ bound, ∃ out, acts[k]? = some (.halt out) ∧ ∀ i < k, ∃ b, acts[i]? = some (.send b)

private def stepRun_of_consistent_weave : List Bool → List Bool → List Bool
  | a :: as, b :: bs => a :: b :: stepRun_of_consistent_weave as bs
  | a :: as, [] => a :: stepRun_of_consistent_weave as []
  | [], b :: bs => b :: stepRun_of_consistent_weave [] bs
  | [], [] => []

private def stepRun_of_consistent_pending (ev : Option Bool) : List Bool → Option Bool
  | [] => ev
  | b :: bits => stepRun_of_consistent_pending (some b) bits

/-- Interleaving the even and odd projections recovers the original transcript. -/
private lemma weave_evenBits_oddBits (π : List Bool) :
    stepRun_of_consistent_weave (evenBits π) (oddBits π) = π := by
  induction π using List.twoStepInduction with
  | nil => simp [evenBits, oddBits, stepRun_of_consistent_weave]
  | singleton b => simp [evenBits, oddBits, stepRun_of_consistent_weave]
  | cons_cons a b rest ih _ => simp [stepRun_of_consistent_weave, evenBits, oddBits, ih]

/-- After the paired live sends, the
states are the corresponding replay states, the transcript has interleaved those sends, and the
next Alice event is the last Bob bit (or the original event when there were no pairs). -/
private theorem stepRun_of_consistent_livePairs {σ τ : Type}
    (A : PartyStep σ) (B : PartyStep τ) (aBits bBits : List Bool)
    (ev : Option Bool) (tr : List Bool) (fuel : ℕ)
    (sA : σ) (sB : τ) (hlen : aBits.length = bBits.length)
    (hA : ∀ j, j < aBits.length →
      (A.replay sA (ev :: bBits.map some))[j]? =
        some (.send ((aBits[j]?).getD false)))
    (hB : ∀ j, j < bBits.length →
      (B.replay sB (aBits.map some))[j]? =
        some (.send ((bBits[j]?).getD false))) :
    stepRunAux A B (2 * aBits.length + fuel) sA none sB none true ev tr =
      stepRunAux A B fuel
        (A.replayState sA ((ev :: bBits.map some).take aBits.length)) none
        (B.replayState sB (aBits.map some)) none true
        (stepRun_of_consistent_pending ev bBits)
        (tr ++ stepRun_of_consistent_weave aBits bBits) := by
  induction aBits generalizing bBits ev tr fuel sA sB with
  | nil =>
      cases bBits with
      | nil =>
          simp [stepRun_of_consistent_pending, stepRun_of_consistent_weave,
            PartyStep.replayState]
      | cons b bs => simp at hlen
  | cons a as ih =>
      cases bBits with
      | nil => simp at hlen
      | cons b bs =>
          have hlen' : as.length = bs.length := by simpa using hlen
          have hAstep : (A.step sA ev).2 = .send a := by
            simpa [PartyStep.replay] using hA 0 (by simp)
          have hBstep : (B.step sB (some a)).2 = .send b := by
            simpa [PartyStep.replay] using hB 0 (by simp)
          have hA' : ∀ j, j < as.length →
              (A.replay (A.step sA ev).1 ((some b) :: bs.map some))[j]? =
                some (.send ((as[j]?).getD false)) := by
            intro j hj
            have hj' : j + 1 < (a :: as).length := by simp at hj ⊢; omega
            have h := hA (j + 1) hj'
            simpa [PartyStep.replay, List.map_cons] using h
          have hB' : ∀ j, j < bs.length →
              (B.replay (B.step sB (some a)).1 (as.map some))[j]? =
                some (.send ((bs[j]?).getD false)) := by
            intro j hj
            have hj' : j + 1 < (b :: bs).length := by simp only [List.length_cons]; omega
            have h := hB (j + 1) hj'
            simpa [PartyStep.replay, List.map_cons] using h
          have hrec := ih bs (some b) (tr ++ [a, b]) fuel
            (A.step sA ev).1 (B.step sB (some a)).1 hlen' hA' hB'
          have hfuel : 2 * (a :: as).length + fuel =
              (2 * as.length + fuel) + 2 := by simp; omega
          rw [hfuel]
          simpa [stepRunAux, hAstep, hBstep, PartyStep.replayState,
            List.map_cons, List.take_succ_cons, stepRun_of_consistent_pending,
            stepRun_of_consistent_weave, List.append_assoc] using hrec

/-- Once Alice has halted, Bob's
remaining replay on empty events is exactly the tail phase of `stepRunAux`. -/
private theorem consistent_bob_tail_run {σ τ : Type}
    (A : PartyStep σ) (B : PartyStep τ) (sA : σ) (sB : τ)
    (outA outB : List Bool) (tr : List Bool) (r bound : ℕ)
    (hr : r < bound)
    (hsend : ∀ i < r, ∃ b,
      (B.replay sB (List.replicate bound none))[i]? = some (.send b))
    (hhalt : (B.replay sB (List.replicate bound none))[r]? = some (.halt outB)) :
    stepRunAux A B (r + 2) sA (some outA) sB none false none tr =
      some (tr, outA, outB) := by
  induction r generalizing sB bound with
  | zero =>
      cases bound with
      | zero => omega
      | succ bound =>
          have hstep : (B.step sB none).2 = .halt outB := by
            simpa [PartyStep.replay, List.replicate_succ] using hhalt
          simp [stepRunAux, hstep]
  | succ r ih =>
      cases bound with
      | zero => omega
      | succ bound =>
          obtain ⟨b, hb⟩ := hsend 0 (by omega)
          have hstep : (B.step sB none).2 = .send b := by
            simpa [PartyStep.replay, List.replicate_succ] using hb
          have htailSend : ∀ i < r, ∃ b,
              (B.replay (B.step sB none).1 (List.replicate bound none))[i]? =
                some (.send b) := by
            intro i hi
            obtain ⟨b, hb⟩ := hsend (i + 1) (by omega)
            exact ⟨b, by simpa [PartyStep.replay, List.replicate_succ] using hb⟩
          have htailHalt :
              (B.replay (B.step sB none).1 (List.replicate bound none))[r]? =
                some (.halt outB) := by
            simpa [PartyStep.replay, List.replicate_succ] using hhalt
          have hrec := ih (B.step sB none).1 bound (by omega) htailSend htailHalt
          simpa [stepRunAux, hstep] using hrec

/-- After Bob has halted, Alice's
remaining replay on empty events is exactly the tail phase of `stepRunAux`. -/
private theorem consistent_alice_tail_run {σ τ : Type}
    (A : PartyStep σ) (B : PartyStep τ) (sA : σ) (sB : τ)
    (outA outB : List Bool) (tr : List Bool) (r bound : ℕ)
    (hr : r < bound)
    (hsend : ∀ i < r, ∃ b,
      (A.replay sA (List.replicate bound none))[i]? = some (.send b))
    (hhalt : (A.replay sA (List.replicate bound none))[r]? = some (.halt outA)) :
    stepRunAux A B (r + 2) sA none sB (some outB) true none tr =
      some (tr, outA, outB) := by
  induction r generalizing sA bound with
  | zero =>
      cases bound with
      | zero => omega
      | succ bound =>
          have hhalt0 : (A.step sA none).2 = .halt outA := by
            simpa only [List.replicate_succ, PartyStep.replay,
              List.getElem?_cons_zero, Option.some.injEq] using hhalt
          simp [stepRunAux, hhalt0]
  | succ r ih =>
      cases bound with
      | zero => omega
      | succ bound =>
          have hr' : r < bound := by omega
          obtain ⟨b, hsend0⟩ := hsend 0 (by omega)
          have hsendStep : (A.step sA none).2 = .send b := by
            simpa only [List.replicate_succ, PartyStep.replay,
              List.getElem?_cons_zero, Option.some.injEq] using hsend0
          have hsendTail : ∀ i < r,
              ∃ b, (A.replay (A.step sA none).1 (List.replicate bound none))[i]? =
                some (.send b) := by
            intro i hi
            obtain ⟨b', h⟩ := hsend (i + 1) (by omega)
            exact ⟨b', by
              simpa only [List.replicate_succ, PartyStep.replay,
                List.getElem?_cons_succ] using h⟩
          have hhaltTail :
              (A.replay (A.step sA none).1 (List.replicate bound none))[r]? =
                some (.halt outA) := by
            simpa only [List.replicate_succ, PartyStep.replay,
              List.getElem?_cons_succ] using hhalt
          have hrec := ih (A.step sA none).1 bound hr' hsendTail hhaltTail
          simpa [stepRunAux, hsendStep] using hrec

/-- An action at replay index `i` is
the action of the party from the state reached after the first `i` events. -/
private theorem replay_action_eq_step {σ : Type}
    (P : PartyStep σ) (s : σ) (events : List (Option Bool)) (i : ℕ) (hi : i < events.length) :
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

/-- A halting action after only sends
is the first result found by `findSome?`. -/
private theorem findSome_halt_eq_of_halt_prefix {acts : List PartyAct} {k : ℕ}
    {out : List Bool} (hhalt : acts[k]? = some (.halt out))
    (hsend : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    acts.findSome? PartyAct.haltOut? = some out := by
  induction acts generalizing k with
  | nil => simp at hhalt
  | cons act acts ih =>
      cases k with
      | zero =>
          have h : act = .halt out := by simpa using hhalt
          subst act
          simp [List.findSome?_cons, PartyAct.haltOut?]
      | succ k =>
          have hfirst : ∃ b, some act = some (.send b) := by
            simpa using hsend 0 (by omega)
          obtain ⟨b, hb⟩ := hfirst
          have hact : act = .send b := by simpa using hb
          have htailHalt : acts[k]? = some (.halt out) := by simpa using hhalt
          have htailSend : ∀ i < k, ∃ b, acts[i]? = some (.send b) := by
            intro i hi
            have h := hsend (i + 1) (by omega)
            simpa using h
          simpa [List.findSome?_cons, PartyAct.haltOut?, hact] using
            ih htailHalt htailSend

/-- Replaying after a fixed prefix
shifts action indices by the prefix length. -/
private theorem replay_append_getElem {σ : Type}
    (P : PartyStep σ) (s : σ) (events₁ events₂ : List (Option Bool)) (i : ℕ) :
    (P.replay s (events₁ ++ events₂))[events₁.length + i]? =
      (P.replay (P.replayState s events₁) events₂)[i]? := by
  rw [P.replay_append]
  rw [List.getElem?_append_right (by simp [PartyStep.length_replay])]
  simp [PartyStep.length_replay]

/-- Appending replay events does not
change actions whose indices lie in the original event prefix. -/
private theorem replay_append_getElem_of_lt {σ : Type}
    (P : PartyStep σ) (s : σ) (events₁ events₂ : List (Option Bool)) (i : ℕ)
    (hi : i < events₁.length) :
    (P.replay s (events₁ ++ events₂))[i]? = (P.replay s events₁)[i]? := by
  rw [P.replay_append]
  rw [List.getElem?_append_left (by simpa [PartyStep.length_replay] using hi)]

/-- The state after replaying two
successive event lists is the replay state after the first list, followed by the second. -/
private theorem consistent_replayState_append {σ : Type}
    (P : PartyStep σ) (s : σ) (events₁ events₂ : List (Option Bool)) :
    P.replayState s (events₁ ++ events₂) =
      P.replayState (P.replayState s events₁) events₂ := by
  induction events₁ generalizing s with
  | nil => simp [PartyStep.replayState]
  | cons ev events₁ ih =>
      simp only [List.cons_append, PartyStep.replayState]
      exact ih (P.step s ev).1

/-- The pending event after the live
Alice activations is exactly the event at the end of their replay-input prefix. -/
private theorem pendingEvent_getElem (ev : Option Bool) (bits : List Bool) :
    (ev :: bits.map some)[bits.length]? = some (stepRun_of_consistent_pending ev bits) := by
  induction bits generalizing ev with
  | nil => simp [stepRun_of_consistent_pending]
  | cons b bits ih =>
      simpa [stepRun_of_consistent_pending, List.map_cons, List.length_cons,
        List.getElem?_cons_succ] using ih (some b)

/-- A transcript with odd length is
its even/odd interleaving prefix followed by its final Alice bit. -/
private lemma weave_evenBits_oddBits_take (π : List Bool) (m : ℕ)
    (hlen : π.length = 2 * m + 1) :
    stepRun_of_consistent_weave ((evenBits π).take m) (oddBits π) = π.take (2 * m) := by
  induction π using List.twoStepInduction generalizing m with
  | nil => simp at hlen
  | singleton a =>
      have hlen' : 1 = 2 * m + 1 := by simpa using hlen
      have hm : m = 0 := by omega
      subst m
      simp [stepRun_of_consistent_weave, evenBits, oddBits]
  | cons_cons a b rest ih _ =>
      cases m with
      | zero =>
          have hlen' : rest.length + 2 = 1 := by simp at hlen
          have : False := by omega
          exact this.elim
      | succ m =>
          have hlen' : rest.length + 2 = 2 * (m + 1) + 1 := by simpa using hlen
          have hrest : rest.length = 2 * m + 1 := by omega
          have hrec := ih m hrest
          simpa [stepRun_of_consistent_weave, evenBits, oddBits, List.take_succ_cons,
            Nat.mul_succ, Nat.add_assoc] using congrArg (fun xs => a :: b :: xs) hrec

/-- Removing the final element of a
list by `take` and reattaching it recovers the list. -/
private theorem take_append_last_eq {α : Type} (xs : List α) (n : ℕ)
    (hlen : xs.length = n + 1) : xs.take n ++ [xs[n]] = xs := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have hx : xs = [] := by cases xs <;> simp_all
          subst xs
          simp
  | succ n ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have hlen' : xs.length = n + 1 := by
            simp only [List.length_cons] at hlen
            omega
          simpa [List.getElem_cons_succ] using congrArg (List.cons x) (ih xs hlen')

/-- Alice's terminal halt is followed
by Bob's empty-event tail and the final completion check. -/
private theorem stepRun_of_consistent_evenFinish {σ τ : Type}
    (A : PartyStep σ) (B : PartyStep τ) (sA : σ) (sB : τ)
    (ev : Option Bool) (outA outB : List Bool) (tr : List Bool) (r bound : ℕ)
    (hAhalt : (A.step sA ev).2 = .halt outA)
    (hr : r < bound)
    (hBsend : ∀ i < r, ∃ b,
      (B.replay sB (List.replicate bound none))[i]? = some (.send b))
    (hBhalt : (B.replay sB (List.replicate bound none))[r]? = some (.halt outB)) :
    stepRunAux A B (r + 3) sA none sB none true ev tr = some (tr, outA, outB) := by
  simpa [stepRunAux, hAhalt] using
    consistent_bob_tail_run A B (A.step sA ev).1 sB outA outB tr r bound
      hr hBsend hBhalt

/-- Alice sends the final odd
transcript bit, Bob halts on it, and Alice completes on empty events. -/
private theorem stepRun_of_consistent_oddFinish {σ τ : Type}
    (A : PartyStep σ) (B : PartyStep τ) (sA : σ) (sB : τ)
    (ev : Option Bool) (bit : Bool) (outA outB : List Bool) (tr : List Bool)
    (r bound : ℕ) (hAsend : (A.step sA ev).2 = .send bit)
    (hBhalt : (B.step sB (some bit)).2 = .halt outB)
    (hr : r < bound)
    (hAsendTail : ∀ i < r, ∃ b,
      (A.replay (A.step sA ev).1 (List.replicate bound none))[i]? = some (.send b))
    (hAhaltTail :
      (A.replay (A.step sA ev).1 (List.replicate bound none))[r]? = some (.halt outA)) :
    stepRunAux A B (r + 4) sA none sB none true ev tr =
      some (tr ++ [bit], outA, outB) := by
  simpa [stepRunAux, hAsend, hBhalt] using
    consistent_alice_tail_run A B (A.step sA ev).1
      (B.step sB (some bit)).1 outA outB (tr ++ [bit]) r bound hr hAsendTail hAhaltTail

/-- Two parties separately consistent with `π` produce `π` together, with the outputs of their
replays, given fuel `boundA + boundB + 3`. -/
theorem stepRun_of_consistent {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ)
    {boundA boundB fuel : ℕ} {π : List Bool}
    (hfuel : boundA + boundB + 3 ≤ fuel)
    (hA : aliceConsistentWith A boundA π) (hB : bobConsistentWith B boundB π) :
    let actsA := A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate boundA none)
    let actsB := B.replay B.init (((evenBits π).map some) ++ List.replicate boundB none)
    stepRun A B fuel = some (π, actsA.findSome? PartyAct.haltOut? |>.getD [],
      actsB.findSome? PartyAct.haltOut? |>.getD []) := by
  dsimp only [aliceConsistentWith] at hA
  dsimp only [bobConsistentWith] at hB
  rcases hA with ⟨hAsend, hApar, kA, hkA, outA, hAhalt, hApre⟩
  rcases hB with ⟨hBsend, hBpar, kB, hkB, outB, hBhalt, hBpre⟩
  have hAout :
      (A.replay A.init
        ((none :: (oddBits π).map some) ++ List.replicate boundA none)).findSome?
          PartyAct.haltOut? = some outA :=
    findSome_halt_eq_of_halt_prefix hAhalt hApre
  have hBout :
      (B.replay B.init
        (((evenBits π).map some) ++ List.replicate boundB none)).findSome?
          PartyAct.haltOut? = some outB :=
    findSome_halt_eq_of_halt_prefix hBhalt hBpre
  let baseA : List (Option Bool) := none :: (oddBits π).map some
  let padA : List (Option Bool) := List.replicate boundA none
  let eventsA := baseA ++ padA
  let actsA := A.replay A.init eventsA
  let baseB : List (Option Bool) := (evenBits π).map some
  let padB : List (Option Bool) := List.replicate boundB none
  let eventsB := baseB ++ padB
  let actsB := B.replay B.init eventsB
  change stepRun A B fuel = some (π,
    ((A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate boundA none)).findSome?
      PartyAct.haltOut? |>.getD []),
    ((B.replay B.init (((evenBits π).map some) ++ List.replicate boundB none)).findSome?
      PartyAct.haltOut? |>.getD []))
  rw [hAout, hBout]
  simp only [Option.getD_some]
  let m := π.length / 2
  by_cases heven : π.length % 2 = 0
  · have hlen : π.length = 2 * m := by dsimp [m]; omega
    have hEvenLen : (evenBits π).length = m := by
      rw [length_evenBits]
      dsimp [m]
      omega
    have hOddLen : (oddBits π).length = m := by
      rw [length_oddBits]
    have hAterm : actsA[m]? = some (.halt outA) := by
      have h := hApar heven
      change actsA[π.length / 2]? =
        some (.halt ((actsA.findSome? PartyAct.haltOut?).getD [])) at h
      rw [hAout] at h
      simpa [m] using h
    have hkAeq : kA = m := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hsend := hAsend kA (by omega)
        rw [hAhalt] at hsend
        simp at hsend
      · have h := hApre m hgt
        rw [hAterm] at h
        rcases h with ⟨b, hb⟩
        simp at hb
    have hmkB : m ≤ kB := by
      by_contra hn
      have hlt : kB < m := by omega
      have h := hBsend kB (by omega)
      rw [hBhalt] at h
      simp at h
    let r := kB - m
    have hkB : kB = m + r := by dsimp [r]; omega
    have hBaseBLen : baseB.length = m := by simp [baseB, hEvenLen]
    have hBtailHalt :
        (B.replay (B.replayState B.init baseB) padB)[r]? = some (.halt outB) := by
      have h := hBhalt
      rw [hkB, ← hBaseBLen] at h
      rw [replay_append_getElem] at h
      exact h
    have hBtailSend : ∀ i < r, ∃ b,
        (B.replay (B.replayState B.init baseB) padB)[i]? = some (.send b) := by
      intro i hi
      have h := hBpre (m + i) (by omega)
      rw [← hBaseBLen] at h
      rw [replay_append_getElem] at h
      exact h
    have hr : r < boundB := by
      have hh := (List.getElem?_eq_some_iff.mp hBtailHalt).1
      simpa [padB, PartyStep.length_replay] using hh
    have hAidx : m < eventsA.length := by
      simp [eventsA, baseA, hOddLen]
    have hAevent? : eventsA[m]? = some (stepRun_of_consistent_pending none (oddBits π)) := by
      rw [← hOddLen]
      change (baseA ++ padA)[(oddBits π).length]? =
        some (stepRun_of_consistent_pending none (oddBits π))
      rw [List.getElem?_append_left (by simp [baseA])]
      simpa [baseA] using pendingEvent_getElem none (oddBits π)
    have hAevent : eventsA[m] = stepRun_of_consistent_pending none (oddBits π) :=
      (List.getElem?_eq_some_iff.mp hAevent?).2
    have hAtake : eventsA.take m = baseA.take m := by
      change (baseA ++ padA).take m = baseA.take m
      exact List.take_append_of_le_length (by simp [baseA, hOddLen])
    let sA := A.replayState A.init (baseA.take m)
    let sB := B.replayState B.init baseB
    have hAaction : (A.step sA (stepRun_of_consistent_pending none (oddBits π))).2 =
        .halt outA := by
      have hstep := replay_action_eq_step A A.init eventsA m hAidx
      rw [hAtake, hAevent] at hstep
      have hidx : actsA[m]? = some (.halt outA) := hAterm
      have hEq : some ((A.step sA (stepRun_of_consistent_pending none (oddBits π))).2) =
          some (.halt outA) := by
        exact hstep.symm.trans (by simpa [actsA] using hidx)
      exact Option.some.inj hEq
    have hAliveA : ∀ j, j < (evenBits π).length →
        (A.replay A.init baseA)[j]? =
          some (.send (((evenBits π)[j]?).getD false)) := by
      intro j hj
      have hidx : 2 * j < π.length := by simp [hEvenLen] at hj ⊢; omega
      have hjBase : j < baseA.length := by simp [baseA, hOddLen]; omega
      have hval : (evenBits π)[j]? = some π[2 * j] := by
        apply List.getElem?_eq_some_iff.mpr
        exact ⟨hj, getElem_evenBits π j hidx⟩
      have hfull := hAsend j hidx
      rw [replay_append_getElem_of_lt A A.init baseA padA j hjBase]
        at hfull
      simpa [baseA, hval] using hfull
    have hAliveB : ∀ j, j < (oddBits π).length →
        (B.replay B.init baseB)[j]? =
          some (.send (((oddBits π)[j]?).getD false)) := by
      intro j hj
      have hidx : 2 * j + 1 < π.length := by simp [hOddLen] at hj ⊢; omega
      have hjBase : j < baseB.length := by simp [baseB, hEvenLen]; omega
      have hval : (oddBits π)[j]? = some π[2 * j + 1] := by
        apply List.getElem?_eq_some_iff.mpr
        exact ⟨hj, getElem_oddBits π j hidx⟩
      have hfull := hBsend j hidx
      rw [replay_append_getElem_of_lt B B.init baseB padB j hjBase]
        at hfull
      simpa [baseB, hval] using hfull
    have hLive := stepRun_of_consistent_livePairs A B (evenBits π) (oddBits π)
      none [] (r + 3) A.init B.init (by simp [hEvenLen, hOddLen]) hAliveA hAliveB
    have hLive' : stepRunAux A B (m + kB + 3) A.init none B.init none true none [] =
        stepRunAux A B (r + 3) sA none sB none true
          (stepRun_of_consistent_pending none (oddBits π)) π := by
      have hEq : 2 * (evenBits π).length + (r + 3) = m + kB + 3 := by
        simp [hEvenLen, r]
        omega
      rw [hEq] at hLive
      simpa [sA, sB, hEvenLen, hOddLen, weave_evenBits_oddBits] using hLive
    have hfinish := stepRun_of_consistent_evenFinish A B sA sB
      (stepRun_of_consistent_pending none (oddBits π)) outA outB π r boundB
      hAaction hr hBtailSend hBtailHalt
    have hExact : stepRun A B (m + kB + 3) = some (π, outA, outB) := by
      unfold stepRun
      exact hLive'.trans hfinish
    apply stepRun_mono hExact
    omega
  · have hodd : π.length % 2 = 1 := by omega
    have hlen : π.length = 2 * m + 1 := by dsimp [m]; omega
    have hEvenLen : (evenBits π).length = m + 1 := by
      rw [length_evenBits]
      dsimp [m]
      omega
    have hOddLen : (oddBits π).length = m := by
      rw [length_oddBits]
    have hAfinalSend := hAsend m (by omega)
    have hAterm : actsA[m]? = some (.send π[2 * m]) := by
      simpa [actsA, eventsA, baseA, padA] using hAfinalSend
    have hAoutIndex : actsA[m]? = some (.send π[2 * m]) := hAterm
    have hBterm : actsB[m]? = some (.halt outB) := by
      have h := hBpar hodd
      change actsB[π.length / 2]? =
        some (.halt ((actsB.findSome? PartyAct.haltOut?).getD [])) at h
      rw [hBout] at h
      simpa [m] using h
    have hmkA : m < kA := by
      by_contra hn
      have hsend := hAsend kA (by omega)
      rw [hAhalt] at hsend
      simp at hsend
    let r := kA - (m + 1)
    have hkAeq : kA = m + 1 + r := by dsimp [r]; omega
    have hr : r < boundA := by dsimp [r]; omega
    have hBaseALen : baseA.length = m + 1 := by simp [baseA, hOddLen]
    have hAtailHalt :
        (A.replay (A.replayState A.init baseA) padA)[r]? = some (.halt outA) := by
      have h := hAhalt
      rw [hkAeq, ← hBaseALen] at h
      rw [replay_append_getElem] at h
      exact h
    have hAtailSend : ∀ i < r, ∃ b,
        (A.replay (A.replayState A.init baseA) padA)[i]? = some (.send b) := by
      intro i hi
      have h := hApre (m + 1 + i) (by omega)
      rw [← hBaseALen] at h
      rw [replay_append_getElem] at h
      exact h
    have hAidx : m < eventsA.length := by
      simp [eventsA, baseA, hOddLen]
    have hAevent? : eventsA[m]? = some (stepRun_of_consistent_pending none (oddBits π)) := by
      have hevent : baseA[m]? =
          some (stepRun_of_consistent_pending none (oddBits π)) := by
        simpa [baseA, hOddLen] using
          (pendingEvent_getElem none (oddBits π))
      have hBasePrefix : m < baseA.length := by simp [hBaseALen]
      change (baseA ++ padA)[m]? = _
      rw [List.getElem?_append_left hBasePrefix]
      simpa [hOddLen] using hevent
    have hAevent : eventsA[m] = stepRun_of_consistent_pending none (oddBits π) :=
      (List.getElem?_eq_some_iff.mp hAevent?).2
    have hAtake : eventsA.take m = baseA.take m := by
      change (baseA ++ padA).take m = baseA.take m
      exact List.take_append_of_le_length (by simp [baseA, hOddLen])
    have hAstate :
        (A.step (A.replayState A.init (baseA.take m))
          (stepRun_of_consistent_pending none (oddBits π))).1 =
          A.replayState A.init baseA := by
      have hbase := take_append_last_eq baseA m (by omega)
      have hbase' : baseA.take m ++ [stepRun_of_consistent_pending none (oddBits π)] = baseA := by
        have hevent : baseA[m]? =
            some (stepRun_of_consistent_pending none (oddBits π)) := by
          simpa [baseA, hOddLen] using
            (pendingEvent_getElem none (oddBits π))
        have hv := (List.getElem?_eq_some_iff.mp hevent).2
        simpa [hv] using hbase
      calc
        (A.step (A.replayState A.init (baseA.take m))
            (stepRun_of_consistent_pending none (oddBits π))).1 =
            A.replayState (A.replayState A.init (baseA.take m))
              [stepRun_of_consistent_pending none (oddBits π)] := by
                simp [PartyStep.replayState]
        _ = A.replayState A.init
              (baseA.take m ++ [stepRun_of_consistent_pending none (oddBits π)]) := by
                rw [consistent_replayState_append]
        _ = A.replayState A.init baseA := by rw [hbase']
    let sA := A.replayState A.init (baseA.take m)
    let sB := B.replayState B.init (((evenBits π).take m).map some)
    have hAaction : (A.step sA (stepRun_of_consistent_pending none (oddBits π))).2 =
        .send π[2 * m] := by
      have hstep := replay_action_eq_step A A.init eventsA m hAidx
      rw [hAtake, hAevent] at hstep
      have hEq : some ((A.step sA (stepRun_of_consistent_pending none (oddBits π))).2) =
          some (.send π[2 * m]) := by
        exact hstep.symm.trans (by simpa [actsA] using hAoutIndex)
      exact Option.some.inj hEq
    have hBidx : m < eventsB.length := by
      simp [eventsB, baseB, hEvenLen]
      omega
    have hBevent? : eventsB[m]? = some (some π[2 * m]) := by
      have hval : (evenBits π)[m]? = some π[2 * m] := by
        apply List.getElem?_eq_some_iff.mpr
        exact ⟨by omega, getElem_evenBits π m (by omega)⟩
      change (baseB ++ padB)[m]? = some (some π[2 * m])
      rw [List.getElem?_append_left (by simp [baseB, hEvenLen])]
      simpa [baseB] using hval
    have hBstatePrefix : eventsB.take m = baseB.take m := by
      change (baseB ++ padB).take m = baseB.take m
      exact List.take_append_of_le_length (by simp [baseB, hEvenLen])
    have hBpref : baseB.take m = ((evenBits π).take m).map some := by simp [baseB]
    have hBstateEq : B.replayState B.init (eventsB.take m) = sB := by
      rw [hBstatePrefix, hBpref]
    have hBevent : eventsB[m] = some π[2 * m] :=
      (List.getElem?_eq_some_iff.mp hBevent?).2
    have hBaction : (B.step sB (some π[2 * m])).2 = .halt outB := by
      have hstep := replay_action_eq_step B B.init eventsB m hBidx
      have hEq := hstep.symm.trans (by simpa [actsB] using hBterm)
      have hEq' : some ((B.step sB (some π[2 * m])).2) = some (.halt outB) := by
        simpa [hBstateEq, hBevent] using hEq
      exact Option.some.inj hEq'
    have hAliveA : ∀ j, j < ((evenBits π).take m).length →
        (A.replay A.init baseA)[j]? =
          some (.send ((((evenBits π).take m)[j]?).getD false)) := by
      intro j hj
      have hidx : 2 * j < π.length := by simp at hj ⊢; omega
      have hjBase : j < baseA.length := by simp [baseA, hOddLen]; omega
      have hval : (evenBits π)[j]? = some π[2 * j] := by
        apply List.getElem?_eq_some_iff.mpr
        exact ⟨by omega, getElem_evenBits π j hidx⟩
      have hfull := hAsend j hidx
      rw [replay_append_getElem_of_lt A A.init baseA padA j hjBase]
        at hfull
      have htake : ((evenBits π).take m)[j]? = some π[2 * j] := by
        have hjm : j < m := by simpa [hEvenLen] using hj
        rw [List.getElem?_take_of_lt hjm]
        exact hval
      simpa [baseA, htake] using hfull
    have hAliveB : ∀ j, j < (oddBits π).length →
        (B.replay B.init (((evenBits π).take m).map some))[j]? =
          some (.send (((oddBits π)[j]?).getD false)) := by
      intro j hj
      have hidx : 2 * j + 1 < π.length := by simp [hOddLen] at hj ⊢; omega
      have hjBase : j < baseB.length := by simp [baseB, hEvenLen]; omega
      have hval : (oddBits π)[j]? = some π[2 * j + 1] := by
        apply List.getElem?_eq_some_iff.mpr
        exact ⟨hj, getElem_oddBits π j hidx⟩
      let preB := ((evenBits π).take m).map some
      let sufB := ((evenBits π).drop m).map some ++ padB
      have hdecomp : preB ++ sufB = eventsB := by
        change ((evenBits π).take m).map some ++
          (((evenBits π).drop m).map some ++ padB) =
          ((evenBits π).map some) ++ padB
        rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
      have hfull := hBsend j hidx
      change (B.replay B.init eventsB)[j]? = _ at hfull
      rw [← hdecomp] at hfull
      have hjm : j < m := by simpa [hOddLen] using hj
      have hlenPre : preB.length = m := by simp [preB, hEvenLen]
      have hjPre : j < preB.length := by omega
      rw [replay_append_getElem_of_lt B B.init preB sufB j hjPre]
        at hfull
      simpa [preB, hval] using hfull
    have hTakeEvenLen : ((evenBits π).take m).length = m := by simp [hEvenLen]
    have hLive := stepRun_of_consistent_livePairs A B ((evenBits π).take m)
      (oddBits π) none [] (r + 4) A.init B.init (by simp [hOddLen, hTakeEvenLen]) hAliveA hAliveB
    have hLive' : stepRunAux A B (2 * m + (r + 4)) A.init none B.init none true none [] =
        stepRunAux A B (r + 4) sA none sB none true
          (stepRun_of_consistent_pending none (oddBits π))
          (π.take (2 * m)) := by
      simpa [hTakeEvenLen, sA, sB, hEvenLen, hOddLen,
        weave_evenBits_oddBits_take π m hlen] using hLive
    have hAtailSend' : ∀ i < r, ∃ b,
        (A.replay (A.step sA (stepRun_of_consistent_pending none (oddBits π))).1 padA)[i]? =
          some (.send b) := by
      intro i hi
      simpa [sA, hAstate] using hAtailSend i hi
    have hAtailHalt' :
        (A.replay (A.step sA (stepRun_of_consistent_pending none (oddBits π))).1 padA)[r]? =
          some (.halt outA) := by
      simpa [sA, hAstate] using hAtailHalt
    have hfinish := stepRun_of_consistent_oddFinish A B sA sB
      (stepRun_of_consistent_pending none (oddBits π)) π[2 * m] outA outB
      (π.take (2 * m)) r boundA hAaction hBaction hr hAtailSend' hAtailHalt'
    have hkBeq : kB = m := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hsend := hBsend kB (by omega)
        rw [hBhalt] at hsend
        simp at hsend
      · have hsend := hBpre m hgt
        rw [hBterm] at hsend
        rcases hsend with ⟨b, hb⟩
        simp at hb
    have hπFinal : π.take (2 * m) ++ [π[2 * m]] = π := by
      exact take_append_last_eq π (2 * m) (by omega)
    have hExact : stepRun A B (m + kA + 3) = some (π, outA, outB) := by
      have hfuelEq : 2 * m + (r + 4) = m + kA + 3 := by rw [hkAeq]; omega
      unfold stepRun
      rw [← hfuelEq]
      exact hLive'.trans (by simpa [hπFinal] using hfinish)
    apply stepRun_mono hExact
    omega

private theorem party_run_budget_state
    (d : PartyDesc) (x : List ℕ) (t : ℕ) (ps : PartyState) (ev : Option Bool)
    (hused : ps.used ≤ t) :
    let start : PartyState :=
      { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
    let q : PartyState := partyRun d x (t - ps.used) start
    q.used ≤ t ∧
      (q.cfg.state = none → ps.used + 1 ≤ q.used) ∧
      (q.cfg.state = some 1 → ps.used + 1 ≤ q.used) ∧
      (q.cfg.state = some 2 → ps.used + 1 ≤ q.used) ∧
      (∀ n, q.cfg.state = some n → n ≠ 1 → n ≠ 2 → q.used = t) := by
  dsimp only
  let start : PartyState :=
    { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
  let fuel := t - ps.used
  let q : PartyState := partyRun d x fuel start
  have hrun := used_partyRun_le d x fuel start
  have hbudget : ps.used + fuel ≤ t := by
    dsimp [fuel]
    omega
  have hqlo : ps.used ≤ q.used := by
    simpa [q, start] using hrun.1
  have hqhi : q.used ≤ t := by
    have h := (show q.used ≤ start.used + fuel by simpa [q, start] using hrun.2)
    simpa [start] using h.trans hbudget
  have hpos (hs : q.cfg.state = none ∨ q.cfg.state = some 1 ∨ q.cfg.state = some 2) :
      1 ≤ fuel := by
    by_contra hnot
    have hfuel : fuel = 0 := by omega
    have hresume : q.cfg.state = some (resumeState ev) := by
      simp [q, start, hfuel, partyRun]
    rcases hs with hs | hs | hs
    · rw [hs] at hresume
      cases ev with
      | none => simp [resumeState] at hresume
      | some b => cases b <;> simp [resumeState] at hresume
    · rw [hs] at hresume
      cases ev with
      | none => simp [resumeState] at hresume
      | some b => cases b <;> simp [resumeState] at hresume
    · rw [hs] at hresume
      cases ev with
      | none => simp [resumeState] at hresume
      | some b => cases b <;> simp [resumeState] at hresume
  change q.used ≤ t ∧ _
  refine ⟨hqhi, ?_, ?_, ?_, ?_⟩
  · intro hs
    have h := used_partyRun_resumeState_pos d x (hpos (Or.inl hs)) ps ev
    simpa [q, start, fuel] using h
  · intro hs
    have h := used_partyRun_resumeState_pos d x (hpos (Or.inr (Or.inl hs))) ps ev
    simpa [q, start, fuel] using h
  · intro hs
    have h := used_partyRun_resumeState_pos d x (hpos (Or.inr (Or.inr hs))) ps ev
    simpa [q, start, fuel] using h
  · intro n hs hn1 hn2
    have hstate : isHandoffState q.cfg.state = false := by
      change q.cfg.state = some n at hs
      simp [hs, isHandoffState, hn1, hn2]
    have h := used_partyRun_of_not_isHandoffState d x fuel start hstate
    have hqeq : q.used = ps.used + fuel := by
      simpa [q, start] using h.1
    have hfu : ps.used + fuel = t := by
      dsimp [fuel]
      omega
    exact hqeq.trans hfu

private theorem step_stuck_at_budget
    (d : PartyDesc) (x : List ℕ) (t : ℕ) (ps : PartyState) (ev : Option Bool)
    (hused : ps.used = t) :
    ((d.toPartyStep x t).step ps ev).2 = .stuck ∧
      ((d.toPartyStep x t).step ps ev).1.used = t := by
  cases ev with
  | none => simp [PartyDesc.toPartyStep, hused, partyRun, resumeState]
  | some b => cases b <;>
      simp [PartyDesc.toPartyStep, hused, partyRun, resumeState]

private theorem replay_no_halt_at_budget
    (d : PartyDesc) (x : List ℕ) (t : ℕ) (ps : PartyState) (evs : List (Option Bool))
    (hused : ps.used = t) :
    List.findSome? PartyAct.haltOut? ((d.toPartyStep x t).replay ps evs) = none := by
  induction evs generalizing ps with
  | nil => rfl
  | cons ev evs ih =>
      have hstep := step_stuck_at_budget
        d x t ps ev hused
      have htail := ih ((d.toPartyStep x t).step ps ev).1 hstep.2
      simpa [PartyStep.replay, PartyAct.haltOut?, hstep.1] using htail

private theorem replay_firstHalt_of_findSome
    (d : PartyDesc) (x : List ℕ) (t : ℕ) (ps : PartyState) (evs : List (Option Bool))
    (out : List Bool) (hused : ps.used ≤ t)
    (hfind : List.findSome? PartyAct.haltOut? ((d.toPartyStep x t).replay ps evs) = some out) :
    ∃ k, ps.used + k + 1 ≤ t ∧
      ((d.toPartyStep x t).replay ps evs)[k]? = some (.halt out) ∧
      ∀ i < k, ∃ b, ((d.toPartyStep x t).replay ps evs)[i]? = some (.send b) := by
  induction evs generalizing ps with
  | nil => simp [PartyStep.replay] at hfind
  | cons ev evs ih =>
      let start : PartyState :=
        { ps with cfg := { ps.cfg with state := some (resumeState ev) } }
      let q := partyRun d x (t - ps.used) start
      let P := d.toPartyStep x t
      have hprops := party_run_budget_state
        d x t ps ev hused
      rcases hprops with ⟨hqused, hnone, hone, htwo, hstuck⟩
      have hqused' : q.used ≤ t := by simpa [q, start] using hqused
      cases hs : q.cfg.state with
      | none =>
          have hprogress : ps.used + 1 ≤ q.used := by
            have hs' :
                (partyRun d x (t - ps.used) start).cfg.state = none := by
              simpa [q, start] using hs
            have h := hnone hs'
            simpa [q, start] using h
          have hstep : P.step ps ev = (q, .halt (q.out.map (· != 0))) := by
            simp [P, PartyDesc.toPartyStep, q, start, hs]
          have hacts : P.replay ps (ev :: evs) =
              .halt (q.out.map (· != 0)) :: P.replay q evs := by
            simp [PartyStep.replay, hstep]
          have hfind' := hfind
          rw [hacts] at hfind'
          rw [List.findSome?_cons_of_isSome (by simp [PartyAct.haltOut?])] at hfind'
          have hout : q.out.map (· != 0) = out := by
            simpa [PartyAct.haltOut?] using hfind'
          refine ⟨0, ?_, ?_, ?_⟩
          · omega
          · rw [hacts]
            simp [hout]
          · intro i hi
            omega
      | some n =>
          by_cases hn1 : n = 1
          · subst n
            have hprogress : ps.used + 1 ≤ q.used := by
              have hs' :
                  (partyRun d x (t - ps.used) start).cfg.state = some 1 := by
                simpa [q, start] using hs
              have h := hone hs'
              simpa [q, start] using h
            have hstep : P.step ps ev = (q, .send false) := by
              simp [P, PartyDesc.toPartyStep, q, start, hs]
            have hacts : P.replay ps (ev :: evs) = .send false :: P.replay q evs := by
              simp [PartyStep.replay, hstep]
            have hfind' := hfind
            rw [hacts] at hfind'
            rw [List.findSome?_cons_of_isNone (by simp [PartyAct.haltOut?])] at hfind'
            obtain ⟨k, hk, hhalt, hprior⟩ := ih q hqused' hfind'
            refine ⟨k + 1, ?_, ?_, ?_⟩
            · omega
            · rw [hacts]
              simpa only [List.getElem?_cons_succ] using hhalt
            · intro i hi
              cases i with
              | zero => exact ⟨false, by rw [hacts]; simp⟩
              | succ i =>
                  have hi' : i < k := by omega
                  obtain ⟨b, hb⟩ := hprior i hi'
                  exact ⟨b, by rw [hacts]; simpa only [List.getElem?_cons_succ] using hb⟩
          · by_cases hn2 : n = 2
            · subst n
              have hprogress : ps.used + 1 ≤ q.used := by
                have hs' :
                    (partyRun d x (t - ps.used) start).cfg.state = some 2 := by
                  simpa [q, start] using hs
                have h := htwo hs'
                simpa [q, start] using h
              have hstep : P.step ps ev = (q, .send true) := by
                simp [P, PartyDesc.toPartyStep, q, start, hs]
              have hacts : P.replay ps (ev :: evs) = .send true :: P.replay q evs := by
                simp [PartyStep.replay, hstep]
              have hfind' := hfind
              rw [hacts] at hfind'
              rw [List.findSome?_cons_of_isNone (by simp [PartyAct.haltOut?])] at hfind'
              obtain ⟨k, hk, hhalt, hprior⟩ := ih q hqused' hfind'
              refine ⟨k + 1, ?_, ?_, ?_⟩
              · omega
              · rw [hacts]
                simpa only [List.getElem?_cons_succ] using hhalt
              · intro i hi
                cases i with
                | zero => exact ⟨true, by rw [hacts]; simp⟩
                | succ i =>
                    have hi' : i < k := by omega
                    obtain ⟨b, hb⟩ := hprior i hi'
                    exact ⟨b, by rw [hacts]; simpa only [List.getElem?_cons_succ] using hb⟩
            · have hstep : P.step ps ev = (q, .stuck) := by
                simp [P, PartyDesc.toPartyStep, q, start, hs]
              have hacts : P.replay ps (ev :: evs) = .stuck :: P.replay q evs := by
                simp [PartyStep.replay, hstep]
              have hfind' := hfind
              rw [hacts] at hfind'
              rw [List.findSome?_cons_of_isNone (by simp [PartyAct.haltOut?])] at hfind'
              have hqeq : q.used = t := by
                have hs' :
                    (partyRun d x (t - ps.used) start).cfg.state = some n := by
                  simpa [q, start] using hs
                have h := hstuck n hs' hn1 hn2
                simpa [q, start] using h
              have hno := replay_no_halt_at_budget
                d x t q evs hqeq
              rw [hno] at hfind'
              simp at hfind'

/-- In a replay of a description with budget `t`, a first halt occurs within the budget and all
earlier actions are sends. -/
private theorem replay_halt_before_budget
    (d : PartyDesc) (x : List ℕ) (t : ℕ) (evs : List (Option Bool)) (out : List Bool)
    (hfind : List.findSome? PartyAct.haltOut?
      ((d.toPartyStep x t).replay (d.toPartyStep x t).init evs) = some out) :
    ∃ k < t,
      ((d.toPartyStep x t).replay (d.toPartyStep x t).init evs)[k]? =
        some (.halt out) ∧
      ∀ i < k, ∃ b,
        ((d.toPartyStep x t).replay (d.toPartyStep x t).init evs)[i]? =
          some (.send b) := by
  obtain ⟨k, hk, hhalt, hprior⟩ :=
    replay_firstHalt_of_findSome
      d x t (d.toPartyStep x t).init evs out (by simp [PartyDesc.toPartyStep]) hfind
  exact ⟨k, by omega, hhalt, hprior⟩

/-- A replay with a halt at index `k` and sends before it has that halt as its first halting
action. -/
private theorem findSome_halt_of_halt_prefix
    {acts : List PartyAct} {k : ℕ} {out : List Bool}
    (hhalt : acts[k]? = some (.halt out))
    (hsend : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    List.findSome? PartyAct.haltOut? acts = some out := by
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

/-- The per-party replay trace of a successful run gives Alice consistency with the transcript at
her description's budget. -/
private theorem alice_consistent_of_stepRun
    (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) (π x y : List Bool)
    (h : stepRun (dA.toPartyStep xA t) (dB.toPartyStep xB t) (4 * t + 4) =
      some (π, x, y)) :
    aliceConsistentWith (dA.toPartyStep xA t) t π := by
  let P := dA.toPartyStep xA t
  let evs := none :: (oddBits π).map some
  let actsRaw := P.replay P.init evs
  let actsShort := P.replay P.init (evs ++ List.replicate t none)
  let actsLong := P.replay P.init (evs ++ List.replicate (4 * t + 4) none)
  have hrawLen : evs.length = 1 + π.length / 2 := by
    simp [evs, length_oddBits]
    omega
  have hshortRaw : actsShort =
      actsRaw ++ P.replay (P.replayState P.init evs) (List.replicate t none) := by
    simp only [actsShort, actsRaw, evs]
    exact P.replay_append P.init evs (List.replicate t none)
  have hpad : List.replicate (4 * t + 4) (none : Option Bool) =
      List.replicate t none ++ List.replicate (3 * t + 4) none := by
    rw [show 4 * t + 4 = t + (3 * t + 4) by omega, List.replicate_add]
  have hevents : evs ++ List.replicate (4 * t + 4) none =
      (evs ++ List.replicate t none) ++ List.replicate (3 * t + 4) none := by
    calc
      evs ++ List.replicate (4 * t + 4) none =
          evs ++ (List.replicate t none ++ List.replicate (3 * t + 4) none) := by rw [hpad]
      _ = (evs ++ List.replicate t none) ++ List.replicate (3 * t + 4) none :=
        (List.append_assoc ..).symm
  have hlong : P.replay P.init (evs ++ List.replicate (4 * t + 4) none) = actsShort ++
      P.replay (P.replayState P.init (evs ++ List.replicate t none))
        (List.replicate (3 * t + 4) none) := by
    rw [hevents, P.replay_append]
  have htrace := stepRun_trace h (4 * t + 4) (by omega)
  have hsendLong : ∀ j (hj : 2 * j < π.length),
      actsLong[j]? = some (.send π[2 * j]) := by
    simpa [actsLong, P, evs] using htrace.1
  have hfindLong : List.findSome? PartyAct.haltOut? actsLong = some x := by
    change List.findSome? (fun a => match a with
      | .halt o => some o
      | _ => none) actsLong = some x
    exact htrace.2.2.1
  obtain ⟨k, hkt, hhaltLong, hpriorLong⟩ :=
    replay_halt_before_budget dA xA t
      (evs ++ List.replicate (4 * t + 4) none) x hfindLong
  have hshortLen : actsShort.length = evs.length + t := by
    simp [actsShort, P, evs, PartyStep.length_replay]
    omega
  have hkshort : k < actsShort.length := by rw [hshortLen]; omega
  have hhaltShort : actsShort[k]? = some (.halt x) := by
    change (P.replay P.init (evs ++ List.replicate (4 * t + 4) none))[k]? =
      some (.halt x) at hhaltLong
    rw [hlong, List.getElem?_append_left hkshort] at hhaltLong
    exact hhaltLong
  have hpriorShort : ∀ i < k, ∃ b, actsShort[i]? = some (.send b) := by
    intro i hi
    obtain ⟨b, hprior⟩ := hpriorLong i hi
    change (P.replay P.init (evs ++ List.replicate (4 * t + 4) none))[i]? =
      some (.send b) at hprior
    rw [hlong, List.getElem?_append_left (by omega : i < actsShort.length)] at hprior
    exact ⟨b, hprior⟩
  have hsendShort : ∀ j (hj : 2 * j < π.length),
      actsShort[j]? = some (.send π[2 * j]) := by
    intro j hj
    have hsend := hsendLong j hj
    change (P.replay P.init (evs ++ List.replicate (4 * t + 4) none))[j]? =
      some (.send π[2 * j]) at hsend
    rw [hlong, List.getElem?_append_left (by
      rw [hshortLen]
      simp [hrawLen]
      omega)] at hsend
    exact hsend
  have hevenHalt :
      π.length % 2 = 0 →
        actsShort[π.length / 2]? =
          some (.halt (List.findSome? PartyAct.haltOut? actsShort |>.getD [])) := by
    intro heven
    have hfirst := (stepRun_firstHalt h).1 heven
    have hrawIndex : π.length / 2 < actsRaw.length := by
      rw [PartyStep.length_replay, hrawLen]
      omega
    have hhaltParity : actsShort[π.length / 2]? = some (.halt x) := by
      rw [hshortRaw, List.getElem?_append_left hrawIndex]
      simpa [actsRaw, P, evs] using hfirst
    have hpriorParity : ∀ i < π.length / 2, ∃ b, actsShort[i]? = some (.send b) := by
      intro i hi
      exact ⟨π[2 * i], hsendShort i (by omega)⟩
    have hfirstParity := findSome_halt_of_halt_prefix
      hhaltParity hpriorParity
    rw [hfirstParity]
    simpa
  exact ⟨hsendShort, hevenHalt, ⟨k, by omega, x, hhaltShort, hpriorShort⟩⟩

/-- The per-party replay trace of a successful run gives Bob consistency with the transcript at
his description's budget. -/
private theorem bob_consistent_of_stepRun
    (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) (π x y : List Bool)
    (h : stepRun (dA.toPartyStep xA t) (dB.toPartyStep xB t) (4 * t + 4) =
      some (π, x, y)) :
    bobConsistentWith (dB.toPartyStep xB t) t π := by
  let P := dB.toPartyStep xB t
  let evs := (evenBits π).map some
  let actsRaw := P.replay P.init evs
  let actsShort := P.replay P.init (evs ++ List.replicate t none)
  let actsLong := P.replay P.init (evs ++ List.replicate (4 * t + 4) none)
  have hrawLen : evs.length = (π.length + 1) / 2 := by
    simp [evs, length_evenBits]
  have hshortRaw : actsShort =
      actsRaw ++ P.replay (P.replayState P.init evs) (List.replicate t none) := by
    simp only [actsShort, actsRaw, evs]
    exact P.replay_append P.init evs (List.replicate t none)
  have hpad : List.replicate (4 * t + 4) (none : Option Bool) =
      List.replicate t none ++ List.replicate (3 * t + 4) none := by
    rw [show 4 * t + 4 = t + (3 * t + 4) by omega, List.replicate_add]
  have hevents : evs ++ List.replicate (4 * t + 4) none =
      (evs ++ List.replicate t none) ++ List.replicate (3 * t + 4) none := by
    calc
      evs ++ List.replicate (4 * t + 4) none =
          evs ++ (List.replicate t none ++ List.replicate (3 * t + 4) none) := by rw [hpad]
      _ = (evs ++ List.replicate t none) ++ List.replicate (3 * t + 4) none :=
        (List.append_assoc ..).symm
  have hlong : P.replay P.init (evs ++ List.replicate (4 * t + 4) none) = actsShort ++
      P.replay (P.replayState P.init (evs ++ List.replicate t none))
        (List.replicate (3 * t + 4) none) := by
    rw [hevents, P.replay_append]
  have htrace := stepRun_trace h (4 * t + 4) (by omega)
  have hsendLong : ∀ j (hj : 2 * j + 1 < π.length),
      actsLong[j]? = some (.send π[2 * j + 1]) := by
    simpa [actsLong, P, evs] using htrace.2.1
  have hfindLong : List.findSome? PartyAct.haltOut? actsLong = some y := by
    change List.findSome? (fun a => match a with
      | .halt o => some o
      | _ => none) actsLong = some y
    exact htrace.2.2.2
  obtain ⟨k, hkt, hhaltLong, hpriorLong⟩ :=
    replay_halt_before_budget dB xB t
      (evs ++ List.replicate (4 * t + 4) none) y hfindLong
  have hshortLen : actsShort.length = evs.length + t := by
    simp [actsShort, P, evs, PartyStep.length_replay]
  have hkshort : k < actsShort.length := by rw [hshortLen]; omega
  have hhaltShort : actsShort[k]? = some (.halt y) := by
    change (P.replay P.init (evs ++ List.replicate (4 * t + 4) none))[k]? =
      some (.halt y) at hhaltLong
    rw [hlong, List.getElem?_append_left hkshort] at hhaltLong
    exact hhaltLong
  have hpriorShort : ∀ i < k, ∃ b, actsShort[i]? = some (.send b) := by
    intro i hi
    obtain ⟨b, hprior⟩ := hpriorLong i hi
    change (P.replay P.init (evs ++ List.replicate (4 * t + 4) none))[i]? =
      some (.send b) at hprior
    rw [hlong, List.getElem?_append_left (by omega : i < actsShort.length)] at hprior
    exact ⟨b, hprior⟩
  have hsendShort : ∀ j (hj : 2 * j + 1 < π.length),
      actsShort[j]? = some (.send π[2 * j + 1]) := by
    intro j hj
    have hsend := hsendLong j hj
    change (P.replay P.init (evs ++ List.replicate (4 * t + 4) none))[j]? =
      some (.send π[2 * j + 1]) at hsend
    rw [hlong, List.getElem?_append_left (by
      rw [hshortLen]
      simp [hrawLen]
      omega)] at hsend
    exact hsend
  have hoddHalt :
      π.length % 2 = 1 →
        actsShort[π.length / 2]? =
          some (.halt (List.findSome? PartyAct.haltOut? actsShort |>.getD [])) := by
    intro hodd
    have hfirst := (stepRun_firstHalt h).2 hodd
    have hrawIndex : π.length / 2 < actsRaw.length := by
      rw [PartyStep.length_replay, hrawLen]
      omega
    have hhaltParity : actsShort[π.length / 2]? = some (.halt y) := by
      rw [hshortRaw, List.getElem?_append_left hrawIndex]
      simpa [actsRaw, P, evs] using hfirst
    have hpriorParity : ∀ i < π.length / 2, ∃ b, actsShort[i]? = some (.send b) := by
      intro i hi
      exact ⟨π[2 * i + 1], hsendShort i (by omega)⟩
    have hfirstParity := findSome_halt_of_halt_prefix
      hhaltParity hpriorParity
    rw [hfirstParity]
    simpa
  exact ⟨hsendShort, hoddHalt, ⟨k, by omega, y, hhaltShort, hpriorShort⟩⟩

/-- Rectangle characterization: the interaction of two descriptions with budget `t` produces the
transcript `π` if and only if each activation party is separately consistent with `π` within `t`
extra empty events. -/
theorem toPartyStep_consistent_iff (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (t : ℕ) (π : List Bool) :
    ((∃ x y, jointRunFor dA xA dB xB t = some (π, x, y)) ↔
      aliceConsistentWith (dA.toPartyStep xA t) t π ∧
      bobConsistentWith (dB.toPartyStep xB t) t π) := by
  let A := dA.toPartyStep xA t
  let B := dB.toPartyStep xB t
  constructor
  · rintro ⟨x, y, hjoint⟩
    have hrun : stepRun A B (4 * t + 4) = some (π, x, y) := by
      rw [← jointRunFor_eq_stepRun]
      exact hjoint
    exact ⟨alice_consistent_of_stepRun dA xA dB xB t π x y hrun,
      bob_consistent_of_stepRun dA xA dB xB t π x y hrun⟩
  · intro hconsistent
    rcases hconsistent with ⟨hA, hB⟩
    let outA := (List.findSome? PartyAct.haltOut?
      (A.replay A.init ((none :: (oddBits π).map some) ++ List.replicate t none))).getD []
    let outB := (List.findSome? PartyAct.haltOut?
      (B.replay B.init ((evenBits π).map some ++ List.replicate t none))).getD []
    have hrun := stepRun_of_consistent A B (boundA := t) (boundB := t)
      (fuel := 4 * t + 4) (by omega) hA hB
    refine ⟨outA, outB, ?_⟩
    rw [jointRunFor_eq_stepRun]
    simpa [A, B, outA, outB] using hrun

end Cslib.Kolmogorov

namespace Cslib.Crypto.MachineProtocol

/-- Alice's coin vectors consistent with the transcript `π` at security parameter `κ`. -/
noncomputable def aliceCoins (P : MachineProtocol) (κ : ℕ) (π : List Bool) :
    Finset (Fin (P.coinsA κ) → Bool) :=
  open Classical in
  Finset.univ.filter fun a =>
    Cslib.Kolmogorov.aliceConsistentWith
      (P.alice.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ List.ofFn a).map Turing.MultiTapeTM.Universal.eBit)
        (P.time κ))
      (P.time κ) π

/-- Bob's coin vectors consistent with the transcript `π` at security parameter `κ`. -/
noncomputable def bobCoins (P : MachineProtocol) (κ : ℕ) (π : List Bool) :
    Finset (Fin (P.coinsB κ) → Bool) :=
  open Classical in
  Finset.univ.filter fun b =>
    Cslib.Kolmogorov.bobConsistentWith
      (P.bob.toPartyStep
        ((Cslib.Kolmogorov.sdNat κ ++ List.ofFn b).map Turing.MultiTapeTM.Universal.eBit)
        (P.time κ))
      (P.time κ) π

/-- Alice's key on coins `a` given the transcript `π`: the output of her replay on Bob's bits
of `π`. -/
def aliceKeyOf (P : MachineProtocol) (κ : ℕ) (π : List Bool)
    (a : Fin (P.coinsA κ) → Bool) : List Bool :=
  let d := P.alice.toPartyStep
    ((Cslib.Kolmogorov.sdNat κ ++ List.ofFn a).map Turing.MultiTapeTM.Universal.eBit) (P.time κ)
  (d.replay d.init ((none :: (Cslib.Kolmogorov.oddBits π).map some) ++
    List.replicate (P.time κ) none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? |>.getD []

/-- Bob's key on coins `b` given the transcript `π`: the output of his replay on Alice's bits
of `π`. -/
def bobKeyOf (P : MachineProtocol) (κ : ℕ) (π : List Bool)
    (b : Fin (P.coinsB κ) → Bool) : List Bool :=
  let d := P.bob.toPartyStep
    ((Cslib.Kolmogorov.sdNat κ ++ List.ofFn b).map Turing.MultiTapeTM.Universal.eBit) (P.time κ)
  (d.replay d.init (((Cslib.Kolmogorov.evenBits π).map some) ++
    List.replicate (P.time κ) none)).findSome? Cslib.Kolmogorov.PartyAct.haltOut? |>.getD []

/-- The coin pairs producing the transcript `π` form the rectangle `aliceCoins × bobCoins`, and
on it the outcome consists of `π` and the two replay keys. -/
theorem outcome_mem_rect_iff (P : MachineProtocol) (κ : ℕ) (π : List Bool)
    (a : Fin (P.coinsA κ) → Bool) (b : Fin (P.coinsB κ) → Bool) :
    ((P.outcome κ (List.ofFn a) (List.ofFn b)).1 = π ↔
      a ∈ P.aliceCoins κ π ∧ b ∈ P.bobCoins κ π) ∧
    (a ∈ P.aliceCoins κ π → b ∈ P.bobCoins κ π →
      P.outcome κ (List.ofFn a) (List.ofFn b) = (π, P.aliceKeyOf κ π a, P.bobKeyOf κ π b)) := by
  let xA := (Cslib.Kolmogorov.sdNat κ ++ List.ofFn a).map Turing.MultiTapeTM.Universal.eBit
  let xB := (Cslib.Kolmogorov.sdNat κ ++ List.ofFn b).map Turing.MultiTapeTM.Universal.eBit
  let A := P.alice.toPartyStep xA (P.time κ)
  let B := P.bob.toPartyStep xB (P.time κ)
  have hlenA : (List.ofFn a).length = P.coinsA κ := by simp
  have hlenB : (List.ofFn b).length = P.coinsB κ := by simp
  have hrun : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB (P.time κ) =
      some (P.outcome κ (List.ofFn a) (List.ofFn b)) := by
    exact P.some_outcome_of_length hlenA hlenB
  have hconsistent := Cslib.Kolmogorov.toPartyStep_consistent_iff
    P.alice xA P.bob xB (P.time κ) π
  constructor
  · constructor
    · intro htrans
      rcases hO : P.outcome κ (List.ofFn a) (List.ofFn b) with ⟨tr, kA, kB⟩
      have htr : tr = π := by simpa [hO] using htrans
      have hjoint : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB (P.time κ) =
          some (π, kA, kB) := by
        have htmp : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB (P.time κ) =
            some (tr, kA, kB) := by simpa [hO] using hrun
        simpa [htr] using htmp
      simpa only [aliceCoins, bobCoins, Finset.mem_filter, Finset.mem_univ, true_and] using
        hconsistent.mp ⟨kA, kB, hjoint⟩
    · intro hmem
      have hA : Cslib.Kolmogorov.aliceConsistentWith A (P.time κ) π := by
        simpa only [aliceCoins, Finset.mem_filter, Finset.mem_univ, true_and] using hmem.1
      have hB : Cslib.Kolmogorov.bobConsistentWith B (P.time κ) π := by
        simpa only [bobCoins, Finset.mem_filter, Finset.mem_univ, true_and] using hmem.2
      rcases hconsistent.mpr ⟨hA, hB⟩ with ⟨kA, kB, hjoint⟩
      have hresult : P.outcome κ (List.ofFn a) (List.ofFn b) =
          (π, kA, kB) := Option.some.inj (hrun.symm.trans hjoint)
      simpa using congrArg Prod.fst hresult
  · intro hA_mem hB_mem
    have hA : Cslib.Kolmogorov.aliceConsistentWith A (P.time κ) π := by
      simpa only [aliceCoins, Finset.mem_filter, Finset.mem_univ, true_and] using hA_mem
    have hB : Cslib.Kolmogorov.bobConsistentWith B (P.time κ) π := by
      simpa only [bobCoins, Finset.mem_filter, Finset.mem_univ, true_and] using hB_mem
    have hstep := Cslib.Kolmogorov.stepRun_of_consistent A B
      (boundA := P.time κ) (boundB := P.time κ) (fuel := 4 * P.time κ + 4)
      (by omega) hA hB
    have hjoint : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB (P.time κ) =
        some (π, P.aliceKeyOf κ π a, P.bobKeyOf κ π b) := by
      rw [Cslib.Kolmogorov.jointRunFor_eq_stepRun]
      simpa only [aliceKeyOf, bobKeyOf] using hstep
    exact Option.some.inj (hrun.symm.trans hjoint)

/-- A clocked joint step preserves the bound of output length by steps used and the per-party
step budget. -/
private theorem jointStep_preserves_key_length_bound
    (dA : Cslib.Kolmogorov.PartyDesc) (xA : List ℕ)
    (dB : Cslib.Kolmogorov.PartyDesc) (xB : List ℕ) (t : ℕ)
    (c : Cslib.Kolmogorov.JointCfg)
    (ha : c.alice.out.length ≤ c.alice.used) (hb : c.bob.out.length ≤ c.bob.used)
    (hua : c.alice.used ≤ t) (hub : c.bob.used ≤ t) :
    (Cslib.Kolmogorov.jointStep dA xA dB xB t c).alice.out.length ≤
        (Cslib.Kolmogorov.jointStep dA xA dB xB t c).alice.used ∧
      (Cslib.Kolmogorov.jointStep dA xA dB xB t c).bob.out.length ≤
        (Cslib.Kolmogorov.jointStep dA xA dB xB t c).bob.used ∧
      (Cslib.Kolmogorov.jointStep dA xA dB xB t c).alice.used ≤ t ∧
      (Cslib.Kolmogorov.jointStep dA xA dB xB t c).bob.used ≤ t := by
  cases hto : c.timedOut with
  | true =>
    simpa [Cslib.Kolmogorov.jointStep, hto] using
      And.intro ha (And.intro hb (And.intro hua hub))
  | false =>
    cases hact : c.aliceActive with
    | false =>
      cases hs : c.bob.cfg.state with
      | none =>
          simp [Cslib.Kolmogorov.jointStep, hto, hact, hs]; split_ifs <;> simp_all
      | some n =>
        by_cases hn1 : n = 1
        · subst n
          simp [Cslib.Kolmogorov.jointStep, hto, hact, hs]; split_ifs <;> simp_all
        · by_cases hn2 : n = 2
          · subst n
            simp [Cslib.Kolmogorov.jointStep, hto, hact, hs]; split_ifs <;> simp_all
          · by_cases hu : c.bob.used = t
            · simp [Cslib.Kolmogorov.jointStep, hto, hact, hs, hu]; omega
            · have hlt : c.bob.used < t := by omega
              have ho : (Universal.step dB xB c.bob.cfg).2.toList.length ≤ 1 := by
                cases Universal.step dB xB c.bob.cfg with
                | mk cfg out => cases out <;> simp
              simp [Cslib.Kolmogorov.jointStep, hto, hact, hs, hu, List.length_append]
              omega
    | true =>
      cases hs : c.alice.cfg.state with
      | none =>
          simp [Cslib.Kolmogorov.jointStep, hto, hact, hs]; split_ifs <;> simp_all
      | some n =>
        by_cases hn1 : n = 1
        · subst n
          simp [Cslib.Kolmogorov.jointStep, hto, hact, hs]; split_ifs <;> simp_all
        · by_cases hn2 : n = 2
          · subst n
            simp [Cslib.Kolmogorov.jointStep, hto, hact, hs]; split_ifs <;> simp_all
          · by_cases hu : c.alice.used = t
            · simp [Cslib.Kolmogorov.jointStep, hto, hact, hs, hu]; omega
            · have hlt : c.alice.used < t := by omega
              have ho : (Universal.step dA xA c.alice.cfg).2.toList.length ≤ 1 := by
                cases Universal.step dA xA c.alice.cfg with
                | mk cfg out => cases out <;> simp
              simp [Cslib.Kolmogorov.jointStep, hto, hact, hs, hu, List.length_append]
              omega

/-- The clocked run from the initial configuration satisfies the output-length invariant at every
number of micro-steps. -/
private theorem jointRun_key_length_bound
    (dA : Cslib.Kolmogorov.PartyDesc) (xA : List ℕ)
    (dB : Cslib.Kolmogorov.PartyDesc) (xB : List ℕ) (t k : ℕ) :
    let c := (Cslib.Kolmogorov.jointStep dA xA dB xB t)^[k]
      (Cslib.Kolmogorov.jointInit dA dB)
    c.alice.out.length ≤ c.alice.used ∧ c.bob.out.length ≤ c.bob.used ∧
      c.alice.used ≤ t ∧ c.bob.used ≤ t := by
  induction k with
  | zero => simp [Cslib.Kolmogorov.jointInit]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact jointStep_preserves_key_length_bound
        dA xA dB xB t _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

/-- On coins of the prescribed lengths, both keys are at most as long as the step budget. -/
theorem length_keys_outcome_le_time (P : MachineProtocol) (κ : ℕ)
    {rA rB : List Bool} (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    (P.outcome κ rA rB).2.1.length ≤ P.time κ ∧ (P.outcome κ rA rB).2.2.length ≤ P.time κ := by
  let xA := (Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit
  let xB := (Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit
  let t := P.time κ
  have hcomplete : (Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB t).isSome := by
    simpa [xA, xB, t, List.map_append] using P.completes κ rA rB hA hB
  have hrun : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB t =
      some (P.outcome κ rA rB) := by
    cases hx : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB t with
    | none => simp [hx] at hcomplete
    | some o =>
        have hx' : Cslib.Kolmogorov.jointRunFor P.alice
            ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
            P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
            (P.time κ) = some o := by
          simpa [xA, xB, t] using hx
        have ho : P.outcome κ rA rB = o := by
          change (Cslib.Kolmogorov.jointRunFor P.alice
              ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
              P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
              (P.time κ)).getD ([], [], []) = o
          rw [hx']
          rfl
        rw [ho]
  let c := (Cslib.Kolmogorov.jointStep P.alice xA P.bob xB t)^[4 * t + 4]
    (Cslib.Kolmogorov.jointInit P.alice P.bob)
  have htuple :
      (c.transcript, c.alice.out.map (· != 0), c.bob.out.map (· != 0)) =
        P.outcome κ rA rB := by
    by_cases hc : !c.timedOut ∧ c.alice.cfg.state.isNone ∧ c.bob.cfg.state.isNone
    · have hsome :
          some (c.transcript, c.alice.out.map (· != 0), c.bob.out.map (· != 0)) =
            some (P.outcome κ rA rB) := by
        simpa only [Cslib.Kolmogorov.jointRunFor, c, ite_eq_left hc] using hrun
      exact Option.some.inj hsome
    · have hnone : (none : Option Cslib.Kolmogorov.Triple) =
          some (P.outcome κ rA rB) := by
        simpa only [Cslib.Kolmogorov.jointRunFor, c, ite_eq_right hc] using hrun
      cases hnone
  have hi := jointRun_key_length_bound
    P.alice xA P.bob xB t (4 * t + 4)
  change c.alice.out.length ≤ c.alice.used ∧ c.bob.out.length ≤ c.bob.used ∧
    c.alice.used ≤ t ∧ c.bob.used ≤ t at hi
  have hkeyA : (P.outcome κ rA rB).2.1 = c.alice.out.map (· != 0) := by
    simpa using (congrArg (fun z : Cslib.Kolmogorov.Triple => z.2.1) htuple).symm
  have hkeyB : (P.outcome κ rA rB).2.2 = c.bob.out.map (· != 0) := by
    simpa using (congrArg (fun z : Cslib.Kolmogorov.Triple => z.2.2) htuple).symm
  rcases hi with ⟨ha, hb, hua, hub⟩
  constructor
  · rw [hkeyA, List.length_map]
    exact ha.trans hua
  · rw [hkeyB, List.length_map]
    exact hb.trans hub

private lemma send_action_consumes_step
    (d : Cslib.Kolmogorov.PartyDesc) (x : List ℕ) (t : ℕ)
    (ps : Cslib.Kolmogorov.PartyState) (ev : Option Bool) (b : Bool)
    (hact : ((d.toPartyStep x t).step ps ev).2 = .send b) :
    ps.used + 1 ≤ ((d.toPartyStep x t).step ps ev).1.used := by
  have hpositive : 0 < t - ps.used := by
    by_contra hn
    have hz : t - ps.used = 0 := by omega
    have hnot : ((d.toPartyStep x t).step ps ev).2 ≠ .send b := by
      cases ev with
      | none => simp [Cslib.Kolmogorov.PartyDesc.toPartyStep, hz,
          Cslib.Kolmogorov.partyRun, Cslib.Kolmogorov.resumeState]
      | some b => cases b <;> simp [Cslib.Kolmogorov.PartyDesc.toPartyStep, hz,
          Cslib.Kolmogorov.partyRun, Cslib.Kolmogorov.resumeState]
    exact hnot hact
  have hbudget : 1 ≤ t - ps.used := Nat.succ_le_iff.mpr hpositive
  have hused := Cslib.Kolmogorov.used_partyRun_resumeState_pos d x hbudget ps ev
  have hfst : ((d.toPartyStep x t).step ps ev).1 =
      Cslib.Kolmogorov.partyRun d x (t - ps.used)
        { ps with cfg := { ps.cfg with state := some (Cslib.Kolmogorov.resumeState ev) } } := by
    simp only [Cslib.Kolmogorov.PartyDesc.toPartyStep]
    split <;> rfl
  simpa only [hfst] using hused

/-- In the replay of one party, each send action consumes a computing step, so the number of
sends is bounded by the party's step budget. -/
private theorem replay_send_count_le_time
    (d : Cslib.Kolmogorov.PartyDesc) (x : List ℕ) (t : ℕ)
    (evs : List (Option Bool)) :
    ((d.toPartyStep x t).replay (d.toPartyStep x t).init evs).countP
      (fun act => match act with | .send _ => true | _ => false) ≤ t := by
  let A := d.toPartyStep x t
  have hmain : ∀ (ps : Cslib.Kolmogorov.PartyState) (events : List (Option Bool)),
      ps.used ≤ t →
        (A.replay ps events).countP
          (fun act => match act with | .send _ => true | _ => false) ≤ t - ps.used := by
    intro ps events
    induction events generalizing ps with
    | nil =>
        intro _
        simp [Cslib.Kolmogorov.PartyStep.replay]
    | cons ev events ih =>
        intro hused
        rcases hstep : A.step ps ev with ⟨ps', act⟩
        have hpsEq : ps' = Cslib.Kolmogorov.partyRun d x (t - ps.used)
            { ps with cfg :=
              { ps.cfg with state := some (Cslib.Kolmogorov.resumeState ev) } } := by
          have hfst : ((d.toPartyStep x t).step ps ev).1 =
              Cslib.Kolmogorov.partyRun d x (t - ps.used)
                { ps with cfg :=
                  { ps.cfg with state := some (Cslib.Kolmogorov.resumeState ev) } } := by
            simp only [Cslib.Kolmogorov.PartyDesc.toPartyStep]
            split <;> rfl
          have hfst' : (A.step ps ev).1 = ps' := by
            simpa [A] using congrArg Prod.fst hstep
          exact hfst'.symm.trans (by simpa [A] using hfst)
        have hused' : ps'.used ≤ t := by
          rw [hpsEq]
          change (Cslib.Kolmogorov.partyRun d x (t - ps.used)
            { ps with cfg :=
              { ps.cfg with state := some (Cslib.Kolmogorov.resumeState ev) } }).used ≤ t
          calc
            _ ≤ ps.used + (t - ps.used) := (Cslib.Kolmogorov.used_partyRun_le d x (t - ps.used)
              { ps with cfg := { ps.cfg with state := some (Cslib.Kolmogorov.resumeState ev) } }).2
            _ ≤ t := by omega
        have hmono : ps.used ≤ ps'.used := by
          rw [hpsEq]
          simpa using (Cslib.Kolmogorov.used_partyRun_le d x (t - ps.used)
            { ps with cfg := { ps.cfg with state := some (Cslib.Kolmogorov.resumeState ev) } }).1
        have htail := ih ps' hused'
        cases act with
        | send b =>
            have hcost' : ps.used + 1 ≤ ((d.toPartyStep x t).step ps ev).1.used :=
              send_action_consumes_step
                d x t ps ev b (by simpa [A] using congrArg Prod.snd hstep)
            have hcost : ps.used + 1 ≤ ps'.used := by
              simpa [A, hstep] using hcost'
            have hgoal : (A.replay ps' events).countP
                (fun act => match act with | .send _ => true | _ => false) < t - ps.used := by
              omega
            simpa [Cslib.Kolmogorov.PartyStep.replay, hstep] using hgoal
        | halt out =>
            have hgoal : (A.replay ps' events).countP
                (fun act => match act with | .send _ => true | _ => false) ≤ t - ps.used := by
              omega
            simpa [Cslib.Kolmogorov.PartyStep.replay, hstep] using hgoal
        | stuck =>
            have hgoal : (A.replay ps' events).countP
                (fun act => match act with | .send _ => true | _ => false) ≤ t - ps.used := by
              omega
            simpa [Cslib.Kolmogorov.PartyStep.replay, hstep] using hgoal
  have hinit := hmain A.init evs (by simp [A, Cslib.Kolmogorov.PartyDesc.toPartyStep])
  simpa [A, Cslib.Kolmogorov.PartyDesc.toPartyStep] using hinit

/-- If the first `m` actions of a list are sends, then its count of send actions is at least
`m`. -/
private theorem send_prefix_count_le
    {acts : List Cslib.Kolmogorov.PartyAct} {m : ℕ}
    (h : ∀ j < m, ∃ b, acts[j]? = some (.send b)) :
    m ≤ acts.countP (fun act => match act with | .send _ => true | _ => false) := by
  induction m generalizing acts with
  | zero => omega
  | succ m ih =>
      cases acts with
      | nil =>
          have h0 := h 0 (by omega)
          simp at h0
      | cons a rest =>
          have h0 := h 0 (by omega)
          have ht : ∀ j < m, ∃ b, rest[j]? = some (.send b) := by
            intro j hj
            obtain ⟨b, hb⟩ := h (j + 1) (by omega)
            exact ⟨b, by simpa using hb⟩
          cases a with
          | send b =>
              have hc := ih ht
              simp
              omega
          | halt out => simp at h0
          | stuck => simp at h0

/-- On coins of the prescribed lengths, the transcript is at most twice as long as the step
budget. -/
theorem length_transcript_outcome_le_time (P : MachineProtocol) (κ : ℕ)
    {rA rB : List Bool} (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    (P.outcome κ rA rB).1.length ≤ 2 * P.time κ := by
  let t := P.time κ
  let xA := (Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit
  let xB := (Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit
  let A := P.alice.toPartyStep xA t
  let B := P.bob.toPartyStep xB t
  have hrun := MachineProtocol.some_outcome_of_length P hA hB
  have hstep : Cslib.Kolmogorov.stepRun A B (4 * t + 4) =
      some (P.outcome κ rA rB) := by
    rw [← Cslib.Kolmogorov.jointRunFor_eq_stepRun]
    exact hrun
  let π := (P.outcome κ rA rB).1
  let evsA := (none :: (Cslib.Kolmogorov.oddBits π).map some) ++
    List.replicate (4 * t + 4) none
  let actsA := A.replay A.init evsA
  have htrace := Cslib.Kolmogorov.stepRun_trace hstep (4 * t + 4) (by omega)
  have hsend : ∀ j < (π.length + 1) / 2, ∃ b, actsA[j]? = some (.send b) := by
    intro j hj
    have hj' : 2 * j < π.length := by omega
    refine ⟨π[2 * j], ?_⟩
    convert htrace.1 j hj' using 1 <;> rfl
  have hlo := send_prefix_count_le hsend
  have hhi : actsA.countP (fun act => match act with | .send _ => true | _ => false) ≤ t :=
    replay_send_count_le_time P.alice xA t evsA
  change π.length ≤ 2 * t
  have hn : π.length ≤ 2 * ((π.length + 1) / 2) := by omega
  omega

/-- The probability of a transcript is the size of its coin rectangle divided by the number of
coin pairs. -/
theorem transcript_prob_eq_card_rect (P : MachineProtocol) (κ : ℕ) (π : List Bool) :
    (((P.toKeyExchange.execute κ).map KeyExchange.Outcome.transcript) π).toReal =
      ((P.aliceCoins κ π).card * (P.bobCoins κ π).card : ℝ) / 2 ^ (P.coinsA κ + P.coinsB κ) := by
  classical
  let Γ := (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool)
  have hcard : Fintype.card Γ = 2 ^ (P.coinsA κ + P.coinsB κ) := by
    simp only [Γ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool,
      ← Nat.pow_add]
  have hcardR : (Fintype.card Γ : ℝ) = (2 : ℝ) ^ (P.coinsA κ + P.coinsB κ) := by
    exact_mod_cast hcard
  have hrectangle :
      (Finset.univ.filter fun ab : Γ =>
        (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1 = π) =
      P.aliceCoins κ π ×ˢ P.bobCoins κ π := by
    ext ab
    rcases ab with ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_product]
    exact (P.outcome_mem_rect_iff κ π a b).1
  let α := Fin (P.coinsA κ) → Bool
  let β := Fin (P.coinsB κ) → Bool
  let f : α × β → KeyExchange.Outcome (List Bool) (fun _ => List Bool) := fun ab =>
    let o := P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)
    ⟨o.1, o.2.1, o.2.2⟩
  have hexec :
      P.toKeyExchange.execute κ =
        (Cslib.Probability.PMF.uniformOfFintype (α × β)).map f := by
    change ((Cslib.BitString.uniformList (P.coinsA κ)).bind fun rA =>
      (Cslib.BitString.uniformList (P.coinsB κ)).bind fun rB =>
        PMF.pure (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
          (P.outcome κ rA rB).2.2⟩ : KeyExchange.Outcome (List Bool) (fun _ => List Bool))) = _
    change ((Cslib.Probability.PMF.uniformOfFintype α).map List.ofFn).bind
        (fun rA => ((Cslib.Probability.PMF.uniformOfFintype β).map List.ofFn).bind
          (fun rB => PMF.pure (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
            (P.outcome κ rA rB).2.2⟩ : KeyExchange.Outcome (List Bool) (fun _ => List Bool)))) = _
    simp only [PMF.bind_map, Function.comp_def]
    change (Cslib.Probability.PMF.uniformOfFintype α).bind
        (fun a => (Cslib.Probability.PMF.uniformOfFintype β).bind
          (fun b => PMF.pure (f (a, b)))) = _
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
    change (Cslib.Probability.PMF.uniformOfFintype α).bind
        (fun a => (Cslib.Probability.PMF.uniformOfFintype β).map
          (fun b => f (a, b))) =
      ((Cslib.Probability.PMF.uniformOfFintype α).bind
        (fun a => (Cslib.Probability.PMF.uniformOfFintype β).map
          (fun b => (a, b)))).map f
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  have hevent :
      (Finset.univ.filter fun ab : Γ =>
        ab ∈ f ⁻¹' KeyExchange.Outcome.transcript ⁻¹' {π}) =
      P.aliceCoins κ π ×ˢ P.bobCoins κ π := by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, f] using hrectangle
  rw [← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply,
    hexec,
    PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  rw [hevent, Finset.card_product, hcardR]
  norm_cast

/-- Pairing two successive PMF draws and mapping the result is the same as mapping the pair draw. -/
private theorem disagreement_eq_sum_rect_bind_pair_map {α β γ : Type} (p : PMF α)
    (q : PMF β) (f : α × β → γ) :
    p.bind (fun a => q.bind (fun b => PMF.pure (f (a, b)))) =
      (p.bind fun a => q.map (fun b => (a, b))).map f := by
  change p.bind (fun a => q.map (fun b => f (a, b))) =
    (p.bind fun a => q.map (fun b => (a, b))).map f
  rw [PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

/-- Machine-protocol execution is a uniform draw of its two Boolean coin vectors, mapped to the
result of the interaction. -/
private theorem disagreement_eq_sum_rect_execute_uniform (P : MachineProtocol) (κ : ℕ) :
    P.toKeyExchange.execute κ =
      (Cslib.Probability.PMF.uniformOfFintype
        ((Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool))).map
        (fun ab =>
          let o := P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)
          (⟨o.1, o.2.1, o.2.2⟩ : KeyExchange.Outcome (List Bool) (fun _ => List Bool))) := by
  classical
  let α := Fin (P.coinsA κ) → Bool
  let β := Fin (P.coinsB κ) → Bool
  let f : α × β → KeyExchange.Outcome (List Bool) (fun _ => List Bool) := fun ab =>
    let o := P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)
    ⟨o.1, o.2.1, o.2.2⟩
  change ((Cslib.Probability.PMF.uniformOfFintype α).map List.ofFn).bind
      (fun rA => ((Cslib.Probability.PMF.uniformOfFintype β).map List.ofFn).bind
        (fun rB => PMF.pure (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
          (P.outcome κ rA rB).2.2⟩ : KeyExchange.Outcome (List Bool) (fun _ => List Bool)))) = _
  simp only [PMF.bind_map, Function.comp_def]
  change (Cslib.Probability.PMF.uniformOfFintype α).bind
      (fun a => (Cslib.Probability.PMF.uniformOfFintype β).bind (fun b => PMF.pure (f (a, b)))) = _
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  exact disagreement_eq_sum_rect_bind_pair_map _ _ _

/-- The disagreement probability is the fraction of all coin-vector pairs whose outcome keys
differ. -/
private theorem disagreement_eq_sum_rect_coin_count (P : MachineProtocol) (κ : ℕ) :
    (P.toKeyExchange.disagreement κ).toReal =
      ((Finset.univ.filter fun ab : (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
        (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.1 ≠
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.2).card : ℝ) /
        Fintype.card ((Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool)) := by
  classical
  rw [KeyExchange.disagreement, disagreement_eq_sum_rect_execute_uniform,
    PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard :
      (Finset.univ.filter fun ab : (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
        ab ∈ (fun ab =>
          let o := P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)
          (⟨o.1, o.2.1, o.2.2⟩ : KeyExchange.Outcome (List Bool) (fun _ => List Bool))) ⁻¹'
            {o | o.aliceKey ≠ o.bobKey}).card =
      (Finset.univ.filter fun ab : (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
        (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.1 ≠
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.2).card := by
    congr 1
    ext ab
    simp
  rw [hcard]

/-- Partitioning disagreeing coin pairs by their transcript gives the sum of the disagreement
counts on the corresponding coin rectangles. -/
private theorem disagreement_eq_sum_rect_partition (P : MachineProtocol) (κ : ℕ) :
    ∑ π ∈ (Finset.univ.image fun ab :
        (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1),
      (((P.aliceCoins κ π ×ˢ P.bobCoins κ π).filter
        fun ab => P.aliceKeyOf κ π ab.1 ≠ P.bobKeyOf κ π ab.2).card : ℝ) =
    ((Finset.univ.filter fun ab :
      (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
        (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.1 ≠
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.2).card : ℝ) := by
  classical
  let Γ := (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool)
  let tr : Γ → List Bool := fun ab => (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1
  let bad : Finset Γ := Finset.univ.filter fun ab =>
    (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.1 ≠
      (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.2
  let transcripts := Finset.univ.image tr
  have hsum : bad.card = ∑ π ∈ transcripts, ({ab ∈ bad | tr ab = π}.card) := by
    apply Finset.card_eq_sum_card_fiberwise
    intro ab hab
    exact Finset.mem_image.mpr ⟨ab, Finset.mem_univ _, rfl⟩
  have hfiber (π : List Bool) :
      {ab ∈ bad | tr ab = π} =
        (P.aliceCoins κ π ×ˢ P.bobCoins κ π).filter
          (fun ab => P.aliceKeyOf κ π ab.1 ≠ P.bobKeyOf κ π ab.2) := by
    ext ab
    rcases ab with ⟨a, b⟩
    have h := outcome_mem_rect_iff P κ π a b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hbad, htr⟩
      have hrect := h.1.mp htr
      have hout := h.2 hrect.1 hrect.2
      exact ⟨Finset.mem_product.mpr hrect, by simpa [bad, hout] using hbad⟩
    · rintro ⟨hab, hkeys⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have htr : tr (a, b) = π := h.1.mpr ⟨ha, hb⟩
      have hout := h.2 ha hb
      exact ⟨by simpa [bad, hout] using hkeys, htr⟩
  have hreal :
      ∑ π ∈ transcripts,
        (((P.aliceCoins κ π ×ˢ P.bobCoins κ π).filter
          fun ab => P.aliceKeyOf κ π ab.1 ≠ P.bobKeyOf κ π ab.2).card : ℝ) =
        (bad.card : ℝ) := by
    calc
      _ = ∑ π ∈ transcripts, ({ab ∈ bad | tr ab = π}.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro π hπ
        rw [hfiber]
      _ = (bad.card : ℝ) := by rw [hsum]; simp
  simpa [Γ, tr, bad, transcripts] using hreal

/-- The disagreement probability is the sum over transcripts of the fraction of coin pairs in
the rectangle whose replay keys differ. -/
theorem disagreement_eq_sum_rect (P : MachineProtocol) (κ : ℕ) :
    (P.toKeyExchange.disagreement κ).toReal =
      ∑ π ∈ (Finset.univ.image fun ab : (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1),
        (((P.aliceCoins κ π ×ˢ P.bobCoins κ π).filter
            fun ab => P.aliceKeyOf κ π ab.1 ≠ P.bobKeyOf κ π ab.2).card : ℝ) /
          2 ^ (P.coinsA κ + P.coinsB κ) := by
  classical
  let Γ := (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool)
  have hdenom : Fintype.card Γ = 2 ^ (P.coinsA κ + P.coinsB κ) := by
    simp only [Γ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool,
      ← Nat.pow_add]
  have hdenomR : (Fintype.card Γ : ℝ) = (2 : ℝ) ^ (P.coinsA κ + P.coinsB κ) := by
    exact_mod_cast hdenom
  calc
    (P.toKeyExchange.disagreement κ).toReal =
        ((Finset.univ.filter fun ab : Γ =>
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.1 ≠
            (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.2).card : ℝ) /
          Fintype.card Γ := by
      simpa only [Γ] using disagreement_eq_sum_rect_coin_count P κ
    _ = ((Finset.univ.filter fun ab : Γ =>
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.1 ≠
            (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).2.2).card : ℝ) /
          2 ^ (P.coinsA κ + P.coinsB κ) := by rw [hdenomR]
    _ = (∑ π ∈ (Finset.univ.image fun ab : Γ =>
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1),
          (((P.aliceCoins κ π ×ˢ P.bobCoins κ π).filter
            fun ab => P.aliceKeyOf κ π ab.1 ≠ P.bobKeyOf κ π ab.2).card : ℝ)) /
          2 ^ (P.coinsA κ + P.coinsB κ) := by
      rw [disagreement_eq_sum_rect_partition]
    _ = ∑ π ∈ (Finset.univ.image fun ab : Γ =>
          (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1),
          (((P.aliceCoins κ π ×ˢ P.bobCoins κ π).filter
            fun ab => P.aliceKeyOf κ π ab.1 ≠ P.bobKeyOf κ π ab.2).card : ℝ) /
          2 ^ (P.coinsA κ + P.coinsB κ) := by rw [← Finset.sum_div]

end Cslib.Crypto.MachineProtocol
