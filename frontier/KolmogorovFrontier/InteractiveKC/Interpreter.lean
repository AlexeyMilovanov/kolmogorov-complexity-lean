/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.InteractiveKC.Model
public import KolmogorovFrontier.Shared.UniversalBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# A polynomial-time interpreter for clocked interacting machines

The clocked interaction of two universal descriptions with per-party budget `t` iterates a
micro-step `4 t + 4` times. This file encodes party states, joint configurations and run
parameters as bit strings, shows that one micro-step is computable in polynomial time, bounds the
encoded configuration reached after `k ≤ 4 t + 4` micro-steps by a cubic polynomial in the input
length through a size invariant, and concludes that the whole interaction, both on explicit
descriptions and on binary programs, is computable in polynomial time.

## Main definitions

* `Cslib.Kolmogorov.ePartyState`, `Cslib.Kolmogorov.eJointCfg`, `Cslib.Kolmogorov.eJointPar`:
  encodings of party states, joint configurations and run parameters.
* `Cslib.Kolmogorov.partyComputeStep`: one computing step of a party.
* `Cslib.Kolmogorov.jointStepIte`: the micro-step written with Boolean tests only.
* `Cslib.Kolmogorov.PartyInv`, `Cslib.Kolmogorov.JointInv`: size invariants.

## Main results

* `Cslib.Kolmogorov.computableInPolyTime_jointStep`: one micro-step is polynomial-time.
* `Cslib.Kolmogorov.length_eJointCfg_le_poly`: cubic bound on encoded configurations.
* `Cslib.Kolmogorov.computableInPolyTime_jointRunFor`,
  `Cslib.Kolmogorov.computableInPolyTime_interactiveRunFor`: the interaction is polynomial-time.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023.
-/

@[expose] public section

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The encoding of a party state: its configuration, its output list in unary, and the number of
steps used in unary. -/
enc_structure ePartyState : PartyState where
  cfg : eCfg, out : (encList encUnary), used : encUnary

/-- The encoding of a joint configuration, field by field. -/
enc_structure eJointCfg : JointCfg where
  alice : ePartyState, bob : ePartyState, aliceActive : encBool,
  transcript : encBits, timedOut : encBool

/-- The parameters `(dA, xA, dB, xB, t)` of a run of two descriptions. -/
abbrev JointPar : Type := PartyDesc × (List ℕ × (PartyDesc × (List ℕ × ℕ)))

/-- The encoding of run parameters: descriptions by `eDesc`, inputs and budget in unary. -/
abbrev eJointPar : JointPar ↪ List Bool :=
  encProd eDesc (encProd (encList encUnary) (encProd eDesc (encProd (encList encUnary) encUnary)))

/-- One computing step of a party: one step of its description on its input, appending the
emitted symbol (if any) to the output and counting the step. -/
def partyComputeStep (d : PartyDesc) (x : List ℕ) (p : PartyState) : PartyState :=
  let res := Turing.MultiTapeTM.Universal.step d x p.cfg
  ⟨res.1, p.out ++ res.2.elim [] (fun v => [v]), p.used + 1⟩

/-- One computing step of a party is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_partyComputeStep {α : Type} {encIn : α ↪ List Bool}
    {d : α → PartyDesc} {x : α → List ℕ} {p : α → PartyState}
    (hd : ComputableInPolyTime d encIn eDesc)
    (hx : ComputableInPolyTime x encIn (encList encUnary))
    (hp : ComputableInPolyTime p encIn ePartyState) :
    ComputableInPolyTime (fun a => partyComputeStep (d a) (x a) (p a)) encIn ePartyState := by
  have hstep : ComputableInPolyTime
      (fun a => Universal.step (d a) (x a) (p a).cfg) encIn (encProd eCfg eSym) :=
    computableInPolyTime_step.comp (g := fun a => ((d a, x a), (p a).cfg)) (by fun_prop)
  have holist : ComputableInPolyTime
      (fun a => (Universal.step (d a) (x a) (p a).cfg).2.elim ([] : List ℕ) (fun v => [v]))
      encIn (encList encUnary) := by
    have hsnd := (ComputableInPolyTime.snd eCfg eSym).comp hstep
    exact ComputableInPolyTime.optionElimWithInput hsnd (ComputableInPolyTime.const [])
      ((ComputableInPolyTime.cons encUnary).comp
        ((ComputableInPolyTime.snd encIn encUnary).prod (ComputableInPolyTime.const [])))
  unfold partyComputeStep
  dsimp only
  exact ePartyState_mk_polyTime ((ComputableInPolyTime.fst eCfg eSym).comp hstep)
    (ComputableInPolyTime.listAppend' (by fun_prop) holist) (by fun_prop)

/-- Append one bit to a transcript. -/
def snocBit (tr : List Bool) (b : Bool) : List Bool := tr ++ [b]

/-- Overwrite the state of a party's configuration by `some q`. -/
def setPartyStateVal (p : PartyState) (q : ℕ) : PartyState :=
  { p with cfg := { p.cfg with state := some q } }

/-- Assemble a joint configuration from the active party `P'` and the other party `Q'`, placing
them into the Alice and Bob fields according to whether Alice is active (`act`). -/
def packJoint (act : Bool) (P' Q' : PartyState) (act' : Bool) (tr' : List Bool) (to' : Bool) :
    JointCfg :=
  if act then ⟨P', Q', act', tr', to'⟩ else ⟨Q', P', act', tr', to'⟩

/-- Appending a bit to a transcript is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_snocBit {α : Type} {encIn : α ↪ List Bool}
    {tr : α → List Bool} {b : α → Bool}
    (htr : ComputableInPolyTime tr encIn encBits) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => snocBit (tr a) (b a)) encIn encBits :=
  ComputableInPolyTime.bitsAppend htr
    (ComputableInPolyTime.bitsCons hb (ComputableInPolyTime.const []))

/-- Overwriting the state of a party is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_setPartyStateVal {α : Type} {encIn : α ↪ List Bool}
    {p : α → PartyState} {q : α → ℕ}
    (hp : ComputableInPolyTime p encIn ePartyState) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun a => setPartyStateVal (p a) (q a)) encIn ePartyState := by
  unfold setPartyStateVal
  fun_prop

/-- Assembling a joint configuration is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_packJoint {α : Type} {encIn : α ↪ List Bool}
    {act : α → Bool} {P' Q' : α → PartyState} {act' : α → Bool}
    {tr' : α → List Bool} {to' : α → Bool}
    (hact : ComputableInPolyTime act encIn encBool)
    (hP : ComputableInPolyTime P' encIn ePartyState)
    (hQ : ComputableInPolyTime Q' encIn ePartyState)
    (hact' : ComputableInPolyTime act' encIn encBool)
    (htr : ComputableInPolyTime tr' encIn encBits)
    (hto : ComputableInPolyTime to' encIn encBool) :
    ComputableInPolyTime (fun a => packJoint (act a) (P' a) (Q' a) (act' a) (tr' a) (to' a))
      encIn eJointCfg := by
  unfold packJoint
  fun_prop

/-- The micro-step of the clocked interaction written with Boolean tests only: no pattern match
on numerals, the reserved states being tested by `isNone`, `getD 0 == 1` and `getD 0 == 2`. -/
def jointStepIte (par : JointPar) (c : JointCfg) : JointCfg :=
  let dA := par.1
  let xA := par.2.1
  let dB := par.2.2.1
  let xB := par.2.2.2.1
  let t := par.2.2.2.2
  if c.timedOut then c else
  let P := if c.aliceActive then c.alice else c.bob
  let Q := if c.aliceActive then c.bob else c.alice
  let dP := if c.aliceActive then dA else dB
  let xP := if c.aliceActive then xA else xB
  if P.cfg.state.isNone then
    if Q.cfg.state.isNone then c
    else packJoint c.aliceActive P (setPartyStateVal Q 5) (!c.aliceActive) c.transcript false
  else if P.cfg.state.getD 0 == 1 || P.cfg.state.getD 0 == 2 then
    let b := P.cfg.state.getD 0 == 2
    if Q.cfg.state.isNone then
      packJoint c.aliceActive (setPartyStateVal P 5) Q c.aliceActive c.transcript false
    else
      packJoint c.aliceActive P (setPartyStateVal Q (if b then 4 else 3))
        (!c.aliceActive) (snocBit c.transcript b) false
  else
    if P.used == t then packJoint c.aliceActive P Q c.aliceActive c.transcript true
    else packJoint c.aliceActive (partyComputeStep dP xP P) Q c.aliceActive c.transcript false

/-- The Boolean form of the micro-step agrees with the micro-step. -/
theorem jointStep_eq_jointStepIte (par : JointPar) (c : JointCfg) :
    jointStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 c = jointStepIte par c := by
  have htl : ∀ o : Option ℕ, o.toList = o.elim [] (fun v => [v]) := fun o => by cases o <;> rfl
  unfold jointStep jointStepIte partyComputeStep snocBit setPartyStateVal packJoint resumeState
  simp only [htl]
  by_cases hto : c.timedOut
  · simp [hto]
  · simp only [hto, Bool.false_eq_true, ↓reduceIte]
    rcases hst : (if c.aliceActive then c.alice else c.bob).cfg.state with
      _ | (_ | _ | _ | n) <;> simp [beq_eq_decide]

/-- One micro-step of the clocked interaction is computable in polynomial time, as a function of
the run parameters and the joint configuration. -/
theorem computableInPolyTime_jointStep :
    ComputableInPolyTime
      (fun p : JointPar × JointCfg =>
        jointStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encProd eJointPar eJointCfg) eJointCfg := by
  have hite : ComputableInPolyTime (fun p : JointPar × JointCfg => jointStepIte p.1 p.2)
      (encProd eJointPar eJointCfg) eJointCfg := by
    unfold jointStepIte
    dsimp only
    fun_prop
  exact hite.of_enc_eq fun p => congrArg eJointCfg (jointStep_eq_jointStepIte p.1 p.2)

/-- The size invariant of a party state after at most `k` micro-steps, for symbols bounded by `D`
and an input of length `X`: the configuration invariant of the universal machine, at most `k`
output symbols, each at most `D`, and at most `k` steps used. -/
structure PartyInv (D X k : ℕ) (p : PartyState) : Prop where
  cfg : Turing.MultiTapeTM.Universal.Inv D X k p.cfg
  out_len : p.out.length ≤ k
  out_val : ∀ o ∈ p.out, o ≤ D
  used_le : p.used ≤ k

/-- The size invariant of a joint configuration after `k` micro-steps: both parties satisfy the
party invariant with symbol bound `max |eDesc d| 5`, and the transcript has at most `k` bits. -/
structure JointInv (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ)
    (k : ℕ) (c : JointCfg) : Prop where
  alice : PartyInv (max (descLen dA) 5) xA.length k c.alice
  bob : PartyInv (max (descLen dB) 5) xB.length k c.bob
  tr_len : c.transcript.length ≤ k

/-- The party invariant is monotone in the step count. -/
theorem partyInv_mono {D X k k' : ℕ} {p : PartyState} (hk : k ≤ k')
    (h : PartyInv D X k p) : PartyInv D X k' p :=
  ⟨inv_mono_D le_rfl hk h.cfg, h.out_len.trans hk, h.out_val, h.used_le.trans hk⟩

/-- Setting the state of a party to `q ≤ D` preserves the party invariant, with one more step. -/
theorem partyInv_setState {D X k q : ℕ} {p : PartyState} (hq : q ≤ D)
    (h : PartyInv D X k p) : PartyInv D X (k + 1) (setPartyStateVal p q) :=
  ⟨⟨by simpa [setPartyStateVal] using hq, h.cfg.inputPos, h.cfg.tapes,
    fun t ht => ⟨(h.cfg.workTapes t ht).head.trans (Nat.le_succ k),
      (h.cfg.workTapes t ht).length.trans (by omega), (h.cfg.workTapes t ht).val⟩⟩,
   h.out_len.trans (Nat.le_succ k), h.out_val, h.used_le.trans (Nat.le_succ k)⟩

/-- A computing step preserves the party invariant, with one more step, for any symbol bound `D`
at least the description length. -/
theorem partyInv_computeStep {d : PartyDesc} {D : ℕ} (hD : descLen d ≤ D)
    {x : List ℕ} {k : ℕ} {p : PartyState} (h : PartyInv D x.length k p) :
    PartyInv D x.length (k + 1) (partyComputeStep d x p) := by
  have hstep := inv_step_of_descLen_le hD h.cfg
  unfold partyComputeStep
  dsimp only
  have hopt : (Universal.step d x p.cfg).2.elim [] (fun v => [v]) =
      (Universal.step d x p.cfg).2.toList := by
    cases (Universal.step d x p.cfg).2 <;> rfl
  rw [hopt]
  refine ⟨hstep.1, ?_, fun o ho => ?_, Nat.succ_le_succ h.used_le⟩
  · cases (Universal.step d x p.cfg).2 <;> simp <;> have := h.out_len <;> omega
  · simp only [List.mem_append, Option.mem_toList] at ho
    rcases ho with ho | ho
    · exact h.out_val o ho
    · simpa [ho] using hstep.2

/-- The initial joint configuration satisfies the joint invariant with `k = 0`. -/
theorem jointInv_init (dA : PartyDesc) (xA : List ℕ) (dB : PartyDesc) (xB : List ℕ) :
    JointInv dA xA dB xB 0 (jointInit dA dB) := by
  have hIA := inv_mono_D (Nat.le_max_left (descLen dA) 5) le_rfl (inv_init dA xA)
  have hIB := inv_mono_D (Nat.le_max_left (descLen dB) 5) le_rfl (inv_init dB xB)
  refine ⟨⟨⟨by simp [jointInit, resumeState], hIA.inputPos, hIA.tapes, hIA.workTapes⟩,
    by simp [jointInit], by simp [jointInit], by simp [jointInit]⟩,
    ⟨⟨by simp [jointInit, sendState], hIB.inputPos, hIB.tapes, hIB.workTapes⟩,
    by simp [jointInit], by simp [jointInit], by simp [jointInit]⟩,
    by simp [jointInit]⟩

/-- A micro-step preserves the joint invariant, with one more step. -/
theorem jointInv_step (par : JointPar) (k : ℕ) (c : JointCfg)
    (h : JointInv par.1 par.2.1 par.2.2.1 par.2.2.2.1 k c) :
    JointInv par.1 par.2.1 par.2.2.1 par.2.2.2.1 (k + 1)
      (jointStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 c) := by
  rw [jointStep_eq_jointStepIte]
  unfold jointStepIte
  dsimp only
  by_cases hto : c.timedOut
  · simp only [hto, ↓reduceIte]
    exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
      h.tr_len.trans (Nat.le_succ k)⟩
  simp only [hto, Bool.false_eq_true, ↓reduceIte]
  cases ha : c.aliceActive <;> simp only [Bool.false_eq_true, ↓reduceIte, packJoint]
  · split_ifs
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_setState (by omega) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_setState (by omega) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_setState (by omega) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        by simp [snocBit]; have := h.tr_len; omega⟩
    · exact ⟨partyInv_setState (by omega) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        by simp [snocBit]; have := h.tr_len; omega⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice,
        partyInv_computeStep (Nat.le_max_left _ _) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
  · split_ifs
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_setState (by omega) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_setState (by omega) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_setState (by omega) h.bob,
        by simp [snocBit]; have := h.tr_len; omega⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_setState (by omega) h.bob,
        by simp [snocBit]; have := h.tr_len; omega⟩
    · exact ⟨partyInv_mono (Nat.le_succ k) h.alice, partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩
    · exact ⟨partyInv_computeStep (Nat.le_max_left _ _) h.alice,
        partyInv_mono (Nat.le_succ k) h.bob,
        h.tr_len.trans (Nat.le_succ k)⟩

/-- The input of the joint interpreter: two descriptions, two bit-string inputs and a budget. -/
abbrev JointBitIn : Type := PartyDesc × (List Bool × (PartyDesc × (List Bool × ℕ)))

/-- The encoding of the input of the joint interpreter (budget in unary). -/
abbrev encJointBitIn : JointBitIn ↪ List Bool :=
  encProd eDesc (encProd encBits (encProd eDesc (encProd encBits encUnary)))

/-- A party state satisfying the party invariant has encoding of length at most
`2 cfgBound D X k + 1 + 2 k (2 D + 1) + 1 + k`. -/
theorem length_ePartyState_le {D X k : ℕ} {p : PartyState} (h : PartyInv D X k p) :
    (ePartyState p).length ≤ 2 * cfgBound D X k + 1 + 2 * (k * (2 * D + 1)) + 1 + k := by
  have hc := length_eCfg_le_cfgBound h.cfg
  have hout := (length_encList_le encUnary p.out (b := D) fun o ho => by
    simpa using h.out_val o ho).trans (Nat.mul_le_mul_right (2 * D + 1) h.out_len)
  have hu := h.used_le
  simp only [ePartyState_apply, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Cubic bound on encoded configurations: for an input `(dA, wA, dB, wB, t)` and `k ≤ 4 t + 4`,
a joint configuration satisfying the invariant after `k` micro-steps has encoding of length at
most `4000 (ℓ + 6)^3`, where `ℓ` is the length of the encoded input. -/
theorem length_eJointCfg_le_poly (inp : JointBitIn) (k : ℕ) (hk : k ≤ 4 * inp.2.2.2.2 + 4)
    (c : JointCfg)
    (h : JointInv inp.1 (inp.2.1.map eBit) inp.2.2.1 (inp.2.2.2.1.map eBit) k c) :
    (eJointCfg c).length ≤ 4000 * ((encJointBitIn inp).length + 6) ^ 3 := by
  set N := (encJointBitIn inp).length + 6
  have hN6 : 6 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hDA : max (descLen inp.1) 5 ≤ N := by
    simp only [N, encJointBitIn, length_encProd, descLen]; omega
  have hDB : max (descLen inp.2.2.1) 5 ≤ N := by
    simp only [N, encJointBitIn, length_encProd, descLen]; omega
  have hxA : (inp.2.1.map eBit).length ≤ N := by
    simp only [N, encJointBitIn, length_encProd, List.length_map, encBits_apply]; omega
  have hxB : (inp.2.2.2.1.map eBit).length ≤ N := by
    simp only [N, encJointBitIn, length_encProd, List.length_map, encBits_apply]; omega
  have hkN : k ≤ 4 * N := by
    simp only [N, encJointBitIn, length_encProd, encUnary_apply, List.length_replicate] at hk ⊢
    omega
  have hA := length_ePartyState_le h.alice
  have hB := length_ePartyState_le h.bob
  have htr := h.tr_len
  have hcfgA : cfgBound (max (descLen inp.1) 5) (inp.2.1.map eBit).length k ≤ 400 * N ^ 3 := by
    have htape : tapeBound (max (descLen inp.1) 5) k ≤ 140 * N ^ 2 := by
      unfold tapeBound; nlinarith
    have hmul : max (descLen inp.1) 5 * (2 * tapeBound (max (descLen inp.1) 5) k + 1) ≤
        N * (281 * N ^ 2) := Nat.mul_le_mul hDA (by nlinarith)
    unfold cfgBound; nlinarith
  have hcfgB : cfgBound (max (descLen inp.2.2.1) 5) (inp.2.2.2.1.map eBit).length k ≤
      400 * N ^ 3 := by
    have htape : tapeBound (max (descLen inp.2.2.1) 5) k ≤ 140 * N ^ 2 := by
      unfold tapeBound; nlinarith
    have hmul : max (descLen inp.2.2.1) 5 * (2 * tapeBound (max (descLen inp.2.2.1) 5) k + 1) ≤
        N * (281 * N ^ 2) := Nat.mul_le_mul hDB (by nlinarith)
    unfold cfgBound; nlinarith
  have houtA : k * (2 * max (descLen inp.1) 5 + 1) ≤ 12 * N ^ 2 := by nlinarith
  have houtB : k * (2 * max (descLen inp.2.2.1) 5 + 1) ≤ 12 * N ^ 2 := by nlinarith
  have hN2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by omega)
  have hN13 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) N
  simp only [eJointCfg_apply, length_encProd, encBool_apply, encBits_apply, List.length_singleton]
  nlinarith

/-- The clocked interaction of two descriptions on bit-string inputs is computable in polynomial
time, with the budget in unary. -/
theorem computableInPolyTime_jointRunFor :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : PartyDesc × (List Bool × (PartyDesc × (List Bool × ℕ))) =>
        jointRunFor i.1 (i.2.1.map Turing.MultiTapeTM.Universal.eBit)
          i.2.2.1 (i.2.2.2.1.map Turing.MultiTapeTM.Universal.eBit) i.2.2.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary))))
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) := by
  have hpar : ComputableInPolyTime
      (fun i : JointBitIn => (i.1, (i.2.1.map eBit, (i.2.2.1, (i.2.2.2.1.map eBit, i.2.2.2.2)))))
      encJointBitIn eJointPar := by
    fun_prop
  have hcount : ComputableInPolyTime (fun i : JointBitIn => 4 * i.2.2.2.2 + 4)
      encJointBitIn encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime (fun i : JointBitIn => jointInit i.1 i.2.2.1)
      encJointBitIn eJointCfg := by
    unfold jointInit
    fun_prop
  have hstep := computableInPolyTime_jointStep
  have hloop : ComputableInPolyTime
      (fun i : JointBitIn =>
        (jointStep i.1 (i.2.1.map eBit) i.2.2.1 (i.2.2.2.1.map eBit) i.2.2.2.2)^[4 * i.2.2.2.2 + 4]
          (jointInit i.1 i.2.2.1))
      encJointBitIn eJointCfg :=
    (ComputableInPolyTime.iterateWith_spec hpar hcount hinit
      (step := fun par c => jointStep par.1 par.2.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2 c)
      hstep
      (fun i k c => JointInv i.1 (i.2.1.map eBit) i.2.2.1 (i.2.2.2.1.map eBit) k c)
      (fun i => jointInv_init _ _ _ _)
      (fun i k c _ hc =>
        jointInv_step (i.1, (i.2.1.map eBit, (i.2.2.1, (i.2.2.2.1.map eBit, i.2.2.2.2)))) k c hc)
      (size := fun i => 4000 * ((encJointBitIn i).length + 6) ^ 3)
      (PolyBounded.of_forall_le (4000 * 6 ^ 3) 3 fun i => by
        calc 4000 * ((encJointBitIn i).length + 6) ^ 3
            ≤ 4000 * (6 * ((encJointBitIn i).length + 1)) ^ 3 := by gcongr; omega
          _ = 4000 * 6 ^ 3 * ((encJointBitIn i).length + 1) ^ 3 := by ring)
      (fun i k c hk hc => length_eJointCfg_le_poly i k hk c hc)).1
  have hpost : ComputableInPolyTime
      (fun c : JointCfg =>
        if (!c.timedOut && c.alice.cfg.state.isNone && c.bob.cfg.state.isNone) then
          some (c.transcript, (c.alice.out.map (· != 0), c.bob.out.map (· != 0)))
        else none)
      eJointCfg (encSilentOption Cslib.Crypto.encBitsTriple) := by
    fun_prop
  refine (hpost.comp hloop).of_enc_eq fun i => ?_
  have hfin (c : JointCfg) :
      (if (!c.timedOut && c.alice.cfg.state.isNone && c.bob.cfg.state.isNone) then
        some (c.transcript, (c.alice.out.map (· != 0), c.bob.out.map (· != 0)))
      else none) =
      (if !c.timedOut ∧ c.alice.cfg.state.isNone ∧ c.bob.cfg.state.isNone then
        some (c.transcript, c.alice.out.map (· != 0), c.bob.out.map (· != 0))
      else none) := by
    cases c.timedOut <;> cases c.alice.cfg.state <;> cases c.bob.cfg.state <;> rfl
  exact congrArg _ (hfin _).symm

/-- The interaction of two binary programs is computable in polynomial time, with the budget in
unary. -/
theorem computableInPolyTime_interactiveRunFor :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : List Bool × (List Bool × ℕ) => interactiveRunFor i.1 i.2.1 i.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary))
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) := by
  unfold interactiveRunFor
  exact computableInPolyTime_jointRunFor.comp
    (g := fun i : List Bool × (List Bool × ℕ) =>
      (decodeDesc (Cslib.Encoding.undelimit i.1),
       (Cslib.Encoding.dropDelimited i.1,
        (decodeDesc (Cslib.Encoding.undelimit i.2.1),
         (Cslib.Encoding.dropDelimited i.2.1, i.2.2)))))
    (by fun_prop)

end Cslib.Kolmogorov
