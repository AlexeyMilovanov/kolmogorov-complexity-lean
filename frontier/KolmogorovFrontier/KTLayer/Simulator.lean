/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import CslibFrontier.Languages.Probabilistic.Iteration
public import KolmogorovFrontier.Shared.RandomAccess
public import KolmogorovFrontier.Shared.RAMeasures
public import KolmogorovFrontier.Shared.UniversalBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace

/-!
# A polynomial-time simulator for random-access descriptions

A configuration of a random-access description is represented by the tuple of its ordinary
configuration, its three query buffers and its output; the step on tuples takes the answer of an
oracle query as an explicit bit. Every reachable tuple after `k` steps has encoded length bounded
by a cubic polynomial in the length of the encoded input and `k`. Hence `t` steps under the empty
oracle form a polynomial-time loop, and under an arbitrary oracle `A` a polynomial-time oracle loop
making one membership request per step. Consequently the per-bit acceptance `raAccept A` and the
global-output oracle run `oracleUniversalTMRunFor A` are computable in polynomial time with oracle
`A`, and in plain polynomial time for the empty oracle.

## Main definitions

* `Cslib.Kolmogorov.RATuple`, `Cslib.Kolmogorov.raStepT`: configurations as tuples and their step.
* `Cslib.Kolmogorov.RAInv`: the size invariant of reachable tuples.
* `Cslib.Kolmogorov.raRunEmpty`, `Cslib.Kolmogorov.raRunQ`: the plain and the oracle loop.

## Main results

* `Cslib.Kolmogorov.computableInPolyTime_raStepT`: one step is polynomial-time.
* `Cslib.Kolmogorov.computableInPolyTime_raAccept`,
  `Cslib.Kolmogorov.computableInPolyTime_oracleUniversalTMRunFor`: the empty-oracle runs are
  polynomial-time.
* `Cslib.Kolmogorov.computableInPolyTimeWithOracle_raAccept`,
  `Cslib.Kolmogorov.computableInPolyTimeWithOracle_oracleUniversalTMRunFor`: the oracle runs are
  polynomial-time with oracle `A`.

## References

* E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*, SICOMP 35(6):1467–1493, 2006.
-/

@[expose] public section

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- A random-access configuration as a tuple: the ordinary configuration, the `desc`, `cond` and
`lang` buffers, and the output. -/
abbrev RATuple : Type := SCfg × (List Bool × (List Bool × (List Bool × List ℕ)))

/-- The encoding of random-access configuration tuples. -/
abbrev eRATuple : RATuple ↪ List Bool :=
  encProd eCfg (encProd encBits (encProd encBits (encProd encBits (encList encUnary))))

/-- The parameters of a run: the description, the random-access data, the condition, and the
sequential input. -/
abbrev RAPar : Type := RADesc × (List Bool × (List Bool × List ℕ))

/-- The encoding of run parameters. -/
abbrev eRAPar : RAPar ↪ List Bool :=
  encProd eRADesc (encProd encBits (encProd encBits (encList encUnary)))

/-- A random-access configuration as a tuple of its fields. -/
def _root_.Turing.MultiTapeTM.Universal.RAConfig.toTuple (c : RAConfig) : RATuple :=
  (c.ordinary, c.buffers .desc, c.buffers .cond, c.buffers .lang, c.output)

/-- The buffer of a channel in a tuple. -/
def bufOf (u : RATuple) : RAChannel → List Bool
  | .desc => u.2.1
  | .cond => u.2.2.1
  | .lang => u.2.2.2.1

/-- Replace the buffer of a channel in a tuple. -/
def setBuf (u : RATuple) : RAChannel → List Bool → RATuple
  | .desc, w => (u.1, w, u.2.2)
  | .cond, w => (u.1, u.2.1, w, u.2.2.2)
  | .lang, w => (u.1, u.2.1, u.2.2.1, w, u.2.2.2.2)

/-- Set the control state of a tuple to `q`. -/
def setState (u : RATuple) (q : ℕ) : RATuple := ({ u.1 with state := some q }, u.2)

/-- The answer to a query on a channel with buffer `w`, where `a` is the oracle's answer: the bit
of the data at the address `w`, the bit of the condition at `w` if the condition is enabled, or
the oracle bit if the oracle is enabled (`false` otherwise). -/
def raQueryAns (D : RADesc) (d y : List Bool) (a : Bool) : RAChannel → List Bool → Option Bool
  | .desc, w => d[ofBits w]?
  | .cond, w => if D.useCond then y[ofBits w]? else none
  | .lang, _ => some (if D.useOracle then a else false)

/-- The state after a submission with answer `ans`: `onF`, `onT` or `onB` for the answers
`false`, `true`, blank. -/
def answerState (ans : Option Bool) (onF onT onB : ℕ) : ℕ :=
  ans.elim onB fun b => if b then onT else onF

/-- One step of a random-access description on tuples, with the answer `a` of an oracle query
given explicitly. -/
def raStepT (par : RAPar) (a : Bool) (u : RATuple) : RATuple :=
  match u.1.state with
  | none => u
  | some q =>
    match par.1.extra.find? (·.1 = u.1.key par.2.2.2 q) with
    | some (_, .push ch b next) => setBuf (setState u next) ch (bufOf u ch ++ [b])
    | some (_, .submit ch onF onT onB) =>
        setBuf (setState u (answerState
          (raQueryAns par.1 par.2.1 par.2.2.1 a ch (bufOf u ch)) onF onT onB)) ch []
    | none =>
        let r := step par.1.base par.2.2.2 u.1
        (r.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2 ++ r.2.toList)

/-- The initial tuple of a description. -/
def raInitT (D : RADesc) : RATuple := (init D.base, [], [], [], [])

open Classical in
/-- The step on tuples agrees with the step on configurations, the oracle bit being membership of
the `lang` buffer in `A`. -/
theorem toTuple_step (D : RADesc) (d y : List Bool) (A : Set (List Bool)) (x : List ℕ)
    (c : RAConfig) :
    (D.step d y A x c).toTuple =
      raStepT (D, d, y, x) (decide (c.buffers .lang ∈ A)) c.toTuple := by
  classical
  cases hs : c.ordinary.state with
  | none => simp [RADesc.step, raStepT, RAConfig.toTuple, hs]
  | some q =>
    dsimp [RADesc.step, raStepT, RAConfig.toTuple]
    simp only [hs]
    generalize hFind : D.extra.find? (fun z => decide (z.1 = c.ordinary.key x q)) = f
    cases f with
    | none => rfl
    | some e =>
      rcases e with ⟨key, instr⟩
      cases instr with
      | push ch b next =>
        cases ch <;>
          simp [setBuf, setState, bufOf,
            Function.update_self, Function.update_of_ne]
      | submit ch onF onT onB =>
        cases ch with
        | desc =>
          simp only [setBuf, setState, bufOf, raQueryAns, answerState, ofBits,
            Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
            Function.update_of_ne]
          cases hAns : d[(c.buffers .desc).foldr Nat.bit 0]? with
          | none => rfl
          | some b => cases b <;> rfl
        | cond =>
          simp only [setBuf, setState, bufOf, raQueryAns, answerState, ofBits,
            ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne,
            Function.update_self]
          cases hAns : (if D.useCond then y[(c.buffers .cond).foldr Nat.bit 0]? else none) with
          | none => rfl
          | some b => cases b <;> rfl
        | lang =>
          by_cases hOracle : D.useOracle = true
          · by_cases hMem : c.buffers .lang ∈ A <;>
              simp [setBuf, setState, raQueryAns, answerState, hOracle, hMem]
          · simp [setBuf, setState, raQueryAns, answerState, hOracle]

open Classical in
/-- Clocked runs are iterates of the step on tuples. -/
theorem toTuple_runFor (D : RADesc) (d y : List Bool) (A : Set (List Bool)) (x : List ℕ)
    (t : ℕ) :
    (D.runFor d y A x t).toTuple =
      (fun u => raStepT (D, d, y, x) (decide (bufOf u .lang ∈ A)) u)^[t] (raInitT D) := by
  induction t with
  | zero =>
      simp [RADesc.runFor, RADesc.init, raInitT, RAConfig.toTuple]
  | succ t ih =>
      simp only [RADesc.runFor, Function.iterate_succ_apply']
      rw [toTuple_step]
      change
        raStepT (D, d, y, x)
            (decide (bufOf ((D.runFor d y A x t).toTuple) .lang ∈ A))
            (D.runFor d y A x t).toTuple =
          raStepT (D, d, y, x)
            (decide (bufOf
              ((fun u => raStepT (D, d, y, x) (decide (bufOf u .lang ∈ A)) u)^[t]
                (raInitT D)) .lang ∈ A))
            ((fun u => raStepT (D, d, y, x) (decide (bufOf u .lang ∈ A)) u)^[t]
              (raInitT D))
      rw [ih]

/-- Under the empty oracle, clocked runs are iterates of the step with oracle bit `false`. -/
theorem toTuple_runFor_empty (D : RADesc) (d y : List Bool) (x : List ℕ) (t : ℕ) :
    (D.runFor d y ∅ x t).toTuple = (raStepT (D, d, y, x) false)^[t] (raInitT D) := by
  simpa using (toTuple_runFor D d y ∅ x t)

/-- The oracle flag of a description is polynomial-time computable from its encoding. -/
theorem computableInPolyTime_RADesc_useOracle :
    ComputableInPolyTime RADesc.useOracle eRADesc encBool := by
  let encTuple := encProd encBool (encProd encBool
    (encProd (encList (encProd eKey eRAInstr)) eDesc))
  have hTuple : ComputableInPolyTime RADesc.equivTuple eRADesc encTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encBool
    (encProd encBool (encProd (encList (encProd eKey eRAInstr)) eDesc))).comp hTuple

/-- The condition flag of a description is polynomial-time computable from its encoding. -/
theorem computableInPolyTime_RADesc_useCond :
    ComputableInPolyTime RADesc.useCond eRADesc encBool := by
  let encTuple := encProd encBool (encProd encBool
    (encProd (encList (encProd eKey eRAInstr)) eDesc))
  have hTuple : ComputableInPolyTime RADesc.equivTuple eRADesc encTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encBool
      (encProd (encList (encProd eKey eRAInstr)) eDesc)).comp
    ((ComputableInPolyTime.snd encBool
      (encProd encBool (encProd (encList (encProd eKey eRAInstr)) eDesc))).comp hTuple)

/-- The table of query instructions is polynomial-time computable from the encoding. -/
theorem computableInPolyTime_RADesc_extra :
    ComputableInPolyTime RADesc.extra eRADesc (encList (encProd eKey eRAInstr)) := by
  let eExtra := encList (encProd eKey eRAInstr)
  have hTuple :
      ComputableInPolyTime RADesc.equivTuple eRADesc
        (encProd encBool (encProd encBool (encProd eExtra eDesc))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hDrop₁ := ComputableInPolyTime.snd encBool (encProd encBool (encProd eExtra eDesc))
  have hDrop₂ := ComputableInPolyTime.snd encBool (encProd eExtra eDesc)
  have hPick := ComputableInPolyTime.fst eExtra eDesc
  change ComputableInPolyTime (fun D => (RADesc.equivTuple D).2.2.1) eRADesc eExtra
  exact hPick.comp (hDrop₂.comp (hDrop₁.comp hTuple))

/-- The base description is polynomial-time computable from the encoding. -/
theorem computableInPolyTime_RADesc_base : ComputableInPolyTime RADesc.base eRADesc eDesc := by
  let encTuple := encProd encBool (encProd encBool
    (encProd (encList (encProd eKey eRAInstr)) eDesc))
  have hTuple : ComputableInPolyTime RADesc.equivTuple eRADesc encTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd (encList (encProd eKey eRAInstr)) eDesc).comp
    ((ComputableInPolyTime.snd encBool
      (encProd (encList (encProd eKey eRAInstr)) eDesc)).comp
      ((ComputableInPolyTime.snd encBool
        (encProd encBool (encProd (encList (encProd eKey eRAInstr)) eDesc))).comp hTuple))

/-- The transition key of a configuration on an input in a state is polynomial-time
computable. -/
theorem computableInPolyTime_key :
    ComputableInPolyTime (fun z : SCfg × (List ℕ × ℕ) => z.1.key z.2.1 z.2.2)
      (encProd eCfg (encProd (encList encUnary) encUnary)) eKey := by
  let encIn := encProd eCfg (encProd (encList encUnary) encUnary)
  have hcfg : ComputableInPolyTime (fun z : SCfg × (List ℕ × ℕ) => z.1) encIn eCfg :=
    ComputableInPolyTime.fst _ _
  have hx : ComputableInPolyTime (fun z : SCfg × (List ℕ × ℕ) => z.2.1) encIn
      (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) encUnary).comp
      (ComputableInPolyTime.snd eCfg (encProd (encList encUnary) encUnary))
  have hq : ComputableInPolyTime (fun z : SCfg × (List ℕ × ℕ) => z.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd (encList encUnary) encUnary).comp
      (ComputableInPolyTime.snd eCfg (encProd (encList encUnary) encUnary))
  have hpos : ComputableInPolyTime (fun z : SCfg × (List ℕ × ℕ) => z.1.inputPos) encIn encNat :=
    eCfg_inputPos_polyTime hcfg
  have hreadInput : ComputableInPolyTime (fun z : SCfg × (List ℕ × ℕ) => (z.2.1, z.1.inputPos))
      encIn (encProd (encList encUnary) encNat) := hx.prod hpos
  have hsymbol : ComputableInPolyTime
      (fun z : SCfg × (List ℕ × ℕ) => inputSymbol z.2.1 z.1.inputPos) encIn eSym := by
    have h := ComputableInOWithOutput.computableInPolyTime inputSymbol_stream_inO (by growth_poly)
      (by growth_poly)
    exact h.comp hreadInput
  have hreads : ComputableInPolyTime
      (fun z : SCfg × (List ℕ × ℕ) => (z.1.workTapes).map Tape.read) encIn (encList eSym) := by
    have h := ComputableInOWithOutput.computableInPolyTime reads_inO
      (by growth_poly) (by growth_poly)
    exact h.comp (eCfg_workTapes_polyTime hcfg)
  exact eKey_mk_polyTime hq hsymbol hreads

/-- Query answers are polynomial-time computable. -/
theorem computableInPolyTime_raQueryAns :
    ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        raQueryAns z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.2 z.2.1 z.2.2)
      (encProd (encProd eRAPar encBool) (encProd eRAChannel encBits))
      (encSilentOption encBool) := by
  let encIn := encProd (encProd eRAPar encBool) (encProd eRAChannel encBits)
  have hDesc : ComputableInPolyTime (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
      z.1.1.1) encIn eRADesc := by
    fun_prop
  have hData : ComputableInPolyTime (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
      z.1.1.2.1) encIn encBits := by
    fun_prop
  have hCondData : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.1.1.2.2.1) encIn encBits := by
    fun_prop
  have hOracleBit : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.1.2) encIn encBool := by
    fun_prop
  have hChannel : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.2.1) encIn eRAChannel := by
    fun_prop
  have hWord : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.2.2) encIn encBits := by
    fun_prop
  have hUseCond : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.1.1.1.useCond) encIn encBool :=
    computableInPolyTime_RADesc_useCond.comp hDesc
  have hUseOracle : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.1.1.1.useOracle) encIn encBool :=
    computableInPolyTime_RADesc_useOracle.comp hDesc
  have hIndex : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => ofBits z.2.2) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp hWord
  have hDataLength : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.1.1.2.1.length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hData
  have hCondDataLength : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => z.1.1.2.2.1.length)
      encIn encUnary := ComputableInPolyTime.length_bits.comp hCondData
  have hDataIndex : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        min z.1.1.2.1.length (ofBits z.2.2)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hDataLength hIndex
  have hCondDataIndex : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        min z.1.1.2.2.1.length (ofBits z.2.2)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hCondDataLength hIndex
  have hDataLookup := ComputableInPolyTime.bitsGetElem? hData hDataIndex
  have hDataAnswer : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        z.1.1.2.1[ofBits z.2.2]?) encIn (encSilentOption encBool) := by
    refine hDataLookup.of_enc_eq fun z => ?_
    by_cases hi : ofBits z.2.2 < z.1.1.2.1.length
    · rw [Nat.min_eq_right (Nat.le_of_lt hi)]
    · have hi' : z.1.1.2.1.length ≤ ofBits z.2.2 := Nat.not_lt.mp hi
      rw [Nat.min_eq_left hi', List.getElem?_eq_none (Nat.le_refl _),
        List.getElem?_eq_none hi']
  have hCondDataLookup := ComputableInPolyTime.bitsGetElem? hCondData hCondDataIndex
  have hCondAnswerRaw : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        z.1.1.2.2.1[ofBits z.2.2]?) encIn (encSilentOption encBool) := by
    refine hCondDataLookup.of_enc_eq fun z => ?_
    by_cases hi : ofBits z.2.2 < z.1.1.2.2.1.length
    · rw [Nat.min_eq_right (Nat.le_of_lt hi)]
    · have hi' : z.1.1.2.2.1.length ≤ ofBits z.2.2 := Nat.not_lt.mp hi
      rw [Nat.min_eq_left hi', List.getElem?_eq_none (Nat.le_refl _),
        List.getElem?_eq_none hi']
  have hCondAnswer : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        if z.1.1.1.useCond then z.1.1.2.2.1[ofBits z.2.2]? else none)
      encIn (encSilentOption encBool) :=
    hUseCond.ite' hCondAnswerRaw (ComputableInPolyTime.const none)
  have hOracleAnswer : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        some (if z.1.1.1.useOracle then z.1.2 else false)) encIn
      (encSilentOption encBool) :=
    (ComputableInPolyTime.optionSome encBool).comp
      (hUseOracle.ite' hOracleBit (ComputableInPolyTime.const false))
  have hIsDescChannel : ComputableInPolyTime
      (fun ch : RAChannel => decide (ch = RAChannel.desc)) eRAChannel encBool :=
    ComputableInPolyTime.of_finite _
  have hIsCondChannel : ComputableInPolyTime
      (fun ch : RAChannel => decide (ch = RAChannel.cond)) eRAChannel encBool :=
    ComputableInPolyTime.of_finite _
  have hIsDesc : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => decide (z.2.1 = RAChannel.desc))
      encIn encBool := hIsDescChannel.comp hChannel
  have hIsCond : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) => decide (z.2.1 = RAChannel.cond))
      encIn encBool := hIsCondChannel.comp hChannel
  have hBranchesRaw := hIsDesc.ite' hDataAnswer (hIsCond.ite' hCondAnswer hOracleAnswer)
  have hBranches : ComputableInPolyTime
      (fun z : (RAPar × Bool) × (RAChannel × List Bool) =>
        if z.2.1 = RAChannel.desc then z.1.1.2.1[ofBits z.2.2]?
        else if z.2.1 = RAChannel.cond then
          if z.1.1.1.useCond then z.1.1.2.2.1[ofBits z.2.2]? else none
        else some (if z.1.1.1.useOracle then z.1.2 else false))
      encIn (encSilentOption encBool) := hBranchesRaw.of_enc_eq fun z => by
    cases z.2.1 <;> rfl
  exact hBranches.of_enc_eq fun z => by
    cases z.2.1 <;> rfl

/-- Reading a buffer of a tuple is polynomial-time computable. -/
theorem computableInPolyTime_bufOf :
    ComputableInPolyTime (fun z : RATuple × RAChannel => bufOf z.1 z.2)
      (encProd eRATuple eRAChannel) encBits := by
  let eBufs := encProd encBits (encProd encBits (encProd encBits (encList encUnary)))
  have hBufs : ComputableInPolyTime (fun u : RATuple => u.2) eRATuple eBufs :=
    ComputableInPolyTime.snd eCfg eBufs
  have hDescBuf : ComputableInPolyTime (fun u : RATuple => u.2.1) eRATuple encBits :=
    (ComputableInPolyTime.fst encBits (encProd encBits (encProd encBits (encList encUnary)))).comp
      hBufs
  have hBufsTail :
      ComputableInPolyTime (fun u : RATuple => u.2.2)
        eRATuple (encProd encBits (encProd encBits (encList encUnary))) :=
    (ComputableInPolyTime.snd encBits (encProd encBits (encProd encBits (encList encUnary)))).comp
      hBufs
  have hCondBuf : ComputableInPolyTime (fun u : RATuple => u.2.2.1) eRATuple encBits :=
    (ComputableInPolyTime.fst encBits (encProd encBits (encList encUnary))).comp hBufsTail
  have hBufsTailTail :
      ComputableInPolyTime (fun u : RATuple => u.2.2.2)
        eRATuple (encProd encBits (encList encUnary)) :=
    (ComputableInPolyTime.snd encBits (encProd encBits (encList encUnary))).comp hBufsTail
  have hLangBuf : ComputableInPolyTime (fun u : RATuple => u.2.2.2.1) eRATuple encBits :=
    (ComputableInPolyTime.fst encBits (encList encUnary)).comp hBufsTailTail
  have hTuple :
      ComputableInPolyTime (fun z : RATuple × RAChannel => z.1)
        (encProd eRATuple eRAChannel) eRATuple :=
    ComputableInPolyTime.fst eRATuple eRAChannel
  have hChannel :
      ComputableInPolyTime (fun z : RATuple × RAChannel => z.2)
        (encProd eRATuple eRAChannel) eRAChannel :=
    ComputableInPolyTime.snd eRATuple eRAChannel
  have hIsDescChannel :
      ComputableInPolyTime (fun ch : RAChannel => decide (ch = RAChannel.desc))
        eRAChannel encBool :=
    ComputableInPolyTime.of_finite _
  have hIsCondChannel :
      ComputableInPolyTime (fun ch : RAChannel => decide (ch = RAChannel.cond))
        eRAChannel encBool :=
    ComputableInPolyTime.of_finite _
  have hIsDesc :
      ComputableInPolyTime (fun z : RATuple × RAChannel => decide (z.2 = RAChannel.desc))
        (encProd eRATuple eRAChannel) encBool := hIsDescChannel.comp hChannel
  have hIsCond :
      ComputableInPolyTime (fun z : RATuple × RAChannel => decide (z.2 = RAChannel.cond))
        (encProd eRATuple eRAChannel) encBool := hIsCondChannel.comp hChannel
  exact (hIsDesc.ite' (hDescBuf.comp hTuple)
    (hIsCond.ite' (hCondBuf.comp hTuple) (hLangBuf.comp hTuple))).of_enc_eq
      fun ⟨u, ch⟩ => by cases ch <;> rfl

/-- Replacing a buffer of a tuple is polynomial-time computable. -/
theorem computableInPolyTime_setBuf :
    ComputableInPolyTime (fun z : RATuple × (RAChannel × List Bool) => setBuf z.1 z.2.1 z.2.2)
      (encProd eRATuple (encProd eRAChannel encBits)) eRATuple := by
  let encBufs := encProd encBits (encProd encBits (encProd encBits (encList encUnary)))
  let encIn := encProd eRATuple (encProd eRAChannel encBits)
  have hTuple : ComputableInPolyTime (fun z : RATuple × (RAChannel × List Bool) => z.1)
      encIn eRATuple := ComputableInPolyTime.fst _ _
  have hArgs : ComputableInPolyTime
      (fun z : RATuple × (RAChannel × List Bool) => z.2)
      encIn (encProd eRAChannel encBits) := ComputableInPolyTime.snd _ _
  have hChannel : ComputableInPolyTime
      (fun z : RATuple × (RAChannel × List Bool) => z.2.1)
      encIn eRAChannel := (ComputableInPolyTime.fst _ _).comp hArgs
  have hNewBuf : ComputableInPolyTime
      (fun z : RATuple × (RAChannel × List Bool) => z.2.2)
      encIn encBits := (ComputableInPolyTime.snd _ _).comp hArgs
  have hCfg : ComputableInPolyTime (fun u : RATuple => u.1) eRATuple eCfg :=
    ComputableInPolyTime.fst _ _
  have hBufs : ComputableInPolyTime (fun u : RATuple => u.2) eRATuple encBufs :=
    ComputableInPolyTime.snd _ _
  have hDescBuf : ComputableInPolyTime (fun u : RATuple => u.2.1) eRATuple encBits :=
    (ComputableInPolyTime.fst _ _).comp hBufs
  have hBufsTail : ComputableInPolyTime (fun u : RATuple => u.2.2) eRATuple
      (encProd encBits (encProd encBits (encList encUnary))) :=
    (ComputableInPolyTime.snd _ _).comp hBufs
  have hCondBuf : ComputableInPolyTime (fun u : RATuple => u.2.2.1) eRATuple encBits :=
    (ComputableInPolyTime.fst _ _).comp hBufsTail
  have hBufsTailTail : ComputableInPolyTime (fun u : RATuple => u.2.2.2) eRATuple
      (encProd encBits (encList encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp hBufsTail
  have hLangBuf : ComputableInPolyTime (fun u : RATuple => u.2.2.2.1) eRATuple encBits :=
    (ComputableInPolyTime.fst _ _).comp hBufsTailTail
  have hOutput : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2)
      eRATuple (encList encUnary) := (ComputableInPolyTime.snd _ _).comp hBufsTailTail
  have hDesc : ComputableInPolyTime (fun z : RATuple × (RAChannel × List Bool) =>
      (z.1.1, (z.2.2, (z.1.2.2.1, (z.1.2.2.2.1, z.1.2.2.2.2))))) encIn eRATuple := by
    exact (hCfg.comp hTuple).prod
      (hNewBuf.prod ((hCondBuf.comp hTuple).prod
        ((hLangBuf.comp hTuple).prod (hOutput.comp hTuple))))
  have hCond : ComputableInPolyTime (fun z : RATuple × (RAChannel × List Bool) =>
      (z.1.1, (z.1.2.1, (z.2.2, (z.1.2.2.2.1, z.1.2.2.2.2))))) encIn eRATuple := by
    exact (hCfg.comp hTuple).prod
      ((hDescBuf.comp hTuple).prod (hNewBuf.prod
        ((hLangBuf.comp hTuple).prod (hOutput.comp hTuple))))
  have hLang : ComputableInPolyTime (fun z : RATuple × (RAChannel × List Bool) =>
      (z.1.1, (z.1.2.1, (z.1.2.2.1, (z.2.2, z.1.2.2.2.2))))) encIn eRATuple := by
    exact (hCfg.comp hTuple).prod
      ((hDescBuf.comp hTuple).prod ((hCondBuf.comp hTuple).prod
        (hNewBuf.prod (hOutput.comp hTuple))))
  have hIsDesc : ComputableInPolyTime
      (fun z : RATuple × (RAChannel × List Bool) => decide (z.2.1 = RAChannel.desc))
      encIn encBool :=
    (ComputableInPolyTime.of_finite fun ch : RAChannel => decide (ch = RAChannel.desc)).comp
      hChannel
  have hIsCond : ComputableInPolyTime
      (fun z : RATuple × (RAChannel × List Bool) => decide (z.2.1 = RAChannel.cond))
      encIn encBool :=
    (ComputableInPolyTime.of_finite fun ch : RAChannel => decide (ch = RAChannel.cond)).comp
      hChannel
  exact (hIsDesc.ite' hDesc (hIsCond.ite' hCond hLang)).of_enc_eq fun ⟨u, ⟨ch, w⟩⟩ => by
    cases ch <;> rfl

/-- Setting the state of a tuple is polynomial-time computable. -/
theorem computableInPolyTime_setState :
    ComputableInPolyTime (fun z : RATuple × ℕ => setState z.1 z.2)
      (encProd eRATuple encUnary) eRATuple := by
  let eBuffers := encProd encBits (encProd encBits (encProd encBits (encList encUnary)))
  let encIn := encProd eRATuple encUnary
  have hTuple : ComputableInPolyTime (fun z : RATuple × ℕ => z.1) encIn eRATuple :=
    ComputableInPolyTime.fst eRATuple encUnary
  have hCfg : ComputableInPolyTime (fun z : RATuple × ℕ => z.1.1) encIn eCfg :=
    (ComputableInPolyTime.fst eCfg eBuffers).comp hTuple
  have hQ : ComputableInPolyTime (fun z : RATuple × ℕ => z.2) encIn encUnary :=
    ComputableInPolyTime.snd eRATuple encUnary
  have hState : ComputableInPolyTime (fun z : RATuple × ℕ => some z.2) encIn eSym :=
    (ComputableInPolyTime.optionSome encUnary).comp hQ
  have hInputPos := eCfg_inputPos_polyTime hCfg
  have hWorkTapes := eCfg_workTapes_polyTime hCfg
  have hNewCfg : ComputableInPolyTime
      (fun z : RATuple × ℕ => SCfg.mk (some z.2) z.1.1.inputPos z.1.1.workTapes) encIn eCfg :=
    eCfg_mk_polyTime hState hInputPos hWorkTapes
  have hBuffers : ComputableInPolyTime (fun z : RATuple × ℕ => z.1.2) encIn eBuffers :=
    (ComputableInPolyTime.snd eCfg eBuffers).comp hTuple
  exact (hNewCfg.prod hBuffers).of_enc_eq fun z => by rfl

/-- The state after a submission is polynomial-time computable. -/
theorem computableInPolyTime_answerState :
    ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) => answerState z.1 z.2.1 z.2.2.1 z.2.2.2)
      (encProd (encSilentOption encBool) (encProd encUnary (encProd encUnary encUnary)))
      encUnary := by
  let encIn := encProd (encSilentOption encBool)
    (encProd encUnary (encProd encUnary encUnary))
  have hValue : ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) => z.1) encIn (encSilentOption encBool) :=
    ComputableInPolyTime.fst _ _
  have hTail : ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) => z.2) encIn
      (encProd encUnary (encProd encUnary encUnary)) :=
    ComputableInPolyTime.snd _ _
  have hFallback : ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) => z.2.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp <|
      (ComputableInPolyTime.snd encUnary (encProd encUnary encUnary)).comp hTail
  have hArgs : ComputableInPolyTime
      (fun p : (Option Bool × (ℕ × (ℕ × ℕ))) × Bool => p.1)
      (encProd encIn encBool) encIn :=
    ComputableInPolyTime.fst _ _
  have hCond : ComputableInPolyTime
      (fun p : (Option Bool × (ℕ × (ℕ × ℕ))) × Bool => p.2)
      (encProd encIn encBool) encBool :=
    ComputableInPolyTime.snd _ _
  have hOnF : ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) => z.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encUnary encUnary)).comp hTail
  have hOnT : ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) => z.2.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp <|
      (ComputableInPolyTime.snd encUnary (encProd encUnary encUnary)).comp hTail
  have hBody : ComputableInPolyTime
      (fun p : (Option Bool × (ℕ × (ℕ × ℕ))) × Bool =>
        if p.2 then p.1.2.2.1 else p.1.2.1)
      (encProd encIn encBool) encUnary :=
    ComputableInPolyTime.ite' hCond (hOnT.comp hArgs) (hOnF.comp hArgs)
  have hElim : ComputableInPolyTime
      (fun z : Option Bool × (ℕ × (ℕ × ℕ)) =>
        z.1.elim z.2.2.2 (fun b => if b then z.2.2.1 else z.2.1)) encIn encUnary :=
    ComputableInPolyTime.optionElimWithInput
      (value := fun z : Option Bool × (ℕ × (ℕ × ℕ)) => z.1)
      (fallback := fun z => z.2.2.2)
      (body := fun z b => if b then z.2.2.1 else z.2.1)
      hValue hFallback hBody
  exact hElim.of_enc_eq fun z => by
    cases z.1 <;> rfl

private def computableInPolyTime_raStepT_normalForm (par : RAPar) (a : Bool) (u : RATuple) :
    RATuple :=
  if u.1.state.isNone then u else
    let q := u.1.state.getD 0
    (par.1.extra.find? (fun e => decide (e.1 = u.1.key par.2.2.2 q))).elim
      (let r := step par.1.base par.2.2.2 u.1
       (r.1, u.2.1, u.2.2.1, u.2.2.2.1,
        u.2.2.2.2 ++ r.2.elim [] (fun v => [v])))
      (fun e => (RAInstr.toSum e.2).elim
        (fun i => setBuf (setState u i.2.2) i.1 (bufOf u i.1 ++ [i.2.1]))
        (fun i => setBuf (setState u (answerState
          (raQueryAns par.1 par.2.1 par.2.2.1 a i.1 (bufOf u i.1))
          i.2.1 i.2.2.1 i.2.2.2)) i.1 []))

private theorem computableInPolyTime_raStepT_eq_normalForm (par : RAPar) (a : Bool)
    (u : RATuple) : raStepT par a u = computableInPolyTime_raStepT_normalForm par a u := by
  obtain ⟨⟨_ | q, ip, ts⟩, rest⟩ := u
  · rfl
  · simp only [raStepT, computableInPolyTime_raStepT_normalForm]
    rcases h : par.1.extra.find? _ with _ | ⟨k, _ | _⟩
    · cases (step par.1.base par.2.2.2 _).2 <;> simp [h]
    · simp [h, RAInstr.toSum]
    · simp [h, RAInstr.toSum]

/-- One step on tuples is polynomial-time computable. -/
theorem computableInPolyTime_raStepT :
    ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => raStepT z.1 z.2.1 z.2.2)
      (encProd eRAPar (encProd encBool eRATuple)) eRATuple := by
  have hnormal : ComputableInPolyTime
      (fun z : RAPar × (Bool × RATuple) =>
        computableInPolyTime_raStepT_normalForm z.1 z.2.1 z.2.2)
      (encProd eRAPar (encProd encBool eRATuple)) eRATuple := by
    let encIn := encProd eRAPar (encProd encBool eRATuple)
    let encRest := encProd encBits (encProd encBits (encList encUnary))
    let encBufs := encProd encBits (encProd encBits (encProd encBits (encList encUnary)))
    let encEntry := encProd eKey eRAInstr
    let encPush := encProd eRAChannel (encProd encBool encUnary)
    let encSubmit := encProd eRAChannel (encProd encUnary (encProd encUnary encUnary))
    let encInstrSum := encSum encPush encSubmit
    have hpar : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.1)
        encIn eRAPar := ComputableInPolyTime.fst _ _
    have ha : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.2.1)
        encIn encBool := (ComputableInPolyTime.fst encBool eRATuple).comp
          (ComputableInPolyTime.snd eRAPar (encProd encBool eRATuple))
    have htuple : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.2.2)
        encIn eRATuple := by
      exact (ComputableInPolyTime.snd encBool eRATuple).comp
        (ComputableInPolyTime.snd eRAPar (encProd encBool eRATuple))
    have hcfg : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.2.2.1)
        encIn eCfg := (ComputableInPolyTime.fst eCfg encBufs).comp htuple
    have hx : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.1.2.2.2)
        encIn (encList encUnary) := by
      have htail := (ComputableInPolyTime.snd eRADesc encRest).comp hpar
      have htail' :=
        (ComputableInPolyTime.snd encBits (encProd encBits (encList encUnary))).comp htail
      exact (ComputableInPolyTime.snd encBits (encList encUnary)).comp htail'
    have hq : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.1.state.getD 0) encIn encUnary :=
      (ComputableInDegree.optionGetD encUnary 0).computableInPolyTime.comp
        (eCfg_state_polyTime hcfg)
    have hkeyArg : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) =>
          (z.2.2.1, (z.1.2.2.2, z.2.2.1.state.getD 0))) encIn
        (encProd eCfg (encProd (encList encUnary) encUnary)) := hcfg.prod (hx.prod hq)
    have hkey := computableInPolyTime_key.comp hkeyArg
    have hdesc : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.1.1)
        encIn eRADesc := (ComputableInPolyTime.fst eRADesc encRest).comp hpar
    have hextra := computableInPolyTime_RADesc_extra.comp hdesc
    have htest : ComputableInPolyTime
        (fun p : Key × (Key × RAInstr) => decide (p.2.1 = p.1))
        (encProd eKey encEntry) encBool := by
      exact ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst eKey eRAInstr).comp
          (ComputableInPolyTime.snd eKey encEntry))
        (ComputableInPolyTime.fst eKey encEntry)
    have hfind : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.1.1.extra.find?
          (fun e => decide (e.1 = z.2.2.1.key z.1.2.2.2 (z.2.2.1.state.getD 0))))
        encIn (encSilentOption encEntry) := by
      exact ComputableInPolyTime.findWith htest hkey hextra
    have hbufs : ComputableInPolyTime (fun z : RAPar × (Bool × RATuple) => z.2.2.2)
        encIn encBufs := (ComputableInPolyTime.snd eCfg encBufs).comp htuple
    have hdescBuf : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits
        (encProd encBits (encProd encBits (encList encUnary)))).comp hbufs
    have hbufTail : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.2.2) encIn
        (encProd encBits (encProd encBits (encList encUnary))) :=
      (ComputableInPolyTime.snd encBits
        (encProd encBits (encProd encBits (encList encUnary)))).comp hbufs
    have hcondBuf : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.2.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits (encProd encBits (encList encUnary))).comp hbufTail
    have hbufTailTail : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.2.2.2) encIn
        (encProd encBits (encList encUnary)) :=
      (ComputableInPolyTime.snd encBits (encProd encBits (encList encUnary))).comp hbufTail
    have hlangBuf : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.2.2.2.1) encIn encBits :=
      (ComputableInPolyTime.fst encBits (encList encUnary)).comp hbufTailTail
    have hout : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.2.2.2.2) encIn
        (encList encUnary) :=
      (ComputableInPolyTime.snd encBits (encList encUnary)).comp hbufTailTail
    have hbaseDesc := computableInPolyTime_RADesc_base.comp hdesc
    have hctx : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => ((z.1.1.base, z.1.2.2.2), z.2.2.1))
        encIn eCtx := (hbaseDesc.prod hx).prod hcfg
    have hstep := computableInPolyTime_step.comp hctx
    have hstepCfg := (ComputableInPolyTime.fst eCfg eSym).comp hstep
    have hstepOpt := (ComputableInPolyTime.snd eCfg eSym).comp hstep
    have hstepToList : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) =>
          (step z.1.1.base z.1.2.2.2 z.2.2.1).2.elim [] fun n => [n])
        encIn (encList encUnary) := by
      have hsingleton : ComputableInPolyTime
          (fun p : (RAPar × (Bool × RATuple)) × ℕ => [p.2])
          (encProd encIn encUnary) (encList encUnary) :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.snd encIn encUnary) (.const [])
      exact ComputableInPolyTime.optionElimWithInput
        (value := fun z : RAPar × (Bool × RATuple) =>
          (step z.1.1.base z.1.2.2.2 z.2.2.1).2)
        (fallback := fun _ => []) (body := fun _ n => [n]) hstepOpt (.const []) hsingleton
    have hbaseOut := ComputableInPolyTime.listAppend' hout hstepToList
    have hbase : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) =>
          let r := step z.1.1.base z.1.2.2.2 z.2.2.1
          (r.1, z.2.2.2.1, z.2.2.2.2.1,
            z.2.2.2.2.2.1, z.2.2.2.2.2.2 ++ r.2.elim [] fun n => [n]))
        encIn eRATuple := hstepCfg.prod
          (hdescBuf.prod (hcondBuf.prod (hlangBuf.prod hbaseOut)))
    have hstate : ComputableInPolyTime
        (fun z : RAPar × (Bool × RATuple) => z.2.2.1.state) encIn eSym :=
      eCfg_state_polyTime hcfg
    have hhalt := ComputableInPolyTime.optionIsNone hstate
    have hpush : ComputableInPolyTime
        (fun p : (RAPar × (Bool × RATuple)) × (RAChannel × (Bool × ℕ)) =>
          setBuf (setState p.1.2.2 p.2.2.2) p.2.1
            (bufOf p.1.2.2 p.2.1 ++ [p.2.2.1]))
        (encProd encIn encPush) eRATuple := by
      have hp := ComputableInPolyTime.fst encIn encPush
      have hargs := ComputableInPolyTime.snd encIn encPush
      have hu := htuple.comp hp
      have hch := (ComputableInPolyTime.fst eRAChannel
        (encProd encBool encUnary)).comp hargs
      have hrest := (ComputableInPolyTime.snd eRAChannel
        (encProd encBool encUnary)).comp hargs
      have hbit := (ComputableInPolyTime.fst encBool encUnary).comp hrest
      have hnext := (ComputableInPolyTime.snd encBool encUnary).comp hrest
      have hsetState := computableInPolyTime_setState.comp (hu.prod hnext)
      have hbuf := computableInPolyTime_bufOf.comp (hu.prod hch)
      have hsingleton : ComputableInPolyTime
          (fun p : (RAPar × (Bool × RATuple)) × (RAChannel × (Bool × ℕ)) => [p.2.2.1])
          (encProd encIn encPush) encBits :=
        ComputableInPolyTime.bitsCons hbit (.const [])
      have happend := ComputableInPolyTime.bitsAppend hbuf hsingleton
      exact computableInPolyTime_setBuf.comp (hsetState.prod (hch.prod happend))
    have hsubmit : ComputableInPolyTime
        (fun p : (RAPar × (Bool × RATuple)) ×
            (RAChannel × (ℕ × (ℕ × ℕ))) =>
          let par := p.1.1
          let a := p.1.2.1
          let u := p.1.2.2
          let ch := p.2.1
          let onF := p.2.2.1
          let onT := p.2.2.2.1
          let onB := p.2.2.2.2
          setBuf (setState u
            (answerState
              (raQueryAns par.1 par.2.1 par.2.2.1 a ch (bufOf u ch))
              onF onT onB)) ch [])
        (encProd encIn encSubmit) eRATuple := by
      have hp := ComputableInPolyTime.fst encIn encSubmit
      have hargs := ComputableInPolyTime.snd encIn encSubmit
      have hu := htuple.comp hp
      have hpar' := hpar.comp hp
      have ha' := ha.comp hp
      have hch := (ComputableInPolyTime.fst eRAChannel
        (encProd encUnary (encProd encUnary encUnary))).comp hargs
      have hrest := (ComputableInPolyTime.snd eRAChannel
        (encProd encUnary (encProd encUnary encUnary))).comp hargs
      have honF := (ComputableInPolyTime.fst encUnary
        (encProd encUnary encUnary)).comp hrest
      have hrest' := (ComputableInPolyTime.snd encUnary
        (encProd encUnary encUnary)).comp hrest
      have honT := (ComputableInPolyTime.fst encUnary encUnary).comp hrest'
      have honB := (ComputableInPolyTime.snd encUnary encUnary).comp hrest'
      have hbuf := computableInPolyTime_bufOf.comp (hu.prod hch)
      have hqueryArg := (hpar'.prod ha').prod (hch.prod hbuf)
      have hans := computableInPolyTime_raQueryAns.comp hqueryArg
      have hnext := computableInPolyTime_answerState.comp
        (hans.prod (honF.prod (honT.prod honB)))
      have hsetState := computableInPolyTime_setState.comp (hu.prod hnext)
      exact computableInPolyTime_setBuf.comp
        (hsetState.prod (hch.prod (.const ([] : List Bool))))
    have hsum : ComputableInPolyTime RAInstr.toSum eRAInstr encInstrSum :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hbodyInstr : ComputableInPolyTime
        (fun p : (RAPar × (Bool × RATuple)) × (Key × RAInstr) => RAInstr.toSum p.2.2)
        (encProd encIn encEntry) encInstrSum := by
      have hinstr := (ComputableInPolyTime.snd eKey eRAInstr).comp
        (ComputableInPolyTime.snd encIn encEntry)
      exact hsum.comp hinstr
    have hpushBody : ComputableInPolyTime
        (fun ⟨⟨⟨_, ⟨_, u⟩⟩, _⟩, ⟨ch, ⟨b, next⟩⟩⟩ =>
          setBuf (setState u next) ch (bufOf u ch ++ [b]))
        (encProd (encProd encIn encEntry) encPush) eRATuple := by
      have houter := ComputableInPolyTime.fst (encProd encIn encEntry) encPush
      have hgam := (ComputableInPolyTime.fst encIn encEntry).comp houter
      exact hpush.comp (hgam.prod (ComputableInPolyTime.snd _ _))
    have hsubmitBody : ComputableInPolyTime
        (fun p : ((RAPar × (Bool × RATuple)) × (Key × RAInstr)) ×
            (RAChannel × (ℕ × (ℕ × ℕ))) =>
          let g := p.1.1
          let par := g.1
          let a := g.2.1
          let u := g.2.2
          let ch := p.2.1
          let onF := p.2.2.1
          let onT := p.2.2.2.1
          let onB := p.2.2.2.2
          setBuf (setState u
            (answerState (raQueryAns par.1 par.2.1 par.2.2.1 a ch (bufOf u ch))
              onF onT onB)) ch [])
        (encProd (encProd encIn encEntry) encSubmit) eRATuple := by
      have houter := ComputableInPolyTime.fst (encProd encIn encEntry) encSubmit
      have hgam := (ComputableInPolyTime.fst encIn encEntry).comp houter
      exact hsubmit.comp (hgam.prod (ComputableInPolyTime.snd _ _))
    have hbody : ComputableInPolyTime
        (fun p : (RAPar × (Bool × RATuple)) × (Key × RAInstr) =>
          (RAInstr.toSum p.2.2).elim
            (fun i => setBuf (setState p.1.2.2 i.2.2) i.1
              (bufOf p.1.2.2 i.1 ++ [i.2.1]))
            (fun i => setBuf (setState p.1.2.2
              (answerState (raQueryAns p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.2.1
                i.1 (bufOf p.1.2.2 i.1)) i.2.1 i.2.2.1 i.2.2.2)) i.1 []))
        (encProd encIn encEntry) eRATuple :=
      ComputableInPolyTime.sumElimWithInput hbodyInstr hpushBody hsubmitBody
    have hcore := ComputableInPolyTime.optionElimWithInput
      (body := fun z e => (RAInstr.toSum e.2).elim
        (fun i => setBuf (setState z.2.2 i.2.2) i.1 (bufOf z.2.2 i.1 ++ [i.2.1]))
        (fun i => setBuf (setState z.2.2
          (answerState (raQueryAns z.1.1 z.1.2.1 z.1.2.2.1 z.2.1
            i.1 (bufOf z.2.2 i.1)) i.2.1 i.2.2.1 i.2.2.2)) i.1 []))
      hfind hbase hbody
    unfold computableInPolyTime_raStepT_normalForm
    exact hhalt.ite' htuple hcore
  exact hnormal.of_enc_eq fun ⟨par, a, u⟩ =>
    congrArg eRATuple (computableInPolyTime_raStepT_eq_normalForm par a u)

/-- The symbol bound of a description: the length of its encoding. -/
def raBound (D : RADesc) : ℕ := (eRADesc D).length

/-- The states named by a query instruction. -/
def RAInstr.states : RAInstr → List ℕ
  | .push _ _ n => [n]
  | .submit _ f t b => [f, t, b]

/-- The size invariant of tuples reachable in `k` steps with symbol bound `DD` and input length
`X`: the ordinary configuration satisfies the invariant of the universal machine, the buffers and
the output have length at most `k`, and every output symbol is at most `DD`. -/
structure RAInv (DD X k : ℕ) (u : RATuple) : Prop where
  cfg : Inv DD X k u.1
  desc_len : u.2.1.length ≤ k
  cond_len : u.2.2.1.length ≤ k
  lang_len : u.2.2.2.1.length ≤ k
  out_len : u.2.2.2.2.length ≤ k
  out_val : ∀ o ∈ u.2.2.2.2, o ≤ DD

/-- The size of the base description is at most the symbol bound. -/
theorem descLen_base_le (D : RADesc) : descLen D.base ≤ raBound D := by
  change (eDesc D.base).length ≤
    (encProd encBool
      (encProd encBool
        (encProd (encList (encProd eKey eRAInstr)) eDesc))
      (D.useOracle, D.useCond, D.extra, D.base)).length
  simp only [length_encProd]
  omega

/-- Every state named by a query instruction of a description is at most its symbol bound. -/
theorem le_raBound_of_mem_extra {D : RADesc} {e : Key × RAInstr} (he : e ∈ D.extra)
    {n : ℕ} (hn : n ∈ RAInstr.states e.2) : n ≤ raBound D := by
  have hinstr : n ≤ (eRAInstr e.2).length := by
    cases hi : e.2 with
    | push ch bit next =>
      rw [hi] at hn
      simp only [RAInstr.states, List.mem_singleton] at hn
      subst n
      have hnext := length_le_encProd_right encBool encUnary (bit, next)
      have hpair := length_le_encProd_right eRAChannel
        (encProd encBool encUnary) (ch, (bit, next))
      have henc : eRAInstr (.push ch bit next) =
          false :: encProd eRAChannel (encProd encBool encUnary) (ch, (bit, next)) := by
        simp [eRAInstr, RAInstr.equivSum, RAInstr.toSum]
      rw [henc]
      simp only [List.length_cons]
      calc
        next ≤ (encUnary next).length := by simp
        _ ≤ (encProd encBool encUnary (bit, next)).length := hnext
        _ ≤ (encProd eRAChannel (encProd encBool encUnary) (ch, (bit, next))).length := hpair
        _ ≤ (encProd eRAChannel (encProd encBool encUnary) (ch, (bit, next))).length + 1 :=
          Nat.le_add_right _ _
    | submit ch onF onT onB =>
      rw [hi] at hn
      simp only [RAInstr.states, List.mem_cons, List.not_mem_nil, or_false] at hn
      have hF := length_le_encProd_left encUnary (encProd encUnary encUnary)
        (onF, (onT, onB))
      have hTB := length_le_encProd_right encUnary (encProd encUnary encUnary)
        (onF, (onT, onB))
      have hT := length_le_encProd_left encUnary encUnary (onT, onB)
      have hB := length_le_encProd_right encUnary encUnary (onT, onB)
      have hOuter := length_le_encProd_right eRAChannel
        (encProd encUnary (encProd encUnary encUnary)) (ch, (onF, (onT, onB)))
      simp only [encUnary_apply, List.length_replicate] at hF hT hB
      have henc : eRAInstr (.submit ch onF onT onB) =
          true :: encProd eRAChannel (encProd encUnary (encProd encUnary encUnary))
            (ch, (onF, (onT, onB))) := by
        simp [eRAInstr, RAInstr.equivSum, RAInstr.toSum]
      have hstate : n ≤
          (encProd eRAChannel (encProd encUnary (encProd encUnary encUnary))
            (ch, (onF, (onT, onB)))).length := by
        rcases hn with h | h | h
        · subst n
          exact hF.trans hOuter
        · subst n
          exact (hT.trans hTB).trans hOuter
        · subst n
          exact (hB.trans hTB).trans hOuter
      rw [henc]
      simp only [List.length_cons]
      exact hstate.trans (Nat.le_add_right _ _)
  have hEntry := length_le_encProd_right eKey eRAInstr e
  have hInList := length_le_encList_of_mem (encProd eKey eRAInstr) he
  have hExtra : (encList (encProd eKey eRAInstr) D.extra).length ≤
      (eRADesc D).length := by
    change (encList (encProd eKey eRAInstr) D.extra).length ≤
      (encProd encBool
        (encProd encBool
          (encProd (encList (encProd eKey eRAInstr)) eDesc))
        (D.useOracle, D.useCond, D.extra, D.base)).length
    simp only [length_encProd]
    omega
  unfold raBound
  exact hinstr.trans (hEntry.trans (hInList.trans hExtra))

/-- The initial tuple satisfies the invariant at `k = 0`. -/
theorem raInv_init (D : RADesc) (x : List ℕ) : RAInv (raBound D) x.length 0 (raInitT D) := by
  have hcfg : Inv (raBound D) x.length 0 (raInitT D).1 :=
    inv_mono_D (descLen_base_le D) le_rfl (inv_init (d := D.base) x)
  refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [raInitT]

/-- One step preserves the invariant, from `k` to `k + 1`. -/
theorem raInv_step (par : RAPar) (a : Bool) {k : ℕ} {u : RATuple}
    (h : RAInv (raBound par.1) par.2.2.2.length k u) :
    RAInv (raBound par.1) par.2.2.2.length (k + 1) (raStepT par a u) := by
  classical
  cases hs : u.1.state with
  | none =>
    simp only [raStepT, hs]
    exact ⟨inv_mono_D le_rfl (Nat.le_succ k) h.cfg,
      h.desc_len.trans (Nat.le_succ k), h.cond_len.trans (Nat.le_succ k),
      h.lang_len.trans (Nat.le_succ k), h.out_len.trans (Nat.le_succ k), h.out_val⟩
  | some q =>
    cases hf : par.1.extra.find? (·.1 = u.1.key par.2.2.2 q) with
    | none =>
      simp only [raStepT, hs, hf]
      have hbase := inv_step_of_descLen_le (descLen_base_le par.1) h.cfg
      refine ⟨hbase.1, ?_, ?_, ?_, ?_, ?_⟩
      · exact h.desc_len.trans (by omega)
      · exact h.cond_len.trans (by omega)
      · exact h.lang_len.trans (by omega)
      · have hout := h.out_len
        cases hr : (step par.1.base par.2.2.2 u.1).2 with
        | none => simpa [hr] using hout.trans (Nat.le_succ k)
        | some v =>
          have hlen : u.2.2.2.2.length + 1 ≤ k + 1 := by omega
          simpa [hr] using hlen
      · intro o ho
        have hm := List.mem_append.mp ho
        rcases hm with ho | ho
        · exact h.out_val o ho
        · cases hr : (step par.1.base par.2.2.2 u.1).2 with
          | none => simp [hr] at ho
          | some v =>
            have hov : o = v := by simpa [hr] using ho
            subst o
            simpa [hr] using hbase.2
    | some e =>
      rcases e with ⟨key, instr⟩
      cases hinstr : instr with
      | push ch b next =>
        have hf' : par.1.extra.find? (·.1 = u.1.key par.2.2.2 q) =
            some (key, RAInstr.push ch b next) := by simpa [hinstr] using hf
        have he : (key, RAInstr.push ch b next) ∈ par.1.extra :=
          List.mem_of_find?_eq_some hf'
        have hnext : next ≤ raBound par.1 := by
          apply le_raBound_of_mem_extra he
          simp [RAInstr.states]
        simp only [raStepT, hs, hf']
        have hset : Inv (raBound par.1) par.2.2.2.length k (setState u next).1 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [setState] using hnext
          · simpa [setState] using h.cfg.inputPos
          · simpa [setState] using h.cfg.tapes
          · intro t ht
            simpa [setState] using h.cfg.workTapes t ht
        have hcfg := inv_mono_D le_rfl (Nat.le_succ k)
          hset
        cases ch with
        | desc =>
          simp only [setBuf, setState]
          refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
          · have hd := h.desc_len
            have hlen : u.2.1.length + 1 ≤ k + 1 := by omega
            simpa [bufOf, List.length_append] using hlen
          · exact h.cond_len.trans (Nat.le_succ k)
          · exact h.lang_len.trans (Nat.le_succ k)
          · exact h.out_len.trans (Nat.le_succ k)
          · exact h.out_val
        | cond =>
          simp only [setBuf, setState]
          refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
          · exact h.desc_len.trans (Nat.le_succ k)
          · have hc := h.cond_len
            have hlen : u.2.2.1.length + 1 ≤ k + 1 := by omega
            simpa [bufOf, List.length_append] using hlen
          · exact h.lang_len.trans (Nat.le_succ k)
          · exact h.out_len.trans (Nat.le_succ k)
          · exact h.out_val
        | lang =>
          simp only [setBuf, setState]
          refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
          · exact h.desc_len.trans (Nat.le_succ k)
          · exact h.cond_len.trans (Nat.le_succ k)
          · have hl := h.lang_len
            have hlen : u.2.2.2.1.length + 1 ≤ k + 1 := by omega
            simpa [bufOf, List.length_append] using hlen
          · exact h.out_len.trans (Nat.le_succ k)
          · exact h.out_val
      | submit ch onF onT onB =>
        have hf' : par.1.extra.find? (·.1 = u.1.key par.2.2.2 q) =
            some (key, RAInstr.submit ch onF onT onB) := by simpa [hinstr] using hf
        have he : (key, RAInstr.submit ch onF onT onB) ∈ par.1.extra :=
          List.mem_of_find?_eq_some hf'
        have hF : onF ≤ raBound par.1 := by
          apply le_raBound_of_mem_extra he
          simp [RAInstr.states]
        have hT : onT ≤ raBound par.1 := by
          apply le_raBound_of_mem_extra he
          simp [RAInstr.states]
        have hB : onB ≤ raBound par.1 := by
          apply le_raBound_of_mem_extra he
          simp [RAInstr.states]
        have hnext : answerState
            (raQueryAns par.1 par.2.1 par.2.2.1 a ch (bufOf u ch)) onF onT onB ≤
              raBound par.1 := by
          cases haq : raQueryAns par.1 par.2.1 par.2.2.1 a ch (bufOf u ch) with
          | none => simpa [answerState, haq] using hB
          | some b => cases b <;> simp [answerState, hF, hT]
        simp only [raStepT, hs, hf']
        have hset : Inv (raBound par.1) par.2.2.2.length k
            (setState u (answerState
              (raQueryAns par.1 par.2.1 par.2.2.1 a ch (bufOf u ch)) onF onT onB)).1 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [setState] using hnext
          · simpa [setState] using h.cfg.inputPos
          · simpa [setState] using h.cfg.tapes
          · intro t ht
            simpa [setState] using h.cfg.workTapes t ht
        have hcfg := inv_mono_D le_rfl (Nat.le_succ k)
          hset
        cases ch with
        | desc =>
          simp only [setBuf, setState]
          refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · exact h.cond_len.trans (Nat.le_succ k)
          · exact h.lang_len.trans (Nat.le_succ k)
          · exact h.out_len.trans (Nat.le_succ k)
          · exact h.out_val
        | cond =>
          simp only [setBuf, setState]
          refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
          · exact h.desc_len.trans (Nat.le_succ k)
          · simp
          · exact h.lang_len.trans (Nat.le_succ k)
          · exact h.out_len.trans (Nat.le_succ k)
          · exact h.out_val
        | lang =>
          simp only [setBuf, setState]
          refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_⟩
          · exact h.desc_len.trans (Nat.le_succ k)
          · exact h.cond_len.trans (Nat.le_succ k)
          · simp
          · exact h.out_len.trans (Nat.le_succ k)
          · exact h.out_val

/-- The input of a clocked run: parameters and a unary step count. -/
abbrev RARunIn : Type := RAPar × ℕ

/-- The encoding of the input of a clocked run. -/
abbrev eRARunIn : RARunIn ↪ List Bool := encProd eRAPar encUnary

private theorem length_eRATuple_le_poly_of_inv_bounds {DD X k N : ℕ} {u : RATuple}
    (h : RAInv DD X k u) (hDD : DD ≤ N) (hX : X ≤ N) (hk : k ≤ N) (hN : 6 ≤ N) :
    (eRATuple u).length ≤ 100 * N ^ 3 := by
  have hNleN2 : N ≤ N ^ 2 := by
    have h1 : 1 ≤ N := by omega
    simpa [pow_two] using Nat.mul_le_mul_right N h1
  have hN2leN3 : N ^ 2 ≤ N ^ 3 := by
    have h1 : 1 ≤ N := by omega
    calc
      N ^ 2 = N ^ 2 * 1 := by simp
      _ ≤ N ^ 2 * N := Nat.mul_le_mul_left _ h1
      _ = N ^ 3 := by simp [pow_succ]
  have h6NleN2 : 6 * N ≤ N ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_right N hN
  have hTape : tapeBound DD k ≤ 17 * N ^ 2 := by
    calc
      tapeBound DD k ≤ 2 * (N + 1) + 2 + 3 * (2 * N) * (2 * N + 3) := by
        unfold tapeBound
        gcongr
      _ = 12 * N ^ 2 + 20 * N + 4 := by ring
      _ ≤ 17 * N ^ 2 := by nlinarith [h6NleN2, hN]
  have hCfg : cfgBound DD X k ≤ 36 * N ^ 3 := by
    calc
      cfgBound DD X k ≤
          2 * (N + 1) + 1 + (2 * (N + 1) + 1 + N * (2 * (17 * N ^ 2) + 1)) := by
        unfold cfgBound
        gcongr
      _ = 34 * N ^ 3 + 5 * N + 6 := by ring
      _ ≤ 36 * N ^ 3 := by nlinarith [h6NleN2, hN2leN3]
  have hCfgLen := length_eCfg_le_cfgBound h.cfg
  have hOutputEntry : ∀ o ∈ u.2.2.2.2, (encUnary o).length ≤ N := by
    intro o ho
    simpa [encUnary_apply] using (h.out_val o ho).trans hDD
  have hOutput : (encList encUnary u.2.2.2.2).length ≤ 3 * N ^ 2 := by
    calc
      (encList encUnary u.2.2.2.2).length ≤
          u.2.2.2.2.length * (2 * N + 1) :=
        length_encList_le encUnary u.2.2.2.2 hOutputEntry
      _ ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ (h.out_len.trans hk)
      _ ≤ 3 * N ^ 2 := by nlinarith [hNleN2]
  have hDescBuf : u.2.1.length ≤ N := h.desc_len.trans hk
  have hCondBuf : u.2.2.1.length ≤ N := h.cond_len.trans hk
  have hLangBuf : u.2.2.2.1.length ≤ N := h.lang_len.trans hk
  simp only [eRATuple, length_encProd, encBits_apply]
  have hNleN3 : N ≤ N ^ 3 := hNleN2.trans hN2leN3
  have hOneN3 : 1 ≤ N ^ 3 := by
    have hOneN2 : 1 ≤ N ^ 2 := by nlinarith [hN]
    exact hOneN2.trans hN2leN3
  nlinarith [hCfgLen.trans hCfg, hNleN3, hOneN3, hN2leN3]

/-- A tuple reachable in `k ≤ t` steps has encoded length at most `100 (n + 6)^3`, where `n` is
the length of the encoded run input. -/
theorem length_eRATuple_le_poly (z : RARunIn) {k : ℕ} (hk : k ≤ z.2) {u : RATuple}
    (h : RAInv (raBound z.1.1) z.1.2.2.2.length k u) :
    (eRATuple u).length ≤ 100 * ((eRARunIn z).length + 6) ^ 3 := by
  have hN : 6 ≤ (eRARunIn z).length + 6 := by omega
  have hDesc : raBound z.1.1 ≤ (eRARunIn z).length := by
    change (eRADesc z.1.1).length ≤ (encProd eRAPar encUnary z).length
    simp only [length_encProd, eRAPar, length_encProd]
    omega
  have hInput : z.1.2.2.2.length ≤ (eRARunIn z).length := by
    have hx := length_le_length_encList encUnary z.1.2.2.2
    change z.1.2.2.2.length ≤ (encProd eRAPar encUnary z).length
    simp only [length_encProd, eRAPar, length_encProd]
    omega
  have hClock : z.2 ≤ (eRARunIn z).length := by
    change z.2 ≤ (encProd eRAPar encUnary z).length
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hDescN : raBound z.1.1 ≤ (eRARunIn z).length + 6 := by omega
  have hInputN : z.1.2.2.2.length ≤ (eRARunIn z).length + 6 := by omega
  have hkN : k ≤ (eRARunIn z).length + 6 := (hk.trans hClock).trans (by omega)
  exact length_eRATuple_le_poly_of_inv_bounds h hDescN hInputN hkN hN

/-- The tuple after `t` steps under the empty oracle. -/
def raRunEmpty (z : RARunIn) : RATuple := (raStepT z.1 false)^[z.2] (raInitT z.1.1)

/-- Clocked runs under the empty oracle are polynomial-time computable. -/
theorem computableInPolyTime_raRunEmpty : ComputableInPolyTime raRunEmpty eRARunIn eRATuple := by
  have hpar : ComputableInPolyTime (fun z : RARunIn => z.1) eRARunIn eRAPar :=
    ComputableInPolyTime.fst eRAPar encUnary
  have hcount : ComputableInPolyTime (fun z : RARunIn => z.2) eRARunIn encUnary :=
    ComputableInPolyTime.snd eRAPar encUnary
  have hbaseDesc : ComputableInPolyTime (fun z : RARunIn => z.1.1.base)
      eRARunIn eDesc := by
    exact computableInPolyTime_RADesc_base.comp <|
      (ComputableInPolyTime.fst eRADesc
        (encProd encBits (encProd encBits (encList encUnary)))).comp hpar
  have hinit : ComputableInPolyTime (fun z : RARunIn => raInitT z.1.1)
      eRARunIn eRATuple := by
    unfold raInitT
    exact (Turing.MultiTapeTM.Universal.computableInPolyTime_init.comp hbaseDesc).prod
      ((ComputableInPolyTime.const []).prod
        ((ComputableInPolyTime.const []).prod
          ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const []))))
  have hstepInput : ComputableInPolyTime
      (fun p : RAPar × RATuple => (p.1, (false, p.2)))
      (encProd eRAPar eRATuple) (encProd eRAPar (encProd encBool eRATuple)) := by
    exact (ComputableInPolyTime.fst eRAPar eRATuple).prod
      ((ComputableInPolyTime.const false).prod
        (ComputableInPolyTime.snd eRAPar eRATuple))
  have hstep : ComputableInPolyTime (fun p : RAPar × RATuple => raStepT p.1 false p.2)
      (encProd eRAPar eRATuple) eRATuple := computableInPolyTime_raStepT.comp hstepInput
  let invariant : RARunIn → ℕ → RATuple → Prop :=
    fun z k u => RAInv (raBound z.1.1) z.1.2.2.2.length k u
  have hloop := ComputableInPolyTime.iterateWith_spec
    (par := fun z : RARunIn => z.1) (count := fun z => z.2)
    (init := fun z => raInitT z.1.1) (step := fun p u => raStepT p false u)
    hpar hcount hinit hstep invariant
    (by
      intro z
      exact raInv_init z.1.1 z.1.2.2.2)
    (by
      intro z i u _ hu
      exact raInv_step z.1 false hu)
    (size := fun z => 100 * ((eRARunIn z).length + 6) ^ 3)
    (PolyBounded.of_forall_le (100 * 6 ^ 3) 3 fun z => by
      calc
        100 * ((eRARunIn z).length + 6) ^ 3 ≤
            100 * (6 * ((eRARunIn z).length + 1)) ^ 3 := by
          gcongr
          omega
        _ = 100 * 6 ^ 3 * ((eRARunIn z).length + 1) ^ 3 := by ring)
    (by
      intro z i u hi hu
      exact length_eRATuple_le_poly z hi hu)
  change ComputableInPolyTime
    (fun z : RARunIn => (raStepT z.1 false)^[z.2] (raInitT z.1.1)) eRARunIn eRATuple
  exact hloop.1

/-- `raRunEmpty` is the clocked run under the empty oracle. -/
theorem raRunEmpty_eq (D : RADesc) (d y : List Bool) (x : List ℕ) (t : ℕ) :
    raRunEmpty ((D, d, y, x), t) = (D.runFor d y ∅ x t).toTuple := by
  simpa [raRunEmpty] using (toTuple_runFor_empty D d y x t).symm

/-- The per-bit read-out of a tuple: `some` of whether the output is the accepting symbol if the
run has halted, `none` otherwise. -/
def raPost (u : RATuple) : Option Bool :=
  if u.1.state.isNone then some (decide (u.2.2.2.2 = [1])) else none

/-- The global read-out of a tuple: `some` of the output bits if the run has halted, `none`
otherwise. -/
def oraclePost (u : RATuple) : Option (List Bool) :=
  if u.1.state.isNone then some (u.2.2.2.2.map (· != 0)) else none

/-- The run input of a per-bit query `(y, p, (j, b), t)`. -/
def raPrep (i : List Bool × (List Bool × ((ℕ × Option Bool) × ℕ))) : RARunIn :=
  let p := i.2.1
  let d := Cslib.Encoding.dropDelimited p
  ((decodeRADesc (Cslib.Encoding.undelimit p), d, i.1,
    (encRAInput (i.2.2.1, d)).map eBit), i.2.2.2)

/-- The run input of a global-output run `(p, t)`. -/
def oraclePrep (i : List Bool × ℕ) : RARunIn :=
  ((decodeRADesc (Cslib.Encoding.undelimit i.1), [], [],
    (Cslib.Encoding.dropDelimited i.1).map eBit), i.2)

/-- `raAccept` is the per-bit read-out of the run tuple. -/
theorem raAccept_eq_raPost (A : Set (List Bool)) (y p : List Bool) (j : ℕ) (b : Option Bool)
    (t : ℕ) :
    raAccept A y p j b t =
      raPost ((decodeRADesc (Cslib.Encoding.undelimit p)).runFor (Cslib.Encoding.dropDelimited p)
        y A ((encRAInput ((j, b), Cslib.Encoding.dropDelimited p)).map eBit) t).toTuple := by
  simp only [raAccept, raPost, RAConfig.toTuple]
  rfl

/-- `oracleUniversalTMRunFor` is the global read-out of the run tuple. -/
theorem oracleUniversalTMRunFor_eq_oraclePost (A : Set (List Bool)) (p : List Bool) (t : ℕ) :
    oracleUniversalTMRunFor A p t =
      oraclePost ((decodeRADesc (Cslib.Encoding.undelimit p)).runFor [] [] A
        ((Cslib.Encoding.dropDelimited p).map eBit) t).toTuple := by
  simp only [oracleUniversalTMRunFor, oraclePost, RAConfig.toTuple]
  rfl

/-- Per-bit acceptance under the empty oracle is polynomial-time computable, with the clock in
unary. -/
theorem computableInPolyTime_raAccept :
    ComputableInPolyTime
      (fun i : List Bool × (List Bool × ((ℕ × Option Bool) × ℕ)) =>
        raAccept ∅ i.1 i.2.1 i.2.2.1.1 i.2.2.1.2 i.2.2.2)
      (encProd encBits (encProd encBits
        (encProd (encProd encNat (encSilentOption encBool)) encUnary)))
      (encSilentOption encBool) := by
  let input : (List Bool × (List Bool × ((ℕ × Option Bool) × ℕ))) ↪ List Bool :=
    encProd encBits (encProd encBits
      (encProd (encProd encNat (encSilentOption encBool)) encUnary))
  have hdecode : ComputableInPolyTime decodeRADesc encBits eRADesc := by
    obtain ⟨_, _, h⟩ := exists_computableInDegree_decodeRADesc
    exact h.computableInPolyTime
  have hprep : ComputableInPolyTime raPrep input eRARunIn := by
    have htail : ComputableInPolyTime (fun i => i.2) input
        (encProd encBits (encProd (encProd encNat (encSilentOption encBool)) encUnary)) :=
      ComputableInPolyTime.snd _ _
    have hp : ComputableInPolyTime (fun i => i.2.1) input encBits :=
      (ComputableInPolyTime.fst _ _).comp htail
    have hcond : ComputableInPolyTime (fun i => i.2.2) input
        (encProd (encProd encNat (encSilentOption encBool)) encUnary) :=
      (ComputableInPolyTime.snd _ _).comp htail
    have hjb : ComputableInPolyTime (fun i => i.2.2.1) input
        (encProd encNat (encSilentOption encBool)) :=
      (ComputableInPolyTime.fst _ _).comp hcond
    have ht : ComputableInPolyTime (fun i => i.2.2.2) input encUnary :=
      (ComputableInPolyTime.snd _ _).comp hcond
    have hd : ComputableInPolyTime (fun i => Cslib.Encoding.dropDelimited i.2.1)
        input encBits := ComputableInPolyTime.dropDelimited.comp hp
    have hdesc : ComputableInPolyTime
        (fun i => decodeRADesc (Cslib.Encoding.undelimit i.2.1)) input eRADesc :=
      hdecode.comp (ComputableInPolyTime.undelimit.comp hp)
    have hdata : ComputableInPolyTime
        (fun i => (encRAInput (i.2.2.1, Cslib.Encoding.dropDelimited i.2.1)).map eBit)
        input (encList encUnary) :=
      computableInPolyTime_map_eBit.comp (hjb.prod hd).encoding_comp
    have hy : ComputableInPolyTime (fun i => i.1) input encBits :=
      ComputableInPolyTime.fst _ _
    have hparams : ComputableInPolyTime
        (fun i => (decodeRADesc (Cslib.Encoding.undelimit i.2.1),
          (Cslib.Encoding.dropDelimited i.2.1, (i.1,
            (encRAInput (i.2.2.1, Cslib.Encoding.dropDelimited i.2.1)).map eBit))))
        input eRAPar := hdesc.prod (hd.prod (hy.prod hdata))
    change ComputableInPolyTime raPrep input eRARunIn
    exact hparams.prod ht
  have hpost : ComputableInPolyTime raPost eRATuple (encSilentOption encBool) := by
    have hcfg : ComputableInPolyTime (fun u : RATuple => u.1) eRATuple eCfg :=
      ComputableInPolyTime.fst _ _
    have hstate := eCfg_state_polyTime hcfg
    have hsomeState : ComputableInPolyTime (fun u : RATuple => u.1.state.isSome)
        eRATuple encBool := (ComputableInDegree.isSome encUnary).computableInPolyTime.comp hstate
    have hhalt : ComputableInPolyTime (fun u : RATuple => u.1.state.isNone)
        eRATuple encBool := (ComputableInPolyTime.bool_not.comp hsomeState).of_enc_eq fun u => by
          cases h : u.1.state <;> simp [h]
    have hbufs : ComputableInPolyTime (fun u : RATuple => u.2) eRATuple
        (encProd encBits (encProd encBits (encProd encBits (encList encUnary)))) :=
      ComputableInPolyTime.snd _ _
    have hbufs₁ := (ComputableInPolyTime.snd _ _).comp hbufs
    have hbufs₂ := (ComputableInPolyTime.snd _ _).comp hbufs₁
    have hbufs₃ := (ComputableInPolyTime.snd _ _).comp hbufs₂
    have hout : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2)
        eRATuple (encList encUnary) := hbufs₃
    have htest : ComputableInPolyTime
        (fun u : RATuple => decide (u.2.2.2.2 = [1])) eRATuple encBool :=
      ComputableInPolyTime.decide_eq' hout (.const [1])
    have hyes : ComputableInPolyTime
        (fun u : RATuple => some (decide (u.2.2.2.2 = [1]))) eRATuple
        (encSilentOption encBool) :=
      ComputableInDegree.optionSome.computableInPolyTime.comp htest
    have hno : ComputableInPolyTime (fun _ : RATuple => none)
        eRATuple (encSilentOption encBool) := .const none
    change ComputableInPolyTime
      (fun u : RATuple => if u.1.state.isNone then some (decide (u.2.2.2.2 = [1])) else none)
      eRATuple (encSilentOption encBool)
    exact hhalt.ite' hyes hno
  have hrun : ComputableInPolyTime (fun i => raRunEmpty (raPrep i)) input eRATuple :=
    computableInPolyTime_raRunEmpty.comp hprep
  have hcompose : ComputableInPolyTime
      (fun i => raPost (raRunEmpty (raPrep i))) input (encSilentOption encBool) :=
    hpost.comp hrun
  exact hcompose.of_enc_eq fun ⟨y, ⟨p, ⟨⟨j, b⟩, t⟩⟩⟩ => by
    dsimp [raPrep]
    rw [raAccept_eq_raPost, raRunEmpty_eq]
    simp [encRAInput]

/-- Global-output runs under the empty oracle are polynomial-time computable, with the clock in
unary. -/
theorem computableInPolyTime_oracleUniversalTMRunFor :
    ComputableInPolyTime (fun i : List Bool × ℕ => oracleUniversalTMRunFor ∅ i.1 i.2)
      (encProd encBits encUnary) (encSilentOption encBits) := by
  have hdecode : ComputableInPolyTime decodeRADesc encBits eRADesc := by
    obtain ⟨_, _, h⟩ := exists_computableInDegree_decodeRADesc
    exact h.computableInPolyTime
  have hprep : ComputableInPolyTime oraclePrep (encProd encBits encUnary) eRARunIn := by
    unfold oraclePrep eRARunIn
    fun_prop
  have hisNone : ComputableInPolyTime (fun o : Option ℕ => o.isNone) eSym encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome .id')).of_enc_eq
      fun o => by cases o <;> rfl
  have hcfg : ComputableInPolyTime (fun u : RATuple => u.1) eRATuple eCfg :=
    ComputableInPolyTime.fst eCfg _
  have hstate : ComputableInPolyTime (fun u : RATuple => u.1.state) eRATuple eSym :=
    eCfg_state_polyTime hcfg
  have hhalt : ComputableInPolyTime (fun u : RATuple => u.1.state.isNone) eRATuple encBool :=
    hisNone.comp hstate
  have houtput : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2) eRATuple
      (encList encUnary) := by
    fun_prop
  have hbits : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2.map (· != 0))
      eRATuple encBits := computableInPolyTime_map_ne_zero.comp houtput
  have hsome : ComputableInPolyTime (fun u : RATuple => some (u.2.2.2.2.map (· != 0)))
      eRATuple (encOption encBits) := (ComputableInPolyTime.optionSome encBits).comp hbits
  have hpost : ComputableInPolyTime oraclePost eRATuple (encSilentOption encBits) := by
    unfold oraclePost
    exact ComputableInPolyTime.ite' hhalt hsome (ComputableInPolyTime.const none)
  have hrun : ComputableInPolyTime (fun i : List Bool × ℕ => raRunEmpty (oraclePrep i))
      (encProd encBits encUnary) eRATuple :=
    computableInPolyTime_raRunEmpty.comp hprep
  have hcompose : ComputableInPolyTime
      (fun i : List Bool × ℕ => oraclePost (raRunEmpty (oraclePrep i)))
      (encProd encBits encUnary) (encSilentOption encBits) := hpost.comp hrun
  exact hcompose.of_enc_eq fun ⟨p, t⟩ => by
    dsimp [oraclePrep]
    rw [oracleUniversalTMRunFor_eq_oraclePost, raRunEmpty_eq]

/-- One step as an oracle computation: request the `lang` buffer, then step with the answer. -/
def raStepQ (par : RAPar) (u : RATuple) : Cslib.Complexity.WordQueryComp Unit RATuple :=
  (fun a => raStepT par a u) <$> Cslib.Complexity.queryBit (bufOf u .lang)

/-- The oracle loop: `t` oracle steps from the initial tuple. -/
def raRunQ (z : RARunIn) : Cslib.Complexity.WordQueryComp Unit RATuple :=
  OracleComp.iterate z.2 (raStepQ z.1) (raInitT z.1.1)

/-- Against the language oracle of `A`, the oracle loop computes the clocked run with oracle
`A`. -/
theorem interpret_raRunQ (A : Set (List Bool)) (D : RADesc) (d y : List Bool) (x : List ℕ)
    (t : ℕ) :
    OracleComp.interpret (m := Id) (Cslib.Complexity.languageOracle A)
      (raRunQ ((D, d, y, x), t)) = (D.runFor d y A x t).toTuple := by
  classical
  rw [raRunQ, OracleComp.interpret_id_iterate]
  simp only [raStepQ, OracleComp.interpret_map, Cslib.Complexity.interpret_queryBit]
  change (fun u => raStepT (D, d, y, x) (decide (bufOf u .lang ∈ A)) u)^[t]
    (raInitT D) = (D.runFor d y A x t).toTuple
  rw [← toTuple_runFor]

/-- The oracle loop is a polynomial-time oracle computation. -/
theorem isOraclePPTOn_raRunQ :
    Cslib.Probability.IsOraclePPTOn eRARunIn eRATuple
      (fun z => OracleComp.interpret ProbOracleComp.query (raRunQ z)) := by
  have hcount : ComputableInPolyTime (fun z : RARunIn => z.2) eRARunIn encUnary :=
    ComputableInPolyTime.snd eRAPar encUnary
  have hpar : ComputableInPolyTime (fun z : RARunIn => z.1) eRARunIn eRAPar :=
    ComputableInPolyTime.fst eRAPar encUnary
  have hbaseDesc : ComputableInPolyTime (fun z : RARunIn => z.1.1.base)
      eRARunIn eDesc := by
    exact computableInPolyTime_RADesc_base.comp <|
      (ComputableInPolyTime.fst eRADesc
        (encProd encBits (encProd encBits (encList encUnary)))).comp hpar
  have hinitial : ComputableInPolyTime (fun z : RARunIn => raInitT z.1.1)
      eRARunIn eRATuple := by
    unfold raInitT
    exact (Turing.MultiTapeTM.Universal.computableInPolyTime_init.comp hbaseDesc).prod
      ((ComputableInPolyTime.const []).prod
        ((ComputableInPolyTime.const []).prod
          ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const []))))
  have htuple : ComputableInPolyTime (fun p : RARunIn × RATuple => p.2)
      (encProd eRARunIn eRATuple) eRATuple := ComputableInPolyTime.snd _ _
  have hchannel : ComputableInPolyTime (fun _ : RARunIn × RATuple => RAChannel.lang)
      (encProd eRARunIn eRATuple) eRAChannel := ComputableInPolyTime.const _
  have hreq : ComputableInPolyTime (fun p : RARunIn × RATuple => bufOf p.2 .lang)
      (encProd eRARunIn eRATuple) encBits :=
    computableInPolyTime_bufOf.comp (htuple.prod hchannel)
  have hf : ComputableInPolyTime
      (fun p : (RARunIn × RATuple) × Bool => raStepT p.1.1.1 p.2 p.1.2)
      (encProd (encProd eRARunIn eRATuple) encBool) eRATuple := by
    have hpair : ComputableInPolyTime (fun p : (RARunIn × RATuple) × Bool => p.1)
        (encProd (encProd eRARunIn eRATuple) encBool) (encProd eRARunIn eRATuple) :=
      ComputableInPolyTime.fst _ _
    have hz : ComputableInPolyTime (fun p : (RARunIn × RATuple) × Bool => p.1.1)
        (encProd (encProd eRARunIn eRATuple) encBool) eRARunIn :=
      (ComputableInPolyTime.fst _ _).comp hpair
    have hpar' : ComputableInPolyTime (fun p : (RARunIn × RATuple) × Bool => p.1.1.1)
        (encProd (encProd eRARunIn eRATuple) encBool) eRAPar :=
      (ComputableInPolyTime.fst _ _).comp hz
    have hu : ComputableInPolyTime (fun p : (RARunIn × RATuple) × Bool => p.1.2)
        (encProd (encProd eRARunIn eRATuple) encBool) eRATuple :=
      (ComputableInPolyTime.snd _ _).comp hpair
    have ha : ComputableInPolyTime (fun p : (RARunIn × RATuple) × Bool => p.2)
        (encProd (encProd eRARunIn eRATuple) encBool) encBool :=
      ComputableInPolyTime.snd _ _
    exact computableInPolyTime_raStepT.comp (hpar'.prod (ha.prod hu))
  have hstep : Cslib.Probability.IsOraclePPTOn (encProd eRARunIn eRATuple) eRATuple
      (fun pair => OracleComp.interpret ProbOracleComp.query (raStepQ pair.1.1 pair.2)) :=
    ((Cslib.Complexity.isOraclePPTOn_queryBit hreq).map_with
      (f := fun (pair : RARunIn × RATuple) (a : Bool) => raStepT pair.1.1 a pair.2) hf).congr
      (fun _ _ _ _ => by
        simp only [raStepQ, OracleComp.interpret_map])
  let invariant : RARunIn → ℕ → RATuple → Prop :=
    fun z i u => RAInv (raBound z.1.1) z.1.2.2.2.length i u
  have hloop := Cslib.Probability.IsOraclePPTOn.iterateWith_spec
    (input := eRARunIn) (stateEncoding := eRATuple)
    (count := fun z : RARunIn => z.2) (initial := fun z => raInitT z.1.1)
    (step := fun z u => OracleComp.interpret ProbOracleComp.query (raStepQ z.1 u))
    hcount hinitial hstep invariant
    (fun z => raInv_init z.1.1 z.1.2.2.2)
    (fun z i u _ hu next hnext => by
      simp only [raStepQ, OracleComp.interpret_map] at hnext
      obtain ⟨a, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact raInv_step z.1 a hu)
    (size := fun z => 100 * ((eRARunIn z).length + 6) ^ 3)
    (PolyBounded.of_forall_le (100 * 6 ^ 3) 3 fun z => by
      calc
        100 * ((eRARunIn z).length + 6) ^ 3 ≤
            100 * (6 * ((eRARunIn z).length + 1)) ^ 3 := by
          gcongr
          omega
        _ = 100 * 6 ^ 3 * ((eRARunIn z).length + 1) ^ 3 := by ring)
    (fun z i u hi hu => length_eRATuple_le_poly z hi hu)
  simpa only [raRunQ, OracleComp.interpret_iterate] using hloop.1

/-- Per-bit acceptance with oracle `A` is computable in polynomial time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_raAccept (A : Set (List Bool)) :
    Cslib.Complexity.ComputableInPolyTimeWithOracle A
      (fun i : List Bool × (List Bool × ((ℕ × Option Bool) × ℕ)) =>
        raAccept A i.1 i.2.1 i.2.2.1.1 i.2.2.1.2 i.2.2.2)
      (encProd encBits (encProd encBits
        (encProd (encProd encNat (encSilentOption encBool)) encUnary)))
      (encSilentOption encBool) := by
  let input : (List Bool × (List Bool × ((ℕ × Option Bool) × ℕ))) ↪ List Bool :=
    encProd encBits (encProd encBits
      (encProd (encProd encNat (encSilentOption encBool)) encUnary))
  have hdecode : ComputableInPolyTime decodeRADesc encBits eRADesc := by
    obtain ⟨d, e, h⟩ := exists_computableInDegree_decodeRADesc
    exact h.computableInPolyTime
  have hprep : ComputableInPolyTime raPrep input eRARunIn := by
    have htail : ComputableInPolyTime (fun i => i.2) input
        (encProd encBits (encProd (encProd encNat (encSilentOption encBool)) encUnary)) :=
      ComputableInPolyTime.snd _ _
    have hp : ComputableInPolyTime (fun i => i.2.1) input encBits :=
      (ComputableInPolyTime.fst _ _).comp htail
    have hcond : ComputableInPolyTime (fun i => i.2.2) input
        (encProd (encProd encNat (encSilentOption encBool)) encUnary) :=
      (ComputableInPolyTime.snd _ _).comp htail
    have hjb : ComputableInPolyTime (fun i => i.2.2.1) input
        (encProd encNat (encSilentOption encBool)) :=
      (ComputableInPolyTime.fst _ _).comp hcond
    have ht : ComputableInPolyTime (fun i => i.2.2.2) input encUnary :=
      (ComputableInPolyTime.snd _ _).comp hcond
    have hd : ComputableInPolyTime (fun i => Cslib.Encoding.dropDelimited i.2.1)
        input encBits := ComputableInPolyTime.dropDelimited.comp hp
    have hdesc : ComputableInPolyTime
        (fun i => decodeRADesc (Cslib.Encoding.undelimit i.2.1)) input eRADesc :=
      hdecode.comp (ComputableInPolyTime.undelimit.comp hp)
    have hdata : ComputableInPolyTime
        (fun i => (encRAInput (i.2.2.1, Cslib.Encoding.dropDelimited i.2.1)).map eBit)
        input (encList encUnary) :=
      computableInPolyTime_map_eBit.comp (hjb.prod hd).encoding_comp
    have hy : ComputableInPolyTime (fun i => i.1) input encBits :=
      ComputableInPolyTime.fst _ _
    have hparams : ComputableInPolyTime
        (fun i => (decodeRADesc (Cslib.Encoding.undelimit i.2.1),
          (Cslib.Encoding.dropDelimited i.2.1, (i.1,
            (encRAInput (i.2.2.1, Cslib.Encoding.dropDelimited i.2.1)).map eBit))))
        input eRAPar := hdesc.prod (hd.prod (hy.prod hdata))
    change ComputableInPolyTime (fun i => raPrep i) input eRARunIn
    exact hparams.prod ht
  have hpost : ComputableInPolyTime raPost eRATuple (encSilentOption encBool) := by
    have hcfg : ComputableInPolyTime (fun u : RATuple => u.1) eRATuple eCfg :=
      ComputableInPolyTime.fst _ _
    have hstate := eCfg_state_polyTime hcfg
    have hsomeState : ComputableInPolyTime (fun u : RATuple => u.1.state.isSome)
        eRATuple encBool := (ComputableInDegree.isSome encUnary).computableInPolyTime.comp hstate
    have hhalt : ComputableInPolyTime (fun u : RATuple => u.1.state.isNone)
        eRATuple encBool := (ComputableInPolyTime.bool_not.comp hsomeState).of_enc_eq fun u => by
          cases h : u.1.state <;> simp [h]
    have hbufs : ComputableInPolyTime (fun u : RATuple => u.2) eRATuple
        (encProd encBits (encProd encBits (encProd encBits (encList encUnary)))) :=
      ComputableInPolyTime.snd _ _
    have hbufs₁ := (ComputableInPolyTime.snd _ _).comp hbufs
    have hbufs₂ := (ComputableInPolyTime.snd _ _).comp hbufs₁
    have hbufs₃ := (ComputableInPolyTime.snd _ _).comp hbufs₂
    have hout : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2)
        eRATuple (encList encUnary) := hbufs₃
    have htest : ComputableInPolyTime
        (fun u : RATuple => decide (u.2.2.2.2 = [1])) eRATuple encBool :=
      ComputableInPolyTime.decide_eq' hout (.const [1])
    have hyes : ComputableInPolyTime
        (fun u : RATuple => some (decide (u.2.2.2.2 = [1]))) eRATuple
        (encSilentOption encBool) :=
      ComputableInDegree.optionSome.computableInPolyTime.comp htest
    have hno : ComputableInPolyTime (fun _ : RATuple => none)
        eRATuple (encSilentOption encBool) := .const none
    change ComputableInPolyTime
      (fun u : RATuple => if u.1.state.isNone then some (decide (u.2.2.2.2 = [1])) else none)
      eRATuple (encSilentOption encBool)
    exact hhalt.ite' hyes hno
  let program : (List Bool × (List Bool × ((ℕ × Option Bool) × ℕ))) →
      Cslib.Complexity.WordQueryComp Unit (Option Bool) :=
    fun i => raPost <$> raRunQ (raPrep i)
  refine ⟨program, ?_, ?_⟩
  · have hrun : Cslib.Probability.IsOraclePPTOn input (encSilentOption encBool)
        (fun i => raPost <$> OracleComp.interpret ProbOracleComp.query (raRunQ (raPrep i))) := by
      simpa only [program, OracleComp.interpret_map] using
        (isOraclePPTOn_raRunQ.preprocess hprep).map hpost
    have hrun' : Cslib.Probability.IsOraclePPTOn input (encSilentOption encBool)
        (fun i => OracleComp.interpret ProbOracleComp.query (raPost <$> raRunQ (raPrep i))) := by
      simpa only [← OracleComp.interpret_map] using hrun
    exact hrun'.isOraclePolyTimeOn
  · intro i
    simp only [program, OracleComp.interpret_map]
    rw [interpret_raRunQ]
    exact (raAccept_eq_raPost A i.1 i.2.1 i.2.2.1.1 i.2.2.1.2 i.2.2.2).symm

/-- Global-output runs with oracle `A` are computable in polynomial time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_oracleUniversalTMRunFor (A : Set (List Bool)) :
    Cslib.Complexity.ComputableInPolyTimeWithOracle A
      (fun i : List Bool × ℕ => oracleUniversalTMRunFor A i.1 i.2)
      (encProd encBits encUnary) (encSilentOption encBits) := by
  have hdecode : ComputableInPolyTime decodeRADesc encBits eRADesc := by
    obtain ⟨_, _, h⟩ := exists_computableInDegree_decodeRADesc
    exact h.computableInPolyTime
  have hprep : ComputableInPolyTime oraclePrep (encProd encBits encUnary) eRARunIn := by
    unfold oraclePrep eRARunIn
    fun_prop
  have hisNone : ComputableInPolyTime (fun o : Option ℕ => o.isNone) eSym encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome .id')).of_enc_eq
      fun o => by cases o <;> rfl
  have hcfg : ComputableInPolyTime (fun u : RATuple => u.1) eRATuple eCfg :=
    ComputableInPolyTime.fst eCfg _
  have hstate : ComputableInPolyTime (fun u : RATuple => u.1.state) eRATuple eSym :=
    eCfg_state_polyTime hcfg
  have hhalt : ComputableInPolyTime (fun u : RATuple => u.1.state.isNone) eRATuple encBool :=
    hisNone.comp hstate
  have houtput : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2) eRATuple
      (encList encUnary) := by
    fun_prop
  have hbits : ComputableInPolyTime (fun u : RATuple => u.2.2.2.2.map (· != 0))
      eRATuple encBits := computableInPolyTime_map_ne_zero.comp houtput
  have hsome : ComputableInPolyTime (fun u : RATuple => some (u.2.2.2.2.map (· != 0)))
      eRATuple (encOption encBits) := (ComputableInPolyTime.optionSome encBits).comp hbits
  have hpost : ComputableInPolyTime oraclePost eRATuple (encSilentOption encBits) := by
    unfold oraclePost
    exact ComputableInPolyTime.ite' hhalt hsome (ComputableInPolyTime.const none)
  refine ⟨fun i => oraclePost <$> raRunQ (oraclePrep i), ?_, ?_⟩
  · have hrun : Cslib.Probability.IsOraclePPTOn (encProd encBits encUnary)
        (encSilentOption encBits)
        (fun i => oraclePost <$> OracleComp.interpret ProbOracleComp.query
          (raRunQ (oraclePrep i))) := by
      simpa only [OracleComp.interpret_map] using
        (isOraclePPTOn_raRunQ.preprocess hprep).map hpost
    have hrun' : Cslib.Probability.IsOraclePPTOn (encProd encBits encUnary)
        (encSilentOption encBits)
        (fun i => OracleComp.interpret ProbOracleComp.query
          (oraclePost <$> raRunQ (oraclePrep i))) := by
      simpa only [← OracleComp.interpret_map] using hrun
    exact hrun'.isOraclePolyTimeOn
  · intro i
    simp only [OracleComp.interpret_map, oraclePrep, interpret_raRunQ]
    rw [oracleUniversalTMRunFor_eq_oraclePost]
    rfl

end Cslib.Kolmogorov
