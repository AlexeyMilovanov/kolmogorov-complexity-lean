/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
public import KolmogorovFrontier.Shared.RandomAccess
public import KolmogorovFrontier.Shared.RAMeasures
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-!
# A single-query oracle compiler

For every function `F` of a data word and a condition that is computable in polynomial time, the
random-access description `singleQueryRA tm` built from a tidy machine `tm` for `F` first runs
`tm` with its output moved to a new last work tape, then pushes the computed word `Q` onto the
oracle buffer bit by bit (after checking that its first bit is `1`), submits the tail of `Q` to
the oracle, and emits the answer. Consequently, for every oracle `A`, the oracle program
`hdr ++ w` given `y` outputs, within a polynomial budget independent of `A`, the single bit
"`F (w, y)` starts with `true` and its tail belongs to `A`".

## Main definitions

* `Turing.MultiTapeTM.Universal.sqMachine`: `tm` followed by a handoff state.
* `Turing.MultiTapeTM.Universal.sqTailTable`, `Turing.MultiTapeTM.Universal.sqExtra`: the tail
  rows and the query instructions.
* `Turing.MultiTapeTM.Universal.singleQueryRA`: the gadget.

## Main results

* `Turing.MultiTapeTM.Universal.holds_sqBase`: the base table holds the compiled machine.
* `Turing.MultiTapeTM.Universal.RADesc.runFor_eq_of_forall_not_extra`: a random-access run equals
  its base run while no query instruction fires.
* `Turing.MultiTapeTM.Universal.singleQuery_handoff`,
  `Turing.MultiTapeTM.Universal.singleQuery_tail`: the configuration at the end of the compiled
  phase, and the tail.
* `Cslib.Kolmogorov.exists_condOracleRunFor_singleQuery`: the single-query compiler.

## References

* H. Buhrman, L. Fortnow, S. Laplante, *Resource-bounded Kolmogorov complexity revisited*,
  SIAM J. Comput. 31(3), 2002.
-/

public section

open Turing.MultiTapeTM

namespace Turing.MultiTapeTM.Universal

/-- The one-state machine whose only transition halts. -/
def sqHaltTM (k : ℕ) : Turing.MultiTapeTM k Bool Unit :=
  Turing.MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

/-- `tm` with its output moved to a new last work tape, then a handoff state `inr ()`. -/
noncomputable def sqMachine {k : ℕ} {State : Type} (tm : Turing.MultiTapeTM k Bool State) :
    Turing.MultiTapeTM (k + 1) Bool ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) :=
  tm.outputToWord.seq (sqHaltTM (k + 1))

/-- State numbering shifted above the five tail states `0, …, 4`. -/
noncomputable def sqEmb (σ : Type) [Fintype σ] : σ ↪ ℕ :=
  ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans (addLeftEmbedding 5)

/-- The three tape symbols: blank, `0` and `1`. -/
def sqSyms : List (Option ℕ) := [none, some 0, some 1]

/-- The work-tape part of a tail key: the first `k` tapes blank and `r` under the last head. -/
def sqWork (k : ℕ) (r : Option ℕ) : List (Option ℕ) := List.replicate k none ++ [r]

/-- A tail action: leave the input head and the first `k` tapes alone, move the last head by `m`,
emit `o` and go to the state `q'`. -/
def sqAct (k : ℕ) (m : SignType) (o : Option ℕ) (q' : Option ℕ) : Act :=
  ⟨0, List.replicate k (none, 0) ++ [(none, m)], o, q'⟩

/-- One row per input symbol, in state `q` with `r` under the last head. -/
def sqRow (k q : ℕ) (r : Option ℕ) (a : Act) : List (Key × Act) :=
  sqSyms.map fun i => (⟨q, i, sqWork k r⟩, a)

/-- The tail rows: state `0` checks that the computed word starts with `1`, state `2` steps the
last head right, states `3` and `4` emit `0` and `1` and halt. -/
def sqTailTable (k : ℕ) : List (Key × Act) :=
  sqRow k 0 (some 1) (sqAct k 1 none (some 1)) ++
  sqRow k 0 (some 0) (sqAct k 0 none (some 3)) ++
  sqRow k 0 none (sqAct k 0 none (some 3)) ++
  sqSyms.flatMap (fun r => sqRow k 2 r (sqAct k 1 none (some 1))) ++
  sqSyms.flatMap (fun r => sqRow k 3 r (sqAct k 0 (some 0) none)) ++
  sqSyms.flatMap (fun r => sqRow k 4 r (sqAct k 0 (some 1) none))

/-- The query instructions: in the handoff state `qs`, push a junk bit on the unused description
buffer and go to state `0`; in state `1`, push the bit under the last head onto the oracle buffer
and go to `2`, or, on a blank, submit the oracle buffer and branch to `3` (no) or `4` (yes). -/
def sqExtra (k qs : ℕ) : List (Key × RAInstr) :=
  sqSyms.flatMap
      (fun r => sqSyms.map fun i => (⟨qs, i, sqWork k r⟩, RAInstr.push .desc false 0)) ++
    sqSyms.map (fun i => (⟨1, i, sqWork k (some 0)⟩, RAInstr.push .lang false 2)) ++
    sqSyms.map (fun i => (⟨1, i, sqWork k (some 1)⟩, RAInstr.push .lang true 2)) ++
    sqSyms.map (fun i => (⟨1, i, sqWork k none⟩, RAInstr.submit .lang 3 4 3))

/-- The base description: the compiled machine `sqMachine tm` with shifted state numbers, then
the tail rows. -/
noncomputable def sqBase {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : Desc :=
  let d := desc (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit (sqMachine tm)
  { d with table := d.table ++ sqTailTable k }

/-- The single-query gadget: the base description `sqBase tm` with the query instructions
`sqExtra`, the oracle channel on and the condition channel off. -/
noncomputable def singleQueryRA {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) : RADesc where
  useOracle := true
  useCond := false
  extra := sqExtra k (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (Sum.inr ()))
  base := sqBase tm

/-- The base table of the gadget holds every transition of the renamed compiled machine. -/
theorem holds_sqBase {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State)
    (q : (State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (inp : Option Bool)
    (work : Fin (k + 1) → Option Bool) :
    (sqBase tm).Holds ((sqMachine tm).map (sqEmb _) eBit) (sqEmb _ q) (inp.map eBit)
      (Option.map eBit ∘ work) := by
  let e := sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
  let M := sqMachine tm
  have hfind : (desc e eBit M).table.find? (fun a => a.1 = key (e q) (inp.map eBit)
      (Option.map eBit ∘ work)) = some (key (e q) (inp.map eBit)
        (Option.map eBit ∘ work), Act.ofAction ((M.tr q inp work).map e eBit)) := by
    have hmem : (key (e q) (inp.map eBit) (Option.map eBit ∘ work),
        Act.ofAction ((M.tr q inp work).map e eBit)) ∈ (desc e eBit M).table := by
      simp only [desc]
      apply List.mem_map.mpr
      exact ⟨(q, inp, work), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun a => decide
        (a.1 = key (e q) (inp.map eBit) (Option.map eBit ∘ work)))).mpr
          ⟨_, hmem, by simp⟩)
    obtain ⟨⟨q', inp', work'⟩, -, rfl⟩ :=
      List.mem_map.mp (List.mem_of_find?_eq_some ha)
    have hk := List.find?_some ha
    simp only [decide_eq_true_eq] at hk
    cases key_injective e eBit (a₁ := (q', inp', work')) (a₂ := (q, inp, work)) hk
    exact ha
  rw [Desc.holds_iff]
  change (((desc e eBit M).table ++ sqTailTable k).find?
      (fun a => a.1 = key (e q) (inp.map eBit) (Option.map eBit ∘ work))).map Prod.snd =
    some (Act.ofAction ((M.map e eBit).tr (e q) (inp.map eBit)
      (Option.map eBit ∘ work)))
  rw [List.find?_append, hfind]
  simp [tr_map]

/-- The base run of the gadget represents the run of the compiled machine at every time, through
well-shaped configurations. -/
theorem sqBase_iterate (k : ℕ) {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (u : List Bool) (t : ℕ) :
    Turing.Cfg.map (sqEmb _) eBit ((sqMachine tm).runFrom ((sqMachine tm).initCfg u) t) =
        SCfg.toCfg (k + 1) (u.map eBit)
          ((stepOut (sqBase tm) (u.map eBit))^[t] (init (sqBase tm), [])).1
          ((stepOut (sqBase tm) (u.map eBit))^[t] (init (sqBase tm), [])).2 ∧
      SCfg.WellShaped (k + 1) (u.map eBit)
        ((stepOut (sqBase tm) (u.map eBit))^[t] (init (sqBase tm), [])).1 := by
  exact toCfg_iterate_of_holds (sqEmb _) eBit (sqMachine tm) (sqBase tm) rfl rfl
    (holds_sqBase tm) u t

/-- A random-access run equals its base run with empty buffers as long as the base run visits
only states outside a set `Qx` containing the state of every query instruction. -/
theorem RADesc.runFor_eq_of_forall_not_extra (D : RADesc) (d y : List Bool)
    (A : Set (List Bool)) (x : List ℕ) (Qx : Set ℕ)
    (hQx : ∀ e ∈ D.extra, e.1.state ∈ Qx) (T : ℕ)
    (hT : ∀ i < T, ∀ q,
      ((stepOut D.base x)^[i] (Universal.init D.base, [])).1.state = some q → q ∉ Qx) :
    D.runFor d y A x T =
      ⟨((stepOut D.base x)^[T] (Universal.init D.base, [])).1, fun _ => [],
        ((stepOut D.base x)^[T] (Universal.init D.base, [])).2⟩ := by
  classical
  induction T with
  | zero =>
      simp [RADesc.runFor, RADesc.init]
  | succ T ih =>
      have hT' : ∀ i < T, ∀ q,
          ((stepOut D.base x)^[i] (Universal.init D.base, [])).1.state = some q →
            q ∉ Qx := by
        intro i hi q hq
        exact hT i (by omega) q hq
      have hrun : D.runFor d y A x (T + 1) =
          D.step d y A x (D.runFor d y A x T) := by
        simp only [RADesc.runFor, Function.iterate_succ_apply']
      rw [hrun, ih hT', Function.iterate_succ_apply']
      cases hbase : (stepOut D.base x)^[T] (Universal.init D.base, []) with
      | mk s out =>
          cases hstate : s.state with
          | none =>
              simp only [RADesc.step, hstate]
              rw [stepOut_of_state_eq_none hstate out]
          | some q =>
              have hq : q ∉ Qx := hT T (by omega) q (by simpa [hbase] using hstate)
              have hfind : D.extra.find? (·.1 = s.key x q) = none := by
                apply List.find?_eq_none.mpr
                intro e he
                simp only [decide_eq_true_eq]
                intro heq
                have heqState : e.1.state = q := by
                  simpa [SCfg.key] using congrArg Key.state heq
                exact hq (heqState ▸ hQx e he)
              simp only [RADesc.step, hstate, hfind]
              rfl

/-- If `tm` computes `Q` tidily from `u` within time `tT`, then after some `T₁ ≤ tT + |Q| + 2`
steps the gadget (with any data, condition and oracle) is in the handoff state with empty
buffers and no output, in a well-shaped configuration that represents `Q` on the last work tape
with its head on cell `0` and all other work tapes blank. -/
theorem singleQuery_handoff {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) {u Q : List Bool} {tT sT : ℕ}
    (htm : tm.ComputesTidilyInTimeAndSpace u Q tT sT) :
    ∃ T₁ ≤ tT + Q.length + 2, ∃ s₁ : SCfg,
      (∀ (d y : List Bool) (A : Set (List Bool)),
        (singleQueryRA tm).runFor d y A (u.map eBit) T₁ = ⟨s₁, fun _ => [], []⟩) ∧
      s₁.WellShaped (k + 1) (u.map eBit) ∧
      s₁.toCfg (k + 1) (u.map eBit) [] =
        Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
          (Turing.wordsCfg u (some (Sum.inr ()))
            (Function.update (fun _ => []) (Fin.last k) Q) []) := by
  classical
  let e : ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) ↪ ℕ :=
    sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
  let M := sqMachine tm
  let b := sqBase tm
  let D := singleQueryRA tm
  let x := u.map eBit
  have houtput := htm.outputToWord
  rw [Turing.MultiTapeTM.transformsTapes_iff_nil_output] at houtput
  obtain ⟨ws', emitted, hpost, p₀, hp₀head, hp₀last, hp₀time, -⟩ :=
    houtput u (fun _ => []) ⟨rfl, rfl⟩
  have hp₀last' : p₀.last = Turing.wordsCfg u none
      (Function.update (fun _ => []) (Fin.last k) Q) [] := by
    simpa [hpost.1, hpost.2] using hp₀last
  have hp₀halt : p₀.last.Halted := by
    rw [hp₀last']
    rfl
  let p₁ : (sqHaltTM (k + 1)).RunPath u :=
    RelSeries.singleton _ (p₀.last.withState (some ()))
  have hp₁head : p₁.head = p₀.last.withState (some (sqHaltTM (k + 1)).q₀) := by
    simp [p₁, sqHaltTM]
  obtain ⟨p, hphead, hplast, hplen, -, -⟩ :=
    Turing.MultiTapeTM.exists_runPath_seq (p₀ := p₀) hp₀halt hp₁head
  have hp₁length : p₁.length = 0 := by simp [p₁]
  have htime₀ : p₀.length ≤ tT + Q.length + 2 := by
    simpa [Turing.MultiTapeNTM.RunPath.time] using hp₀time
  have htime : p.length ≤ tT + Q.length + 2 := by
    have hle : p.length ≤ p₀.length := by simpa [hp₁length] using hplen
    exact hle.trans htime₀
  let T₁ : ℕ := p.length
  have hhead : p.head = M.initCfg u := by
    calc
      p.head = p₀.head.mapState (Turing.MultiTapeTM.handOver ()) := hphead
      _ = M.initCfg u := by
        rw [hp₀head]
        simp [M, sqMachine, Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine,
          Turing.Cfg.init, Turing.Cfg.mapState, Turing.MultiTapeTM.handOver,
          Turing.wordsCfg]
  have hlast : p.last = Turing.wordsCfg u (some (Sum.inr ()))
      (Function.update (fun _ => []) (Fin.last k) Q) [] := by
    calc
      p.last = p₁.last.mapState (Option.map Sum.inr) := hplast
      _ = Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) [] := by
        simp [p₁, hp₀last']
  have hrun : M.runFrom (M.initCfg u) T₁ = Turing.wordsCfg u (some (Sum.inr ()))
      (Function.update (fun _ => []) (Fin.last k) Q) [] := by
    calc
      M.runFrom (M.initCfg u) T₁ = M.runFrom p.head p.length := by
        simp [T₁, hhead]
      _ = p.last := (Turing.MultiTapeTM.runPath_last_eq_runFrom p).symm
      _ = Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) [] := hlast
  have hnotHandoff : ∀ i, i < T₁ →
      (M.runFrom (M.initCfg u) i).state ≠ some (Sum.inr ()) := by
    intro i hi hstate
    have hstep : (M.runFrom (M.initCfg u) (i + 1)).state = none := by
      rw [M.runFrom_succ, M.step_of_state hstate]
      simp [M, sqMachine, Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine,
        Turing.MultiTapeTM.adaptedTr, Turing.MultiTapeNTM.Adapter.mapState, sqHaltTM]
    have hstable := M.runFrom_eq_of_halt (M.initCfg u) (τ := i + 1) (t := T₁)
      (by omega) hstep
    have hfin : (M.runFrom (M.initCfg u) T₁).state = some (Sum.inr ()) := by
      rw [hrun]
      rfl
    have hfin' : (M.runFrom (M.initCfg u) T₁).state = none := by
      rw [hstable]
      exact hstep
    rw [hfin'] at hfin
    cases hfin
  let s₁ : SCfg := ((stepOut b x)^[T₁] (init b, [])).1
  let Qx : Set ℕ := {e (Sum.inr ()), 1}
  have hstate_sim (i : ℕ) :
      ((stepOut b x)^[i] (init b, [])).1.state =
        (M.runFrom (M.initCfg u) i).state.map e := by
    have h := congrArg Turing.Cfg.state (sqBase_iterate k tm u i).1
    simpa [b, x, M, SCfg.toCfg, Turing.Cfg.map] using h.symm
  have hnotQx : ∀ i < T₁, ∀ q,
      ((stepOut b x)^[i] (init b, [])).1.state = some q → q ∉ Qx := by
    intro i hi q hq
    have hrel : (M.runFrom (M.initCfg u) i).state.map e = some q := by
      calc
        _ = ((stepOut b x)^[i] (init b, [])).1.state := (hstate_sim i).symm
        _ = some q := hq
    cases hrunstate : (M.runFrom (M.initCfg u) i).state with
    | none =>
      rw [hrunstate, Option.map_none] at hrel
      cases hrel
    | some st =>
      rw [hrunstate, Option.map_some] at hrel
      have hq' : e st = q := Option.some.inj hrel
      subst q
      have hnotInr : st ≠ Sum.inr () := by
        intro h
        have hqInr : (M.runFrom (M.initCfg u) i).state = some (Sum.inr ()) := by
          rw [hrunstate, h]
        exact hnotHandoff i hi hqInr
      have heqnot : e st ≠ e (Sum.inr ()) := by
        intro h
        apply hnotInr
        exact e.injective h
      have hge : 5 ≤ e st := by
        dsimp [e, sqEmb]
        rw [addLeftEmbedding_apply]
        omega
      intro hmem
      rcases Set.mem_insert_iff.mp hmem with hmem | hmem
      · exact heqnot hmem
      · have : e st = 1 := Set.mem_singleton_iff.mp hmem
        omega
  have hextra : ∀ a ∈ D.extra, a.1.state ∈ Qx := by
    intro a ha
    simp [D, singleQueryRA, sqExtra, sqWork, sqSyms, Qx] at ha ⊢; aesop
  have houtbase : ((stepOut b x)^[T₁] (init b, [])).2 = [] := by
    have h := congrArg Turing.Cfg.output (sqBase_iterate k tm u T₁).1
    rw [hrun] at h
    simpa [SCfg.toCfg, Turing.Cfg.map] using h.symm
  have hrunFor (d y : List Bool) (A : Set (List Bool)) :
      D.runFor d y A x T₁ = ⟨s₁, fun _ => [], []⟩ := by
    rw [RADesc.runFor_eq_of_forall_not_extra D d y A x Qx hextra T₁ hnotQx]
    simp [s₁, T₁, D, singleQueryRA, b, houtbase]
  refine ⟨T₁, htime, s₁, ?_, ?_, ?_⟩
  · intro d y A
    exact hrunFor d y A
  · simpa [s₁, T₁, b, x] using (sqBase_iterate k tm u T₁).2
  · calc
      s₁.toCfg (k + 1) x [] =
          ((stepOut b x)^[T₁] (init b, [])).1.toCfg (k + 1) x
            ((stepOut b x)^[T₁] (init b, [])).2 := by
              simp [s₁, houtbase]
      _ = Turing.Cfg.map e eBit (M.runFrom (M.initCfg u) T₁) :=
        (sqBase_iterate k tm u T₁).1.symm
      _ = Turing.Cfg.map e eBit (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []) := by
        rw [hrun]
      _ = Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
          (Turing.wordsCfg u (some (Sum.inr ()))
            (Function.update (fun _ => []) (Fin.last k) Q) []) := by rfl

/-- A tail configuration: the first buffer contains the unused description bit, while the
language buffer contains the prefix already pushed. The last work tape has moved right `j` times. -/
private def singleQuery_tail_cfg (s : SCfg) (k q j : ℕ) (B : List Bool) : RAConfig :=
  { ordinary :=
      { s with
        state := some q
        workTapes := s.workTapes.set k
          ((fun t : Tape => t.move 1)^[j] (s.workTapes.getD k .blank)) }
    buffers := Function.update (Function.update (fun _ => []) RAChannel.desc [false])
      RAChannel.lang B
    output := [] }

/-- A tail configuration after its one output symbol has been emitted and the machine has halted. -/
private def singleQuery_tail_emitCfg (c : RAConfig) (β : Bool) : RAConfig :=
  { c with ordinary := { c.ordinary with state := none }, output := [eBit β] }

/-- The handoff-state query instruction pushes the unused description bit and enters tail state `0`.
-/
private theorem singleQuery_handoff_step {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) [])) :
    (singleQueryRA tm).step d y A (u.map eBit) ⟨s₁, fun _ => [], []⟩ =
      singleQuery_tail_cfg s₁ k 0 0 [] := by
  classical
  let e := sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
  let qs := e (Sum.inr ())
  let a := u.head?.map eBit
  let r := Q.head?.map eBit
  have hstate : s₁.state = some qs := by
    have h := congrArg Turing.Cfg.state hcfg
    simpa [qs, SCfg.toCfg, Turing.Cfg.map] using h
  have hwork : List.ofFn (fun i : Fin (k + 1) =>
      Option.map eBit ((Function.update (fun _ : Fin (k + 1) => []) (Fin.last k) Q i)[0]?)) =
      sqWork k r := by
    rw [List.ofFn_succ']
    cases Q <;> simp [r, sqWork, Fin.castSucc_ne_last]
  have hkey : s₁.key (u.map eBit) qs = ⟨qs, a, sqWork k r⟩ := by
    rw [key_toCfg hs (out := [])]
    rw [hcfg]
    simp only [key, Key.mk.injEq]
    constructor
    · trivial
    · constructor
      · cases u <;> simp [a, Turing.Cfg.map, Turing.wordsCfg, Turing.Cfg.inputSymbol]
      · simpa [Turing.Cfg.map, Turing.Cfg.workTapeSymbols, Turing.wordsCfg,
          Turing.tapeOfList] using hwork
  have ha : a = none ∨ a = some 0 ∨ a = some 1 := by
    cases hu : u.head? with
    | none => exact Or.inl (by simp [a, hu])
    | some b =>
      cases b
      · exact Or.inr (Or.inl (by
          simp only [a, hu, Option.map_some]
          rfl))
      · exact Or.inr (Or.inr (by
          simp only [a, hu, Option.map_some]
          rfl))
  have hr : r = none ∨ r = some 0 ∨ r = some 1 := by
    cases hQ : Q.head? with
    | none => exact Or.inl (by simp [r, hQ])
    | some b =>
      cases b
      · exact Or.inr (Or.inl (by
          simp only [r, hQ, Option.map_some]
          rfl))
      · exact Or.inr (Or.inr (by
          simp only [r, hQ, Option.map_some]
          rfl))
  have hset : s₁.workTapes.set k (s₁.workTapes.getD k .blank) = s₁.workTapes := by
    apply List.ext_getElem (by simp [List.length_set])
    intro i hi₁ hi₂
    by_cases hik : i = k
    · subst i
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    · rw [List.getElem_set_of_ne (by omega) _ (by simpa [List.length_set] using hi₁)]
  have hset' : s₁.workTapes.set k ((s₁.workTapes[k]?).getD .blank) = s₁.workTapes := by
    simpa only [List.getD_eq_getElem?_getD] using hset
  rcases ha with ha | ha | ha <;>
    rcases hr with hr | hr | hr <;>
    simp [RADesc.step, singleQueryRA, hstate, hkey, qs, e, sqExtra, sqSyms, sqWork,
      ha, hr, hset', singleQuery_tail_cfg]

/-- At the head check, the extra table has no matching entry and the base table matches the
right-move action for a true first query bit. -/
private theorem singleQuery_head_true_lookup {k : ℕ} {State : Type}
    [Fintype State] (tm : Turing.MultiTapeTM k Bool State) {u Q : List Bool} {s₁ : SCfg}
    (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    (hhead : Q.head? = some true) :
    let c := singleQuery_tail_cfg s₁ k 0 0 []
    (singleQueryRA tm).extra.find? (fun e => e.1 = c.ordinary.key (u.map eBit) 0) = none ∧
      (singleQueryRA tm).base.table.find? (fun e =>
        e.1 = c.ordinary.key (u.map eBit) 0) =
        some (c.ordinary.key (u.map eBit) 0, sqAct k 1 none (some 1)) := by
  classical
  let e := sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
  let a := u.head?.map eBit
  let r := Q.head?.map eBit
  let c := singleQuery_tail_cfg s₁ k 0 0 []
  change (singleQueryRA tm).extra.find? (fun entry =>
      entry.1 = c.ordinary.key (u.map eBit) 0) = none ∧
    (singleQueryRA tm).base.table.find? (fun entry =>
      entry.1 = c.ordinary.key (u.map eBit) 0) =
        some (c.ordinary.key (u.map eBit) 0, sqAct k 1 none (some 1))
  have hwork : List.ofFn (fun i : Fin (k + 1) =>
      Option.map eBit ((Function.update (fun _ : Fin (k + 1) => []) (Fin.last k) Q i)[0]?)) =
      sqWork k r := by
    rw [List.ofFn_succ']
    cases Q <;> simp [r, sqWork, Fin.castSucc_ne_last]
  have hr : r = some 1 := by
    simp only [r, hhead, Option.map_some]
    rfl
  have hkey : s₁.key (u.map eBit) 0 = ⟨0, a, sqWork k (some 1)⟩ := by
    rw [key_toCfg hs (out := []) (q := 0)]
    rw [hcfg]
    simp only [key, Key.mk.injEq]
    constructor
    · trivial
    · constructor
      · cases u <;> simp [a, Turing.Cfg.map, Turing.wordsCfg, Turing.Cfg.inputSymbol]
      · simpa [Turing.Cfg.map, Turing.Cfg.workTapeSymbols, Turing.wordsCfg,
          Turing.tapeOfList, eBit, hr] using hwork
  have ha : a = none ∨ a = some 0 ∨ a = some 1 := by
    cases hu : u.head? with
    | none => exact Or.inl (by simp [a, hu])
    | some b =>
      cases b
      · exact Or.inr (Or.inl (by
          simp only [a, hu, Option.map_some]
          rfl))
      · exact Or.inr (Or.inr (by
          simp only [a, hu, Option.map_some]
          rfl))
  have hset : s₁.workTapes.set k (s₁.workTapes.getD k .blank) = s₁.workTapes := by
    apply List.ext_getElem (by simp [List.length_set])
    intro i hi₁ hi₂
    by_cases hik : i = k
    · subst i
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    · rw [List.getElem_set_of_ne (by omega) _ (by simpa [List.length_set] using hi₁)]
  have hset' : s₁.workTapes.set k ((s₁.workTapes[k]?).getD .blank) = s₁.workTapes := by
    simpa only [List.getD_eq_getElem?_getD] using hset
  have hckey : c.ordinary.key (u.map eBit) 0 =
      ⟨0, a, sqWork k (some 1)⟩ := by
    simpa [c, singleQuery_tail_cfg, SCfg.key, hset'] using hkey
  have hqs : sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
      (Sum.inr ()) ≠ 0 := by
    dsimp [sqEmb]
    rw [addLeftEmbedding_apply]
    omega
  have hextra : (singleQueryRA tm).extra.find? (fun entry =>
      entry.1 = ⟨0, a, sqWork k (some 1)⟩) = none := by
    rcases ha with ha | ha | ha <;>
      simp [singleQueryRA, sqExtra, sqSyms, sqWork, hqs, ha]
  have hdesc : (desc e eBit (sqMachine tm)).table.find? (fun entry =>
      entry.1 = ⟨0, a, sqWork k (some 1)⟩) = none := by
    apply List.find?_eq_none.mpr
    intro entry he
    simp only [decide_eq_true_eq]
    intro heq
    have hstate : entry.1.state = 0 := by
      have h := congrArg Key.state heq
      simpa [key] using h
    have hlarge : 5 ≤ entry.1.state := by
      dsimp [desc] at he
      rcases List.mem_map.mp he with ⟨v, hv, rfl⟩
      change 5 ≤ e v.1
      dsimp [e, sqEmb]
      rw [addLeftEmbedding_apply]
      omega
    omega
  have htail : (sqTailTable k).find? (fun entry =>
      entry.1 = ⟨0, a, sqWork k (some 1)⟩) =
        some (⟨0, a, sqWork k (some 1)⟩, sqAct k 1 none (some 1)) := by
    rcases ha with ha | ha | ha <;>
      simp [sqTailTable, sqRow, sqSyms, sqWork, sqAct, ha]
  constructor
  · rw [hckey]
    exact hextra
  · rw [hckey]
    change ((desc e eBit (sqMachine tm)).table ++ sqTailTable k).find?
      (fun entry => entry.1 = ⟨0, a, sqWork k (some 1)⟩) =
        some (⟨0, a, sqWork k (some 1)⟩, sqAct k 1 none (some 1))
    rw [List.find?_append, hdesc]
    exact htail

/-- When the first query bit is true, the head check moves right and enters state `1`. -/
private theorem singleQuery_head_true_step {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    (hhead : Q.head? = some true) :
    (singleQueryRA tm).step d y A (u.map eBit) (singleQuery_tail_cfg s₁ k 0 0 []) =
      singleQuery_tail_cfg s₁ k 1 1 [] := by
  classical
  let c := singleQuery_tail_cfg s₁ k 0 0 []
  have hlookup := singleQuery_head_true_lookup tm hs hcfg hhead
  change
      (singleQueryRA tm).extra.find? (fun e =>
          e.1 = c.ordinary.key (u.map eBit) 0) = none ∧
        (singleQueryRA tm).base.table.find? (fun e =>
          e.1 = c.ordinary.key (u.map eBit) 0) =
          some (c.ordinary.key (u.map eBit) 0, sqAct k 1 none (some 1)) at hlookup
  rcases hlookup with ⟨hExtra, hBase⟩
  change (singleQueryRA tm).step d y A (u.map eBit) c = singleQuery_tail_cfg s₁ k 1 1 []
  have hcstate : c.ordinary.state = some 0 := by rfl
  simp only [RADesc.step, hcstate, hExtra, hBase, Universal.step]
  have happly (n : ℕ) (ts : List Tape) (hts : ts.length = n + 1) :
      applyTapes ts (List.replicate n (none, 0) ++ [(none, 1)]) =
        ts.set n ((ts.getD n .blank).move 1) := by
    induction n generalizing ts with
    | zero =>
        cases ts with
        | nil => simp at hts
        | cons t ts =>
            cases ts with
            | nil => simp [applyTapes, Tape.apply, Tape.move]
            | cons t' ts => simp at hts
    | succ n ih =>
        cases ts with
        | nil => simp at hts
        | cons t ts =>
            have hts' : ts.length = n + 1 := by simp at hts; omega
            simp only [List.replicate_succ, List.cons_append, applyTapes]
            rw [ih ts hts']
            simp [Tape.apply, Tape.move]
  have hworkApply := happly k s₁.workTapes hs.length_workTapes
  simp [sqAct, Act.apply, Tape.move, c, singleQuery_tail_cfg,
    hs.length_workTapes, hworkApply, moveInput]

/-- An empty query or a false first bit enters the rejecting output state `3`. -/
private theorem singleQuery_head_false_step {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    (hhead : Q.head? ≠ some true) :
    (singleQueryRA tm).step d y A (u.map eBit) (singleQuery_tail_cfg s₁ k 0 0 []) =
      singleQuery_tail_cfg s₁ k 3 0 [] := by
  classical
  let wc := Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) [])
  let c₀ : RAConfig := singleQuery_tail_cfg s₁ k 0 0 []
  have hpos : s₁.inputPos = 1 := by
    have hp := congrArg (fun c => c.inputPos.val) hcfg
    change min s₁.inputPos ((u.map eBit).length + 1) = 1 at hp
    rw [Nat.min_eq_left hs.inputPos_le] at hp
    exact hp
  have hinput : inputSymbol (u.map eBit) s₁.inputPos = (u.head?).map eBit := by
    rw [hpos]
    simp [inputSymbol, List.head?_map]
  have hcfginput : wc.inputSymbol = inputSymbol (u.map eBit) s₁.inputPos := by
    rw [Turing.Cfg.inputSymbol_map]
    cases u with
    | nil => simp [Turing.Cfg.inputSymbol, Turing.wordsCfg, inputSymbol, hpos]
    | cons b v => cases b <;> simp [Turing.Cfg.inputSymbol, Turing.wordsCfg,
        inputSymbol, hpos, eBit]
  have ha : wc.inputSymbol ∈ sqSyms := by
    rw [hcfginput, hinput]
    cases u.head? with
    | none => simp [sqSyms]
    | some b => cases b <;> decide
  have hkey : s₁.key (u.map eBit) 0 =
      ⟨0, wc.inputSymbol, sqWork k (Q.head?.map eBit)⟩ := by
    have hin := congrArg Turing.Cfg.inputSymbol hcfg
    have hwork := congrArg Turing.Cfg.workTapeSymbols hcfg
    have hword : List.ofFn wc.workTapeSymbols = sqWork k (Q.head?.map eBit) := by
      rw [List.ofFn_succ']
      simp only [Cfg.workTapeSymbols, Cfg.map, wordsCfg, Function.update,
        eq_rec_constant, dite_eq_ite, Option.map_some, tapeOfList, List.map_nil,
        Fin.castSucc_ne_last, ↓reduceIte, List.length_nil, lt_self_iff_false,
        not_false_eq_true, getElem?_neg, Option.map_none, List.ofFn_const,
        List.concat_eq_append, sqWork, List.append_cancel_left_eq,
        List.cons.injEq, and_true, wc]
      rw [← List.head?_eq_getElem?]
    calc
      s₁.key (u.map eBit) 0 =
          key 0 (s₁.toCfg (k + 1) (u.map eBit) []).inputSymbol
            (s₁.toCfg (k + 1) (u.map eBit) []).workTapeSymbols := key_toCfg hs [] 0
      _ = ⟨0, wc.inputSymbol, sqWork k (Q.head?.map eBit)⟩ := by
        rw [hin, hwork]
        change (⟨0, wc.inputSymbol, List.ofFn wc.workTapeSymbols⟩ : Key) = _
        rw [hword]
  have hset : s₁.workTapes.set k (s₁.workTapes.getD k .blank) = s₁.workTapes := by
    have hlen := hs.length_workTapes
    have hk : k < s₁.workTapes.length := by omega
    apply List.ext_getElem (by simp)
    intro i hi hi'
    by_cases hik : i = k
    · subst i
      have hget : s₁.workTapes.getD k .blank = s₁.workTapes[k] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      simpa only [List.getElem_set_self] using hget
    · simp [List.getElem_set_of_ne (Ne.symm hik)]
  have hkey₀ : c₀.ordinary.key (u.map eBit) 0 =
      ⟨0, wc.inputSymbol, sqWork k (Q.head?.map eBit)⟩ := by
    change (⟨0, inputSymbol (u.map eBit) s₁.inputPos,
      List.map Tape.read (s₁.workTapes.set k (s₁.workTapes.getD k .blank))⟩ : Key) = _
    rw [hset]
    exact hkey
  have hworkInj {r r' : Option ℕ} (h : sqWork k r = sqWork k r') : r = r' := by
    have hread := congrArg (fun l : List (Option ℕ) => l.getD k none) h
    simpa [sqWork] using hread
  have hworkNe {r r' : Option ℕ} (h : r ≠ r') : sqWork k r ≠ sqWork k r' := by
    intro he
    exact h (hworkInj he)
  have hqs : sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
      (Sum.inr ()) ≠ 0 := by
    dsimp [sqEmb]
    rw [addLeftEmbedding_apply]
    omega
  have hExtra (r : Option ℕ) :
      (singleQueryRA tm).extra.find? (fun p =>
        p.1 = ⟨0, wc.inputSymbol, sqWork k r⟩) = none := by
    simp [singleQueryRA, sqExtra, sqSyms, hqs]
  have hBase (r : Option ℕ) (hr : r = none ∨ r = some 0) :
      (sqBase tm).table.find? (fun p => p.1 = ⟨0, wc.inputSymbol, sqWork k r⟩) =
        some (⟨0, wc.inputSymbol, sqWork k r⟩, sqAct k 0 none (some 3)) := by
    have hd : (desc (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit))
        eBit (sqMachine tm)).table.find? (fun p =>
          p.1 = ⟨0, wc.inputSymbol, sqWork k r⟩) = none := by
      apply List.find?_eq_none.mpr
      intro p hp hmatch
      simp only [decide_eq_true_eq] at hmatch
      simp only [desc] at hp
      obtain ⟨entry, hentry, hpeq⟩ := List.mem_map.mp hp
      have hentryKey : key (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
          entry.1) (entry.2.1.map eBit) (Option.map eBit ∘ entry.2.2) =
            ⟨0, wc.inputSymbol, sqWork k r⟩ := by
        calc
          _ = p.1 := by rw [← hpeq]
          _ = _ := hmatch
      have hstate := congrArg Key.state hentryKey
      have hge : 5 ≤ sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
          entry.1 := by
        dsimp [sqEmb]
        rw [addLeftEmbedding_apply]
        omega
      simp only [key] at hstate
      omega
    have ht : (sqTailTable k).find? (fun p =>
        p.1 = ⟨0, wc.inputSymbol, sqWork k r⟩) =
          some (⟨0, wc.inputSymbol, sqWork k r⟩, sqAct k 0 none (some 3)) := by
      rcases hr with hr | hr
      · subst r
        have hne1 := hworkNe (r := some 1) (r' := none) (by decide)
        have hne0 := hworkNe (r := some 0) (r' := none) (by decide)
        simp only [sqSyms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h <;> rw [h] <;>
          simp [sqTailTable, sqRow, sqSyms, hne1, hne0]
      · subst r
        have hne1 := hworkNe (r := some 1) (r' := some 0) (by decide)
        simp only [sqSyms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h <;> rw [h] <;> simp [sqTailTable, sqRow, sqSyms, hne1]
    dsimp only [sqBase]
    rw [List.find?_append, hd]
    simpa using ht
  have apply_none (tapes : List Tape) :
      applyTapes tapes (List.replicate tapes.length (none, 0)) = tapes := by
    induction tapes with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.length_cons, List.replicate_succ, applyTapes]
      rw [show t.apply (none, 0) = t from rfl, ih]
  have hlenSet : (s₁.workTapes.set k (s₁.workTapes.getD k .blank)).length = k + 1 := by
    simp [hs.length_workTapes]
  let noAct : Option (Option ℕ) × SignType := (none, 0)
  have happlySet : applyTapes (s₁.workTapes.set k (s₁.workTapes.getD k .blank))
      (List.replicate k noAct ++ [noAct]) =
        s₁.workTapes.set k (s₁.workTapes.getD k .blank) := by
    have hrep : List.replicate k noAct ++ [noAct] = List.replicate (k + 1) noAct := by
      exact List.replicate_succ'.symm
    rw [hrep, ← hlenSet]
    exact apply_none _
  have happlySet' : applyTapes (s₁.workTapes.set k (s₁.workTapes.getD k .blank))
      (List.replicate k (none, 0) ++ [(none, 0)]) =
        s₁.workTapes.set k (s₁.workTapes.getD k .blank) := by
    simpa [noAct] using happlySet
  have hact : (sqAct k 0 none (some 3)).apply (u.map eBit) c₀.ordinary =
      { c₀.ordinary with state := some 3 } := by
    simp only [Act.apply, sqAct]
    simp only [c₀, singleQuery_tail_cfg, Function.iterate_zero_apply]
    rw [happlySet']
    simp [moveInput]
  have hstepFor (r : Option ℕ) (hr : Q.head?.map eBit = r)
      (hrbad : r = none ∨ r = some 0) :
      (singleQueryRA tm).step d y A (u.map eBit) c₀ =
        singleQuery_tail_cfg s₁ k 3 0 [] := by
    have he := hExtra r
    have hb := hBase r hrbad
    have he' : (singleQueryRA tm).extra.find? (fun p =>
        p.1 = c₀.ordinary.key (u.map eBit) 0) = none := by
      rw [hkey₀, hr]
      exact he
    have hb' : (sqBase tm).table.find? (fun p =>
        p.1 = c₀.ordinary.key (u.map eBit) 0) =
          some (⟨0, wc.inputSymbol, sqWork k r⟩, sqAct k 0 none (some 3)) := by
      rw [hkey₀, hr]
      exact hb
    unfold RADesc.step
    simp only [show c₀.ordinary.state = some 0 from rfl, he']
    simp only [Universal.step, show c₀.ordinary.state = some 0 from rfl]
    have hb'' : ((singleQueryRA tm).base).table.find? (fun p =>
        p.1 = c₀.ordinary.key (u.map eBit) 0) =
          some (⟨0, wc.inputSymbol, sqWork k r⟩, sqAct k 0 none (some 3)) := by
      simpa [singleQueryRA] using hb'
    rw [hb'']
    simp only [hact]
    rfl
  have hbits : Q.head?.map eBit = none ∨ Q.head?.map eBit = some 0 := by
    cases Q with
    | nil => exact Or.inl rfl
    | cons b z =>
      cases b with
      | false => exact Or.inr rfl
      | true => simp at hhead
  rcases hbits with hr | hr
  · exact hstepFor none hr (Or.inl rfl)
  · exact hstepFor (some 0) hr (Or.inr rfl)

/-- One push-and-move round copies the current suffix bit and advances the last-tape head. -/
private theorem singleQuery_query_round {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    {z : List Bool} (hQ : Q = true :: z) (j : ℕ) (hj : j < z.length) :
    ((singleQueryRA tm).step d y A (u.map eBit))^[2]
        (singleQuery_tail_cfg s₁ k 1 (j + 1) (z.take j)) =
      singleQuery_tail_cfg s₁ k 1 (j + 2) (z.take (j + 1)) := by
  classical
  let x := u.map eBit
  let R : RAConfig → RAConfig := (singleQueryRA tm).step d y A x
  let L : Tape := s₁.workTapes.getD k .blank
  have hLhead : L.head = 0 := by
    have h := congrArg (fun c : Turing.Cfg (k + 1) ℕ ℕ x => c.workTapePos (Fin.last k)) hcfg
    simpa [L, SCfg.toCfg, Turing.Cfg.map, Turing.wordsCfg, Function.update_self,
      List.getD_eq_getElem s₁.workTapes .blank (n := k)
        (by rw [hs.length_workTapes]; omega)] using h
  have hLcell : L.cellAt = fun p : ℤ => (Turing.tapeOfList Q p).map eBit := by
    have h := congrArg (fun c : Turing.Cfg (k + 1) ℕ ℕ x => c.workTapes (Fin.last k)) hcfg
    funext p
    have hp := congrFun h p
    simpa [L, SCfg.toCfg, Turing.Cfg.map, Turing.wordsCfg, Function.update_self,
      List.getD_eq_getElem s₁.workTapes .blank (n := k)
        (by rw [hs.length_workTapes]; omega)] using hp
  have hblankCells (i : Fin k) :
      (s₁.workTapes.getD i.val .blank).cellAt = (fun _ => none) := by
    have h := congrArg (fun c : Turing.Cfg (k + 1) ℕ ℕ x => c.workTapes i.castSucc) hcfg
    funext p
    have hp := congrFun h p
    simpa [SCfg.toCfg, Turing.Cfg.map, Turing.wordsCfg, Function.update_of_ne
        (Fin.castSucc_ne_last i), Turing.tapeOfList_nil,
      List.getD_eq_getElem s₁.workTapes .blank (n := i.val)
        (by rw [hs.length_workTapes]; omega)] using hp
  have hblankRead (i : Fin k) : (s₁.workTapes.getD i.val .blank).read = none := by
    rw [Tape.read_eq, hblankCells i]
  have hprefixRead : (s₁.workTapes.take k).map Tape.read = List.replicate k none := by
    apply List.ext_getElem
    · simp [hs.length_workTapes]
    · intro i hi₁ hi₂
      have hiK : i < k := by simpa using hi₂
      have hrd := hblankRead ⟨i, hiK⟩
      rw [List.getD_eq_getElem s₁.workTapes .blank (n := i)
        (by rw [hs.length_workTapes]; omega)] at hrd
      simpa [List.getElem_map, List.getElem_take, List.getElem_replicate] using hrd
  have hmoveHead (n : ℕ) : ((fun t : Tape => t.move 1)^[n] L).head = (n : ℤ) := by
    induction n with
    | zero => simp [hLhead]
    | succ n ih =>
        rw [Function.iterate_succ_apply', Tape.head_move, ih]
        simp [SignType.cast, Nat.cast_succ]
  have hmoveCell (n : ℕ) : ((fun t : Tape => t.move 1)^[n] L).cellAt = L.cellAt := by
    induction n with
    | zero => rfl
    | succ n ih =>
        funext p
        rw [Function.iterate_succ_apply', Tape.cellAt_move]
        exact congrFun ih p
  have hread : ((fun t : Tape => t.move 1)^[j + 1] L).read = some (eBit (z[j]'(by omega))) := by
    rw [Tape.read_eq, hmoveCell, hmoveHead, hLcell, hQ]
    change Option.map eBit (Turing.tapeOfList (true :: z) ((j + 1 : ℕ) : ℤ)) = _
    rw [Turing.tapeOfList_ofNat]
    simp [hj]
  have hset : s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L) =
      s₁.workTapes.take k ++ [((fun t : Tape => t.move 1)^[j + 1] L)] := by
    rw [List.set_eq_take_append_cons_drop]
    rw [ite_eq_left (by rw [hs.length_workTapes]; omega)]
    rw [List.drop_eq_nil_of_le (by rw [hs.length_workTapes])]
  have hmapWork :
      (s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L)).map Tape.read =
        sqWork k (some (eBit (z[j]'(by omega)))) := by
    rw [hset, List.map_append, hprefixRead]
    have hread' : ((fun t : Tape => t.move 1)^[j] (L.move 1)).read =
        some (eBit (z[j]'(by omega))) := by
      simpa only [Function.iterate_succ_apply] using hread
    simp [sqWork, hread']
  have hinput : inputSymbol x s₁.inputPos ∈ sqSyms := by
    by_cases hp : s₁.inputPos = 0
    · simp [sqSyms, inputSymbol, hp]
    · simp only [inputSymbol, ite_eq_right hp]
      change ((u.map eBit).drop (s₁.inputPos - 1)).head? ∈ sqSyms
      rw [← List.map_drop, List.head?_map]
      cases h : (u.drop (s₁.inputPos - 1)).head? with
      | none => simp [sqSyms]
      | some b =>
          cases b with
          | false =>
              simpa [sqSyms] using
                (Or.inl (show eBit false = 0 from rfl) :
                  eBit false = 0 ∨ eBit false = 1)
          | true =>
              simpa [sqSyms] using
                (Or.inr (show eBit true = 1 from rfl) :
                  eBit true = 0 ∨ eBit true = 1)
  let a := inputSymbol x s₁.inputPos
  let c₀ := singleQuery_tail_cfg s₁ k 1 (j + 1) (z.take j)
  have hkey : c₀.ordinary.key x 1 =
      ⟨1, a, sqWork k (some (eBit (z[j]'(by omega))))⟩ := by
    change (⟨1, inputSymbol x s₁.inputPos,
      (s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L)).map Tape.read⟩ : Key) = _
    rw [hmapWork]
  have hqsge : 5 ≤ sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (Sum.inr ()) := by
    dsimp [sqEmb]
    rw [addLeftEmbedding_apply]
    omega
  have hqsne : sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (Sum.inr ()) ≠ 1 := by
    omega
  have hfind : (singleQueryRA tm).extra.find? (·.1 =
      ⟨1, a, sqWork k (some (eBit (z[j]'(by omega))))⟩) =
        some (⟨1, a, sqWork k (some (eBit (z[j]'(by omega))))⟩,
          RAInstr.push .lang (z[j]'(by omega)) 2) := by
    have he0 : eBit false = 0 := rfl
    have he1 : eBit true = 1 := rfl
    have ha : a = none ∨ a = some 0 ∨ a = some 1 := by
      simpa [a, sqSyms] using hinput
    rcases ha with ha | ha | ha
    · rw [ha]
      cases hb : z[j] <;>
      simp [singleQueryRA, sqExtra, sqSyms, sqWork, hqsne, he0, he1]
    · rw [ha]
      cases hb : z[j] <;>
      simp [singleQueryRA, sqExtra, sqSyms, sqWork, hqsne, he0, he1]
    · rw [ha]
      cases hb : z[j] <;>
      simp [singleQueryRA, sqExtra, sqSyms, sqWork, hqsne, he0, he1]
  let c₁ : RAConfig :=
    ⟨{ c₀.ordinary with state := some 2 },
      Function.update c₀.buffers .lang (z.take j ++ [z[j]]), c₀.output⟩
  have hpush : R c₀ = c₁ := by
    change (singleQueryRA tm).step d y A x c₀ = c₁
    simp only [RADesc.step, show c₀.ordinary.state = some 1 by rfl, hkey]
    rw [hfind]
    simp [c₁, c₀, singleQuery_tail_cfg]
  let targetKey : Key := ⟨2, a, sqWork k (some (eBit (z[j]'(by omega))))⟩
  have hkey2 : c₁.ordinary.key x 2 = targetKey := by
    change (⟨2, inputSymbol x s₁.inputPos,
      (s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L)).map Tape.read⟩ : Key) = _
    rw [hmapWork]
  have hqs2 : sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (Sum.inr ()) ≠ 2 := by
    omega
  have hextraNone : (singleQueryRA tm).extra.find? (·.1 = targetKey) = none := by
    have he0 : eBit false = 0 := rfl
    have he1 : eBit true = 1 := rfl
    cases hb : z[j] <;>
      simp [singleQueryRA, sqExtra, sqSyms, sqWork, targetKey, hqs2, hb, he0, he1]
  have hdescFind :
      (desc (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (sqMachine tm)).table.find? (·.1 = targetKey) = none := by
    apply List.find?_eq_none.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    intro heq
    have hs := congrArg Key.state heq
    simp only [targetKey] at hs
    simp only [desc] at hp
    rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
    have hge : 5 ≤ sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) e.1 := by
      dsimp [sqEmb]
      rw [addLeftEmbedding_apply]
      omega
    simp only [key] at hs
    omega
  have ha : a = none ∨ a = some 0 ∨ a = some 1 := by
    simpa [a, sqSyms] using hinput
  have he0 : eBit false = 0 := rfl
  have he1 : eBit true = 1 := rfl
  have htailFind :
      (sqTailTable k).find? (·.1 = targetKey) =
        some (targetKey, sqAct k 1 none (some 1)) := by
    rcases ha with ha | ha | ha <;> cases hb : z[j] <;>
      simp [targetKey, sqTailTable, sqRow, sqSyms, sqWork, sqAct, ha, hb, he0, he1]
  have hbaseFind : (sqBase tm).table.find? (·.1 = targetKey) =
      some (targetKey, sqAct k 1 none (some 1)) := by
    simp only [sqBase]
    rw [List.find?_append, hdescFind]
    exact htailFind
  have hlookup : (singleQueryRA tm).base.table.find? (·.1 = c₁.ordinary.key x 2) =
      some (c₁.ordinary.key x 2, sqAct k 1 none (some 1)) := by
    rw [hkey2]
    change (sqBase tm).table.find? (·.1 = targetKey) = _
    exact hbaseFind
  have happly (n : ℕ) (ts : List Tape) (hts : ts.length = n + 1) :
      applyTapes ts (List.replicate n (none, 0) ++ [(none, 1)]) =
        ts.set n ((ts.getD n .blank).move 1) := by
    induction n generalizing ts with
    | zero =>
        cases ts with
        | nil => simp at hts
        | cons t ts =>
            cases ts with
            | nil => simp [applyTapes, Tape.apply, Tape.move]
            | cons t' ts => simp at hts
    | succ n ih =>
        cases ts with
        | nil => simp at hts
        | cons t ts =>
            have hts' : ts.length = n + 1 := by simp at hts; omega
            simp only [List.replicate_succ, List.cons_append, applyTapes]
            rw [ih ts hts']
            simp [Tape.apply, Tape.move]
  have hbaseStep :
      Universal.step (singleQueryRA tm).base x c₁.ordinary =
        ({c₁.ordinary with
          state := some 1
          workTapes := c₁.ordinary.workTapes.set k
            ((c₁.ordinary.workTapes.getD k .blank).move 1)}, none) := by
    have hlen : c₁.ordinary.workTapes.length = k + 1 := by
      simp [c₁, c₀, singleQuery_tail_cfg, hs.length_workTapes]
    have hstate : c₁.ordinary.state = some 2 := by rfl
    simp only [Universal.step, hstate]
    rw [hlookup]
    simp [Act.apply, sqAct, moveInput, happly, hlen]
  have hstep2 : R c₁ = singleQuery_tail_cfg s₁ k 1 (j + 2) (z.take (j + 1)) := by
    have hRA : R c₁ =
        {c₁ with ordinary := {c₁.ordinary with
          state := some 1
          workTapes := c₁.ordinary.workTapes.set k
            ((c₁.ordinary.workTapes.getD k .blank).move 1)}} := by
      simp only [R, RADesc.step, show c₁.ordinary.state = some 2 by rfl, hkey2,
        hextraNone]
      rw [hbaseStep]
      rfl
    have hmove :
        ((fun t : Tape => t.move 1)^[j + 2] L) =
          ((fun t : Tape => t.move 1)^[j + 1] L).move 1 := by
      rw [show j + 2 = (j + 1) + 1 by omega, Function.iterate_succ_apply']
    have hget :
        (s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L)).getD k .blank =
          ((fun t : Tape => t.move 1)^[j + 1] L) := by
      simp [List.getD_eq_getElem?_getD, hs.length_workTapes]
    have hwork :
        c₁.ordinary.workTapes.set k
            ((c₁.ordinary.workTapes.getD k .blank).move 1) =
          s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 2] L) := by
      change (s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L)).set k
          ((s₁.workTapes.set k ((fun t : Tape => t.move 1)^[j + 1] L)).getD k .blank |>.move 1) = _
      rw [hget, List.set_set, ← hmove]
    have hbuf :
        c₁.buffers =
          Function.update (Function.update (fun _ => []) RAChannel.desc [false])
            RAChannel.lang (z.take (j + 1)) := by
      change Function.update c₀.buffers RAChannel.lang (z.take j ++ [z[j]]) = _
      change Function.update
          (Function.update (Function.update (fun _ => []) RAChannel.desc [false])
            RAChannel.lang (z.take j)) RAChannel.lang (z.take j ++ [z[j]]) = _
      rw [Function.update_idem, ← List.take_succ_eq_append_getElem hj]
    rw [hRA, hwork, hbuf]
    simp [c₁, c₀, singleQuery_tail_cfg, L]
  calc
    R^[2] c₀ = R (R c₀) := by simp [Function.iterate_succ_apply']
    _ = R c₁ := by rw [hpush]
    _ = singleQuery_tail_cfg s₁ k 1 (j + 2) (z.take (j + 1)) := hstep2

/-- After `2*j` steps, the machine has pushed the first `j` suffix bits and positioned its
last-tape head at the next bit. -/
private theorem singleQuery_query_loop {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    {z : List Bool} (hQ : Q = true :: z) :
    ∀ j ≤ z.length,
      ((singleQueryRA tm).step d y A (u.map eBit))^[2 * j]
        (singleQuery_tail_cfg s₁ k 1 1 []) =
          singleQuery_tail_cfg s₁ k 1 (j + 1) (z.take j) := by
  intro j hj
  induction j with
  | zero => simp [singleQuery_tail_cfg]
  | succ j ih =>
      have hprev := ih (by omega)
      have hj' : j < z.length := by omega
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, Function.iterate_add_apply, hprev]
      exact singleQuery_query_round tm d y A hs hcfg hQ j hj'

/-- The blank after the query suffix submits it to the oracle and branches to state `3` or `4`. -/
private theorem singleQuery_submit_step {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    {z : List Bool} (hQ : Q = true :: z) (β : Bool)
    (hβ : β = true ↔ z ∈ A) :
    (singleQueryRA tm).step d y A (u.map eBit)
        (singleQuery_tail_cfg s₁ k 1 (z.length + 1) z) =
      singleQuery_tail_cfg s₁ k (if β then 4 else 3) (z.length + 1) [] := by
  classical
  subst Q
  let L : Tape := s₁.workTapes.getD k Tape.blank
  let mv : Tape → Tape := fun t => t.move 1
  let c : RAConfig := {
    ordinary :=
      { s₁ with
        state := some 1
        workTapes := s₁.workTapes.set k (mv^[z.length + 1] L) }
    buffers := Function.update (Function.update (fun _ => []) RAChannel.desc [false])
      RAChannel.lang z
    output := [] }
  have hhead : L.head = 0 := by
    have h := congrArg
      (fun c : Turing.Cfg (k + 1) ℕ ℕ (u.map eBit) => c.workTapePos (Fin.last k)) hcfg
    simpa [L, SCfg.toCfg, Turing.Cfg.map, Turing.wordsCfg] using h
  have hcell (j : ℕ) :
      L.cellAt (j : ℤ) = Option.map eBit ((true :: z)[j]?) := by
    have h := congrFun
      (congrArg (fun c : Turing.Cfg (k + 1) ℕ ℕ (u.map eBit) => c.workTapes (Fin.last k)) hcfg)
      (j : ℤ)
    simpa [L, SCfg.toCfg, Turing.Cfg.map, Turing.wordsCfg, Function.update_apply] using h
  have hblank : L.cellAt ((z.length + 1 : ℕ) : ℤ) = none := by
    rw [hcell]
    simp
  have hheadMv : ∀ n, (mv^[n] L).head = L.head + n := by
    intro n
    induction n with
    | zero => simp [mv]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [mv, Tape.head_move, ih]
      omega
  have hcellMv : ∀ n (p : ℤ), (mv^[n] L).cellAt p = L.cellAt p := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply']
      exact (Tape.cellAt_move (mv^[n] L) 1 p).trans (ih p)
  have hreadMoved : (mv^[z.length + 1] L).read = none := by
    rw [Tape.read_eq, hcellMv, hheadMv, hhead]
    simpa [hhead] using hblank
  have hlist (n : ℕ) :
      List.ofFn (fun i : Fin (n + 1) =>
        Option.map eBit ((Function.update (fun _ : Fin (n + 1) => [])
          (Fin.last n) (true :: z)) i).head?) = List.replicate n none ++ [some 1] := by
    rw [List.ofFn_succ']
    simp only [ne_eq, Fin.castSucc_ne_last, not_false_eq_true, Function.update_of_ne,
      List.head?_nil, Option.map_none, List.ofFn_const, Function.update_self,
      List.head?_cons, Option.map_some, List.concat_eq_append]
    rfl
  have hbaseReads : s₁.workTapes.map Tape.read = List.replicate k none ++ [some 1] := by
    have h := congrArg Key.work (key_toCfg hs [] 1)
    rw [hcfg] at h
    have h' : s₁.workTapes.map Tape.read =
        List.ofFn (fun i : Fin (k + 1) =>
          Option.map eBit ((Function.update (fun _ : Fin (k + 1) => [])
            (Fin.last k) (true :: z)) i).head?) := by
      simpa [SCfg.key, SCfg.toCfg, Turing.Cfg.map, Cfg.workTapeSymbols,
        Turing.wordsCfg, Turing.tapeOfList_zero, key] using h
    rw [h', hlist]
  have hreadMoved' : (mv^[z.length] (mv L)).read = none := by
    simpa [Function.iterate_succ_apply] using hreadMoved
  have htailReads : (s₁.workTapes.set k (mv^[z.length + 1] L)).map Tape.read =
      List.replicate k none ++ [none] := by
    rw [List.map_set, hbaseReads]
    simp [hreadMoved']
  have htailstate : c.ordinary.state = some 1 := by rfl
  have hkey : c.ordinary.key (u.map eBit) 1 =
      ⟨1, inputSymbol (u.map eBit) s₁.inputPos, sqWork k none⟩ := by
    simp only [SCfg.key, c]
    rw [htailReads]
    rfl
  have hinput_cases : inputSymbol (u.map eBit) s₁.inputPos = none ∨
      inputSymbol (u.map eBit) s₁.inputPos = some 0 ∨
      inputSymbol (u.map eBit) s₁.inputPos = some 1 := by
    by_cases hp : s₁.inputPos = 0
    · simp [inputSymbol, hp]
    · simp only [inputSymbol, ite_eq_right hp, List.head?_drop, List.getElem?_map]
      cases h : u[s₁.inputPos - 1]? with
      | none => simp
      | some b =>
        cases b with
        | false =>
          apply Or.inr
          apply Or.inl
          change some (eBit false) = some 0
          rfl
        | true =>
          apply Or.inr
          apply Or.inr
          change some (eBit true) = some 1
          rfl
  have hqs :
      sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (Sum.inr ()) ≠ 1 := by
    have hge : 5 ≤
        sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit) (Sum.inr ()) := by
      dsimp [sqEmb]
      rw [addLeftEmbedding_apply]
      omega
    omega
  have hfind : (singleQueryRA tm).extra.find? (fun a =>
      a.1 = c.ordinary.key (u.map eBit) 1) =
      some (⟨1, inputSymbol (u.map eBit) s₁.inputPos, sqWork k none⟩,
        RAInstr.submit .lang 3 4 3) := by
    rcases hinput_cases with hn | hz | ho
    · simp [singleQueryRA, sqExtra, sqSyms, hkey, hqs, hn, sqWork]
    · simp [singleQueryRA, sqExtra, sqSyms, hkey, hqs, hz, sqWork]
    · simp [singleQueryRA, sqExtra, sqSyms, hkey, hqs, ho, sqWork]
  have hdec : decide (z ∈ A) = β := by
    cases β <;> simp_all
  have hstep : (singleQueryRA tm).step d y A (u.map eBit) c =
      { c with
        ordinary := { c.ordinary with state := some (if β then 4 else 3) }
        buffers := Function.update c.buffers RAChannel.lang [] } := by
    simp only [RADesc.step, htailstate]
    rw [hfind]
    simp [singleQueryRA, c, hdec]; cases β <;> rfl
  simpa [c, singleQuery_tail_cfg, L, mv] using hstep

/-- The zero-write, zero-move action preserves a list of `k + 1` work tapes. -/
private theorem singleQuery_emit_applyTapes (k : ℕ) (ts : List Tape)
    (hlen : ts.length = k + 1) :
    applyTapes ts (List.replicate k (none, 0) ++ [(none, 0)]) = ts := by
  induction k generalizing ts with
  | zero =>
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
          have hnil : ts = [] := by simpa using hlen
          subst ts
          simp [applyTapes, Tape.apply, Tape.move]
  | succ k ih =>
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
          have hlen' : ts.length = k + 1 := by simp at hlen; omega
          simpa [List.replicate_succ, applyTapes, Tape.apply, Tape.move] using ih ts hlen'

/-- State `3` emits `0`, state `4` emits `1`, and both states halt. -/
private theorem singleQuery_emit_step {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    (β : Bool) (j : ℕ) (B : List Bool) :
    (singleQueryRA tm).step d y A (u.map eBit)
        (singleQuery_tail_cfg s₁ k (if β then 4 else 3) j B) =
      singleQuery_tail_emitCfg
        (singleQuery_tail_cfg s₁ k (if β then 4 else 3) j B) β := by
  classical
  let e := sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
  let a := inputSymbol (u.map eBit) s₁.inputPos
  let r₀ := Q.head?.map eBit
  let q := if β then 4 else 3
  have hwork : List.ofFn (fun i : Fin (k + 1) =>
      Option.map eBit ((Function.update (fun _ : Fin (k + 1) => []) (Fin.last k) Q i)[0]?)) =
      sqWork k r₀ := by
    rw [List.ofFn_succ']
    cases Q <;> simp [r₀, sqWork, Fin.castSucc_ne_last]
  have hpos : s₁.inputPos = 1 := by
    have hp := congrArg Cfg.inputPos hcfg
    simp only [SCfg.toCfg, Cfg.map, Turing.wordsCfg] at hp
    have hpv := congrArg (fun p : Fin ((u.map eBit).length + 2) => p.val) hp
    have hle : s₁.inputPos ≤ u.length + 1 := by simpa using hs.inputPos_le
    change min s₁.inputPos ((u.map eBit).length + 1) = 1 at hpv
    simp only [List.length_map] at hpv
    rw [Nat.min_eq_left hle] at hpv
    exact hpv
  have hkeyBase : s₁.key (u.map eBit) q = ⟨q, a, sqWork k r₀⟩ := by
    rw [key_toCfg hs (out := []) (q := q)]
    rw [hcfg]
    simp only [Cfg.map, Turing.wordsCfg, key, Key.mk.injEq]
    constructor
    · trivial
    · constructor
      · cases u <;> simp [a, hpos, inputSymbol, Turing.Cfg.inputSymbol]
      · simpa [sqWork, Turing.Cfg.workTapeSymbols, Turing.Cfg.map_workTapes,
          Turing.Cfg.map_workTapePos, Turing.tapeOfList] using hwork
  let L := s₁.workTapes.getD k .blank
  let M := (fun t : Tape => t.move 1)^[j] L
  let r := Q[j]?.map eBit
  have hcell (n : ℕ) : L.cellAt n = Q[n]?.map eBit := by
    have h := congrArg Cfg.workTapes hcfg
    have h := congrFun h (Fin.last k)
    have h := congrFun h (n : ℤ)
    simpa [L, SCfg.toCfg, Cfg.map, Turing.wordsCfg, Function.update,
      Turing.tapeOfList] using h
  have hhead0 : L.head = 0 := by
    have h := congrArg Cfg.workTapePos hcfg
    have h := congrFun h (Fin.last k)
    simpa [L, SCfg.toCfg, Cfg.map, Turing.wordsCfg] using h
  have hmoveFacts (n : ℕ) :
      ((fun t : Tape => t.move 1)^[n] L).head = n ∧
        (∀ z : ℤ, ((fun t : Tape => t.move 1)^[n] L).cellAt z = L.cellAt z) := by
    induction n with
    | zero =>
        constructor
        · simp [hhead0]
        · intro z
          rfl
    | succ n ih =>
        constructor
        · rw [Function.iterate_succ_apply', Tape.head_move]
          norm_num [ih.1]
        · intro z
          rw [Function.iterate_succ_apply', Tape.cellAt_move]
          exact ih.2 z
  have hmoveHead : M.head = j := hmoveFacts j |>.1
  have hmoveCell (z : ℤ) : M.cellAt z = L.cellAt z := hmoveFacts j |>.2 z
  have hreadMove : M.read = r := by
    calc
      M.read = M.cellAt M.head := Tape.read_eq _
      _ = L.cellAt M.head := hmoveCell _
      _ = L.cellAt j := by rw [hmoveHead]
      _ = Q[j]?.map eBit := hcell j
  have hreadsBase : s₁.workTapes.map Tape.read = sqWork k r₀ := by
    have h := congrArg Key.work hkeyBase
    simpa [SCfg.key] using h
  have hworkTail : (s₁.workTapes.set k M).map Tape.read = sqWork k r := by
    rw [List.map_set, hreadsBase]
    apply List.ext_getElem
    · simp [sqWork]
    · intro i hi₁ hi₂
      by_cases hik : i = k
      · subst i
        rw [List.getElem_set_self (by simp [sqWork])]
        simpa [sqWork] using hreadMove
      · have hik' : i < k := by simp [sqWork] at hi₂; omega
        have hiSet : i < ((sqWork k r₀).set k M.read).length := by
          simpa [List.length_set, sqWork] using hi₁
        rw [List.getElem_set_of_ne (Ne.symm hik) M.read hiSet]
        simp [sqWork, hik']
  have hkeyTail :
      (singleQuery_tail_cfg s₁ k q j B).ordinary.key (u.map eBit) q =
        ⟨q, a, sqWork k r⟩ := by
    simp only [SCfg.key, singleQuery_tail_cfg, q]
    rw [hworkTail]
  have ha : a = none ∨ a = some 0 ∨ a = some 1 := by
    have hinput : a = u.head?.map eBit := by simp [a, inputSymbol, hpos]
    rw [hinput]
    cases u with
    | nil => simp
    | cons b tail =>
        cases b
        · apply Or.inr; apply Or.inl
          simp only [List.head?_cons, Option.map_some]
          change some (Bool.toNat false) = some 0
          rfl
        · apply Or.inr; apply Or.inr
          simp only [List.head?_cons, Option.map_some]
          change some (Bool.toNat true) = some 1
          rfl
  have hrange : r = none ∨ r = some 0 ∨ r = some 1 := by
    cases h : Q[j]? with
    | none => exact Or.inl (by simp [r, h])
    | some b =>
        cases b
        · exact Or.inr (Or.inl (by
            simp only [r, h, Option.map_some]
            change some (Bool.toNat false) = some 0
            rfl))
        · exact Or.inr (Or.inr (by
            simp only [r, h, Option.map_some]
            change some (Bool.toNat true) = some 1
            rfl))
  have hqsmall : q < 5 := by cases β <;> simp [q]
  have hqslarge : 5 ≤ e (Sum.inr ()) := by
    dsimp [e, sqEmb]
    rw [addLeftEmbedding_apply]
    omega
  have hExtraState (entry : Key × RAInstr)
      (he : entry ∈ sqExtra k (e (Sum.inr ()))) :
      entry.1.state = e (Sum.inr ()) ∨ entry.1.state = 1 := by
    simp only [sqExtra, List.mem_append] at he
    rcases he with hprefix | hfourth
    · rcases hprefix with hprefix | hthird
      · rcases hprefix with hfirst | hsecond
        · obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hfirst
          obtain ⟨i, hi, hentry⟩ := List.mem_map.mp hm
          left
          simpa using (congrArg (fun z : Key × RAInstr => z.1.state) hentry).symm
        · obtain ⟨i, hi, hentry⟩ := List.mem_map.mp hsecond
          right
          simpa using (congrArg (fun z : Key × RAInstr => z.1.state) hentry).symm
      · obtain ⟨i, hi, hentry⟩ := List.mem_map.mp hthird
        right
        simpa using (congrArg (fun z : Key × RAInstr => z.1.state) hentry).symm
    · obtain ⟨i, hi, hentry⟩ := List.mem_map.mp hfourth
      right
      simpa using (congrArg (fun z : Key × RAInstr => z.1.state) hentry).symm
  have hExtraNone :
      (sqExtra k (e (Sum.inr ()))).find? (fun entry =>
        entry.1 = ⟨q, a, sqWork k r⟩) = none := by
    apply List.find?_eq_none.mpr
    intro entry he
    simp only [decide_eq_true_eq]
    intro heq
    have hstate : entry.1.state = q := by
      have h := congrArg Key.state heq
      simpa [key] using h
    rcases hExtraState entry he with hq | hq
    · rw [hq] at hstate
      cases β with
      | false =>
        simp only [q] at hstate
        rw [hstate] at hqslarge
        norm_num at hqslarge
      | true =>
        simp only [q] at hstate
        rw [hstate] at hqslarge
        norm_num at hqslarge
    · rw [hq] at hstate
      cases β <;> simp [q] at hstate
  have hdescNone :
      (desc e eBit (sqMachine tm)).table.find? (fun entry =>
        entry.1 = ⟨q, a, sqWork k r⟩) = none := by
    apply List.find?_eq_none.mpr
    intro entry he
    simp only [decide_eq_true_eq]
    intro heq
    have hstate : entry.1.state = q := by
      have h := congrArg Key.state heq
      simpa [key] using h
    have hlarge : 5 ≤ entry.1.state := by
      dsimp [desc] at he
      rcases List.mem_map.mp he with ⟨v, hv, rfl⟩
      change 5 ≤ e v.1
      dsimp [e, sqEmb]
      rw [addLeftEmbedding_apply]
      omega
    omega
  have htailFind (a' : Option ℕ) (r' : Option ℕ)
      (ha' : a = a') (hr' : r = r') :
      (sqTailTable k).find? (fun entry => entry.1 = ⟨q, a', sqWork k r'⟩) =
        some (⟨q, a', sqWork k r'⟩,
          sqAct k 0 (some (if β then 1 else 0)) none) := by
    cases ha'
    cases hr'
    rcases ha with ha | ha | ha <;>
      rcases hrange with hr | hr | hr <;>
      cases β <;> simp [q, ha, hr, sqTailTable, sqRow, sqSyms, sqWork, sqAct]
  have hfind :
      (sqBase tm).table.find? (fun entry => entry.1 = ⟨q, a, sqWork k r⟩) =
        some (⟨q, a, sqWork k r⟩,
          sqAct k 0 (some (if β then 1 else 0)) none) := by
    simp only [sqBase]
    rw [List.find?_append, hdescNone]
    exact htailFind a r rfl rfl
  let c := singleQuery_tail_cfg s₁ k q j B
  have hlenC : c.ordinary.workTapes.length = k + 1 := by
    simp [c, singleQuery_tail_cfg, hs.length_workTapes]
  have hExtraLookup :
      (sqExtra k (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)
        (Sum.inr ()))).find?
        (fun entry => entry.1 = c.ordinary.key (u.map eBit) q) = none := by
    rw [hkeyTail]
    exact hExtraNone
  have hLookupBase :
      (sqBase tm).table.find? (fun entry => entry.1 = c.ordinary.key (u.map eBit) q) =
        some (c.ordinary.key (u.map eBit) q,
          sqAct k 0 (some (if β then 1 else 0)) none) := by
    rw [hkeyTail]
    exact hfind
  have hbaseStep :
      Universal.step (sqBase tm) (u.map eBit) c.ordinary =
        ({c.ordinary with state := none}, some (if β then 1 else 0)) := by
    have hstateC : c.ordinary.state = some q := by rfl
    simp only [Universal.step, hstateC]
    rw [hLookupBase]
    simp [Act.apply, moveInput, sqAct,
      singleQuery_emit_applyTapes, hlenC]
  have hRA : (singleQueryRA tm).step d y A (u.map eBit) c =
      { c with ordinary := { c.ordinary with state := none }, output := [eBit β] } := by
    have hstateC : c.ordinary.state = some q := by rfl
    simp only [RADesc.step, singleQueryRA, hstateC, hExtraLookup]
    rw [hbaseStep]
    cases β
    · have hbit : eBit false = 0 := rfl
      simp [hbit, c, singleQuery_tail_cfg]
    · have hbit : eBit true = 1 := rfl
      simp [hbit, c, singleQuery_tail_cfg]
  simpa [singleQuery_tail_emitCfg] using hRA

/-- From the handoff configuration for `Q`, after any `T ≥ 2|Q| + 4` steps the gadget has halted
and has emitted exactly one symbol, the bit "`Q` starts with `true` and its tail is in `A`". -/
theorem singleQuery_tail {k : ℕ} {State : Type} [Fintype State]
    (tm : Turing.MultiTapeTM k Bool State) (d y : List Bool) (A : Set (List Bool))
    {u Q : List Bool} {s₁ : SCfg} (hs : s₁.WellShaped (k + 1) (u.map eBit))
    (hcfg : s₁.toCfg (k + 1) (u.map eBit) [] =
      Turing.Cfg.map (sqEmb ((State ⊕ Turing.MultiTapeTM.RewindWorkState) ⊕ Unit)) eBit
        (Turing.wordsCfg u (some (Sum.inr ()))
          (Function.update (fun _ => []) (Fin.last k) Q) []))
    {T : ℕ} (hT : 2 * Q.length + 4 ≤ T) :
    let c := ((singleQueryRA tm).step d y A (u.map eBit))^[T] ⟨s₁, fun _ => [], []⟩
    c.ordinary.state = none ∧
      ∃ β : Bool, c.output = [eBit β] ∧ (β = true ↔ Q.head? = some true ∧ Q.tail ∈ A) := by
  classical
  let D : RADesc := singleQueryRA tm
  let R : RAConfig → RAConfig := D.step d y A (u.map eBit)
  let c₀ : RAConfig := ⟨s₁, fun _ => [], []⟩
  change (R^[T] c₀).ordinary.state = none ∧
    ∃ β : Bool, (R^[T] c₀).output = [eBit β] ∧
      (β = true ↔ Q.head? = some true ∧ Q.tail ∈ A)
  have hextend {n : ℕ} {cT : RAConfig} (hn : n ≤ T)
      (hrun : R^[n] c₀ = cT) (hhalt : cT.ordinary.state = none) :
      R^[T] c₀ = cT := by
    have hstep : R cT = cT := by
      exact RADesc.step_of_state_eq_none D d y A (u.map eBit) hhalt
    have hsum : T = (T - n) + n := by omega
    rw [hsum, Function.iterate_add_apply, hrun]
    exact Function.iterate_fixed hstep (T - n)
  by_cases hhead : Q.head? = some true
  · obtain ⟨z, hQ⟩ : ∃ z, Q = true :: z := by
      cases Q with
      | nil => simp at hhead
      | cons b z =>
        cases b with
        | false => simp at hhead
        | true => exact ⟨z, rfl⟩
    subst Q
    have hfirst := singleQuery_handoff_step tm d y A hs hcfg
    have hcheck := singleQuery_head_true_step tm d y A hs hcfg (by simp)
    change R c₀ = _ at hfirst
    change R (singleQuery_tail_cfg s₁ k 0 0 []) = _ at hcheck
    have hstart : R^[2] c₀ = singleQuery_tail_cfg s₁ k 1 1 [] := by
      change R (R c₀) = _
      rw [hfirst, hcheck]
    have hloop := singleQuery_query_loop tm d y A hs hcfg rfl z.length
      (Nat.le_refl _)
    change R^[2 * z.length] (singleQuery_tail_cfg s₁ k 1 1 []) = _ at hloop
    have hloopRun : R^[2 * z.length + 2] c₀ =
        singleQuery_tail_cfg s₁ k 1 (z.length + 1) z := by
      rw [Function.iterate_add_apply, hstart]
      simpa [List.take_length] using hloop
    let β : Bool := decide (z ∈ A)
    have hβ : β = true ↔ z ∈ A := by simp [β]
    have hsubmit := singleQuery_submit_step tm d y A hs hcfg rfl β hβ
    change R (singleQuery_tail_cfg s₁ k 1 (z.length + 1) z) = _ at hsubmit
    have hsubmitRun : R^[2 * z.length + 2 + 1] c₀ =
        singleQuery_tail_cfg s₁ k (if β then 4 else 3) (z.length + 1) [] := by
      rw [show 2 * z.length + 2 + 1 = (2 * z.length + 2) + 1 by omega,
        Function.iterate_succ_apply', hloopRun, hsubmit]
    have hem := singleQuery_emit_step tm d y A hs hcfg β (z.length + 1) []
    change R (singleQuery_tail_cfg s₁ k (if β then 4 else 3) (z.length + 1) []) = _ at hem
    have hrunExact : R^[2 * z.length + 2 + 1 + 1] c₀ =
        singleQuery_tail_emitCfg
          (singleQuery_tail_cfg s₁ k (if β then 4 else 3) (z.length + 1) []) β := by
      rw [show 2 * z.length + 2 + 1 + 1 = (2 * z.length + 2 + 1) + 1 by omega,
        Function.iterate_succ_apply', hsubmitRun, hem]
    have hbound : 2 * z.length + 2 + 1 + 1 ≤ T := by simp at hT; omega
    have hhaltT := hextend hbound hrunExact (by rfl)
    refine ⟨by rw [hhaltT]; rfl, β, by rw [hhaltT]; rfl, ?_⟩
    simp [hβ]
  · have hfirst := singleQuery_handoff_step tm d y A hs hcfg
    have hcheck := singleQuery_head_false_step tm d y A hs hcfg hhead
    have hem := singleQuery_emit_step tm d y A hs hcfg false 0 []
    change R c₀ = _ at hfirst
    change R (singleQuery_tail_cfg s₁ k 0 0 []) = _ at hcheck
    have hem' : R (singleQuery_tail_cfg s₁ k 3 0 []) =
        singleQuery_tail_emitCfg (singleQuery_tail_cfg s₁ k 3 0 []) false := by
      simpa using hem
    have hrunExact : R^[3] c₀ =
        singleQuery_tail_emitCfg (singleQuery_tail_cfg s₁ k 3 0 []) false := by
      change R (R (R c₀)) = _
      rw [hfirst, hcheck, hem']
    have hbound : 3 ≤ T := by omega
    have hhaltT := hextend hbound hrunExact (by rfl)
    refine ⟨by rw [hhaltT]; rfl, false, by rw [hhaltT]; rfl, ?_⟩
    simp [hhead]

end Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The single-query compiler: for every `F` computable in polynomial time there are a header
`hdr` and a polynomial `pT` such that, for every oracle `A`, the oracle program `hdr ++ w` given
`y` outputs within every budget `t ≥ pT |⟨w, y⟩|` a single bit, which is `true` exactly when
`F (w, y)` starts with `true` and its tail belongs to `A`. -/
theorem exists_condOracleRunFor_singleQuery {F : List Bool × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBits) :
    ∃ (hdr : List Bool) (pT : Polynomial ℕ), ∀ (A : Set (List Bool)) (w y : List Bool)
      (t : ℕ), pT.eval (encProd encBits encBits (w, y)).length ≤ t →
        ∃ b : Bool, condOracleRunFor A (hdr ++ w) y t = some [b] ∧
          (b = true ↔ (F (w, y)).head? = some true ∧ (F (w, y)).tail ∈ A) := by
  classical
  obtain ⟨d₀, e₀, hdeg⟩ := hF.exists_degree
  obtain ⟨c, hmachine, hlen⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hdeg.inO
  obtain ⟨k, State, hState, tm, htm⟩ := hmachine
  let _ : Fintype State := Fintype.ofFinite State
  let D := Turing.MultiTapeTM.Universal.singleQueryRA tm
  let hdr := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eRADesc D)
  let pT : Polynomial ℕ :=
    4 * Polynomial.C c * ((Polynomial.X + 1) ^ d₀ + 1) + 6
  refine ⟨hdr, pT, ?_⟩
  intro A w y t ht
  let u := encProd encBits encBits (w, y)
  let Q := F (w, y)
  let τ := c * ((u.length + 1) ^ d₀ + 1)
  have htm' : tm.ComputesTidilyInTimeAndSpace u Q τ τ := by
    simpa [u, Q, τ, encBits] using htm (w, y)
  have hQ : Q.length ≤ τ := by
    simpa [Q, u, τ, encBits] using hlen (w, y)
  obtain ⟨T₁, hT₁, s₁, hhandoff, hs, hcfg⟩ :=
    Turing.MultiTapeTM.Universal.singleQuery_handoff tm htm'
  have hpeval : pT.eval u.length = 4 * τ + 6 := by
    simp [pT, τ, u]
    ring
  have hbudget : T₁ + (2 * Q.length + 4) ≤ t := by
    rw [hpeval] at ht
    omega
  have hT₁t : T₁ ≤ t := by omega
  let T := t - T₁
  have hsum : T₁ + T = t := Nat.add_sub_of_le hT₁t
  have hsum' : T + T₁ = t := by omega
  have hT : 2 * Q.length + 4 ≤ T := by omega
  have hrun : D.runFor [] [] A
      (u.map Turing.MultiTapeTM.Universal.eBit) t =
      ((D.step [] [] A (u.map Turing.MultiTapeTM.Universal.eBit))^[T]
        ⟨s₁, fun _ => [], []⟩) := by
    rw [← hsum', Turing.MultiTapeTM.Universal.RADesc.runFor,
      Function.iterate_add_apply]
    have hhandoff' := hhandoff [] [] A
    change ((D.step [] [] A (u.map Turing.MultiTapeTM.Universal.eBit))^[T₁]
      D.init) = _ at hhandoff'
    rw [hhandoff']
  have htail := Turing.MultiTapeTM.Universal.singleQuery_tail tm [] [] A
    (u := u) (Q := Q) hs hcfg hT
  rcases htail with ⟨hhalt, β, hout, hβ⟩
  have hrunhalt : (D.runFor [] [] A
      (u.map Turing.MultiTapeTM.Universal.eBit) t).ordinary.state = none := by
    rw [hrun]
    exact hhalt
  have hrunout : (D.runFor [] [] A
      (u.map Turing.MultiTapeTM.Universal.eBit) t).output =
        [Turing.MultiTapeTM.Universal.eBit β] := by
    rw [hrun]
    exact hout
  have hprog : DescriptionMethod.condUniversalTMProgram (hdr ++ w) y =
      Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eRADesc D) ++ u := by
    simp [DescriptionMethod.condUniversalTMProgram, hdr, u,
      Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append, encProd_apply, encBits]
  refine ⟨β, ?_, hβ⟩
  simp only [condOracleRunFor, oracleUniversalTMRunFor, hprog,
    Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append,
    Turing.MultiTapeTM.Universal.decodeRADesc_eRADesc]
  change (if (D.runFor [] [] A (u.map Turing.MultiTapeTM.Universal.eBit) t).ordinary.state.isNone
      then some ((D.runFor [] [] A (u.map Turing.MultiTapeTM.Universal.eBit) t).output.map
        (fun n => n != 0)) else none) = some [β]
  rw [hrunhalt, hrunout]
  cases β <;> rfl

end Cslib.Kolmogorov
