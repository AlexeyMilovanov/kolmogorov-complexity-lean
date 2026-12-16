/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import KolmogorovFrontier.RandomStringsOracle.Succinct.Checker
public import KolmogorovFrontier.RandomStringsOracle.Succinct.LexMax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Fields

/-!
# The largest satisfying assignment of a tableau formula

For the succinct formula of the tableau of a fixed deterministic machine, the input variables come
first in the order on labels, every satisfying assignment restricts to an accepted input, and
every accepted input extends to a satisfying assignment. Hence the largest satisfying assignment
restricts to the lexicographically largest accepted input.

## Main definitions

* `Cslib.Complexity.MIP.acceptedInputs`: the accepted inputs of a machine with a fixed prefix.
* `Cslib.Complexity.MIP.tableauInstance`: the succinct instance of the tableau.

## Main results

* `Cslib.Complexity.MIP.IsLexMaxSat.isLexMaxWord_ofFn_inputLabel`.
* `Cslib.Complexity.MIP.mem_lexMaxSuccinct3SAT_tableauInstance_iff`.
* `Cslib.Complexity.MIP.exists_checkerMachine`: the checker of an `EXP^NP` computation as a
  machine whose largest accepted input carries the answer.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Turing Turing.MultiTapeTM
open Cslib.Encoding (encNat delimit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

/-- The words of length `n` that extend `x` and on which the machine has written exactly `[true]`
after `T` steps. -/
def acceptedInputs (tm : MultiTapeTM k Bool State) (x : List Bool) (n T : ℕ) :
    Set (List Bool) :=
  {y | y.length = n ∧ x <+: y ∧
    OutView.ofList (tm.runFrom (tm.initCfg y) T).output = OutView.one true}

/-- A Boolean function of a pair computable in polynomial time is computed by a machine that, on
the input `delimit (enc a) ++ w`, has written exactly the value after any number of steps above a
polynomial in the lengths. -/
theorem exists_machine_of_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {f : α × List Bool → Bool} (hf : ComputableInPolyTime f (encProd enc encBits) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (tm : MultiTapeTM k Bool State) (q : Polynomial ℕ),
      ∀ (a : α) (w : List Bool) (J : ℕ), q.eval ((enc a).length + w.length) ≤ J →
        OutView.ofList (tm.runFrom (tm.initCfg (delimit (enc a) ++ w)) J).output =
          OutView.one (f (a, w)) := by
  obtain ⟨t, s, ht, -, k, State, hfin, tm, htm⟩ := hf.exists_bounds
  obtain ⟨c, d, hc⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  let _ : Fintype State := Fintype.ofFinite State
  let _ : DecidableEq State := Classical.decEq State
  refine ⟨k, State, inferInstance, inferInstance, tm,
    Polynomial.C c * (2 * Polynomial.X + 2) ^ d, fun a w J hJ => ?_⟩
  have hq : (Polynomial.C c * (2 * Polynomial.X + 2) ^ d).eval ((enc a).length + w.length) =
      c * (2 * ((enc a).length + w.length) + 2) ^ d := by
    simp
  have hlen : t (encProd enc encBits (a, w)).length ≤ J := by
    refine (hc _).trans (le_trans ?_ (hq ▸ hJ))
    rw [encProd_apply, List.length_append, Cslib.Encoding.length_delimit]
    refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)
    have hw : (encBits w).length = w.length := rfl
    dsimp only
    omega
  have hrun := (htm (a, w)).runFrom_of_le hlen
  simp only [encProd_apply, encBits_apply] at hrun
  rw [hrun.2]
  rfl

/-! ### Satisfying assignments and accepted inputs -/

/-- A satisfying assignment of the tableau formula, read through the labels of the wires, satisfies
the Tseitin formula of the tableau circuit. -/
private theorem eval_tseitinSatCNF_wireLabel_of_eval_succinctCNF
    (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ} (hn : n < 2 * T)
    (hx : x.length ≤ n)
    {τ : ℕ → Bool} (hτ : (Tableau.succinctCNF tm x n T).eval τ = true) :
    (tseitinSatCNF x n (Tableau.gates tm n T) (Tableau.outWire k State n T)).eval
      (fun w => τ (Tableau.wireLabel k State n T w)) = true := by
  let σ : ℕ → Bool := fun w => τ (Tableau.wireLabel k State n T w)
  have hcb : 2 * T < 2 ^ Tableau.colBits T := by
    simpa [Tableau.colBits] using (Nat.lt_size_self (2 * T))
  have hpay {p : ℕ} (hp : p < 2 ^ Tableau.colBits T) :
      p < 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) :=
    hp.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hout_ok :
      (Tableau.Loc.gf (k := k) (State := State) (.out (.one true)) true 7).ColOK T 0 := rfl
  have hτ' := hτ
  rw [Tableau.succinctCNF, CNF.eval_map_eq_true_iff] at hτ'
  have hfield {j tag p : ℕ} (hj : j < 4) (htag : tag < 4)
      (hp : p < 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T)) :
      (Tableau.clauseOf tm x n T j tag p).eval τ = true := by
    rw [← Tableau.clauseAt_fields tm x n T p hj htag]
    exact hτ' _ (List.mem_range.2 (Tableau.fields_lt_clauseBits hj htag hp))
  refine (eval_tseitinSatCNF_eq_true_iff x n (Tableau.gates tm n T)
    (Tableau.outWire k State n T) σ).2 ⟨?_, fun i hi => ?_, ?_⟩
  · have h := hfield (j := 0) (tag := 3) (p := 0) (by omega) (by omega)
      (Nat.two_pow_pos _)
    change τ (Tableau.wireLabel k State n T (Tableau.outWire k State n T)) = true
    rw [Tableau.outWire, Tableau.wireLabel_wire hout_ok]
    simp only [Tableau.clauseOf, Nat.ofNat_pos, ↓reduceDIte, OfNat.ofNat_ne_zero, ↓reduceIte,
      OfNat.ofNat_ne_one, Nat.succ_ne_self, and_self, eval_unitClause, Literal.eval_mk,
      beq_true] at h
    simpa [Tableau.outLabel] using h
  · have h := hfield (j := 0) (tag := 1) (p := i) (by omega) (by omega)
      (hpay (by omega : i < 2 ^ Tableau.colBits T))
    simpa [σ, Tableau.clauseOf, hi,
      Tableau.wireLabel_of_lt (lt_of_lt_of_le hi hx)] using h
  · rw [eval_tseitinCNF_eq_true_iff]
    intro g hg
    simp only [Tableau.gates, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range] at hg ⊢
    by_cases hg₂ : g < 2
    · have hcode : Tableau.gateCode tm n T g = (.const (decide (g = 1)), []) := by
        simp [Tableau.gateCode, hg₂]
      have hc := (forall_eval_tseitinClause_iff (.const (decide (g = 1)))
        (Tableau.constLabel (decide (g = 1))) 0 0 τ).1 fun j => by
          have h := hfield (j := j.val) (tag := 0) (p := g) (j.isLt.trans (by omega)) (by omega)
            (by
              have hwidth : 0 < Tableau.slotBits k State + Tableau.colBits T +
                  Tableau.timeBits T := by
                have hT : 0 < T := by omega
                have hcol : 0 < Tableau.colBits T := by
                  by_contra hcol
                  have : Tableau.colBits T = 0 := by omega
                  rw [this] at hcb
                  simp at hcb
                  omega
                omega
              have hpow : 2 ≤ 2 ^ (Tableau.slotBits k State + Tableau.colBits T +
                  Tableau.timeBits T) := by
                calc
                  2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (Tableau.slotBits k State + Tableau.colBits T +
                    Tableau.timeBits T) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
              exact lt_of_lt_of_le hg₂ hpow)
          simpa [Tableau.clauseOf, j.isLt, hg₂] using h
      have hwire : n + g = n + (decide (g = 1)).toNat := by
        rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl <;> rfl
      simpa [σ, hcode, hwire, Tableau.wireLabel_const, Op.value] using hc
    · obtain ⟨t, ht, l, c, hl, hw⟩ :=
        Tableau.exists_wire_eq (k := k) (State := State) (n := n)
          (Nat.le_of_not_lt hg₂) hg
      have hwn : n + (Tableau.wire n T t l c - n) = Tableau.wire n T t l c := by
        simp only [Tableau.wire]
        omega
      have hp : l.slot + 2 ^ Tableau.slotBits k State *
          (c + 2 ^ Tableau.colBits T * t) <
            2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) := by
        rw [Nat.add_assoc]
        exact Nat.add_two_pow_mul_lt (Tableau.slot_lt_two_pow l)
          (Nat.add_two_pow_mul_lt
            (lt_of_lt_of_le hl.lt (Tableau.numCols_le_two_pow T))
            (Tableau.lt_two_pow_timeBits ht))
      have hpos := (Tableau.forall_eval_posClause_iff tm τ n T t c l).1 fun j => by
        rw [← Tableau.clauseOf_pos tm x j ht hl]
        exact hfield (j.isLt.trans (by omega)) (by omega) hp
      have hwin := Tableau.table_inWindow (n := n) hl.lt tm l
      have hvalue (f : ℕ → Bool) :
          (Tableau.gateAt tm n T t c l).1.value
            (f ((Tableau.gateAt tm n T t c l).2.getD 0 0))
            (f ((Tableau.gateAt tm n T t c l).2.getD 1 0)) =
              if t = 0 then Tableau.initBit tm T c l
              else (Tableau.table tm l).1.value
                (f ((Tableau.table tm l).2.1.resolve n T t c))
                (f ((Tableau.table tm l).2.2.resolve n T t c)) := by
        unfold Tableau.gateAt
        split_ifs with ht
        · rfl
        · generalize h : Tableau.table tm l = e
          obtain ⟨op, left, right⟩ := e
          cases op <;> rfl
      simp only [σ]
      rw [← hw, hwn, Tableau.gateCode_wire tm hl,
        hvalue (fun w => τ (Tableau.wireLabel k State n T w)),
        Tableau.wireLabel_wire hl, hpos]
      rcases h : Tableau.table tm l with ⟨op, left, right⟩
      simp only [h] at hwin ⊢
      rw [Tableau.wireLabel_resolve hwin.1, Tableau.wireLabel_resolve hwin.2]

/-- On labels: the input part of every satisfying assignment of the tableau
formula is an accepted input. -/
theorem ofFn_inputLabel_mem_acceptedInputs_of_eval_succinctCNF (tm : MultiTapeTM k Bool State)
    {x : List Bool} {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n) {τ : ℕ → Bool}
    (hτ : (Tableau.succinctCNF tm x n T).eval τ = true) :
    List.ofFn (fun j : Fin n => τ (Tableau.inputLabel j)) ∈ acceptedInputs tm x n T := by
  let σ : ℕ → Bool := fun w => τ (Tableau.wireLabel k State n T w)
  have hσ := eval_tseitinSatCNF_wireLabel_of_eval_succinctCNF tm hn hx hτ
  obtain ⟨hσo, hσx, hσφ⟩ :=
    (eval_tseitinSatCNF_eq_true_iff x n (Tableau.gates tm n T)
      (Tableau.outWire k State n T) σ).1 hσ
  let y := List.ofFn fun i : Fin n => σ i
  have hylen : y.length = n := by simp [y]
  have hxy : x <+: y := by
    apply List.prefix_iff_eq_take.2
    apply List.ext_getElem (by simp [hylen, hx])
    intro i hi hxlen
    have hbit := hσx i hi
    simpa [y, σ, Tableau.wireLabel_of_lt (lt_of_lt_of_le hi hx)] using hbit.symm
  have hyEq : y = List.ofFn (fun j : Fin n => τ (Tableau.inputLabel j)) := by
    change List.ofFn (fun i : Fin n => σ i) = _
    apply congrArg List.ofFn
    funext i
    simp [σ, Tableau.wireLabel_of_lt i.isLt]
  have ho : Tableau.outWire k State n T < n + (Tableau.gates tm n T).length := by
    simpa [Tableau.gates] using Tableau.outWire_lt (k := k) (State := State) n T
  have hEval : evalOutput y (Tableau.gates tm n T) (Tableau.outWire k State n T) = true := by
    rw [evalOutput,
      ← (eval_tseitinCNF_eq_true_iff_evalCode (Tableau.isCodeFrom_gates tm n T) σ).1
        hσφ (Tableau.outWire k State n T) ho]
    exact hσo
  have hn' : y.length < 2 * T := by rw [hylen]; exact hn
  have hout : OutView.ofList (tm.runFrom (tm.initCfg y) T).output = .one true := by
    have hOutEq : evalOutput y (Tableau.gates tm n T) (Tableau.outWire k State n T) =
        decide (OutView.ofList (tm.runFrom (tm.initCfg y) T).output = .one true) := by
      simpa [hylen] using Tableau.evalOutput_gates tm hn'
    rw [hOutEq] at hEval
    rw [decide_eq_true_iff] at hEval
    exact hEval
  have hmem : y ∈ acceptedInputs tm x n T := by
    change y.length = n ∧ x <+: y ∧
      OutView.ofList (tm.runFrom (tm.initCfg y) T).output = .one true
    exact ⟨hylen, hxy, hout⟩
  rw [← hyEq]
  exact hmem

/-
/-- A satisfying assignment of the decoded formula gives a satisfying assignment of the tableau
formula on labels. -/
theorem eval_succinctCNF_of_eval_toCNF (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T) (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Tableau.Decoder.litBits (Tableau.labelBits k State T)))
    {σ : BitString (Tableau.labelBits k State T) → Bool}
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    (Tableau.succinctCNF tm x n T).eval (fun v => σ (varOfLabel _ v)) = true := by
  let L := Tableau.labelBits k State T
  change (Tableau.succinctCNF tm x n T).eval
    (fun v : ℕ => σ (fun i : Fin L => v.testBit i)) = true
  have hdecode (idx : ℕ) (hidx : idx < 2 ^ Tableau.clauseBits k State T) (r : Fin 3) :
      (Nat.ofBits fun i : Fin L =>
        c.eval interpretation (fun i => idx.testBit i) (SuccinctVerifier.addressWire L r i)) =
          ((Tableau.clauseAt tm x n T idx).getD r.val (0, false)).1 ∧
      c.eval interpretation (fun i => idx.testBit i) (SuccinctVerifier.signWire L r) =
        ((Tableau.clauseAt tm x n T idx).getD r.val (0, false)).2 := by
    have hcl_mem : Tableau.clauseAt tm x n T idx ∈ Tableau.succinctCNF tm x n T := by
      simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]
      exact ⟨idx, hidx, rfl⟩
    have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length :=
      (Tableau.length_of_mem_succinctCNF tm hcl_mem).symm ▸ r.isLt
    have hget_lit : (Tableau.clauseAt tm x n T idx).getD r.val (0, false) =
        (Tableau.clauseAt tm x n T idx)[r.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
    have hmem : (Tableau.clauseAt tm x n T idx)[r.val] ∈ Tableau.clauseAt tm x n T idx :=
      List.getElem_mem hr_lt
    have hlt : (Tableau.clauseAt tm x n T idx)[r.val].1 < 2 ^ L :=
      Tableau.lt_two_pow_labelBits_of_mem_vars tm hn hx
        (CNF.mem_vars.mpr ⟨_, hcl_mem, _, hmem⟩)
    have hbit (j : ℕ) (hj : j < L + 1)
        (h : r.val * (L + 1) + j < 3 * (L + 1)) :
        some (c.eval interpretation (fun i => idx.testBit i)
          ⟨r.val * (L + 1) + j, h⟩) =
            (Tableau.Decoder.litBits L (Tableau.clauseAt tm x n T idx)[r.val])[j]? := by
      rw [← List.getElem?_flatMap_mul_add _ _ (L + 1)
          (fun l _ => by simp [Tableau.Decoder.litBits]) hr_lt hj,
        ← hc idx hidx, List.getElem?_ofFn, dite_eq_left h]
    have haddr (i : Fin L) :
        c.eval interpretation (fun j => idx.testBit j)
          (SuccinctVerifier.addressWire L r i) =
            (Tableau.clauseAt tm x n T idx)[r.val].1.testBit i.val := by
      refine Option.some.inj ((hbit i (Nat.lt_succ_of_lt i.isLt)
        (SuccinctVerifier.addressWire L r i).isLt).trans ?_)
      rw [Tableau.Decoder.litBits, List.getElem?_append_left (by simp),
        List.getElem?_ofFn, dite_eq_left i.isLt]
    have hsign : c.eval interpretation (fun j => idx.testBit j)
        (SuccinctVerifier.signWire L r) = (Tableau.clauseAt tm x n T idx)[r.val].2 := by
      refine Option.some.inj ((hbit L (Nat.lt_succ_self L)
        (SuccinctVerifier.signWire L r).isLt).trans ?_)
      rw [Tableau.Decoder.litBits, List.getElem?_append_right (by simp)]
      simp
    rw [hget_lit]
    refine ⟨?_, hsign⟩
    rw [funext haddr, Nat.ofBits_testBit, Nat.mod_eq_of_lt hlt]
  simp only [Tableau.succinctCNF, CNF.eval_map_eq_true_iff]
  intro idx hidx
  rw [List.mem_range] at hidx
  have hcl_c : (SuccinctVerifier.clause c (fun i => idx.testBit i)).eval σ = true :=
    (SuccinctVerifier.eval_toCNF_eq_true_iff c σ).1 hσ _
  obtain ⟨r, hr⟩ :=
    (SuccinctVerifier.eval_clause_eq_true_iff c σ _).1 hcl_c
  obtain ⟨h1, h2⟩ := hdecode idx hidx r
  have hcl_mem : Tableau.clauseAt tm x n T idx ∈ Tableau.succinctCNF tm x n T := by
    simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]
    exact ⟨idx, hidx, rfl⟩
  have hcl_len : (Tableau.clauseAt tm x n T idx).length = 3 :=
    Tableau.length_of_mem_succinctCNF tm hcl_mem
  have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length := by omega
  have hget_lit : (Tableau.clauseAt tm x n T idx).getD r.val (0, false) =
      (Tableau.clauseAt tm x n T idx)[r.val]'hr_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
  rw [Clause.eval_eq_true_iff]
  refine ⟨(Tableau.clauseAt tm x n T idx).getD r.val (0, false), ?_, ?_⟩
  · rw [hget_lit]
    exact List.getElem_mem hr_lt
  · have hfun :
        (fun i : Fin L => c.eval interpretation (fun j => idx.testBit j)
          (SuccinctVerifier.addressWire L r i)) =
          fun i => ((Tableau.clauseAt tm x n T idx).getD r.val (0, false)).1.testBit i.val := by
      funext i
      rw [← h1, Nat.testBit_ofBits]
      simp only [i.isLt, ↓reduceDIte]
    rw [← h2, ← hr]
    congr 1
    exact hfun.symm -/

/-- The input part of every satisfying assignment of the decoded formula is an
accepted input. -/
theorem ofFn_inputLabel_mem_acceptedInputs (tm : MultiTapeTM k Bool State) {x : List Bool}
    {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T) (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Tableau.Decoder.litBits (Tableau.labelBits k State T)))
    {σ : BitString (Tableau.labelBits k State T) → Bool}
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    List.ofFn (fun j : Fin n => σ (varOfLabel _ (Tableau.inputLabel j))) ∈
      acceptedInputs tm x n T := by
  have hτ : (Tableau.succinctCNF tm x n T).eval
      (fun v => σ (varOfLabel _ v)) = true :=
    eval_succinctCNF_of_eval_toCNF tm hn hx c hc hσ
  exact ofFn_inputLabel_mem_acceptedInputs_of_eval_succinctCNF tm hn hx hτ

/-- Every accepted input is the input part of a satisfying assignment of the
decoded formula. -/
theorem exists_eval_toCNF_of_mem_acceptedInputs (tm : MultiTapeTM k Bool State) {x : List Bool}
    {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T) (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Tableau.Decoder.litBits (Tableau.labelBits k State T)))
    {y : List Bool} (hy : y ∈ acceptedInputs tm x n T) :
    ∃ σ : BitString (Tableau.labelBits k State T) → Bool,
      (SuccinctVerifier.toCNF c).eval σ = true ∧
        List.ofFn (fun j : Fin n => σ (varOfLabel _ (Tableau.inputLabel j))) = y := by
  classical
  change y.length = n ∧ x <+: y ∧
    OutView.ofList (tm.runFrom (tm.initCfg y) T).output = OutView.one true at hy
  rcases hy with ⟨hylen, hxprefix, hyout⟩
  let τ : ℕ → Bool := fun lab =>
    Tableau.val tm T y (Tableau.wireOf (k := k) (State := State) n T lab)
  have hτ : (Tableau.succinctCNF tm x n T).eval τ = true :=
    Tableau.eval_succinctCNF_val tm hn hylen hxprefix hyout
  refine ⟨fun b => τ (Nat.ofBits b), ?_, ?_⟩
  · exact eval_toCNF_ofBits_of_eval_succinctCNF tm hn hx c hc hτ
  · apply List.ext_getElem (by simp [hylen])
    intro i hiFn hiY
    have hinput (j : Fin n) :
        τ (Nat.ofBits (varOfLabel (Tableau.labelBits k State T)
          (Tableau.inputLabel j.val))) = y[j.val] := by
      dsimp [τ]
      have hlabel : Nat.ofBits (varOfLabel (Tableau.labelBits k State T)
          (Tableau.inputLabel j.val)) = Tableau.inputLabel j.val := by
        change Nat.ofBits (fun i : Fin (Tableau.labelBits k State T) =>
          (Tableau.inputLabel j.val).testBit i) = Tableau.inputLabel j.val
        rw [Nat.ofBits_testBit,
          Nat.mod_eq_of_lt (Tableau.inputLabel_lt (by omega))]
      rw [hlabel, Tableau.wireOf_inputLabel]
      exact Tableau.val_input tm (by omega)
    simpa using hinput ⟨i, by omega⟩

/-- The input part of the largest satisfying assignment of the decoded formula is the
lexicographically largest accepted input. -/
theorem IsLexMaxSat.isLexMaxWord_ofFn_inputLabel (tm : MultiTapeTM k Bool State) {x : List Bool}
    {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T) (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Tableau.Decoder.litBits (Tableau.labelBits k State T)))
    {σ : BitString (Tableau.labelBits k State T) → Bool}
    (hσ : IsLexMaxSat (SuccinctVerifier.toCNF c) σ) :
    IsLexMaxWord (acceptedInputs tm x n T)
      (List.ofFn fun j : Fin n => σ (varOfLabel _ (Tableau.inputLabel j))) := by
  classical
  let L := Tableau.labelBits k State T
  let word : List Bool := List.ofFn fun j : Fin n =>
    σ (varOfLabel L (Tableau.inputLabel j))
  have hword : word ∈ acceptedInputs tm x n T := by
    simpa [word, L] using
      ofFn_inputLabel_mem_acceptedInputs tm hn hx c hc hσ.1
  change IsLexMaxWord (acceptedInputs tm x n T) word
  refine ⟨hword, ?_⟩
  intro y hy hyne
  obtain ⟨τ, hτeval, hτword⟩ :=
    exists_eval_toCNF_of_mem_acceptedInputs tm hn hx c hc hy
  have hdiff : ∃ i : Fin n,
      τ (varOfLabel L (Tableau.inputLabel i.val)) ≠
        σ (varOfLabel L (Tableau.inputLabel i.val)) := by
    by_contra h
    push Not at h
    apply hyne
    calc
      y = List.ofFn (fun i : Fin n => τ (varOfLabel L (Tableau.inputLabel i.val))) :=
        hτword.symm
      _ = word := by
        simp only [word, List.ofFn_inj]
        exact funext h
  obtain ⟨i, hdiffi⟩ := hdiff
  have hτne : τ ≠ σ := by
    intro h
    exact hdiffi (congrFun h (varOfLabel L (Tableau.inputLabel i.val)))
  obtain ⟨v, hvτ, hvσ, hfirst⟩ := hσ.2 τ hτeval hτne
  have hnotAfter : ¬VarLT (varOfLabel L (Tableau.inputLabel i.val)) v := by
    intro hlt
    exact hdiffi (hfirst _ hlt)
  have hinputBound : Tableau.inputLabel i.val < 2 ^ L :=
    Tableau.inputLabel_lt (by omega)
  have hlabels : LabelLT (Nat.ofBits v) (Tableau.inputLabel i.val) ∨
      Nat.ofBits v = Tableau.inputLabel i.val := by
    rcases varLT_trichotomous v (varOfLabel L (Tableau.inputLabel i.val)) with hlt | heq | hlt
    · exact Or.inl (by simpa only [VarLT, ofBits_varOfLabel hinputBound] using hlt)
    · exact Or.inr ((congrArg Nat.ofBits heq).trans (ofBits_varOfLabel hinputBound))
    · exact False.elim (hnotAfter hlt)
  have htag : (Nat.ofBits v) % 4 = 1 := by
    rcases hlabels with hlt | heq
    · change LabelLT (Nat.ofBits v) (1 + 4 * i.val) at hlt
      unfold LabelLT at hlt
      omega
    · change Nat.ofBits v = 1 + 4 * i.val at heq
      omega
  let j := (Nat.ofBits v) / 4
  have hvLabel : Nat.ofBits v = Tableau.inputLabel j := by
    dsimp [j, Tableau.inputLabel]
    omega
  have hjle : j ≤ i.val := by
    rcases hlabels with hlt | heq
    · have hlt' : LabelLT (Tableau.inputLabel j) (Tableau.inputLabel i.val) := by
        rw [← hvLabel]
        exact hlt
      have := (labelLT_one_add_four_mul_iff).mp hlt'
      omega
    · have heq' : Tableau.inputLabel j = Tableau.inputLabel i.val :=
        hvLabel.symm.trans heq
      change 1 + 4 * j = 1 + 4 * i.val at heq'
      omega
  have hjn : j < n := by omega
  have hv : v = varOfLabel L (Tableau.inputLabel j) := by
    calc
      v = varOfLabel L (Nat.ofBits v) := (varOfLabel_ofBits v).symm
      _ = varOfLabel L (Tableau.inputLabel j) := by rw [hvLabel]
  have hjτ : τ (varOfLabel L (Tableau.inputLabel j)) = false := by
    rw [← hv]
    exact hvτ
  have hjσ : σ (varOfLabel L (Tableau.inputLabel j)) = true := by
    rw [← hv]
    exact hvσ
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [← hτword, List.getElem?_ofFn, dite_eq_left hjn]
    simpa using hjτ
  · simp only [word, List.getElem?_ofFn, dite_eq_left hjn]
    simpa using hjσ
  · intro l hlj
    have hlt : VarLT (varOfLabel L (Tableau.inputLabel l)) v := by
      rw [hv]
      change LabelLT (Nat.ofBits (varOfLabel L (Tableau.inputLabel l)))
        (Nat.ofBits (varOfLabel L (Tableau.inputLabel j)))
      rw [ofBits_varOfLabel (Tableau.inputLabel_lt (by omega)),
        ofBits_varOfLabel (Tableau.inputLabel_lt (by omega))]
      exact (labelLT_one_add_four_mul_iff).2 hlj
    have heq := hfirst _ hlt
    have hyl : y[l]? = some (τ (varOfLabel L (Tableau.inputLabel l))) := by
      rw [← hτword, List.getElem?_ofFn, dite_eq_left (by omega : l < n)]
    have hwordl : word[l]? = some (σ (varOfLabel L (Tableau.inputLabel l))) := by
      simp only [word, List.getElem?_ofFn, dite_eq_left (by omega : l < n)]
    rw [hyl, hwordl]
    exact congrArg some heq

/-! ### The instance of the reduction -/

/-- The succinct instance of the tableau of `tm` for the prefix `x`, input length `n` and `T`
steps. -/
noncomputable def tableauInstance (tm : MultiTapeTM k Bool State) (x : List Bool) (n T : ℕ) :
    Succinct3CNFInstance :=
  ⟨Tableau.clauseBits k State T, Tableau.labelBits k State T,
    Tableau.Decoder.decoderCode tm (x, n, T)⟩

/-- The largest satisfying assignment of the tableau instance is `true` at the label
of the `j`-th input exactly when the lexicographically largest accepted input has the bit `true`
at position `j`. -/
theorem mem_lexMaxSuccinct3SAT_tableauInstance_iff (tm : MultiTapeTM k Bool State)
    {x : List Bool} {n T : ℕ} (hn : n < 2 * T) (hx : x.length ≤ n) {j : ℕ} (hj : j < n) :
    (tableauInstance tm x n T, Tableau.inputLabel j) ∈ LexMaxSuccinct3SAT ↔
      ∃ y, IsLexMaxWord (acceptedInputs tm x n T) y ∧ y[j]? = some true := by
  classical
  let L := Tableau.labelBits k State T
  have hL : 0 < L := by
    dsimp [L, Tableau.labelBits]
    omega
  have hlabel : Tableau.inputLabel j < 2 ^ L := by
    exact Tableau.inputLabel_lt (by omega)
  obtain ⟨c, hcode, -, hc⟩ := Tableau.Decoder.exists_decoder tm x hn hx
  have hcode' : c.code = (tableauInstance tm x n T).code := by
    simpa [tableauInstance] using hcode
  constructor
  · intro hmem
    change 0 < (tableauInstance tm x n T).labelBits ∧
      Tableau.inputLabel j < 2 ^ (tableauInstance tm x n T).labelBits ∧
      ∃ c' : Circuit signature (tableauInstance tm x n T).clauseBits
          (3 * ((tableauInstance tm x n T).labelBits + 1)),
        c'.code = (tableauInstance tm x n T).code ∧
          ∃ σ, IsLexMaxSat (SuccinctVerifier.toCNF c') σ ∧
            σ (varOfLabel (tableauInstance tm x n T).labelBits (Tableau.inputLabel j)) = true
      at hmem
    obtain ⟨-, -, c', hc', σ, hσ, hbit⟩ := hmem
    have hcEq : c' = c := Circuit.code_injective (hc'.trans hcode'.symm)
    subst c'
    have hword := IsLexMaxSat.isLexMaxWord_ofFn_inputLabel tm hn hx c hc hσ
    change σ (varOfLabel L (Tableau.inputLabel j)) = true at hbit
    refine ⟨List.ofFn fun i : Fin n => σ (varOfLabel L (Tableau.inputLabel i.val)), hword, ?_⟩
    simpa [L, List.getElem?_ofFn, hj] using hbit
  · rintro ⟨y, hy, hybit⟩
    obtain ⟨σ, hσeval, -⟩ :=
      exists_eval_toCNF_of_mem_acceptedInputs tm hn hx c hc hy.1
    obtain ⟨σmax, hσmax⟩ := exists_isLexMaxSat ⟨σ, hσeval⟩
    have hword := IsLexMaxSat.isLexMaxWord_ofFn_inputLabel tm hn hx c hc hσmax
    have hyEq : y = List.ofFn fun i : Fin n =>
        σmax (varOfLabel L (Tableau.inputLabel i.val)) := IsLexMaxWord.eq hy hword
    have hwordbit :
        (List.ofFn fun i : Fin n => σmax (varOfLabel L (Tableau.inputLabel i.val)))[j]? =
          some true := by
      rw [← hyEq]
      exact hybit
    have hbit : σmax (varOfLabel L (Tableau.inputLabel j)) = true := by
      simpa [L, List.getElem?_ofFn, hj] using hwordbit
    refine ⟨hL, hlabel, c, hcode', σmax, hσmax, ?_⟩
    change σmax (varOfLabel L (Tableau.inputLabel j)) = true
    exact hbit

/-- The width of clause indices of the tableau is computable in polynomial time in unary from the
number of steps in binary. -/
theorem computableInPolyTime_clauseBits (k : ℕ) (State : Type) [Fintype State] {α : Type}
    {enc : α ↪ List Bool} {T : α → ℕ} (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun a => Tableau.clauseBits k State (T a)) enc encUnary := by
  have hcol : ComputableInPolyTime (fun a => Tableau.colBits (T a)) enc encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT)
  have htime : ComputableInPolyTime (fun a => Tableau.timeBits (T a)) enc encUnary :=
    ComputableInPolyTime.binary_size.comp hT
  have hp := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.const (Tableau.slotBits k State)) hcol)
    htime
  unfold Tableau.clauseBits
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4) hp

/-- The width of labels of the tableau is computable in polynomial time in unary from the number
of steps in binary. -/
theorem computableInPolyTime_labelBits (k : ℕ) (State : Type) [Fintype State] {α : Type}
    {enc : α ↪ List Bool} {T : α → ℕ} (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun a => Tableau.labelBits k State (T a)) enc encUnary := by
  unfold Tableau.labelBits
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) <|
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (Tableau.slotBits k State))
        (ComputableInPolyTime.binary_size.comp
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT)))
      (ComputableInPolyTime.binary_size.comp hT)

/-- The tableau instance is computable in polynomial time from the instance, for an input length
and a number of steps computable in polynomial time in binary. -/
theorem computableInPolyTime_tableauInstance (tm : MultiTapeTM k Bool State) {α : Type}
    {enc : α ↪ List Bool} {n T : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun a => tableauInstance tm (delimit (enc a)) (n a) (T a)) enc
      encSuccinct3CNF := by
  have hframe : ComputableInPolyTime (fun a => delimit (enc a)) enc encBits := by
    fun_prop
  have hargs : ComputableInPolyTime (fun a => (delimit (enc a), n a, T a)) enc
      (encProd encBits (encProd encNat encNat)) :=
    hframe.prod (hn.prod hT)
  have hcode : ComputableInPolyTime
      (fun a => Tableau.Decoder.decoderCode tm (delimit (enc a), n a, T a)) enc encCode :=
    (computableInPolyTime_decoderCode tm).comp hargs
  unfold tableauInstance
  exact encSuccinct3CNF_mk_polyTime
    (computableInPolyTime_clauseBits k State hT)
    (computableInPolyTime_labelBits k State hT)
    hcode

/-- A fixed polynomial evaluated at a number computable in polynomial time in binary is computable
in polynomial time in binary. -/
theorem computableInPolyTime_eval_binary {α : Type} {enc : α ↪ List Bool} (p : Polynomial ℕ)
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => p.eval (f a)) enc encNat := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using ComputableInPolyTime.binary_add' hp hq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c)
        (ComputableInPolyTime.binary_pow' hf (ComputableInPolyTime.const n))

/-- The bound `c * 2 ^ ((|a| + 1) ^ d)` on the requests of an exponential-time program is
computable in polynomial time in binary. -/
theorem computableInPolyTime_mul_two_pow_length {α : Type} (enc : α ↪ List Bool) (c d : ℕ) :
    ComputableInPolyTime (fun a : α => c * 2 ^ (((enc a).length + 1) ^ d)) enc encNat :=
  ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c)
    (ComputableInPolyTime.binary_two_pow.comp
      ((ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.encoding_length enc))))

/-- The clock `c * 2 ^ (d * |a| ^ e)` is computable in polynomial time in binary. -/
theorem computableInPolyTime_mul_two_pow_polyLength {α : Type} (enc : α ↪ List Bool)
    (c d e : ℕ) :
    ComputableInPolyTime (fun a : α => c * 2 ^ (d * (enc a).length ^ e)) enc encNat := by
  fun_prop

/-- A word accepted by the checker has the length `checkerWidth`. -/
theorem length_eq_checkerWidth_of_checker {α : Type} {program : α → WordQueryComp Unit Bool}
    {W : List Bool × List Bool → Bool} {p : Polynomial ℕ} {Q : α → ℕ} {a : α} {w : List Bool}
    (h : checker program W p Q (a, w) = true) : w.length = checkerWidth p (Q a) := by
  simp only [checker, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

open Classical in
/-- A statement about a single machine. For a problem `L₀` in `EXP^NP` there are
a deterministic machine, an input length `n a`, a number of steps `T a` and a position `pos a`,
all computable in polynomial time in binary, such that the lexicographically largest input of
length `n a` extending `delimit (enc a)` and accepted within `T a` steps exists and has the bit
`decide (a ∈ L₀)` at position `pos a`. -/
theorem exists_checkerMachine {α : Type} {enc : α ↪ List Bool} {L₀ : Set α}
    (hL : L₀ ∈ EXPNP enc) :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
      (chk : MultiTapeTM k Bool State) (n T pos : α → ℕ),
      ComputableInPolyTime n enc encNat ∧ ComputableInPolyTime T enc encNat ∧
      ComputableInPolyTime pos enc encNat ∧
      ∀ a : α, (delimit (enc a)).length ≤ n a ∧ n a < 2 * T a ∧ pos a < n a ∧
        ∃ y, IsLexMaxWord (acceptedInputs chk (delimit (enc a)) (n a) (T a)) y ∧
          y[pos a]? = some (decide (a ∈ L₀)) := by
  classical
  obtain ⟨A, hA, hLA⟩ := mem_EXPNP.mp hL
  obtain ⟨p, W, hW, hWA⟩ := mem_NP.mp hA
  obtain ⟨f, ⟨program, hprogram, hrun⟩, hfL⟩ := mem_EXPWithOracle.mp hLA
  obtain ⟨c, d, e, hQ, hchk⟩ := exists_computableInPolyTime_checker
    hprogram hW p
  obtain ⟨k, State, instF, instD, tm, q, htm⟩ := exists_machine_of_computableInPolyTime hchk
  have hQpoly := computableInPolyTime_mul_two_pow_polyLength enc c d e
  have hlen : ComputableInPolyTime (fun a : α => (enc a).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.encoding_length enc)
  have hwidth : ComputableInPolyTime
      (fun a : α => checkerWidth p (c * 2 ^ (d * (enc a).length ^ e))) enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hQpoly (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_mul' hQpoly (computableInPolyTime_eval_binary p hQpoly))
  have hhead : ComputableInPolyTime (fun a : α => 2 * (enc a).length + 1) enc encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hlen)
      (ComputableInPolyTime.const 1)
  have hn := ComputableInPolyTime.binary_add' hhead hwidth
  have hT := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (computableInPolyTime_eval_binary q (ComputableInPolyTime.binary_add' hlen hwidth)) hn)
    (ComputableInPolyTime.const 1)
  have hpos := ComputableInPolyTime.binary_add' hhead hQpoly
  refine ⟨k, State, instF, instD, tm, _, _, _, hn, hT, hpos, fun a => ?_⟩
  obtain ⟨w, hw, hwb⟩ := exists_isLexMaxWord_checker (f := f) (fun a => hrun a) hWA hQ a
  have hdl := Cslib.Encoding.length_delimit (enc a)
  have hposlt : c * 2 ^ (d * (enc a).length ^ e) <
      checkerWidth p (c * 2 ^ (d * (enc a).length ^ e)) := by
    unfold checkerWidth
    omega
  refine ⟨by omega, by omega, by omega, delimit (enc a) ++ w, ?_, ?_⟩
  · have hset : {y | ∃ w' ∈ {w | checker program W p
          (fun a => c * 2 ^ (d * (enc a).length ^ e)) (a, w) = true},
        y = delimit (enc a) ++ w'} =
        acceptedInputs tm (delimit (enc a))
          (2 * (enc a).length + 1 + checkerWidth p (c * 2 ^ (d * (enc a).length ^ e)))
          (q.eval ((enc a).length + checkerWidth p (c * 2 ^ (d * (enc a).length ^ e))) +
            (2 * (enc a).length + 1 + checkerWidth p (c * 2 ^ (d * (enc a).length ^ e))) +
            1) := by
      ext y
      simp only [Set.mem_ofPred_eq, acceptedInputs]
      constructor
      · rintro ⟨w', hw', rfl⟩
        have hl := length_eq_checkerWidth_of_checker hw'
        refine ⟨by rw [List.length_append, hdl, hl], List.prefix_append _ _, ?_⟩
        rw [htm a w' _ (by rw [hl]; omega), hw']
      · rintro ⟨hylen, ⟨w', rfl⟩, hout⟩
        have hl : w'.length = checkerWidth p (c * 2 ^ (d * (enc a).length ^ e)) := by
          rw [List.length_append, hdl] at hylen
          omega
        refine ⟨w', ?_, rfl⟩
        rw [htm a w' _ (by rw [hl]; omega)] at hout
        exact OutView.one.inj hout
    rw [← hset]
    exact hw.append_left (delimit (enc a))
  · rw [List.getElem?_append_right (by omega)]
    have hidx : 2 * (enc a).length + 1 + c * 2 ^ (d * (enc a).length ^ e) -
        (delimit (enc a)).length = c * 2 ^ (d * (enc a).length ^ e) := by omega
    rw [hidx, hwb]
    congr 1
    by_cases ha : a ∈ L₀
    · simp [ha, (hfL a).mp ha]
    · have : f a = false := by
        rcases hfa : f a with _ | _
        · rfl
        · exact absurd ((hfL a).mpr hfa) ha
      simp [ha, this]

end Cslib.Complexity.MIP
