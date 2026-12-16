/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Computability.Partrec
import CslibFrontier.Foundations.Data.BitString.Primrec

/-!
# Exhaustive search for a finite table

A table is a word whose bits are the values of a function on the words of length at most `b`,
the words being ordered by length and then by binary value. Among the finitely many tables of a
given length, the first one accepted by a computable test is a computable function of the
parameter of the test, and it is accepted whenever some table of that length is accepted.

## Main definitions

* `Cslib.Complexity.MIP.tableIndex`, `Cslib.Complexity.MIP.finiteProof`: reading a table.
* `Cslib.Complexity.MIP.searchTable`: the first accepted table.

## Main results

* `Cslib.Complexity.MIP.computable_finiteProof`, `Cslib.Complexity.MIP.computable_searchTable`:
  reading a table and the search are computable.
* `Cslib.Complexity.MIP.searchTable_spec`: the search succeeds when some table is accepted.
* `Cslib.Complexity.MIP.primrec_eval`: a polynomial with natural coefficients is primitive
  recursive.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

/-- The position of a word in the list of all words ordered by length and then by binary value:
the `2 ^ ℓ - 1` words shorter than `ℓ` come first. -/
def tableIndex (w : List Bool) : ℕ :=
  2 ^ w.length - 1 + BitString.binaryValue w

/-- The function on words read from the table `T`: on a word of length at most `b`, the bit of
`T` at the position of the word (`false` beyond the end of `T`); `false` on longer words. -/
def finiteProof (b : ℕ) (T w : List Bool) : Bool :=
  decide (w.length ≤ b) && T.getD (tableIndex w) false

/-- The first word of length `2 ^ (bound u + 1) - 1`, in the order of `BitString.enumList`, that
is accepted by `test` together with `u`; the empty word if there is none. -/
def searchTable (test : List Bool × List Bool → Bool) (bound : List Bool → ℕ) (u : List Bool) :
    List Bool :=
  ((BitString.enumList (2 ^ (bound u + 1) - 1)).find? fun T => test (u, T)).getD []

/-- Reading a table is computable, uniformly in the bound, the table and the word. -/
theorem computable_finiteProof {α : Type} [Primcodable α] {b : α → ℕ} {T w : α → List Bool}
    (hb : Computable b) (hT : Computable T) (hw : Computable w) :
    Computable fun a => finiteProof (b a) (T a) (w a) := by
  have hbool : Primrec fun bit : Bool => bit.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun bit => by
      cases bit <;> rfl
  have hstep : Primrec₂ fun (_ : List Bool) (accb : ℕ × Bool) =>
      2 * accb.1 + accb.2.toNat :=
    Primrec₂.mk <| Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
      (hbool.comp (Primrec.snd.comp Primrec.snd))
  have hbinary : Primrec BitString.binaryValue :=
    (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep).of_eq fun _ => rfl
  have hpow : Primrec fun word : List Bool => 2 ^ word.length :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.list_length
  have hindex : Primrec fun word : List Bool => tableIndex word := by
    change Primrec fun word : List Bool => 2 ^ word.length - 1 + BitString.binaryValue word
    exact Primrec.nat_add.comp
      (Primrec.nat_sub.comp hpow (Primrec.const 1)) hbinary
  have hlength : Primrec fun p : (ℕ × List Bool) × List Bool =>
      decide (p.2.length ≤ p.1.1) :=
    Primrec.nat_le.decide.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)
  have hread : Primrec fun p : (ℕ × List Bool) × List Bool =>
      p.1.2.getD (tableIndex p.2) false :=
    (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) (hindex.comp Primrec.snd)
  have hcore : Primrec fun p : (ℕ × List Bool) × List Bool =>
      finiteProof p.1.1 p.1.2 p.2 := by
    apply (Primrec.and.comp hlength hread).of_eq
    intro p
    rfl
  exact hcore.to_comp.comp ((hb.pair hT).pair hw)

/-- The search for a table is computable when the test and the bound are computable. -/
theorem computable_searchTable {test : List Bool × List Bool → Bool} {bound : List Bool → ℕ}
    (ht : Computable test) (hb : Computable bound) : Computable (searchTable test bound) := by
  let tableCount : List Bool → ℕ := fun u => 2 ^ (bound u + 1) - 1
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hcount : Computable tableCount := by
    dsimp [tableCount]
    have hexp : Computable fun u : List Bool => bound u + 1 :=
      Computable.succ.comp hb
    exact (Primrec.nat_sub.to_comp : Computable₂ fun a b : ℕ => a - b).comp
      (hpow.comp (Computable.const 2) hexp) (Computable.const 1)
  have henum : Computable fun u : List Bool => BitString.enumList (tableCount u) :=
    BitString.primrec_enumList.to_comp.comp hcount
  let State := List (List Bool) × Option (List Bool)
  let Q := List Bool × (ℕ × State)
  let step : List Bool → ℕ × State → State := fun u q =>
    (q.2.1.tail, match q.2.2 with
      | none => (q.2.1.head?).bind fun T => cond (test (u, T)) (some T) none
      | some T => some T)
  have hrem : Computable fun q : Q => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hacc : Computable fun q : Q => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have htail : Computable fun q : Q => q.2.2.1.tail :=
    (Primrec.list_tail.to_comp).comp hrem
  have hhead : Computable fun q : Q => q.2.2.1.head? :=
    (Primrec.list_head?.to_comp).comp hrem
  have hbranch : Computable fun q : Q × List Bool =>
      cond (test (q.1.1, q.2)) (some q.2) none := by
    have htest : Computable fun q : Q × List Bool => test (q.1.1, q.2) :=
      ht.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
    exact Computable.cond htest (Computable.option_some.comp Computable.snd)
      (Computable.const none)
  have hcandidate : Computable fun q : Q =>
      (q.2.2.1.head?).bind fun T => cond (test (q.1, T)) (some T) none := by
    exact Computable.option_bind hhead hbranch.to₂
  have hkeep : Computable₂ fun _ : Q => fun T : List Bool => some T := by
    exact (Computable.option_some.comp Computable.snd).to₂
  have hnewAcc := Computable.option_casesOn hacc hcandidate hkeep
  have hstepRaw := Computable.pair htail hnewAcc
  have hstep : Computable₂ step := by
    apply Computable₂.mk
    exact hstepRaw.of_eq fun p => by
      rcases p with ⟨u, ⟨i, ⟨xs, acc⟩⟩⟩
      cases acc <;> rfl
  let run (u : List Bool) : State :=
    Nat.rec (BitString.enumList (tableCount u), none)
      (fun i s => step u (i, s)) (BitString.enumList (tableCount u)).length
  have hrun : Computable run := by
    dsimp [run]
    exact Computable.nat_rec (Computable.list_length.comp henum)
      (Computable.pair henum (Computable.const (none : Option (List Bool)))) hstep
  have hout : Computable fun u : List Bool => (run u).2.getD [] :=
    Computable.option_getD (Computable.snd.comp hrun) (Computable.const [])
  apply Computable.of_eq hout
  intro u
  let xs := BitString.enumList (tableCount u)
  let accepts : List Bool → Bool := fun T => test (u, T)
  have hfindAppend (l : List (List Bool)) (T : List Bool) :
      (l ++ [T]).find? accepts = Option.casesOn (l.find? accepts)
        (cond (accepts T) (some T) none) some := by
    induction l with
    | nil => simp
    | cons a l ih =>
        by_cases ha : accepts a <;> simp [ha, ih]
  have hscan (n : ℕ) :
      Nat.rec (xs, none) (fun i s => step u (i, s)) n =
        (xs.drop n, (xs.take n).find? accepts) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change step u (n, Nat.rec (xs, none) (fun i s => step u (i, s)) n) = _
        rw [ih]
        cases hdrop : xs.drop n with
        | nil =>
            have htake : xs.take n = xs := by
              rw [← List.take_append_drop n xs, hdrop]
              simp
            have hlen : xs.length ≤ n := by
              have hlen := congrArg List.length hdrop
              simp only [List.length_drop, List.length_nil] at hlen
              omega
            have htake' : xs.take (n + 1) = xs :=
              List.take_of_length_le (by omega)
            have hdrop' : xs.drop (n + 1) = [] := by
              rw [← List.drop_drop, hdrop]
              simp
            simp only [cond_eq_ite, htake, List.tail_nil, List.head?_nil, Option.bind_none, hdrop',
              htake', step]
            cases xs.find? accepts <;> rfl
        | cons T ts =>
            have hn : n < xs.length := by
              have hlen := congrArg List.length hdrop
              simp only [List.length_drop, List.length_cons] at hlen
              omega
            have hget : xs[n] = T := by
              have hcons := List.drop_eq_getElem_cons hn
              rw [hdrop] at hcons
              exact (List.cons.inj hcons).1.symm
            have htake : xs.take (n + 1) = xs.take n ++ [T] := by
              calc
                xs.take (n + 1) = xs.take n ++ [xs[n]] :=
                  (List.take_concat_get' xs n hn).symm
                _ = xs.take n ++ [T] := by rw [hget]
            have hdrop' : xs.drop (n + 1) = ts := by
              have hcons := List.drop_eq_getElem_cons hn
              rw [hdrop] at hcons
              exact (List.cons.inj hcons).2.symm
            simp only [cond_eq_ite, List.tail_cons, List.head?_cons, Option.bind_some, hdrop',
              htake, hfindAppend, step, accepts]
            cases (xs.take n).find? accepts <;> rfl
  have hscanResult := hscan xs.length
  change (run u).2.getD [] = ((xs.find? accepts).getD [])
  dsimp [run, tableCount] at hscanResult ⊢
  rw [hscanResult]
  simp

/-- If some table of length `2 ^ (bound u + 1) - 1` is accepted together with `u`, then the table
found by the search is accepted together with `u`. -/
theorem searchTable_spec (test : List Bool × List Bool → Bool) (bound : List Bool → ℕ)
    (u : List Bool) (h : ∃ T : List Bool, T.length = 2 ^ (bound u + 1) - 1 ∧ test (u, T) = true) :
    test (u, searchTable test bound u) = true := by
  obtain ⟨T, hlen, htest⟩ := h
  let xs := BitString.enumList (2 ^ (bound u + 1) - 1)
  let accepts : List Bool → Bool := fun T => test (u, T)
  have hmem : T ∈ xs := by
    simpa [xs] using (BitString.mem_enumList.mpr hlen)
  have hsome : (xs.find? accepts).isSome := by
    exact List.find?_isSome.mpr ⟨T, hmem, htest⟩
  cases hfind : xs.find? accepts with
  | none => simp [hfind] at hsome
  | some T' =>
    have haccepted : accepts T' := by
      exact List.find?_some (p := accepts) hfind
    simpa [searchTable, xs, accepts, hfind] using haccepted

/-- A polynomial with natural coefficients is a primitive recursive function. -/
theorem primrec_eval (q : Polynomial ℕ) : Primrec fun n => q.eval n := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      have hsum : Primrec fun n : ℕ => p.eval n + r.eval n :=
        Primrec.nat_add.comp hp hr
      exact hsum.of_eq fun n => by rw [Polynomial.eval_add]
  | monomial d a =>
      have hpow : Primrec fun n : ℕ => n ^ d :=
        (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.id (Primrec.const d)
      have hmul : Primrec fun n : ℕ => a * n ^ d :=
        Primrec.nat_mul.comp (Primrec.const a) hpow
      exact hmul.of_eq fun n => by simp

end Cslib.Complexity.MIP
