/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.List.WordsLe
public import KolmogorovFrontier.RandomStringsOracle.Classes.EXPNP
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import KolmogorovFrontier.RandomStringsOracle.Succinct.AnswerReplay
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# The checker of an `EXP^NP` computation and Krentel's lemma

An exponential-time computation with an `NP` oracle is checked by a deterministic procedure that
reads a word consisting of a list of oracle answers, an output bit and a list of witnesses: it
runs the computation taking the answers from the list, compares the output, and verifies a
witness for every positive answer that was used. The lexicographically largest accepted word
carries the true answers and the true output (Krentel's argument).

## Main definitions

* `Cslib.Complexity.IsLexMaxWord`: the lexicographically largest word of a set.
* `Cslib.Complexity.runWithAnswers`: the answer-guided run of a word-query program.
* `Cslib.Complexity.checker`: the condition checked.
* `Cslib.Complexity.checkWitnesses`: the checker on the output and the requests of the run.

## Main results

* `Cslib.Complexity.exists_computableInPolyTime_runWithAnswers`: the answer-guided run is
  computable in time polynomial in the length of a word of answers that is longer than the clock.
* `Cslib.Complexity.exists_computableInPolyTime_checker`: the checker is computable in time
  polynomial in the length of the checked word.
* `Cslib.Complexity.exists_isLexMaxWord_checker`: Krentel's lemma.
-/

@[expose] public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

/-! ### The largest word of a set -/

/-- `y` is the lexicographically largest word of `S`: it belongs to `S`, and every other word of
`S` has `false` where `y` has `true` at the first position where the two words differ. -/
def IsLexMaxWord (S : Set (List Bool)) (y : List Bool) : Prop :=
  y ∈ S ∧ ∀ y' ∈ S, y' ≠ y →
    ∃ i : ℕ, y'[i]? = some false ∧ y[i]? = some true ∧ ∀ j < i, y'[j]? = y[j]?

/-- The lexicographically largest word of a set is unique. -/
theorem IsLexMaxWord.eq {S : Set (List Bool)} {y y' : List Bool} (h : IsLexMaxWord S y)
    (h' : IsLexMaxWord S y') : y = y' := by
  by_contra hne
  obtain ⟨i, hiFalse, hiTrue, hiPrefix⟩ := h.2 y' h'.1 (Ne.symm hne)
  obtain ⟨j, hjFalse, hjTrue, hjPrefix⟩ := h'.2 y h.1 hne
  rcases lt_trichotomy i j with hij | hij | hji
  · have hEq := hjPrefix i hij
    rw [hiTrue, hiFalse] at hEq
    cases hEq
  · subst j
    rw [hjFalse] at hiTrue
    cases hiTrue
  · have hEq := hiPrefix j hji
    rw [hjTrue, hjFalse] at hEq
    cases hEq

/-- A strict lexicographic comparison between equal-length Boolean words has a first differing
position where the smaller word has `false` and the larger word has `true`. -/
private theorem exists_isLexMaxWord_firstDiff_of_lt {x y : List Bool} (hxy : x < y)
    (hlen : x.length = y.length) :
    ∃ i : ℕ, x[i]? = some false ∧ y[i]? = some true ∧ ∀ j < i, x[j]? = y[j]? := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp at hxy
    | cons b y => simp at hlen
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      change List.Lex (· < ·) (a :: xs) (b :: ys) at hxy
      cases a <;> cases b
      · have htail : List.Lex (· < ·) xs ys := by
          cases hxy with
          | rel h => cases h
          | cons h => exact h
        obtain ⟨i, hiF, hiT, hpre⟩ := ih htail (by simpa using hlen)
        refine ⟨i + 1, ?_, ?_, ?_⟩
        · simpa using hiF
        · simpa using hiT
        · intro j hj
          cases j with
          | zero => simp
          | succ j =>
            have hj' : j < i := Nat.lt_of_succ_lt_succ hj
            simpa using hpre j hj'
      · refine ⟨0, ?_, ?_, ?_⟩ <;> simp
      · cases hxy with
        | rel h => cases h
      · have htail : List.Lex (· < ·) xs ys := by
          cases hxy with
          | rel h => cases h
          | cons h => exact h
        obtain ⟨i, hiF, hiT, hpre⟩ := ih htail (by simpa using hlen)
        refine ⟨i + 1, ?_, ?_, ?_⟩
        · simpa using hiF
        · simpa using hiT
        · intro j hj
          cases j with
          | zero => simp
          | succ j =>
            have hj' : j < i := Nat.lt_of_succ_lt_succ hj
            simpa using hpre j hj'

/-- A nonempty set of words of one length has a lexicographically largest word. -/
theorem exists_isLexMaxWord {S : Set (List Bool)} {n : ℕ} (hS : S.Nonempty)
    (hlen : ∀ y ∈ S, y.length = n) : ∃ y, IsLexMaxWord S y := by
  classical
  let fs : Finset (List Bool) := (List.wordsLe Bool n).filter fun y => y ∈ S
  have hnon : fs.Nonempty := by
    rcases hS with ⟨y, hy⟩
    exact ⟨y, Finset.mem_filter.mpr
      ⟨List.mem_wordsLe.mpr (hlen y hy).le, hy⟩⟩
  let y : List Bool := fs.max' hnon
  have hyS : y ∈ S := by
    have hmem : y ∈ fs := Finset.max'_mem fs hnon
    exact (Finset.mem_filter.mp hmem).2
  refine ⟨y, hyS, ?_⟩
  intro y' hy' hne
  have hyle : y' ≤ y := Finset.le_max' fs y' (Finset.mem_filter.mpr
    ⟨List.mem_wordsLe.mpr (hlen y' hy').le, hy'⟩)
  have hlt : y' < y := lt_of_le_of_ne hyle hne
  exact exists_isLexMaxWord_firstDiff_of_lt hlt ((hlen y' hy').trans (hlen y hyS).symm)

/-- A common prefix does not change the largest word. -/
theorem IsLexMaxWord.append_left {S : Set (List Bool)} {w : List Bool} (h : IsLexMaxWord S w)
    (x : List Bool) : IsLexMaxWord {y | ∃ w' ∈ S, y = x ++ w'} (x ++ w) := by
  refine ⟨⟨w, h.1, rfl⟩, ?_⟩
  intro y' hy' hne
  obtain ⟨w', hw', rfl⟩ := hy'
  have hne' : w' ≠ w := by
    intro heq
    apply hne
    simp [heq]
  obtain ⟨i, hfalse, htrue, hprefix⟩ := h.2 w' hw' hne'
  refine ⟨x.length + i, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hfalse
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact htrue
  · intro j hj
    by_cases hjx : j < x.length
    · rw [List.getElem?_append_left hjx, List.getElem?_append_left hjx]
    · have hxj : x.length ≤ j := Nat.le_of_not_gt hjx
      have hji : j - x.length < i := by omega
      rw [List.getElem?_append_right hxj, List.getElem?_append_right hxj]
      exact hprefix (j - x.length) hji

/-! ### The answer-guided run -/

/-- The handler of the answer-guided run. The state consists of the answers not yet
used and of the requests made so far; a request is answered by the next answer (`false` when none
is left) and recorded. The same request made twice may receive two different answers. -/
def answerHandler (q : Unit × List Bool) : StateM (List Bool × List (List Bool)) (List Bool) :=
  fun s => ([s.1.headD false], (s.1.tail, s.2 ++ [q.2]))

/-- The answer-guided run of a word-query program: the `i`-th request is answered by
the `i`-th bit of `ans`. Returns the output and the list of the requests in the order in which
they were made. -/
def runWithAnswers {β : Type} (program : WordQueryComp Unit β) (ans : List Bool) :
    β × List (List Bool) :=
  let (out, _, requests) := Id.run ((OracleComp.interpret answerHandler program).run (ans, []))
  (out, requests)

private theorem runWithAnswers_interpret_query_bind {β : Type}
    (q : Unit × List Bool) (cont : List Bool → WordQueryComp Unit β) (ans : List Bool)
    (prior : List (List Bool)) :
    (OracleComp.interpret answerHandler (PFunctor.FreeM.bind (OracleComp.query q) cont)).run
        (ans, prior) =
      (OracleComp.interpret answerHandler (cont [ans.headD false])).run
        (ans.tail, prior ++ [q.2]) := by
  rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, StateT.run_bind,
    OracleComp.interpret_query]
  rfl

private theorem runWithAnswers_state_prefix {β : Type} (program : WordQueryComp Unit β)
    (ans : List Bool) (prior : List (List Bool)) :
    let r := (OracleComp.interpret answerHandler program).run (ans, prior)
    (r.1, r.2.2) =
      ((runWithAnswers program ans).1, prior ++ (runWithAnswers program ans).2) := by
  induction program using OracleComp.induction generalizing ans prior with
  | pure b =>
    simp only [runWithAnswers, OracleComp.interpret_pure, StateT.run_pure, Id.run]
    change (b, prior) = (b, prior ++ [])
    simp
  | query_bind q cont ih =>
    have hstep (pre : List (List Bool)) :
        (OracleComp.interpret answerHandler (PFunctor.FreeM.bind (OracleComp.query q) cont)).run
            (ans, pre) =
          (OracleComp.interpret answerHandler (cont [ans.headD false])).run
            (ans.tail, pre ++ [q.2]) := by
      exact runWithAnswers_interpret_query_bind q cont ans pre
    simp only [runWithAnswers, Id.run]
    rw [hstep prior, hstep []]
    simp only [List.nil_append]
    have hpre := ih [ans.headD false] ans.tail (prior ++ [q.2])
    have hq := ih [ans.headD false] ans.tail [q.2]
    let r := runWithAnswers (cont [ans.headD false]) ans.tail
    calc
      _ = (r.1, (prior ++ [q.2]) ++ r.2) := by simpa only [r] using hpre
      _ = (r.1, prior ++ ([q.2] ++ r.2)) := by
        simp only [List.append_assoc]
      _ = _ := by
        have hqOut :
            ((OracleComp.interpret answerHandler (cont [ans.headD false])).run
              (ans.tail, [q.2])).1 = r.1 := by
          simpa only [Prod.fst, r] using congrArg Prod.fst hq
        have hqQueries :
            ((OracleComp.interpret answerHandler (cont [ans.headD false])).run
              (ans.tail, [q.2])).2.2 = [q.2] ++ r.2 := by
          simpa only [Prod.snd, r] using congrArg Prod.snd hq
        simp only [hqOut, hqQueries]

/-- The answer-guided run of a program that starts with a request answers it by the first answer,
records it and continues with the remaining answers. -/
private theorem runWithAnswers_query_bind {β : Type}
    (q : Unit × List Bool) (cont : List Bool → WordQueryComp Unit β) (ans : List Bool) :
    runWithAnswers (PFunctor.FreeM.bind (OracleComp.query q) cont) ans =
      let r := runWithAnswers (cont [ans.headD false]) ans.tail
      (r.1, q.2 :: r.2) := by
  change
    let r := Id.run ((OracleComp.interpret answerHandler
      (PFunctor.FreeM.bind (OracleComp.query q) cont)).run (ans, []))
    (r.1, r.2.2) = _
  rw [runWithAnswers_interpret_query_bind q cont ans []]
  simpa only [Id.run, List.nil_append, List.singleton_append] using
    runWithAnswers_state_prefix (cont [ans.headD false]) ans.tail [q.2]

/-- The answer-guided run depends only on the answers that are used. -/
theorem runWithAnswers_congr {β : Type} (program : WordQueryComp Unit β) {ans ans' : List Bool}
    (h : ∀ i < (runWithAnswers program ans).2.length, ans.getD i false = ans'.getD i false) :
    runWithAnswers program ans' = runWithAnswers program ans := by
  induction program using OracleComp.induction generalizing ans ans' with
  | pure b => rfl
  | query_bind q cont ih =>
    rw [runWithAnswers_query_bind q cont ans',
      runWithAnswers_query_bind q cont ans]
    have hhead : ans.headD false = ans'.headD false := by
      have hzero : ans.getD 0 false = ans'.getD 0 false := h 0 (by
        rw [runWithAnswers_query_bind q cont ans]
        simp)
      cases ans <;> cases ans' <;>
        first | (simp; done) | simpa [List.getD, List.headD] using hzero
    have htail : ∀ i < (runWithAnswers (cont [ans.headD false]) ans.tail).2.length,
        ans.tail.getD i false = ans'.tail.getD i false := by
      intro i hi
      have hlt : i + 1 <
          (runWithAnswers (PFunctor.FreeM.bind (OracleComp.query q) cont) ans).2.length := by
        rw [runWithAnswers_query_bind q cont ans]
        simpa only [Prod.snd, List.length_cons] using Nat.succ_lt_succ hi
      have hidx := h (i + 1) hlt
      cases ans <;> cases ans' <;>
        first | (simp; done) | simpa [List.getD] using hidx
    have ht := ih [ans.headD false] htail
    rw [← hhead, ht]

/-- The first `i + 1` requests of the answer-guided run depend only on the first `i` answers. -/
theorem take_runWithAnswers_congr {β : Type} (program : WordQueryComp Unit β)
    {ans ans' : List Bool} {i : ℕ} (h : ∀ j < i, ans.getD j false = ans'.getD j false) :
    (runWithAnswers program ans').2.take (i + 1) = (runWithAnswers program ans).2.take (i + 1) := by
  induction program using OracleComp.induction generalizing ans ans' i with
  | pure b => simp [runWithAnswers]
  | query_bind q cont ih =>
    rw [runWithAnswers_query_bind q cont ans',
      runWithAnswers_query_bind q cont ans]
    cases i with
    | zero => simp
    | succ i =>
      have hHead : ans.headD false = ans'.headD false := by
        simpa only [List.headD_eq_getD] using h 0 (by omega)
      have hTail : ∀ j < i, ans.tail.getD j false = ans'.tail.getD j false := by
        intro j hj
        have h' := h (j + 1) (by omega)
        cases ans <;> cases ans' <;>
          first | (simp; done) | simpa [List.getD_cons_succ] using h'
      have hRun := ih [ans.headD false] (ans := ans.tail) (ans' := ans'.tail) (i := i) hTail
      rw [← hHead]
      simp only [List.take_succ_cons]
      exact congrArg (List.cons q.2) hRun

/-- Starting with an existing request log leaves the output and answer consumption unchanged and
appends the new requests to that log. -/
private theorem run_interpret_answerHandler_append_prior {β : Type}
    (program : WordQueryComp Unit β) (ans : List Bool) (pre : List (List Bool)) :
    Id.run ((OracleComp.interpret answerHandler program).run (ans, pre)) =
      let r := Id.run ((OracleComp.interpret answerHandler program).run (ans, []))
      (r.1, (r.2.1, pre ++ r.2.2)) := by
  induction program using OracleComp.induction generalizing ans pre with
  | pure b => simp only [OracleComp.interpret_pure, StateT.run_pure, Id.run_pure,
      List.append_nil]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_query, StateT.run_bind, Id.run_bind]
    have hhandler : (StateT.run (answerHandler q) (ans, pre)).run =
        ([ans.headD false], (ans.tail, pre ++ [q.2])) := rfl
    have hhandler0 : (StateT.run (answerHandler q) (ans, [])).run =
        ([ans.headD false], (ans.tail, [q.2])) := rfl
    rw [hhandler, hhandler0]
    rw [ih [ans.headD false] ans.tail (pre ++ [q.2]),
      ih [ans.headD false] ans.tail [q.2]]
    simp only [List.append_assoc]

open Classical in
/-- If every answer that is used is the true answer of the oracle language `B` to the request it
answers, then the answer-guided run outputs what the run with oracle `B` outputs. -/
theorem runWithAnswers_fst_of_forall {β : Type} (B : Set (List Bool))
    (program : WordQueryComp Unit β) {ans : List Bool}
    (h : ∀ i < (runWithAnswers program ans).2.length,
      ans.getD i false = decide ((runWithAnswers program ans).2.getD i [] ∈ B)) :
    (runWithAnswers program ans).1 =
      Id.run (OracleComp.interpret (m := Id) (languageOracle B) program) := by
  classical
  induction program using OracleComp.induction generalizing ans with
  | pure b => simp [runWithAnswers]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at h ⊢
    let r := runWithAnswers (cont [ans.headD false]) ans.tail
    have hdecomp : runWithAnswers (OracleComp.query q >>= cont) ans =
        (r.1, q.2 :: r.2) := by
      have hp := run_interpret_answerHandler_append_prior
        (cont [ans.headD false]) ans.tail [q.2]
      have hp' := congrArg (fun s : β × (List Bool × List (List Bool)) => (s.1, s.2.2)) hp
      have hhandler : (StateT.run (answerHandler q) (ans, [])).run =
          ([ans.headD false], (ans.tail, [q.2])) := rfl
      simpa [r, runWithAnswers, PFunctor.FreeM.bind_eq_bind,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        Id.run_bind, Id.run_pure, hhandler] using hp'
    have hfirst : ans.headD false = decide (q.2 ∈ B) := by
      have h0len : 0 < (runWithAnswers (OracleComp.query q >>= cont) ans).2.length := by
        rw [hdecomp]
        simp
      have h0 := h 0 h0len
      cases ans <;> simpa [hdecomp] using h0
    have htail : ∀ i < r.2.length,
        ans.tail.getD i false = decide (r.2.getD i [] ∈ B) := by
      intro i hi
      have hi' : i + 1 < (runWithAnswers (OracleComp.query q >>= cont) ans).2.length := by
        rw [hdecomp]
        simp only [List.length_cons]
        omega
      have hsucc := h (i + 1) hi'
      cases ans with
      | nil => simpa [hdecomp] using hsucc
      | cons a ans => simpa only [hdecomp, List.getD_cons_succ, List.tail_cons] using hsucc
    have hcont := ih [ans.headD false] htail
    rw [hdecomp]
    change r.1 = Id.run (OracleComp.interpret (m := Id) (languageOracle B)
      (OracleComp.query q >>= cont))
    calc
      r.1 = Id.run (OracleComp.interpret (m := Id) (languageOracle B)
          (cont [ans.headD false])) := hcont
      _ = Id.run (OracleComp.interpret (m := Id) (languageOracle B)
          (cont (languageOracle B q))) := by
        rw [languageOracle_apply, ← hfirst]
      _ = Id.run (OracleComp.interpret (m := Id) (languageOracle B)
          (OracleComp.query q >>= cont)) := by
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, languageOracle_apply]
        rfl

open Classical in
/-- Every list of answers can be continued by the true answers of the oracle language `B`. -/
theorem exists_prefix_forall_runWithAnswers {β : Type} (B : Set (List Bool))
    (program : WordQueryComp Unit β) (pre : List Bool) :
    ∃ ans : List Bool, pre <+: ans ∧
      ∀ i, pre.length ≤ i → i < (runWithAnswers program ans).2.length →
        ans.getD i false = decide ((runWithAnswers program ans).2.getD i [] ∈ B) := by
  induction program using OracleComp.induction generalizing pre with
  | pure b =>
    refine ⟨pre, List.prefix_refl _, ?_⟩
    intro i hi hlen
    simp [runWithAnswers] at hlen
  | query_bind q cont ih =>
    cases pre with
    | cons a pre =>
      obtain ⟨ans, hpre, hvalid⟩ := ih [a] pre
      refine ⟨a :: ans, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, ?_⟩
      intro i hi hlen
      cases i with
      | zero =>
        simp only [List.length_cons] at hi
        omega
      | succ j =>
        have hj : pre.length ≤ j := by
          simp only [List.length_cons] at hi
          omega
        have hjlen : j < (runWithAnswers (cont [a]) ans).2.length := by
          have hlen' : j + 1 < (runWithAnswers (cont [a]) ans).2.length + 1 := by
            rw [runWithAnswers_query_bind] at hlen
            simpa only [List.length_cons, List.headD_cons, List.tail_cons] using hlen
          omega
        have h := hvalid j hj hjlen
        rw [runWithAnswers_query_bind]
        simpa only [List.getD_cons_succ, List.headD_cons, List.tail_cons] using h
    | nil =>
      let bit := decide (q.2 ∈ B)
      obtain ⟨ans, hpre, hvalid⟩ := ih [bit] []
      refine ⟨bit :: ans, List.nil_prefix, ?_⟩
      intro i hi hlen
      cases i with
      | zero =>
        rw [runWithAnswers_query_bind]
        simp [bit]
      | succ j =>
        have hjlen : j < (runWithAnswers (cont [bit]) ans).2.length := by
          have hlen' : j + 1 < (runWithAnswers (cont [bit]) ans).2.length + 1 := by
            rw [runWithAnswers_query_bind] at hlen
            simpa only [List.length_cons, List.headD_cons, List.tail_cons] using hlen
          omega
        have h := hvalid j (Nat.zero_le _) hjlen
        rw [runWithAnswers_query_bind]
        simpa only [List.getD_cons_succ, List.headD_cons, List.tail_cons] using h

/-- A bound on the number of requests on every path bounds the number of requests of the
answer-guided run. -/
theorem length_runWithAnswers_le {β : Type} {program : WordQueryComp Unit β} {Q : ℕ}
    (h : ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query program) Q)
    (ans : List Bool) : (runWithAnswers program ans).2.length ≤ Q := by
  revert h
  induction program using OracleComp.induction generalizing Q ans with
  | pure b =>
      intro h
      simp [runWithAnswers]
  | query_bind q cont ih =>
      intro h
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
        (OracleComp.interpret ProbOracleComp.query
          (OracleComp.query (spec := fun _ : Unit × List Bool => List Bool) q >>= cont)) Q at h
      rw [OracleComp.interpret_bind, OracleComp.interpret_query] at h
      have hstep := OracleComp.IsCostBounded.liftBind_iff.mp h
      have hq : 1 ≤ Q := by simpa [Sum.elim] using hstep.1
      have hcont := hstep.2 [ans.headD false]
      have hcont' : ProbOracleComp.IsQueryBounded
          (OracleComp.interpret ProbOracleComp.query (cont [ans.headD false])) (Q - 1) := by
        simpa [ProbOracleComp.IsQueryBounded, Sum.elim] using hcont
      have hrec := ih [ans.headD false] ans.tail hcont'
      rw [runWithAnswers_query_bind]
      simp only [List.length_cons]
      omega

/-- A bound on the length of the requests on every path bounds the requests of the answer-guided
run. -/
theorem length_le_of_mem_runWithAnswers {β : Type} {program : WordQueryComp Unit β} {Q : ℕ}
    (h : ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q)
      (OracleComp.interpret ProbOracleComp.query program))
    (ans : List Bool) : ∀ q ∈ (runWithAnswers program ans).2, q.length ≤ Q := by
  have hraw : OracleComp.QueriesSatisfy (fun request : Unit × List Bool => request.2.length ≤ Q)
      program := by
    revert h
    induction program using OracleComp.induction with
    | pure b =>
      intro h
      exact OracleComp.QueriesSatisfy.pure b
    | query_bind q cont ih =>
      intro h
      have hstep : OracleComp.QueriesSatisfy
          (Sum.elim (fun _ : ℕ => True)
            (fun request : Unit × List Bool => request.2.length ≤ Q))
          (OracleComp.query (Sum.inr q) >>= fun response =>
            OracleComp.interpret ProbOracleComp.query (cont response)) := by
        simpa only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
          OracleComp.interpret_query, ProbOracleComp.QueriesSatisfy,
          ProbOracleComp.query] using h
      obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hstep
      apply OracleComp.QueriesSatisfy.liftBind_iff.mpr
      constructor
      · simpa only [Sum.elim_inr] using hq
      · intro response
        have hcont' : ProbOracleComp.QueriesSatisfy
            (fun request : Unit × List Bool => request.2.length ≤ Q)
            (OracleComp.interpret ProbOracleComp.query (cont response)) := by
          simpa only [ProbOracleComp.QueriesSatisfy, PFunctor.FreeM.pure_bind] using
            hcont response
        exact ih response hcont'
  clear h
  revert hraw ans
  induction program using OracleComp.induction with
  | pure b =>
    intro ans hraw q hq
    simp [runWithAnswers] at hq
  | query_bind request cont ih =>
    intro ans hraw q' hq'
    obtain ⟨hrequest, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hraw
    rw [runWithAnswers_query_bind] at hq'
    rcases List.mem_cons.mp hq' with heq | hq'
    · cases heq
      exact hrequest
    · exact ih [ans.headD false] ans.tail (hcont [ans.headD false]) q' hq'

/-! ### The checker -/

/-- The length of the words read by the checker with bound `Q`: `Q` answers, the output bit, and
`Q` witness blocks of `p Q` bits. -/
noncomputable def checkerWidth (p : Polynomial ℕ) (Q : ℕ) : ℕ :=
  Q + 1 + Q * p.eval Q

/-- The condition checked. The word `z.2` is read as `Q` answers, an output bit and
`Q` witness blocks of `p Q` bits, where `Q = Q z.1`. It is accepted if it has the right length,
the answer-guided run of `program z.1` on the answers outputs the output bit, and for every
request that was made and whose answer is `true` the verifier `W` accepts the request together
with the prefix of its witness block whose length is `p` of the length of the request. Answers
and blocks of requests that were not made, and the rest of each block, are not constrained. -/
noncomputable def checker {α : Type} (program : α → WordQueryComp Unit Bool)
    (W : List Bool × List Bool → Bool) (p : Polynomial ℕ) (Q : α → ℕ) (z : α × List Bool) :
    Bool :=
  let r := runWithAnswers (program z.1) (z.2.take (Q z.1))
  decide (z.2.length = checkerWidth p (Q z.1)) && (r.1 == z.2.getD (Q z.1) false) &&
    (List.range r.2.length).all fun i =>
      !(z.2.getD i false) ||
        W (r.2.getD i [],
          (z.2.drop (Q z.1 + 1 + i * p.eval (Q z.1))).take (p.eval (r.2.getD i []).length))

/-! ### The checker in polynomial time -/

/-- The clock `min |w| (c * 2 ^ ((|enc a| + 1) ^ d))`, in unary, is computable in polynomial time
from `(a, w)`. -/
theorem computableInPolyTime_min_length_expClock {α : Type} (enc : α ↪ List Bool) (c d : ℕ) :
    ComputableInPolyTime
      (fun z : α × List Bool => min z.2.length (c * 2 ^ (((enc z.1).length + 1) ^ d)))
      (encProd enc encBits) encUnary := by
  have hword : ComputableInPolyTime (fun z : α × List Bool => z.2.length)
      (encProd enc encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd enc encBits)
  have hclock : ComputableInPolyTime
      (fun z : α × List Bool => c * 2 ^ (((enc z.1).length + 1) ^ d))
      (encProd enc encBits) encNat := by
    exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c)
      (ComputableInPolyTime.binary_two_pow.comp
        ((ComputableInPolyTime.unary_pow d).comp
          (ComputableInPolyTime.unary_succ.comp
            ((ComputableInPolyTime.encoding_length enc).comp
              (ComputableInPolyTime.fst enc encBits)))))
  exact ComputableInPolyTime.binary_min_unary' hword hclock

/-- The clock `min |w| (c * 2 ^ (d * |enc a| ^ e))`, in unary, is computable in polynomial time
from `(a, w)`. -/
theorem computableInPolyTime_min_length_polyExpClock {α : Type} (enc : α ↪ List Bool)
    (c d e : ℕ) :
    ComputableInPolyTime
      (fun z : α × List Bool => min z.2.length (c * 2 ^ (d * (enc z.1).length ^ e)))
      (encProd enc encBits) encUnary := by
  have hword : ComputableInPolyTime (fun z : α × List Bool => z.2.length)
      (encProd enc encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd enc encBits)
  have hclock : ComputableInPolyTime
      (fun z : α × List Bool => c * 2 ^ (d * (enc z.1).length ^ e))
      (encProd enc encBits) encNat := by
    fun_prop
  exact ComputableInPolyTime.binary_min_unary' hword hclock

/-- The request bounds of the program follow from a clocked machine certificate for it. -/
private theorem queryBounded_of_runOracle_eq
    {α : Type} {enc : α ↪ List Bool} {program : α → WordQueryComp Unit Bool}
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d e : ℕ)
    (hcert : ∀ a (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
        (encBool <$> OracleComp.interpret ProbOracleComp.query (program a)) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * (enc a).length ^ e)) (enc a)) s) :
    ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (c * 2 ^ (d * (enc a).length ^ e)) ∧
      ProbOracleComp.QueriesSatisfy
        (fun request => request.2.length ≤ c * 2 ^ (d * (enc a).length ^ e))
        (OracleComp.interpret ProbOracleComp.query (program a)) := by
  intro a
  let Q := c * 2 ^ (d * (enc a).length ^ e)
  obtain ⟨hcalls, hsize⟩ := machine.query_bounds_runOracle Q (enc a)
  have htranscript (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool))
      (s s' : State) (result : List Bool)
      (transcript : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool))
      (hmem : (result, s', transcript) ∈ (ProbOracleComp.runWith
        (OracleComp.withTranscript oracle)
        (encBool <$> OracleComp.interpret ProbOracleComp.query (program a)) (s, [])).support) :
      transcript.length ≤ Q ∧ ∀ entry ∈ transcript, entry.1.2.length ≤ Q := by
    rw [hcert a (State × OracleComp.Transcript
      (fun _ : Unit × List Bool => List Bool)) (OracleComp.withTranscript oracle) (s, [])]
      at hmem
    exact ⟨hcalls.length_transcript_le oracle hmem,
      hsize.forall_mem_transcript oracle hmem⟩
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mp
      (ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' result
        transcript hmem => (htranscript State oracle s s' result transcript hmem).1),
    (OracleComp.queriesSatisfy_map_iff _ _).mp
      (ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun State oracle s s' result
        transcript hmem => (htranscript State oracle s s' result transcript hmem).2)⟩

/-- Interpreting the machine with the answer handler agrees with interpreting the program with it,
up to encoding the output bit. -/
private theorem interpret_machine_run_eq_of_runOracle_eq
    {α : Type} {enc : α ↪ List Bool} {program : α → WordQueryComp Unit Bool}
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d e : ℕ)
    (hcert : ∀ a (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
        (encBool <$> OracleComp.interpret ProbOracleComp.query (program a)) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * (enc a).length ^ e)) (enc a)) s) :
    ∀ a (s : List Bool × List (List Bool)),
      (OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
        (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool)))
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * 2 ^ (d * (enc a).length ^ e)) (enc a))).run s =
      Prod.map encBool id
        ((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
          (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool)))
          (program a)).run s) := by
  intro a s
  let step (q : Unit × List Bool) (s : List Bool × List (List Bool)) :=
    ([(s.1.headD false)], (s.1.tail, s.2 ++ [q.2]))
  have run_interpret_interpret_query_stateM {γ : Type}
      (p : WordQueryComp Unit γ) (s : List Bool × List (List Bool)) :
      (OracleComp.interpret (OracleComp.sumHandler
        (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q s => PMF.pure (step q s)))
        (OracleComp.interpret ProbOracleComp.query p)).run s =
      PMF.pure ((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
        (fun q => (step q : StateM (List Bool × List (List Bool)) _)) p).run s) := by
    rw [OracleComp.interpret_interpret]
    simp only [ProbOracleComp.interpret_query]
    induction p using PFunctor.FreeM.induction generalizing s with
    | pure b => rfl
    | lift_bind q cont ih =>
      rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
        OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, StateT.run_bind]
      exact (PMF.pure_bind _ _).trans (ih _ _)
  have hrun := hcert a (List Bool × List (List Bool))
    (fun q s => PMF.pure (step q s)) s
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, StateT.run_map, run_interpret_interpret_query_stateM,
    PMF.monad_map_eq_map, PMF.pure_map] at hrun
  have hmem := Turing.MultiTapePTM.mem_support_runConfigFrom_pure_stateM machine false
    (fun q s => step q s) s
    (c * 2 ^ (d * (enc a).length ^ e)) (machine.initialConfig (enc a))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  rw [← PMF.mem_support_pure_iff, Prod.map_def]
  dsimp only [id]
  change (OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
      (fun q => (step q : StateM (List Bool × List (List Bool)) (List Bool)))
      (machine.run (pure false) (fun op word => OracleComp.query (op, word))
        (c * 2 ^ (d * (enc a).length ^ e)) (enc a))).run s ∈
    (PMF.pure
      (encBool ((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
        (fun q => (step q : StateM (List Bool × List (List Bool)) (List Bool)))
        (program a)).run s).1,
        ((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
          (fun q => (step q : StateM (List Bool × List (List Bool)) (List Bool)))
          (program a)).run s).2)).support
  rw [hrun]
  simp only [Turing.MultiTapePTM.runOracle, Turing.MultiTapePTM.run,
    Turing.MultiTapePTM.runFrom, OracleComp.interpret_map, StateT.run_map,
    PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  exact ⟨_, hmem, rfl⟩

/-- A clocked machine certificate for `program` simultaneously supplies the request bounds and
agrees with the program when interpreted using the stateful answer handler. -/
private theorem exists_machine_certificate_runWithAnswers
    {α : Type} {enc : α ↪ List Bool} {program : α → WordQueryComp Unit Bool}
    (hprogram : IsOraclePolyExpTimeOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Unit) (c d e : ℕ),
      (∀ a : α,
        ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
          (c * 2 ^ (d * (enc a).length ^ e)) ∧
        ProbOracleComp.QueriesSatisfy
          (fun request => request.2.length ≤ c * 2 ^ (d * (enc a).length ^ e))
          (OracleComp.interpret ProbOracleComp.query (program a))) ∧
      ∀ (a : α) (w : List Bool),
        (((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
          (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool)))
          (machine.run (pure false) (fun op word => OracleComp.query (op, word))
            (c * 2 ^ (d * (enc a).length ^ e)) (enc a))).run (w.take
              (c * 2 ^ (d * (enc a).length ^ e)), [])).1,
          ((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
            (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool)))
            (machine.run (pure false) (fun op word => OracleComp.query (op, word))
              (c * 2 ^ (d * (enc a).length ^ e)) (enc a))).run (w.take
                (c * 2 ^ (d * (enc a).length ^ e)), [])).2.2) =
          Prod.map encBool id
            (runWithAnswers (program a)
              (w.take (c * 2 ^ (d * (enc a).length ^ e)))) := by
  change Finite Unit ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d e : ℕ),
      ∀ a (State : Type)
        (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
        ProbOracleComp.runWith oracle
            (encBool <$> OracleComp.interpret ProbOracleComp.query (program a)) s =
          ProbOracleComp.runWith oracle
            (machine.runOracle (c * 2 ^ (d * (enc a).length ^ e)) (enc a)) s at hprogram
  rcases hprogram with ⟨_, k, Control, hControl, machine, c, d, e, hcert⟩
  let _ : Finite Control := hControl
  refine ⟨k, Control, hControl, machine, c, d, e, ?_, ?_⟩
  · exact queryBounded_of_runOracle_eq machine c d e hcert
  · intro a w
    have hrun := interpret_machine_run_eq_of_runOracle_eq machine c d e hcert a
      (w.take (c * 2 ^ (d * (enc a).length ^ e)), [])
    have hout := congrArg
      (fun r : List Bool × (List Bool × List (List Bool)) => (r.1, r.2.2)) hrun
    exact hout

/-- Bound the total length of a request log when each request has length at most `i`. -/
private theorem sum_map_length_le_of_forall_length_le
    {i : ℕ} {requests : List (List Bool)}
    (hreq : ∀ q ∈ requests, q.length ≤ i) :
    (requests.map fun q => q.length).sum ≤ requests.length * i := by
  induction requests with
  | nil => simp
  | cons q qs ih =>
      have hq : q.length ≤ i := hreq q (by simp)
      have htail : ∀ q ∈ qs, q.length ≤ i := by
        intro q hq
        exact hreq q (List.mem_cons_of_mem _ hq)
      have ht := ih htail
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

/-- Every replay prefix preserves the machine's space bound, consumes at most the initial answer
word, and records at most one request per instruction, each no longer than the elapsed time. -/
private theorem iterate_answerReplayStep_bounds
    {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit) (input answers : List Bool) :
    ∀ i : ℕ,
      let state := (answerReplayStep machine)^[i]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial input, (answers, []))
      Turing.MultiTapeMachine.FiniteConfig.SpaceBound input.length i 1 state.1 ∧
        state.2.1.length ≤ answers.length ∧ state.2.2.length ≤ i ∧
        ∀ q ∈ state.2.2, q.length ≤ i := by
  intro i
  induction i with
  | zero =>
      simp only [Function.iterate_zero]
      refine ⟨Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      let state := (answerReplayStep machine)^[i]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial input, (answers, []))
      change
        Turing.MultiTapeMachine.FiniteConfig.SpaceBound input.length i 1 state.1 ∧
          state.2.1.length ≤ answers.length ∧ state.2.2.length ≤ i ∧
          ∀ q ∈ state.2.2, q.length ≤ i at ih
      rcases ih with ⟨hcfg, hans, hreqs, hreq⟩
      have hdef : answerReplayStep machine state =
          if (machine.pendingQuery state.1).isSome then
            (machine.receiveBit (state.1, state.2.1.headD false), state.2.1.tail,
              state.2.2 ++ [machine.pendingRequest state.1])
          else (machine.localStep state.1, state.2.1, state.2.2) := rfl
      have hcfg' : Turing.MultiTapeMachine.FiniteConfig.SpaceBound input.length (i + 1) 1
          ((answerReplayStep machine state).1) := by
        have hstep : (answerReplayStep machine state).1 =
            machine.answerStep (fun _ => [state.2.1.headD false]) state.1 := by
          rw [machine.answerStep_bit (fun _ => state.2.1.headD false)]
          rw [hdef]
          split <;> rfl
        rw [hstep]
        exact machine.spaceBound_answerStep (fun _ => state.2.1.headD false) hcfg
      have hans' : (answerReplayStep machine state).2.1.length ≤ answers.length := by
        rw [hdef]
        split
        · rw [List.length_tail]
          omega
        · exact hans
      have hreqs' : (answerReplayStep machine state).2.2.length ≤ i + 1 := by
        rw [hdef]
        split
        · simp only [List.length_append, List.length_singleton]
          omega
        · change state.2.2.length ≤ i + 1
          omega
      have hreq' : ∀ q ∈ (answerReplayStep machine state).2.2, q.length ≤ i + 1 := by
        intro q hq
        rw [hdef] at hq
        split at hq
        · rcases List.mem_append.mp hq with hq | hq
          · exact (hreq q hq).trans (Nat.le_succ i)
          · have : q = machine.pendingRequest state.1 := by simpa using hq
            subst q
            exact (machine.length_pendingRequest_le hcfg).trans (Nat.le_succ i)
        · exact (hreq q hq).trans (Nat.le_succ i)
      exact ⟨hcfg', hans', hreqs', hreq'⟩

/-- A fixed finite oracle machine, run for a clock capped by the available answer-word length, has
a polynomial-time answer-guided simulator. -/
private theorem exists_replaySim_computableInPolyTime
    {α : Type} {enc : α ↪ List Bool} {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d e : ℕ) :
    ∃ (sim : α × List Bool → Bool × List (List Bool)),
      ComputableInPolyTime sim (encProd enc encBits) (encProd encBool (encList encBits)) ∧
      ∀ (a : α) (w : List Bool),
        c * 2 ^ (d * (enc a).length ^ e) ≤ w.length →
        sim (a, w) =
          (decide (((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
          (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool)))
          (machine.run (pure false) (fun op word => OracleComp.query (op, word))
            (c * 2 ^ (d * (enc a).length ^ e)) (enc a))).run
              (w.take (c * 2 ^ (d * (enc a).length ^ e)), [])).1 = encBool true),
            ((OracleComp.interpret (m := StateM (List Bool × List (List Bool)))
              (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool)))
              (machine.run (pure false) (fun op word => OracleComp.query (op, word))
                (c * 2 ^ (d * (enc a).length ^ e)) (enc a))).run
              (w.take (c * 2 ^ (d * (enc a).length ^ e)), [])).2.2) := by
  classical
  let inputEnc := encProd enc encBits
  let stateEnc := encFiniteConfig (k := k) (State := Control) (Oracle := Unit)
  let stateFullEnc := encProd stateEnc (encProd encBits (encList encBits))
  let clock : α × List Bool → ℕ := fun x =>
    min x.2.length (c * 2 ^ (d * (enc x.1).length ^ e))
  let init : α × List Bool →
      Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit × List Bool × List (List Bool) :=
    fun x => (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1),
      (x.2.take (clock x), []))
  let step := answerReplayStep machine
  let output (s : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit ×
      List Bool × List (List Bool)) : Bool × List (List Bool) :=
    (decide (s.1.tapes.output = encBool true), s.2.2)
  let sim := fun x => output (step^[clock x] (init x))
  have hclock : ComputableInPolyTime clock inputEnc encUnary := by
    simpa only [clock] using computableInPolyTime_min_length_polyExpClock enc c d e
  have hword : ComputableInPolyTime (fun x : α × List Bool => enc x.1) inputEnc encBits := by
    exact (ComputableInPolyTime.fst enc encBits).of_enc_eq fun _ => rfl
  have hanswers : ComputableInPolyTime (fun x : α × List Bool => x.2.take (clock x))
      inputEnc encBits := by
    exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hclock
  have hinitCfg : ComputableInPolyTime
      (fun x : α × List Bool => Turing.MultiTapeMachine.FiniteConfig.init machine.initial
        (enc x.1)) inputEnc stateEnc :=
    ComputableInPolyTime.finiteConfig_init hword machine.initial
  have hinit : ComputableInPolyTime init inputEnc stateFullEnc := by
    change ComputableInPolyTime
      (fun x : α × List Bool =>
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1),
          (x.2.take (clock x), []))) inputEnc stateFullEnc
    exact hinitCfg.prod (hanswers.prod (ComputableInPolyTime.const ([] : List (List Bool))))
  have hstep : ComputableInPolyTime step stateFullEnc stateFullEnc := by
    simpa only [step, stateFullEnc] using computableInPolyTime_answerReplayStep machine
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  let stateSize : α × List Bool → ℕ := fun x =>
    (4 * cf + 10) * ((inputEnc x).length + 1) ^ 2
  have hstateSize : PolyBounded (fun x : α × List Bool => (inputEnc x).length) stateSize := by
    dsimp [stateSize]
    exact (PolyBounded.const (4 * cf + 10)).mul
      ((PolyBounded.self.add (PolyBounded.const 1)).pow 2)
  have hstates : ∀ (x : α × List Bool) (i : ℕ), i ≤ clock x →
      (stateFullEnc (step^[i] (init x))).length ≤ stateSize x := by
    intro x i hi
    rcases x with ⟨a, w⟩
    let s := step^[i] (init (a, w))
    have hinv := iterate_answerReplayStep_bounds
      (machine := machine) (input := enc a) (answers := w.take (clock (a, w))) i
    change
      Turing.MultiTapeMachine.FiniteConfig.SpaceBound (enc a).length i 1 s.1 ∧
        s.2.1.length ≤ (w.take (clock (a, w))).length ∧ s.2.2.length ≤ i ∧
        ∀ q ∈ s.2.2, q.length ≤ i at hinv
    rcases hinv with ⟨hcfg, hans, hreqs, hreq⟩
    have hcfgLen := hcf (enc a).length i 1 s.1 hcfg
    have hsum :=
      sum_map_length_le_of_forall_length_le hreq
    have hlenInput : (enc (a)).length ≤ (inputEnc (a, w)).length := by
      change (enc a).length ≤ (encProd enc encBits (a, w)).length
      simp only [Cslib.Encoding.length_encProd, encBits_apply]
      omega
    have hlenWord : w.length ≤ (inputEnc (a, w)).length := by
      change w.length ≤ (encProd enc encBits (a, w)).length
      simp only [Cslib.Encoding.length_encProd, encBits_apply]
      omega
    have hiL : i ≤ (inputEnc (a, w)).length := by
      have := hi
      dsimp [clock] at this
      have hw : i ≤ w.length := this.trans (Nat.min_le_left _ _)
      exact hw.trans hlenWord
    have hencState : (stateFullEnc s).length =
        2 * (stateEnc s.1).length + 1 +
          (2 * s.2.1.length + 1 +
            (2 * ((s.2.2.map fun q => q.length).sum) + s.2.2.length)) := by
      change (encProd stateEnc (encProd encBits (encList encBits)) s).length = _
      simp only [Cslib.Encoding.length_encProd, Cslib.Encoding.length_encList,
        encBits_apply]
    rw [hencState]
    dsimp [stateSize]
    let L := (inputEnc (a, w)).length
    have hcalc : 2 * (stateEnc s.1).length + 1 +
        (2 * s.2.1.length + 1 +
          (2 * ((s.2.2.map fun q => q.length).sum) + s.2.2.length)) ≤
        (4 * cf + 10) * (L + 1) ^ 2 := by
      have hstatesize : (stateEnc s.1).length ≤ cf * ((enc a).length + i + 2) := by
        simpa [stateEnc, Nat.add_assoc] using hcfgLen
      have hrem : s.2.1.length ≤ w.length := by
        exact hans.trans (by simp)
      have hnum : s.2.2.length ≤ i := hreqs
      have hsum' : (s.2.2.map fun q => q.length).sum ≤ i * i := by
        exact hsum.trans (Nat.mul_le_mul_right i hnum)
      have hL : 0 ≤ L := Nat.zero_le _
      have hA : (enc a).length + i + 2 ≤ 2 * (L + 1) := by
        omega
      have hcfgUpper : cf * ((enc a).length + i + 2) ≤ cf * (2 * (L + 1)) :=
        Nat.mul_le_mul_left cf hA
      have hsumUpper : (s.2.2.map fun q => q.length).sum ≤ L * L := by
        exact hsum'.trans (Nat.mul_le_mul (by exact hiL) (by exact hiL))
      have hremUpper : s.2.1.length ≤ L := hrem.trans hlenWord
      have hnumUpper : s.2.2.length ≤ L := hnum.trans hiL
      have htwoCfg : 2 * (stateEnc s.1).length ≤ 4 * cf * (L + 1) := by
        nlinarith [hstatesize, hcfgUpper]
      nlinarith [hL, htwoCfg, hsumUpper, hremUpper, hnumUpper]
    exact hcalc
  have hiter : ComputableInPolyTime (fun x => step^[clock x] (init x)) inputEnc stateFullEnc :=
    ComputableInPolyTime.iterate hclock hinit hstep hstateSize hstates
  have houtput : ComputableInPolyTime output stateFullEnc
      (encProd encBool (encList encBits)) := by
    dsimp [output]
    have hcfg : ComputableInPolyTime
        (fun s : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit ×
          (List Bool × List (List Bool)) => s.1.tapes.output) stateFullEnc encBits := by
      fun_prop
    have hdecision : ComputableInPolyTime
        (fun s : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit ×
          (List Bool × List (List Bool)) => decide (s.1.tapes.output = encBool true))
        stateFullEnc encBool :=
      ComputableInPolyTime.decide_eq' hcfg (ComputableInPolyTime.const (encBool true))
    have hrequests : ComputableInPolyTime
        (fun s : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit ×
          (List Bool × List (List Bool)) => s.2.2) stateFullEnc (encList encBits) := by
      exact (ComputableInPolyTime.snd encBits (encList encBits)).comp
        (ComputableInPolyTime.snd stateEnc (encProd encBits (encList encBits)))
    exact hdecision.prod hrequests
  refine ⟨sim, ?_, ?_⟩
  · change ComputableInPolyTime (fun x => output (step^[clock x] (init x)))
      (encProd enc encBits) (encProd encBool (encList encBits))
    exact houtput.comp hiter
  · intro a w hw
    have hclockEq : clock (a, w) = c * 2 ^ (d * (enc a).length ^ e) := by
      dsimp [clock]
      exact min_eq_right hw
    have hinitEq : init (a, w) =
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (enc a),
          (w.take (c * 2 ^ (d * (enc a).length ^ e)), [])) := by
      simp [init, hclockEq]
    simp only [sim, output, hclockEq, hinitEq]
    have hinterp := interpret_run_answerReplayStep machine
      (c * 2 ^ (d * (enc a).length ^ e)) (enc a)
      (w.take (c * 2 ^ (d * (enc a).length ^ e)), [])
    have h := congrArg (fun r : List Bool × (List Bool × List (List Bool)) =>
      (decide (r.1 = encBool true), r.2.2)) hinterp
    have hhandler :
        (fun q => (answerHandler q : StateM (List Bool × List (List Bool)) (List Bool))) =
          (fun q => (fun s => ([s.1.headD false], (s.1.tail, s.2 ++ [q.2])) :
            StateM (List Bool × List (List Bool)) (List Bool))) := by
      funext q
      rfl
    rw [hhandler]
    exact h.symm

/-- The answer-guided run of a program with the exponential certificate of `EXP` relative to an
oracle, on a word of answers at least as long as the clock `Q a = c * 2 ^ ((|enc a| + 1) ^ d)`
(only its first `Q a` bits are used), is computed by a function that is computable in time
polynomial in the length of the input `(a, w)`; the clock also bounds the number and the length
of the requests of the program. -/
theorem exists_computableInPolyTime_runWithAnswers {α : Type} {enc : α ↪ List Bool}
    {program : α → WordQueryComp Unit Bool}
    (hprogram : IsOraclePolyExpTimeOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (c d e : ℕ) (sim : α × List Bool → Bool × List (List Bool)),
      (∀ a : α,
        ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
          (c * 2 ^ (d * (enc a).length ^ e)) ∧
        ProbOracleComp.QueriesSatisfy
          (fun request => request.2.length ≤ c * 2 ^ (d * (enc a).length ^ e))
          (OracleComp.interpret ProbOracleComp.query (program a))) ∧
      ComputableInPolyTime sim (encProd enc encBits) (encProd encBool (encList encBits)) ∧
      ∀ (a : α) (w : List Bool), c * 2 ^ (d * (enc a).length ^ e) ≤ w.length →
        sim (a, w) = runWithAnswers (program a) (w.take (c * 2 ^ (d * (enc a).length ^ e))) := by
  obtain ⟨k, Control, hControl, machine, c, d, e, hbounds, hrun⟩ :=
    exists_machine_certificate_runWithAnswers hprogram
  obtain ⟨sim, hsim, hsim_spec⟩ :=
    exists_replaySim_computableInPolyTime (enc := enc) machine c d e
  refine ⟨c, d, e, sim, hbounds, hsim, ?_⟩
  intro a w hw
  rw [hsim_spec a w hw]
  have hrun' := hrun a w
  have hout := congrArg Prod.fst hrun'
  have hrequests := congrArg Prod.snd hrun'
  rw [hout, hrequests]
  simp [encBool_apply]

/-- The data read by the second part of the checker: the number `bound` of answers, the output and
the requests of the answer-guided run, and the checked word. -/
structure WitnessInput where
  /-- The number of answers. -/
  bound : ℕ
  /-- The output of the answer-guided run. -/
  output : Bool
  /-- The requests of the answer-guided run, in order. -/
  requests : List (List Bool)
  /-- The checked word. -/
  word : List Bool

/-- The number of answers in unary, the output bit, the framed list of the requests and the
checked word, in that order. -/
enc_structure encWitnessInput : WitnessInput where
  bound : encUnary,
  output : encBool,
  requests : (encList encBits),
  word : encBits

/-- The checker on the output and the requests of the answer-guided run: the word has length
`checkerWidth p bound`, its output bit is the output, and the witness block of every request
whose answer is `true` is accepted by `W` (as in `checker`). -/
noncomputable def checkWitnesses (W : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (z : WitnessInput) : Bool :=
  decide (z.word.length = checkerWidth p z.bound) && (z.output == z.word.getD z.bound false) &&
    (List.range z.requests.length).all fun i =>
      !(z.word.getD i false) ||
        W (z.requests.getD i [],
          (z.word.drop (z.bound + 1 + i * p.eval z.bound)).take
            (p.eval (z.requests.getD i []).length))

/-- The second part of the checker is computable in polynomial time for a polynomial-time `W`:
it makes at most one call of `W` per request, on words not longer than its input. -/
theorem computableInPolyTime_checkWitnesses {W : List Bool × List Bool → Bool}
    (hW : ComputableInPolyTime W (encProd encBits encBits) encBool) (p : Polynomial ℕ) :
    ComputableInPolyTime (checkWitnesses W p) encWitnessInput encBool := by
  unfold checkWitnesses
  simp only [checkerWidth]
  have hEval : ComputableInPolyTime (fun z : WitnessInput => p.eval z.bound)
      encWitnessInput encUnary := by
    exact (ComputableInPolyTime.unary_eval p).comp (by fun_prop)
  have hWidth : ComputableInPolyTime
      (fun z : WitnessInput => z.bound + 1 + z.bound * p.eval z.bound)
      encWitnessInput encUnary := by
    fun_prop
  fun_prop

/-- The checker is a polynomial-time procedure. For a program with the exponential
certificate of `EXP` relative to an oracle and a polynomial-time verifier `W`, there are
constants `c`, `d` such that `Q a = c * 2 ^ ((|a| + 1) ^ d)` bounds the number and the length of
the requests of the program on `a`, and the checker with this `Q` is computable in time polynomial
in the length of its input `(a, w)`. -/
theorem exists_computableInPolyTime_checker {α : Type} {enc : α ↪ List Bool}
    {program : α → WordQueryComp Unit Bool}
    (hprogram : IsOraclePolyExpTimeOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (program a)))
    {W : List Bool × List Bool → Bool}
    (hW : ComputableInPolyTime W (encProd encBits encBits) encBool) (p : Polynomial ℕ) :
    ∃ c d e : ℕ,
      (∀ a : α,
        ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
          (c * 2 ^ (d * (enc a).length ^ e)) ∧
        ProbOracleComp.QueriesSatisfy
          (fun request => request.2.length ≤ c * 2 ^ (d * (enc a).length ^ e))
          (OracleComp.interpret ProbOracleComp.query (program a))) ∧
      ComputableInPolyTime
        (checker program W p fun a => c * 2 ^ (d * (enc a).length ^ e))
        (encProd enc encBits) encBool := by
  obtain ⟨c, d, e, sim, hQ, hsim, hsimeq⟩ := exists_computableInPolyTime_runWithAnswers hprogram
  refine ⟨c, d, e, hQ, ?_⟩
  have hin : ComputableInPolyTime (fun z : α × List Bool =>
      (⟨min z.2.length (c * 2 ^ (d * (enc z.1).length ^ e)), (sim z).1, (sim z).2, z.2⟩ :
        WitnessInput)) (encProd enc encBits) encWitnessInput :=
    encWitnessInput_mk_polyTime (computableInPolyTime_min_length_polyExpClock enc c d e) hsim.fst'
      hsim.snd' (ComputableInPolyTime.snd _ _)
  have heq : (checker program W p fun a => c * 2 ^ (d * (enc a).length ^ e)) =
      fun z => checkWitnesses W p
        ⟨min z.2.length (c * 2 ^ (d * (enc z.1).length ^ e)), (sim z).1, (sim z).2, z.2⟩ := by
    funext ⟨a, w⟩
    by_cases h : w.length = checkerWidth p (c * 2 ^ (d * (enc a).length ^ e))
    · have hle : c * 2 ^ (d * (enc a).length ^ e) ≤ w.length := by
        rw [h, checkerWidth]
        omega
      simp only [checker, checkWitnesses, min_eq_right hle, hsimeq a w hle]
    · have h' : w.length ≠ checkerWidth p (min w.length (c * 2 ^ (d * (enc a).length ^ e))) := by
        rcases le_total w.length (c * 2 ^ (d * (enc a).length ^ e)) with hle | hle
        · rw [min_eq_left hle, checkerWidth]
          omega
        · rwa [min_eq_right hle]
      simp [checker, checkWitnesses, h, h']
  rw [heq]
  exact (computableInPolyTime_checkWitnesses hW p).comp hin

/-- The true oracle answers, the true output and accepted witnesses for the positive answers form
an accepted word of the prescribed width. -/
private theorem exists_checker_eq_true {α : Type}
    {program : α → WordQueryComp Unit Bool} {W : List Bool × List Bool → Bool}
    {p : Polynomial ℕ} {Q : α → ℕ}
    (hQ : ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (Q a) ∧
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q a)
        (OracleComp.interpret ProbOracleComp.query (program a)))
    (a : α) : ∃ w : List Bool, checker program W p Q (a, w) = true := by
  let q := Q a
  let ans : List Bool := List.replicate q false
  let output := (runWithAnswers (program a) ans).1
  let w := ans ++ output :: List.replicate (q * p.eval q) false
  have hwlen : w.length = checkerWidth p q := by
    dsimp [w, ans, checkerWidth]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  have htake : w.take q = ans := by
    dsimp [w]
    rw [List.take_append_of_le_length (by simp [ans])]
    simp [ans]
  have hrun : runWithAnswers (program a) (w.take q) =
      runWithAnswers (program a) ans := by
    rw [htake]
  have hget : w.getD q false = output := by
    have hAnsLen : ans.length = q := by simp [ans]
    dsimp [w]
    rw [List.getD_append_right _ _ _ _ (by rw [hAnsLen])]
    change (output :: List.replicate (q * p.eval q) false).getD
      (q - ans.length) false = output
    rw [hAnsLen]
    simp
  have hrequests : (runWithAnswers (program a) ans).2.length ≤ q :=
    length_runWithAnswers_le (hQ a).1 ans
  have hfalse (i : ℕ) (hi : i < q) : w.getD i false = false := by
    have hi' : i < ans.length := by simpa [ans] using hi
    dsimp [w]
    rw [List.getD_append _ _ _ _ hi']
    simp [ans]
  refine ⟨w, ?_⟩
  simp only [checker, Bool.and_eq_true]
  constructor
  · constructor
    · simpa [q] using hwlen
    · rw [hrun]
      apply beq_iff_eq.mpr
      simpa [output] using hget.symm
  · apply List.all_eq_true.mpr
    intro i hi
    rw [hrun] at hi
    have hi' : i < (runWithAnswers (program a) ans).2.length := List.mem_range.mp hi
    have hiq : i < q := lt_of_lt_of_le hi' hrequests
    rw [hrun]
    rw [hfalse i hiq]
    simp

/-- A lexicographically largest word has no member that first differs from it at a position
where the member has `true` and the largest word has `false`. -/
private theorem false_of_isLexMaxWord_of_prefix_eq
    {S : Set (List Bool)} {w w' : List Bool}
    (hmax : IsLexMaxWord S w) (hw' : w' ∈ S) {i : ℕ}
    (hprefix : ∀ j < i, w'[j]? = w[j]?)
    (hw'i : w'[i]? = some true) (hwi : w[i]? = some false) : False := by
  have hne : w' ≠ w := by
    intro heq
    subst w'
    rw [hw'i] at hwi
    cases hwi
  obtain ⟨k, hkFalse, hkTrue, hkPrefix⟩ := hmax.2 w' hw' hne
  by_cases hki : k < i
  · have heq := hprefix k hki
    rw [hkFalse, hkTrue] at heq
    cases heq
  · by_cases hik : i < k
    · have heq := hkPrefix i hik
      rw [hw'i, hwi] at heq
      cases heq
    · have hEq : k = i := by omega
      subst k
      rw [hkFalse] at hw'i
      cases hw'i

/-- Taking a prefix does not change the entries before its length. -/
private theorem getD_take_eq_getD_of_lt
    {α : Type} (w : List α) (d : α) {n j : ℕ} (hjn : j < n) (hjw : j < w.length) :
    (w.take n).getD j d = w.getD j d := by
  have hjt : j < (w.take n).length := by
    simp only [List.length_take]
    omega
  rw [List.getD_eq_getElem _ _ hjt, List.getD_eq_getElem _ _ hjw]
  have heq : (w.take n)[j]? = w[j]? := List.getElem?_take_of_lt hjn
  have htake : (w.take n)[j]? = some ((w.take n)[j]) :=
    (List.getElem?_eq_some_iff).mpr ⟨hjt, rfl⟩
  have hw : w[j]? = some w[j] := (List.getElem?_eq_some_iff).mpr ⟨hjw, rfl⟩
  rw [htake, hw] at heq
  exact Option.some.inj heq

/-- There is a length-`q` answer list that preserves the earlier bits, answers position `i`
positively and sets every later bit to false. -/
private theorem
    exists_answers_replacement_prefix
    {w : List Bool} {q i : ℕ} (hi : i < q) (hq : q ≤ w.length) :
    ∃ answers : List Bool, answers.length = q ∧
      (∀ j < i, answers.getD j false = w.getD j false) ∧
      answers.getD i false = true ∧
      (∀ j, i < j → j < q → answers.getD j false = false) := by
  let answers := w.take i ++ true :: List.replicate (q - i - 1) false
  have htake : (w.take i).length = i := by
    simp only [List.length_take]
    omega
  refine ⟨answers, ?_, ?_, ?_, ?_⟩
  · dsimp [answers]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    rw [htake]
    omega
  · intro j hj
    dsimp [answers]
    rw [List.getD_append _ _ _ _ (by rw [htake]; exact hj)]
    exact getD_take_eq_getD_of_lt
      w false hj (by omega)
  · dsimp [answers]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_take]; omega)]
    rw [htake]
    simp
  · intro j hji hjq
    dsimp [answers]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_take]; omega)]
    rw [htake]
    have hidx : j - i = (j - i - 1) + 1 := by omega
    rw [hidx, List.getD_cons_succ]
    exact List.getD_replicate (x := false) (y := false) (i := j - i - 1)
      (n := q - i - 1) (by omega)

/-- A word with the new answer prefix, output and witness blocks: the old blocks before `i`
retain their requested prefixes, and the new block at `i` begins with `u`. -/
private theorem
    exists_word_with_repaired_block
    {w answers u : List Bool} {q m i : ℕ} (out : Bool) (blockLength : ℕ → ℕ)
    (hi : i < q) (hw : w.length = q + 1 + q * m) (hanswersLen : answers.length = q)
    (hanswersPrefix : ∀ j < i, answers.getD j false = w.getD j false)
    (hanswersAt : answers.getD i false = true)
    (hanswersAfter : ∀ j, i < j → j < q → answers.getD j false = false)
    (huLen : u.length ≤ m) (hblockLen : ∀ j < i, blockLength j ≤ m)
    (hblockAt : blockLength i = u.length) :
    ∃ v : List Bool, v.length = q + 1 + q * m ∧ v.take q = answers ∧
      v.getD q false = out ∧
      (∀ j < i, v.getD j false = w.getD j false) ∧
      v.getD i false = true ∧
      (∀ j, i < j → j < q → v.getD j false = false) ∧
      (∀ j < i,
        (v.drop (q + 1 + j * m)).take (blockLength j) =
          (w.drop (q + 1 + j * m)).take (blockLength j)) ∧
      (v.drop (q + 1 + i * m)).take (blockLength i) = u := by
  let oldTail := w.drop (q + 1)
  let prefixBlocks := oldTail.take (i * m)
  let repairedBlock := u ++ List.replicate (m - u.length) false
  let remainingBlocks := List.replicate (q * m - (i + 1) * m) false
  let tail := prefixBlocks ++ (repairedBlock ++ remainingBlocks)
  let v := answers ++ out :: tail
  have holdTailLen : oldTail.length = q * m := by
    dsimp [oldTail]
    rw [List.length_drop, hw]
    omega
  have hprefixLen : prefixBlocks.length = i * m := by
    dsimp [prefixBlocks]
    simp only [List.length_take]
    rw [holdTailLen, Nat.min_eq_left (Nat.mul_le_mul_right m (Nat.le_of_lt hi))]
  have hrepairLen : repairedBlock.length = m := by
    dsimp [repairedBlock]
    simp only [List.length_append, List.length_replicate]
    omega
  have hremainingLen : remainingBlocks.length = q * m - (i + 1) * m := by
    simp [remainingBlocks]
  have htailLen : tail.length = q * m := by
    dsimp [tail]
    simp only [List.length_append]
    rw [hprefixLen, hrepairLen, hremainingLen]
    have hsuccMul : (i + 1) * m = i * m + m := by
      simpa [Nat.add_comm] using Nat.succ_mul i m
    have hmul : (i + 1) * m ≤ q * m :=
      Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
    omega
  have hdropV : v.drop (q + 1) = tail := by
    dsimp [v]
    rw [List.drop_append]
    have hdropAnswers : answers.drop (q + 1) = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_drop, hanswersLen]
      omega
    rw [hdropAnswers, hanswersLen]
    simp
  have htakeV : v.take q = answers := by
    dsimp [v]
    exact List.take_left' hanswersLen
  have hgetOut : v.getD q false = out := by
    dsimp [v]
    rw [List.getD_append_right _ _ _ _ (by rw [hanswersLen])]
    rw [hanswersLen]
    simp
  have hprefix : ∀ j < i, v.getD j false = w.getD j false := by
    intro j hj
    dsimp [v]
    rw [List.getD_append _ _ _ _ (by rw [hanswersLen]; omega)]
    exact hanswersPrefix j hj
  have hbit : v.getD i false = true := by
    dsimp [v]
    rw [List.getD_append _ _ _ _ (by rw [hanswersLen]; omega)]
    exact hanswersAt
  have hafter' : ∀ j, i < j → j < q → v.getD j false = false := by
    intro j hji hjq
    dsimp [v]
    rw [List.getD_append _ _ _ _ (by rw [hanswersLen]; omega)]
    exact hanswersAfter j hji hjq
  have hinterval {α : Type} (xs : List α) (N k n : ℕ) (hkn : k + n ≤ N) :
      ((xs.take N).drop k).take n = (xs.drop k).take n := by
    rw [List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  have hblockPrefix : ∀ j < i,
      (v.drop (q + 1 + j * m)).take (blockLength j) =
        (w.drop (q + 1 + j * m)).take (blockLength j) := by
    intro j hj
    have hkn : j * m + blockLength j ≤ i * m := by
      nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj), hblockLen j hj]
    have hsegLen : blockLength j ≤ (prefixBlocks.drop (j * m)).length := by
      dsimp [prefixBlocks]
      simp only [List.length_drop, List.length_take]
      rw [holdTailLen, Nat.min_eq_left (Nat.mul_le_mul_right m (Nat.le_of_lt hi))]
      omega
    have hdropTail : tail.drop (j * m) =
        prefixBlocks.drop (j * m) ++ (repairedBlock ++ remainingBlocks) := by
      dsimp [tail]
      rw [List.drop_append_of_le_length (by
        rw [hprefixLen]
        exact Nat.mul_le_mul_right m (Nat.le_of_lt hj))]
    rw [← List.drop_drop, hdropV, hdropTail]
    rw [List.take_append_of_le_length hsegLen]
    dsimp [prefixBlocks, oldTail]
    rw [hinterval (w.drop (q + 1)) (i * m) (j * m) (blockLength j) hkn]
    rw [List.drop_drop]
  have hdropTailAt : tail.drop (i * m) = repairedBlock ++ remainingBlocks := by
    dsimp [tail]
    rw [List.drop_append_of_le_length (by rw [hprefixLen])]
    simp [hprefixLen]
  have hblockAt' :
      (v.drop (q + 1 + i * m)).take (blockLength i) = u := by
    rw [← List.drop_drop, hdropV, hdropTailAt, hblockAt]
    rw [List.take_append_of_le_length (by rw [hrepairLen]; exact huLen)]
    simp [repairedBlock]
  refine ⟨v, ?_, htakeV, hgetOut, hprefix, hbit, hafter', hblockPrefix, hblockAt'⟩
  dsimp [v]
  simp only [List.length_append, List.length_cons]
  rw [hanswersLen, htailLen]
  omega

/-- The verifier checks for the used positive answers hold for the unchanged prefix and the
repaired answer; later answers are false and impose no witness condition. -/
private theorem
    witness_checks_of_repaired_block
    {α : Type} {program : α → WordQueryComp Unit Bool}
    {W : List Bool × List Bool → Bool} {p : Polynomial ℕ} {Q : α → ℕ}
    (hQ : ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (Q a) ∧
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q a)
        (OracleComp.interpret ProbOracleComp.query (program a)))
    (a : α) {w : List Bool} (hw : checker program W p Q (a, w) = true) {i : ℕ}
    (hi : i < (runWithAnswers (program a) (w.take (Q a))).2.length)
    (u : List Bool)
    (hWu : W ((runWithAnswers (program a) (w.take (Q a))).2.getD i [], u) = true)
    {v : List Bool} (q m : ℕ) (hq : q = Q a) (hm : m = p.eval (Q a))
    (hafter : ∀ j, i < j → j < q → v.getD j false = false)
    (hprefix : ∀ j < i, v.getD j false = w.getD j false)
    (hblockPrefix : ∀ j < i,
      (v.drop (q + 1 + j * m)).take
      (p.eval ((runWithAnswers (program a) (v.take q)).2.getD j []).length) =
        (w.drop (q + 1 + j * m)).take
          (p.eval ((runWithAnswers (program a) (w.take (Q a))).2.getD j []).length))
    (hblockAt : (v.drop (q + 1 + i * m)).take
        (p.eval ((runWithAnswers (program a) (v.take q)).2.getD i []).length) = u)
    (hRunPrefix : (runWithAnswers (program a) (v.take q)).2.take (i + 1) =
      (runWithAnswers (program a) (w.take (Q a))).2.take (i + 1)) :
    ∀ j < (runWithAnswers (program a) (v.take q)).2.length,
      v.getD j false = true →
        W ((runWithAnswers (program a) (v.take q)).2.getD j [],
          (v.drop (q + 1 + j * m)).take
            (p.eval ((runWithAnswers (program a) (v.take q)).2.getD j []).length)) = true := by
  let oldRun := runWithAnswers (program a) (w.take (Q a))
  let newRun := runWithAnswers (program a) (v.take q)
  have hcheck := hw
  simp only [checker, Bool.and_eq_true] at hcheck
  have hRunPrefix' : newRun.2.take (i + 1) = oldRun.2.take (i + 1) := by
    simpa only [newRun, oldRun] using hRunPrefix
  have hiold : i + 1 ≤ oldRun.2.length := by
    exact Nat.succ_le_of_lt (by simpa only [oldRun] using hi)
  have hnewBound : i + 1 ≤ newRun.2.length := by
    have hlenTake := congrArg List.length hRunPrefix'
    simp only [List.length_take] at hlenTake
    simp only [Nat.min_eq_left hiold] at hlenTake
    by_contra hnot
    have hlt : newRun.2.length < i + 1 := Nat.lt_of_not_ge hnot
    rw [Nat.min_eq_right (Nat.le_of_lt hlt)] at hlenTake
    omega
  have hRunGet (j : ℕ) (hj : j ≤ i) : newRun.2.getD j [] = oldRun.2.getD j [] := by
    have hjlt : j < i + 1 := by omega
    have hjnew : j < newRun.2.length := lt_of_lt_of_le hjlt hnewBound
    have hjold : j < oldRun.2.length := lt_of_lt_of_le hjlt hiold
    calc
      newRun.2.getD j [] = (newRun.2.take (i + 1)).getD j [] := by
        symm
        exact getD_take_eq_getD_of_lt
          newRun.2 [] hjlt hjnew
      _ = (oldRun.2.take (i + 1)).getD j [] :=
        congrArg (fun xs => xs.getD j []) hRunPrefix'
      _ = oldRun.2.getD j [] :=
        getD_take_eq_getD_of_lt
          oldRun.2 [] hjlt hjold
  have hAll := hcheck.2
  intro j hj hbit
  by_cases hji : j < i
  · have hjold : j < oldRun.2.length := by omega
    have hcond : !(w.getD j false) || W (oldRun.2.getD j [],
        (w.drop (Q a + 1 + j * p.eval (Q a))).take
          (p.eval (oldRun.2.getD j []).length)) = true := by
      exact (List.all_eq_true.mp hAll) j (List.mem_range.mpr hjold)
    have hOldBit : w.getD j false = true := by
      exact (hprefix j hji).symm.trans hbit
    simp only [hOldBit, Bool.not_true, Bool.false_or] at hcond
    have hquery := hRunGet j (by omega)
    rw [hquery]
    have hblock := hblockPrefix j hji
    have hblocks' :
        (v.drop (q + 1 + j * m)).take (p.eval (newRun.2.getD j []).length) =
          (w.drop (q + 1 + j * m)).take (p.eval (oldRun.2.getD j []).length) := by
      simpa only [newRun, oldRun, hq, hm] using hblock
    rw [hRunGet j (by omega)] at hblocks'
    rw [hblocks']
    have holdW := of_decide_eq_true hcond
    rw [← hm, ← hq] at holdW
    exact holdW
  · by_cases hji' : j = i
    · subst j
      have hquery := hRunGet i (Nat.le_refl i)
      rw [hquery]
      have hblock :
          (v.drop (q + 1 + i * m)).take (p.eval (newRun.2.getD i []).length) = u := by
        simpa only [newRun] using hblockAt
      rw [hRunGet i (Nat.le_refl i)] at hblock
      rw [hblock]
      exact hWu
    · have hji' : i < j := by omega
      have hcount := length_runWithAnswers_le (hQ a).1 (v.take q)
      have hjq : j < q := by omega
      have hbitFalse := hafter j hji' hjq
      rw [hbitFalse] at hbit
      cases hbit

/-- Given an accepted checker word and an accepted witness for the query at a false answer, there
is an accepted checker word that agrees before that answer and answers it positively. -/
private theorem exists_checker_word_with_true_answer
    {α : Type} {program : α → WordQueryComp Unit Bool}
    {W : List Bool × List Bool → Bool} {p : Polynomial ℕ} {Q : α → ℕ}
    (hQ : ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (Q a) ∧
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q a)
        (OracleComp.interpret ProbOracleComp.query (program a)))
    (a : α) {w : List Bool}
    (hw : checker program W p Q (a, w) = true) {i : ℕ}
    (hi : i < (runWithAnswers (program a) (w.take (Q a))).2.length)
    (u : List Bool)
    (hu : u.length = p.eval ((runWithAnswers (program a) (w.take (Q a))).2.getD i []).length)
    (hWu : W ((runWithAnswers (program a) (w.take (Q a))).2.getD i [], u) = true) :
    ∃ w': List Bool, checker program W p Q (a, w') = true ∧
      (∀ j < i, w'[j]? = w[j]?) ∧ w'[i]? = some true := by
  classical
  let q := Q a
  let m := p.eval q
  let oldAnswers := w.take q
  let oldRun := runWithAnswers (program a) oldAnswers
  have hcheck := hw
  simp only [checker, Bool.and_eq_true] at hcheck
  have hlenw : w.length = checkerWidth p q := by
    simpa only [q] using of_decide_eq_true hcheck.1.1
  have hwidth : w.length = q + 1 + q * m := by
    simpa [q, m, checkerWidth] using hlenw
  have hqle : q ≤ w.length := by omega
  have hiQ : i < q := by
    have hcount := length_runWithAnswers_le (hQ a).1 oldAnswers
    have hcount' : oldRun.2.length ≤ q := by
      simpa only [oldRun, oldAnswers, q] using hcount
    have hi' : i < oldRun.2.length := by simpa only [oldRun, oldAnswers] using hi
    exact lt_of_lt_of_le hi' hcount'
  obtain ⟨answers, hanswersLen, hanswersPrefix, hanswersAt, hanswersAfter⟩ :=
    exists_answers_replacement_prefix
      hiQ hqle
  have hOldPrefix : ∀ j < i, answers.getD j false = oldAnswers.getD j false := by
    intro j hj
    calc
      answers.getD j false = w.getD j false := hanswersPrefix j hj
      _ = oldAnswers.getD j false := by
        symm
        exact getD_take_eq_getD_of_lt
          w false (n := q) (Nat.lt_trans hj hiQ) (by omega)
  have hRunPrefix := take_runWithAnswers_congr (program a) (ans := oldAnswers)
    (ans' := answers) (i := i) fun j hj => (hOldPrefix j hj).symm
  let newRun := runWithAnswers (program a) answers
  have hRunPrefix' : newRun.2.take (i + 1) = oldRun.2.take (i + 1) := by
    simpa only [newRun, oldRun, oldAnswers] using hRunPrefix
  have hiOld : i + 1 ≤ oldRun.2.length := by
    exact Nat.succ_le_of_lt (by simpa only [oldRun, oldAnswers] using hi)
  have hnewLen : i + 1 ≤ newRun.2.length := by
    have hlenTake := congrArg List.length hRunPrefix'
    simp only [List.length_take, Nat.min_eq_left hiOld] at hlenTake
    by_contra hnot
    have hlt : newRun.2.length < i + 1 := Nat.lt_of_not_ge hnot
    rw [Nat.min_eq_right (Nat.le_of_lt hlt)] at hlenTake
    omega
  have hRunGet (j : ℕ) (hj : j ≤ i) :
      newRun.2.getD j [] = oldRun.2.getD j [] := by
    have hjlt : j < i + 1 := by omega
    have hjnew : j < newRun.2.length := lt_of_lt_of_le hjlt hnewLen
    have hjold : j < oldRun.2.length := lt_of_lt_of_le hjlt hiOld
    calc
      newRun.2.getD j [] = (newRun.2.take (i + 1)).getD j [] := by
        symm
        exact getD_take_eq_getD_of_lt
          newRun.2 [] hjlt hjnew
      _ = (oldRun.2.take (i + 1)).getD j [] :=
        congrArg (fun xs => xs.getD j []) hRunPrefix'
      _ = oldRun.2.getD j [] :=
        getD_take_eq_getD_of_lt
          oldRun.2 [] hjlt hjold
  have hqueryLen (j : ℕ) (hj : j ≤ i) :
      (newRun.2.getD j []).length ≤ q := by
    have hjold : j < oldRun.2.length := lt_of_lt_of_le (by omega) hiOld
    have hmem : oldRun.2.getD j [] ∈ oldRun.2 := by
      rw [List.getD_eq_getElem _ _ hjold]
      exact List.getElem_mem hjold
    have hbound := length_le_of_mem_runWithAnswers (hQ a).2 oldAnswers
      (oldRun.2.getD j []) hmem
    rw [hRunGet j hj]
    simpa only [q, oldRun, oldAnswers] using hbound
  have hqueryLenOld (j : ℕ) (hj : j ≤ i) :
      (oldRun.2.getD j []).length ≤ q := by
    rw [← hRunGet j hj]
    exact hqueryLen j hj
  have huLen : u.length ≤ m := by
    calc
      u.length = p.eval (oldRun.2.getD i []).length := by
        simpa only [oldRun, oldAnswers] using hu
      _ ≤ p.eval q := Polynomial.eval_mono (p := p) (hqueryLenOld i le_rfl)
  let blockLength (j : ℕ) := p.eval (newRun.2.getD j []).length
  have hblockLen (j : ℕ) (hj : j < i) : blockLength j ≤ m := by
    dsimp [blockLength]
    exact Polynomial.eval_mono (p := p) (hqueryLen j (by omega))
  have hblockAt : blockLength i = u.length := by
    dsimp [blockLength]
    rw [hRunGet i le_rfl]
    simpa only [oldRun, oldAnswers] using hu.symm
  obtain ⟨v, hvlen, hvtake, hvout, hvprefix, hvbit, hvafter,
      hvblocks, hvblocki⟩ :=
    exists_word_with_repaired_block
      newRun.1 blockLength hiQ hwidth hanswersLen hanswersPrefix hanswersAt hanswersAfter
      huLen hblockLen hblockAt
  have hblocksPrefix (j : ℕ) (hj : j < i) :
      (v.drop (q + 1 + j * m)).take (p.eval (newRun.2.getD j []).length) =
        (w.drop (q + 1 + j * m)).take (p.eval (oldRun.2.getD j []).length) := by
    calc
      (v.drop (q + 1 + j * m)).take (p.eval (newRun.2.getD j []).length) =
          (w.drop (q + 1 + j * m)).take (blockLength j) := by
        simpa only [blockLength] using hvblocks j hj
      _ = (w.drop (q + 1 + j * m)).take (p.eval (oldRun.2.getD j []).length) := by
        dsimp only [blockLength]
        rw [hRunGet j (by omega)]
  have hblocksPrefixV (j : ℕ) (hj : j < i) :
      (v.drop (q + 1 + j * m)).take
          (p.eval ((runWithAnswers (program a) (v.take q)).2.getD j []).length) =
        (w.drop (q + 1 + j * m)).take
          (p.eval ((runWithAnswers (program a) (w.take (Q a))).2.getD j []).length) := by
    rw [hvtake]
    simpa only [newRun, oldRun, oldAnswers] using hblocksPrefix j hj
  have hblockCurrent : (v.drop (q + 1 + i * m)).take
      (p.eval (newRun.2.getD i []).length) = u := by
    simpa only [blockLength] using hvblocki
  have hblockCurrentV : (v.drop (q + 1 + i * m)).take
      (p.eval ((runWithAnswers (program a) (v.take q)).2.getD i []).length) = u := by
    rw [hvtake]
    simpa only [newRun] using hblockCurrent
  have hRunPrefixV : (runWithAnswers (program a) (v.take q)).2.take (i + 1) =
      (runWithAnswers (program a) (w.take (Q a))).2.take (i + 1) := by
    rw [hvtake]
    simpa only [newRun, oldRun, oldAnswers] using hRunPrefix'
  have hwit :=
    witness_checks_of_repaired_block
      hQ a hw hi u (by simpa only [oldRun, oldAnswers] using hWu) q m rfl rfl hvafter hvprefix
      hblocksPrefixV hblockCurrentV hRunPrefixV
  have hall : (List.range newRun.2.length).all (fun j =>
      !(v.getD j false) || W (newRun.2.getD j [],
        (v.drop (q + 1 + j * m)).take
          (p.eval (newRun.2.getD j []).length))) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj' : j < newRun.2.length := List.mem_range.mp hj
    cases hbit : v.getD j false with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      have hj'' : j < (runWithAnswers (program a) (v.take q)).2.length := by
        simpa only [newRun, hvtake] using hj'
      simpa only [newRun, hvtake] using hwit j hj'' hbit
  have hvwordWidth : v.length = checkerWidth p q := by
    simpa [checkerWidth, q, m] using hvlen
  have haccepted : checker program W p Q (a, v) = true := by
    simp only [checker, Bool.and_eq_true]
    constructor
    · constructor
      · change decide (v.length = checkerWidth p (Q a)) = true
        exact decide_eq_true hvwordWidth
      · apply beq_iff_eq.mpr
        change (runWithAnswers (program a) (v.take q)).1 = v.getD q false
        rw [hvtake]
        exact hvout.symm
    · change (List.range (runWithAnswers (program a) (v.take q)).2.length).all
        (fun j => !(v.getD j false) || W ((runWithAnswers (program a) (v.take q)).2.getD j [],
          (v.drop (q + 1 + j * m)).take
            (p.eval ((runWithAnswers (program a) (v.take q)).2.getD j []).length))) = true
      rw [hvtake]
      exact hall
  have hvprefix? : ∀ j < i, v[j]? = w[j]? := by
    intro j hj
    have hjv : j < v.length := by rw [hvlen]; omega
    have hjw : j < w.length := by omega
    have hval : v[j] = w[j] := by
      rw [← List.getD_eq_getElem _ _ hjv, ← List.getD_eq_getElem _ _ hjw]
      exact hvprefix j hj
    have hv? : v[j]? = some v[j] := (List.getElem?_eq_some_iff).mpr ⟨hjv, rfl⟩
    have hw? : w[j]? = some w[j] := (List.getElem?_eq_some_iff).mpr ⟨hjw, rfl⟩
    calc
      v[j]? = some v[j] := hv?
      _ = some w[j] := congrArg some hval
      _ = w[j]? := hw?.symm
  have hvbit? : v[i]? = some true := by
    have hiv : i < v.length := by rw [hvlen]; omega
    have hval : v[i] = true := by
      rw [← List.getD_eq_getElem _ _ hiv]
      exact hvbit
    calc
      v[i]? = some v[i] := (List.getElem?_eq_some_iff).mpr ⟨hiv, rfl⟩
      _ = some true := congrArg some hval
  exact ⟨v, haccepted, hvprefix?, hvbit?⟩

/-- A lexicographically maximal accepted checker word cannot answer a query negatively when that
query belongs to the oracle language. -/
private theorem not_mem_of_getD_false_of_isLexMaxWord {α : Type}
    {B : Set (List Bool)} {program : α → WordQueryComp Unit Bool}
    {W : List Bool × List Bool → Bool} {p : Polynomial ℕ}
    (hW : ∀ a, a ∈ B ↔ ∃ u : List Bool,
      u.length = p.eval (encBits a).length ∧ W (a, u) = true) {Q : α → ℕ}
    (hQ : ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (Q a) ∧
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q a)
        (OracleComp.interpret ProbOracleComp.query (program a)))
    (a : α) {w : List Bool}
    (hmax : IsLexMaxWord {w | checker program W p Q (a, w) = true} w) :
    ∀ i < (runWithAnswers (program a) (w.take (Q a))).2.length,
      w.getD i false = false →
      (runWithAnswers (program a) (w.take (Q a))).2.getD i [] ∈ B → False := by
  intro i hi hfalse hq
  let r := runWithAnswers (program a) (w.take (Q a))
  have hu_exists : ∃ u : List Bool,
      u.length = p.eval (r.2.getD i []).length ∧ W (r.2.getD i [], u) = true := by
    simpa only [encBits_apply] using (hW (r.2.getD i [])).mp hq
  obtain ⟨u, hu, hWu⟩ := hu_exists
  have hcheck : checker program W p Q (a, w) = true := hmax.1
  have hcheck' := hcheck
  simp only [checker, Bool.and_eq_true] at hcheck'
  have hlenw : w.length = checkerWidth p (Q a) := of_decide_eq_true hcheck'.1.1
  have hiQ : i < Q a := by
    have hcount := length_runWithAnswers_le (hQ a).1 (w.take (Q a))
    omega
  have hiw : i < w.length := by
    rw [hlenw, checkerWidth]
    omega
  have hwi : w[i]? = some false := by
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨hiw, ?_⟩
    rw [← List.getD_eq_getElem _ _ hiw]
    exact hfalse
  obtain ⟨w', hw', hprefix, hw'i⟩ :=
    exists_checker_word_with_true_answer
      hQ a hmax.1 hi u hu hWu
  exact false_of_isLexMaxWord_of_prefix_eq hmax hw'
    hprefix hw'i hwi

/-- Every positive answer used by an accepted checker word has a verifier witness and therefore
belongs to the oracle language. -/
private theorem mem_of_getD_true_of_checker {α : Type}
    {B : Set (List Bool)} {program : α → WordQueryComp Unit Bool}
    {W : List Bool × List Bool → Bool} {p : Polynomial ℕ}
    (hW : ∀ a, a ∈ B ↔ ∃ u : List Bool,
      u.length = p.eval (encBits a).length ∧ W (a, u) = true) {Q : α → ℕ}
    (hQ : ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (Q a) ∧
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q a)
        (OracleComp.interpret ProbOracleComp.query (program a)))
    (a : α) {w : List Bool} (hw : checker program W p Q (a, w) = true) :
    ∀ i < (runWithAnswers (program a) (w.take (Q a))).2.length,
      w.getD i false = true → (runWithAnswers (program a) (w.take (Q a))).2.getD i [] ∈ B := by
  classical
  let r := runWithAnswers (program a) (w.take (Q a))
  have hcheck := hw
  simp only [checker, Bool.and_eq_true] at hcheck
  have hlenw : w.length = checkerWidth p (Q a) := of_decide_eq_true hcheck.1.1
  intro i hi hbit
  have hcond := (List.all_eq_true.mp hcheck.2) i (List.mem_range.mpr hi)
  have htrueW : W (r.2.getD i [],
      (w.drop (Q a + 1 + i * p.eval (Q a))).take
        (p.eval (r.2.getD i []).length)) = true := by
    rw [hbit] at hcond
    simp only [Bool.not_true, Bool.false_or] at hcond
    simpa only [r] using hcond
  have hiQ : i < Q a := by
    have hcount := length_runWithAnswers_le (hQ a).1 (w.take (Q a))
    omega
  have hqmem : r.2.getD i [] ∈ r.2 := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  have hqbound : (r.2.getD i []).length ≤ Q a :=
    length_le_of_mem_runWithAnswers (hQ a).2 (w.take (Q a)) (r.2.getD i []) hqmem
  have hpoly : p.eval (r.2.getD i []).length ≤ p.eval (Q a) :=
    p.eval_mono hqbound
  let off := Q a + 1 + i * p.eval (Q a)
  let u := (w.drop off).take (p.eval (r.2.getD i []).length)
  have hblock : i * p.eval (Q a) + p.eval (r.2.getD i []).length ≤
      Q a * p.eval (Q a) := by
    calc
      i * p.eval (Q a) + p.eval (r.2.getD i []).length ≤
          i * p.eval (Q a) + p.eval (Q a) := Nat.add_le_add_left hpoly _
      _ = Nat.succ i * p.eval (Q a) := by simp [Nat.succ_mul]
      _ ≤ Q a * p.eval (Q a) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hiQ)
  have hroom : off + p.eval (r.2.getD i []).length ≤ w.length := by
    rw [hlenw, checkerWidth]
    dsimp [off]
    omega
  have huLen : u.length = p.eval (r.2.getD i []).length := by
    simp only [u, List.length_take, List.length_drop]
    rw [Nat.min_eq_left]
    omega
  have hcert : ∃ u : List Bool, u.length = p.eval (encBits (r.2.getD i [])).length ∧
      W (r.2.getD i [], u) = true := by
    refine ⟨u, ?_, ?_⟩
    · change u.length = p.eval (r.2.getD i []).length
      exact huLen
    · simpa [u, off] using htrueW
  exact (hW (r.2.getD i [])).2 hcert

/-- Krentel's lemma. Let `program a` with oracle `B` output `f a`, let `W` verify
`B` with witnesses of length exactly `p` of the length of the request, and let `Q a` bound the
number and the length of the requests of `program a`. Then among the words accepted by the
checker there is a lexicographically largest one, and its output bit is `f a`. -/
theorem exists_isLexMaxWord_checker {α : Type} {B : Set (List Bool)}
    {program : α → WordQueryComp Unit Bool} {f : α → Bool}
    (hf : ∀ a, Id.run (OracleComp.interpret (m := Id) (languageOracle B) (program a)) = f a)
    {W : List Bool × List Bool → Bool} {p : Polynomial ℕ}
    (hW : ∀ a, a ∈ B ↔ ∃ u : List Bool,
      u.length = p.eval (encBits a).length ∧ W (a, u) = true)
    {Q : α → ℕ}
    (hQ : ∀ a : α,
      ProbOracleComp.IsQueryBounded (OracleComp.interpret ProbOracleComp.query (program a))
        (Q a) ∧
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ Q a)
        (OracleComp.interpret ProbOracleComp.query (program a)))
    (a : α) :
    ∃ w : List Bool, IsLexMaxWord {w | checker program W p Q (a, w) = true} w ∧
      w[Q a]? = some (f a) := by
  classical
  let S : Set (List Bool) := {w | checker program W p Q (a, w) = true}
  obtain ⟨w₀, hw₀⟩ := exists_checker_eq_true hQ a
  have hS : S.Nonempty := ⟨w₀, by simpa [S] using hw₀⟩
  have hlen : ∀ w ∈ S, w.length = checkerWidth p (Q a) := by
    intro w hw
    simp only [S, Set.mem_ofPred_eq] at hw
    simp only [checker, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.1
  obtain ⟨w, hmax⟩ := exists_isLexMaxWord hS hlen
  have hmax' : IsLexMaxWord {w | checker program W p Q (a, w) = true} w := by
    simpa [S] using hmax
  refine ⟨w, hmax', ?_⟩
  let r := runWithAnswers (program a) (w.take (Q a))
  have hrlen : r.2.length ≤ Q a := by
    exact length_runWithAnswers_le (hQ a).1 _
  have hmaxNoFalse := not_mem_of_getD_false_of_isLexMaxWord hW hQ a hmax'
  have hnoFalsePositive := mem_of_getD_true_of_checker hW hQ a hmax'.1
  have hbits : ∀ i < r.2.length,
      w.getD i false = decide (r.2.getD i [] ∈ B) := by
    intro i hi
    have hnoFalse (hv : w.getD i false = false) (hb : r.2.getD i [] ∈ B) : False :=
      hmaxNoFalse i (by simpa [r] using hi) hv hb
    have hpositive (hv : w.getD i false = true) : r.2.getD i [] ∈ B :=
      hnoFalsePositive i (by simpa [r] using hi) hv
    by_cases hb : r.2.getD i [] ∈ B
    · cases hv : w.getD i false with
      | false => exact False.elim (hnoFalse hv hb)
      | true => simpa [hv, hb]
    · cases hv : w.getD i false with
      | false => simpa [hv, hb]
      | true => exact False.elim (hb (hpositive hv))
  have hlenw : w.length = checkerWidth p (Q a) := hlen w (by simpa [S] using hmax'.1)
  have hQlt : Q a < w.length := by
    rw [hlenw, checkerWidth]
    omega
  have htake (i : ℕ) (hi : i < r.2.length) :
      (w.take (Q a)).getD i false = w.getD i false := by
    have hiQ : i < Q a := by omega
    have hiTake : i < (w.take (Q a)).length := by
      simp only [List.length_take]
      omega
    have hiw : i < w.length := by omega
    rw [List.getD_eq_getElem _ _ hiTake, List.getD_eq_getElem _ _ hiw]
    simp
  have hcorrect : ∀ i < r.2.length,
      (w.take (Q a)).getD i false = decide (r.2.getD i [] ∈ B) := by
    intro i hi
    rw [htake i hi]
    exact hbits i hi
  have hrun := runWithAnswers_fst_of_forall B (program a) hcorrect
  have hrunf : r.1 = f a := by
    calc
      r.1 = Id.run (OracleComp.interpret (m := Id) (languageOracle B) (program a)) := by
        simpa [r] using hrun
      _ = f a := hf a
  have hout : r.1 = w.getD (Q a) false := by
    have hcheck := hmax'.1
    simp only [checker, Bool.and_eq_true] at hcheck
    have hbeq := hcheck.1.2
    simpa [r] using hbeq
  have hget : w.getD (Q a) false = f a := hout.symm.trans hrunf
  apply List.getElem?_eq_some_iff.mpr
  refine ⟨hQlt, ?_⟩
  rw [← List.getD_eq_getElem _ _ hQlt]
  exact hget

end Cslib.Complexity
