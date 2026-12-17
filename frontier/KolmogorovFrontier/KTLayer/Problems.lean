/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Kolmogorov.MKtP
public import CslibFrontier.Computability.Kolmogorov.MINKT
public import KolmogorovFrontier.Shared.RAMeasures
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import KolmogorovFrontier.KTLayer.Basic
import KolmogorovFrontier.KTLayer.Simulator

/-!
# `MKTP` and its oracle versions are in `NP`

A language is in `NP^A` if membership is witnessed by a polynomially long certificate accepted by a
polynomial-time oracle check that is sound and complete; this is the oracle analogue of the
witness characterization of `NP`. Checking that a program `p` with clock `t` describes `x` and that
`|p| + t ≤ s` takes `3 (|x| + 1)` per-bit runs, each polynomial-time with the oracle by the
simulator. Hence `MKTP ∈ NP`, `MKTP^A ∈ NP^A`, and `MINKT^A ∈ NP^A`.

## Main definitions

* `Cslib.Kolmogorov.ktCheck`: the check of a witness for `MKTP^A`.
* `Cslib.Kolmogorov.minktCheck`: the check of a witness for `MINKT^A`.

## Main results

* `Cslib.Complexity.mem_NPWithOracle_of_check`: oracle `NP` from a sound and complete oracle check.
* `Cslib.Kolmogorov.MKTP.mem_NP`, `Cslib.Kolmogorov.MKTPWith.mem_NPWithOracle`,
  `Cslib.Kolmogorov.MINKTWith.mem_NPWithOracle`.

## References

* E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*, SICOMP 35(6):1467–1493, 2006.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace Cslib.Complexity

open ComputableInPolyTime in
/-- A language with a sound and complete polynomial-time oracle check of polynomially long
certificates is in `NP^A`. -/
theorem mem_NPWithOracle_of_check {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}
    {A : Set (List Bool)} {L : Set α} {p : Polynomial ℕ}
    (D : Turing.MultiTapeTM.Decoder encW) {check : α × β → Bool}
    (hcheck : ComputableInPolyTimeWithOracle A check (encProd enc encW) encBool)
    (sound : ∀ a b, check (a, b) = true → a ∈ L)
    (complete : ∀ a ∈ L, ∃ b, check (a, b) = true ∧ (encW b).length ≤ p.eval (enc a).length) :
    L ∈ NPWithOracle A enc := by
  have hL : {a | ∃ b, check (a, b) = true} = L :=
    Set.ext fun a => ⟨fun ⟨b, hb⟩ => sound a b hb,
      fun ha => (complete a ha).imp fun _ => And.left⟩
  obtain ⟨_, _, hD⟩ := D.computable
  have hdecoder : ComputableInPolyTime D.decode encBits encW := hD.computableInPolyTime
  have hdecode : ComputableInPolyTime (fun x : α × List Bool => D.decode (undelimit x.2))
      (encProd enc encBits) encW :=
    hdecoder.comp (undelimit.comp (snd enc encBits))
  have hprep : ComputableInPolyTime (fun x : α × List Bool => (x.1, D.decode (undelimit x.2)))
      (encProd enc encBits) (encProd enc encW) := (fst enc encBits).prod hdecode
  have hguard : ComputableInPolyTime
      (fun x : α × List Bool => decide (delimit (encW (D.decode (undelimit x.2))) ++
        dropDelimited x.2 = x.2)) (encProd enc encBits) encBool :=
    decide_eq' (bitsAppend ((bitsFrame encW).comp hdecode)
      (dropDelimited.comp (snd enc encBits))) (snd enc encBits)
  have hpost : ComputableInPolyTime
      (fun pair : (α × List Bool) × Bool =>
        decide (delimit (encW (D.decode (undelimit pair.1.2))) ++
          dropDelimited pair.1.2 = pair.1.2) && pair.2)
      (encProd (encProd enc encBits) encBool) encBool :=
    bool_and' (hguard.comp (fst _ _)) (snd _ _)
  have hV : ComputableInPolyTimeWithOracle A (witnessVerifier D check) (encProd enc encBits)
      encBool :=
    (hcheck.preprocess hprep).map_with hpost
  apply Cslib.Complexity.mem_NPWithOracle.2
  refine ⟨2 * p + 1, witnessVerifier D check, hV, ?_⟩
  intro a
  rw [← hL]
  exact (isVerifier_witnessVerifier (p := p) (enc := enc) D (fun _ _ => Iff.rfl)
    (fun a b hb => by
      obtain ⟨b', hb', hlen⟩ := complete a (sound a b hb)
      exact ⟨b', hb', hlen⟩)) a

/-- If a list is polynomial-time computable and a test is polynomial-time with oracle `A`, then
whether all elements of the list pass the test is polynomial-time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_all {γ δ : Type} [Inhabited δ] {encIn : γ ↪ List Bool}
    {encD : δ ↪ List Bool} {A : Set (List Bool)} {list : γ → List δ} {test : γ × δ → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encD))
    (htest : ComputableInPolyTimeWithOracle A test (encProd encIn encD) encBool) :
    ComputableInPolyTimeWithOracle A (fun a => (list a).all fun d => test (a, d)) encIn
      encBool := by
  obtain ⟨prog, hP, hI⟩ := htest
  have hP : Cslib.Probability.IsOraclePPTOn (Operation := Unit) (encProd encIn encD) encBool
      (fun z => OracleComp.interpret ProbOracleComp.query (prog z)) := hP.isOraclePPTOn
  let stateEnc := encProd (encList encD) encBool
  let stepW (a : γ) (st : List δ × Bool) : WordQueryComp Unit (List δ × Bool) :=
    if st.1.length = 0 then pure st
    else (fun b => (st.1.tail, st.2 && b)) <$> prog (a, st.1.headD default)
  let step (a : γ) (st : List δ × Bool) : Cslib.Probability.FunctionOracleComp Unit
      (List δ × Bool) :=
    OracleComp.interpret ProbOracleComp.query (stepW a st)
  let count (a : γ) := (list a).length
  let initial (a : γ) : List δ × Bool := (list a, true)
  let progAll (a : γ) : WordQueryComp Unit Bool :=
    (fun s => s.2) <$> OracleComp.iterate (count a) (stepW a) (initial a)
  have hcount : ComputableInPolyTime count encIn encUnary := by
    dsimp [count]
    exact (ComputableInPolyTime.length_list encD).comp hlist
  have hinitial : ComputableInPolyTime initial encIn stateEnc := by
    dsimp [initial, stateEnc]
    exact hlist.prod (ComputableInPolyTime.const true)
  have hprep : ComputableInPolyTime
      (fun pair : γ × (List δ × Bool) => (pair.1, pair.2.1.headD default))
      (encProd encIn stateEnc) (encProd encIn encD) := by
    fun_prop
  have hpost : ComputableInPolyTime
      (fun q : (γ × (List δ × Bool)) × Bool => (q.1.2.1.tail, q.1.2.2 && q.2))
      (encProd (encProd encIn stateEnc) encBool) stateEnc := by
    fun_prop
  have hstep : Cslib.Probability.IsOraclePPTOn (Operation := Unit)
      (encProd encIn stateEnc) stateEnc
      (fun pair : γ × (List δ × Bool) => step pair.1 pair.2) := by
    have hyes : Cslib.Probability.IsOraclePPTOn (Operation := Unit)
        (encProd encIn stateEnc) stateEnc
        (fun pair : γ × (List δ × Bool) => pure pair.2) :=
      (ComputableInPolyTime.snd encIn stateEnc).isOraclePPTOn
    have hno : Cslib.Probability.IsOraclePPTOn (Operation := Unit)
        (encProd encIn stateEnc) stateEnc
        (fun pair : γ × (List δ × Bool) =>
          (fun b => (pair.2.1.tail, pair.2.2 && b)) <$>
            OracleComp.interpret ProbOracleComp.query
              (prog (pair.1, pair.2.1.headD default))) :=
      (hP.preprocess hprep).map_with
        (f := fun pair b => (pair.2.1.tail, pair.2.2 && b)) hpost
    refine Cslib.Probability.IsOraclePPTOn.ite
      (condition := fun pair : γ × (List δ × Bool) => pair.2.1.length = 0)
      (by fun_prop) hyes hno |>.congr ?_
    intro pair State oracle s
    dsimp [step, stepW]
    split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure]
  have hsize : PolyBounded (fun a => (encIn a).length)
      (fun a => 2 * (encList encD (list a)).length + 4) := by
    have hlen : PolyBounded (fun a => (encIn a).length)
        (fun a => (encList encD (list a)).length) := hlist.polyBounded_length
    exact PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) hlen) (PolyBounded.const 4)
  have hiterate := Cslib.Probability.IsOraclePPTOn.iterateWith_spec (Operation := Unit)
    (input := encIn) (stateEncoding := stateEnc) (count := count) (initial := initial)
    (step := step) hcount hinitial hstep (fun a i st => st.1 = (list a).drop i)
    (fun a => by simp [initial])
    (fun a i st hi hs next hn => by
      have hi' : i < (list a).length := by simpa [count] using hi
      have hdrop : (list a).drop i ≠ [] := by
        intro hd
        have hl := congrArg List.length hd
        simp only [List.length_drop, List.length_nil] at hl
        omega
      have hlen : ((list a).drop i).length ≠ 0 := by
        simp only [List.length_drop]
        omega
      dsimp [step, stepW] at hn
      rw [hs] at hn
      simp only [hlen, ↓reduceIte, OracleComp.interpret_map] at hn
      obtain ⟨b, hb, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hn
      simp only [List.tail_drop])
    (size := fun a => 2 * (encList encD (list a)).length + 4) hsize
    (fun a i st hi hs => by
      have hsub : (encList encD st.1).length ≤ (encList encD (list a)).length := by
        rw [hs]
        exact length_encList_sublist encD (List.drop_sublist i (list a))
      simp only [stateEnc, length_encProd, encBool_apply, List.length_singleton]
      omega)
  have hcert : Cslib.Probability.IsOraclePPTOn (Operation := Unit) encIn encBool (fun a =>
      OracleComp.interpret ProbOracleComp.query (progAll a)) := by
    simpa only [progAll, OracleComp.interpret_map, OracleComp.interpret_iterate] using
      hiterate.1.map (ComputableInPolyTime.snd (encList encD) encBool)
  refine ⟨progAll, hcert.isOraclePolyTimeOn, ?_⟩
  intro a
  have hstepA (st : List δ × Bool) :
      OracleComp.interpret (m := Id) (languageOracle A) (stepW a st) =
        if st.1.length = 0 then st else (st.1.tail, st.2 && test (a, st.1.headD default)) := by
    dsimp [stepW]
    by_cases h : st.1.length = 0
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, ↓reduceIte, OracleComp.interpret_map]
      rw [hI]
      rfl
  let f (st : List δ × Bool) :=
    OracleComp.interpret (m := Id) (languageOracle A) (stepW a st)
  have hloop (l : List δ) (b : Bool) :
      f^[l.length] (l, b) = ([], b && l.all (fun d => test (a, d))) := by
    induction l generalizing b with
    | nil => simp [f]
    | cons d l ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have hf : f (d :: l, b) = (l, b && test (a, d)) := by
        have hne : (d :: l).length ≠ 0 := by simp
        simpa [f, hne] using hstepA (d :: l, b)
      rw [hf, ih]
      simp [List.all_cons, Bool.and_assoc]
  simp only [progAll, OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  change (fun s : List δ × Bool => s.2) (f^[count a] (initial a)) = _
  have hh := hloop (list a) true
  simpa only [count, initial, Bool.true_and] using congrArg (fun s : List δ × Bool => s.2) hh

end Cslib.Complexity

namespace Cslib.Kolmogorov

/-- The per-bit test of a witness `(p, t)` for an instance `(x, s)` at the query `(j, b)`: the
run of `p` with oracle `A` answers within `t` steps, and correctly. -/
noncomputable def ktTest (A : Set (List Bool))
    (z : (MKtPInstance × (List Bool × ℕ)) × (ℕ × Option Bool)) : Bool :=
  decide (raAccept A [] z.1.2.1 z.2.1 z.2.2 z.1.2.2 =
    some (decide (z.1.1.word[z.2.1]? = z.2.2)))

/-- The check of a witness `(p, t)` for an instance `(x, s)` of `MKTP^A`: `|p| + t ≤ s` and all
per-bit tests at `j ≤ |x|` and the three candidate symbols pass. -/
noncomputable def ktCheck (A : Set (List Bool)) (z : MKtPInstance × (List Bool × ℕ)) : Bool :=
  decide (z.2.1.length + z.2.2 ≤ z.1.threshold) &&
    (List.range (z.1.word.length + 1)).all fun j =>
      ([none, some false, some true] : List (Option Bool)).all fun b => ktTest A (z, (j, b))

/-- The check accepts `(p, t)` iff `p` describes `x` within `t` steps with oracle `A` and
`|p| + t ≤ s`. -/
theorem ktCheck_eq_true_iff {A : Set (List Bool)} {i : MKtPInstance} {p : List Bool} {t : ℕ} :
    ktCheck A (i, (p, t)) = true ↔ RAGood A [] p i.word t ∧ p.length + t ≤ i.threshold := by
  simp only [ktCheck, ktTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, RAGood]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj b => ?_, h1⟩
    exact h2 j (by omega) b (by cases b with
      | none => simp
      | some v => cases v <;> simp)
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun j hj b _ => h1 j (by omega) b⟩

/-- The check under the empty oracle is polynomial-time computable. -/
theorem computableInPolyTime_ktCheck :
    ComputableInPolyTime (ktCheck ∅) (encProd encMKtP (encProd encBits encUnary)) encBool := by
  let encIn := encProd encMKtP (encProd encBits encUnary)
  have hwordLength : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.1.word.length) encIn encUnary := by
    fun_prop
  have hindices : ComputableInPolyTime
      (fun z : MKtPInstance × (List Bool × ℕ) => List.range (z.1.word.length + 1))
      encIn (encList encNat) := by
    exact (ComputableInPolyTime.range_binary).comp
      (ComputableInPolyTime.unary_add' hwordLength (ComputableInPolyTime.const 1))
  have hsymbols : ComputableInPolyTime
      (fun _ : (MKtPInstance × (List Bool × ℕ)) × ℕ =>
        ([none, some false, some true] : List (Option Bool)))
      (encProd encIn encNat) (encList (encSilentOption encBool)) :=
    ComputableInPolyTime.const _
  have htest : ComputableInPolyTime
      (fun q : ((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool =>
        ktTest ∅ (q.1.1, (q.1.2, q.2)))
      (encProd (encProd encIn encNat) (encSilentOption encBool)) encBool := by
    let encQuery := encProd (encProd encIn encNat) (encSilentOption encBool)
    have hrun := computableInPolyTime_raAccept
    have hprep : ComputableInPolyTime
        (fun q : ((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool =>
          ([], q.1.1.2.1, ((q.1.2, q.2), q.1.1.2.2))) encQuery
        (encProd encBits (encProd encBits
          (encProd (encProd encNat (encSilentOption encBool)) encUnary))) := by
      fun_prop
    have hrun := hrun.comp hprep
    have hrun : ComputableInPolyTime
        (fun q : ((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool =>
          raAccept ∅ [] q.1.1.2.1 q.1.2 q.2 q.1.1.2.2)
        encQuery (encSilentOption encBool) := by
      simpa only [Function.comp_def] using hrun
    have hwordLength : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.1.1.word.length)
        (encProd encQuery (encSilentOption encBool)) encUnary := by
      fun_prop
    have hindex : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.2)
        (encProd encQuery (encSilentOption encBool)) encNat := by
      fun_prop
    have hindex' := ComputableInPolyTime.binary_min_unary' hwordLength hindex
    have hword : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.1.1.word)
        (encProd encQuery (encSilentOption encBool)) encBits := by
      fun_prop
    have hlookup := ComputableInPolyTime.bitsGetElem? hword hindex'
    have hlookup' : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.1.1.word[q.1.1.2]?)
        (encProd encQuery (encSilentOption encBool)) (encSilentOption encBool) := by
      refine hlookup.of_enc_eq fun q => ?_
      by_cases hj : q.1.1.2 < q.1.1.1.1.word.length
      · rw [Nat.min_eq_right (Nat.le_of_lt hj)]
      · have hj' : q.1.1.1.1.word.length ≤ q.1.1.2 := Nat.not_lt.mp hj
        rw [Nat.min_eq_left hj', List.getElem?_eq_none (Nat.le_refl _),
          List.getElem?_eq_none hj']
    have hbit : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          decide (q.1.1.1.1.word[q.1.1.2]? = q.1.2))
        (encProd encQuery (encSilentOption encBool)) encBool :=
      ComputableInPolyTime.decide_eq' hlookup' (by fun_prop)
    have hsome := (ComputableInPolyTime.optionSome encBool).comp hbit
    have hpost : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          decide (q.2 = some (decide (q.1.1.1.1.word[q.1.1.2]? = q.1.2))))
        (encProd encQuery (encSilentOption encBool)) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) hsome
    have hrunPair : ComputableInPolyTime
        (fun q : ((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool =>
          (q, raAccept ∅ [] q.1.1.2.1 q.1.2 q.2 q.1.1.2.2))
        encQuery (encProd encQuery (encSilentOption encBool)) :=
      (ComputableInPolyTime.id').prod hrun
    simpa only [ktTest, Function.comp_def] using hpost.comp hrunPair
  have hinner := ComputableInPolyTime.allWith htest (ComputableInPolyTime.id') hsymbols
  have hAll : ComputableInPolyTime
      (fun z : MKtPInstance × (List Bool × ℕ) =>
        (List.range (z.1.word.length + 1)).all fun j =>
          ([none, some false, some true] : List (Option Bool)).all fun b =>
            ktTest ∅ (z, (j, b))) encIn encBool := by
    exact ComputableInPolyTime.allWith hinner (ComputableInPolyTime.id') hindices
  have hplen : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.2.1.length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (by fun_prop)
  have htime : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.2.2) encIn encUnary := by
    fun_prop
  have hthreshold : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.1.threshold) encIn encUnary := by
    fun_prop
  have hbound : ComputableInPolyTime
      (fun z : MKtPInstance × (List Bool × ℕ) =>
        decide (z.2.1.length + z.2.2 ≤ z.1.threshold)) encIn encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_add' hplen htime) hthreshold
  have hpost : ComputableInPolyTime
      (fun q : (MKtPInstance × (List Bool × ℕ)) × Bool =>
        decide (q.1.2.1.length + q.1.2.2 ≤ q.1.1.threshold) && q.2)
      (encProd encIn encBool) encBool := by
    exact ComputableInPolyTime.bool_and'
      (hbound.comp (ComputableInPolyTime.fst encIn encBool))
      (ComputableInPolyTime.snd encIn encBool)
  have hfinal := hpost.comp ((ComputableInPolyTime.id').prod hAll)
  have hfun : (fun z : MKtPInstance × (List Bool × ℕ) =>
      decide (z.2.1.length + z.2.2 ≤ z.1.threshold) &&
        (List.range (z.1.word.length + 1)).all fun j =>
          ([none, some false, some true] : List (Option Bool)).all fun b =>
            ktTest ∅ (z, (j, b))) = ktCheck ∅ := by
    funext z
    rfl
  rw [← hfun]
  exact hfinal

/-- The check with oracle `A` is polynomial-time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_ktCheck (A : Set (List Bool)) :
    Cslib.Complexity.ComputableInPolyTimeWithOracle A (ktCheck A)
      (encProd encMKtP (encProd encBits encUnary)) encBool := by
  let encIn := encProd encMKtP (encProd encBits encUnary)
  have hwordLength : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.1.word.length) encIn encUnary := by
    fun_prop
  have hindices : ComputableInPolyTime
      (fun z : MKtPInstance × (List Bool × ℕ) => List.range (z.1.word.length + 1))
      encIn (encList encNat) := by
    exact (ComputableInPolyTime.range_binary).comp
      (ComputableInPolyTime.unary_add' hwordLength (ComputableInPolyTime.const 1))
  have hsymbols : ComputableInPolyTime
      (fun _ : (MKtPInstance × (List Bool × ℕ)) × ℕ =>
        ([none, some false, some true] : List (Option Bool)))
      (encProd encIn encNat) (encList (encSilentOption encBool)) :=
    ComputableInPolyTime.const _
  have htest : Cslib.Complexity.ComputableInPolyTimeWithOracle A
      (fun q : ((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool =>
        ktTest A (q.1.1, (q.1.2, q.2)))
      (encProd (encProd encIn encNat) (encSilentOption encBool)) encBool := by
    have hrun := computableInPolyTimeWithOracle_raAccept A
    have hprep : ComputableInPolyTime
        (fun q : ((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool =>
          ([], q.1.1.2.1, ((q.1.2, q.2), q.1.1.2.2)) )
        (encProd (encProd encIn encNat) (encSilentOption encBool))
        (encProd encBits (encProd encBits
          (encProd (encProd encNat (encSilentOption encBool)) encUnary))) := by
      fun_prop
    have hrun := hrun.preprocess hprep
    have hwordLength : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.1.1.word.length)
        (encProd (encProd (encProd encIn encNat) (encSilentOption encBool))
          (encSilentOption encBool)) encUnary := by
      fun_prop
    have hindex : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.2)
        (encProd (encProd (encProd encIn encNat) (encSilentOption encBool))
          (encSilentOption encBool)) encNat := by
      fun_prop
    have hindex' := ComputableInPolyTime.binary_min_unary' hwordLength hindex
    have hword : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.1.1.word)
        (encProd (encProd (encProd encIn encNat) (encSilentOption encBool))
          (encSilentOption encBool)) encBits := by
      fun_prop
    have hlookup := ComputableInPolyTime.bitsGetElem? hword hindex'
    have hlookup' : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          q.1.1.1.1.word[q.1.1.2]?)
        (encProd (encProd (encProd encIn encNat) (encSilentOption encBool))
          (encSilentOption encBool)) (encSilentOption encBool) := by
      refine hlookup.of_enc_eq fun q => ?_
      by_cases hj : q.1.1.2 < q.1.1.1.1.word.length
      · rw [Nat.min_eq_right (Nat.le_of_lt hj)]
      · have hj' : q.1.1.1.1.word.length ≤ q.1.1.2 := Nat.not_lt.mp hj
        rw [Nat.min_eq_left hj', List.getElem?_eq_none (Nat.le_refl _),
          List.getElem?_eq_none hj']
    have hbit : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          decide (q.1.1.1.1.word[q.1.1.2]? = q.1.2))
        (encProd (encProd (encProd encIn encNat) (encSilentOption encBool))
          (encSilentOption encBool)) encBool :=
      ComputableInPolyTime.decide_eq' hlookup' (by fun_prop)
    have hsome := (ComputableInPolyTime.optionSome encBool).comp hbit
    have hpost : ComputableInPolyTime
        (fun q : (((MKtPInstance × (List Bool × ℕ)) × ℕ) × Option Bool) × Option Bool =>
          decide (q.2 = some (decide (q.1.1.1.1.word[q.1.1.2]? = q.1.2))))
        (encProd (encProd (encProd encIn encNat) (encSilentOption encBool))
          (encSilentOption encBool)) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) hsome
    simpa only [ktTest] using hrun.map_with
      (g := fun q r => decide (r = some (decide (q.1.1.1.word[q.1.2]? = q.2)))) hpost
  have hinner := Cslib.Complexity.computableInPolyTimeWithOracle_all hsymbols htest
  have hAll : Cslib.Complexity.ComputableInPolyTimeWithOracle A
      (fun z : MKtPInstance × (List Bool × ℕ) =>
        (List.range (z.1.word.length + 1)).all fun j =>
          ([none, some false, some true] : List (Option Bool)).all fun b =>
            ktTest A (z, (j, b))) encIn encBool := by
    simpa only [Function.comp_def] using
      (Cslib.Complexity.computableInPolyTimeWithOracle_all hindices hinner)
  have hplen : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.2.1.length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (by fun_prop)
  have htime : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.2.2) encIn encUnary := by
    fun_prop
  have hthreshold : ComputableInPolyTime (fun z : MKtPInstance × (List Bool × ℕ) =>
      z.1.threshold) encIn encUnary := by
    fun_prop
  have hbound : ComputableInPolyTime
      (fun z : MKtPInstance × (List Bool × ℕ) =>
        decide (z.2.1.length + z.2.2 ≤ z.1.threshold)) encIn encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_add' hplen htime) hthreshold
  have hpost : ComputableInPolyTime
      (fun q : (MKtPInstance × (List Bool × ℕ)) × Bool =>
        decide (q.1.2.1.length + q.1.2.2 ≤ q.1.1.threshold) && q.2)
      (encProd encIn encBool) encBool := by
    exact ComputableInPolyTime.bool_and'
      (hbound.comp (ComputableInPolyTime.fst encIn encBool))
      (ComputableInPolyTime.snd encIn encBool)
  exact hAll.map_with
    (g := fun z r => decide (z.2.1.length + z.2.2 ≤ z.1.threshold) && r) hpost

/-- `MKTP ∈ NP`. -/
theorem MKTP.mem_NP : MKTP ∈ Cslib.Complexity.NP encMKtP := by
  apply Cslib.Complexity.mem_NP_of_check
    (D := Turing.MultiTapeTM.Decoder.pair .bits .unary)
    (p := 2 * Polynomial.X + 1) (check := ktCheck ∅)
  · exact computableInPolyTime_ktCheck
  · intro i w hw
    rw [ktCheck_eq_true_iff] at hw
    rw [mem_MKTPWith_iff]
    exact ⟨w.1, w.2, hw.1, hw.2⟩
  · intro i hi
    rw [mem_MKTPWith_iff] at hi
    obtain ⟨p, t, hgood, hbound⟩ := hi
    refine ⟨(p, t), (ktCheck_eq_true_iff).2 ⟨hgood, hbound⟩, ?_⟩
    have hcert : (encProd encBits encUnary (p, t)).length = 2 * p.length + 1 + t := by
      simp
    have hinput : (encMKtP i).length = 2 * i.word.length + 1 + i.threshold := by
      simp [encMKtP_apply]
    rw [hcert, hinput]
    simp [Polynomial.eval_add, Polynomial.eval_mul]
    omega

/-- `MKTP^A ∈ NP^A`. -/
theorem MKTPWith.mem_NPWithOracle (A : Set (List Bool)) :
    MKTPWith A ∈ Cslib.Complexity.NPWithOracle A encMKtP := by
  refine Cslib.Complexity.mem_NPWithOracle_of_check
    (D := Decoder.pair .bits .unary) (check := ktCheck A)
    (p := 2 * Polynomial.X + 1) ?_ ?_ ?_
  · exact computableInPolyTimeWithOracle_ktCheck A
  · intro i w hw
    rcases w with ⟨p, t⟩
    change ktCheck A (i, (p, t)) = true at hw
    exact (mem_MKTPWith_iff).2 ⟨p, t, (ktCheck_eq_true_iff.mp hw).1,
      (ktCheck_eq_true_iff.mp hw).2⟩
  · intro i hi
    obtain ⟨p, t, hgood, hbound⟩ := (mem_MKTPWith_iff).mp hi
    refine ⟨(p, t), (ktCheck_eq_true_iff).2 ⟨hgood, hbound⟩, ?_⟩
    calc
      (encProd encBits encUnary (p, t)).length = 2 * p.length + 1 + t := by
        simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
      _ ≤ 2 * (encMKtP i).length + 1 := by
        have hsize : i.threshold + 1 ≤ (encMKtP i).length := by
          simp only [length_encProd, encMKtP_apply, encBits_apply, encUnary_apply,
            List.length_replicate]
          omega
        omega
      _ = (2 * Polynomial.X + 1).eval (encMKtP i).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X, Polynomial.eval_one]

/-- The check of a witness `q` for an instance `(x, t, s)` of `MINKT^A`: `|q| ≤ s` and the oracle
run of `q` outputs `x` within `t` steps. -/
noncomputable def minktCheck (A : Set (List Bool)) (z : MINKT.Instance × List Bool) : Bool :=
  decide (z.2.length ≤ z.1.size) &&
    decide (oracleUniversalTMRunFor A z.2 z.1.time = some z.1.string)

/-- `MINKT^A ∈ NP^A`. -/
theorem MINKTWith.mem_NPWithOracle (A : Set (List Bool)) :
    MINKTWith A ∈ Cslib.Complexity.NPWithOracle A MINKT.enc := by
  have hprep : ComputableInPolyTime (fun z : MINKT.Instance × List Bool =>
      (z.2, z.1.time)) (encProd MINKT.enc encBits) (encProd encBits encUnary) := by
    exact (ComputableInPolyTime.snd MINKT.enc encBits).prod
      (MINKT.Instance.computableInPolyTime_time.comp
        (ComputableInPolyTime.fst MINKT.enc encBits))
  have hrun :=
    (computableInPolyTimeWithOracle_oracleUniversalTMRunFor A).preprocess hprep
  let post : (MINKT.Instance × List Bool) → Option (List Bool) → Bool :=
    fun z r => decide (z.2.length ≤ z.1.size) && decide (r = some z.1.string)
  have hpost : ComputableInPolyTime
      (fun z : (MINKT.Instance × List Bool) × Option (List Bool) =>
        post z.1 z.2)
      (encProd (encProd MINKT.enc encBits) (encSilentOption encBits)) encBool := by
    have hfst : ComputableInPolyTime (fun z :
        (MINKT.Instance × List Bool) × Option (List Bool) => z.1)
        (encProd (encProd MINKT.enc encBits) (encSilentOption encBits))
        (encProd MINKT.enc encBits) :=
      ComputableInPolyTime.fst (encProd MINKT.enc encBits) (encSilentOption encBits)
    have hle : ComputableInPolyTime (fun z :
        (MINKT.Instance × List Bool) × Option (List Bool) =>
          decide (z.1.2.length ≤ z.1.1.size))
        (encProd (encProd MINKT.enc encBits) (encSilentOption encBits)) encBool := by
      have hlen := (ComputableInPolyTime.encoding_length encBits).comp
        ((ComputableInPolyTime.snd MINKT.enc encBits).comp hfst)
      have hsize := (MINKT.Instance.computableInPolyTime_size.comp
        (ComputableInPolyTime.fst MINKT.enc encBits)).comp hfst
      exact ComputableInPolyTime.unary_le.comp (hlen.prod hsize)
    have hopt : ComputableInPolyTime (fun z :
        (MINKT.Instance × List Bool) × Option (List Bool) => z.2)
        (encProd (encProd MINKT.enc encBits) (encSilentOption encBits))
        (encSilentOption encBits) :=
      ComputableInPolyTime.snd (encProd MINKT.enc encBits) (encSilentOption encBits)
    have hstring : ComputableInPolyTime (fun z :
        (MINKT.Instance × List Bool) × Option (List Bool) => z.1.1.string)
        (encProd (encProd MINKT.enc encBits) (encSilentOption encBits)) encBits :=
      (MINKT.Instance.computableInPolyTime_string.comp
        (ComputableInPolyTime.fst MINKT.enc encBits)).comp hfst
    have heq := ComputableInPolyTime.decide_eq' hopt
      ((ComputableInPolyTime.optionSome encBits).comp hstring)
    exact ComputableInPolyTime.bool_and' hle heq
  have hcheck' := Cslib.Complexity.ComputableInPolyTimeWithOracle.map_with
    (f := fun z : MINKT.Instance × List Bool =>
      oracleUniversalTMRunFor A z.2 z.1.time) (g := post) hrun hpost
  have hcheck : Cslib.Complexity.ComputableInPolyTimeWithOracle A (minktCheck A)
      (encProd MINKT.enc encBits) encBool := by
    exact hcheck'
  exact Cslib.Complexity.mem_NPWithOracle_of_check (p := Polynomial.X) Decoder.bits hcheck
    (fun i q h => by
      have hh : q.length ≤ i.size ∧ oracleUniversalTMRunFor A q i.time = some i.string := by
        simpa only [minktCheck, Bool.and_eq_true, decide_eq_true_eq] using h
      have hsize := hh.1
      have hrun := hh.2
      exact mem_MINKTWith_iff.mpr ⟨q, by simp [hrun], hsize⟩)
    (fun i hi => by
      obtain ⟨q, hmem, hsize⟩ := mem_MINKTWith_iff.mp hi
      have hrun : oracleUniversalTMRunFor A q i.time = some i.string := by
        simpa only [Option.mem_def] using hmem
      refine ⟨q, ?_, ?_⟩
      · simp [minktCheck, hsize, hrun]
      · simpa only [encBits_apply, Polynomial.eval_X] using
          hsize.trans (MINKT.size_le_length_enc i))

end Cslib.Kolmogorov
