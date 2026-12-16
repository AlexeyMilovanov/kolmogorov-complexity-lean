/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import KolmogorovFrontier.Shared.RandomAccess
public import KolmogorovFrontier.Shared.RAMeasures
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Nat.Bits

/-!
# Basic properties of random-access Kolmogorov complexity `KT`

Programs are changed in place, bit for bit, to switch off the oracle or the condition channel of the
random-access description they decode to; hence an oracle and a random-access condition never
increase `KT`. Fewer than `2 ^ s` words have `KT ≤ s`. Since the index `j` of a per-bit query is
read sequentially, a run of `t` steps sees only the `t` lowest bits of `j`, so a program valid at
time `t` describes a word shorter than `2 ^ (t + 1)`, and `⌊log₂ |x|⌋ ≤ KT(x)` with no additive
constant. An explicit literal random-access machine, which looks up the queried bit of its data,
gives `KT(x) ≤ |x| + 5 · size |x| + c`. Per-bit Levin complexity is at most `KT`.

## Main definitions

* `Cslib.Kolmogorov.replaceCode`: length-preserving replacement of code bits.
* `Cslib.Kolmogorov.replaceAfterFrame`: replacement of the suffix after the first frame.
* `Cslib.Kolmogorov.clearOracleProg`, `Cslib.Kolmogorov.clearCondProg`: programs with a flag
  cleared in place.
* `Turing.MultiTapeTM.Universal.literalRA`, `Cslib.Kolmogorov.literalProg`: the literal
  random-access machine and the literal program of a word.

## Main results

* `Cslib.Kolmogorov.KTWith_le_KTWith_empty`, `Cslib.Kolmogorov.KTWith_le_KT`: flag monotonicity.
* `Cslib.Kolmogorov.encard_setOf_KTWith_le_lt`: counting.
* `Cslib.Kolmogorov.length_lt_two_pow_of_raGood`, `Cslib.Kolmogorov.log_length_le_KTWith`:
  `⌊log₂ |x|⌋ ≤ KT(x)`.
* `Cslib.Kolmogorov.exists_KT_le_length_add_log`: `KT(x) ≤ |x| + 5 · size |x| + c`.
* `Cslib.Kolmogorov.raKtWith_le_KTWith`, `Cslib.Kolmogorov.exists_raTimeBoundedAtWith_lt_KTWith`:
  per-bit measures against `KT`.

## References

* E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*, SICOMP 35(6):1467–1493, 2006.
* E. Allender, *When Worlds Collide: Derandomization, Lower Bounds, and Kolmogorov Complexity*,
  FSTTCS 2001, LNCS 2245.
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- Replace the tagged code bits of a program `p` by the bits of `w`, one for one, leaving the
delimiter and the data untouched. -/
def replaceCode : List Bool → List Bool → List Bool
  | true :: _ :: v, c :: w => true :: c :: replaceCode v w
  | p, _ => p

/-- Keep the first frame of `p` and replace what follows its delimiter by `u`. -/
def replaceAfterFrame : List Bool → List Bool → List Bool
  | true :: b :: v, u => true :: b :: replaceAfterFrame v u
  | false :: _, u => false :: u
  | p, _ => p

/-- `replaceCode` preserves the length. -/
theorem length_replaceCode (p w : List Bool) : (replaceCode p w).length = p.length := by
  induction p using List.twoStepInduction generalizing w with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c v ih ih' =>
    cases b with
    | false => rfl
    | true =>
      cases w with
      | nil => rfl
      | cons d w =>
        simp only [replaceCode, List.length_cons]
        rw [ih]

/-- `replaceCode` does not change the data of a program. -/
theorem dropDelimited_replaceCode (p w : List Bool) :
    Cslib.Encoding.dropDelimited (replaceCode p w) = Cslib.Encoding.dropDelimited p := by
  induction p using List.twoStepInduction generalizing w with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c v ih ih' =>
    cases b with
    | false => rfl
    | true =>
      cases w with
      | nil => rfl
      | cons c' w =>
        simp only [replaceCode, Cslib.Encoding.dropDelimited_true_cons_cons, ih]

/-- If `w` has the length of the code of `p`, then the code of `replaceCode p w` is `w`. -/
theorem undelimit_replaceCode {p w : List Bool}
    (h : w.length = (Cslib.Encoding.undelimit p).length) :
    Cslib.Encoding.undelimit (replaceCode p w) = w := by
  induction p using List.twoStepInduction generalizing w with
  | nil =>
      simp only [Cslib.Encoding.undelimit_nil, List.length_nil] at h
      have hw : w = [] := List.length_eq_zero_iff.mp h
      subst w
      rfl
  | singleton b =>
      cases b with
      | false =>
          simp only [Cslib.Encoding.undelimit_false_cons, List.length_nil] at h
          have hw : w = [] := List.length_eq_zero_iff.mp h
          subst w
          rfl
      | true =>
          simp only [Cslib.Encoding.undelimit_true_nil, List.length_nil] at h
          have hw : w = [] := List.length_eq_zero_iff.mp h
          subst w
          rfl
  | cons_cons b c v ih ih' =>
      cases b with
      | false =>
          simp only [Cslib.Encoding.undelimit_false_cons, List.length_nil] at h
          have hw : w = [] := List.length_eq_zero_iff.mp h
          subst w
          rfl
      | true =>
          cases w with
          | nil =>
              simp only [List.length_nil, Cslib.Encoding.undelimit_true_cons_cons,
                List.length_cons] at h
              omega
          | cons d w =>
              simp only [replaceCode, Cslib.Encoding.undelimit_true_cons_cons]
              have h' : w.length = (Cslib.Encoding.undelimit v).length := by
                simp only [List.length_cons, Cslib.Encoding.undelimit_true_cons_cons,
                  List.length_cons] at h
                omega
              rw [ih h']

/-- `replaceAfterFrame` does not change the first frame. -/
theorem undelimit_replaceAfterFrame (p u : List Bool) :
    Cslib.Encoding.undelimit (replaceAfterFrame p u) = Cslib.Encoding.undelimit p := by
  induction p using List.twoStepInduction generalizing u with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c v ih ih' =>
      cases b with
      | false => simp [replaceAfterFrame]
      | true => simp [replaceAfterFrame, ih]

/-- Replacing the part after the first frame by `f` of it, with `f [] = []`, makes that part
equal to `f` of the old part. -/
theorem dropDelimited_replaceAfterFrame (p : List Bool) (f : List Bool → List Bool)
    (hf : f [] = []) :
    Cslib.Encoding.dropDelimited (replaceAfterFrame p (f (Cslib.Encoding.dropDelimited p))) =
      f (Cslib.Encoding.dropDelimited p) := by
  induction p using List.twoStepInduction with
  | nil => simp [replaceAfterFrame, hf]
  | singleton a => cases a <;> simp [replaceAfterFrame, hf]
  | cons_cons a b v ih _ =>
      cases a <;> simp [replaceAfterFrame, ih]

/-- `replaceAfterFrame` preserves the length when the new part has the length of the old one. -/
theorem length_replaceAfterFrame {p u : List Bool}
    (h : u.length = (Cslib.Encoding.dropDelimited p).length) :
    (replaceAfterFrame p u).length = p.length := by
  induction p using List.twoStepInduction generalizing u with
  | nil => rfl
  | singleton b =>
    cases b with
    | false =>
      simp only [replaceAfterFrame, List.length_cons,
        Cslib.Encoding.dropDelimited_false_cons, List.length_nil] at h ⊢
      omega
    | true => rfl
  | cons_cons b c v ih ih' =>
    cases b with
    | false =>
      simp only [replaceAfterFrame, List.length_cons,
        Cslib.Encoding.dropDelimited_false_cons] at h ⊢
      omega
    | true =>
      simp only [replaceAfterFrame, List.length_cons,
        Cslib.Encoding.dropDelimited_true_cons_cons] at h ⊢
      have hlen := ih h
      omega

end Cslib.Kolmogorov

namespace Turing.MultiTapeTM.Universal

/-- Change a leading `true, true` into `true, false`; other words are unchanged. -/
def clearHead : List Bool → List Bool
  | true :: true :: r => true :: false :: r
  | w => w

/-- Clear, in place, the oracle flag of a code word of a random-access description. -/
def clearOracleCode (w : List Bool) : List Bool := clearHead w

/-- Clear, in place, the condition flag of a code word of a random-access description. -/
def clearCondCode (w : List Bool) : List Bool :=
  Cslib.Kolmogorov.replaceAfterFrame w (clearHead (Cslib.Encoding.dropDelimited w))

/-- The decoder of random-access descriptions, field by field. -/
theorem decodeRADesc_eq (w : List Bool) :
    decodeRADesc w =
      ⟨(Cslib.Encoding.undelimit w).headD false,
       (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w)).headD false,
       (Turing.MultiTapeTM.Decoder.list (.pair keyDecoder raInstrDecoder)).decode
         (Cslib.Encoding.undelimit
           (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w))),
       decodeDesc (Cslib.Encoding.dropDelimited
         (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w)))⟩ := by
  rfl

/-- Clearing the oracle flag preserves the length of a code word. -/
theorem length_clearOracleCode (w : List Bool) : (clearOracleCode w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a w =>
      cases w with
      | nil => cases a <;> rfl
      | cons b w => cases a <;> cases b <;> rfl

/-- Clearing the condition flag preserves the length of a code word. -/
theorem length_clearCondCode (w : List Bool) : (clearCondCode w).length = w.length := by
  unfold clearCondCode
  have hclear : ∀ v : List Bool, (clearHead v).length = v.length := by
    intro v
    induction v using List.twoStepInduction with
    | nil => rfl
    | singleton b => cases b <;> rfl
    | cons_cons b c r ih ih' => cases b <;> cases c <;> rfl
  exact Cslib.Kolmogorov.length_replaceAfterFrame
    (p := w) (u := clearHead (Cslib.Encoding.dropDelimited w)) (hclear _)

/-- The code word with the oracle flag cleared decodes to the same description with the oracle
flag off. -/
theorem decodeRADesc_clearOracleCode (w : List Bool) :
    decodeRADesc (clearOracleCode w) = { decodeRADesc w with useOracle := false } := by
  have hhead : (Cslib.Encoding.undelimit (clearHead w)).head?.getD false = false := by
    cases w with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => cases a <;> rfl
      | cons b rest =>
        cases a with
        | false => rfl
        | true => cases b <;> rfl
  have hdrop : Cslib.Encoding.dropDelimited (clearHead w) =
      Cslib.Encoding.dropDelimited w := by
    cases w with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => cases a <;> rfl
      | cons b rest =>
        cases a with
        | false => rfl
        | true => cases b <;> rfl
  simp [clearOracleCode, decodeRADesc_eq, hhead, hdrop]

/-- The code word with the condition flag cleared decodes to the same description with the
condition flag off. -/
theorem decodeRADesc_clearCondCode (w : List Bool) :
    decodeRADesc (clearCondCode w) = { decodeRADesc w with useCond := false } := by
  have hflag (v : List Bool) :
      (Cslib.Encoding.undelimit (clearHead v)).headD false = false := by
    cases v with
    | nil => rfl
    | cons b v =>
      cases b with
      | false => rfl
      | true =>
        cases v with
        | nil => rfl
        | cons c v => cases c <;> simp [clearHead]
  have hdrop (v : List Bool) :
      Cslib.Encoding.dropDelimited (clearHead v) = Cslib.Encoding.dropDelimited v := by
    cases v with
    | nil => rfl
    | cons b v =>
      cases b with
      | false => rfl
      | true =>
        cases v with
        | nil => rfl
        | cons c v => cases c <;> simp [clearHead]
  have hfirst : Cslib.Encoding.undelimit (clearCondCode w) =
      Cslib.Encoding.undelimit w := by
    change Cslib.Encoding.undelimit
      (Cslib.Kolmogorov.replaceAfterFrame w
        (clearHead (Cslib.Encoding.dropDelimited w))) = _
    exact Cslib.Kolmogorov.undelimit_replaceAfterFrame w _
  have hdrop1 : Cslib.Encoding.dropDelimited (clearCondCode w) =
      clearHead (Cslib.Encoding.dropDelimited w) := by
    change Cslib.Encoding.dropDelimited
      (Cslib.Kolmogorov.replaceAfterFrame w
        (clearHead (Cslib.Encoding.dropDelimited w))) = _
    exact Cslib.Kolmogorov.dropDelimited_replaceAfterFrame w clearHead rfl
  have hdrop2 : Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited
      (clearCondCode w)) = Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w) := by
    rw [hdrop1, hdrop]
  have hdrop3 : Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited
      (Cslib.Encoding.dropDelimited (clearCondCode w))) =
      Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited
        (Cslib.Encoding.dropDelimited w)) := by
    rw [hdrop2]
  rw [decodeRADesc_eq (clearCondCode w), decodeRADesc_eq w]
  simp only [RADesc.mk.injEq]
  constructor
  · rw [hfirst]
  constructor
  · rw [hdrop1]
    exact hflag (Cslib.Encoding.dropDelimited w)
  constructor
  · rw [hdrop2]
  · rw [hdrop3]

end Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The program `p` with the oracle flag of its description cleared in place. -/
def clearOracleProg (p : List Bool) : List Bool :=
  replaceCode p (Turing.MultiTapeTM.Universal.clearOracleCode (Cslib.Encoding.undelimit p))

/-- The program `p` with the condition flag of its description cleared in place. -/
def clearCondProg (p : List Bool) : List Bool :=
  replaceCode p (Turing.MultiTapeTM.Universal.clearCondCode (Cslib.Encoding.undelimit p))

/-- Clearing the oracle flag preserves the length of a program. -/
theorem length_clearOracleProg (p : List Bool) : (clearOracleProg p).length = p.length := by
  unfold clearOracleProg
  have hreplace : ∀ (p w : List Bool), (replaceCode p w).length = p.length := by
    intro p
    induction p using List.twoStepInduction with
    | nil => intro w; rfl
    | singleton b => intro w; cases b <;> rfl
    | cons_cons b c v ih ih' =>
      intro w
      cases b with
      | false => rfl
      | true =>
        cases w with
        | nil => rfl
        | cons d w =>
          simp only [replaceCode, List.length_cons]
          rw [ih]
  exact hreplace p _

/-- Clearing the condition flag preserves the length of a program. -/
theorem length_clearCondProg (p : List Bool) : (clearCondProg p).length = p.length := by
  exact length_replaceCode p _

/-- A description with the oracle flag switched off runs, with any oracle, as the original
description with the empty oracle. -/
theorem _root_.Turing.MultiTapeTM.Universal.RADesc.runFor_clearOracle
    (D : Turing.MultiTapeTM.Universal.RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) (t : ℕ) :
    ({ D with useOracle := false } : Turing.MultiTapeTM.Universal.RADesc).runFor d y A x t =
      D.runFor d y ∅ x t := by
  have hstep :
      ({ D with useOracle := false } : Turing.MultiTapeTM.Universal.RADesc).step d y A x =
        D.step d y ∅ x := by
    funext c
    classical
    cases hc : c.ordinary.state with
    | none => simp [Turing.MultiTapeTM.Universal.RADesc.step, hc]
    | some q =>
        let k := c.ordinary.key x q
        cases hf : D.extra.find? (fun p => p.1 = k) with
        | none => simp [Turing.MultiTapeTM.Universal.RADesc.step, hc, k, hf]
        | some e =>
            rcases e with ⟨key, instr⟩
            cases instr with
            | push ch b next =>
                simp [Turing.MultiTapeTM.Universal.RADesc.step, hc, k, hf]
            | submit ch onFalse onTrue onBlank =>
                cases ch <;>
                  simp [Turing.MultiTapeTM.Universal.RADesc.step, hc, k, hf]
  change
    (({ D with useOracle := false } : Turing.MultiTapeTM.Universal.RADesc).step d y A x)^[t]
        (({ D with useOracle := false } : Turing.MultiTapeTM.Universal.RADesc).init) =
      (D.step d y ∅ x)^[t] D.init
  rw [hstep]
  rfl

/-- A description with the condition flag switched off runs, with any condition, as the original
description with the empty condition. -/
theorem _root_.Turing.MultiTapeTM.Universal.RADesc.runFor_clearCond
    (D : Turing.MultiTapeTM.Universal.RADesc) (d y : List Bool) (A : Set (List Bool))
    (x : List ℕ) (t : ℕ) :
    ({ D with useCond := false } : Turing.MultiTapeTM.Universal.RADesc).runFor d y A x t =
      D.runFor d [] A x t := by
  classical
  let D' : Turing.MultiTapeTM.Universal.RADesc := { D with useCond := false }
  have hstep (c : Turing.MultiTapeTM.Universal.RAConfig) :
      D'.step d y A x c = D.step d [] A x c := by
    simp [Turing.MultiTapeTM.Universal.RADesc.step, D']
  have hfun : D'.step d y A x = D.step d [] A x := by
    funext c
    exact hstep c
  change (D'.step d y A x)^[t] D'.init = (D.step d [] A x)^[t] D.init
  rw [hfun]
  rfl

/-- Per-bit runs of the program with the oracle flag cleared, under any oracle, are the runs of
the original program under the empty oracle. -/
theorem raAccept_clearOracleProg (A : Set (List Bool)) (y p : List Bool) (j : ℕ)
    (b : Option Bool) (t : ℕ) :
    raAccept A y (clearOracleProg p) j b t = raAccept ∅ y p j b t := by
  let w := Cslib.Encoding.undelimit p
  let D := Turing.MultiTapeTM.Universal.decodeRADesc w
  let d := Cslib.Encoding.dropDelimited p
  have hcode : Cslib.Encoding.undelimit (clearOracleProg p) =
      Turing.MultiTapeTM.Universal.clearOracleCode w := by
    unfold clearOracleProg
    exact undelimit_replaceCode (p := p) (w := Turing.MultiTapeTM.Universal.clearOracleCode w)
      (by dsimp [w]; exact Turing.MultiTapeTM.Universal.length_clearOracleCode _)
  have hdata : Cslib.Encoding.dropDelimited (clearOracleProg p) = d := by
    dsimp [clearOracleProg, d]
    exact dropDelimited_replaceCode p _
  have hdesc : Turing.MultiTapeTM.Universal.decodeRADesc
      (Cslib.Encoding.undelimit (clearOracleProg p)) = {D with useOracle := false} := by
    rw [hcode]
    exact Turing.MultiTapeTM.Universal.decodeRADesc_clearOracleCode w
  simp only [raAccept, hdesc, hdata]
  rw [Turing.MultiTapeTM.Universal.RADesc.runFor_clearOracle]

/-- Per-bit runs of the program with the condition flag cleared, under any condition, are the
runs of the original program under the empty condition. -/
theorem raAccept_clearCondProg (A : Set (List Bool)) (y p : List Bool) (j : ℕ)
    (b : Option Bool) (t : ℕ) :
    raAccept A y (clearCondProg p) j b t = raAccept A [] p j b t := by
  let w := Cslib.Encoding.undelimit p
  let d := Cslib.Encoding.dropDelimited p
  have hw : (Turing.MultiTapeTM.Universal.clearCondCode w).length = w.length :=
    Turing.MultiTapeTM.Universal.length_clearCondCode w
  have hcode : Cslib.Encoding.undelimit (clearCondProg p) =
      Turing.MultiTapeTM.Universal.clearCondCode w := by
    unfold clearCondProg
    exact undelimit_replaceCode hw
  have hdata : Cslib.Encoding.dropDelimited (clearCondProg p) = d := by
    dsimp [clearCondProg, d]
    exact dropDelimited_replaceCode p _
  have hdesc : Turing.MultiTapeTM.Universal.decodeRADesc
      (Cslib.Encoding.undelimit (clearCondProg p)) =
        { Turing.MultiTapeTM.Universal.decodeRADesc w with useCond := false } := by
    rw [hcode]
    exact Turing.MultiTapeTM.Universal.decodeRADesc_clearCondCode w
  simp only [raAccept, hdata, hdesc]
  rw [Turing.MultiTapeTM.Universal.RADesc.runFor_clearCond]

/-- A description of `x` under the empty oracle gives, with the oracle flag cleared, a description
of `x` of the same length under any oracle. -/
theorem raGood_clearOracleProg {A : Set (List Bool)} {y p x : List Bool} {t : ℕ}
    (h : RAGood ∅ y p x t) : RAGood A y (clearOracleProg p) x t := by
  intro j hj b
  rw [raAccept_clearOracleProg]
  exact h j hj b

/-- A description of `x` under the empty condition gives, with the condition flag cleared, a
description of `x` of the same length under any condition. -/
theorem raGood_clearCondProg {A : Set (List Bool)} {y p x : List Bool} {t : ℕ}
    (h : RAGood A [] p x t) : RAGood A y (clearCondProg p) x t := by
  intro j hj b
  rw [raAccept_clearCondProg]
  exact h j hj b

/-- An oracle never increases `KT`: `KT^A(x | y) ≤ KT(x | y)`. -/
theorem KTWith_le_KTWith_empty (A : Set (List Bool)) (y x : List Bool) :
    KTWith A y x ≤ KTWith ∅ y x := by
  unfold KTWith
  refine iInf_mono fun t => ?_
  have hcomp : (raMethod A y).etimeBoundedComplexity t x ≤
      (raMethod ∅ y).etimeBoundedComplexity t x := by
    refine le_iInf₂ fun p hmem => ?_
    have hgood : RAGood ∅ y p x t := mem_raMethod_runFor_iff.mp hmem
    have hgood' : RAGood A y (clearOracleProg p) x t := raGood_clearOracleProg hgood
    have hmem' : x ∈ ((raMethod A y).run (clearOracleProg p)).runFor t :=
      mem_raMethod_runFor_iff.mpr hgood'
    calc
      (raMethod A y).etimeBoundedComplexity t x ≤ (clearOracleProg p).length :=
        DescriptionMethod.etimeBoundedComplexity_le_length hmem'
      _ = p.length := by simp [length_clearOracleProg]
  simpa [add_comm] using add_le_add_right hcomp (t : ℕ∞)

/-- A random-access condition never increases `KT`: `KT^A(x | y) ≤ KT^A(x)`. -/
theorem KTWith_le_KTWith_nil (A : Set (List Bool)) (y x : List Bool) :
    KTWith A y x ≤ KTWith A [] x := by
  simp only [KTWith]
  refine le_iInf fun t => ?_
  calc
    (⨅ t, (raMethod A y).etimeBoundedComplexity t x + (t : ℕ∞)) ≤
        (raMethod A y).etimeBoundedComplexity t x + (t : ℕ∞) := iInf_le _ t
    _ ≤ (raMethod A []).etimeBoundedComplexity t x + (t : ℕ∞) := by
      apply add_le_add_left
      unfold DescriptionMethod.etimeBoundedComplexity
      refine le_iInf₂ fun p hp => ?_
      have hp' : x ∈ ((raMethod A y).run (clearCondProg p)).runFor t :=
        (mem_raMethod_runFor_iff).mpr
          (raGood_clearCondProg (mem_raMethod_runFor_iff.mp hp))
      calc
        (⨅ p, ⨅ (_ : x ∈ ((raMethod A y).run p).runFor t), (p.length : ℕ∞)) ≤
            ((clearCondProg p).length : ℕ∞) := iInf₂_le (clearCondProg p) hp'
        _ = (p.length : ℕ∞) := congrArg (fun n : ℕ => (n : ℕ∞)) (length_clearCondProg p)

/-- `KT^A(x | y) ≤ KT(x)`. -/
theorem KTWith_le_KT (A : Set (List Bool)) (y x : List Bool) : KTWith A y x ≤ KT x := by
  simpa [KT] using
    (KTWith_le_KTWith_nil A y x).trans (KTWith_le_KTWith_empty A [] x)

/-- Counting: fewer than `2 ^ s` words have `KT^A(x | y) ≤ s`. -/
theorem encard_setOf_KTWith_le_lt (A : Set (List Bool)) (y : List Bool) (s : ℕ) :
    {x : List Bool | KTWith A y x ≤ (s : ℕ∞)}.encard < 2 ^ s := by
  classical
  let S : Set (List Bool) := {x : List Bool | KTWith A y x ≤ (s : ℕ∞)}
  have hcode : ∀ x ∈ S, ∃ p : List Bool, p.length < s ∧ ∃ t, RAGood A y p x t := by
    intro x hx
    obtain ⟨p, t, hgood, hbound⟩ := KTWith_le_natCast_iff.mp hx
    have ht : t ≠ 0 := by
      intro ht
      subst t
      exact not_raGood_zero A y p x hgood
    refine ⟨p, ?_, t, hgood⟩
    omega
  choose! π hπlen hπgood using hcode
  have hinj : Set.InjOn π S := by
    intro x hx x' hx' hπ
    obtain ⟨t, hgood⟩ := hπgood x hx
    obtain ⟨t', hgood'⟩ := hπgood x' hx'
    exact hgood.unique (hπ ▸ hgood')
  have hP : {p : List Bool | p.length < s}.encard + 1 = 2 ^ s :=
    Cslib.BitString.encard_setOf_length_lt_add_one s
  have hPne : {p : List Bool | p.length < s}.encard ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hP
    exact (ENat.top_ne_natCast (2 ^ s)) (by rw [hP]; push_cast; rfl)
  calc
    S.encard ≤ {p : List Bool | p.length < s}.encard :=
      Set.encard_le_encard_of_injOn (fun x hx => hπlen x hx) hinj
    _ < {p : List Bool | p.length < s}.encard + 1 :=
      ENat.lt_add_one_iff hPne |>.mpr le_rfl
    _ = 2 ^ s := hP

/-- The `i`-th binary digit of `n`, least significant first, is `n.testBit i`. -/
theorem getElem_bits (n i : ℕ) (h : i < n.bits.length) : n.bits[i] = n.testBit i := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp at h
  | bit b n hn ih =>
    simp only [Nat.bits_append_bit n b hn] at h ⊢
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem_cons_succ, Nat.testBit_bit_succ]
      exact ih i (by simpa using h)

/-- If `2 ^ (t + 1) ≤ n`, then `n - 2 ^ t` and `n` both have more than `t` binary digits and
agree on the `t` lowest ones. -/
theorem take_bits_sub_two_pow {n t : ℕ} (h : 2 ^ (t + 1) ≤ n) :
    t < (n - 2 ^ t).bits.length ∧ t < n.bits.length ∧
      (n - 2 ^ t).bits.take t = n.bits.take t := by
  have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by
    rw [pow_succ, Nat.mul_two]
  have hqle : 2 ^ t ≤ n := by omega
  have hsub : 2 ^ t ≤ n - 2 ^ t := by omega
  have hlenSub : t < (n - 2 ^ t).bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size.mpr hsub
  have hlenN : t < n.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size.mpr hqle
  refine ⟨hlenSub, hlenN, ?_⟩
  · apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left hlenSub.le, Nat.min_eq_left hlenN.le]
    · intro i hi hi'
      have hi_t : i < t := by
        simpa [List.length_take, Nat.min_eq_left hlenSub.le] using hi
      have hmod : (n - 2 ^ t) % 2 ^ t = n % 2 ^ t := by
        calc
          (n - 2 ^ t) % 2 ^ t = ((n - 2 ^ t) + 2 ^ t) % 2 ^ t := by
            rw [Nat.add_mod_right]
          _ = n % 2 ^ t := by rw [Nat.sub_add_cancel hqle]
      have htest := congrArg (fun m : ℕ => m.testBit i) hmod
      have hbit : (n - 2 ^ t).testBit i = n.testBit i := by
        simpa [Nat.testBit_mod_two_pow, hi_t]
          using htest
      rw [List.getElem_take, List.getElem_take]
      rw [getElem_bits _ _ (Nat.lt_of_lt_of_le hi_t hlenSub.le),
        getElem_bits _ _ (Nat.lt_of_lt_of_le hi_t hlenN.le)]
      exact hbit

/-- The first `2m` symbols of a framed word followed by anything are the tagged first `m`
symbols of the word. -/
theorem take_delimit_append (u v : List Bool) {m : ℕ} (hm : m ≤ u.length) :
    (Cslib.Encoding.delimit u ++ v).take (2 * m) = (u.take m).flatMap (fun β => [true, β]) := by
  let tag := fun w : List Bool => w.flatMap (fun β => [true, β])
  have htag_len : ∀ w : List Bool, (tag w).length = 2 * w.length := by
    intro w
    induction w with
    | nil => simp [tag]
    | cons b w ih => simp [tag, ih, Nat.mul_succ]
  have htake_len : (u.take m).length = m := by
    simp [List.length_take, Nat.min_eq_left hm]
  have hpre : (tag (u.take m)).length = 2 * m := by
    rw [htag_len, htake_len]
  have hsplit : tag (u.take m) ++ tag (u.drop m) = tag u := by
    dsimp [tag]
    rw [← List.flatMap_append, List.take_append_drop]
  change ((tag u ++ [false]) ++ v).take (2 * m) = tag (u.take m)
  rw [← hsplit]
  simp only [List.append_assoc]
  exact List.take_left' hpre

private theorem take_encRAInput_eq_groupPrefix (s : List Bool) {t : ℕ}
    (ht : t ≤ s.length) :
    (s.flatMap (fun β => [true, true, true, β])).take t =
      ((s.take t).flatMap (fun β => [true, true, true, β])).take t := by
  conv_lhs => rw [← List.take_append_drop t s]
  rw [List.flatMap_append]
  have hlen : t ≤ ((s.take t).flatMap (fun β => [true, true, true, β])).length := by
    simp [List.length_flatMap]
    omega
  exact List.take_append_of_le_length hlen

/-- The first `t` symbols of a per-bit input depend only on the `t` lowest bits of the index, if
the index has at least `t` bits. -/
theorem take_encRAInput_eq {j j' t : ℕ} (b : Option Bool) (d : List Bool)
    (hj : t ≤ j.bits.length) (hj' : t ≤ j'.bits.length)
    (htake : j.bits.take t = j'.bits.take t) :
    (encRAInput ((j, b), d)).take t = (encRAInput ((j', b), d)).take t := by
  have hgroup (k : ℕ) :
      encRAInput ((k, b), d) =
        k.bits.flatMap (fun β => [true, true, true, β]) ++ [true, false] ++
          (b.elim [] fun b' => [true, true, true, b']) ++ [false] ++ d := by
    cases b <;> simp [encRAInput, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encNat_apply, Turing.MultiTapeTM.encSilentOption,
      Turing.MultiTapeTM.encBool_apply, Turing.MultiTapeTM.encBits_apply,
      Cslib.Encoding.delimit, List.flatMap_append, List.flatMap_assoc]
  rw [hgroup j, hgroup j']
  have hprefix : (j.bits.flatMap (fun β => [true, true, true, β])).take t =
      (j'.bits.flatMap (fun β => [true, true, true, β])).take t := by
    rw [take_encRAInput_eq_groupPrefix j.bits hj,
      take_encRAInput_eq_groupPrefix j'.bits hj', htake]
  have hlen : t ≤ (j.bits.flatMap (fun β => [true, true, true, β])).length := by
    simp [List.length_flatMap]
    omega
  have hlen' : t ≤ (j'.bits.flatMap (fun β => [true, true, true, β])).length := by
    simp [List.length_flatMap]
    omega
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length hlen, List.take_append_of_le_length hlen']
  exact hprefix

/-- A per-bit run of `t` steps depends only on the `t` lowest bits of the index. -/
theorem raAccept_congr_take {A : Set (List Bool)} {y p : List Bool} {j j' t : ℕ}
    (b : Option Bool) (hj : t ≤ j.bits.length) (hj' : t ≤ j'.bits.length)
    (htake : j.bits.take t = j'.bits.take t) :
    raAccept A y p j b t = raAccept A y p j' b t := by
  let D := Turing.MultiTapeTM.Universal.decodeRADesc (Cslib.Encoding.undelimit p)
  let d := Cslib.Encoding.dropDelimited p
  let x := (encRAInput ((j, b), d)).map Turing.MultiTapeTM.Universal.eBit
  let x' := (encRAInput ((j', b), d)).map Turing.MultiTapeTM.Universal.eBit
  have hinput : x.take t = x'.take t := by
    change ((encRAInput ((j, b), d)).map Turing.MultiTapeTM.Universal.eBit).take t =
      ((encRAInput ((j', b), d)).map Turing.MultiTapeTM.Universal.eBit).take t
    rw [← List.map_take, ← List.map_take,
      take_encRAInput_eq b d hj hj' htake]
  have hrun : D.runFor d y A x t = D.runFor d y A x' t := by
    calc
      D.runFor d y A x t = D.runFor d y A (x.take t) t :=
        Turing.MultiTapeTM.Universal.RADesc.runFor_congr_take D d y A x t
      _ = D.runFor d y A (x'.take t) t := by rw [hinput]
      _ = D.runFor d y A x' t :=
        (Turing.MultiTapeTM.Universal.RADesc.runFor_congr_take D d y A x' t).symm
  simpa [raAccept, D, d, x, x'] using
    congrArg (fun c : Turing.MultiTapeTM.Universal.RAConfig =>
      if c.ordinary.state.isNone then
        some (decide (c.output = [Turing.MultiTapeTM.Universal.eBit true])) else none) hrun

/-- A program describing `x` within `t` steps describes a word shorter than `2 ^ (t + 1)`. -/
theorem length_lt_two_pow_of_raGood {A : Set (List Bool)} {y p x : List Bool} {t : ℕ}
    (h : RAGood A y p x t) : x.length < 2 ^ (t + 1) := by
  by_contra hn
  have hnlen : 2 ^ (t + 1) ≤ x.length := Nat.le_of_not_gt hn
  have hpow_pos : 0 < 2 ^ t := by positivity
  have hpow_lt : 2 ^ t < 2 ^ (t + 1) := by
    rw [pow_succ]
    omega
  have hpow_len : 2 ^ t < x.length := lt_of_lt_of_le hpow_lt hnlen
  let j := x.length - 2 ^ t
  have hjlt : j < x.length := by
    dsimp [j]
    omega
  have hjle : j ≤ x.length := Nat.le_of_lt hjlt
  have hbits := take_bits_sub_two_pow hnlen
  have hsame : raAccept A y p x.length none t = raAccept A y p j none t := by
    exact raAccept_congr_take none (Nat.le_of_lt hbits.2.1)
      (by simpa [j] using Nat.le_of_lt hbits.1)
      (by simpa [j] using hbits.2.2.symm)
  have hEnd : raAccept A y p x.length none t = some true := by
    simpa using h x.length le_rfl none
  have hInterior : raAccept A y p j none t = some false := by
    simpa [List.getElem?_eq_getElem hjlt] using h j hjle none
  have hbad : (some true : Option Bool) = some false := hEnd.symm.trans (hsame.trans hInterior)
  cases hbad

/-- `⌊log₂ |x|⌋ ≤ KT^A(x | y)`, with no additive constant. -/
theorem log_length_le_KTWith (A : Set (List Bool)) (y x : List Bool) :
    (Nat.log 2 x.length : ℕ∞) ≤ KTWith A y x := by
  by_cases htop : KTWith A y x = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hle : KTWith A y x ≤ (k : ℕ∞) := by
      rw [← hk]
    obtain ⟨p, t, hgood, hpt⟩ := (KTWith_le_natCast_iff).mp hle
    by_cases hx : x.length = 0
    · simp [hx]
    · have hlog : Nat.log 2 x.length < t + 1 :=
        Nat.log_lt_of_lt_pow hx (length_lt_two_pow_of_raGood hgood)
      have hlogle : Nat.log 2 x.length ≤ t := by omega
      have htk : t ≤ k := by omega
      calc
        (Nat.log 2 x.length : ℕ∞) ≤ (k : ℕ∞) :=
          Nat.cast_le.mpr (hlogle.trans htk)
        _ = KTWith A y x := hk

end Cslib.Kolmogorov

namespace Turing.MultiTapeTM.Universal

/-- One transition without work tapes: in state `q` reading `a`, move the input head by `m`, emit
`o` and go to `q'`. -/
def litEntry (q : ℕ) (a : Option ℕ) (m : SignType) (o : Option ℕ) (q' : Option ℕ) :
    Key × Act :=
  (⟨q, a, []⟩, ⟨m, [], o, q'⟩)

/-- The ordinary part of the literal machine: it reads the index four input symbols per bit, then
the candidate symbol, and accepts in state `30`. -/
def literalBase : Desc where
  tapes := 0
  q₀ := 0
  table :=
    [litEntry 0 (some 1) .pos none (some 1),
     litEntry 1 (some 1) .pos none (some 2),
     litEntry 1 (some 0) .pos none (some 4),
     litEntry 2 (some 1) .pos none (some 3),
     litEntry 5 (some 0) .pos none (some 0),
     litEntry 5 (some 1) .pos none (some 0),
     litEntry 4 (some 0) .zero none (some 10),
     litEntry 4 (some 1) .pos none (some 6),
     litEntry 6 (some 1) .pos none (some 7),
     litEntry 7 (some 1) .pos none (some 8),
     litEntry 8 (some 0) .zero none (some 11),
     litEntry 8 (some 1) .zero none (some 12),
     litEntry 30 none .zero (some 1) none,
     litEntry 30 (some 0) .zero (some 1) none,
     litEntry 30 (some 1) .zero (some 1) none]

/-- Submit the `desc` buffer in state `e`, whatever the input symbol, branching to `onF`, `onT`,
`onB` on the answers `false`, `true`, blank. -/
def literalSubmit (e onF onT onB : ℕ) : List (Key × RAInstr) :=
  [none, some 0, some 1].map fun a => (⟨e, a, []⟩, RAInstr.submit .desc onF onT onB)

/-- The literal random-access machine: it pushes the bits of the index `j` onto the `desc` buffer,
reads the candidate symbol `b`, queries the `j`-th symbol of its data and accepts iff the answer
is `b`. -/
def literalRA : RADesc where
  useOracle := false
  useCond := false
  extra :=
    [(⟨3, some 0, []⟩, RAInstr.push .desc false 5),
     (⟨3, some 1, []⟩, RAInstr.push .desc true 5)] ++
    literalSubmit 10 31 31 30 ++ literalSubmit 11 30 31 31 ++ literalSubmit 12 31 30 31
  base := literalBase

end Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The literal program of `x`: the literal machine with `x` as its data. -/
def literalProg (x : List Bool) : List Bool :=
  Cslib.Encoding.delimit
    (Turing.MultiTapeTM.Universal.eRADesc Turing.MultiTapeTM.Universal.literalRA) ++ x

/-- The length of the literal program of `x` is `|x|` plus a constant. -/
theorem length_literalProg (x : List Bool) :
    (literalProg x).length =
      2 * (Turing.MultiTapeTM.Universal.eRADesc Turing.MultiTapeTM.Universal.literalRA).length
        + 1 + x.length := by
  simp [literalProg, Cslib.Encoding.length_delimit]

/-- Layout of the per-bit input word: four symbols per bit of the index, a separator, the
candidate symbol in four symbols (none for the end marker), a terminator, and the data. -/
theorem encRAInput_eq_groups (j : ℕ) (b : Option Bool) (d : List Bool) :
    encRAInput ((j, b), d) =
      j.bits.flatMap (fun β => [true, true, true, β]) ++ [true, false] ++
        (b.elim [] fun b' => [true, true, true, b']) ++ [false] ++ d := by
  cases b <;> simp [encRAInput, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encNat_apply, Turing.MultiTapeTM.encSilentOption,
    Turing.MultiTapeTM.encBool_apply, Turing.MultiTapeTM.encBits_apply,
    Cslib.Encoding.delimit, List.flatMap_append, List.flatMap_assoc]

/-- The encoded sequential input used by the literal-program proof. -/
private def raAccept_literalProg_input (x : List Bool) (j : ℕ) (b : Option Bool) : List ℕ :=
  (encRAInput ((j, b), x)).map Turing.MultiTapeTM.Universal.eBit

/-- A literal-machine configuration with its address stored on the description channel. -/
private def raAccept_literalProg_cfg (q : Option ℕ) (p : ℕ) (w : List Bool)
    (o : List ℕ) : Turing.MultiTapeTM.Universal.RAConfig where
  ordinary := ⟨q, p, []⟩
  buffers := fun ch => if ch = .desc then w else []
  output := o

/-- The encoded input exposes the two separator symbols immediately after the index groups. -/
private theorem raAccept_literalProg_input_separatorSymbols (x : List Bool) (j : ℕ)
    (b : Option Bool) :
    let s := j.bits.length
    Turing.MultiTapeTM.Universal.inputSymbol (raAccept_literalProg_input x j b) (4 * s + 1) =
        some (Turing.MultiTapeTM.Universal.eBit true) ∧
      Turing.MultiTapeTM.Universal.inputSymbol (raAccept_literalProg_input x j b) (4 * s + 2) =
        some (Turing.MultiTapeTM.Universal.eBit false) := by
  let s := j.bits.length
  let P := (j.bits.flatMap (fun β => [true, true, true, β])).map
    Turing.MultiTapeTM.Universal.eBit
  let S := (b.elim [] fun β => [true, true, true, β]).map Turing.MultiTapeTM.Universal.eBit ++
    [Turing.MultiTapeTM.Universal.eBit false] ++ x.map Turing.MultiTapeTM.Universal.eBit
  have hP : P.length = 4 * s := by
    simp [P, s, List.length_flatMap, mul_comm]
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  have hI : raAccept_literalProg_input x j b = P ++ [1, 0] ++ S := by
    simp [raAccept_literalProg_input, encRAInput_eq_groups, P, S, htrue, hfalse]
  rw [hI]
  have h : Turing.MultiTapeTM.Universal.inputSymbol (P ++ [1, 0] ++ S) (4 * s + 1) =
      some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol (P ++ [1, 0] ++ S) (4 * s + 2) = some 0 := by
    simp [Turing.MultiTapeTM.Universal.inputSymbol, show P.length = 4 * s by
      simpa using hP, List.drop_append]
  constructor
  · simpa [s, htrue] using h.1
  · simpa [s, hfalse] using h.2

/-- After the separator, a bit candidate appears as three framing ones followed by its encoded
bit. -/
private theorem raAccept_literalProg_input_candidateSymbols (x : List Bool) (j : ℕ)
    (β : Bool) :
    let s := j.bits.length
    Turing.MultiTapeTM.Universal.inputSymbol
        (raAccept_literalProg_input x j (some β)) (4 * s + 3) =
      some (Turing.MultiTapeTM.Universal.eBit true) ∧
    Turing.MultiTapeTM.Universal.inputSymbol
        (raAccept_literalProg_input x j (some β)) (4 * s + 4) =
      some (Turing.MultiTapeTM.Universal.eBit true) ∧
    Turing.MultiTapeTM.Universal.inputSymbol
        (raAccept_literalProg_input x j (some β)) (4 * s + 5) =
      some (Turing.MultiTapeTM.Universal.eBit true) ∧
    Turing.MultiTapeTM.Universal.inputSymbol
        (raAccept_literalProg_input x j (some β)) (4 * s + 6) =
      some (Turing.MultiTapeTM.Universal.eBit β) := by
  let s := j.bits.length
  let P := (j.bits.flatMap (fun γ => [true, true, true, γ])).map
    Turing.MultiTapeTM.Universal.eBit
  let S := [Turing.MultiTapeTM.Universal.eBit false] ++ x.map Turing.MultiTapeTM.Universal.eBit
  have hP : P.length = 4 * s := by simp [P, s, List.length_flatMap, mul_comm]
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  have hI : raAccept_literalProg_input x j (some β) =
      P ++ [1, 0, 1, 1, 1, Turing.MultiTapeTM.Universal.eBit β] ++ S := by
    simp [raAccept_literalProg_input, encRAInput_eq_groups, P, S, htrue, hfalse]
  rw [hI]
  have h : Turing.MultiTapeTM.Universal.inputSymbol
      (P ++ [1, 0, 1, 1, 1, Turing.MultiTapeTM.Universal.eBit β] ++ S) (4 * s + 3) =
        some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol
        (P ++ [1, 0, 1, 1, 1, Turing.MultiTapeTM.Universal.eBit β] ++ S) (4 * s + 4) =
        some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol
        (P ++ [1, 0, 1, 1, 1, Turing.MultiTapeTM.Universal.eBit β] ++ S) (4 * s + 5) =
        some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol
        (P ++ [1, 0, 1, 1, 1, Turing.MultiTapeTM.Universal.eBit β] ++ S) (4 * s + 6) =
        some (Turing.MultiTapeTM.Universal.eBit β) := by
    simp [Turing.MultiTapeTM.Universal.inputSymbol, show P.length = 4 * s by
      simpa using hP, List.drop_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [s, htrue] using h.1
  · simpa [s, htrue] using h.2.1
  · simpa [s, htrue] using h.2.2.1
  · simpa [s] using h.2.2.2

/-- With an empty candidate, the terminator follows the separator immediately. -/
private theorem raAccept_literalProg_endMarkerSymbol (x : List Bool) (j : ℕ) :
    let s := j.bits.length
    Turing.MultiTapeTM.Universal.inputSymbol
      (raAccept_literalProg_input x j none) (4 * s + 3) =
        some (Turing.MultiTapeTM.Universal.eBit false) := by
  let s := j.bits.length
  let P := (j.bits.flatMap (fun γ => [true, true, true, γ])).map
    Turing.MultiTapeTM.Universal.eBit
  let S := x.map Turing.MultiTapeTM.Universal.eBit
  have hP : P.length = 4 * s := by simp [P, s, List.length_flatMap, mul_comm]
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  have hI : raAccept_literalProg_input x j none =
      P ++ [1, 0, Turing.MultiTapeTM.Universal.eBit false] ++ S := by
    simp [raAccept_literalProg_input, encRAInput_eq_groups, P, S, htrue, hfalse]
  rw [hI]
  have h : Turing.MultiTapeTM.Universal.inputSymbol
      (P ++ [1, 0, Turing.MultiTapeTM.Universal.eBit false] ++ S) (4 * s + 3) =
        some (Turing.MultiTapeTM.Universal.eBit false) := by
    simp [Turing.MultiTapeTM.Universal.inputSymbol, show P.length = 4 * s by
      simpa using hP, List.drop_append]
  simpa [s] using h

/-- Read a symbol within the `i`-th fixed-width block of a flattened list. -/
private theorem raAccept_literalProg_indexBlock_getElem
    (l : List Bool) {i r : ℕ} (hi : i < l.length) (hr : r < 4) :
    (l.flatMap (fun β => [1, 1, 1, Turing.MultiTapeTM.Universal.eBit β]))[4 * i + r]? =
      [1, 1, 1, Turing.MultiTapeTM.Universal.eBit l[i]][r]? := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => simp at hi
      | cons β l =>
          simp only [List.flatMap_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
          rw [List.getElem?_append_left (by simpa using hr)]
  | succ i ih =>
      cases l with
      | nil => simp at hi
      | cons β l =>
          have hi' : i < l.length := by simp at hi; omega
          have hlen : ([1, 1, 1, Turing.MultiTapeTM.Universal.eBit β] : List ℕ).length = 4 := by
            simp
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by rw [hlen]; omega)]
          have hoff : 4 * (i + 1) + r - 4 = 4 * i + r := by omega
          rw [hlen, hoff, List.getElem_cons_succ]
          exact ih l hi'

/-- The four input symbols in one index group are three framing ones and the corresponding bit. -/
private theorem raAccept_literalProg_indexGroup_symbols
    (x : List Bool) (j : ℕ) (b : Option Bool) {i : ℕ}
    (hi : i < j.bits.length) :
    let I := raAccept_literalProg_input x j b
    Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 1) = some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 2) = some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 3) = some 1 ∧
      Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 4) =
        some (Turing.MultiTapeTM.Universal.eBit j.bits[i]) := by
  let P := j.bits.flatMap (fun β => [1, 1, 1, Turing.MultiTapeTM.Universal.eBit β])
  let S := (b.elim [] fun β => [true, true, true, β]).map
      Turing.MultiTapeTM.Universal.eBit ++ [0] ++ x.map Turing.MultiTapeTM.Universal.eBit
  let I := raAccept_literalProg_input x j b
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  have hI : I = P ++ [1, 0] ++ S := by
    simp [I, P, S, raAccept_literalProg_input, encRAInput_eq_groups,
      List.map_flatMap, htrue, hfalse]
  have hP : P.length = 4 * j.bits.length := by
    simp [P, List.length_flatMap, Nat.mul_comm]
  have hflat (r : ℕ) (hr : r < 4) :
      P[4 * i + r]? = ([1, 1, 1, Turing.MultiTapeTM.Universal.eBit j.bits[i]][r]?) := by
    simpa [P] using raAccept_literalProg_indexBlock_getElem j.bits hi hr
  have hsym (r : ℕ) (hr : r < 4) :
      Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + r + 1) = P[4 * i + r]? := by
    have hpos : 4 * i + r + 1 ≠ 0 := by omega
    have hbound : 4 * i + r < P.length := by rw [hP]; omega
    rw [Turing.MultiTapeTM.Universal.inputSymbol, ite_eq_right hpos,
      List.head?_drop, show 4 * i + r + 1 - 1 = 4 * i + r by omega, hI]
    rw [List.append_assoc P [1, 0] S]
    rw [List.getElem?_append_left hbound]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (hsym 0 (by omega)).trans (hflat 0 (by omega))
  · simpa using (hsym 1 (by omega)).trans (hflat 1 (by omega))
  · simpa using (hsym 2 (by omega)).trans (hflat 2 (by omega))
  · simpa using (hsym 3 (by omega)).trans (hflat 3 (by omega))

/-- One five-transition scan group appends the current bit to the description buffer. -/
private theorem raAccept_literalProg_indexGroup_step
    (A : Set (List Bool)) (y x : List Bool) (j : ℕ) (b : Option Bool) {i : ℕ}
    (hi : i < j.bits.length) :
    let I := raAccept_literalProg_input x j b
    let step := Turing.MultiTapeTM.Universal.literalRA.step x y A I
    step^[5] (raAccept_literalProg_cfg (some 0) (4 * i + 1) (j.bits.take i) []) =
      raAccept_literalProg_cfg (some 0) (4 * (i + 1) + 1) (j.bits.take (i + 1)) [] := by
  classical
  let I := raAccept_literalProg_input x j b
  let step := Turing.MultiTapeTM.Universal.literalRA.step x y A I
  have hs := raAccept_literalProg_indexGroup_symbols x j b hi
  have h1 : Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 1) = some 1 := by
    simpa [I] using hs.1
  have h2 : Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 2) = some 1 := by
    simpa [I] using hs.2.1
  have h3 : Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 3) = some 1 := by
    simpa [I] using hs.2.2.1
  have h4 : Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 4) =
      some (Turing.MultiTapeTM.Universal.eBit j.bits[i]) := by
    simpa [I] using hs.2.2.2
  have htake : j.bits.take (i + 1) = j.bits.take i ++ [j.bits[i]] := by
    rw [List.take_succ_eq_append_getElem hi]
  change step (step (step (step (step
      (raAccept_literalProg_cfg (some 0) (4 * i + 1) (j.bits.take i) []))))) = _
  let hcfg0 := raAccept_literalProg_cfg (some 0) (4 * i + 1) (j.bits.take i) []
  let hcfg1 := raAccept_literalProg_cfg (some 1) (4 * i + 2) (j.bits.take i) []
  let hcfg2 := raAccept_literalProg_cfg (some 2) (4 * i + 3) (j.bits.take i) []
  let hcfg3 := raAccept_literalProg_cfg (some 3) (4 * i + 4) (j.bits.take i) []
  let hcfg5 (β : Bool) :=
    raAccept_literalProg_cfg (some 5) (4 * i + 4) (j.bits.take i ++ [β]) []
  have hstep0 : step hcfg0 = hcfg1 := by
    simp [step, I, hcfg0, hcfg1, raAccept_literalProg_cfg,
      Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
      Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
      Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
      Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
      Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes, h1]
  have hstep1 : step hcfg1 = hcfg2 := by
    simp [step, I, hcfg1, hcfg2, raAccept_literalProg_cfg,
      Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
      Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
      Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
      Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
      Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes, h2]
  have hstep2 : step hcfg2 = hcfg3 := by
    simp [step, I, hcfg2, hcfg3, raAccept_literalProg_cfg,
      Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
      Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
      Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
      Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
      Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes, h3]
  cases hbit : j.bits[i] with
  | false =>
      have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
      have h4' : Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 4) = some 0 := by
        rw [hbit, hfalse] at h4
        exact h4
      have hstep3 : step hcfg3 = hcfg5 false := by
        simp only [literalRA, literalSubmit, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, literalBase, litEntry, SignType.pos_eq_one, SignType.zero_eq_zero,
          raAccept_literalProg_cfg, Turing.MultiTapeTM.Universal.RADesc.step,
          Turing.MultiTapeTM.Universal.SCfg.key, h4', decide_true,
          List.find?_cons_of_pos, ↓reduceIte, RAConfig.mk.injEq, and_true, true_and, step, I,
          hcfg3, hcfg5]
        funext ch
        by_cases hch : ch = .desc <;> simp [Function.update, hch]
      have hstep4 : step (hcfg5 false) =
          raAccept_literalProg_cfg (some 0) (4 * i + 5)
            (j.bits.take i ++ [false]) [] := by
        simp [step, I, hcfg5, raAccept_literalProg_cfg,
          Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
          Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
          Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
          Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
          Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes, h4']
      rw [hstep0, hstep1, hstep2, hstep3, hstep4]
      rw [htake]
      simp [raAccept_literalProg_cfg, hbit]
      omega
  | true =>
      have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
      have h4' : Turing.MultiTapeTM.Universal.inputSymbol I (4 * i + 4) = some 1 := by
        rw [hbit, htrue] at h4
        exact h4
      have hstep3 : step hcfg3 = hcfg5 true := by
        simp only [literalRA, literalSubmit, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, literalBase, litEntry, SignType.pos_eq_one, SignType.zero_eq_zero,
          raAccept_literalProg_cfg, Turing.MultiTapeTM.Universal.RADesc.step,
          Turing.MultiTapeTM.Universal.SCfg.key, h4', Key.mk.injEq, Option.some.injEq,
          zero_ne_one, and_true, and_false, decide_false, Bool.false_eq_true,
          not_false_eq_true, List.find?_cons_of_neg, decide_true, List.find?_cons_of_pos,
          ↓reduceIte, RAConfig.mk.injEq, true_and, step, I, hcfg3, hcfg5]
        funext ch
        by_cases hch : ch = .desc <;> simp [Function.update, hch]
      have hstep4 : step (hcfg5 true) =
          raAccept_literalProg_cfg (some 0) (4 * i + 5)
            (j.bits.take i ++ [true]) [] := by
        simp [step, I, hcfg5, raAccept_literalProg_cfg,
          Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
          Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
          Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
          Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
          Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes, h4']
      rw [hstep0, hstep1, hstep2, hstep3, hstep4]
      rw [htake]
      simp [raAccept_literalProg_cfg, hbit]
      omega

/-- Scanning the five-transition groups pushes the index digits to the description buffer and
returns to the start state. -/
private theorem raAccept_literalProg_indexScan (A : Set (List Bool)) (y x : List Bool)
    (j : ℕ) (b : Option Bool) :
    let s := j.bits.length
    Turing.MultiTapeTM.Universal.literalRA.runFor x y A
      (raAccept_literalProg_input x j b) (5 * s) =
        raAccept_literalProg_cfg (some 0) (4 * s + 1) j.bits [] := by
  classical
  let s := j.bits.length
  let I := raAccept_literalProg_input x j b
  let step := Turing.MultiTapeTM.Universal.literalRA.step x y A I
  have hprogress : ∀ i, i ≤ s →
      step^[5 * i] Turing.MultiTapeTM.Universal.literalRA.init =
        raAccept_literalProg_cfg (some 0) (4 * i + 1) (j.bits.take i) [] := by
    intro i hi
    induction i with
    | zero =>
        simp [raAccept_literalProg_cfg, Turing.MultiTapeTM.Universal.RADesc.init,
          Turing.MultiTapeTM.Universal.literalRA, Turing.MultiTapeTM.Universal.literalBase,
          Turing.MultiTapeTM.Universal.init]
    | succ i ih =>
        have hprev := ih (by omega)
        have hlt : i < j.bits.length := by simpa [s] using (Nat.lt_of_succ_le hi)
        have hstep := raAccept_literalProg_indexGroup_step A y x j b hlt
        rw [show 5 * (i + 1) = 5 + 5 * i by omega,
          Function.iterate_add_apply, hprev]
        simpa [step, I] using hstep
  change step^[5 * s] Turing.MultiTapeTM.Universal.literalRA.init = _
  rw [hprogress s le_rfl]
  simp [s, raAccept_literalProg_cfg, List.take_length]

/-- The separator after the index returns the machine to state `4` at the candidate symbol. -/
private theorem raAccept_literalProg_endOfIndex (A : Set (List Bool)) (y x : List Bool)
    (j : ℕ) (b : Option Bool) :
    let s := j.bits.length
    let step := Turing.MultiTapeTM.Universal.literalRA.step x y A
      (raAccept_literalProg_input x j b)
    step^[2] (raAccept_literalProg_cfg (some 0) (4 * s + 1) j.bits []) =
      raAccept_literalProg_cfg (some 4) (4 * s + 3) j.bits [] := by
  classical
  let s := j.bits.length
  let input := raAccept_literalProg_input x j b
  let step := Turing.MultiTapeTM.Universal.literalRA.step x y A input
  have hsymbols := raAccept_literalProg_input_separatorSymbols x j b
  have h1 : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 1) =
      some (Turing.MultiTapeTM.Universal.eBit true) := by
    simpa [input, s] using hsymbols.1
  have h2 : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 2) =
      some (Turing.MultiTapeTM.Universal.eBit false) := by
    simpa [input, s] using hsymbols.2
  have h2' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 1 + 1) =
      some (Turing.MultiTapeTM.Universal.eBit false) := by
      convert h2 using 1
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  change step (step (raAccept_literalProg_cfg (some 0) (4 * s + 1) j.bits [])) = _
  simp [step, input, raAccept_literalProg_cfg,
    Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
    Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
    Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
    Turing.MultiTapeTM.Universal.SCfg.key,
    Turing.MultiTapeTM.Universal.Act.apply, Turing.MultiTapeTM.Universal.step,
    htrue, hfalse, h1, h2']
  simp [s, Turing.MultiTapeTM.Universal.applyTapes]

/-- With no candidate bit, the submit instruction accepts exactly when the indexed data symbol is
the end marker and then halts. -/
private theorem raAccept_literalProg_endMarker (A : Set (List Bool)) (y x : List Bool)
    (j : ℕ) :
    let s := j.bits.length
    let step := Turing.MultiTapeTM.Universal.literalRA.step x y A
      (raAccept_literalProg_input x j none)
    step^[6] (raAccept_literalProg_cfg (some 4) (4 * s + 3) j.bits []) =
      ⟨⟨none, 4 * s + 3, []⟩, fun _ => [],
        if x[j]? = none then [Turing.MultiTapeTM.Universal.eBit true] else []⟩ := by
  classical
  let s := j.bits.length
  let input := raAccept_literalProg_input x j none
  let step := Turing.MultiTapeTM.Universal.literalRA.step x y A input
  have hsymbol := raAccept_literalProg_endMarkerSymbol x j
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  have hpos : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3) = some 0 := by
    simpa [input, s, hfalse] using hsymbol
  cases hquery : x[j]? with
  | none =>
      suffices h : Function.update
          (fun ch : RAChannel => if ch = .desc then j.bits else []) RAChannel.desc [] =
          (fun _ => []) ∧ 1 = Turing.MultiTapeTM.Universal.eBit true by
        simpa [input, s, raAccept_literalProg_cfg,
          Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
          Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
          Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
          Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
          Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes,
          hpos, hquery, Nat.foldr_bit_bits, Function.iterate_succ_apply] using h
      constructor
      · funext ch
        by_cases hch : ch = .desc <;> simp [Function.update, hch]
      · exact htrue.symm
  | some β =>
      cases β <;>
        simp [input, s, raAccept_literalProg_cfg,
          Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
          Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
          Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
          Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
          Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes,
          hpos, hquery, Nat.foldr_bit_bits, Function.iterate_succ_apply, funext_iff,
          Function.update]

/-- With a candidate bit, the machine reads it, submits the indexed address, and halts with the
comparison result. -/
private theorem raAccept_literalProg_bitCandidate (A : Set (List Bool)) (y x : List Bool)
    (j : ℕ) (β : Bool) :
    let s := j.bits.length
    let step := Turing.MultiTapeTM.Universal.literalRA.step x y A
      (raAccept_literalProg_input x j (some β))
    step^[6] (raAccept_literalProg_cfg (some 4) (4 * s + 3) j.bits []) =
      ⟨⟨none, 4 * s + 6, []⟩, fun _ => [],
        if x[j]? = some β then [Turing.MultiTapeTM.Universal.eBit true] else []⟩ := by
  classical
  let s := j.bits.length
  let input := raAccept_literalProg_input x j (some β)
  let step := Turing.MultiTapeTM.Universal.literalRA.step x y A input
  have hsymbols := raAccept_literalProg_input_candidateSymbols x j β
  have htrue : Turing.MultiTapeTM.Universal.eBit true = 1 := rfl
  have hfalse : Turing.MultiTapeTM.Universal.eBit false = 0 := rfl
  have h3 : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3) =
      some (Turing.MultiTapeTM.Universal.eBit true) := by
    simpa [input, s] using hsymbols.1
  have h4 : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 4) =
      some (Turing.MultiTapeTM.Universal.eBit true) := by
    simpa [input, s] using hsymbols.2.1
  have h5 : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 5) =
      some (Turing.MultiTapeTM.Universal.eBit true) := by
    simpa [input, s] using hsymbols.2.2.1
  have h6 : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 6) =
      some (Turing.MultiTapeTM.Universal.eBit β) := by
    simpa [input, s] using hsymbols.2.2.2
  cases β with
  | false =>
      have h4' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3 + 1) =
          some 1 := by simpa [htrue] using h4
      have h5' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3 + 1 + 1) =
          some 1 := by convert (by simpa [htrue] using h5) using 1
      have h6' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3 + 1 + 1 + 1) =
          some 0 := by convert (by simpa [hfalse] using h6) using 1
      cases hquery : x[j]? with
      | none =>
          simp [input, s, raAccept_literalProg_cfg,
            Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
            Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
            Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
            Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
            Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes,
            htrue, h3, h4', h5', h6', hquery, Nat.foldr_bit_bits,
            Function.iterate_succ_apply, funext_iff, Function.update]
      | some q =>
          cases q <;>
            simp [input, s, raAccept_literalProg_cfg,
              Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
              Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
              Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
              Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
              Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes,
              htrue, h3, h4', h5', h6', hquery, Nat.foldr_bit_bits,
              Function.iterate_succ_apply, funext_iff, Function.update]
  | true =>
      have h4' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3 + 1) =
          some 1 := by simpa [htrue] using h4
      have h5' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3 + 1 + 1) =
          some 1 := by convert (by simpa [htrue] using h5) using 1
      have h6' : Turing.MultiTapeTM.Universal.inputSymbol input (4 * s + 3 + 1 + 1 + 1) =
          some 1 := by convert (by simpa [htrue] using h6) using 1
      cases hquery : x[j]? with
      | none =>
          simp [input, s, raAccept_literalProg_cfg,
            Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
            Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
            Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
            Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
            Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes,
            htrue, h3, h4', h5', h6', hquery, Nat.foldr_bit_bits,
            Function.iterate_succ_apply, funext_iff, Function.update]
      | some q =>
          cases q <;>
            simp [input, s, raAccept_literalProg_cfg,
              Turing.MultiTapeTM.Universal.RADesc.step, Turing.MultiTapeTM.Universal.literalRA,
              Turing.MultiTapeTM.Universal.literalSubmit, Turing.MultiTapeTM.Universal.literalBase,
              Turing.MultiTapeTM.Universal.litEntry, Turing.MultiTapeTM.Universal.moveInput,
              Turing.MultiTapeTM.Universal.SCfg.key, Turing.MultiTapeTM.Universal.Act.apply,
              Turing.MultiTapeTM.Universal.step, Turing.MultiTapeTM.Universal.applyTapes,
              htrue, h3, h4', h5', h6', hquery, Nat.foldr_bit_bits,
              Function.iterate_succ_apply, funext_iff, Function.update]

/-- The literal program of `x` decides `x[j]? = b` within `5 · size j + 8` steps. -/
theorem raAccept_literalProg (A : Set (List Bool)) (y x : List Bool) (j : ℕ) (b : Option Bool)
    {t : ℕ} (ht : 5 * Nat.size j + 8 ≤ t) :
    raAccept A y (literalProg x) j b t = some (decide (x[j]? = b)) := by
  let s := j.bits.length
  let I := raAccept_literalProg_input x j b
  have hcode : Cslib.Encoding.undelimit (literalProg x) =
      Turing.MultiTapeTM.Universal.eRADesc Turing.MultiTapeTM.Universal.literalRA := by
    simp [literalProg, Cslib.Encoding.undelimit_delimit_append]
  have hdata : Cslib.Encoding.dropDelimited (literalProg x) = x := by
    simp [literalProg, Cslib.Encoding.dropDelimited_delimit_append]
  have hdesc : Turing.MultiTapeTM.Universal.decodeRADesc
      (Cslib.Encoding.undelimit (literalProg x)) = Turing.MultiTapeTM.Universal.literalRA := by
    rw [hcode]
    exact Turing.MultiTapeTM.Universal.decodeRADesc_eRADesc _
  have hscan := raAccept_literalProg_indexScan A y x j b
  let F : Turing.MultiTapeTM.Universal.RAConfig → Turing.MultiTapeTM.Universal.RAConfig :=
    Turing.MultiTapeTM.Universal.literalRA.step x y A I
  have hsep : F^[2] (raAccept_literalProg_cfg (some 0) (4 * s + 1) j.bits []) =
      raAccept_literalProg_cfg (some 4) (4 * s + 3) j.bits [] := by
    simpa [s, F] using raAccept_literalProg_endOfIndex A y x j b
  have hfinish : F^[8] (raAccept_literalProg_cfg (some 0) (4 * s + 1) j.bits []) =
      ⟨⟨none, if b.isNone then 4 * s + 3 else 4 * s + 6, []⟩,
        fun _ => [], if x[j]? = b then [Turing.MultiTapeTM.Universal.eBit true] else []⟩ := by
    rw [show 8 = 6 + 2 by omega, Function.iterate_add_apply, hsep]
    cases b with
    | none =>
        simpa [F, s] using raAccept_literalProg_endMarker A y x j
    | some β =>
        simpa [F, s] using raAccept_literalProg_bitCandidate A y x j β
  have hrun : Turing.MultiTapeTM.Universal.literalRA.runFor x y A I (5 * s + 8) =
      ⟨⟨none, if b.isNone then 4 * s + 3 else 4 * s + 6, []⟩,
        fun _ => [], if x[j]? = b then [Turing.MultiTapeTM.Universal.eBit true] else []⟩ := by
    change F^[5 * s + 8]
      Turing.MultiTapeTM.Universal.literalRA.init = _
    rw [show 5 * s + 8 = 8 + 5 * s by omega, Function.iterate_add_apply]
    have hscan' : F^[5 * s] Turing.MultiTapeTM.Universal.literalRA.init =
        raAccept_literalProg_cfg (some 0) (4 * s + 1) j.bits [] := by
      simpa [F, Turing.MultiTapeTM.Universal.RADesc.runFor] using hscan
    rw [hscan']
    exact hfinish
  have hhalt :
      (Turing.MultiTapeTM.Universal.literalRA.runFor x y A I (5 * s + 8)).ordinary.state =
        none := by
    rw [hrun]
  have hrun' : Turing.MultiTapeTM.Universal.literalRA.runFor x y A I t =
      Turing.MultiTapeTM.Universal.literalRA.runFor x y A I (5 * s + 8) :=
    Turing.MultiTapeTM.Universal.RADesc.runFor_mono_halted _ _ _ _ _ hhalt (by
      simpa [s, Nat.size_eq_bits_len] using ht)
  simp only [raAccept, hdesc, hdata]
  change (if (Turing.MultiTapeTM.Universal.literalRA.runFor x y A I t).ordinary.state.isNone then
      some (decide ((Turing.MultiTapeTM.Universal.literalRA.runFor x y A I t).output =
        [Turing.MultiTapeTM.Universal.eBit true])) else none) =
      some (decide (x[j]? = b))
  rw [hrun']
  simp [hrun]

/-- `KT^A(x | y) ≤ |x| + 5 · size |x| + c`. -/
theorem exists_KT_le_length_add_log :
    ∃ c : ℕ, ∀ (A : Set (List Bool)) (y x : List Bool),
      KTWith A y x ≤ ((x.length + 5 * Nat.size x.length + c : ℕ) : ℕ∞) := by
  refine ⟨2 * (Turing.MultiTapeTM.Universal.eRADesc
    Turing.MultiTapeTM.Universal.literalRA).length + 9,
    ?_⟩
  intro A y x
  let p := literalProg x
  let t := 5 * Nat.size x.length + 8
  have hgood : RAGood A y p x t := by
    intro j hj b
    apply raAccept_literalProg
    have hsize : Nat.size j ≤ Nat.size x.length := Nat.size_le_size hj
    dsimp [t]
    omega
  apply (KTWith_le_natCast_iff).2
  refine ⟨p, t, hgood, ?_⟩
  dsimp [p, t]
  rw [length_literalProg]
  omega

/-- `KT^A(x | y)` is finite. -/
theorem KTWith_lt_top (A : Set (List Bool)) (y x : List Bool) : KTWith A y x < ⊤ := by
  obtain ⟨c, hc⟩ := exists_KT_le_length_add_log
  exact (hc A y x).trans_lt (ENat.natCast_lt_top _)

/-- `KTNat x` is `KT x`. -/
theorem natCast_KTNat (x : List Bool) : (KTNat x : ℕ∞) = KT x := by
  change (((KT x).toNat : ℕ∞)) = KT x
  exact ENat.natCast_toNat (KTWith_lt_top ∅ [] x).ne

/-- Per-bit random-access Levin complexity is at most `KT`. -/
theorem raKtWith_le_KTWith (A : Set (List Bool)) (y x : List Bool) :
    raKtWith A y x ≤ KTWith A y x := by
  simp only [raKtWith, KTWith]
  refine iInf_mono fun t => ?_
  have hclog : Nat.clog 2 t ≤ t := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hclog' : (Nat.clog 2 t : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast hclog
  exact add_le_add_right hclog' _

/-- Per-bit random-access time-bounded complexity at a time bound above `|x| + 5 · size |x| + c`
is strictly below `KT`. -/
theorem exists_raTimeBoundedAtWith_lt_KTWith :
    ∃ c : ℕ, ∀ (A : Set (List Bool)) (y x : List Bool) (t : ℕ),
      x.length + 5 * Nat.size x.length + c ≤ t → raTimeBoundedAtWith A t x y < KTWith A y x := by
  obtain ⟨c, hc⟩ := exists_KT_le_length_add_log
  refine ⟨c, ?_⟩
  intro A y x t ht
  let bound := x.length + 5 * Nat.size x.length + c
  have hfinite : KTWith A y x < ⊤ := (hc A y x).trans_lt (ENat.natCast_lt_top bound)
  let k := (KTWith A y x).toNat
  have hk : (k : ℕ∞) = KTWith A y x := ENat.natCast_toNat hfinite.ne
  have hkle : k ≤ bound := by
    apply ENat.natCast_le_natCast.mp
    rw [hk]
    exact hc A y x
  have hKTle : KTWith A y x ≤ (k : ℕ∞) := hk.ge
  obtain ⟨p, t₀, hgood, hcost⟩ := KTWith_le_natCast_iff.mp hKTle
  have ht₀ne : t₀ ≠ 0 := by
    intro hzero
    subst t₀
    exact not_raGood_zero A y p x hgood
  have ht₀pos : 0 < t₀ := Nat.pos_of_ne_zero ht₀ne
  have ht₀ : t₀ ≤ t := by omega
  have hgood' : RAGood A y p x t := hgood.mono ht₀
  have hmem : x ∈ ((raMethod A y).run p).runFor t :=
    mem_raMethod_runFor_iff.mpr hgood'
  have hplen : p.length < k := by omega
  have hcomplexity : raTimeBoundedAtWith A t x y ≤ (p.length : ℕ∞) := by
    change (raMethod A y).etimeBoundedComplexity t x ≤ (p.length : ℕ∞)
    exact DescriptionMethod.etimeBoundedComplexity_le_length hmem
  calc
    raTimeBoundedAtWith A t x y ≤ (p.length : ℕ∞) := hcomplexity
    _ < (k : ℕ∞) := by exact_mod_cast hplen
    _ = KTWith A y x := hk

end Cslib.Kolmogorov
