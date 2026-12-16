/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Tactic.Linarith

/-!
# Size invariant of the universal step with a larger symbol bound

The size invariant `Inv D X j c` of a simulated configuration (state at most `D`, input position
at most `X + 1`, at most `D` work tapes, each within `j` cells of the origin with symbols at most
`D`) is monotone in `D` and `j`, survives setting the state to a value at most `D`, is preserved by
one step of any description `d` whose encoded length is at most `D` (with `j` raised by one, and
the emitted symbol at most `D`), and bounds the length of the encoded configuration by
`cfgBound D X j`. The symbol bound `D` may exceed the length of the description, as needed by
machines that write states which do not come from the transition table of `d`.

## Main results

* `Turing.MultiTapeTM.Universal.inv_mono_D`: monotonicity of the invariant in `D` and `j`.
* `Turing.MultiTapeTM.Universal.inv_setState`: setting the state to a value at most `D`.
* `Turing.MultiTapeTM.Universal.tapeInv_apply_of_le`: one tape action with a symbol at most `D`.
* `Turing.MultiTapeTM.Universal.mem_applyTapes_eq_or_apply`: every resulting tape is an old tape
  or an old tape with one of the actions applied.
* `Turing.MultiTapeTM.Universal.inv_step_of_descLen_le`: one step of a description with
  `descLen d ≤ D` preserves the invariant.
* `Turing.MultiTapeTM.Universal.length_eCfg_le_cfgBound`: the size bound on encoded
  configurations.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- The size invariant is monotone in the symbol bound `D` and in the step count `j`. -/
theorem inv_mono_D {D D' X j j' : ℕ} {c : SCfg} (hD : D ≤ D') (hj : j ≤ j')
    (h : Inv D X j c) : Inv D' X j' c :=
  ⟨h.state.trans hD, h.inputPos, h.tapes.trans hD, fun t ht =>
    ⟨(h.workTapes t ht).head.trans hj, (h.workTapes t ht).length.trans (by omega),
     fun o ho => ((h.workTapes t ht).val o ho).trans hD⟩⟩

/-- Setting the state of a configuration to a value `q ≤ D` preserves the size invariant. -/
theorem inv_setState {D X j q : ℕ} {c : SCfg} (hq : q ≤ D) (h : Inv D X j c) :
    Inv D X j { c with state := some q } := by
  refine ⟨?_, h.inputPos, h.tapes, h.workTapes⟩
  simpa using hq

/-- Applying a tape action that writes a symbol at most `D` to a tape within `j` cells of the
origin with symbols at most `D` gives a tape within `j + 1` cells with symbols at most `D`. -/
theorem tapeInv_apply_of_le {D j : ℕ} {t : Tape} (h : TapeInv D j t) {a : TapeAct}
    (ha : (a.1.getD none).getD 0 ≤ D) : TapeInv D (j + 1) (t.apply a) := by
  obtain ⟨hh, hl, hv⟩ := h
  obtain ⟨w, m⟩ := a
  obtain ⟨hl', hv'⟩ : (w.elim t t.write).left.length + (w.elim t t.write).right.length ≤
      2 * j + 1 ∧ ∀ o ∈ (w.elim t t.write).left ++ (w.elim t t.write).right, o.getD 0 ≤ D := by
    rcases w with _ | o
    · exact ⟨by simp; omega, hv⟩
    · refine ⟨by simp only [Option.elim, Tape.write, List.length_cons, List.length_tail]; omega,
        fun o' ho' => ?_⟩
      simp only [Option.elim, Tape.write, List.mem_append, List.mem_cons] at ho'
      rcases ho' with ho' | rfl | ho'
      · exact hv o' (List.mem_append_left _ ho')
      · exact ha
      · exact hv o' (List.mem_append_right _ (List.mem_of_mem_tail ho'))
  have hhead : (w.elim t t.write).head = t.head := by cases w <;> rfl
  have hvl : ∀ o ∈ (w.elim t t.write).left, o.getD 0 ≤ D :=
    fun o ho => hv' o (List.mem_append_left _ ho)
  have hvr : ∀ o ∈ (w.elim t t.write).right, o.getD 0 ≤ D :=
    fun o ho => hv' o (List.mem_append_right _ ho)
  have hheadD : ∀ {l : List (Option ℕ)}, (∀ o ∈ l, o.getD 0 ≤ D) → (l.headD none).getD 0 ≤ D
    | [], _ => by simp
    | o :: _, h => h o (List.mem_cons_self ..)
  rcases m with _ | _ | _
  · exact ⟨by simp only [Tape.apply, Tape.move, hhead]; omega,
      by simp only [Tape.apply, Tape.move]; omega, hv'⟩
  · refine ⟨by simp only [Tape.apply, Tape.move, hhead]; omega,
      by simp only [Tape.apply, Tape.move, List.length_tail, List.length_cons]; omega,
      fun o ho => ?_⟩
    simp only [Tape.apply, Tape.move, List.mem_append, List.mem_cons] at ho
    rcases ho with ho | rfl | ho
    · exact hvl o (List.mem_of_mem_tail ho)
    · exact hheadD hvl
    · exact hvr o ho
  · refine ⟨by simp only [Tape.apply, Tape.move, hhead]; omega,
      by simp only [Tape.apply, Tape.move, List.length_tail, List.length_cons]; omega,
      fun o ho => ?_⟩
    simp only [Tape.apply, Tape.move, Tape.read, List.mem_append, List.mem_cons] at ho
    rcases ho with (rfl | ho) | ho
    · exact hheadD hvr
    · exact hvl o ho
    · exact hvr o (List.mem_of_mem_tail ho)

/-- Every tape after applying a list of tape actions is an old tape, either unchanged or with one
of the actions applied. -/
private theorem mem_applyTapes_eq_or_apply {ts : List Tape} {as : List TapeAct} {t' : Tape}
    (h : t' ∈ applyTapes ts as) : ∃ t ∈ ts, t' = t ∨ ∃ a ∈ as, t' = t.apply a := by
  induction ts generalizing as with
  | nil => simp [applyTapes] at h
  | cons t ts ih => cases as <;> simp only [applyTapes, List.mem_cons] at h <;> grind

/-- One step of a description `d` with `descLen d ≤ D` preserves the size invariant with symbol
bound `D`, with one more step, and emits a symbol at most `D`. -/
theorem inv_step_of_descLen_le {d : Desc} {D : ℕ} (hD : descLen d ≤ D) {x : List ℕ}
    {j : ℕ} {c : SCfg} (h : Inv D x.length j c) :
    Inv D x.length (j + 1) (step d x c).1 ∧ (step d x c).2.getD 0 ≤ D := by
  rcases hs : c.state with _ | q
  · rw [show Universal.step d x c = (c, none) by simp [Universal.step, hs]]
    exact ⟨inv_mono_D le_rfl (Nat.le_succ j) h, by simp⟩
  rcases hf : d.table.find? (·.1 = c.key x q) with _ | ⟨ky, a⟩
  · rw [show Universal.step d x c = ({ c with state := none }, none) by
      simp [Universal.step, hs, hf]]
    exact ⟨⟨by simp, h.inputPos, h.tapes,
      fun t ht => ⟨(h.workTapes t ht).head.trans (Nat.le_succ j),
        (h.workTapes t ht).length.trans (by omega), (h.workTapes t ht).val⟩⟩, by simp⟩
  rw [show Universal.step d x c = (a.apply x c, a.output) by
    simp [Universal.step, hs, hf]]
  have he := List.mem_of_find?_eq_some hf
  refine ⟨⟨(state_le he).trans hD, moveInput_le h.inputPos _,
    by simpa [Act.apply, length_applyTapes_eq] using h.tapes, fun t' ht' => ?_⟩,
    (output_le he).trans hD⟩
  obtain ⟨t₀, ht, h1 | ⟨ta, hta, h2⟩⟩ := mem_applyTapes_eq_or_apply ht'
  · rw [h1]
    exact ⟨(h.workTapes t₀ ht).head.trans (Nat.le_succ j),
      (h.workTapes t₀ ht).length.trans (by omega), (h.workTapes t₀ ht).val⟩
  · rw [h2]
    exact tapeInv_apply_of_le (h.workTapes t₀ ht) ((write_le he hta).trans hD)

/-- A configuration satisfying the size invariant `Inv D X j` has an encoding of length at most
`cfgBound D X j`. -/
theorem length_eCfg_le_cfgBound {D X j : ℕ} {c : SCfg} (h : Inv D X j c) :
    (eCfg c).length ≤ cfgBound D X j := by
  have h₁ := length_eSym_le h.state
  have h₂ := (length_encNat_le_self c.inputPos).trans h.inputPos
  have h₃ := (length_encList_le eTape c.workTapes (b := tapeBound D j) fun t ht => by
    have ht' := h.workTapes t ht
    have ha := length_encIntUnary_le t.head
    have hb := length_cells_le fun o ho => ht'.val o (List.mem_append_left t.right ho)
    have hc := length_cells_le fun o ho => ht'.val o (List.mem_append_right t.left ho)
    have hd := Nat.mul_le_mul_right (2 * D + 3) ht'.length
    have := ht'.head
    simp only [eTape_apply, length_encProd, tapeBound]
    nlinarith).trans (Nat.mul_le_mul_right _ h.tapes)
  simp only [eCfg_apply, length_encProd, cfgBound]
  omega

end Turing.MultiTapeTM.Universal
