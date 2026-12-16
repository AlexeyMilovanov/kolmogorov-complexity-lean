/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegMachine

/-!
# Register-machine fragments

Code placement, bounded reachability, single-instruction steps, and the basic
register loops (reverse-move, clear, copy, move) with exact specifications.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Register list algebra -/

/-- Reading position `i` of a list after writing `w` there returns `w` (for `i` in range). -/
theorem getD_set_same (l : List Word) (i : ℕ) (w : Word) (h : i < l.length) :
    (l.set i w).getD i [] = w := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Writing at position `i` does not change the entry at a different position `j`. -/
theorem getD_set_ne (l : List Word) (i j : ℕ) (w : Word) (h : i ≠ j) :
    (l.set i w).getD j [] = l.getD j [] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Writing back the entry already stored at position `i` leaves the list unchanged. -/
theorem set_getD_self (l : List Word) (i : ℕ) : l.set i (l.getD i []) = l := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
      List.set_getElem_self h]
  · exact List.set_eq_of_length_le (by omega)

/-- Writing `w` at position `i` leaves the list unchanged when `w` is already stored there. -/
theorem set_eq_self_of_getD (l : List Word) (i : ℕ) (w : Word) (h : l.getD i [] = w) :
    l.set i w = l := by subst h; exact set_getD_self l i

/-- The entry at `j` after writing `w` at `i`: it is `w` if `i = j` is in range, and the old
entry otherwise. -/
theorem getD_set (l : List Word) (i j : ℕ) (w : Word) :
    (l.set i w).getD j [] = if i = j ∧ i < l.length then w else l.getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < l.length
    · simp [hi]
    · simp [hi]
  · simp [hij]

/-- Two lists of the same length that agree at every position (with default `[]`) are equal. -/
theorem list_eq_of_getD (l₁ l₂ : List Word) (hlen : l₁.length = l₂.length)
    (h : ∀ i, l₁.getD i [] = l₂.getD i []) : l₁ = l₂ := by
  apply List.ext_getElem hlen
  intro i h₁ h₂
  have := h i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some] at this
  exact this

/-- Reading past the end of a list returns the default `[]`. -/
theorem getD_of_length_le (l : List Word) (i : ℕ) (h : l.length ≤ i) : l.getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-! ## Placement and reachability -/

/-- The instruction list `code` sits in the program `P` starting at address `base`. -/
def Placed (P : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[base + i]? = some code[i]

/-- If `c₁ ++ c₂` is placed at `base`, then so is its prefix `c₁`. -/
theorem Placed.left {P : List Instr} {base : ℕ} {c₁ c₂ : List Instr}
    (h : Placed P base (c₁ ++ c₂)) : Placed P base c₁ := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem_append_left hi]

/-- If `c₁ ++ c₂` is placed at `base`, then `c₂` is placed at `base + c₁.length`. -/
theorem Placed.right {P : List Instr} {base : ℕ} {c₁ c₂ : List Instr}
    (h : Placed P base (c₁ ++ c₂)) : Placed P (base + c₁.length) c₂ := by
  intro i hi
  have := h (c₁.length + i) (by simp; omega)
  rw [show base + c₁.length + i = base + (c₁.length + i) by omega, this,
    List.getElem_append_right (by omega)]
  simp

/-- The instruction of `P` at address `base + i` (default `halt`) is the `i`-th one of the
placed code. -/
theorem Placed.at {P : List Instr} {base : ℕ} {code : List Instr} (h : Placed P base code)
    (i : ℕ) (hi : i < code.length) : P[base + i]?.getD .halt = code[i] := by
  rw [h i hi]; rfl

/-- `x` reaches `y` within `B` steps. -/
def Reach (P : List Instr) (s : StreamInputs) (x y : Cfg) (B : ℕ) : Prop :=
  ∃ t ≤ B, run P s t x = y

/-- Every configuration reaches itself in `0` steps. -/
theorem Reach.refl (P : List Instr) (s : StreamInputs) (x : Cfg) : Reach P s x x 0 :=
  ⟨0, le_refl _, rfl⟩

/-- Reachability composes, and the step bounds add. -/
theorem Reach.trans {P : List Instr} {s : StreamInputs} {x y z : Cfg} {B₁ B₂ : ℕ}
    (h₁ : Reach P s x y B₁) (h₂ : Reach P s y z B₂) : Reach P s x z (B₁ + B₂) := by
  obtain ⟨t₁, ht₁, e₁⟩ := h₁
  obtain ⟨t₂, ht₂, e₂⟩ := h₂
  exact ⟨t₁ + t₂, by omega, by rw [run_add, e₁, e₂]⟩

/-- Reachability within `B` steps implies reachability within any larger bound `B'`. -/
theorem Reach.mono {P : List Instr} {s : StreamInputs} {x y : Cfg} {B B' : ℕ}
    (h : Reach P s x y B) (hB : B ≤ B') : Reach P s x y B' := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, le_trans ht hB, e⟩

/-- Reachability may be transported along an equality of the target configuration. -/
theorem Reach.of_eq {P : List Instr} {s : StreamInputs} {x y y' : Cfg} {B : ℕ}
    (h : Reach P s x y B) (e : y = y') : Reach P s x y' B := e ▸ h

/-- A configuration reaches its successor in one step. -/
theorem Reach.one {P : List Instr} {s : StreamInputs} {x : Cfg} :
    Reach P s x (step P s x) 1 := ⟨1, le_refl _, rfl⟩

/-! ## Single instructions -/

section Single
variable {P : List Instr} {s : StreamInputs} {x : Cfg}

/-- A running configuration whose program counter points at instruction `ins` steps by
executing `ins`. -/
theorem step_eq_of (hst : x.stopped = false) {p : ℕ} (hpc : x.pc = p) {ins : Instr}
    (h : P[p]? = some ins) : step P s x = stepIns s x ins := by
  unfold step; rw [ite_eq_right (by rw [hst]; decide), hpc, h]; rfl

/-- A running configuration reaches the result of executing the instruction at its program
counter in one step. -/
theorem reach_ins (hst : x.stopped = false) {p : ℕ} (hpc : x.pc = p) {ins : Instr}
    (h : P[p]? = some ins) : Reach P s x (stepIns s x ins) 1 :=
  Reach.one.of_eq (step_eq_of hst hpc h)

/-- Popping from an empty register jumps to the empty-branch target `e` in one step. -/
theorem reach_pop_nil (hst : x.stopped = false) {p : ℕ} (hpc : x.pc = p) {r e z o : ℕ}
    (h : P[p]? = some (.pop r e z o)) (hr : x.regs.getD r [] = []) :
    Reach P s x { x with pc := e } 1 :=
  (reach_ins hst hpc h).of_eq (by simp only [stepIns, popStep, hr])

/-- Popping from a register holding `b :: w` removes the bit `b` and jumps to `o` or `z`
according to `b`, in one step. -/
theorem reach_pop_cons (hst : x.stopped = false) {p : ℕ} (hpc : x.pc = p) {r e z o : ℕ}
    (h : P[p]? = some (.pop r e z o)) {b : Bool} {w : Word}
    (hr : x.regs.getD r [] = b :: w) :
    Reach P s x { x with pc := if b then o else z, regs := x.regs.set r w } 1 :=
  (reach_ins hst hpc h).of_eq (by simp only [stepIns, popStep, hr])

end Single

/-! ## Basic loops -/

/-- Pop `src` until empty, pushing each bit onto `dst`: `dst := reverse src ++ dst`. -/
def moveRevCode (src dst base : ℕ) : List Instr :=
  [.pop src (base+3) (base+1) (base+2), .push dst false base, .push dst true base]

/-- Specification of `moveRevCode`: from `base` it reaches `base + 3` within `2 * |w| + 1`
steps, with `src` emptied and `dst := w.reverse ++ dst`, where `w` was the content of `src`. -/
theorem moveRev_spec {P : List Instr} {base src dst : ℕ}
    (hP : Placed P base (moveRevCode src dst base)) (hne : src ≠ dst) (s : StreamInputs) :
    ∀ (w : Word) (x : Cfg), x.pc = base → x.stopped = false → src < x.regs.length →
      dst < x.regs.length → x.regs.getD src [] = w →
      Reach P s x
        { x with
          pc := base + 3
          regs := (x.regs.set src []).set dst (w.reverse ++ x.regs.getD dst []) }
        (2 * w.length + 1) := by
  have h0 : P[base]? = some (.pop src (base+3) (base+1) (base+2)) := by
    simpa [moveRevCode] using hP 0 (by simp [moveRevCode])
  have h1 : P[base+1]? = some (.push dst false base) := by
    simpa [moveRevCode] using hP 1 (by simp [moveRevCode])
  have h2 : P[base+2]? = some (.push dst true base) := by
    simpa [moveRevCode] using hP 2 (by simp [moveRevCode])
  intro w
  induction w with
  | nil =>
    intro x hpc hst hsrc hdst hw
    refine (reach_pop_nil hst hpc h0 hw).of_eq ?_
    simp only [List.reverse_nil, List.nil_append]
    rw [set_eq_self_of_getD _ _ _ hw, set_getD_self]
  | cons b w ih =>
    intro x hpc hst hsrc hdst hw
    have hA := reach_pop_cons (s := s) hst hpc h0 hw
    let x₁ : Cfg := { x with pc := if b then base+2 else base+1, regs := x.regs.set src w }
    let x₂ : Cfg :=
      { x with pc := base, regs := (x.regs.set src w).set dst (b :: x.regs.getD dst []) }
    have hB : Reach P s x₁ x₂ 1 := by
      cases b
      · exact (reach_ins (x := x₁) hst rfl h1).of_eq (by
          simp only [x₁, x₂, stepIns, getD_set_ne _ _ _ _ hne])
      · exact (reach_ins (x := x₁) hst rfl h2).of_eq (by
          simp only [x₁, x₂, stepIns, getD_set_ne _ _ _ _ hne])
    have hC := ih x₂ rfl hst (by simpa [x₂] using hsrc) (by simpa [x₂] using hdst) (by
        simp only [x₂]
        rw [getD_set_ne _ _ _ _ (Ne.symm hne), getD_set_same _ _ _ hsrc])
    refine ((hA.trans hB).trans hC).mono (by simp; omega) |>.of_eq ?_
    simp only [x₂, Cfg.mk.injEq, true_and, and_true]
    apply list_eq_of_getD
    · simp only [List.length_set]
    · intro i
      simp only [getD_set, List.length_set]
      by_cases hi1 : dst = i <;> by_cases hi2 : src = i <;> simp_all

/-- Pop `src` until empty, pushing each bit onto both `d₁` and `d₂`. -/
def moveRev2Code (src d₁ d₂ base : ℕ) : List Instr :=
  [.pop src (base+5) (base+1) (base+3), .push d₁ false (base+2), .push d₂ false base,
   .push d₁ true (base+4), .push d₂ true base]

/-- Specification of `moveRev2Code`: from `base` it reaches `base + 5` within `3 * |w| + 1`
steps, with `src` emptied and `d₁`, `d₂` each receiving `w.reverse` in front, where `w` was
the content of `src`. -/
theorem moveRev2_spec {P : List Instr} {base src d₁ d₂ : ℕ}
    (hP : Placed P base (moveRev2Code src d₁ d₂ base)) (h1 : src ≠ d₁) (h2 : src ≠ d₂)
    (h12 : d₁ ≠ d₂) (s : StreamInputs) :
    ∀ (w : Word) (x : Cfg), x.pc = base → x.stopped = false → src < x.regs.length →
      d₁ < x.regs.length → d₂ < x.regs.length → x.regs.getD src [] = w →
      Reach P s x
        { x with
          pc := base + 5
          regs := ((x.regs.set src []).set d₁ (w.reverse ++ x.regs.getD d₁ [])).set d₂
            (w.reverse ++ x.regs.getD d₂ []) }
        (3 * w.length + 1) := by
  have e0 : P[base]? = some (.pop src (base+5) (base+1) (base+3)) := by
    simpa [moveRev2Code] using hP 0 (by simp [moveRev2Code])
  have e1 : P[base+1]? = some (.push d₁ false (base+2)) := by
    simpa [moveRev2Code] using hP 1 (by simp [moveRev2Code])
  have e2 : P[base+2]? = some (.push d₂ false base) := by
    simpa [moveRev2Code] using hP 2 (by simp [moveRev2Code])
  have e3 : P[base+3]? = some (.push d₁ true (base+4)) := by
    simpa [moveRev2Code] using hP 3 (by simp [moveRev2Code])
  have e4 : P[base+4]? = some (.push d₂ true base) := by
    simpa [moveRev2Code] using hP 4 (by simp [moveRev2Code])
  intro w
  induction w with
  | nil =>
    intro x hpc hst hs hd1 hd2 hw
    refine (reach_pop_nil hst hpc e0 hw).of_eq ?_
    simp only [List.reverse_nil, List.nil_append]
    rw [set_eq_self_of_getD _ _ _ hw, set_getD_self, set_getD_self]
  | cons b w ih =>
    intro x hpc hst hs hd1 hd2 hw
    have hA := reach_pop_cons (s := s) hst hpc e0 hw
    let x₁ : Cfg := { x with pc := if b then base+3 else base+1, regs := x.regs.set src w }
    let x₂ : Cfg :=
      { x with
        pc := base
        regs := ((x.regs.set src w).set d₁ (b :: x.regs.getD d₁ [])).set d₂
          (b :: x.regs.getD d₂ []) }
    have hB : Reach P s x₁ x₂ 2 := by
      cases b
      · have := (reach_ins (x := x₁) (s := s) hst rfl e1).trans
          (reach_ins
            (x := { x₁ with
              pc := base + 2
              regs := x₁.regs.set d₁ (false :: x₁.regs.getD d₁ []) })
            (s := s) hst rfl e2)
        refine this.of_eq ?_
        simp only [x₁, x₂, stepIns, getD_set_ne _ _ _ _ h1, getD_set_ne _ _ _ _ h2,
          getD_set_ne _ _ _ _ h12]
      · have := (reach_ins (x := x₁) (s := s) hst rfl e3).trans
          (reach_ins
            (x := { x₁ with
              pc := base + 4
              regs := x₁.regs.set d₁ (true :: x₁.regs.getD d₁ []) })
            (s := s) hst rfl e4)
        refine this.of_eq ?_
        simp only [x₁, x₂, stepIns, getD_set_ne _ _ _ _ h1, getD_set_ne _ _ _ _ h2,
          getD_set_ne _ _ _ _ h12]
    have hC := ih x₂ rfl hst (by simpa [x₂] using hs) (by simpa [x₂] using hd1)
      (by simpa [x₂] using hd2) (by
        simp only [x₂]
        rw [getD_set_ne _ _ _ _ (Ne.symm h2), getD_set_ne _ _ _ _ (Ne.symm h1),
          getD_set_same _ _ _ hs])
    refine ((hA.trans hB).trans hC).mono (by simp; omega) |>.of_eq ?_
    simp only [x₂, Cfg.mk.injEq, true_and, and_true]
    apply list_eq_of_getD
    · simp only [List.length_set]
    · intro i
      simp only [getD_set, List.length_set]
      by_cases hi1 : d₁ = i <;> by_cases hi2 : src = i <;> by_cases hi3 : d₂ = i <;> simp_all

/-- Clear a register. -/
def clearCode (r base : ℕ) : List Instr := [.pop r (base+1) base base]

/-- Specification of `clearCode`: from `base` it reaches `base + 1` within `|w| + 1` steps
with register `r` emptied, where `w` was its content. -/
theorem clear_spec {P : List Instr} {base r : ℕ} (hP : Placed P base (clearCode r base))
    (s : StreamInputs) :
    ∀ (w : Word) (x : Cfg), x.pc = base → x.stopped = false → x.regs.getD r [] = w →
      Reach P s x { x with pc := base + 1, regs := x.regs.set r [] } (w.length + 1) := by
  have e0 : P[base]? = some (.pop r (base+1) base base) := by
    simpa [clearCode] using hP 0 (by simp [clearCode])
  intro w
  induction w with
  | nil =>
    intro x hpc hst hw
    exact (reach_pop_nil hst hpc e0 hw).of_eq (by rw [set_eq_self_of_getD _ _ _ hw])
  | cons b w ih =>
    intro x hpc hst hw
    have hr : r < x.regs.length := by
      by_contra h
      rw [getD_of_length_le _ _ (by omega)] at hw; cases hw
    have hA := reach_pop_cons (s := s) hst hpc e0 hw
    have hC := ih { x with pc := base, regs := x.regs.set r w } rfl hst
      (getD_set_same _ _ _ hr)
    refine (hA.trans ((Reach.refl P s _).of_eq ?_ |>.trans hC)).mono (by simp; omega) |>.of_eq ?_
    · cases b <;> rfl
    · simp only [List.set_set]

/-- Copy `src` in front of `dst` (`tmp` must be empty and is left empty). -/
def copyCode (src dst tmp base : ℕ) : List Instr :=
  moveRevCode src tmp base ++ moveRev2Code tmp src dst (base + 3)

/-- Specification of `copyCode`: from `base` it reaches `base + 8` within `5 * |src| + 2`
steps with `dst := src ++ dst` and all other registers (including `src`, `tmp`) unchanged. -/
theorem copy_spec {P : List Instr} {base src dst tmp : ℕ}
    (hP : Placed P base (copyCode src dst tmp base)) (h1 : src ≠ dst) (h2 : src ≠ tmp)
    (h3 : dst ≠ tmp) (s : StreamInputs) (x : Cfg) (hpc : x.pc = base)
    (hst : x.stopped = false) (hs : src < x.regs.length) (hd : dst < x.regs.length)
    (ht : tmp < x.regs.length) (htmp : x.regs.getD tmp [] = []) :
    Reach P s x
      { x with
        pc := base + 8
        regs := x.regs.set dst (x.regs.getD src [] ++ x.regs.getD dst []) }
      (5 * (x.regs.getD src []).length + 2) := by
  have hA := moveRev_spec (s := s) hP.left h2 _ x hpc hst hs ht rfl
  let x₁ : Cfg :=
    { x with
      pc := base + 3
      regs := (x.regs.set src []).set tmp ((x.regs.getD src []).reverse ++ x.regs.getD tmp []) }
  have hB := moveRev2_spec (s := s) (by simpa [moveRevCode] using hP.right) (Ne.symm h2)
    (Ne.symm h3) h1 ((x.regs.getD src []).reverse) x₁ (by simp [x₁]) hst
    (by simpa [x₁] using ht) (by simpa [x₁] using hs) (by simpa [x₁] using hd) (by
      simp only [x₁]; rw [getD_set_same _ _ _ (by simpa using ht), htmp, List.append_nil])
  refine (hA.trans hB).mono (by simp; omega) |>.of_eq ?_
  simp only [x₁, Cfg.mk.injEq, true_and, and_true, List.reverse_reverse]
  apply list_eq_of_getD
  · simp only [List.length_set]
  · intro i
    simp only [getD_set, List.length_set]
    by_cases hi1 : dst = i <;> by_cases hi2 : src = i <;> by_cases hi3 : tmp = i <;> simp_all

/-- Move `src` in front of `dst`, emptying `src` (`tmp` must be empty and is left empty). -/
def moveCode (src dst tmp base : ℕ) : List Instr :=
  moveRevCode src tmp base ++ moveRevCode tmp dst (base + 3)

/-- Specification of `moveCode`: from `base` it reaches `base + 6` within `4 * |src| + 2`
steps with `src` emptied, `dst := src ++ dst`, and `tmp` left empty. -/
theorem move_spec {P : List Instr} {base src dst tmp : ℕ}
    (hP : Placed P base (moveCode src dst tmp base)) (h1 : src ≠ dst) (h2 : src ≠ tmp)
    (h3 : dst ≠ tmp) (s : StreamInputs) (x : Cfg) (hpc : x.pc = base)
    (hst : x.stopped = false) (hs : src < x.regs.length) (hd : dst < x.regs.length)
    (ht : tmp < x.regs.length) (htmp : x.regs.getD tmp [] = []) :
    Reach P s x
      { x with
        pc := base + 6
        regs := (x.regs.set src []).set dst (x.regs.getD src [] ++ x.regs.getD dst []) }
      (4 * (x.regs.getD src []).length + 2) := by
  have hA := moveRev_spec (s := s) hP.left h2 _ x hpc hst hs ht rfl
  let x₁ : Cfg :=
    { x with
      pc := base + 3
      regs := (x.regs.set src []).set tmp ((x.regs.getD src []).reverse ++ x.regs.getD tmp []) }
  have hB := moveRev_spec (s := s) (by simpa [moveRevCode] using hP.right) (Ne.symm h3)
    ((x.regs.getD src []).reverse) x₁ (by simp [x₁]) hst
    (by simpa [x₁] using ht) (by simpa [x₁] using hd) (by
      simp only [x₁]; rw [getD_set_same _ _ _ (by simpa using ht), htmp, List.append_nil])
  refine (hA.trans hB).mono (by simp; omega) |>.of_eq ?_
  simp only [x₁, Cfg.mk.injEq, true_and, and_true, List.reverse_reverse]
  apply list_eq_of_getD
  · simp only [List.length_set]
  · intro i
    simp only [getD_set, List.length_set]
    by_cases hi1 : dst = i <;> by_cases hi2 : src = i <;> by_cases hi3 : tmp = i <;> simp_all

end RM
end HiraharaNanashima
