/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegCobhamRec

/-!
# Input and output loops

Reading the program stream into a register (reversed) and emitting a register bit by bit.
-/

public section

namespace HiraharaNanashima
namespace RM

/-- Two machine configurations are equal when all their components (program counter,
registers, the three stream cursors, output and the stop flag) agree. -/
theorem cfg_eq_of {c d : Cfg} (h1 : c.pc = d.pc) (h2 : c.regs = d.regs)
    (h3 : c.programCursor = d.programCursor) (h4 : c.adviceCursor = d.adviceCursor)
    (h5 : c.coinCursor = d.coinCursor) (h6 : c.output = d.output) (h7 : c.stopped = d.stopped) :
    c = d := by
  cases c; cases d; simp_all

/-- Reading loop at addresses `0, 1, 2`: read the program stream into register `1`
(reversed) until the end of the stream, then go to `3`. -/
theorem read_reach {P : List Instr} {s : StreamInputs} {w : Word}
    (hs : ∀ i, s.program i = w[i]?)
    (h0 : P[0]? = some (.program 3 1 2)) (h1 : P[1]? = some (.push 1 false 0))
    (h2 : P[2]? = some (.push 1 true 0)) :
    ∀ (u : Word) (c : Cfg), c.pc = 0 → c.stopped = false → 1 < c.regs.length →
      w.drop c.programCursor = u →
      Reach P s c
        { c with
          pc := 3
          programCursor := c.programCursor + u.length + 1
          regs := c.regs.set 1 (u.reverse ++ c.regs.getD 1 []) } (2 * u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro c hpc hst hlen hu
    have hnone : s.program c.programCursor = none := by
      rw [hs]; exact List.getElem?_eq_none (List.drop_eq_nil_iff.mp hu)
    refine (reach_ins hst hpc h0).of_eq (cfg_eq_of ?_ ?_ ?_ rfl rfl rfl rfl)
    · simp only [stepIns, hnone, streamBranch]
    · simp only [stepIns, List.reverse_nil, List.nil_append]; rw [set_getD_self]
    · simp only [stepIns, List.length_nil, Nat.add_zero]
  | cons b u ih =>
    intro c hpc hst hlen hu
    have hlt : c.programCursor < w.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hu; cases hu
    rw [List.drop_eq_getElem_cons hlt] at hu
    obtain ⟨hb, hu'⟩ := List.cons.inj hu
    have hsome : s.program c.programCursor = some b := by
      rw [hs, List.getElem?_eq_getElem hlt, hb]
    let c1 : Cfg := { c with pc := if b then 2 else 1, programCursor := c.programCursor + 1 }
    have hA : Reach P s c c1 1 := (reach_ins hst hpc h0).of_eq (by
      simp only [stepIns, hsome, c1]; cases b <;> rfl)
    let c2 : Cfg := { c1 with pc := 0, regs := c.regs.set 1 (b :: c.regs.getD 1 []) }
    have hB : Reach P s c1 c2 1 := by
      cases b
      · exact (reach_ins (x := c1) hst rfl h1).of_eq rfl
      · exact (reach_ins (x := c1) hst rfl h2).of_eq rfl
    have hC := ih c2 rfl hst (by simp [c2, hlen]) hu'
    refine ((hA.trans hB).trans hC).mono (by simp; omega) |>.of_eq
      (cfg_eq_of rfl ?_ ?_ rfl rfl rfl rfl)
    · simp only [c2]
      rw [getD_set_same _ _ _ hlen, List.set_set]
      simp
    · simp only [c2, c1, List.length_cons]; omega

/-- Emitting loop at `a, a+1, a+2`: pop register `1` emitting its bits, then go to `a+3`. -/
theorem emit_reach {P : List Instr} {s : StreamInputs} {a : ℕ}
    (hpop : P[a]? = some (.pop 1 (a + 3) (a + 1) (a + 2)))
    (he0 : P[a + 1]? = some (.emit false a)) (he1 : P[a + 2]? = some (.emit true a)) :
    ∀ (u : Word) (c : Cfg), c.pc = a → c.stopped = false → c.regs.getD 1 [] = u →
      Reach P s c
        { c with pc := a + 3, regs := c.regs.set 1 [], output := c.output ++ u }
        (2 * u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro c hpc hst hu
    refine (reach_pop_nil hst hpc hpop hu).of_eq (cfg_eq_of rfl ?_ rfl rfl rfl ?_ rfl)
    · exact (set_eq_self_of_getD _ _ _ hu).symm
    · simp
  | cons b u ih =>
    intro c hpc hst hu
    have hlen : 1 < c.regs.length := by
      by_contra h
      rw [getD_of_length_le _ _ (by omega)] at hu; cases hu
    have hA := reach_pop_cons (s := s) hst hpc hpop hu
    let c1 : Cfg := { c with pc := if b then a + 2 else a + 1, regs := c.regs.set 1 u }
    let c2 : Cfg := { c1 with pc := a, output := c.output ++ [b] }
    have hB : Reach P s c1 c2 1 := by
      cases b
      · exact (reach_ins (x := c1) hst rfl he0).of_eq rfl
      · exact (reach_ins (x := c1) hst rfl he1).of_eq rfl
    have hC := ih c2 rfl hst (by simp only [c2, c1]; rw [getD_set_same _ _ _ hlen])
    refine ((hA.trans hB).trans hC).mono (by simp; omega) |>.of_eq
      (cfg_eq_of rfl ?_ rfl rfl rfl ?_ rfl)
    · simp only [c2, c1, List.set_set]
    · simp [c2]

end RM
end HiraharaNanashima
