/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegFrag

/-!
# Compositional specifications for register-machine fragments

`Data` is a configuration without program counter and halting flag. A fragment is a
code generator with base-independent length; `Spec F pre post B` says that from any
data satisfying `pre`, the fragment placed anywhere runs to its exit producing
`post` within `B` steps.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- The data of a register-machine configuration: registers, program, advice and coin
cursors, and output, without the program counter and the halting flag. -/
structure Data where
  /-- The contents of the registers. -/
  regs : List Word
  /-- The program-stream cursor. -/
  pcur : ℕ
  /-- The advice-stream cursor. -/
  acur : ℕ
  /-- The coin-stream cursor. -/
  ccur : ℕ
  /-- The bits emitted so far. -/
  output : Word

/-- The running configuration with data `d` and program counter `pc`. -/
def Data.at (d : Data) (pc : ℕ) : Cfg := ⟨pc, d.regs, d.pcur, d.acur, d.ccur, d.output, false⟩

/-- The data of a configuration, forgetting the program counter and the halting flag. -/
def Cfg.data (x : Cfg) : Data := ⟨x.regs, x.programCursor, x.adviceCursor, x.coinCursor, x.output⟩

/-- A configuration that has not stopped is determined by its data and program counter. -/
theorem Cfg.data_at (x : Cfg) (h : x.stopped = false) : x.data.at x.pc = x := by
  cases x; simp_all [Cfg.data, Data.at]

/-- The program counter of `d.at pc` is `pc`. -/
@[simp] theorem Data.at_pc (d : Data) (pc : ℕ) : (d.at pc).pc = pc := rfl
/-- The registers of `d.at pc` are those of `d`. -/
@[simp] theorem Data.at_regs (d : Data) (pc : ℕ) : (d.at pc).regs = d.regs := rfl
/-- The configuration `d.at pc` has not stopped. -/
@[simp] theorem Data.at_stopped (d : Data) (pc : ℕ) : (d.at pc).stopped = false := rfl

/-- A code generator with base-independent length. -/
structure Frag where
  /-- The instructions of the fragment when it is placed at the given base address. -/
  code : ℕ → List Instr
  /-- The number of instructions of the fragment, whatever the base address. -/
  len : ℕ
  len_eq : ∀ b, (code b).length = len

/-- `Spec F pre post B`: placed anywhere in a program, the fragment `F` started on data `d`
satisfying `pre` runs to its exit, reaching data `post d` in at most `B` steps. -/
def Spec (F : Frag) (pre : StreamInputs → Data → Prop) (post : StreamInputs → Data → Data)
    (B : StreamInputs → Data → ℕ) : Prop :=
  ∀ (P : List Instr) (base : ℕ), Placed P base (F.code base) →
    ∀ s d, pre s d → Reach P s (d.at base) ((post s d).at (base + F.len)) (B s d)

/-- A specification may be weakened by strengthening the precondition and enlarging the
step bound. -/
theorem Spec.mono {F : Frag} {pre pre' : StreamInputs → Data → Prop}
    {post : StreamInputs → Data → Data} {B B' : StreamInputs → Data → ℕ}
    (h : Spec F pre post B) (hpre : ∀ s d, pre' s d → pre s d)
    (hB : ∀ s d, pre' s d → B s d ≤ B' s d) : Spec F pre' post B' :=
  fun P base hP s d hd => (h P base hP s d (hpre s d hd)).mono (hB s d hd)

/-- The postcondition may be replaced by one that agrees with it on all data satisfying
the precondition. -/
theorem Spec.congr_post {F : Frag} {pre : StreamInputs → Data → Prop}
    {post post' : StreamInputs → Data → Data} {B : StreamInputs → Data → ℕ}
    (h : Spec F pre post B) (he : ∀ s d, pre s d → post s d = post' s d) : Spec F pre post' B :=
  fun P base hP s d hd => (h P base hP s d hd).of_eq (by rw [he s d hd])

/-! ## Sequencing -/

/-- Sequential composition of fragments: run `F`, then `G` placed right after it. -/
def Frag.seq (F G : Frag) : Frag where
  code b := F.code b ++ G.code (b + F.len)
  len := F.len + G.len
  len_eq b := by simp [F.len_eq, G.len_eq]

/-- Sequential composition of fragments. -/
infixr:60 " ;; " => Frag.seq

/-- Specifications compose along sequencing: the postcondition of `F` must imply the
precondition of `G`, and the step bounds add. -/
theorem Spec.seq {F G : Frag} {pre₁ pre₂ : StreamInputs → Data → Prop}
    {post₁ post₂ : StreamInputs → Data → Data} {B₁ B₂ : StreamInputs → Data → ℕ}
    (h₁ : Spec F pre₁ post₁ B₁) (h₂ : Spec G pre₂ post₂ B₂)
    (hmid : ∀ s d, pre₁ s d → pre₂ s (post₁ s d)) :
    Spec (F ;; G) pre₁ (fun s d => post₂ s (post₁ s d)) (fun s d => B₁ s d + B₂ s (post₁ s d)) := by
  intro P base hP s d hd
  have hP₁ : Placed P base (F.code base) := hP.left
  have hP₂ : Placed P (base + F.len) (G.code (base + F.len)) := by
    have := hP.right; rwa [F.len_eq] at this
  have := (h₁ P base hP₁ s d hd).trans (h₂ P (base + F.len) hP₂ s _ (hmid s d hd))
  simpa [Frag.seq, Nat.add_assoc] using this

/-! ## Basic fragments -/

/-- The empty fragment. -/
def Frag.empty : Frag := ⟨fun _ => [], 0, fun _ => rfl⟩

/-- The empty fragment leaves the data unchanged in zero steps. -/
theorem Spec.empty : Spec Frag.empty (fun _ _ => True) (fun _ d => d) (fun _ _ => 0) := by
  intro P base _ s d _
  simpa [Frag.empty] using Reach.refl P s (d.at base)

/-- The one-instruction fragment pushing the bit `b` onto the front of register `r`. -/
def Frag.push (r : ℕ) (b : Bool) : Frag := ⟨fun base => [.push r b (base + 1)], 1, fun _ => rfl⟩

/-- `Frag.push r b` pushes `b` onto register `r` in one step. -/
theorem Spec.push (r : ℕ) (b : Bool) :
    Spec (Frag.push r b) (fun _ _ => True)
      (fun _ d => { d with regs := d.regs.set r (b :: d.regs.getD r []) }) (fun _ _ => 1) := by
  intro P base hP s d _
  have h0 : P[base]? = some (.push r b (base + 1)) := by
    simpa [Frag.push] using hP 0 (by simp [Frag.push])
  exact (reach_ins (s := s) rfl rfl h0).of_eq rfl

/-- The one-instruction fragment appending the bit `b` to the output. -/
def Frag.emit (b : Bool) : Frag := ⟨fun base => [.emit b (base + 1)], 1, fun _ => rfl⟩

/-- `Frag.emit b` appends `b` to the output in one step. -/
theorem Spec.emit (b : Bool) :
    Spec (Frag.emit b) (fun _ _ => True)
      (fun _ d => { d with output := d.output ++ [b] }) (fun _ _ => 1) := by
  intro P base hP s d _
  have h0 : P[base]? = some (.emit b (base + 1)) := by
    simpa [Frag.emit] using hP 0 (by simp [Frag.emit])
  exact (reach_ins (s := s) rfl rfl h0).of_eq rfl

/-- Wrap the verified loops of `RegFrag`. -/
def Frag.clear (r : ℕ) : Frag := ⟨clearCode r, 1, fun _ => rfl⟩

/-- `Frag.clear r` empties register `r` in time linear in its length. -/
theorem Spec.clear (r : ℕ) :
    Spec (Frag.clear r) (fun _ _ => True) (fun _ d => { d with regs := d.regs.set r [] })
      (fun _ d => (d.regs.getD r []).length + 1) := by
  intro P base hP s d _
  exact (clear_spec hP s _ (d.at base) rfl rfl rfl).of_eq rfl

/-- The fragment moving register `src` onto the front of register `dst`, reversed. -/
def Frag.moveRev (src dst : ℕ) : Frag := ⟨moveRevCode src dst, 3, fun _ => rfl⟩

/-- `Frag.moveRev src dst` empties `src` and prepends its reversal to `dst`, in time linear
in the length of `src`. -/
theorem Spec.moveRev (src dst : ℕ) (hne : src ≠ dst) :
    Spec (Frag.moveRev src dst) (fun _ d => src < d.regs.length ∧ dst < d.regs.length)
      (fun _ d => { d with regs :=
        (d.regs.set src []).set dst ((d.regs.getD src []).reverse ++ d.regs.getD dst []) })
      (fun _ d => 2 * (d.regs.getD src []).length + 1) := by
  intro P base hP s d hd
  exact (moveRev_spec hP hne s _ (d.at base) rfl rfl hd.1 hd.2 rfl).of_eq rfl

/-- The fragment copying register `src` onto the front of register `dst`, using the empty
register `tmp` as scratch space. -/
def Frag.copy (src dst tmp : ℕ) : Frag := ⟨copyCode src dst tmp, 8, fun _ => rfl⟩

/-- `Frag.copy src dst tmp` prepends a copy of `src` to `dst` in time linear in the length
of `src`, provided `tmp` is empty. -/
theorem Spec.copy (src dst tmp : ℕ) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp) :
    Spec (Frag.copy src dst tmp)
      (fun _ d => src < d.regs.length ∧ dst < d.regs.length ∧ tmp < d.regs.length ∧
        d.regs.getD tmp [] = [])
      (fun _ d => { d with regs := d.regs.set dst (d.regs.getD src [] ++ d.regs.getD dst []) })
      (fun _ d => 5 * (d.regs.getD src []).length + 2) := by
  intro P base hP s d hd
  exact (copy_spec hP h1 h2 h3 s (d.at base) rfl rfl hd.1 hd.2.1 hd.2.2.1 hd.2.2.2).of_eq rfl

/-- The fragment moving register `src` onto the front of register `dst` (in order), using
the empty register `tmp` as scratch space. -/
def Frag.move (src dst tmp : ℕ) : Frag := ⟨moveCode src dst tmp, 6, fun _ => rfl⟩

/-- `Frag.move src dst tmp` empties `src` and prepends its contents to `dst` in time linear
in the length of `src`, provided `tmp` is empty. -/
theorem Spec.move (src dst tmp : ℕ) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp) :
    Spec (Frag.move src dst tmp)
      (fun _ d => src < d.regs.length ∧ dst < d.regs.length ∧ tmp < d.regs.length ∧
        d.regs.getD tmp [] = [])
      (fun _ d => { d with regs :=
        (d.regs.set src []).set dst (d.regs.getD src [] ++ d.regs.getD dst []) })
      (fun _ d => 4 * (d.regs.getD src []).length + 2) := by
  intro P base hP s d hd
  exact (move_spec hP h1 h2 h3 s (d.at base) rfl rfl hd.1 hd.2.1 hd.2.2.1 hd.2.2.2).of_eq rfl

/-! ## Loop over the bits of a register (consuming them) -/

/-- `forPop r F₀ F₁`: while register `r` is nonempty, pop its front bit `b` and run `F_b`. -/
def Frag.forPop (r : ℕ) (F₀ F₁ : Frag) : Frag where
  code base := [.pop r (base + 3 + F₀.len + F₁.len) (base + 1) (base + 2 + F₀.len)] ++
    (F₀.code (base + 1) ++ ([.jump base] ++ (F₁.code (base + 2 + F₀.len) ++ [.jump base])))
  len := 3 + F₀.len + F₁.len
  len_eq b := by simp [F₀.len_eq, F₁.len_eq]; omega

/-- The data after `Frag.forPop r F₀ F₁` has consumed the word `w`: the branch transformers
`G₀`, `G₁` are applied in turn to the data with register `r` set to the remaining bits. -/
def forPopPost (r : ℕ) (G₀ G₁ : StreamInputs → Data → Data) (s : StreamInputs) :
    Word → Data → Data
  | [], d => d
  | b :: w, d => forPopPost r G₀ G₁ s w ((if b then G₁ else G₀) s { d with regs := d.regs.set r w })

/-- The step bound of `Frag.forPop r F₀ F₁` on the word `w`: two steps per bit, the bounds
of the chosen branches, and one final step for the exit test. -/
def forPopBound (r : ℕ) (G₀ G₁ : StreamInputs → Data → Data) (B₀ B₁ : StreamInputs → Data → ℕ)
    (s : StreamInputs) : Word → Data → ℕ
  | [], _ => 1
  | b :: w, d => 2 + (if b then B₁ else B₀) s { d with regs := d.regs.set r w } +
      forPopBound r G₀ G₁ B₀ B₁ s w ((if b then G₁ else G₀) s { d with regs := d.regs.set r w })

/-- Specification of the loop `Frag.forPop`: if the precondition is preserved by popping
and by both bodies, and the bodies do not touch register `r`, the loop runs the bodies
along the bits of register `r`, with postcondition `forPopPost` and bound `forPopBound`. -/
theorem Spec.forPop {r : ℕ} {F₀ F₁ : Frag} {pre : StreamInputs → Data → Prop}
    {G₀ G₁ : StreamInputs → Data → Data} {B₀ B₁ : StreamInputs → Data → ℕ}
    (h₀ : Spec F₀ pre G₀ B₀) (h₁ : Spec F₁ pre G₁ B₁)
    (hlen : ∀ s d, pre s d → r < d.regs.length)
    (hpop : ∀ s d w, pre s d → pre s { d with regs := d.regs.set r w })
    (hstay : ∀ s d, pre s d → pre s (G₀ s d) ∧ pre s (G₁ s d))
    (hr : ∀ s d, pre s d → (G₀ s d).regs.getD r [] = d.regs.getD r [] ∧
      (G₁ s d).regs.getD r [] = d.regs.getD r []) :
    Spec (Frag.forPop r F₀ F₁) pre (fun s d => forPopPost r G₀ G₁ s (d.regs.getD r []) d)
      (fun s d => forPopBound r G₀ G₁ B₀ B₁ s (d.regs.getD r []) d) := by
  intro P base hP s
  have hpop0 :
      P[base]? = some (.pop r (base + 3 + F₀.len + F₁.len) (base + 1) (base + 2 + F₀.len)) := by
    simpa [Frag.forPop] using hP 0 (by simp [Frag.forPop])
  have hrest := hP.right
  have hF₀ : Placed P (base + 1) (F₀.code (base + 1)) := by simpa using hrest.left
  have hrest₂ := hrest.right
  simp only [List.length_singleton, F₀.len_eq] at hrest₂
  have hj₀ : P[base + 1 + F₀.len]? = some (.jump base) := by
    simpa using hrest₂ 0 (by simp)
  have hrest₃ := hrest₂.right
  have hF₁ : Placed P (base + 2 + F₀.len) (F₁.code (base + 2 + F₀.len)) := by
    have := hrest₃.left; simp only [List.length_singleton] at this
    rwa [show base + 1 + F₀.len + 1 = base + 2 + F₀.len by omega] at this
  have hj₁ : P[base + 2 + F₀.len + F₁.len]? = some (.jump base) := by
    have := hrest₃.right; simp only [List.length_singleton, F₁.len_eq] at this
    simpa [show base + 1 + F₀.len + 1 + F₁.len = base + 2 + F₀.len + F₁.len by omega] using
      this 0 (by simp)
  intro d hd
  change Reach P s (d.at base)
    ((forPopPost r G₀ G₁ s (d.regs.getD r []) d).at (base + (Frag.forPop r F₀ F₁).len))
    (forPopBound r G₀ G₁ B₀ B₁ s (d.regs.getD r []) d)
  generalize hw : d.regs.getD r [] = w
  induction w generalizing d with
  | nil =>
    refine (reach_pop_nil (s := s) rfl rfl hpop0 hw).of_eq ?_
    simp [forPopPost, Data.at, Frag.forPop]; omega
  | cons b w ih =>
    have hA := reach_pop_cons (s := s) (x := d.at base) rfl rfl hpop0 hw
    let d₁ : Data := { d with regs := d.regs.set r w }
    have hd₁ : pre s d₁ := hpop s d w hd
    cases b with
    | false =>
      have hB := h₀ P (base + 1) hF₀ s d₁ hd₁
      have hC := reach_ins (s := s) (x := (G₀ s d₁).at (base + 1 + F₀.len)) rfl rfl hj₀
      have hrw : (G₀ s d₁).regs.getD r [] = w := by
        rw [(hr s d₁ hd₁).1]; exact getD_set_same _ _ _ (hlen s d hd)
      have hD := ih (G₀ s d₁) (hstay s d₁ hd₁).1 hrw
      refine ((hA.trans hB).trans (hC.trans hD)).mono ?_ |>.of_eq ?_
      · simp [forPopBound, d₁]; omega
      · simp [forPopPost, d₁]
    | true =>
      have hB := h₁ P (base + 2 + F₀.len) hF₁ s d₁ hd₁
      have hC := reach_ins (s := s) (x := (G₁ s d₁).at (base + 2 + F₀.len + F₁.len)) rfl rfl hj₁
      have hrw : (G₁ s d₁).regs.getD r [] = w := by
        rw [(hr s d₁ hd₁).2]; exact getD_set_same _ _ _ (hlen s d hd)
      have hD := ih (G₁ s d₁) (hstay s d₁ hd₁).2 hrw
      refine ((hA.trans hB).trans (hC.trans hD)).mono ?_ |>.of_eq ?_
      · simp [forPopBound, d₁]; omega
      · simp [forPopPost, d₁]

/-! ## Three-way branches -/

/-- Generic three-way branch on an instruction `mk e z o` with exits joined. -/
def Frag.branch3 (mk : ℕ → ℕ → ℕ → Instr) (FE F₀ F₁ : Frag) : Frag where
  code base :=
    let X := base + 3 + FE.len + F₀.len + F₁.len
    [mk (base + 1) (base + 2 + FE.len) (base + 3 + FE.len + F₀.len)] ++
      (FE.code (base + 1) ++ ([.jump X] ++ (F₀.code (base + 2 + FE.len) ++ ([.jump X] ++
        F₁.code (base + 3 + FE.len + F₀.len)))))
  len := 3 + FE.len + F₀.len + F₁.len
  len_eq b := by simp [FE.len_eq, F₀.len_eq, F₁.len_eq]; omega

/-- The length of a three-way branch is `3` plus the lengths of its three parts. -/
theorem Frag.branch3_len (mk : ℕ → ℕ → ℕ → Instr) (FE F₀ F₁ : Frag) :
    (Frag.branch3 mk FE F₀ F₁).len = 3 + FE.len + F₀.len + F₁.len := rfl

/-- If a three-way branch is placed in `P` at `base`, then its branching instruction, the
two exit jumps and the three parts are placed at their respective addresses. -/
theorem Frag.branch3_placed {mk : ℕ → ℕ → ℕ → Instr} {FE F₀ F₁ : Frag} {P : List Instr} {base : ℕ}
    (hP : Placed P base ((Frag.branch3 mk FE F₀ F₁).code base)) :
    P[base]? = some (mk (base + 1) (base + 2 + FE.len) (base + 3 + FE.len + F₀.len)) ∧
    Placed P (base + 1) (FE.code (base + 1)) ∧
    P[base + 1 + FE.len]? = some (.jump (base + 3 + FE.len + F₀.len + F₁.len)) ∧
    Placed P (base + 2 + FE.len) (F₀.code (base + 2 + FE.len)) ∧
    P[base + 2 + FE.len + F₀.len]? = some (.jump (base + 3 + FE.len + F₀.len + F₁.len)) ∧
    Placed P (base + 3 + FE.len + F₀.len) (F₁.code (base + 3 + FE.len + F₀.len)) := by
  have h0 := hP 0 (by simp [Frag.branch3])
  have r1 := hP.right
  simp only [List.length_singleton] at r1
  have r2 := r1.right
  simp only [FE.len_eq] at r2
  have r3 := r2.right
  simp only [List.length_singleton] at r3
  have r4 := r3.right
  simp only [F₀.len_eq] at r4
  have r5 := r4.right
  simp only [List.length_singleton] at r5
  refine ⟨by simpa [Frag.branch3] using h0, by simpa using r1.left, ?_, ?_, ?_, ?_⟩
  · have := r2.left 0 (by simp)
    simpa using this
  · have := r3.left; rwa [show base + 1 + FE.len + 1 = base + 2 + FE.len by omega] at this
  · have := r4.left 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at this
    rw [show base + 2 + FE.len + F₀.len = base + 1 + FE.len + 1 + F₀.len by omega]
    exact this
  · have := r5
    rwa [show base + 1 + FE.len + 1 + F₀.len + 1 = base + 3 + FE.len + F₀.len by omega] at this

/-- Branch on popping a register. -/
def Frag.ifPop (r : ℕ) (FE F₀ F₁ : Frag) : Frag := Frag.branch3 (fun e z o => .pop r e z o) FE F₀ F₁

/-- The data after `Frag.ifPop r`: `GE` if register `r` is empty, otherwise `G₀` or `G₁`
according to the popped bit, applied to the data with `r` set to the remaining bits. -/
def ifPopPost (r : ℕ) (GE G₀ G₁ : StreamInputs → Data → Data) (s : StreamInputs) (d : Data) :
    Data :=
  match d.regs.getD r [] with
  | [] => GE s d
  | b :: w => (if b then G₁ else G₀) s { d with regs := d.regs.set r w }

/-- The step bound of `Frag.ifPop r`: two steps (the pop and the exit jump) plus the bound
of the branch taken. -/
def ifPopBound (r : ℕ) (BE B₀ B₁ : StreamInputs → Data → ℕ) (s : StreamInputs) (d : Data) :
    ℕ :=
  match d.regs.getD r [] with
  | [] => 2 + BE s d
  | b :: w => 2 + (if b then B₁ else B₀) s { d with regs := d.regs.set r w }

/-- The precondition of `Frag.ifPop r`: the precondition of the branch taken, evaluated on
the data after the pop. -/
def ifPopPre (r : ℕ) (preE pre₀ pre₁ : StreamInputs → Data → Prop) (s : StreamInputs)
    (d : Data) : Prop :=
  match d.regs.getD r [] with
  | [] => preE s d
  | b :: w => (if b then pre₁ else pre₀) s { d with regs := d.regs.set r w }

/-- Specification of the branch `Frag.ifPop r FE F₀ F₁` on popping register `r`, in terms
of the specifications of its three branches. -/
theorem Spec.ifPop {r : ℕ} {FE F₀ F₁ : Frag} {preE pre₀ pre₁ : StreamInputs → Data → Prop}
    {GE G₀ G₁ : StreamInputs → Data → Data} {BE B₀ B₁ : StreamInputs → Data → ℕ}
    (hE : Spec FE preE GE BE) (h₀ : Spec F₀ pre₀ G₀ B₀) (h₁ : Spec F₁ pre₁ G₁ B₁) :
    Spec (Frag.ifPop r FE F₀ F₁) (ifPopPre r preE pre₀ pre₁)
      (ifPopPost r GE G₀ G₁) (ifPopBound r BE B₀ B₁) := by
  intro P base hP s d hd
  obtain ⟨hi, hPE, hjE, hP₀, hj₀, hP₁⟩ := Frag.branch3_placed hP
  have hlen : base + (Frag.ifPop r FE F₀ F₁).len = base + 3 + FE.len + F₀.len + F₁.len := by
    simp only [Frag.ifPop, Frag.branch3_len]; omega
  rw [hlen]
  cases hw : d.regs.getD r [] with
  | nil =>
    have hd' : preE s d := by unfold ifPopPre at hd; rw [hw] at hd; exact hd
    have hpost : ifPopPost r GE G₀ G₁ s d = GE s d := by unfold ifPopPost; rw [hw]
    have hbound : ifPopBound r BE B₀ B₁ s d = 2 + BE s d := by unfold ifPopBound; rw [hw]
    have hA := reach_pop_nil (s := s) (x := d.at base) rfl rfl hi hw
    have hB := hE P (base + 1) hPE s d hd'
    have hC := reach_ins (s := s) (x := (GE s d).at (base + 1 + FE.len)) rfl rfl hjE
    rw [hpost, hbound]
    refine ((hA.trans hB).trans hC).mono (by omega) |>.of_eq ?_
    simp [stepIns, Data.at]
  | cons b w =>
    have hd' : (if b then pre₁ else pre₀) s { d with regs := d.regs.set r w } := by
      unfold ifPopPre at hd; rw [hw] at hd; exact hd
    have hpost : ifPopPost r GE G₀ G₁ s d =
        (if b then G₁ else G₀) s { d with regs := d.regs.set r w } := by
      unfold ifPopPost; rw [hw]
    have hbound : ifPopBound r BE B₀ B₁ s d =
        2 + (if b then B₁ else B₀) s { d with regs := d.regs.set r w } := by
      unfold ifPopBound; rw [hw]
    rw [hpost, hbound]
    have hA := reach_pop_cons (s := s) (x := d.at base) rfl rfl hi hw
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hd' ⊢
      have hB := h₀ P (base + 2 + FE.len) hP₀ s _ hd'
      have hC := reach_ins (s := s)
        (x := (G₀ s { d with regs := d.regs.set r w }).at (base + 2 + FE.len + F₀.len))
        rfl rfl hj₀
      refine ((hA.trans hB).trans hC).mono (by omega) |>.of_eq ?_
      simp [stepIns, Data.at]
    | true =>
      simp only [↓reduceIte] at hd' ⊢
      have hB := h₁ P (base + 3 + FE.len + F₀.len) hP₁ s _ hd'
      refine (hA.trans hB).mono (by omega) |>.of_eq ?_
      congr 1

/-- Branch on reading the program stream. -/
def Frag.ifProgram (FE F₀ F₁ : Frag) : Frag := Frag.branch3 (fun e z o => .program e z o) FE F₀ F₁

/-- Selects `e`, `z` or `o` according to whether the stream cell `x` is absent, `false`
or `true`. -/
def streamCase {α : Type} (x : Option Bool) (e z o : α) : α :=
  match x with
  | none => e
  | some false => z
  | some true => o

/-- Specification of the branch `Frag.ifProgram` on the next bit of the program stream,
which advances the program cursor. -/
theorem Spec.ifProgram {FE F₀ F₁ : Frag} {preE pre₀ pre₁ : StreamInputs → Data → Prop}
    {GE G₀ G₁ : StreamInputs → Data → Data} {BE B₀ B₁ : StreamInputs → Data → ℕ}
    (hE : Spec FE preE GE BE) (h₀ : Spec F₀ pre₀ G₀ B₀) (h₁ : Spec F₁ pre₁ G₁ B₁) :
    Spec (Frag.ifProgram FE F₀ F₁)
      (fun s d => streamCase (s.program d.pcur) preE pre₀ pre₁ s { d with pcur := d.pcur + 1 })
      (fun s d => streamCase (s.program d.pcur) GE G₀ G₁ s { d with pcur := d.pcur + 1 })
      (fun s d =>
        2 + streamCase (s.program d.pcur) BE B₀ B₁ s { d with pcur := d.pcur + 1 }) := by
  intro P base hP s d hd
  obtain ⟨hi, hPE, hjE, hP₀, hj₀, hP₁⟩ := Frag.branch3_placed hP
  have hlen : base + (Frag.ifProgram FE F₀ F₁).len = base + 3 + FE.len + F₀.len + F₁.len := by
    simp only [Frag.ifProgram, Frag.branch3_len]; omega
  rw [hlen]
  have hA := reach_ins (s := s) (x := d.at base) rfl rfl hi
  cases hx : s.program d.pcur with
  | none =>
    simp only [hx, streamCase] at hd ⊢
    have hA' : Reach P s (d.at base) ({ d with pcur := d.pcur + 1 }.at (base + 1)) 1 :=
      hA.of_eq (by simp [stepIns, Data.at, hx, streamBranch])
    have hB := hE P (base + 1) hPE s _ hd
    have hC := reach_ins (s := s)
      (x := (GE s { d with pcur := d.pcur + 1 }).at (base + 1 + FE.len)) rfl rfl hjE
    refine ((hA'.trans hB).trans hC).mono (by omega) |>.of_eq ?_
    simp [stepIns, Data.at]
  | some b =>
    cases b with
    | false =>
      simp only [hx, streamCase] at hd ⊢
      have hA' : Reach P s (d.at base) ({ d with pcur := d.pcur + 1 }.at (base + 2 + FE.len)) 1 :=
        hA.of_eq (by simp [stepIns, Data.at, hx, streamBranch])
      have hB := h₀ P (base + 2 + FE.len) hP₀ s _ hd
      have hC := reach_ins (s := s)
        (x := (G₀ s { d with pcur := d.pcur + 1 }).at (base + 2 + FE.len + F₀.len)) rfl rfl hj₀
      refine ((hA'.trans hB).trans hC).mono (by omega) |>.of_eq ?_
      simp [stepIns, Data.at]
    | true =>
      simp only [hx, streamCase] at hd ⊢
      have hA' : Reach P s (d.at base)
          ({ d with pcur := d.pcur + 1 }.at (base + 3 + FE.len + F₀.len)) 1 :=
        hA.of_eq (by simp [stepIns, Data.at, hx, streamBranch])
      have hB := h₁ P (base + 3 + FE.len + F₀.len) hP₁ s _ hd
      refine (hA'.trans hB).mono (by omega) |>.of_eq ?_
      congr 1

/-- Branch on reading the advice stream. -/
def Frag.ifAdvice (FE F₀ F₁ : Frag) : Frag := Frag.branch3 (fun e z o => .advice e z o) FE F₀ F₁

/-- Specification of the branch `Frag.ifAdvice` on the next bit of the advice stream,
which advances the advice cursor. -/
theorem Spec.ifAdvice {FE F₀ F₁ : Frag} {preE pre₀ pre₁ : StreamInputs → Data → Prop}
    {GE G₀ G₁ : StreamInputs → Data → Data} {BE B₀ B₁ : StreamInputs → Data → ℕ}
    (hE : Spec FE preE GE BE) (h₀ : Spec F₀ pre₀ G₀ B₀) (h₁ : Spec F₁ pre₁ G₁ B₁) :
    Spec (Frag.ifAdvice FE F₀ F₁)
      (fun s d => streamCase s.advice[d.acur]? preE pre₀ pre₁ s { d with acur := d.acur + 1 })
      (fun s d => streamCase s.advice[d.acur]? GE G₀ G₁ s { d with acur := d.acur + 1 })
      (fun s d =>
        2 + streamCase s.advice[d.acur]? BE B₀ B₁ s { d with acur := d.acur + 1 }) := by
  intro P base hP s d hd
  obtain ⟨hi, hPE, hjE, hP₀, hj₀, hP₁⟩ := Frag.branch3_placed hP
  have hlen : base + (Frag.ifAdvice FE F₀ F₁).len = base + 3 + FE.len + F₀.len + F₁.len := by
    simp only [Frag.ifAdvice, Frag.branch3_len]; omega
  rw [hlen]
  have hA := reach_ins (s := s) (x := d.at base) rfl rfl hi
  cases hx : s.advice[d.acur]? with
  | none =>
    simp only [hx, streamCase] at hd ⊢
    have hA' : Reach P s (d.at base) ({ d with acur := d.acur + 1 }.at (base + 1)) 1 :=
      hA.of_eq (by simp [stepIns, Data.at, hx, streamBranch])
    have hB := hE P (base + 1) hPE s _ hd
    have hC := reach_ins (s := s)
      (x := (GE s { d with acur := d.acur + 1 }).at (base + 1 + FE.len)) rfl rfl hjE
    refine ((hA'.trans hB).trans hC).mono (by omega) |>.of_eq ?_
    simp [stepIns, Data.at]
  | some b =>
    cases b with
    | false =>
      simp only [hx, streamCase] at hd ⊢
      have hA' : Reach P s (d.at base) ({ d with acur := d.acur + 1 }.at (base + 2 + FE.len)) 1 :=
        hA.of_eq (by simp [stepIns, Data.at, hx, streamBranch])
      have hB := h₀ P (base + 2 + FE.len) hP₀ s _ hd
      have hC := reach_ins (s := s)
        (x := (G₀ s { d with acur := d.acur + 1 }).at (base + 2 + FE.len + F₀.len)) rfl rfl hj₀
      refine ((hA'.trans hB).trans hC).mono (by omega) |>.of_eq ?_
      simp [stepIns, Data.at]
    | true =>
      simp only [hx, streamCase] at hd ⊢
      have hA' : Reach P s (d.at base)
          ({ d with acur := d.acur + 1 }.at (base + 3 + FE.len + F₀.len)) 1 :=
        hA.of_eq (by simp [stepIns, Data.at, hx, streamBranch])
      have hB := h₁ P (base + 3 + FE.len + F₀.len) hP₁ s _ hd
      refine (hA'.trans hB).mono (by omega) |>.of_eq ?_
      congr 1

/-- Branch on a coin: `coin z o` jumps over the first branch. -/
def Frag.ifCoin (F₀ F₁ : Frag) : Frag where
  code base := [.coin (base + 1) (base + 2 + F₀.len)] ++
    (F₀.code (base + 1) ++ ([.jump (base + 2 + F₀.len + F₁.len)] ++ F₁.code (base + 2 + F₀.len)))
  len := 2 + F₀.len + F₁.len
  len_eq b := by simp [F₀.len_eq, F₁.len_eq]; omega

/-- Specification of the branch `Frag.ifCoin` on the next coin, which advances the coin
cursor. -/
theorem Spec.ifCoin {F₀ F₁ : Frag} {pre₀ pre₁ : StreamInputs → Data → Prop}
    {G₀ G₁ : StreamInputs → Data → Data} {B₀ B₁ : StreamInputs → Data → ℕ}
    (h₀ : Spec F₀ pre₀ G₀ B₀) (h₁ : Spec F₁ pre₁ G₁ B₁) :
    Spec (Frag.ifCoin F₀ F₁)
      (fun s d => (if s.coins d.ccur then pre₁ else pre₀) s { d with ccur := d.ccur + 1 })
      (fun s d => (if s.coins d.ccur then G₁ else G₀) s { d with ccur := d.ccur + 1 })
      (fun s d => 2 + (if s.coins d.ccur then B₁ else B₀) s { d with ccur := d.ccur + 1 }) := by
  intro P base hP s d hd
  have hi : P[base]? = some (.coin (base + 1) (base + 2 + F₀.len)) := by
    simpa [Frag.ifCoin] using hP 0 (by simp [Frag.ifCoin])
  have r1 := hP.right
  simp only [List.length_singleton] at r1
  have hP₀ : Placed P (base + 1) (F₀.code (base + 1)) := by simpa using r1.left
  have r2 := r1.right
  simp only [F₀.len_eq] at r2
  have hj : P[base + 1 + F₀.len]? = some (.jump (base + 2 + F₀.len + F₁.len)) := by
    simpa using r2.left 0 (by simp)
  have hP₁ : Placed P (base + 2 + F₀.len) (F₁.code (base + 2 + F₀.len)) := by
    have := r2.right; simp only [List.length_singleton] at this
    rwa [show base + 1 + F₀.len + 1 = base + 2 + F₀.len by omega] at this
  have hlen : base + (Frag.ifCoin F₀ F₁).len = base + 2 + F₀.len + F₁.len := by
    simp only [Frag.ifCoin]; omega
  rw [hlen]
  have hA := reach_ins (s := s) (x := d.at base) rfl rfl hi
  cases hc : s.coins d.ccur with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hd ⊢
    have hA' : Reach P s (d.at base) ({ d with ccur := d.ccur + 1 }.at (base + 1)) 1 :=
      hA.of_eq (by simp [stepIns, Data.at, hc])
    have hB := h₀ P (base + 1) hP₀ s _ hd
    have hC := reach_ins (s := s)
      (x := (G₀ s { d with ccur := d.ccur + 1 }).at (base + 1 + F₀.len)) rfl rfl hj
    refine ((hA'.trans hB).trans hC).mono (by omega) |>.of_eq ?_
    simp [stepIns, Data.at]
  | true =>
    simp only [hc, ↓reduceIte] at hd ⊢
    have hA' : Reach P s (d.at base) ({ d with ccur := d.ccur + 1 }.at (base + 2 + F₀.len)) 1 :=
      hA.of_eq (by simp [stepIns, Data.at, hc])
    have hB := h₁ P (base + 2 + F₀.len) hP₁ s _ hd
    refine (hA'.trans hB).mono (by omega) |>.of_eq ?_
    congr 1

/-! ## Whole programs -/

/-- A fragment followed by `halt`, as a complete program starting at address 0. -/
def Frag.program (F : Frag) : List Instr := F.code 0 ++ [.halt]

/-- If `F` satisfies `Spec F pre post B` and the initial data (all `numRegs` registers empty,
all cursors `0`, empty output) satisfy `pre`, then the program `F.program` halts within
`B + 1` steps in the configuration with data `post` of the initial data. -/
theorem Spec.program_halts {F : Frag} {pre : StreamInputs → Data → Prop}
    {post : StreamInputs → Data → Data} {B : StreamInputs → Data → ℕ}
    (h : Spec F pre post B) (s : StreamInputs) (numRegs : ℕ)
    (hpre : pre s ⟨List.replicate numRegs [], 0, 0, 0, []⟩) :
    ∃ t ≤ B s ⟨List.replicate numRegs [], 0, 0, 0, []⟩ + 1,
      run F.program s t (init 0 numRegs) =
        { ((post s ⟨List.replicate numRegs [], 0, 0, 0, []⟩).at F.len) with stopped := true } := by
  have hP : Placed F.program 0 (F.code 0) := by
    intro i hi
    simp only [Frag.program, Nat.zero_add]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hA := h F.program 0 hP s _ hpre
  have hhalt : F.program[0 + F.len]? = some .halt := by
    simp [Frag.program, F.len_eq]
  have hB := reach_ins (s := s)
    (x := (post s ⟨List.replicate numRegs [], 0, 0, 0, []⟩).at (0 + F.len)) rfl rfl hhalt
  obtain ⟨t, ht, he⟩ := hA.trans hB
  refine ⟨t, by omega, ?_⟩
  rw [show init 0 numRegs = (⟨List.replicate numRegs [], 0, 0, 0, []⟩ : Data).at 0 from rfl, he]
  simp [stepIns, Data.at]

end RM
end HiraharaNanashima
