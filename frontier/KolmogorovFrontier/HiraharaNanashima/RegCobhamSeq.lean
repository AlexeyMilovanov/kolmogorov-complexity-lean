/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegCobhamPoly

/-!
# Sequencing and loops for register-machine fragments

Code generators `ℕ → List Instr` (base address ↦ code with absolute jump targets),
sequential composition `seq`/`seqN`, register updates over a range (`setRange`), the
`pushTrue` loop, and a generic dispatch loop `loopCode` (pop a bit of `R`, run the body
selected by the bit, push the bit onto `X`, repeat) with an invariant-based specification.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Configurations -/

/-- A configuration whose program counter is `base` equals itself with `pc := base`
and its own registers. -/
theorem cfg_eta (x : Cfg) {base : ℕ} (h : x.pc = base) :
    x = { x with pc := base, regs := x.regs } := by
  cases x; simp_all

/-! ## Code generators -/

/-- The code length does not depend on the base address. -/
def LenInv (c : ℕ → List Instr) : Prop := ∀ b b', (c b).length = (c b').length

/-- Length of a generator (at base `0`). -/
def len (c : ℕ → List Instr) : ℕ := (c 0).length

/-- For a length-invariant generator, the code at any base has length `len c`. -/
theorem LenInv.len_eq {c : ℕ → List Instr} (h : LenInv c) (b : ℕ) : (c b).length = len c :=
  h b 0

/-- Sequential composition of generators. -/
def seq (c₁ c₂ : ℕ → List Instr) (base : ℕ) : List Instr :=
  c₁ base ++ c₂ (base + (c₁ base).length)

/-- The length of a sequential composition is the sum of the lengths of its parts, the
second one placed right after the first. -/
theorem seq_length (c₁ c₂ : ℕ → List Instr) (base : ℕ) :
    (seq c₁ c₂ base).length = (c₁ base).length + (c₂ (base + (c₁ base).length)).length := by
  simp [seq]

/-- Sequential composition preserves length invariance. -/
theorem LenInv.seq {c₁ c₂ : ℕ → List Instr} (h₁ : LenInv c₁) (h₂ : LenInv c₂) :
    LenInv (seq c₁ c₂) := by
  intro b b'
  rw [seq_length, seq_length, h₁ b b', h₂ (b + (c₁ b').length) (b' + (c₁ b').length)]

/-- A constant generator (the same code at every base) is length invariant. -/
theorem LenInv.const (l : List Instr) : LenInv (fun _ => l) := fun _ _ => rfl

/-- If a sequential composition is placed in `P`, so is its first part. -/
theorem Placed.seq_left {P : List Instr} {base : ℕ} {c₁ c₂ : ℕ → List Instr}
    (h : Placed P base (seq c₁ c₂ base)) : Placed P base (c₁ base) := Placed.left h

/-- If a sequential composition is placed in `P`, so is its second part, right after the
first. -/
theorem Placed.seq_right {P : List Instr} {base : ℕ} {c₁ c₂ : ℕ → List Instr}
    (h : Placed P base (seq c₁ c₂ base)) :
    Placed P (base + (c₁ base).length) (c₂ (base + (c₁ base).length)) := Placed.right h

/-- Reaching through a sequential composition. -/
theorem reach_seq {P : List Instr} {s : StreamInputs} {x : Cfg} {c₁ c₂ : ℕ → List Instr}
    {base : ℕ} {r₁ r₂ r₃ : List Word} {B₁ B₂ : ℕ}
    (h₁ : Reach P s { x with pc := base, regs := r₁ }
      { x with pc := base + (c₁ base).length, regs := r₂ } B₁)
    (h₂ : Reach P s { x with pc := base + (c₁ base).length, regs := r₂ }
      { x with pc := base + (c₁ base).length + (c₂ (base + (c₁ base).length)).length,
               regs := r₃ } B₂) :
    Reach P s { x with pc := base, regs := r₁ }
      { x with pc := base + (seq c₁ c₂ base).length, regs := r₃ } (B₁ + B₂) := by
  refine (h₁.trans h₂).of_eq ?_
  rw [seq_length, Nat.add_assoc]

/-- Iterated sequential composition `cs 0; cs 1; …; cs (m-1)`. -/
def seqN (cs : ℕ → ℕ → List Instr) : ℕ → ℕ → List Instr
  | 0 => fun _ => []
  | k+1 => seq (seqN cs k) (cs k)

/-- An iterated sequential composition of length-invariant generators is length
invariant. -/
theorem LenInv.seqN {cs : ℕ → ℕ → List Instr} (h : ∀ k, LenInv (cs k)) :
    ∀ m, LenInv (seqN cs m)
  | 0 => LenInv.const []
  | m+1 => (LenInv.seqN h m).seq (h m)

/-- Reaching through an iterated sequential composition: if the `k`-th body takes register
state `R k` to `R (k+1)` in at most `B k` steps, the whole composition takes `R 0` to `R m`
in at most `∑ k < m, B k` steps. -/
theorem reach_seqN (cs : ℕ → ℕ → List Instr) (P : List Instr) (s : StreamInputs) (x : Cfg)
    (R : ℕ → List Word) (B : ℕ → ℕ) :
    ∀ (m base : ℕ), Placed P base (seqN cs m base) →
    (∀ k < m, ∀ base', Placed P base' (cs k base') →
      Reach P s { x with pc := base', regs := R k }
        { x with pc := base' + (cs k base').length, regs := R (k+1) } (B k)) →
    Reach P s { x with pc := base, regs := R 0 }
      { x with pc := base + (seqN cs m base).length, regs := R m }
      (∑ k ∈ Finset.range m, B k) := by
  intro m
  induction m with
  | zero =>
    intro base _ _
    exact (Reach.refl P s _).of_eq (by simp [seqN])
  | succ m ih =>
    intro base hP hstep
    have h₁ := ih base (Placed.seq_left (c₂ := cs m) hP) (fun k hk => hstep k (by omega))
    have h₂ := hstep m (by omega) _ (Placed.seq_right (c₁ := seqN cs m) hP)
    rw [Finset.sum_range_succ]
    exact reach_seq (c₁ := seqN cs m) (c₂ := cs m) h₁ h₂

/-! ## Updating a range of registers -/

/-- Registers `a, …, a+k-1` set to `vals 0, …, vals (k-1)`. -/
def setRange (rg : List Word) (a : ℕ) (vals : ℕ → Word) : ℕ → List Word
  | 0 => rg
  | k+1 => (setRange rg a vals k).set (a + k) (vals k)

/-- Updating a range of registers does not change the number of registers. -/
@[simp] theorem setRange_length (rg : List Word) (a : ℕ) (vals : ℕ → Word) (k : ℕ) :
    (setRange rg a vals k).length = rg.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [setRange, ih]

/-- Register `i` after `setRange` holds `vals (i - a)` if `a ≤ i < a + k`, and its old
content otherwise. -/
theorem setRange_getD (rg : List Word) (a : ℕ) (vals : ℕ → Word) (k : ℕ)
    (h : a + k ≤ rg.length) (i : ℕ) :
    (setRange rg a vals k).getD i [] =
      if a ≤ i ∧ i < a + k then vals (i - a) else rg.getD i [] := by
  induction k with
  | zero => simp [setRange]
  | succ k ih =>
    simp only [setRange, getD_set, setRange_length]
    rw [ih (by omega)]
    by_cases h1 : a + k = i
    · subst h1; simp; omega
    · by_cases h2 : a ≤ i ∧ i < a + k
      · simp [h1, h2]; omega
      · have h3 : ¬ (a ≤ i ∧ i < a + (k + 1)) := by omega
        simp only [h1, false_and, h2, h3]
        simp

/-! ## Pushing `true` once per bit -/

/-- `replicate n a ++ a :: l = a :: (replicate n a ++ l)`. -/
theorem replicate_append_cons {α : Type*} (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- Pop `src` until empty, pushing `true` onto `dst` for each popped bit. -/
def pushTrueCode (src dst base : ℕ) : List Instr :=
  [.pop src (base+2) (base+1) (base+1), .push dst true base]

/-- Specification of `pushTrueCode`: started with `w` in `src`, it empties `src`, prepends
`w.length` copies of `true` to `dst`, and stops at `base + 2` after `2 * w.length + 1`
steps. -/
theorem pushTrue_spec {P : List Instr} {base src dst : ℕ}
    (hP : Placed P base (pushTrueCode src dst base)) (hne : src ≠ dst) (s : StreamInputs) :
    ∀ (w : Word) (x : Cfg), x.pc = base → x.stopped = false → src < x.regs.length →
      dst < x.regs.length → x.regs.getD src [] = w →
      Reach P s x { x with pc := base + 2,
                           regs := (x.regs.set src []).set dst
                             (List.replicate w.length true ++ x.regs.getD dst []) }
        (2 * w.length + 1) := by
  have h0 : P[base]? = some (.pop src (base+2) (base+1) (base+1)) := by
    simpa [pushTrueCode] using hP 0 (by simp [pushTrueCode])
  have h1 : P[base+1]? = some (.push dst true base) := by
    simpa [pushTrueCode] using hP 1 (by simp [pushTrueCode])
  intro w
  induction w with
  | nil =>
    intro x hpc hst hsrc hdst hw
    refine (reach_pop_nil hst hpc h0 hw).of_eq ?_
    simp only [List.length_nil, List.replicate_zero, List.nil_append]
    rw [set_eq_self_of_getD _ _ _ hw, set_getD_self]
  | cons b w ih =>
    intro x hpc hst hsrc hdst hw
    have hA := reach_pop_cons (s := s) hst hpc h0 hw
    let x₁ : Cfg := { x with pc := if b then base+1 else base+1, regs := x.regs.set src w }
    let x₂ : Cfg :=
      { x with pc := base, regs := (x.regs.set src w).set dst (true :: x.regs.getD dst []) }
    have hB : Reach P s x₁ x₂ 1 :=
      (reach_ins (x := x₁) hst (by simp [x₁]) h1).of_eq (by
          simp only [x₁, x₂, stepIns, getD_set_ne _ _ _ _ hne])
    have hC := ih x₂ rfl hst (by simpa [x₂] using hsrc) (by simpa [x₂] using hdst) (by
        simp only [x₂]
        rw [getD_set_ne _ _ _ _ (Ne.symm hne), getD_set_same _ _ _ hsrc])
    refine ((hA.trans hB).trans hC).mono (by simp; omega) |>.of_eq ?_
    simp only [x₂, Cfg.mk.injEq, true_and, and_true]
    apply list_eq_of_getD
    · simp only [List.length_set]
    · intro i
      simp only [getD_set, List.length_set, List.length_cons, List.replicate_succ]
      by_cases hi1 : dst = i <;> by_cases hi2 : src = i <;> simp_all [replicate_append_cons]

/-! ## Small facts about the basic fragments -/

/-- `copyCode` consists of 8 instructions. -/
@[simp] theorem copyCode_length (a b c base : ℕ) : (copyCode a b c base).length = 8 := by
  simp [copyCode, moveRevCode, moveRev2Code]

/-- `clearCode` consists of 1 instruction. -/
@[simp] theorem clearCode_length (r base : ℕ) : (clearCode r base).length = 1 := by
  simp [clearCode]

/-- `moveCode` consists of 6 instructions. -/
@[simp] theorem moveCode_length (a b c base : ℕ) : (moveCode a b c base).length = 6 := by
  simp [moveCode, moveRevCode]

/-- `moveRevCode` consists of 3 instructions. -/
@[simp] theorem moveRevCode_length (a b base : ℕ) : (moveRevCode a b base).length = 3 := by
  simp [moveRevCode]

/-- `pushTrueCode` consists of 2 instructions. -/
@[simp] theorem pushTrueCode_length (a b base : ℕ) : (pushTrueCode a b base).length = 2 := by
  simp [pushTrueCode]

/-- `copyCode` is length invariant. -/
theorem LenInv.copyCode (a b c : ℕ) : LenInv (copyCode a b c) := by intro x y; simp
/-- `clearCode` is length invariant. -/
theorem LenInv.clearCode (r : ℕ) : LenInv (clearCode r) := by intro x y; simp
/-- `moveCode` is length invariant. -/
theorem LenInv.moveCode (a b c : ℕ) : LenInv (moveCode a b c) := by intro x y; simp
/-- `moveRevCode` is length invariant. -/
theorem LenInv.moveRevCode (a b : ℕ) : LenInv (moveRevCode a b) := by intro x y; simp
/-- `pushTrueCode` is length invariant. -/
theorem LenInv.pushTrueCode (a b : ℕ) : LenInv (pushTrueCode a b) := by intro x y; simp

/-- Two configurations `{ x with pc, regs }` with equal program counters and equal
registers are equal. -/
theorem cfg_upd_eq {x : Cfg} {a a' : ℕ} {r r' : List Word} (ha : a = a') (hr : r = r') :
    ({ x with pc := a, regs := r } : Cfg) = { x with pc := a', regs := r' } := by
  subst ha; subst hr; rfl

/-- To reach `y` from a configuration with `pc = base`, it suffices to reach it from the
same configuration written as `{ x with pc := base, regs := x.regs }`. -/
theorem Reach.start {P : List Instr} {s : StreamInputs} {x y : Cfg} {B base : ℕ}
    (hpc : x.pc = base) (h : Reach P s { x with pc := base, regs := x.regs } y B) :
    Reach P s x y B := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ht, (congrArg (run P s t) (cfg_eta x hpc)).trans e⟩

/-! ## The basic fragments in `{ x with pc, regs }` form -/

section Wrappers
variable {P : List Instr} {s : StreamInputs} {base : ℕ}

/-- `clearCode r` empties register `r` within `|rg r| + 1` steps. -/
theorem clear_reach {r : ℕ} (hP : Placed P base (clearCode r base)) (x : Cfg)
    (hst : x.stopped = false) (rg : List Word) :
    Reach P s { x with pc := base, regs := rg }
      { x with pc := base + (clearCode r base).length, regs := rg.set r [] }
      ((rg.getD r []).length + 1) :=
  (clear_spec hP s _ { x with pc := base, regs := rg } rfl hst rfl).of_eq
    (cfg_upd_eq (by simp) rfl)

/-- `copyCode src dst tmp` appends the content of `src` to `dst` (leaving `src` and the
empty scratch register `tmp` unchanged) within `5 * |rg src| + 2` steps. -/
theorem copy_reach {src dst tmp : ℕ} (hP : Placed P base (copyCode src dst tmp base))
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp) (x : Cfg) (hst : x.stopped = false)
    (rg : List Word) (hs : src < rg.length) (hd : dst < rg.length) (ht : tmp < rg.length)
    (htmp : rg.getD tmp [] = []) :
    Reach P s { x with pc := base, regs := rg }
      { x with pc := base + (copyCode src dst tmp base).length,
               regs := rg.set dst (rg.getD src [] ++ rg.getD dst []) }
      (5 * (rg.getD src []).length + 2) :=
  (copy_spec hP h1 h2 h3 s { x with pc := base, regs := rg } rfl hst hs hd ht htmp).of_eq
    (cfg_upd_eq (by simp) rfl)

/-- `moveCode src dst tmp` empties `src` and appends its content to `dst` (the scratch
register `tmp` is empty) within `4 * |rg src| + 2` steps. -/
theorem move_reach {src dst tmp : ℕ} (hP : Placed P base (moveCode src dst tmp base))
    (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp) (x : Cfg) (hst : x.stopped = false)
    (rg : List Word) (hs : src < rg.length) (hd : dst < rg.length) (ht : tmp < rg.length)
    (htmp : rg.getD tmp [] = []) :
    Reach P s { x with pc := base, regs := rg }
      { x with pc := base + (moveCode src dst tmp base).length,
               regs := (rg.set src []).set dst (rg.getD src [] ++ rg.getD dst []) }
      (4 * (rg.getD src []).length + 2) :=
  (move_spec hP h1 h2 h3 s { x with pc := base, regs := rg } rfl hst hs hd ht htmp).of_eq
    (cfg_upd_eq (by simp) rfl)

/-- `moveRevCode src dst` empties `src` and prepends its reversed content to `dst` within
`2 * |rg src| + 1` steps. -/
theorem moveRev_reach {src dst : ℕ} (hP : Placed P base (moveRevCode src dst base))
    (hne : src ≠ dst) (x : Cfg) (hst : x.stopped = false)
    (rg : List Word) (hs : src < rg.length) (hd : dst < rg.length) :
    Reach P s { x with pc := base, regs := rg }
      { x with pc := base + (moveRevCode src dst base).length,
               regs := (rg.set src []).set dst ((rg.getD src []).reverse ++ rg.getD dst []) }
      (2 * (rg.getD src []).length + 1) :=
  (moveRev_spec hP hne s _ { x with pc := base, regs := rg } rfl hst hs hd rfl).of_eq
    (cfg_upd_eq (by simp) rfl)

/-- `pushTrueCode src dst` empties `src` and prepends as many `true`s as `src` had bits
to `dst` within `2 * |rg src| + 1` steps. -/
theorem pushTrue_reach {src dst : ℕ} (hP : Placed P base (pushTrueCode src dst base))
    (hne : src ≠ dst) (x : Cfg) (hst : x.stopped = false)
    (rg : List Word) (hs : src < rg.length) (hd : dst < rg.length) :
    Reach P s { x with pc := base, regs := rg }
      { x with pc := base + (pushTrueCode src dst base).length,
               regs := (rg.set src []).set dst
                 (List.replicate (rg.getD src []).length true ++ rg.getD dst []) }
      (2 * (rg.getD src []).length + 1) :=
  (pushTrue_spec hP hne s _ { x with pc := base, regs := rg } rfl hst hs hd rfl).of_eq
    (cfg_upd_eq (by simp) rfl)

end Wrappers

/-! ## The dispatch loop -/

/-- `loop: pop R → (empty: exit) (bit b: body_b; push X b; goto loop)`. -/
def loopCode (R X : ℕ) (c₀ c₁ : ℕ → List Instr) (base : ℕ) : List Instr :=
  [.pop R (base + 3 + len c₀ + len c₁) (base + 1) (base + 2 + len c₀)] ++ c₀ (base + 1) ++
    [.push X false base] ++ c₁ (base + 2 + len c₀) ++ [.push X true base]

section Loop
variable {P : List Instr} {base R X : ℕ} {c₀ c₁ : ℕ → List Instr}

/-- The dispatch loop has `3 + len c₀ + len c₁` instructions. -/
theorem loopCode_length (h₀ : LenInv c₀) (h₁ : LenInv c₁) (base : ℕ) :
    (loopCode R X c₀ c₁ base).length = 3 + len c₀ + len c₁ := by
  simp only [loopCode, List.length_append, List.length_cons, List.length_nil, h₀.len_eq,
    h₁.len_eq]
  omega

/-- The dispatch loop of length-invariant bodies is length invariant. -/
theorem LenInv.loopCode (h₀ : LenInv c₀) (h₁ : LenInv c₁) : LenInv (loopCode R X c₀ c₁) := by
  intro b b'; rw [loopCode_length h₀ h₁, loopCode_length h₀ h₁]

/-- Placement of a code block at `b` transfers to an equal base address `b'`. -/
theorem Placed.shift {P : List Instr} {b b' : ℕ} {code : List Instr} (h : Placed P b code)
    (e : b = b') : Placed P b' code := e ▸ h

/-- A placed dispatch loop starts with the `pop R` instruction at `base`. -/
theorem loopCode_pop (hP : Placed P base (loopCode R X c₀ c₁ base)) :
    P[base]? = some (.pop R (base + 3 + len c₀ + len c₁) (base + 1) (base + 2 + len c₀)) := by
  have := hP.left.left.left.left 0 (by simp)
  simpa using this

/-- In a placed dispatch loop, the body `c₀` is placed at `base + 1`. -/
theorem loopCode_placed₀ (hP : Placed P base (loopCode R X c₀ c₁ base)) :
    Placed P (base + 1) (c₀ (base + 1)) :=
  hP.left.left.left.right.shift (by simp)

/-- In a placed dispatch loop, the instruction after `c₀` is `push X false base`. -/
theorem loopCode_push₀ (h₀ : LenInv c₀) (hP : Placed P base (loopCode R X c₀ c₁ base)) :
    P[base + 1 + len c₀]? = some (.push X false base) := by
  have := hP.left.left.right 0 (by simp)
  have e : base + ([Instr.pop R (base + 3 + len c₀ + len c₁) (base + 1) (base + 2 + len c₀)] ++
      c₀ (base + 1)).length + 0 = base + 1 + len c₀ := by
    simp [h₀.len_eq]; omega
  rw [e] at this
  simpa using this

/-- In a placed dispatch loop, the body `c₁` is placed at `base + 2 + len c₀`. -/
theorem loopCode_placed₁ (h₀ : LenInv c₀) (hP : Placed P base (loopCode R X c₀ c₁ base)) :
    Placed P (base + 2 + len c₀) (c₁ (base + 2 + len c₀)) :=
  hP.left.right.shift (by simp [h₀.len_eq]; omega)

/-- In a placed dispatch loop, the last instruction is `push X true base`. -/
theorem loopCode_push₁ (h₀ : LenInv c₀) (h₁ : LenInv c₁)
    (hP : Placed P base (loopCode R X c₀ c₁ base)) :
    P[base + 2 + len c₀ + len c₁]? = some (.push X true base) := by
  have := hP.right 0 (by simp)
  have e : base + ([Instr.pop R (base + 3 + len c₀ + len c₁) (base + 1) (base + 2 + len c₀)] ++
      c₀ (base + 1) ++ [Instr.push X false base] ++ c₁ (base + 2 + len c₀)).length + 0 =
      base + 2 + len c₀ + len c₁ := by
    simp [h₀.len_eq, h₁.len_eq]; omega
  rw [e] at this
  simpa using this

/-- The dispatch loop with an invariant `Inv w regs` (`w` = content of `R`); each body run
takes at most `B` steps. -/
theorem loop_reach (h₀ : LenInv c₀) (h₁ : LenInv c₁)
    (hP : Placed P base (loopCode R X c₀ c₁ base)) (s : StreamInputs) (x : Cfg)
    (hst : x.stopped = false) (Inv : Word → List Word → Prop) (B : ℕ)
    (hR : ∀ w rg, Inv w rg → rg.getD R [] = w)
    (hbody : ∀ (b : Bool) w rg, Inv (b :: w) rg → ∃ rg', Inv w (rg'.set X (b :: rg'.getD X [])) ∧
      Reach P s { x with pc := if b then base + 2 + len c₀ else base + 1, regs := rg.set R w }
        { x with pc := if b then base + 2 + len c₀ + len c₁ else base + 1 + len c₀,
                 regs := rg' } B) :
    ∀ w rg, Inv w rg → ∃ rg', Inv [] rg' ∧
      Reach P s { x with pc := base, regs := rg }
        { x with pc := base + (loopCode R X c₀ c₁ base).length, regs := rg' }
        (w.length * (B + 2) + 1) := by
  have hpop := loopCode_pop hP
  have hp₀ := loopCode_push₀ h₀ hP
  have hp₁ := loopCode_push₁ h₀ h₁ hP
  intro w
  induction w with
  | nil =>
    intro rg hI
    refine ⟨rg, hI, ?_⟩
    exact ((reach_pop_nil (x := { x with pc := base, regs := rg }) hst rfl hpop (hR _ _ hI)).mono
      (by simp)).of_eq (cfg_upd_eq (by rw [loopCode_length h₀ h₁]; omega) rfl)
  | cons b w ih =>
    intro rg hI
    obtain ⟨rg', hI', hbd⟩ := hbody b w rg hI
    obtain ⟨rg'', hI'', hrest⟩ := ih _ hI'
    refine ⟨rg'', hI'', ?_⟩
    have hA := reach_pop_cons (x := { x with pc := base, regs := rg }) (s := s) hst rfl hpop
      (hR _ _ hI)
    have hB : Reach P s
        { x with pc := if b then base + 2 + len c₀ + len c₁ else base + 1 + len c₀, regs := rg' }
        { x with pc := base, regs := rg'.set X (b :: rg'.getD X []) } 1 := by
      cases b
      · exact (reach_ins (x := { x with pc := base + 1 + len c₀, regs := rg' }) hst rfl hp₀).of_eq
          rfl
      · exact (reach_ins (x := { x with pc := base + 2 + len c₀ + len c₁, regs := rg' }) hst rfl
          hp₁).of_eq rfl
    refine (((hA.trans hbd).trans hB).trans hrest).mono ?_
    simp only [List.length_cons]
    ring_nf
    omega

end Loop

end RM
end HiraharaNanashima
