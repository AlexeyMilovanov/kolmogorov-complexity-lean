/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.MachinePlan

/-!
# Register machines with stream access, compiled to stream machines

A register machine (RM) has finitely many word registers used as stacks
(push/pop at the front) and the same three read-only streams and output as a
stream machine. Each RM instruction is compiled to a block of eight stream
instructions; register `r` lives on stream work tape `r` as the word
`enc w = [true,b₀,true,b₁,…]` followed by blank cells, with only blank cells to
the left of the head. One RM step costs at most eight stream steps, and stream
cursors, output and halting coincide exactly.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- The instructions of a register machine: halt, jump, push or pop a bit at the front of a
register, three-way branches on the program, advice and coin streams, and emitting an output
bit. -/
inductive Instr where
  | halt
  | jump (j : ℕ)
  | push (r : ℕ) (b : Bool) (j : ℕ)
  | pop (r : ℕ) (e z o : ℕ)
  | program (e z o : ℕ)
  | advice (e z o : ℕ)
  | coin (z o : ℕ)
  | emit (b : Bool) (j : ℕ)
  deriving DecidableEq, Repr

/-- A configuration of a register machine: program counter, register contents, the three
stream cursors, the output written so far, and the halting flag. -/
structure Cfg where
  /-- The program counter: the index of the next instruction. -/
  pc : ℕ
  /-- The contents of the registers, each a word whose front is the top. -/
  regs : List Word
  /-- The number of program-stream bits read so far. -/
  programCursor : ℕ
  /-- The number of advice-stream bits read so far. -/
  adviceCursor : ℕ
  /-- The number of coins read so far. -/
  coinCursor : ℕ
  /-- The bits emitted so far. -/
  output : Word
  /-- Whether the machine has halted. -/
  stopped : Bool
  deriving DecidableEq, Repr

/-- The pop instruction: branch on emptiness and on the removed front bit. -/
def popStep (c : Cfg) (r e z o : ℕ) : Cfg :=
  match c.regs.getD r [] with
  | [] => { c with pc := e }
  | b :: w => { c with pc := if b then o else z, regs := c.regs.set r w }

/-- The effect of one instruction on a running configuration. -/
def stepIns (s : StreamInputs) (c : Cfg) : Instr → Cfg
  | .halt => { c with stopped := true }
  | .jump j => { c with pc := j }
  | .push r b j => { c with pc := j, regs := c.regs.set r (b :: c.regs.getD r []) }
  | .pop r e z o => popStep c r e z o
  | .program e z o =>
    { c with pc := streamBranch (s.program c.programCursor) e z o,
             programCursor := c.programCursor + 1 }
  | .advice e z o =>
    { c with pc := streamBranch s.advice[c.adviceCursor]? e z o,
             adviceCursor := c.adviceCursor + 1 }
  | .coin z o =>
    { c with pc := if s.coins c.coinCursor then o else z, coinCursor := c.coinCursor + 1 }
  | .emit b j => { c with pc := j, output := c.output ++ [b] }

/-- One step of the register machine `P`: a stopped configuration stays unchanged, otherwise
the instruction at the program counter (`halt` outside the program) is executed. -/
def step (P : List Instr) (s : StreamInputs) (c : Cfg) : Cfg :=
  if c.stopped then c else stepIns s c (P[c.pc]?.getD .halt)

/-- The configuration reached from `c` after `t` steps of the register machine `P`. -/
def run (P : List Instr) (s : StreamInputs) : ℕ → Cfg → Cfg
  | 0, c => c
  | t+1, c => step P s (run P s t c)

/-- The initial configuration: program counter `start`, `numRegs` empty registers, all
cursors at zero, empty output, not stopped. -/
def init (start numRegs : ℕ) : Cfg := ⟨start, List.replicate numRegs [], 0, 0, 0, [], false⟩

/-- Running `t + 1` steps is one step after `t` steps. -/
theorem run_succ (P : List Instr) (s : StreamInputs) (t : ℕ) (c : Cfg) :
    run P s (t+1) c = step P s (run P s t c) := rfl

/-- Running `a + b` steps is running `a` steps and then `b` steps. -/
theorem run_add (P : List Instr) (s : StreamInputs) (a b : ℕ) (c : Cfg) :
    run P s (a+b) c = run P s b (run P s a c) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, run_succ, ih, run_succ]

/-- Running `t + 1` steps is `t` steps from the configuration after one step. -/
theorem run_succ' (P : List Instr) (s : StreamInputs) (t : ℕ) (c : Cfg) :
    run P s (t+1) c = run P s t (step P s c) := by
  rw [Nat.add_comm, run_add]; rfl

/-- A stopped configuration is a fixed point of `step`. -/
theorem step_stopped (P : List Instr) (s : StreamInputs) (c : Cfg) (h : c.stopped = true) :
    step P s c = c := by simp [step, h]

/-- A stopped configuration is unchanged by any number of steps. -/
theorem run_stopped (P : List Instr) (s : StreamInputs) (t : ℕ) (c : Cfg)
    (h : c.stopped = true) : run P s t c = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih, step_stopped P s c h]

/-! ## Compilation -/

/-- The stream instruction at offset `k < 8` of the block that compiles the instruction `i`
at address `pc`; jump targets are multiplied by eight. -/
def blockEntry (pc : ℕ) : Instr → ℕ → StreamInstruction
  | .halt, _ => .halt
  | .jump j, _ => .jump (8*j)
  | .push r _ _, 0 => .left r (8*pc+1)
  | .push r b _, 1 => .writeWork r b (8*pc+2)
  | .push r _ _, 2 => .left r (8*pc+3)
  | .push r _ j, _ => .writeWork r true (8*j)
  | .pop r e _ _, 0 => .readWork r (8*e) (8*pc+1)
  | .pop r _ _ _, 1 => .writeWork r false (8*pc+2)
  | .pop r _ _ _, 2 => .right r (8*pc+3)
  | .pop r _ _ _, 3 => .readWork r (8*pc+4) (8*pc+5)
  | .pop r _ _ _, 4 => .writeWork r false (8*pc+6)
  | .pop r _ _ _, 5 => .writeWork r false (8*pc+7)
  | .pop r _ z _, 6 => .right r (8*z)
  | .pop r _ _ o, _ => .right r (8*o)
  | .program e z o, _ => .program (8*e) (8*z) (8*o)
  | .advice e z o, _ => .advice (8*e) (8*z) (8*o)
  | .coin z o, _ => .coin (8*z) (8*o)
  | .emit b j, _ => .emit b (8*j)

/-- The instruction table of the compiled stream machine: eight stream instructions per
register-machine instruction. -/
def compileTable (P : List Instr) : List StreamInstruction :=
  (List.range (8 * P.length)).map (fun i => blockEntry (i / 8) (P.getD (i / 8) .halt) (i % 8))

/-- The stream machine that simulates the register machine `P` started at `start` with
`numRegs` registers, one work tape per register. -/
def compile (P : List Instr) (start numRegs : ℕ) : StreamMachine :=
  ⟨compileTable P, 8 * start, 8 * start, numRegs⟩

/-- Entry `8*pc+k` of the compiled table is entry `k` of the block of instruction `pc`. -/
theorem compile_lookup (P : List Instr) (start numRegs pc k : ℕ) (hk : k < 8) :
    (compile P start numRegs).table[8*pc+k]?.getD .halt =
      blockEntry pc (P[pc]?.getD .halt) k := by
  have hdiv : (8*pc+k)/8 = pc := by omega
  have hmod : (8*pc+k)%8 = k := by omega
  simp only [compile, compileTable, List.getElem?_map]
  by_cases hpc : pc < P.length
  · have hlt : 8*pc+k < 8*P.length := by omega
    rw [List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some, hdiv, hmod, List.getD_eq_getElem?_getD]
  · have hnone : P[pc]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_eq_none (by simp; omega)]
    simp [hnone, blockEntry]

/-- Entry `8*pc` of the compiled table is the first entry of the block of instruction `pc`. -/
theorem compile_lookup0 (P : List Instr) (start numRegs pc : ℕ) :
    (compile P start numRegs).table[8*pc]?.getD .halt =
      blockEntry pc (P[pc]?.getD .halt) 0 :=
  compile_lookup P start numRegs pc 0 (by omega)

/-! ## Tape representation -/

/-- The tape encoding of a word: each bit `b` becomes the pair `true, b`. -/
def enc (w : Word) : Word := w.flatMap (fun b => [true, b])

/-- The encoding of the empty word is empty. -/
@[simp] theorem enc_nil : enc [] = [] := rfl
/-- The encoding of `b :: w` is `true, b` followed by the encoding of `w`. -/
@[simp] theorem enc_cons (b : Bool) (w : Word) : enc (b :: w) = true :: b :: enc w := rfl

/-- The tape `p` (cells left of the head, then cells from the head on) represents the word
`w`: blanks to the left, and `enc w` followed by blanks to the right. -/
def RepTape (w : Word) (p : Word × Word) : Prop :=
  (∀ x ∈ p.1, x = false) ∧ ∃ k, p.2 = enc w ++ List.replicate k false

/-- The blank tape represents the empty word. -/
theorem repTape_init : RepTape [] ([], []) := ⟨by simp, 0, by simp⟩

/-- The stream configuration `y` simulates the register configuration `x`: state `8 * pc`,
equal cursors, output and halting flag, and tape `i` represents register `i`. -/
def Rep (x : Cfg) (y : StreamCfg) : Prop :=
  y.state = 8 * x.pc ∧ y.programCursor = x.programCursor ∧
  y.adviceCursor = x.adviceCursor ∧ y.coinCursor = x.coinCursor ∧
  y.output = x.output ∧ y.stopped = x.stopped ∧
  y.work.length = x.regs.length ∧
  ∀ i, RepTape (x.regs.getD i []) (y.work.getD i ([], []))

/-- The initial configurations of the register machine and of its compilation correspond. -/
theorem rep_init (P : List Instr) (start numRegs : ℕ) (mode : Bool) :
    Rep (init start numRegs) (initialCfg (compile P start numRegs) mode) := by
  refine ⟨by cases mode <;> rfl, rfl, rfl, rfl, rfl, rfl, by simp [init, initialCfg, compile], ?_⟩
  intro i
  simp only [init, initialCfg, compile]
  by_cases hi : i < numRegs
  · simp [List.getD_eq_getElem?_getD, hi, repTape_init]
  · simp [List.getD_eq_getElem?_getD, hi, repTape_init]

/-- The blank tape represents the empty word (restatement of `repTape_init`). -/
theorem repTape_nil_default : RepTape ([] : Word) (([] : Word), ([] : Word)) := repTape_init

/-- Updating register `r` and tape `r` together preserves the representation. -/
theorem rep_set {regs : List Word} {work : List (Word × Word)}
    (hlen : work.length = regs.length)
    (htapes : ∀ i, RepTape (regs.getD i []) (work.getD i ([], [])))
    (r : ℕ) (w : Word) (p : Word × Word) (hp : r < regs.length → RepTape w p) :
    ∀ i, RepTape ((regs.set r w).getD i []) ((work.set r p).getD i ([], [])) := by
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hir : r = i
  · subst hir
    by_cases hr : r < regs.length
    · have hr' : r < work.length := by omega
      simp [hr, hr', hp hr]
    · have hr' : ¬ r < work.length := by omega
      have := htapes r
      simp only [List.getD_eq_getElem?_getD] at this
      simpa [hr, hr'] using this
  · simpa [hir, List.getD_eq_getElem?_getD] using htapes i

end RM
end HiraharaNanashima

namespace HiraharaNanashima
namespace RM

/-! ## One-step simulation -/

/-- Move the head of the tape `p` one cell to the left (blank beyond the left end). -/
def tLeft (p : Word × Word) : Word × Word := (p.1.drop 1, p.1.headD false :: p.2)
/-- Move the head of the tape `p` one cell to the right. -/
def tRight (p : Word × Word) : Word × Word := (p.2.headD false :: p.1, p.2.drop 1)
/-- Write the bit `b` into the cell under the head of the tape `p`. -/
def tWrite (b : Bool) (p : Word × Word) : Word × Word := (p.1, b :: p.2.drop 1)

/-- Apply a tape operation to tape `t` of a work list (no-op out of range). -/
def modTape (l : List (Word × Word)) (t : ℕ) (f : Word × Word → Word × Word) :
    List (Word × Word) := l.set t (f (l[t]?.getD ([], [])))

/-- Two successive operations on the same tape compose. -/
theorem modTape_modTape (l : List (Word × Word)) (t : ℕ) (f g : Word × Word → Word × Word) :
    modTape (modTape l t f) t g = modTape l t (g ∘ f) := by
  unfold modTape
  by_cases ht : t < l.length
  · simp [ht, List.set_set]
  · have ht' : l.length ≤ t := by omega
    simp [List.set_eq_of_length_le ht', List.getElem?_eq_none ht']

/-- Applying a tape operation does not change the number of tapes. -/
theorem modTape_length (l : List (Word × Word)) (t : ℕ) (f : Word × Word → Word × Word) :
    (modTape l t f).length = l.length := by simp [modTape]

section StepLemmas
variable {M : StreamMachine} {s : StreamInputs} {y : StreamCfg}

/-- A `halt` instruction stops the stream machine. -/
theorem sf_halt (hst : y.stopped = false) (h : M.table[y.state]?.getD .halt = .halt) :
    stepFrozen M s y = { y with stopped := true } := by simp [stepFrozen, hst, h]
/-- A `jump` instruction changes only the state. -/
theorem sf_jump {j} (hst : y.stopped = false) (h : M.table[y.state]?.getD .halt = .jump j) :
    stepFrozen M s y = { y with state := j } := by simp [stepFrozen, hst, h]
/-- A `left` instruction moves the head of work tape `t` to the left and changes the state. -/
theorem sf_left {t j} (hst : y.stopped = false) (h : M.table[y.state]?.getD .halt = .left t j) :
    stepFrozen M s y = { y with state := j, work := modTape y.work t tLeft } := by
  simp [stepFrozen, hst, h, tLeft, modTape]
/-- A `right` instruction moves the head of work tape `t` to the right and changes the
state. -/
theorem sf_right {t j} (hst : y.stopped = false) (h : M.table[y.state]?.getD .halt = .right t j) :
    stepFrozen M s y = { y with state := j, work := modTape y.work t tRight } := by
  simp [stepFrozen, hst, h, tRight, modTape]
/-- A `writeWork` instruction writes `b` under the head of work tape `t`. -/
theorem sf_write {t b j} (hst : y.stopped = false)
    (h : M.table[y.state]?.getD .halt = .writeWork t b j) :
    stepFrozen M s y = { y with state := j, work := modTape y.work t (tWrite b) } := by
  simp [stepFrozen, hst, h, tWrite, modTape]
/-- A `readWork` instruction branches on the bit under the head of work tape `t`. -/
theorem sf_read {t z o} (hst : y.stopped = false)
    (h : M.table[y.state]?.getD .halt = .readWork t z o) :
    stepFrozen M s y = { y with state :=
      if (y.work[t]?.getD ([], [])).2.headD false then o else z } := by
  simp [stepFrozen, hst, h]
/-- A `program` instruction branches on the next program-stream bit and advances the
program cursor. -/
theorem sf_program {e z o} (hst : y.stopped = false)
    (h : M.table[y.state]?.getD .halt = .program e z o) :
    stepFrozen M s y = { y with
      state := streamBranch (s.program y.programCursor) e z o,
      programCursor := y.programCursor + 1 } := by
  simp [stepFrozen, hst, h]
/-- An `advice` instruction branches on the next advice-stream bit and advances the advice
cursor. -/
theorem sf_advice {e z o} (hst : y.stopped = false)
    (h : M.table[y.state]?.getD .halt = .advice e z o) :
    stepFrozen M s y = { y with
      state := streamBranch s.advice[y.adviceCursor]? e z o,
      adviceCursor := y.adviceCursor + 1 } := by
  simp [stepFrozen, hst, h]
/-- A `coin` instruction branches on the next coin and advances the coin cursor. -/
theorem sf_coin {z o} (hst : y.stopped = false)
    (h : M.table[y.state]?.getD .halt = .coin z o) :
    stepFrozen M s y = { y with
      state := if s.coins y.coinCursor then o else z, coinCursor := y.coinCursor + 1 } := by
  simp [stepFrozen, hst, h]
/-- An `emit` instruction appends `b` to the output. -/
theorem sf_emit {b j} (hst : y.stopped = false)
    (h : M.table[y.state]?.getD .halt = .emit b j) :
    stepFrozen M s y = { y with state := j, output := y.output ++ [b] } := by
  simp [stepFrozen, hst, h]

end StepLemmas

/-- Running a stream machine for `a + b` steps is running `a` steps and then `b` steps. -/
theorem streamRun_add' (M : StreamMachine) (s : StreamInputs) (a b : ℕ) (c : StreamCfg) :
    streamRun M s (a+b) c = streamRun M s b (streamRun M s a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change stepFrozen M s (streamRun M s (a+b) c) =
      stepFrozen M s (streamRun M s b (streamRun M s a c))
    rw [ih]

/-- Reading back tape `r` after replacing it by `q` gives `q`. -/
theorem getD_set_self {l : List (Word × Word)} {r : ℕ} (q : Word × Word) (hr : r < l.length) :
    (l.set r q)[r]?.getD ([], []) = q := by simp [hr]

/-- The four tape operations of a push turn a tape representing `w` into one representing
`b :: w`. -/
theorem push_tape (w : Word) (b : Bool) (p : Word × Word) (hp : RepTape w p) :
    RepTape (b :: w) (tWrite true (tLeft (tWrite b (tLeft p)))) := by
  obtain ⟨hl, k, hk⟩ := hp
  refine ⟨?_, k, ?_⟩
  · intro x hx
    simp only [tWrite, tLeft, List.drop_drop] at hx
    exact hl x (List.mem_of_mem_drop hx)
  · have h0 : p.1.headD false = false := by
      cases h : p.1 with
      | nil => rfl
      | cons a t => simp [hl a (by simp [h])]
    have h1 : (p.1.drop 1).headD false = false := by
      cases h : p.1.drop 1 with
      | nil => rfl
      | cons a t => exact hl a (List.mem_of_mem_drop (h ▸ List.mem_cons_self))
    simp [tWrite, tLeft, hk]

/-- A tape representing the empty word has a blank cell under the head. -/
theorem pop_tape_nil (p : Word × Word) (hp : RepTape [] p) : p.2.headD false = false := by
  obtain ⟨_, k, hk⟩ := hp
  rw [hk]; cases k <;> simp [List.replicate]

/-- On a tape representing `b :: w` the pop sequence sees a marker bit, then `b`, and leaves
a tape representing `w`. -/
theorem pop_tape_cons (b : Bool) (w : Word) (p : Word × Word) (hp : RepTape (b :: w) p) :
    p.2.headD false = true ∧
    (tRight (tWrite false p)).2.headD false = b ∧
    RepTape w (tRight (tWrite false (tRight (tWrite false p)))) := by
  obtain ⟨hl, k, hk⟩ := hp
  refine ⟨by simp [hk], by simp [tWrite, tRight, hk], ?_, k, ?_⟩
  · intro x hx
    simp only [tWrite, tRight, hk, enc_cons, List.cons_append, List.drop_succ_cons,
      List.drop_zero, List.headD_cons, List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · exact hx
    · exact hx
    · exact hl x hx
  · simp [tWrite, tRight, hk]

end RM
end HiraharaNanashima

namespace HiraharaNanashima
namespace RM

/-- Replacing register `r` by `w` and applying an operation `f` to tape `r` preserves the
representation, provided `f` takes a representation of the old register to one of `w`. -/
theorem rep_mod {regs : List Word} {work : List (Word × Word)}
    (hlen : work.length = regs.length)
    (htapes : ∀ i, RepTape (regs.getD i []) (work.getD i ([], [])))
    (r : ℕ) (w : Word) (f : Word × Word → Word × Word)
    (hf : RepTape (regs.getD r []) (work.getD r ([], [])) →
      RepTape w (f (work.getD r ([], [])))) :
    ∀ i, RepTape ((regs.set r w).getD i []) ((modTape work r f).getD i ([], [])) := by
  have := rep_set hlen htapes r w (f (work[r]?.getD ([], []))) (fun _ => by
    simpa [List.getD_eq_getElem?_getD] using hf (htapes r))
  simpa [modTape] using this

/-- Reading a tape with `getElem?` and `getD` agree. -/
theorem getD_eq (l : List (Word × Word)) (t : ℕ) : l[t]?.getD ([], []) = l.getD t ([], []) := by
  simp [List.getD_eq_getElem?_getD]

/-- Tape `t` after `modTape` is the operation applied to the old tape `t`. -/
theorem modTape_get (l : List (Word × Word)) (t : ℕ) (f : Word × Word → Word × Word)
    (ht : t < l.length) : (modTape l t f)[t]?.getD ([], []) = f (l[t]?.getD ([], [])) := by
  simp [modTape, ht]

/-- Scaling all three branch targets by eight scales the chosen target by eight. -/
theorem streamBranch_mul (v : Option Bool) (e z o : ℕ) :
    streamBranch v (8*e) (8*z) (8*o) = 8 * streamBranch v e z o := by
  cases v with
  | none => rfl
  | some b => cases b <;> rfl

/-- The main one-step simulation theorem. -/
theorem sim_step (P : List Instr) (start numRegs : ℕ) (s : StreamInputs) (x : Cfg)
    (y : StreamCfg) (h : Rep x y) :
    ∃ k ≤ 8, (x.stopped = false → 0 < k) ∧
      Rep (step P s x) (streamRun (compile P start numRegs) s k y) := by
  obtain ⟨hstate, hpc, hadv, hcoin, hout, hstop, hlen, htapes⟩ := h
  by_cases hx : x.stopped = true
  · refine ⟨0, by omega, by simp [hx], ?_⟩
    rw [step_stopped P s x hx]
    exact ⟨hstate, hpc, hadv, hcoin, hout, hstop, hlen, htapes⟩
  have hx' : x.stopped = false := by simpa using hx
  have hy : y.stopped = false := hstop.trans hx'
  set S := compile P start numRegs with hS
  have look : ∀ k, k < 8 → S.table[8*x.pc+k]?.getD .halt =
      blockEntry x.pc (P[x.pc]?.getD .halt) k :=
    fun k hk => compile_lookup P start numRegs x.pc k hk
  have look0 : S.table[y.state]?.getD .halt = blockEntry x.pc (P[x.pc]?.getD .halt) 0 := by
    rw [hstate]; exact look 0 (by omega)
  have hstepx : step P s x = stepIns s x (P[x.pc]?.getD .halt) := by
    unfold step; rw [ite_eq_right (by rw [hx']; decide)]
  rw [hstepx]
  cases hins : P[x.pc]?.getD .halt with
  | halt =>
    simp only [stepIns]
    refine ⟨1, by omega, fun _ => by omega, ?_⟩
    change Rep _ (stepFrozen S s y)
    rw [sf_halt hy (by rw [look0, hins]; rfl)]
    exact ⟨hstate, hpc, hadv, hcoin, hout, rfl, hlen, htapes⟩
  | jump j =>
    simp only [stepIns]
    refine ⟨1, by omega, fun _ => by omega, ?_⟩
    change Rep _ (stepFrozen S s y)
    rw [sf_jump hy (by rw [look0, hins]; rfl)]
    exact ⟨rfl, hpc, hadv, hcoin, hout, hstop, hlen, htapes⟩
  | push r b j =>
    simp only [stepIns]
    refine ⟨4, by omega, fun _ => by omega, ?_⟩
    have h1 : stepFrozen S s y = { y with state := 8*x.pc+1, work := modTape y.work r tLeft } :=
      sf_left hy (by rw [look0, hins]; rfl)
    have h2 : stepFrozen S s { y with state := 8*x.pc+1, work := modTape y.work r tLeft } =
        { y with state := 8*x.pc+2, work := modTape y.work r (tWrite b ∘ tLeft) } := by
      rw [sf_write (y := { y with state := 8*x.pc+1, work := modTape y.work r tLeft }) hy
        (by change S.table[8*x.pc+1]?.getD .halt = _; rw [look 1 (by omega), hins]; rfl)]
      simp only [modTape_modTape]
    have h3 : stepFrozen S s
          { y with state := 8*x.pc+2, work := modTape y.work r (tWrite b ∘ tLeft) } =
        { y with state := 8*x.pc+3, work := modTape y.work r (tLeft ∘ tWrite b ∘ tLeft) } := by
      rw [sf_left (y := { y with
              state := 8*x.pc+2, work := modTape y.work r (tWrite b ∘ tLeft) }) hy
        (by change S.table[8*x.pc+2]?.getD .halt = _; rw [look 2 (by omega), hins]; rfl)]
      simp only [modTape_modTape]
    have h4 : stepFrozen S s
          { y with state := 8*x.pc+3, work := modTape y.work r (tLeft ∘ tWrite b ∘ tLeft) } =
        { y with
          state := 8*j,
          work := modTape y.work r (tWrite true ∘ tLeft ∘ tWrite b ∘ tLeft) } := by
      rw [sf_write (y := { y with
              state := 8*x.pc+3, work := modTape y.work r (tLeft ∘ tWrite b ∘ tLeft) }) hy
        (by change S.table[8*x.pc+3]?.getD .halt = _; rw [look 3 (by omega), hins]; rfl)]
      simp only [modTape_modTape]
    change Rep _ (stepFrozen S s (stepFrozen S s (stepFrozen S s (stepFrozen S s y))))
    rw [h1, h2, h3, h4]
    refine ⟨rfl, hpc, hadv, hcoin, hout, hstop, by simp [modTape_length, hlen], ?_⟩
    exact rep_mod hlen htapes r _ _ (fun hp => by
      simpa [Function.comp] using push_tape _ b _ hp)
  | pop r e z o =>
    simp only [stepIns]
    cases hw : x.regs.getD r [] with
    | nil =>
      refine ⟨1, by omega, fun _ => by omega, ?_⟩
      have hp := pop_tape_nil _ (hw ▸ htapes r)
      change Rep _ (stepFrozen S s y)
      rw [sf_read hy (by rw [look0, hins]; rfl)]
      have hpop : popStep x r e z o = { x with pc := e } := by unfold popStep; rw [hw]
      change Rep (popStep x r e z o) _
      rw [hpop]
      refine ⟨?_, hpc, hadv, hcoin, hout, hstop, hlen, htapes⟩
      simp only [getD_eq, hp]; rfl
    | cons b w =>
      have hr : r < y.work.length := by
        by_contra hr
        have : x.regs.getD r [] = [] := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show x.regs.length ≤ r by omega)]
        rw [hw] at this; cases this
      obtain ⟨hp1, hp2, hp3⟩ := pop_tape_cons b w _ (hw ▸ htapes r)
      refine ⟨6, by omega, fun _ => by omega, ?_⟩
      have hpop : popStep x r e z o =
          { x with pc := if b then o else z, regs := x.regs.set r w } := by
        unfold popStep; rw [hw]
      change Rep (popStep x r e z o) _
      rw [hpop]
      have h1 : stepFrozen S s y = { y with state := 8*x.pc+1 } := by
        rw [sf_read hy (by rw [look0, hins]; rfl)]
        simp only [getD_eq, hp1]; rfl
      have h2 : stepFrozen S s { y with state := 8*x.pc+1 } =
          { y with state := 8*x.pc+2, work := modTape y.work r (tWrite false) } :=
        sf_write (y := { y with state := 8*x.pc+1 }) hy
          (by change S.table[8*x.pc+1]?.getD .halt = _; rw [look 1 (by omega), hins]; rfl)
      have h3 : stepFrozen S s
            { y with state := 8*x.pc+2, work := modTape y.work r (tWrite false) } =
          { y with state := 8*x.pc+3, work := modTape y.work r (tRight ∘ tWrite false) } := by
        rw [sf_right (y := { y with
                state := 8*x.pc+2, work := modTape y.work r (tWrite false) }) hy
          (by change S.table[8*x.pc+2]?.getD .halt = _; rw [look 2 (by omega), hins]; rfl)]
        simp only [modTape_modTape]
      have h4 : stepFrozen S s
            { y with state := 8*x.pc+3, work := modTape y.work r (tRight ∘ tWrite false) } =
          { y with state := if b then 8*x.pc+5 else 8*x.pc+4,
                   work := modTape y.work r (tRight ∘ tWrite false) } := by
        rw [sf_read (y := { y with
                state := 8*x.pc+3, work := modTape y.work r (tRight ∘ tWrite false) }) hy
          (by change S.table[8*x.pc+3]?.getD .halt = _; rw [look 3 (by omega), hins]; rfl)]
        simp only [modTape_get _ _ _ hr, Function.comp, getD_eq, hp2]
      cases b with
      | false =>
        have h5 : stepFrozen S s
              { y with state := 8*x.pc+4, work := modTape y.work r (tRight ∘ tWrite false) } =
            { y with
              state := 8*x.pc+6,
              work := modTape y.work r (tWrite false ∘ tRight ∘ tWrite false) } := by
          rw [sf_write (y := { y with
                  state := 8*x.pc+4, work := modTape y.work r (tRight ∘ tWrite false) }) hy
            (by change S.table[8*x.pc+4]?.getD .halt = _; rw [look 4 (by omega), hins]; rfl)]
          simp only [modTape_modTape]
        have h6 : stepFrozen S s
              { y with
                state := 8*x.pc+6,
                work := modTape y.work r (tWrite false ∘ tRight ∘ tWrite false) } =
            { y with
              state := 8*z,
              work := modTape y.work r (tRight ∘ tWrite false ∘ tRight ∘ tWrite false) } := by
          rw [sf_right (y := { y with
                  state := 8*x.pc+6,
                  work := modTape y.work r (tWrite false ∘ tRight ∘ tWrite false) }) hy
            (by change S.table[8*x.pc+6]?.getD .halt = _; rw [look 6 (by omega), hins]; rfl)]
          simp only [modTape_modTape]
        change Rep _ (stepFrozen S s (stepFrozen S s (stepFrozen S s
          (stepFrozen S s (stepFrozen S s (stepFrozen S s y))))))
        rw [h1, h2, h3, h4]
        simp only [Bool.false_eq_true, ite_false]
        rw [h5, h6]
        refine ⟨rfl, hpc, hadv, hcoin, hout, hstop, by simp [modTape_length, hlen], ?_⟩
        exact rep_mod hlen htapes r _ _ (fun hp => (pop_tape_cons false w _ (hw ▸ hp)).2.2)
      | true =>
        have h5 : stepFrozen S s
              { y with state := 8*x.pc+5, work := modTape y.work r (tRight ∘ tWrite false) } =
            { y with
              state := 8*x.pc+7,
              work := modTape y.work r (tWrite false ∘ tRight ∘ tWrite false) } := by
          rw [sf_write (y := { y with
                  state := 8*x.pc+5, work := modTape y.work r (tRight ∘ tWrite false) }) hy
            (by change S.table[8*x.pc+5]?.getD .halt = _; rw [look 5 (by omega), hins]; rfl)]
          simp only [modTape_modTape]
        have h6 : stepFrozen S s
              { y with
                state := 8*x.pc+7,
                work := modTape y.work r (tWrite false ∘ tRight ∘ tWrite false) } =
            { y with
              state := 8*o,
              work := modTape y.work r (tRight ∘ tWrite false ∘ tRight ∘ tWrite false) } := by
          rw [sf_right (y := { y with
                  state := 8*x.pc+7,
                  work := modTape y.work r (tWrite false ∘ tRight ∘ tWrite false) }) hy
            (by change S.table[8*x.pc+7]?.getD .halt = _; rw [look 7 (by omega), hins]; rfl)]
          simp only [modTape_modTape]
        change Rep _ (stepFrozen S s (stepFrozen S s (stepFrozen S s
          (stepFrozen S s (stepFrozen S s (stepFrozen S s y))))))
        rw [h1, h2, h3, h4]
        simp only [ite_true]
        rw [h5, h6]
        refine ⟨rfl, hpc, hadv, hcoin, hout, hstop, by simp [modTape_length, hlen], ?_⟩
        exact rep_mod hlen htapes r _ _ (fun hp => (pop_tape_cons true w _ (hw ▸ hp)).2.2)
  | program e z o =>
    simp only [stepIns]
    refine ⟨1, by omega, fun _ => by omega, ?_⟩
    change Rep _ (stepFrozen S s y)
    rw [sf_program hy (by rw [look0, hins]; rfl)]
    refine ⟨?_, by simp [hpc], hadv, hcoin, hout, hstop, hlen, htapes⟩
    simp only [hpc, streamBranch_mul]
  | advice e z o =>
    simp only [stepIns]
    refine ⟨1, by omega, fun _ => by omega, ?_⟩
    change Rep _ (stepFrozen S s y)
    rw [sf_advice hy (by rw [look0, hins]; rfl)]
    refine ⟨?_, hpc, by simp [hadv], hcoin, hout, hstop, hlen, htapes⟩
    simp only [hadv, streamBranch_mul]
  | coin z o =>
    simp only [stepIns]
    refine ⟨1, by omega, fun _ => by omega, ?_⟩
    change Rep _ (stepFrozen S s y)
    rw [sf_coin hy (by rw [look0, hins]; rfl)]
    refine ⟨?_, hpc, hadv, by simp [hcoin], hout, hstop, hlen, htapes⟩
    simp only [hcoin]; split <;> rfl
  | emit b j =>
    simp only [stepIns]
    refine ⟨1, by omega, fun _ => by omega, ?_⟩
    change Rep _ (stepFrozen S s y)
    rw [sf_emit hy (by rw [look0, hins]; rfl)]
    exact ⟨rfl, hpc, hadv, hcoin, by simp [hout], hstop, hlen, htapes⟩

/-- Multi-step simulation. -/
theorem sim_run (P : List Instr) (start numRegs : ℕ) (s : StreamInputs) (t : ℕ) (x : Cfg)
    (y : StreamCfg) (h : Rep x y) :
    ∃ k ≤ 8*t, Rep (run P s t x) (streamRun (compile P start numRegs) s k y) := by
  induction t with
  | zero => exact ⟨0, le_refl _, h⟩
  | succ t ih =>
    obtain ⟨k, hk, hr⟩ := ih
    obtain ⟨k', hk', _, hr'⟩ := sim_step P start numRegs s _ _ hr
    refine ⟨k + k', by omega, ?_⟩
    rw [run_succ, streamRun_add']
    exact hr'

/-- A stopped stream configuration is unchanged by any number of steps. -/
theorem streamRun_of_stopped (M : StreamMachine) (s : StreamInputs) (n : ℕ) (c : StreamCfg)
    (h : c.stopped = true) : streamRun M s n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => change stepFrozen M s (streamRun M s n c) = c; rw [ih]; simp [stepFrozen, h]

/-- End-to-end: a halted RM run is reproduced by the compiled stream machine, and the
stream machine stays halted afterwards. All cursors and the output agree. -/
theorem compile_correct (P : List Instr) (start numRegs : ℕ) (s : StreamInputs) (mode : Bool)
    (t : ℕ) (h : (run P s t (init start numRegs)).stopped = true) :
    ∃ k ≤ 8*t, ∀ T, k ≤ T →
      Rep (run P s t (init start numRegs))
        (streamRun (compile P start numRegs) s T (initialCfg (compile P start numRegs) mode)) := by
  obtain ⟨k, hk, hr⟩ := sim_run P start numRegs s t _ _ (rep_init P start numRegs mode)
  refine ⟨k, hk, fun T hT => ?_⟩
  have hstop : (streamRun (compile P start numRegs) s k
      (initialCfg (compile P start numRegs) mode)).stopped = true := hr.2.2.2.2.2.1.trans h
  rw [← Nat.add_sub_of_le hT, streamRun_add', streamRun_of_stopped _ _ _ _ hstop]
  exact hr

/-- The stream evaluator form used by `streamInterface`. -/
theorem compile_rEval (P : List Instr) (start numRegs : ℕ) (d z : Word) (T : ℕ) (R : Bits T)
    (t : ℕ) (h : (run P ⟨fun i => d[i]?, z, seedStream R⟩ t (init start numRegs)).stopped = true)
    (hT : 8 * t ≤ T) :
    (streamInterface (compile P start numRegs)).rEval T d z R =
      some (run P ⟨fun i => d[i]?, z, seedStream R⟩ t (init start numRegs)).output := by
  obtain ⟨k, hk, hall⟩ := compile_correct P start numRegs ⟨fun i => d[i]?, z, seedStream R⟩
    false t h
  have hr := hall T (le_trans hk hT)
  simp only [streamInterface]
  rw [ite_eq_left (hr.2.2.2.2.2.1.trans h), hr.2.2.2.2.1]

end RM
end HiraharaNanashima
