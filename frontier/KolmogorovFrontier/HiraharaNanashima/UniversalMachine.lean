/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.MachinePlan

/-!
# A universal stream machine: generic machine layer and the control table of `V`

`V` has three work tapes:
* tape 0: the (normalized) table of the simulated machine `M`; the head position encodes
  `M`'s current state,
* tape 1: a unary counter with a fixed extent,
* tape 2: all of `M`'s work tapes in one canonical layout with head markers.

This file defines a generic machine semantics over an abstract finite state type, the control
states `VS` of the universal machine and its instruction function `instr`, and the machine `V`.
-/

@[expose] public section

namespace HiraharaNanashima
namespace Univ

/-! ## Generic machines over an abstract state type -/

/-- Stream instructions whose targets live in an abstract state type. -/
inductive Ins (σ : Type) where
  | halt
  | jump (next : σ)
  | program (atEnd zeroBranch oneBranch : σ)
  | advice (atEnd zeroBranch oneBranch : σ)
  | coin (zeroBranch oneBranch : σ)
  | readWork (tape : ℕ) (zeroBranch oneBranch : σ)
  | writeWork (tape : ℕ) (bit : Bool) (next : σ)
  | left (tape : ℕ) (next : σ)
  | right (tape : ℕ) (next : σ)
  | emit (bit : Bool) (next : σ)

/-- Rename the targets of an instruction to natural numbers. -/
def Ins.compile {σ : Type} (f : σ → ℕ) : Ins σ → StreamInstruction
  | .halt => .halt
  | .jump n => .jump (f n)
  | .program e z o => .program (f e) (f z) (f o)
  | .advice e z o => .advice (f e) (f z) (f o)
  | .coin z o => .coin (f z) (f o)
  | .readWork t z o => .readWork t (f z) (f o)
  | .writeWork t b n => .writeWork t b (f n)
  | .left t n => .left t (f n)
  | .right t n => .right t (f n)
  | .emit b n => .emit b (f n)

/-- Configurations with an abstract state. -/
structure GCfg (σ : Type) where
  /-- The abstract control state. -/
  st : σ
  /-- The number of program-stream bits read so far. -/
  pc : ℕ
  /-- The number of advice-stream bits read so far. -/
  ac : ℕ
  /-- The number of coins read so far. -/
  cc : ℕ
  /-- The work tapes, each a pair of the left half and the right half. -/
  work : List (Word × Word)
  /-- The bits emitted so far. -/
  out : Word
  /-- Whether the machine has halted. -/
  stopped : Bool

/-- Three-way branch on an optional bit (abstract version of `streamBranch`). -/
def brn {σ : Type} (x : Option Bool) (e z o : σ) : σ :=
  match x with
  | none => e
  | some false => z
  | some true => o

/-- Zipper move left. -/
def mvL (p : Word × Word) : Word × Word := (p.1.drop 1, p.1.headD false :: p.2)
/-- Zipper move right. -/
def mvR (p : Word × Word) : Word × Word := (p.2.headD false :: p.1, p.2.drop 1)
/-- Zipper write of the bit `b` at the head. -/
def wrT (b : Bool) (p : Word × Word) : Word × Word := (p.1, b :: p.2.drop 1)

/-- One step of a generic machine; literally `stepFrozen` with abstract states. -/
def gstep {σ : Type} (ins : σ → Ins σ) (s : StreamInputs) (c : GCfg σ) : GCfg σ :=
  if c.stopped then c else
  match ins c.st with
  | .halt => { c with stopped := true }
  | .jump j => { c with st := j }
  | .program e z o => { c with st := brn (s.program c.pc) e z o, pc := c.pc + 1 }
  | .advice e z o => { c with st := brn s.advice[c.ac]? e z o, ac := c.ac + 1 }
  | .coin z o => { c with st := if s.coins c.cc then o else z, cc := c.cc + 1 }
  | .readWork t z o => { c with st := if (c.work[t]?.getD ([], [])).2.headD false then o else z }
  | .writeWork t b j => { c with st := j, work := c.work.set t (wrT b (c.work[t]?.getD ([], []))) }
  | .left t j => { c with st := j, work := c.work.set t (mvL (c.work[t]?.getD ([], []))) }
  | .right t j => { c with st := j, work := c.work.set t (mvR (c.work[t]?.getD ([], []))) }
  | .emit b j => { c with st := j, out := c.out ++ [b] }

/-- Runs, unrolled at the front. -/
def grun {σ : Type} (ins : σ → Ins σ) (s : StreamInputs) : ℕ → GCfg σ → GCfg σ
  | 0, c => c
  | n + 1, c => grun ins s n (gstep ins s c)

/-- The configuration with the abstract state replaced by its number `f st`. -/
def GCfg.toCfg {σ : Type} (f : σ → ℕ) (c : GCfg σ) : StreamCfg :=
  ⟨f c.st, c.pc, c.ac, c.cc, c.work, c.out, c.stopped⟩

/-- Numbering commutes with the three-way branch. -/
theorem brn_compile {σ : Type} (f : σ → ℕ) (x : Option Bool) (e z o : σ) :
    f (brn x e z o) = streamBranch x (f e) (f z) (f o) := by
  rcases x with _ | _ | _ <;> rfl

/-- One step of a compiled machine on a numbered configuration agrees with the generic step. -/
theorem step_toCfg {σ : Type} (M : StreamMachine) (f : σ → ℕ) (ins : σ → Ins σ)
    (hM : ∀ q, (M.table[f q]?.getD .halt) = (ins q).compile f) (s : StreamInputs)
    (c : GCfg σ) : stepFrozen M s (c.toCfg f) = (gstep ins s c).toCfg f := by
  rcases c with ⟨st, pc, ac, cc, work, out, stopped⟩
  cases stopped
  · have h := hM st
    simp only [stepFrozen, GCfg.toCfg, gstep] at h ⊢
    rw [h]
    cases ins st
    case coin z o =>
      simp only [Ins.compile, Bool.false_eq_true, ↓reduceIte, apply_ite f]
      congr
    all_goals simp [Ins.compile, brn_compile, mvL, mvR, wrT, apply_ite f]
  · simp [stepFrozen, gstep, GCfg.toCfg]

/-- A run of `n + 1` steps is one more step after a run of `n` steps. -/
theorem grun_succ' {σ : Type} (ins : σ → Ins σ) (s : StreamInputs) (n : ℕ) (c : GCfg σ) :
    grun ins s (n + 1) c = gstep ins s (grun ins s n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [grun] at ih ⊢; rw [ih]

/-- Runs compose: `a + b` steps are `a` steps followed by `b` steps. -/
theorem grun_add {σ : Type} (ins : σ → Ins σ) (s : StreamInputs) (a b : ℕ) (c : GCfg σ) :
    grun ins s (a + b) c = grun ins s b (grun ins s a c) := by
  induction a generalizing c with
  | zero => simp [grun]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [grun]; rw [ih]

/-- Running a compiled machine on a numbered configuration agrees with the generic run. -/
theorem run_toCfg {σ : Type} (M : StreamMachine) (f : σ → ℕ) (ins : σ → Ins σ)
    (hM : ∀ q, (M.table[f q]?.getD .halt) = (ins q).compile f) (s : StreamInputs)
    (n : ℕ) (c : GCfg σ) : streamRun M s n (c.toCfg f) = (grun ins s n c).toCfg f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [streamRun, ih, grun_succ', step_toCfg M f ins hM]

/-- `d` is reachable from `c` in at most `B` steps. -/
def Reach {σ : Type} (ins : σ → Ins σ) (s : StreamInputs) (c d : GCfg σ) (B : ℕ) : Prop :=
  ∃ n, n ≤ B ∧ grun ins s n c = d

/-- Every configuration reaches itself in zero steps. -/
theorem Reach.refl {σ : Type} {ins : σ → Ins σ} {s : StreamInputs} (c : GCfg σ) (B : ℕ) :
    Reach ins s c c B := ⟨0, Nat.zero_le _, rfl⟩

/-- Reachability is transitive; the step bounds add. -/
theorem Reach.trans {σ : Type} {ins : σ → Ins σ} {s : StreamInputs} {c d e : GCfg σ}
    {B₁ B₂ : ℕ} (h₁ : Reach ins s c d B₁) (h₂ : Reach ins s d e B₂) :
    Reach ins s c e (B₁ + B₂) := by
  obtain ⟨n₁, hn₁, h₁⟩ := h₁
  obtain ⟨n₂, hn₂, h₂⟩ := h₂
  exact ⟨n₁ + n₂, by omega, by rw [grun_add, h₁, h₂]⟩

/-- Reachability within `B₁` steps implies reachability within any larger bound. -/
theorem Reach.mono {σ : Type} {ins : σ → Ins σ} {s : StreamInputs} {c d : GCfg σ}
    {B₁ B₂ : ℕ} (h : Reach ins s c d B₁) (hB : B₁ ≤ B₂) : Reach ins s c d B₂ := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by omega, h⟩

/-- Reaching `e` from the result `d` of one step gives reachability from `c` with one more
step. -/
theorem Reach.step {σ : Type} {ins : σ → Ins σ} {s : StreamInputs} {c d e : GCfg σ}
    {B : ℕ} (h₁ : gstep ins s c = d) (h₂ : Reach ins s d e B) : Reach ins s c e (B + 1) := by
  obtain ⟨n, hn, h₂⟩ := h₂
  exact ⟨n + 1, by omega, by simp only [grun, h₁, h₂]⟩

/-- An exact run of `n` steps from `c` to `d` shows `d` reachable within `n` steps. -/
theorem Reach.of_eq {σ : Type} {ins : σ → Ins σ} {s : StreamInputs} {c d : GCfg σ}
    (n : ℕ) (h : grun ins s n c = d) : Reach ins s c d n := ⟨n, le_rfl, h⟩

/-! ## Symbols of the work layout tape -/

/-- Symbols of the layout tape: bits, the head marker, the tape separator. -/
inductive Sym where
  | b (x : Bool)
  | H
  | SEP
  deriving DecidableEq, Fintype

/-- Three-cell code of a symbol; every code starts with `true`. -/
def Sym.c2 : Sym → Bool
  | .b _ => false
  | .H => true
  | .SEP => true

/-- The third code cell of a symbol. -/
def Sym.c3 : Sym → Bool
  | .b x => x
  | .H => false
  | .SEP => true

/-- The three-cell code `[true, c2, c3]` of a symbol. -/
def Sym.code (σ : Sym) : Word := [true, σ.c2, σ.c3]

/-- Decode the last two cells of a code. -/
def symOf : Bool → Bool → Sym
  | false, y => .b y
  | true, false => .H
  | true, true => .SEP

/-- Decoding the last two cells of the code of a symbol recovers the symbol. -/
theorem symOf_code (σ : Sym) : symOf σ.c2 σ.c3 = σ := by
  cases σ <;> rfl

/-- Work-tape operations of the simulated machine. -/
inductive Op where
  | rd
  | wr (b : Bool)
  | lt
  | rt
  deriving DecidableEq, Fintype

/-! ## Control states of the universal machine -/

-- deriving `Fintype` for this inductive with over a hundred constructors recurses deeply
set_option maxRecDepth 20000 in
set_option synthInstance.maxHeartbeats 2000000 in
-- the derived `Fintype` instance of this large inductive needs a larger instance search budget
set_option synthInstance.maxSize 1000000 in
/-- Control states of the universal machine `V`: initialization, the main loop, goto and
skipping in the table, and the simulation of the work-tape operations. -/
inductive VS where
  -- initialization: `m` = mode, `i` = tape being written
  | iA (m : Bool) (i : Fin 3)
  | iP (m : Bool) (i : Fin 3)
  | iB (m : Bool) (i : Fin 3)
  | iL (m : Bool) (i : Fin 3) (x : Bool)
  | iW (m : Bool) (i : Fin 3) (x : Bool)
  | uRd (m : Bool) (j : Bool)
  | uMv (m : Bool) (j : Bool)
  | uWr (m : Bool) (j : Bool)
  -- main loop and kind dispatch
  | loop
  | kr (i : Fin 12)
  | km (i : Fin 12)
  | kd (k : Fin 12)
  | halt
  | hProg
  | hAdv
  | hCoin
  | hEmit (b : Bool)
  -- skip `n+1` fields of tape 0, then `goto` (d = true) or count down (d = false)
  | skR (n : Fin 5) (d : Bool)
  | skM (n : Fin 5) (d : Bool)
  | skE (n : Fin 5) (d : Bool)
  -- goto: copy target to the counter, rewind the table, count down
  | g0 | g1 | g2 | g3 | g4
  | rwA | rwAo | rwAz | rwB | rwBo
  | cd0 | cd1 | cd | cdw | cdl
  -- find the block of a simulated tape
  | fd0 (o : Op) | fd1 (o : Op) | fd2 (o : Op) | fd3 (o : Op)
  | fl (o : Op) | flM (o : Op) | flE (o : Op)
  | sb0 (o : Op) | sb1 (o : Op) | sb2 (o : Op) | sb2b (o : Op)
  | sb3 (o : Op) | sb4 (o : Op) | sb5 (o : Op) | sb6 (o : Op)
  -- find the head marker inside the block
  | fh (o : Op) (p : Option Bool) | fh1 (o : Op) (p : Option Bool)
  | fhb (o : Op) | fhc (o : Op) | fhd (o : Op) (x : Bool)
  -- readWork
  | rdA | rdB | rdC | rdD | rdE | rdF | rdS | rdG (v : Bool) | rdH (v : Bool)
  -- writeWork
  | wA (b : Bool) | wB (b : Bool) | wC (b : Bool) | wD (b : Bool) | wE (b : Bool)
  | wF (b : Bool) | wG | wH | wS (b : Bool) | wT (b : Bool) | wU (b : Bool) | wV
  -- right
  | riA | riB | riC | riD | riE | riF
  | riG (x : Bool) | riH (x : Bool) | riI (x : Bool) | riJ (x : Bool) | riK (x : Bool)
  | riL (x : Bool) | riM | riN | riO
  | riS1 | riS2 | riS3 | riS4 | riS5 | riS6
  -- left
  | leA (x : Bool) | leB (x : Bool) | leC (x : Bool) | leD | leE | leF | leG | leH | leI | leJ
  | lN1 | lN2
  -- return the layout head to cell 0 (c = true: skip one more field before goto)
  | ret (c : Bool) | retL1 (c : Bool) | retL2 (c : Bool) | retL3 (c : Bool)
  -- shift the rest of the layout right by one symbol, carrying `c`
  | sh (c : Sym) | shR1 (c : Sym) | shR2 (c : Sym) | shR3 (c : Sym) (x : Bool)
  | shR4 (c : Sym) (x : Bool)
  | shW1 (c t : Sym) | shW2 (c t : Sym) | shW3 (c t : Sym) | shW4 (t : Sym) | shW5 (t : Sym)
  | shE1 (c : Sym) | shE2 (c : Sym) | shE3 (c : Sym) | shE4 (c : Sym) | shE5 (c : Sym)
  | shE6 | shE7
  deriving DecidableEq, Fintype

/-- The next tape to be initialized; the last tape is its own successor. -/
def nextTape : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

/-- Entry state of the handler of instruction kind `k ≥ 1`. -/
def handler (k : ℕ) : VS :=
  match k with
  | 1 => .skR 0 true
  | 2 => .hProg
  | 3 => .hAdv
  | 4 => .hCoin
  | 5 => .fd0 .rd
  | 6 => .fd0 (.wr false)
  | 7 => .fd0 (.wr true)
  | 8 => .fd0 .lt
  | 9 => .fd0 .rt
  | 10 => .hEmit false
  | 11 => .hEmit true
  | _ => .halt

/-- First state of the work-tape operation, once the head marker has been found. -/
def opStart : Op → Option Bool → VS
  | .rd, _ => .rdA
  | .wr b, _ => .wA b
  | .rt, _ => .riA
  | .lt, some x => .leA x
  | .lt, none => .lN1

/-- Continuation after skipping a field. -/
def skNext (n : Fin 5) (d : Bool) : VS :=
  if h : n.val = 0 then (if d then .g0 else .cd) else .skR ⟨n.val - 1, by omega⟩ d

/-- The instruction executed in each control state of the universal machine. -/
def instr : VS → Ins VS
  | .iA m i => .program .halt (.iB m i) (.iP m i)
  | .iP m i => .program .halt (.iL m i false) (.iL m i true)
  | .iL m i x => .left i (.iW m i x)
  | .iW m i x => .writeWork i x (.iA m i)
  | .iB m i => .program .halt (.uRd m false) (.iA m (nextTape i))
  | .uRd m j => .program .halt (if j then .cd0 else .uRd m true)
      (if m = j then .uRd m j else .uMv m j)
  | .uMv m j => .right 1 (.uWr m j)
  | .uWr m j => .writeWork 1 true (.uRd m j)
  | .loop => .right 0 (.kr 0)
  | .kr i => .readWork 0 (.kd i) (.km i)
  | .km i => .right 0 (if h : i.val + 1 < 12 then .kr ⟨i.val + 1, h⟩ else .halt)
  | .kd k => if k.val = 0 then .left 0 .halt else .right 0 (handler k.val)
  | .halt => .halt
  | .hProg => .program (.skR 0 true) (.skR 1 true) (.skR 2 true)
  | .hAdv => .advice (.skR 0 true) (.skR 1 true) (.skR 2 true)
  | .hCoin => .coin (.skR 0 true) (.skR 1 true)
  | .hEmit b => .emit b (.skR 0 true)
  | .skR n d => .readWork 0 (.skE n d) (.skM n d)
  | .skM n d => .right 0 (.skR n d)
  | .skE n d => .right 0 (skNext n d)
  | .g0 => .right 0 .g1
  | .g1 => .readWork 0 .rwA .g2
  | .g2 => .right 1 .g3
  | .g3 => .writeWork 1 true .g4
  | .g4 => .right 0 .g1
  | .rwA => .readWork 0 .rwAz .rwAo
  | .rwAo => .left 0 .rwA
  | .rwAz => .left 0 .rwB
  | .rwB => .readWork 0 .cd0 .rwBo
  | .rwBo => .left 0 .rwA
  | .cd0 => .right 0 .cd1
  | .cd1 => .right 0 .cd
  | .cd => .readWork 1 .loop .cdw
  | .cdw => .writeWork 1 false .cdl
  | .cdl => .left 1 (.skR 4 false)
  | .fd0 o => .right 2 (.fd1 o)
  | .fd1 o => .right 2 (.fd2 o)
  | .fd2 o => .right 2 (.fd3 o)
  | .fd3 o => .right 0 (.fl o)
  | .fl o => .readWork 0 (.flE o) (.flM o)
  | .flM o => .right 0 (.sb0 o)
  | .flE o => .right 0 (.fh o none)
  | .sb0 o => .right 2 (.sb1 o)
  | .sb1 o => .readWork 2 (.sb2 o) (.sb3 o)
  | .sb2 o => .right 2 (.sb2b o)
  | .sb2b o => .right 2 (.sb0 o)
  | .sb3 o => .right 2 (.sb4 o)
  | .sb4 o => .readWork 2 (.sb5 o) (.sb6 o)
  | .sb5 o => .right 2 (.sb0 o)
  | .sb6 o => .right 2 (.fl o)
  | .fh o p => .right 2 (.fh1 o p)
  | .fh1 o p => .readWork 2 (.fhb o) (opStart o p)
  | .fhb o => .right 2 (.fhc o)
  | .fhc o => .readWork 2 (.fhd o false) (.fhd o true)
  | .fhd o x => .right 2 (.fh o (some x))
  | .rdA => .right 2 .rdB
  | .rdB => .right 2 .rdC
  | .rdC => .right 2 .rdD
  | .rdD => .readWork 2 .rdE .rdS
  | .rdE => .right 2 .rdF
  | .rdF => .readWork 2 (.rdG false) (.rdG true)
  | .rdG v => .left 2 (.rdH v)
  | .rdH v => .left 2 (.ret v)
  | .rdS => .left 2 (.ret false)
  | .wA b => .right 2 (.wB b)
  | .wB b => .right 2 (.wC b)
  | .wC b => .right 2 (.wD b)
  | .wD b => .readWork 2 (.wE b) (.wS b)
  | .wE b => .right 2 (.wF b)
  | .wF b => .writeWork 2 b .wG
  | .wG => .left 2 .wH
  | .wH => .left 2 (.ret false)
  | .wS b => .writeWork 2 false (.wT b)
  | .wT b => .right 2 (.wU b)
  | .wU b => .writeWork 2 b .wV
  | .wV => .right 2 (.sh .SEP)
  | .riA => .right 2 .riB
  | .riB => .right 2 .riC
  | .riC => .right 2 .riD
  | .riD => .readWork 2 .riE .riS1
  | .riE => .right 2 .riF
  | .riF => .readWork 2 (.riG false) (.riG true)
  | .riG x => .writeWork 2 false (.riH x)
  | .riH x => .left 2 (.riI x)
  | .riI x => .writeWork 2 true (.riJ x)
  | .riJ x => .left 2 (.riK x)
  | .riK x => .left 2 (.riL x)
  | .riL x => .writeWork 2 x .riM
  | .riM => .left 2 .riN
  | .riN => .writeWork 2 false .riO
  | .riO => .left 2 (.ret false)
  | .riS1 => .left 2 .riS2
  | .riS2 => .left 2 .riS3
  | .riS3 => .left 2 .riS4
  | .riS4 => .writeWork 2 false .riS5
  | .riS5 => .right 2 .riS6
  | .riS6 => .right 2 (.sh .H)
  | .leA x => .writeWork 2 false (.leB x)
  | .leB x => .right 2 (.leC x)
  | .leC x => .writeWork 2 x .leD
  | .leD => .left 2 .leE
  | .leE => .left 2 .leF
  | .leF => .left 2 .leG
  | .leG => .writeWork 2 false .leH
  | .leH => .left 2 .leI
  | .leI => .writeWork 2 true .leJ
  | .leJ => .left 2 (.ret false)
  | .lN1 => .right 2 .lN2
  | .lN2 => .right 2 (.sh (.b false))
  | .ret c => .readWork 2 (if c then .skR 0 true else .g0) (.retL1 c)
  | .retL1 c => .left 2 (.retL2 c)
  | .retL2 c => .left 2 (.retL3 c)
  | .retL3 c => .left 2 (.ret c)
  | .sh c => .readWork 2 (.shE1 c) (.shR1 c)
  | .shR1 c => .right 2 (.shR2 c)
  | .shR2 c => .readWork 2 (.shR3 c false) (.shR3 c true)
  | .shR3 c x => .right 2 (.shR4 c x)
  | .shR4 c x => .readWork 2 (.shW1 c (symOf x false)) (.shW1 c (symOf x true))
  | .shW1 c t => .writeWork 2 c.c3 (.shW2 c t)
  | .shW2 c t => .left 2 (.shW3 c t)
  | .shW3 c t => .writeWork 2 c.c2 (.shW4 t)
  | .shW4 t => .right 2 (.shW5 t)
  | .shW5 t => .right 2 (.sh t)
  | .shE1 c => .writeWork 2 true (.shE2 c)
  | .shE2 c => .right 2 (.shE3 c)
  | .shE3 c => .writeWork 2 c.c2 (.shE4 c)
  | .shE4 c => .right 2 (.shE5 c)
  | .shE5 c => .writeWork 2 c.c3 .shE6
  | .shE6 => .left 2 .shE7
  | .shE7 => .left 2 (.ret false)

/-! ## The machine `V` -/

/-- All control states, in some fixed order. -/
noncomputable def allStates : List VS := (Finset.univ : Finset VS).toList

-- the instance `Fintype VS` unfolds to a deeply nested term of the large inductive `VS`
set_option maxRecDepth 20000 in
/-- Every control state occurs in the list `allStates`. -/
theorem mem_allStates (q : VS) : q ∈ allStates := Finset.mem_toList.2 (Finset.mem_univ q)

/-- Numbering of control states. -/
noncomputable def enc (q : VS) : ℕ := allStates.idxOf q

/-- The universal stream machine: its table is the compiled instruction function `instr`. -/
noncomputable def V : StreamMachine where
  table := allStates.map fun q => (instr q).compile enc
  qStart := enc (.iA true 0)
  rStart := enc (.iA false 0)
  workTapes := 3

/-- The table of `V` at the number of a state `q` is the compiled instruction of `q`. -/
theorem V_table (q : VS) : (V.table[enc q]?.getD .halt) = (instr q).compile enc := by
  simp [V, enc, List.getElem?_map, List.getElem?_idxOf (mem_allStates q)]

/-- Running `V` on a numbered configuration agrees with the generic run of `instr`. -/
theorem V_run (s : StreamInputs) (n : ℕ) (c : GCfg VS) :
    streamRun V s n (c.toCfg enc) = (grun instr s n c).toCfg enc :=
  run_toCfg V enc instr V_table s n c

/-! ## Configurations of `V` with three explicit tapes, and one-step evaluation -/

/-- Cursors and output, untouched by most phases. -/
structure Aux where
  /-- The program-stream cursor. -/
  pc : ℕ
  /-- The advice-stream cursor. -/
  ac : ℕ
  /-- The coin-stream cursor. -/
  cc : ℕ
  /-- The bits emitted so far. -/
  out : Word

/-- A running configuration of `V` with three explicit tapes. -/
def vc (q : VS) (t0 t1 t2 : Word × Word) (a : Aux) : GCfg VS :=
  ⟨q, a.pc, a.ac, a.cc, [t0, t1, t2], a.out, false⟩

/-- Bounded reachability for the universal machine `V`. -/
abbrev Rch (s : StreamInputs) (c d : GCfg VS) (B : ℕ) : Prop := Reach instr s c d B

/-- Reachability after `n` exact steps followed by a bounded reach adds the bounds. -/
theorem Reach.steps {σ : Type} {ins : σ → Ins σ} {s : StreamInputs} {c d e : GCfg σ}
    {B : ℕ} (n : ℕ) (h₁ : grun ins s n c = d) (h₂ : Reach ins s d e B) :
    Reach ins s c e (n + B) :=
  (Reach.of_eq n h₁).trans h₂

/-- The effect of one instruction on a configuration in `vc` form. -/
def stepI (s : StreamInputs) (q : VS) (t0 t1 t2 : Word × Word) (a : Aux) : Ins VS → GCfg VS
  | .halt => ⟨q, a.pc, a.ac, a.cc, [t0, t1, t2], a.out, true⟩
  | .jump j => vc j t0 t1 t2 a
  | .program e z o => vc (brn (s.program a.pc) e z o) t0 t1 t2 ⟨a.pc + 1, a.ac, a.cc, a.out⟩
  | .advice e z o => vc (brn s.advice[a.ac]? e z o) t0 t1 t2 ⟨a.pc, a.ac + 1, a.cc, a.out⟩
  | .coin z o => vc (if s.coins a.cc then o else z) t0 t1 t2 ⟨a.pc, a.ac, a.cc + 1, a.out⟩
  | .readWork 0 z o => vc (if t0.2.headD false then o else z) t0 t1 t2 a
  | .readWork 1 z o => vc (if t1.2.headD false then o else z) t0 t1 t2 a
  | .readWork 2 z o => vc (if t2.2.headD false then o else z) t0 t1 t2 a
  | .readWork (_ + 3) z _ => vc z t0 t1 t2 a
  | .writeWork 0 b j => vc j (wrT b t0) t1 t2 a
  | .writeWork 1 b j => vc j t0 (wrT b t1) t2 a
  | .writeWork 2 b j => vc j t0 t1 (wrT b t2) a
  | .writeWork (_ + 3) _ j => vc j t0 t1 t2 a
  | .left 0 j => vc j (mvL t0) t1 t2 a
  | .left 1 j => vc j t0 (mvL t1) t2 a
  | .left 2 j => vc j t0 t1 (mvL t2) a
  | .left (_ + 3) j => vc j t0 t1 t2 a
  | .right 0 j => vc j (mvR t0) t1 t2 a
  | .right 1 j => vc j t0 (mvR t1) t2 a
  | .right 2 j => vc j t0 t1 (mvR t2) a
  | .right (_ + 3) j => vc j t0 t1 t2 a
  | .emit b j => vc j t0 t1 t2 ⟨a.pc, a.ac, a.cc, a.out ++ [b]⟩

/-- A step of the generic machine on a `vc` configuration is `stepI` of its instruction. -/
theorem gstep_vc (s : StreamInputs) (q : VS) (t0 t1 t2 : Word × Word) (a : Aux) :
    gstep instr s (vc q t0 t1 t2 a) = stepI s q t0 t1 t2 a (instr q) := by
  unfold gstep vc
  rcases instr q with _ | _ | _ | _ | _ | ⟨_ | _ | _ | t⟩ | ⟨_ | _ | _ | t⟩ | ⟨_ | _ | _ | t⟩ |
    ⟨_ | _ | _ | t⟩ | _ <;> simp [stepI, vc]

/-- Moving right across a nonempty right part pushes its head onto the left part. -/
@[simp] theorem mvR_cons (l r : Word) (x : Bool) : mvR (l, x :: r) = (x :: l, r) := rfl
/-- Moving right at the end of the tape pushes a blank `false` onto the left part. -/
@[simp] theorem mvR_nil (l : Word) : mvR (l, []) = (false :: l, []) := rfl
/-- Moving left across a nonempty left part pushes its head onto the right part. -/
@[simp] theorem mvL_cons (l r : Word) (x : Bool) : mvL (x :: l, r) = (l, x :: r) := rfl
/-- Moving left at the start of the tape pushes a blank `false` onto the right part. -/
@[simp] theorem mvL_nil (r : Word) : mvL ([], r) = ([], false :: r) := rfl
/-- Writing `b` replaces the head cell of a nonempty right part. -/
@[simp] theorem wrT_cons (l r : Word) (x b : Bool) : wrT b (l, x :: r) = (l, b :: r) := rfl
/-- Writing `b` at the end of the tape appends the cell `b`. -/
@[simp] theorem wrT_nil (l : Word) (b : Bool) : wrT b (l, []) = (l, [b]) := rfl

/-- One more step of a run from a `vc` configuration is the run from the one-step result. -/
theorem grun_succ_vc (s : StreamInputs) (n : ℕ) (q : VS) (t0 t1 t2 : Word × Word) (a : Aux) :
    grun instr s (n + 1) (vc q t0 t1 t2 a) = grun instr s n (stepI s q t0 t1 t2 a (instr q)) := by
  rw [grun, gstep_vc]

/-- The second code cell of a bit symbol is `false`. -/
@[simp] theorem Sym.c2_b (x : Bool) : (Sym.b x).c2 = false := rfl
/-- The third code cell of a bit symbol is the bit itself. -/
@[simp] theorem Sym.c3_b (x : Bool) : (Sym.b x).c3 = x := rfl
/-- The second code cell of the head marker is `true`. -/
@[simp] theorem Sym.c2_H : Sym.H.c2 = true := rfl
/-- The third code cell of the head marker is `false`. -/
@[simp] theorem Sym.c3_H : Sym.H.c3 = false := rfl
/-- The second code cell of the tape separator is `true`. -/
@[simp] theorem Sym.c2_SEP : Sym.SEP.c2 = true := rfl
/-- The third code cell of the tape separator is `true`. -/
@[simp] theorem Sym.c3_SEP : Sym.SEP.c3 = true := rfl
/-- Decoding the cells `false, y` gives the bit symbol `y`. -/
@[simp] theorem symOf_false (y : Bool) : symOf false y = .b y := rfl
/-- Decoding the cells `true, false` gives the head marker. -/
@[simp] theorem symOf_true_false : symOf true false = .H := rfl
/-- Decoding the cells `true, true` gives the tape separator. -/
@[simp] theorem symOf_true_true : symOf true true = .SEP := rfl

/-- A run of zero steps leaves the configuration unchanged. -/
@[simp] theorem grun_zero' (s : StreamInputs) (c : GCfg VS) : grun instr s 0 c = c := rfl

/-- Evaluate a run of `V` symbolically, one normalized step at a time. -/
macro "vsim" : tactic => `(tactic| simp [grun_succ_vc, instr, stepI])

end Univ
end HiraharaNanashima
