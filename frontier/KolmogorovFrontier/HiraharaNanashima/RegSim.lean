/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegFrag

/-!
# Simulating a fixed stream machine inside a register machine

`simCode M lay mode base` is an RM fragment that runs the fixed stream machine `M`
with its program stream read from register `lay.pr`, its advice from `lay.ad`,
its coins either from the real coin stream or constantly false, its output
collected (reversed) in `lay.out`, and its work-tape zippers held in registers
`lay.wl + t` (left part) and `lay.wr + t` (right part). In bounded mode every
simulated step first consumes one unit of the unary fuel register `lay.fuel`.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- The registers used by the simulation: program stream `pr`, advice `ad`, reversed output
`out`, unary fuel `fuel`, and the bases `wl`, `wr` of the left and right work-tape zippers. -/
structure SimLayout where
  /-- The register holding the program stream. -/
  pr : ℕ
  /-- The register holding the advice word. -/
  ad : ℕ
  /-- The register collecting the output, reversed. -/
  out : ℕ
  /-- The register holding the remaining fuel, in unary. -/
  fuel : ℕ
  /-- The first register of the left halves of the work tapes. -/
  wl : ℕ
  /-- The first register of the right halves of the work tapes. -/
  wr : ℕ

/-- The simulation mode: whether a missing program bit reads as `false` (`padFalse`), whether
coins come from the real coin stream or are constantly `false` (`realCoins`), and whether every
simulated step consumes fuel (`bounded`). -/
structure SimMode where
  /-- Whether a program bit past the end of the program reads as `false`. -/
  padFalse : Bool
  /-- Whether coin instructions read the real coin stream (otherwise every coin is
  `false`). -/
  realCoins : Bool
  /-- Whether every simulated step consumes one unit of fuel. -/
  bounded : Bool

/-- The address of the block simulating state `j` (out-of-range states share the last block). -/
def simAddr (M : StreamMachine) (base j : ℕ) : ℕ := base + 1 + 5 * min j M.table.length

/-- The address just after the simulation code, where control goes when `M` has stopped. -/
def simExit (M : StreamMachine) (base : ℕ) : ℕ := base + 1 + 5 * (M.table.length + 1)

/-- The `k`-th instruction (`k < 5`) of the block simulating state `q`; `k = 0` consumes fuel in
bounded mode, and the remaining entries implement the transition of the table entry. -/
def simEntry (M : StreamMachine) (lay : SimLayout) (mode : SimMode) (base q k : ℕ) : Instr :=
  let o := base + 1 + 5 * q
  let p := o + 1
  let A := simAddr M base
  let X := simExit M base
  let W := M.workTapes
  if k = 0 then (if mode.bounded then .pop lay.fuel X p p else .jump p)
  else
  match M.table[q]?.getD .halt, k with
  | .halt, 1 => .jump X
  | .jump j, 1 => .jump (A j)
  | .program e z o', 1 => .pop lay.pr (if mode.padFalse then A z else A e) (A z) (A o')
  | .advice e z o', 1 => .pop lay.ad (A e) (A z) (A o')
  | .coin z o', 1 => if mode.realCoins then .coin (A z) (A o') else .jump (A z)
  | .readWork t z _, 1 => if t < W then .pop (lay.wr + t) (A z) (p+1) (p+2) else .jump (A z)
  | .readWork t z _, 2 => .push (lay.wr + t) false (A z)
  | .readWork t _ o', 3 => .push (lay.wr + t) true (A o')
  | .writeWork t _ j, 1 => if t < W then .pop (lay.wr + t) (p+1) (p+1) (p+1) else .jump (A j)
  | .writeWork t b j, 2 => .push (lay.wr + t) b (A j)
  | .left t j, 1 => if t < W then .pop (lay.wl + t) (p+1) (p+1) (p+2) else .jump (A j)
  | .left t j, 2 => .push (lay.wr + t) false (A j)
  | .left t j, 3 => .push (lay.wr + t) true (A j)
  | .right t j, 1 => if t < W then .pop (lay.wr + t) (p+1) (p+1) (p+2) else .jump (A j)
  | .right t j, 2 => .push (lay.wl + t) false (A j)
  | .right t j, 3 => .push (lay.wl + t) true (A j)
  | .emit b j, 1 => .push lay.out b (A j)
  | _, _ => .halt

/-- Entry jump to the block of `start`, then blocks `0 … L` (block `L` handles all
out-of-range states, which halt). -/
def simCode (M : StreamMachine) (lay : SimLayout) (mode : SimMode) (start base : ℕ) :
    List Instr :=
  (List.range (1 + 5 * (M.table.length + 1))).map (fun i =>
    if i = 0 then .jump (simAddr M base start)
    else simEntry M lay mode base ((i - 1) / 5) ((i - 1) % 5))

/-- The simulation code has one entry jump and five instructions per block. -/
theorem simCode_length (M : StreamMachine) (lay : SimLayout) (mode : SimMode) (start base : ℕ) :
    (simCode M lay mode start base).length = 1 + 5 * (M.table.length + 1) := by
  simp [simCode]

/-- The first instruction of a placed simulation code jumps to the block of `start`. -/
theorem simCode_entry {P : List Instr} {M : StreamMachine} {lay : SimLayout} {mode : SimMode}
    {start base : ℕ} (hP : Placed P base (simCode M lay mode start base)) :
    P[base]? = some (.jump (simAddr M base start)) := by
  have := hP 0 (by simp [simCode])
  simpa [simCode] using this

/-- In a placed simulation code, address `base + 1 + 5 * q + k` holds `simEntry … q k`. -/
theorem simCode_at {P : List Instr} {M : StreamMachine} {lay : SimLayout} {mode : SimMode}
    {start base : ℕ} (hP : Placed P base (simCode M lay mode start base)) (q k : ℕ)
    (hq : q ≤ M.table.length) (hk : k < 5) :
    P[base + 1 + 5 * q + k]? = some (simEntry M lay mode base q k) := by
  have hi : 1 + 5 * q + k < (simCode M lay mode start base).length := by
    rw [simCode_length]; omega
  have := hP (1 + 5 * q + k) hi
  rw [show base + 1 + 5 * q + k = base + (1 + 5 * q + k) by omega, this]
  simp only [simCode, List.getElem_map, List.getElem_range]
  have h1 : (1 + 5 * q + k - 1) / 5 = q := by omega
  have h2 : (1 + 5 * q + k - 1) % 5 = k := by omega
  simp [h1, h2]

/-! ## The register view of a simulated configuration -/

/-- What register `i` holds while simulating configuration `c` with `f` fuel units left. -/
def simView (lay : SimLayout) (W : ℕ) (base : List Word) (prog adv : Word) (c : StreamCfg)
    (f : ℕ) (i : ℕ) : Word :=
  if i = lay.pr then prog.drop c.programCursor
  else if i = lay.ad then adv.drop c.adviceCursor
  else if i = lay.out then c.output.reverse
  else if i = lay.fuel then List.replicate f true
  else if lay.wl ≤ i ∧ i < lay.wl + W then (c.work.getD (i - lay.wl) ([], [])).1
  else if lay.wr ≤ i ∧ i < lay.wr + W then (c.work.getD (i - lay.wr) ([], [])).2
  else base.getD i []

/-- The register file (of the length of `base`) obtained by viewing every register through
`simView`. -/
def simRegs (lay : SimLayout) (W : ℕ) (base : List Word) (prog adv : Word) (c : StreamCfg)
    (f : ℕ) : List Word :=
  (List.range base.length).map (simView lay W base prog adv c f)

/-- `simRegs` has the same number of registers as `base`. -/
theorem simRegs_length (lay : SimLayout) (W : ℕ) (base : List Word) (prog adv : Word)
    (c : StreamCfg) (f : ℕ) : (simRegs lay W base prog adv c f).length = base.length := by
  simp [simRegs]

/-- Register `i` of `simRegs` is `simView … i` inside the register file and empty outside. -/
theorem simRegs_getD (lay : SimLayout) (W : ℕ) (base : List Word) (prog adv : Word)
    (c : StreamCfg) (f : ℕ) (i : ℕ) :
    (simRegs lay W base prog adv c f).getD i [] =
      if i < base.length then simView lay W base prog adv c f i else [] := by
  by_cases hi : i < base.length
  · simp [simRegs, List.getD_eq_getElem?_getD, hi]
  · simp [simRegs, List.getD_eq_getElem?_getD, hi]

/-- Layout well-formedness: distinct special registers below the tape registers,
everything inside the register file. -/
def SimLayout.Ok (lay : SimLayout) (W n : ℕ) : Prop :=
  lay.pr ≠ lay.ad ∧ lay.pr ≠ lay.out ∧ lay.pr ≠ lay.fuel ∧ lay.ad ≠ lay.out ∧
  lay.ad ≠ lay.fuel ∧ lay.out ≠ lay.fuel ∧
  lay.pr < lay.wl ∧ lay.ad < lay.wl ∧ lay.out < lay.wl ∧ lay.fuel < lay.wl ∧
  lay.wl + W ≤ lay.wr ∧ lay.wr + W ≤ n

/-! ## The simulation relation -/

section Sim
variable (M : StreamMachine) (lay : SimLayout) (mode : SimMode) (start base : ℕ)
  (s : StreamInputs) (prog adv : Word) (B0 : List Word) (x0 : Cfg)

/-- The redirected inputs of the simulated machine. -/
def simInputs : StreamInputs :=
  ⟨fun i => if mode.padFalse then some (prog[i]?.getD false) else prog[i]?, adv,
   fun i => if mode.realCoins then s.coins (x0.coinCursor + i) else false⟩

/-- The program counter representing the simulated configuration `c`: the exit address once `c`
has stopped, otherwise the block of its state. -/
def simPc (c : StreamCfg) : ℕ := if c.stopped then simExit M base else simAddr M base c.state

/-- The RM configuration representing the simulated configuration `c` with `f` fuel units. -/
def simCfg (c : StreamCfg) (f : ℕ) : Cfg :=
  { x0 with pc := simPc M base c, regs := simRegs lay M.workTapes B0 prog adv c f,
            coinCursor := x0.coinCursor + (if mode.realCoins then c.coinCursor else 0),
            stopped := false }

end Sim

/-- If the views differ only at register `r`, where the new one holds `w`, then the register
files differ by `set r w`. -/
theorem simRegs_set {lay : SimLayout} {W : ℕ} {B0 : List Word} {prog adv : Word}
    {c c' : StreamCfg} {f f' r : ℕ} {w : Word} (hr : r < B0.length)
    (hview : ∀ i, simView lay W B0 prog adv c' f' i =
      if i = r then w else simView lay W B0 prog adv c f i) :
    simRegs lay W B0 prog adv c' f' = (simRegs lay W B0 prog adv c f).set r w := by
  apply list_eq_of_getD
  · simp [simRegs_length]
  · intro i
    rw [simRegs_getD, getD_set, simRegs_getD, hview i]
    by_cases hi : i = r
    · subst hi; simp [hr, simRegs_length]
    · simp [hi, Ne.symm hi]

/-- Pointwise equal views give equal register files. -/
theorem simRegs_congr {lay : SimLayout} {W : ℕ} {B0 : List Word} {prog adv : Word}
    {c c' : StreamCfg} {f f' : ℕ}
    (hview : ∀ i, simView lay W B0 prog adv c' f' i = simView lay W B0 prog adv c f i) :
    simRegs lay W B0 prog adv c' f' = simRegs lay W B0 prog adv c f := by
  simp only [simRegs]
  congr 1
  funext i
  exact hview i

/-- Inside the register file, register `r` of `simRegs` is `simView … r`. -/
theorem simRegs_getD_reg {lay : SimLayout} {W : ℕ} {B0 : List Word} {prog adv : Word}
    {c : StreamCfg} {f r : ℕ} (hr : r < B0.length) :
    (simRegs lay W B0 prog adv c f).getD r [] = simView lay W B0 prog adv c f r := by
  rw [simRegs_getD, ite_eq_left hr]

/-- Clamping the state index to the table length does not change the table entry looked up
(out-of-range states are `halt`). -/
theorem table_min (M : StreamMachine) (q : ℕ) :
    M.table[min q M.table.length]?.getD .halt = M.table[q]?.getD .halt := by
  by_cases hq : q < M.table.length
  · rw [min_eq_left (le_of_lt hq)]
  · rw [min_eq_right (by omega), List.getElem?_eq_none (le_refl _),
      List.getElem?_eq_none (by omega)]

/-- If dropping `n` entries leaves `b :: r`, then entry `n` is `b`. -/
theorem drop_cons_getElem? {l : Word} {n : ℕ} {b : Bool} {r : Word} (h : l.drop n = b :: r) :
    l[n]? = some b := by
  have := congrArg List.head? h
  simpa [List.head?_drop] using this

/-- If dropping `n` entries leaves `b :: r`, then dropping `n + 1` entries leaves `r`. -/
theorem drop_cons_succ {l : Word} {n : ℕ} {b : Bool} {r : Word} (h : l.drop n = b :: r) :
    l.drop (n+1) = r := by rw [← List.drop_drop, h]; rfl

/-- If dropping `n` entries leaves the empty list, then there is no entry `n`. -/
theorem drop_nil_getElem? {l : Word} {n : ℕ} (h : l.drop n = []) : l[n]? = none := by
  have := congrArg List.head? h
  simpa [List.head?_drop] using this

/-- If dropping `n` entries leaves the empty list, so does dropping `n + 1` entries. -/
theorem drop_nil_succ {l : Word} {n : ℕ} (h : l.drop n = []) : l.drop (n+1) = [] := by
  rw [← List.drop_drop, h]; rfl

/-- Reading tape `t'` after modifying tape `t` by `g`: `g` applies exactly at `t' = t` when `t`
is in range. -/
theorem modTape_getD (l : List (Word × Word)) (t t' : ℕ) (g : Word × Word → Word × Word) :
    (modTape l t g).getD t' ([], []) =
      if t' = t ∧ t < l.length then g (l.getD t ([], [])) else l.getD t' ([], []) := by
  simp only [modTape, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : t = t'
  · subst h
    by_cases ht : t < l.length
    · simp [ht]
    · simp [ht]
  · simp [h, Ne.symm h]

/-- Modifying an out-of-range tape leaves the tapes unchanged. -/
theorem modTape_of_length_le (l : List (Word × Word)) (t : ℕ) (g : Word × Word → Word × Word)
    (h : l.length ≤ t) : modTape l t g = l := by
  simp [modTape, List.set_eq_of_length_le h]

/-- View after changing work tape `t` (with all cursors and the output unchanged). -/
theorem simView_tape {lay : SimLayout} {W : ℕ} {B0 : List Word} {prog adv : Word}
    {c c' : StreamCfg} {f t : ℕ} {g : Word × Word → Word × Word}
    (hwlr : lay.wl + W ≤ lay.wr) (hpw : lay.pr < lay.wl) (haw : lay.ad < lay.wl)
    (how : lay.out < lay.wl) (hfw : lay.fuel < lay.wl)
    (ht : t < W) (hc : c.work.length = W) (hwork : c'.work = modTape c.work t g)
    (hp : c'.programCursor = c.programCursor) (ha : c'.adviceCursor = c.adviceCursor)
    (ho : c'.output = c.output) (i : ℕ) :
    simView lay W B0 prog adv c' f i =
      if i = lay.wl + t then (g (c.work.getD t ([], []))).1
      else if i = lay.wr + t then (g (c.work.getD t ([], []))).2
      else simView lay W B0 prog adv c f i := by
  simp only [simView, hp, ha, ho, hwork, modTape_getD, hc]
  by_cases h1 : i = lay.wl + t
  · subst h1
    simp only [show lay.wl + t ≠ lay.pr by omega, show lay.wl + t ≠ lay.ad by omega,
      show lay.wl + t ≠ lay.out by omega, show lay.wl + t ≠ lay.fuel by omega, ↓reduceIte]
    simp [ht]
  · by_cases h2 : i = lay.wr + t
    · subst h2
      simp only [show lay.wr + t ≠ lay.pr by omega, show lay.wr + t ≠ lay.ad by omega,
        show lay.wr + t ≠ lay.out by omega, show lay.wr + t ≠ lay.fuel by omega,
        show lay.wr + t ≠ lay.wl + t by omega, ↓reduceIte]
      have : ¬ (lay.wl ≤ lay.wr + t ∧ lay.wr + t < lay.wl + W) := by omega
      simp [this, ht]
    · simp only [h1, h2, ↓reduceIte]
      split_ifs <;> simp_all <;> omega

/-- Register-file version of `simView_tape`: changing work tape `t` by `g` sets registers
`wl + t` and `wr + t` to the new left and right parts. -/
theorem simRegs_tape {lay : SimLayout} {W : ℕ} {B0 : List Word} {prog adv : Word}
    {c c' : StreamCfg} {f t : ℕ} {g : Word × Word → Word × Word}
    (hwlr : lay.wl + W ≤ lay.wr) (hwrn : lay.wr + W ≤ B0.length) (hpw : lay.pr < lay.wl)
    (haw : lay.ad < lay.wl) (how : lay.out < lay.wl) (hfw : lay.fuel < lay.wl)
    (ht : t < W) (hc : c.work.length = W) (hwork : c'.work = modTape c.work t g)
    (hp : c'.programCursor = c.programCursor) (ha : c'.adviceCursor = c.adviceCursor)
    (ho : c'.output = c.output) :
    simRegs lay W B0 prog adv c' f =
      ((simRegs lay W B0 prog adv c f).set (lay.wl + t) (g (c.work.getD t ([], []))).1).set
        (lay.wr + t) (g (c.work.getD t ([], []))).2 := by
  apply list_eq_of_getD
  · simp [simRegs_length]
  · intro i
    rw [simRegs_getD, getD_set, getD_set, simRegs_getD]
    rw [simView_tape hwlr hpw haw how hfw ht hc hwork hp ha ho i]
    simp only [List.length_set, simRegs_length]
    by_cases h1 : i = lay.wl + t
    · subst h1
      simp [show lay.wl + t < B0.length by omega, show lay.wr ≠ lay.wl by omega]
    · by_cases h2 : i = lay.wr + t
      · subst h2; simp [show lay.wr + t < B0.length by omega, show lay.wr ≠ lay.wl by omega]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- One simulated step costs at most four RM steps. -/
theorem sim_step_lemma {M : StreamMachine} {lay : SimLayout} {mode : SimMode} {start base : ℕ}
    {P : List Instr} (hP : Placed P base (simCode M lay mode start base))
    (s : StreamInputs) (prog adv : Word) (B0 : List Word) (x0 : Cfg)
    (hlay : lay.Ok M.workTapes B0.length)
    (c : StreamCfg) (hc : c.work.length = M.workTapes) (hns : c.stopped = false)
    (f : ℕ) (hf : mode.bounded = true → 0 < f) :
    Reach P s (simCfg M lay mode base prog adv B0 x0 c f)
      (simCfg M lay mode base prog adv B0 x0 (stepFrozen M (simInputs mode s prog adv x0) c)
        (if mode.bounded then f - 1 else f)) 4 := by
  obtain ⟨hpa, hpo, hpf, hao, haf, hof, hpw, haw, how, hfw, hwlr, hwrn⟩ := hlay
  set W := M.workTapes with hW
  set sM := simInputs mode s prog adv x0 with hsM
  set q := min c.state M.table.length with hqdef
  have hq : q ≤ M.table.length := min_le_right _ _
  have hins : M.table[q]?.getD .halt = M.table[c.state]?.getD .halt := table_min M c.state
  have e : ∀ k, k < 5 → P[base + 1 + 5*q + k]? = some (simEntry M lay mode base q k) :=
    fun k hk => simCode_at hP q k hq hk
  set f₁ := (if mode.bounded then f - 1 else f) with hf₁
  set R := simRegs lay W B0 prog adv c f with hR
  set R₁ := simRegs lay W B0 prog adv c f₁ with hR₁
  -- step 1: the fuel check (or a no-op jump)
  let x : Cfg := simCfg M lay mode base prog adv B0 x0 c f
  let p := base + 1 + 5*q + 1
  have hxpc : x.pc = base + 1 + 5*q + 0 := by
    simp [x, simCfg, simPc, hns, simAddr, q]
  have hstep1 : Reach P s x { x with pc := p, regs := R₁ } 1 := by
    have h0 := e 0 (by omega)
    simp only [simEntry, ↓reduceIte] at h0
    by_cases hb : mode.bounded = true
    · simp only [hb, ↓reduceIte] at h0
      have hfuel : x.regs.getD lay.fuel [] = true :: List.replicate (f - 1) true := by
        have hfpos := hf hb
        simp only [x, simCfg]
        rw [simRegs_getD_reg (by omega)]
        simp only [simView, ite_eq_right (Ne.symm hpf), ite_eq_right (Ne.symm haf),
          ite_eq_right (Ne.symm hof), ↓reduceIte]
        rw [← List.replicate_succ, Nat.sub_add_cancel hfpos]
      refine (reach_pop_cons (s := s) rfl hxpc h0 hfuel).of_eq ?_
      simp only [↓reduceIte]
      congr 1
      simp only [x, simCfg, R₁, hf₁, hb, ↓reduceIte]
      symm
      apply simRegs_set (by omega)
      intro i
      by_cases hi : i = lay.fuel
      · subst hi; simp [simView, Ne.symm hpf, Ne.symm haf, Ne.symm hof]
      · simp only [simView, hi, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0
      refine (reach_ins (s := s) rfl hxpc h0).of_eq ?_
      simp only [stepIns, x, simCfg, R₁, hf₁, hb, Bool.false_eq_true, ↓reduceIte]
      rfl
  let y1 : Cfg := { x with pc := p, regs := R₁ }
  have hy1st : y1.stopped = false := rfl
  have hy1pc : y1.pc = p := rfl
  have hy1cc : y1.coinCursor = x0.coinCursor + (if mode.realCoins then c.coinCursor else 0) := rfl
  have hR₁v : ∀ r, r < B0.length → R₁.getD r [] = simView lay W B0 prog adv c f₁ r :=
    fun r hr => simRegs_getD_reg hr
  have hE : ∀ k, k < 5 → P[p + (k - 1)]? = some (simEntry M lay mode base q k) ∨ k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr h
    · left; have := e k hk; rwa [show base + 1 + 5*q + k = p + (k - 1) by omega] at this
  have e1 : P[p]? = some (simEntry M lay mode base q 1) := by
    have := hE 1 (by omega); simpa using this
  have e2 : P[p+1]? = some (simEntry M lay mode base q 2) := by
    have := hE 2 (by omega); simpa using this
  have e3 : P[p+2]? = some (simEntry M lay mode base q 3) := by
    have := hE 3 (by omega); simpa using this
  have hfinal : ∀ (c' : StreamCfg) (z : Cfg) (B : ℕ), Reach P s y1 z B → B ≤ 3 →
      z = simCfg M lay mode base prog adv B0 x0 c' f₁ →
      Reach P s x (simCfg M lay mode base prog adv B0 x0 c' f₁) 4 := by
    intro c' z B hz hB hzeq
    exact (hstep1.trans hz).mono (by omega) |>.of_eq hzeq
  -- views of the special registers in R₁
  have vpr : R₁.getD lay.pr [] = prog.drop c.programCursor := by
    rw [hR₁v _ (by omega)]; simp [simView]
  have vad : R₁.getD lay.ad [] = adv.drop c.adviceCursor := by
    rw [hR₁v _ (by omega)]; simp [simView, Ne.symm hpa]
  have vout : R₁.getD lay.out [] = c.output.reverse := by
    rw [hR₁v _ (by omega)]; simp [simView, Ne.symm hpo, Ne.symm hao]
  have vwl : ∀ t, t < W → R₁.getD (lay.wl + t) [] = (c.work.getD t ([], [])).1 := by
    intro t ht
    rw [hR₁v _ (by omega)]
    simp only [simView, show lay.wl + t ≠ lay.pr by omega, show lay.wl + t ≠ lay.ad by omega,
      show lay.wl + t ≠ lay.out by omega, show lay.wl + t ≠ lay.fuel by omega, ↓reduceIte]
    simp [ht]
  have vwr : ∀ t, t < W → R₁.getD (lay.wr + t) [] = (c.work.getD t ([], [])).2 := by
    intro t ht
    rw [hR₁v _ (by omega)]
    simp only [simView, show lay.wr + t ≠ lay.pr by omega, show lay.wr + t ≠ lay.ad by omega,
      show lay.wr + t ≠ lay.out by omega, show lay.wr + t ≠ lay.fuel by omega, ↓reduceIte]
    have : ¬ (lay.wl ≤ lay.wr + t ∧ lay.wr + t < lay.wl + W) := by omega
    simp [this, ht]
  have hwork_get : ∀ t, c.work[t]?.getD ([], []) = c.work.getD t ([], []) := by
    intro t; simp [List.getD_eq_getElem?_getD]
  cases hI : M.table[c.state]?.getD .halt with
  | halt =>
    have h1 : P[p]? = some (.jump (simExit M base)) := by simpa [simEntry, hins, hI] using e1
    rw [sf_halt hns hI]
    refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
    simp only [stepIns, y1, simCfg, simPc, ↓reduceIte, x]
    rfl
  | jump j =>
    have h1 : P[p]? = some (.jump (simAddr M base j)) := by simpa [simEntry, hins, hI] using e1
    rw [sf_jump hns hI]
    refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
    simp only [stepIns, y1, simCfg, simPc, hns, x]
    rfl
  | program e' z o' =>
    have h1 : P[p]? = some (.pop lay.pr
        (if mode.padFalse then simAddr M base z else simAddr M base e')
        (simAddr M base z) (simAddr M base o')) := by simpa [simEntry, hins, hI] using e1
    rw [sf_program hns hI]
    cases hd : prog.drop c.programCursor with
    | nil =>
      refine hfinal _ _ _ (reach_pop_nil (x := y1) (s := s) hy1st hy1pc h1 (by
        simp only [y1]; rw [vpr, hd])) (by omega) ?_
      simp only [simCfg, simPc, hns, y1, x]
      have hprog : sM.program c.programCursor =
          (if mode.padFalse then some false else none) := by
        simp only [hsM, simInputs, drop_nil_getElem? hd]; split <;> rfl
      congr 1
      · rw [hprog]; cases mode.padFalse <;> rfl
      · symm; apply simRegs_congr; intro i
        simp only [simView, drop_nil_succ hd, hd]
    | cons b r =>
      refine hfinal _ _ _ (reach_pop_cons (x := y1) (s := s) hy1st hy1pc h1 (by
        simp only [y1]; rw [vpr, hd])) (by omega) ?_
      simp only [simCfg, simPc, hns, y1, x]
      have hprog : sM.program c.programCursor = some b := by
        simp only [hsM, simInputs, drop_cons_getElem? hd]; split <;> rfl
      congr 1
      · rw [hprog]; cases b <;> rfl
      · symm; apply simRegs_set (by omega); intro i
        by_cases hi : i = lay.pr
        · subst hi; simp [simView, drop_cons_succ hd]
        · simp only [simView, hi, ↓reduceIte]
  | advice e' z o' =>
    have h1 : P[p]? = some (.pop lay.ad (simAddr M base e') (simAddr M base z)
        (simAddr M base o')) := by simpa [simEntry, hins, hI] using e1
    rw [sf_advice hns hI]
    cases hd : adv.drop c.adviceCursor with
    | nil =>
      refine hfinal _ _ _ (reach_pop_nil (x := y1) (s := s) hy1st hy1pc h1 (by
        simp only [y1]; rw [vad, hd])) (by omega) ?_
      simp only [simCfg, simPc, hns, y1, x]
      have hadv : sM.advice[c.adviceCursor]? = none := by
        simp only [hsM, simInputs]; exact drop_nil_getElem? hd
      congr 1
      · rw [hadv]; rfl
      · symm; apply simRegs_congr; intro i
        simp only [simView, drop_nil_succ hd, hd]
    | cons b r =>
      refine hfinal _ _ _ (reach_pop_cons (x := y1) (s := s) hy1st hy1pc h1 (by
        simp only [y1]; rw [vad, hd])) (by omega) ?_
      simp only [simCfg, simPc, hns, y1, x]
      have hadv : sM.advice[c.adviceCursor]? = some b := by
        simp only [hsM, simInputs]; exact drop_cons_getElem? hd
      congr 1
      · rw [hadv]; cases b <;> rfl
      · symm; apply simRegs_set (by omega); intro i
        by_cases hi : i = lay.ad
        · subst hi; simp [simView, Ne.symm hpa, drop_cons_succ hd]
        · simp only [simView, hi, ↓reduceIte]
  | coin z o' =>
    rw [sf_coin hns hI]
    by_cases hrc : mode.realCoins = true
    · have h1 : P[p]? = some (.coin (simAddr M base z) (simAddr M base o')) := by
        simpa [simEntry, hins, hI, hrc] using e1
      refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
      simp only [stepIns, simCfg, simPc, hns, y1, x, hrc, ↓reduceIte, hsM, simInputs]
      congr 1
      split <;> rfl
    · have h1 : P[p]? = some (.jump (simAddr M base z)) := by
        simpa [simEntry, hins, hI, hrc] using e1
      refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
      simp only [stepIns, simCfg, simPc, hns, y1, x, hrc, Bool.false_eq_true, ↓reduceIte,
        hsM, simInputs]
      rfl
  | readWork t z o' =>
    rw [sf_read hns hI]
    by_cases ht : t < W
    · have h1 : P[p]? = some (.pop (lay.wr + t) (simAddr M base z) (p+1) (p+2)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      have h2 : P[p+1]? = some (.push (lay.wr + t) false (simAddr M base z)) := by
        simpa [simEntry, hins, hI] using e2
      have h3 : P[p+2]? = some (.push (lay.wr + t) true (simAddr M base o')) := by
        simpa [simEntry, hins, hI] using e3
      rw [hwork_get]
      cases hd : (c.work.getD t ([], [])).2 with
      | nil =>
        refine hfinal _ _ _ (reach_pop_nil (x := y1) (s := s) hy1st hy1pc h1 (by
          simp only [y1]; rw [vwr t ht, hd])) (by omega) ?_
        simp only [simCfg, simPc, hns, y1, x, List.headD_nil, Bool.false_eq_true, ↓reduceIte]
        rfl
      | cons b r =>
        have hA := reach_pop_cons (x := y1) (s := s) hy1st hy1pc h1 (b := b) (w := r) (by
          simp only [y1]; rw [vwr t ht, hd])
        have hreg : (R₁.set (lay.wr + t) r).set (lay.wr + t)
            (b :: (R₁.set (lay.wr + t) r).getD (lay.wr + t) []) = R₁ := by
          rw [getD_set_same _ _ _ (by rw [simRegs_length]; omega), List.set_set]
          exact set_eq_self_of_getD _ _ _ (by rw [vwr t ht, hd])
        cases b with
        | false =>
          have hB := reach_ins
            (x := { y1 with pc := if false then p+2 else p+1, regs := y1.regs.set (lay.wr + t) r })
            (s := s) hy1st rfl h2
          refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
          simp only [stepIns, simCfg, simPc, hns, y1, x, List.headD_cons, Bool.false_eq_true,
            ↓reduceIte, hreg]
          rfl
        | true =>
          have hB := reach_ins
            (x := { y1 with pc := if true then p+2 else p+1, regs := y1.regs.set (lay.wr + t) r })
            (s := s) hy1st rfl h3
          refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
          simp only [stepIns, simCfg, simPc, hns, y1, x, List.headD_cons, ↓reduceIte, hreg]
          rfl
    · have h1 : P[p]? = some (.jump (simAddr M base z)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
      have hnone : c.work[t]?.getD ([], []) = ([], []) := by
        rw [List.getElem?_eq_none (by omega)]; rfl
      simp only [stepIns, simCfg, simPc, hns, y1, x, hnone, List.headD_nil, Bool.false_eq_true,
        ↓reduceIte]
      rfl
  | writeWork t b j =>
    rw [sf_write hns hI]
    by_cases ht : t < W
    · have h1 : P[p]? = some (.pop (lay.wr + t) (p+1) (p+1) (p+1)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      have h2 : P[p+1]? = some (.push (lay.wr + t) b (simAddr M base j)) := by
        simpa [simEntry, hins, hI] using e2
      have hT : simRegs lay M.workTapes B0 prog adv
          { c with state := j, work := modTape c.work t (tWrite b), stopped := false } f₁ =
          (R₁.set (lay.wl + t) (tWrite b (c.work.getD t ([], []))).1).set (lay.wr + t)
            (tWrite b (c.work.getD t ([], []))).2 :=
        simRegs_tape hwlr hwrn hpw haw how hfw ht hc rfl rfl rfl rfl
      have hwl0 : R₁.set (lay.wl + t) (tWrite b (c.work.getD t ([], []))).1 = R₁ :=
        set_eq_self_of_getD _ _ _ (by rw [vwl t ht]; rfl)
      have hlen : lay.wr + t < R₁.length := by rw [simRegs_length]; omega
      cases hd : (c.work.getD t ([], [])).2 with
      | nil =>
        have hA := reach_pop_nil (x := y1) (s := s) hy1st hy1pc h1 (by
          simp only [y1]; rw [vwr t ht, hd])
        have hB := reach_ins (x := { y1 with pc := p + 1 }) (s := s) hy1st rfl h2
        refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
        simp only [stepIns, simCfg, simPc, hns, y1, x]
        congr 1
        rw [hT, hwl0]
        simp only [tWrite, hd, List.drop_nil]
        rw [show R₁.getD (lay.wr + t) [] = [] by rw [vwr t ht, hd]]
      | cons b' r =>
        have hA := reach_pop_cons (x := y1) (s := s) hy1st hy1pc h1 (b := b') (w := r) (by
          simp only [y1]; rw [vwr t ht, hd])
        have hB := reach_ins
          (x := { y1 with pc := if b' then p+1 else p+1, regs := y1.regs.set (lay.wr + t) r })
          (s := s) hy1st (by cases b' <;> rfl) h2
        refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
        simp only [stepIns, simCfg, simPc, hns, y1, x]
        congr 1
        rw [hT, hwl0, getD_set_same _ _ _ hlen, List.set_set]
        simp only [tWrite, hd, List.drop_succ_cons, List.drop_zero]
    · have h1 : P[p]? = some (.jump (simAddr M base j)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
      simp only [stepIns, simCfg, simPc, hns, y1, x,
        modTape_of_length_le _ _ _ (show c.work.length ≤ t by omega)]
      rfl
  | left t j =>
    rw [sf_left hns hI]
    by_cases ht : t < W
    · have h1 : P[p]? = some (.pop (lay.wl + t) (p+1) (p+1) (p+2)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      have h2 : P[p+1]? = some (.push (lay.wr + t) false (simAddr M base j)) := by
        simpa [simEntry, hins, hI] using e2
      have h3 : P[p+2]? = some (.push (lay.wr + t) true (simAddr M base j)) := by
        simpa [simEntry, hins, hI] using e3
      have hT : simRegs lay M.workTapes B0 prog adv
          { c with state := j, work := modTape c.work t tLeft, stopped := false } f₁ =
          (R₁.set (lay.wl + t) (tLeft (c.work.getD t ([], []))).1).set (lay.wr + t)
            (tLeft (c.work.getD t ([], []))).2 :=
        simRegs_tape hwlr hwrn hpw haw how hfw ht hc rfl rfl rfl rfl
      have hlenl : lay.wl + t < R₁.length := by rw [simRegs_length]; omega
      have hlenr : lay.wr + t < R₁.length := by rw [simRegs_length]; omega
      have hne : lay.wl + t ≠ lay.wr + t := by omega
      cases hd : (c.work.getD t ([], [])).1 with
      | nil =>
        have hA := reach_pop_nil (x := y1) (s := s) hy1st hy1pc h1 (by
          simp only [y1]; rw [vwl t ht, hd])
        have hB := reach_ins (x := { y1 with pc := p + 1 }) (s := s) hy1st rfl h2
        refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
        simp only [stepIns, simCfg, simPc, hns, y1, x]
        congr 1
        rw [hT]
        simp only [tLeft, hd, List.drop_nil, List.headD_nil]
        rw [set_eq_self_of_getD R₁ (lay.wl + t) [] (by rw [vwl t ht, hd]), vwr t ht]
      | cons b' r =>
        have hA := reach_pop_cons (x := y1) (s := s) hy1st hy1pc h1 (b := b') (w := r) (by
          simp only [y1]; rw [vwl t ht, hd])
        cases b' with
        | false =>
          have hB := reach_ins
            (x := { y1 with pc := if false then p+2 else p+1, regs := y1.regs.set (lay.wl + t) r })
            (s := s) hy1st rfl h2
          refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
          simp only [stepIns, simCfg, simPc, hns, y1, x]
          congr 1
          rw [hT, getD_set_ne _ _ _ _ hne, vwr t ht]
          simp only [tLeft, hd, List.drop_succ_cons, List.drop_zero, List.headD_cons]
        | true =>
          have hB := reach_ins
            (x := { y1 with pc := if true then p+2 else p+1, regs := y1.regs.set (lay.wl + t) r })
            (s := s) hy1st rfl h3
          refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
          simp only [stepIns, simCfg, simPc, hns, y1, x]
          congr 1
          rw [hT, getD_set_ne _ _ _ _ hne, vwr t ht]
          simp only [tLeft, hd, List.drop_succ_cons, List.drop_zero, List.headD_cons]
    · have h1 : P[p]? = some (.jump (simAddr M base j)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
      simp only [stepIns, simCfg, simPc, hns, y1, x,
        modTape_of_length_le _ _ _ (show c.work.length ≤ t by omega)]
      rfl
  | right t j =>
    rw [sf_right hns hI]
    by_cases ht : t < W
    · have h1 : P[p]? = some (.pop (lay.wr + t) (p+1) (p+1) (p+2)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      have h2 : P[p+1]? = some (.push (lay.wl + t) false (simAddr M base j)) := by
        simpa [simEntry, hins, hI] using e2
      have h3 : P[p+2]? = some (.push (lay.wl + t) true (simAddr M base j)) := by
        simpa [simEntry, hins, hI] using e3
      have hT : simRegs lay M.workTapes B0 prog adv
          { c with state := j, work := modTape c.work t tRight, stopped := false } f₁ =
          (R₁.set (lay.wl + t) (tRight (c.work.getD t ([], []))).1).set (lay.wr + t)
            (tRight (c.work.getD t ([], []))).2 :=
        simRegs_tape hwlr hwrn hpw haw how hfw ht hc rfl rfl rfl rfl
      have hlenl : lay.wl + t < R₁.length := by rw [simRegs_length]; omega
      have hlenr : lay.wr + t < R₁.length := by rw [simRegs_length]; omega
      have hne : lay.wl + t ≠ lay.wr + t := by omega
      cases hd : (c.work.getD t ([], [])).2 with
      | nil =>
        have hA := reach_pop_nil (x := y1) (s := s) hy1st hy1pc h1 (by
          simp only [y1]; rw [vwr t ht, hd])
        have hB := reach_ins (x := { y1 with pc := p + 1 }) (s := s) hy1st rfl h2
        refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
        simp only [stepIns, simCfg, simPc, hns, y1, x]
        congr 1
        rw [hT]
        simp only [tRight, hd, List.drop_nil, List.headD_nil]
        rw [vwl t ht, List.set_comm _ _ hne,
          set_eq_self_of_getD _ (lay.wr + t) [] (by rw [vwr t ht, hd])]
      | cons b' r =>
        have hA := reach_pop_cons (x := y1) (s := s) hy1st hy1pc h1 (b := b') (w := r) (by
          simp only [y1]; rw [vwr t ht, hd])
        cases b' with
        | false =>
          have hB := reach_ins
            (x := { y1 with pc := if false then p+2 else p+1, regs := y1.regs.set (lay.wr + t) r })
            (s := s) hy1st rfl h2
          refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
          simp only [stepIns, simCfg, simPc, hns, y1, x]
          congr 1
          rw [hT, getD_set_ne _ _ _ _ (Ne.symm hne), vwl t ht, List.set_comm _ _ (Ne.symm hne)]
          simp only [tRight, hd, List.drop_succ_cons, List.drop_zero, List.headD_cons]
        | true =>
          have hB := reach_ins
            (x := { y1 with pc := if true then p+2 else p+1, regs := y1.regs.set (lay.wr + t) r })
            (s := s) hy1st rfl h3
          refine hfinal _ _ _ (hA.trans hB) (by omega) ?_
          simp only [stepIns, simCfg, simPc, hns, y1, x]
          congr 1
          rw [hT, getD_set_ne _ _ _ _ (Ne.symm hne), vwl t ht, List.set_comm _ _ (Ne.symm hne)]
          simp only [tRight, hd, List.drop_succ_cons, List.drop_zero, List.headD_cons]
    · have h1 : P[p]? = some (.jump (simAddr M base j)) := by
        simpa [simEntry, hins, hI, ht, W] using e1
      refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
      simp only [stepIns, simCfg, simPc, hns, y1, x,
        modTape_of_length_le _ _ _ (show c.work.length ≤ t by omega)]
      rfl
  | emit b j =>
    have h1 : P[p]? = some (.push lay.out b (simAddr M base j)) := by
      simpa [simEntry, hins, hI] using e1
    rw [sf_emit hns hI]
    refine hfinal _ _ _ (reach_ins (x := y1) (s := s) hy1st hy1pc h1) (by omega) ?_
    simp only [stepIns, simCfg, simPc, hns, y1, x]
    congr 1
    symm; apply simRegs_set (by omega); intro i
    rw [vout]
    by_cases hi : i = lay.out
    · subst hi; simp [simView, Ne.symm hpo, Ne.symm hao]
    · simp only [simView, hi, ↓reduceIte]

/-- One more frozen step is applied to the configuration after `t` steps. -/
theorem streamRun_succ_eq (M : StreamMachine) (s : StreamInputs) (t : ℕ) (c : StreamCfg) :
    streamRun M s (t+1) c = stepFrozen M s (streamRun M s t c) := rfl

/-- A frozen step does not change the number of work tapes. -/
theorem stepFrozen_work_length (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) :
    (stepFrozen M s c).work.length = c.work.length := by
  unfold stepFrozen
  split
  · rfl
  · cases M.table[c.state]?.getD .halt <;> simp

/-- Running a stream machine does not change the number of work tapes. -/
theorem streamRun_work_length (M : StreamMachine) (s : StreamInputs) (t : ℕ) (c : StreamCfg) :
    (streamRun M s t c).work.length = c.work.length := by
  induction t with
  | zero => rfl
  | succ t ih => rw [streamRun_succ_eq, stepFrozen_work_length, ih]

/-- Many simulated steps, as long as the simulated machine has not stopped. -/
theorem sim_run_lemma {M : StreamMachine} {lay : SimLayout} {mode : SimMode} {start base : ℕ}
    {P : List Instr} (hP : Placed P base (simCode M lay mode start base))
    (s : StreamInputs) (prog adv : Word) (B0 : List Word) (x0 : Cfg)
    (hlay : lay.Ok M.workTapes B0.length) :
    ∀ (t : ℕ) (c : StreamCfg) (f : ℕ), c.work.length = M.workTapes →
      (∀ t' < t, (streamRun M (simInputs mode s prog adv x0) t' c).stopped = false) →
      (mode.bounded = true → t ≤ f) →
      Reach P s (simCfg M lay mode base prog adv B0 x0 c f)
        (simCfg M lay mode base prog adv B0 x0 (streamRun M (simInputs mode s prog adv x0) t c)
          (if mode.bounded then f - t else f)) (4 * t) := by
  intro t
  induction t with
  | zero =>
    intro c f _ _ _
    simp only [streamRun, Nat.sub_zero, ite_self]
    exact Reach.refl _ _ _
  | succ t ih =>
    intro c f hc hns hf
    have hA := ih c f hc (fun t' ht' => hns t' (by omega)) (fun hb => by have := hf hb; omega)
    have hB := sim_step_lemma hP s prog adv B0 x0 hlay
      (streamRun M (simInputs mode s prog adv x0) t c)
      (by rw [streamRun_work_length]; exact hc) (hns t (by omega))
      (if mode.bounded then f - t else f) (by intro hb; have := hf hb; simp [hb]; omega)
    refine (hA.trans hB).mono (by omega) |>.of_eq ?_
    rw [← streamRun_succ_eq]
    congr 1
    by_cases hb : mode.bounded = true
    · simp only [hb, ↓reduceIte]; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]

/-- Out of fuel: one more RM step reaches the exit without simulating. -/
theorem sim_out_of_fuel {M : StreamMachine} {lay : SimLayout} {mode : SimMode} {start base : ℕ}
    {P : List Instr} (hP : Placed P base (simCode M lay mode start base))
    (s : StreamInputs) (prog adv : Word) (B0 : List Word) (x0 : Cfg)
    (hlay : lay.Ok M.workTapes B0.length) (hb : mode.bounded = true)
    (c : StreamCfg) (hns : c.stopped = false) :
    Reach P s (simCfg M lay mode base prog adv B0 x0 c 0)
      { simCfg M lay mode base prog adv B0 x0 c 0 with pc := simExit M base } 1 := by
  obtain ⟨hpa, hpo, hpf, hao, haf, hof, hpw, haw, how, hfw, hwlr, hwrn⟩ := hlay
  have hq : min c.state M.table.length ≤ M.table.length := min_le_right _ _
  have h0 := simCode_at hP (min c.state M.table.length) 0 hq (by omega)
  simp only [simEntry, ↓reduceIte, hb] at h0
  refine reach_pop_nil (s := s) rfl (by simp [simCfg, simPc, hns, simAddr]) h0 ?_
  simp only [simCfg]
  rw [simRegs_getD_reg (by omega)]
  simp [simView, Ne.symm hpf, Ne.symm haf, Ne.symm hof]

/-- Once a stream machine has stopped at time `t`, the configuration stays the same at all
later times `k`. -/
theorem streamRun_frozen (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (t k : ℕ)
    (ht : (streamRun M s t c).stopped = true) (hk : t ≤ k) :
    streamRun M s k c = streamRun M s t c := by
  rw [← Nat.add_sub_of_le hk, streamRun_add', streamRun_of_stopped _ _ _ _ ht]

/-- Registers prepared for entering the simulation of `initialCfg M mode'`. -/
theorem simRegs_init {M : StreamMachine} {lay : SimLayout} (regs : List Word) (prog adv : Word)
    (f : ℕ) (mode' : Bool) (hlay : lay.Ok M.workTapes regs.length)
    (hpr : regs.getD lay.pr [] = prog) (had : regs.getD lay.ad [] = adv)
    (hout : regs.getD lay.out [] = []) (hfuel : regs.getD lay.fuel [] = List.replicate f true)
    (hwl : ∀ t < M.workTapes, regs.getD (lay.wl + t) [] = [])
    (hwr : ∀ t < M.workTapes, regs.getD (lay.wr + t) [] = []) :
    simRegs lay M.workTapes regs prog adv (initialCfg M mode') f = regs := by
  obtain ⟨hpa, hpo, hpf, hao, haf, hof, hpw, haw, how, hfw, hwlr, hwrn⟩ := hlay
  apply list_eq_of_getD
  · exact simRegs_length _ _ _ _ _ _ _
  · intro i
    rw [simRegs_getD]
    by_cases hi : i < regs.length
    · rw [ite_eq_left hi]
      simp only [simView, initialCfg, List.drop_zero, List.reverse_nil]
      by_cases h1 : i = lay.pr
      · subst h1; simp only [↓reduceIte]; exact hpr.symm
      by_cases h2 : i = lay.ad
      · subst h2; simp only [h1, ↓reduceIte]; exact had.symm
      by_cases h3 : i = lay.out
      · subst h3; simp only [h1, h2, ↓reduceIte]; exact hout.symm
      by_cases h4 : i = lay.fuel
      · subst h4; simp only [h1, h2, h3, ↓reduceIte]; exact hfuel.symm
      simp only [h1, h2, h3, h4, ↓reduceIte]
      have hrep : ∀ j,
          (List.replicate M.workTapes (([] : Word), ([] : Word))).getD j ([], []) = ([], []) := by
        intro j; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      split_ifs with h5 h6
      · rw [hrep]; have := hwl (i - lay.wl) (by omega)
        rw [show lay.wl + (i - lay.wl) = i by omega] at this
        exact this.symm
      · rw [hrep]; have := hwr (i - lay.wr) (by omega)
        rw [show lay.wr + (i - lay.wr) = i by omega] at this
        exact this.symm
      · rfl
    · rw [ite_eq_right hi, getD_of_length_le _ _ (by omega)]

/-- Entering the fragment. -/
theorem sim_enter {M : StreamMachine} {lay : SimLayout} {mode : SimMode} {base : ℕ} (mode' : Bool)
    {P : List Instr}
    (hP : Placed P base (simCode M lay mode (if mode' then M.qStart else M.rStart) base))
    (s : StreamInputs) (prog adv : Word) (f : ℕ) (x : Cfg) (hpc : x.pc = base)
    (hst : x.stopped = false)
    (hregs : simRegs lay M.workTapes x.regs prog adv (initialCfg M mode') f = x.regs) :
    Reach P s x (simCfg M lay mode base prog adv x.regs x (initialCfg M mode') f) 1 := by
  refine (reach_ins (s := s) hst hpc (simCode_entry hP)).of_eq ?_
  simp only [simCfg]
  rw [hregs]
  simp only [stepIns, simPc, initialCfg, Bool.false_eq_true, ↓reduceIte]
  cases mode' <;> simp [hst]

/-- Unbounded simulation until the simulated machine halts. -/
theorem sim_complete {M : StreamMachine} {lay : SimLayout} {mode : SimMode} {base : ℕ}
    (mode' : Bool)
    {P : List Instr}
    (hP : Placed P base (simCode M lay mode (if mode' then M.qStart else M.rStart) base))
    (s : StreamInputs) (prog adv : Word) (f : ℕ) (x : Cfg) (hpc : x.pc = base)
    (hst : x.stopped = false) (hlay : lay.Ok M.workTapes x.regs.length)
    (hregs : simRegs lay M.workTapes x.regs prog adv (initialCfg M mode') f = x.regs)
    (hb : mode.bounded = false) (t : ℕ)
    (ht : (streamRun M (simInputs mode s prog adv x) t (initialCfg M mode')).stopped = true) :
    Reach P s x (simCfg M lay mode base prog adv x.regs x
      (streamRun M (simInputs mode s prog adv x) t (initialCfg M mode')) f) (4 * t + 1) := by
  classical
  have hex :
      ∃ t, (streamRun M (simInputs mode s prog adv x) t (initialCfg M mode')).stopped = true :=
    ⟨t, ht⟩
  let t₀ := Nat.find hex
  have ht₀ : (streamRun M (simInputs mode s prog adv x) t₀ (initialCfg M mode')).stopped = true :=
    Nat.find_spec hex
  have hle : t₀ ≤ t := Nat.find_min' hex ht
  have hA := sim_enter mode' hP s prog adv f x hpc hst hregs
  have hB := sim_run_lemma hP s prog adv x.regs x hlay t₀ (initialCfg M mode') f
    (by simp [initialCfg]) (fun t' ht' => by
      have := Nat.find_min hex ht'
      simpa using this) (by simp [hb])
  refine (hA.trans hB).mono (by omega) |>.of_eq ?_
  rw [streamRun_frozen _ _ _ _ _ ht₀ hle]
  simp [hb]

/-- Bounded simulation: at most `N` simulated steps (fuel `N`), exiting at `simExit`. -/
theorem sim_complete_bounded {M : StreamMachine} {lay : SimLayout} {mode : SimMode} {base : ℕ}
    (mode' : Bool)
    {P : List Instr}
    (hP : Placed P base (simCode M lay mode (if mode' then M.qStart else M.rStart) base))
    (s : StreamInputs) (prog adv : Word) (N : ℕ) (x : Cfg) (hpc : x.pc = base)
    (hst : x.stopped = false) (hlay : lay.Ok M.workTapes x.regs.length)
    (hregs : simRegs lay M.workTapes x.regs prog adv (initialCfg M mode') N = x.regs)
    (hb : mode.bounded = true) :
    ∃ t' ≤ N,
      streamRun M (simInputs mode s prog adv x) N (initialCfg M mode') =
        streamRun M (simInputs mode s prog adv x) t' (initialCfg M mode') ∧
      Reach P s x { simCfg M lay mode base prog adv x.regs x
        (streamRun M (simInputs mode s prog adv x) t' (initialCfg M mode')) (N - t') with
          pc := simExit M base } (4 * N + 2) := by
  classical
  have hA := sim_enter mode' hP s prog adv N x hpc hst hregs
  by_cases hex : ∃ t, t ≤ N ∧
      (streamRun M (simInputs mode s prog adv x) t (initialCfg M mode')).stopped = true
  · have hex' :
        ∃ t, (streamRun M (simInputs mode s prog adv x) t (initialCfg M mode')).stopped = true :=
      let ⟨t, _, h⟩ := hex; ⟨t, h⟩
    let t₀ := Nat.find hex'
    have ht₀ :
        (streamRun M (simInputs mode s prog adv x) t₀ (initialCfg M mode')).stopped = true :=
      Nat.find_spec hex'
    obtain ⟨t₁, ht₁N, ht₁⟩ := hex
    have hle : t₀ ≤ N := (Nat.find_min' hex' ht₁).trans ht₁N
    refine ⟨t₀, hle, streamRun_frozen _ _ _ _ _ ht₀ hle, ?_⟩
    have hB := sim_run_lemma hP s prog adv x.regs x hlay t₀ (initialCfg M mode') N
      (by simp [initialCfg]) (fun t' ht' => by
        have := Nat.find_min hex' ht'
        simpa using this) (fun _ => hle)
    refine (hA.trans hB).mono (by omega) |>.of_eq ?_
    simp only [hb, ↓reduceIte]
    simp only [simCfg, simPc, ht₀, ↓reduceIte]
  · push Not at hex
    refine ⟨N, le_refl _, rfl, ?_⟩
    have hB := sim_run_lemma hP s prog adv x.regs x hlay N (initialCfg M mode') N
      (by simp [initialCfg]) (fun t' ht' => by
        have := hex t' (by omega)
        simpa using this) (fun _ => le_refl _)
    have hns :
        (streamRun M (simInputs mode s prog adv x) N (initialCfg M mode')).stopped = false := by
      have := hex N (le_refl _); simpa using this
    have hC := sim_out_of_fuel (start := if mode' then M.qStart else M.rStart) hP s prog adv
      x.regs x hlay hb _ hns
    simp only [hb, ↓reduceIte, Nat.sub_self] at hB
    refine ((hA.trans hB).trans hC).mono (by omega) |>.of_eq ?_
    simp only [Nat.sub_self]

end RM
end HiraharaNanashima
