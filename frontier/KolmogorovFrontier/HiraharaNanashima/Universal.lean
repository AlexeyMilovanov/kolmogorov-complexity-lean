/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.UniversalSim

/-!
# The universal stream interpreter

`Univ.V` (defined in `HiraharaNanashima.UniversalMachine`) simulates every stream machine `M`
step by step. For each `M` the header `hdr M` describes the normalized table of `M`, the
counter extent and the initial work layout; `V` reads it once with its own `program`
instructions and then executes `M`'s `program`/`advice`/`coin`/`emit` instructions with its
own instructions of the same kind, so cursors and output coincide.

Encoding of an `M`-configuration `c` (see `Univ.genc`):
* state `loop` (or `halt` once `M` has stopped),
* tape 0: the normalized table with the head at the start of entry `c.state`,
* tape 1: the counter at rest,
* tape 2: the canonical layout of `c.work` with the head on cell 0.
-/

@[expose] public section

namespace HiraharaNanashima
namespace Univ

/-! ## Normalizing the source machine -/

/-- Successor states mentioned by an instruction. -/
def targets : StreamInstruction → List ℕ
  | .halt => []
  | .jump j => [j]
  | .program e z o => [e, z, o]
  | .advice e z o => [e, z, o]
  | .coin z o => [z, o]
  | .readWork _ z o => [z, o]
  | .writeWork _ _ j => [j]
  | .left _ j => [j]
  | .right _ j => [j]
  | .emit _ j => [j]

/-- `P - 1`, where `P` is the number of table entries: bounds both entries and all targets. -/
def pm (M : StreamMachine) : ℕ := M.qStart + M.rStart + (M.table.flatMap targets).sum

/-- The instruction executed in state `q`. -/
def mins (M : StreamMachine) (q : ℕ) : StreamInstruction := M.table[q]?.getD .halt

/-- Every successor state of the instruction in state `q` is at most `pm M`. -/
theorem targets_le (M : StreamMachine) (q j : ℕ) (hj : j ∈ targets (mins M q)) : j ≤ pm M := by
  unfold mins at hj
  cases h : M.table[q]? with
  | none => rw [h] at hj; simp [targets] at hj
  | some i =>
    rw [h] at hj
    simp only [Option.getD_some] at hj
    have hm : j ∈ M.table.flatMap targets := List.mem_flatMap.2 ⟨i, List.mem_of_getElem? h, hj⟩
    have := List.le_sum_of_mem hm
    unfold pm; omega

/-- Normalized table entry: kind, tape, three targets. Work-tape instructions on a
nonexistent tape are replaced by the jump they amount to. -/
def normEntry (K : ℕ) : StreamInstruction → List ℕ
  | .halt => [0, 0, 0, 0, 0]
  | .jump j => [1, 0, j, 0, 0]
  | .program e z o => [2, 0, e, z, o]
  | .advice e z o => [3, 0, e, z, o]
  | .coin z o => [4, 0, z, o, 0]
  | .readWork t z o => if t < K then [5, t, z, o, 0] else [1, 0, z, 0, 0]
  | .writeWork t b j => if t < K then [if b then 7 else 6, t, j, 0, 0] else [1, 0, j, 0, 0]
  | .left t j => if t < K then [8, t, j, 0, 0] else [1, 0, j, 0, 0]
  | .right t j => if t < K then [9, t, j, 0, 0] else [1, 0, j, 0, 0]
  | .emit b j => [if b then 11 else 10, 0, j, 0, 0]

/-- A normalized table entry always has five fields. -/
theorem normEntry_length (K : ℕ) (i : StreamInstruction) : (normEntry K i).length = 5 := by
  cases i <;> simp only [normEntry] <;> (try split) <;> simp

/-- The normalized entries `0..pm M`. -/
def ents (M : StreamMachine) : List (List ℕ) :=
  (List.range (pm M + 1)).map fun q => normEntry M.workTapes (mins M q)

/-- The normalized table has `pm M + 1` entries. -/
theorem ents_length (M : StreamMachine) : (ents M).length = pm M + 1 := by
  simp [ents]

/-- Every normalized entry has exactly five fields. -/
theorem ents_len5 (M : StreamMachine) : ∀ e ∈ ents M, e.length = 5 := by
  intro e he
  simp only [ents, List.mem_map] at he
  obtain ⟨q, -, rfl⟩ := he
  exact normEntry_length _ _

/-- Entry `q` of the normalized table is the normalization of the instruction in state `q`. -/
theorem ents_get (M : StreamMachine) (q : ℕ) (hq : q < (ents M).length) :
    (ents M)[q] = normEntry M.workTapes (mins M q) := by
  simp [ents]

/-- Content of the table tape. -/
def tbl (M : StreamMachine) : Word := [false, false] ++ (ents M).flatten.flatMap fld

/-- Content of the layout tape for the initial configuration. -/
def lay0 (M : StreamMachine) : Word := START ++ cells (layout (List.replicate M.workTapes ([], [])))

/-- The header read by `V` at initialization. -/
def hdr (M : StreamMachine) : Word :=
  cmds (tbl M) ++ [false, true] ++ cmds (List.replicate (pm M + 1) false) ++ [false, true] ++
    cmds (lay0 M) ++ [false, false] ++ (List.replicate M.qStart true ++ [false]) ++
    (List.replicate M.rStart true ++ [false])

/-- The configuration of `V` representing `c`. -/
def genc (M : StreamMachine) (c : StreamCfg) : GCfg VS :=
  ⟨if c.stopped then .halt else .loop, (hdr M).length + c.programCursor, c.adviceCursor,
    c.coinCursor, [t0At (ents M) c.state, ctr 0 (pm M), rest2 (layout c.work)], c.output,
    c.stopped⟩

/-- The stream configuration of `V` that encodes the configuration `c` of `M`. -/
noncomputable def encodeM (M : StreamMachine) (c : StreamCfg) : StreamCfg := (genc M c).toCfg enc

/-- A configuration of `M` is valid when its state is a table index of at most `pm M` and it
has exactly `M.workTapes` work tapes. -/
def validM (M : StreamMachine) (c : StreamCfg) : Prop :=
  c.state ≤ pm M ∧ c.work.length = M.workTapes

/-- For a running configuration `c`, `genc M c` is the `loop` configuration of `V` holding the
table, the counter and the layout of `c`. -/
theorem genc_run (M : StreamMachine) (c : StreamCfg) (h : c.stopped = false) :
    genc M c = vc .loop (t0At (ents M) c.state) (ctr 0 (pm M)) (rest2 (layout c.work))
      ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩ := by
  simp [genc, vc, h]

/-- After the header `h`, the compiled program stream continues with the original one. -/
theorem compiled_program (h : Word) (s : StreamInputs) (p : ℕ) :
    (compiledInputs h s).program (h.length + p) = s.program p := by
  simp [compiledInputs]

/-- Compilation does not change the advice stream. -/
@[simp] theorem compiled_advice (h : Word) (s : StreamInputs) :
    (compiledInputs h s).advice = s.advice := rfl

/-- Compilation does not change the coin stream. -/
@[simp] theorem compiled_coins (h : Word) (s : StreamInputs) :
    (compiledInputs h s).coins = s.coins := rfl

/-- A list of tapes with an index `t` splits as the first `t` tapes, tape `t`, and the rest. -/
theorem work_decomp (w : List (Word × Word)) (t : ℕ) (ht : t < w.length) :
    ∃ pre post l r, w = pre ++ (l, r) :: post ∧ pre.length = t := by
  refine ⟨w.take t, w.drop (t + 1), w[t].1, w[t].2, ?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop t w, List.drop_eq_getElem_cons ht]

/-- The work-tape step bound is at least the bound without work-tape access. -/
theorem bnd_le (es : List (List ℕ)) (w : List (Word × Word)) : bnd es ≤ bndW es w := by
  simp [bnd, bndW]

/-! ## One simulated step -/

/-- One step of `M` from a valid running configuration is simulated by `V` in at least one
and at most `bndW (ents M) c.work` steps. -/
theorem step_reach (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (hv : validM M c)
    (hst : c.stopped = false) :
    Reach1 (compiledInputs (hdr M) s) (genc M c) (genc M (stepFrozen M s c))
      (bndW (ents M) c.work) := by
  have hes := ents_len5 M
  have hP : (ents M).length = pm M + 1 := ents_length M
  have hq : c.state < (ents M).length := by have := hv.1; omega
  have heq := ents_get M c.state hq
  have htg : ∀ j ∈ targets (mins M c.state), j < (ents M).length := fun j hj => by
    have := targets_le M c.state j hj; omega
  rw [genc_run M c hst]
  cases hi : mins M c.state with
  | halt =>
    have hi' : M.table[c.state]?.getD .halt = .halt := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have he : (ents M)[c.state] = [0, 0, 0, 0, 0] := by rw [heq, hi]; rfl
    have h4 := sim_halt (compiledInputs (hdr M) s) (ents M) c.state hq 0 0 0 0 he (ctr 0 (pm M))
      (rest2 (layout c.work))
      ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
    refine ⟨4, by omega, by simp [bndW], ?_⟩
    rw [h4]
    simp [genc]
  | jump j =>
    have hi' : M.table[c.state]?.getD .halt = .jump j := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have he : (ents M)[c.state] = [1, 0, j, 0, 0] := by rw [heq, hi]; rfl
    have hj : j < (ents M).length := htg j (by simp [hi, targets])
    rw [genc_run M _ rfl]; dsimp only
    exact (sim_jump _ (ents M) hes (pm M) hP c.state hq 0 j 0 0 he hj _ _).mono (bnd_le _ _)
  | program e z o =>
    have hi' : M.table[c.state]?.getD .halt = .program e z o := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have he : (ents M)[c.state] = [2, 0, e, z, o] := by rw [heq, hi]; rfl
    have h := sim_prog (compiledInputs (hdr M) s) (ents M) hes (pm M) hP c.state hq 0 e z o he
      (htg e (by simp [hi, targets])) (htg z (by simp [hi, targets]))
      (htg o (by simp [hi, targets])) (rest2 (layout c.work))
      ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
    rw [compiled_program] at h
    rw [genc_run M _ rfl]; dsimp only
    rw [← Nat.add_assoc]
    exact h.mono (bnd_le _ _)
  | advice e z o =>
    have hi' : M.table[c.state]?.getD .halt = .advice e z o := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have he : (ents M)[c.state] = [3, 0, e, z, o] := by rw [heq, hi]; rfl
    have h := sim_adv (compiledInputs (hdr M) s) (ents M) hes (pm M) hP c.state hq 0 e z o he
      (htg e (by simp [hi, targets])) (htg z (by simp [hi, targets]))
      (htg o (by simp [hi, targets])) (rest2 (layout c.work))
      ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
    simp only [compiled_advice] at h
    rw [genc_run M _ rfl]; dsimp only
    exact h.mono (bnd_le _ _)
  | coin z o =>
    have hi' : M.table[c.state]?.getD .halt = .coin z o := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have he : (ents M)[c.state] = [4, 0, z, o, 0] := by rw [heq, hi]; rfl
    have h := sim_coin (compiledInputs (hdr M) s) (ents M) hes (pm M) hP c.state hq 0 z o 0 he
      (htg z (by simp [hi, targets])) (htg o (by simp [hi, targets])) (rest2 (layout c.work))
      ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
    simp only [compiled_coins] at h
    rw [genc_run M _ rfl]; dsimp only
    exact h.mono (bnd_le _ _)
  | emit b j =>
    have hi' : M.table[c.state]?.getD .halt = .emit b j := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have he : (ents M)[c.state] = [if b then 11 else 10, 0, j, 0, 0] := by rw [heq, hi]; rfl
    have h := sim_emit (compiledInputs (hdr M) s) (ents M) hes (pm M) hP b c.state hq 0 j 0 0 he
      (htg j (by simp [hi, targets])) (rest2 (layout c.work))
      ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
    rw [genc_run M _ rfl]; dsimp only
    exact h.mono (bnd_le _ _)
  | readWork t z o =>
    have hi' : M.table[c.state]?.getD .halt = .readWork t z o := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have hz := htg z (by simp [hi, targets])
    have ho := htg o (by simp [hi, targets])
    by_cases ht : t < M.workTapes
    · have he : (ents M)[c.state] = [5, t, z, o, 0] := by rw [heq, hi]; simp [normEntry, ht]
      obtain ⟨pre, post, l, r, hw, hpre⟩ := work_decomp c.work t (by rw [hv.2]; exact ht)
      have hget : c.work[t]? = some (l, r) := by rw [hw, ← hpre]; simp
      have h := sim_rd (compiledInputs (hdr M) s) (ents M) hes (pm M) hP c.state hq t z o 0 he
        hz ho pre post hpre l r
        ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
      rw [genc_run M _ rfl]; dsimp only
      simp only [hget, Option.getD_some]
      rw [hw]
      exact h
    · have he : (ents M)[c.state] = [1, 0, z, 0, 0] := by rw [heq, hi]; simp [normEntry, ht]
      have hget : c.work[t]? = none := List.getElem?_eq_none (by rw [hv.2]; omega)
      rw [genc_run M _ rfl]; dsimp only
      simp only [hget, Option.getD_none, List.headD_nil, Bool.false_eq_true, ↓reduceIte]
      exact (sim_jump _ (ents M) hes (pm M) hP c.state hq 0 z 0 0 he hz _ _).mono (bnd_le _ _)
  | writeWork t b j =>
    have hi' : M.table[c.state]?.getD .halt = .writeWork t b j := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have hj := htg j (by simp [hi, targets])
    by_cases ht : t < M.workTapes
    · have he : (ents M)[c.state] = [if b then 7 else 6, t, j, 0, 0] := by
        rw [heq, hi]; simp [normEntry, ht]
      obtain ⟨pre, post, l, r, hw, hpre⟩ := work_decomp c.work t (by rw [hv.2]; exact ht)
      have hget : c.work[t]? = some (l, r) := by rw [hw, ← hpre]; simp
      have hset : ∀ x : Word × Word, c.work.set t x = pre ++ x :: post := by
        intro x; rw [hw, ← hpre]; simp
      have h := sim_wr (compiledInputs (hdr M) s) (ents M) hes (pm M) hP b c.state hq t j 0 0 he
        hj pre post hpre l r
        ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
      rw [genc_run M _ rfl]; dsimp only
      simp only [hget, Option.getD_some, hset]
      rw [hw]
      exact h
    · have he : (ents M)[c.state] = [1, 0, j, 0, 0] := by rw [heq, hi]; simp [normEntry, ht]
      have hset : ∀ x : Word × Word, c.work.set t x = c.work := fun x =>
        List.set_eq_of_length_le (by rw [hv.2]; omega)
      rw [genc_run M _ rfl]; dsimp only
      simp only [hset]
      exact (sim_jump _ (ents M) hes (pm M) hP c.state hq 0 j 0 0 he hj _ _).mono (bnd_le _ _)
  | left t j =>
    have hi' : M.table[c.state]?.getD .halt = .left t j := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have hj := htg j (by simp [hi, targets])
    by_cases ht : t < M.workTapes
    · have he : (ents M)[c.state] = [8, t, j, 0, 0] := by rw [heq, hi]; simp [normEntry, ht]
      obtain ⟨pre, post, l, r, hw, hpre⟩ := work_decomp c.work t (by rw [hv.2]; exact ht)
      have hget : c.work[t]? = some (l, r) := by rw [hw, ← hpre]; simp
      have hset : ∀ x : Word × Word, c.work.set t x = pre ++ x :: post := by
        intro x; rw [hw, ← hpre]; simp
      have h := sim_lt (compiledInputs (hdr M) s) (ents M) hes (pm M) hP c.state hq t j 0 0 he
        hj pre post hpre l r
        ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
      rw [genc_run M _ rfl]; dsimp only
      simp only [hget, Option.getD_some, hset]
      rw [hw]
      exact h
    · have he : (ents M)[c.state] = [1, 0, j, 0, 0] := by rw [heq, hi]; simp [normEntry, ht]
      have hset : ∀ x : Word × Word, c.work.set t x = c.work := fun x =>
        List.set_eq_of_length_le (by rw [hv.2]; omega)
      rw [genc_run M _ rfl]; dsimp only
      simp only [hset]
      exact (sim_jump _ (ents M) hes (pm M) hP c.state hq 0 j 0 0 he hj _ _).mono (bnd_le _ _)
  | right t j =>
    have hi' : M.table[c.state]?.getD .halt = .right t j := hi
    simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
    have hj := htg j (by simp [hi, targets])
    by_cases ht : t < M.workTapes
    · have he : (ents M)[c.state] = [9, t, j, 0, 0] := by rw [heq, hi]; simp [normEntry, ht]
      obtain ⟨pre, post, l, r, hw, hpre⟩ := work_decomp c.work t (by rw [hv.2]; exact ht)
      have hget : c.work[t]? = some (l, r) := by rw [hw, ← hpre]; simp
      have hset : ∀ x : Word × Word, c.work.set t x = pre ++ x :: post := by
        intro x; rw [hw, ← hpre]; simp
      have h := sim_rt (compiledInputs (hdr M) s) (ents M) hes (pm M) hP c.state hq t j 0 0 he
        hj pre post hpre l r
        ⟨(hdr M).length + c.programCursor, c.adviceCursor, c.coinCursor, c.output⟩
      rw [genc_run M _ rfl]; dsimp only
      simp only [hget, Option.getD_some, hset]
      rw [hw]
      exact h
    · have he : (ents M)[c.state] = [1, 0, j, 0, 0] := by rw [heq, hi]; simp [normEntry, ht]
      have hset : ∀ x : Word × Word, c.work.set t x = c.work := fun x =>
        List.set_eq_of_length_le (by rw [hv.2]; omega)
      rw [genc_run M _ rfl]; dsimp only
      simp only [hset]
      exact (sim_jump _ (ents M) hes (pm M) hP c.state hq 0 j 0 0 he hj _ _).mono (bnd_le _ _)

/-! ## Initialization -/

/-- `ProgAt s p w` is invariant under replacing the cursor `p` by an equal one. -/
theorem ProgAt.congr {s : StreamInputs} {p p' : ℕ} {w : Word} (h : ProgAt s p w) (e : p = p') :
    ProgAt s p' w := e ▸ h

/-- Reading the header bits `01` in the initialization phase advances to the next tape. -/
theorem init_next (s : StreamInputs) (m : Bool) (i : Fin 3) (pc : ℕ) (t0 t1 t2 : Word × Word)
    (ac cc : ℕ) (out : Word) (h : ProgAt s pc [false, true]) :
    grun instr s 2 (vc (.iA m i) t0 t1 t2 ⟨pc, ac, cc, out⟩) =
      vc (.iA m (nextTape i)) t0 t1 t2 ⟨pc + 1 + 1, ac, cc, out⟩ := by
  have h1 := h.head
  have h2 := h.tail.head
  simp [grun_succ_vc, instr, stepI, brn, h1, h2]

/-- Reading the header bits `00` in the initialization phase ends the tape-loading part. -/
theorem init_end (s : StreamInputs) (m : Bool) (i : Fin 3) (pc : ℕ) (t0 t1 t2 : Word × Word)
    (ac cc : ℕ) (out : Word) (h : ProgAt s pc [false, false]) :
    grun instr s 2 (vc (.iA m i) t0 t1 t2 ⟨pc, ac, cc, out⟩) =
      vc (.uRd m false) t0 t1 t2 ⟨pc + 1 + 1, ac, cc, out⟩ := by
  have h1 := h.head
  have h2 := h.tail.head
  simp [grun_succ_vc, instr, stepI, brn, h1, h2]

/-- The header-reading phase, for an arbitrary header of the right shape. -/
theorem init_run (s : StreamInputs) (m : Bool) (w0 : Word) (Pm : ℕ) (w2 : Word) (qS rS : ℕ)
    (hq : qS ≤ Pm) (hr : rS ≤ Pm)
    (hp : ProgAt s 0 (cmds w0 ++ [false, true] ++ cmds (List.replicate (Pm + 1) false) ++
      [false, true] ++ cmds w2 ++ [false, false] ++ (List.replicate qS true ++ [false]) ++
      (List.replicate rS true ++ [false]))) :
    Rch s (vc (.iA m 0) ([], []) ([], []) ([], []) ⟨0, 0, 0, []⟩)
      (vc .cd0 ([], w0) (ctr (if m then qS else rS) (Pm - if m then qS else rS)) ([], w2)
        ⟨2 * w0.length + 2 + 2 * (Pm + 1) + 2 + 2 * w2.length + 2 + (qS + 1) + (rS + 1),
          0, 0, []⟩)
      (4 * (w0.length + (Pm + 1) + w2.length) + 3 * (qS + rS) + 10) := by
  -- split the header
  have h7 := hp.right
  have hp6 := hp.left
  have h6 := hp6.right
  have hp5 := hp6.left
  have h5 := hp5.right
  have hp4 := hp5.left
  have h4 := hp4.right
  have hp3 := hp4.left
  have h3 := hp3.right
  have hp2 := hp3.left
  have h2 := hp2.right
  have hp1 := hp2.left
  have h1 := hp1.right
  have h0 := hp1.left
  simp only [List.length_append, cmds_length, List.length_cons, List.length_nil,
    List.length_replicate, Nat.zero_add] at h1 h2 h3 h4 h5 h6 h7
  -- tape 0
  have r0 := prepend0 s m w0.reverse 0 [] ([], []) ([], []) 0 0 [] h0
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.zero_add] at r0
  -- next
  have r1 := init_next s m 0 (2 * w0.length) ([], w0) ([], []) ([], []) 0 0 [] h1
  -- tape 1
  have r2 := prepend1 s m (List.replicate (Pm + 1) false).reverse (2 * w0.length + 1 + 1) []
    ([], w0) ([], []) 0 0 []
    (h2.congr (by omega))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
    List.length_replicate] at r2
  have r3 := init_next s m 1 (2 * w0.length + 1 + 1 + 2 * (Pm + 1)) ([], w0)
    ([], List.replicate (Pm + 1) false) ([], []) 0 0 [] (h3.congr (by omega))
  -- tape 2
  have r4 := prepend2 s m w2.reverse (2 * w0.length + 1 + 1 + 2 * (Pm + 1) + 1 + 1) []
    ([], w0) ([], List.replicate (Pm + 1) false) 0 0 [] (h4.congr (by omega))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at r4
  have r5 := init_end s m 2 (2 * w0.length + 1 + 1 + 2 * (Pm + 1) + 1 + 1 + 2 * w2.length)
    ([], w0) ([], List.replicate (Pm + 1) false) ([], w2) 0 0 [] (h5.congr (by omega))
  have hc0 : ([], List.replicate (Pm + 1) false) = ctr 0 Pm := rfl
  rw [hc0] at r3 r4 r5
  have hnt0 : nextTape 0 = 1 := rfl
  have hnt1 : nextTape 1 = 2 := rfl
  rw [hnt0] at r1
  rw [hnt1] at r3
  set P6 := 2 * w0.length + 1 + 1 + 2 * (Pm + 1) + 1 + 1 + 2 * w2.length + 1 + 1
  have hpre : Rch s (vc (.iA m 0) ([], []) ([], []) ([], []) ⟨0, 0, 0, []⟩)
      (vc (.uRd m false) ([], w0) (ctr 0 Pm) ([], w2) ⟨P6, 0, 0, []⟩)
      (4 * w0.length + 2 + 4 * (Pm + 1) + 2 + 4 * w2.length + 2) := by
    refine ((r0.trans (Reach.of_eq 2 r1)).trans ((r2.trans (Reach.of_eq 2 r3)).trans
      (r4.trans (Reach.of_eq 2 r5)))).mono ?_
    omega
  -- unary part
  cases m with
  | true =>
    have u1 := u_copy s true false (by decide) qS 0 (Pm - qS) P6 ([], w0) ([], w2) 0 0 []
      (h6.congr (by omega))
    rw [show qS + (Pm - qS) = Pm by omega, Nat.zero_add] at u1
    have u2 := u_skip s true true rfl rS (P6 + qS + 1) ([], w0) (ctr qS (Pm - qS)) ([], w2) 0 0 []
      (h7.congr (by omega))
    simp only [Bool.false_eq_true, ↓reduceIte] at u1 u2 ⊢
    rw [show P6 + qS + 1 + rS + 1 =
      2 * w0.length + 2 + 2 * (Pm + 1) + 2 + 2 * w2.length + 2 + (qS + 1) + (rS + 1) by omega]
      at u2
    exact (hpre.trans (u1.trans u2)).mono (by omega)
  | false =>
    have u1 := u_skip s false false rfl qS P6 ([], w0) (ctr 0 Pm) ([], w2) 0 0 []
      (h6.congr (by omega))
    have u2 := u_copy s false true (by decide) rS 0 (Pm - rS) (P6 + qS + 1) ([], w0) ([], w2)
      0 0 [] (h7.congr (by omega))
    rw [show rS + (Pm - rS) = Pm by omega, Nat.zero_add] at u2
    simp only [Bool.false_eq_true, ↓reduceIte] at u1 u2 ⊢
    rw [show P6 + qS + 1 + rS + 1 =
      2 * w0.length + 2 + 2 * (Pm + 1) + 2 + 2 * w2.length + 2 + (qS + 1) + (rS + 1) by omega]
      at u2
    exact (hpre.trans (u1.trans u2)).mono (by omega)

/-- The compiled program stream starts with the header `hdr M`. -/
theorem progAt_hdr (M : StreamMachine) (s : StreamInputs) :
    ProgAt (compiledInputs (hdr M) s) 0 (hdr M) := by
  intro j hj
  simp [compiledInputs, hj]

/-- The length of the header in terms of the lengths of its parts. -/
theorem hdr_length (M : StreamMachine) :
    (hdr M).length = 2 * (tbl M).length + 2 + 2 * (pm M + 1) + 2 + 2 * (lay0 M).length + 2 +
      (M.qStart + 1) + (M.rStart + 1) := by
  simp [hdr, cmds_length]; omega

/-- Initialization cost bound. -/
def initB (M : StreamMachine) : ℕ :=
  4 * ((tbl M).length + (pm M + 1) + (lay0 M).length) + 3 * (M.qStart + M.rStart) + 10 + 2 +
    (3 * pm M + 2 * fsize (ents M).flatten + 1)

/-- From its start configuration, `V` reaches the encoding of the initial configuration of `M`
within `initB M` steps. -/
theorem init_reach (M : StreamMachine) (s : StreamInputs) (m : Bool) :
    Rch (compiledInputs (hdr M) s) (vc (.iA m 0) ([], []) ([], []) ([], []) ⟨0, 0, 0, []⟩)
      (genc M (initialCfg M m)) (initB M) := by
  have hq : M.qStart ≤ pm M := by unfold pm; omega
  have hr : M.rStart ≤ pm M := by unfold pm; omega
  have h1 := init_run (compiledInputs (hdr M) s) m (tbl M) (pm M) (lay0 M) M.qStart M.rStart
    hq hr (progAt_hdr M s)
  rw [← hdr_length] at h1
  have hjle : (if m then M.qStart else M.rStart) ≤ pm M := by cases m <;> simp [hq, hr]
  have h2 : grun instr (compiledInputs (hdr M) s) 2
      (vc .cd0 ([], tbl M) (ctr (if m then M.qStart else M.rStart)
        (pm M - if m then M.qStart else M.rStart)) ([], lay0 M) ⟨(hdr M).length, 0, 0, []⟩) =
      vc .cd (t0At (ents M) 0) (ctr (if m then M.qStart else M.rStart)
        (pm M - if m then M.qStart else M.rStart)) ([], lay0 M) ⟨(hdr M).length, 0, 0, []⟩ := by
    rw [t0At_zero]
    simp only [tbl, List.cons_append, List.nil_append]
    simp [grun_succ_vc, instr, stepI]
  have h3 := countdown (compiledInputs (hdr M) s) (ents M) (ents_len5 M)
    (if m then M.qStart else M.rStart) 0 (pm M - if m then M.qStart else M.rStart)
    (by rw [ents_length]; omega) ([], lay0 M) ⟨(hdr M).length, 0, 0, []⟩
  rw [Nat.zero_add, show ((if m then M.qStart else M.rStart) + (pm M -
    if m then M.qStart else M.rStart)) = pm M by omega, List.drop_zero] at h3
  have hfin : genc M (initialCfg M m) =
      vc .loop (t0At (ents M) (if m then M.qStart else M.rStart)) (ctr 0 (pm M)) ([], lay0 M)
        ⟨(hdr M).length, 0, 0, []⟩ := by
    simp [genc, initialCfg, vc, rest2, lay0]
  rw [hfin]
  refine ((h1.trans (Reach.of_eq 2 h2)).trans h3).mono ?_
  have : (if m then M.qStart else M.rStart) ≤ M.qStart + M.rStart := by
    cases m <;> simp
  simp only [initB]
  omega

/-! ## Injectivity of the encoding -/

/-- A nonempty list of fields has positive total size. -/
theorem fsize_pos_of_ne_nil (ns : List ℕ) (h : ns ≠ []) : 0 < fsize ns := by
  cases ns with
  | nil => exact absurd rfl h
  | cons n ns => rw [fsize_cons]; omega

/-- For entries of length five, the size of the first `q` entries grows strictly with `q`. -/
theorem fsize_take_lt (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5) (q q' : ℕ)
    (h : q < q') (h' : q' ≤ es.length) :
    fsize (es.take q).flatten < fsize (es.take q').flatten := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = q + (k + 1) := ⟨q' - q - 1, by omega⟩
  rw [List.take_add, List.flatten_append, fsize_append]
  have hq : q < es.length := by omega
  rw [List.drop_eq_getElem_cons hq, List.take_succ_cons, List.flatten_cons, fsize_append]
  have h5 := hes es[q] (List.getElem_mem hq)
  have : es[q] ≠ [] := by intro h0; rw [h0] at h5; simp at h5
  have := fsize_pos_of_ne_nil _ this
  omega

/-- The table tape with its head at entry `q` determines `q`. -/
theorem t0At_inj (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5) (q q' : ℕ)
    (hq : q ≤ es.length) (hq' : q' ≤ es.length) (h : t0At es q = t0At es q') : q = q' := by
  have hl : (t0At es q).1.length = (t0At es q').1.length := by rw [h]
  have e : ∀ x, (t0At es x).1.length = 2 + fsize (es.take x).flatten := by
    intro x; simp [t0At, fsize]; omega
  rw [e, e] at hl
  rcases Nat.lt_trichotomy q q' with h1 | h1 | h1
  · have := fsize_take_lt es hes q q' h1 hq'; omega
  · exact h1
  · have := fsize_take_lt es hes q' q h1 hq; omega

/-- The binary coding of a list of symbols is injective. -/
theorem cells_inj : ∀ (A B : List Sym), cells A = cells B → A = B
  | [], [], _ => rfl
  | [], σ :: B, h => by simp [cells_cons] at h
  | σ :: A, [], h => by simp [cells_cons] at h
  | σ :: A, τ :: B, h => by
    rw [cells_cons, cells_cons] at h
    simp only [List.cons.injEq, true_and] at h
    obtain ⟨h2, h3, h4⟩ := h
    have e : σ = τ := by rw [← symOf_code σ, ← symOf_code τ, h2, h3]
    rw [e, cells_inj A B h4]

/-- A bit word followed by a non-bit marker `m` can be read off uniquely from a symbol list. -/
theorem bits_marker_inj (m : Sym) (hm : ∀ x, m ≠ Sym.b x) :
    ∀ (u u' : Word) (Y Y' : List Sym), u.map Sym.b ++ m :: Y = u'.map Sym.b ++ m :: Y' →
      u = u' ∧ Y = Y'
  | [], [], Y, Y', h => by simpa using h
  | [], x :: u', Y, Y', h => by
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (hm x)
  | x :: u, [], Y, Y', h => by
    simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1.symm (hm x)
  | x :: u, x' :: u', Y, Y', h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Sym.b.injEq] at h
    obtain ⟨hx, h'⟩ := h
    obtain ⟨hu, hY⟩ := bits_marker_inj m hm u u' Y Y' h'
    exact ⟨by rw [hx, hu], hY⟩

/-- The block of a tape followed by further symbols determines the tape and the symbols. -/
theorem blk_append_inj (z z' : Word × Word) (X X' : List Sym)
    (h : blk z ++ X = blk z' ++ X') : z = z' ∧ X = X' := by
  obtain ⟨l, r⟩ := z
  obtain ⟨l', r'⟩ := z'
  simp only [blk, List.append_assoc, List.cons_append] at h
  obtain ⟨h1, h2⟩ := bits_marker_inj Sym.H (fun x h => by cases h) _ _ _ _ h
  obtain ⟨h3, h4⟩ := bits_marker_inj Sym.SEP (fun x h => by cases h) _ _ _ _ h2
  refine ⟨?_, h4⟩
  rw [List.reverse_inj] at h1
  rw [h1, h3]

/-- The canonical layout of a list of tapes is injective. -/
theorem layout_inj : ∀ (w w' : List (Word × Word)), layout w = layout w' → w = w'
  | [], [], _ => rfl
  | [], z :: w, h => by simp [layout, blk] at h
  | z :: w, [], h => by simp [layout, blk] at h
  | z :: w, z' :: w', h => by
    simp only [layout, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := blk_append_inj z z' _ _ h
    rw [h1, layout_inj w w' h2]

/-- The explicit fields of `encodeM M c`. -/
theorem encodeM_eq (M : StreamMachine) (c : StreamCfg) :
    encodeM M c = ⟨enc (if c.stopped then .halt else .loop), (hdr M).length + c.programCursor,
      c.adviceCursor, c.coinCursor, [t0At (ents M) c.state, ctr 0 (pm M), rest2 (layout c.work)],
      c.output, c.stopped⟩ := rfl

/-- `encodeM M` is injective on valid configurations. -/
theorem encodeM_inj (M : StreamMachine) (c c' : StreamCfg) (hc : validM M c) (hc' : validM M c')
    (h : encodeM M c = encodeM M c') : c = c' := by
  rw [encodeM_eq, encodeM_eq] at h
  simp only [StreamCfg.mk.injEq, List.cons.injEq, and_true, Nat.add_left_cancel_iff,
    rest2, Prod.mk.injEq, true_and, List.append_cancel_left_eq] at h
  obtain ⟨-, hpc, hac, hcc, ⟨ht0, hlay⟩, hout, hst⟩ := h
  have hP := ents_length M
  have hstate := t0At_inj (ents M) (ents_len5 M) c.state c'.state (by have := hc.1; omega)
    (by have := hc'.1; omega) ht0
  have hwork := layout_inj _ _ (cells_inj _ _ hlay)
  cases c; cases c'
  simp_all

/-! ## Recovery, validity, and size bounds -/

/-- Decoding: the valid configuration of `M` whose encoding is `y`, if there is one. -/
noncomputable def recoverM (M : StreamMachine) (y : StreamCfg) : Option StreamCfg := by
  classical
  exact if h : ∃ c, validM M c ∧ encodeM M c = y then some (Classical.choose h) else none

/-- Decoding the encoding of a valid configuration returns that configuration. -/
theorem recoverM_encode (M : StreamMachine) (c : StreamCfg) (hc : validM M c) :
    recoverM M (encodeM M c) = some c := by
  have hex : ∃ c', validM M c' ∧ encodeM M c' = encodeM M c := ⟨c, hc, rfl⟩
  simp only [recoverM, hex, ↓reduceDIte, Option.some.injEq]
  obtain ⟨hv, he⟩ := Classical.choose_spec hex
  exact encodeM_inj M _ _ hv hc he

/-- The initial configuration of `M` is valid. -/
theorem validM_initial (M : StreamMachine) (m : Bool) : validM M (initialCfg M m) := by
  refine ⟨?_, by simp [initialCfg]⟩
  cases m <;> simp [initialCfg, pm] <;> omega

/-- A step of `M` preserves validity. -/
theorem validM_step (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (hc : validM M c) :
    validM M (stepFrozen M s c) := by
  obtain ⟨h1, h2⟩ := hc
  cases hst : c.stopped
  · have htg : ∀ j ∈ targets (mins M c.state), j ≤ pm M := targets_le M c.state
    cases hi : mins M c.state with
    | halt =>
      have hi' : M.table[c.state]?.getD .halt = .halt := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      exact ⟨h1, h2⟩
    | jump j =>
      have hi' : M.table[c.state]?.getD .halt = .jump j := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      exact ⟨htg j (by simp [hi, targets]), h2⟩
    | program e z o =>
      have hi' : M.table[c.state]?.getD .halt = .program e z o := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      refine ⟨?_, h2⟩
      rcases s.program c.programCursor with _ | _ | _ <;>
        exact htg _ (by simp [hi, targets, streamBranch])
    | advice e z o =>
      have hi' : M.table[c.state]?.getD .halt = .advice e z o := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      refine ⟨?_, h2⟩
      rcases s.advice[c.adviceCursor]? with _ | _ | _ <;>
        exact htg _ (by simp [hi, targets, streamBranch])
    | coin z o =>
      have hi' : M.table[c.state]?.getD .halt = .coin z o := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      refine ⟨?_, h2⟩
      cases s.coins c.coinCursor <;> exact htg _ (by simp [hi, targets])
    | readWork t z o =>
      have hi' : M.table[c.state]?.getD .halt = .readWork t z o := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      refine ⟨?_, h2⟩
      split <;> exact htg _ (by simp [hi, targets])
    | writeWork t b j =>
      have hi' : M.table[c.state]?.getD .halt = .writeWork t b j := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      exact ⟨htg j (by simp [hi, targets]), by simp [h2]⟩
    | left t j =>
      have hi' : M.table[c.state]?.getD .halt = .left t j := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      exact ⟨htg j (by simp [hi, targets]), by simp [h2]⟩
    | right t j =>
      have hi' : M.table[c.state]?.getD .halt = .right t j := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      exact ⟨htg j (by simp [hi, targets]), by simp [h2]⟩
    | emit b j =>
      have hi' : M.table[c.state]?.getD .halt = .emit b j := hi
      simp only [stepFrozen, hst, Bool.false_eq_true, ↓reduceIte, hi']
      exact ⟨htg j (by simp [hi, targets]), h2⟩
  · simp only [stepFrozen, hst, ↓reduceIte]
    exact ⟨h1, h2⟩

/-- A gamma code has at least one bit. -/
theorem gamma_length_pos (n : ℕ) : 1 ≤ (gamma n).length := by
  simp [gamma]; omega

/-- The canonical layout of the work tapes is no longer than their self-delimiting encoding. -/
theorem layout_le_work (w : List (Word × Word)) :
    (layout w).length ≤ (w.flatMap fun p => encodeWord p.1 ++ encodeWord p.2).length := by
  induction w with
  | nil => simp [layout]
  | cons z w ih =>
    have e0 : layout (z :: w) = blk z ++ layout w := by simp [layout]
    have e3 : ((z :: w).flatMap fun p => encodeWord p.1 ++ encodeWord p.2) =
        (encodeWord z.1 ++ encodeWord z.2) ++
          (w.flatMap fun p => encodeWord p.1 ++ encodeWord p.2) := by simp
    rw [e0, e3, List.length_append, List.length_append, List.length_append, blk_length]
    have e1 : (encodeWord z.1).length = (gamma z.1.length).length + z.1.length := by
      simp [encodeWord]
    have e2 : (encodeWord z.2).length = (gamma z.2.length).length + z.2.length := by
      simp [encodeWord]
    have h1 := gamma_length_pos z.1.length
    have h2 := gamma_length_pos z.2.length
    omega

/-- The layout of the work tapes of `c` is at most the size of `c`. -/
theorem layout_le_cfgSize (c : StreamCfg) : (layout c.work).length ≤ cfgSize c := by
  have := layout_le_work c.work
  simp only [cfgSize, encodeCfg, List.length_append]
  omega

/-! ## The faithful encoding -/

/-- The faithful encoding of `M` into the universal machine `V`. -/
noncomputable def faithful (M : StreamMachine) : FaithfulStreamEncoding V M where
  header := hdr M
  encode := encodeM M
  recover := recoverM M
  valid := validM M
  initial_valid := validM_initial M
  step_valid := validM_step M
  recovery := recoverM_encode M
  program_cursor := fun _ _ => rfl
  advice_cursor := fun _ _ => rfl
  coin_cursor := fun _ _ => rfl
  output_eq := fun _ _ => rfl
  halt_eq := fun _ _ => rfl

/-- The step bound of a simulated step is quadratic in the size of the configuration. -/
theorem step_bound (M : StreamMachine) (c : StreamCfg) :
    bndW (ents M) c.work ≤ (20 * fsize (ents M).flatten + 120) * cfgSize c ^ 2 := by
  have h1 := layout_le_cfgSize c
  have h2 : 1 ≤ cfgSize c := by simp [cfgSize]
  have hc2 : 1 ≤ cfgSize c ^ 2 := Nat.one_le_pow _ _ h2
  have hc3 : cfgSize c ≤ cfgSize c ^ 2 := by nlinarith
  unfold bndW
  nlinarith

/-- The initial configuration of `V` is its start configuration in the initialization phase. -/
theorem initialCfg_V (m : Bool) :
    initialCfg V m = (vc (.iA m 0) ([], []) ([], []) ([], []) ⟨0, 0, 0, []⟩).toCfg enc := by
  cases m <;> rfl

end Univ

open Univ in
/-- A universal stream machine: every stream machine `M` is simulated step by step through a
faithful encoding, with quadratic overhead per step and constant initialization cost. -/
theorem universal_stream_interpreter :
    ∃ V : StreamMachine, ∀ M : StreamMachine,
      ∃ F : FaithfulStreamEncoding V M, ∃ A C : ℕ, 0 < A ∧ 0 < C ∧
        (∀ s c, F.valid c → ∃ steps : ℕ,
          (c.stopped = false → 0 < steps) ∧ steps ≤ A*(cfgSize c)^2 ∧
          streamRun V (compiledInputs F.header s) steps (F.encode c) =
            F.encode (stepFrozen M s c)) ∧
        (∀ s mode, ∃ steps : ℕ, steps ≤ C ∧
          streamRun V (compiledInputs F.header s) steps (initialCfg V mode) =
            F.encode (initialCfg M mode)) := by
  refine ⟨Univ.V, fun M => ⟨faithful M, 20 * fsize (ents M).flatten + 120, initB M,
    by omega, by unfold initB; omega, ?_, ?_⟩⟩
  · intro s c hv
    cases hst : c.stopped
    · obtain ⟨n, hpos, hn, hrun⟩ := step_reach M s c hv hst
      refine ⟨n, fun _ => hpos, le_trans hn (step_bound M c), ?_⟩
      change streamRun Univ.V (compiledInputs (hdr M) s) n ((genc M c).toCfg enc) =
        (genc M (stepFrozen M s c)).toCfg enc
      rw [V_run, hrun]
    · refine ⟨0, fun h => absurd h (by simp), Nat.zero_le _, ?_⟩
      have h : stepFrozen M s c = c := by simp [stepFrozen, hst]
      rw [h]; rfl
  · intro s mode
    obtain ⟨n, hn, hrun⟩ := init_reach M s mode
    refine ⟨n, hn, ?_⟩
    change streamRun Univ.V (compiledInputs (hdr M) s) n (initialCfg Univ.V mode) =
      (genc M (initialCfg M mode)).toCfg enc
    rw [initialCfg_V, V_run, hrun]

end HiraharaNanashima
