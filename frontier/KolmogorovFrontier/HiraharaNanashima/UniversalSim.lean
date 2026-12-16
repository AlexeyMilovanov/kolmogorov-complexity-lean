/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.UniversalRoutines

/-!
# Simulation of one source step, at the level of table entries

Here `es` is the list of normalized table entries (each a list of five fields:
kind, tape, three targets). The configuration of `V` at a simulation boundary is
`vc .loop (t0At es q) (ctr 0 Pm) (rest2 (layout w)) a`.
-/

@[expose] public section

namespace HiraharaNanashima
namespace Univ

/-- Splitting the table at entry `q`: the position `t0At es q` has the entries before `q` on the
left tape and entry `q` followed by the later entries on the right tape, and the three pieces
concatenate to the whole table. -/
theorem entry_split (es : List (List ℕ)) (q : ℕ) (hq : q < es.length) :
    t0At es q = (([false, false] ++ (es.take q).flatten.flatMap fld).reverse,
      es[q].flatMap fld ++ (es.drop (q + 1)).flatten.flatMap fld) ∧
    (es.take q).flatten.flatMap fld ++ es[q].flatMap fld ++
      (es.drop (q + 1)).flatten.flatMap fld = es.flatten.flatMap fld := by
  constructor
  · simp only [t0At]
    rw [List.drop_eq_getElem_cons hq]
    simp only [List.flatten_cons, List.flatMap_append]
  · have e := List.take_append_drop q es
    rw [List.drop_eq_getElem_cons hq] at e
    conv_rhs => rw [← e]
    simp only [List.flatten_append, List.flatten_cons, List.flatMap_append, List.append_assoc]

/-- Reachability in at least one and at most `B` steps. -/
def Reach1 (s : StreamInputs) (c d : GCfg VS) (B : ℕ) : Prop :=
  ∃ n, 0 < n ∧ n ≤ B ∧ grun instr s n c = d

/-- A positive-length run of at most `B₁` steps followed by a run of at most `B₂` steps is a
positive-length run of at most `B₁ + B₂` steps. -/
theorem Reach1.trans {s : StreamInputs} {c d e : GCfg VS} {B₁ B₂ : ℕ}
    (h₁ : Reach1 s c d B₁) (h₂ : Rch s d e B₂) : Reach1 s c e (B₁ + B₂) := by
  obtain ⟨n₁, hp, hn₁, h₁⟩ := h₁
  obtain ⟨n₂, hn₂, h₂⟩ := h₂
  exact ⟨n₁ + n₂, by omega, by omega, by rw [grun_add, h₁, h₂]⟩

/-- Reachability in at least one and at most `B₁` steps is monotone in the bound. -/
theorem Reach1.mono {s : StreamInputs} {c d : GCfg VS} {B₁ B₂ : ℕ}
    (h : Reach1 s c d B₁) (hB : B₁ ≤ B₂) : Reach1 s c d B₂ := by
  obtain ⟨n, hp, hn, h⟩ := h
  exact ⟨n, hp, by omega, h⟩

/-- A run of at most `B` steps followed by one more step is a positive-length run of at most
`B + 1` steps. -/
theorem Reach.trans1 {s : StreamInputs} {c d e : GCfg VS} {B : ℕ}
    (h₁ : Rch s c d B) (h₂ : grun instr s 1 d = e) : Reach1 s c e (B + 1) := by
  obtain ⟨n, hn, h₁⟩ := h₁
  exact ⟨n + 1, by omega, by omega, by rw [grun_add, h₁, h₂]⟩

/-- Goto, with the table position given by equations. -/
theorem goto_eq (s : StreamInputs) (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5)
    (Pm : ℕ) (hP : es.length = Pm + 1) (ns : List ℕ) (j : ℕ) (R L X : Word)
    (hL : L = ([false, false] ++ ns.flatMap fld).reverse) (hX : X = fld j ++ R)
    (htbl : ns.flatMap fld ++ fld j ++ R = es.flatten.flatMap fld) (hj : j < es.length)
    (t2 : Word × Word) (a : Aux) :
    Rch s (vc .g0 (L, X) (ctr 0 Pm) t2 a) (vc .loop (t0At es j) (ctr 0 Pm) t2 a)
      (13 * fsize es.flatten + 12) := by
  subst hL hX
  exact (goto s es hes Pm hP ns j R htbl hj t2 a).mono (by omega)

/-- Skip `n+1` fields, then goto. -/
theorem goto_skip (s : StreamInputs) (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5)
    (Pm : ℕ) (hP : es.length = Pm + 1) (n : ℕ) (hn : n < 5) (ns ms : List ℕ)
    (hlen : ms.length = n + 1) (j : ℕ) (R L X : Word)
    (hL : L = ([false, false] ++ ns.flatMap fld).reverse) (hX : X = ms.flatMap fld ++ fld j ++ R)
    (htbl : ns.flatMap fld ++ ms.flatMap fld ++ fld j ++ R = es.flatten.flatMap fld)
    (hj : j < es.length) (t2 : Word × Word) (a : Aux) :
    Rch s (vc (.skR ⟨n, hn⟩ true) (L, X) (ctr 0 Pm) t2 a) (vc .loop (t0At es j) (ctr 0 Pm) t2 a)
      (13 * fsize es.flatten + 12) := by
  subst hL hX
  have hlen2 : fsize ms ≤ fsize es.flatten := by
    have := congrArg List.length htbl
    simp only [List.length_append] at this
    simp only [fsize]; omega
  have h1 := skip_flds s true n hn ms hlen (([false, false] ++ ns.flatMap fld).reverse)
    (fld j ++ R) (ctr 0 Pm) t2 a
  have h2 := goto s es hes Pm hP (ns ++ ms) j R
    (by simpa [List.flatMap_append, List.append_assoc] using htbl) hj t2 a
  have e : (ms.flatMap fld).reverse ++ ([false, false] ++ ns.flatMap fld).reverse =
      ([false, false] ++ (ns ++ ms).flatMap fld).reverse := by
    simp [List.flatMap_append, List.reverse_append]
  rw [e] at h1
  rw [List.append_assoc]
  exact (h1.trans h2).mono (by omega)

/-- Reading the kind of the current entry and entering its handler. -/
theorem dispatch (s : StreamInputs) (es : List (List ℕ)) (q : ℕ) (hq : q < es.length)
    (k t j1 j2 j3 : ℕ) (he : es[q] = [k, t, j1, j2, j3]) (hk1 : 1 ≤ k) (hk : k < 12)
    (t1 t2 : Word × Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) t1 t2 a)
      (vc (handler k) (([false, false] ++ ((es.take q).flatten ++ [k]).flatMap fld).reverse,
        fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld)))) t1 t2 a)
      (2 * k + 3) := by
  obtain ⟨e1, -⟩ := entry_split es q hq
  rw [e1, he]
  set R0 := (es.drop (q + 1)).flatten.flatMap fld
  set L0 := ([false, false] ++ (es.take q).flatten.flatMap fld).reverse
  have h := read_kind s k hk L0 (fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ R0)))) t1 t2 a
  have e2 : [k, t, j1, j2, j3].flatMap fld ++ R0 =
      fld k ++ (fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ R0)))) := by
    simp [List.append_assoc]
  rw [e2]
  have e3 : ([false, false] ++ ((es.take q).flatten ++ [k]).flatMap fld).reverse =
      false :: (List.replicate (k + 1) true ++ L0) := by
    simp [L0, List.flatMap_append, fld, List.reverse_append]
  rw [e3]
  have h1 : grun instr s 1 (vc (.kd ⟨k, hk⟩) (List.replicate (k + 1) true ++ L0,
      false :: (fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ R0))))) t1 t2 a) =
      vc (handler k) (false :: (List.replicate (k + 1) true ++ L0),
        fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ R0)))) t1 t2 a := by
    simp [grun_succ_vc, instr, stepI, show k ≠ 0 by omega]
  exact (h.trans1 h1).mono (by omega)

/-- Halting: four steps, the table head returns to the entry start. -/
theorem sim_halt (s : StreamInputs) (es : List (List ℕ)) (q : ℕ) (hq : q < es.length)
    (t j1 j2 j3 : ℕ) (he : es[q] = [0, t, j1, j2, j3]) (t1 t2 : Word × Word) (a : Aux) :
    grun instr s 4 (vc .loop (t0At es q) t1 t2 a) =
      ⟨.halt, a.pc, a.ac, a.cc, [t0At es q, t1, t2], a.out, true⟩ := by
  obtain ⟨e1, -⟩ := entry_split es q hq
  rw [e1, he]
  simp [grun_succ_vc, instr, stepI, fld]

/-- Bound used for one simulated step without work-tape access. -/
def bnd (es : List (List ℕ)) : ℕ := 20 * fsize es.flatten + 100

/-- Operation selected by a work-tape instruction kind. -/
def opOf (k : ℕ) : Op :=
  if k = 5 then .rd else if k = 6 then .wr false else if k = 7 then .wr true
  else if k = 8 then .lt else .rt

/-- The handler of a work-tape instruction kind `5 ≤ k ≤ 9` enters the work-tape state with
the operation `opOf k`. -/
theorem handler_work (k : ℕ) (h5 : 5 ≤ k) (h9 : k ≤ 9) : handler k = .fd0 (opOf k) := by
  obtain rfl | rfl | rfl | rfl | rfl : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  all_goals rfl

/-- Folding "remember the last element" over the reverse of a word yields its head. -/
theorem foldl_some_reverse (l : Word) :
    l.reverse.foldl (fun _ x => some x) (none : Option Bool) = l.head? := by
  cases l with
  | nil => rfl
  | cons x l => simp [List.foldl_append]

/-- The length of a layout splits additively around one cell `(l, r)`: both words of the cell
plus two separators. -/
theorem layout_len (pre post : List (Word × Word)) (l r : Word) :
    (layout (pre ++ (l, r) :: post)).length =
      (layout pre).length + l.length + r.length + 2 + (layout post).length := by
  simp [layout, blk]; omega

/-- Bound used for one simulated step with work-tape access. -/
def bndW (es : List (List ℕ)) (w : List (Word × Word)) : ℕ :=
  20 * fsize es.flatten + 20 * (layout w).length + 100


section
variable (s : StreamInputs) (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5)
  (Pm : ℕ) (hP : es.length = Pm + 1)

include hes hP

/-- Simulating a jump entry (kind `1`): within `bnd es` steps the simulation reaches the entry
`j1` with the counters and the auxiliary state unchanged. -/
theorem sim_jump (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [1, t, j1, j2, j3]) (hj : j1 < es.length) (t2 : Word × Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) t2 a) (vc .loop (t0At es j1) (ctr 0 Pm) t2 a)
      (bnd es) := by
  have h1 := dispatch s es q hq 1 t j1 j2 j3 he (by omega) (by omega) (ctr 0 Pm) t2 a
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  have h2 := goto_skip s es hes Pm hP 0 (by omega) ((es.take q).flatten ++ [1]) [t] (by simp) j1
    (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld))
    (([false, false] ++ ((es.take q).flatten ++ [1]).flatMap fld).reverse)
    (fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld)))) rfl
    (by simp [List.append_assoc]) (by rw [← e2]; simp [List.flatMap_append, List.append_assoc])
    hj t2 a
  exact (h1.trans h2).mono (by simp [bnd]; omega)

omit hes hP in
/-- The five fields of an entry, with their delimiters, fit into the table: their total size
plus `10` is at most the size of the whole table. -/
theorem field_le (q : ℕ) (hq : q < es.length) (k t j1 j2 j3 : ℕ)
    (he : es[q] = [k, t, j1, j2, j3]) : k + t + j1 + j2 + j3 + 10 ≤ fsize es.flatten := by
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  have := congrArg List.length e2
  simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, fld_length,
    List.append_nil] at this
  simp only [fsize]; omega

/-- After the kind has been read, goto the target in field `n+1` (`n < 3`) of the entry. -/
theorem goto_target (q : ℕ) (hq : q < es.length) (k t j1 j2 j3 : ℕ)
    (he : es[q] = [k, t, j1, j2, j3]) (n : ℕ) (hn : n < 3)
    (hj : [j1, j2, j3][n] < es.length) (t2 : Word × Word) (a : Aux) :
    Rch s (vc (.skR ⟨n, by omega⟩ true)
        (([false, false] ++ ((es.take q).flatten ++ [k]).flatMap fld).reverse,
          fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld))))
        (ctr 0 Pm) t2 a)
      (vc .loop (t0At es [j1, j2, j3][n]) (ctr 0 Pm) t2 a) (13 * fsize es.flatten + 12) := by
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  set R0 := (es.drop (q + 1)).flatten.flatMap fld
  match n, hn, hj with
  | 0, _, hj =>
    exact goto_skip s es hes Pm hP 0 (by omega) ((es.take q).flatten ++ [k]) [t] (by simp) j1
      (fld j2 ++ (fld j3 ++ R0)) _ _ rfl (by simp [List.append_assoc])
      (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj t2 a
  | 1, _, hj =>
    exact goto_skip s es hes Pm hP 1 (by omega) ((es.take q).flatten ++ [k]) [t, j1] (by simp) j2
      (fld j3 ++ R0) _ _ rfl (by simp [List.append_assoc])
      (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj t2 a
  | 2, _, hj =>
    exact goto_skip s es hes Pm hP 2 (by omega) ((es.take q).flatten ++ [k]) [t, j1, j2] (by simp)
      j3 R0 _ _ rfl (by simp [List.append_assoc])
      (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj t2 a

/-- Simulating a program-branch entry (kind `2`): the simulation reaches the entry selected by
the current program bit and advances the program counter. -/
theorem sim_prog (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [2, t, j1, j2, j3]) (hj1 : j1 < es.length) (hj2 : j2 < es.length)
    (hj3 : j3 < es.length) (t2 : Word × Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) t2 a)
      (vc .loop (t0At es (streamBranch (s.program a.pc) j1 j2 j3)) (ctr 0 Pm) t2
        ⟨a.pc + 1, a.ac, a.cc, a.out⟩) (bnd es) := by
  have h1 := dispatch s es q hq 2 t j1 j2 j3 he (by omega) (by omega) (ctr 0 Pm) t2 a
  have hb := field_le es q hq 2 t j1 j2 j3 he
  set X := fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld)))
  set L := ([false, false] ++ ((es.take q).flatten ++ [2]).flatMap fld).reverse
  have h2 : grun instr s 1 (vc (handler 2) (L, X) (ctr 0 Pm) t2 a) =
      vc (brn (s.program a.pc) (.skR 0 true) (.skR 1 true) (.skR 2 true)) (L, X) (ctr 0 Pm) t2
        ⟨a.pc + 1, a.ac, a.cc, a.out⟩ := by
    simp [grun_succ_vc, instr, stepI, handler]
  rcases hx : s.program a.pc with _ | _ | _
  · have h3 := goto_target s es hes Pm hP q hq 2 t j1 j2 j3 he 0 (by omega) hj1 t2
      ⟨a.pc + 1, a.ac, a.cc, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)
  · have h3 := goto_target s es hes Pm hP q hq 2 t j1 j2 j3 he 1 (by omega) hj2 t2
      ⟨a.pc + 1, a.ac, a.cc, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)
  · have h3 := goto_target s es hes Pm hP q hq 2 t j1 j2 j3 he 2 (by omega) hj3 t2
      ⟨a.pc + 1, a.ac, a.cc, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)

/-- Simulating an advice-branch entry (kind `3`): the simulation reaches the entry selected by
the current advice bit and advances the advice counter. -/
theorem sim_adv (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [3, t, j1, j2, j3]) (hj1 : j1 < es.length) (hj2 : j2 < es.length)
    (hj3 : j3 < es.length) (t2 : Word × Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) t2 a)
      (vc .loop (t0At es (streamBranch s.advice[a.ac]? j1 j2 j3)) (ctr 0 Pm) t2
        ⟨a.pc, a.ac + 1, a.cc, a.out⟩) (bnd es) := by
  have h1 := dispatch s es q hq 3 t j1 j2 j3 he (by omega) (by omega) (ctr 0 Pm) t2 a
  have hb := field_le es q hq 3 t j1 j2 j3 he
  set X := fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld)))
  set L := ([false, false] ++ ((es.take q).flatten ++ [3]).flatMap fld).reverse
  have h2 : grun instr s 1 (vc (handler 3) (L, X) (ctr 0 Pm) t2 a) =
      vc (brn s.advice[a.ac]? (.skR 0 true) (.skR 1 true) (.skR 2 true)) (L, X) (ctr 0 Pm) t2
        ⟨a.pc, a.ac + 1, a.cc, a.out⟩ := by
    simp [grun_succ_vc, instr, stepI, handler]
  rcases hx : s.advice[a.ac]? with _ | _ | _
  · have h3 := goto_target s es hes Pm hP q hq 3 t j1 j2 j3 he 0 (by omega) hj1 t2
      ⟨a.pc, a.ac + 1, a.cc, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)
  · have h3 := goto_target s es hes Pm hP q hq 3 t j1 j2 j3 he 1 (by omega) hj2 t2
      ⟨a.pc, a.ac + 1, a.cc, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)
  · have h3 := goto_target s es hes Pm hP q hq 3 t j1 j2 j3 he 2 (by omega) hj3 t2
      ⟨a.pc, a.ac + 1, a.cc, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)

/-- Simulating a coin-flip entry (kind `4`): the simulation reaches the entry selected by the
current coin and advances the coin counter. -/
theorem sim_coin (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [4, t, j1, j2, j3]) (hj1 : j1 < es.length) (hj2 : j2 < es.length)
    (t2 : Word × Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) t2 a)
      (vc .loop (t0At es (if s.coins a.cc then j2 else j1)) (ctr 0 Pm) t2
        ⟨a.pc, a.ac, a.cc + 1, a.out⟩) (bnd es) := by
  have h1 := dispatch s es q hq 4 t j1 j2 j3 he (by omega) (by omega) (ctr 0 Pm) t2 a
  have hb := field_le es q hq 4 t j1 j2 j3 he
  set X := fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld)))
  set L := ([false, false] ++ ((es.take q).flatten ++ [4]).flatMap fld).reverse
  have h2 : grun instr s 1 (vc (handler 4) (L, X) (ctr 0 Pm) t2 a) =
      vc (if s.coins a.cc then .skR 1 true else .skR 0 true) (L, X) (ctr 0 Pm) t2
        ⟨a.pc, a.ac, a.cc + 1, a.out⟩ := by
    simp [grun_succ_vc, instr, stepI, handler]
  cases hx : s.coins a.cc
  · have h3 := goto_target s es hes Pm hP q hq 4 t j1 j2 j3 he 0 (by omega) hj1 t2
      ⟨a.pc, a.ac, a.cc + 1, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)
  · have h3 := goto_target s es hes Pm hP q hq 4 t j1 j2 j3 he 1 (by omega) hj2 t2
      ⟨a.pc, a.ac, a.cc + 1, a.out⟩
    rw [hx] at h2
    exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)

/-- Simulating an output entry (kind `10` or `11`, emitting `b`): the simulation reaches the
entry `j1` with `b` appended to the output. -/
theorem sim_emit (b : Bool) (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [if b then 11 else 10, t, j1, j2, j3]) (hj1 : j1 < es.length)
    (t2 : Word × Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) t2 a)
      (vc .loop (t0At es j1) (ctr 0 Pm) t2 ⟨a.pc, a.ac, a.cc, a.out ++ [b]⟩) (bnd es) := by
  set k := if b then 11 else 10 with hk
  have hk1 : 10 ≤ k ∧ k ≤ 11 := by cases b <;> simp [hk]
  have h1 := dispatch s es q hq k t j1 j2 j3 he (by omega) (by omega) (ctr 0 Pm) t2 a
  have hb := field_le es q hq k t j1 j2 j3 he
  set X := fld t ++ (fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld)))
  set L := ([false, false] ++ ((es.take q).flatten ++ [k]).flatMap fld).reverse
  have h2 : grun instr s 1 (vc (handler k) (L, X) (ctr 0 Pm) t2 a) =
      vc (.skR 0 true) (L, X) (ctr 0 Pm) t2 ⟨a.pc, a.ac, a.cc, a.out ++ [b]⟩ := by
    cases b <;> simp [hk, grun_succ_vc, instr, stepI, handler]
  have h3 := goto_target s es hes Pm hP q hq k t j1 j2 j3 he 0 (by omega) hj1 t2
    ⟨a.pc, a.ac, a.cc, a.out ++ [b]⟩
  exact (h1.trans ((Reach.of_eq 1 h2).trans h3)).mono (by simp [bnd]; omega)

omit hes hP in
/-- For a work-tape entry (kind `5` to `9`) with work-tape cell index `t`, the simulation
dispatches, finds the `t`-th cell of the layout and the head position inside it, and starts the
selected operation there. -/
theorem work_find (q : ℕ) (hq : q < es.length) (k t j1 j2 j3 : ℕ)
    (he : es[q] = [k, t, j1, j2, j3]) (hk5 : 5 ≤ k) (hk9 : k ≤ 9)
    (pre post : List (Word × Word)) (hpre : pre.length = t) (l r : Word) (t1 : Word × Word)
    (a : Aux) :
    Reach1 s (vc .loop (t0At es q) t1 (rest2 (layout (pre ++ (l, r) :: post))) a)
      (vc (opStart (opOf k) l.head?)
        (([false, false] ++ ((es.take q).flatten ++ [k, t]).flatMap fld).reverse,
          fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld))) t1
        (atH (layout pre ++ l.reverse.map Sym.b) (r.map Sym.b ++ Sym.SEP :: layout post)) a)
      (2 * k + 3 + (5 * (layout pre).length + 2 * t + 6) + (5 * l.length + 2)) := by
  have h1 := dispatch s es q hq k t j1 j2 j3 he (by omega) (by omega) t1
    (rest2 (layout (pre ++ (l, r) :: post))) a
  rw [handler_work k hk5 hk9] at h1
  set R := fld j1 ++ (fld j2 ++ (fld j3 ++ (es.drop (q + 1)).flatten.flatMap fld))
  set Lk := ([false, false] ++ ((es.take q).flatten ++ [k]).flatMap fld).reverse
  have e1 : layout (pre ++ (l, r) :: post) = layout pre ++ (blk (l, r) ++ layout post) := by
    simp [layout]
  rw [e1] at h1 ⊢
  have h2 := find_block s (opOf k) pre Lk R (blk (l, r) ++ layout post) t1 a
  rw [hpre] at h2
  set W := r.map Sym.b ++ Sym.SEP :: layout post
  have e2 : at2 (layout pre) (blk (l, r) ++ layout post) =
      ((START ++ cells (layout pre)).reverse, cells (l.reverse.map Sym.b ++ Sym.H :: W)) := by
    simp [at2, blk, W]
  rw [e2] at h2
  have e4 : (fld t).reverse ++ Lk =
      ([false, false] ++ ((es.take q).flatten ++ [k, t]).flatMap fld).reverse := by
    simp [Lk, List.flatMap_append, List.reverse_append]
  rw [e4] at h2
  have h3 := find_head s (opOf k) l.reverse none (START ++ cells (layout pre)).reverse W
    (([false, false] ++ ((es.take q).flatten ++ [k, t]).flatMap fld).reverse, R) t1 a
  rw [foldl_some_reverse] at h3
  have e3 : (true :: ((cells (l.reverse.map Sym.b)).reverse ++
        (START ++ cells (layout pre)).reverse),
      true :: false :: cells W) = atH (layout pre ++ l.reverse.map Sym.b) W := by
    simp [atH, cells_append, List.reverse_append]
  rw [e3] at h3
  exact (h1.trans (h2.trans h3)).mono (by simp only [List.length_reverse]; omega)

/-- Simulating a work-tape read (kind `5`): the simulation continues at `j2` if the scanned bit
is `true` and at `j1` otherwise (also on an empty right word). -/
theorem sim_rd (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [5, t, j1, j2, j3]) (hj1 : j1 < es.length) (hj2 : j2 < es.length)
    (pre post : List (Word × Word)) (hpre : pre.length = t) (l r : Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) (rest2 (layout (pre ++ (l, r) :: post))) a)
      (vc .loop (t0At es (if r.headD false then j2 else j1)) (ctr 0 Pm)
        (rest2 (layout (pre ++ (l, r) :: post))) a) (bndW es (pre ++ (l, r) :: post)) := by
  have h1 := work_find s es q hq 5 t j1 j2 j3 he (by omega) (by omega) pre post hpre l r
    (ctr 0 Pm) a
  have hb := field_le es q hq 5 t j1 j2 j3 he
  have hlen := layout_len pre post l r
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  set R0 := (es.drop (q + 1)).flatten.flatMap fld
  set L5 := ([false, false] ++ ((es.take q).flatten ++ [5, t]).flatMap fld).reverse
  have hop : opStart (opOf 5) l.head? = .rdA := rfl
  rw [hop] at h1
  set A := layout pre ++ l.reverse.map Sym.b
  have hA : A.length = (layout pre).length + l.length := by simp [A]
  have gj1 := goto_eq s es hes Pm hP ((es.take q).flatten ++ [5, t]) j1 (fld j2 ++ (fld j3 ++ R0))
    L5 (fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) rfl rfl
    (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj1
    (rest2 (layout (pre ++ (l, r) :: post))) a
  cases r with
  | nil =>
    have h2 := op_rd_sep s A (layout post) (L5, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : A ++ Sym.H :: Sym.SEP :: layout post = layout (pre ++ (l, []) :: post) := by
      simp [A, layout, blk]
    rw [e] at h2
    simp only [List.map_nil, List.nil_append] at h1
    simp only [List.headD_nil, Bool.false_eq_true, ite_false]
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; omega)
  | cons x r =>
    have h2 := op_rd_bit s A (r.map Sym.b ++ Sym.SEP :: layout post) x
      (L5, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : A ++ Sym.H :: Sym.b x :: (r.map Sym.b ++ Sym.SEP :: layout post) =
        layout (pre ++ (l, x :: r) :: post) := by
      simp [A, layout, blk]
    rw [e] at h2
    simp only [List.map_cons, List.cons_append] at h1
    simp only [List.headD_cons]
    cases x with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h2 ⊢
      exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen; omega)
    | true =>
      simp only [ite_true] at h2 ⊢
      have gj2 := goto_skip s es hes Pm hP 0 (by omega) ((es.take q).flatten ++ [5, t]) [j1]
        (by simp) j2 (fld j3 ++ R0) L5 (fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) rfl
        (by simp [List.append_assoc])
        (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj2
        (rest2 (layout (pre ++ (l, true :: r) :: post))) a
      exact (h1.trans (h2.trans gj2)).mono (by simp only [bndW]; simp at hlen; omega)

/-- Simulating a work-tape write (kind `6` or `7`, writing `b`): the scanned bit is replaced by
`b` and the simulation continues at `j1`. -/
theorem sim_wr (b : Bool) (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [if b then 7 else 6, t, j1, j2, j3]) (hj1 : j1 < es.length)
    (pre post : List (Word × Word)) (hpre : pre.length = t) (l r : Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) (rest2 (layout (pre ++ (l, r) :: post))) a)
      (vc .loop (t0At es j1) (ctr 0 Pm) (rest2 (layout (pre ++ (l, b :: r.drop 1) :: post))) a)
      (bndW es (pre ++ (l, r) :: post)) := by
  set k := if b then 7 else 6 with hk
  have hk1 : 6 ≤ k ∧ k ≤ 7 := by cases b <;> simp [hk]
  have h1 := work_find s es q hq k t j1 j2 j3 he (by omega) (by omega) pre post hpre l r
    (ctr 0 Pm) a
  have hb := field_le es q hq k t j1 j2 j3 he
  have hlen := layout_len pre post l r
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  set R0 := (es.drop (q + 1)).flatten.flatMap fld
  set Lk := ([false, false] ++ ((es.take q).flatten ++ [k, t]).flatMap fld).reverse
  have hop : opStart (opOf k) l.head? = .wA b := by cases b <;> rfl
  rw [hop] at h1
  set A := layout pre ++ l.reverse.map Sym.b
  have hA : A.length = (layout pre).length + l.length := by simp [A]
  have gj1 := goto_eq s es hes Pm hP ((es.take q).flatten ++ [k, t]) j1 (fld j2 ++ (fld j3 ++ R0))
    Lk (fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) rfl rfl
    (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj1
    (rest2 (layout (pre ++ (l, b :: r.drop 1) :: post))) a
  cases r with
  | nil =>
    have h2 := op_wr_sep s A (layout post) b (Lk, fld j1 ++ (fld j2 ++ (fld j3 ++ R0)))
      (ctr 0 Pm) a
    have e : A ++ Sym.H :: Sym.b b :: Sym.SEP :: layout post =
        layout (pre ++ (l, b :: ([] : Word).drop 1) :: post) := by
      simp [A, layout, blk]
    rw [e] at h2
    simp only [List.map_nil, List.nil_append] at h1
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen; omega)
  | cons x r =>
    have h2 := op_wr_bit s A (r.map Sym.b ++ Sym.SEP :: layout post) x b
      (Lk, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : A ++ Sym.H :: Sym.b b :: (r.map Sym.b ++ Sym.SEP :: layout post) =
        layout (pre ++ (l, b :: (x :: r).drop 1) :: post) := by
      simp [A, layout, blk]
    rw [e] at h2
    simp only [List.map_cons, List.cons_append] at h1
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen; omega)

/-- Simulating a work-tape head move to the left (kind `8`): the head bit moves from the left
word to the front of the right word and the simulation continues at `j1`. -/
theorem sim_lt (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [8, t, j1, j2, j3]) (hj1 : j1 < es.length)
    (pre post : List (Word × Word)) (hpre : pre.length = t) (l r : Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) (rest2 (layout (pre ++ (l, r) :: post))) a)
      (vc .loop (t0At es j1) (ctr 0 Pm)
        (rest2 (layout (pre ++ (l.drop 1, l.headD false :: r) :: post))) a)
      (bndW es (pre ++ (l, r) :: post)) := by
  have h1 := work_find s es q hq 8 t j1 j2 j3 he (by omega) (by omega) pre post hpre l r
    (ctr 0 Pm) a
  have hb := field_le es q hq 8 t j1 j2 j3 he
  have hlen := layout_len pre post l r
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  set R0 := (es.drop (q + 1)).flatten.flatMap fld
  set Lk := ([false, false] ++ ((es.take q).flatten ++ [8, t]).flatMap fld).reverse
  set W := r.map Sym.b ++ Sym.SEP :: layout post
  have hW : W.length = r.length + 1 + (layout post).length := by simp [W]; omega
  have gj1 := goto_eq s es hes Pm hP ((es.take q).flatten ++ [8, t]) j1 (fld j2 ++ (fld j3 ++ R0))
    Lk (fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) rfl rfl
    (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj1
    (rest2 (layout (pre ++ (l.drop 1, l.headD false :: r) :: post))) a
  cases l with
  | nil =>
    have hop : opStart (opOf 8) ([] : Word).head? = .lN1 := rfl
    rw [hop] at h1
    have h2 := op_lt_none s (layout pre) W (Lk, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : layout pre ++ Sym.H :: Sym.b false :: W =
        layout (pre ++ (([] : Word).drop 1, ([] : Word).headD false :: r) :: post) := by
      simp [W, layout, blk]
    rw [e] at h2
    simp only [List.reverse_nil, List.map_nil, List.append_nil] at h1
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen ⊢; omega)
  | cons x l =>
    have hop : opStart (opOf 8) (x :: l).head? = .leA x := rfl
    rw [hop] at h1
    have h2 := op_lt_bit s (layout pre ++ l.reverse.map Sym.b) W x
      (Lk, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : layout pre ++ l.reverse.map Sym.b ++ Sym.H :: Sym.b x :: W =
        layout (pre ++ ((x :: l).drop 1, (x :: l).headD false :: r) :: post) := by
      simp [W, layout, blk]
    rw [e] at h2
    have e' : layout pre ++ (x :: l).reverse.map Sym.b =
        layout pre ++ l.reverse.map Sym.b ++ [Sym.b x] := by simp
    rw [e'] at h1
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen ⊢; omega)

/-- Simulating a work-tape head move to the right (kind `9`): the head bit moves from the right
word to the front of the left word and the simulation continues at `j1`. -/
theorem sim_rt (q : ℕ) (hq : q < es.length) (t j1 j2 j3 : ℕ)
    (he : es[q] = [9, t, j1, j2, j3]) (hj1 : j1 < es.length)
    (pre post : List (Word × Word)) (hpre : pre.length = t) (l r : Word) (a : Aux) :
    Reach1 s (vc .loop (t0At es q) (ctr 0 Pm) (rest2 (layout (pre ++ (l, r) :: post))) a)
      (vc .loop (t0At es j1) (ctr 0 Pm)
        (rest2 (layout (pre ++ (r.headD false :: l, r.drop 1) :: post))) a)
      (bndW es (pre ++ (l, r) :: post)) := by
  have h1 := work_find s es q hq 9 t j1 j2 j3 he (by omega) (by omega) pre post hpre l r
    (ctr 0 Pm) a
  have hb := field_le es q hq 9 t j1 j2 j3 he
  have hlen := layout_len pre post l r
  obtain ⟨-, e2⟩ := entry_split es q hq
  rw [he] at e2
  set R0 := (es.drop (q + 1)).flatten.flatMap fld
  set Lk := ([false, false] ++ ((es.take q).flatten ++ [9, t]).flatMap fld).reverse
  have hop : opStart (opOf 9) l.head? = .riA := rfl
  rw [hop] at h1
  set A := layout pre ++ l.reverse.map Sym.b
  have hA : A.length = (layout pre).length + l.length := by simp [A]
  have gj1 := goto_eq s es hes Pm hP ((es.take q).flatten ++ [9, t]) j1 (fld j2 ++ (fld j3 ++ R0))
    Lk (fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) rfl rfl
    (by rw [← e2]; simp [List.flatMap_append, List.append_assoc]) hj1
    (rest2 (layout (pre ++ (r.headD false :: l, r.drop 1) :: post))) a
  cases r with
  | nil =>
    have h2 := op_rt_sep s A (layout post) (Lk, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : A ++ Sym.b false :: Sym.H :: Sym.SEP :: layout post =
        layout (pre ++ (([] : Word).headD false :: l, ([] : Word).drop 1) :: post) := by
      simp [A, layout, blk]
    rw [e] at h2
    simp only [List.map_nil, List.nil_append] at h1
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen; omega)
  | cons x r =>
    have h2 := op_rt_bit s A (r.map Sym.b ++ Sym.SEP :: layout post) x
      (Lk, fld j1 ++ (fld j2 ++ (fld j3 ++ R0))) (ctr 0 Pm) a
    have e : A ++ Sym.b x :: Sym.H :: (r.map Sym.b ++ Sym.SEP :: layout post) =
        layout (pre ++ ((x :: r).headD false :: l, (x :: r).drop 1) :: post) := by
      simp [A, layout, blk]
    rw [e] at h2
    simp only [List.map_cons, List.cons_append] at h1
    exact (h1.trans (h2.trans gj1)).mono (by simp only [bndW]; simp at hlen; omega)

end

end Univ
end HiraharaNanashima
