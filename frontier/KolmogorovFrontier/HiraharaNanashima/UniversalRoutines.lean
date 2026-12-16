/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.UniversalMachine

/-!
# Routine lemmas for the universal machine

Each lemma describes one control phase of `V`: from a configuration with given tape contents,
`V` reaches another configuration within a stated number of steps.
-/

@[expose] public section

namespace HiraharaNanashima
namespace Univ

/-! ## Unary fields on the table tape -/

/-- `n` in unary (`n+1` ones) followed by a terminator. -/
def fld (n : ℕ) : Word := List.replicate (n + 1) true ++ [false]

/-- A run of `m` copies of `x` followed by `x :: L` is `x` followed by the run and `L`. -/
theorem rep_append_cons (m : ℕ) (x : Bool) (L : List Bool) :
    List.replicate m x ++ x :: L = x :: (List.replicate m x ++ L) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- The field of `n` occupies `n + 2` cells. -/
theorem fld_length (n : ℕ) : (fld n).length = n + 2 := by
  simp [fld]

/-- The reversed field of `n` is the terminator followed by `n + 1` ones. -/
theorem reverse_fld (n : ℕ) : (fld n).reverse = false :: List.replicate (n + 1) true := by
  simp [fld]

/-- Walking right over the ones of a field and its terminator. -/
theorem skip_ones (s : StreamInputs) (n : Fin 5) (d : Bool) (m : ℕ) (L R : Word)
    (t1 t2 : Word × Word) (a : Aux) :
    Rch s (vc (.skR n d) (L, List.replicate m true ++ false :: R) t1 t2 a)
      (vc (skNext n d) (false :: (List.replicate m true ++ L), R) t1 t2 a) (2 * m + 2) := by
  induction m generalizing L with
  | zero => exact Reach.of_eq 2 rfl
  | succ m ih =>
    have h := ih (true :: L)
    rw [rep_append_cons] at h
    exact (Reach.steps 2 rfl h).mono (by omega)

/-- Walking right over the field of `k` takes `2k + 4` steps and leaves its reverse behind. -/
theorem skip_fld (s : StreamInputs) (n : Fin 5) (d : Bool) (k : ℕ) (L R : Word)
    (t1 t2 : Word × Word) (a : Aux) :
    Rch s (vc (.skR n d) (L, fld k ++ R) t1 t2 a)
      (vc (skNext n d) ((fld k).reverse ++ L, R) t1 t2 a) (2 * k + 4) := by
  have h := skip_ones s n d (k + 1) L R t1 t2 a
  simp only [fld, List.append_assoc, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_replicate,
    List.cons_append] at h ⊢
  exact h.mono (by omega)

/-- Total size of a list of fields. -/
def fsize (ns : List ℕ) : ℕ := (ns.flatMap fld).length

/-- The total field size of `n :: ns` is `n + 2` plus that of `ns`. -/
theorem fsize_cons (n : ℕ) (ns : List ℕ) : fsize (n :: ns) = n + 2 + fsize ns := by
  simp [fsize, fld_length]

/-- The total field size is additive over concatenation of lists. -/
theorem fsize_append (ns ms : List ℕ) : fsize (ns ++ ms) = fsize ns + fsize ms := by
  simp [fsize]

/-- Skipping `n+1` fields. -/
theorem skip_flds (s : StreamInputs) (d : Bool) :
    ∀ (n : ℕ) (hn : n < 5) (ns : List ℕ), ns.length = n + 1 → ∀ (L R : Word)
      (t1 t2 : Word × Word) (a : Aux),
    Rch s (vc (.skR ⟨n, hn⟩ d) (L, ns.flatMap fld ++ R) t1 t2 a)
      (vc (if d then .g0 else .cd) ((ns.flatMap fld).reverse ++ L, R) t1 t2 a)
      (2 * fsize ns) := by
  intro n
  induction n with
  | zero =>
    intro hn ns hl L R t1 t2 a
    match ns, hl with
    | [k], _ =>
      have h := skip_fld s ⟨0, hn⟩ d k L R t1 t2 a
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine h.mono ?_
      simp [fsize, fld_length]; omega
  | succ n ih =>
    intro hn ns hl L R t1 t2 a
    match ns, hl with
    | k :: ns', hl' =>
      have h1 := skip_fld s ⟨n + 1, hn⟩ d k L (ns'.flatMap fld ++ R) t1 t2 a
      have hsk : skNext ⟨n + 1, hn⟩ d = .skR ⟨n, by omega⟩ d := by
        simp [skNext]
      rw [hsk] at h1
      have h2 := ih (by omega) ns' (by simpa using hl') ((fld k).reverse ++ L) R t1 t2 a
      simp only [List.flatMap_cons, List.append_assoc, List.reverse_append] at h2 ⊢
      refine (h1.trans h2).mono ?_
      simp only [fsize_cons]; omega

/-! ## Kind dispatch -/

/-- Reading `m` ones of a unary kind field advances the kind counter from `i` to `i + m`. -/
theorem kind_chain (s : StreamInputs) :
    ∀ (m i : ℕ) (hi : i + m < 12) (L R : Word) (t1 t2 : Word × Word) (a : Aux),
    Rch s (vc (.kr ⟨i, by omega⟩) (L, List.replicate m true ++ false :: R) t1 t2 a)
      (vc (.kd ⟨i + m, hi⟩) (List.replicate m true ++ L, false :: R) t1 t2 a) (2 * m + 1) := by
  intro m
  induction m with
  | zero => intro i hi L R t1 t2 a; exact Reach.of_eq 1 rfl
  | succ m ih =>
    intro i hi L R t1 t2 a
    have h := ih (i + 1) (by omega) (true :: L) R t1 t2 a
    have h1 : grun instr s 2 (vc (.kr ⟨i, by omega⟩)
        (L, List.replicate (m + 1) true ++ false :: R) t1 t2 a) =
        vc (.kr ⟨i + 1, by omega⟩) (true :: L, List.replicate m true ++ false :: R) t1 t2 a := by
      simp only [grun, gstep, vc, instr, List.replicate_succ, List.cons_append]
      simp [show i + 1 < 12 by omega, mvR]
    rw [rep_append_cons] at h
    have e : (⟨i + 1 + m, by omega⟩ : Fin 12) = ⟨i + (m + 1), hi⟩ := by
      ext; simp; omega
    rw [e] at h
    exact (Reach.steps 2 h1 h).mono (by omega)

/-- From the start of an entry whose kind field is `k`, reach `kd k`. -/
theorem read_kind (s : StreamInputs) (k : ℕ) (hk : k < 12) (L R : Word) (t1 t2 : Word × Word)
    (a : Aux) :
    Rch s (vc .loop (L, fld k ++ R) t1 t2 a)
      (vc (.kd ⟨k, hk⟩) (List.replicate (k + 1) true ++ L, false :: R) t1 t2 a) (2 * k + 2) := by
  have h := kind_chain s k 0 (by omega) (true :: L) R t1 t2 a
  simp only [Nat.zero_add] at h
  rw [rep_append_cons] at h
  have h1 : grun instr s 1 (vc .loop (L, fld k ++ R) t1 t2 a) =
      vc (.kr ⟨0, by omega⟩) (true :: L, List.replicate k true ++ false :: R) t1 t2 a := by
    simp only [fld, List.replicate_succ, List.cons_append, List.append_assoc]
    rfl
  exact (Reach.steps 1 h1 h).mono (by omega)

/-! ## The counter tape -/

/-- Counter with `i` ones (cells `1..i`), head on cell `i`, and `r` blank cells after it. -/
def ctr : ℕ → ℕ → Word × Word
  | 0, r => ([], false :: List.replicate r false)
  | i + 1, r => (List.replicate i true ++ [false], true :: List.replicate r false)

/-- Copy loop: unary digits on tape 0 are added to the counter. -/
theorem copy_loop (s : StreamInputs) :
    ∀ (m i r : ℕ) (L R : Word) (t2 : Word × Word) (a : Aux),
    Rch s (vc .g1 (L, List.replicate m true ++ false :: R) (ctr i (m + r)) t2 a)
      (vc .rwA (List.replicate m true ++ L, false :: R) (ctr (i + m) r) t2 a) (4 * m + 1) := by
  intro m
  induction m with
  | zero =>
    intro i r L R t2 a
    simp only [Nat.zero_add, Nat.add_zero, List.replicate_zero, List.nil_append]
    exact Reach.of_eq 1 rfl
  | succ m ih =>
    intro i r L R t2 a
    have h := ih (i + 1) r (true :: L) R t2 a
    rw [rep_append_cons, show i + 1 + m = i + (m + 1) by omega] at h
    have h1 : grun instr s 4 (vc .g1 (L, List.replicate (m + 1) true ++ false :: R)
        (ctr i (m + 1 + r)) t2 a) =
        vc .g1 (true :: L, List.replicate m true ++ false :: R) (ctr (i + 1) (m + r)) t2 a := by
      rw [show m + 1 + r = (m + r) + 1 by omega]
      cases i <;> rfl
    exact (Reach.steps 4 h1 h).mono (by omega)

/-- Count-down step on the counter: erase the last one and move left. -/
theorem ctr_down (i r : ℕ) :
    mvL (wrT false (ctr (i + 1) r)) = ctr i (r + 1) := by
  cases i <;> rfl

/-! ## Rewinding the table tape -/

/-- Rewinding the table tape across `m` ones of a field, moving them to the right of the head. -/
theorem rw_ones (s : StreamInputs) :
    ∀ (m : ℕ) (x : Bool) (Y Z : Word) (t1 t2 : Word × Word) (a : Aux),
    Rch s (vc .rwA (List.replicate m true ++ x :: Y, true :: Z) t1 t2 a)
      (vc .rwA (Y, x :: (List.replicate (m + 1) true ++ Z)) t1 t2 a) (2 * m + 2) := by
  intro m
  induction m with
  | zero => intro x Y Z t1 t2 a; exact Reach.of_eq 2 rfl
  | succ m ih =>
    intro x Y Z t1 t2 a
    have h := ih x Y (true :: Z) t1 t2 a
    rw [rep_append_cons] at h
    exact (Reach.steps 2 rfl h).mono (by omega)

/-- Rewinding the table tape across one whole field of `n`, restoring it to the right. -/
theorem rw_field (s : StreamInputs) (n : ℕ) (x : Bool) (Y R : Word) (t1 t2 : Word × Word)
    (a : Aux) :
    Rch s (vc .rwA (List.replicate (n + 1) true ++ x :: Y, false :: R) t1 t2 a)
      (vc .rwA (Y, x :: (fld n ++ R)) t1 t2 a) (2 * n + 4) := by
  cases n with
  | zero => exact Reach.of_eq 4 rfl
  | succ n =>
    have h := rw_ones s n x Y (true :: false :: R) t1 t2 a
    rw [rep_append_cons] at h
    have e : fld (n + 1) ++ R = true :: (List.replicate (n + 1) true ++ false :: R) := by
      simp [fld, List.replicate_succ]
    rw [e]
    exact (Reach.steps 4 rfl h).mono (by omega)

/-- Rewinding the table tape across the fields `ns` and a field `n` to the start of the tape. -/
theorem rewind (s : StreamInputs) (ns : List ℕ) :
    ∀ (n : ℕ) (R : Word) (t1 t2 : Word × Word) (a : Aux),
    Rch s (vc .rwA (List.replicate (n + 1) true ++ ([false, false] ++ ns.flatMap fld).reverse,
        false :: R) t1 t2 a)
      (vc .cd0 ([], [false, false] ++ ns.flatMap fld ++ fld n ++ R) t1 t2 a)
      (2 * fsize ns + 2 * n + 7) := by
  induction ns using List.reverseRecOn with
  | nil =>
    intro n R t1 t2 a
    have h := rw_field s n false [false] R t1 t2 a
    have h2 : Rch s (vc .rwA ([false], false :: (fld n ++ R)) t1 t2 a)
        (vc .cd0 ([], [false, false] ++ fld n ++ R) t1 t2 a) 3 := Reach.of_eq 3 rfl
    simp only [List.flatMap_nil, List.append_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append] at h ⊢
    exact (h.trans h2).mono (by simp [fsize])
  | append_singleton ns m ih =>
    intro n R t1 t2 a
    have h := rw_field s n false
      (List.replicate (m + 1) true ++ ([false, false] ++ ns.flatMap fld).reverse) R t1 t2 a
    have h2 := ih m (fld n ++ R) t1 t2 a
    have e : ([false, false] ++ (ns ++ [m]).flatMap fld).reverse =
        false :: (List.replicate (m + 1) true ++ ([false, false] ++ ns.flatMap fld).reverse) := by
      simp [List.flatMap_append, fld, List.reverse_append]
    rw [e]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] at h2 ⊢
    refine (h.trans h2).mono ?_
    have : fsize (ns ++ [m]) = fsize ns + (m + 2) := by
      rw [fsize_append, fsize_cons]; simp [fsize]
    omega

/-! ## Table positions and counting down -/

/-- The table tape with its head at the start of entry `q`. -/
def t0At (es : List (List ℕ)) (q : ℕ) : Word × Word :=
  (([false, false] ++ (es.take q).flatten.flatMap fld).reverse,
    (es.drop q).flatten.flatMap fld)

/-- At entry `0` the table tape is the two start blanks and the whole table. -/
theorem t0At_zero (es : List (List ℕ)) :
    t0At es 0 = ([false, false], es.flatten.flatMap fld) := by
  simp [t0At]

/-- Moving the head from entry `i` to entry `i + 1` passes exactly the fields of entry `i`. -/
theorem t0At_split (es : List (List ℕ)) (i : ℕ) (hi : i < es.length) :
    t0At es i = ((t0At es i).1, es[i].flatMap fld ++ (t0At es (i + 1)).2) ∧
    (t0At es (i + 1)).1 = (es[i].flatMap fld).reverse ++ (t0At es i).1 := by
  constructor
  · simp only [t0At]
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.flatten_cons, List.flatMap_append]
  · simp only [t0At]
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.flatMap_append, List.reverse_append, List.append_assoc]

/-- Counting down a counter of `m` ones moves the table head forward by `m` entries. -/
theorem countdown (s : StreamInputs) (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5) :
    ∀ (m i r : ℕ), i + m ≤ es.length → ∀ (t2 : Word × Word) (a : Aux),
    Rch s (vc .cd (t0At es i) (ctr m r) t2 a)
      (vc .loop (t0At es (i + m)) (ctr 0 (m + r)) t2 a)
      (3 * m + 2 * fsize (es.drop i).flatten + 1) := by
  intro m
  induction m with
  | zero =>
    intro i r hi t2 a
    simp only [Nat.add_zero, Nat.zero_add]
    exact (Reach.of_eq 1 rfl).mono (by omega)
  | succ m ih =>
    intro i r hi t2 a
    have hi' : i < es.length := by omega
    obtain ⟨e1, e2⟩ := t0At_split es i hi'
    have h1 : grun instr s 3 (vc .cd (t0At es i) (ctr (m + 1) r) t2 a) =
        vc (.skR 4 false) (t0At es i) (ctr m (r + 1)) t2 a := by
      cases m <;> rfl
    have h2 := skip_flds s false 4 (by omega) es[i] (hes _ (List.getElem_mem hi'))
      (t0At es i).1 (t0At es (i + 1)).2 (ctr m (r + 1)) t2 a
    rw [← e1, ← e2] at h2
    have h3 := ih (i + 1) (r + 1) (by omega) t2 a
    rw [show i + 1 + m = i + (m + 1) by omega, show m + (r + 1) = m + 1 + r by omega] at h3
    refine (Reach.steps 3 h1 (h2.trans h3)).mono ?_
    rw [List.drop_eq_getElem_cons hi']
    simp only [List.flatten_cons, fsize_append]
    omega

/-! ## Goto -/

/-- A jump to entry `j`: the table head is repositioned at the start of entry `j`. -/
theorem goto (s : StreamInputs) (es : List (List ℕ)) (hes : ∀ e ∈ es, e.length = 5)
    (Pm : ℕ) (hP : es.length = Pm + 1) (ns : List ℕ) (j : ℕ) (R : Word)
    (htbl : ns.flatMap fld ++ fld j ++ R = es.flatten.flatMap fld) (hj : j < es.length)
    (t2 : Word × Word) (a : Aux) :
    Rch s (vc .g0 (([false, false] ++ ns.flatMap fld).reverse, fld j ++ R) (ctr 0 Pm) t2 a)
      (vc .loop (t0At es j) (ctr 0 Pm) t2 a) (11 * fsize es.flatten + 12) := by
  have hlen : fsize ns + (j + 2) ≤ fsize es.flatten := by
    have := congrArg List.length htbl
    simp only [List.length_append, fld_length] at this
    simp only [fsize]; omega
  have h0 : grun instr s 1 (vc .g0 (([false, false] ++ ns.flatMap fld).reverse, fld j ++ R)
      (ctr 0 Pm) t2 a) =
      vc .g1 (true :: ([false, false] ++ ns.flatMap fld).reverse,
        List.replicate j true ++ false :: R) (ctr 0 (j + (Pm - j))) t2 a := by
    rw [show j + (Pm - j) = Pm by omega]
    simp only [fld, List.replicate_succ, List.cons_append, List.append_assoc]
    rfl
  have h1 := copy_loop s j 0 (Pm - j) (true :: ([false, false] ++ ns.flatMap fld).reverse) R t2 a
  rw [rep_append_cons, Nat.zero_add] at h1
  have h2 := rewind s ns j R (ctr j (Pm - j)) t2 a
  rw [List.replicate_succ] at h2
  have h3 : Rch s (vc .cd0 ([], [false, false] ++ ns.flatMap fld ++ fld j ++ R)
      (ctr j (Pm - j)) t2 a) (vc .cd (t0At es 0) (ctr j (Pm - j)) t2 a) 2 := by
    rw [t0At_zero, List.append_assoc, List.append_assoc, ← List.append_assoc _ (fld j), htbl]
    exact Reach.of_eq 2 rfl
  have h4 := countdown s es hes j 0 (Pm - j) (by omega) t2 a
  rw [Nat.zero_add, show j + (Pm - j) = Pm by omega, List.drop_zero] at h4
  refine (Reach.steps 1 h0 (h1.trans (h2.trans (h3.trans h4)))).mono ?_
  omega

/-! ## The layout tape -/

/-- The three blank cells that open the layout tape. -/
def START : Word := [false, false, false]

/-- The tape cells encoding a list of symbols. -/
def cells (ss : List Sym) : Word := ss.flatMap Sym.code

/-- Symbols of one simulated tape. -/
def blk (z : Word × Word) : List Sym :=
  z.1.reverse.map Sym.b ++ Sym.H :: (z.2.map Sym.b ++ [Sym.SEP])

/-- The symbols of the layout tape: the blocks of all simulated tapes in order. -/
def layout (w : List (Word × Word)) : List Sym := w.flatMap blk

/-- Layout tape, head at the start of the first symbol of `B`. -/
def at2 (A B : List Sym) : Word × Word := ((START ++ cells A).reverse, cells B)

/-- Layout tape at rest. -/
def rest2 (A : List Sym) : Word × Word := ([], START ++ cells A)

/-- The empty list of symbols occupies no cells. -/
@[simp] theorem cells_nil : cells [] = [] := rfl

/-- A symbol is encoded by a leading one and its two code cells. -/
theorem cells_cons (σ : Sym) (B : List Sym) :
    cells (σ :: B) = true :: σ.c2 :: σ.c3 :: cells B := rfl

/-- The cells of a concatenation of symbol lists are the concatenated cells. -/
theorem cells_append (A B : List Sym) : cells (A ++ B) = cells A ++ cells B := by
  simp [cells]

/-- A list of `n` symbols occupies `3n` cells. -/
theorem cells_length (A : List Sym) : (cells A).length = 3 * A.length := by
  induction A with
  | nil => rfl
  | cons σ A ih => simp [cells_cons, ih]; omega

/-- Moving the head of the layout tape over the last symbol `τ` of the left part. -/
theorem at2_snoc (A : List Sym) (τ : Sym) (B : List Sym) :
    at2 (A ++ [τ]) B = (τ.c3 :: τ.c2 :: true :: (START ++ cells A).reverse, cells B) := by
  simp [at2, cells_append, cells_cons, List.reverse_append]

/-- Returning leftwards over the layout tape to its rest position takes `4|A| + 5` steps. -/
theorem ret_loop (s : StreamInputs) (c : Bool) (A : List Sym) :
    ∀ (σ : Sym) (B : List Sym) (t0 t1 : Word × Word) (a : Aux),
    Rch s (vc (.ret c) t0 t1 (at2 A (σ :: B)) a)
      (vc (if c then .skR 0 true else .g0) t0 t1 (rest2 (A ++ σ :: B)) a)
      (4 * A.length + 5) := by
  induction A using List.reverseRecOn with
  | nil => intro σ B t0 t1 a; exact Reach.of_eq 5 rfl
  | append_singleton A τ ih =>
    intro σ B t0 t1 a
    have h := ih τ (σ :: B) t0 t1 a
    rw [at2_snoc]
    rw [show A ++ [τ] ++ σ :: B = A ++ τ :: σ :: B by simp]
    exact (Reach.steps 4 rfl h).mono (by simp; omega)

/-- Shifting the symbols of `B` one place right to insert `c`, then returning to rest. -/
theorem shift_ret (s : StreamInputs) (B : List Sym) :
    ∀ (A : List Sym) (c : Sym) (t0 t1 : Word × Word) (a : Aux),
    Rch s (vc (.sh c) t0 t1 (at2 A B) a) (vc .g0 t0 t1 (rest2 (A ++ c :: B)) a)
      (14 * B.length + 4 * A.length + 13) := by
  induction B with
  | nil =>
    intro A c t0 t1 a
    have h := ret_loop s false A c [] t0 t1 a
    exact (Reach.steps 8 rfl h).mono (by omega)
  | cons τ B ih =>
    intro A c t0 t1 a
    have h := ih (A ++ [c]) τ t0 t1 a
    rw [at2_snoc, show A ++ [c] ++ τ :: B = A ++ c :: τ :: B by simp] at h
    have h1 : grun instr s 10 (vc (.sh c) t0 t1 (at2 A (τ :: B)) a) =
        vc (.sh τ) t0 t1 (c.c3 :: c.c2 :: true :: (START ++ cells A).reverse, cells B) a := by
      simp only [at2, cells_cons]
      rcases τ with x | _ | _
      · cases x <;> vsim
      · vsim
      · vsim
    refine (Reach.steps 10 h1 h).mono ?_
    simp; omega

/-- Walking right over symbols other than `SEP`. -/
theorem skip_syms (s : StreamInputs) (o : Op) :
    ∀ (u : List Sym), Sym.SEP ∉ u → ∀ (Y W : Word) (t0 t1 : Word × Word) (a : Aux),
    Rch s (vc (.sb0 o) t0 t1 (Y, cells u ++ W) a)
      (vc (.sb0 o) t0 t1 ((cells u).reverse ++ Y, W) a) (5 * u.length) := by
  intro u
  induction u with
  | nil => intro _ Y W t0 t1 a; exact Reach.refl _ _
  | cons σ u ih =>
    intro hu Y W t0 t1 a
    have hσ : σ ≠ Sym.SEP := fun h => hu (h ▸ List.mem_cons_self)
    have hu' : Sym.SEP ∉ u := fun h => hu (List.mem_cons_of_mem _ h)
    have h := ih hu' (σ.c3 :: σ.c2 :: true :: Y) W t0 t1 a
    have e : (cells (σ :: u)).reverse ++ Y = (cells u).reverse ++ σ.c3 :: σ.c2 :: true :: Y := by
      simp [cells_cons]
    rw [e, cells_cons]
    rcases σ with x | _ | _
    · exact (Reach.steps 4 rfl h).mono (by simp; omega)
    · exact (Reach.steps 5 rfl h).mono (by simp; omega)
    · exact absurd rfl hσ

/-- A block is its content up to the head marker and the cells after it, then `SEP`. -/
theorem blk_split (z : Word × Word) :
    blk z = (z.1.reverse.map Sym.b ++ Sym.H :: z.2.map Sym.b) ++ [Sym.SEP] := by
  simp [blk]

/-- The content of a block before its terminating `SEP` contains no `SEP`. -/
theorem sep_not_mem (z : Word × Word) :
    Sym.SEP ∉ z.1.reverse.map Sym.b ++ Sym.H :: z.2.map Sym.b := by
  simp

/-- A block has two symbols (head marker and `SEP`) more than the cells of its tape. -/
theorem blk_length (z : Word × Word) : (blk z).length = z.1.length + z.2.length + 2 := by
  simp [blk]; omega

/-- Walking right over a whole block takes `5` steps per symbol. -/
theorem skip_block (s : StreamInputs) (o : Op) (z : Word × Word) (Y W : Word)
    (t0 t1 : Word × Word) (a : Aux) :
    Rch s (vc (.sb0 o) t0 t1 (Y, cells (blk z) ++ W) a)
      (vc (.fl o) t0 t1 ((cells (blk z)).reverse ++ Y, W) a) (5 * (blk z).length) := by
  have hb := blk_split z
  set u := z.1.reverse.map Sym.b ++ Sym.H :: z.2.map Sym.b with hu
  have h := skip_syms s o u (sep_not_mem z) Y (true :: true :: true :: W) t0 t1 a
  have h2 : Rch s (vc (.sb0 o) t0 t1 ((cells u).reverse ++ Y, true :: true :: true :: W) a)
      (vc (.fl o) t0 t1 (true :: true :: true :: ((cells u).reverse ++ Y), W) a) 5 :=
    Reach.of_eq 5 rfl
  have e1 : cells (blk z) ++ W = cells u ++ (true :: true :: true :: W) := by
    rw [hb, cells_append, List.append_assoc]; rfl
  have e2 : (cells (blk z)).reverse ++ Y = true :: true :: true :: ((cells u).reverse ++ Y) := by
    rw [hb, cells_append]; simp [cells_cons]
  rw [e1, e2]
  refine (h.trans h2).mono ?_
  rw [hb]; simp; omega

/-- Walking over `|pre|` blocks of the layout tape while counting them off in unary. -/
theorem find_blocks (s : StreamInputs) (o : Op) :
    ∀ (pre : List (Word × Word)) (L R Y W : Word) (t1 : Word × Word) (a : Aux),
    Rch s (vc (.fl o) (L, List.replicate pre.length true ++ false :: R) t1
        (Y, cells (layout pre) ++ W) a)
      (vc (.fh o none) (false :: (List.replicate pre.length true ++ L), R) t1
        ((cells (layout pre)).reverse ++ Y, W) a)
      (5 * (layout pre).length + 2 * pre.length + 2) := by
  intro pre
  induction pre with
  | nil => intro L R Y W t1 a; exact Reach.of_eq 2 rfl
  | cons z pre ih =>
    intro L R Y W t1 a
    have h1 := skip_block s o z Y (cells (layout pre) ++ W)
      (true :: L, List.replicate pre.length true ++ false :: R) t1 a
    have h2 := ih (true :: L) R ((cells (blk z)).reverse ++ Y) W t1 a
    rw [rep_append_cons] at h2
    have e1 : cells (layout (z :: pre)) ++ W = cells (blk z) ++ (cells (layout pre) ++ W) := by
      simp [layout, cells_append]
    have e2 : (cells (layout (z :: pre))).reverse ++ Y =
        (cells (layout pre)).reverse ++ ((cells (blk z)).reverse ++ Y) := by
      simp [layout, cells_append]
    rw [e1, e2]
    refine (Reach.steps 2 rfl (h1.trans h2)).mono ?_
    simp [layout]; omega

/-- Finding block `t` from the rest position. -/
theorem find_block (s : StreamInputs) (o : Op) (pre : List (Word × Word)) (L R : Word)
    (rest : List Sym) (t1 : Word × Word) (a : Aux) :
    Rch s (vc (.fd0 o) (L, fld pre.length ++ R) t1 (rest2 (layout pre ++ rest)) a)
      (vc (.fh o none) ((fld pre.length).reverse ++ L, R) t1 (at2 (layout pre) rest) a)
      (5 * (layout pre).length + 2 * pre.length + 6) := by
  have h := find_blocks s o pre (true :: L) R START.reverse (cells rest) t1 a
  rw [rep_append_cons] at h
  have h0 : grun instr s 4 (vc (.fd0 o) (L, fld pre.length ++ R) t1
      (rest2 (layout pre ++ rest)) a) =
      vc (.fl o) (true :: L, List.replicate pre.length true ++ false :: R) t1
        (START.reverse, cells (layout pre) ++ cells rest) a := by
    simp only [fld, rest2, cells_append, List.replicate_succ, List.cons_append,
      List.append_assoc]
    rfl
  have e : (fld pre.length).reverse ++ L
      = false :: true :: (List.replicate pre.length true ++ L) := by
    simp [fld, List.replicate_succ, rep_append_cons]
  rw [e]
  have e2 : at2 (layout pre) rest
      = ((cells (layout pre)).reverse ++ START.reverse, cells rest) := by
    simp [at2]
  rw [e2]
  exact (Reach.steps 4 h0 h).mono (by omega)

/-- Walking to the head marker inside a block, remembering the last bit seen. -/
theorem find_head (s : StreamInputs) (o : Op) :
    ∀ (u : Word) (p : Option Bool) (Y : Word) (W : List Sym) (t0 t1 : Word × Word) (a : Aux),
    Rch s (vc (.fh o p) t0 t1 (Y, cells (u.map Sym.b ++ Sym.H :: W)) a)
      (vc (opStart o (u.foldl (fun _ x => some x) p)) t0 t1
        (true :: ((cells (u.map Sym.b)).reverse ++ Y), true :: false :: cells W) a)
      (5 * u.length + 2) := by
  intro u
  induction u with
  | nil => intro p Y W t0 t1 a; exact Reach.of_eq 2 rfl
  | cons x u ih =>
    intro p Y W t0 t1 a
    have h := ih (some x) (x :: false :: true :: Y) W t0 t1 a
    have e : (cells ((x :: u).map Sym.b)).reverse ++ Y =
        (cells (u.map Sym.b)).reverse ++ x :: false :: true :: Y := by
      simp [cells_cons, Sym.c2, Sym.c3]
    rw [e]
    simp only [List.foldl_cons]
    have h1 : grun instr s 5
          (vc (.fh o p) t0 t1 (Y, cells ((x :: u).map Sym.b ++ Sym.H :: W)) a)
        = vc (.fh o (some x)) t0 t1
          (x :: false :: true :: Y, cells (u.map Sym.b ++ Sym.H :: W)) a := by
      simp only [List.map_cons, List.cons_append, cells_cons, Sym.c2, Sym.c3]
      cases x <;> rfl
    exact (Reach.steps 5 h1 h).mono (by simp; omega)

/-! ## The work-tape operations, from the head marker -/

/-- Layout tape with the head on the second cell of the head marker between `A` and `W`. -/
def atH (A W : List Sym) : Word × Word :=
  (true :: (START ++ cells A).reverse, true :: false :: cells W)

/-- Moving the head of the layout tape over the last two symbols `τ, υ` of the left part. -/
theorem at2_snoc2 (A : List Sym) (τ υ : Sym) (B : List Sym) :
    at2 (A ++ [τ, υ]) B =
      (υ.c3 :: υ.c2 :: true :: τ.c3 :: τ.c2 :: true :: (START ++ cells A).reverse, cells B) := by
  simp [at2, cells_append, cells_cons, List.reverse_append]

/-- Moving the head marker position over the last symbol `τ` of the left part. -/
theorem atH_snoc (A : List Sym) (τ : Sym) (W : List Sym) :
    atH (A ++ [τ]) W =
      (true :: τ.c3 :: τ.c2 :: true :: (START ++ cells A).reverse, true :: false :: cells W) := by
  simp [atH, cells_append, cells_cons, List.reverse_append]

/-- Reading a bit `x` at the head marker returns to rest and branches on `x`. -/
theorem op_rd_bit (s : StreamInputs) (A W : List Sym) (x : Bool) (t0 t1 : Word × Word)
    (a : Aux) :
    Rch s (vc .rdA t0 t1 (atH A (Sym.b x :: W)) a)
      (vc (if x then .skR 0 true else .g0) t0 t1 (rest2 (A ++ Sym.H :: Sym.b x :: W)) a)
      (4 * A.length + 17) := by
  have h := ret_loop s x (A ++ [Sym.H]) (Sym.b x) W t0 t1 a
  rw [show A ++ [Sym.H] ++ Sym.b x :: W = A ++ Sym.H :: Sym.b x :: W by simp] at h
  have h1 : grun instr s 8 (vc .rdA t0 t1 (atH A (Sym.b x :: W)) a) =
      vc (.ret x) t0 t1 (at2 (A ++ [Sym.H]) (Sym.b x :: W)) a := by
    rw [at2_snoc]; simp only [atH, cells_cons]; cases x <;> vsim
  exact (Reach.steps 8 h1 h).mono (by simp; omega)

/-- Reading at a block end (`SEP`) is read as a `false` bit and returns to rest. -/
theorem op_rd_sep (s : StreamInputs) (A W : List Sym) (t0 t1 : Word × Word) (a : Aux) :
    Rch s (vc .rdA t0 t1 (atH A (Sym.SEP :: W)) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.H :: Sym.SEP :: W)) a) (4 * A.length + 14) := by
  have h := ret_loop s false (A ++ [Sym.H]) Sym.SEP W t0 t1 a
  rw [show A ++ [Sym.H] ++ Sym.SEP :: W = A ++ Sym.H :: Sym.SEP :: W by simp] at h
  have h1 : grun instr s 5 (vc .rdA t0 t1 (atH A (Sym.SEP :: W)) a) =
      vc (.ret false) t0 t1 (at2 (A ++ [Sym.H]) (Sym.SEP :: W)) a := by
    rw [at2_snoc]; simp only [atH, cells_cons]; vsim
  exact (Reach.steps 5 h1 h).mono (by simp; omega)

/-- Writing the bit `b` over a bit cell next to the head marker, then returning to rest. -/
theorem op_wr_bit (s : StreamInputs) (A W : List Sym) (x b : Bool) (t0 t1 : Word × Word)
    (a : Aux) :
    Rch s (vc (.wA b) t0 t1 (atH A (Sym.b x :: W)) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.H :: Sym.b b :: W)) a) (4 * A.length + 17) := by
  have h := ret_loop s false (A ++ [Sym.H]) (Sym.b b) W t0 t1 a
  rw [show A ++ [Sym.H] ++ Sym.b b :: W = A ++ Sym.H :: Sym.b b :: W by simp] at h
  have h1 : grun instr s 8 (vc (.wA b) t0 t1 (atH A (Sym.b x :: W)) a) =
      vc (.ret false) t0 t1 (at2 (A ++ [Sym.H]) (Sym.b b :: W)) a := by
    rw [at2_snoc]; simp only [atH, cells_cons]; vsim
  exact (Reach.steps 8 h1 h).mono (by simp; omega)

/-- Writing the bit `b` at a block end: it is inserted before `SEP` by shifting the rest. -/
theorem op_wr_sep (s : StreamInputs) (A W : List Sym) (b : Bool) (t0 t1 : Word × Word)
    (a : Aux) :
    Rch s (vc (.wA b) t0 t1 (atH A (Sym.SEP :: W)) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.H :: Sym.b b :: Sym.SEP :: W)) a)
      (14 * W.length + 4 * A.length + 29) := by
  have h := shift_ret s W (A ++ [Sym.H, Sym.b b]) Sym.SEP t0 t1 a
  rw [show A ++ [Sym.H, Sym.b b] ++ Sym.SEP :: W = A ++ Sym.H :: Sym.b b :: Sym.SEP :: W by
    simp] at h
  have h1 : grun instr s 8 (vc (.wA b) t0 t1 (atH A (Sym.SEP :: W)) a) =
      vc (.sh .SEP) t0 t1 (at2 (A ++ [Sym.H, Sym.b b]) W) a := by
    rw [at2_snoc2]; simp only [atH, cells_cons]; vsim
  exact (Reach.steps 8 h1 h).mono (by simp; omega)

/-- Moving the head marker one cell right over a bit cell. -/
theorem op_rt_bit (s : StreamInputs) (A W : List Sym) (x : Bool) (t0 t1 : Word × Word)
    (a : Aux) :
    Rch s (vc .riA t0 t1 (atH A (Sym.b x :: W)) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.b x :: Sym.H :: W)) a) (4 * A.length + 20) := by
  have h := ret_loop s false A (Sym.b x) (Sym.H :: W) t0 t1 a
  have h1 : grun instr s 15 (vc .riA t0 t1 (atH A (Sym.b x :: W)) a) =
      vc (.ret false) t0 t1 (at2 A (Sym.b x :: Sym.H :: W)) a := by
    simp only [at2, atH, cells_cons]; cases x <;> vsim
  exact (Reach.steps 15 h1 h).mono (by omega)

/-- Moving the head marker right at a block end: a blank `false` cell is appended first. -/
theorem op_rt_sep (s : StreamInputs) (A W : List Sym) (t0 t1 : Word × Word) (a : Aux) :
    Rch s (vc .riA t0 t1 (atH A (Sym.SEP :: W)) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.b false :: Sym.H :: Sym.SEP :: W)) a)
      (14 * W.length + 4 * A.length + 41) := by
  have h := shift_ret s (Sym.SEP :: W) (A ++ [Sym.b false]) Sym.H t0 t1 a
  rw [show A ++ [Sym.b false] ++ Sym.H :: Sym.SEP :: W =
    A ++ Sym.b false :: Sym.H :: Sym.SEP :: W by simp] at h
  have h1 : grun instr s 10 (vc .riA t0 t1 (atH A (Sym.SEP :: W)) a) =
      vc (.sh .H) t0 t1 (at2 (A ++ [Sym.b false]) (Sym.SEP :: W)) a := by
    rw [at2_snoc]; simp only [atH, cells_cons]; vsim
  exact (Reach.steps 10 h1 h).mono (by simp; omega)

/-- Moving the head marker one cell left over the bit `x`. -/
theorem op_lt_bit (s : StreamInputs) (A W : List Sym) (x : Bool) (t0 t1 : Word × Word)
    (a : Aux) :
    Rch s (vc (.leA x) t0 t1 (atH (A ++ [Sym.b x]) W) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.H :: Sym.b x :: W)) a) (4 * A.length + 15) := by
  have h := ret_loop s false A Sym.H (Sym.b x :: W) t0 t1 a
  have h1 : grun instr s 10 (vc (.leA x) t0 t1 (atH (A ++ [Sym.b x]) W) a) =
      vc (.ret false) t0 t1 (at2 A (Sym.H :: Sym.b x :: W)) a := by
    rw [atH_snoc]; simp only [at2, cells_cons]; cases x <;> vsim
  exact (Reach.steps 10 h1 h).mono (by omega)

/-- Moving the head marker left at the left end: a blank `false` cell is inserted to its right. -/
theorem op_lt_none (s : StreamInputs) (A W : List Sym) (t0 t1 : Word × Word) (a : Aux) :
    Rch s (vc .lN1 t0 t1 (atH A W) a)
      (vc .g0 t0 t1 (rest2 (A ++ Sym.H :: Sym.b false :: W)) a)
      (14 * W.length + 4 * A.length + 19) := by
  have h := shift_ret s W (A ++ [Sym.H]) (Sym.b false) t0 t1 a
  rw [show A ++ [Sym.H] ++ Sym.b false :: W = A ++ Sym.H :: Sym.b false :: W by simp] at h
  have h1 : grun instr s 2 (vc .lN1 t0 t1 (atH A W) a) =
      vc (.sh (.b false)) t0 t1 (at2 (A ++ [Sym.H]) W) a := by
    rw [at2_snoc]; simp only [atH]; vsim
  exact (Reach.steps 2 h1 h).mono (by simp; omega)

/-! ## Initialization: reading the header -/

/-- The program stream reads `w` starting at cursor `pc`. -/
def ProgAt (s : StreamInputs) (pc : ℕ) (w : Word) : Prop :=
  ∀ j (h : j < w.length), s.program (pc + j) = some w[j]

/-- If the stream reads `x :: w` at `pc`, then it holds `x` at `pc`. -/
theorem ProgAt.head {s : StreamInputs} {pc : ℕ} {x : Bool} {w : Word}
    (h : ProgAt s pc (x :: w)) : s.program pc = some x :=
  h 0 (by simp)

/-- If the stream reads `x :: w` at `pc`, then it reads `w` at `pc + 1`. -/
theorem ProgAt.tail {s : StreamInputs} {pc : ℕ} {x : Bool} {w : Word}
    (h : ProgAt s pc (x :: w)) : ProgAt s (pc + 1) w := by
  intro j hj
  rw [show pc + 1 + j = pc + (j + 1) by omega]
  exact h (j + 1) (by simp; omega)

/-- If the stream reads `w₁ ++ w₂` at `pc`, then it reads `w₁` at `pc`. -/
theorem ProgAt.left {s : StreamInputs} {pc : ℕ} {w₁ w₂ : Word}
    (h : ProgAt s pc (w₁ ++ w₂)) : ProgAt s pc w₁ := by
  intro j hj
  have := h j (by simp; omega)
  rwa [List.getElem_append_left hj] at this

/-- If the stream reads `w₁ ++ w₂` at `pc`, then it reads `w₂` at `pc + |w₁|`. -/
theorem ProgAt.right {s : StreamInputs} {pc : ℕ} {w₁ w₂ : Word}
    (h : ProgAt s pc (w₁ ++ w₂)) : ProgAt s (pc + w₁.length) w₂ := by
  intro j hj
  have := h (w₁.length + j) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

/-- Header commands that build a tape `([], w)` by prepending its cells right to left. -/
def cmds (w : Word) : Word := w.reverse.flatMap fun x => [true, x]

/-- The header commands for `w` have length `2 |w|`. -/
theorem cmds_length (w : Word) : (cmds w).length = 2 * w.length := by
  simp [cmds]; omega

/-- Executing prepend commands for `u` on tape 0 builds `u.reverse` in front of `R`. -/
theorem prepend0 (s : StreamInputs) (m : Bool) :
    ∀ (u : Word) (pc : ℕ) (R : Word) (t1 t2 : Word × Word) (ac cc : ℕ) (out : Word),
    ProgAt s pc (u.flatMap fun x => [true, x]) →
    Rch s (vc (.iA m 0) ([], R) t1 t2 ⟨pc, ac, cc, out⟩)
      (vc (.iA m 0) ([], u.reverse ++ R) t1 t2 ⟨pc + 2 * u.length, ac, cc, out⟩)
      (4 * u.length) := by
  intro u
  induction u with
  | nil => intro pc R t1 t2 ac cc out _; exact Reach.of_eq 0 rfl
  | cons x u ih =>
    intro pc R t1 t2 ac cc out hp
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hp
    have h1 := hp.head
    have h2 := hp.tail.head
    have h := ih (pc + 1 + 1) (x :: R) t1 t2 ac cc out hp.tail.tail
    have e : grun instr s 4 (vc (.iA m 0) ([], R) t1 t2 ⟨pc, ac, cc, out⟩) =
        vc (.iA m 0) ([], x :: R) t1 t2 ⟨pc + 1 + 1, ac, cc, out⟩ := by
      cases x <;> simp [grun_succ_vc, instr, stepI, brn, h1, h2]
    rw [show (x :: u).reverse ++ R = u.reverse ++ x :: R by simp,
      show pc + 2 * (x :: u).length = pc + 1 + 1 + 2 * u.length by simp; omega]
    exact (Reach.steps 4 e h).mono (by simp; omega)

/-- Executing prepend commands for `u` on tape 1 builds `u.reverse` in front of `R`. -/
theorem prepend1 (s : StreamInputs) (m : Bool) :
    ∀ (u : Word) (pc : ℕ) (R : Word) (t0 t2 : Word × Word) (ac cc : ℕ) (out : Word),
    ProgAt s pc (u.flatMap fun x => [true, x]) →
    Rch s (vc (.iA m 1) t0 ([], R) t2 ⟨pc, ac, cc, out⟩)
      (vc (.iA m 1) t0 ([], u.reverse ++ R) t2 ⟨pc + 2 * u.length, ac, cc, out⟩)
      (4 * u.length) := by
  intro u
  induction u with
  | nil => intro pc R t0 t2 ac cc out _; exact Reach.of_eq 0 rfl
  | cons x u ih =>
    intro pc R t0 t2 ac cc out hp
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hp
    have h1 := hp.head
    have h2 := hp.tail.head
    have h := ih (pc + 1 + 1) (x :: R) t0 t2 ac cc out hp.tail.tail
    have e : grun instr s 4 (vc (.iA m 1) t0 ([], R) t2 ⟨pc, ac, cc, out⟩) =
        vc (.iA m 1) t0 ([], x :: R) t2 ⟨pc + 1 + 1, ac, cc, out⟩ := by
      cases x <;> simp [grun_succ_vc, instr, stepI, brn, h1, h2]
    rw [show (x :: u).reverse ++ R = u.reverse ++ x :: R by simp,
      show pc + 2 * (x :: u).length = pc + 1 + 1 + 2 * u.length by simp; omega]
    exact (Reach.steps 4 e h).mono (by simp; omega)

/-- Executing prepend commands for `u` on tape 2 builds `u.reverse` in front of `R`. -/
theorem prepend2 (s : StreamInputs) (m : Bool) :
    ∀ (u : Word) (pc : ℕ) (R : Word) (t0 t1 : Word × Word) (ac cc : ℕ) (out : Word),
    ProgAt s pc (u.flatMap fun x => [true, x]) →
    Rch s (vc (.iA m 2) t0 t1 ([], R) ⟨pc, ac, cc, out⟩)
      (vc (.iA m 2) t0 t1 ([], u.reverse ++ R) ⟨pc + 2 * u.length, ac, cc, out⟩)
      (4 * u.length) := by
  intro u
  induction u with
  | nil => intro pc R t0 t1 ac cc out _; exact Reach.of_eq 0 rfl
  | cons x u ih =>
    intro pc R t0 t1 ac cc out hp
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hp
    have h1 := hp.head
    have h2 := hp.tail.head
    have h := ih (pc + 1 + 1) (x :: R) t0 t1 ac cc out hp.tail.tail
    have e : grun instr s 4 (vc (.iA m 2) t0 t1 ([], R) ⟨pc, ac, cc, out⟩) =
        vc (.iA m 2) t0 t1 ([], x :: R) ⟨pc + 1 + 1, ac, cc, out⟩ := by
      cases x <;> simp [grun_succ_vc, instr, stepI, brn, h1, h2]
    rw [show (x :: u).reverse ++ R = u.reverse ++ x :: R by simp,
      show pc + 2 * (x :: u).length = pc + 1 + 1 + 2 * u.length by simp; omega]
    exact (Reach.steps 4 e h).mono (by simp; omega)

/-- Count-up step on the counter: move right and write a one. -/
theorem ctr_up (i r : ℕ) : wrT true (mvR (ctr i (r + 1))) = ctr (i + 1) r := by
  cases i <;> rfl

/-- Copying a unary number from the header onto the counter. -/
theorem u_copy (s : StreamInputs) (m j : Bool) (hmj : m ≠ j) :
    ∀ (n i r pc : ℕ) (t0 t2 : Word × Word) (ac cc : ℕ) (out : Word),
    ProgAt s pc (List.replicate n true ++ [false]) →
    Rch s (vc (.uRd m j) t0 (ctr i (n + r)) t2 ⟨pc, ac, cc, out⟩)
      (vc (if j then .cd0 else .uRd m true) t0 (ctr (i + n) r) t2 ⟨pc + n + 1, ac, cc, out⟩)
      (3 * n + 1) := by
  intro n
  induction n with
  | zero =>
    intro i r pc t0 t2 ac cc out hp
    have h1 := hp.head
    simp only [Nat.zero_add, Nat.add_zero]
    exact Reach.of_eq 1 (by simp [grun_succ_vc, instr, stepI, brn, h1])
  | succ n ih =>
    intro i r pc t0 t2 ac cc out hp
    have h1 := hp.head
    have h := ih (i + 1) r (pc + 1) t0 t2 ac cc out hp.tail
    have e : grun instr s 3 (vc (.uRd m j) t0 (ctr i (n + 1 + r)) t2 ⟨pc, ac, cc, out⟩) =
        vc (.uRd m j) t0 (ctr (i + 1) (n + r)) t2 ⟨pc + 1, ac, cc, out⟩ := by
      rw [show n + 1 + r = (n + r) + 1 by omega, ← ctr_up]
      simp [grun_succ_vc, instr, stepI, brn, h1, hmj]
    rw [show i + (n + 1) = i + 1 + n by omega, show pc + (n + 1) + 1 = pc + 1 + n + 1 by omega]
    exact (Reach.steps 3 e h).mono (by omega)

/-- Skipping a unary number in the header. -/
theorem u_skip (s : StreamInputs) (m j : Bool) (hmj : m = j) :
    ∀ (n pc : ℕ) (t0 t1 t2 : Word × Word) (ac cc : ℕ) (out : Word),
    ProgAt s pc (List.replicate n true ++ [false]) →
    Rch s (vc (.uRd m j) t0 t1 t2 ⟨pc, ac, cc, out⟩)
      (vc (if j then .cd0 else .uRd m true) t0 t1 t2 ⟨pc + n + 1, ac, cc, out⟩) (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro pc t0 t1 t2 ac cc out hp
    have h1 := hp.head
    exact Reach.of_eq 1 (by simp [grun_succ_vc, instr, stepI, brn, h1])
  | succ n ih =>
    intro pc t0 t1 t2 ac cc out hp
    have h1 := hp.head
    have h := ih (pc + 1) t0 t1 t2 ac cc out hp.tail
    have e : grun instr s 1 (vc (.uRd m j) t0 t1 t2 ⟨pc, ac, cc, out⟩) =
        vc (.uRd m j) t0 t1 t2 ⟨pc + 1, ac, cc, out⟩ := by
      simp [grun_succ_vc, instr, stepI, brn, h1, hmj]
    rw [show pc + (n + 1) + 1 = pc + 1 + n + 1 by omega]
    exact (Reach.steps 1 e h).mono (by omega)

end Univ
end HiraharaNanashima
