/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegCobhamCall

/-!
# Frame compilation of the basic Cobham functions

Projections (copy), the empty word (no code), the bit successors (copy, push) and smash
(for every bit of the first argument, copy the second argument and pop it pushing `true`
onto the output; the first argument is restored by the reversal trick of the dispatch
loop).
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- Frame compilation with an explicit time function `T` of the arguments. -/
def FrameOKT {n : ℕ} (f : (Fin n → Word) → Word) (K : ℕ) (T : (Fin n → Word) → ℕ) : Prop :=
  ∀ fb : ℕ, ∃ gen : ℕ → List Instr, LenInv gen ∧
    ∀ (P : List Instr) (base : ℕ), Placed P base (gen base) →
      ∀ (s : StreamInputs) (x : Cfg), x.pc = base → x.stopped = false →
        (fb + n + 1 + K ≤ x.regs.length ∧
          ∀ i, fb + n ≤ i → i < fb + n + 1 + K → x.regs.getD i [] = []) →
        Reach P s x
          { x with
            pc := base + (gen base).length,
            regs := x.regs.set (fb + n) (f (fun i => x.regs.getD (fb + i) [])) }
          (T (fun i => x.regs.getD (fb + i) []))

/-- A frame compilation with a polynomially bounded time function yields a frame compilation
with polynomial time bound. -/
theorem FrameOKT.frameOK {n : ℕ} {f : (Fin n → Word) → Word} {K : ℕ} {T : (Fin n → Word) → ℕ}
    (h : FrameOKT f K T) (hT : PolyB sz T) : ∃ A d, FrameOK f K A d := by
  obtain ⟨A, d, hA⟩ := hT
  refine ⟨A, d, fun fb => ?_⟩
  obtain ⟨gen, hgen, hspec⟩ := h fb
  exact ⟨gen, hgen, fun P base hP s x hpc hst hpre =>
    (hspec P base hP s x hpc hst hpre).mono (hA _)⟩

/-! ## Projections -/

/-- The projection onto the `i`-th argument is frame-compiled by copying one register, in time
`5 * |v i| + 2`. -/
theorem frameOKT_proj {n : ℕ} (i : Fin n) :
    FrameOKT (fun v : Fin n → Word => v i) 1 (fun v => 5 * (v i).length + 2) := by
  intro fb
  refine ⟨copyCode (fb + i) (fb + n) (fb + n + 1), LenInv.copyCode _ _ _, ?_⟩
  intro P base hP s x hpc hst ⟨hlen, hemp⟩
  apply Reach.start hpc
  generalize x.regs = rg at hlen hemp ⊢
  have hi := i.isLt
  have hc := copy_reach (s := s) hP (by omega) (by omega) (by omega) x hst rg (by omega)
    (by omega) (by omega) (hemp _ (by omega) (by omega))
  rw [hemp (fb + n) (by omega) (by omega), List.append_nil] at hc
  exact hc

/-- Every projection has a frame compilation with polynomial time bound. -/
theorem frameOK_proj {n : ℕ} (i : Fin n) : ∃ K A d, FrameOK (fun v : Fin n → Word => v i) K A d :=
  ⟨1, (frameOKT_proj i).frameOK
    (((PolyB.const 7).mul PolyB.self).mono (fun v => by
      have := length_le_sz v i; have := one_le_sz v; omega))⟩

/-! ## The empty word -/

/-- The constant empty word has a frame compilation (with no code at all). -/
theorem frameOK_empty {n : ℕ} : ∃ K A d, FrameOK (fun _ : Fin n → Word => ([] : Word)) K A d := by
  refine ⟨0, 0, 0, fun fb => ⟨fun _ => [], LenInv.const [], ?_⟩⟩
  intro P base hP s x hpc hst ⟨hlen, hemp⟩
  apply Reach.start hpc
  refine (Reach.refl P s _).mono (Nat.zero_le _) |>.of_eq (cfg_upd_eq (by simp) ?_)
  exact (set_eq_self_of_getD _ _ _ (hemp _ (by omega) (by omega))).symm

/-! ## Bit successors -/

/-- The bit successor `v ↦ b :: v 0` is frame-compiled by a copy followed by a push, in time
`5 * |v 0| + 3`. -/
theorem frameOKT_bit (b : Bool) :
    FrameOKT (fun v : Fin 1 → Word => b :: v 0) 1 (fun v => 5 * (v 0).length + 3) := by
  intro fb
  refine ⟨seq (copyCode fb (fb + 1) (fb + 2)) (fun base => [.push (fb + 1) b (base + 1)]),
    (LenInv.copyCode _ _ _).seq (fun _ _ => rfl), ?_⟩
  intro P base hP s x hpc hst ⟨hlen, hemp⟩
  apply Reach.start hpc
  generalize x.regs = rg at hlen hemp ⊢
  have hc := copy_reach (s := s) hP.seq_left (by omega) (by omega) (by omega) x hst rg (by omega)
    (by omega) (by omega) (hemp _ (by omega) (by omega))
  rw [hemp (fb + 1) (by omega) (by omega), List.append_nil] at hc
  have hpush := hP.seq_right 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at hpush
  have hd := reach_ins (s := s)
    (x := { x with pc := base + (copyCode fb (fb + 1) (fb + 2) base).length,
                   regs := rg.set (fb + 1) (rg.getD fb []) }) hst rfl hpush
  refine (reach_seq (c₁ := copyCode fb (fb + 1) (fb + 2))
    (c₂ := fun base => [.push (fb + 1) b (base + 1)]) hc hd).of_eq (cfg_upd_eq rfl ?_)
  simp only [List.set_set, Fin.val_zero, Nat.add_zero]
  rw [getD_set_same _ _ _ (by omega)]

/-- Each bit successor has a frame compilation with polynomial time bound. -/
theorem frameOK_bit (b : Bool) : ∃ K A d, FrameOK (fun v : Fin 1 → Word => b :: v 0) K A d :=
  ⟨1, (frameOKT_bit b).frameOK
    (((PolyB.const 8).mul PolyB.self).mono (fun v => by
      have := length_le_sz v 0; have := one_le_sz v; omega))⟩

/-! ## Smash -/

/-- Smash loop body: copy `y` (register `fb+1`) into `fb+4` (temporary `fb+5`), then pop
`fb+4` pushing `true` onto the output `fb+2`. -/
def smashBody (fb : ℕ) : ℕ → List Instr :=
  seq (copyCode (fb + 1) (fb + 4) (fb + 5)) (pushTrueCode (fb + 4) (fb + 2))

/-- The smash loop body has a length independent of its placement. -/
theorem LenInv.smashBody (fb : ℕ) : LenInv (smashBody fb) :=
  (LenInv.copyCode _ _ _).seq (LenInv.pushTrueCode _ _)

/-- One run of the smash loop body prepends `|y|` copies of `true` to the output register
`fb+2`, where `y` is the content of register `fb+1`, in time `7 * |y| + 3`. -/
theorem smashBody_reach {P : List Instr} {s : StreamInputs} {fb a : ℕ}
    (hP : Placed P a (smashBody fb a)) (x : Cfg) (hst : x.stopped = false) (r : List Word)
    (hlen : fb + 6 ≤ r.length) (h4 : r.getD (fb + 4) [] = []) (h5 : r.getD (fb + 5) [] = []) :
    Reach P s { x with pc := a, regs := r }
      { x with
        pc := a + len (smashBody fb),
        regs := r.set (fb + 2)
          (List.replicate (r.getD (fb + 1) []).length true ++ r.getD (fb + 2) []) }
      (7 * (r.getD (fb + 1) []).length + 3) := by
  have hc := copy_reach (s := s) hP.seq_left (by omega) (by omega) (by omega) x hst r (by omega)
    (by omega) (by omega) h5
  rw [h4, List.append_nil] at hc
  have hp := pushTrue_reach (s := s) hP.seq_right (by omega) x hst
    (r.set (fb + 4) (r.getD (fb + 1) [])) (by simp; omega) (by simp; omega)
  rw [getD_set_same _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega), List.set_set,
    set_eq_self_of_getD _ _ _ h4] at hp
  refine ((reach_seq (c₁ := copyCode (fb + 1) (fb + 4) (fb + 5))
    (c₂ := pushTrueCode (fb + 4) (fb + 2)) hc hp).of_eq
    (cfg_upd_eq (by simp [smashBody, seq, len]) rfl)).mono (by omega)

/-- Smash of two words is frame-compiled by reversing the first argument and running the smash
loop body once per bit of it, in time quadratic in the argument lengths. -/
theorem frameOKT_smash :
    FrameOKT (fun v : Fin 2 → Word => Complexity.smash (v 0) (v 1)) 3
      (fun v => (2 * (v 0).length + 1) + ((v 0).length * (7 * (v 1).length + 3 + 2) + 1)) := by
  intro fb
  refine ⟨seq (moveRevCode fb (fb + 3)) (loopCode (fb + 3) fb (smashBody fb) (smashBody fb)),
    (LenInv.moveRevCode _ _).seq ((LenInv.smashBody fb).loopCode (LenInv.smashBody fb)), ?_⟩
  intro P base hP s x hpc hst ⟨hlen, hemp⟩
  apply Reach.start hpc
  generalize x.regs = rg at hlen hemp ⊢
  have e2 : rg.getD (fb + 2) [] = [] := hemp _ (by omega) (by omega)
  have e3 : rg.getD (fb + 3) [] = [] := hemp _ (by omega) (by omega)
  have e4 : rg.getD (fb + 4) [] = [] := hemp _ (by omega) (by omega)
  have e5 : rg.getD (fb + 5) [] = [] := hemp _ (by omega) (by omega)
  obtain ⟨X, hX⟩ : ∃ X, rg.getD fb [] = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, rg.getD (fb + 1) [] = Y := ⟨_, rfl⟩
  -- phase 1: reverse `x` into `fb+3`
  have h1 := moveRev_reach (s := s) hP.seq_left (by omega) x hst rg (by omega) (by omega)
  rw [hX, e3, List.append_nil] at h1
  -- phase 2: the loop
  have hl := hP.seq_right
  have hc := LenInv.smashBody fb
  let Inv : Word → List Word → Prop := fun w r => ∃ suf, w.reverse ++ suf = X ∧
    r = ((rg.set (fb + 3) w).set fb suf).set (fb + 2) (List.replicate (suf.length * Y.length) true)
  obtain ⟨r', hI', h2⟩ := loop_reach hc hc hl s x hst Inv (7 * Y.length + 3)
    (fun w r ⟨suf, _, hr⟩ => by
      rw [hr, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
        getD_set_same _ _ _ (by omega)])
    (fun b w r ⟨suf, hsuf, hr⟩ => by
      let r0 := r.set (fb + 3) w
      have hr0 : ∀ i, r0.getD i [] = if i = fb + 3 then w else if i = fb + 2 then
          List.replicate (suf.length * Y.length) true else if i = fb then suf
            else rg.getD i [] := by
        intro i
        simp only [r0, hr, getD_set, List.length_set]
        split_ifs <;> first | rfl | omega
      have hr0len : r0.length = rg.length := by simp [r0, hr]
      have hY1 : r0.getD (fb + 1) [] = Y := by
        rw [hr0]; simp only [show fb + 1 ≠ fb + 3 by omega, show fb + 1 ≠ fb + 2 by omega,
          show fb + 1 ≠ fb by omega, ↓reduceIte]; exact hY
      have h2' : r0.getD (fb + 2) [] = List.replicate (suf.length * Y.length) true := by
        rw [hr0]; simp only [show fb + 2 ≠ fb + 3 by omega, ↓reduceIte]
      have h4' : r0.getD (fb + 4) [] = [] := by
        rw [hr0]; simp only [show fb + 4 ≠ fb + 3 by omega, show fb + 4 ≠ fb + 2 by omega,
          show fb + 4 ≠ fb by omega, ↓reduceIte]; exact e4
      have h5' : r0.getD (fb + 5) [] = [] := by
        rw [hr0]; simp only [show fb + 5 ≠ fb + 3 by omega, show fb + 5 ≠ fb + 2 by omega,
          show fb + 5 ≠ fb by omega, ↓reduceIte]; exact e5
      have hfb : r0.getD fb [] = suf := by
        rw [hr0]; simp only [show fb ≠ fb + 3 by omega, show fb ≠ fb + 2 by omega, ↓reduceIte]
      let rg' := r0.set (fb + 2)
        (List.replicate Y.length true ++ List.replicate (suf.length * Y.length) true)
      have hrep : List.replicate Y.length true ++ List.replicate (suf.length * Y.length) true =
          List.replicate ((b :: suf).length * Y.length) true := by
        rw [← List.replicate_add]; congr 1; simp only [List.length_cons]; ring
      have hrg'fb : rg'.getD fb [] = suf := by
        simp only [rg']; rw [getD_set_ne _ _ _ _ (by omega), hfb]
      refine ⟨rg', ⟨b :: suf, ?_, ?_⟩, ?_⟩
      · rw [← hsuf]; simp
      · rw [hrg'fb]
        apply list_eq_of_getD
        · simp [rg', r0, hr]
        · intro i
          simp only [rg', getD_set, List.length_set, hr0, hr0len, hrep]
          split_ifs <;> first | rfl | omega
      · cases b
        · have := smashBody_reach (s := s) (loopCode_placed₀ hl) x hst r0 (by omega) h4' h5'
          rw [hY1, h2'] at this
          simpa only [Bool.false_eq_true, ↓reduceIte] using this
        · have := smashBody_reach (s := s) (loopCode_placed₁ hc hl) x hst r0 (by omega) h4' h5'
          rw [hY1, h2'] at this
          simpa only [↓reduceIte] using this)
    X.reverse ((rg.set fb []).set (fb + 3) X.reverse) ⟨[], by simp, by
      simp only [List.length_nil, Nat.zero_mul, List.replicate_zero]
      rw [set_eq_self_of_getD ((rg.set (fb + 3) X.reverse).set fb []) (fb + 2) [] (by
        rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega), e2])]
      exact List.set_comm _ _ (by omega)⟩
  obtain ⟨suf, hsuf, hr'⟩ := hI'
  simp only [List.reverse_nil, List.nil_append] at hsuf
  subst hsuf
  have h2' := h2.of_eq (cfg_upd_eq rfl hr')
  refine ((reach_seq (c₁ := moveRevCode fb (fb + 3))
    (c₂ := loopCode (fb + 3) fb (smashBody fb) (smashBody fb)) h1 h2').of_eq
    (cfg_upd_eq rfl ?_)).mono (le_of_eq ?_)
  · simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, Complexity.smash, hX, hY]
    rw [set_eq_self_of_getD _ _ _ e3, set_eq_self_of_getD _ _ _ hX]
  · simp only [Fin.val_zero, Fin.val_one, Nat.add_zero, hX, hY, List.length_reverse]

/-- Smash has a frame compilation with polynomial time bound. -/
theorem frameOK_smash :
    ∃ K A d, FrameOK (fun v : Fin 2 → Word => Complexity.smash (v 0) (v 1)) K A d :=
  ⟨3, frameOKT_smash.frameOK (by
    have h0 : PolyB sz (fun v : Fin 2 → Word => (v 0).length) :=
      PolyB.of_le (fun v => length_le_sz v 0)
    have h1 : PolyB sz (fun v : Fin 2 → Word => (v 1).length) :=
      PolyB.of_le (fun v => length_le_sz v 1)
    exact ((((PolyB.const 2).mul h0).add one_le_sz (PolyB.const 1)).add one_le_sz
      ((h0.mul ((((PolyB.const 7).mul h1).add one_le_sz (PolyB.const 3)).add one_le_sz
        (PolyB.const 2))).add one_le_sz (PolyB.const 1))))⟩

end RM
end HiraharaNanashima
