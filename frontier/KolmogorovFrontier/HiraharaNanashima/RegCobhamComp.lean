/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegCobhamBase

/-!
# Frame compilation of composition

Frame at `fb`: inputs `fb, …, fb+n-1`, output `fb+n`, result slots `fb+n+1+i` (`i < m`),
call frame at `fb+n+1+m`. Call each `g_i` on the inputs with result into slot `i`, call
`f` on the slots with result into the output, clear the slots.
-/

public section

namespace HiraharaNanashima
namespace RM

/-- Frame-compilability with a step bound is closed under composition: if `f` and every `g_i`
are call-compilable, then `v ↦ f (g_1 v, …, g_m v)` has a frame compilation whose running time
is bounded by the sum of the times of the `g_i`, the time of `f` on their results, and the
cost of copying the results. -/
theorem frameOKT_comp {m n : ℕ} {f : (Fin m → Word) → Word}
    {gs : Fin m → (Fin n → Word) → Word} {Kf Af df : ℕ} (hf : CallOK f Kf Af df)
    {Kg Ag dg : Fin m → ℕ} (hg : ∀ i, CallOK (gs i) (Kg i) (Ag i) (dg i)) :
    FrameOKT (fun v => f (fun i => gs i v)) (m + (Kf + ∑ i, Kg i))
      (fun v => ∑ i, Ag i * sz v ^ dg i + Af * (∑ i, (gs i v).length + 1) ^ df +
        ∑ i, ((gs i v).length + 1)) := by
  intro fb
  have hgcall := fun i : Fin m => hg i (fun j => fb + j) (fb + n + 1 + i) (fb + n + 1 + m)
    (fun j => by omega) (by omega)
  choose genG hgenG hspecG using hgcall
  obtain ⟨genF, hgenF, hspecF⟩ := hf (fun i => fb + n + 1 + i) (fb + n) (fb + n + 1 + m)
    (fun i => by omega) (by omega)
  let cG : ℕ → ℕ → List Instr := fun k => if h : k < m then genG ⟨k, h⟩ else fun _ => []
  have hcG : ∀ k (hk : k < m), cG k = genG ⟨k, hk⟩ := fun k hk => dite_eq_left hk
  have hcGlen : ∀ k, LenInv (cG k) := fun k => by
    by_cases hk : k < m
    · rw [hcG k hk]; exact hgenG _
    · simp only [cG, hk, dite_false]; exact LenInv.const []
  refine ⟨seq (seqN cG m) (seq genF (seqN (fun k => clearCode (fb + n + 1 + k)) m)),
    (LenInv.seqN hcGlen m).seq (hgenF.seq (LenInv.seqN (fun _ => LenInv.clearCode _) m)), ?_⟩
  intro P base hP s x hpc hst ⟨hlen, hemp⟩
  apply Reach.start hpc
  generalize x.regs = rg at hlen hemp ⊢
  let v : Fin n → Word := fun i => rg.getD (fb + i) []
  let GV : ℕ → Word := fun k => if h : k < m then gs ⟨k, h⟩ v else []
  have hKg : ∀ i, Kg i ≤ ∑ j, Kg j := fun i =>
    Finset.single_le_sum (f := Kg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  -- phase 1: the inner calls
  have h1 := reach_seqN cG P s x (fun k => setRange rg (fb + n + 1) GV k)
    (fun k => if h : k < m then Ag ⟨k, h⟩ * sz v ^ dg ⟨k, h⟩ else 0) m base hP.seq_left (by
      intro k hk base' hP'
      rw [hcG k hk] at hP' ⊢
      have hR := setRange_getD rg (fb + n + 1) GV k (by omega)
      have hRv : ∀ j : Fin n, (setRange rg (fb + n + 1) GV k).getD (fb + j) [] = v j :=
        fun j => by rw [hR, ite_eq_right (by omega)]
      have hRo : (setRange rg (fb + n + 1) GV k).getD (fb + n + 1 + k) [] = [] := by
        rw [hR, ite_eq_right (by omega)]; exact hemp _ (by omega) (by omega)
      have hk' := hKg ⟨k, hk⟩
      have := hspecG ⟨k, hk⟩ P base' hP' s
        { x with pc := base', regs := setRange rg (fb + n + 1) GV k }
        rfl hst (by simp; omega) (fun i hi1 hi2 => by
          simp only []; rw [hR, ite_eq_right (by omega)]; exact hemp i (by omega) (by omega))
      refine (this.of_eq (cfg_upd_eq rfl ?_)).mono (le_of_eq ?_)
      · simp only [hRv]
        change _ = (setRange rg (fb + n + 1) GV k).set (fb + n + 1 + k) (GV k)
        simp only [GV, dite_eq_left hk]
      · simp only [hRv, hRo, List.length_nil, Nat.add_zero, dite_eq_left hk, sz])
  -- phase 2: the outer call
  let Rm := setRange rg (fb + n + 1) GV m
  have hRm := setRange_getD rg (fb + n + 1) GV m (by omega)
  have hRmg : ∀ i : Fin m, Rm.getD (fb + n + 1 + i) [] = gs i v := fun i => by
    simp only [Rm]; rw [hRm, ite_eq_left (by omega)]
    simp only [GV, Nat.add_sub_cancel_left, dite_eq_left i.isLt]
  have hRmo : Rm.getD (fb + n) [] = [] := by
    simp only [Rm]; rw [hRm, ite_eq_right (by omega)]; exact hemp _ (by omega) (by omega)
  let F : Word := f (fun i => gs i v)
  have h2 := (hspecF P _ hP.seq_right.seq_left s { x with pc := _, regs := Rm } rfl hst
    (by simp [Rm]; omega) (fun i hi1 hi2 => by
      simp only [Rm]; rw [hRm, ite_eq_right (by omega)]; exact hemp i (by omega) (by omega))).of_eq
    (cfg_upd_eq rfl (show _ = Rm.set (fb + n) F by simp only [hRmg]; rfl))
  have h2' := h2.mono (le_of_eq (show _ = Af * (∑ i, (gs i v).length + 1) ^ df by
    simp only [hRmg, hRmo, List.length_nil, Nat.add_zero]))
  -- phase 3: clear the slots
  let D := Rm.set (fb + n) F
  have hDslot : ∀ k < m, D.getD (fb + n + 1 + k) [] = GV k := fun k hk => by
    simp only [D, Rm]
    rw [getD_set_ne _ _ _ _ (by omega), hRm, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hlenD : D.length = rg.length := by simp [D, Rm]
  have h3 := reach_seqN (fun k => clearCode (fb + n + 1 + k)) P s x
    (fun k => setRange D (fb + n + 1) (fun _ => []) k) (fun k => (GV k).length + 1) m _
    hP.seq_right.seq_right (by
      intro k hk base' hP'
      have hR := setRange_getD D (fb + n + 1) (fun _ => []) k (by omega) (fb + n + 1 + k)
      rw [ite_eq_right (by omega), hDslot k hk] at hR
      have hc := clear_reach (s := s) hP' x hst (setRange D (fb + n + 1) (fun _ => []) k)
      rw [hR] at hc
      exact hc)
  -- assembly
  have hfinal : setRange D (fb + n + 1) (fun _ => []) m = rg.set (fb + n) F := by
    apply list_eq_of_getD
    · simp [hlenD]
    · intro i
      rw [setRange_getD _ _ _ _ (by omega)]
      simp only [D, Rm, getD_set, hRm, setRange_length]
      split_ifs <;> first | rfl | omega | exact (hemp _ (by omega) (by omega)).symm
  have hall := reach_seq (c₁ := seqN cG m)
    (c₂ := seq genF (seqN (fun k => clearCode (fb + n + 1 + k)) m)) h1
    (reach_seq (c₁ := genF) (c₂ := seqN (fun k => clearCode (fb + n + 1 + k)) m) h2' h3)
  have eS1 : ∑ k ∈ Finset.range m, (if h : k < m then Ag ⟨k, h⟩ * sz v ^ dg ⟨k, h⟩ else 0) =
      ∑ i, Ag i * sz v ^ dg i := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun i _ => by rw [dite_eq_left i.isLt])
  have eS3 : ∑ k ∈ Finset.range m, ((GV k).length + 1) = ∑ i, ((gs i v).length + 1) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp only [GV, dite_eq_left i.isLt])
  refine (hall.of_eq (cfg_upd_eq rfl hfinal)).mono (le_of_eq ?_)
  rw [eS1, eS3]
  change _ = ∑ i, Ag i * sz v ^ dg i + Af * (∑ i, (gs i v).length + 1) ^ df +
    ∑ i, ((gs i v).length + 1)
  omega

/-- Frame-compilable functions with polynomially bounded output length are closed under
composition: `v ↦ f (g_1 v, …, g_m v)` is polynomial-time frame-compilable when `f` and the
`g_i` are call-compilable and the lengths of the `g_i` are polynomially bounded in the input
size. -/
theorem frameOK_comp {m n : ℕ} {f : (Fin m → Word) → Word}
    {gs : Fin m → (Fin n → Word) → Word} {Kf Af df : ℕ} (hf : CallOK f Kf Af df)
    {Kg Ag dg : Fin m → ℕ} (hg : ∀ i, CallOK (gs i) (Kg i) (Ag i) (dg i))
    (hgL : ∀ i, PolyB sz (fun v => (gs i v).length)) :
    ∃ K A d, FrameOK (fun v => f (fun i => gs i v)) K A d :=
  ⟨_, (frameOKT_comp hf hg).frameOK (by
    have t1 : PolyB sz (fun v : Fin n → Word => ∑ i, Ag i * sz v ^ dg i) :=
      PolyB.sum one_le_sz _ _ (fun i _ => PolyB.self.cmulpow _ _)
    have t2 : PolyB sz (fun v => ∑ i, (gs i v).length) :=
      PolyB.sum one_le_sz _ _ (fun i _ => hgL i)
    have t3 : PolyB sz (fun v => Af * (∑ i, (gs i v).length + 1) ^ df) :=
      (t2.add one_le_sz (PolyB.const 1)).cmulpow _ _
    have t4 : PolyB sz (fun v => ∑ i, ((gs i v).length + 1)) :=
      PolyB.sum one_le_sz _ _ (fun i _ => (hgL i).add one_le_sz (PolyB.const 1))
    exact (t1.add one_le_sz t3).add one_le_sz t4)⟩

end RM
end HiraharaNanashima
