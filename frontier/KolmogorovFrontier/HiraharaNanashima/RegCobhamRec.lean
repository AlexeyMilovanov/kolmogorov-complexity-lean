/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegCobhamComp

/-!
# Frame compilation of limited recursion on notation

Frame at `fb` (arity `n+1`): `x` in `fb`, parameters `p_j` in `fb+1+j`, output `fb+n+1`,
`R = fb+n+2`, `ACC = fb+n+3`, call frame at `fb+n+4`.

1. reverse `x` into `R` (this empties `fb`, which then holds the current suffix);
2. `ACC := g(p)`;
3. loop: pop a bit `b` of `R`; `ACC := h_b(suffix, ACC, p)`; push `b` onto `fb`;
4. move `ACC` to the output (temporary `R`, empty again).

Invariant: `R = w`, `fb = suf`, `ACC = recNotation g h₀ h₁ suf p` with `w.reverse ++ suf = x`.
-/

public section

namespace HiraharaNanashima
namespace RM

open Complexity (recNotation recNotation_nil recNotation_cons)

/-- Frame compilation of limited recursion on notation: if `g`, `h₀`, `h₁` have frame
programs with the stated cost bounds and the step costs are bounded by `Bd`, then
`recNotation g h₀ h₁` has a frame program whose time is bounded as stated. -/
theorem frameOKT_rec {n : ℕ} {g : (Fin n → Word) → Word}
    {h₀ h₁ : (Fin (n + 2) → Word) → Word} {Kg Ag dg K0 A0 d0 K1 A1 d1 : ℕ}
    (hg : CallOK g Kg Ag dg) (hh0 : CallOK h₀ K0 A0 d0) (hh1 : CallOK h₁ K1 A1 d1)
    (Bd : (Fin (n + 1) → Word) → ℕ)
    (hBd : ∀ (v : Fin (n + 1) → Word) (suf : Word), suf.length ≤ (v 0).length →
      A0 * (∑ i, ((Fin.cons suf (Fin.cons (recNotation g h₀ h₁ suf (Fin.tail v)) (Fin.tail v)) :
          Fin (n + 2) → Word) i).length + (recNotation g h₀ h₁ suf (Fin.tail v)).length + 1) ^ d0
        ≤ Bd v ∧
      A1 * (∑ i, ((Fin.cons suf (Fin.cons (recNotation g h₀ h₁ suf (Fin.tail v)) (Fin.tail v)) :
          Fin (n + 2) → Word) i).length + (recNotation g h₀ h₁ suf (Fin.tail v)).length + 1) ^ d1
        ≤ Bd v) :
    FrameOKT (fun v : Fin (n + 1) → Word => recNotation g h₀ h₁ (v 0) (Fin.tail v))
      (2 + (Kg + K0 + K1))
      (fun v => (2 * (v 0).length + 1) + Ag * sz (Fin.tail v) ^ dg +
        ((v 0).length * (Bd v + 2) + 1) +
        (4 * (recNotation g h₀ h₁ (v 0) (Fin.tail v)).length + 2)) := by
  intro fb
  let argsH : Fin (n + 2) → ℕ := Fin.cons fb (Fin.cons (fb + n + 3) (fun j : Fin n => fb + 1 + ↑j))
  have hargsH : ∀ i, argsH i < fb + n + 4 := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · simp only [argsH, Fin.cons_zero]; omega
    · simp only [argsH, Fin.cons_succ, Fin.cons_zero]; omega
    · simp only [argsH, Fin.cons_succ]; omega
  obtain ⟨genG, hgenG, hspecG⟩ := hg (fun j => fb + 1 + ↑j) (fb + n + 3) (fb + n + 4)
    (fun j => by omega) (by omega)
  obtain ⟨gen0, hgen0, hspec0⟩ := hh0 argsH (fb + n + 3) (fb + n + 4) hargsH (by omega)
  obtain ⟨gen1, hgen1, hspec1⟩ := hh1 argsH (fb + n + 3) (fb + n + 4) hargsH (by omega)
  refine ⟨seq (moveRevCode fb (fb + n + 2)) (seq genG (seq (loopCode (fb + n + 2) fb gen0 gen1)
    (moveCode (fb + n + 3) (fb + n + 1) (fb + n + 2)))),
    (LenInv.moveRevCode _ _).seq (hgenG.seq ((hgen0.loopCode hgen1).seq (LenInv.moveCode _ _ _))),
    ?_⟩
  intro P base hP s x hpc hst ⟨hlen, hemp⟩
  apply Reach.start hpc
  generalize x.regs = rg at hlen hemp ⊢
  let v : Fin (n + 1) → Word := fun i => rg.getD (fb + i) []
  let p : Fin n → Word := Fin.tail v
  obtain ⟨X0, hX0⟩ : ∃ X0, rg.getD fb [] = X0 := ⟨_, rfl⟩
  have hv0 : v 0 = X0 := by simp only [v, Fin.val_zero, Nat.add_zero, hX0]
  have hp : ∀ j : Fin n, rg.getD (fb + 1 + j) [] = p j := fun j => by
    simp only [p, v, Fin.tail, Fin.val_succ]; congr 1; omega
  have eO : rg.getD (fb + n + 1) [] = [] := hemp _ (by omega) (by omega)
  have eR : rg.getD (fb + n + 2) [] = [] := hemp _ (by omega) (by omega)
  have eA : rg.getD (fb + n + 3) [] = [] := hemp _ (by omega) (by omega)
  -- phase 1: reverse `x` into `R`
  have h1 := moveRev_reach (s := s) hP.seq_left (by omega) x hst rg (by omega) (by omega)
  rw [hX0, eR, List.append_nil] at h1
  -- phase 2: `ACC := g p`
  let R1 := (rg.set fb []).set (fb + n + 2) X0.reverse
  have hR1 : ∀ i, R1.getD i [] = if i = fb + n + 2 then X0.reverse else if i = fb then [] else
      rg.getD i [] := by
    intro i; simp only [R1, getD_set, List.length_set]; split_ifs <;> first | rfl | omega
  have hR1p : ∀ j : Fin n, R1.getD (fb + 1 + j) [] = p j := fun j => by
    rw [hR1, ite_eq_right (by omega), ite_eq_right (by omega), hp]
  have hR1A : R1.getD (fb + n + 3) [] = [] := by
    rw [hR1, ite_eq_right (by omega), ite_eq_right (by omega), eA]
  have h2 := (hspecG P _ hP.seq_right.seq_left s { x with pc := _, regs := R1 } rfl hst
    (by simp [R1]; omega) (fun i hi1 hi2 => by
      simp only []; rw [hR1, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hemp i (by omega) (by omega))).of_eq
    (cfg_upd_eq rfl (show _ = R1.set (fb + n + 3) (g p) by simp only [hR1p]))
  have h2' := h2.mono (le_of_eq (show _ = Ag * sz p ^ dg by
    simp only [hR1p, hR1A, List.length_nil, Nat.add_zero, sz]))
  -- phase 3: the loop
  have hl := hP.seq_right.seq_right.seq_left
  let Inv : Word → List Word → Prop := fun w r => ∃ suf, w.reverse ++ suf = X0 ∧
    r = ((rg.set (fb + n + 2) w).set fb suf).set (fb + n + 3) (recNotation g h₀ h₁ suf p)
  obtain ⟨r', hI', h3⟩ := loop_reach hgen0 hgen1 hl s x hst Inv (Bd v)
    (fun w r ⟨suf, _, hr⟩ => by
      rw [hr, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
        getD_set_same _ _ _ (by omega)])
    (fun b w r ⟨suf, hsuf, hr⟩ => by
      let acc := recNotation g h₀ h₁ suf p
      let r0 := r.set (fb + n + 2) w
      have hr0 : ∀ i, r0.getD i [] = if i = fb + n + 2 then w else if i = fb + n + 3 then acc
          else if i = fb then suf else rg.getD i [] := by
        intro i
        simp only [r0, hr, getD_set, List.length_set]
        split_ifs <;> first | rfl | omega
      have hr0len : r0.length = rg.length := by simp [r0, hr]
      have hav : ∀ i, r0.getD (argsH i) [] =
          (Fin.cons suf (Fin.cons acc p) : Fin (n + 2) → Word) i := by
        intro i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
        · simp only [argsH, Fin.cons_zero]
          rw [hr0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · simp only [argsH, Fin.cons_succ, Fin.cons_zero]
          rw [hr0, ite_eq_right (by omega), ite_eq_left rfl]
        · simp only [argsH, Fin.cons_succ]
          rw [hr0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hp]
      have hrA : r0.getD (fb + n + 3) [] = acc := by
        rw [hr0, ite_eq_right (by omega), ite_eq_left rfl]
      have hsufl : suf.length ≤ (v 0).length := by
        rw [hv0, ← hsuf]
        simp only [List.length_append, List.length_reverse, List.length_cons]; omega
      obtain ⟨hB0, hB1⟩ := hBd v suf hsufl
      have hframe : ∀ i, fb + n + 4 ≤ i → i < fb + n + 4 + (Kg + K0 + K1) → r0.getD i [] = [] := by
        intro i hi1 hi2
        rw [hr0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hemp i (by omega) (by omega)
      let rg' := r0.set (fb + n + 3) (recNotation g h₀ h₁ (b :: suf) p)
      have hrg'fb : rg'.getD fb [] = suf := by
        simp only [rg']; rw [getD_set_ne _ _ _ _ (by omega), hr0, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left rfl]
      refine ⟨rg', ⟨b :: suf, ?_, ?_⟩, ?_⟩
      · rw [← hsuf]; simp
      · rw [hrg'fb]
        apply list_eq_of_getD
        · simp [rg', r0, hr]
        · intro i
          simp only [rg', getD_set, List.length_set, hr0, hr0len]
          split_ifs <;> first | rfl | omega
      · cases b
        · have hc := hspec0 P _ (loopCode_placed₀ hl) s { x with pc := _, regs := r0 } rfl hst
            (by simp [r0, hr]; omega) (fun i hi1 hi2 => hframe i hi1 (by omega))
          simp only [hav, hrA] at hc
          refine (hc.of_eq (cfg_upd_eq (by simp [hgen0.len_eq]) rfl)).mono hB0
        · have hc := hspec1 P _ (loopCode_placed₁ hgen0 hl) s { x with pc := _, regs := r0 } rfl hst
            (by simp [r0, hr]; omega) (fun i hi1 hi2 => hframe i hi1 (by omega))
          simp only [hav, hrA] at hc
          refine (hc.of_eq (cfg_upd_eq (by simp [hgen1.len_eq]) rfl)).mono hB1)
    X0.reverse (R1.set (fb + n + 3) (g p)) ⟨[], by simp, by
      apply list_eq_of_getD
      · simp [R1]
      · intro i
        simp only [R1, getD_set, List.length_set, recNotation_nil]
        split_ifs <;> first | rfl | omega⟩
  -- phase 4: move `ACC` to the output
  obtain ⟨suf, hsuf, hr'⟩ := hI'
  simp only [List.reverse_nil, List.nil_append] at hsuf
  subst hsuf
  have hr'R : r'.getD (fb + n + 2) [] = [] := by
    rw [hr', getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
      getD_set_same _ _ _ (by omega)]
  have hr'A : r'.getD (fb + n + 3) [] = recNotation g h₀ h₁ suf p := by
    rw [hr', getD_set_same _ _ _ (by simp; omega)]
  have hr'O : r'.getD (fb + n + 1) [] = [] := by
    rw [hr', getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ (by omega), eO]
  have hr'len : r'.length = rg.length := by simp [hr']
  have h4 := move_reach (s := s) hP.seq_right.seq_right.seq_right (by omega) (by omega) (by omega)
    x hst r' (by omega) (by omega) (by omega) hr'R
  rw [hr'A, hr'O, List.append_nil] at h4
  have hall := reach_seq (c₁ := moveRevCode fb (fb + n + 2))
    (c₂ := seq genG (seq (loopCode (fb + n + 2) fb gen0 gen1)
      (moveCode (fb + n + 3) (fb + n + 1) (fb + n + 2)))) h1
    (reach_seq (c₁ := genG) (c₂ := seq (loopCode (fb + n + 2) fb gen0 gen1)
      (moveCode (fb + n + 3) (fb + n + 1) (fb + n + 2))) h2'
    (reach_seq (c₁ := loopCode (fb + n + 2) fb gen0 gen1)
      (c₂ := moveCode (fb + n + 3) (fb + n + 1) (fb + n + 2)) h3 h4))
  refine (hall.of_eq (cfg_upd_eq rfl ?_)).mono (le_of_eq ?_)
  · change _ = rg.set (fb + (n + 1)) (recNotation g h₀ h₁ (v 0) p)
    rw [hv0]
    apply list_eq_of_getD
    · simp [hr'len]
    · intro i
      simp only [hr', getD_set, List.length_set]
      by_cases h0 : i = fb
      · subst h0; split_ifs <;> first | rfl | omega | exact hX0.symm
      by_cases h2 : i = fb + n + 2
      · subst h2; split_ifs <;> first | rfl | omega | exact eR.symm
      by_cases h3 : i = fb + n + 3
      · subst h3; split_ifs <;> first | rfl | omega | exact eA.symm
      split_ifs <;> first | rfl | omega
  · change _ = (2 * (v 0).length + 1) + Ag * sz p ^ dg + ((v 0).length * (Bd v + 2) + 1) +
      (4 * (recNotation g h₀ h₁ (v 0) p).length + 2)
    rw [hv0, List.length_reverse]
    omega

/-- The total length `sz v` of a nonempty tuple is the length of its head plus `sz` of its
tail. -/
theorem sz_tail {n : ℕ} (v : Fin (n + 1) → Word) : sz v = (v 0).length + sz (Fin.tail v) := by
  have := sz_cons (v 0) (Fin.tail v)
  rwa [Fin.cons_self_tail] at this

/-- Limited recursion on notation (with the output length bounded by `j`) preserves
polynomially bounded frame programs: `recNotation g h₀ h₁` has a frame program with some
constants `K`, `A`, `d`. -/
theorem frameOK_rec {n : ℕ} {g : (Fin n → Word) → Word}
    {h₀ h₁ : (Fin (n + 2) → Word) → Word} {j : (Fin (n + 1) → Word) → Word}
    {Kg Ag dg K0 A0 d0 K1 A1 d1 : ℕ}
    (hg : CallOK g Kg Ag dg) (hh0 : CallOK h₀ K0 A0 d0) (hh1 : CallOK h₁ K1 A1 d1)
    (hjL : PolyB sz (fun v => (j v).length))
    (hb : ∀ x v, (recNotation g h₀ h₁ x v).length ≤ (j (Fin.cons x v)).length) :
    ∃ K A d, FrameOK (fun v : Fin (n + 1) → Word => recNotation g h₀ h₁ (v 0) (Fin.tail v))
      K A d := by
  obtain ⟨AL, dL, hAL⟩ := hjL
  let Q : (Fin (n + 1) → Word) → ℕ := fun v => sz v + 2 * (AL * sz v ^ dL)
  let Bd : (Fin (n + 1) → Word) → ℕ := fun v => A0 * Q v ^ d0 + A1 * Q v ^ d1
  have hacc : ∀ (v : Fin (n + 1) → Word) (suf : Word), suf.length ≤ (v 0).length →
      (recNotation g h₀ h₁ suf (Fin.tail v)).length ≤ AL * sz v ^ dL := by
    intro v suf hsuf
    refine (hb suf (Fin.tail v)).trans ((hAL _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
    rw [sz_cons, sz_tail v]
    omega
  have hQ : ∀ (v : Fin (n + 1) → Word) (suf : Word), suf.length ≤ (v 0).length →
      ∑ i, ((Fin.cons suf (Fin.cons (recNotation g h₀ h₁ suf (Fin.tail v)) (Fin.tail v)) :
          Fin (n + 2) → Word) i).length + (recNotation g h₀ h₁ suf (Fin.tail v)).length + 1
        ≤ Q v := by
    intro v suf hsuf
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 := hacc v suf hsuf
    have h2 := sz_tail v
    have h3 : sz (Fin.tail v) = ∑ i, (Fin.tail v i).length + 1 := rfl
    simp only [Q]
    omega
  have hBd : ∀ (v : Fin (n + 1) → Word) (suf : Word), suf.length ≤ (v 0).length →
      A0 * (∑ i, ((Fin.cons suf (Fin.cons (recNotation g h₀ h₁ suf (Fin.tail v)) (Fin.tail v)) :
          Fin (n + 2) → Word) i).length + (recNotation g h₀ h₁ suf (Fin.tail v)).length + 1) ^ d0
        ≤ Bd v ∧
      A1 * (∑ i, ((Fin.cons suf (Fin.cons (recNotation g h₀ h₁ suf (Fin.tail v)) (Fin.tail v)) :
          Fin (n + 2) → Word) i).length + (recNotation g h₀ h₁ suf (Fin.tail v)).length + 1) ^ d1
        ≤ Bd v := by
    intro v suf hsuf
    have := hQ v suf hsuf
    exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)).trans (Nat.le_add_right _ _),
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)).trans (Nat.le_add_left _ _)⟩
  refine ⟨_, (frameOKT_rec hg hh0 hh1 Bd hBd).frameOK ?_⟩
  have hv0 : PolyB sz (fun v : Fin (n + 1) → Word => (v 0).length) :=
    PolyB.of_le (fun v => length_le_sz v 0)
  have hszt : PolyB sz (fun v : Fin (n + 1) → Word => sz (Fin.tail v)) :=
    PolyB.of_le (fun v => by rw [sz_tail v]; omega)
  have hQp : PolyB sz Q := PolyB.self.add one_le_sz ((PolyB.const 2).mul (PolyB.self.cmulpow AL dL))
  have hBdp : PolyB sz Bd := (hQp.cmulpow A0 d0).add one_le_sz (hQp.cmulpow A1 d1)
  have hrec : PolyB sz (fun v : Fin (n + 1) → Word =>
      (recNotation g h₀ h₁ (v 0) (Fin.tail v)).length) :=
    (PolyB.self.cmulpow AL dL).mono (fun v => hacc v (v 0) le_rfl)
  exact (((((PolyB.const 2).mul hv0).add one_le_sz (PolyB.const 1)).add one_le_sz
    (hszt.cmulpow Ag dg)).add one_le_sz
    ((hv0.mul (hBdp.add one_le_sz (PolyB.const 2))).add one_le_sz (PolyB.const 1))).add one_le_sz
    (((PolyB.const 4).mul hrec).add one_le_sz (PolyB.const 2))

/-! ## Main induction -/

/-- Every Cobham function has a polynomial-time frame compilation. -/
theorem cobham_frame {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    ∃ K A d, FrameOK f K A d := by
  induction hf with
  | proj i => exact frameOK_proj i
  | empty => exact frameOK_empty
  | bit b => exact frameOK_bit b
  | smash => exact frameOK_smash
  | @comp m n f gs hf hgs ihf ihgs =>
    obtain ⟨Kf, Af, df, hF⟩ := ihf
    choose Kg Ag dg hG using ihgs
    obtain ⟨Af', df', hF'⟩ := callOK_of_frameOK hF (cobham_len hf)
    have hG' := fun i => callOK_of_frameOK (hG i) (cobham_len (hgs i))
    choose Ag' dg' hG'' using hG'
    exact frameOK_comp hF' hG'' (fun i => cobham_len (hgs i))
  | @boundedRec n g h₀ h₁ j hg hh₀ hh₁ hj hb ihg ihh₀ ihh₁ ihj =>
    obtain ⟨Kg, Ag, dg, hG⟩ := ihg
    obtain ⟨K0, A0, d0, hH0⟩ := ihh₀
    obtain ⟨K1, A1, d1, hH1⟩ := ihh₁
    obtain ⟨Ag', dg', hG'⟩ := callOK_of_frameOK hG (cobham_len hg)
    obtain ⟨A0', d0', hH0'⟩ := callOK_of_frameOK hH0 (cobham_len hh₀)
    obtain ⟨A1', d1', hH1'⟩ := callOK_of_frameOK hH1 (cobham_len hh₁)
    exact frameOK_rec hG' hH0' hH1' (cobham_len hj) hb

/-- Every Cobham function has a polynomial-time call compilation. -/
theorem cobham_callOK {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    ∃ K A d, CallOK f K A d := by
  obtain ⟨K, A, d, h⟩ := cobham_frame hf
  obtain ⟨A', d', h'⟩ := callOK_of_frameOK h (cobham_len hf)
  exact ⟨_, A', d', h'⟩

end RM
end HiraharaNanashima
