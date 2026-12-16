/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegCobhamSeq

/-!
# Frame specifications and calls

`FrameOK f K A d` is the frame-based compilation property of `cobham_compile` (inputs in
registers `fb, …, fb+n-1`, output into the empty register `fb+n`, `K` empty scratch
registers above). `CallOK f K A d` is the call property of `cobham_call` (arguments in
arbitrary registers below `fb`, result into `out < fb`, empty scratch frame of size `K`
at `fb`). `callOK_of_frameOK` turns the former into the latter: copy the arguments into
the frame, run the frame code, clear `out`, move the result into `out`, clear the copies.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- Frame-based compilation of `f` (the body of `cobham_compile`). -/
def FrameOK {n : ℕ} (f : (Fin n → Word) → Word) (K A d : ℕ) : Prop :=
  ∀ fb : ℕ, ∃ gen : ℕ → List Instr, LenInv gen ∧
    ∀ (P : List Instr) (base : ℕ), Placed P base (gen base) →
      ∀ (s : StreamInputs) (x : Cfg), x.pc = base → x.stopped = false →
        (fb + n + 1 + K ≤ x.regs.length ∧
          ∀ i, fb + n ≤ i → i < fb + n + 1 + K → x.regs.getD i [] = []) →
        Reach P s x { x with pc := base + (gen base).length,
                             regs := x.regs.set (fb + n) (f (fun i => x.regs.getD (fb + i) [])) }
          (A * (∑ i : Fin n, (x.regs.getD (fb + i) []).length + 1) ^ d)

/-- Call-based compilation of `f` (the body of `cobham_call`). -/
def CallOK {n : ℕ} (f : (Fin n → Word) → Word) (K A d : ℕ) : Prop :=
  ∀ (args : Fin n → ℕ) (out fb : ℕ), (∀ i, args i < fb) → out < fb →
    ∃ gen : ℕ → List Instr, LenInv gen ∧
    ∀ (P : List Instr) (base : ℕ), Placed P base (gen base) →
      ∀ (s : StreamInputs) (x : Cfg), x.pc = base → x.stopped = false →
        fb + K ≤ x.regs.length → (∀ i, fb ≤ i → i < fb + K → x.regs.getD i [] = []) →
        Reach P s x { x with pc := base + (gen base).length,
                             regs := x.regs.set out (f (fun i => x.regs.getD (args i) [])) }
          (A * (∑ i : Fin n, (x.regs.getD (args i) []).length +
            (x.regs.getD out []).length + 1) ^ d)

/-! ## Calls -/

/-- The `k`-th argument register (`0` out of range). -/
def argN {n : ℕ} (args : Fin n → ℕ) (k : ℕ) : ℕ := if h : k < n then args ⟨k, h⟩ else 0

/-- On an index `i : Fin n`, `argN args` agrees with `args`. -/
theorem argN_fin {n : ℕ} (args : Fin n → ℕ) (i : Fin n) : argN args i = args i := by
  simp [argN]

/-- Call code: copy the arguments into the frame at `fb`, run the frame code `gen`, clear
`out`, move the result into `out`, clear the copies. Temporary register: `fb+n+1+K`. -/
def callCode {n : ℕ} (args : Fin n → ℕ) (out fb K : ℕ) (gen : ℕ → List Instr) :
    ℕ → List Instr :=
  seq (seqN (fun k => copyCode (argN args k) (fb + k) (fb + n + 1 + K)) n)
    (seq gen (seq (clearCode out) (seq (moveCode (fb + n) out (fb + n + 1 + K))
      (seqN (fun k => clearCode (fb + k)) n))))

/-- The length of `callCode` depends only on the base address, given that `gen` has this
property. -/
theorem LenInv.callCode {n : ℕ} (args : Fin n → ℕ) (out fb K : ℕ) {gen : ℕ → List Instr}
    (hgen : LenInv gen) : LenInv (callCode args out fb K gen) :=
  (LenInv.seqN (fun _ => LenInv.copyCode _ _ _) n).seq
    (hgen.seq ((LenInv.clearCode out).seq ((LenInv.moveCode _ _ _).seq
      (LenInv.seqN (fun _ => LenInv.clearCode _) n))))

/-- A frame-compiled function with polynomially bounded output length is call-compiled,
with a frame of `n + 2 + K` scratch registers and a polynomial time bound. -/
theorem callOK_of_frameOK {n : ℕ} {f : (Fin n → Word) → Word} {K A d : ℕ}
    (hF : FrameOK f K A d) (hL : PolyB sz (fun v => (f v).length)) :
    ∃ A' d', CallOK f (n + 2 + K) A' d' := by
  let S : (Fin n → Word) × Word → ℕ := fun p => ∑ i, (p.1 i).length + p.2.length + 1
  have hS : ∀ p, 1 ≤ S p := fun p => by simp only [S]; omega
  have hv : ∀ (i : Fin n) p, (p.1 i).length ≤ S p := fun i p => by
    have := length_le_sum p.1 i; simp only [S]; omega
  have hsz : ∀ p, sz p.1 ≤ S p := fun p => by simp only [S, sz]; omega
  have hE : PolyB S (fun p => ∑ i, (5 * (p.1 i).length + 2) + A * sz p.1 ^ d +
      (p.2.length + 1) + (4 * (f p.1).length + 2) + ∑ i, ((p.1 i).length + 1)) := by
    have t1 : PolyB S (fun p => ∑ i, (5 * (p.1 i).length + 2)) :=
      PolyB.sum hS Finset.univ _ (fun i _ => ((PolyB.const 7).mul PolyB.self).mono (fun p => by
        have := hv i p; have := hS p; omega))
    have t2 : PolyB S (fun p => A * sz p.1 ^ d) := (PolyB.of_le hsz).cmulpow A d
    have t3 : PolyB S (fun p => p.2.length + 1) := PolyB.of_le (fun p => by simp only [S]; omega)
    have t4 : PolyB S (fun p => 4 * (f p.1).length + 2) := by
      have : PolyB S (fun p => (f p.1).length) :=
        PolyB.comp (fun p : (Fin n → Word) × Word => p.1) hL (PolyB.of_le hsz)
      exact ((PolyB.const 4).mul this).add hS (PolyB.const 2)
    have t5 : PolyB S (fun p => ∑ i, ((p.1 i).length + 1)) :=
      PolyB.sum hS Finset.univ _ (fun i _ => ((PolyB.const 2).mul PolyB.self).mono (fun p => by
        have := hv i p; have := hS p; omega))
    exact (((t1.add hS t2).add hS t3).add hS t4).add hS t5
  obtain ⟨A', d', hA'⟩ := hE
  refine ⟨A', d', ?_⟩
  intro args out fb hargs hout
  obtain ⟨gen, hgen, hspec⟩ := hF fb
  refine ⟨callCode args out fb K gen, LenInv.callCode args out fb K hgen, ?_⟩
  intro P base hP s x hpc hst hlen hempty
  apply Reach.start hpc
  have hargN : ∀ k < n, argN args k < fb := fun k hk => by
    simp only [argN, dite_eq_left hk]; exact hargs _
  generalize hrg : x.regs = rg at hlen hempty ⊢
  -- notation
  let tmp := fb + n + 1 + K
  let vals : ℕ → Word := fun k => rg.getD (argN args k) []
  let v : Fin n → Word := fun i => rg.getD (args i) []
  let o : Word := rg.getD out []
  have hvals : ∀ i : Fin n, vals i = v i := fun i => by simp only [vals, v, argN_fin]
  -- phase 1: copy the arguments
  let C := setRange rg fb vals n
  have hC : ∀ i, C.getD i [] = if fb ≤ i ∧ i < fb + n then vals (i - fb) else rg.getD i [] :=
    setRange_getD rg fb vals n (by omega)
  have hlenC : C.length = rg.length := by simp [C]
  have hP1 := Placed.seq_left hP
  have h1 := reach_seqN (fun k => copyCode (argN args k) (fb + k) tmp) P s x
    (fun k => setRange rg fb vals k) (fun k => 5 * (vals k).length + 2) n base hP1 (by
      intro k hk base' hP'
      have hk' := hargN k hk
      have hR := setRange_getD rg fb vals k (by omega)
      have hsrc : (setRange rg fb vals k).getD (argN args k) [] = vals k := by
        rw [hR, ite_eq_right (by omega)]
      have hdst : (setRange rg fb vals k).getD (fb + k) [] = [] := by
        rw [hR, ite_eq_right (by omega)]; exact hempty _ (by omega) (by omega)
      have htmp : (setRange rg fb vals k).getD tmp [] = [] := by
        rw [hR, ite_eq_right (by omega)]; exact hempty _ (by omega) (by omega)
      have hc := copy_reach (s := s) hP' (by omega) (by omega) (by omega) x hst
        (setRange rg fb vals k) (by simp; omega) (by simp; omega) (by simp; omega) htmp
      rw [hsrc, hdst, List.append_nil] at hc
      exact hc)
  -- phase 2: run the frame code
  have hCv : ∀ i : Fin n, C.getD (fb + i) [] = v i := fun i => by
    rw [hC, ite_eq_left (by omega), Nat.add_sub_cancel_left, hvals]
  have hP2 := (Placed.seq_right hP).seq_left
  let D1 := C.set (fb + n) (f v)
  have h2 := (hspec P _ hP2 s { x with pc := _, regs := C } rfl hst
    ⟨by simp [C]; omega, fun i hi1 hi2 => by
      simp only []; rw [hC, ite_eq_right (by omega)]; exact hempty i (by omega) (by omega)⟩).of_eq
    (cfg_upd_eq rfl (show _ = D1 by simp only [D1]; congr 2; funext i; exact hCv i))
  have h2' := h2.mono (le_of_eq (show _ = A * sz v ^ d by
    simp only [sz, hCv]))
  -- phase 3: clear `out`
  have hD1out : D1.getD out [] = o := by
    simp only [D1]; rw [getD_set_ne _ _ _ _ (by omega), hC, ite_eq_right (by omega)]
  have hP3 := ((Placed.seq_right hP).seq_right).seq_left
  have h3 := clear_reach (s := s) hP3 x hst D1
  rw [hD1out] at h3
  let D2 := D1.set out []
  -- phase 4: move the result into `out`
  have hD2fn : D2.getD (fb + n) [] = f v := by
    simp only [D2, D1]
    rw [getD_set_ne _ _ _ _ (by omega), getD_set_same _ _ _ (by omega)]
  have hD2out : D2.getD out [] = [] := by
    simp only [D2]; rw [getD_set_same _ _ _ (by simp [D1]; omega)]
  have hD2tmp : D2.getD tmp [] = [] := by
    simp only [D2, D1]
    rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega), hC,
      ite_eq_right (by omega)]
    exact hempty _ (by omega) (by omega)
  have hP4 := (((Placed.seq_right hP).seq_right).seq_right).seq_left
  have h4 := move_reach (s := s) hP4 (by omega) (by omega) (by omega) x hst D2
    (by simp [D2, D1, C]; omega) (by simp [D2, D1, C]; omega) (by simp [D2, D1, C]; omega) hD2tmp
  rw [hD2fn, hD2out, List.append_nil] at h4
  let D3 := (D2.set (fb + n) []).set out (f v)
  -- phase 5: clear the copies
  have hP5 := (((Placed.seq_right hP).seq_right).seq_right).seq_right
  have hD3 : ∀ k < n, D3.getD (fb + k) [] = vals k := fun k hk => by
    simp only [D3, D2, D1]
    rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega), hC,
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hlenD3 : D3.length = rg.length := by simp [D3, D2, D1, C]
  have h5 := reach_seqN (fun k => clearCode (fb + k)) P s x
    (fun k => setRange D3 fb (fun _ => []) k) (fun k => (vals k).length + 1) n _ hP5 (by
      intro k hk base' hP'
      have hR := setRange_getD D3 fb (fun _ => []) k (by omega) (fb + k)
      rw [ite_eq_right (by omega), hD3 k hk] at hR
      have hc := clear_reach (s := s) hP' x hst (setRange D3 fb (fun _ => []) k)
      rw [hR] at hc
      exact hc)
  -- assembly
  have hfinal : setRange D3 fb (fun _ => []) n = rg.set out (f v) := by
    apply list_eq_of_getD
    · simp [hlenD3]
    · intro i
      rw [setRange_getD _ _ _ _ (by omega)]
      simp only [D3, D2, D1, getD_set, List.length_set, hC, hlenC]
      split_ifs <;> first | rfl | omega | exact (hempty _ (by omega) (by omega)).symm
  have hall := reach_seq (c₁ := seqN (fun k => copyCode (argN args k) (fb + k) tmp) n)
    (c₂ := seq gen (seq (clearCode out) (seq (moveCode (fb + n) out tmp)
      (seqN (fun k => clearCode (fb + k)) n)))) h1
    (reach_seq (c₁ := gen) (c₂ := seq (clearCode out) (seq (moveCode (fb + n) out tmp)
      (seqN (fun k => clearCode (fb + k)) n))) h2'
    (reach_seq (c₁ := clearCode out) (c₂ := seq (moveCode (fb + n) out tmp)
      (seqN (fun k => clearCode (fb + k)) n)) h3
    (reach_seq (c₁ := moveCode (fb + n) out tmp) (c₂ := seqN (fun k => clearCode (fb + k)) n)
      h4 h5)))
  have eB1 : ∑ k ∈ Finset.range n, (5 * (vals k).length + 2) = ∑ i, (5 * (v i).length + 2) := by
    rw [Finset.sum_range]; simp only [hvals]
  have eB5 : ∑ k ∈ Finset.range n, ((vals k).length + 1) = ∑ i, ((v i).length + 1) := by
    rw [Finset.sum_range]; simp only [hvals]
  refine (hall.of_eq (cfg_upd_eq rfl hfinal)).mono ?_
  have hb := hA' (v, o)
  simp only [S] at hb
  rw [eB1, eB5]
  exact le_trans (by omega) hb

end RM
end HiraharaNanashima
