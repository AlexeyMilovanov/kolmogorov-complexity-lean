/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegCobhamIO

/-!
# Cobham's function algebra compiled to register machines

`FramePre n K fb regs`: the frame at base `fb` has its `n` inputs in registers
`fb, …, fb+n-1`, an empty output register `fb+n`, and `K` empty scratch registers
`fb+n+1, …, fb+n+K`; all of them exist.

Proof structure (helper files):
* `RegCobhamPoly`: polynomial bounds `PolyB` and the output-length bound `cobham_len`;
* `RegCobhamSeq`: sequencing (`seq`, `seqN`), `setRange`, the `pushTrue` loop and the
  generic dispatch loop `loopCode`/`loop_reach`;
* `RegCobhamCall`: `FrameOK`/`CallOK` and the call wrapper `callOK_of_frameOK`
  (copy arguments into a frame, run, move the result out, clear);
* `RegCobhamBase`, `RegCobhamComp`, `RegCobhamRec`: the cases of the induction and the
  main theorem `cobham_frame`;
* `RegCobhamIO`: reading the program stream and emitting a register.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- Precondition of a frame at base `fb`: the registers `fb + n, …, fb + n + K` (the output
register and `K` scratch registers) exist and are empty. -/
def FramePre (n K fb : ℕ) (regs : List Word) : Prop :=
  fb + n + 1 + K ≤ regs.length ∧ ∀ i, fb + n ≤ i → i < fb + n + 1 + K → regs.getD i [] = []

/-- The `n` arguments held in the registers `fb, …, fb + n - 1` of a frame at base `fb`
(a missing register counts as the empty word). -/
def frameArgs (n fb : ℕ) (regs : List Word) : Fin n → Word := fun i => regs.getD (fb + i) []

/-- Output length of a Cobham function is polynomially bounded. -/
theorem cobham_length_bound {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    ∃ A d : ℕ, ∀ v, (f v).length ≤ A * (∑ i, (v i).length + 1) ^ d := by
  obtain ⟨A, d, h⟩ := cobham_len hf
  exact ⟨A, d, h⟩

/-- Every Cobham function is computed in polynomial time by a register-machine fragment
working in a frame; all other registers, cursors and the output are unchanged. -/
theorem cobham_compile {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    ∃ K A d : ℕ, ∀ fb : ℕ, ∃ gen : ℕ → List Instr, (∀ b b', (gen b).length = (gen b').length) ∧
      ∀ (P : List Instr) (base : ℕ), Placed P base (gen base) →
        ∀ (s : StreamInputs) (x : Cfg), x.pc = base → x.stopped = false → FramePre n K fb x.regs →
          Reach P s x { x with
              pc := base + (gen base).length
              regs := x.regs.set (fb + n) (f (frameArgs n fb x.regs)) }
            (A *(∑ i : Fin n, (x.regs.getD (fb + i) []).length + 1) ^ d) := by
  obtain ⟨K, A, d, h⟩ := cobham_frame hf
  exact ⟨K, A, d, h⟩

/-- Convenient call: arguments in arbitrary registers below `fb`, result into register
`out < fb` (whose previous content is discarded), scratch frame at `fb` of size `K`. -/
theorem cobham_call {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    ∃ K A d : ℕ, ∀ (args : Fin n → ℕ) (out fb : ℕ), (∀ i, args i < fb) → out < fb →
      ∃ gen : ℕ → List Instr, (∀ b b', (gen b).length = (gen b').length) ∧
      ∀ (P : List Instr) (base : ℕ), Placed P base (gen base) →
        ∀ (s : StreamInputs) (x : Cfg), x.pc = base → x.stopped = false →
          fb + K ≤ x.regs.length → (∀ i, fb ≤ i → i < fb + K → x.regs.getD i [] = []) →
          Reach P s x { x with
              pc := base + (gen base).length
              regs := x.regs.set out (f (fun i => x.regs.getD (args i) [])) }
            (A * (∑ i : Fin n, (x.regs.getD (args i) []).length +
              (x.regs.getD out []).length + 1) ^ d) := by
  obtain ⟨K, A, d, h⟩ := cobham_callOK hf
  exact ⟨K, A, d, h⟩

/-- A polynomial-time word function as a halting stream machine reading its input from the
program stream (this is exactly `close_helper_rejection_FP_implementation`). -/
theorem fp_stream_machine (f : Word → Word) (hf : f ∈ Complexity.FP) :
    ∃ M : StreamMachine, ∃ A d : ℕ, 0 < A ∧ 1 ≤ d ∧
      ∀ (w : Word) (T : ℕ), A*(w.length+1)^d ≤ T →
        ∀ R : Bits T, (streamInterface M).rEval T w [] R = some (f w) := by
  have hcob : Complexity.Cobham (fun v : Fin 1 → Word => f (v 0)) :=
    Complexity.FP_subset_CobhamFP hf
  obtain ⟨K, A, d, hcall⟩ := cobham_call hcob
  obtain ⟨gen, -, hspec⟩ := hcall (fun _ => 0) 1 2 (fun _ => by omega) (by omega)
  obtain ⟨AL, dL, hAL⟩ := cobham_length_bound hcob
  -- the program: read the input into register 0, call `f` into register 1, emit, halt
  set L := (gen 6).length with hL
  let P : List Instr := [.program 3 1 2, .push 1 false 0, .push 1 true 0] ++ moveRevCode 1 0 3 ++
    gen 6 ++ [.pop 1 (6 + L + 3) (6 + L + 1) (6 + L + 2), .emit false (6 + L),
      .emit true (6 + L), .halt]
  have hPall : Placed P 0 P := fun i hi => by simp
  have hPh := hPall.left.left.left
  have hP0 : P[0]? = some (.program 3 1 2) := by simpa using hPh 0 (by simp)
  have hP1 : P[1]? = some (.push 1 false 0) := by simpa using hPh 1 (by simp)
  have hP2 : P[2]? = some (.push 1 true 0) := by simpa using hPh 2 (by simp)
  have hPmr : Placed P 3 (moveRevCode 1 0 3) := hPall.left.left.right.shift (by simp)
  have hPgen : Placed P 6 (gen 6) := hPall.left.right.shift (by simp [moveRevCode])
  have htail : 0 + ([Instr.program 3 1 2, .push 1 false 0, .push 1 true 0] ++ moveRevCode 1 0 3 ++
      gen 6).length = 6 + L := by simp [moveRevCode, L]; omega
  have hPt := hPall.right.shift htail
  have hpop : P[6 + L]? = some (.pop 1 (6 + L + 3) (6 + L + 1) (6 + L + 2)) := by
    simpa using hPt 0 (by simp)
  have he0 : P[6 + L + 1]? = some (.emit false (6 + L)) := by simpa using hPt 1 (by simp)
  have he1 : P[6 + L + 2]? = some (.emit true (6 + L)) := by simpa using hPt 2 (by simp)
  have hhalt : P[6 + L + 3]? = some .halt := by simpa using hPt 3 (by simp)
  -- the time bound
  have hfw : ∀ w : Word, (f w).length ≤ AL * (w.length + 1) ^ dL := fun w => by
    simpa using hAL (fun _ => w)
  let Tt : Word → ℕ := fun w => (2 * w.length + 1) + (2 * w.length + 1) + A * (w.length + 1) ^ d +
    (2 * (f w).length + 1) + 1
  have hTt : PolyB (fun w : Word => w.length + 1) Tt := by
    have hS : ∀ w : Word, 1 ≤ w.length + 1 := fun w => by omega
    have hw : PolyB (fun w : Word => w.length + 1) (fun w => w.length) :=
      PolyB.of_le (fun w => by omega)
    have hf' : PolyB (fun w : Word => w.length + 1) (fun w => (f w).length) := ⟨AL, dL, hfw⟩
    have t1 : PolyB (fun w : Word => w.length + 1) (fun w => 2 * w.length + 1) :=
      ((PolyB.const 2).mul hw).add hS (PolyB.const 1)
    exact (((t1.add hS t1).add hS (PolyB.self.cmulpow A d)).add hS
      (((PolyB.const 2).mul hf').add hS (PolyB.const 1))).add hS (PolyB.const 1)
  obtain ⟨C, D, hCD⟩ := hTt
  refine ⟨compile P 0 (2 + K), 8 * (C + 1), D + 1, by omega, by omega, ?_⟩
  intro w T hT R
  let s : StreamInputs := ⟨fun i => w[i]?, [], seedStream R⟩
  -- the run
  let c0 := init 0 (2 + K)
  have hc0 : c0.regs = List.replicate (2 + K) [] := rfl
  have hrep : ∀ i, (List.replicate (2 + K) ([] : Word)).getD i [] = [] := fun i => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have h1 := read_reach (s := s) (w := w) (fun i => rfl) hP0 hP1 hP2 w c0 rfl rfl
    (by simp [c0, init]; omega) (by simp [c0, init])
  let c1 : Cfg := { c0 with
    pc := 3
    programCursor := c0.programCursor + w.length + 1
    regs := c0.regs.set 1 (w.reverse ++ c0.regs.getD 1 []) }
  have hc1 : c1.regs.getD 1 [] = w.reverse := by
    simp only [c1, hc0, hrep, List.append_nil]; rw [getD_set_same _ _ _ (by simp; omega)]
  have hc1' : c1.regs.getD 0 [] = [] := by
    simp only [c1, hc0]; rw [getD_set_ne _ _ _ _ (by omega), hrep]
  have h2 := moveRev_spec (s := s) hPmr (by omega) (c1.regs.getD 1 []) c1 rfl rfl
    (by simp [c1, c0, init]; omega) (by simp [c1, c0, init]) rfl
  let c2 : Cfg := { c1 with
    pc := 3 + 3
    regs := (c1.regs.set 1 []).set 0 ((c1.regs.getD 1 []).reverse ++ c1.regs.getD 0 []) }
  have hc2len : c2.regs.length = 2 + K := by simp [c2, c1, c0, init]
  have hc20 : c2.regs.getD 0 [] = w := by
    simp only [c2]; rw [getD_set_same _ _ _ (by simp [c1, c0, init]), hc1, hc1']; simp
  have hc21 : c2.regs.getD 1 [] = [] := by
    simp only [c2]
    rw [getD_set_ne _ _ _ _ (by omega), getD_set_same _ _ _ (by simp [c1, c0, init]; omega)]
  have hc2e : ∀ i, 2 ≤ i → i < 2 + K → c2.regs.getD i [] = [] := fun i hi1 hi2 => by
    simp only [c2, c1, hc0]
    rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
      getD_set_ne _ _ _ _ (by omega), hrep]
  have h3 := hspec P 6 hPgen s c2 rfl rfl (by omega) hc2e
  let c3 : Cfg := { c2 with pc := 6 + L, regs := c2.regs.set 1 (f (c2.regs.getD 0 [])) }
  have hc31 : c3.regs.getD 1 [] = f w := by
    simp only [c3]; rw [getD_set_same _ _ _ (by omega), hc20]
  have h4 := emit_reach (s := s) hpop he0 he1 (c3.regs.getD 1 []) c3 rfl rfl rfl
  let c4 : Cfg := { c3 with
    pc := 6 + L + 3
    regs := c3.regs.set 1 []
    output := c3.output ++ c3.regs.getD 1 [] }
  have h5 := reach_ins (s := s) (x := c4) rfl rfl hhalt
  obtain ⟨t, ht, hrun⟩ := (((h1.trans h2).trans h3).trans h4).trans h5
  have hstop : (run P s t (init 0 (2 + K))).stopped = true := by rw [hrun]; rfl
  have hout : (run P s t (init 0 (2 + K))).output = f w := by
    rw [hrun]; change c3.output ++ c3.regs.getD 1 [] = f w
    rw [hc31]; rfl
  have htime : t ≤ Tt w := by
    refine ht.trans (le_of_eq ?_)
    simp only [Tt, hc1, List.length_reverse, hc20, hc21, hc31, Finset.univ_unique,
      Finset.sum_singleton, List.length_nil, Nat.add_zero]
  have h8 : 8 * t ≤ T := by
    have e1 := hCD w
    have e2 : (w.length + 1) ^ D ≤ (w.length + 1) ^ (D + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : C * (w.length + 1) ^ D ≤ (C + 1) * (w.length + 1) ^ (D + 1) :=
      Nat.mul_le_mul (by omega) e2
    have e4 : 8 * (C * (w.length + 1) ^ D) ≤ 8 * ((C + 1) * (w.length + 1) ^ (D + 1)) :=
      Nat.mul_le_mul_left _ e3
    calc 8 * t ≤ 8 * (C * (w.length + 1) ^ D) := Nat.mul_le_mul_left _ (htime.trans e1)
      _ ≤ 8 * ((C + 1) * (w.length + 1) ^ (D + 1)) := e4
      _ = 8 * (C + 1) * (w.length + 1) ^ (D + 1) := by ring
      _ ≤ T := hT
  rw [compile_rEval P 0 (2 + K) w [] T R t hstop h8, hout]

end RM
end HiraharaNanashima
