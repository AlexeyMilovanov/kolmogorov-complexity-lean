/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham.Algebra
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Interface
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Loop
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Projections
public import KolmogorovFrontier.HiraharaNanashima.Cobham.TakeLen
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Vec

/-!
# Closure properties of `FP` in Cobham's algebra

The statements follow the library Complexitylib, where these facts about `FP` were proved by
Turing machines; here they are proved inside Cobham's algebra, from the toolkit of the module
`Cobham.Algebra` and the projections of the module `Cobham.Projections`.

## Main results

- `mem_FP_comp`, `constFn_mem_FP`, `Cobham.const_nil_mem_FP`, `Cobham.const_replicate_mem_FP`
- `Cobham.pairFn_mem_FP`, `Cobham.appendFn_mem_FP` — pairing and concatenation of functions
- `Cobham.mulLenFn_mem_FP`, `Cobham.takeLenFn_mem_FP`, `Cobham.selectHeadFn_mem_FP`
- `Cobham.encodeVec_mem`, `Cobham.assembleVec_mem_FP` — the tuple encoding
-/


public section

namespace HiraharaNanashima

namespace Complexity

/-- `FP` is closed under composition. -/
theorem mem_FP_comp {f g : List Bool → List Bool}
    (hf : f ∈ FP) (hg : g ∈ FP) : (g ∘ f) ∈ FP :=
  (Cobham.comp hg fun _ : Fin 1 => hf).of_eq fun _ => rfl

/-- Every constant function is in `FP`. -/
theorem constFn_mem_FP (c : List Bool) : (fun _ : List Bool => c) ∈ FP := Cobham.const c

namespace Cobham

/-- The constant empty string is in `FP`. -/
theorem const_nil_mem_FP : (fun _ : List Bool => ([] : List Bool)) ∈ FP := Cobham.empty

/-- Constants of any width are in `FP`. -/
theorem const_replicate_mem_FP (c : ℕ) :
    (fun _ : List Bool => List.replicate c false) ∈ FP := Cobham.const _

/-- Pairing two `FP` functions of the same input is in `FP`. -/
theorem pairFn_mem_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun z => pair (a z) (b z)) ∈ FP :=
  (comp₂ pairing ha hb).of_eq fun _ => rfl

/-- **`FP` is closed under concatenation.** -/
theorem appendFn_mem_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun z => a z ++ b z) ∈ FP :=
  Cobham.appendFn ha hb

/-- Emitting `|a z| · |b z|` copies of `false` is in `FP` when `a, b` are. -/
theorem mulLenFn_mem_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun z => List.replicate ((a z).length * (b z).length) false) ∈ FP :=
  (zeroBlockFn (comp₂ Cobham.smash ha hb)).of_eq fun _ => by simp [Complexity.smash]

/-- Truncating one `FP` value to another's length. -/
theorem takeLenFn_mem_FP {a b : List Bool → List Bool} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun z => (b z).take (a z).length) ∈ FP :=
  takeFn ha hb

private theorem selectHead_eq_caseBit (s x y : List Bool) :
    selectHead s x y = caseBit s x y := by
  cases s with
  | nil => rfl
  | cons b s => cases b <;> rfl

/-- **Selecting between two `FP` values by a bit is in `FP`.** -/
theorem selectHeadFn_mem_FP {f a b : List Bool → List Bool}
    (hf : f ∈ FP) (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun z => selectHead (f z) (a z) (b z)) ∈ FP :=
  (comp₃ dispatch hf ha hb).of_eq fun _ => by simp [selectHead_eq_caseBit]

/-- The nested tuple encoding is a Cobham function at every fixed arity. -/
theorem encodeVec_mem {n : ℕ} : Cobham (@encodeVec n) := by
  induction n with
  | zero =>
      exact Cobham.empty.of_eq fun v => by simp
  | succ n ih =>
      have htail : Cobham fun v : Fin (n + 1) → List Bool => encodeVec (Fin.tail v) :=
        (Cobham.comp ih fun i : Fin n => Cobham.proj i.succ).of_eq fun v => rfl
      exact (comp₂ pairing htail (Cobham.proj 0)).of_eq fun v => by
        rw [encodeVec_succ]
        rfl

/-- Assembling an encoded vector out of `FP` component functions of a common input
is in `FP`. -/
theorem assembleVec_mem_FP {m : ℕ} (w : Fin m → (List Bool → List Bool))
    (hw : ∀ i, w i ∈ FP) :
    (fun z => encodeVec fun i => w i z) ∈ FP := by
  induction m with
  | zero =>
      have : (fun z : List Bool => encodeVec fun i : Fin 0 => w i z)
          = fun _ => [] := by funext z; rfl
      rw [this]; exact const_nil_mem_FP
  | succ m ih =>
      have htail : (fun z => encodeVec fun i : Fin m => Fin.tail w i z) ∈ FP :=
        ih (Fin.tail w) fun i => hw i.succ
      have h0 : w 0 ∈ FP := hw 0
      have hpair := pairFn_mem_FP htail h0
      have heq : (fun z => encodeVec fun i : Fin (m + 1) => w i z)
          = fun z => pair (encodeVec fun i : Fin m => Fin.tail w i z) (w 0 z) := by
        funext z; rw [encodeVec_succ]; rfl
      rw [heq]; exact hpair

/-- Every coordinate of an encoded vector is read by a function of `FP`. -/
private theorem exists_mem_FP_encodeVec_coordinate (n : ℕ) (i : Fin n) :
    ∃ g, g ∈ FP ∧ ∀ v : Fin n → List Bool, g (encodeVec v) = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
      induction i using Fin.cases with
      | zero => exact ⟨pairSnd, sndBlock_mem_FP, fun v => by simp⟩
      | succ j =>
          obtain ⟨g, hg, hgf⟩ := ih j
          refine ⟨g ∘ pairFst, mem_FP_comp fstBlock_mem_FP hg, fun v => ?_⟩
          have hj := hgf (Fin.tail v)
          simp only [Function.comp, encodeVec_succ, pairFst_pair]
          exact hj

/-- A function of Cobham's algebra is computed by a function of `FP` on the encoded vectors. -/
theorem exists_mem_FP_encodeVec {n : ℕ} {f : (Fin n → List Bool) → List Bool}
    (h : Cobham f) : ∃ g, g ∈ FP ∧ ∀ v, g (encodeVec v) = f v := by
  choose G hG hGf using exists_mem_FP_encodeVec_coordinate n
  refine ⟨fun z => f fun i => G i z, ?_, fun v => ?_⟩
  · exact (Cobham.comp h (gs := fun i => fun u : Fin 1 → List Bool => G i (u 0))
      (fun i => hG i)).of_eq fun _ => rfl
  · change f (fun i => G i (encodeVec v)) = f v
    congr 1
    funext i
    exact hGf i v

end Cobham

end Complexity

end HiraharaNanashima
