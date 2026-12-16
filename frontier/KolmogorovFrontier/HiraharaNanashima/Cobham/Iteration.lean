/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham.Closure

/-!
# Bounded iteration and the loop step in Cobham's algebra

The statements follow the library Complexitylib, where these facts about `FP` were proved by
Turing machines; here they are proved inside Cobham's algebra.

## Main results

- `Cobham.iterate_mem_FP` — bounded iteration of a function of `FP`: a limited recursion on
  notation along a ruler, clamped to the width that the hypothesis provides
- `Cobham.loopStep_mem_FP` — one iteration of the clamped loop of `recFoldClamp`
-/


public section

namespace HiraharaNanashima

namespace Complexity

namespace Cobham

/-- Applying a function of `FP` to a member of the algebra of any arity. -/
private theorem comp_fp_cobham {n : ℕ} {f : List Bool → List Bool}
    {g : (Fin n → List Bool) → List Bool} (hf : f ∈ FP) (hg : Cobham g) :
    Cobham fun v : Fin n → List Bool => f (g v) :=
  (Cobham.comp hf fun _ : Fin 1 => hg).of_eq fun _ => rfl

/-- Iterating a step that is clamped to a width does not change the first `n` iterates when
none of them exceeds the width. -/
private theorem clamped_iterate_eq {F : List Bool → List Bool} {w : ℕ} {a : List Bool}
    {N : ℕ} (hbound : ∀ n ≤ N, (F^[n] a).length ≤ w) :
    ∀ n ≤ N, (fun s => (F s).take w)^[n] a = F^[n] a := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact List.take_of_length_le (by
        rw [← Function.iterate_succ_apply' F n a]
        exact hbound (n + 1) hn)

/-- The iterates of a step clamped to a width stay within the width, except possibly the
starting value. -/
private theorem clamped_iterate_length_le {F : List Bool → List Bool} {w : ℕ} {a : List Bool}
    (h0 : a.length ≤ w) (n : ℕ) : ((fun s => (F s).take w)^[n] a).length ≤ w := by
  cases n with
  | zero => exact h0
  | succ n =>
      rw [Function.iterate_succ_apply']
      exact List.length_take_le _ _

/-- **`FP` is closed under bounded iteration**: a function of `FP` applied as many times as
a ruler of `FP` is long, when every iterate that is used fits in a width of `FP`. This is a
limited recursion on notation along the ruler, whose step is clamped to the width. -/
theorem iterate_mem_FP {F init ruler width : List Bool → List Bool}
    (hF : F ∈ FP) (hinit : init ∈ FP) (hruler : ruler ∈ FP) (hwidth : width ∈ FP)
    (hbound : ∀ z, ∀ n ≤ (ruler z).length,
      (F^[n] (init z)).length ≤ (width z).length) :
    (fun z => F^[(ruler z).length] (init z)) ∈ FP := by
  have hstep : Cobham fun w : Fin 2 → List Bool => (F (w 0)).take (width (w 1)).length :=
    takeFn (comp_fp_cobham hwidth (.proj 1)) (comp_fp_cobham hF (.proj 0))
  have hinit' : Cobham fun v : Fin 1 → List Bool => init (v 0) := hinit
  have hj : Cobham fun w : Fin 2 → List Bool => width (w 1) := comp_fp_cobham hwidth (.proj 1)
  have hiter := iterFn (n := 1) (e := fun v : Fin 1 → List Bool => init (v 0))
    (f := fun w : Fin 2 → List Bool => (F (w 0)).take (width (w 1)).length)
    (j := fun w : Fin 2 → List Bool => width (w 1)) hinit' hstep hj
    (fun (c : List Bool) (v : Fin 1 → List Bool) =>
      clamped_iterate_length_le (F := F) (hbound (v 0) 0 (Nat.zero_le _)) c.length)
  have hruler' : Cobham fun v : Fin 1 → List Bool => ruler (v 0) := hruler
  change Cobham fun v : Fin 1 → List Bool => F^[(ruler (v 0)).length] (init (v 0))
  refine (comp₂ (n := 1) hiter hruler' (.proj 0)).of_eq fun v => ?_
  exact clamped_iterate_eq (hbound (v 0)) _ le_rfl

/-- **The step of the loop is in `FP`.** -/
theorem loopStep_mem_FP {A B : List Bool → List Bool} (hA : A ∈ FP) (hB : B ∈ FP) :
    loopStep A B ∈ FP := by
  have hfst : pairFst ∈ FP := fstBlock_mem_FP
  have hsnd : pairSnd ∈ FP := sndBlock_mem_FP
  have hcomp₁ : ∀ {g : List Bool → List Bool}, g ∈ FP →
      (fun v => pairFst (g v)) ∈ FP := fun hg => by
    exact mem_FP_comp hg hfst
  have hcomp₂ : ∀ {g : List Bool → List Bool}, g ∈ FP →
      (fun v => pairSnd (g v)) ∈ FP := fun hg => by
    exact mem_FP_comp hg hsnd
  have hP : (fun v : List Bool => pairFst v) ∈ FP := hfst
  have hR : (fun v : List Bool => pairFst (pairFst v)) ∈ FP := hcomp₁ hP
  have hW : (fun v : List Bool => pairFst (pairSnd (pairFst v))) ∈ FP :=
    hcomp₁ (hcomp₂ hP)
  have hs : (fun v : List Bool => pairSnd (pairSnd (pairFst v))) ∈ FP :=
    hcomp₂ (hcomp₂ hP)
  have ht : (fun v : List Bool => pairFst (pairSnd v)) ∈ FP := hcomp₁ hsnd
  have ha : (fun v : List Bool => pairSnd (pairSnd v)) ∈ FP := hcomp₂ hsnd
  have hrev : ∀ {g : List Bool → List Bool}, g ∈ FP →
      (fun v => (g v).reverse) ∈ FP := fun hg => by
    exact mem_FP_comp hg reverse_mem_FP
  have hcons : (fun v : List Bool => false :: pairFst (pairSnd v)) ∈ FP := by
    exact mem_FP_comp ht (cons_mem_FP false)
  have ht' : (fun v : List Bool =>
      (takeLen (pair (false :: pairFst (pairSnd v))
        (pairSnd (pairSnd (pairFst v))).reverse)).reverse) ∈ FP := by
    refine hrev ?_
    have := takeLenFn_mem_FP hcons (hrev hs)
    simpa [takeLen_pair] using this
  have hX : (fun v : List Bool =>
      pair (pair (pairFst (pairSnd (pairFst v))) (pairSnd (pairSnd v)))
        (pairFst (pairSnd v))) ∈ FP := pairFn_mem_FP (pairFn_mem_FP hW ha) ht
  have hsel := selectHeadFn_mem_FP ht'
    (by simpa [Function.comp] using mem_FP_comp hX hB)
    (by simpa [Function.comp] using mem_FP_comp hX hA)
  have hacc : (fun v : List Bool => takeLen (pair (pairFst (pairFst v))
      (selectHead ((takeLen (pair (false :: pairFst (pairSnd v))
          (pairSnd (pairSnd (pairFst v))).reverse)).reverse)
        (B (pair (pair (pairFst (pairSnd (pairFst v))) (pairSnd (pairSnd v)))
            (pairFst (pairSnd v))))
        (A (pair (pair (pairFst (pairSnd (pairFst v))) (pairSnd (pairSnd v)))
            (pairFst (pairSnd v))))))) ∈ FP := by
    have := takeLenFn_mem_FP hR hsel
    simpa [takeLen_pair, Function.comp] using this
  have hall := pairFn_mem_FP (pairFn_mem_FP hR (pairFn_mem_FP hW hs))
    (pairFn_mem_FP ht' hacc)
  exact hall

end Cobham

end Complexity

end HiraharaNanashima
