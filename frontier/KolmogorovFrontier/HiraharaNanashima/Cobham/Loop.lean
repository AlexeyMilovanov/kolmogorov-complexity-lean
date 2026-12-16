/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

/-
This file is a copy of a part of
`Complexitylib/Classes/P/Cobham/Internal.lean`
of the library Complexitylib (Apache 2.0 license; copyright and authors as stated above).
Changes with respect to the original: only the definitions `selectHead`, `recFold`,
`recFoldClamp`, `loopStepOn`, `loopStep` and the machine-independent lemmas about them are kept;
the declarations are placed in the namespace `HiraharaNanashima`; imports of that library are
replaced by imports of the copies in this directory.
-/

module
-- upstream: local-only (copy of a part of a file of Complexitylib; see the note above)
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Defs
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Pairing
public import KolmogorovFrontier.HiraharaNanashima.Cobham.TakeLen
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Vec

/-!
# The loop of the limited recursion on notation

The `boundedRec` case runs the recursion as a loop on *encoded* arguments:
`recFold A B e W s` threads a running suffix `t` of `s` and the running
accumulator `a` through the argument encoding `pair (pair W a) t`, which is
exactly `encodeVec (Fin.cons t (Fin.cons a w))` when `W = encodeVec w`.

A machine cannot run `recFold` as written: nothing stops the accumulator from
doubling in length at every iteration, so intermediate values would need
exponential space. `recFoldClamp` truncates every intermediate value to a
prescribed width, which makes the loop unconditionally polynomial-time; Cobham's
limited-recursion side condition is then exactly what shows the truncation never
fires (`recFoldClamp_eq_recFold`).

## Main definitions and results

- `Cobham.selectHead` — selection of one of two strings by the leading bit of a third
- `Cobham.recFold`, `Cobham.recFoldClamp` — the loop on encoded arguments, without and with clamp
- `Cobham.loopStep` — one iteration of the clamped loop, on the packed state
- `Cobham.loopStep_iterate` — the invariant of the clamped loop
- `Cobham.recFold_eq_recNotation` — on encoded arguments the loop computes `recNotation`
-/


@[expose] public section

namespace HiraharaNanashima

namespace Complexity

namespace Cobham

/-- Select `x` or `y` according to the leading bit of `s`; nothing when `s` is
empty. This is the only shape of value-dependent branching the algebra's loop
needs. -/
def selectHead (s x y : List Bool) : List Bool :=
  if s.head? = some true then x else if s.head? = some false then y else []

/-- The recursion-on-notation loop on encoded arguments: fold the bit-selected
step functions `A` (bit `false`) and `B` (bit `true`) over `s`, threading the
running suffix and accumulator through the argument encoding. -/
def recFold (A B : List Bool → List Bool) (e W : List Bool) :
    List Bool → List Bool
  | [] => e
  | b :: t => (bif b then B else A) (pair (pair W (recFold A B e W t)) t)

/-- `recFold` with every intermediate value truncated to `bound` bits. This is
the loop a machine can actually run: each iteration's state is length-bounded,
so the whole loop takes polynomial time. -/
def recFoldClamp (A B : List Bool → List Bool) (bound : ℕ) (e W : List Bool) :
    List Bool → List Bool
  | [] => e.take bound
  | b :: t =>
      ((bif b then B else A)
        (pair (pair W (recFoldClamp A B bound e W t)) t)).take bound

/-- One iteration of the clamped loop, on the loop's components. -/
def loopStepOn (A B : List Bool → List Bool) (R W s t a : List Bool) : List Bool :=
  pair (pair R (pair W s))
    (pair ((takeLen (pair (false :: t) s.reverse)).reverse)
      (takeLen (pair R
        (selectHead ((takeLen (pair (false :: t) s.reverse)).reverse)
          (B (pair (pair W a) t)) (A (pair (pair W a) t))))))

/-- One iteration of the clamped loop, on the packed state. -/
def loopStep (A B : List Bool → List Bool) (v : List Bool) : List Bool :=
  loopStepOn A B (pairFst (pairFst v)) (pairFst (pairSnd (pairFst v)))
    (pairSnd (pairSnd (pairFst v))) (pairFst (pairSnd v)) (pairSnd (pairSnd v))

/-- `loopStep` on a packed state is `loopStepOn` on its components. -/
@[simp] theorem loopStep_pair (A B : List Bool → List Bool) (R W s t a : List Bool) :
    loopStep A B (pair (pair R (pair W s)) (pair t a)) = loopStepOn A B R W s t a := by
  simp [loopStep]

/-- **The loop's invariant.** After `m` iterations the state holds the suffix
`s.drop (|s| - m)` and the clamped fold over it. -/
theorem loopStep_iterate {A B : List Bool → List Bool} (R W s e : List Bool) :
    ∀ m ≤ s.length,
      (loopStep A B)^[m]
          (pair (pair R (pair W s)) (pair [] (e.take R.length)))
        = pair (pair R (pair W s))
            (pair (s.drop (s.length - m))
              (recFoldClamp A B R.length e W (s.drop (s.length - m)))) := by
  intro m
  induction m with
  | zero => intro _; simp [recFoldClamp]
  | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (by omega), loopStep_pair, loopStepOn]
      have hlt : s.length - (m + 1) < s.length := by omega
      have hdrop : s.drop (s.length - (m + 1))
          = s[s.length - (m + 1)] :: s.drop (s.length - m) := by
        rw [List.drop_eq_getElem_cons hlt,
          show s.length - (m + 1) + 1 = s.length - m from by omega]
      have hnext : (takeLen (pair (false :: s.drop (s.length - m)) s.reverse)).reverse
          = s.drop (s.length - (m + 1)) := by
        rw [takeLen_pair, List.length_cons, List.length_drop,
          show s.length - (s.length - m) + 1 = s.length - (s.length - (m + 1)) from by omega,
          ← List.reverse_drop, List.reverse_reverse]
      rw [hnext, hdrop, recFoldClamp]
      congr 2
      rw [takeLen_pair, selectHead]
      cases hb : s[s.length - (m + 1)] <;> simp

/-- The clamp really clamps. -/
theorem recFoldClamp_length_le (A B : List Bool → List Bool) (bound : ℕ)
    (e W s : List Bool) : (recFoldClamp A B bound e W s).length ≤ bound := by
  cases s with
  | nil => simp [recFoldClamp]
  | cons b t => simp [recFoldClamp]

/-- Truncation is a no-op as soon as every intermediate value already fits. -/
theorem recFoldClamp_eq_recFold {A B : List Bool → List Bool} {bound : ℕ}
    {e W : List Bool} (s : List Bool)
    (hle : ∀ t : List Bool, t.length ≤ s.length →
      (recFold A B e W t).length ≤ bound) :
    recFoldClamp A B bound e W s = recFold A B e W s := by
  induction s with
  | nil =>
      change e.take bound = e
      exact List.take_of_length_le (hle [] (by simp))
  | cons b t ih =>
      have htail : recFoldClamp A B bound e W t = recFold A B e W t :=
        ih fun u hu => hle u (by simp only [List.length_cons]; omega)
      change ((bif b then B else A)
        (pair (pair W (recFoldClamp A B bound e W t)) t)).take bound = _
      rw [htail]
      exact List.take_of_length_le (hle (b :: t) le_rfl)

/-- On encoded arguments the loop computes recursion on notation: `recFold` over
the `FP` witnesses of `g`, `h₀`, `h₁` reproduces `recNotation`. -/
theorem recFold_eq_recNotation {n : ℕ} {g : (Fin n → List Bool) → List Bool}
    {h₀ h₁ : (Fin (n + 2) → List Bool) → List Bool}
    {G H₀ H₁ : List Bool → List Bool}
    (hG : ∀ u : Fin n → List Bool, G (encodeVec u) = g u)
    (hH₀ : ∀ u : Fin (n + 2) → List Bool, H₀ (encodeVec u) = h₀ u)
    (hH₁ : ∀ u : Fin (n + 2) → List Bool, H₁ (encodeVec u) = h₁ u)
    (w : Fin n → List Bool) (s : List Bool) :
    recFold H₀ H₁ (G (encodeVec w)) (encodeVec w) s = recNotation g h₀ h₁ s w := by
  -- The encoded step argument is exactly the vector `Fin.cons t (Fin.cons a w)`.
  have henc : ∀ (t a : List Bool),
      pair (pair (encodeVec w) a) t = encodeVec (Fin.cons t (Fin.cons a w)) := by
    intro t a
    rw [encodeVec_succ, encodeVec_succ]
    simp [Fin.tail_cons]
  induction s with
  | nil => exact hG w
  | cons b t ih =>
      change (bif b then H₁ else H₀)
        (pair (pair (encodeVec w) (recFold H₀ H₁ (G (encodeVec w)) (encodeVec w) t)) t)
        = _
      rw [ih, henc, recNotation_cons]
      cases b
      · simp only [Bool.cond_false]; exact hH₀ _
      · simp only [Bool.cond_true]; exact hH₁ _

end Cobham

end Complexity

end HiraharaNanashima
