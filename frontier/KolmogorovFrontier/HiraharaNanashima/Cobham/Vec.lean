/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

/-
This file is a copy of
`Complexitylib/Classes/P/Cobham/Vec.lean`
of the library Complexitylib (Apache 2.0 license; copyright and authors as stated above).
Changes with respect to the original: the declarations are placed in the namespace
`HiraharaNanashima`; imports of that library are replaced by imports of the copies in this
directory; the definition `FPn`, which refers to the class `FP` of functions computable by
machines in polynomial time, is left out, and three imports of Mathlib that the
original received through that class are added.
-/

module
-- upstream: local-only (copy of a file of Complexitylib; see the note above)
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Defs
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Pairing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Fixed-arity inputs for Cobham's characterization

Complexity classes are defined for unary string functions, while Cobham's algebra is
inherently multi-arity. This module gives the bridge: `encodeVec` packs a fixed-arity
argument vector into one string, and `vectorLength` measures its unencoded size.

The nested pairing has an arity-dependent constant overhead. It is injective, and
for every fixed arity its encoded length is linear in `vectorLength`.

## Main definitions and results

- `Cobham.encodeVec` — nested-pairing tuple encoding, head component last
- `Cobham.vectorLength` — sum of the component lengths
- `Cobham.encodeVec_injective` — tuple encoding loses no information
- `Cobham.encodeVec_length_le` — fixed-arity linear length bound
-/


@[expose] public section

namespace HiraharaNanashima

namespace Complexity

namespace Cobham

/-- Encode an argument vector as a single bitstring by nested pairing, with the
head component placed in the verbatim suffix:
`encodeVec ![] = []` and `encodeVec (x ::ᵥ v) = pair (encodeVec v) x`. -/
def encodeVec : {n : ℕ} → (Fin n → List Bool) → List Bool
  | 0, _ => []
  | _ + 1, v => pair (encodeVec (Fin.tail v)) (v 0)

/-- The encoding of the empty argument vector is the empty bitstring. -/
@[simp] theorem encodeVec_zero (v : Fin 0 → List Bool) : encodeVec v = [] := rfl

/-- The encoding of a vector of arity `n + 1` pairs the encoding of its tail with its head
component. -/
@[simp] theorem encodeVec_succ {n : ℕ} (v : Fin (n + 1) → List Bool) :
    encodeVec v = pair (encodeVec (Fin.tail v)) (v 0) := rfl

/-- The arity-one encoding is the single component placed in the verbatim suffix
of an empty block: `encodeVec ![x] = pair [] x`. -/
theorem encodeVec_one (v : Fin 1 → List Bool) : encodeVec v = pair [] (v 0) := by
  simp [encodeVec]

/-- The sum of the component lengths of a fixed-arity input vector. -/
def vectorLength {n : ℕ} (v : Fin n → List Bool) : ℕ :=
  ∑ i, (v i).length

/-- The empty argument vector has total length zero. -/
@[simp] theorem vectorLength_zero (v : Fin 0 → List Bool) : vectorLength v = 0 := by
  simp [vectorLength]

/-- The total length of a vector of arity `n + 1` is the length of its head component plus the
total length of its tail. -/
@[simp] theorem vectorLength_succ {n : ℕ} (v : Fin (n + 1) → List Bool) :
    vectorLength v = (v 0).length + vectorLength (Fin.tail v) := by
  rw [vectorLength, Fin.sum_univ_succ, vectorLength]
  rfl

/-- Exact recursive length law for the nested tuple encoding. -/
theorem encodeVec_length_succ {n : ℕ} (v : Fin (n + 1) → List Bool) :
    (encodeVec v).length =
      2 * (encodeVec (Fin.tail v)).length + 2 + (v 0).length := by
  simp [encodeVec_succ]

/-- `encodeVec` is injective at every arity. -/
theorem encodeVec_injective {n : ℕ} : Function.Injective (@encodeVec n) := by
  induction n with
  | zero =>
      intro v w _
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro v w h
      rw [encodeVec_succ, encodeVec_succ] at h
      obtain ⟨htail, hhead⟩ := pair_inj h
      have htail' : Fin.tail v = Fin.tail w := ih htail
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hhead
      · exact congrFun htail' j

/-- For fixed arity `n`, the nested encoding has length linear in the sum of the
component lengths. The explicit coefficient also records that this is not a
uniform-in-arity linear bound. -/
theorem encodeVec_length_le {n : ℕ} (v : Fin n → List Bool) :
    (encodeVec v).length ≤ 2 ^ n * (vectorLength v + 2 * n) := by
  induction n with
  | zero =>
      simp [encodeVec, vectorLength]
  | succ n ih =>
      rw [encodeVec_length_succ, vectorLength_succ]
      have hp : 1 ≤ 2 ^ n := one_le_pow₀ (by omega)
      have h2 := Nat.mul_le_mul_left 2 (ih (Fin.tail v))
      calc
        2 * (encodeVec (Fin.tail v)).length + 2 + (v 0).length
            ≤ 2 * (2 ^ n * (vectorLength (Fin.tail v) + 2 * n)) +
                2 + (v 0).length := by omega
        _ ≤ 2 ^ (n + 1) *
              ((v 0).length + vectorLength (Fin.tail v) + 2 * (n + 1)) := by
            rw [pow_succ]
            nlinarith

end Cobham

end Complexity

end HiraharaNanashima
