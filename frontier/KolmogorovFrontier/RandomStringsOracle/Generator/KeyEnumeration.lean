/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Circuits.TruthTable
public import Mathlib.Computability.Partrec
public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive

/-!
# Learning a function from a distinguisher of its generator: the interface

A *key enumeration* is a polynomial-time nonadaptive oracle procedure that evaluates a function
from a key, together with a polynomial-time randomized enumeration of keys that asks no oracle
queries. It *succeeds* for an oracle `D` and a Boolean function `f` on `ℓ` bits if with
probability at least `7/8` some enumerated key makes the procedure compute `f` on all inputs.

The generator theorem (Hirahara, ECCC TR20-050, Theorem 5.4 and Lemma 5.5, with a generator
assembled from a low-degree extension, the Goldreich–Levin amplified direct product and
self-correction) says: there is a computable generator, stretching by `2 size ℓ + c₁ + 1` bits,
such that one key enumeration succeeds for every oracle that distinguishes the generator built
from `f` and for every `f`.

## Main definitions

* `Cslib.Complexity.Distinguishes`: an oracle distinguishes the outputs of a map from uniform
  strings with gap `1/2`.
* `Cslib.Complexity.KeyEnumeration`, `Cslib.Complexity.KeyEnumeration.Succeeds`.

The theorem itself is `Cslib.Complexity.exists_generator_keyEnumeration`, in
`KolmogorovFrontier.RandomStringsOracle.Generator.Summary`.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean
open Cslib.Encoding (encList)

open Classical in
/-- Node 4.3. The oracle `D` distinguishes, with gap `1/2`, the images of the `d`-bit strings
under `G` from the uniformly distributed strings of `d + k` bits. -/
def Distinguishes (D : Set (List Bool)) (d k : ℕ) (G : List Bool → List Bool) : Prop :=
  (1 / 2 : ℝ) ≤
    |((Finset.univ.filter fun z : BitString d => G (List.ofFn z) ∈ D).card : ℝ) / 2 ^ d -
      ((Finset.univ.filter fun y : BitString (d + k) => List.ofFn y ∈ D).card : ℝ) /
        2 ^ (d + k)|

/-- A key enumeration: a nonadaptive procedure that, on a length parameter `ℓ` (in unary), an
input word and a key, outputs a bit; and a list of keys computed in polynomial time from `ℓ` and
a word of `coins ℓ` random bits, without oracle queries. -/
structure KeyEnumeration where
  /-- The evaluation procedure, on `(ℓ, (x, key))`. -/
  proc : NonadaptiveProc (encProd encUnary (encProd encBits encBits)) encBool
  /-- The number of random bits of the enumeration. -/
  coins : ℕ → ℕ
  /-- The enumerated keys, on `(ℓ, random bits)`. -/
  keys : ℕ × List Bool → List (List Bool)
  /-- A polynomial bound on the number of keys. -/
  keyBound : Polynomial ℕ
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins encUnary encUnary
  /-- The keys are computable in polynomial time. -/
  keys_polyTime : ComputableInPolyTime keys (encProd encUnary encBits) (encList encBits)
  /-- The number of keys is at most `keyBound ℓ`. -/
  length_keys_le : ∀ (ℓ : ℕ) (e : List Bool), (keys (ℓ, e)).length ≤ keyBound.eval ℓ

open Classical in
/-- The key enumeration `E` succeeds for the oracle `D` and the function `f` on `ℓ` bits: for at
least `7/8` of the random words, some enumerated key makes the procedure with oracle `D` compute
`f` on all inputs of `ℓ` bits. -/
def KeyEnumeration.Succeeds (E : KeyEnumeration) (D : Set (List Bool)) {ℓ : ℕ}
    (f : BooleanFunction ℓ) : Prop :=
  7 * 2 ^ E.coins ℓ ≤
    8 * (Finset.univ.filter fun e : BitString (E.coins ℓ) =>
      ∃ c ∈ E.keys (ℓ, List.ofFn e), ∀ x : BitString ℓ,
        E.proc.run D (ℓ, List.ofFn x, c) = f x).card

end Cslib.Complexity
