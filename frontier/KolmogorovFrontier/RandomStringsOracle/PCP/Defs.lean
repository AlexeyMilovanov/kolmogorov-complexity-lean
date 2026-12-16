/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.SuccinctDecoder
public import Mathlib.Computability.Partrec
public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive

/-!
# A nonadaptive proof system for succinct satisfiability: the interface

The interface of the PCP layer (Hirahara, ECCC TR20-050, Lemma 6.4): a polynomial-time
nonadaptive verifier for succinct 3-satisfiability that reads its proof through an oracle, such
that the honest proofs of all satisfiable instances are restrictions of **one computable
function** `g`: on a satisfiable instance `x` the verifier accepts on all coins whenever the
oracle agrees with `g` on the words of one length `lam |x|` (nothing is assumed about the
answers of the oracle on other words, and the fields do not restrict the lengths of the
queries). Every oracle is rejected with high probability on unsatisfiable instances.

## Main definitions

* `Cslib.Complexity.MIP.OraclePCP`.

The existence theorem is `Cslib.Complexity.MIP.exists_oraclePCP`, in
`KolmogorovFrontier.RandomStringsOracle.PCP.Summary`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Turing.MultiTapeTM

/-- A nonadaptive proof system for succinct 3-satisfiability whose honest proofs are read from the
function `g`. The verifier runs on an instance, an error exponent `s` (in unary) and a word of
`coins (x, s)` random bits, with nonadaptive access to a proof oracle. -/
structure OraclePCP (g : List Bool → Bool) where
  /-- The length of the words on which the oracle has to agree with `g`, as a polynomial of the
  length of the encoding of the instance. -/
  lam : Polynomial ℕ
  /-- The number of random bits, on an instance and an error exponent. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The verifier, on `((x, s), random bits)`. -/
  verifier : NonadaptiveProc (encProd (encProd encSuccinct3CNF encUnary) encBits) encBool
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- Perfect completeness: on a satisfiable instance with a positive number of label bits, every
  oracle that agrees with `g` on the words of length `lam |x|` is accepted on all coins. -/
  complete : ∀ (x : Succinct3CNFInstance) (s : ℕ) (B : Set (List Bool)),
    x ∈ Succinct3SAT → 0 < x.labelBits →
    (∀ w : List Bool, w.length = lam.eval (encSuccinct3CNF x).length → (w ∈ B ↔ g w = true)) →
    ∀ ρ : BitString (coins (x, s)), verifier.run B ((x, s), List.ofFn ρ) = true
  /-- Soundness: on an instance that is not satisfiable, every oracle is accepted with probability
  at most `2 ^ (-s)`. -/
  sound : ∀ (x : Succinct3CNFInstance) (s : ℕ) (B : Set (List Bool)), x ∉ Succinct3SAT →
    2 ^ s * (Finset.univ.filter fun ρ : BitString (coins (x, s)) =>
      verifier.run B ((x, s), List.ofFn ρ) = true).card ≤ 2 ^ coins (x, s)

end Cslib.Complexity.MIP
