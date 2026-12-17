/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import Mathlib.Computability.Partrec
public import KolmogorovFrontier.RandomStringsOracle.Succinct.LexMax

/-!
# The selector: the interface

A *family oracle* answers questions `(c, w)`: a key `c` and a word `w`. A key is *honest* for a
function `g` at a length if the answers to `(c, w)` are the values `g w` for all words `w` of that
length. A selector for `g` is a randomized polynomial-time oracle procedure that, given an
instance of succinct 3-satisfiability, a label and a list of keys one of which is honest at the
length `lam |x|`, decides with small error whether the largest satisfying assignment of the
instance is `true` at the label (Hirahara, *Identifying an honest `EXP^NP` oracle among many*,
CCC 2015; ECCC TR20-050, Lemma 6.2 and footnote 11).

## Main definitions

* `Cslib.Complexity.MIP.Selector`.

The existence theorem is `Cslib.Complexity.MIP.exists_selector`, in
`KolmogorovFrontier.RandomStringsOracle.Selector.Summary`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Probability Turing.MultiTapeTM
open Cslib.Encoding (encNat encList)

open Classical in
/-- A selector for the function `g`. Its input is an instance `x`, a label, a bound `M` on the
number of keys (in unary), a list of keys and a word of `coins (x, M)` random bits. The family
oracle is a language; the question `(c, w)` is the word `encProd encBits encBits (c, w)`. -/
structure Selector (g : List Bool → Bool) where
  /-- The length of the words on which an honest key has to agree with `g`, as a polynomial of the
  length of the encoding of the instance. -/
  lam : Polynomial ℕ
  /-- The number of random bits, on an instance and a bound on the number of keys. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The oracle program, on `(((x, lab), M, keys), random bits)`. -/
  program : ((Succinct3CNFInstance × ℕ) × ℕ × List (List Bool)) × List Bool →
    WordQueryComp Unit Bool
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- The program is a deterministic polynomial-time oracle program. -/
  program_polyTime : IsOraclePPTOn
    (encProd (encProd (encProd encSuccinct3CNF encNat) (encProd encUnary (encList encBits)))
      encBits) encBool
    (fun i => OracleComp.interpret ProbOracleComp.query (program i))
  /-- Correctness: if one of at most `M` keys is honest for `g` at the length `lam |x|`, then on
  at least `15/16` of the random words the program outputs whether `(x, lab)` is in
  `LexMaxSuccinct3SAT`. -/
  correct : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab M : ℕ)
    (cs : List (List Bool)), cs.length ≤ M →
    (∃ c ∈ cs, ∀ w : List Bool, w.length = lam.eval (encSuccinct3CNF x).length →
      (encProd encBits encBits (c, w) ∈ B ↔ g w = true)) →
    15 * 2 ^ coins (x, M) ≤
      16 * (Finset.univ.filter fun ρ : BitString (coins (x, M)) =>
        OracleComp.interpret (m := Id) (languageOracle B)
            (program (((x, lab), M, cs), List.ofFn ρ)) =
          decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card

end Cslib.Complexity.MIP
