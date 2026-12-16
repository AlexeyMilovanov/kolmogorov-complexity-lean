/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

/-
This file is a copy of a part of
`Complexitylib/Classes/P/Cobham/Internal/TakeLen.lean`
of the library Complexitylib (Apache 2.0 license; copyright and authors as stated above).
Changes with respect to the original: only the definitions `takeLenAux` and `takeLen` and the
lemma `takeLen_pair` are kept (the Turing machine that computes `takeLen` is left out); the
declarations are placed in the namespace `HiraharaNanashima`; imports of that library are
replaced by imports of the copies in this directory.
-/

module
-- upstream: local-only (copy of a part of a file of Complexitylib; see the note above)
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Pairing

/-!
# Truncating to the length of a leading block

`takeLen (pair c y) = y.take |c|`: the leading self-delimiting block acts as a
*ruler* and the verbatim suffix is truncated to its length. Carrying a width
bound as a string rather than as a number is what keeps an iterated polynomial-time
step function polynomial-time — each iteration truncates its state to the ruler, so no
intermediate value can grow beyond it.

## Main results

- `Complexity.takeLen_pair` — the defining equation on genuine pairs
-/


@[expose] public section

namespace HiraharaNanashima

namespace Complexity

/-- The remaining output of the truncation scanner when `k` payload bits of the
leading block have already been counted and `w` is the unread part of the input:
the suffix truncated to the total ruler length, and nothing at all when the block
framing is broken. -/
def takeLenAux (k : ℕ) (w : List Bool) : List Bool :=
  match unpair? w with
  | some (x, y) => y.take (k + x.length)
  | none => []

/-- Truncate the verbatim suffix of a pair to the length of its leading block. -/
def takeLen (p : List Bool) : List Bool := takeLenAux 0 p

/-- On a genuine pair the leading block is the ruler. -/
theorem takeLen_pair (c y : List Bool) : takeLen (pair c y) = y.take c.length := by
  simp [takeLen, takeLenAux]

end Complexity

end HiraharaNanashima
