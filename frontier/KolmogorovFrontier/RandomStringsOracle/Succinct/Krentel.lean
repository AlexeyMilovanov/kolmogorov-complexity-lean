/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction
public import KolmogorovFrontier.RandomStringsOracle.Classes.EXPNP
public import KolmogorovFrontier.RandomStringsOracle.Succinct.TableauLexMax

/-!
# `EXP^NP`-hardness of the largest satisfying assignment of a succinct formula

Krentel's argument on the tableau of a checker: the lexicographically largest accepted input of
the checker of an `EXP^NP` computation carries the true oracle answers and the true output.

## Main results

* `Cslib.Complexity.MIP.polyTimeHard_lexMaxSuccinct3SAT`.
-/

public section

namespace Cslib.Complexity.MIP

open Cslib.Circuits.Boolean Turing.MultiTapeTM
open Cslib.Encoding (encNat delimit)

/-- Node 3.5 (Krentel's reduction). Every problem in `EXP^NP` reduces in polynomial time to
`LexMaxSuccinct3SAT`; labels are written in binary. -/
theorem polyTimeHard_lexMaxSuccinct3SAT :
    PolyTimeHard @EXPNP (encProd encSuccinct3CNF encNat) LexMaxSuccinct3SAT := by
  intro α enc L₀ hL
  obtain ⟨k, State, _, _, chk, n, T, pos, hn, hT, hpos, h⟩ := exists_checkerMachine hL
  refine ⟨fun a => (tableauInstance chk (delimit (enc a)) (n a) (T a),
      Tableau.inputLabel (pos a)),
    (computableInPolyTime_tableauInstance chk hn hT).prod
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hpos)), fun a => ?_⟩
  obtain ⟨hlen, hnT, hp, y, hy, hyb⟩ := h a
  rw [mem_lexMaxSuccinct3SAT_tableauInstance_iff chk hnT hlen hp]
  constructor
  · intro ha
    exact ⟨y, hy, by simpa [ha] using hyb⟩
  · rintro ⟨y', hy', hy'b⟩
    obtain rfl := hy.eq hy'
    rw [hyb] at hy'b
    simpa using hy'b

end Cslib.Complexity.MIP
