/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Enumeration

/-!
# Truth tables

## Main definitions

* `Cslib.Circuits.Boolean.truthTable`: the truth table of a Boolean function along the standard
  enumeration `BitString.enum` of its inputs.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-- The truth table of a Boolean function, along the standard enumeration `BitString.enum` of its
inputs. -/
def truthTable {n : ℕ} (f : BooleanFunction n) : List Bool :=
  (BitString.enum n).map f

/-- The truth table of a Boolean function on `n` inputs has `2 ^ n` entries. -/
theorem length_truthTable {n : ℕ} (f : BooleanFunction n) : (truthTable f).length = 2 ^ n := by
  simp [truthTable]

/-- A Boolean function is determined by its truth table. -/
theorem truthTable_injective (n : ℕ) : Function.Injective (@truthTable n) := by
  intro f g h
  funext x
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (BitString.mem_enum n x)
  have hvalues := congrArg (fun T : List Bool => T[i]?) h
  have hf : (truthTable f)[i]? = some (f x) := by
    simp only [truthTable, List.getElem?_map, List.getElem?_eq_getElem hi, hix,
      Option.map_some]
  have hg : (truthTable g)[i]? = some (g x) := by
    simp only [truthTable, List.getElem?_map, List.getElem?_eq_getElem hi, hix,
      Option.map_some]
  rw [hf, hg] at hvalues
  exact Option.some.inj hvalues

/-- The number of accepted inputs is the number of `true` entries of the truth table. -/
theorem countP_truthTable {n : ℕ} (f : BooleanFunction n) :
    (truthTable f).countP id = (Finset.univ.filter fun x : BitString n => f x = true).card := by
  have hall : (BitString.enum n).toFinset = Finset.univ := by ext; simp
  simpa [truthTable, List.countP_map, Function.comp_def, hall] using
    ((BitString.nodup_enum n).card_eq_countP (P := fun x => f x = true)).symm

end Cslib.Circuits.Boolean
