/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Classes.CoinBlocks
public import KolmogorovFrontier.RandomStringsOracle.Generator.KeyEnumeration

/-!
# The family oracle of a key enumeration

The evaluation procedure of a key enumeration, with a fixed oracle `D`, defines for each key a
language of words. All these languages are packed into one language, the *family oracle*, whose
questions are pairs of a key and a word. The family oracle is decided by a nonadaptive procedure
with oracle `D`, so procedures with access to the family oracle can be run with oracle `D`.

## Main definitions

* `Cslib.Complexity.KeyEnumeration.familyOracle`.

## Main results

* `Cslib.Complexity.KeyEnumeration.exists_familyProc`: the family oracle is decided by a
  nonadaptive procedure.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean

/-- The family oracle of a key enumeration relative to `D`. The question "key `c`, word `w`" is
the word `encProd encBits encBits (c, w)`; the answer is the output of the evaluation procedure
with oracle `D` on the length of `w`, the word `w` and the key `c`. -/
def KeyEnumeration.familyOracle (E : KeyEnumeration) (D : Set (List Bool)) : Set (List Bool) :=
  {y | ∃ c w : List Bool, y = encProd encBits encBits (c, w) ∧
    E.proc.run D (w.length, w, c) = true}

/-- The question "key `c`, word `w`" belongs to the family oracle exactly when the evaluation
procedure with oracle `D` accepts on the length of `w`, the word `w` and the key `c`. -/
theorem KeyEnumeration.mem_familyOracle_iff (E : KeyEnumeration) (D : Set (List Bool))
    (c w : List Bool) :
    encProd encBits encBits (c, w) ∈ E.familyOracle D ↔ E.proc.run D (w.length, w, c) = true := by
  constructor
  · intro h
    change ∃ c' w', encProd encBits encBits (c, w) = encProd encBits encBits (c', w') ∧
      E.proc.run D (w'.length, w', c') = true at h
    obtain ⟨c', w', henc, hrun⟩ := h
    have hp : (c, w) = (c', w') := (encProd encBits encBits).injective henc
    cases hp
    exact hrun
  · intro h
    change ∃ c' w', encProd encBits encBits (c, w) = encProd encBits encBits (c', w') ∧
      E.proc.run D (w'.length, w', c') = true
    exact ⟨c, w, rfl, h⟩

/-- The family oracle is decided by a nonadaptive procedure with oracle `D`, the same for all
`D`. -/
theorem KeyEnumeration.exists_familyProc (E : KeyEnumeration) :
    ∃ P : NonadaptiveProc encBits encBool, ∀ (D : Set (List Bool)) (y : List Bool),
      y ∈ E.familyOracle D ↔ P.run D y = true := by
  let valid : List Bool → Bool := fun y =>
    decide (encProd encBits encBits (undelimit y, dropDelimited y) = y)
  have hdecoded : ComputableInPolyTime
      (fun y : List Bool => (undelimit y, dropDelimited y)) encBits
      (encProd encBits encBits) := by
    fun_prop
  have hencoded : ComputableInPolyTime
      (fun p : List Bool × List Bool => encProd encBits encBits p)
      (encProd encBits encBits) encBits := by
    fun_prop
  have hvalid : ComputableInPolyTime valid encBits encBool := by
    dsimp [valid]
    exact (hencoded.comp hdecoded).decide_eq' ComputableInPolyTime.id'
  have harg : ComputableInPolyTime
      (fun y : List Bool => ((dropDelimited y).length, dropDelimited y, undelimit y))
      encBits (encProd encUnary (encProd encBits encBits)) := by
    fun_prop
  let P₀ := E.proc.preprocess harg
  have hcombine : ComputableInPolyTime
      (fun p : List Bool × Bool => valid p.1 && p.2)
      (encProd encBits encBool) encBool := by
    exact ComputableInPolyTime.bool_and'
      (hvalid.comp (ComputableInPolyTime.fst encBits encBool))
      (ComputableInPolyTime.snd encBits encBool)
  obtain ⟨P, hP⟩ := NonadaptiveProc.exists_map_with P₀ hcombine
  refine ⟨P, ?_⟩
  intro D y
  rw [hP D y]
  simp only [P₀, NonadaptiveProc.run_preprocess]
  change (∃ c w : List Bool, y = encProd encBits encBits (c, w) ∧
      E.proc.run D (w.length, w, c) = true) ↔
    valid y && E.proc.run D ((dropDelimited y).length, dropDelimited y, undelimit y) = true
  constructor
  · rintro ⟨c, w, rfl, hrun⟩
    simp [valid, hrun]
  · intro h
    by_cases hvalid' : valid y = true
    · have hrun : E.proc.run D ((dropDelimited y).length, dropDelimited y, undelimit y) = true := by
        simpa [hvalid'] using h
      have hy : encProd encBits encBits (undelimit y, dropDelimited y) = y := by
        exact of_decide_eq_true hvalid'
      refine ⟨undelimit y, dropDelimited y, hy.symm, ?_⟩
      exact hrun
    · simp [hvalid'] at h

/-- A key with which the evaluation procedure computes `g` on all words of length `ℓ` is honest:
on the words of length `ℓ` the family oracle restricted to this key agrees with `g`. -/
theorem KeyEnumeration.mem_familyOracle_iff_of_forall (E : KeyEnumeration)
    {D : Set (List Bool)} {g : List Bool → Bool} {ℓ : ℕ} {c : List Bool}
    (hc : ∀ x : BitString ℓ, E.proc.run D (ℓ, List.ofFn x, c) = g (List.ofFn x))
    {w : List Bool} (hw : w.length = ℓ) :
    encProd encBits encBits (c, w) ∈ E.familyOracle D ↔ g w = true := by
  let x : BitString ℓ := fun i => w.get (Fin.cast hw.symm i)
  have hx : List.ofFn x = w := by
    rw [List.ofFn_congr hw.symm]
    simp [x]
  have hcomp : E.proc.run D (ℓ, w, c) = g w := by
    simpa only [hx] using hc x
  change (∃ c' w', encProd encBits encBits (c, w) = encProd encBits encBits (c', w') ∧
    E.proc.run D (w'.length, w', c') = true) ↔ g w = true
  constructor
  · rintro ⟨c', w', henc, hrun⟩
    have hp : (c, w) = (c', w') := (encProd encBits encBits).injective henc
    cases hp
    have hrun' : E.proc.run D (ℓ, w, c) = true := by
      simpa [hw] using hrun
    rw [hcomp] at hrun'
    exact hrun'
  · intro hg
    refine ⟨c, w, rfl, ?_⟩
    simpa [hw, hcomp] using hg

/-- The error exponent used with a key enumeration at the length `ℓ`: `size m + 3` for the bound
`m` on the number of keys. -/
noncomputable def KeyEnumeration.errExp (E : KeyEnumeration) (ℓ : ℕ) : ℕ :=
  (E.keyBound.eval ℓ).size + 3

/-- Eight times the bound on the number of keys is less than `2` to the error exponent. -/
theorem KeyEnumeration.eight_mul_keyBound_lt (E : KeyEnumeration) (ℓ : ℕ) :
    8 * E.keyBound.eval ℓ < 2 ^ E.errExp ℓ := by
  change 8 * E.keyBound.eval ℓ < 2 ^ ((E.keyBound.eval ℓ).size + 3)
  calc
    8 * E.keyBound.eval ℓ < 8 * 2 ^ (E.keyBound.eval ℓ).size :=
      (Nat.mul_lt_mul_left (by norm_num : 0 < 8)).2 (Nat.lt_size_self _)
    _ = 2 ^ ((E.keyBound.eval ℓ).size + 3) := by
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
      exact Nat.mul_comm _ _

end Cslib.Complexity
