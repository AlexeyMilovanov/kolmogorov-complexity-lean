/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.SuccinctDecoder
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# The lexicographically largest satisfying assignment of a succinct formula

A succinct 3-CNF instance with `L` label bits describes a formula whose variables are the words
of `L` bits; a variable is identified with its label, the number whose binary digits, least
significant first, are the bits of the word. The labels are ordered by `≺`: first the tag
`lab % 4` in the cyclic order `1, 2, 3, 0`, then `lab / 4`. For the formulas produced from
machine tableaux the labels with tag `1` are the input bits, so the input comes first in this
order. Assignments are compared lexicographically along `≺`, with `false < true`.

## Main definitions

* `Cslib.Complexity.MIP.LabelLT`, `Cslib.Complexity.MIP.VarLT`: the order `≺` on labels and on
  variables.
* `Cslib.Complexity.MIP.IsLexMaxSat`: the lexicographically largest satisfying assignment.
* `Cslib.Complexity.MIP.LexMaxSuccinct3SAT`: the pairs of an instance and a label at which the
  largest satisfying assignment is `true`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-! ### The order on labels -/

/-- The order `≺` on labels: first the tag `lab % 4` in the cyclic order `1, 2, 3, 0`,
then `lab / 4`. -/
def LabelLT (a b : ℕ) : Prop :=
  (a + 3) % 4 < (b + 3) % 4 ∨ ((a + 3) % 4 = (b + 3) % 4 ∧ a / 4 < b / 4)

/-- The order `≺` on labels is decidable. -/
instance : DecidableRel LabelLT := fun a b => by
  unfold LabelLT
  infer_instance

/-- The order `≺` on labels is irreflexive. -/
theorem labelLT_irrefl (a : ℕ) : ¬LabelLT a a := by
  unfold LabelLT
  omega

/-- The order `≺` on labels is transitive. -/
theorem labelLT_trans {a b c : ℕ} (hab : LabelLT a b) (hbc : LabelLT b c) : LabelLT a c := by
  unfold LabelLT at *
  omega

/-- Any two labels are `≺`-comparable or equal. -/
theorem labelLT_trichotomous (a b : ℕ) : LabelLT a b ∨ a = b ∨ LabelLT b a := by
  unfold LabelLT
  omega

/-- The labels with tag `1` are ordered by their index. -/
theorem labelLT_one_add_four_mul_iff {i j : ℕ} : LabelLT (1 + 4 * i) (1 + 4 * j) ↔ i < j := by
  unfold LabelLT
  omega

/-- The labels with tag `1` precede all other labels. -/
theorem labelLT_one_add_four_mul_of_mod_ne (j : ℕ) {lab : ℕ} (h : lab % 4 ≠ 1) :
    LabelLT (1 + 4 * j) lab := by
  unfold LabelLT
  omega

/-- The order `≺` on the variables of a formula with `L` label bits: the order of the labels. -/
def VarLT {L : ℕ} (u v : BitString L) : Prop :=
  LabelLT (Nat.ofBits u) (Nat.ofBits v)

/-- The order `≺` on variables is irreflexive. -/
theorem varLT_irrefl {L : ℕ} (u : BitString L) : ¬VarLT u u :=
  labelLT_irrefl _

/-- The order `≺` on variables is transitive. -/
theorem varLT_trans {L : ℕ} {u v w : BitString L} (huv : VarLT u v) (hvw : VarLT v w) :
    VarLT u w :=
  labelLT_trans huv hvw

/-- Any two variables are `≺`-comparable or equal. -/
theorem varLT_trichotomous {L : ℕ} (u v : BitString L) : VarLT u v ∨ u = v ∨ VarLT v u := by
  rcases labelLT_trichotomous (Nat.ofBits u) (Nat.ofBits v) with hlt | heq | hgt
  · exact Or.inl hlt
  · right
    left
    have hfin : Cslib.BitString.equivFin L u = Cslib.BitString.equivFin L v := by
      apply Fin.ext
      simpa only [Cslib.BitString.val_equivFin_eq_ofBits] using heq
    exact (Cslib.BitString.equivFin L).injective hfin
  · exact Or.inr (Or.inr hgt)

/-- The variable with a given label. -/
def varOfLabel (L lab : ℕ) : BitString L :=
  fun i => lab.testBit i

/-- The variable with label `lab` has label `lab` when `lab < 2 ^ L`. -/
theorem ofBits_varOfLabel {L lab : ℕ} (h : lab < 2 ^ L) : Nat.ofBits (varOfLabel L lab) = lab := by
  change Nat.ofBits (fun i : Fin L => lab.testBit i) = lab
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt h]

/-- Reading the bits of a variable as a label and going back gives the variable. -/
theorem varOfLabel_ofBits {L : ℕ} (u : BitString L) : varOfLabel L (Nat.ofBits u) = u := by
  funext i
  change (Nat.ofBits u).testBit i = u i
  exact Nat.testBit_ofBits_lt u i i.isLt

/-! ### The largest satisfying assignment -/

/-- `σ` is the lexicographically largest satisfying assignment of `φ`: it satisfies
`φ`, and every other satisfying assignment is `false` where `σ` is `true` at the `≺`-first
variable where they differ. -/
def IsLexMaxSat {L : ℕ} (φ : CNF (BitString L)) (σ : BitString L → Bool) : Prop :=
  φ.eval σ = true ∧ ∀ τ : BitString L → Bool, φ.eval τ = true → τ ≠ σ →
    ∃ v, τ v = false ∧ σ v = true ∧ ∀ u, VarLT u v → τ u = σ u

variable {L : ℕ} {φ : CNF (BitString L)} {σ τ : BitString L → Bool}

/-- Uniqueness: the largest satisfying assignment is unique. -/
theorem IsLexMaxSat.eq (hσ : IsLexMaxSat φ σ) (hτ : IsLexMaxSat φ τ) : σ = τ := by
  by_contra hne
  have hσsat : φ.eval σ = true := hσ.1
  have hτsat : φ.eval τ = true := hτ.1
  obtain ⟨v, hτfalse, hσtrue, hσprev⟩ := hσ.2 τ hτsat (Ne.symm hne)
  obtain ⟨w, hσfalse, hτtrue, hτprev⟩ := hτ.2 σ hσsat hne
  rcases varLT_trichotomous v w with hvw | hEq | hwv
  · have hbits := hτprev v hvw
    simp [hσtrue, hτfalse] at hbits
  · subst w
    rw [hτfalse] at hτtrue
    cases hτtrue
  · have hbits := hσprev w hwv
    simp [hτtrue, hσfalse] at hbits

/-- Existence: a satisfiable formula has a largest satisfying assignment. -/
theorem exists_isLexMaxSat (h : φ.Satisfiable) : ∃ σ, IsLexMaxSat φ σ := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := h
  let rank : BitString L → Nat ×ₗ Nat := fun u =>
    toLex ((Nat.ofBits u + 3) % 4, Nat.ofBits u / 4)
  have hrank_inj : Function.Injective rank := by
    intro u v huv
    have hparts := congrArg ofLex huv
    have hnum : Nat.ofBits u = Nat.ofBits v := by
      dsimp [rank] at hparts
      have htag := congrArg Prod.fst hparts
      have hquot := congrArg Prod.snd hparts
      omega
    apply funext
    intro i
    have hbit := congrArg (fun n : ℕ => n.testBit i) hnum
    simpa [Nat.testBit_ofBits] using hbit
  have hrank_lt (u v : BitString L) : rank u < rank v ↔ VarLT u v := by
    change toLex ((Nat.ofBits u + 3) % 4, Nat.ofBits u / 4) <
        toLex ((Nat.ofBits v + 3) % 4, Nat.ofBits v / 4) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
    rfl
  let : LinearOrder (BitString L) := LinearOrder.lift' rank hrank_inj
  let : LT (BitString L) := ⟨fun u v => rank u < rank v⟩
  let : WellFoundedLT (BitString L) :=
    InvImage.wf rank (inferInstance : WellFoundedLT (Nat ×ₗ Nat))
  let : LinearOrder (Lex (BitString L → Bool)) := Pi.Lex.linearOrder
  have hvar (u v : BitString L) : u < v ↔ VarLT u v := by
    change rank u < rank v ↔ VarLT u v
    exact hrank_lt u v
  let S : Finset (Lex (BitString L → Bool)) :=
    Finset.univ.filter fun f => φ.eval (ofLex f) = true
  have hS : S.Nonempty := by
    refine ⟨toLex σ₀, ?_⟩
    simp [S, hσ₀]
  let s := S.max' hS
  have hsMem : s ∈ S := Finset.max'_mem S hS
  refine ⟨ofLex s, ?_⟩
  constructor
  · simpa [S] using hsMem
  · intro τ hτ hne
    have hτmem : toLex τ ∈ S := by simp [S, hτ]
    have hle : toLex τ ≤ s := Finset.le_max' S (toLex τ) hτmem
    have hneq : toLex τ ≠ s := by
      intro heq
      apply hne
      simpa using congrArg ofLex heq
    have hlt : toLex τ < s := lt_of_le_of_ne hle hneq
    change Pi.Lex (· < ·) (· < ·) τ (ofLex s) at hlt
    obtain ⟨v, hbefore, hvlt⟩ := hlt
    refine ⟨v, ?_, ?_, ?_⟩
    · cases hτv : τ v <;> cases hsV : (ofLex s) v <;> simp_all [Bool.lt_iff]
    · cases hτv : τ v <;> cases hsV : (ofLex s) v <;> simp_all [Bool.lt_iff]
    · intro u huv
      exact hbefore u ((hvar u v).2 huv)

/-- Greedy characterization: the largest satisfying assignment is `true` at a variable
if and only if some satisfying assignment agrees with it on all smaller variables and is `true`
there. -/
theorem IsLexMaxSat.apply_eq_true_iff (hσ : IsLexMaxSat φ σ) (v : BitString L) :
    σ v = true ↔ ∃ τ : BitString L → Bool, φ.eval τ = true ∧ τ v = true ∧
      ∀ u, VarLT u v → τ u = σ u := by
  rcases hσ with ⟨hsat, hmax⟩
  constructor
  · intro hv
    exact ⟨σ, hsat, hv, fun _ _ => rfl⟩
  · rintro ⟨ρ, hρsat, hρv, hρagree⟩
    by_contra hσv
    have hσfalse : σ v = false := by
      cases h : σ v with
      | false => rfl
      | true => exact False.elim (hσv h)
    have hne : ρ ≠ σ := by
      intro heq
      have heqv := congrFun heq v
      rw [hρv, hσfalse] at heqv
      cases heqv
    obtain ⟨w, hwρ, hwσ, hmaxAgree⟩ := hmax ρ hρsat hne
    rcases varLT_trichotomous w v with hwv | hw_eq | hvw
    · have hagree := hρagree w hwv
      rw [hwρ, hwσ] at hagree
      cases hagree
    · subst w
      rw [hρv] at hwρ
      cases hwρ
    · have hagree := hmaxAgree v hvw
      rw [hρv, hσfalse] at hagree
      cases hagree

/-- The pairs of a succinct 3-CNF instance and a label such that the instance is
well-formed, has a positive number of label bits, the label is in range, the formula is
satisfiable and its largest satisfying assignment is `true` at the variable with this label. -/
def LexMaxSuccinct3SAT : Set (Succinct3CNFInstance × ℕ) :=
  {p | 0 < p.1.labelBits ∧ p.2 < 2 ^ p.1.labelBits ∧
    ∃ c : Circuit signature p.1.clauseBits (3 * (p.1.labelBits + 1)), c.code = p.1.code ∧
      ∃ σ, IsLexMaxSat (SuccinctVerifier.toCNF c) σ ∧ σ (varOfLabel p.1.labelBits p.2) = true}

/-- If a label is in `LexMaxSuccinct3SAT` with the instance `x`, then `x` is satisfiable. -/
theorem mem_succinct3SAT_of_mem_lexMaxSuccinct3SAT {x : Succinct3CNFInstance} {lab : ℕ}
    (h : (x, lab) ∈ LexMaxSuccinct3SAT) : x ∈ Succinct3SAT := by
  rcases h with ⟨_, _, c, hc, σ, hσ, _⟩
  exact ⟨c, hc, σ, hσ.1⟩

end Cslib.Complexity.MIP
