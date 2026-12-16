/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegFrag

/-!
# Polynomial bounds for Cobham's algebra

`PolyB S F` says that `F` is bounded by a polynomial in the size measure `S`, in the
normal form `A * S ^ d`. The closure lemmas (sums, products, powers, finite sums,
monotonicity) are what the register-machine compilation uses to bound running times.
The output length of every Cobham function is polynomially bounded in the total input
length (`cobham_len`).
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- `F` is polynomially bounded in the size measure `S`. -/
def PolyB {α : Type*} (S F : α → ℕ) : Prop := ∃ A d : ℕ, ∀ a, F a ≤ A * S a ^ d

section PolyB
variable {α : Type*} {S : α → ℕ}

/-- A function pointwise below a polynomially bounded function is polynomially bounded. -/
theorem PolyB.mono {F G : α → ℕ} (h : ∀ a, F a ≤ G a) (hG : PolyB S G) : PolyB S F := by
  obtain ⟨A, d, hA⟩ := hG
  exact ⟨A, d, fun a => (h a).trans (hA a)⟩

/-- Constant functions are polynomially bounded. -/
theorem PolyB.const (c : ℕ) : PolyB S (fun _ => c) := ⟨c, 0, fun a => by simp⟩

/-- The size measure `S` is polynomially bounded in itself. -/
theorem PolyB.self : PolyB S S := ⟨1, 1, fun a => by simp⟩

/-- A function bounded pointwise by `S` is polynomially bounded in `S`. -/
theorem PolyB.of_le {F : α → ℕ} (h : ∀ a, F a ≤ S a) : PolyB S F := PolyB.self.mono h

/-- The sum of two polynomially bounded functions is polynomially bounded, when `S ≥ 1`. -/
theorem PolyB.add (hS : ∀ a, 1 ≤ S a) {F G : α → ℕ} (hF : PolyB S F) (hG : PolyB S G) :
    PolyB S (fun a => F a + G a) := by
  obtain ⟨A₁, d₁, h₁⟩ := hF
  obtain ⟨A₂, d₂, h₂⟩ := hG
  refine ⟨A₁ + A₂, d₁ + d₂, fun a => ?_⟩
  have e₁ : S a ^ d₁ ≤ S a ^ (d₁ + d₂) := Nat.pow_le_pow_right (hS a) (by omega)
  have e₂ : S a ^ d₂ ≤ S a ^ (d₁ + d₂) := Nat.pow_le_pow_right (hS a) (by omega)
  calc F a + G a ≤ A₁ * S a ^ d₁ + A₂ * S a ^ d₂ := Nat.add_le_add (h₁ a) (h₂ a)
    _ ≤ A₁ * S a ^ (d₁ + d₂) + A₂ * S a ^ (d₁ + d₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)
    _ = (A₁ + A₂) * S a ^ (d₁ + d₂) := by ring

/-- The product of two polynomially bounded functions is polynomially bounded. -/
theorem PolyB.mul {F G : α → ℕ} (hF : PolyB S F) (hG : PolyB S G) :
    PolyB S (fun a => F a * G a) := by
  obtain ⟨A₁, d₁, h₁⟩ := hF
  obtain ⟨A₂, d₂, h₂⟩ := hG
  refine ⟨A₁ * A₂, d₁ + d₂, fun a => ?_⟩
  calc F a * G a ≤ (A₁ * S a ^ d₁) * (A₂ * S a ^ d₂) := Nat.mul_le_mul (h₁ a) (h₂ a)
    _ = A₁ * A₂ * S a ^ (d₁ + d₂) := by ring

/-- Every power of a polynomially bounded function is polynomially bounded. -/
theorem PolyB.pow {F : α → ℕ} (hF : PolyB S F) (k : ℕ) : PolyB S (fun a => F a ^ k) := by
  obtain ⟨A, d, h⟩ := hF
  refine ⟨A ^ k, d * k, fun a => ?_⟩
  calc F a ^ k ≤ (A * S a ^ d) ^ k := Nat.pow_le_pow_left (h a) k
    _ = A ^ k * S a ^ (d * k) := by ring

/-- `c * G ^ k` is polynomially bounded when `G` is. -/
theorem PolyB.cmulpow {G : α → ℕ} (hG : PolyB S G) (c k : ℕ) :
    PolyB S (fun a => c * G a ^ k) := (PolyB.const c).mul (hG.pow k)

/-- A finite sum of polynomially bounded functions is polynomially bounded, when `S ≥ 1`. -/
theorem PolyB.sum (hS : ∀ a, 1 ≤ S a) {ι : Type*} (s : Finset ι) (F : ι → α → ℕ)
    (h : ∀ i ∈ s, PolyB S (F i)) : PolyB S (fun a => ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (PolyB.const 0).mono (fun a => by simp)
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add hS
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    exact this.mono (fun a => by rw [Finset.sum_insert hi])

/-- Transfer along a map: if `F ≤ c * T ^ k` and `T ∘ g` is bounded in `S`, then so is
`F ∘ g`. -/
theorem PolyB.comp {β : Type*} {T F : β → ℕ} (g : α → β) (hF : PolyB T F)
    (hT : PolyB S (fun a => T (g a))) : PolyB S (fun a => F (g a)) := by
  obtain ⟨A, d, h⟩ := hF
  exact (hT.cmulpow A d).mono (fun a => h (g a))

end PolyB

/-! ## The size of an argument vector -/

/-- Total length of an argument vector, plus one. -/
def sz {n : ℕ} (v : Fin n → Word) : ℕ := ∑ i, (v i).length + 1

/-- The size of an argument vector is at least `1`. -/
theorem one_le_sz {n : ℕ} (v : Fin n → Word) : 1 ≤ sz v := by unfold sz; omega

/-- Each component of an argument vector is no longer than the total length. -/
theorem length_le_sum {n : ℕ} (v : Fin n → Word) (i : Fin n) :
    (v i).length ≤ ∑ j, (v j).length :=
  Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- Each component of an argument vector is no longer than its size `sz`. -/
theorem length_le_sz {n : ℕ} (v : Fin n → Word) (i : Fin n) : (v i).length ≤ sz v := by
  have := length_le_sum v i; unfold sz; omega

/-- Prepending a word `x` to an argument vector increases its size by `x.length`. -/
theorem sz_cons {n : ℕ} (x : Word) (v : Fin n → Word) :
    sz (Fin.cons x v : Fin (n+1) → Word) = x.length + sz v := by
  simp only [sz, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; omega

/-! ## Output lengths of Cobham functions -/

/-- The output length of a Cobham function is polynomially bounded in the input size. -/
theorem cobham_len {n : ℕ} {f : (Fin n → Word) → Word} (hf : Complexity.Cobham f) :
    PolyB sz (fun v => (f v).length) := by
  induction hf with
  | proj i => exact PolyB.of_le (fun v => length_le_sz v i)
  | empty => exact (PolyB.const 0).mono (fun v => by simp)
  | bit b => exact PolyB.of_le (fun v => by simp [sz])
  | smash =>
    refine (PolyB.self.mul PolyB.self).mono (fun v => ?_)
    simp only [Complexity.smash_length]
    exact Nat.mul_le_mul (length_le_sz v 0) (length_le_sz v 1)
  | @comp m n f gs hf hgs ihf ihgs =>
    refine PolyB.comp (fun v => fun i => gs i v) ihf ?_
    have h1 : PolyB sz (fun v => ∑ i, (gs i v).length) :=
      PolyB.sum one_le_sz Finset.univ (fun i v => (gs i v).length) (fun i _ => ihgs i)
    exact (h1.add one_le_sz (PolyB.const 1)).mono (fun v => le_of_eq rfl)
  | @boundedRec n g h₀ h₁ j hg hh₀ hh₁ hj hb ihg ihh₀ ihh₁ ihj =>
    refine ihj.mono (fun v => ?_)
    have := hb (v 0) (Fin.tail v)
    rwa [Fin.cons_self_tail] at this

end RM
end HiraharaNanashima
