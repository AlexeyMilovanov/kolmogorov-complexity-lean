/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Generator.Summary
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import CslibFrontier.Foundations.Data.BitString.WordsOfLength

/-!
# The random strings distinguish every computable generator of logarithmic stretch

The outputs of a computable generator that stretches its seed by `2 size ℓ + c₁ + 1` bits are
described by the two numbers `c₁`, `ℓ` and the seed; for a large enough constant `c₁` this is
shorter than the output, so no output is a random string, while at least half of all strings of
every length are random. Hence every computable function is learned, relative to the random
strings, by a key enumeration.

## Main results

* `Cslib.Kolmogorov.IsOptimalPrefix.exists_forall_notMem_randomStrings`,
  `Cslib.Kolmogorov.IsOptimalPrefix.exists_forall_distinguishes`.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_keyEnumeration`: for every computable `g` there is a
  key enumeration that succeeds for the random strings and `g` at every length.
-/

public section

namespace Cslib.Complexity

open Classical in
/-- The words of length `n` of a set are counted by the bit strings of length `n`. -/
theorem card_filter_ofFn_mem_eq_ncard (D : Set (List Bool)) (n : ℕ) :
    (Finset.univ.filter fun x : BitString n => List.ofFn x ∈ D).card =
      {w : List Bool | w.length = n ∧ w ∈ D}.ncard := by
  classical
  rw [← Set.ncard_coe_finset (Finset.univ.filter fun x : BitString n => List.ofFn x ∈ D)]
  apply Set.ncard_congr (fun x _ => List.ofFn x)
  · intro x hx
    simpa using hx
  · intro x y _ _ hxy
    exact List.ofFn_injective hxy
  · intro w hw
    rcases hw with ⟨hwlen, hwD⟩
    refine ⟨BitString.ofList n w, ?_, BitString.ofFn_ofList hwlen⟩
    simpa [BitString.ofFn_ofList hwlen] using hwD

/-- Node 5.3 (general form). An oracle that contains no image of `G` and at least half of the
strings of length `d + k` distinguishes `G`. -/
theorem distinguishes_of_forall_notMem {D : Set (List Bool)} {d k : ℕ}
    {G : List Bool → List Bool} (hG : ∀ z : BitString d, G (List.ofFn z) ∉ D)
    (hD : 2 ^ (d + k) ≤ 2 * {x : List Bool | x.length = d + k ∧ x ∈ D}.ncard) :
    Distinguishes D d k G := by
  classical
  have h0 : (Finset.univ.filter fun z : BitString d => G (List.ofFn z) ∈ D).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ => hG z)
  have h1 := card_filter_ofFn_mem_eq_ncard D (d + k)
  have h2 : ((2 : ℝ) ^ (d + k)) ≤
      2 * ((Finset.univ.filter fun y : BitString (d + k) => List.ofFn y ∈ D).card : ℝ) := by
    rw [h1]
    exact_mod_cast hD
  have hpos : (0 : ℝ) < 2 ^ (d + k) := by positivity
  have h3 : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun y : BitString (d + k) => List.ofFn y ∈ D).card : ℝ) /
        2 ^ (d + k) := by
    rw [le_div_iff₀ hpos]
    linarith
  unfold Distinguishes
  have h0' : ((Finset.univ.filter fun z : BitString d => G (List.ofFn z) ∈ D).card : ℝ) = 0 := by
    exact_mod_cast h0
  rw [h0', zero_div, zero_sub, abs_neg]
  exact le_trans h3 (le_abs_self _)

end Cslib.Complexity

namespace Cslib.Kolmogorov

open Cslib.Complexity Cslib.Circuits.Boolean

variable {U : DescriptionMethod (List Bool)}

/-- The self-delimiting code of a number `n` has at most `2 size n + 3` bits. -/
theorem length_sdNat_le (n : ℕ) : (sdNat n).length ≤ 2 * n.size + 3 := by
  rw [length_sdNat]
  have hsize (m : ℕ) : 2 * m.size ≤ m + 2 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m = 0
      · simp [hm]
      by_cases hsmall : m < 4
      · interval_cases m <;> decide
      have hhalf := Nat.size_div_two_add_one hm
      have ih' := ih (m / 2) (by omega)
      rw [← hhalf]
      omega
  have := hsize n.size
  omega

/-- Every additive constant is absorbed by a number together with its self-delimiting code. -/
theorem exists_length_sdNat_add_le (C : ℕ) : ∃ c : ℕ, (sdNat c).length + C + 3 ≤ c := by
  refine ⟨2 ^ (C + 6), ?_⟩
  have hpow : C + 1 ≤ 2 ^ C := by
    induction C with
    | zero => norm_num
    | succ n ih =>
      calc
        n.succ + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ n.succ := by rw [pow_succ]; ring
  rw [length_sdNat]
  have hc : (2 ^ (C + 6)).size = C + 7 := by
    simpa using Nat.size_pow (n := C + 6)
  rw [hc]
  have hs : (C + 7).size ≤ C + 7 := Nat.size_le.2 Nat.lt_two_pow_self
  have hlin : C + 7 + 2 * (C + 7).size + 1 + C + 3 ≤ 4 * C + 25 := by omega
  have hbound : 4 * C + 25 ≤ 64 * (C + 1) := by omega
  calc
    C + 7 + 2 * (C + 7).size + 1 + C + 3 ≤ 4 * C + 25 := hlin
    _ ≤ 64 * (C + 1) := hbound
    _ ≤ 64 * 2 ^ C := Nat.mul_le_mul_left 64 hpow
    _ = 2 ^ (C + 6) := by simpa [pow_add] using (Nat.mul_comm 64 (2 ^ C))

private theorem computable_truthTable_ofFn_map {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} (hg : Computable g) :
    Computable fun xs : List α => xs.map g := by
  let step : List α → ℕ × List β → List β := fun xs p =>
    match xs[p.1]? with
    | none => p.2
    | some a => p.2 ++ [g a]
  have hget : Computable fun p : List α × (ℕ × List β) => p.1[p.2.1]? :=
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
  have hacc : Computable fun p : List α × (ℕ × List β) => p.2.2 :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hbranch : Computable₂ fun p : List α × (ℕ × List β) => fun a : α =>
      p.2.2 ++ [g a] := by
    have h : Computable fun q : (List α × (ℕ × List β)) × α =>
        q.1.2.2 ++ [g q.2] :=
      Computable.list_append.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).to_comp
        (Computable.list_cons.comp (hg.comp Computable.snd) (Computable.const []))
    exact h.to₂
  have hstepRaw : Computable fun q : List α × (ℕ × List β) => step q.1 q.2 := by
    refine Computable.of_eq (Computable.option_casesOn hget hacc hbranch) ?_
    intro q
    dsimp [step]
    cases q.1[q.2.1]? <;> rfl
  have hstep : Computable₂ step := hstepRaw.to₂
  let fold (xs : List α) (n : ℕ) : List β :=
    Nat.rec [] (fun i acc => step xs (i, acc)) n
  have hfold : Computable fun xs : List α => fold xs xs.length := by
    dsimp [fold, step]
    exact Computable.nat_rec Computable.list_length (Computable.const []) hstep
  apply Computable.of_eq hfold
  intro xs
  have heq (n : ℕ) (hn : n ≤ xs.length) :
      Nat.rec (motive := fun _ => List β) []
        (fun i acc => step xs (i, acc)) n = (xs.take n).map g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn' : n < xs.length := by omega
      change step xs (n, Nat.rec [] (fun i acc => step xs (i, acc)) n) = _
      rw [ih (by omega)]
      dsimp only [step]
      simp only [List.getElem?_eq_getElem hn']
      rw [List.take_add_one]
      rw [List.getElem?_eq_getElem hn']
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
  simpa [fold] using heq xs.length (Nat.le_refl _)

private theorem computable_truthTable_ofFn_enumList : Computable BitString.enumList := by
  have hmap : Primrec fun p : (ℕ × List (List Bool)) × List Bool =>
      (false :: p.2) :: (true :: p.2) :: [] := by
    exact Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.list_cons.comp (Primrec.const true) Primrec.snd) (Primrec.const []))
  have hstep : Primrec₂ fun _ : ℕ => fun xs : List (List Bool) =>
      xs.flatMap fun word => [false :: word, true :: word] := by
    have h : Primrec fun p : ℕ × List (List Bool) =>
        p.2.flatMap (fun word => [false :: word, true :: word]) :=
      Primrec.list_flatMap Primrec.snd hmap.to₂
    exact h.to₂
  have hrec : Primrec (Nat.rec (motive := fun _ => List (List Bool)) ([[]] : List (List Bool))
      (fun _ xs => xs.flatMap fun word => [false :: word, true :: word])) :=
    Primrec.nat_rec₁ ([[]] : List (List Bool)) hstep
  exact hrec.to_comp.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [BitString.enumList, ih]

/-- The truth tables of the restrictions of a computable function to the lengths are computable
uniformly in the length. -/
theorem computable_truthTable_ofFn {g : List Bool → Bool} (hg : Computable g) :
    Computable fun ℓ : ℕ => truthTable (fun x : BitString ℓ => g (List.ofFn x)) := by
  have hmap : Computable fun ℓ : ℕ => (BitString.enumList ℓ).map g :=
    (computable_truthTable_ofFn_map hg).comp computable_truthTable_ofFn_enumList
  refine Computable.of_eq hmap ?_
  intro ℓ
  simp only [truthTable, BitString.enumList_eq_map_ofFn, List.map_map]
  rfl

/-- The images of the seeds of the right length under a computable generator built from a
computable function are enumerable uniformly in the two parameters. -/
theorem rePred_generator_image {sl : ℕ × ℕ → ℕ}
    {Γ : ℕ × ℕ × List Bool × List Bool → List Bool} (hsl : Computable sl) (hΓ : Computable Γ)
    {g : List Bool → Bool} (hg : Computable g) :
    REPred fun p : (Fin 2 → ℕ) × List Bool =>
      ∃ z : List Bool, z.length = sl (p.1 0, p.1 1) ∧
        Γ (p.1 0, p.1 1, truthTable (fun x : BitString (p.1 1) => g (List.ofFn x)), z) = p.2 := by
  let Q := (Fin 2 → ℕ) × List Bool
  have hcoord0 : Computable fun v : Fin 2 → ℕ => v 0 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 2))).to_comp
  have hcoord1 : Computable fun v : Fin 2 → ℕ => v 1 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (1 : Fin 2))).to_comp
  have hparam : Computable fun q : Q × List Bool => (q.1.1 0, q.1.1 1) :=
    Computable.pair (hcoord0.comp (Computable.fst.comp Computable.fst))
      (hcoord1.comp (Computable.fst.comp Computable.fst))
  have htable : Computable fun q : Q × List Bool =>
      truthTable (fun x : BitString (q.1.1 1) => g (List.ofFn x)) := by
    exact (computable_truthTable_ofFn hg).comp
      (hcoord1.comp (Computable.fst.comp Computable.fst))
  have hseedLen : Computable fun q : Q × List Bool => q.2.length :=
    Computable.list_length.comp Computable.snd
  have htargetLen : Computable fun q : Q × List Bool => sl (q.1.1 0, q.1.1 1) :=
    hsl.comp hparam
  have hlen : ComputablePred fun q : Q × List Bool =>
      q.2.length = sl (q.1.1 0, q.1.1 1) := by
    exact (Primrec.eq.decide.to_comp.comp hseedLen htargetLen).computablePred
  have hΓarg : Computable fun q : Q × List Bool =>
      (q.1.1 0, q.1.1 1, truthTable (fun x : BitString (q.1.1 1) =>
        g (List.ofFn x)), q.2) := by
    exact Computable.pair
      (hcoord0.comp (Computable.fst.comp Computable.fst))
      (Computable.pair (hcoord1.comp (Computable.fst.comp Computable.fst))
        (Computable.pair htable Computable.snd)
      )
  have hΓvalue : Computable fun q : Q × List Bool =>
      Γ (q.1.1 0, q.1.1 1, truthTable (fun x : BitString (q.1.1 1) =>
        g (List.ofFn x)), q.2) := hΓ.comp hΓarg
  have houtput : Computable fun q : Q × List Bool => q.1.2 :=
    Computable.snd.comp Computable.fst
  have hΓeq : ComputablePred fun q : Q × List Bool =>
      Γ (q.1.1 0, q.1.1 1, truthTable (fun x : BitString (q.1.1 1) =>
        g (List.ofFn x)), q.2) = q.1.2 := by
    exact (Primrec.eq.decide.to_comp.comp hΓvalue houtput).computablePred
  have hpred : ComputablePred (Function.uncurry fun (p : Q) (z : List Bool) =>
      z.length = sl (p.1 0, p.1 1) ∧
        Γ (p.1 0, p.1 1, truthTable (fun x : BitString (p.1 1) =>
          g (List.ofFn x)), z) = p.2) := by
    change ComputablePred (fun q : Q × List Bool =>
      q.2.length = sl (q.1.1 0, q.1.1 1) ∧
        Γ (q.1.1 0, q.1.1 1, truthTable (fun x : BitString (q.1.1 1) =>
          g (List.ofFn x)), q.2) = q.1.2)
    exact Cslib.ForMathlib.ComputablePred.and hlen hΓeq
  exact (Cslib.ForMathlib.ComputablePred.rePred_exists hpred).of_eq fun p => Iff.rfl

/-- A generator has at most `2 ^ d` images of seeds of length `d`. -/
theorem encard_generator_image_le (G : List Bool → List Bool) (d : ℕ) :
    {y : List Bool | ∃ z : List Bool, z.length = d ∧ G z = y}.encard ≤ 2 ^ d := by
  classical
  change (G '' {z : List Bool | z.length = d}).encard ≤ 2 ^ d
  calc
    (G '' {z : List Bool | z.length = d}).encard ≤
        {z : List Bool | z.length = d}.encard := Set.encard_image_le G _
    _ = 2 ^ d := BitString.encard_setOf_length_eq d

/-- Node 5.2 (description bound, by node 1.7(a) with two numbers). The outputs of a computable
generator built from a computable function are described by the self-delimiting codes of the two
parameters and a word of the length of the seed, up to an additive constant that does not depend
on the parameters. -/
theorem IsOptimalPrefix.exists_ecomplexity_generator_le (hU : IsOptimalPrefix U)
    {sl : ℕ × ℕ → ℕ} {Γ : ℕ × ℕ × List Bool × List Bool → List Bool}
    (hsl : Computable sl) (hΓ : Computable Γ) {g : List Bool → Bool} (hg : Computable g) :
    ∃ C : ℕ, ∀ (c ℓ : ℕ) (z : List Bool), z.length = sl (c, ℓ) →
      U.ecomplexity (Γ (c, ℓ, truthTable (fun x : BitString ℓ => g (List.ofFn x)), z)) ≤
        (((sdNat c).length + (sdNat ℓ).length + sl (c, ℓ) + C : ℕ) : ℕ∞) := by
  let W : (Fin 2 → ℕ) → Set (List Bool) := fun v =>
    {y | ∃ z, z.length = sl (v 0, v 1) ∧
      Γ (v 0, v 1, truthTable (fun x : BitString (v 1) => g (List.ofFn x)), z) = y}
  let t : (Fin 2 → ℕ) → ℕ := fun v => sl (v 0, v 1)
  have hcoord0 : Computable fun v : Fin 2 → ℕ => v 0 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 2))).to_comp
  have hcoord1 : Computable fun v : Fin 2 → ℕ => v 1 :=
    (Primrec.fin_app.comp Primrec.id (Primrec.const (1 : Fin 2))).to_comp
  have hidx : Computable fun v : Fin 2 → ℕ => (v 0, v 1) :=
    Computable.pair hcoord0 hcoord1
  have ht : Computable t := hsl.comp hidx
  have hW : REPred fun p : (Fin 2 → ℕ) × List Bool => p.2 ∈ W p.1 := by
    change REPred fun p : (Fin 2 → ℕ) × List Bool =>
      ∃ z, z.length = sl (p.1 0, p.1 1) ∧
        Γ (p.1 0, p.1 1, truthTable (fun x : BitString (p.1 1) =>
          g (List.ofFn x)), z) = p.2
    exact rePred_generator_image hsl hΓ hg
  have hcard : ∀ v : Fin 2 → ℕ, (W v).encard ≤ 2 ^ t v := by
    intro v
    change {y : List Bool | ∃ z, z.length = sl (v 0, v 1) ∧
      Γ (v 0, v 1, truthTable (fun x : BitString (v 1) =>
        g (List.ofFn x)), z) = y}.encard ≤ 2 ^ sl (v 0, v 1)
    exact encard_generator_image_le
      (fun z => Γ (v 0, v 1, truthTable (fun x : BitString (v 1) => g (List.ofFn x)), z))
      (sl (v 0, v 1))
  obtain ⟨C, hC⟩ := hU.exists_ecomplexity_le_sum_sdNat (r := 2) hW ht hcard
  refine ⟨C, fun c ℓ z hz => ?_⟩
  let v : Fin 2 → ℕ := ![c, ℓ]
  have hv0 : v 0 = c := by simp [v]
  have hv1 : v 1 = ℓ := by simp [v]
  have hzW : Γ (c, ℓ, truthTable (fun x : BitString ℓ => g (List.ofFn x)), z) ∈ W v := by
    refine ⟨z, ?_, rfl⟩
    simpa [hv0, hv1] using hz
  have hbound := hC v _ hzW
  have hsum : (∑ i, (sdNat (v i)).length) = (sdNat c).length + (sdNat ℓ).length := by
    simp [Fin.sum_univ_succ, hv0, hv1]
  simpa only [hsum, t, hv0, hv1] using hbound

/-- Node 5.2. For a computable generator stretching by `2 size ℓ + c₁ + 1` bits and a computable
function `g`, there is a constant `c₁` such that no output of the generator built from `g` is a
random string. -/
theorem IsOptimalPrefix.exists_forall_notMem_randomStrings (hU : IsOptimalPrefix U)
    {sl : ℕ × ℕ → ℕ} {Γ : ℕ × ℕ × List Bool × List Bool → List Bool}
    (hsl : Computable sl) (hΓ : Computable Γ)
    (hlen : ∀ (c₁ ℓ : ℕ) (T z : List Bool), z.length = sl (c₁, ℓ) →
      (Γ (c₁, ℓ, T, z)).length = sl (c₁, ℓ) + (2 * ℓ.size + c₁ + 1))
    {g : List Bool → Bool} (hg : Computable g) :
    ∃ c₁ : ℕ, ∀ (ℓ : ℕ) (z : List Bool), z.length = sl (c₁, ℓ) →
      Γ (c₁, ℓ, truthTable (fun x : BitString ℓ => g (List.ofFn x)), z) ∉ randomStrings U := by
  obtain ⟨C, hC⟩ := hU.exists_ecomplexity_generator_le hsl hΓ hg
  obtain ⟨c₁, hc₁⟩ := exists_length_sdNat_add_le C
  refine ⟨c₁, fun ℓ z hz hmem => ?_⟩
  have h1 := hC c₁ ℓ z hz
  have h2 := length_sdNat_le ℓ
  have h3 := hlen c₁ ℓ (truthTable (fun x : BitString ℓ => g (List.ofFn x))) z hz
  rw [mem_randomStrings, h3] at hmem
  have h4 : sl (c₁, ℓ) + (2 * ℓ.size + c₁ + 1) ≤
      (sdNat c₁).length + (sdNat ℓ).length + sl (c₁, ℓ) + C := by
    exact_mod_cast hmem.trans h1
  omega

/-- Node 5.3. The random strings distinguish the generator built from a computable function, for
a suitable constant `c₁` and every length. -/
theorem IsOptimalPrefix.exists_forall_distinguishes (hU : IsOptimalPrefix U)
    {sl : ℕ × ℕ → ℕ} {Γ : ℕ × ℕ × List Bool × List Bool → List Bool}
    (hsl : Computable sl) (hΓ : Computable Γ)
    (hlen : ∀ (c₁ ℓ : ℕ) (T z : List Bool), z.length = sl (c₁, ℓ) →
      (Γ (c₁, ℓ, T, z)).length = sl (c₁, ℓ) + (2 * ℓ.size + c₁ + 1))
    {g : List Bool → Bool} (hg : Computable g) :
    ∃ c₁ : ℕ, ∀ ℓ : ℕ, Distinguishes (randomStrings U) (sl (c₁, ℓ)) (2 * ℓ.size + c₁ + 1)
      (fun z => Γ (c₁, ℓ, truthTable (fun x : BitString ℓ => g (List.ofFn x)), z)) := by
  obtain ⟨c₁, hc₁⟩ := hU.exists_forall_notMem_randomStrings hsl hΓ hlen hg
  exact ⟨c₁, fun ℓ => distinguishes_of_forall_notMem
    (fun z => hc₁ ℓ _ (List.length_ofFn (f := z)))
    (two_pow_le_two_mul_ncard_randomStrings hU.prefixFree _)⟩

/-- **Chapters 4 and 5.** Every computable function is learned relative to the random strings:
some key enumeration succeeds for the oracle `randomStrings U` and the restriction of `g` to
every length. -/
theorem IsOptimalPrefix.exists_keyEnumeration (hU : IsOptimalPrefix U) {g : List Bool → Bool}
    (hg : Computable g) :
    ∃ E : KeyEnumeration, ∀ ℓ : ℕ,
      E.Succeeds (randomStrings U) fun x : BitString ℓ => g (List.ofFn x) := by
  obtain ⟨sl, Γ, hsl, hΓ, hlen, hE⟩ := exists_generator_keyEnumeration
  obtain ⟨c₁, hc₁⟩ := hU.exists_forall_distinguishes hsl hΓ hlen hg
  obtain ⟨E, hE⟩ := hE c₁
  exact ⟨E, fun ℓ => hE _ ℓ _ (hc₁ ℓ)⟩

end Cslib.Kolmogorov
