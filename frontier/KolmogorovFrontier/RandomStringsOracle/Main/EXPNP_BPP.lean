/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Classes.Substitution
public import KolmogorovFrontier.RandomStringsOracle.Generator.Distinguisher
public import KolmogorovFrontier.RandomStringsOracle.Generator.FamilyOracle
public import KolmogorovFrontier.RandomStringsOracle.Selector.Summary
public import KolmogorovFrontier.RandomStringsOracle.Succinct.Krentel

/-!
# `EXP^NP ⊆ BPP^{R_K}`

Every problem in `EXP^NP` is decided with bounded error by a randomized polynomial-time procedure
with access to the set of random strings of prefix-free Kolmogorov complexity (Hirahara, ECCC
TR20-050, Theorem 3.2).

## Main results

* `Cslib.Complexity.KeyEnumeration.lexMaxSuccinct3SAT_mem_BPPWithOracle`: the general form, for
  any oracle that learns the function of a selector.
* `Cslib.Complexity.EXPNP_subset_BPPWithOracle_randomStrings`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Probability Turing.MultiTapeTM
open Cslib.Encoding (encNat)

variable {g : List Bool → Bool}

/-- The number of coins of the combined procedure: the coins of the enumeration and
the coins of the selector for the bound `keyBound ℓ` on the number of keys, at `ℓ = lam |x|`. -/
noncomputable def Selector.keyedCoins (S : Selector g) (E : KeyEnumeration)
    (xl : Succinct3CNFInstance × ℕ) : ℕ :=
  E.coins (S.lam.eval (encSuccinct3CNF xl.1).length) +
    S.coins (xl.1, E.keyBound.eval (S.lam.eval (encSuccinct3CNF xl.1).length))

/-- The combined procedure with the family oracle `B₁`, on an instance with a label
and a coin word: the first block of coins enumerates the keys, the rest is given to the
selector. -/
noncomputable def Selector.keyedRun (S : Selector g) (E : KeyEnumeration) (B₁ : Set (List Bool))
    (z : (Succinct3CNFInstance × ℕ) × List Bool) : Bool :=
  match z with
  | ((x, lab), ρ) =>
    Id.run (OracleComp.interpret (m := Id) (languageOracle B₁)
      (S.program
        (((x, lab), E.keyBound.eval (S.lam.eval (encSuccinct3CNF x).length),
            E.keys (S.lam.eval (encSuccinct3CNF x).length,
              ρ.take (E.coins (S.lam.eval (encSuccinct3CNF x).length)))),
          ρ.drop (E.coins (S.lam.eval (encSuccinct3CNF x).length)))))

/-- The number of coins `keyedCoins` of the combined procedure is computable in polynomial time
from the instance with its label. -/
theorem Selector.computableInPolyTime_keyedCoins (S : Selector g) (E : KeyEnumeration) :
    ComputableInPolyTime (S.keyedCoins E) (encProd encSuccinct3CNF encNat) encUnary := by
  let hlen : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × ℕ => (encSuccinct3CNF z.1).length)
      (encProd encSuccinct3CNF encNat) encUnary :=
    (ComputableInPolyTime.encoding_length encSuccinct3CNF).comp
      (ComputableInPolyTime.fst encSuccinct3CNF encNat)
  let hlam : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × ℕ => S.lam.eval (encSuccinct3CNF z.1).length)
      (encProd encSuccinct3CNF encNat) encUnary :=
    (ComputableInPolyTime.unary_eval S.lam).comp hlen
  have hEcoins : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × ℕ => E.coins (S.lam.eval (encSuccinct3CNF z.1).length))
      (encProd encSuccinct3CNF encNat) encUnary := E.coins_polyTime.comp hlam
  have hkeyBound : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × ℕ =>
        E.keyBound.eval (S.lam.eval (encSuccinct3CNF z.1).length))
      (encProd encSuccinct3CNF encNat) encUnary :=
    (ComputableInPolyTime.unary_eval E.keyBound).comp hlam
  have hselectorInput : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × ℕ =>
        (z.1, E.keyBound.eval (S.lam.eval (encSuccinct3CNF z.1).length)))
      (encProd encSuccinct3CNF encNat) (encProd encSuccinct3CNF encUnary) :=
    (ComputableInPolyTime.fst encSuccinct3CNF encNat).prod hkeyBound
  have hScoins : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × ℕ =>
        S.coins (z.1, E.keyBound.eval (S.lam.eval (encSuccinct3CNF z.1).length)))
      (encProd encSuccinct3CNF encNat) encUnary := S.coins_polyTime.comp hselectorInput
  exact hEcoins.unary_add' hScoins

/-- The combined procedure is polynomial time relative to the family oracle. -/
theorem Selector.computableInPolyTimeWithOracle_keyedRun (S : Selector g) (E : KeyEnumeration)
    (B₁ : Set (List Bool)) :
    ComputableInPolyTimeWithOracle B₁ (S.keyedRun E B₁)
      (encProd (encProd encSuccinct3CNF encNat) encBits) encBool := by
  let ell : ((Succinct3CNFInstance × ℕ) × List Bool) → ℕ := fun z =>
    S.lam.eval (encSuccinct3CNF z.1.1).length
  let coinCount : ((Succinct3CNFInstance × ℕ) × List Bool) → ℕ := fun z => E.coins (ell z)
  let prepare : ((Succinct3CNFInstance × ℕ) × List Bool) →
      ((Succinct3CNFInstance × ℕ) × (ℕ × List (List Bool))) × List Bool := fun z =>
    ((z.1, (E.keyBound.eval (ell z), E.keys (ell z, z.2.take (coinCount z)))),
      z.2.drop (coinCount z))
  have hlen : ComputableInPolyTime (fun z : (Succinct3CNFInstance × ℕ) × List Bool =>
      (encSuccinct3CNF z.1.1).length)
      (encProd (encProd encSuccinct3CNF encNat) encBits) encUnary := by
    fun_prop
  have hell : ComputableInPolyTime ell
      (encProd (encProd encSuccinct3CNF encNat) encBits) encUnary :=
    (ComputableInPolyTime.unary_eval S.lam).comp hlen
  have hcoinCount : ComputableInPolyTime coinCount
      (encProd (encProd encSuccinct3CNF encNat) encBits) encUnary :=
    E.coins_polyTime.comp hell
  have htake : ComputableInPolyTime
      (fun z : (Succinct3CNFInstance × ℕ) × List Bool => z.2.take (coinCount z))
      (encProd (encProd encSuccinct3CNF encNat) encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) hcoinCount
  have hkeys : ComputableInPolyTime
      (fun z : (Succinct3CNFInstance × ℕ) × List Bool =>
        E.keys (ell z, z.2.take (coinCount z)))
      (encProd (encProd encSuccinct3CNF encNat) encBits) (encList encBits) :=
    E.keys_polyTime.comp (hell.prod htake)
  have hbound : ComputableInPolyTime
      (fun z : (Succinct3CNFInstance × ℕ) × List Bool => E.keyBound.eval (ell z))
      (encProd (encProd encSuccinct3CNF encNat) encBits) encUnary :=
    (ComputableInPolyTime.unary_eval E.keyBound).comp hell
  have hdrop : ComputableInPolyTime
      (fun z : (Succinct3CNFInstance × ℕ) × List Bool => z.2.drop (coinCount z))
      (encProd (encProd encSuccinct3CNF encNat) encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) hcoinCount
  have hprepare : ComputableInPolyTime prepare
      (encProd (encProd encSuccinct3CNF encNat) encBits)
      (encProd (encProd (encProd encSuccinct3CNF encNat)
        (encProd encUnary (encList encBits))) encBits) := by
    exact ((ComputableInPolyTime.fst _ _).prod (hbound.prod hkeys)).prod hdrop
  have hprogram : IsOraclePPTOn (encProd (encProd encSuccinct3CNF encNat) encBits) encBool
      (fun z => OracleComp.interpret ProbOracleComp.query (S.program (prepare z))) :=
    S.program_polyTime.preprocess hprepare
  refine ⟨fun z => S.program (prepare z), hprogram, fun z => ?_⟩
  rfl

open Classical in
/-- With the family oracle of a successful key enumeration, the combined
procedure answers correctly on at least two thirds of the coin words. -/
theorem Selector.card_keyedRun (S : Selector g) {D : Set (List Bool)} (E : KeyEnumeration)
    (hE : ∀ ℓ : ℕ, E.Succeeds D fun x : BitString ℓ => g (List.ofFn x))
    (xl : Succinct3CNFInstance × ℕ) :
    2 * 2 ^ S.keyedCoins E xl ≤
      3 * (Finset.univ.filter fun r : BitString (S.keyedCoins E xl) =>
        S.keyedRun E (E.familyOracle D) (xl, List.ofFn r) =
          decide (xl ∈ LexMaxSuccinct3SAT)).card := by
  classical
  rcases xl with ⟨x, lab⟩
  let ℓ := S.lam.eval (encSuccinct3CNF x).length
  let m₁ := E.coins ℓ
  let m₂ := S.coins (x, E.keyBound.eval ℓ)
  let G : BitString m₁ → Prop := fun e =>
    ∃ c ∈ E.keys (ℓ, List.ofFn e), ∀ z : BitString ℓ,
      E.proc.run D (ℓ, List.ofFn z, c) = g (List.ofFn z)
  let P : List Bool → List Bool → Prop := fun e ρ =>
    OracleComp.interpret (m := Id) (languageOracle (E.familyOracle D))
      (S.program (((x, lab), E.keyBound.eval ℓ, E.keys (ℓ, e)), ρ)) =
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)
  let a := (7 * 2 ^ m₁ + 7) / 8
  let b := (15 * 2 ^ m₂ + 15) / 16
  have hEraw : 7 * 2 ^ m₁ ≤ 8 * (Finset.univ.filter fun e : BitString m₁ =>
      ∃ c ∈ E.keys (ℓ, List.ofFn e), ∀ z : BitString ℓ,
        E.proc.run D (ℓ, List.ofFn z, c) = g (List.ofFn z)).card := by
    simpa [KeyEnumeration.Succeeds, m₁] using hE ℓ
  have hGfilter : @Finset.filter (BitString m₁) G
      (fun e => Classical.propDecidable (G e)) Finset.univ = Finset.univ.filter
      (fun e : BitString m₁ =>
      ∃ c ∈ E.keys (ℓ, List.ofFn e), ∀ z : BitString ℓ,
        E.proc.run D (ℓ, List.ofFn z, c) = g (List.ofFn z)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hE' : 7 * 2 ^ m₁ ≤ 8 * (@Finset.filter (BitString m₁) G
      (fun e => Classical.propDecidable (G e)) Finset.univ).card := by
    rw [hGfilter]
    exact hEraw
  have ha : a ≤ (@Finset.filter (BitString m₁) G
      (fun e => Classical.propDecidable (G e)) Finset.univ).card := by
    dsimp [a]
    omega
  have ha' : 7 * 2 ^ m₁ ≤ 8 * a := by
    dsimp [a]
    omega
  have hP : ∀ e : BitString m₁, G e →
      b ≤ (@Finset.filter (BitString m₂)
        (fun ρ => P (List.ofFn e) (List.ofFn ρ))
        (fun ρ => Classical.propDecidable (P (List.ofFn e) (List.ofFn ρ))) Finset.univ).card := by
    intro e he
    obtain ⟨c, hc, hgood⟩ := he
    have hhonest : IsHonestKey g S.lam (E.familyOracle D) x c := by
      intro w hw
      exact E.mem_familyOracle_iff_of_forall hgood hw
    have hcorrect := S.correct (E.familyOracle D) x lab (E.keyBound.eval ℓ)
      (E.keys (ℓ, List.ofFn e)) (E.length_keys_le ℓ (List.ofFn e)) ⟨c, hc, hhonest⟩
    have hcorrect' : 15 * 2 ^ m₂ ≤ 16 * (@Finset.filter (BitString m₂)
        (fun ρ => P (List.ofFn e) (List.ofFn ρ))
        (fun ρ => Classical.propDecidable (P (List.ofFn e) (List.ofFn ρ))) Finset.univ).card := by
      simpa [P, m₂, ℓ] using hcorrect
    dsimp [b]
    omega
  have hb' : 15 * 2 ^ m₂ ≤ 16 * b := by
    dsimp [b]
    omega
  have hblocks := card_filter_append_ge (m₁ := m₁) (m₂ := m₂) (a := a) (b := b)
    (G := G) (P := P) ha hP
  let F : BitString (m₁ + m₂) → Prop := fun r =>
    P ((List.ofFn r).take m₁) ((List.ofFn r).drop m₁)
  let R : BitString (m₁ + m₂) → Prop := fun r =>
    S.keyedRun E (E.familyOracle D) ((x, lab), List.ofFn r) =
      decide ((x, lab) ∈ LexMaxSuccinct3SAT)
  have hcombinedF : a * b ≤ (@Finset.filter (BitString (m₁ + m₂)) F
      (fun r => Classical.propDecidable (F r)) Finset.univ).card := hblocks
  have hfilterFR : @Finset.filter (BitString (m₁ + m₂)) F
      (fun r => Classical.propDecidable (F r)) Finset.univ =
      @Finset.filter (BitString (m₁ + m₂)) R
        (fun r => Classical.propDecidable (R r)) Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [F, P, R, Selector.keyedRun, ℓ, m₁, m₂, Id.run]
  have hfilterR : @Finset.filter (BitString (m₁ + m₂)) R
      (fun r => Classical.propDecidable (R r)) Finset.univ = Finset.univ.filter R :=
    Finset.filter_congr_decidable Finset.univ R (fun r => Classical.propDecidable (R r))
  have hcombined : a * b ≤ (Finset.univ.filter R).card := by
    calc
      a * b ≤ (@Finset.filter (BitString (m₁ + m₂)) F
          (fun r => Classical.propDecidable (F r)) Finset.univ).card := hcombinedF
      _ = (@Finset.filter (BitString (m₁ + m₂)) R
          (fun r => Classical.propDecidable (R r)) Finset.univ).card :=
        congrArg Finset.card hfilterFR
      _ = (Finset.univ.filter R).card := congrArg Finset.card hfilterR
  have hprod : 105 * (2 ^ m₁ * 2 ^ m₂) ≤ 128 * (a * b) := by
    calc
      105 * (2 ^ m₁ * 2 ^ m₂) = (7 * 2 ^ m₁) * (15 * 2 ^ m₂) := by ring
      _ ≤ (8 * a) * (16 * b) := Nat.mul_le_mul ha' hb'
      _ = 128 * (a * b) := by ring
  have hratio : 2 * (2 ^ m₁ * 2 ^ m₂) ≤ 3 * (a * b) := by
    nlinarith [hprod, Nat.zero_le (2 ^ m₁ * 2 ^ m₂)]
  have hcoins : S.keyedCoins E (x, lab) = m₁ + m₂ := by
    simp [Selector.keyedCoins, ℓ, m₁, m₂]
  rw [hcoins]
  calc
    2 * 2 ^ (m₁ + m₂) = 2 * (2 ^ m₁ * 2 ^ m₂) := by rw [pow_add]
    _ ≤ 3 * (a * b) := hratio
    _ ≤ 3 * (Finset.univ.filter R).card := Nat.mul_le_mul_left 3 hcombined

end Cslib.Complexity.MIP

namespace Cslib.Complexity

open Cslib.Kolmogorov Turing.MultiTapeTM
open Cslib.Encoding (encNat)

/-- TR20-050 Theorem 3.2 in the form used here. If a key enumeration succeeds for the
oracle `D` and a function `g` that has a selector, at every length, then `LexMaxSuccinct3SAT` is
decided with bounded error by a randomized polynomial-time procedure with oracle `D`: enumerate
keys and run the selector on the family oracle defined by the evaluation procedure. -/
theorem KeyEnumeration.lexMaxSuccinct3SAT_mem_BPPWithOracle {D : Set (List Bool)}
    {g : List Bool → Bool} (E : KeyEnumeration)
    (hE : ∀ ℓ : ℕ, E.Succeeds D fun x : BitString ℓ => g (List.ofFn x)) (S : MIP.Selector g) :
    MIP.LexMaxSuccinct3SAT ∈ BPPWithOracle D (encProd MIP.encSuccinct3CNF encNat) := by
  classical
  obtain ⟨P₂, hP₂⟩ := E.exists_familyProc
  have hrun := (S.computableInPolyTimeWithOracle_keyedRun E (E.familyOracle D)).of_nonadaptive P₂
    (g := fun y => y) ComputableInPolyTime.id' (fun y => hP₂ D y)
  exact mem_BPPWithOracle_of_coinCount hrun (S.computableInPolyTime_keyedCoins E)
    fun xl => S.card_keyedRun E hE xl

/-- **A1** (TR20-050 Theorem 3.2). For every optimal prefix-free description method `U`:
`EXP^NP ⊆ BPP^{R_K}`. -/
theorem EXPNP_subset_BPPWithOracle_randomStrings {U : DescriptionMethod (List Bool)}
    (hU : IsOptimalPrefix U) {α : Type} (enc : α ↪ List Bool) :
    EXPNP enc ⊆ BPPWithOracle (randomStrings U) enc := by
  intro A hA
  obtain ⟨g, hg, ⟨S⟩⟩ := MIP.exists_selector
  obtain ⟨E, hE⟩ := hU.exists_keyEnumeration hg
  exact (MIP.polyTimeHard_lexMaxSuccinct3SAT enc A hA).mem_BPPWithOracle
    (E.lexMaxSuccinct3SAT_mem_BPPWithOracle hE S)

end Cslib.Complexity
