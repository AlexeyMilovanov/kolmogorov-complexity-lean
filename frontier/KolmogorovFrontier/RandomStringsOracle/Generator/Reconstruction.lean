/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import KolmogorovFrontier.RandomStringsOracle.Classes.CoinBlocks
public import KolmogorovFrontier.RandomStringsOracle.Generator.Composition
public import KolmogorovFrontier.RandomStringsOracle.Generator.KeyEnumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.Order.Floor.Div

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Reconstruction procedures: chaining and enumeration of keys

A *reconstruction procedure* is a polynomial-time nonadaptive oracle procedure on a length
parameter `ℓ` (in unary), a word and a key, where a key consists of `coins ℓ` random bits and
`advice ℓ` advice bits, and the number `2 ^ advice ℓ` of advice words is polynomial in `ℓ`. With
a fixed key the procedure decides a language relative to its oracle. The procedure *achieves* a
property `Q` of languages for an oracle `D` at `ℓ` if for at least a `1 / loss ℓ` fraction of the
random words there is an advice word such that the decided language has the property `Q`.

The decoding steps of the generator (hybrid argument, Goldreich–Levin, direct product,
self-correction) are reconstruction procedures; they are chained by `exists_comp`, and the keys
of the chain are enumerated by `exists_keyEnumeration` (Hirahara, ECCC TR20-050, Lemma 5.5).

## Main definitions

* `Cslib.Complexity.Reconstruction`, `Cslib.Complexity.Reconstruction.decoded`,
  `Cslib.Complexity.Reconstruction.Achieves`.
* `Cslib.Complexity.ComputesFunction`: a language computes a Boolean function on the words of
  its length.

## Main results

* `Cslib.Complexity.Reconstruction.exists_comp`: the chain rule.
* `Cslib.Complexity.Reconstruction.exists_keyEnumeration`: enumeration of keys.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Circuits.Boolean
open Cslib.Encoding (encList)

/-- The language `B` computes the Boolean function `f` on the words of `ℓ` bits. -/
def ComputesFunction {ℓ : ℕ} (B : Set (List Bool)) (f : BooleanFunction ℓ) : Prop :=
  ∀ x : BitString ℓ, List.ofFn x ∈ B ↔ f x = true

/-- The encoding of the input `(ℓ, (y, key))` of a reconstruction procedure, with `ℓ` in unary
and `y`, `key` as bit strings. In this order: the length parameter `ℓ`, as `ℓ` ones, framed by
`Cslib.Encoding.delimit`; the word `y` on which the procedure runs, framed; the key, not framed,
up to the end of the input. There are no tag bits. A key is itself the word
`encProd encBits encBits (random bits, advice bits)`. -/
abbrev encReconstructionInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- A reconstruction procedure: a nonadaptive procedure on `(ℓ, (word, key))`, the numbers of
random bits and of advice bits of a key, a polynomial bound on the number of advice words and a
polynomial `loss`, the inverse of the guaranteed fraction of good random words. A key is the
word `encProd encBits encBits (random bits, advice bits)`. -/
structure Reconstruction where
  /-- The procedure, on `(ℓ, (word, key))`. -/
  proc : NonadaptiveProc encReconstructionInput encBool
  /-- The number of random bits of a key. -/
  coins : ℕ → ℕ
  /-- The number of advice bits of a key. -/
  advice : ℕ → ℕ
  /-- The inverse of the fraction of good random words. -/
  loss : Polynomial ℕ
  /-- A polynomial bound on the number of advice words. -/
  adviceBound : Polynomial ℕ
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins encUnary encUnary
  /-- The number of advice bits is computable in polynomial time, in unary. -/
  advice_polyTime : ComputableInPolyTime advice encUnary encUnary
  /-- The number of advice words is at most `adviceBound ℓ`. -/
  two_pow_advice_le : ∀ ℓ : ℕ, 2 ^ advice ℓ ≤ adviceBound.eval ℓ

namespace Reconstruction

/-- The language decided by the procedure with oracle `D`, at the length parameter `ℓ` and with
the key `key`. -/
def decoded (R : Reconstruction) (D : Set (List Bool)) (ℓ : ℕ) (key : List Bool) :
    Set (List Bool) :=
  {y | R.proc.run D (ℓ, y, key) = true}

/-- A word belongs to the decoded language iff the procedure accepts it with the given key. -/
theorem mem_decoded {R : Reconstruction} {D : Set (List Bool)} {ℓ : ℕ} {key y : List Bool} :
    y ∈ R.decoded D ℓ key ↔ R.proc.run D (ℓ, y, key) = true :=
  Iff.rfl

open Classical in
/-- The procedure `R` achieves the property `Q` for the oracle `D` at `ℓ`: for at least a
`1 / loss ℓ` fraction of the random words `e` there is an advice word `a` such that the language
decided with the key `(e, a)` has the property `Q`. -/
def Achieves (R : Reconstruction) (D : Set (List Bool)) (ℓ : ℕ)
    (Q : Set (List Bool) → Prop) : Prop :=
  2 ^ R.coins ℓ ≤ R.loss.eval ℓ *
    (Finset.univ.filter fun e : BitString (R.coins ℓ) =>
      ∃ a : BitString (R.advice ℓ),
        Q (R.decoded D ℓ (encProd encBits encBits (List.ofFn e, List.ofFn a)))).card

/-- A weaker property is achieved as well. -/
theorem Achieves.mono {R : Reconstruction} {D : Set (List Bool)} {ℓ : ℕ}
    {Q Q' : Set (List Bool) → Prop} (h : R.Achieves D ℓ Q) (hQ : ∀ B, Q B → Q' B) :
    R.Achieves D ℓ Q' := by
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases he with ⟨a, ha⟩
  exact ⟨a, hQ _ ha⟩

/-- The loss is positive at every length at which something is achieved. -/
theorem Achieves.loss_pos {R : Reconstruction} {D : Set (List Bool)} {ℓ : ℕ}
    {Q : Set (List Bool) → Prop} (h : R.Achieves D ℓ Q) : 0 < R.loss.eval ℓ := by
  simp only [Achieves] at h
  have hpow : 0 < 2 ^ R.coins ℓ := Nat.pow_pos (by decide : 0 < 2)
  by_contra hpos
  have hzero : R.loss.eval ℓ = 0 := by omega
  rw [hzero, zero_mul] at h
  omega

/-! ### The chain rule -/

/-- The input of the first procedure of a chain: the length parameter, the word, and the key made
of the first `R.coins ℓ` random bits and the first `R.advice ℓ` advice bits of the given key. -/
def outerInput (R : Reconstruction) (z : ℕ × List Bool × List Bool) :
    ℕ × List Bool × List Bool :=
  let (ℓ, y, key) := z
  (ℓ, y, encProd encBits encBits ((Cslib.Encoding.undelimit key).take (R.coins ℓ),
    (Cslib.Encoding.dropDelimited key).take (R.advice ℓ)))

/-- The input of the second procedure of a chain on a query `q` of the first: the length
parameter, the query, and the key made of the random bits and the advice bits of the given key
that follow those of the first procedure. -/
def innerInput (R : Reconstruction) (z : (ℕ × List Bool × List Bool) × List Bool) :
    ℕ × List Bool × List Bool :=
  let ((ℓ, _, key), q) := z
  (ℓ, q, encProd encBits encBits ((Cslib.Encoding.undelimit key).drop (R.coins ℓ),
    (Cslib.Encoding.dropDelimited key).drop (R.advice ℓ)))

/-- The input of the first procedure of a chain is computed in polynomial time. -/
theorem computableInPolyTime_outerInput (R : Reconstruction) :
    ComputableInPolyTime R.outerInput encReconstructionInput encReconstructionInput := by
  let encInput := encReconstructionInput
  have hLength : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => z.1)
      encInput encUnary := ComputableInPolyTime.fst _ _
  have hTail : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => z.2)
      encInput (encProd encBits encBits) := ComputableInPolyTime.snd _ _
  have hWord : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => z.2.1)
      encInput encBits := (ComputableInPolyTime.fst _ _).comp hTail
  have hKey : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => z.2.2)
      encInput encBits := (ComputableInPolyTime.snd _ _).comp hTail
  have hCoins : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => R.coins z.1)
      encInput encUnary := R.coins_polyTime.comp hLength
  have hAdvice : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => R.advice z.1)
      encInput encUnary := R.advice_polyTime.comp hLength
  have hRandomPrefix : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) =>
        (Cslib.Encoding.undelimit z.2.2).take (R.coins z.1)) encInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.undelimit.comp hKey) hCoins
  have hAdvicePrefix : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) =>
        (Cslib.Encoding.dropDelimited z.2.2).take (R.advice z.1)) encInput encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.dropDelimited.comp hKey) hAdvice
  have hPackedPair : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) =>
        ((Cslib.Encoding.undelimit z.2.2).take (R.coins z.1),
         (Cslib.Encoding.dropDelimited z.2.2).take (R.advice z.1)))
      encInput (encProd encBits encBits) := hRandomPrefix.prod hAdvicePrefix
  have hPacked : ComputableInPolyTime
      (fun z : ℕ × (List Bool × List Bool) => encProd encBits encBits
        ((Cslib.Encoding.undelimit z.2.2).take (R.coins z.1),
         (Cslib.Encoding.dropDelimited z.2.2).take (R.advice z.1))) encInput encBits :=
    ComputableInPolyTime.encoding_comp hPackedPair
  change ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) =>
    (z.1, z.2.1, encProd encBits encBits
      ((Cslib.Encoding.undelimit z.2.2).take (R.coins z.1),
       (Cslib.Encoding.dropDelimited z.2.2).take (R.advice z.1)))) encInput encInput
  exact hLength.prod (hWord.prod hPacked)

/-- The input of the second procedure of a chain is computed in polynomial time. -/
theorem computableInPolyTime_innerInput (R : Reconstruction) :
    ComputableInPolyTime R.innerInput (encProd encReconstructionInput encBits)
      encReconstructionInput := by
  let encArg := encProd encReconstructionInput encBits
  have hFirst : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => z.1)
      encArg encReconstructionInput :=
    ComputableInPolyTime.fst _ _
  have hLength : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => z.1.1)
      encArg encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encBits encBits)).comp hFirst
  have hQuery : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => z.2)
      encArg encBits :=
    ComputableInPolyTime.snd _ _
  have hWordKey : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => z.1.2)
      encArg (encProd encBits encBits) :=
    (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp hFirst
  have hKey : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => z.1.2.2)
      encArg encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp hWordKey
  have hCoins : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => R.coins z.1.1)
      encArg encUnary := R.coins_polyTime.comp hLength
  have hAdvice : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool => R.advice z.1.1)
      encArg encUnary := R.advice_polyTime.comp hLength
  have hRandom := ComputableInPolyTime.undelimit.comp hKey
  have hAdviceBits := ComputableInPolyTime.dropDelimited.comp hKey
  have hRandomTail := ComputableInPolyTime.bitsDropWithInput hRandom hCoins
  have hAdviceTail := ComputableInPolyTime.bitsDropWithInput hAdviceBits hAdvice
  have hKeyOutput : ComputableInPolyTime
      (fun z : (ℕ × List Bool × List Bool) × List Bool =>
        encProd encBits encBits
          ((undelimit z.1.2.2).drop (R.coins z.1.1),
            (dropDelimited z.1.2.2).drop (R.advice z.1.1)))
      encArg encBits := by
    simpa only [Function.comp_def, encProd_apply, encBits_apply] using
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.delimit.comp hRandomTail) hAdviceTail
  exact hLength.prod (hQuery.prod hKeyOutput)

/-- The procedure of a chain: with the key `(e₁ ++ e₂, a₁ ++ a₂)` it runs the first procedure
with the key `(e₁, a₁)`, answering its queries by the second procedure with the key `(e₂, a₂)`.
The lengths of `e₁` and `a₁` are those of the keys of the first procedure. -/
theorem exists_comp_proc (R₁ R₂ : Reconstruction) :
    ∃ P : NonadaptiveProc encReconstructionInput encBool,
      ∀ (D : Set (List Bool)) (ℓ : ℕ) (y e₁ a₁ e₂ a₂ : List Bool),
        e₁.length = R₁.coins ℓ → a₁.length = R₁.advice ℓ →
        P.run D (ℓ, y, encProd encBits encBits (e₁ ++ e₂, a₁ ++ a₂)) =
          R₁.proc.run (R₂.decoded D ℓ (encProd encBits encBits (e₂, a₂)))
            (ℓ, y, encProd encBits encBits (e₁, a₁)) := by
  obtain ⟨P, hP⟩ := NonadaptiveProc.exists_comp_with
    (R₁.proc.preprocess R₁.computableInPolyTime_outerInput)
    (R₂.proc.preprocess R₁.computableInPolyTime_innerInput)
  refine ⟨P, fun D ℓ y e₁ a₁ e₂ a₂ he ha => ?_⟩
  have hout : R₁.outerInput (ℓ, y, encProd encBits encBits (e₁ ++ e₂, a₁ ++ a₂)) =
      (ℓ, y, encProd encBits encBits (e₁, a₁)) := by
    simp only [outerInput, undelimit_encProd_encBits, dropDelimited_encProd_encBits, ← he, ← ha,
      List.take_left]
  have hin : ∀ q, R₁.innerInput ((ℓ, y, encProd encBits encBits (e₁ ++ e₂, a₁ ++ a₂)), q) =
      (ℓ, q, encProd encBits encBits (e₂, a₂)) := fun q => by
    simp only [innerInput, undelimit_encProd_encBits, dropDelimited_encProd_encBits, ← he, ← ha,
      List.drop_left]
  rw [hP, NonadaptiveProc.run_preprocess, hout]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, NonadaptiveProc.run_preprocess, hin, mem_decoded]

open Classical in
private theorem exists_comp_swap_count {m n : ℕ} (P : List Bool → List Bool → Prop) :
    (Finset.univ.filter fun r : BitString (m + n) =>
      P ((List.ofFn r).drop m) ((List.ofFn r).take m)).card =
    (Finset.univ.filter fun r : BitString (n + m) =>
      P ((List.ofFn r).take n) ((List.ofFn r).drop n)).card := by
  rw [BitString.card_filter_ofFn_add m n (fun u v => P v u)]
  rw [BitString.card_filter_ofFn_add n m P]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

set_option maxHeartbeats 1600000 in
-- The finite-product counting and key-composition reductions exceed the default budget.
/-- **The chain rule.** For reconstruction procedures `R₁` and `R₂` there is one procedure `R`
such that: if `R₂` achieves `Q₂` for the oracle `D`, and `R₁` achieves `Q₁` for every oracle with
the property `Q₂`, then `R` achieves `Q₁` for the oracle `D`. The keys of `R` are pairs of keys;
its loss is the product of the losses. -/
theorem exists_comp (R₁ R₂ : Reconstruction) :
    ∃ R : Reconstruction, ∀ (D : Set (List Bool)) (ℓ : ℕ) (Q₁ Q₂ : Set (List Bool) → Prop),
      R₂.Achieves D ℓ Q₂ → (∀ B, Q₂ B → R₁.Achieves B ℓ Q₁) → R.Achieves D ℓ Q₁ := by
  classical
  obtain ⟨P, hP⟩ := exists_comp_proc R₁ R₂
  let R : Reconstruction :=
    { proc := P
      coins := fun ℓ => R₁.coins ℓ + R₂.coins ℓ
      advice := fun ℓ => R₁.advice ℓ + R₂.advice ℓ
      loss := R₁.loss * R₂.loss
      adviceBound := R₁.adviceBound * R₂.adviceBound
      coins_polyTime := R₁.coins_polyTime.unary_add' R₂.coins_polyTime
      advice_polyTime := R₁.advice_polyTime.unary_add' R₂.advice_polyTime
      two_pow_advice_le := by
        intro ℓ
        simp only [Polynomial.eval_mul]
        rw [pow_add]
        exact Nat.mul_le_mul (R₁.two_pow_advice_le ℓ) (R₂.two_pow_advice_le ℓ) }
  refine ⟨R, fun D ℓ Q₁ Q₂ h₂ h₁ => ?_⟩
  let m₁ := R₁.coins ℓ
  let m₂ := R₂.coins ℓ
  let n₁ := R₁.advice ℓ
  let n₂ := R₂.advice ℓ
  let L₁ := R₁.loss.eval ℓ
  let L₂ := R₂.loss.eval ℓ
  let b₁ := 2 ^ m₁ ⌈/⌉ L₁
  let b₂ := 2 ^ m₂ ⌈/⌉ L₂
  let good₂ : BitString m₂ → Prop := fun e₂ =>
    ∃ a₂ : BitString n₂,
      Q₂ (R₂.decoded D ℓ (encProd encBits encBits (List.ofFn e₂, List.ofFn a₂)))
  let dGood₂ : DecidablePred good₂ := fun e₂ => Fintype.decidableExistsFintype
  let good₂Finite : Finset (BitString m₂) :=
    @Finset.filter _ good₂ dGood₂ Finset.univ
  let good₂Classical : Finset (BitString m₂) :=
    @Finset.filter _ good₂ (Classical.decPred good₂) Finset.univ
  let pairGood : List Bool → List Bool → Prop := fun e₂ e₁ =>
    ∃ a₂ : BitString n₂, ∃ a₁ : BitString n₁,
      Q₂ (R₂.decoded D ℓ (encProd encBits encBits (e₂, List.ofFn a₂))) ∧
      Q₁ (R₁.decoded (R₂.decoded D ℓ (encProd encBits encBits (e₂, List.ofFn a₂))) ℓ
        (encProd encBits encBits (e₁, List.ofFn a₁)))
  have h₂fin := h₂
  change 2 ^ m₂ ≤ L₂ * good₂Finite.card at h₂fin
  have h₂filter : good₂Finite = good₂Classical := by
    ext e
    simp only [good₂Finite, good₂Classical, Finset.mem_filter, Finset.mem_univ, true_and]
  have h₂class : 2 ^ m₂ ≤ L₂ * good₂Classical.card := by
    rw [← h₂filter]
    exact h₂fin
  have hL₂ : 0 < L₂ := Reconstruction.Achieves.loss_pos h₂
  have hgood₂ : b₂ ≤ good₂Classical.card :=
    (ceilDiv_le_iff_le_mul hL₂).2 h₂class
  have hgood₂pos : 0 < good₂Classical.card := by
    by_contra hnot
    have hz : good₂Classical.card = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hz] at h₂class
    have hp : 0 < 2 ^ m₂ := Nat.pow_pos (by omega)
    omega
  obtain ⟨e₂, he₂mem⟩ := Finset.card_pos.mp hgood₂pos
  have he₂ : good₂ e₂ := by
    simpa only [good₂Classical, Finset.mem_filter, Finset.mem_univ, true_and] using he₂mem
  obtain ⟨a₂, ha₂⟩ := he₂
  have hAch₁Global := h₁
    (R₂.decoded D ℓ (encProd encBits encBits (List.ofFn e₂, List.ofFn a₂))) ha₂
  have hL₁ : 0 < L₁ := Reconstruction.Achieves.loss_pos hAch₁Global
  have hstep (e₂ : BitString m₂) (he₂ : good₂ e₂) :
      b₁ ≤ (@Finset.filter _ (fun e₁ : BitString m₁ =>
        pairGood (List.ofFn e₂) (List.ofFn e₁))
          (Classical.decPred _) Finset.univ).card := by
    obtain ⟨a₂, ha₂⟩ := he₂
    let B := R₂.decoded D ℓ (encProd encBits encBits (List.ofFn e₂, List.ofFn a₂))
    have hAch₁ := h₁ B ha₂
    change 2 ^ m₁ ≤ L₁ * (Finset.univ.filter fun e₁ : BitString m₁ =>
      ∃ a₁ : BitString n₁,
        Q₁ (R₁.decoded B ℓ (encProd encBits encBits (List.ofFn e₁, List.ofFn a₁)))).card at hAch₁
    have hbase : b₁ ≤ (Finset.univ.filter fun e₁ : BitString m₁ =>
        ∃ a₁ : BitString n₁,
          Q₁ (R₁.decoded B ℓ (encProd encBits encBits (List.ofFn e₁, List.ofFn a₁)))).card :=
      (ceilDiv_le_iff_le_mul hL₁).2 hAch₁
    apply le_trans hbase
    apply Finset.card_le_card
    intro e₁ he₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ ⊢
    obtain ⟨a₁, ha₁⟩ := he₁
    exact ⟨a₂, a₁, ha₂, ha₁⟩
  have hblocks := card_filter_append_ge (m₁ := m₂) (m₂ := m₁) (a := b₂) (b := b₁)
    (G := good₂) (P := pairGood) hgood₂ hstep
  have hswap := exists_comp_swap_count (m := m₁) (n := m₂) pairGood
  let pairSet : Finset (BitString (m₁ + m₂)) :=
    @Finset.filter _ (fun r : BitString (m₁ + m₂) =>
      pairGood ((List.ofFn r).drop m₁) ((List.ofFn r).take m₁))
        (Classical.decPred _) Finset.univ
  have hpairCount : b₂ * b₁ ≤ pairSet.card := by
    change b₂ * b₁ ≤ (@Finset.filter _ (fun r : BitString (m₁ + m₂) =>
      pairGood ((List.ofFn r).drop m₁) ((List.ofFn r).take m₁))
        (Classical.decPred _) Finset.univ).card
    rw [hswap]
    exact hblocks
  have hfinalCount : pairSet.card ≤
      (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
        ∃ a : BitString (n₁ + n₂),
          Q₁ (R.decoded D ℓ (encProd encBits encBits (List.ofFn r, List.ofFn a)))).card := by
    change (@Finset.filter _ (fun r : BitString (m₁ + m₂) =>
      pairGood ((List.ofFn r).drop m₁) ((List.ofFn r).take m₁))
        (Classical.decPred _) Finset.univ).card ≤ _
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨a₂, a₁, hQ₂, hQ₁⟩ := hr
    let e₁ := (List.ofFn r).take m₁
    let e₂ := (List.ofFn r).drop m₁
    have he₁ : e₁.length = m₁ := by simp [e₁]
    have he₂ : e₂.length = m₂ := by simp [e₂]
    have hrun (y : List Bool) :
        P.run D (ℓ, y, encProd encBits encBits
          (List.ofFn r, List.ofFn (Fin.append a₁ a₂))) =
        R₁.proc.run
          (R₂.decoded D ℓ (encProd encBits encBits (e₂, List.ofFn a₂)))
          (ℓ, y, encProd encBits encBits (e₁, List.ofFn a₁)) := by
      have ha₁len : (List.ofFn a₁).length = R₁.advice ℓ := by simp [n₁]
      have h := hP D ℓ y e₁ (List.ofFn a₁) e₂ (List.ofFn a₂) he₁ ha₁len
      change P.run D (ℓ, y, encProd encBits encBits
        (List.ofFn r, List.ofFn (Fin.append a₁ a₂))) = _
      rw [← List.take_append_drop m₁ (List.ofFn r), List.ofFn_fin_append]
      exact h
    have hdecoded :
        R.decoded D ℓ (encProd encBits encBits
          (List.ofFn r, List.ofFn (Fin.append a₁ a₂))) =
        R₁.decoded
          (R₂.decoded D ℓ (encProd encBits encBits (e₂, List.ofFn a₂))) ℓ
          (encProd encBits encBits (e₁, List.ofFn a₁)) := by
      ext y
      change P.run D (ℓ, y, encProd encBits encBits
        (List.ofFn r, List.ofFn (Fin.append a₁ a₂))) = true ↔
        R₁.proc.run (R₂.decoded D ℓ (encProd encBits encBits (e₂, List.ofFn a₂)))
          (ℓ, y, encProd encBits encBits (e₁, List.ofFn a₁)) = true
      rw [hrun y]
    refine ⟨Fin.append a₁ a₂, ?_⟩
    rw [hdecoded]
    exact hQ₁
  have hcount : b₂ * b₁ ≤
      (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
        ∃ a : BitString (n₁ + n₂),
          Q₁ (R.decoded D ℓ (encProd encBits encBits (List.ofFn r, List.ofFn a)))).card :=
    hpairCount.trans hfinalCount
  have hnum₁ : 2 ^ m₁ ≤ L₁ * b₁ := by
    rw [← Nat.nsmul_eq_mul]
    exact le_smul_ceilDiv hL₁
  have hnum₂ : 2 ^ m₂ ≤ L₂ * b₂ := by
    rw [← Nat.nsmul_eq_mul]
    exact le_smul_ceilDiv hL₂
  have hmul : 2 ^ (m₁ + m₂) ≤ (L₁ * L₂) * (b₂ * b₁) := by
    rw [pow_add]
    calc
      2 ^ m₁ * 2 ^ m₂ ≤ (L₁ * b₁) * (L₂ * b₂) := Nat.mul_le_mul hnum₁ hnum₂
      _ = (L₁ * L₂) * (b₂ * b₁) := by ring
  change 2 ^ (m₁ + m₂) ≤ (R₁.loss * R₂.loss).eval ℓ *
    (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
      ∃ a : BitString (n₁ + n₂),
        Q₁ (R.decoded D ℓ (encProd encBits encBits (List.ofFn r, List.ofFn a)))).card
  rw [Polynomial.eval_mul]
  exact hmul.trans (Nat.mul_le_mul_left _ hcount)

/-! ### Enumeration of keys -/

private lemma exists_enumeratedKeys_length_flatMap_le {α β : Type*} (l : List α)
    (f : α → List β) (n : ℕ) (h : ∀ a ∈ l, (f a).length ≤ n) :
    (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : (f a).length ≤ n := h a (by simp)
    have hl : ∀ b ∈ l, (f b).length ≤ n := fun b hb => h b (by simp [hb])
    have htail := ih hl
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    calc
      (f a).length + (l.flatMap f).length ≤ n + l.length * n := Nat.add_le_add ha htail
      _ = (l.length + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_comm _ _

/-- The list of keys of the enumeration: from `3 * loss ℓ` blocks of `coins ℓ` random bits, all
keys `(block, advice word)`. It is computed in polynomial time without oracle queries, and its
length is at most `3 * loss ℓ * adviceBound ℓ` on every word of random bits. -/
theorem exists_enumeratedKeys (R : Reconstruction) :
    ∃ keys : ℕ × List Bool → List (List Bool),
      ComputableInPolyTime keys (encProd encUnary encBits) (encList encBits) ∧
      (∀ (ℓ : ℕ) (e : List Bool),
        (keys (ℓ, e)).length ≤ 3 * R.loss.eval ℓ * R.adviceBound.eval ℓ) ∧
      ∀ (ℓ : ℕ) (e : List Bool) (j : ℕ) (a : BitString (R.advice ℓ)),
        e.length = 3 * R.loss.eval ℓ * R.coins ℓ → j < 3 * R.loss.eval ℓ →
        encProd encBits encBits ((e.drop (j * R.coins ℓ)).take (R.coins ℓ), List.ofFn a) ∈
          keys (ℓ, e) := by
  let keys : ℕ × List Bool → List (List Bool) := fun p =>
    (List.range (3 * R.loss.eval p.1)).flatMap fun j =>
      (Cslib.BitString.enumList (R.advice p.1)).map fun a =>
        encProd encBits encBits ((p.2.drop (j * R.coins p.1)).take (R.coins p.1), a)
  have hInputFst : PolyBounded
      (fun p : ℕ × List Bool => (encProd encUnary encBits p).length) (fun p => p.1) := by
    apply PolyBounded.mono PolyBounded.self
    intro p
    simpa only [encUnary_apply, List.length_replicate] using
      (length_le_encProd_left encUnary encBits p)
  have hAdviceBound : PolyBounded
      (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (fun p => R.adviceBound.eval p.1) := by
    exact PolyBounded.comp
      (PolyBounded.of_polynomiallyBounded id
        (Cslib.PolynomiallyBounded.polynomial_eval R.adviceBound)) hInputFst
  have hEnumBudget : PolyBounded
      (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (fun p => 2 ^ R.advice p.1) :=
    hAdviceBound.mono fun p => R.two_pow_advice_le p.1
  have hAdvice : ComputableInPolyTime (fun p : ℕ × List Bool => R.advice p.1)
      (encProd encUnary encBits) encUnary := by
    exact R.advice_polyTime.comp (ComputableInPolyTime.fst encUnary encBits)
  have hAdviceEnum :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hAdvice hEnumBudget
  have hLossEval : ComputableInPolyTime (fun p : ℕ × List Bool => R.loss.eval p.1)
      (encProd encUnary encBits) encUnary :=
    (ComputableInPolyTime.unary_eval R.loss).comp
      (ComputableInPolyTime.fst encUnary encBits)
  have hCount : ComputableInPolyTime (fun p : ℕ × List Bool => 3 * R.loss.eval p.1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const (encIn := encProd encUnary encBits) 3) hLossEval
  have hIndices : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.range (3 * R.loss.eval p.1))
      (encProd encUnary encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp hCount
  let encBase := encProd encUnary encBits
  let encContext := encProd encBase encUnary
  have hContextFst : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1)
      encContext encBase :=
    ComputableInPolyTime.fst encBase encUnary
  have hLength : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1)
      encContext encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp hContextFst
  have hCoins : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => R.coins q.1.1)
      encContext encUnary := R.coins_polyTime.comp hLength
  have hIndex : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2)
      encContext encUnary := ComputableInPolyTime.snd encBase encUnary
  have hOffset : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => q.2 * R.coins q.1.1) encContext encUnary :=
    ComputableInPolyTime.unary_mul' hIndex hCoins
  have hWord : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2)
      encContext encBits := (ComputableInPolyTime.snd encUnary encBits).comp hContextFst
  have hDropped : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => q.1.2.drop (q.2 * R.coins q.1.1))
      encContext encBits := ComputableInPolyTime.bitsDropWithInput hWord hOffset
  have hBlock : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        (q.1.2.drop (q.2 * R.coins q.1.1)).take (R.coins q.1.1))
      encContext encBits := ComputableInPolyTime.bitsTakeWithInput hDropped hCoins
  have hKey : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × ℕ) × List Bool =>
        encProd encBits encBits
          ((z.1.1.2.drop (z.1.2 * R.coins z.1.1.1)).take (R.coins z.1.1.1), z.2))
      (encProd encContext encBits) encBits := by
    simpa only [encProd_apply, encBits_apply, Function.comp_def] using
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.delimit.comp
          (hBlock.comp (ComputableInPolyTime.fst encContext encBits)))
        (ComputableInPolyTime.snd encContext encBits)
  have hForIndex : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        (Cslib.BitString.enumList (R.advice q.1.1)).map fun a =>
          encProd encBits encBits
            ((q.1.2.drop (q.2 * R.coins q.1.1)).take (R.coins q.1.1), a))
      encContext (encList encBits) := by
    exact ComputableInPolyTime.mapWithInput
      (hAdviceEnum.comp (ComputableInPolyTime.fst (encProd encUnary encBits) encUnary)) hKey
  have hKeys : ComputableInPolyTime keys (encProd encUnary encBits) (encList encBits) := by
    exact ComputableInPolyTime.flatMapWithInput hIndices hForIndex
  refine ⟨keys, hKeys, ?_, ?_⟩
  · intro ℓ e
    dsimp only [keys]
    have hLen := exists_enumeratedKeys_length_flatMap_le
      (List.range (3 * R.loss.eval ℓ))
      (fun j => (Cslib.BitString.enumList (R.advice ℓ)).map fun a =>
        encProd encBits encBits ((e.drop (j * R.coins ℓ)).take (R.coins ℓ), a))
      (2 ^ R.advice ℓ) (by
        intro j hj
        simp only [List.length_map, Cslib.BitString.length_enumList]
        exact Nat.le_refl _)
    calc
      ((List.range (3 * R.loss.eval ℓ)).flatMap fun j =>
          (Cslib.BitString.enumList (R.advice ℓ)).map fun a =>
            encProd encBits encBits ((e.drop (j * R.coins ℓ)).take (R.coins ℓ), a)).length
          ≤ (List.range (3 * R.loss.eval ℓ)).length * 2 ^ R.advice ℓ := hLen
      _ = 3 * R.loss.eval ℓ * 2 ^ R.advice ℓ := by simp
      _ ≤ 3 * R.loss.eval ℓ * R.adviceBound.eval ℓ :=
        Nat.mul_le_mul_left _ (R.two_pow_advice_le ℓ)
  · intro ℓ e j a he hj
    dsimp only [keys]
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    apply List.mem_map.mpr
    refine ⟨List.ofFn a, ?_, rfl⟩
    exact Cslib.BitString.mem_enumList.mpr List.length_ofFn

/-- Node 4.11 (TR20-050, Lemma 5.5). The keys of a reconstruction procedure are enumerated: there
is a key enumeration that succeeds for every oracle `D` and every function `f` on `ℓ` bits such
that the procedure achieves, for `D` at `ℓ`, the property of computing `f`. -/
theorem exists_keyEnumeration (R : Reconstruction) :
    ∃ E : KeyEnumeration, ∀ (D : Set (List Bool)) (ℓ : ℕ) (f : BooleanFunction ℓ),
      R.Achieves D ℓ (fun B => ComputesFunction B f) → E.Succeeds D f := by
  classical
  obtain ⟨keys, hkeysPoly, hkeysBound, hkeysCover⟩ := R.exists_enumeratedKeys
  let E : KeyEnumeration :=
    { proc := R.proc
      coins := fun ℓ => 3 * R.loss.eval ℓ * R.coins ℓ
      keys := keys
      keyBound := Polynomial.C 3 * R.loss * R.adviceBound
      coins_polyTime :=
        ((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.unary_eval R.loss)).unary_mul' R.coins_polyTime
      keys_polyTime := hkeysPoly
      length_keys_le := by
        intro ℓ e
        simpa only [Polynomial.eval_mul, Polynomial.eval_C] using hkeysBound ℓ e }
  refine ⟨E, ?_⟩
  intro D ℓ f hAchieves
  let Good : List Bool → Prop := fun e =>
    ∃ a : BitString (R.advice ℓ),
      ComputesFunction (R.decoded D ℓ (encProd encBits encBits (e, List.ofFn a))) f
  have hAchieves' := hAchieves
  dsimp only [Reconstruction.Achieves] at hAchieves'
  have hRep := card_filter_exists_block_ge (m := R.coins ℓ)
    (L := R.loss.eval ℓ) (r := 3 * R.loss.eval ℓ) (G := Good)
    (hG := by
      convert hAchieves' using 1
      congr 1
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl) (by omega)
  have hComputes_iff (key : List Bool) :
      ComputesFunction (R.decoded D ℓ key) f ↔
        ∀ x : BitString ℓ, R.proc.run D (ℓ, List.ofFn x, key) = f x := by
    constructor
    · intro h x
      apply Bool.eq_iff_iff.mpr
      simpa only [mem_decoded] using h x
    · intro h x
      rw [mem_decoded, h x]
  have hIncl :
      (Finset.univ.filter fun e : BitString ((3 * R.loss.eval ℓ) * R.coins ℓ) =>
        ∃ j < 3 * R.loss.eval ℓ,
          Good (((List.ofFn e).drop (j * R.coins ℓ)).take (R.coins ℓ))).card ≤
      (Finset.univ.filter fun e : BitString ((3 * R.loss.eval ℓ) * R.coins ℓ) =>
        ∃ c ∈ keys (ℓ, List.ofFn e),
          ∀ x : BitString ℓ, R.proc.run D (ℓ, List.ofFn x, c) = f x).card := by
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨j, hj, ha⟩ := he
    obtain ⟨a, hcompute⟩ := ha
    refine ⟨encProd encBits encBits
      (((List.ofFn e).drop (j * R.coins ℓ)).take (R.coins ℓ), List.ofFn a), ?_, ?_⟩
    · apply hkeysCover ℓ (List.ofFn e) j a
      · simp
      · exact hj
    · intro x
      exact (hComputes_iff _).mp hcompute x
  have hRep' : 7 * 2 ^ ((3 * R.loss.eval ℓ) * R.coins ℓ) ≤
      8 * (Finset.univ.filter fun e : BitString ((3 * R.loss.eval ℓ) * R.coins ℓ) =>
        ∃ j < 3 * R.loss.eval ℓ,
          Good (((List.ofFn e).drop (j * R.coins ℓ)).take (R.coins ℓ))).card := by
    convert hRep using 1
    congr 1
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 7 * 2 ^ ((3 * R.loss.eval ℓ) * R.coins ℓ) ≤
      8 * (Finset.univ.filter fun e : BitString ((3 * R.loss.eval ℓ) * R.coins ℓ) =>
        ∃ c ∈ keys (ℓ, List.ofFn e),
          ∀ x : BitString ℓ, R.proc.run D (ℓ, List.ofFn x, c) = f x).card
  exact hRep'.trans (Nat.mul_le_mul_left 8 hIncl)

end Reconstruction

end Cslib.Complexity
