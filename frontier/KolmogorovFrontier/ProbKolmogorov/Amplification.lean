/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import KolmogorovFrontier.ProbKolmogorov.Basic
public import Mathlib.Data.List.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import KolmogorovFrontier.RandomStringsOracle.Classes.CoinBlocks
import KolmogorovFrontier.Shared.SublinearTwoFrames
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix

/-!
# Success amplification for probabilistic and randomized Kolmogorov complexity

Running a description on several independent blocks of coins raises its success probability.

* For `pK^t`: if `K^t(x | y, r) ≤ k` for a `1 / m` fraction of the coin strings `r`, then a
  description that also names the index of a good block gives
  `pK^{q(m t + t + k + |y|)}(x | y) ≤ k + 2 size(m) + 2 size(t) + O(1)`; more generally a
  `num₁ / den₁` quantile is boosted to a `num₂ / den₂` quantile with `B` blocks whenever
  `den₂ (den₁ - num₁)^B ≤ (den₂ - num₂) den₁^B`.
* For `rK^t`: if one program `p` outputs `x` on a `1 / m` fraction of the coin strings, then
  `rK^{q(m + t + |p| + |y|)}(x | y) ≤ |p| + 6 size(m) + 2 size(t) + O(1)`. The new program runs
  `p` on `B = O(m^4)` blocks, keeps the outputs whose empirical frequency exceeds a threshold
  chosen by a pigeonhole argument, and outputs the heavy value of a given lexicographic rank.
  Concentration of the empirical frequencies follows from an exact second-moment identity over
  independent blocks.

Every decoder reads only a prefix of the coin string whose length is determined by the description,
so its running time does not depend on the length of the coin string.

## Main definitions

* `Cslib.Kolmogorov.decodeBitsNat`: the natural number with a given binary expansion.
* `Cslib.Kolmogorov.ampBlockDecode`: run a program on one selected block of coins.
* `Cslib.Kolmogorov.empHeavySelect`: the empirical heavy-set rank selector.
* `Cslib.Kolmogorov.ampHeavyDecode`: run a program on many blocks and select a heavy output.

## Main results

* `Cslib.Kolmogorov.exists_condUniversalTMRunFor_withCoins_of_computableInO`.
* `Cslib.Kolmogorov.exists_coinQuantile_condTimeBoundedAt_le_of_blocks`,
  `Cslib.Kolmogorov.exists_probTimeBoundedAt_two_thirds_le`.
* `Cslib.Kolmogorov.exists_prob_gap_threshold`, `Cslib.Kolmogorov.sum_sq_centered_blocks`,
  `Cslib.Kolmogorov.two_thirds_le_card_empHeavySelect`.
* `Cslib.Kolmogorov.exists_condRTimeBoundedAt_le_of_prob`,
  `Cslib.Kolmogorov.exists_rTimeBoundedAt_le_of_prob`.

## References

* H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira, *Probabilistic Kolmogorov complexity with
  applications to average-case complexity*, CCC 2022 (ECCC TR22-072), Lemma 21.
-/

public section

namespace Cslib.Kolmogorov

/-! ### Uniform programs on coin-carrying conditions -/

/-- If `G` is computable in time `O(T)` on triples `(w, (y, r))`, there is a constant `c` such
that for every `w` a single program `p` with `|p| ≤ |w| + c` outputs `G (w, (y, r))` on the
condition `withCoins y r` within any step budget `t ≥ c (T (w, (y, r)) + 1)`, for all `y` and
`r`. -/
theorem exists_condUniversalTMRunFor_withCoins_of_computableInO
    {G : List Bool × (List Bool × List Bool) → List Bool}
    {T S : List Bool × (List Bool × List Bool) → ℕ}
    (hG : Turing.MultiTapeTM.ComputableInOWithOutput G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ w : List Bool, ∃ p : List Bool,
      p.length ≤ w.length + c ∧
      ∀ (y r : List Bool) (t : ℕ), c * (T (w, (y, r)) + 1) ≤ t →
        DescriptionMethod.condUniversalTMRunFor p (withCoins y r) t = some (G (w, (y, r))) := by
  obtain ⟨c₁, ⟨k, State, hfin, tm, htm⟩, _⟩ := hG
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))
  refine ⟨max c₁ hdr.length, fun w => ⟨hdr ++ w, ?_, fun y r t ht => ?_⟩⟩
  · rw [List.length_append]
    omega
  · have htime : tm.RunsInTime
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          (w, (y, r))) t :=
      (htm (w, (y, r))).2.1.mono
        ((Nat.mul_le_mul_right _ (le_max_left c₁ hdr.length)).trans ht)
    have hmem : G (w, (y, r)) ∈
        ((Cslib.Kolmogorov.DescriptionMethod.ofMultiTapeTM tm).run
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
            (w, (y, r)))).runFor t :=
      Cslib.Kolmogorov.DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr
        ⟨htime, (htm (w, (y, r))).1⟩
    have hprog : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram
        (hdr ++ w) (withCoins y r) =
        hdr ++ Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          (w, (y, r)) := by
      simp [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram, withCoins, hdr]
    rw [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor, hprog,
      Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor_delimit_eDesc_append]
    exact Option.mem_def.mp hmem

/-- If `G` is computable in time `O(T)` on triples `(w, (y, r))`, there is a constant `c` with
`K^t(G (w, (y, r)) | withCoins y r) ≤ |w| + c` whenever `t ≥ c (T (w, (y, r)) + 1)`. -/
theorem exists_condTimeBoundedAt_withCoins_le_of_computableInO
    {G : List Bool × (List Bool × List Bool) → List Bool}
    {T S : List Bool × (List Bool × List Bool) → ℕ}
    (hG : Turing.MultiTapeTM.ComputableInOWithOutput G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits T S) :
    ∃ c : ℕ, ∀ (w y r : List Bool) (t : ℕ),
      c * (T (w, (y, r)) + 1) ≤ t →
        condTimeBoundedAt t (G (w, (y, r))) (withCoins y r) ≤ ((w.length + c : ℕ) : ℕ∞) := by
  obtain ⟨c, hc⟩ := exists_condUniversalTMRunFor_withCoins_of_computableInO hG
  refine ⟨c, ?_⟩
  intro w y r t ht
  obtain ⟨p, hplen, hrun⟩ := hc w
  have hmem : G (w, (y, r)) ∈
      ((DescriptionMethod.condUniversalTM (withCoins y r)).run p).runFor t := by
    rw [DescriptionMethod.condUniversalTM_runFor]
    exact Option.mem_def.mpr (hrun y r t ht)
  change (DescriptionMethod.condUniversalTM (withCoins y r)).etimeBoundedComplexity t
      (G (w, (y, r))) ≤ ((w.length + c : ℕ) : ℕ∞)
  exact (DescriptionMethod.etimeBoundedComplexity_le_length hmem).trans
    (Nat.cast_le.mpr hplen)

/-! ### Block-selecting decoder -/

/-- The natural number whose binary expansion, least significant bit first, is `s`. -/
def decodeBitsNat (s : List Bool) : ℕ := s.foldr Nat.bit 0

/-- The block-selecting evaluator: from `w = delimit j.bits ++ delimit t.bits ++ p₀` it reads `j`,
`t` and `p₀`, and runs `p₀` for `t` steps on the condition `y` together with block `j` of width
`t` of the coin string `r`; a failed run gives `[]`. -/
def ampBlockDecode (inp : List Bool × (List Bool × List Bool)) : List Bool :=
  let w := inp.1
  let y := inp.2.1
  let r := inp.2.2
  let j := decodeBitsNat (Cslib.Encoding.undelimit w)
  let t := decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  let p₀ := Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w)
  let rPref := r.take ((j + 1) * t)
  let blk := (rPref.drop (j * t)).take t
  (DescriptionMethod.condUniversalTMRunFor p₀ (withCoins y blk) t).getD []

/-- On the description `delimit j.bits ++ delimit t.bits ++ p₀`, `ampBlockDecode` runs `p₀` for
`t` steps on block `j` of width `t` of the coin string. -/
theorem ampBlockDecode_spec (j t : ℕ) (p₀ y r : List Bool) :
    ampBlockDecode
        (Cslib.Encoding.delimit j.bits ++ Cslib.Encoding.delimit t.bits ++ p₀, (y, r)) =
      (DescriptionMethod.condUniversalTMRunFor p₀
        (withCoins y ((r.drop (j * t)).take t)) t).getD [] := by
  simp only [ampBlockDecode, decodeBitsNat, List.append_assoc,
    Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append,
    Nat.foldr_bit_bits]
  congr 3
  rw [List.drop_take, List.take_take]
  congr 1
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left, min_self]

private def exists_computableInO_ampBlockDecode_prepare
    (inp : List Bool × (List Bool × List Bool)) :
    List Bool × (List Bool × (ℕ × (ℕ × List Bool))) :=
  let w := inp.1
  let y := inp.2.1
  let r := inp.2.2
  let j := decodeBitsNat (Cslib.Encoding.undelimit w)
  let t := decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  let j' := if t = 0 then 0 else j
  (w, (y, (j', (t, r.take ((j + 1) * t)))))

private def exists_computableInO_ampBlockDecode_core
    (z : List Bool × (List Bool × (ℕ × (ℕ × List Bool)))) : List Bool :=
  let w := z.1
  let y := z.2.1
  let j := z.2.2.1
  let t := z.2.2.2.1
  let rPref := z.2.2.2.2
  let p₀ := Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w)
  let blk := (rPref.drop (j * t)).take t
  (DescriptionMethod.condUniversalTMRunFor p₀ (withCoins y blk) t).getD []

private theorem decodeBitsNat_iteratedDropDelimited_computableInO
    (k : ℕ) :
    Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => decodeBitsNat
        (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun w => 2 * w.length) (fun w => 2 * w.length) := by
  have hdrop : Turing.MultiTapeTM.ComputableInOWithOutput (Cslib.Encoding.dropDelimited^[k])
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits List.length List.length := by
    induction k with
    | zero => exact Turing.MultiTapeTM.ComputableInOWithOutput.id'
    | succ k ih =>
        rw [Function.iterate_succ']
        exact Turing.MultiTapeTM.ComputableInOWithOutput.dropDelimited' ih
  have hraw := Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp
    (Turing.MultiTapeTM.ComputableInOWithOutput.undelimit' hdrop)
  have hdropLen : ∀ n (w : List Bool),
      ((Cslib.Encoding.dropDelimited^[n]) w).length ≤ w.length := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
        intro w
        exact (ih (Cslib.Encoding.dropDelimited w)).trans
          (Turing.MultiTapeTM.length_dropDelimited_le w)
  have hnorm₀ : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => Turing.MultiTapeTM.ofBits
        (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun w => 2 * w.length) (fun w => 2 * w.length) := by
    simpa only [Function.comp_def] using hraw.mono_le (fun w => by
        have hlen := Turing.MultiTapeTM.length_undelimit_le
          ((Cslib.Encoding.dropDelimited^[k]) w)
        have hdropLen := hdropLen k w
        omega) (fun w => by
        have hlen := Turing.MultiTapeTM.length_undelimit_le
          ((Cslib.Encoding.dropDelimited^[k]) w)
        have hdropLen := hdropLen k w
        omega)
  exact hnorm₀.of_enc_eq (g := fun w => decodeBitsNat
    (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w))) (fun _ => rfl)

/-- Parse the two counters, converting the selected index only when the block width is positive.
The unary outputs are computed in time linear in the encoded index-width product and `|w|`.
-/
private theorem ampBlockDecode_parameters_computableInO :
    Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool =>
        let j := decodeBitsNat (Cslib.Encoding.undelimit w)
        let t := decodeBitsNat
          (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
        (if t = 0 then 0 else j, t))
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      (fun w => 10 * (((decodeBitsNat (Cslib.Encoding.undelimit w) + 1) *
        decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))) +
        w.length + 1))
      (fun w => 10 * (((decodeBitsNat (Cslib.Encoding.undelimit w) + 1) *
        decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))) +
        w.length + 1)) := by
  let j : List Bool → ℕ := fun w => decodeBitsNat (Cslib.Encoding.undelimit w)
  let t : List Bool → ℕ := fun w =>
    decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  let L : List Bool → ℕ := fun w => (j w + 1) * t w
  have hjBin :=
    decodeBitsNat_iteratedDropDelimited_computableInO 0
  have htBin :=
    decodeBitsNat_iteratedDropDelimited_computableInO 1
  have hj : Turing.MultiTapeTM.ComputableInOWithOutput j Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary (fun w => 2 * w.length + j w)
      (fun w => 2 * w.length + j w) := by
    simpa [j, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hjBin)
  have ht : Turing.MultiTapeTM.ComputableInOWithOutput t Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary (fun w => 2 * w.length + t w)
      (fun w => 2 * w.length + t w) := by
    simpa [t, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp htBin)
  have hz : Turing.MultiTapeTM.ComputableInOWithOutput (fun w => decide (t w = 0))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool
      (fun w => 2 * w.length) (fun w => 2 * w.length) := by
    simpa [t] using Turing.MultiTapeTM.ComputableInOWithOutput.natIsZero' htBin
  have hg := Turing.MultiTapeTM.ComputableInOWithOutput.iteDecide hz
    (Turing.MultiTapeTM.ComputableInOWithOutput.const (encIn := Turing.MultiTapeTM.encBits)
      (encMid := Turing.MultiTapeTM.encUnary) 0) hj
  have hout := hg.prod ht
  have hbound (w : List Bool) :
      (2 * w.length + (if decide (t w = 0) = true then w.length else
        2 * w.length + j w)) + (2 * w.length + t w) ≤
        10 * (L w + w.length + 1) := by
    by_cases hzero : t w = 0
    · simp [hzero, L]
      omega
    · have hpos : 1 ≤ t w := Nat.one_le_iff_ne_zero.mpr hzero
      have hjle : j w ≤ L w := by
        dsimp [L]
        have h := Nat.mul_le_mul_left (j w + 1) hpos
        simp only [Nat.mul_one] at h
        omega
      have htle : t w ≤ L w := by
        dsimp [L]
        have h : 1 * t w ≤ (j w + 1) * t w :=
          Nat.mul_le_mul_right (t w) (by omega)
        simpa only [Nat.one_mul] using h
      simp [hzero]
      omega
  refine hout.mono_le ?_ ?_
  · intro w
    simpa [L, j, t] using hbound w
  · intro w
    simpa [L, j, t] using hbound w

/-- The decoder's input can be mapped to its parsed parameters and a coin prefix of length
`(j + 1) * t` in polynomial time. -/
private theorem exists_computableInO_ampBlockDecode_prepare_computableInO :
    ∃ q : Polynomial ℕ, ∃ S : List Bool × (List Bool × List Bool) → ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_ampBlockDecode_prepare
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
                Turing.MultiTapeTM.encBits))))
        (fun inp => q.eval (
          ((decodeBitsNat (Cslib.Encoding.undelimit inp.1) + 1) *
            decodeBitsNat (Cslib.Encoding.undelimit
              (Cslib.Encoding.dropDelimited inp.1))) +
            inp.1.length + inp.2.1.length)) S := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let encPair := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  let encParam := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encUnary
  let encArgs := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encUnary
  let j : List Bool → ℕ := fun w => decodeBitsNat (Cslib.Encoding.undelimit w)
  let t : List Bool → ℕ := fun w =>
    decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  let L : List Bool → ℕ := fun w => (j w + 1) * t w
  let jp : List Bool → ℕ := fun w => if t w = 0 then 0 else j w
  let Param : List Bool → ℕ × ℕ := fun w => (jp w, t w)
  let CParam : List Bool → ℕ := fun w => 10 * (L w + w.length + 1)
  let R : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    L inp.1 + inp.1.length + inp.2.1.length
  let Rpair : List Bool × List Bool → ℕ := fun inp =>
    L inp.1 + inp.1.length + inp.2.length
  obtain ⟨TMul, SMul, hTMul, hSMul, hMul⟩ :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.exists_computableInO
  let TpFull : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + CParam inp.1
  let TpPair : List Bool × List Bool → ℕ := fun inp => inp.1.length + CParam inp.1
  let TPlus : List Bool × List Bool → ℕ := fun inp => TpPair inp + jp inp.1
  let TArgs : List Bool × List Bool → ℕ := fun inp => TPlus inp + TpPair inp
  let MArgs : List Bool × List Bool → ℕ × ℕ := fun inp => (jp inp.1 + 1, t inp.1)
  let TLen : List Bool × List Bool → ℕ := fun inp => TArgs inp + TMul (MArgs inp)
  let SLen : List Bool × List Bool → ℕ := fun inp => TArgs inp + SMul (MArgs inp)
  let PrefixT : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + inp.2.1.length + TLen (inp.1, inp.2.1)
  let PrefixS : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + inp.2.1.length + SLen (inp.1, inp.2.1)
  let TFinal : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + (inp.1.length + inp.2.1.length +
      (TpFull inp + (TpFull inp + PrefixT inp)))
  let SFinal : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + (inp.1.length + inp.2.1.length +
      (TpFull inp + (TpFull inp + PrefixS inp)))
  have hW : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => inp.1) encIn
      Turing.MultiTapeTM.encBits (fun inp => inp.1.length) (fun inp => inp.1.length) := by
    simpa [encIn] using Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  have hY : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => inp.2.1) encIn
      Turing.MultiTapeTM.encBits (fun inp => inp.1.length + inp.2.1.length)
      (fun inp => inp.1.length + inp.2.1.length) := by
    simpa [encIn] using Turing.MultiTapeTM.ComputableInOWithOutput.sndAfterTwoFrames
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hParam := ampBlockDecode_parameters_computableInO
  have hParam' : Turing.MultiTapeTM.ComputableInOWithOutput Param
      Turing.MultiTapeTM.encBits encParam
      CParam CParam := by
    simpa [Param, jp, t, j, L, CParam, encParam] using hParam
  have hParamFull : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => Param inp.1) encIn encParam
      TpFull TpFull := by
    simpa [TpFull, CParam, Function.comp_def] using hParam'.comp hW
  have hJFull := hParamFull.fst'
  have hTFull := hParamFull.snd'
  have hFirstPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1) encPair Turing.MultiTapeTM.encBits
      (fun p => p.1.length) (fun p => p.1.length) := by
    simpa [encPair] using Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have hParamPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => Param p.1) encPair encParam
      TpPair TpPair := by
    simpa [TpPair, CParam, Function.comp_def] using hParam'.comp hFirstPair
  have hJPair := hParamPair.fst'
  have hTPair := hParamPair.snd'
  have hJPlus := Turing.MultiTapeTM.ComputableInOWithOutput.unarySucc'.comp hJPair
  have hArgs : Turing.MultiTapeTM.ComputableInOWithOutput MArgs encPair encArgs TArgs TArgs := by
    simpa [MArgs, TArgs, TPlus, TpPair, jp, Param, t] using hJPlus.prod hTPair
  have hLraw := hMul.comp hArgs
  have hL : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => L p.1) encPair Turing.MultiTapeTM.encUnary
      TLen SLen := by
    have h := hLraw.of_enc_eq (g := fun p : List Bool × List Bool => L p.1) fun p => by
      apply congrArg Turing.MultiTapeTM.encUnary
      by_cases ht : t p.1 = 0
      · simp [L, MArgs, jp, ht]
      · simp [L, MArgs, jp, ht]
    simpa [TLen, SLen, TArgs, MArgs] using h
  have hPrefix : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) => inp.2.2.take (L inp.1))
      encIn Turing.MultiTapeTM.encBits PrefixT PrefixS := by
    simpa [PrefixT, PrefixS, TLen, SLen, encIn, encPair] using
      Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterTwoFrames hL
  have hRawPrep : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun inp : List Bool × (List Bool × List Bool) =>
        (inp.1, (inp.2.1,
          ((Param inp.1).1, ((Param inp.1).2, inp.2.2.take (L inp.1))))))
      encIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits)))) TFinal SFinal := by
    simpa [TFinal, SFinal, TpFull, PrefixT, PrefixS, Param, encIn] using
      hW.prod (hY.prod (hJFull.prod (hTFull.prod hPrefix)))
  have hPrep : Turing.MultiTapeTM.ComputableInOWithOutput
      exists_computableInO_ampBlockDecode_prepare encIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits)))) TFinal SFinal := by
    exact hRawPrep.of_enc_eq (g := exists_computableInO_ampBlockDecode_prepare) fun inp => by
      rcases inp with ⟨w, ⟨y, r⟩⟩
      simp [exists_computableInO_ampBlockDecode_prepare, Param, jp, L, j, t]
  have hSize : Turing.MultiTapeTM.PolyBounded R
      (fun inp => inp.1.length) :=
    Turing.MultiTapeTM.PolyBounded.mono (Turing.MultiTapeTM.PolyBounded.self (size := R))
      (fun inp => by dsimp [R]; omega)
  have hSizeY : Turing.MultiTapeTM.PolyBounded R
      (fun inp => inp.1.length + inp.2.1.length) :=
    Turing.MultiTapeTM.PolyBounded.mono (Turing.MultiTapeTM.PolyBounded.self (size := R))
      (fun inp => by dsimp [R]; omega)
  have hTpFull : Turing.MultiTapeTM.PolyBounded R TpFull :=
    Turing.MultiTapeTM.PolyBounded.of_forall_le 11 1 (fun inp => by
      dsimp [TpFull, CParam, R, L]
      simp only [pow_one]
      omega)
  have hjpLe (w : List Bool) : jp w ≤ L w := by
    by_cases ht : t w = 0
    · simp [jp, L, ht]
    · have hp : 1 ≤ t w := Nat.one_le_iff_ne_zero.mpr ht
      have h : j w + 1 ≤ L w := by
        dsimp [L]
        calc
          (j w + 1) = (j w + 1) * 1 := by omega
          _ ≤ (j w + 1) * t w := Nat.mul_le_mul_left (j w + 1) hp
      simp [jp, ht]
      omega
  have htLe (w : List Bool) : t w ≤ L w := by
    by_cases ht : t w = 0
    · simp [L, ht]
    · have h : 1 * t w ≤ (j w + 1) * t w :=
        Nat.mul_le_mul_right (t w) (by omega)
      simpa only [Nat.one_mul, L] using h
  have hTpPair : Turing.MultiTapeTM.PolyBounded Rpair TpPair :=
    Turing.MultiTapeTM.PolyBounded.of_forall_le 11 1 (fun p => by
      dsimp [TpPair, CParam, Rpair, L]
      simp only [pow_one]
      omega)
  have hjpBound : Turing.MultiTapeTM.PolyBounded Rpair (fun p => jp p.1) :=
    Turing.MultiTapeTM.PolyBounded.mono (Turing.MultiTapeTM.PolyBounded.self (size := Rpair))
      (fun p => by have h := hjpLe p.1; dsimp [Rpair]; omega)
  have hTPlus : Turing.MultiTapeTM.PolyBounded Rpair TPlus := by
    simpa [TPlus] using hTpPair.add hjpBound
  have hTArgs : Turing.MultiTapeTM.PolyBounded Rpair TArgs := by
    simpa [TArgs] using hTPlus.add hTpPair
  have hArgsSize : Turing.MultiTapeTM.PolyBounded Rpair
      (fun p => (encArgs (MArgs p)).length) := by
    apply Turing.MultiTapeTM.PolyBounded.of_forall_le 4 1
    intro p
    simp [encArgs, MArgs,
      Turing.MultiTapeTM.encUnary_apply]
    dsimp [Rpair]
    have hj := hjpLe p.1
    have ht := htLe p.1
    omega
  have hMulTime : Turing.MultiTapeTM.PolyBounded Rpair
      (fun p => TMul (MArgs p)) := hTMul.comp hArgsSize
  have hLTime : Turing.MultiTapeTM.PolyBounded Rpair TLen := by
    simpa [TLen] using hTArgs.add hMulTime
  have hRpairTriple : Turing.MultiTapeTM.PolyBounded R
      (fun inp => Rpair (inp.1, inp.2.1)) := by
    simpa [Rpair, R] using (Turing.MultiTapeTM.PolyBounded.self (size := R))
  have hPrefixTime : Turing.MultiTapeTM.PolyBounded R
      PrefixT := by
    apply hSizeY.add
    exact hLTime.comp hRpairTriple
  have hTime : Turing.MultiTapeTM.PolyBounded R TFinal := by
    simpa [TFinal, TpFull, PrefixT, TLen, TArgs, TPlus, TpPair, CParam] using
      hSize.add (hSizeY.add (hTpFull.add (hTpFull.add hPrefixTime)))
  obtain ⟨c, d, hTimeBound⟩ := hTime.exists_le
  let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d
  refine ⟨q, SFinal, ?_⟩
  have hFinalBound (inp : List Bool × (List Bool × List Bool)) :
      TFinal inp ≤ q.eval (R inp) := by
    have h := hTimeBound inp
    simpa [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using h
  exact hPrep.mono_le hFinalBound (fun _ => le_rfl)

/-- Preparing the input preserves the block decoder's output, including at a zero clock. -/
private theorem ampBlockDecode_eq_core_of_prepare
    (inp : List Bool × (List Bool × List Bool)) :
    ampBlockDecode inp =
      exists_computableInO_ampBlockDecode_core
        (exists_computableInO_ampBlockDecode_prepare inp) := by
  rcases inp with ⟨w, yr⟩
  rcases yr with ⟨y, r⟩
  let j := decodeBitsNat (Cslib.Encoding.undelimit w)
  let t := decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited w))
  have hslice : ((r.take ((j + 1) * t)).drop (j * t)).take t =
      (r.drop (j * t)).take t := by
    rw [List.drop_take, List.take_take]
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left, min_self]
  by_cases ht : t = 0
  · simp [ampBlockDecode, exists_computableInO_ampBlockDecode_prepare,
      exists_computableInO_ampBlockDecode_core, t, ht,
      DescriptionMethod.condUniversalTMRunFor_zero]
  · simp [ampBlockDecode, exists_computableInO_ampBlockDecode_prepare,
      exists_computableInO_ampBlockDecode_core, j, t, ht, hslice]

/-- `ampBlockDecode` is computable in time polynomial in `(j + 1) t + |w| + |y|`, where `j` and
`t` are decoded from `w`, independently of the length of the coin string. -/
theorem exists_computableInO_ampBlockDecode :
    ∃ q₀ : Polynomial ℕ, ∃ S : List Bool × (List Bool × List Bool) → ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput ampBlockDecode
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits
        (fun inp =>
          let j := decodeBitsNat (Cslib.Encoding.undelimit inp.1)
          let t := decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1))
          q₀.eval ((j + 1) * t + inp.1.length + inp.2.1.length))
        S := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let encPrepared := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)))
  let R : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    ((decodeBitsNat (Cslib.Encoding.undelimit inp.1) + 1) *
      decodeBitsNat (Cslib.Encoding.undelimit
        (Cslib.Encoding.dropDelimited inp.1))) + inp.1.length + inp.2.1.length
  have hCore : Turing.MultiTapeTM.ComputableInPolyTime
      exists_computableInO_ampBlockDecode_core
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits)))) Turing.MultiTapeTM.encBits := by
    unfold exists_computableInO_ampBlockDecode_core
    fun_prop
  obtain ⟨qA, SA, hA⟩ :=
    exists_computableInO_ampBlockDecode_prepare_computableInO
  obtain ⟨TB, SB, hTB, hSB, hB⟩ :=
    hCore.exists_computableInO
  have hSizeA : Turing.MultiTapeTM.PolyBounded R
      (fun inp => (encPrepared
        (exists_computableInO_ampBlockDecode_prepare inp)).length) := by
    obtain ⟨c, hc⟩ := hA.length_le_time
    have hq : Turing.MultiTapeTM.PolyBounded R (fun inp => qA.eval (R inp)) :=
      Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded R
        (Cslib.PolynomiallyBounded.polynomial_eval qA)
    exact ((Turing.MultiTapeTM.PolyBounded.const c).mul
      (hq.add (Turing.MultiTapeTM.PolyBounded.const 1))).mono fun inp => by
        simpa [R, encPrepared, Turing.MultiTapeTM.length_encProd] using hc inp
  have hTimeB : Turing.MultiTapeTM.PolyBounded R
      (fun inp => TB (exists_computableInO_ampBlockDecode_prepare inp)) :=
    hTB.comp hSizeA
  have hTimeA : Turing.MultiTapeTM.PolyBounded R (fun inp => qA.eval (R inp)) :=
    Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded R
      (Cslib.PolynomiallyBounded.polynomial_eval qA)
  have hTime : Turing.MultiTapeTM.PolyBounded R
      (fun inp => qA.eval (R inp) + TB (exists_computableInO_ampBlockDecode_prepare inp)) :=
    hTimeA.add hTimeB
  obtain ⟨c, d, hc⟩ := hTime.exists_le
  let q₀ : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d
  have hEval (inp : List Bool × (List Bool × List Bool)) :
      qA.eval (R inp) + TB (exists_computableInO_ampBlockDecode_prepare inp) ≤
        q₀.eval (R inp) := by
    simpa [q₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hc inp
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput
      (exists_computableInO_ampBlockDecode_core ∘
        exists_computableInO_ampBlockDecode_prepare) encIn Turing.MultiTapeTM.encBits
      (fun inp => qA.eval (R inp) + TB (exists_computableInO_ampBlockDecode_prepare inp))
      (fun inp => SA inp + SB (exists_computableInO_ampBlockDecode_prepare inp)) := by
    exact hB.comp hA
  have hComp' := hComp.mono_le hEval (fun _ => le_rfl)
  refine ⟨q₀, fun inp => SA inp + SB (exists_computableInO_ampBlockDecode_prepare inp), ?_⟩
  apply hComp'.of_enc_eq (g := ampBlockDecode)
  intro inp
  exact congrArg Turing.MultiTapeTM.encBits
    (ampBlockDecode_eq_core_of_prepare inp)

/-! ### Amplification for `pK^t` -/

/-- The finite-block probability inequality lifts to the full coin string after unused trailing
coins are counted. -/
private theorem block_success_probability_le
    {num₁ den₁ num₂ den₂ B t T : ℕ} (hT : B * t ≤ T)
    (hnum₁ : num₁ ≤ den₁) (hnum₂ : num₂ ≤ den₂)
    (hden₁ : 0 < den₁)
    (hfrac : den₂ * (den₁ - num₁) ^ B ≤ (den₂ - num₂) * den₁ ^ B)
    (P : List Bool → Prop) [DecidablePred P]
    (hgood : num₁ * 2 ^ t ≤ den₁ *
      (Finset.univ.filter fun e : Fin t → Bool => P (List.ofFn e)).card) :
    num₂ * 2 ^ T ≤ den₂ *
      (Finset.univ.filter fun r : Fin T → Bool =>
        ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)).card := by
  let good := (Finset.univ.filter fun e : Fin t → Bool => P (List.ofFn e)).card
  let bad := (Finset.univ.filter fun e : Fin t → Bool => ¬ P (List.ofFn e)).card
  have hpart : good + bad = 2 ^ t := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t → Bool))) (fun e => P (List.ofFn e))
    simpa [good, bad, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using h
  have hbad : den₁ * bad ≤ (den₁ - num₁) * 2 ^ t := by
    have hdecomp : (den₁ - num₁) + num₁ = den₁ := Nat.sub_add_cancel hnum₁
    nlinarith [hgood, hpart, hdecomp]
  have hbadpow : den₁ ^ B * bad ^ B ≤ (den₁ - num₁) ^ B * 2 ^ (B * t) := by
    calc
      den₁ ^ B * bad ^ B = (den₁ * bad) ^ B := by rw [Nat.mul_pow]
      _ ≤ ((den₁ - num₁) * 2 ^ t) ^ B := Nat.pow_le_pow_left hbad B
      _ = (den₁ - num₁) ^ B * 2 ^ (B * t) := by
        rw [Nat.mul_pow, ← pow_mul' (2 : ℕ) B t]
  have hscaled : den₂ * (den₁ ^ B * bad ^ B) ≤
      (den₂ - num₂) * (den₁ ^ B * 2 ^ (B * t)) := by
    calc
      den₂ * (den₁ ^ B * bad ^ B) ≤
          den₂ * ((den₁ - num₁) ^ B * 2 ^ (B * t)) := Nat.mul_le_mul_left den₂ hbadpow
      _ = (den₂ * (den₁ - num₁) ^ B) * 2 ^ (B * t) := by ac_rfl
      _ ≤ ((den₂ - num₂) * den₁ ^ B) * 2 ^ (B * t) :=
        Nat.mul_le_mul_right _ hfrac
      _ = (den₂ - num₂) * (den₁ ^ B * 2 ^ (B * t)) := by ac_rfl
  have hcancel : den₂ * bad ^ B ≤ (den₂ - num₂) * 2 ^ (B * t) := by
    apply Nat.le_of_mul_le_mul_left (c := den₁ ^ B) ?_ (Nat.pow_pos hden₁)
    calc
      den₁ ^ B * (den₂ * bad ^ B) = den₂ * (den₁ ^ B * bad ^ B) := by ac_rfl
      _ ≤ (den₂ - num₂) * (den₁ ^ B * 2 ^ (B * t)) := hscaled
      _ = den₁ ^ B * ((den₂ - num₂) * 2 ^ (B * t)) := by ac_rfl
  let allBad := (Finset.univ.filter fun r : Fin (B * t) → Bool =>
    ∀ j < B, ¬ P (((List.ofFn r).drop (j * t)).take t)).card
  let someGood := (Finset.univ.filter fun r : Fin (B * t) → Bool =>
    ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)).card
  have hallBad : allBad = bad ^ B := by
    change (Finset.univ.filter fun r : Fin (B * t) → Bool =>
      ∀ j < B, ¬ P (((List.ofFn r).drop (j * t)).take t)).card =
      ((Finset.univ.filter fun e : Fin t → Bool => ¬ P (List.ofFn e)).card) ^ B
    convert Cslib.Complexity.card_filter_forall_block_eq (m := t) (k := B)
      (fun e => ¬ P e) using 1
    · congr 1
      ext r
      simp
    · congr 1
      congr 1
      ext e
      simp
  have hpartBlocks : someGood + allBad = 2 ^ (B * t) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (B * t) → Bool)))
      (fun r => ∃ j < B, P (((List.ofFn r).drop (j * t)).take t))
    simpa [someGood, allBad, not_exists, not_and, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hbadBlocks : den₂ * allBad ≤ (den₂ - num₂) * 2 ^ (B * t) := by
    rw [hallBad]
    exact hcancel
  have hbase : num₂ * 2 ^ (B * t) ≤ den₂ * someGood := by
    have hdecomp : (den₂ - num₂) + num₂ = den₂ := Nat.sub_add_cancel hnum₂
    nlinarith [hpartBlocks, hbadBlocks]
  let prefGood (s : List Bool) :=
    ∃ j < B, P ((s.drop (j * t)).take t)
  have hlift := Cslib.BitString.card_filter_take hT prefGood
  have hblock (r : Fin T → Bool) (j : ℕ) (hj : j < B) :
      ((((List.ofFn r).take (B * t)).drop (j * t)).take t) =
        (((List.ofFn r).drop (j * t)).take t) := by
    rw [List.drop_take, List.take_take]
    have hbound : t ≤ B * t - j * t := by
      apply Nat.le_sub_of_add_le
      calc
        t + j * t = (j + 1) * t := by ring
        _ ≤ B * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hj)
    rw [Nat.min_eq_left hbound]
  have hsame :
      (Finset.univ.filter fun r : Fin T → Bool => prefGood ((List.ofFn r).take (B * t))).card =
        (Finset.univ.filter fun r : Fin T → Bool =>
          ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)).card := by
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefGood]
    constructor
    · rintro ⟨j, hj, hP⟩
      exact ⟨j, hj, hblock r j hj ▸ hP⟩
    · rintro ⟨j, hj, hP⟩
      exact ⟨j, hj, (hblock r j hj).symm ▸ hP⟩
  have hTcount :
      (Finset.univ.filter fun r : Fin T → Bool =>
        ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)).card =
        2 ^ (T - B * t) * someGood := by
    calc
      _ = (Finset.univ.filter fun r : Fin T → Bool =>
          prefGood ((List.ofFn r).take (B * t))).card := hsame.symm
      _ = 2 ^ (T - B * t) *
          (Finset.univ.filter fun r : Fin (B * t) → Bool =>
            prefGood (List.ofFn r)).card := hlift
      _ = 2 ^ (T - B * t) * someGood := by rfl
  have hpow : 2 ^ T = 2 ^ (T - B * t) * 2 ^ (B * t) := by
    calc
      2 ^ T = 2 ^ (T - B * t + B * t) := by congr 1; omega
      _ = 2 ^ (T - B * t) * 2 ^ (B * t) := by rw [Nat.pow_add]
  calc
    num₂ * 2 ^ T = 2 ^ (T - B * t) * (num₂ * 2 ^ (B * t)) := by rw [hpow]; ac_rfl
    _ ≤ 2 ^ (T - B * t) * (den₂ * someGood) := Nat.mul_le_mul_left _ hbase
    _ = den₂ * (2 ^ (T - B * t) * someGood) := by ac_rfl
    _ = den₂ * (Finset.univ.filter fun r : Fin T → Bool =>
          ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)).card := by rw [hTcount]

/-- A successful block program gives a description with the stated length and polynomial time
horizon. -/
private theorem exists_coinQuantile_good_block_decoder :
    ∃ (q : Polynomial ℕ) (c : ℕ),
      (∀ B t k : ℕ, ∀ y : List Bool, B * t ≤ q.eval (B * t + t + k + y.length)) ∧
      ∀ {B t k : ℕ} (x y r : List Bool) (j : ℕ) (p : List Bool),
        0 < t → j < B → p.length ≤ k →
        x ∈ DescriptionMethod.condUniversalTMRunFor p
          (withCoins y ((r.drop (j * t)).take t)) t →
        condTimeBoundedAt (q.eval (B * t + t + k + y.length)) x (withCoins y r) ≤
          ((p.length + 2 * Nat.size B + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨q₀, S, hcomp⟩ := exists_computableInO_ampBlockDecode
  let T₀ : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    let j := decodeBitsNat (Cslib.Encoding.undelimit inp.1)
    let t := decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1))
    q₀.eval ((j + 1) * t + inp.1.length + inp.2.1.length)
  change Turing.MultiTapeTM.ComputableInOWithOutput ampBlockDecode
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
    Turing.MultiTapeTM.encBits T₀ S at hcomp
  obtain ⟨c₁, hUniform⟩ :=
    exists_condTimeBoundedAt_withCoins_le_of_computableInO hcomp
  let q : Polynomial ℕ := Polynomial.X + Polynomial.C c₁ *
    (q₀.comp (5 * Polynomial.X + 2) + 1)
  let c : ℕ := c₁ + 2
  refine ⟨q, c, ?_, ?_⟩
  · intro B t k y
    let N := B * t + t + k + y.length
    have hBt : B * t ≤ N := by dsimp [N]; omega
    calc
      B * t ≤ N := hBt
      _ ≤ N + c₁ * (q₀.eval (5 * N + 2) + 1) := Nat.le_add_right _ _
      _ = q.eval N := by simp [q, Polynomial.eval_comp]
  · intro B t k x y r j p ht hj hp hrun
    let w := Cslib.Encoding.delimit j.bits ++ Cslib.Encoding.delimit t.bits ++ p
    let N := B * t + t + k + y.length
    have hjsize : Nat.size j ≤ Nat.size B := Nat.size_le_size hj.le
    have hwlen : w.length ≤ p.length + 2 * Nat.size B + 2 * Nat.size t + 2 := by
      simp [w, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len]
      omega
    have hblock : (j + 1) * t ≤ B * t :=
      Nat.mul_le_mul_right t (Nat.succ_le_of_lt hj)
    have harg : (j + 1) * t + w.length + y.length ≤ 5 * N + 2 := by
      have ht₁ : 1 ≤ t := by omega
      have hBmul : B ≤ B * t := by
        calc
          B = B * 1 := by omega
          _ ≤ B * t := Nat.mul_le_mul_left B ht₁
      have hB : B ≤ N := by dsimp [N]; omega
      have htN : t ≤ N := by dsimp [N]; omega
      have hkN : k ≤ N := by dsimp [N]; omega
      have hyN : y.length ≤ N := by dsimp [N]; omega
      have hwlen' : w.length ≤ k + 2 * B + 2 * t + 2 := by
        have hsizeB : Nat.size B ≤ B := Nat.size_le.2 (by exact Nat.lt_two_pow_self)
        have hsizet : Nat.size t ≤ t := Nat.size_le.2 (by exact Nat.lt_two_pow_self)
        omega
      dsimp [N]
      omega
    have hmono : Monotone q₀.eval := by
      refine Polynomial.induction_on' q₀ ?_ ?_
      · intro p₁ p₂ h₁ h₂ u v huv
        simpa only [Polynomial.eval_add] using Nat.add_le_add (h₁ huv) (h₂ huv)
      · intro n a u v huv
        simp only [Polynomial.eval_monomial]
        exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left huv n)
    have hqeval : q.eval N = N + c₁ * (q₀.eval (5 * N + 2) + 1) := by
      simp [q, Polynomial.eval_comp]
    have hT₀ : T₀ (w, (y, r)) = q₀.eval ((j + 1) * t + w.length + y.length) := by
      simp [T₀, w, decodeBitsNat, List.append_assoc,
        Cslib.Encoding.undelimit_delimit_append,
        Cslib.Encoding.dropDelimited_delimit_append, Nat.foldr_bit_bits]
    have hbudget : c₁ * (T₀ (w, (y, r)) + 1) ≤ q.eval N := by
      rw [hT₀, hqeval]
      calc
        c₁ * (q₀.eval ((j + 1) * t + w.length + y.length) + 1) ≤
            c₁ * (q₀.eval (5 * N + 2) + 1) :=
          Nat.mul_le_mul_left c₁ (Nat.add_le_add_right (hmono harg) 1)
        _ ≤ N + c₁ * (q₀.eval (5 * N + 2) + 1) := by omega
    have hsome : DescriptionMethod.condUniversalTMRunFor p
        (withCoins y ((r.drop (j * t)).take t)) t = some x := by
      exact Option.mem_def.mp hrun
    have hsome' : DescriptionMethod.condUniversalTMRunFor p
        (Cslib.Encoding.delimit y ++ ((r.drop (j * t)).take t)) t = some x := by
      simpa [withCoins] using hsome
    have houtput : ampBlockDecode (w, (y, r)) = x := by
      dsimp [w]
      rw [ampBlockDecode_spec j t p y r]
      simp [hsome']
    have hcost := hUniform w y r (q.eval N) hbudget
    rw [houtput] at hcost
    have hlen : w.length + c₁ ≤ p.length + 2 * Nat.size B + 2 * Nat.size t + c₁ + 2 := by
      omega
    have hcost' : condTimeBoundedAt (q.eval N) x (withCoins y r) ≤
        ((p.length + 2 * Nat.size B + 2 * Nat.size t + c₁ + 2 : ℕ) : ℕ∞) :=
      hcost.trans (Nat.cast_le.mpr hlen)
    simpa [N, c, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcost'

/-- Boosting a coin quantile with `B` blocks: there are a polynomial `q` and a constant `c` such
that if `den₂ (den₁ - num₁)^B ≤ (den₂ - num₂) den₁^B` and the `num₁ / den₁` coin quantile of
`K^t(x | y, r)` is at most `k`, then at `T = q(B t + t + k + |y|)` the `num₂ / den₂` coin quantile
of `K^T(x | y, r)` is at most `k + 2 size(B) + 2 size(t) + c`. -/
theorem exists_coinQuantile_condTimeBoundedAt_le_of_blocks :
    ∃ (q : Polynomial ℕ) (c : ℕ),
      ∀ {num₁ den₁ num₂ den₂ B t k : ℕ} (x y : List Bool),
        num₁ ≤ den₁ → num₂ ≤ den₂ → 0 < den₁ → 0 < den₂ →
        den₂ * (den₁ - num₁) ^ B ≤ (den₂ - num₂) * den₁ ^ B →
        coinQuantile t num₁ den₁ (fun r => condTimeBoundedAt t x (withCoins y r)) ≤ (k : ℕ∞) →
        coinQuantile (q.eval (B * t + t + k + y.length)) num₂ den₂
          (fun r => condTimeBoundedAt (q.eval (B * t + t + k + y.length)) x (withCoins y r)) ≤
          ((k + 2 * Nat.size B + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  classical
  obtain ⟨q, c, hT, hdecode⟩ :=
    exists_coinQuantile_good_block_decoder
  refine ⟨q, c, ?_⟩
  intro num₁ den₁ num₂ den₂ B t k x y hnum₁ hnum₂ hden₁ hden₂ hfrac hcoin
  by_cases hnum₂zero : num₂ = 0
  · rw [coinQuantile_le_natCast_iff]
    simp [hnum₂zero]
  have hnum₁pos : 0 < num₁ := by
    by_contra h
    have hnum₁zero : num₁ = 0 := by omega
    have hfrac' : den₂ * den₁ ^ B ≤ (den₂ - num₂) * den₁ ^ B := by
      simpa [hnum₁zero] using hfrac
    have hcancel := Nat.le_of_mul_le_mul_right hfrac' (Nat.pow_pos hden₁)
    omega
  have ht : 0 < t := by
    by_contra h
    have htzero : t = 0 := by omega
    subst t
    have hcoin' := (coinQuantile_le_natCast_iff 0 num₁ den₁
      (fun r => condTimeBoundedAt 0 x (withCoins y r)) k).mp hcoin
    simp [condTimeBoundedAt_zero] at hcoin'
    omega
  let T := q.eval (B * t + t + k + y.length)
  let P : List Bool → Prop := fun e =>
    condTimeBoundedAt t x (withCoins y e) ≤ (k : ℕ∞)
  let : DecidablePred P := Classical.decPred P
  have hgood : num₁ * 2 ^ t ≤ den₁ *
      (Finset.univ.filter fun e : Fin t → Bool => P (List.ofFn e)).card := by
    convert (coinQuantile_le_natCast_iff t num₁ den₁
      (fun r => condTimeBoundedAt t x (withCoins y r)) k).mp hcoin using 1
    congr 1
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
  have hcount :=
    block_success_probability_le
      (hT B t k y) hnum₁ hnum₂ hden₁ hfrac P hgood
  have hgoodOutput :
      (Finset.univ.filter fun r : Fin T → Bool =>
        ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)) ⊆
      Finset.univ.filter (fun r : Fin T → Bool =>
        condTimeBoundedAt T x (withCoins y (List.ofFn r)) ≤
          ((k + 2 * Nat.size B + 2 * Nat.size t + c : ℕ) : ℕ∞)) := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj, hP⟩
    obtain ⟨p, hp, hout⟩ :=
      (condTimeBoundedAt_le_natCast_iff (t := t) (x := x)
        (y := withCoins y (((List.ofFn r).drop (j * t)).take t)) (k := k)).mp hP
    have hout' : x ∈ DescriptionMethod.condUniversalTMRunFor p
        (withCoins y (((List.ofFn r).drop (j * t)).take t)) t := by
      simpa only [DescriptionMethod.condUniversalTM_runFor] using hout
    have hcost := hdecode (x := x) (y := y) (r := List.ofFn r) (j := j) (p := p)
      ht hj hp hout'
    have hlen : p.length + 2 * Nat.size B + 2 * Nat.size t + c ≤
        k + 2 * Nat.size B + 2 * Nat.size t + c := by omega
    have hcost' : condTimeBoundedAt T x (withCoins y (List.ofFn r)) ≤
        ((k + 2 * Nat.size B + 2 * Nat.size t + c : ℕ) : ℕ∞) :=
      hcost.trans (Nat.cast_le.mpr hlen)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcost'⟩
  have hcard := Finset.card_le_card hgoodOutput
  have hcount' : num₂ * 2 ^ T ≤ den₂ *
      (Finset.univ.filter fun r : Fin T → Bool =>
        ∃ j < B, P (((List.ofFn r).drop (j * t)).take t)).card := by
    convert hcount using 1
  apply (coinQuantile_le_natCast_iff T num₂ den₂
    (fun r => condTimeBoundedAt T x (withCoins y r))
    (k + 2 * Nat.size B + 2 * Nat.size t + c)).mpr
  exact hcount'.trans (Nat.mul_le_mul_left den₂ hcard)

/-- From `1 / m` to `2 / 3`: if `K^t(x | y, r) ≤ k` for a `1 / m` fraction of the coin strings,
then `pK^{q(m t + t + k + |y|)}(x | y) ≤ k + 2 size(m) + 2 size(t) + c`. -/
theorem exists_condProbTimeBoundedAt_two_thirds_le :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (m t k : ℕ) (x y : List Bool),
      coinQuantile t 1 m (fun r => condTimeBoundedAt t x (withCoins y r)) ≤ (k : ℕ∞) →
      condProbTimeBoundedAt (q.eval (m * t + t + k + y.length)) x y ≤
        ((k + 2 * Nat.size m + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨q₁, c₁, hblocks⟩ := exists_coinQuantile_condTimeBoundedAt_le_of_blocks
  let q : Polynomial ℕ := q₁.comp (3 * Polynomial.X)
  let c : ℕ := c₁ + 4
  refine ⟨q, c, ?_⟩
  intro m t k x y hcoin
  by_cases hm : m = 0
  · subst m
    have hcount := (coinQuantile_le_natCast_iff t 1 0
      (fun r => condTimeBoundedAt t x (withCoins y r)) k).mp hcoin
    have hpos : 0 < 2 ^ t := Nat.pow_pos (by decide)
    simp only [Nat.one_mul, Nat.zero_mul] at hcount
    omega
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hml : 1 ≤ m := by omega
    have hbern : (m - 1) ^ m + m * (m - 1) ^ (m - 1) ≤ m ^ m := by
      simpa [Nat.sub_add_cancel hml] using
        (pow_add_mul_le_add_pow (a := m - 1) (b := 1) (by omega) (by omega) m)
    have hterm : (m - 1) ^ m ≤ m * (m - 1) ^ (m - 1) := by
      calc
        (m - 1) ^ m = (m - 1) ^ (m - 1 + 1) := by congr 1; omega
        _ = (m - 1) ^ (m - 1) * (m - 1) := by rw [pow_succ]
        _ ≤ (m - 1) ^ (m - 1) * m :=
          Nat.mul_le_mul_left _ (Nat.sub_le m 1)
        _ = m * (m - 1) ^ (m - 1) := by ac_rfl
    have hhalf : 2 * (m - 1) ^ m ≤ m ^ m := by
      calc
        2 * (m - 1) ^ m = (m - 1) ^ m + (m - 1) ^ m := by omega
        _ ≤ (m - 1) ^ m + m * (m - 1) ^ (m - 1) := Nat.add_le_add_left hterm _
        _ ≤ m ^ m := hbern
    have hbase : 8 * (m - 1) ^ (3 * m) ≤ m ^ (3 * m) := by
      simpa [Nat.mul_pow, pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        (Nat.pow_le_pow_left hhalf 3)
    have hfrac : 3 * (m - 1) ^ (3 * m) ≤ (3 - 2) * m ^ (3 * m) := by
      have h : 3 * (m - 1) ^ (3 * m) ≤ 8 * (m - 1) ^ (3 * m) :=
        Nat.mul_le_mul_right _ (by omega)
      simpa using h.trans hbase
    have hblock := hblocks (num₁ := 1) (den₁ := m) (num₂ := 2) (den₂ := 3)
      (B := 3 * m) (t := t) (k := k) x y
      (by omega) (by omega) hmpos (by omega) hfrac hcoin
    have hprob₁ : condProbTimeBoundedAt
        (q₁.eval (3 * m * t + t + k + y.length)) x y ≤
          ((k + 2 * Nat.size (3 * m) + 2 * Nat.size t + c₁ : ℕ) : ℕ∞) := by
      simpa [condProbTimeBoundedAt, Nat.mul_assoc] using hblock
    have hsize : Nat.size (3 * m) ≤ Nat.size m + 2 := by
      apply Nat.size_le.mpr
      calc
        3 * m < 4 * m := by omega
        _ < 4 * 2 ^ Nat.size m := Nat.mul_lt_mul_of_pos_left
          (Nat.lt_size_self m) (by norm_num)
        _ = 2 ^ (Nat.size m + 2) := by rw [Nat.pow_add]; ring
    let N := m * t + t + k + y.length
    have harg : 3 * m * t + t + k + y.length ≤ 3 * N := by
      dsimp [N]
      calc
        3 * m * t + t + k + y.length ≤ 3 * m * t + 3 * t + 3 * k + 3 * y.length := by omega
        _ = 3 * (m * t + t + k + y.length) := by ring
    have hmono : Monotone q₁.eval := by
      refine Polynomial.induction_on' q₁ ?_ ?_
      · intro p₁ p₂ h₁ h₂ u v huv
        simpa only [Polynomial.eval_add] using Nat.add_le_add (h₁ huv) (h₂ huv)
      · intro n a u v huv
        simp only [Polynomial.eval_monomial]
        exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left huv n)
    have htime : q₁.eval (3 * m * t + t + k + y.length) ≤ q.eval N := by
      have hq : q.eval N = q₁.eval (3 * N) := by
        simp [q, Polynomial.eval_comp]
      rw [hq]
      exact hmono harg
    have hsize' : k + 2 * Nat.size (3 * m) + 2 * Nat.size t + c₁ ≤
        k + 2 * Nat.size m + 2 * Nat.size t + c := by
      dsimp [c]
      omega
    have hprob₂ : condProbTimeBoundedAt (q.eval N) x y ≤
        ((k + 2 * Nat.size m + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
      exact (condProbTimeBoundedAt_antitone x y htime).trans
        (hprob₁.trans (Nat.cast_le.mpr hsize'))
    simpa [N] using hprob₂

/-- From `1 / m` to `2 / 3`: if `K^t(x | r) ≤ k` for a `1 / m` fraction of the coin strings,
then `pK^{q(m t + t + k)}(x) ≤ k + 2 size(m) + 2 size(t) + c`. -/
theorem exists_probTimeBoundedAt_two_thirds_le :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (m t k : ℕ) (x : List Bool),
      coinQuantile t 1 m (fun r => condTimeBoundedAt t x (withCoins [] r)) ≤ (k : ℕ∞) →
      probTimeBoundedAt (q.eval (m * t + t + k)) x ≤
        ((k + 2 * Nat.size m + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨q, c, h⟩ := exists_condProbTimeBoundedAt_two_thirds_le
  exact ⟨q, c, fun m t k x hx => by simpa using h m t k x [] hx⟩

/-! ### Combinatorics of the empirical heavy set -/

/-- A probability-gap threshold: let weights `N` on a finite set `S` sum to at most `W > 0`, and
let `x ∈ S` have weight at least `W / m`. With `D = 4 m (2 m + 1)`, some `j < 2 m + 1` gives a
threshold `A = 2 (2 m + 1) + 2 j + 1` whose heavy set `H = {z ∈ S | (A + 1) W ≤ D N z}` contains
`x`, has at most `2 m` elements, and is separated from the rest of `S` by
`D N z ≤ (A - 1) W`. -/
theorem exists_prob_gap_threshold {α : Type*} (S : Finset α) (N : α → ℕ)
    {W m : ℕ} (hW : 0 < W) (hm : 0 < m) (hsum : ∑ z ∈ S, N z ≤ W) {x : α} (hxS : x ∈ S)
    (hx : W ≤ m * N x) :
    ∃ j < 2 * m + 1,
      let D := 4 * m * (2 * m + 1)
      let A := 2 * (2 * m + 1) + 2 * j + 1
      let H := S.filter (fun z => (A + 1) * W ≤ D * N z)
      x ∈ H ∧ H.card ≤ 2 * m ∧ ∀ z ∈ S, z ∉ H → D * N z ≤ (A - 1) * W := by
  classical
  let M := 2 * m + 1
  let D := 4 * m * M
  let U := S.filter (fun z => W ≤ 2 * m * N z)
  have hM : 0 < M := by dsimp [M]; omega
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hconst : U.card * W = ∑ z ∈ U, W := by
    simp [Finset.sum_const]
  have hUpoint : (∑ z ∈ U, W) ≤ ∑ z ∈ U, 2 * m * N z := by
    apply Finset.sum_le_sum
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hUweights : (∑ z ∈ U, 2 * m * N z) ≤ 2 * m * W := by
    calc
      _ ≤ ∑ z ∈ S, 2 * m * N z := Finset.sum_le_sum_of_subset hUS
      _ = 2 * m * (∑ z ∈ S, N z) := by rw [← Finset.mul_sum]
      _ ≤ 2 * m * W := Nat.mul_le_mul_left _ hsum
  have hUcard : U.card ≤ 2 * m := by
    apply Nat.le_of_mul_le_mul_right ?_ hW
    calc
      U.card * W = ∑ z ∈ U, W := hconst
      _ ≤ ∑ z ∈ U, 2 * m * N z := hUpoint
      _ ≤ 2 * m * W := hUweights
  let B : ℕ → Finset α := fun j => S.filter fun z =>
    (2 * M + 2 * j) * W ≤ D * N z ∧ D * N z < (2 * M + 2 * j + 2) * W
  have hBsubset : ∀ j, B j ⊆ U := by
    intro j z hz
    have hz' := Finset.mem_filter.mp hz
    have hmul : (2 * M) * W ≤ (2 * M) * (2 * m * N z) := by
      calc
        (2 * M) * W ≤ (2 * M + 2 * j) * W :=
          Nat.mul_le_mul_right W (by omega)
        _ ≤ D * N z := hz'.2.1
        _ = (2 * M) * (2 * m * N z) := by dsimp [D]; ring
    exact Finset.mem_filter.mpr ⟨hz'.1,
      (Nat.mul_le_mul_left_iff (by omega : 0 < 2 * M)).mp hmul⟩
  have hpair : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    rw [Finset.pairwiseDisjoint_iff]
    intro i hi j hj hinter
    by_contra hne
    rcases hinter with ⟨z, hz⟩
    rcases Finset.mem_inter.mp hz with ⟨hzi, hzj⟩
    have hzi' := Finset.mem_filter.mp hzi
    have hzj' := Finset.mem_filter.mp hzj
    rcases ne_iff_lt_or_gt.mp hne with hij | hji
    · have hcoeff : 2 * M + 2 * i + 2 ≤ 2 * M + 2 * j := by omega
      have hcross : (2 * M + 2 * i + 2) * W ≤ (2 * M + 2 * j) * W :=
        Nat.mul_le_mul_right W hcoeff
      omega
    · have hcoeff : 2 * M + 2 * j + 2 ≤ 2 * M + 2 * i := by omega
      have hcross : (2 * M + 2 * j + 2) * W ≤ (2 * M + 2 * i) * W :=
        Nat.mul_le_mul_right W hcoeff
      omega
  have hUnion : (Finset.range M).biUnion B ⊆ U := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨j, hj, hzB⟩
    exact hBsubset j hzB
  have hsumB : (∑ j ∈ Finset.range M, (B j).card) ≤ 2 * m := by
    calc
      _ = ((Finset.range M).biUnion B).card := (Finset.card_biUnion hpair).symm
      _ ≤ U.card := Finset.card_le_card hUnion
      _ ≤ 2 * m := hUcard
  have hex : ∃ j, j ∈ Finset.range M ∧ (B j).card = 0 := by
    by_contra hnone
    have hone : ∀ j ∈ Finset.range M, 1 ≤ (B j).card := by
      intro j hj
      have hne : (B j).card ≠ 0 := by
        intro hz
        exact hnone ⟨j, hj, hz⟩
      exact Nat.one_le_iff_ne_zero.mpr hne
    have hcardle : M ≤ ∑ j ∈ Finset.range M, (B j).card := by
      calc
        M = (Finset.range M).card := by simp
        _ = ∑ j ∈ Finset.range M, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range M, (B j).card := by
          apply Finset.sum_le_sum
          intro j hj
          exact hone j hj
    have : M ≤ 2 * m := hcardle.trans hsumB
    dsimp [M] at this
    omega
  obtain ⟨j, hjrange, hjzero⟩ := hex
  have hj : j < M := Finset.mem_range.mp hjrange
  have hempty : B j = ∅ := Finset.card_eq_zero.mp hjzero
  let A := 2 * M + 2 * j + 1
  let H : Finset α := S.filter fun z => (A + 1) * W ≤ D * N z
  refine ⟨j, ?_, ?_⟩
  · simpa [M] using hj
  · change x ∈ H ∧ H.card ≤ 2 * m ∧ ∀ z ∈ S, z ∉ H → D * N z ≤ (A - 1) * W
    have hAupper : A + 1 ≤ 4 * M := by dsimp [A]; omega
    have hxH : x ∈ H := by
      apply Finset.mem_filter.mpr
      refine ⟨hxS, ?_⟩
      calc
        (A + 1) * W ≤ (4 * M) * W := Nat.mul_le_mul_right W hAupper
        _ ≤ (4 * M) * (m * N x) := Nat.mul_le_mul_left _ hx
        _ = D * N x := by dsimp [D]; ring
    have hHsub : H ⊆ U := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hmul : (2 * M) * W ≤ (2 * M) * (2 * m * N z) := by
        calc
          (2 * M) * W ≤ (A + 1) * W :=
            Nat.mul_le_mul_right W (by dsimp [A]; omega)
          _ ≤ D * N z := hz'.2
          _ = (2 * M) * (2 * m * N z) := by dsimp [D]; ring
      exact Finset.mem_filter.mpr ⟨hz'.1,
        (Nat.mul_le_mul_left_iff (by omega : 0 < 2 * M)).mp hmul⟩
    refine ⟨hxH, (Finset.card_le_card hHsub).trans hUcard, ?_⟩
    intro z hzS hzH
    have hnot : ¬ ((A + 1) * W ≤ D * N z) := by
      intro h
      exact hzH (Finset.mem_filter.mpr ⟨hzS, h⟩)
    have hupper : D * N z < (2 * M + 2 * j + 2) * W := by
      have hlt := Nat.lt_of_not_ge hnot
      have heq : A + 1 = 2 * M + 2 * j + 2 := by dsimp [A]
      rw [heq] at hlt
      exact hlt
    have hnotlower : ¬ ((2 * M + 2 * j) * W ≤ D * N z) := by
      intro hlow
      have hzB : z ∈ B j := by
        simp only [B, Finset.mem_filter]
        exact ⟨hzS, hlow, hupper⟩
      rw [hempty] at hzB
      simp at hzB
    have hlow : D * N z < (2 * M + 2 * j) * W := Nat.lt_of_not_ge hnotlower
    have heq : A - 1 = 2 * M + 2 * j := by dsimp [A]
    rw [heq]
    exact Nat.le_of_lt hlow

/-- The centered contribution of one uniform block has mean zero. -/
private theorem single_block_centered_sum_eq_zero {t : ℕ}
    (P : List Bool → Bool) :
    let W : ℤ := 2 ^ t
    let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
      P (List.ofFn c) = true).card : ℤ)
    (∑ u : Cslib.BitString t,
      ((if P (List.ofFn u) = true then W else 0) - M)) = 0 := by
  classical
  dsimp only
  let A : Finset (Cslib.BitString t) :=
    Finset.univ.filter fun u => P (List.ofFn u) = true
  have hM : (A.card : ℤ) = (Finset.univ.filter fun c : Fin t → Bool =>
      P (List.ofFn c) = true).card := rfl
  have hW : (Fintype.card (Cslib.BitString t) : ℤ) = (2 : ℤ) ^ t := by
    norm_cast
    exact Cslib.BitString.card
  have hsum : (∑ u : Cslib.BitString t,
      (if P (List.ofFn u) = true then (1 : ℤ) else 0)) = A.card := by
    rw [← Finset.sum_filter]
    simp [A]
  calc
    (∑ u : Cslib.BitString t,
        ((if P (List.ofFn u) = true then (2 : ℤ) ^ t else 0) -
          (Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card)) =
        ((2 : ℤ) ^ t * A.card) - (Fintype.card (Cslib.BitString t) : ℤ) * A.card := by
      rw [Finset.sum_sub_distrib]
      have hgood : (∑ u : Cslib.BitString t,
          if P (List.ofFn u) = true then (2 : ℤ) ^ t else 0) = (2 : ℤ) ^ t * A.card := by
        calc
          _ = (2 : ℤ) ^ t * ∑ u : Cslib.BitString t,
                (if P (List.ofFn u) = true then (1 : ℤ) else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro u hu
              by_cases h : P (List.ofFn u) = true <;> simp [h]
          _ = _ := by rw [hsum]
      rw [hgood]
      simp [hM, Finset.sum_const]
    _ = 0 := by rw [hW, hM]; ring

/-- The squared centered contribution of one uniform block has the stated second moment. -/
private theorem single_block_centered_sum_sq_eq_variance {t : ℕ}
    (P : List Bool → Bool) :
    let W : ℤ := 2 ^ t
    let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
      P (List.ofFn c) = true).card : ℤ)
    (∑ u : Cslib.BitString t,
      ((if P (List.ofFn u) = true then W else 0) - M) ^ 2) =
      W * M * (W - M) := by
  classical
  dsimp only
  let A : Finset (Cslib.BitString t) :=
    Finset.univ.filter fun u => P (List.ofFn u) = true
  let Afalse : Finset (Cslib.BitString t) :=
    Finset.univ.filter fun u => P (List.ofFn u) ≠ true
  have hM : (A.card : ℤ) = (Finset.univ.filter fun c : Fin t → Bool =>
      P (List.ofFn c) = true).card := rfl
  have hW : (Fintype.card (Cslib.BitString t) : ℤ) = (2 : ℤ) ^ t := by
    norm_cast
    exact Cslib.BitString.card
  have hpart : (A.card : ℤ) + Afalse.card = (Fintype.card (Cslib.BitString t) : ℤ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Cslib.BitString t)))
      (fun u => P (List.ofFn u) = true)
    simpa [A, Afalse] using congrArg (fun n : ℕ => (n : ℤ)) h
  have hM' : (A.card : ℤ) =
      (Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card := hM
  have hsplit : (∑ u : Cslib.BitString t,
      ((if P (List.ofFn u) = true then (2 : ℤ) ^ t else 0) -
        (Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card) ^ 2) =
      A.card * ((2 : ℤ) ^ t - A.card) ^ 2 + Afalse.card * A.card ^ 2 := by
    calc
      _ = ∑ u : Cslib.BitString t,
          if P (List.ofFn u) = true then ((2 : ℤ) ^ t - A.card) ^ 2
          else A.card ^ 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        by_cases h : P (List.ofFn u) = true <;> simp [h, hM]
      _ = ∑ u : Cslib.BitString t,
          (((2 : ℤ) ^ t - A.card) ^ 2 *
              (if P (List.ofFn u) = true then 1 else 0) +
            A.card ^ 2 * (if P (List.ofFn u) ≠ true then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro u hu
        by_cases h : P (List.ofFn u) = true <;> simp [h]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        simp [A, Afalse, Finset.sum_const]
  rw [hsplit]
  rw [hM']
  rw [hW] at hpart
  have hA : (A.card : ℤ) =
      (Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card := hM
  have hAc : (Afalse.card : ℤ) = (2 : ℤ) ^ t - A.card := by omega
  rw [hAc]
  rw [hA]
  ring

/-- Splitting off the first block reduces the `B + 1` identity to the single-block moments and
the `B`-block identity. -/
private theorem centered_block_sum_sq_succ {B t : ℕ} (P : List Bool → Bool)
    (hmean :
      let W : ℤ := 2 ^ t
      let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
        P (List.ofFn c) = true).card : ℤ)
      (∑ u : Cslib.BitString t,
        ((if P (List.ofFn u) = true then W else 0) - M)) = 0)
    (hsecond :
      let W : ℤ := 2 ^ t
      let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
        P (List.ofFn c) = true).card : ℤ)
      (∑ u : Cslib.BitString t,
        ((if P (List.ofFn u) = true then W else 0) - M) ^ 2) =
        W * M * (W - M))
    (hB :
      let W : ℤ := 2 ^ t
      let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
        P (List.ofFn c) = true).card : ℤ)
      (∑ ω : Fin B → Cslib.BitString t,
        (W * ((Finset.univ.filter fun i : Fin B =>
          P (List.ofFn (ω i)) = true).card : ℤ) - B * M) ^ 2) =
        B * W ^ B * M * (W - M)) :
    let W : ℤ := 2 ^ t
    let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
      P (List.ofFn c) = true).card : ℤ)
    (∑ ω : Fin (B + 1) → Cslib.BitString t,
      (W * ((Finset.univ.filter fun i : Fin (B + 1) =>
        P (List.ofFn (ω i)) = true).card : ℤ) - (B + 1) * M) ^ 2) =
      (B + 1) * W ^ (B + 1) * M * (W - M) := by
  classical
  let W : ℤ := 2 ^ t
  let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
    P (List.ofFn c) = true).card : ℤ)
  let X : Cslib.BitString t → ℤ := fun u =>
    (if P (List.ofFn u) = true then W else 0) - M
  let Y : (Fin B → Cslib.BitString t) → ℤ := fun ω =>
    W * ((Finset.univ.filter fun i : Fin B =>
      P (List.ofFn (ω i)) = true).card : ℤ) - B * M
  change (∑ ω : Fin (B + 1) → Cslib.BitString t,
      (W * ((Finset.univ.filter fun i : Fin (B + 1) =>
        P (List.ofFn (ω i)) = true).card : ℤ) - (B + 1) * M) ^ 2) =
    (B + 1) * W ^ (B + 1) * M * (W - M)
  change (∑ u : Cslib.BitString t,
      ((if P (List.ofFn u) = true then W else 0) - M)) = 0 at hmean
  change (∑ u : Cslib.BitString t,
      ((if P (List.ofFn u) = true then W else 0) - M) ^ 2) =
      W * M * (W - M) at hsecond
  change (∑ ω : Fin B → Cslib.BitString t, Y ω ^ 2) =
      B * W ^ B * M * (W - M) at hB
  let e := Fin.consEquiv (fun _ : Fin (B + 1) => Cslib.BitString t)
  have hval (u : Cslib.BitString t) (ω : Fin B → Cslib.BitString t) :
      W * ((Finset.univ.filter fun i : Fin (B + 1) =>
        P (List.ofFn (e (u, ω) i)) = true).card : ℤ) - (B + 1) * M =
      X u + Y ω := by
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    push_cast
    dsimp [X, Y]
    by_cases h : P (List.ofFn u) = true <;> simp [h] <;> ring
  have hsingle (u : Cslib.BitString t) :
      (∑ ω : Fin B → Cslib.BitString t, (X u + Y ω) ^ 2) =
        (Fintype.card (Fin B → Cslib.BitString t) : ℤ) * X u ^ 2 +
          2 * X u * (∑ ω : Fin B → Cslib.BitString t, Y ω) +
          ∑ ω : Fin B → Cslib.BitString t, Y ω ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ]
  have hfirstsum :
      (∑ u : Cslib.BitString t,
        (Fintype.card (Fin B → Cslib.BitString t) : ℤ) * X u ^ 2) =
        (Fintype.card (Fin B → Cslib.BitString t) : ℤ) *
          (∑ u : Cslib.BitString t, X u ^ 2) := by
    rw [← Finset.mul_sum]
  have hcross :
      (∑ u : Cslib.BitString t,
        2 * X u * (∑ ω : Fin B → Cslib.BitString t, Y ω)) =
        2 * (∑ u : Cslib.BitString t, X u) *
          (∑ ω : Fin B → Cslib.BitString t, Y ω) := by
    calc
      _ = ∑ u : Cslib.BitString t,
          2 * (X u * (∑ ω : Fin B → Cslib.BitString t, Y ω)) := by
        congr 1
        funext u
        ring
      _ = 2 * ∑ u : Cslib.BitString t,
          X u * (∑ ω : Fin B → Cslib.BitString t, Y ω) := by rw [Finset.mul_sum]
      _ = 2 * ((∑ u : Cslib.BitString t, X u) *
          (∑ ω : Fin B → Cslib.BitString t, Y ω)) := by rw [← Finset.sum_mul]
      _ = _ := by ring
  have hconstsum :
      (∑ u : Cslib.BitString t,
        ∑ ω : Fin B → Cslib.BitString t, Y ω ^ 2) =
        (Fintype.card (Cslib.BitString t) : ℤ) *
          (∑ ω : Fin B → Cslib.BitString t, Y ω ^ 2) := by
    simp [Finset.sum_const]
  have hsum :
      (∑ ω : Fin (B + 1) → Cslib.BitString t,
        (W * ((Finset.univ.filter fun i : Fin (B + 1) =>
          P (List.ofFn (ω i)) = true).card : ℤ) - (B + 1) * M) ^ 2) =
        (Fintype.card (Fin B → Cslib.BitString t) : ℤ) *
            (∑ u : Cslib.BitString t, X u ^ 2) +
          2 * (∑ u : Cslib.BitString t, X u) *
            (∑ ω : Fin B → Cslib.BitString t, Y ω) +
          (Fintype.card (Cslib.BitString t) : ℤ) *
            (∑ ω : Fin B → Cslib.BitString t, Y ω ^ 2) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [hval]
    calc
      _ = ∑ u : Cslib.BitString t,
            ((Fintype.card (Fin B → Cslib.BitString t) : ℤ) * X u ^ 2 +
              2 * X u * (∑ ω : Fin B → Cslib.BitString t, Y ω) +
              ∑ ω : Fin B → Cslib.BitString t, Y ω ^ 2) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hsingle u
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [hfirstsum, hcross, hconstsum]
  have hcardα : (Fintype.card (Cslib.BitString t) : ℤ) = W := by
    simp [W]
  have hcardω : (Fintype.card (Fin B → Cslib.BitString t) : ℤ) = W ^ B := by
    simp [W]
  rw [hsum, hcardω, hcardα, hmean, hsecond, hB, pow_succ]
  ring

/-- The centered second moment of the number of blocks satisfying `P`: with `W = 2^t` and
`M = #{c ∈ {0,1}^t | P c}`, the sum over `ω ∈ ({0,1}^t)^B` of
`(W · #{i | P (ω i)} - B M)^2` equals `B W^B M (W - M)`. -/
theorem sum_sq_centered_blocks {B t : ℕ} (P : List Bool → Bool) :
    let W : ℤ := 2 ^ t
    let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool => P (List.ofFn c) = true).card : ℤ)
    (∑ ω : Fin B → Cslib.BitString t,
      (W * ((Finset.univ.filter fun i : Fin B => P (List.ofFn (ω i)) = true).card : ℤ) -
        B * M) ^ 2) =
      B * W ^ B * M * (W - M) := by
  classical
  let W : ℤ := 2 ^ t
  let M : ℤ := ((Finset.univ.filter fun c : Fin t → Bool =>
    P (List.ofFn c) = true).card : ℤ)
  change (∑ ω : Fin B → Cslib.BitString t,
    (W * ((Finset.univ.filter fun i : Fin B => P (List.ofFn (ω i)) = true).card : ℤ) -
      B * M) ^ 2) = B * W ^ B * M * (W - M)
  have hmean := single_block_centered_sum_eq_zero (t := t) P
  have hsecond := single_block_centered_sum_sq_eq_variance (t := t) P
  induction B with
  | zero => simp [W, M]
  | succ B ih =>
      simpa [W, M, Nat.succ_eq_add_one] using
        (centered_block_sum_sq_succ P hmean hsecond ih)

/-- The empirical heavy-set rank selector: among the values occurring in `outs` at least `τ`
times, listed without repetition, return the one with exactly `idx` lexicographically smaller
heavy values (or `[]` if there is none). -/
def empHeavySelect (τ idx : ℕ) (outs : List (Option (List Bool))) : List Bool :=
  let vals := outs.filterMap id
  let heavy := (vals.eraseDupsBy (· == ·)).filter (fun z => decide (τ ≤ vals.count z))
  (heavy.find? (fun z => decide (heavy.countP (fun w => decide (w < z)) = idx))).getD []

/-- If `τ > 0` and the values occurring at least `τ` times in `outs` are exactly the elements of
`H`, then the selector with the rank of `x ∈ H` in `H` returns `x`. -/
theorem empHeavySelect_eq_of_count_iff {τ : ℕ} (hτ : 0 < τ)
    (outs : List (Option (List Bool))) (H : Finset (List Bool)) {x : List Bool} (hx : x ∈ H)
    (hH : ∀ z : List Bool, τ ≤ (outs.filterMap id).count z ↔ z ∈ H) :
    empHeavySelect τ (H.filter (· < x)).card outs = x := by
  classical
  let vals := outs.filterMap id
  let uniq := vals.eraseDupsBy (· == ·)
  let heavy := uniq.filter (fun z => decide (τ ≤ vals.count z))
  have hrel : (fun a b : List Bool => a == b) = fun a b => decide (a = b) := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have huniqMem : ∀ z : List Bool, z ∈ uniq ↔ z ∈ vals := by
    intro z
    dsimp [uniq]
    rw [hrel]
    exact List.mem_eraseDupsBy_eq
  have huniqNodup : uniq.Nodup := by
    dsimp [uniq]
    rw [hrel]
    exact List.nodup_eraseDupsBy_eq vals
  have hheavyMem : ∀ z : List Bool, z ∈ heavy ↔ z ∈ H := by
    intro z
    simp only [heavy, List.mem_filter, decide_eq_true_eq]
    rw [huniqMem z]
    constructor
    · rintro ⟨_, hz⟩
      exact (hH z).mp hz
    · intro hz
      have hcount : τ ≤ vals.count z := (hH z).mpr hz
      exact ⟨(List.count_pos_iff).mp (lt_of_lt_of_le hτ hcount), hcount⟩
  have hheavyNodup : heavy.Nodup := huniqNodup.filter _
  have hrank (z : List Bool) :
      heavy.countP (fun w => decide (w < z)) = (H.filter (· < z)).card := by
    rw [List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hheavyNodup.filter _)]
    have hfilter : (heavy.filter fun w => decide (w < z)).toFinset = H.filter (· < z) := by
      ext w
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
        decide_eq_true_eq]
      rw [hheavyMem w]
    rw [hfilter]
  have hrank_inj : ∀ {a b : List Bool}, a ∈ H → b ∈ H →
      (H.filter (· < a)).card = (H.filter (· < b)).card → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hab' | hab' | hba
    · have hsub : H.filter (· < a) ⊆ H.filter (· < b) := by
        intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hab'⟩
      have hstrict : H.filter (· < a) ⊂ H.filter (· < b) :=
        (Finset.ssubset_iff_of_subset hsub).2 ⟨a, by simp [ha, hab'], by simp⟩
      have hcard := Finset.card_lt_card hstrict
      omega
    · exact hab'
    · have hsub : H.filter (· < b) ⊆ H.filter (· < a) := by
        intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hba⟩
      have hstrict : H.filter (· < b) ⊂ H.filter (· < a) :=
        (Finset.ssubset_iff_of_subset hsub).2 ⟨b, by simp [hb, hba], by simp⟩
      have hcard := Finset.card_lt_card hstrict
      omega
  change (heavy.find? (fun z =>
    decide (heavy.countP (fun w => decide (w < z)) = (H.filter (· < x)).card))).getD [] = x
  have hxheavy : x ∈ heavy := (hheavyMem x).2 hx
  have hsome : (heavy.find? (fun z =>
      decide (heavy.countP (fun w => decide (w < z)) =
        (H.filter (· < x)).card))).isSome = true := by
    apply List.find?_isSome.mpr
    refine ⟨x, hxheavy, ?_⟩
    simp [hrank x]
  obtain ⟨z, hfind⟩ : ∃ z, heavy.find? (fun z =>
      decide (heavy.countP (fun w => decide (w < z)) = (H.filter (· < x)).card)) = some z := by
    cases h : heavy.find? (fun z =>
        decide (heavy.countP (fun w => decide (w < z)) = (H.filter (· < x)).card)) with
    | none => simp [h] at hsome
    | some z => exact ⟨z, rfl⟩
  have hzheavy : z ∈ heavy := List.mem_of_find?_eq_some hfind
  have hzpred := List.find?_some hfind
  have hzrank : heavy.countP (fun w => decide (w < z)) = (H.filter (· < x)).card :=
    of_decide_eq_true hzpred
  have hzH : z ∈ H := (hheavyMem z).mp hzheavy
  have hzrank' : (H.filter (· < z)).card = (H.filter (· < x)).card := by
    rw [← hrank z]
    exact hzrank
  have hzx : z = x := hrank_inj hzH hx hzrank'
  rw [hfind, hzx]
  rfl

private def two_thirds_le_card_empHeavySelect_outputs (f : List Bool → Option (List Bool))
    (B t : ℕ) (r : Fin (B * t) → Bool) : List (Option (List Bool)) :=
  (List.range B).map fun i => f (((List.ofFn r).drop (i * t)).take t)

private def two_thirds_le_card_empHeavySelect_count (f : List Bool → Option (List Bool))
    (B t : ℕ) (r : Fin (B * t) → Bool) (z : List Bool) : ℕ :=
  ((two_thirds_le_card_empHeavySelect_outputs f B t r).filterMap id).count z

/-- The frequencies of distinct outputs on all `t`-bit inputs have total mass at most the number
of inputs, and every positive frequency belongs to the finite output support. -/
private theorem empHeavySelect_output_mass
    (f : List Bool → Option (List Bool)) (t : ℕ) :
    let S : Finset (List Bool) := Finset.univ.biUnion fun c : Fin t → Bool =>
      (f (List.ofFn c)).toFinset
    let N : List Bool → ℕ := fun z =>
      (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card
    (∑ z ∈ S, N z ≤ 2 ^ t) ∧ (∀ z, 0 < N z → z ∈ S) := by
  classical
  dsimp only
  let S : Finset (List Bool) := Finset.univ.biUnion fun c : Fin t → Bool =>
    (f (List.ofFn c)).toFinset
  let N : List Bool → ℕ := fun z =>
    (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card
  let fiber : List Bool → Finset (Fin t → Bool) := fun z =>
    Finset.univ.filter fun c => f (List.ofFn c) = some z
  have hdisj : (S : Set (List Bool)).PairwiseDisjoint fiber := by
    rw [Finset.pairwiseDisjoint_iff]
    intro z hz z' hz' hinter
    by_contra hne
    rcases hinter with ⟨c, hc⟩
    rcases Finset.mem_inter.mp hc with ⟨hc, hc'⟩
    have hcz := (Finset.mem_filter.mp hc).2
    have hcz' := (Finset.mem_filter.mp hc').2
    exact hne (Option.some.inj (hcz.symm.trans hcz'))
  have hmass : (∑ z ∈ S, N z) = (S.biUnion fiber).card := by
    exact (Finset.card_biUnion hdisj).symm
  have hsubset : S.biUnion fiber ⊆ Finset.univ := by
    intro c hc
    exact Finset.mem_univ c
  refine ⟨?_, ?_⟩
  · rw [hmass]
    calc
      (S.biUnion fiber).card ≤ Finset.univ.card := Finset.card_le_card hsubset
      _ = 2 ^ t := by simp
  · intro z hz
    have hz' : ∃ c : Fin t → Bool, f (List.ofFn c) = some z := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by simpa [N, fiber] using hz)
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
    rcases hz' with ⟨c, hc⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨c, Finset.mem_univ _, ?_⟩
    simp [hc]

private theorem empHeavySelect_count_eq_block_count
    (f : List Bool → Option (List Bool)) (B t : ℕ)
    (r : Fin (B * t) → Bool) (z : List Bool) :
    two_thirds_le_card_empHeavySelect_count f B t r z =
      (Finset.univ.filter fun i : Fin B =>
        f (List.ofFn ((Cslib.BitString.blocksEquiv r) i)) = some z).card := by
  classical
  have hrow (i : Fin B) :
      ((List.ofFn r).drop (i.val * t)).take t =
        List.ofFn ((Cslib.BitString.blocksEquiv r) i) := by
    have hmul : i.val * t + t ≤ B * t := by
      calc
        i.val * t + t = (i.val + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ B * t := Nat.mul_le_mul_right t (by omega)
    have hdrop : t ≤ ((List.ofFn r).drop (i.val * t)).length := by
      simp only [List.length_drop, List.length_ofFn]
      omega
    calc
      _ = Cslib.BitString.listRow t i (List.ofFn r) := by
        dsimp [Cslib.BitString.listRow]
        exact (List.take_append_of_le_length hdrop).symm
      _ = List.ofFn (Cslib.BitString.block
          (Cslib.BitString.ofList (B * t) (List.ofFn r)) i) :=
        Cslib.BitString.listRow_eq_ofFn t i (List.ofFn r)
      _ = List.ofFn ((Cslib.BitString.blocksEquiv r) i) := by
        rw [Cslib.BitString.ofList_ofFn, Cslib.BitString.blocksEquiv_apply]
  change (((List.range B).map
    (fun i => f (((List.ofFn r).drop (i * t)).take t))).filterMap id).count z = _
  rw [List.count_filterMap, List.countP_map]
  rw [← List.map_coe_finRange_eq_range (n := B), List.countP_map]
  change List.countP (fun i : Fin B =>
    f (((List.ofFn r).drop (i.val * t)).take t) == some z) (List.finRange B) = _
  simp_rw [hrow]
  have hpred (i : Fin B) :
      (f (List.ofFn ((Cslib.BitString.blocksEquiv r) i)) == some z) =
        decide (f (List.ofFn ((Cslib.BitString.blocksEquiv r) i)) = some z) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hh : f (List.ofFn ((Cslib.BitString.blocksEquiv r) i)) = some z :=
        (beq_iff_eq.mp h)
      rw [Cslib.BitString.blocksEquiv_apply] at hh
      simp [hh]
    · intro h
      have hh : f (List.ofFn ((Cslib.BitString.blocksEquiv r) i)) = some z :=
        of_decide_eq_true h
      rw [Cslib.BitString.blocksEquiv_apply] at hh
      simp [hh]
  simp_rw [hpred]
  rw [← List.nodup_finRange B |>.card_eq_countP]
  simp only [List.toFinset_finRange, Cslib.BitString.blocksEquiv_apply]
  rfl

private theorem
      exceptional_output_count_le_of_second_moment
    (f : List Bool → Option (List Bool)) {t m : ℕ} (hm : 0 < m)
    (S : Finset (List Bool)) (N : List Bool → ℕ)
    (hN : ∀ z ∈ S, N z =
      (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card)
    (hsum : ∑ z ∈ S, N z ≤ 2 ^ t) {z : List Bool} (hz : z ∈ S) :
    let D : ℕ := 4 * m * (2 * m + 1)
    let B : ℕ := 3 * D ^ 2
    let K : ℕ := 3 * D
    let W : ℕ := 2 ^ t
    K ^ 2 * W * (Finset.univ.filter fun r : Fin (B * t) → Bool =>
      (K * W : ℤ) ≤
        |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
          (B : ℤ) * (N z : ℤ)|).card ≤ B * W ^ B * N z := by
  classical
  let D := 4 * m * (2 * m + 1)
  let B := 3 * D ^ 2
  let K := 3 * D
  let W := 2 ^ t
  have hW : 0 < W := by simp [W]
  have hB : 0 < B := by
    dsimp [B, D]
    positivity
  have hK : 0 < K := by
    dsimp [K, D]
    positivity
  have hNz : N z ≤ W := by
    have hsingle := Finset.single_le_sum (fun y _ => Nat.zero_le (N y)) hz
    exact hsingle.trans (by simpa [W] using hsum)
  let badR : Finset (Fin (B * t) → Bool) := Finset.univ.filter fun r =>
    (K * W : ℤ) ≤
      |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
        (B : ℤ) * (N z : ℤ)|
  let badΩ : Finset (Fin B → Cslib.BitString t) := Finset.univ.filter fun ω =>
    (K * W : ℤ) ≤
      |(W : ℤ) *
          ((Finset.univ.filter fun i : Fin B => f (List.ofFn (ω i)) = some z).card : ℤ) -
        (B : ℤ) * (N z : ℤ)|
  have hbadcard : badR.card = badΩ.card := by
    apply Finset.card_equiv Cslib.BitString.blocksEquiv
    intro r
    simp only [badR, badΩ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [empHeavySelect_count_eq_block_count]
  let P : List Bool → Bool := fun c => decide (f c = some z)
  let M : ℤ :=
    (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card
  have hM : M = (N z : ℤ) := by
    dsimp [M]
    rw [← hN z hz]
  have hmoment := sum_sq_centered_blocks (B := B) (t := t) P
  have hmoment' :
      (∑ ω : Fin B → Cslib.BitString t,
        ((W : ℤ) *
            ((Finset.univ.filter fun i : Fin B =>
              f (List.ofFn (ω i)) = some z).card : ℤ) - (B : ℤ) * M) ^ 2) =
        (B : ℤ) * (W : ℤ) ^ B * M * ((W : ℤ) - M) := by
    simpa [P, M, W] using hmoment
  rw [hM] at hmoment'
  have hNcast : (N z : ℤ) ≤ (W : ℤ) := by exact_mod_cast hNz
  have hcoeff : 0 ≤ (B : ℤ) * (W : ℤ) ^ B * (N z : ℤ) := by positivity
  have hmomentUpper :
      (B : ℤ) * (W : ℤ) ^ B * (N z : ℤ) * ((W : ℤ) - (N z : ℤ)) ≤
        (B : ℤ) * (W : ℤ) ^ B * (N z : ℤ) * (W : ℤ) := by
    exact mul_le_mul_of_nonneg_left (by omega) hcoeff
  have hpoint (ω : Fin B → Cslib.BitString t) (hω : ω ∈ badΩ) :
      (K * W : ℤ) ^ 2 ≤
        ((W : ℤ) *
            ((Finset.univ.filter fun i : Fin B =>
              f (List.ofFn (ω i)) = some z).card : ℤ) - (B : ℤ) * (N z : ℤ)) ^ 2 := by
    have hdev := (Finset.mem_filter.mp hω).2
    have hkw : 0 ≤ (K * W : ℤ) := by positivity
    have habs : 0 ≤ |(W : ℤ) *
        ((Finset.univ.filter fun i : Fin B => f (List.ofFn (ω i)) = some z).card : ℤ) -
          (B : ℤ) * (N z : ℤ)| := abs_nonneg _
    calc
      (K * W : ℤ) ^ 2 ≤
          |(W : ℤ) *
              ((Finset.univ.filter fun i : Fin B => f (List.ofFn (ω i)) = some z).card : ℤ) -
            (B : ℤ) * (N z : ℤ)| ^ 2 := by
        nlinarith [mul_le_mul hdev hdev hkw habs]
      _ = _ := by rw [sq_abs]
  have hlower :
      (K * W : ℤ) ^ 2 * (badΩ.card : ℤ) ≤
        ∑ ω : Fin B → Cslib.BitString t,
          ((W : ℤ) *
              ((Finset.univ.filter fun i : Fin B =>
                f (List.ofFn (ω i)) = some z).card : ℤ) - (B : ℤ) * (N z : ℤ)) ^ 2 := by
    calc
      _ = ∑ ω ∈ badΩ, (K * W : ℤ) ^ 2 := by
        simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ ω ∈ badΩ,
          ((W : ℤ) *
              ((Finset.univ.filter fun i : Fin B =>
                f (List.ofFn (ω i)) = some z).card : ℤ) - (B : ℤ) * (N z : ℤ)) ^ 2 :=
        Finset.sum_le_sum fun ω hω => hpoint ω hω
      _ ≤ ∑ ω : Fin B → Cslib.BitString t,
          ((W : ℤ) *
              ((Finset.univ.filter fun i : Fin B =>
                f (List.ofFn (ω i)) = some z).card : ℤ) - (B : ℤ) * (N z : ℤ)) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ω hω
          exact Finset.mem_univ ω
        · intro ω hω hωbad
          exact sq_nonneg _
  have hupperInt :
      (K * W : ℤ) ^ 2 * (badΩ.card : ℤ) ≤
        (B : ℤ) * (W : ℤ) ^ B * (N z : ℤ) * (W : ℤ) := by
    calc
      _ ≤ _ := hlower
      _ = (B : ℤ) * (W : ℤ) ^ B * (N z : ℤ) * ((W : ℤ) - (N z : ℤ)) := hmoment'
      _ ≤ _ := hmomentUpper
  have hupperNat : (K * W) ^ 2 * badΩ.card ≤ B * W ^ B * N z * W := by
    exact_mod_cast hupperInt
  have hfactorL : (K * W) ^ 2 * badΩ.card = W * (K ^ 2 * W * badΩ.card) := by ring
  have hfactorR : B * W ^ B * N z * W = W * (B * W ^ B * N z) := by ring
  rw [hfactorL, hfactorR] at hupperNat
  have htail : K ^ 2 * W * badΩ.card ≤ B * W ^ B * N z :=
    Nat.le_of_mul_le_mul_left hupperNat hW
  have htail' : K ^ 2 * W * badR.card ≤ B * W ^ B * N z := by
    rw [hbadcard]
    exact htail
  exact htail'

/-- The centered second moment bounds samples on which some output frequency deviates from its
expectation by at least `3 D · 2^t`. -/
private theorem empHeavySelect_exceptional_sample_count_le
    (f : List Bool → Option (List Bool)) {t m : ℕ} (hm : 0 < m)
    (S : Finset (List Bool)) (N : List Bool → ℕ)
    (hN : ∀ z ∈ S, N z =
      (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card)
    (hsum : ∑ z ∈ S, N z ≤ 2 ^ t) :
    let D := 4 * m * (2 * m + 1)
    let B := 3 * D ^ 2
    let K := 3 * D
    3 * (Finset.univ.filter fun r : Fin (B * t) → Bool =>
      ∃ z ∈ S, (K * 2 ^ t : ℤ) ≤
        |(2 ^ t : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
          (B : ℤ) * (N z : ℤ)|).card ≤ 2 ^ (B * t) := by
  classical
  let D := 4 * m * (2 * m + 1)
  let B := 3 * D ^ 2
  let K := 3 * D
  let W : ℕ := 2 ^ t
  let badZ (z : List Bool) : Finset (Fin (B * t) → Bool) := Finset.univ.filter fun r =>
    (K * W : ℤ) ≤
      |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
        (B : ℤ) * (N z : ℤ)|
  let bad : Finset (Fin (B * t) → Bool) := Finset.univ.filter fun r =>
    ∃ z ∈ S, (K * W : ℤ) ≤
      |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
        (B : ℤ) * (N z : ℤ)|
  have hW : 0 < W := by simp [W]
  have hB : 0 < B := by
    dsimp [B, D]
    positivity
  have hKsq : K ^ 2 = 3 * B := by
    dsimp [K, B, D]
    ring
  have hsingle : ∀ z ∈ S, K ^ 2 * W * (badZ z).card ≤ B * W ^ B * N z := by
    intro z hz
    have h :=
    exceptional_output_count_le_of_second_moment
        f hm S N hN hsum hz
    simpa [D, B, K, W, badZ] using h
  have hbad : bad = S.biUnion badZ := by
    ext r
    simp [bad, badZ]
  have hbadCard : bad.card ≤ ∑ z ∈ S, (badZ z).card := by
    rw [hbad]
    exact Finset.card_biUnion_le
  have hsumSingle :
      K ^ 2 * W * (∑ z ∈ S, (badZ z).card) ≤
        B * W ^ B * (∑ z ∈ S, N z) := by
    calc
      _ = ∑ z ∈ S, K ^ 2 * W * (badZ z).card := by rw [Finset.mul_sum]
      _ ≤ ∑ z ∈ S, B * W ^ B * N z := Finset.sum_le_sum fun z hz => hsingle z hz
      _ = _ := by rw [Finset.mul_sum]
  have hsumW : (∑ z ∈ S, N z) ≤ W := by simpa [W] using hsum
  have hglobal : K ^ 2 * W * bad.card ≤ B * W ^ B * W := by
    calc
      _ ≤ K ^ 2 * W * (∑ z ∈ S, (badZ z).card) :=
        Nat.mul_le_mul_left (K ^ 2 * W) hbadCard
      _ ≤ B * W ^ B * (∑ z ∈ S, N z) := hsumSingle
      _ ≤ B * W ^ B * W := Nat.mul_le_mul_left (B * W ^ B) hsumW
  have hglobal' : (3 * B) * W * bad.card ≤ B * W ^ B * W := by
    simpa only [hKsq] using hglobal
  have hcancelB : 3 * (W * bad.card) ≤ W ^ B * W := by
    apply Nat.le_of_mul_le_mul_left ?_ hB
    simpa [mul_assoc, mul_left_comm, mul_comm] using hglobal'
  have hcancelW : W * (3 * bad.card) ≤ W * W ^ B := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcancelB
  have hfinal : 3 * bad.card ≤ W ^ B := Nat.le_of_mul_le_mul_left hcancelW hW
  have hpow : W ^ B = 2 ^ (B * t) := by
    simp [W, pow_mul, Nat.mul_comm]
  change 3 * bad.card ≤ 2 ^ (B * t)
  rw [← hpow]
  exact hfinal

/-- If output frequencies are close to expectation and the gap threshold separates `H` from its
complement, the rank selector returns `x`. -/
private theorem empHeavySelect_eq_of_close_frequencies
    (f : List Bool → Option (List Bool)) {t m : ℕ} (hm : 0 < m)
    (S : Finset (List Bool)) (N : List Bool → ℕ)
    (r : Fin ((3 * (4 * m * (2 * m + 1)) ^ 2) * t) → Bool)
    (x : List Bool) (j : ℕ)
    (hsampleSupport : ∀ z, 0 < two_thirds_le_card_empHeavySelect_count
      f (3 * (4 * m * (2 * m + 1)) ^ 2) t r z → z ∈ S)
    (hxH : x ∈ S.filter fun z =>
      ((2 * (2 * m + 1) + 2 * j + 1) + 1) * 2 ^ t ≤
        (4 * m * (2 * m + 1)) * N z)
    (hgap : ∀ z ∈ S,
      z ∉ S.filter (fun z =>
        ((2 * (2 * m + 1) + 2 * j + 1) + 1) * 2 ^ t ≤
          (4 * m * (2 * m + 1)) * N z) →
      (4 * m * (2 * m + 1)) * N z ≤
        ((2 * (2 * m + 1) + 2 * j + 1) - 1) * 2 ^ t)
    (hclose : ∀ z ∈ S, ¬ ((3 * (4 * m * (2 * m + 1)) * 2 ^ t : ℤ) ≤
      |(2 ^ t : ℤ) * (two_thirds_le_card_empHeavySelect_count f
        (3 * (4 * m * (2 * m + 1)) ^ 2) t r z : ℤ) -
        (3 * (4 * m * (2 * m + 1)) ^ 2 : ℤ) * (N z : ℤ)|)) :
    empHeavySelect
      ((2 * (2 * m + 1) + 2 * j + 1) * (3 * (4 * m * (2 * m + 1))))
      ((S.filter (fun z =>
        ((2 * (2 * m + 1) + 2 * j + 1) + 1) * 2 ^ t ≤
          (4 * m * (2 * m + 1) * N z)) |>.filter (· < x)).card)
      (two_thirds_le_card_empHeavySelect_outputs f
        (3 * (4 * m * (2 * m + 1)) ^ 2) t r) = x := by
  classical
  let D := 4 * m * (2 * m + 1)
  let B := 3 * D ^ 2
  let K := 3 * D
  let W := 2 ^ t
  let A := 2 * (2 * m + 1) + 2 * j + 1
  let τ := A * K
  let H : Finset (List Bool) := S.filter fun z => (A + 1) * W ≤ D * N z
  let outs := two_thirds_le_card_empHeavySelect_outputs f B t r
  let C : List Bool → ℕ := fun z => outs.filterMap id |>.count z
  have hD : 0 < D := by
    have hfourm : 0 < 4 * m := Nat.mul_pos (by decide) hm
    have hM : 0 < 2 * m + 1 := by omega
    dsimp [D]
    exact Nat.mul_pos hfourm hM
  have hK : 0 < K := by
    dsimp [K]
    exact Nat.mul_pos (by decide) hD
  have hA : 0 < A := by dsimp [A]; omega
  have hW : 0 < W := by simp [W]
  have hτ : 0 < τ := Nat.mul_pos hA hK
  have habs : ∀ z ∈ S,
      -((K * W : ℕ) : ℤ) <
          ((W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ)) ∧
        ((W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ)) <
          ((K * W : ℕ) : ℤ) := by
    intro z hz
    have hlt : |(W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ)| <
        ((K * W : ℕ) : ℤ) := by
      apply lt_of_not_ge
      simpa [C, outs, two_thirds_le_card_empHeavySelect_count,
        two_thirds_le_card_empHeavySelect_outputs, B, K, W, D] using hclose z hz
    exact abs_lt.mp hlt
  have hchar : ∀ z, τ ≤ C z ↔ z ∈ H := by
    intro z
    constructor
    · intro hcount
      have hcountPos : 0 < C z := lt_of_lt_of_le hτ hcount
      have hzS : z ∈ S := by
        apply hsampleSupport
        simpa [C, outs, two_thirds_le_card_empHeavySelect_count,
          two_thirds_le_card_empHeavySelect_outputs, B] using hcountPos
      by_contra hzH
      have hgapz := hgap z hzS (by simpa [H, A, W, D] using hzH)
      have hgapMul : B * N z ≤ (A - 1) * K * W := by
        have hh := Nat.mul_le_mul_right K hgapz
        calc
          B * N z = (D * N z) * K := by simp [B, K, D]; ring
          _ ≤ ((A - 1) * W) * K := hh
          _ = (A - 1) * K * W := by ring
      have hcountMul : A * K * W ≤ W * C z := by
        calc
          A * K * W = (A * K) * W := by ring
          _ ≤ C z * W := Nat.mul_le_mul_right W hcount
          _ = W * C z := by ring
      have hfactor : (A - 1) * K * W + K * W = A * K * W := by
        calc
          _ = ((A - 1) + 1) * K * W := by ring
          _ = A * K * W := by rw [Nat.sub_add_cancel (by omega : 1 ≤ A)]
      have hsum : B * N z + K * W ≤ W * C z := by
        calc
          _ ≤ (A - 1) * K * W + K * W := Nat.add_le_add_right hgapMul _
          _ = A * K * W := hfactor
          _ ≤ W * C z := hcountMul
      have hsumI : (B * N z : ℤ) + (K * W : ℤ) ≤
          (W : ℤ) * (C z : ℤ) := by exact_mod_cast hsum
      have hdev : (K * W : ℤ) ≤
          (W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ) := by nlinarith [hsumI]
      have hbounds := habs z hzS
      omega
    · intro hzH
      have hzS : z ∈ S := (Finset.mem_filter.mp hzH).1
      have hHcond : (A + 1) * W ≤ D * N z := (Finset.mem_filter.mp hzH).2
      by_contra hcount
      have hcountLt : C z < τ := Nat.lt_of_not_ge hcount
      have hcountMul : W * C z < A * K * W := by
        calc
          W * C z < W * (A * K) := Nat.mul_lt_mul_of_pos_left hcountLt hW
          _ = A * K * W := by ring
      have hheavyMul : (A + 1) * K * W ≤ B * N z := by
        have hh := Nat.mul_le_mul_right K hHcond
        calc
          (A + 1) * K * W = ((A + 1) * W) * K := by ring
          _ ≤ (D * N z) * K := hh
          _ = B * N z := by simp [B, K, D]; ring
      have hfactor : A * K * W + K * W = (A + 1) * K * W := by ring
      have hsum : W * C z + K * W < B * N z := by
        calc
          _ < A * K * W + K * W := Nat.add_lt_add_right hcountMul _
          _ = (A + 1) * K * W := hfactor
          _ ≤ B * N z := hheavyMul
      have hsumI : (W : ℤ) * (C z : ℤ) + (K * W : ℤ) <
          (B : ℤ) * (N z : ℤ) := by exact_mod_cast hsum
      have hdev : (W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ) <
          -((K * W : ℕ) : ℤ) := by omega
      have hbounds := habs z hzS
      have habsLower : ((K * W : ℕ) : ℤ) ≤
          |(W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ)| := by
        rw [abs_of_neg (by omega :
          (W : ℤ) * (C z : ℤ) - (B : ℤ) * (N z : ℤ) < 0)]
        omega
      omega
  change empHeavySelect τ ((H.filter (· < x)).card) outs = x
  have hcountiff : ∀ z, τ ≤ (outs.filterMap id).count z ↔ z ∈ H := by
    simpa [C] using hchar
  exact empHeavySelect_eq_of_count_iff hτ outs H hxH hcountiff

/-- If `f` outputs `x` on at least a `1 / m` fraction of the `t`-bit coin strings, then for
`D = 4 m (2 m + 1)` and `B = 3 D^2` there are a threshold index `j < 2 m + 1` and a rank
`idx < 2 m` such that, for every `T ≥ B t`, applying the selector with
`τ = (2 (2 m + 1) + 2 j + 1) · 3 D` to the outputs of `f` on the first `B` blocks of width `t` of
`r ∈ {0,1}^T` returns `x` for at least two thirds of the coin strings `r`. -/
theorem two_thirds_le_card_empHeavySelect (f : List Bool → Option (List Bool))
    {t m : ℕ} (hm : 0 < m) (x : List Bool)
    (hx : 2 ^ t ≤
      m * (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some x).card) :
    let D := 4 * m * (2 * m + 1)
    let B := 3 * D ^ 2
    ∃ j < 2 * m + 1, ∃ idx < 2 * m,
      let τ := (2 * (2 * m + 1) + 2 * j + 1) * (3 * D)
      ∀ T : ℕ, B * t ≤ T →
        2 * 2 ^ T ≤ 3 * (Finset.univ.filter fun r : Fin T → Bool =>
          empHeavySelect τ idx
            ((List.range B).map fun i => f (((List.ofFn r).drop (i * t)).take t)) = x).card := by
  classical
  let D := 4 * m * (2 * m + 1)
  let B := 3 * D ^ 2
  let K := 3 * D
  let W := 2 ^ t
  let A (j : ℕ) := 2 * (2 * m + 1) + 2 * j + 1
  let S : Finset (List Bool) := Finset.univ.biUnion fun c : Fin t → Bool =>
    (f (List.ofFn c)).toFinset
  let N : List Bool → ℕ := fun z =>
    (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card
  have hmass := empHeavySelect_output_mass f t
  have hsum : ∑ z ∈ S, N z ≤ W := by
    simpa [S, N, W] using hmass.1
  have hsupport : ∀ z, 0 < N z → z ∈ S := by
    intro z hz
    simpa [S, N] using hmass.2 z hz
  have hN : ∀ z ∈ S, N z =
      (Finset.univ.filter fun c : Fin t → Bool => f (List.ofFn c) = some z).card := by
    intro z hz
    rfl
  have hW : 0 < W := by simp [W]
  have hNx : 0 < N x := by
    by_contra hn
    have hn' : N x = 0 := Nat.eq_zero_of_not_pos hn
    have hx' : 2 ^ t ≤ 0 := by simp [N, hn'] at hx
    have : 0 < 2 ^ t := by positivity
    omega
  have hxS : x ∈ S := hsupport x hNx
  have hxweight : W ≤ m * N x := by simpa [W] using hx
  obtain ⟨j, hj, hxH, hHcard, hgap⟩ :=
    exists_prob_gap_threshold S N hW hm hsum hxS hxweight
  let H : Finset (List Bool) := S.filter fun z => (A j + 1) * W ≤ D * N z
  have hxH' : x ∈ H := by simpa [H, A, D, W] using hxH
  have hHcard' : H.card ≤ 2 * m := by simpa [H] using hHcard
  have hgap' : ∀ z ∈ S, z ∉ H → D * N z ≤ (A j - 1) * W := by
    simpa [H, A, D, W] using hgap
  let idx := (H.filter (· < x)).card
  have hidx : idx < 2 * m := by
    have hsub : H.filter (· < x) ⊆ H := Finset.filter_subset _ _
    have hstrict : H.filter (· < x) ⊂ H :=
      (Finset.ssubset_iff_of_subset hsub).2 ⟨x, by simp [hxH'], by simp⟩
    have hlt := Finset.card_lt_card hstrict
    omega
  let τ := A j * K
  refine ⟨j, hj, idx, hidx, ?_⟩
  intro τtarget T hT
  let bad : Finset (Fin (B * t) → Bool) := Finset.univ.filter fun r =>
    ∃ z ∈ S, (K * W : ℤ) ≤
      |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
        (B : ℤ) * (N z : ℤ)|
  have hbad : 3 * bad.card ≤ 2 ^ (B * t) := by
    have h := empHeavySelect_exceptional_sample_count_le
      f hm S N hN hsum
    simpa [bad, D, B, K, W] using h
  let good : Finset (Fin (B * t) → Bool) := Finset.univ.filter fun r =>
    empHeavySelect τ idx (two_thirds_le_card_empHeavySelect_outputs f B t r) = x
  have hsampleSupport (r : Fin (B * t) → Bool) (z : List Bool)
      (hzcount : 0 < two_thirds_le_card_empHeavySelect_count f B t r z) : z ∈ S := by
    have hzmem : z ∈ (two_thirds_le_card_empHeavySelect_outputs f B t r).filterMap id :=
      List.count_pos_iff.mp hzcount
    rcases List.mem_filterMap.mp hzmem with ⟨o, ho, hoz⟩
    rcases List.mem_map.mp ho with ⟨i, hi, hfo⟩
    have hiB : i < B := List.mem_range.mp hi
    have hlen : (((List.ofFn r).drop (i * t)).take t).length = t := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      have hmul : i * t + t ≤ B * t := by
        calc
          i * t + t = (i + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ B * t := Nat.mul_le_mul_right t (by omega)
      have hdrop : t ≤ B * t - i * t := by omega
      rw [Nat.min_eq_left hdrop]
    have hoz' : o = some z := by simpa using hoz
    rw [hoz'] at hfo
    have hNz : 0 < N z := by
      apply Finset.card_pos.mpr
      refine ⟨Cslib.BitString.ofList t (((List.ofFn r).drop (i * t)).take t),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [Cslib.BitString.ofFn_ofList hlen]
      exact hfo
    exact hsupport z hNz
  have hrecover (r : Fin (B * t) → Bool)
      (hclose : ∀ z ∈ S, ¬ ((K * W : ℤ) ≤
        |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
          (B : ℤ) * (N z : ℤ)|)) :
      empHeavySelect τ idx (two_thirds_le_card_empHeavySelect_outputs f B t r) = x := by
    apply empHeavySelect_eq_of_close_frequencies
      f hm S N r x j (hsampleSupport r) ?_ ?_ ?_
    · simpa [H, A, D, W] using hxH'
    · simpa [H, A, D, W] using hgap'
    · simpa [D, B, K, W] using hclose
  let notGood : Finset (Fin (B * t) → Bool) := Finset.univ.filter fun r =>
    ¬ empHeavySelect τ idx (two_thirds_le_card_empHeavySelect_outputs f B t r) = x
  have hnotGoodSub : notGood ⊆ bad := by
    intro r hr
    by_contra hrBad
    have hclose : ∀ z ∈ S, ¬ ((K * W : ℤ) ≤
        |(W : ℤ) * (two_thirds_le_card_empHeavySelect_count f B t r z : ℤ) -
          (B : ℤ) * (N z : ℤ)|) := by
      intro z hz hdev
      apply hrBad
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, hdev⟩⟩
    exact (Finset.mem_filter.mp hr).2 (hrecover r hclose)
  have hsplit : good.card + notGood.card = 2 ^ (B * t) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (B * t) → Bool)))
      (fun r => empHeavySelect τ idx (two_thirds_le_card_empHeavySelect_outputs f B t r) = x)
    simpa [good, notGood, Finset.card_univ, Fintype.card_fun] using h
  have hnotGood : 3 * notGood.card ≤ 2 ^ (B * t) :=
    (Nat.mul_le_mul_left 3 (Finset.card_le_card hnotGoodSub)).trans hbad
  have hprefix : 2 * 2 ^ (B * t) ≤ 3 * good.card := by
    nlinarith [hsplit, hnotGood]
  let P : List Bool → Prop := fun s =>
    empHeavySelect τ idx ((List.range B).map fun i => f ((s.drop (i * t)).take t)) = x
  have hgoodCard : good.card =
      (Finset.univ.filter fun r : Fin (B * t) → Bool => P (List.ofFn r)).card := by
    rfl
  have hlongCard :
      (Finset.univ.filter fun r : Fin T → Bool => P ((List.ofFn r).take (B * t))).card =
        2 ^ (T - B * t) * good.card := by
    rw [hgoodCard]
    exact Cslib.BitString.card_filter_take (k := B * t) (K := T) hT P
  have houts (r : Fin T → Bool) :
      (List.range B).map (fun i => f (((List.ofFn r).drop (i * t)).take t)) =
      (List.range B).map (fun i => f ((((List.ofFn r).take (B * t)).drop (i * t)).take t)) := by
    apply List.map_congr_left
    intro i hi
    have hiB : i < B := List.mem_range.mp hi
    have hmul : i * t + t ≤ B * t := by
      calc
        i * t + t = (i + 1) * t := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ B * t := Nat.mul_le_mul_right t (by omega)
    congr 1
    rw [List.drop_take, List.take_take]
    congr 1
    omega
  have htargetCard :
      (Finset.univ.filter fun r : Fin T → Bool =>
        empHeavySelect τ idx
          ((List.range B).map fun i => f (((List.ofFn r).drop (i * t)).take t)) = x).card =
      (Finset.univ.filter fun r : Fin T → Bool => P ((List.ofFn r).take (B * t))).card := by
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [P]
    rw [← houts r]
  rw [htargetCard, hlongCard]
  have hmul := Nat.mul_le_mul_right (2 ^ (T - B * t)) hprefix
  have hexp : B * t + (T - B * t) = T := Nat.add_sub_of_le hT
  have hpow : 2 ^ T = 2 ^ (B * t) * 2 ^ (T - B * t) := by
    rw [← hexp, pow_add, Nat.add_sub_cancel_left]
  calc
    2 * 2 ^ T = (2 * 2 ^ (B * t)) * 2 ^ (T - B * t) := by
      rw [hpow]
      ring
    _ ≤ (3 * good.card) * 2 ^ (T - B * t) := hmul
    _ = 3 * (2 ^ (T - B * t) * good.card) := by ring

/-! ### Heavy-set decoder and amplification for `rK^t` -/

/-- The empirical heavy-set selector is polynomial-time computable when the threshold and the
rank are given in unary and the outputs are polynomial-time computable. -/
theorem computableInPolyTime_empHeavySelect {γ : Type} {encIn : γ ↪ List Bool}
    {τ idx : γ → ℕ} {outs : γ → List (Option (List Bool))}
    (hτ : Turing.MultiTapeTM.ComputableInPolyTime τ encIn Turing.MultiTapeTM.encUnary)
    (hidx : Turing.MultiTapeTM.ComputableInPolyTime idx encIn Turing.MultiTapeTM.encUnary)
    (houts : Turing.MultiTapeTM.ComputableInPolyTime outs encIn
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits))) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => empHeavySelect (τ a) (idx a) (outs a))
      encIn Turing.MultiTapeTM.encBits := by
  let vals : γ → List (List Bool) := fun a => (outs a).filterMap id
  let uniq : γ → List (List Bool) := fun a => (vals a).eraseDupsBy (· == ·)
  let heavy : γ → List (List Bool) := fun a =>
    uniq a |>.filter (fun z => decide (τ a ≤ (vals a).count z))
  have hOne : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × Option (List Bool) => p.2.elim [] (fun z => [z]))
      (Turing.MultiTapeTM.encProd encIn
        (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    have hNone : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : γ × Option (List Bool) => ([] : List (List Bool)))
        (Turing.MultiTapeTM.encProd encIn
          (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    have hSome : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (γ × Option (List Bool)) × List Bool => [p.2])
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encIn
            (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits))
          Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
      Turing.MultiTapeTM.ComputableInPolyTime.cons'
        (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
        (Turing.MultiTapeTM.ComputableInPolyTime.const [])
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _) hNone hSome
  have hOneToList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × Option (List Bool) => p.2.toList)
      (Turing.MultiTapeTM.encProd encIn
        (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    exact hOne.of_enc_eq fun p => by cases p.2 <;> rfl
  have hVals : Turing.MultiTapeTM.ComputableInPolyTime vals encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    simpa [vals, List.filterMap_eq_flatMap_toList] using
      (Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput houts hOneToList)
  have hEq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (γ × List Bool) × List Bool => p.1.2 == p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.beq
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd encIn Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst
          (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
  have hUniq : Turing.MultiTapeTM.ComputableInPolyTime uniq encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.eraseDupsByWithInput hVals hEq
  have hCount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × List Bool => (vals p.1).count p.2)
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.countWithInput
      (hVals.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn Turing.MultiTapeTM.encBits)
  have hHeavyTest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × List Bool => decide (τ p.1 ≤ (vals p.1).count p.2))
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_le'
      (hτ.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn Turing.MultiTapeTM.encBits)) hCount
  have hHeavy : Turing.MultiTapeTM.ComputableInPolyTime heavy encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput hUniq hHeavyTest
  have hPair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (γ × List Bool) × List Bool => (p.1.2, p.2))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst
          (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits) |>.prod
      (Turing.MultiTapeTM.ComputableInPolyTime.snd
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
  have hLess : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (γ × List Bool) × List Bool => decide (p.2 < p.1.2))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    have h := Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.bits_lex_le.comp hPair)
    exact h.of_enc_eq fun p => by
      simp only [Cslib.Encoding.encBool_apply, Function.comp_apply]
      rw [← decide_not]
      exact congrArg (fun b : Bool => [b]) (decide_eq_decide.mpr not_le.symm)
  have hCountP : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × List Bool => (heavy p.1).countP (fun w => decide (w < p.2)))
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.countPWithInput
      (hHeavy.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn Turing.MultiTapeTM.encBits)) hLess
  have hFindTest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × List Bool =>
        decide ((heavy p.1).countP (fun w => decide (w < p.2)) = idx p.1))
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hCountP
      (hidx.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn Turing.MultiTapeTM.encBits))
  have hFind : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (heavy a).find? (fun z =>
        decide ((heavy a).countP (fun w => decide (w < z)) = idx a)))
      encIn (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.findWithInput hHeavy hFindTest
  have hResult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (((heavy a).find? (fun z =>
        decide ((heavy a).countP (fun w => decide (w < z)) = idx a))).getD []))
      encIn Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hFind
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  simpa [empHeavySelect, vals, uniq, heavy] using hResult

/-- The heavy-set decoder: from `w` it reads four binary numbers `m, j, idx, t` and a program
`p₀`; with `D = 4 m (2 m + 1)` and `B = 3 D^2` it runs `p₀` for `t` steps on the condition `y`
together with each of the first `B` blocks of width `t` of the coin string `r`, and applies the
selector with threshold `(2 (2 m + 1) + 2 j + 1) · 3 D` and rank `idx` to the outputs. -/
def ampHeavyDecode (inp : List Bool × (List Bool × List Bool)) : List Bool :=
  let w := inp.1
  let y := inp.2.1
  let r := inp.2.2
  let w₁ := Cslib.Encoding.dropDelimited w
  let w₂ := Cslib.Encoding.dropDelimited w₁
  let w₃ := Cslib.Encoding.dropDelimited w₂
  let m := decodeBitsNat (Cslib.Encoding.undelimit w)
  let j := decodeBitsNat (Cslib.Encoding.undelimit w₁)
  let idx := decodeBitsNat (Cslib.Encoding.undelimit w₂)
  let t := decodeBitsNat (Cslib.Encoding.undelimit w₃)
  let p₀ := Cslib.Encoding.dropDelimited w₃
  let D := 4 * m * (2 * m + 1)
  let B := 3 * D ^ 2
  let rPref := r.take (B * t)
  empHeavySelect ((2 * (2 * m + 1) + 2 * j + 1) * (3 * D)) idx
    ((List.range B).map fun i =>
      DescriptionMethod.condUniversalTMRunFor p₀ (withCoins y ((rPref.drop (i * t)).take t)) t)

/-- On an honest description, `ampHeavyDecode` applies the selector to the outputs of `p₀` on the
first `B` blocks of width `t` of the coin string, for every coin string. -/
theorem ampHeavyDecode_spec (m j idx t : ℕ) (p₀ y r : List Bool) :
    ampHeavyDecode (Cslib.Encoding.delimit m.bits ++ Cslib.Encoding.delimit j.bits ++
        Cslib.Encoding.delimit idx.bits ++ Cslib.Encoding.delimit t.bits ++ p₀, (y, r)) =
      empHeavySelect ((2 * (2 * m + 1) + 2 * j + 1) * (3 * (4 * m * (2 * m + 1)))) idx
        ((List.range (3 * (4 * m * (2 * m + 1)) ^ 2)).map fun i =>
          DescriptionMethod.condUniversalTMRunFor p₀
            (withCoins y ((r.drop (i * t)).take t)) t) := by
  simp only [ampHeavyDecode, decodeBitsNat, List.append_assoc,
    Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, Nat.foldr_bit_bits]
  congr 1
  apply List.map_congr_left
  intro i hi
  congr 1
  rw [List.drop_take, List.take_take]
  have hiB : i + 1 ≤ 3 * (4 * m * (2 * m + 1)) ^ 2 :=
    Nat.succ_le_of_lt (List.mem_range.mp hi)
  have hmul := Nat.mul_le_mul_right t hiB
  have hsum : i * t + t ≤ 3 * (4 * m * (2 * m + 1)) ^ 2 * t := by
    simpa only [Nat.add_mul, Nat.one_mul] using hmul
  have hbound : t ≤ 3 * (4 * m * (2 * m + 1)) ^ 2 * t - i * t :=
    Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hsum)
  rw [Nat.min_eq_left hbound]

private abbrev ampHeavyDecode_preprocessed :=
  List Bool × (List Bool × (ℕ × (ℕ × (ℕ × (ℕ × List Bool)))))

private abbrev ampHeavyDecode_preprocessedEnc :
    ampHeavyDecode_preprocessed ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits)))))

private def ampHeavyDecode_size (inp : List Bool × (List Bool × List Bool)) : ℕ :=
  let w₁ := Cslib.Encoding.dropDelimited inp.1
  let w₂ := Cslib.Encoding.dropDelimited w₁
  let w₃ := Cslib.Encoding.dropDelimited w₂
  decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
    decodeBitsNat (Cslib.Encoding.undelimit w₁) +
    decodeBitsNat (Cslib.Encoding.undelimit w₂) +
    decodeBitsNat (Cslib.Encoding.undelimit w₃) + inp.1.length + inp.2.1.length

private theorem exists_computableInO_ampHeavyDecode_counterInO (k : ℕ) :
    Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool =>
        decodeBitsNat (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary
      (fun w => 2 * w.length +
        decodeBitsNat (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w)))
      (fun w => 2 * w.length +
        decodeBitsNat (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w))) := by
  have hdrop : Turing.MultiTapeTM.ComputableInOWithOutput (Cslib.Encoding.dropDelimited^[k])
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits List.length List.length := by
    induction k with
    | zero => exact Turing.MultiTapeTM.ComputableInOWithOutput.id'
    | succ k ih =>
        rw [Function.iterate_succ']
        exact Turing.MultiTapeTM.ComputableInOWithOutput.dropDelimited' ih
  have hraw := Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.comp
    (Turing.MultiTapeTM.ComputableInOWithOutput.undelimit' hdrop)
  have hdropLen : ∀ n (w : List Bool),
      ((Cslib.Encoding.dropDelimited^[n]) w).length ≤ w.length := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
        intro w
        exact (ih (Cslib.Encoding.dropDelimited w)).trans
          (Turing.MultiTapeTM.length_dropDelimited_le w)
  have hnorm₀ : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => Turing.MultiTapeTM.ofBits
        (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun w => 2 * w.length) (fun w => 2 * w.length) := by
    simpa only [Function.comp_def] using hraw.mono_le (fun w => by
        have hlen := Turing.MultiTapeTM.length_undelimit_le
          ((Cslib.Encoding.dropDelimited^[k]) w)
        have hdropLen := hdropLen k w
        omega) (fun w => by
        have hlen := Turing.MultiTapeTM.length_undelimit_le
          ((Cslib.Encoding.dropDelimited^[k]) w)
        have hdropLen := hdropLen k w
        omega)
  have hnorm : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => decodeBitsNat
        (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat
      (fun w => 2 * w.length) (fun w => 2 * w.length) := by
    exact hnorm₀.of_enc_eq (g := fun w => decodeBitsNat
      (Cslib.Encoding.undelimit ((Cslib.Encoding.dropDelimited^[k]) w))) (fun _ => rfl)
  have hunary := Turing.MultiTapeTM.ComputableInOWithOutput.comp
    Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary hnorm
  simpa [Function.comp_def] using hunary

private def ampHeavyDecode_preprocess
    (inp : List Bool × (List Bool × List Bool)) : ampHeavyDecode_preprocessed :=
  let w := inp.1
  let y := inp.2.1
  let r := inp.2.2
  let w₁ := Cslib.Encoding.dropDelimited w
  let w₂ := Cslib.Encoding.dropDelimited w₁
  let w₃ := Cslib.Encoding.dropDelimited w₂
  let m := decodeBitsNat (Cslib.Encoding.undelimit w)
  let j := decodeBitsNat (Cslib.Encoding.undelimit w₁)
  let idx := decodeBitsNat (Cslib.Encoding.undelimit w₂)
  let t := decodeBitsNat (Cslib.Encoding.undelimit w₃)
  let B := 3 * (4 * m * (2 * m + 1)) ^ 2
  (w, (y, (m, (j, (idx, (t, r.take (B * t)))))))

private def ampHeavyDecode_finish (a : ampHeavyDecode_preprocessed) : List Bool :=
  let w := a.1
  let y := a.2.1
  let m := a.2.2.1
  let j := a.2.2.2.1
  let idx := a.2.2.2.2.1
  let t := a.2.2.2.2.2.1
  let rPref := a.2.2.2.2.2.2
  let p₀ := Cslib.Encoding.dropDelimited
    (Cslib.Encoding.dropDelimited
      (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited w)))
  let D := 4 * m * (2 * m + 1)
  let B := 3 * D ^ 2
  empHeavySelect ((2 * (2 * m + 1) + 2 * j + 1) * (3 * D)) idx
    ((List.range B).map fun i =>
      DescriptionMethod.condUniversalTMRunFor p₀ (withCoins y ((rPref.drop (i * t)).take t)) t)

/-- Computing the bounded prefix of the trailing coin string takes polynomial time and space in
the decoded first and fourth counters and the lengths of the first two input components. -/
private theorem ampHeavyDecode_prefix_computableInO :
    ∃ T S,
      Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size T ∧
      Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size S ∧
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun inp : List Bool × (List Bool × List Bool) =>
          inp.2.2.take (3 * (4 * decodeBitsNat (Cslib.Encoding.undelimit inp.1) *
            (2 * decodeBitsNat (Cslib.Encoding.undelimit inp.1) + 1)) ^ 2 *
              decodeBitsNat (Cslib.Encoding.undelimit
                (Cslib.Encoding.dropDelimited
                  (Cslib.Encoding.dropDelimited
                    (Cslib.Encoding.dropDelimited inp.1))))))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits T S := by
  classical
  let encPair := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    Turing.MultiTapeTM.encBits
  let encNums := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    Turing.MultiTapeTM.encUnary
  let m : List Bool × List Bool → ℕ := fun p =>
    decodeBitsNat (Cslib.Encoding.undelimit p.1)
  let t : List Bool × List Bool → ℕ := fun p =>
    decodeBitsNat (Cslib.Encoding.undelimit
      (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited
        (Cslib.Encoding.dropDelimited p.1))))
  let size2 : List Bool × List Bool → ℕ := fun p =>
    m p + t p + p.1.length + p.2.length
  let L : List Bool × List Bool → ℕ := fun p =>
    3 * (4 * m p * (2 * m p + 1)) ^ 2 * t p
  let Tm : List Bool × List Bool → ℕ := fun p =>
    p.1.length + (2 * p.1.length + m p)
  let Tt : List Bool × List Bool → ℕ := fun p =>
    p.1.length + (2 * p.1.length + t p)
  let Tnum : List Bool × List Bool → ℕ := fun p => Tm p + Tt p
  have hm : Turing.MultiTapeTM.ComputableInOWithOutput m encPair
      Turing.MultiTapeTM.encUnary Tm Tm := by
    simpa [m, Tm, Function.comp_def] using
      (exists_computableInO_ampHeavyDecode_counterInO 0).comp
        (Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
          Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  have ht : Turing.MultiTapeTM.ComputableInOWithOutput t encPair
      Turing.MultiTapeTM.encUnary Tt Tt := by
    simpa [t, Tt, Function.comp_def, Function.iterate_succ_apply'] using
      (exists_computableInO_ampHeavyDecode_counterInO 3).comp
        (Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame
          Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  have hB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n : ℕ => 3 * (4 * n * (2 * n + 1)) ^ 2)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hBfst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ => 3 * (4 * p.1 * (2 * p.1 + 1)) ^ 2) encNums
      Turing.MultiTapeTM.encUnary :=
    hB.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
  have hLnum : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ => 3 * (4 * p.1 * (2 * p.1 + 1)) ^ 2 * p.2)
      encNums Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      (hBfst.prod (Turing.MultiTapeTM.ComputableInPolyTime.snd
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))
  obtain ⟨T₀, S₀, hT₀, hS₀, hL₀⟩ := hLnum.exists_computableInO
  have hMT := hm.prod ht
  have hL : Turing.MultiTapeTM.ComputableInOWithOutput L encPair Turing.MultiTapeTM.encUnary
      (fun p => Tnum p + T₀ (m p, t p))
      (fun p => Tnum p + S₀ (m p, t p)) := by
    simpa [L, Tnum, m, t, Function.comp_def] using hL₀.comp hMT
  have hNumPairLength : Turing.MultiTapeTM.PolyBounded size2
      (fun p => (encNums (m p, t p)).length) := by
    apply Turing.MultiTapeTM.PolyBounded.mono
      ((Turing.MultiTapeTM.PolyBounded.const 4).mul
        (Turing.MultiTapeTM.PolyBounded.self.add
          (Turing.MultiTapeTM.PolyBounded.const 1)))
    intro p
    simp [encNums,
      Turing.MultiTapeTM.encUnary_apply, size2]
    omega
  have hTnum : Turing.MultiTapeTM.PolyBounded size2 Tnum := by
    apply Turing.MultiTapeTM.PolyBounded.mono
      ((Turing.MultiTapeTM.PolyBounded.const 8).mul Turing.MultiTapeTM.PolyBounded.self)
    intro p
    simp [Tnum, Tm, Tt, size2]
    omega
  have hTL₀ : Turing.MultiTapeTM.PolyBounded size2 (fun p => T₀ (m p, t p)) :=
    hT₀.comp hNumPairLength
  have hSL₀ : Turing.MultiTapeTM.PolyBounded size2 (fun p => S₀ (m p, t p)) :=
    hS₀.comp hNumPairLength
  let TL : List Bool × List Bool → ℕ := fun p => Tnum p + T₀ (m p, t p)
  let SL : List Bool × List Bool → ℕ := fun p => Tnum p + S₀ (m p, t p)
  have hTL : Turing.MultiTapeTM.PolyBounded size2 TL := by
    simpa [TL] using hTnum.add hTL₀
  have hSL : Turing.MultiTapeTM.PolyBounded size2 SL := by
    simpa [SL] using hTnum.add hSL₀
  have hSizeMap : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
      (fun inp => size2 (inp.1, inp.2.1)) := by
    apply Turing.MultiTapeTM.PolyBounded.mono Turing.MultiTapeTM.PolyBounded.self
    intro inp
    simp [size2, m, t, ampHeavyDecode_size]
    omega
  have hTLlift := hTL.comp hSizeMap
  have hSLlift := hSL.comp hSizeMap
  have hFrame : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
      (fun inp => inp.1.length + inp.2.1.length) := by
    apply Turing.MultiTapeTM.PolyBounded.mono Turing.MultiTapeTM.PolyBounded.self
    intro inp
    simp [ampHeavyDecode_size]
  let Tpref : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + inp.2.1.length + TL (inp.1, inp.2.1)
  let Spref : List Bool × (List Bool × List Bool) → ℕ := fun inp =>
    inp.1.length + inp.2.1.length + SL (inp.1, inp.2.1)
  have hTpref : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size Tpref := by
    simpa [Tpref] using hFrame.add hTLlift
  have hSpref : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size Spref := by
    simpa [Spref] using hFrame.add hSLlift
  have hTake := Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterTwoFrames hL
  refine ⟨Tpref, Spref, hTpref, hSpref, ?_⟩
  simpa [Tpref, Spref, L, m, t, encPair, Function.iterate_succ_apply'] using hTake

/-- Parsing the four counters and computing the coin prefix of length `B * t` takes polynomial
time and space in the counters and the lengths of `w` and `y`. -/
private theorem ampHeavyDecode_preprocess_computableInO :
    ∃ T S,
      Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size T ∧
      Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size S ∧
      Turing.MultiTapeTM.ComputableInOWithOutput ampHeavyDecode_preprocess
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        ampHeavyDecode_preprocessedEnc T S := by
  classical
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let w : (List Bool × (List Bool × List Bool)) → List Bool := fun inp => inp.1
  let y : (List Bool × (List Bool × List Bool)) → List Bool := fun inp => inp.2.1
  let m : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    decodeBitsNat (Cslib.Encoding.undelimit inp.1)
  let j : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1))
  let idx : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    decodeBitsNat (Cslib.Encoding.undelimit
      (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited inp.1)))
  let t : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    decodeBitsNat (Cslib.Encoding.undelimit
      (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited
        (Cslib.Encoding.dropDelimited inp.1))))
  obtain ⟨Tp, Sp, hTp, hSp, hPrefix⟩ :=
    ampHeavyDecode_prefix_computableInO
  let mw : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    inp.1.length + (2 * inp.1.length + m inp)
  let jw : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    inp.1.length + (2 * inp.1.length + j inp)
  let idxw : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    inp.1.length + (2 * inp.1.length + idx inp)
  let tw : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    inp.1.length + (2 * inp.1.length + t inp)
  have hw : Turing.MultiTapeTM.ComputableInOWithOutput w encIn Turing.MultiTapeTM.encBits
      (fun inp => inp.1.length) (fun inp => inp.1.length) := by
    exact Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  have hy : Turing.MultiTapeTM.ComputableInOWithOutput y encIn Turing.MultiTapeTM.encBits
      (fun inp => inp.1.length + inp.2.1.length)
      (fun inp => inp.1.length + inp.2.1.length) := by
    exact Turing.MultiTapeTM.ComputableInOWithOutput.sndAfterTwoFrames Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits
  have hm : Turing.MultiTapeTM.ComputableInOWithOutput m encIn
      Turing.MultiTapeTM.encUnary mw mw := by
    simpa [m, mw, w, Function.comp_def] using
      (exists_computableInO_ampHeavyDecode_counterInO 0).comp hw
  have hj : Turing.MultiTapeTM.ComputableInOWithOutput j encIn
      Turing.MultiTapeTM.encUnary jw jw := by
    simpa [j, jw, w, Function.comp_def, Function.iterate_succ_apply'] using
      (exists_computableInO_ampHeavyDecode_counterInO 1).comp hw
  have hidx : Turing.MultiTapeTM.ComputableInOWithOutput idx encIn Turing.MultiTapeTM.encUnary
      idxw idxw := by
    simpa [idx, idxw, w, Function.comp_def, Function.iterate_succ_apply'] using
      (exists_computableInO_ampHeavyDecode_counterInO 2).comp hw
  have ht : Turing.MultiTapeTM.ComputableInOWithOutput t encIn
      Turing.MultiTapeTM.encUnary tw tw := by
    simpa [t, tw, w, Function.comp_def, Function.iterate_succ_apply'] using
      (exists_computableInO_ampHeavyDecode_counterInO 3).comp hw
  let T : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    inp.1.length + ((inp.1.length + inp.2.1.length) +
      (mw inp + (jw inp + (idxw inp + (tw inp + Tp inp)))))
  let S : (List Bool × (List Bool × List Bool)) → ℕ := fun inp =>
    inp.1.length + ((inp.1.length + inp.2.1.length) +
      (mw inp + (jw inp + (idxw inp + (tw inp + Sp inp)))))
  have hAll := hw.prod (hy.prod (hm.prod (hj.prod (hidx.prod (ht.prod hPrefix)))))
  have hTime : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size T := by
    have hbase : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
        (fun inp => inp.1.length + (inp.1.length + inp.2.1.length)) := by
      apply Turing.MultiTapeTM.PolyBounded.mono
        ((Turing.MultiTapeTM.PolyBounded.const 2).mul Turing.MultiTapeTM.PolyBounded.self)
      intro inp
      simp [ampHeavyDecode_size]
      omega
    have hcounts : ∀ f : (List Bool × (List Bool × List Bool)) → ℕ,
        (∀ inp, f inp ≤ ampHeavyDecode_size inp) →
          Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
            (fun inp => inp.1.length + (2 * inp.1.length + f inp)) := by
      intro f hf
      apply Turing.MultiTapeTM.PolyBounded.mono
        ((Turing.MultiTapeTM.PolyBounded.const 4).mul Turing.MultiTapeTM.PolyBounded.self)
      intro inp
      have h := hf inp
      simp [ampHeavyDecode_size] at h ⊢
      omega
    have hmPB := hcounts m (by intro inp; simp [m, ampHeavyDecode_size]; omega)
    have hjPB := hcounts j (by intro inp; simp [j, ampHeavyDecode_size]; omega)
    have hidxPB := hcounts idx (by intro inp; simp [idx, ampHeavyDecode_size]; omega)
    have htPB := hcounts t (by intro inp; simp [t, ampHeavyDecode_size]; omega)
    simpa [T, mw, jw, idxw, tw, Nat.add_assoc] using
      hbase.add (hmPB.add (hjPB.add (hidxPB.add (htPB.add hTp))))
  have hSpace : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size S := by
    have hbase : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
        (fun inp => inp.1.length + (inp.1.length + inp.2.1.length)) := by
      apply Turing.MultiTapeTM.PolyBounded.mono
        ((Turing.MultiTapeTM.PolyBounded.const 2).mul Turing.MultiTapeTM.PolyBounded.self)
      intro inp
      simp [ampHeavyDecode_size]
      omega
    have hcounts : ∀ f : (List Bool × (List Bool × List Bool)) → ℕ,
        (∀ inp, f inp ≤ ampHeavyDecode_size inp) →
          Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
            (fun inp => inp.1.length + (2 * inp.1.length + f inp)) := by
      intro f hf
      apply Turing.MultiTapeTM.PolyBounded.mono
        ((Turing.MultiTapeTM.PolyBounded.const 4).mul Turing.MultiTapeTM.PolyBounded.self)
      intro inp
      have h := hf inp
      simp [ampHeavyDecode_size] at h ⊢
      omega
    simpa [S, mw, jw, idxw, tw, Nat.add_assoc] using
      hbase.add ((hcounts m (by intro inp; simp [m, ampHeavyDecode_size]; omega)).add
      ((hcounts j (by intro inp; simp [j, ampHeavyDecode_size]; omega)).add
      ((hcounts idx (by intro inp; simp [idx, ampHeavyDecode_size]; omega)).add
      ((hcounts t (by intro inp; simp [t, ampHeavyDecode_size]; omega)).add hSp))))
  refine ⟨T, S, hTime, hSpace, ?_⟩
  apply hAll.of_enc_eq (g := ampHeavyDecode_preprocess)
  intro inp
  change ampHeavyDecode_preprocessedEnc (ampHeavyDecode_preprocess inp) =
    ampHeavyDecode_preprocessedEnc
      (w inp, y inp, m inp, j inp, idx inp, t inp,
        inp.2.2.take (3 * (4 * m inp * (2 * m inp + 1)) ^ 2 * t inp))
  apply congrArg ampHeavyDecode_preprocessedEnc
  simp [ampHeavyDecode_preprocess, w, y, m, j, idx, t]

/-- On the parsed tuple, compute all `B` bounded runs and apply the empirical heavy selector in
polynomial time in the parsed tuple's encoding length. -/
private theorem ampHeavyDecode_finish_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime ampHeavyDecode_finish
      ampHeavyDecode_preprocessedEnc Turing.MultiTapeTM.encBits := by
  classical
  let w : ampHeavyDecode_preprocessed → List Bool := fun a => a.1
  let y : ampHeavyDecode_preprocessed → List Bool := fun a => a.2.1
  let m : ampHeavyDecode_preprocessed → ℕ := fun a => a.2.2.1
  let j : ampHeavyDecode_preprocessed → ℕ := fun a => a.2.2.2.1
  let idx : ampHeavyDecode_preprocessed → ℕ := fun a => a.2.2.2.2.1
  let t : ampHeavyDecode_preprocessed → ℕ := fun a => a.2.2.2.2.2.1
  let rPref : ampHeavyDecode_preprocessed → List Bool := fun a => a.2.2.2.2.2.2
  let p₀ : ampHeavyDecode_preprocessed → List Bool := fun a =>
    Cslib.Encoding.dropDelimited
      (Cslib.Encoding.dropDelimited
        (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited (w a))))
  let D : ampHeavyDecode_preprocessed → ℕ := fun a => 4 * m a * (2 * m a + 1)
  let B : ampHeavyDecode_preprocessed → ℕ := fun a => 3 * D a ^ 2
  let τ : ampHeavyDecode_preprocessed → ℕ := fun a =>
    (2 * (2 * m a + 1) + 2 * j a + 1) * (3 * D a)
  let outs : ampHeavyDecode_preprocessed → List (Option (List Bool)) := fun a =>
    (List.range (B a)).map fun i =>
      DescriptionMethod.condUniversalTMRunFor (p₀ a)
        (withCoins (y a) (((rPref a).drop (i * t a)).take (t a))) (t a)
  have hw : Turing.MultiTapeTM.ComputableInPolyTime w ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encBits := by fun_prop
  have hy : Turing.MultiTapeTM.ComputableInPolyTime y ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encBits := by fun_prop
  have hm : Turing.MultiTapeTM.ComputableInPolyTime m ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hj : Turing.MultiTapeTM.ComputableInPolyTime j ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hidx : Turing.MultiTapeTM.ComputableInPolyTime idx ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by fun_prop
  have ht : Turing.MultiTapeTM.ComputableInPolyTime t ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hrPref : Turing.MultiTapeTM.ComputableInPolyTime rPref ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encBits := by fun_prop
  have hp₀ : Turing.MultiTapeTM.ComputableInPolyTime p₀ ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encBits := by
    dsimp [p₀]
    fun_prop
  have hD : Turing.MultiTapeTM.ComputableInPolyTime D ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by
    have h2m := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hm
    have h2m1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' h2m
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
    have h4m := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 4) hm
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' h4m h2m1).of_enc_eq
      (fun a => by simp [D])
  have hB : Turing.MultiTapeTM.ComputableInPolyTime B ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by
    have hDsq := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hD
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 3) hDsq).of_enc_eq
      (fun a => by simp [B])
  have hτ : Turing.MultiTapeTM.ComputableInPolyTime τ ampHeavyDecode_preprocessedEnc
      Turing.MultiTapeTM.encUnary := by
    have h2m := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hm
    have h2m1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' h2m
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
    have h2x := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) h2m1
    have hj2 := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hj
    have hbase := Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' h2x hj2)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
    have h3D := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 3) hD
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hbase h3D).of_enc_eq
      (fun a => by simp [τ, D])
  have hRunBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ampHeavyDecode_preprocessed × ℕ =>
        DescriptionMethod.condUniversalTMRunFor (p₀ p.1)
          (withCoins (y p.1)
            (((rPref p.1).drop (p.2 * t p.1)).take (t p.1))) (t p.1))
      (Turing.MultiTapeTM.encProd ampHeavyDecode_preprocessedEnc Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits) := by
    have hIndexed : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ampHeavyDecode_preprocessed × ℕ =>
          DescriptionMethod.condUniversalTMRunFor
            (Cslib.Encoding.dropDelimited
              (Cslib.Encoding.dropDelimited
                (Cslib.Encoding.dropDelimited
                  (Cslib.Encoding.dropDelimited p.1.1))))
            (withCoins p.1.2.1
              ((p.1.2.2.2.2.2.2.drop (p.2 * p.1.2.2.2.2.2.1)).take
                p.1.2.2.2.2.2.1))
            p.1.2.2.2.2.2.1)
        (Turing.MultiTapeTM.encProd ampHeavyDecode_preprocessedEnc Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits) := by
      fun_prop
    simpa [p₀, w, y, t, rPref] using
      hIndexed
  have houts : Turing.MultiTapeTM.ComputableInPolyTime outs ampHeavyDecode_preprocessedEnc
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits)) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hB) hRunBody
  have hselect := computableInPolyTime_empHeavySelect hτ hidx houts
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun a => empHeavySelect (τ a) (idx a) (outs a))
    ampHeavyDecode_preprocessedEnc Turing.MultiTapeTM.encBits
  exact hselect

/-- `ampHeavyDecode` is computable in time polynomial in the four decoded numbers plus
`|w| + |y|`, independently of the length of the coin string. -/
theorem exists_computableInO_ampHeavyDecode :
    ∃ (q₀ : Polynomial ℕ) (S : List Bool × (List Bool × List Bool) → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput ampHeavyDecode
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        Turing.MultiTapeTM.encBits
        (fun inp =>
          let w₁ := Cslib.Encoding.dropDelimited inp.1
          let w₂ := Cslib.Encoding.dropDelimited w₁
          let w₃ := Cslib.Encoding.dropDelimited w₂
          q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
            decodeBitsNat (Cslib.Encoding.undelimit w₁) +
            decodeBitsNat (Cslib.Encoding.undelimit w₂) +
            decodeBitsNat (Cslib.Encoding.undelimit w₃) + inp.1.length + inp.2.1.length))
        S := by
  classical
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  obtain ⟨T₁, S₁, hT₁, hS₁, h₁⟩ :=
    ampHeavyDecode_preprocess_computableInO
  obtain ⟨T₂, S₂, hT₂, hS₂, h₂⟩ :=
    ampHeavyDecode_finish_computableInPolyTime.exists_computableInO
  obtain ⟨cL, hL⟩ := h₁.length_le
  have hMidLen : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
      (fun inp => (ampHeavyDecode_preprocessedEnc (ampHeavyDecode_preprocess inp)).length) := by
    exact ((Turing.MultiTapeTM.PolyBounded.const cL).mul
      (hS₁.add (Turing.MultiTapeTM.PolyBounded.const 1))).mono fun inp => hL inp
  have hT₂' : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
      (fun inp => T₂ (ampHeavyDecode_preprocess inp)) := hT₂.comp hMidLen
  have hS₂' : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
      (fun inp => S₂ (ampHeavyDecode_preprocess inp)) := hS₂.comp hMidLen
  have hAll := h₂.comp h₁
  have hEq : ∀ inp : List Bool × (List Bool × List Bool),
      ampHeavyDecode_finish (ampHeavyDecode_preprocess inp) = ampHeavyDecode inp := by
    intro inp
    rcases inp with ⟨w, ⟨y, r⟩⟩
    simp [ampHeavyDecode_finish, ampHeavyDecode_preprocess, ampHeavyDecode]
  have hDirect := hAll.of_enc_eq (g := ampHeavyDecode) fun inp =>
    congrArg Turing.MultiTapeTM.encBits (hEq inp).symm
  have hTime : Turing.MultiTapeTM.PolyBounded ampHeavyDecode_size
      (fun inp => T₁ inp + T₂ (ampHeavyDecode_preprocess inp)) := hT₁.add hT₂'
  obtain ⟨c, d, hTimeBound⟩ := hTime.exists_le
  let q₀ : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d
  have hEval (n : ℕ) : q₀.eval n = c * (n + 1) ^ d := by
    simp [q₀]
  refine ⟨q₀, fun inp => S₁ inp + S₂ (ampHeavyDecode_preprocess inp), ?_⟩
  apply hDirect.mono_time 1
  intro inp
  rw [hEval]
  have h := hTimeBound inp
  dsimp [ampHeavyDecode_size] at h
  nlinarith

/-- The honest framed description stores the four parameters and original program within the
stated length bound. -/
private theorem ampDescription_length_le
    (m j idx t : ℕ) (p : List Bool) (hj : j < 2 * m + 1) (hidx : idx < 2 * m) :
    (Cslib.Encoding.delimit m.bits ++ Cslib.Encoding.delimit j.bits ++
      Cslib.Encoding.delimit idx.bits ++ Cslib.Encoding.delimit t.bits ++ p).length ≤
      p.length + 6 * Nat.size m + 2 * Nat.size t + 8 := by
  have hj' : j ≤ 2 * m := by omega
  have hidx' : idx ≤ 2 * m := by omega
  have hpow : 2 * m < 2 ^ (Nat.size m + 1) := by
    calc
      2 * m < 2 * (2 ^ Nat.size m) := by nlinarith [Nat.lt_size_self m]
      _ = 2 ^ (Nat.size m + 1) := by rw [pow_succ]; ring
  have hsize : Nat.size (2 * m) ≤ Nat.size m + 1 := Nat.size_le.mpr hpow
  have hsizej : Nat.size j ≤ Nat.size m + 1 :=
    (Nat.size_le_size hj').trans hsize
  have hsizeidx : Nat.size idx ≤ Nat.size m + 1 :=
    (Nat.size_le_size hidx').trans hsize
  simp only [List.length_append, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len]
  omega

/-- The polynomial clock dominates the number of blocks and the decoder's running-time bound on
the honest framed description. -/
private theorem ampClock_bounds_of_honest_description
    (q₀ : Polynomial ℕ) (c₁ m t : ℕ) (p y : List Bool) (j idx : ℕ)
    (hj : j < 2 * m + 1) (hidx : idx < 2 * m) :
    let n := m + t + p.length + y.length
    let w := Cslib.Encoding.delimit m.bits ++ Cslib.Encoding.delimit j.bits ++
      Cslib.Encoding.delimit idx.bits ++ Cslib.Encoding.delimit t.bits ++ p
    let q := Polynomial.C 3 * (Polynomial.C 4 * Polynomial.X *
      (Polynomial.C 2 * Polynomial.X + 1)) ^ 2 * Polynomial.X +
      Polynomial.C c₁ *
        (q₀.comp (Polynomial.C 11 * Polynomial.X + Polynomial.C 8) + 1)
    3 * (4 * m * (2 * m + 1)) ^ 2 * t ≤ q.eval n ∧
      c₁ * (q₀.eval (m + j + idx + t + w.length + y.length) + 1) ≤ q.eval n := by
  let n := m + t + p.length + y.length
  let w := Cslib.Encoding.delimit m.bits ++ Cslib.Encoding.delimit j.bits ++
    Cslib.Encoding.delimit idx.bits ++ Cslib.Encoding.delimit t.bits ++ p
  let q : Polynomial ℕ :=
    Polynomial.C 3 * (Polynomial.C 4 * Polynomial.X *
      (Polynomial.C 2 * Polynomial.X + 1)) ^ 2 * Polynomial.X +
      Polynomial.C c₁ *
        (q₀.comp (Polynomial.C 11 * Polynomial.X + Polynomial.C 8) + 1)
  let N := m + t + p.length + y.length
  have hmN : m ≤ N := by dsimp [N]; omega
  have htN : t ≤ N := by dsimp [N]; omega
  have hj' : j ≤ 2 * m := by omega
  have hidx' : idx ≤ 2 * m := by omega
  have hlen : w.length ≤ p.length + 6 * Nat.size m + 2 * Nat.size t + 8 :=
    ampDescription_length_le m j idx t p hj hidx
  have harg : m + j + idx + t + w.length + y.length ≤ 11 * N + 8 := by
    have hsm : Nat.size m ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
    have hst : Nat.size t ≤ t := Nat.size_le.2 Nat.lt_two_pow_self
    dsimp [N]
    omega
  have hD : 4 * m * (2 * m + 1) ≤ 4 * N * (2 * N + 1) := by
    have hleft : 4 * m ≤ 4 * N := Nat.mul_le_mul_left 4 hmN
    have hright : 2 * m + 1 ≤ 2 * N + 1 := by omega
    exact Nat.mul_le_mul hleft hright
  have hDsq : (4 * m * (2 * m + 1)) ^ 2 ≤ (4 * N * (2 * N + 1)) ^ 2 :=
    Nat.pow_le_pow_left hD 2
  have hblocks : 3 * (4 * m * (2 * m + 1)) ^ 2 * t ≤
      3 * (4 * N * (2 * N + 1)) ^ 2 * N := by
    calc
      _ ≤ 3 * (4 * N * (2 * N + 1)) ^ 2 * t :=
        Nat.mul_le_mul_right t (Nat.mul_le_mul_left 3 hDsq)
      _ ≤ _ := Nat.mul_le_mul_left _ htN
  have heval : q.eval n =
      3 * (4 * N * (2 * N + 1)) ^ 2 * N +
        c₁ * (q₀.eval (11 * N + 8) + 1) := by
    simp [q, n, N, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_comp]
  have hq₀ : q₀.eval (m + j + idx + t + w.length + y.length) ≤
      q₀.eval (11 * N + 8) := Polynomial.eval_mono q₀ harg
  constructor
  · rw [heval]
    exact (hblocks.trans (Nat.le_add_right _ _))
  · rw [heval]
    exact (Nat.mul_le_mul_left c₁ (Nat.add_le_add_right hq₀ 1)).trans
      (Nat.le_add_left _ _)

/-- Randomized amplification from `1 / m` to `2 / 3`: if a program `p` outputs `x` within `t`
steps on at least a `1 / m` fraction of the coin strings `r ∈ {0,1}^t` given `y`, then
`rK^{q(m + t + |p| + |y|)}(x | y) ≤ |p| + 6 size(m) + 2 size(t) + c`. -/
theorem exists_condRTimeBoundedAt_le_of_prob :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (m t : ℕ) (p x y : List Bool),
      0 < m →
      2 ^ t ≤ m * (Finset.univ.filter fun r : Fin t → Bool =>
        DescriptionMethod.condUniversalTMRunFor p (withCoins y (List.ofFn r)) t = some x).card →
      condRTimeBoundedAt (q.eval (m + t + p.length + y.length)) x y ≤
        ((p.length + 6 * Nat.size m + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨q₀, S, hdec⟩ := exists_computableInO_ampHeavyDecode
  obtain ⟨c₁, hcompile⟩ :=
    exists_condUniversalTMRunFor_withCoins_of_computableInO hdec
  let q : Polynomial ℕ :=
    Polynomial.C 3 * (Polynomial.C 4 * Polynomial.X *
      (Polynomial.C 2 * Polynomial.X + 1)) ^ 2 * Polynomial.X +
      Polynomial.C c₁ *
        (q₀.comp (Polynomial.C 11 * Polynomial.X + Polynomial.C 8) + 1)
  let c : ℕ := c₁ + 8
  refine ⟨q, c, ?_⟩
  intro m t p x y hm hx
  let f : List Bool → Option (List Bool) := fun e =>
    DescriptionMethod.condUniversalTMRunFor p (withCoins y e) t
  have hprobIn := two_thirds_le_card_empHeavySelect f hm x (by simpa [f] using hx)
  obtain ⟨j, hj, idx, hidx, hprob⟩ := hprobIn
  let w := Cslib.Encoding.delimit m.bits ++ Cslib.Encoding.delimit j.bits ++
    Cslib.Encoding.delimit idx.bits ++ Cslib.Encoding.delimit t.bits ++ p
  have hlen := ampDescription_length_le
    m j idx t p hj hidx
  obtain ⟨pAmp, hAmpLen, hAmpRun⟩ := hcompile w
  let T := q.eval (m + t + p.length + y.length)
  have hclock := ampClock_bounds_of_honest_description q₀ c₁ m t p y j idx hj hidx
  have hblocks : 3 * (4 * m * (2 * m + 1)) ^ 2 * t ≤ T := by
    simpa [T, q, w] using hclock.1
  have hrunClock (r : Fin T → Bool) :
      c₁ * ((fun inp : List Bool × (List Bool × List Bool) =>
        q₀.eval (decodeBitsNat (Cslib.Encoding.undelimit inp.1) +
          decodeBitsNat (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited inp.1)) +
          decodeBitsNat (Cslib.Encoding.undelimit
            (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited inp.1))) +
          decodeBitsNat (Cslib.Encoding.undelimit
            (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited
              (Cslib.Encoding.dropDelimited inp.1)))) + inp.1.length + inp.2.1.length))
        (w, (y, List.ofFn r)) + 1) ≤ T := by
    have h := hclock.2
    simpa [T, w, q, decodeBitsNat, Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append, Nat.foldr_bit_bits] using h
  have hrun (r : Fin T → Bool) :
      DescriptionMethod.condUniversalTMRunFor pAmp (withCoins y (List.ofFn r)) T =
        some (empHeavySelect ((2 * (2 * m + 1) + 2 * j + 1) *
          (3 * (4 * m * (2 * m + 1))) ) idx
          ((List.range (3 * (4 * m * (2 * m + 1)) ^ 2)).map fun i =>
            DescriptionMethod.condUniversalTMRunFor p
              (withCoins y (((List.ofFn r).drop (i * t)).take t)) t)) := by
    have hrunAmp := hAmpRun y (List.ofFn r) T (hrunClock r)
    have hspec := ampHeavyDecode_spec m j idx t p y (List.ofFn r)
    simpa [w] using hrunAmp.trans (congrArg some hspec)
  have hsuccess :
      2 * 2 ^ T ≤ 3 * (Finset.univ.filter fun r : Fin T → Bool =>
        DescriptionMethod.condUniversalTMRunFor pAmp (withCoins y (List.ofFn r)) T =
          some x).card := by
    have hsubset :
        (Finset.univ.filter fun r : Fin T → Bool =>
          empHeavySelect ((2 * (2 * m + 1) + 2 * j + 1) *
            (3 * (4 * m * (2 * m + 1)))) idx
            ((List.range (3 * (4 * m * (2 * m + 1)) ^ 2)).map fun i =>
              DescriptionMethod.condUniversalTMRunFor p
                (withCoins y (((List.ofFn r).drop (i * t)).take t)) t) = x) ⊆
        (Finset.univ.filter fun r : Fin T → Bool =>
          DescriptionMethod.condUniversalTMRunFor pAmp (withCoins y (List.ofFn r)) T =
            some x) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hrun r]
      exact congrArg some hr
    calc
      2 * 2 ^ T ≤ 3 * (Finset.univ.filter fun r : Fin T → Bool =>
          empHeavySelect ((2 * (2 * m + 1) + 2 * j + 1) *
            (3 * (4 * m * (2 * m + 1)))) idx
            ((List.range (3 * (4 * m * (2 * m + 1)) ^ 2)).map fun i =>
              DescriptionMethod.condUniversalTMRunFor p
                (withCoins y (((List.ofFn r).drop (i * t)).take t)) t) = x).card :=
        hprob T hblocks
      _ ≤ _ := Nat.mul_le_mul_left 3 (Finset.card_le_card hsubset)
  have hlenAmp : pAmp.length ≤ p.length + 6 * Nat.size m + 2 * Nat.size t + c := by
    dsimp [c]
    have hlen' : w.length ≤ p.length + 6 * Nat.size m + 2 * Nat.size t + 8 := by
      simpa [w] using hlen
    omega
  apply (condRTimeBoundedAt_le_natCast_iff
    (t := T) (k := p.length + 6 * Nat.size m + 2 * Nat.size t + c)
    (x := x) (y := y)).mpr
  exact ⟨pAmp, hlenAmp, hsuccess⟩

/-- Randomized amplification from `1 / m` to `2 / 3`: if a program `p` outputs `x` within `t`
steps on at least a `1 / m` fraction of the coin strings `r ∈ {0,1}^t`, then
`rK^{q(m + t + |p|)}(x) ≤ |p| + 6 size(m) + 2 size(t) + c`. -/
theorem exists_rTimeBoundedAt_le_of_prob :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (m t : ℕ) (p x : List Bool),
      0 < m →
      2 ^ t ≤ m * (Finset.univ.filter fun r : Fin t → Bool =>
        DescriptionMethod.condUniversalTMRunFor p (withCoins [] (List.ofFn r)) t = some x).card →
      rTimeBoundedAt (q.eval (m + t + p.length)) x ≤
        ((p.length + 6 * Nat.size m + 2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨q, c, h⟩ := exists_condRTimeBoundedAt_le_of_prob
  exact ⟨q, c, fun m t p x hm hx => by simpa using h m t p x [] hm hx⟩

end Cslib.Kolmogorov
