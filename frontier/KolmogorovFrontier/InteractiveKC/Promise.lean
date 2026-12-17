/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.InteractiveKC.Interpreter
public import KolmogorovFrontier.Shared.IoPromise
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Computability.Kolmogorov.MultiTape
import CslibFrontier.Computability.Kolmogorov.Conditional
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Plain complexity of interactive outcomes, `RIKtP` disjointness, and `QDelta ∈ P`

The outcome `(π, x, y)` of a successful interaction of two programs `pA`, `pB` has plain
complexity at most `|pA| + |pB| + |sdNat |pA|| + O(1)`, with no assumption on the budget: a fixed
machine splits `sdNat |pA| ++ pA ++ pB` and searches for the least budget at which the
interaction succeeds (an analogue of Ball–Liu–Mazor–Pass, Lemma 3.3). Consequently, when the gap
`σN − σY` exceeds `|sdNat (3n)|` by an unbounded amount, the yes-condition and the no-condition of
`RIKtP` are disjoint on triples of large length; in particular for logarithmic thresholds
`⌊c₁ log₂ n⌋`, `⌊c₂ log₂ n⌋` with `c₁ + 1 < c₂`. Finally, the set `QDelta t Δ` is decidable in
polynomial time when `Δ` is logarithmic, by a bounded search over short conditional programs.

## Main definitions

* `Cslib.Kolmogorov.splitProgramSd`: split `sdNat |pA| ++ pA ++ pB` into `(pA, pB)`.
* `Cslib.Kolmogorov.boundedCondSearch`: search for a short conditional program.

## Main results

* `Cslib.Kolmogorov.exists_plain_encBitsTriple_le`,
  `Cslib.Kolmogorov.exists_plain_encProd_interactive_le`: plain compressors of outcomes.
* `Cslib.Kolmogorov.length_sdNat_two_mul_le`, `Cslib.Kolmogorov.eventually_length_sdNat_le_logb`:
  arithmetic of self-delimiting lengths.
* `Cslib.Kolmogorov.rikYesRaw_disjoint_rikNoRaw_eventually`,
  `Cslib.Kolmogorov.rikYesRaw_disjoint_rikNoRaw_eventually_log`: separation of yes and no
  instances.
* `Cslib.Kolmogorov.exists_computableInPolyTime_decide_QDelta`: `QDelta` is polynomial-time.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace Cslib.Kolmogorov

/-- Split a word `sdNat n ++ r` into the first `n` bits of `r` and the rest (capped at `|r|`). -/
def splitProgramSd (w : List Bool) : List Bool × List Bool :=
  let pr := decodeSelfDelimiting w
  let m := min pr.2.length (Turing.MultiTapeTM.ofBits pr.1)
  (pr.2.take m, pr.2.drop m)

/-- `splitProgramSd` recovers `(pA, pB)` from `sdNat |pA| ++ pA ++ pB`. -/
theorem splitProgramSd_append (pA pB : List Bool) :
    splitProgramSd (sdNat pA.length ++ pA ++ pB) = (pA, pB) := by
  simp only [splitProgramSd, sdNat, List.append_assoc,
    decodeSelfDelimiting_selfDelimitingCode_append, Turing.MultiTapeTM.ofBits_bits,
    List.length_append]
  simp

private theorem computableInPolyTime_splitProgramSd_decodeSelfDelimiting :
    Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  let k : List Bool → ℕ := fun q => q.idxOf false
  let r : List Bool → List Bool := fun q => q.drop (k q + 1)
  let rest : List Bool → List Bool := fun q => (r q).drop (k q)
  let pref : List Bool → List Bool := fun q => (r q).take (k q)
  let value : List Bool → ℕ := fun q => Turing.MultiTapeTM.ofBits (pref q)
  let m : List Bool → ℕ := fun q => min (rest q).length (value q)
  let capped : List Bool → List Bool × List Bool := fun q =>
    ((rest q).take (m q), (rest q).drop (m q))
  have hk : Turing.MultiTapeTM.ComputableInPolyTime k
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hkSucc : Turing.MultiTapeTM.ComputableInPolyTime (fun q => k q + 1)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hk
  have hId : Turing.MultiTapeTM.ComputableInPolyTime (fun q : List Bool => q)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.id'
  have hR : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hId hkSucc
  have hPrefix : Turing.MultiTapeTM.ComputableInPolyTime pref
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hR hk
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hR hk
  have hOfBits : Turing.MultiTapeTM.ComputableInPolyTime Turing.MultiTapeTM.ofBits
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
      Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime value
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := hOfBits.comp hPrefix
  have hLength : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (rest q).length)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
  have hMin : Turing.MultiTapeTM.ComputableInPolyTime m
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hLength hValue
  have hTake : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (rest q).take (m q))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hMin
  have hDrop : Turing.MultiTapeTM.ComputableInPolyTime (fun q => (rest q).drop (m q))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hMin
  have hcapped : Turing.MultiTapeTM.ComputableInPolyTime capped
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun q => ((rest q).take (m q), (rest q).drop (m q)))
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    exact hTake.prod hDrop
  refine hcapped.of_enc_eq fun q => congrArg
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) ?_
  dsimp only [capped, m, rest, r, k, value, pref, decodeSelfDelimiting,
    Turing.MultiTapeTM.ofBits]
  set rest := (q.drop (q.idxOf false + 1)).drop (q.idxOf false)
  set n := ((q.drop (q.idxOf false + 1)).take (q.idxOf false)).foldr Nat.bit 0
  rcases le_total rest.length n with hle | hle
  · rw [Nat.min_eq_left hle, List.take_length, List.drop_length,
      List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
  · rw [Nat.min_eq_right hle]

/-- `splitProgramSd` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_splitProgramSd :
    Turing.MultiTapeTM.ComputableInPolyTime splitProgramSd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
  unfold splitProgramSd
  have hDec := computableInPolyTime_splitProgramSd_decodeSelfDelimiting
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => (decodeSelfDelimiting w).2)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp hDec
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp hDec)
  have hLength : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => ((decodeSelfDelimiting w).2).length)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
  have hMin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => min ((decodeSelfDelimiting w).2).length
        (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hLength hValue
  have hTake : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => (decodeSelfDelimiting w).2.take
        (min ((decodeSelfDelimiting w).2).length
          (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hMin
  have hDrop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w : List Bool => (decodeSelfDelimiting w).2.drop
        (min ((decodeSelfDelimiting w).2).length
          (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hMin
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun w => ((decodeSelfDelimiting w).2.take
      (min ((decodeSelfDelimiting w).2).length
        (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)),
      (decodeSelfDelimiting w).2.drop
      (min ((decodeSelfDelimiting w).2).length
        (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1))))
    Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  exact hTake.prod hDrop

/-- Plain complexity of an interactive outcome: there is a constant `C` such that for every
budget `t`, if the programs `pA`, `pB` produce `o` within budget `t`, then
`C(o) ≤ |pA| + |pB| + |sdNat |pA|| + C`. -/
theorem exists_plain_encBitsTriple_le :
    ∃ C : ℕ, ∀ (t : ℕ) (pA pB : List Bool) (o : Triple),
      interactiveRunFor pA pB t = some o →
        plain (Cslib.Crypto.encBitsTriple o) ≤
          ((pA.length + pB.length + (sdNat pA.length).length + C : ℕ) : ℕ∞) := by
  classical
  let f : List Bool → ℕ → Option Triple := fun w s =>
    interactiveRunFor (splitProgramSd w).1 (splitProgramSd w).2 s
  have hf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => f p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple) := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        interactiveRunFor (splitProgramSd p.1).1 (splitProgramSd p.1).2 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple)
    exact computableInPolyTime_interactiveRunFor.comp
      (g := fun p : List Bool × ℕ =>
        ((splitProgramSd p.1).1, ((splitProgramSd p.1).2, p.2))) (by fun_prop)
  obtain ⟨k, State, hFinite, tm, cTime, d, htm, hhalts⟩ :=
    Turing.MultiTapeTM.exists_unboundedSearch hf
  obtain ⟨C, hC⟩ :=
    DescriptionMethod.exists_ecomplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨C, fun t pA pB o h => ?_⟩
  let w : List Bool := sdNat pA.length ++ pA ++ pB
  have hwSplit : splitProgramSd w = (pA, pB) := by
    dsimp [w]
    exact splitProgramSd_append pA pB
  have hEq (s : ℕ) : f w s = interactiveRunFor pA pB s := by
    change interactiveRunFor (splitProgramSd w).1 (splitProgramSd w).2 s = _
    rw [hwSplit]
  have hsuccess : ∃ s, (f w s).isSome := by
    refine ⟨t, ?_⟩
    rw [hEq t, h]
    rfl
  let s₀ := Nat.find hsuccess
  have hleast : ∀ s < s₀, f w s = none := by
    intro s hs
    cases hfs : f w s with
    | none => rfl
    | some b =>
      exact False.elim ((Nat.find_min hsuccess hs) (by simp [hfs]))
  have hs₀ : (f w s₀).isSome := Nat.find_spec hsuccess
  cases hstage : f w s₀ with
  | none => simp [hstage] at hs₀
  | some o' =>
    have hrun₀ : interactiveRunFor pA pB s₀ = some o' := by
      calc
        interactiveRunFor pA pB s₀ = f w s₀ := (hEq s₀).symm
        _ = some o' := hstage
    have hs₀t : s₀ ≤ t := Nat.find_min' hsuccess (by
      rw [hEq t, h]
      rfl)
    have hrunₜ := interactiveRunFor_mono hs₀t hrun₀
    have ho' : o' = o := Option.some.inj (hrunₜ.symm.trans h)
    obtain ⟨hcomp, -, -⟩ := htm w s₀ o' hleast hstage
    have hcomp' : tm.Computes w (Cslib.Crypto.encBitsTriple o) := by
      simpa [ho'] using hcomp
    have hmachine : (DescriptionMethod.ofMultiTapeTM tm).ecomplexity
        (Cslib.Crypto.encBitsTriple o) ≤ (w.length : ℕ∞) :=
      DescriptionMethod.ecomplexity_ofMultiTapeTM_le hcomp'
    have hplain : plain (Cslib.Crypto.encBitsTriple o) ≤
        (DescriptionMethod.ofMultiTapeTM tm).ecomplexity
          (Cslib.Crypto.encBitsTriple o) + (C : ℕ∞) := by
      simpa [plain] using hC (Cslib.Crypto.encBitsTriple o)
    have hbound : plain (Cslib.Crypto.encBitsTriple o) ≤
        ((w.length + C : ℕ) : ℕ∞) := by
      calc
        plain (Cslib.Crypto.encBitsTriple o) ≤
            (DescriptionMethod.ofMultiTapeTM tm).ecomplexity
              (Cslib.Crypto.encBitsTriple o) + (C : ℕ∞) := hplain
        _ ≤ (w.length : ℕ∞) + (C : ℕ∞) := add_le_add_left hmachine _
        _ = ((w.length + C : ℕ) : ℕ∞) := by simp
    have hwlen : w.length =
        pA.length + pB.length + (sdNat pA.length).length := by
      dsimp [w]
      simp only [List.length_append]
      omega
    have hlen : w.length + C =
        pA.length + pB.length + (sdNat pA.length).length + C := by
      rw [hwlen]
    exact hlen ▸ hbound

/-- Plain complexity of the transcript and Alice's output of an interaction: the bound of
`exists_plain_encBitsTriple_le` for the pair `(π, x)`. -/
theorem exists_plain_encProd_interactive_le :
    ∃ C : ℕ, ∀ (t : ℕ) (pA pB : List Bool) (o : Triple),
      interactiveRunFor pA pB t = some o →
        plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (o.1, o.2.1)) ≤
          ((pA.length + pB.length + (sdNat pA.length).length + C : ℕ) : ℕ∞) := by
  let f : List Bool → ℕ → Option (List Bool × List Bool) := fun w s =>
    let pq := splitProgramSd w
    (interactiveRunFor pq.1 pq.2 s).map fun o => (o.1, o.2.1)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × ℕ => f p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      (Turing.MultiTapeTM.encSilentOption
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) := by
    have hpre : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : List Bool × ℕ =>
          ((splitProgramSd p.1).1, ((splitProgramSd p.1).2, p.2)))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)) := by
      have hSplit : Turing.MultiTapeTM.ComputableInPolyTime splitProgramSd
          Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
        unfold splitProgramSd
        have hDec : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
            Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
          let k : List Bool → ℕ := fun q => q.idxOf false
          let r : List Bool → List Bool := fun q => q.drop (k q + 1)
          let rest : List Bool → List Bool := fun q => (r q).drop (k q)
          let pref : List Bool → List Bool := fun q => (r q).take (k q)
          let value : List Bool → ℕ := fun q => Turing.MultiTapeTM.ofBits (pref q)
          let m : List Bool → ℕ := fun q => min (rest q).length (value q)
          let capped : List Bool → List Bool × List Bool := fun q =>
            ((rest q).take (m q), (rest q).drop (m q))
          have hk : Turing.MultiTapeTM.ComputableInPolyTime k
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary := by
            fun_prop
          have hkSucc : Turing.MultiTapeTM.ComputableInPolyTime (fun q => k q + 1)
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
            Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hk
          have hId : Turing.MultiTapeTM.ComputableInPolyTime (fun q : List Bool => q)
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
            Turing.MultiTapeTM.ComputableInPolyTime.id'
          have hR : Turing.MultiTapeTM.ComputableInPolyTime r
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
            Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hId hkSucc
          have hPrefix : Turing.MultiTapeTM.ComputableInPolyTime pref
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
            Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hR hk
          have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
            Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hR hk
          have hOfBits : Turing.MultiTapeTM.ComputableInPolyTime Turing.MultiTapeTM.ofBits
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
            Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
              Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self
          have hValue : Turing.MultiTapeTM.ComputableInPolyTime value
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := hOfBits.comp hPrefix
          have hLength : Turing.MultiTapeTM.ComputableInPolyTime
              (fun q => (rest q).length)
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
            Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
          have hMin : Turing.MultiTapeTM.ComputableInPolyTime m
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
            Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hLength hValue
          have hTake : Turing.MultiTapeTM.ComputableInPolyTime
              (fun q => (rest q).take (m q))
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
            Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hMin
          have hDrop : Turing.MultiTapeTM.ComputableInPolyTime
              (fun q => (rest q).drop (m q))
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
            Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hMin
          have hcapped : Turing.MultiTapeTM.ComputableInPolyTime capped
              Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd
                Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
            change Turing.MultiTapeTM.ComputableInPolyTime
              (fun q => ((rest q).take (m q), (rest q).drop (m q)))
              Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
            exact hTake.prod hDrop
          refine hcapped.of_enc_eq fun q => congrArg
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) ?_
          dsimp only [capped, m, rest, r, k, value, pref, decodeSelfDelimiting,
            Turing.MultiTapeTM.ofBits]
          set rest := (q.drop (q.idxOf false + 1)).drop (q.idxOf false)
          set n := ((q.drop (q.idxOf false + 1)).take (q.idxOf false)).foldr Nat.bit 0
          rcases le_total rest.length n with hle | hle
          · rw [Nat.min_eq_left hle, List.take_length, List.drop_length,
              List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
          · rw [Nat.min_eq_right hle]
        have hRest : Turing.MultiTapeTM.ComputableInPolyTime
            (fun w : List Bool => (decodeSelfDelimiting w).2)
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
          (Turing.MultiTapeTM.ComputableInPolyTime.snd
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp hDec
        have hValue : Turing.MultiTapeTM.ComputableInPolyTime
            (fun w : List Bool => Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
          Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp
            ((Turing.MultiTapeTM.ComputableInPolyTime.fst
              Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp hDec)
        have hLength : Turing.MultiTapeTM.ComputableInPolyTime
            (fun w : List Bool => ((decodeSelfDelimiting w).2).length)
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
          Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hRest
        have hMin : Turing.MultiTapeTM.ComputableInPolyTime
            (fun w : List Bool => min ((decodeSelfDelimiting w).2).length
              (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1))
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary :=
          Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hLength hValue
        have hTake : Turing.MultiTapeTM.ComputableInPolyTime
            (fun w : List Bool => (decodeSelfDelimiting w).2.take
              (min ((decodeSelfDelimiting w).2).length
                (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)))
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
          Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hMin
        have hDrop : Turing.MultiTapeTM.ComputableInPolyTime
            (fun w : List Bool => (decodeSelfDelimiting w).2.drop
              (min ((decodeSelfDelimiting w).2).length
                (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)))
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits :=
          Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hMin
        change Turing.MultiTapeTM.ComputableInPolyTime
          (fun w => ((decodeSelfDelimiting w).2.take
            (min ((decodeSelfDelimiting w).2).length
              (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1)),
            (decodeSelfDelimiting w).2.drop
              (min ((decodeSelfDelimiting w).2).length
                (Turing.MultiTapeTM.ofBits (decodeSelfDelimiting w).1))))
          Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        exact hTake.prod hDrop
      have hSplitPair : Turing.MultiTapeTM.ComputableInPolyTime
          (fun p : List Bool × ℕ => splitProgramSd p.1)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
        hSplit.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
          Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
      have hA := (Turing.MultiTapeTM.ComputableInPolyTime.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp hSplitPair
      have hB := (Turing.MultiTapeTM.ComputableInPolyTime.snd
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp hSplitPair
      exact hA.prod (hB.prod (Turing.MultiTapeTM.ComputableInPolyTime.snd
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary))
    have hrun := computableInPolyTime_interactiveRunFor.comp hpre
    have hmap : Turing.MultiTapeTM.ComputableInPolyTime
        (fun opt : Option Triple => opt.map fun o => (o.1, o.2.1))
        (Turing.MultiTapeTM.encSilentOption Cslib.Crypto.encBitsTriple)
        (Turing.MultiTapeTM.encSilentOption
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) := by
      have heq : ∀ opt : Option Triple,
          (opt.map fun o => (o.1, o.2.1)) =
            opt.elim none (fun o => some (o.1, o.2.1)) := by
        rintro (_ | _) <;> rfl
      exact (Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
        (value := fun opt : Option Triple => opt)
        (fallback := fun _ : Option Triple => none)
        (body := fun _ o => some (o.1, o.2.1))
        Turing.MultiTapeTM.ComputableInPolyTime.id'
        (Turing.MultiTapeTM.ComputableInPolyTime.const none)
        (by fun_prop)).of_enc_eq fun opt => congrArg _ (heq opt)
    exact hmap.comp hrun
  obtain ⟨k, State, _, tm, C₀, D₀, hsearch, _⟩ :=
    Turing.MultiTapeTM.exists_unboundedSearch hf
  obtain ⟨C, hU⟩ := DescriptionMethod.exists_ecomplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨C, fun t pA pB o hrun => ?_⟩
  let w := sdNat pA.length ++ pA ++ pB
  have hpq : splitProgramSd w = (pA, pB) := by
    dsimp [w]
    exact splitProgramSd_append pA pB
  have hex : ∃ s, (f w s).isSome := by
    refine ⟨t, ?_⟩
    change ((interactiveRunFor (splitProgramSd w).1 (splitProgramSd w).2 t).map
      (fun o => (o.1, o.2.1))).isSome = true
    rw [hpq]
    simp [hrun]
  classical
  let s₀ := Nat.find hex
  have hs₀ : (f w s₀).isSome := Nat.find_spec hex
  have hlt : ∀ s < s₀, f w s = none := fun s hs =>
    Option.eq_none_iff_forall_ne_some.mpr fun z hz =>
      Nat.find_min hex hs (by simp [hz])
  have hsuccess : (f w t).isSome := by
    change ((interactiveRunFor (splitProgramSd w).1 (splitProgramSd w).2 t).map
      (fun o => (o.1, o.2.1))).isSome
    rw [hpq]
    simp [hrun]
  have hs₀_le : s₀ ≤ t := Nat.find_min' hex hsuccess
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs₀
  have hzw :
      (interactiveRunFor pA pB s₀).map (fun o => (o.1, o.2.1)) = some z := by
    change (interactiveRunFor (splitProgramSd w).1 (splitProgramSd w).2 s₀).map
      (fun o => (o.1, o.2.1)) = some z at hz
    rw [hpq] at hz
    exact hz
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hzw
  have ho_eq : o' = o :=
    Option.some.inj ((interactiveRunFor_mono hs₀_le ho').symm.trans hrun)
  subst ho_eq
  have hcomp : tm.Computes w
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (o'.1, o'.2.1)) :=
    (hsearch w s₀ (o'.1, o'.2.1) hlt hz).1
  have htm := DescriptionMethod.ecomplexity_ofMultiTapeTM_le hcomp
  have hwlen : w.length = pA.length + pB.length + (sdNat pA.length).length := by
    simp only [w, List.length_append]
    omega
  calc plain (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (o'.1, o'.2.1))
      ≤ (DescriptionMethod.ofMultiTapeTM tm).ecomplexity
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (o'.1, o'.2.1)) + C := hU _
    _ ≤ (w.length : ℕ∞) + C := add_le_add_left htm _
    _ = ((pA.length + pB.length + (sdNat pA.length).length + C : ℕ) : ℕ∞) := by
        rw [hwlen]
        norm_cast

/-- The length of `sdNat a` is monotone in `a`. -/
theorem length_sdNat_mono {a b : ℕ} (h : a ≤ b) : (sdNat a).length ≤ (sdNat b).length := by
  rw [length_sdNat, length_sdNat]
  have hsize := Nat.size_le_size h
  have hsize' := Nat.size_le_size hsize
  omega

/-- Doubling the argument adds at most `3` to the length of the self-delimiting code. -/
theorem length_sdNat_two_mul_le (a : ℕ) : (sdNat (2 * a)).length ≤ (sdNat a).length + 3 := by
  by_cases ha : a = 0
  · simp [ha, length_sdNat]
  · have haPos : 0 < a := Nat.pos_of_ne_zero ha
    have hDouble : (2 * a).size = a.size + 1 := by
      have hSizePos : 0 < a.size := Nat.size_pos.mpr haPos
      have hLower : a.size < (2 * a).size := by
        apply Nat.lt_size.mpr
        have hPowLower := Nat.lt_size.mp (Nat.sub_lt hSizePos Nat.zero_lt_one)
        calc
          2 ^ a.size = 2 ^ (a.size - 1 + 1) := by congr 1; omega
          _ = 2 ^ (a.size - 1) * 2 := by rw [pow_succ]
          _ ≤ 2 * a := by
            have := Nat.mul_le_mul_left 2 hPowLower
            simpa [Nat.mul_comm] using this
      have hUpper : (2 * a).size ≤ a.size + 1 := by
        apply Nat.size_le.mpr
        calc
          2 * a < 2 * 2 ^ a.size :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self a) (by decide)
          _ = 2 ^ (a.size + 1) := by rw [pow_succ]; exact Nat.mul_comm _ _
      omega
    have hSizeSucc : (a.size + 1).size ≤ a.size.size + 1 := by
      apply Nat.size_le.mpr
      have hPowPos : 0 < 2 ^ a.size.size := Nat.pow_pos (by decide)
      have hPowInc : 2 ^ a.size.size < 2 ^ (a.size.size + 1) := by
        rw [pow_succ]
        calc
          2 ^ a.size.size < 2 ^ a.size.size + 2 ^ a.size.size :=
            Nat.lt_add_of_pos_right hPowPos
          _ = 2 ^ a.size.size * 2 := by omega
      calc
        a.size + 1 ≤ 2 ^ a.size.size := Nat.succ_le_of_lt (Nat.lt_size_self a.size)
        _ < 2 ^ (a.size.size + 1) := hPowInc
    rw [length_sdNat, length_sdNat, hDouble]
    omega

/-- For every constant `C`, eventually `|sdNat n| + C ≤ n`. -/
theorem eventually_length_sdNat_add_le_self (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, (sdNat n).length + C ≤ n := by
  have pow_bound : ∀ j, 2 ≤ j → 4 * j - 4 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      calc
        4 * (j + 1) - 4 = 4 * j := by omega
        _ ≤ 2 ^ j + 4 := by omega
        _ ≤ 2 ^ (j + 1) := by
          rw [pow_succ]
          have hfour : 4 ≤ 2 ^ j := by
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
          omega
  have hlen (n : ℕ) : (sdNat n).length ≤ 3 * n.size + 1 := by
    rw [length_sdNat]
    have hss : n.size.size ≤ n.size := Nat.size_le_self _
    omega
  refine Filter.eventually_atTop.2 ⟨2 ^ (C + 8), ?_⟩
  intro n hn
  have hsize : C + 8 < n.size := Nat.lt_size.mpr hn
  let j := n.size - 1
  have hjC : C + 8 ≤ j := by dsimp [j]; omega
  have hj : 2 ≤ j := by omega
  have hjlt : j < n.size := by dsimp [j]; omega
  have hpow : 2 ^ j ≤ n := Nat.lt_size.mp hjlt
  have hbound : 3 * n.size + 1 + C ≤ 2 ^ j := by
    have hsize' : n.size = j + 1 := by dsimp [j]; omega
    rw [hsize']
    have := pow_bound j hj
    omega
  calc
    (sdNat n).length + C ≤ 3 * n.size + 1 + C := Nat.add_le_add_right (hlen n) C
    _ ≤ 2 ^ j := hbound
    _ ≤ n := hpow

open Filter Asymptotics in
/-- A logarithm of a positive affine function is eventually smaller than any positive multiple
of its argument. -/
private theorem eventually_length_sdNat_le_logb_aux_affine_small {A η : ℝ}
    (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (A * Real.logb 2 (n : ℝ) + 1) ≤ η * Real.logb 2 (n : ℝ) := by
  have hf : Tendsto (fun x : ℝ => A * x + 1) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro y
    have hX : y ≤ A * max 0 ((y - 1) / A) + 1 := by
      have hmax : (y - 1) / A ≤ max 0 ((y - 1) / A) := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hmax hA.le
      have hcancel : ((y - 1) / A) * A = y - 1 := by field_simp
      nlinarith
    filter_upwards [eventually_ge_atTop (max 0 ((y - 1) / A))] with x hx
    have hmul := mul_le_mul_of_nonneg_left hx hA.le
    change y ≤ A * x + 1
    nlinarith
  have hfO : (fun x : ℝ => A * x + 1) =O[atTop] fun x => x := by
    refine IsBigO.of_bound (A + 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hf0 : 0 ≤ A * x + 1 := by positivity
    rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hx0]
    nlinarith
  have hlog : (fun x : ℝ => Real.log (A * x + 1)) =o[atTop] fun x => x :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hf).trans_isBigO hfO
  have hlogb : (fun x : ℝ => Real.logb 2 (A * x + 1)) =o[atTop] fun x => x := by
    have hh := hlog.const_mul_left (1 / Real.log 2)
    convert hh using 1
    ext x
    simp [Real.logb, div_eq_mul_inv]
    ring
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall :
      (fun n : ℕ => Real.logb 2 (A * Real.logb 2 (n : ℝ) + 1)) =o[atTop]
        fun n => Real.logb 2 (n : ℝ) := hlogb.comp_tendsto hlogn
  have hb := hsmall.bound hη
  have hnlarge := hlogn.eventually_ge_atTop (1 : ℝ)
  refine (hb.and hnlarge).mono ?_
  intro n hn
  obtain ⟨hbn, hlogn_n⟩ := hn
  have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
  have harg : 1 ≤ A * Real.logb 2 (n : ℝ) + 1 := by nlinarith [hA]
  have hleft : 0 ≤ Real.logb 2 (A * Real.logb 2 (n : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two harg
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hl0] at hbn
  exact hbn

/-- For every positive multiplier `k`, every `ε > 0` and every constant `C`, eventually
`|sdNat (k n)| + C ≤ (1 + ε) log₂ n`. -/
theorem eventually_length_sdNat_le_logb (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (((sdNat (k * n)).length + C : ℕ) : ℝ) ≤ (1 + ε) * Real.logb 2 n := by
  let A : ℝ := Real.logb 2 (k : ℝ) + 1
  let D : ℝ := A + 3 + C
  have hA : 1 ≤ A := by
    dsimp [A]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk.ne')
    have := Real.logb_nonneg one_lt_two hk1
    linarith
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall := eventually_length_sdNat_le_logb_aux_affine_small
    (A := A) (η := ε / 8) (by linarith) (by positivity)
  have hlarge := hlogn.eventually_ge_atTop (max 1 (D / (ε / 2)))
  filter_upwards [hsmall, hlarge] with n hsmalln hlargen
  let logn : ℝ := Real.logb 2 (n : ℝ)
  have hlogn1 : 1 ≤ logn := le_trans (le_max_left _ _) hlargen
  have hlognD : D / (ε / 2) ≤ logn := le_trans (le_max_right _ _) hlargen
  have hnpos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    norm_num [logn, hn0] at hlogn1
  let m : ℕ := k * n
  have hkn : 0 < m := by dsimp [m]; exact Nat.mul_pos hk hnpos
  have hlogn0 : 0 ≤ logn := by linarith
  have hsizeM : (Nat.size m : ℝ) ≤ A + logn := by
    have hs := Nat.size_le_log_two_add_one m
    have hsR : (Nat.size m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by exact_mod_cast hs
    have hnatlog : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := Real.natLog_le_logb m 2
    have hmulcast : (m : ℝ) = (k : ℝ) * (n : ℝ) := by simp [m]
    have hlogmul : Real.logb 2 (m : ℝ) = Real.logb 2 (k : ℝ) + logn := by
      rw [hmulcast, Real.logb_mul (by exact_mod_cast hk.ne')
        (by exact_mod_cast hnpos.ne')]
    calc
      (Nat.size m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := hsR
      _ ≤ Real.logb 2 (m : ℝ) + 1 := by linarith
      _ = A + logn := by rw [hlogmul]; simp [A]; ring
  have hsizeMpos : 0 < (Nat.size m : ℝ) := by
    exact_mod_cast (Nat.size_pos.mpr hkn)
  have harg : (Nat.size m : ℝ) ≤ A * logn + 1 := by
    have hprod : A + logn ≤ A * logn + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hlogn1)]
    exact hsizeM.trans hprod
  have hsizeSize : (Nat.size (Nat.size m) : ℝ) ≤ (ε / 8) * logn + 1 := by
    have hs := Nat.size_le_log_two_add_one (Nat.size m)
    have hsR : (Nat.size (Nat.size m) : ℝ) ≤
        (Nat.log 2 (Nat.size m) : ℝ) + 1 := by exact_mod_cast hs
    have hnatlog : (Nat.log 2 (Nat.size m) : ℝ) ≤
        Real.logb 2 (Nat.size m : ℝ) := Real.natLog_le_logb (Nat.size m) 2
    have hmono : Real.logb 2 (Nat.size m : ℝ) ≤ Real.logb 2 (A * logn + 1) :=
      Real.logb_le_logb_of_le one_lt_two hsizeMpos harg
    have hsmall' : Real.logb 2 (A * logn + 1) ≤ (ε / 8) * logn := by
      simpa [logn] using hsmalln
    linarith
  have hlen : ((sdNat m).length : ℝ) ≤ logn + A + 2 * ((ε / 8) * logn) + 3 := by
    rw [length_sdNat]
    push_cast
    nlinarith [hsizeM, hsizeSize]
  have hconst : A + 3 + C ≤ (ε / 2) * logn := by
    have hmul := mul_le_mul_of_nonneg_left hlognD (by positivity : 0 ≤ ε / 2)
    have heq : (ε / 2) * (D / (ε / 2)) = D := by
      field_simp [ne_of_gt (by positivity : (ε / 2 : ℝ) > 0)]
    dsimp [D] at hmul ⊢
    rw [heq] at hmul
    exact hmul
  calc
    (((sdNat (k * n)).length + C : ℕ) : ℝ) = (sdNat m).length + C := by simp [m]
    _ ≤ logn + A + 2 * ((ε / 8) * logn) + 3 + C := by
      linarith [hlen]
    _ ≤ (1 + ε) * logn := by nlinarith [hconst, hlogn0, hε]

/-- For every real `c` and every constant `C`, eventually `⌊c log₂ n⌋ + C ≤ n`. -/
theorem eventually_logThreshold_add_le_self (c : ℝ) (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, logThreshold c n + C ≤ n := by
  obtain ⟨K, hK⟩ := exists_logThreshold_le_mul_natLog c
  let B : ℕ := max 4 (K + C + 1)
  have hpow : ∀ᶠ n : ℕ in Filter.atTop, 2 ^ B ≤ n := by
    exact Filter.eventually_atTop.2 ⟨2 ^ B, fun n hn => hn⟩
  have hsq : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero =>
        intro hm
        omega
    | succ m ih =>
        intro hm
        by_cases hm4 : 4 ≤ m
        · have hquad : (m + 1) * (m + 1) ≤ 2 * (m * m) := by
            nlinarith [sq_nonneg ((m : ℝ) - 3)]
          calc
            (m + 1) * (m + 1) ≤ 2 * (m * m) := hquad
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih hm4)
            _ = 2 ^ (m + 1) := by simp [pow_succ, Nat.mul_comm]
        · have hm3 : m = 3 := by omega
          subst m
          norm_num
  filter_upwards [hK, hpow] with n hnK hn
  let m := Nat.log 2 n
  have hB : B ≤ m := Nat.le_log_of_pow_le (by norm_num) hn
  have hm4 : 4 ≤ m := (le_max_left 4 (K + C + 1)).trans hB
  have hmKC : K + C ≤ m := by
    have hKC : K + C + 1 ≤ B := le_max_right 4 (K + C + 1)
    omega
  have hmpos : 1 ≤ m := by omega
  have hCmul : C ≤ C * m := by
    calc
      C = C * 1 := by simp
      _ ≤ C * m := Nat.mul_le_mul_left C hmpos
  have hlin : K * m + C ≤ m * m := by
    calc
      K * m + C ≤ K * m + C * m := Nat.add_le_add_left hCmul _
      _ = (K + C) * m := by rw [Nat.add_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m hmKC
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  calc
    logThreshold c n + C ≤ K * m + C := Nat.add_le_add_right hnK C
    _ ≤ m * m := hlin
    _ ≤ 2 ^ m := hsq m hm4
    _ ≤ n := Nat.pow_log_le_self 2 hn0

/-- Yes and no instances of `RIKtP` separate at large lengths: if eventually `σY n ≤ 2 n` and
for every `C` eventually `σY n + |sdNat (3 n)| + C < σN n`, then every triple whose transcript
is long enough is a yes-instance of `RIKtP t σY σN` if and only if it satisfies the
yes-condition. -/
theorem rikYesRaw_disjoint_rikNoRaw_eventually {t σY σN : ℕ → ℕ}
    (hY : ∀ᶠ n in Filter.atTop, σY n ≤ 2 * n)
    (hgap : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, σY n + (sdNat (3 * n)).length + C < σN n) :
    ∃ N : ℕ, ∀ i : Triple, N ≤ i.1.length →
      (i ∈ (RIKtP t σY σN).yes ↔ i ∈ rikYesRaw t σY) := by
  obtain ⟨C₀, hC₀⟩ := exists_plain_encBitsTriple_le
  let co := copyOverhead
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      σY n ≤ 2 * n ∧ σY n + (sdNat (3 * n)).length + (C₀ + 3) < σN n :=
    hY.and (hgap (C₀ + 3))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hlarge
  let N := max N₀ (max co 1)
  refine ⟨N, fun i hNi => ?_⟩
  change (i ∈ rikYesRaw t σY \ rikNoRaw σN) ↔ i ∈ rikYesRaw t σY
  simp only [Set.mem_sdiff]
  constructor
  · intro h
    exact h.1
  · intro hYes
    refine ⟨hYes, ?_⟩
    intro hNo
    let n := i.1.length
    let P := plainNat i.1
    have hN₀n : N₀ ≤ n := by
      exact (le_max_left N₀ (max co 1)).trans (by simpa [N, n] using hNi)
    have hcon : max co 1 ≤ n := by
      exact (le_max_right N₀ (max co 1)).trans (by simpa [N, n] using hNi)
    have hco : co ≤ n := (le_max_left co 1).trans hcon
    have hnPos : 1 ≤ n := (le_max_right co 1).trans hcon
    obtain ⟨hYn, hgapn⟩ := hN₀ n hN₀n
    have hPcast : (P : ℕ∞) = plain i.1 := by
      simp [P]
    have hPle : P ≤ n + co := by
      have hPle' : (P : ℕ∞) ≤ (n + co : ℕ∞) := by
        simpa [P, n, co] using plain_le_length_add i.1
      exact_mod_cast hPle'
    change i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
      interactive t i.1 i.2.1 i.2.2 ≤ plain i.1 + (σY i.1.length : ℕ∞) at hYes
    rcases hYes with ⟨_, _, hIKyes⟩
    have hIKyes' : interactiveAt (t n) i.1 i.2.1 i.2.2 ≤
        plain i.1 + (σY n : ℕ∞) := by
      simpa [interactive, n] using hIKyes
    have hIKcast : interactiveAt (t n) i.1 i.2.1 i.2.2 ≤
        ((P + σY n : ℕ) : ℕ∞) := by
      calc
        interactiveAt (t n) i.1 i.2.1 i.2.2 ≤ plain i.1 + (σY n : ℕ∞) := hIKyes'
        _ = ((P + σY n : ℕ) : ℕ∞) := by
          rw [← hPcast, Nat.cast_add]
    obtain ⟨pA, pB, hrun, hprog⟩ :=
      (interactiveAt_le_natCast_iff).mp hIKcast
    have hpA : pA.length ≤ 6 * n := by omega
    have hsd : (sdNat pA.length).length ≤ (sdNat (3 * n)).length + 3 := by
      calc
        (sdNat pA.length).length ≤ (sdNat (2 * (3 * n))).length :=
          length_sdNat_mono (by omega)
        _ ≤ (sdNat (3 * n)).length + 3 := length_sdNat_two_mul_le (3 * n)
    have hcompNat : pA.length + pB.length + (sdNat pA.length).length + C₀ ≤
        P + σY n + (sdNat (3 * n)).length + 3 + C₀ := by omega
    have hcomp : plain (Cslib.Crypto.encBitsTriple i) ≤
        ((P + σY n + (sdNat (3 * n)).length + 3 + C₀ : ℕ) : ℕ∞) := by
      calc
        plain (Cslib.Crypto.encBitsTriple i) ≤
            ((pA.length + pB.length + (sdNat pA.length).length + C₀ : ℕ) : ℕ∞) :=
          hC₀ (t n) pA pB i hrun
        _ ≤ ((P + σY n + (sdNat (3 * n)).length + 3 + C₀ : ℕ) : ℕ∞) := by
          exact_mod_cast hcompNat
    have hstrictNat : P + σY n + (sdNat (3 * n)).length + 3 + C₀ < P + σN n := by
      omega
    have hstrict :
        ((P + σY n + (sdNat (3 * n)).length + 3 + C₀ : ℕ) : ℕ∞) <
          ((P + σN n : ℕ) : ℕ∞) := by
      exact_mod_cast hstrictNat
    have hNo' : ((P + σN n : ℕ) : ℕ∞) ≤ plain (Cslib.Crypto.encBitsTriple i) := by
      change i.1.length = i.2.1.length ∧ i.2.1.length = i.2.2.length ∧
        plain i.1 + (σN i.1.length : ℕ∞) ≤ plain (Cslib.Crypto.encBitsTriple i) at hNo
      rcases hNo with ⟨_, _, hNoBound⟩
      calc
        ((P + σN n : ℕ) : ℕ∞) = plain i.1 + (σN i.1.length : ℕ∞) := by
          rw [Nat.cast_add, hPcast]
        _ ≤ plain (Cslib.Crypto.encBitsTriple i) := hNoBound
    exact (not_lt_of_ge hNo') (hcomp.trans_lt hstrict)

/-- Separation of yes and no instances for logarithmic thresholds `⌊c₁ log₂ n⌋` and
`⌊c₂ log₂ n⌋` with `0 ≤ c₁` and `c₁ + 1 < c₂`. -/
theorem rikYesRaw_disjoint_rikNoRaw_eventually_log {t : ℕ → ℕ} {c1 c2 : ℝ}
    (hc1 : 0 ≤ c1) (hc : c1 + 1 < c2) :
    ∃ N : ℕ, ∀ i : Triple, N ≤ i.1.length →
      (i ∈ (RIKtP t (logThreshold c1) (logThreshold c2)).yes ↔
        i ∈ rikYesRaw t (logThreshold c1)) := by
  let ε : ℝ := c2 - c1 - 1
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hY : ∀ᶠ n : ℕ in Filter.atTop, logThreshold c1 n ≤ 2 * n := by
    filter_upwards [eventually_logThreshold_add_le_self c1 0] with n hn
    simp only [Nat.add_zero] at hn
    omega
  have hgap : ∀ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      logThreshold c1 n + (sdNat (3 * n)).length + C < logThreshold c2 n := by
    intro C
    have hsmall := eventually_length_sdNat_le_logb 3 (by norm_num) hε (C + 2)
    filter_upwards [hsmall] with n hn
    have hsmall' : (((sdNat (3 * n)).length + (C + 2) : ℕ) : ℝ) ≤
        (c2 - c1) * Real.logb 2 n := by
      calc
        _ ≤ (1 + ε) * Real.logb 2 n := hn
        _ = (c2 - c1) * Real.logb 2 n := by dsimp [ε]; ring
    have hfloor := logThreshold_le_real c1 hc1 n
    have htotal :
        ((logThreshold c1 n + (sdNat (3 * n)).length + C + 2 : ℕ) : ℝ) ≤
          c2 * Real.logb 2 n := by
      push_cast at hsmall' hfloor ⊢
      nlinarith
    have hstrict :
        ((logThreshold c1 n + (sdNat (3 * n)).length + C + 1 : ℕ) : ℝ) <
          c2 * Real.logb 2 n := by
      push_cast at htotal ⊢
      nlinarith
    have hfloor2 :
        logThreshold c1 n + (sdNat (3 * n)).length + C + 1 ≤ logThreshold c2 n := by
      dsimp [logThreshold]
      exact Nat.le_floor hstrict.le
    omega
  exact rikYesRaw_disjoint_rikNoRaw_eventually hY hgap

/-- Search the first `N` words in length-lexicographic order for a conditional program of length
at most `Δ` that outputs `x` on condition `y` within `T` steps. -/
def boundedCondSearch (x y : List Bool) (T Δ N : ℕ) : Bool :=
  (List.range N).any fun j =>
    decide ((Cslib.Complexity.Ladner.word j).length ≤ Δ) &&
      (DescriptionMethod.condUniversalTMRunFor (Cslib.Complexity.Ladner.word j) y T == some x)

/-- If `2^(Δ + 1) ≤ N`, the bounded search succeeds exactly when the `T`-time-bounded conditional
complexity of `x` given `y` is at most `Δ`. -/
theorem boundedCondSearch_eq_true_iff_of_two_pow_le {x y : List Bool} {T Δ N : ℕ}
    (hN : 2 ^ (Δ + 1) ≤ N) :
    boundedCondSearch x y T Δ N = true ↔ condTimeBoundedAt T x y ≤ (Δ : ℕ∞) := by
  unfold boundedCondSearch
  rw [condTimeBoundedAt_le_natCast_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨j, hj, hlen, hrun⟩
    exact ⟨Cslib.Complexity.Ladner.word j, hlen,
      by simpa [DescriptionMethod.condUniversalTM_runFor] using hrun⟩
  · rintro ⟨p, hlen, hrun⟩
    refine ⟨Cslib.Complexity.Ladner.index p, ?_, ?_, ?_⟩
    · have hindex := Cslib.Complexity.Ladner.index_add_two_le p
      have hpow : 2 ^ (p.length + 1) ≤ 2 ^ (Δ + 1) := by gcongr
      omega
    · simpa only [Cslib.Complexity.Ladner.word_index] using hlen
    · simpa [DescriptionMethod.condUniversalTM_runFor] using hrun

/-- The bounded search is computable in polynomial time, with `T`, `Δ` and `N` in unary. -/
@[fun_prop]
theorem computableInPolyTime_boundedCondSearch :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (ℕ × (ℕ × ℕ)) =>
        boundedCondSearch p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)))
      Turing.MultiTapeTM.encBool := by
  unfold boundedCondSearch
  fun_prop

/-- If `t` and `Δ` are polynomial-time computable in unary and `Δ n ≤ d log₂ n + d`, then
membership in `QDelta t Δ` is decided by a polynomial-time function of the encoded triple. -/
theorem exists_computableInPolyTime_decide_QDelta {t Δ : ℕ → ℕ}
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hΔ : Turing.MultiTapeTM.ComputableInPolyTime Δ
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    {d : ℕ} (hΔle : ∀ n, Δ n ≤ d * Nat.log 2 n + d) :
    ∃ f : Triple → Bool,
      Turing.MultiTapeTM.ComputableInPolyTime f Cslib.Crypto.encBitsTriple
        Turing.MultiTapeTM.encBool ∧
      ∀ i, f i = true ↔ i ∈ QDelta t Δ := by
  let cap : ℕ → ℕ := fun n => 2 ^ (Δ n + 1)
  have hlogBound (n : ℕ) : 2 ^ Nat.log 2 n ≤ n + 1 := by
    cases n with
    | zero => simp
    | succ n => exact (Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)).trans (by omega)
  have hcapBound (n : ℕ) : cap n ≤ 2 ^ (d + 1) * (n + 1) ^ d := by
    have hexp : Δ n + 1 ≤ (d + 1) + d * Nat.log 2 n := by
      have h := hΔle n
      omega
    calc
      cap n ≤ 2 ^ ((d + 1) + d * Nat.log 2 n) := by
        exact Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 ^ (d + 1) * (2 ^ Nat.log 2 n) ^ d := by
        rw [show d * Nat.log 2 n = Nat.log 2 n * d by exact Nat.mul_comm _ _]
        rw [Nat.pow_add, Nat.pow_mul]
      _ ≤ 2 ^ (d + 1) * (n + 1) ^ d := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlogBound n) d)
  have hcap : Turing.MultiTapeTM.ComputableInPolyTime cap
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    have hsucc : Turing.MultiTapeTM.ComputableInPolyTime (fun n : ℕ => n + 1)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
      simpa [Nat.succ_eq_add_one] using
        (Turing.MultiTapeTM.ComputableInPolyTime.unary_succ :
          Turing.MultiTapeTM.ComputableInPolyTime Nat.succ
            Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    have hpow : Turing.MultiTapeTM.ComputableInPolyTime (fun n : ℕ => (n + 1) ^ d)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow d).comp hsucc
    have hupper : Turing.MultiTapeTM.ComputableInPolyTime
        (fun n : ℕ => 2 ^ (d + 1) * (n + 1) ^ d)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.const
          (encIn := Turing.MultiTapeTM.encUnary) (encOut := Turing.MultiTapeTM.encUnary)
          (2 ^ (d + 1))).prod hpow)
    have hbinary : Turing.MultiTapeTM.ComputableInPolyTime cap
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
      simpa only [cap, Function.comp_def] using
        (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp
          (Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hΔ))
    have hmin := Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hupper hbinary
    convert hmin using 1
    funext n
    exact (Nat.min_eq_right (hcapBound n)).symm
  have hπ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.1.length) Cslib.Crypto.encBitsTriple
      Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.1.length)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
  have hX : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.2.1) Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.2.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
  have hY : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.2.2) Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
  have hLenX := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hX
  have hLenY := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hY
  have htX := ht.comp hLenX
  have htY := ht.comp hLenY
  have hΔπ := hΔ.comp hπ
  have hcapπ := hcap.comp hπ
  let searchXY (i : Triple) :=
    boundedCondSearch i.2.1 i.2.2 (t i.2.1.length) (Δ i.1.length) (cap i.1.length)
  let searchYX (i : Triple) :=
    boundedCondSearch i.2.2 i.2.1 (t i.2.2.length) (Δ i.1.length) (cap i.1.length)
  have hsearchXY : Turing.MultiTapeTM.ComputableInPolyTime searchXY
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool := by
    have hLists := hX.prod hY
    have hNumbers := htX.prod (hΔπ.prod hcapπ)
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => boundedCondSearch i.2.1 i.2.2
        (t i.2.1.length) (Δ i.1.length) (cap i.1.length))
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool
    exact computableInPolyTime_boundedCondSearch.comp (hLists.prod hNumbers)
  have hsearchYX : Turing.MultiTapeTM.ComputableInPolyTime searchYX
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool := by
    have hLists := hY.prod hX
    have hNumbers := htY.prod (hΔπ.prod hcapπ)
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => boundedCondSearch i.2.2 i.2.1
        (t i.2.2.length) (Δ i.1.length) (cap i.1.length))
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool
    exact computableInPolyTime_boundedCondSearch.comp (hLists.prod hNumbers)
  have hEq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Triple => i.2.1 == i.2.2)
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.beq hX hY
  let f : Triple → Bool := fun i =>
    (i.2.1 == i.2.2) || (searchXY i && searchYX i)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime f
      Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool := by
    dsimp [f]
    exact Turing.MultiTapeTM.ComputableInPolyTime.bool_or' hEq
      (Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hsearchXY.prod hsearchYX))
  refine ⟨f, hf, ?_⟩
  have hsearchXY_spec (i : Triple) : searchXY i = true ↔
      condTimeBounded t i.2.1 i.2.2 ≤ (Δ i.1.length : ℕ∞) := by
    dsimp [searchXY]
    simpa [condTimeBounded_eq_condTimeBoundedAt, cap] using
      (boundedCondSearch_eq_true_iff_of_two_pow_le
        (x := i.2.1) (y := i.2.2) (T := t i.2.1.length)
        (Δ := Δ i.1.length) (N := cap i.1.length) le_rfl)
  have hsearchYX_spec (i : Triple) : searchYX i = true ↔
      condTimeBounded t i.2.2 i.2.1 ≤ (Δ i.1.length : ℕ∞) := by
    dsimp [searchYX]
    simpa [condTimeBounded_eq_condTimeBoundedAt, cap] using
      (boundedCondSearch_eq_true_iff_of_two_pow_le
        (x := i.2.2) (y := i.2.1) (T := t i.2.2.length)
        (Δ := Δ i.1.length) (N := cap i.1.length) le_rfl)
  intro i
  change ((i.2.1 == i.2.2) || (searchXY i && searchYX i)) = true ↔
    (i.2.1 = i.2.2 ∨
      (condTimeBounded t i.2.1 i.2.2 ≤ (Δ i.1.length : ℕ∞) ∧
       condTimeBounded t i.2.2 i.2.1 ≤ (Δ i.1.length : ℕ∞)))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    hsearchXY_spec i, hsearchYX_spec i]

end Cslib.Kolmogorov
