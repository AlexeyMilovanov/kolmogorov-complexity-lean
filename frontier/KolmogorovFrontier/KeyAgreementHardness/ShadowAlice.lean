/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- Needs private equation lemmas for `rescale` and `shadowAliceInit`.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
-- Needs the body of `partyGrowth` for the replay-state resource bounds.
import all KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.KeyAgreementConverse.Replay
-- Needs the private equation lemma `firstHalt.eq_1`.
import all KolmogorovFrontier.KeyAgreementConverse.Replay
import KolmogorovFrontier.InteractiveKC.Promise
public import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.Shared.TimeBoundedLifts
import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.Rows
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Resource bounds of the shadow Alice

The shadow Alice of a polynomial-time key-agreement protocol is computable within explicit resource
bounds: her initial state from the framed input, and each of her activations from the input and the
current state. The bounds are what the compilation of the shadow parties into short programs with a
polynomial clock needs.

## Main results

* `Cslib.Kolmogorov.computableInO_shadowAlice`: the initial state of the shadow Alice is computable
  within `qStep (rescale m n + C_N + |w|)`, she never gets stuck, and each activation is computable
  within `qStep (κ + C_N + |w| + |state|)`, times `n + d + 1` on the halting activation.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Theorem 5.1 and
  Lemma 5.3.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Theorem 1.4.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The parsed shadow Alice header contains the rescaled security parameter, input length, Alice's
seed, and the remaining hash and mask bits. -/
abbrev shadowAliceHeader :=
  ℕ × (ℕ × (List Bool × List Bool))

private abbrev encShadowAliceHeader :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))

/-- Decode the framed parameters, seed, and remaining suffix used to initialize shadow Alice. -/
def parseShadowAliceHeader (w : List Bool) :
    shadowAliceHeader :=
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let m := dm.1.foldr Nat.bit 0
  let n := dn.1.foldr Nat.bit 0
  (rescale m n, (n, (dα.1, dα.2)))

private def postprocessShadowAliceHeader
    (P : Cslib.Crypto.MachineProtocol)
    (z : shadowAliceHeader) : ShadowState :=
  let κ := z.1
  let n := z.2.1
  let αBits := z.2.2.1
  let rest := z.2.2.2
  let sA := P.coinsA κ
  let α := αBits.foldr Nat.bit 0
  let h := rest.take (sA ^ 2)
  let a := (rest.drop (sA ^ 2)).take sA
  let masksFlat := rest.drop (sA ^ 2 + sA)
  { nBin := n, κ := κ,
    ownBlock := h ++ wpad sA (Cslib.BitString.LinearHash.wordHash (min α sA) h a) ++ masksFlat,
    masksBuf := [], phase := 0, ctr := 0,
    innerPs := ⟨Turing.MultiTapeTM.Universal.init P.alice, [], 0⟩,
    innerOut := none }

/-- The framed input fields can be decoded in polynomial time, including the rescaled security
parameter in unary. -/
private theorem initial_parseHeader_computableInO :
    ∃ (qParse : Polynomial ℕ),
      ∃ TParse SParse,
        Turing.MultiTapeTM.ComputableInOWithOutput
          parseShadowAliceHeader
          Turing.MultiTapeTM.encBits encShadowAliceHeader
          TParse SParse ∧
        ∀ (m C_N d n : ℕ) (r : List Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TParse w + SParse w ≤
            qParse.eval (rescale m n + C_N + w.length) := by
  let d₁ : List Bool → List Bool × List Bool := decodeSelfDelimiting
  let d₂ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₁ w).2
  let d₃ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₂ w).2
  let d₄ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₃ w).2
  let d₅ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₄ w).2
  let mBits : List Bool → List Bool := fun w => (d₁ w).1
  let nBits : List Bool → List Bool := fun w => (d₄ w).1
  let alphaBits : List Bool → List Bool := fun w => (d₅ w).1
  let restBits : List Bool → List Bool := fun w => (d₅ w).2
  let mValue : List Bool → ℕ := fun w => Turing.MultiTapeTM.ofBits (mBits w)
  let nValue : List Bool → ℕ := fun w => Turing.MultiTapeTM.ofBits (nBits w)
  let parseBin : List Bool → shadowAliceHeader := fun w =>
    (rescale (mValue w) (nValue w),
      (nValue w, (alphaBits w, restBits w)))
  let tailEncoding := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let binEncoding := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat tailEncoding
  let tailCost : ℕ × (List Bool × List Bool) → ℕ := fun z => (tailEncoding z).length
  have hDec : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  have hD₁ : Turing.MultiTapeTM.ComputableInPolyTime d₁ Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa only [d₁] using hDec
  have hD₂ : Turing.MultiTapeTM.ComputableInPolyTime d₂ Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa only [d₂, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₁)
  have hD₃ : Turing.MultiTapeTM.ComputableInPolyTime d₃ Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa only [d₃, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂)
  have hD₄ : Turing.MultiTapeTM.ComputableInPolyTime d₄ Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa only [d₄, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₃)
  have hD₅ : Turing.MultiTapeTM.ComputableInPolyTime d₅ Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa only [d₅, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₄)
  have hmBits : Turing.MultiTapeTM.ComputableInPolyTime mBits Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by
    simpa only [mBits, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₁
  have hnBits : Turing.MultiTapeTM.ComputableInPolyTime nBits Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by
    simpa only [nBits, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₄
  have hAlphaBits : Turing.MultiTapeTM.ComputableInPolyTime alphaBits
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa only [alphaBits, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₅
  have hRestBits : Turing.MultiTapeTM.ComputableInPolyTime restBits
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa only [restBits, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₅
  have hM : Turing.MultiTapeTM.ComputableInPolyTime mValue Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := by
    simpa only [mValue, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hmBits)
  have hN : Turing.MultiTapeTM.ComputableInPolyTime nValue Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := by
    simpa only [nValue, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hnBits)
  have hLog : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => Nat.log 2 (nValue w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_log_two.comp hN
  have hLogBin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => Nat.log 2 (nValue w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hLog
  have hQuotBin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => Nat.log 2 (nValue w) / mValue w) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_div' hLogBin hM
  have hQuotUnary : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => Nat.log 2 (nValue w) / mValue w) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded hQuotBin hLog
      (fun w => Nat.div_le_self _ _)
  have hScale : Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => rescale (mValue w) (nValue w)) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := by
    simpa only [rescale.eq_1, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hQuotUnary)
  have hBinary : Turing.MultiTapeTM.ComputableInPolyTime parseBin
      Turing.MultiTapeTM.encBits binEncoding := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => (rescale (mValue w) (nValue w),
        (nValue w, (alphaBits w, restBits w)))) Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat tailEncoding)
    exact hScale.prod (hN.prod (hAlphaBits.prod hRestBits))
  obtain ⟨dBin, eBin, hBinDeg⟩ := hBinary.exists_degree
  have hBinO := hBinDeg.inO
  obtain ⟨cBin, hBinLen⟩ := hBinO.length_le
  let binCost : List Bool → ℕ := fun w => ((Turing.MultiTapeTM.encBits w).length + 1) ^ dBin
  let TParse : List Bool → ℕ := fun w => binCost w +
    (((binEncoding (parseBin w)).length + (parseBin w).1) +
      (binEncoding (parseBin w)).length)
  let SParse : List Bool → ℕ := fun w => binCost w +
    (((binEncoding (parseBin w)).length + (parseBin w).1) +
      (binEncoding (parseBin w)).length)
  let convCost : shadowAliceHeader → ℕ := fun z =>
    ((binEncoding z).length + z.1) + (binEncoding z).length
  have hFirstBin : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : shadowAliceHeader => z.1)
      binEncoding Turing.MultiTapeTM.encNat
      (fun z => (binEncoding z).length) (fun z => (binEncoding z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fst Turing.MultiTapeTM.encNat tailEncoding
  have hFirstUnary : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : shadowAliceHeader => z.1)
      binEncoding Turing.MultiTapeTM.encUnary
      (fun z => (binEncoding z).length + z.1)
      (fun z => (binEncoding z).length + z.1) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hFirstBin
  have hTail : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : shadowAliceHeader => z.2)
      binEncoding tailEncoding
      (fun z => (binEncoding z).length) (fun z => (binEncoding z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.snd Turing.MultiTapeTM.encNat tailEncoding
  have hConvert : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : shadowAliceHeader => z)
      binEncoding encShadowAliceHeader convCost convCost := by
    have hPair := hFirstUnary.prod hTail
    exact hPair.of_enc_eq fun z => by cases z with | mk a b => rfl
  have hParseBin : Turing.MultiTapeTM.ComputableInOWithOutput parseBin Turing.MultiTapeTM.encBits
      encShadowAliceHeader TParse SParse := by
    simpa [TParse, SParse, binCost, convCost, Function.comp_def, Nat.add_assoc] using
      hConvert.comp hBinO
  have hParse : Turing.MultiTapeTM.ComputableInOWithOutput
      parseShadowAliceHeader
      Turing.MultiTapeTM.encBits encShadowAliceHeader
      TParse SParse := by
    apply hParseBin.of_enc_eq
    intro w
    apply congrArg encShadowAliceHeader
    rfl
  let qParse : Polynomial ℕ :=
    Polynomial.C (4 + 12 * cBin) * (Polynomial.X + 1) ^ (dBin + 1)
  refine ⟨qParse, TParse, SParse, hParse, ?_⟩
  intro m C_N d n r
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let x := rescale m n + C_N + w.length
  let z := parseBin w
  have hFirst : z.1 = rescale m n := by
    simp [w, z, parseBin, mValue, nValue, mBits, nBits, d₁, d₂, d₃, d₄, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append,
      Turing.MultiTapeTM.ofBits_bits]
  have hBinCost : binCost w = (w.length + 1) ^ dBin := by
    simp [binCost]
  have hOut : (binEncoding (parseBin w)).length ≤
      cBin * ((w.length + 1) ^ dBin + 1) := by
    simpa [hBinCost, binCost] using hBinLen w
  have hConvCost : convCost z ≤ z.1 + 2 * (cBin * ((w.length + 1) ^ dBin + 1)) := by
    dsimp [convCost]
    have hOutZ : (binEncoding z).length ≤ cBin * ((w.length + 1) ^ dBin + 1) := by
      simpa [z] using hOut
    nlinarith
  have hXlen : w.length ≤ x := by dsimp [x]; omega
  have hXscale : rescale m n ≤ x := by dsimp [x]; omega
  have hPow : (w.length + 1) ^ dBin ≤ (x + 1) ^ (dBin + 1) := by
    calc
      (w.length + 1) ^ dBin ≤ (x + 1) ^ dBin :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hXlen) dBin
      _ ≤ (x + 1) ^ (dBin + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
  have hXpow : x ≤ (x + 1) ^ (dBin + 1) := by
    calc
      x ≤ x + 1 := Nat.le_succ x
      _ = (x + 1) ^ 1 := by simp
      _ ≤ (x + 1) ^ (dBin + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
  have hPowPos : 1 ≤ (x + 1) ^ (dBin + 1) :=
    Nat.one_le_pow _ _ (by omega)
  have hPowPlus : (w.length + 1) ^ dBin + 1 ≤
      2 * (x + 1) ^ (dBin + 1) := by omega
  have hBound : TParse w + SParse w ≤
      (4 + 12 * cBin) * (x + 1) ^ (dBin + 1) := by
    dsimp [TParse, SParse]
    calc
      _ ≤ 2 * ((w.length + 1) ^ dBin) + 2 * x +
          4 * (cBin * ((w.length + 1) ^ dBin + 1)) := by
        rw [hBinCost]
        rw [← hFirst] at hXscale
        nlinarith [hConvCost]
      _ ≤ (4 + 12 * cBin) * (x + 1) ^ (dBin + 1) := by
        have hCPowPlus := Nat.mul_le_mul_left cBin hPowPlus
        nlinarith [hPow, hXpow, hPowPlus, hCPowPlus]
  have hEval : qParse.eval x =
      (4 + 12 * cBin) * (x + 1) ^ (dBin + 1) := by
    simp [qParse, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc
    TParse w + SParse w ≤ (4 + 12 * cBin) * (x + 1) ^ (dBin + 1) := hBound
    _ = qParse.eval x := hEval.symm
    _ = qParse.eval (rescale m n + C_N + w.length) := by rfl

/-- The parsed parameter and hash suffix determine the capped hash index, padded block, and initial
inner-party state in polynomial time. -/
private theorem initial_postprocess_computableInPolyTime
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (postprocessShadowAliceHeader P)
      encShadowAliceHeader encShadowState := by
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader => z.1)
      encShadowAliceHeader Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader => z.2.1)
      encShadowAliceHeader Cslib.Encoding.encNat := by
    fun_prop
  have hAlphaBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader => z.2.2.1)
      encShadowAliceHeader Turing.MultiTapeTM.encBits := by
    fun_prop
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader => z.2.2.2)
      encShadowAliceHeader Turing.MultiTapeTM.encBits := by
    fun_prop
  have hsA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader => P.coinsA z.1)
      encShadowAliceHeader Turing.MultiTapeTM.encUnary :=
    hP.2.1.comp hκ
  have hAlpha : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        Turing.MultiTapeTM.ofBits z.2.2.1)
      encShadowAliceHeader Cslib.Encoding.encNat := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
      Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self).comp hAlphaBits
  have hCap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        min (Turing.MultiTapeTM.ofBits z.2.2.1) (P.coinsA z.1))
      encShadowAliceHeader Turing.MultiTapeTM.encUnary := by
    simpa [Nat.min_comm] using
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hsA hAlpha)
  have hsASq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader => (P.coinsA z.1) ^ 2)
      encShadowAliceHeader Turing.MultiTapeTM.encUnary := by
    have hmul := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hsA.prod hsA)
    convert hmul using 1
    funext z
    simp [pow_two]
  have hsA2Add : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        (P.coinsA z.1) ^ 2 + P.coinsA z.1)
      encShadowAliceHeader Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp (hsASq.prod hsA)
  have hh : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        z.2.2.2.take ((P.coinsA z.1) ^ 2))
      encShadowAliceHeader Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hRest hsASq
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        z.2.2.2.drop ((P.coinsA z.1) ^ 2))
      encShadowAliceHeader Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hsASq
  have ha : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        (z.2.2.2.drop ((P.coinsA z.1) ^ 2)).take (P.coinsA z.1))
      encShadowAliceHeader Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hTail hsA
  have hmasks : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        z.2.2.2.drop ((P.coinsA z.1) ^ 2 + P.coinsA z.1))
      encShadowAliceHeader Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hsA2Add
  have hHash : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        Cslib.BitString.LinearHash.wordHash
          (min (Turing.MultiTapeTM.ofBits z.2.2.1) (P.coinsA z.1))
          (z.2.2.2.take ((P.coinsA z.1) ^ 2))
          ((z.2.2.2.drop ((P.coinsA z.1) ^ 2)).take (P.coinsA z.1)))
      encShadowAliceHeader Turing.MultiTapeTM.encBits := by
    exact Cslib.BitString.LinearHash.computableInPolyTime_wordHash hCap hh ha
  have hPadded : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        wpad (P.coinsA z.1)
          (Cslib.BitString.LinearHash.wordHash
            (min (Turing.MultiTapeTM.ofBits z.2.2.1) (P.coinsA z.1))
            (z.2.2.2.take ((P.coinsA z.1) ^ 2))
            ((z.2.2.2.drop ((P.coinsA z.1) ^ 2)).take (P.coinsA z.1))))
      encShadowAliceHeader Turing.MultiTapeTM.encBits :=
    Cslib.Kolmogorov.computableInPolyTime_wpad.comp (hsA.prod hHash)
  have hBlock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : shadowAliceHeader =>
        z.2.2.2.take ((P.coinsA z.1) ^ 2) ++
          wpad (P.coinsA z.1)
            (Cslib.BitString.LinearHash.wordHash
              (min (Turing.MultiTapeTM.ofBits z.2.2.1) (P.coinsA z.1))
              (z.2.2.2.take ((P.coinsA z.1) ^ 2))
              ((z.2.2.2.drop ((P.coinsA z.1) ^ 2)).take (P.coinsA z.1))) ++
          z.2.2.2.drop ((P.coinsA z.1) ^ 2 + P.coinsA z.1))
      encShadowAliceHeader Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hh hPadded) hmasks
  unfold postprocessShadowAliceHeader
  simp only [Turing.MultiTapeTM.Universal.init]
  fun_prop

/-- For `computableInO_shadowAlice`: parse the framed initial input,
construct Alice's padded block, and initialize the inner party within a polynomial in the
rescaled parameter, threshold constant, and input length. -/
theorem computableInO_shadowAlice_initial
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qInit : Polynomial ℕ),
      ∃ TI SI, Turing.MultiTapeTM.ComputableInOWithOutput (shadowAliceInit P D_P C_P)
        Turing.MultiTapeTM.encBits encShadowState TI SI ∧
        ∀ (m C_N d n : ℕ) (r : List Bool),
          TI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) +
              SI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) ≤
            qInit.eval (rescale m n + C_N +
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length) := by
  obtain ⟨qParse, TParse, SParse, hParse, hParseBound⟩ :=
    initial_parseHeader_computableInO
  have hPostPT := initial_postprocess_computableInPolyTime hP
  obtain ⟨dPost, ePost, hPostDeg⟩ := hPostPT.exists_degree
  have hPostO := hPostDeg.inO
  have hComposed := hPostO.comp hParse
  obtain ⟨cParse, hParseLength⟩ := hParse.length_le
  let qInit : Polynomial ℕ :=
    qParse + Polynomial.C 2 * (Polynomial.C cParse * (qParse + 1) + 1) ^ dPost
  let TI : List Bool → ℕ := fun w =>
    TParse w + ((encShadowAliceHeader
      (parseShadowAliceHeader w)).length + 1) ^ dPost
  let SI : List Bool → ℕ := fun w =>
    SParse w + ((encShadowAliceHeader
      (parseShadowAliceHeader w)).length + 1) ^ dPost
  have hSame (w : List Bool) :
      postprocessShadowAliceHeader P
          (parseShadowAliceHeader w) =
        shadowAliceInit P D_P C_P w := by
    simp [postprocessShadowAliceHeader,
      parseShadowAliceHeader, shadowAliceInit.eq_1,
      Cslib.Kolmogorov.PartyDesc.toPartyStep]
  have hInit : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceInit P D_P C_P) Turing.MultiTapeTM.encBits encShadowState TI SI := by
    have hRecode := hComposed.of_enc_eq (fun w =>
      (congrArg encShadowState (hSame w)).symm)
    simpa [TI, SI, Function.comp_def] using hRecode
  refine ⟨qInit, TI, SI, hInit, ?_⟩
  intro m C_N d n r
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let x := rescale m n + C_N + w.length
  have hBound : TParse w + SParse w ≤ qParse.eval x := by
    simpa [w, x] using hParseBound m C_N d n r
  have hSpace : SParse w ≤ qParse.eval x := by omega
  have hLength : (encShadowAliceHeader
        (parseShadowAliceHeader w)).length + 1 ≤
      cParse * (qParse.eval x + 1) + 1 := by
    calc
      _ ≤ cParse * (SParse w + 1) + 1 := Nat.add_le_add_right (hParseLength w) 1
      _ ≤ cParse * (qParse.eval x + 1) + 1 := by
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left cParse (Nat.add_le_add_right hSpace 1)) 1
  have hPow := Nat.pow_le_pow_left hLength dPost
  have hEval : qInit.eval x =
      qParse.eval x + 2 * (cParse * (qParse.eval x + 1) + 1) ^ dPost := by
    simp [qInit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one]
  calc
    TI w + SI w =
        TParse w + SParse w +
          ((encShadowAliceHeader
            (parseShadowAliceHeader w)).length + 1) ^ dPost +
          ((encShadowAliceHeader
            (parseShadowAliceHeader w)).length + 1) ^ dPost := by
      simp [TI, SI]
      omega
    _ ≤ qParse.eval x + 2 * (cParse * (qParse.eval x + 1) + 1) ^ dPost := by
      nlinarith [hBound, hPow]
    _ = qInit.eval x := hEval.symm

/-- Core shadow Alice activation, leaving its potentially long final zero padding for a
postprocessing step. -/
private def shadowAliceActCore
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    ShadowState × (PartyAct × Bool) :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let _d := dd.1.foldr Nat.bit 0
  let rest := dα.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let a := (rest.drop (sA ^ 2)).take sA
  let masksFlat := rest.drop (sA ^ 2 + sA)
  let T := κ ^ D_P + C_P
  let PA := P.alice.toPartyStep ((sdNat κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
  let finish : List Bool → PartyAct := fun k =>
    .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL masksFlat))
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  if s₂.phase = 0 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send (s₂.ownBlock.getD s₂.ctr false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let evIn := if counted then ev else none
    if ctr < msgL ∧ ctr % 2 = 0 then
      let r := PA.step s₂.innerPs evIn
      match r.2 with
      | .send b => ({ s₂ with ctr := ctr + 1, innerPs := r.1 }, (.send b, false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := r.1 }, (finish k, true))
      | .stuck => ({ s₂ with ctr := ctr, innerPs := r.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 0 then
      let k := (PA.replay s₂.innerPs (evIn :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, (finish k, true))
    else
      let k := (PA.replay s₂.innerPs (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? |>.getD []
      ({ s₂ with ctr := ctr }, (finish k, true))
  else
    (s₂, (finish (s₂.innerOut.getD []), true))

/-- Apply the deferred zero padding to an activation core. The Boolean records whether the core
reached one of the key-output branches; the inner-party `stuck` fallback deliberately does not
receive this padding. -/
def shadowAliceActPad
    (inp : (List Bool × (ShadowState × Option Bool)) ×
      (ShadowState × (PartyAct × Bool))) : ShadowState × PartyAct :=
  let w := inp.1.1
  let s := inp.1.2.1
  let C_N := (decodeSelfDelimiting (decodeSelfDelimiting w).2).1.foldr Nat.bit 0
  let d := (decodeSelfDelimiting
    (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).1.foldr Nat.bit 0
  let ell := (C_N + 3) * s.nBin.size
  let (s', result) := inp.2
  let (act, addPadding) := result
  if addPadding then
    match act with
    | .halt bits => (s', .halt (bits ++ List.replicate (s.nBin - ell + d) false))
    | _ => (s', act)
  else (s', act)

/-- The padding-free activation core in which the final key output `finish k` is left as the raw
inner key `halt k` (still marked by the Boolean); the Goldreich-Levin bits are added afterwards by
`shadowAliceActGlue`. -/
private def shadowAliceActRaw
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    ShadowState × (PartyAct × Bool) :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let rest := dα.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let a := (rest.drop (sA ^ 2)).take sA
  let T := κ ^ D_P + C_P
  let PA := P.alice.toPartyStep ((sdNat κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
  let finish : List Bool → PartyAct := fun k => .halt k
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  if s₂.phase = 0 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send (s₂.ownBlock.getD s₂.ctr false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let evIn := if counted then ev else none
    if ctr < msgL ∧ ctr % 2 = 0 then
      let r := PA.step s₂.innerPs evIn
      match r.2 with
      | .send b => ({ s₂ with ctr := ctr + 1, innerPs := r.1 }, (.send b, false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := r.1 }, (finish k, true))
      | .stuck => ({ s₂ with ctr := ctr, innerPs := r.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 0 then
      let k := (PA.replay s₂.innerPs (evIn :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, (finish k, true))
    else
      let k := (PA.replay s₂.innerPs (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? |>.getD []
      ({ s₂ with ctr := ctr }, (finish k, true))
  else
    (s₂, (finish (s₂.innerOut.getD []), true))

/-- The deferred Goldreich-Levin output of the activation core: on a marked `halt k` it replaces
the raw key `k` by `glBits k (listRows ℓ keyL masksFlat)`; everything else is unchanged. -/
def shadowAliceActGlue
    (P : Cslib.Crypto.MachineProtocol)
    (inp : List Bool × (ShadowState × Option Bool))
    (y : ShadowState × (PartyAct × Bool)) : ShadowState × (PartyAct × Bool) :=
  let w := inp.1
  let s := inp.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let rest := dα.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let masksFlat := rest.drop (sA ^ 2 + sA)
  match y.2.1, y.2.2 with
  | .halt k, true =>
      (y.1, (.halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL masksFlat)), true))
  | _, _ => y

private abbrev ShadowAliceRawData :=
  (List Bool × (ShadowState × Option Bool)) ×
    ((PartyState × PartyAct) × ((PartyState × PartyAct) ×
      (List PartyAct × List PartyAct)))

private abbrev encShadowAliceRawData :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
    (Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList encPartyAct)
          (Turing.MultiTapeTM.encList encPartyAct))))

private def shadowAliceRawPrepare
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    ShadowAliceRawData :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let rest := dα.2
  let κ := s.κ
  let sA := P.coinsA κ
  let a := (rest.drop (sA ^ 2)).take sA
  let T := κ ^ D_P + C_P
  let PA := P.alice.toPartyStep ((sdNat κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
  (inp, (PA.step s.innerPs ev,
    (PA.step s.innerPs none,
      (PA.replay s.innerPs (ev :: List.replicate T none),
        PA.replay s.innerPs (List.replicate (T + 1) none)))))

private def shadowAliceRawAssemble
    (P : Cslib.Crypto.MachineProtocol) (_D_P _C_P : ℕ)
    (z : ShadowAliceRawData) :
    ShadowState × (PartyAct × Bool) :=
  let inp := z.1
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let stepEv := z.2.1
  let stepNone := z.2.2.1
  let replayEv := z.2.2.2.1
  let replayNone := z.2.2.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let _dd := decodeSelfDelimiting dc.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  let finish : List Bool → PartyAct × Bool := fun k => (.halt k, true)
  if s₂.phase = 0 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send (s₂.ownBlock.getD s₂.ctr false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 0 then
      match stepResult.2 with
      | .send b => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b, false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 0 then
      let k := (replayResult.findSome? PartyAct.haltOut?).getD []
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (replayNone.findSome? PartyAct.haltOut?).getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

private abbrev
  ShadowAliceInnerPar :=
  PartyDesc × (ℕ × (List ℕ × (PartyState × Option Bool)))

private abbrev
  encShadowAliceInnerPar :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd ePartyState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))

private abbrev
  ShadowAliceInnerActPair :=
  (PartyState × PartyAct) × (PartyState × PartyAct)

private abbrev
  ShadowAliceInnerReplayPair :=
  List PartyAct × List PartyAct

private abbrev
  ShadowAliceInnerRunData :=
  (PartyState × PartyAct) ×
    ((PartyState × PartyAct) × (List PartyAct × List PartyAct))

private abbrev
  encShadowAliceInnerRunData :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
    (Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct)))

private def shadowAliceInnerParameters
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) :
    ShadowAliceInnerPar :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let rest := dα.2
  let κ := s.κ
  let sA := P.coinsA κ
  let a := (rest.drop (sA ^ 2)).take sA
  let T := κ ^ D_P + C_P
  (P.alice, (T, ((sdNat κ ++ a).map Turing.MultiTapeTM.Universal.eBit,
    (s.innerPs, ev))))

private def shadowAliceInnerActivations
    (p : ShadowAliceInnerPar) :
    ShadowAliceInnerActPair :=
  let PA := p.1.toPartyStep p.2.2.1 p.2.1
  (PA.step p.2.2.2.1 p.2.2.2.2,
    PA.step p.2.2.2.1 none)

private def shadowAliceInnerReplays
    (p : ShadowAliceInnerPar) :
    ShadowAliceInnerReplayPair :=
  let PA := p.1.toPartyStep p.2.2.1 p.2.1
  (PA.replay p.2.2.2.1 (p.2.2.2.2 :: List.replicate p.2.1 none),
    PA.replay p.2.2.2.1 (List.replicate (p.2.1 + 1) none))

private def shadowAliceInnerRuns
    (p : ShadowAliceInnerPar) :
    ShadowAliceInnerRunData := by
  let a := shadowAliceInnerActivations p
  let r := shadowAliceInnerReplays p
  exact (a.1, (a.2, r))

private abbrev
  ShadowAliceReplayInput :=
  PartyDesc × (ℕ × (List ℕ × (PartyState × List (Option Bool))))

/-- The parameters supplied to the replay fold: party description, security parameter, coins, and
initial party state. -/
abbrev
  ShadowAliceReplayPar :=
  PartyDesc × (ℕ × (List ℕ × PartyState))

/-- The replay accumulator consists of the current party state and the actions observed so far. -/
abbrev
  ShadowAliceReplayAcc :=
  PartyState × List PartyAct

private abbrev
  encShadowAliceReplayInput :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd ePartyState
          (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))))

private abbrev
  encShadowAliceReplayPar :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        ePartyState))

private abbrev
  encShadowAliceReplayAcc :=
  Turing.MultiTapeTM.encProd ePartyState (Turing.MultiTapeTM.encList encPartyAct)

private def shadowAliceReplayParameter
    (inp : ShadowAliceReplayInput) :
    ShadowAliceReplayPar :=
  (inp.1, (inp.2.1, (inp.2.2.1, inp.2.2.2.1)))

private def shadowAliceReplayEvents
    (inp : ShadowAliceReplayInput) :
    List (Option Bool) :=
  inp.2.2.2.2

private def shadowAliceReplayInitial
    (p : ShadowAliceReplayPar) :
    ShadowAliceReplayAcc :=
  (p.2.2.2, [])

/-- One step of the replay fold: feed the event `ev` to the party and append its action to the
actions recorded so far. -/
def shadowAliceReplayStep
    (p : ShadowAliceReplayPar)
    (acc : ShadowAliceReplayAcc)
    (ev : Option Bool) :
    ShadowAliceReplayAcc :=
  let (s', a) := (PartyDesc.toPartyStep p.1 p.2.2.1 p.2.1).step acc.1 ev
  (s', acc.2 ++ [a])

/-- For
`shadowAliceInnerReplays_computableInPolyTime`:
the accumulator fold records exactly the actions of `PartyStep.replay`. -/
private theorem foldl_replayStep_snd_eq
    (P : PartyStep PartyState) (s : PartyState) (acts : List PartyAct)
    (evs : List (Option Bool)) :
    (evs.foldl (fun (acc : PartyState × List PartyAct) ev =>
      let (s', a) := P.step acc.1 ev
      (s', acc.2 ++ [a])) (s, acts)).2 = acts ++ P.replay s evs := by
  induction evs generalizing s acts with
  | nil => simp [PartyStep.replay]
  | cons ev evs ih =>
      simp [List.foldl_cons, PartyStep.replay, ih, List.append_assoc]

private def shadowAliceReplayPrefixAcc
    (inp : ShadowAliceReplayInput)
    (consumed : List (Option Bool)) :
    ShadowAliceReplayAcc :=
  consumed.foldl (shadowAliceReplayStep (shadowAliceReplayParameter inp))
    (shadowAliceReplayInitial (shadowAliceReplayParameter inp))

private def shadowAliceReplayPrefixInv
    (inp : ShadowAliceReplayInput)
    (consumed : List (Option Bool))
    (acc : ShadowAliceReplayAcc) : Prop :=
  let p := shadowAliceReplayParameter inp
  let s₀ := (shadowAliceReplayInitial p).1
  acc.1.used ≤ max s₀.used p.2.1 ∧
  (ePartyState acc.1).length ≤ (ePartyState s₀).length +
    acc.1.used * partyGrowth p.1 + 32 * consumed.length ∧
  acc.1.out.length ≤ s₀.out.length + acc.1.used ∧
  acc.2.length = consumed.length ∧
  ∀ a ∈ acc.2, (encPartyAct a).length ≤ s₀.out.length + acc.1.used + 3

/-- One activation preserves the replay-fold invariant and appends one bounded action. -/
private lemma replayPrefixInv_snoc
    (inp : ShadowAliceReplayInput) (consumed : List (Option Bool))
    (acc : ShadowAliceReplayAcc) (ev : Option Bool)
    (hinv : shadowAliceReplayPrefixInv inp consumed acc) :
    shadowAliceReplayPrefixInv inp (consumed ++ [ev])
      (shadowAliceReplayStep (shadowAliceReplayParameter inp) acc ev) := by
  let p := shadowAliceReplayParameter inp
  let s := acc.1
  let acts := acc.2
  let s₀ := (shadowAliceReplayInitial p).1
  have hinv' : s.used ≤ max s₀.used p.2.1 ∧
      (ePartyState s).length ≤ (ePartyState s₀).length +
          s.used * partyGrowth p.1 + 32 * consumed.length ∧
      s.out.length ≤ s₀.out.length + s.used ∧ acts.length = consumed.length ∧
      ∀ a ∈ acts, (encPartyAct a).length ≤ s₀.out.length + s.used + 3 := by
    simpa [shadowAliceReplayPrefixInv, p, s, acts, s₀] using hinv
  rcases hinv' with ⟨hused, hsize, hout, hactsLen, hacts⟩
  let resumed : PartyState :=
    { s with cfg := { s.cfg with state := some (resumeState ev) } }
  let s' : PartyState := partyRun p.1 p.2.2.1 (p.2.1 - s.used) resumed
  let a : PartyAct := match s'.cfg.state with
    | none => .halt (s'.out.map (· != 0))
    | some 1 => .send false
    | some 2 => .send true
    | some _ => .stuck
  have hrunUsed := used_partyRun_le p.1 p.2.2.1 (p.2.1 - s.used) resumed
  have husedMono : s.used ≤ s'.used := by
    simpa [s', resumed] using hrunUsed.1
  have hused' : s'.used ≤ max s₀.used p.2.1 := by
    have h : s'.used ≤ s.used + (p.2.1 - s.used) := by
      simpa [s', resumed] using hrunUsed.2
    omega
  have hrunOut := length_out_partyRun_le p.1 p.2.2.1 (p.2.1 - s.used) resumed
  have hout' : s'.out.length ≤ s₀.out.length + s'.used := by
    have hrun : s'.out.length ≤ s.out.length + (s'.used - s.used) := by
      simpa [s', resumed] using hrunOut
    omega
  have hresumeSize : (ePartyState resumed).length ≤ (ePartyState s).length + 24 := by
    have hr : (encOption encUnary (some (resumeState ev))).length ≤ 6 := by
      simp only [encOption_some, encUnary_apply, List.length_cons, List.length_replicate]
      have hv : resumeState ev ≤ 5 := by
        cases ev with
        | none => simp [resumeState]
        | some b => cases b <;> simp [resumeState]
      omega
    cases hacc : acc.1 with
    | mk cfg out used =>
      cases hcfg : cfg with
      | mk state inputPos workTapes =>
        simp only [s, hacc, hcfg, resumed, ePartyState_apply, ePartyStateFields,
          Turing.MultiTapeTM.Universal.eCfg_apply,
          Turing.MultiTapeTM.Universal.eCfgFields,
          Turing.MultiTapeTM.Universal.eSym, length_encProd, encOption_some,
          encUnary_apply, List.length_cons, List.length_replicate] at hr ⊢
        omega
  have hrunSize := length_ePartyState_partyRun_le p.1 p.2.2.1
    (p.2.1 - s.used) resumed
  have hsize' : (ePartyState s').length ≤
      (ePartyState s₀).length +
        s'.used * partyGrowth p.1 + 32 * (consumed ++ [ev]).length := by
    have hrun : (ePartyState s').length ≤
        (ePartyState resumed).length + (s'.used - s.used) * partyGrowth p.1 := by
      simpa [s', resumed] using hrunSize
    have hmul : s.used * partyGrowth p.1 +
        (s'.used - s.used) * partyGrowth p.1 = s'.used * partyGrowth p.1 := by
      rw [← Nat.add_mul]
      congr 1
      omega
    calc
      (ePartyState s').length ≤ (ePartyState resumed).length +
          (s'.used - s.used) * partyGrowth p.1 := hrun
      _ ≤ (ePartyState s).length + 24 +
          (s'.used - s.used) * partyGrowth p.1 := by
        exact Nat.add_le_add_right hresumeSize _
      _ ≤ (ePartyState s₀).length +
          s'.used * partyGrowth p.1 + 32 * (consumed ++ [ev]).length := by
        rw [List.length_append, List.length_singleton]
        omega
  have hnewAct : (encPartyAct a).length ≤ s₀.out.length + s'.used + 3 := by
    dsimp [a]
    cases hstate : s'.cfg.state with
    | none =>
      simp [encPartyAct, encPartyActFun, List.length_map]
      omega
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [encPartyAct, encPartyActFun]
      · by_cases hq2 : q = 2
        · subst q
          simp [encPartyAct, encPartyActFun]
        · simp [encPartyAct, encPartyActFun]
  have hresult : shadowAliceReplayPrefixInv inp (consumed ++ [ev]) (s', acts ++ [a]) := by
    simp only [shadowAliceReplayPrefixInv]
    refine ⟨hused', hsize', hout', ?_, ?_⟩
    · simp [hactsLen]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hacts b hb).trans (Nat.add_le_add_right (Nat.add_le_add_left husedMono _) 3)
      · simp only [List.mem_singleton] at hb
        subst b
        exact hnewAct
  have hrstep : shadowAliceReplayStep p acc ev = (s', acts ++ [a]) := by
    cases hstate : s'.cfg.state with
    | none =>
      simp [shadowAliceReplayStep,
        p, s, acts, a, s', resumed, PartyDesc.toPartyStep, hstate]
    | some q =>
      by_cases hq1 : q = 1
      · subst q
        simp [shadowAliceReplayStep,
          p, s, acts, a, s', resumed, PartyDesc.toPartyStep, hstate]
      · by_cases hq2 : q = 2
        · subst q
          simp [shadowAliceReplayStep,
            p, s, acts, a, s', resumed, PartyDesc.toPartyStep, hstate]
        · simp [shadowAliceReplayStep,
            p, s, acts, a, s', resumed, PartyDesc.toPartyStep, hstate]
  rw [show shadowAliceReplayStep (shadowAliceReplayParameter inp) acc ev =
    (s', acts ++ [a]) by simpa [p] using hrstep]
  exact hresult

/-- For
`shadowAliceInnerReplays_computableInPolyTime`:
every prefix fold satisfies the used-counter, state-size, output-size, and action-size
invariant. -/
private theorem replayPrefixInv_prefixAcc :
    ∀ inp consumed, consumed <+: shadowAliceReplayEvents inp →
      shadowAliceReplayPrefixInv inp consumed (shadowAliceReplayPrefixAcc inp consumed) := by
  intro inp consumed
  induction consumed using List.reverseRecOn generalizing inp with
  | nil =>
      intro hprefix
      simp [shadowAliceReplayPrefixInv, shadowAliceReplayPrefixAcc,
        shadowAliceReplayInitial, shadowAliceReplayParameter]
  | append_singleton consumed ev ih =>
      intro hprefix
      have hshort : consumed <+: shadowAliceReplayEvents inp :=
        (List.prefix_append _ _).trans hprefix
      have hinv := ih inp hshort
      have hfold : shadowAliceReplayPrefixAcc inp (consumed ++ [ev]) =
          shadowAliceReplayStep (shadowAliceReplayParameter inp)
            (shadowAliceReplayPrefixAcc inp consumed) ev := by
        simp [shadowAliceReplayPrefixAcc, List.foldl_append]
      rw [hfold]
      exact replayPrefixInv_snoc inp consumed _ ev hinv

/-- For
`shadowAliceInnerReplays_computableInPolyTime`:
the prefix invariant bounds the encoded state and action accumulator by a fixed polynomial in the
encoded replay input size. -/
private theorem replayPrefixAcc_length_le
    (inp : ShadowAliceReplayInput) (consumed : List (Option Bool))
    (hprefix : consumed <+: shadowAliceReplayEvents inp)
    (hinv : shadowAliceReplayPrefixInv inp consumed (shadowAliceReplayPrefixAcc inp consumed)) :
    (encShadowAliceReplayAcc (shadowAliceReplayPrefixAcc inp consumed)).length ≤
      2 * ((encShadowAliceReplayInput inp).length +
        (encShadowAliceReplayInput inp).length *
          (16 * ((encShadowAliceReplayInput inp).length + 4) ^ 2) +
        32 * (encShadowAliceReplayInput inp).length) + 1 +
      (encShadowAliceReplayInput inp).length *
        (2 * (2 * (encShadowAliceReplayInput inp).length + 3) + 1) := by
  let n := (encShadowAliceReplayInput inp).length
  let p := shadowAliceReplayParameter inp
  let acc := shadowAliceReplayPrefixAcc inp consumed
  have hn : n = 2 * (Turing.MultiTapeTM.Universal.eDesc inp.1).length + 1 +
      (2 * inp.2.1 + 1 +
        (2 * (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary inp.2.2.1).length + 1 +
          (2 * (ePartyState inp.2.2.2.1).length + 1 +
            (Turing.MultiTapeTM.encList
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
              inp.2.2.2.2).length))) := by
    simp only [n, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  have hdesc : Turing.MultiTapeTM.Universal.descLen p.1 ≤ n := by
    change (Turing.MultiTapeTM.Universal.eDesc inp.1).length ≤ n
    omega
  have hbudget : p.2.1 ≤ n := by
    change inp.2.1 ≤ n
    omega
  have hevents : consumed.length ≤ n := by
    have h₁ := hprefix.length_le
    have h₂ := Turing.MultiTapeTM.length_le_length_encList
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
      inp.2.2.2.2
    change consumed.length ≤ inp.2.2.2.2.length at h₁
    omega
  have hps :
      (shadowAliceReplayInitial p).1.used ≤
          (ePartyState (shadowAliceReplayInitial p).1).length ∧
        (shadowAliceReplayInitial p).1.out.length ≤
          (ePartyState (shadowAliceReplayInitial p).1).length := by
    have h₁ := Turing.MultiTapeTM.length_le_length_encList Turing.MultiTapeTM.encUnary
      (shadowAliceReplayInitial p).1.out
    simp only [ePartyState_apply, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
    omega
  have hps' : (ePartyState (shadowAliceReplayInitial p).1).length ≤ n := by
    change (ePartyState inp.2.2.2.1).length ≤ n
    omega
  have hused : acc.1.used ≤ n := by
    have h := hinv.1
    change acc.1.used ≤ max (shadowAliceReplayInitial p).1.used p.2.1 at h
    omega
  have hgrowth : partyGrowth p.1 ≤ 16 * (n + 4) ^ 2 := by
    dsimp [partyGrowth]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
  have hterm : acc.1.used * partyGrowth p.1 ≤ n * (16 * (n + 4) ^ 2) := by
    calc
      acc.1.used * partyGrowth p.1 ≤ n * partyGrowth p.1 :=
        Nat.mul_le_mul_right _ hused
      _ ≤ n * (16 * (n + 4) ^ 2) := Nat.mul_le_mul_left _ hgrowth
  have hlenState : (ePartyState acc.1).length ≤
      n + n * (16 * (n + 4) ^ 2) + 32 * n := by
    have hInvState := hinv.2.1
    change (ePartyState acc.1).length ≤
      (ePartyState (shadowAliceReplayInitial p).1).length +
        acc.1.used * partyGrowth p.1 + 32 * consumed.length at hInvState
    have hcons' : 32 * consumed.length ≤ 32 * n := Nat.mul_le_mul_left 32 hevents
    omega
  have hlenActions : acc.2.length ≤ n := by
    have this := hinv.2.2.2.1
    change acc.2.length = consumed.length at this
    omega
  have hencActions :
      (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
        n * (2 * (2 * n + 3) + 1) := by
    apply (Turing.MultiTapeTM.length_encList_le encPartyAct acc.2
      (b := 2 * n + 3) ?_).trans
    · exact Nat.mul_le_mul_right _ hlenActions
    · intro a ha
      have h := hinv.2.2.2.2 a ha
      change (encPartyAct a).length ≤
        (shadowAliceReplayInitial p).1.out.length + acc.1.used + 3 at h
      omega
  have hfinal :
      2 * (ePartyState acc.1).length + 1 +
        (Turing.MultiTapeTM.encList encPartyAct acc.2).length ≤
      2 * (n + n * (16 * (n + 4) ^ 2) + 32 * n) + 1 +
        n * (2 * (2 * n + 3) + 1) := by
    omega
  simpa [n, encShadowAliceReplayAcc, Turing.MultiTapeTM.length_encProd] using hfinal

/-- For
`shadowAliceInnerReplays_computableInPolyTime`:
the replay `(d, t, x, ps, evs) ↦ (d.toPartyStep x t).replay ps evs` from an arbitrary party
state is computable in polynomial time. -/
private theorem replay_fromState_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput =>
        (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1).replay inp.2.2.2.1 inp.2.2.2.2)
      encShadowAliceReplayInput (Turing.MultiTapeTM.encList encPartyAct) := by
  let encInput := encShadowAliceReplayInput
  let encPar := encShadowAliceReplayPar
  let encAcc := encShadowAliceReplayAcc
  let encEvent := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool
  let encEvents := Turing.MultiTapeTM.encList encEvent
  let encListNat := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let parameter := shadowAliceReplayParameter
  let events := shadowAliceReplayEvents
  let initial := shadowAliceReplayInitial
  let rstep := shadowAliceReplayStep
  let prefixAcc := shadowAliceReplayPrefixAcc
  let prefixInv := shadowAliceReplayPrefixInv
  have hdesc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.1) encInput Turing.MultiTapeTM.Universal.eDesc := by
    dsimp [encInput, encShadowAliceReplayInput]
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.2) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat
          (Turing.MultiTapeTM.encProd ePartyState encEvents))) := by
    dsimp [encInput, encShadowAliceReplayInput, encEvents, encEvent, encListNat]
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hbudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.2.1) encInput Turing.MultiTapeTM.encUnary := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat
          (Turing.MultiTapeTM.encProd ePartyState encEvents))).comp hrest
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.2.2) encInput
      (Turing.MultiTapeTM.encProd encListNat
        (Turing.MultiTapeTM.encProd ePartyState encEvents)) := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd encListNat
          (Turing.MultiTapeTM.encProd ePartyState encEvents))).comp hrest
  have hinput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.2.2.1) encInput encListNat := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encListNat
        (Turing.MultiTapeTM.encProd ePartyState encEvents)).comp htail
  have htail2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.2.2.2) encInput
      (Turing.MultiTapeTM.encProd ePartyState encEvents) := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encListNat
        (Turing.MultiTapeTM.encProd ePartyState encEvents)).comp htail
  have hstate0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ShadowAliceReplayInput => inp.2.2.2.1) encInput ePartyState := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst ePartyState encEvents).comp htail2
  have hevents : Turing.MultiTapeTM.ComputableInPolyTime events encInput encEvents := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState encEvents).comp htail2
  have hparameter : Turing.MultiTapeTM.ComputableInPolyTime parameter encInput encPar := by
    dsimp [parameter, shadowAliceReplayParameter, encPar, encShadowAliceReplayPar]
    exact hdesc.prod (hbudget.prod (hinput.prod hstate0))
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => initial (parameter inp)) encInput encAcc := by
    dsimp [initial, parameter, shadowAliceReplayInitial, shadowAliceReplayParameter,
      encAcc, encShadowAliceReplayAcc]
    exact hstate0.prod (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List PartyAct))
  let encStepInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encPar encAcc) encEvent
  have htoStepInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) =>
        (z.1.1.1, (z.1.1.2.1, (z.1.1.2.2.1, (z.1.2.1, z.2)))))
      encStepInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd encListNat
            (Turing.MultiTapeTM.encProd ePartyState encEvent)))) := by
    dsimp [encStepInput, encPar, encAcc, encEvent, encListNat,
      encShadowAliceReplayPar, encShadowAliceReplayAcc]
    fun_prop
  have hstepBase := computableInPolyTime_toPartyStep_step_uniform.comp htoStepInput
  have hnewState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) =>
        ((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2.1 z.1.1.2.1).step z.1.2.1 z.2).1)
      encStepInput ePartyState := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst ePartyState encPartyAct).comp hstepBase
  have hnewAct : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) =>
        ((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2.1 z.1.1.2.1).step z.1.2.1 z.2).2)
      encStepInput encPartyAct := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState encPartyAct).comp hstepBase
  have holdActs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) => z.1.2.2)
      encStepInput (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encStepInput, encPar, encAcc, encEvent, encListNat,
      encShadowAliceReplayPar, encShadowAliceReplayAcc]
    fun_prop
  have hnewActList : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) =>
        [((PartyDesc.toPartyStep z.1.1.1 z.1.1.2.2.1 z.1.1.2.1).step z.1.2.1 z.2).2])
      encStepInput (Turing.MultiTapeTM.encList encPartyAct) := by
    have hempty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) =>
          ([] : List PartyAct))
        encStepInput (Turing.MultiTapeTM.encList encPartyAct) :=
      Turing.MultiTapeTM.ComputableInPolyTime.const []
    have hpair := hnewAct.prod hempty
    have hcons := (Turing.MultiTapeTM.ComputableInPolyTime.cons encPartyAct).comp hpair
    simpa [Function.comp_def] using hcons
  have happend := Turing.MultiTapeTM.ComputableInPolyTime.listAppend' holdActs hnewActList
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ((ShadowAliceReplayPar × ShadowAliceReplayAcc) × Option Bool) =>
        rstep z.1.1 z.1.2 z.2)
      encStepInput encAcc := by
    dsimp [rstep, shadowAliceReplayStep, encStepInput, encAcc, encShadowAliceReplayAcc]
    exact hnewState.prod happend
  let q : ℕ → ℕ := fun n =>
    2 * (n + n * (16 * (n + 4) ^ 2) + 32 * n) + 1 + n * (2 * (2 * n + 3) + 1)
  have hpoly : Turing.MultiTapeTM.PolyBounded
      (fun inp : ShadowAliceReplayInput => (encShadowAliceReplayInput inp).length)
      (fun inp => q ((encShadowAliceReplayInput inp).length)) := by
    apply Turing.MultiTapeTM.PolyBounded.of_polynomiallyBounded
    fun_prop
  have hprefixInv := replayPrefixInv_prefixAcc
  let invariant := fun inp consumed state =>
    state = prefixAcc inp consumed ∧ prefixInv inp consumed state
  have hbase : ∀ inp, invariant inp [] (initial (parameter inp)) := by
    intro inp
    constructor
    · simp [prefixAcc, initial, parameter, shadowAliceReplayPrefixAcc]
    · exact hprefixInv inp []
        (by simp [shadowAliceReplayEvents])
  have hpreserve : ∀ inp consumed state value,
      consumed ++ [value] <+: events inp → invariant inp consumed state →
        invariant inp (consumed ++ [value]) (rstep (parameter inp) state value) := by
    intro inp consumed state value hp hi
    have hacc : rstep (parameter inp) (prefixAcc inp consumed) value =
        prefixAcc inp (consumed ++ [value]) := by
      simp [prefixAcc, List.foldl_append, rstep, parameter,
        shadowAliceReplayPrefixAcc, shadowAliceReplayStep]
    refine ⟨?_, ?_⟩
    · rw [hi.1]
      exact hacc
    · rw [hi.1]
      rw [hacc]
      exact hprefixInv inp (consumed ++ [value]) hp
  have hbound : ∀ inp consumed state, consumed <+: events inp → invariant inp consumed state →
      (encAcc state).length ≤ q ((encInput inp).length) := by
    intro inp consumed state hp hi
    have hInv := hi.2
    rw [hi.1] at hInv
    rw [hi.1]
    simpa [q, encInput, encAcc] using replayPrefixAcc_length_le inp consumed hp hInv
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := parameter) (list := events) (init := fun inp => initial (parameter inp))
    (step := rstep) hparameter hevents hinit hstep invariant hbase hpreserve
    hpoly hbound
  have hfoldActs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => ((events inp).foldl (rstep (parameter inp)) (initial (parameter inp))).2)
      encInput (Turing.MultiTapeTM.encList encPartyAct) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd ePartyState
      (Turing.MultiTapeTM.encList encPartyAct)).comp hfold.1
  apply hfoldActs.of_enc_eq
  intro inp
  dsimp [encInput, encShadowAliceReplayInput, events, parameter, initial, rstep,
    shadowAliceReplayEvents, shadowAliceReplayParameter, shadowAliceReplayInitial,
    shadowAliceReplayStep]
  exact congrArg (Turing.MultiTapeTM.encList encPartyAct)
    (foldl_replayStep_snd_eq
      (PartyDesc.toPartyStep inp.1 inp.2.2.1 inp.2.1) inp.2.2.2.1 [] inp.2.2.2.2).symm

/-- For
`shadowAliceRawPrepare_computableInO`: compute
the two replay traces from an arbitrary supplied party state. The trace lengths are bounded by
the unary activation budget, and the replay fold's state-growth invariant bounds all encoded
prefixes. -/
private theorem shadowAliceInnerReplays_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      shadowAliceInnerReplays
      encShadowAliceInnerPar
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encList encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct)) := by
  let encEvent := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool
  let encEvents := Turing.MultiTapeTM.encList encEvent
  let encListNat := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let firstInput : ShadowAliceInnerPar →
      ShadowAliceReplayInput :=
    fun p => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1,
      p.2.2.2.2 :: List.replicate p.2.1 none))))
  let secondInput : ShadowAliceInnerPar →
      ShadowAliceReplayInput :=
    fun p => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1,
      List.replicate (p.2.1 + 1) none))))
  have hFirstInput : Turing.MultiTapeTM.ComputableInPolyTime firstInput
      encShadowAliceInnerPar
      encShadowAliceReplayInput := by
    dsimp [firstInput, encEvent, encEvents, encListNat,
      encShadowAliceReplayInput,
      encShadowAliceInnerPar]
    fun_prop
  have hSecondInput : Turing.MultiTapeTM.ComputableInPolyTime secondInput
      encShadowAliceInnerPar
      encShadowAliceReplayInput := by
    dsimp [secondInput, encEvent, encEvents, encListNat,
      encShadowAliceReplayInput,
      encShadowAliceInnerPar]
    fun_prop
  have hSingle :=
    replay_fromState_computableInPolyTime
  have hFirst := hSingle.comp hFirstInput
  have hSecond := hSingle.comp hSecondInput
  have hPair := hFirst.prod hSecond
  apply hPair.of_enc_eq
  intro p
  rfl

private abbrev ShadowAliceAssembleParams :=
  ℕ × (ℕ × (ℕ × ℕ))

private abbrev encShadowAliceAssembleParams :=
  Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
    (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
      (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat Cslib.Encoding.encNat))

private def shadowAliceAssembleParameters
    (P : Cslib.Crypto.MachineProtocol)
    (inp : List Bool × (ShadowState × Option Bool)) :
    ShadowAliceAssembleParams :=
  let w := inp.1
  let s := inp.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let C_N := dc.1.foldr Nat.bit 0
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  (msgL, (M, (padBit, padPairs)))

private def shadowAliceAssembleSelect
    (z : ShadowAliceRawData ×
      ShadowAliceAssembleParams) :
    ShadowState × (PartyAct × Bool) :=
  let data := z.1
  let inp := data.1
  let s := inp.2.1
  let ev := inp.2.2
  let stepEv := data.2.1
  let stepNone := data.2.2.1
  let replayEv := data.2.2.2.1
  let replayNone := data.2.2.2.2
  let msgL := z.2.1
  let M := z.2.2.1
  let padBit := z.2.2.2.1
  let padPairs := z.2.2.2.2
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
  let ctr := if counted then s₂.ctr + 1 else s₂.ctr
  let stepResult := if counted then stepEv else stepNone
  let replayResult := if counted then replayEv else replayNone
  let finish : List Bool → PartyAct × Bool := fun k => (.halt k, true)
  if s₂.phase = 0 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send (s₂.ownBlock.getD s₂.ctr false), false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  else if s₂.phase = 2 then
    if ctr < msgL ∧ ctr % 2 = 0 then
      match stepResult.2 with
      | .send b => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b, false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 0 then
      let k := Cslib.Kolmogorov.firstHalt replayResult
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := Cslib.Kolmogorov.firstHalt replayNone
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- For
`shadowAliceRawAssemble_computableInO`: compute
the four numeric control parameters in binary from the framed input and the protocol's unary
security parameter. -/
private theorem shadowAliceAssembleParameters_computableInPolyTime
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (shadowAliceAssembleParameters P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      encShadowAliceAssembleParams := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let tailDecode : List Bool → List Bool := fun w => (decodeSelfDelimiting w).2
  let dc : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (tailDecode w)
  let C_N : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => (dc inp.1).1.foldr Nat.bit 0
  let n : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => inp.2.1.nBin
  let κ : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => inp.2.1.κ
  let sA : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => P.coinsA (κ inp)
  let sB : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => P.coinsB (κ inp)
  let msgL : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => P.msgLen (κ inp)
  let keyL : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => P.keyLen (κ inp)
  have hW : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => inp.1)
      encInput Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime tailDecode
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa [tailDecode, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDecode
  have hDc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => dc inp.1)
      encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [dc, Function.comp_def] using hDecode.comp (hTail.comp hW)
  have hCBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => (dc inp.1).1)
      encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDc
  have hCN : Turing.MultiTapeTM.ComputableInPolyTime C_N encInput Cslib.Encoding.encNat := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (Turing.MultiTapeTM.ofBits ∘ fun inp : List Bool × (ShadowState × Option Bool) =>
        (dc inp.1).1)
      encInput Cslib.Encoding.encNat
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hCBits
  have hn : Turing.MultiTapeTM.ComputableInPolyTime n encInput Cslib.Encoding.encNat := by
    dsimp [n, encInput]
    fun_prop
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime κ encInput Turing.MultiTapeTM.encUnary := by
    dsimp [κ, encInput]
    fun_prop
  have hsA : Turing.MultiTapeTM.ComputableInPolyTime sA encInput Turing.MultiTapeTM.encUnary := by
    simpa [sA, κ, Function.comp_def] using hP.2.1.comp hκ
  have hsB : Turing.MultiTapeTM.ComputableInPolyTime sB encInput Turing.MultiTapeTM.encUnary := by
    simpa [sB, κ, Function.comp_def] using hP.2.2.comp hκ
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      msgL encInput Turing.MultiTapeTM.encUnary := by
    simpa [msgL, κ, Function.comp_def] using
      (Cslib.Crypto.MachineProtocol.computableInPolyTime_msgLen hP).comp hκ
  have hkey : Turing.MultiTapeTM.ComputableInPolyTime
      keyL encInput Turing.MultiTapeTM.encUnary := by
    simpa [keyL, κ, Function.comp_def] using
      (Cslib.Crypto.MachineProtocol.computableInPolyTime_keyLen hP).comp hκ
  let sABin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hsA
  let sBBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hsB
  let msgBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hmsg
  let keyBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hkey
  let nSizeBin := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp hn)
  let cPlus3 := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' hCN
    (Turing.MultiTapeTM.ComputableInPolyTime.const 3)
  let ell := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' cPlus3 nSizeBin
  let sASq := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' sABin sABin
  let sAPlus1 := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sABin
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  let lenAHead := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sASq sAPlus1
  let ellKey := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' ell keyBin
  let lenA := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' lenAHead ellKey
  let sBSq := Turing.MultiTapeTM.ComputableInPolyTime.binary_mul' sBBin sBBin
  let sBPlus1 := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sBBin
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  let lenB := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' sBSq sBPlus1
  let M := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_le' lenA lenB) lenB lenA
  let nMinusMsg := Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' hn msgBin
  let padBit := Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' nMinusMsg
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  let nMinusMsgBit := Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' nMinusMsg padBit
  let half := Turing.MultiTapeTM.ComputableInPolyTime.binary_div' nMinusMsgBit
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  let padPairs := Turing.MultiTapeTM.ComputableInPolyTime.binary_sub' half M
  have hOut : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) =>
        (msgL inp, (let ℓ := (C_N inp + 3) * (n inp).size
          let M := max ((sA inp) * (sA inp) + (sA inp + 1) + ℓ * keyL inp)
            ((sB inp) * (sB inp) + (sB inp + 1))
          let padBit := (n inp - msgL inp) % 2
          (M, (padBit, (n inp - msgL inp - padBit) / 2 - M)))))
      encInput encShadowAliceAssembleParams := by
    exact msgBin.prod (M.prod (padBit.prod padPairs))
  apply hOut.of_enc_eq (g := shadowAliceAssembleParameters P)
  intro inp
  rfl

/-- For
`shadowAliceAssembleSelect_computableInPolyTime`:
normalize the phase and counter, then select the prepared step results and replay traces. -/
private theorem selectPrepareContext_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ShadowAliceRawData ×
          ShadowAliceAssembleParams =>
        let data := z.1
        let inp := data.1
        let s := inp.2.1
        let ev := inp.2.2
        let stepEv := data.2.1
        let stepNone := data.2.2.1
        let replayEv := data.2.2.2.1
        let replayNone := data.2.2.2.2
        let msgL := z.2.1
        let M := z.2.2.1
        let _padBit := z.2.2.2.1
        let padPairs := z.2.2.2.2
        let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
        let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
        let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
        let ctr := if counted then s₂.ctr + 1 else s₂.ctr
        let stepResult := if counted then stepEv else stepNone
        let replayResult := if counted then replayEv else replayNone
        (s₂, (ctr, (stepResult, replayResult))))
      (Turing.MultiTapeTM.encProd
        encShadowAliceRawData
        encShadowAliceAssembleParams)
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
            (Turing.MultiTapeTM.encList encPartyAct)))) := by
  classical
  let Input := ShadowAliceRawData ×
    ShadowAliceAssembleParams
  let encInput := Turing.MultiTapeTM.encProd
    encShadowAliceRawData
    encShadowAliceAssembleParams
  let s0 : Input → ShadowState := fun z => z.1.1.2.1
  have hs0 : Turing.MultiTapeTM.ComputableInPolyTime s0 encInput encShadowState := by
    dsimp [s0, Input, encInput]
    fun_prop
  have hM : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.2.2.1) encInput
      Cslib.Encoding.encNat := by
    dsimp [Input, encInput]
    fun_prop
  have hPP : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.2.2.2.2) encInput
      Cslib.Encoding.encNat := by
    dsimp [Input, encInput]
    fun_prop
  have hMsg : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.2.1) encInput
      Cslib.Encoding.encNat := by
    dsimp [Input, encInput]
    fun_prop
  have hEv : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.1.1.2.2.isSome) encInput
      Turing.MultiTapeTM.encBool := by
    dsimp [Input, encInput]
    fun_prop
  have hStepEv : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.1.2.1) encInput
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    dsimp [Input, encInput]
    fun_prop
  have hStepNone : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.1.2.2.1) encInput
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    dsimp [Input, encInput]
    fun_prop
  have hReplayEv : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.1.2.2.2.1)
      encInput (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [Input, encInput]
    fun_prop
  have hReplayNone : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => z.1.2.2.2.2)
      encInput (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [Input, encInput]
    fun_prop
  obtain ⟨s1, hs1eq⟩ : ∃ s1 : Input → ShadowState, s1 = fun z =>
      if z.1.1.2.1.phase = 0 ∧ z.2.2.1 ≤ z.1.1.2.1.ctr then
        { z.1.1.2.1 with phase := 1, ctr := 0 } else z.1.1.2.1 := ⟨_, rfl⟩
  have hs1 : Turing.MultiTapeTM.ComputableInPolyTime s1 encInput encShadowState := by
    rw [hs1eq]
    have hc : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : Input => decide (z.1.1.2.1.phase = 0 ∧ z.2.2.1 ≤ z.1.1.2.1.ctr))
        encInput Turing.MultiTapeTM.encBool := by
      apply Turing.MultiTapeTM.ComputableInPolyTime.decide_and
      · exact Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq
          (by dsimp [Input, encInput]; fun_prop)
          (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
      · exact Turing.MultiTapeTM.ComputableInPolyTime.binary_le' hM
          (by dsimp [Input, encInput]; fun_prop)
    refine Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc ?_ hs0
    dsimp [Input, encInput]
    fun_prop
  obtain ⟨s2, hs2eq⟩ : ∃ s2 : Input → ShadowState, s2 = fun z =>
      if (s1 z).phase = 1 ∧ z.2.2.2.2 ≤ (s1 z).ctr then
        { s1 z with phase := 2, ctr := 0 } else s1 z := ⟨_, rfl⟩
  have hs2 : Turing.MultiTapeTM.ComputableInPolyTime s2 encInput encShadowState := by
    rw [hs2eq]
    have hc : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : Input => decide ((s1 z).phase = 1 ∧ z.2.2.2.2 ≤ (s1 z).ctr))
        encInput Turing.MultiTapeTM.encBool := by
      apply Turing.MultiTapeTM.ComputableInPolyTime.decide_and
      · exact Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq
          (by fun_prop)
          (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      · exact Turing.MultiTapeTM.ComputableInPolyTime.binary_le' hPP (by fun_prop)
    refine Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc ?_ hs1
    fun_prop
  have hCtr : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => (s2 z).ctr) encInput
      Cslib.Encoding.encNat := by fun_prop
  have hCtrSucc : Turing.MultiTapeTM.ComputableInPolyTime (fun z : Input => (s2 z).ctr + 1)
      encInput Cslib.Encoding.encNat := by fun_prop
  obtain ⟨cnt, hcnteq⟩ : ∃ cnt : Input → Bool, cnt = fun z =>
      decide ((s2 z).ctr < z.2.1 ∧ (s2 z).ctr % 2 = 1) && z.1.1.2.2.isSome := ⟨_, rfl⟩
  have hcnt : Turing.MultiTapeTM.ComputableInPolyTime cnt encInput
      Turing.MultiTapeTM.encBool := by
    have hA : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : Input => decide ((s2 z).ctr < z.2.1 ∧ 0 < (s2 z).ctr % 2))
        encInput Turing.MultiTapeTM.encBool := by
      apply Turing.MultiTapeTM.ComputableInPolyTime.decide_and
      · exact Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' hCtr hMsg
      · exact Turing.MultiTapeTM.ComputableInPolyTime.binary_lt'
          (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
          (Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hCtr
            (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
    have hB := Turing.MultiTapeTM.ComputableInPolyTime.bool_and' hA hEv
    have hiff : ∀ z : Input, ((s2 z).ctr < z.2.1 ∧ (s2 z).ctr % 2 = 1) ↔
        ((s2 z).ctr < z.2.1 ∧ 0 < (s2 z).ctr % 2) := fun z => by omega
    have heq : cnt = fun z : Input =>
        decide ((s2 z).ctr < z.2.1 ∧ 0 < (s2 z).ctr % 2) && z.1.1.2.2.isSome := by
      rw [hcnteq]
      funext z
      simp only [hiff]
    rw [heq]
    exact hB
  have hF := hs2.prod
    ((Turing.MultiTapeTM.ComputableInPolyTime.ite hcnt hCtrSucc hCtr).prod
      ((Turing.MultiTapeTM.ComputableInPolyTime.ite hcnt hStepEv hStepNone).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.ite hcnt hReplayEv hReplayNone)))
  subst hcnteq hs2eq hs1eq
  exact hF

/-- For
`selectPhase0_computableInPolyTime`:
compute the phase-0 state update by incrementing its binary counter. -/
private theorem incrementCtr_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun s : ShadowState => { s with ctr := s.ctr + 1 }) encShadowState encShadowState := by
  fun_prop

/-- For
`selectPhase0_computableInPolyTime`:
read the current block bit at the binary counter from the normalized controller context. -/
private theorem selectBlockBit_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z :
        ((ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct)))) =>
        z.2.1.ownBlock.getD z.2.1.ctr false)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          encShadowAliceRawData
          encShadowAliceAssembleParams)
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
              (Turing.MultiTapeTM.encList encPartyAct)))))
      Turing.MultiTapeTM.encBool := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.listGetD_binary
    (encA := Turing.MultiTapeTM.encBool) (encL := Turing.MultiTapeTM.encBits)
    false (by fun_prop) (by fun_prop)

/-- For
`shadowAliceAssembleSelect_computableInPolyTime`:
produce the phase-0 block bit and incremented state from the normalized controller context. -/
private theorem selectPhase0_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        let s₂ := z.2.1
        ({ s₂ with ctr := s₂.ctr + 1 },
          (.send (s₂.ownBlock.getD s₂.ctr false), false)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          encShadowAliceRawData
          encShadowAliceAssembleParams)
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
              (Turing.MultiTapeTM.encList encPartyAct)))))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  let Input := ShadowAliceRawData ×
    ShadowAliceAssembleParams
  let Ctx := ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))
  let encInput := Turing.MultiTapeTM.encProd
    encShadowAliceRawData
    encShadowAliceAssembleParams
  let encCtxTail := Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
    (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
      (Turing.MultiTapeTM.encList encPartyAct))
  let encCtx := Turing.MultiTapeTM.encProd encShadowState encCtxTail
  let encWork := Turing.MultiTapeTM.encProd encInput encCtx
  have hCtx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : Input × Ctx => z.2) encWork encCtx :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encInput encCtx
  have hState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : Input × Ctx => z.2.1) encWork encShadowState :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst encShadowState encCtxTail).comp hCtx
  have hUpdate :=
    incrementCtr_computableInPolyTime.comp hState
  have hBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : Input × Ctx => z.2.1.ownBlock.getD z.2.1.ctr false)
      encWork Turing.MultiTapeTM.encBool :=
    selectBlockBit_computableInPolyTime
  have hSend : Turing.MultiTapeTM.ComputableInPolyTime
      (fun b : Bool => PartyAct.send b) Turing.MultiTapeTM.encBool encPartyAct :=
    computableInPolyTime_partyActSend
      (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := Turing.MultiTapeTM.encBool))
  have hFalse : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : Input × Ctx => false) encWork Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.const false
  let updateState : ShadowState → ShadowState := fun s => { s with ctr := s.ctr + 1 }
  have hOutput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : Input × Ctx =>
        (updateState z.2.1, (PartyAct.send (z.2.1.ownBlock.getD z.2.1.ctr false), false)))
      encWork
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) :=
    hUpdate.prod ((hSend.comp hBit).prod hFalse)
  exact hOutput.of_enc_eq fun _ => rfl

/-- For
`shadowAliceAssembleSelect_computableInPolyTime`:
produce the padding bit and incremented state in phase 1. -/
private theorem selectPhase1_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        let s₂ := z.2.1
        ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          encShadowAliceRawData
          encShadowAliceAssembleParams)
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
              (Turing.MultiTapeTM.encList encPartyAct)))))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  fun_prop

/-- For
`shadowAliceAssembleSelect_computableInPolyTime`:
dispatch the phase-2 counter cases using the prepared step results and replay traces. -/
private theorem selectPhase2_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        let data := z.1.1
        let inp := data.1
        let _ev := inp.2.2
        let s₂ := z.2.1
        let ctr := z.2.2.1
        let stepResult := z.2.2.2.1
        let replayResult := z.2.2.2.2
        let replayNone := data.2.2.2.2
        let msgL := z.1.2.1
        let padBit := z.1.2.2.2.1
        if ctr < msgL ∧ ctr % 2 = 0 then
          match stepResult.2 with
          | .send b => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b, false))
          | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt k, true))
          | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
        else if ctr = msgL ∧ msgL % 2 = 0 then
          let k := Cslib.Kolmogorov.firstHalt replayResult
          if padBit = 1 then
            ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
          else ({ s₂ with ctr := ctr }, (.halt k, true))
        else
          ({ s₂ with ctr := ctr }, (.halt (Cslib.Kolmogorov.firstHalt replayNone), true)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          encShadowAliceRawData
          encShadowAliceAssembleParams)
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
              (Turing.MultiTapeTM.encList encPartyAct)))))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  let encWork := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd
      encShadowAliceRawData
      encShadowAliceAssembleParams)
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
          (Turing.MultiTapeTM.encList encPartyAct))))
  have hctr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        z.2.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        z.1.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hpad : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        z.1.2.2.2.1) encWork Cslib.Encoding.encNat := by
    dsimp [encWork]
    fun_prop
  have hact : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        z.2.2.2.1.2) encWork encPartyAct := by
    dsimp [encWork]
    fun_prop
  have hReplayRes : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        z.2.2.2.2) encWork (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encWork]
    fun_prop
  have hReplayNone : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        z.1.1.2.2.2.2) encWork (Turing.MultiTapeTM.encList encPartyAct) := by
    dsimp [encWork]
    fun_prop
  have hSendState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct)))) × Bool =>
        ({ p.1.2.1 with ctr := p.1.2.2.1 + 1, innerPs := p.1.2.2.2.1.1 } : ShadowState))
      (Turing.MultiTapeTM.encProd encWork Turing.MultiTapeTM.encBool) encShadowState := by
    dsimp [encWork]
    fun_prop
  have hSend := hSendState.prod
    ((computableInPolyTime_partyActSend
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encWork Turing.MultiTapeTM.encBool)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) false))
  have hHaltState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct)))) × List Bool =>
        ({ p.1.2.1 with ctr := p.1.2.2.1, innerPs := p.1.2.2.2.1.1 } : ShadowState))
      (Turing.MultiTapeTM.encProd encWork Turing.MultiTapeTM.encBits) encShadowState := by
    dsimp [encWork]
    fun_prop
  have hHalt := hHaltState.prod
    ((computableInPolyTime_partyActHalt
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encWork Turing.MultiTapeTM.encBits)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) true))
  have hStuckState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        ({ z.2.1 with ctr := z.2.2.1, innerPs := z.2.2.2.1.1 } : ShadowState)) encWork
      encShadowState := by
    dsimp [encWork]
    fun_prop
  have hStuck := hStuckState.prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const
      (encOut := Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
      ((PartyAct.halt [] : PartyAct), false))
  have hElim := computableInPolyTime_partyActElim hact hSend hHalt hStuck
  have hCtrState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        ({ z.2.1 with ctr := z.2.2.1 } : ShadowState)) encWork encShadowState := by
    dsimp [encWork]
    fun_prop
  have hk1 := computableInPolyTime_firstHalt.comp hReplayRes
  have hk2 := computableInPolyTime_firstHalt.comp hReplayNone
  have hPadState : ∀ k : (ShadowAliceRawData ×
        ShadowAliceAssembleParams) ×
        (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime k encWork Turing.MultiTapeTM.encBits →
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (ShadowAliceRawData ×
            ShadowAliceAssembleParams) ×
            (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
          ({ z.2.1 with phase := 3, ctr := z.2.2.1, innerOut := some (k z) } : ShadowState))
        encWork encShadowState := by
    intro k hk
    dsimp [encWork]
    fun_prop
  have hBranchPad := (hPadState _ hk1).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const
      (encOut := Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
      ((PartyAct.send false : PartyAct), false))
  have hBranchNoPad := hCtrState.prod ((computableInPolyTime_partyActHalt hk1).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) true))
  have hBranchElse := hCtrState.prod ((computableInPolyTime_partyActHalt hk2).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.const (encOut := Turing.MultiTapeTM.encBool) true))
  have hc1 := Turing.MultiTapeTM.ComputableInPolyTime.decide_and
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_lt' hctr hmsg)
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hctr
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0))
  have hc2 := Turing.MultiTapeTM.ComputableInPolyTime.decide_and
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hctr hmsg)
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hmsg
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0))
  have hc3 := Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hpad
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hAll := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc1 hElim
    (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc2
      (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hc3 hBranchPad hBranchNoPad)
      hBranchElse)
  exact hAll.of_enc_eq (fun _ => rfl)

/-- For
`shadowAliceAssembleSelect_computableInPolyTime`:
return the stored inner output in phases beyond the three active phases. -/
private theorem selectOtherPhase_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ShadowAliceRawData ×
          ShadowAliceAssembleParams) ×
          (ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))) =>
        let s₂ := z.2.1
        (s₂, (.halt (s₂.innerOut.getD []), true)))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          encShadowAliceRawData
          encShadowAliceAssembleParams)
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
              (Turing.MultiTapeTM.encList encPartyAct)))))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  fun_prop

/-- For
`shadowAliceRawAssemble_computableInO`: select the
phase update and output using the prepared party actions, replay traces, and computed parameters. -/
private theorem shadowAliceAssembleSelect_computableInPolyTime
    : Turing.MultiTapeTM.ComputableInPolyTime
      shadowAliceAssembleSelect
      (Turing.MultiTapeTM.encProd
        encShadowAliceRawData
        encShadowAliceAssembleParams)
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  let Input := ShadowAliceRawData ×
    ShadowAliceAssembleParams
  let Ctx := ShadowState × (ℕ × ((PartyState × PartyAct) × List PartyAct))
  let encInput := Turing.MultiTapeTM.encProd
    encShadowAliceRawData
    encShadowAliceAssembleParams
  let encCtx := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd Cslib.Encoding.encNat
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
        (Turing.MultiTapeTM.encList encPartyAct)))
  let encWork := Turing.MultiTapeTM.encProd encInput encCtx
  let encOutput := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let prepare : Input → Ctx := fun z =>
    let data := z.1
    let inp := data.1
    let s := inp.2.1
    let ev := inp.2.2
    let stepEv := data.2.1
    let stepNone := data.2.2.1
    let replayEv := data.2.2.2.1
    let replayNone := data.2.2.2.2
    let msgL := z.2.1
    let M := z.2.2.1
    let padBit := z.2.2.2.1
    let padPairs := z.2.2.2.2
    let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
    let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let stepResult := if counted then stepEv else stepNone
    let replayResult := if counted then replayEv else replayNone
    (s₂, (ctr, (stepResult, replayResult)))
  let phase0 : (Input × Ctx) → ShadowState × (PartyAct × Bool) := fun z =>
    let s₂ := z.2.1
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send (s₂.ownBlock.getD s₂.ctr false), false))
  let phase1 : (Input × Ctx) → ShadowState × (PartyAct × Bool) := fun z =>
    let s₂ := z.2.1
    ({ s₂ with ctr := s₂.ctr + 1 }, (.send false, false))
  let phase2 : (Input × Ctx) → ShadowState × (PartyAct × Bool) := fun z =>
    let data := z.1.1
    let inp := data.1
    let ev := inp.2.2
    let s₂ := z.2.1
    let ctr := z.2.2.1
    let stepResult := z.2.2.2.1
    let replayResult := z.2.2.2.2
    let replayNone := data.2.2.2.2
    let msgL := z.1.2.1
    let padBit := z.1.2.2.2.1
    if ctr < msgL ∧ ctr % 2 = 0 then
      match stepResult.2 with
      | .send b => ({ s₂ with ctr := ctr + 1, innerPs := stepResult.1 }, (.send b, false))
      | .halt k => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt k, true))
      | .stuck => ({ s₂ with ctr := ctr, innerPs := stepResult.1 }, (.halt [], false))
    else if ctr = msgL ∧ msgL % 2 = 0 then
      let k := Cslib.Kolmogorov.firstHalt replayResult
      if padBit = 1 then
        ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, (.send false, false))
      else ({ s₂ with ctr := ctr }, (.halt k, true))
    else
      ({ s₂ with ctr := ctr }, (.halt (Cslib.Kolmogorov.firstHalt replayNone), true))
  let otherPhase : (Input × Ctx) → ShadowState × (PartyAct × Bool) := fun z =>
    let s₂ := z.2.1
    (s₂, (.halt (s₂.innerOut.getD []), true))
  have hPrepare :=
    selectPrepareContext_computableInPolyTime
  have hPack : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : Input => (z, prepare z)) encInput (Turing.MultiTapeTM.encProd encInput encCtx) := by
    dsimp [prepare, Input, Ctx, encInput, encCtx]
    exact Turing.MultiTapeTM.ComputableInPolyTime.id'.prod hPrepare
  have h0 :=
    selectPhase0_computableInPolyTime
  have h1 :=
    selectPhase1_computableInPolyTime
  have h2 :=
    selectPhase2_computableInPolyTime
  have hOther :=
    selectOtherPhase_computableInPolyTime
  have hAll : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : Input × Ctx =>
        if z.2.1.phase = 0 then phase0 z
        else if z.2.1.phase = 1 then phase1 z
        else if z.2.1.phase = 2 then phase2 z
        else otherPhase z) encWork encOutput := by
    have hPhase : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : Input × Ctx => z.2.1.phase) encWork Turing.MultiTapeTM.encUnary := by
      dsimp [Input, Ctx, encWork, encInput, encCtx]
      fun_prop
    have hTest0 := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hPhase
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
    have hTest1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hPhase
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
    have hTest2 := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hPhase
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
    have h23 := hTest2.ite_decide h2 hOther
    have h123 := hTest1.ite_decide h1 h23
    have h0123 := hTest0.ite_decide h0 h123
    simpa [phase0, phase1, phase2, otherPhase, Function.comp_def] using h0123
  have hComp : Turing.MultiTapeTM.ComputableInPolyTime
      (shadowAliceAssembleSelect)
      encInput encOutput := by
    apply (hAll.comp hPack).of_enc_eq
    intro z
    rfl
  simpa [Input, encInput, encOutput] using hComp

/-- For
`shadowAliceRawAssemble_computableInO`: the
parameter computation followed by the controller is definitionally the requested assembler. -/
private theorem shadowAliceRawAssemble_eq_select_parameters
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (z : ShadowAliceRawData) :
    shadowAliceRawAssemble P D_P C_P z =
      shadowAliceAssembleSelect
        (z, shadowAliceAssembleParameters P z.1) := by
  cases z with
  | mk inp rest =>
    cases inp with
    | mk w se =>
      cases se with
      | mk s ev =>
        simp only [shadowAliceRawAssemble, shadowAliceAssembleSelect,
          shadowAliceAssembleParameters, firstHalt.eq_1]
        rfl

/-- For
`shadowAliceRawPrepare_computableInO`: decode
the framed input, compute Alice's coin slice and unary activation budget, and package the generic
party-step parameters. -/
private theorem shadowAliceInnerParameters_computableInPolyTime
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (shadowAliceInnerParameters P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      encShadowAliceInnerPar := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let κ : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => inp.2.1.κ
  let tailDecode : List Bool → List Bool := fun w => (decodeSelfDelimiting w).2
  let dα : List Bool → List Bool × List Bool := fun w =>
    decodeSelfDelimiting (tailDecode (tailDecode (tailDecode (tailDecode w))))
  let rest : List Bool × (ShadowState × Option Bool) → List Bool := fun inp => dα inp.1 |>.2
  let sA : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => P.coinsA (κ inp)
  let a : List Bool × (ShadowState × Option Bool) → List Bool := fun inp =>
    (rest inp).drop ((sA inp) ^ 2) |>.take (sA inp)
  let T : List Bool × (ShadowState × Option Bool) → ℕ := fun inp => (κ inp) ^ D_P + C_P
  let x : List Bool × (ShadowState × Option Bool) → List ℕ := fun inp =>
    (sdNat (κ inp) ++ a inp).map Turing.MultiTapeTM.Universal.eBit
  have hW : Turing.MultiTapeTM.ComputableInPolyTime (fun inp : List Bool ×
      (ShadowState × Option Bool) => inp.1) encInput Turing.MultiTapeTM.encBits := by
    dsimp [encInput]
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime κ encInput Turing.MultiTapeTM.encUnary := by
    dsimp [κ, encInput]
    fun_prop
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_decodeSelfDelimiting
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime tailDecode
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    simpa [tailDecode, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDecode
  have hTail4 := hTail.comp (hTail.comp (hTail.comp hTail))
  have hDα : Turing.MultiTapeTM.ComputableInPolyTime (fun inp : List Bool ×
      (ShadowState × Option Bool) => dα inp.1) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    simpa [dα, Function.comp_def] using hDecode.comp (hTail4.comp hW)
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest encInput
      Turing.MultiTapeTM.encBits := by
    simpa [rest, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hDα
  have hsA : Turing.MultiTapeTM.ComputableInPolyTime sA encInput Turing.MultiTapeTM.encUnary := by
    simpa [sA, κ, Function.comp_def] using hP.2.1.comp hκ
  have hsASq : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => (sA inp) ^ 2)
      encInput Turing.MultiTapeTM.encUnary := by
    simpa [pow_two, Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsA
  have hDrop : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => (rest inp).drop ((sA inp) ^ 2))
      encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hsASq
  have ha : Turing.MultiTapeTM.ComputableInPolyTime a encInput Turing.MultiTapeTM.encBits := by
    simpa [a, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hDrop hsA
  have hsd : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => sdNat (κ inp))
      encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using computableInPolyTime_sdNat_unary.comp hκ
  have hPrefix : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => sdNat (κ inp) ++ a inp)
      encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hsd ha
  have hx : Turing.MultiTapeTM.ComputableInPolyTime x encInput
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    simpa [x, Function.comp_def] using
      Turing.MultiTapeTM.Universal.computableInPolyTime_map_eBit.comp hPrefix
  have hTpow : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => (κ inp) ^ D_P)
      encInput Turing.MultiTapeTM.encUnary := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D_P).comp hκ
  have hT : Turing.MultiTapeTM.ComputableInPolyTime T encInput Turing.MultiTapeTM.encUnary := by
    simpa [T, Function.comp_def] using
      Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hTpow
        (Turing.MultiTapeTM.ComputableInPolyTime.const C_P)
  have hPS : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => inp.2.1.innerPs)
      encInput ePartyState := by
    dsimp [encInput]
    fun_prop
  have hEv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) => inp.2.2)
      encInput (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool) := by
    dsimp [encInput]
    fun_prop
  have hBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : List Bool × (ShadowState × Option Bool) =>
        (P.alice, (T inp, (x inp, (inp.2.1.innerPs, inp.2.2)))))
      encInput encShadowAliceInnerPar := by
    dsimp [encShadowAliceInnerPar]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.const P.alice).prod
      (hT.prod (hx.prod (hPS.prod hEv)))
  apply hBody.of_enc_eq
  intro inp
  cases inp with
  | mk w se =>
    cases se with
    | mk s ev =>
      simp [shadowAliceInnerParameters,
        tailDecode, dα, rest, sA, a, T, x, κ]

/-- For
`shadowAliceRawPrepare_computableInO`: compile
the actual and `none`-event activations from the uniform arbitrary-state party-step algorithm. -/
private theorem shadowAliceInnerActivations_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      shadowAliceInnerActivations
      encShadowAliceInnerPar
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
        (Turing.MultiTapeTM.encProd ePartyState encPartyAct)) := by
  let argNone : ShadowAliceInnerPar →
      ShadowAliceInnerPar := fun p =>
    (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, none))))
  have hStep := computableInPolyTime_toPartyStep_step_uniform
  have hNoneArg : Turing.MultiTapeTM.ComputableInPolyTime argNone
      encShadowAliceInnerPar
      encShadowAliceInnerPar := by
    dsimp [argNone, encShadowAliceInnerPar]
    fun_prop
  have hFirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ShadowAliceInnerPar =>
        (p.1.toPartyStep p.2.2.1 p.2.1).step p.2.2.2.1 p.2.2.2.2)
      encShadowAliceInnerPar
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    simpa [encShadowAliceInnerPar] using hStep
  have hSecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ShadowAliceInnerPar =>
        (p.1.toPartyStep p.2.2.1 p.2.1).step p.2.2.2.1 none)
      encShadowAliceInnerPar
      (Turing.MultiTapeTM.encProd ePartyState encPartyAct) := by
    simpa [argNone, Function.comp_def] using hFirst.comp hNoneArg
  have hPair := hFirst.prod hSecond
  apply hPair.of_enc_eq
  intro p
  rfl

/-- For
`shadowAliceActRaw_computableInO`: compute Alice's actual
activation, the `none`-event activation, and the two replay traces before the outer phase
controller selects a result. The inner simulations and their encodings have polynomial resource
cost in the charged input measure. -/
private theorem shadowAliceRawPrepare_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qPrep : Polynomial ℕ),
      ∃ TPrep SPrep, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowAliceRawPrepare P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        encShadowAliceRawData TPrep SPrep ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TPrep (w, (s, ev)) + SPrep (w, (s, ev)) ≤
          qPrep.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encPar := encShadowAliceInnerPar
  let encArg := Turing.MultiTapeTM.encProd encInput encPar
  let encActs := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
    (Turing.MultiTapeTM.encProd ePartyState encPartyAct)
  let encReplays := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encList encPartyAct)
    (Turing.MultiTapeTM.encList encPartyAct)
  let encRaw := Turing.MultiTapeTM.encProd encActs encReplays
  let encRuns := encShadowAliceInnerRunData
  let encOut := encShadowAliceRawData
  let setup := fun inp =>
    (inp, shadowAliceInnerParameters P D_P C_P inp)
  let repack := fun z : ShadowAliceInnerActPair ×
      ShadowAliceInnerReplayPair =>
    (z.1.1, (z.1.2, z.2))
  let simulation := fun z : (List Bool × (ShadowState × Option Bool)) ×
      ShadowAliceInnerPar =>
    (z.1, shadowAliceInnerRuns z.2)
  have hActs :=
    shadowAliceInnerActivations_computableInPolyTime
  have hReplays : Turing.MultiTapeTM.ComputableInPolyTime
      shadowAliceInnerReplays
      encShadowAliceInnerPar
      encReplays := by
    exact shadowAliceInnerReplays_computableInPolyTime
  have hRuns : Turing.MultiTapeTM.ComputableInPolyTime
      shadowAliceInnerRuns
      encPar encRuns := by
    have hRepack : Turing.MultiTapeTM.ComputableInPolyTime repack encRaw encRuns := by
      dsimp [repack, encRaw, encActs, encReplays, encRuns,
        encShadowAliceInnerRunData]
      fun_prop
    apply (hRepack.comp (hActs.prod hReplays)).of_enc_eq
    intro p
    rfl
  have hSim : Turing.MultiTapeTM.ComputableInPolyTime simulation encArg encOut := by
    have hSnd : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (List Bool × (ShadowState × Option Bool)) ×
          ShadowAliceInnerPar => z.2)
        encArg encPar := by
      dsimp [encArg]
      exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
    have hResult := hRuns.comp hSnd
    have hFst : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (List Bool × (ShadowState × Option Bool)) ×
          ShadowAliceInnerPar => z.1)
        encArg encInput := by
      dsimp [encArg]
      exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    dsimp [simulation, encOut,
      encShadowAliceRawData,
      encShadowAliceInnerRunData]
    exact hFst.prod hResult
  have hSetup : Turing.MultiTapeTM.ComputableInPolyTime setup encInput encArg := by
    dsimp [setup, encArg]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.id').prod
      (shadowAliceInnerParameters_computableInPolyTime
        hP D_P C_P)
  have hPrepare : Turing.MultiTapeTM.ComputableInPolyTime
      (shadowAliceRawPrepare P D_P C_P)
      encInput encOut := by
    apply (hSim.comp hSetup).of_enc_eq
    intro inp
    rfl
  obtain ⟨TPrep, SPrep, hT, hS, hComp⟩ := hPrepare.exists_computableInO
  obtain ⟨cT, dT, hTbound⟩ := hT.exists_le
  obtain ⟨cS, dS, hSbound⟩ := hS.exists_le
  let d₀ := max dT dS
  let c₀ := (cT + cS) * 8 ^ d₀
  let qPrep := Polynomial.C c₀ * (Polynomial.X + Polynomial.C 1) ^ d₀
  refine ⟨qPrep, TPrep, SPrep, hComp, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let a := (w, (s, ev))
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hEvent := Turing.MultiTapeTM.length_encOption_encBool_le ev
  have hInputLength : (encInput a).length + 1 ≤ 8 * (x + 1) := by
    simp only [a, encInput, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encBits_apply]
    omega
  let L := (encInput a).length + 1
  have hL : 1 ≤ L := by simp [L]
  have hdT : dT ≤ d₀ := Nat.le_max_left _ _
  have hdS : dS ≤ d₀ := Nat.le_max_right _ _
  have hPowT : L ^ dT ≤ (8 * (x + 1)) ^ d₀ := by
    calc
      L ^ dT ≤ L ^ d₀ := Nat.pow_le_pow_right hL hdT
      _ ≤ (8 * (x + 1)) ^ d₀ := Nat.pow_le_pow_left hInputLength d₀
  have hPowS : L ^ dS ≤ (8 * (x + 1)) ^ d₀ := by
    calc
      L ^ dS ≤ L ^ d₀ := Nat.pow_le_pow_right hL hdS
      _ ≤ (8 * (x + 1)) ^ d₀ := Nat.pow_le_pow_left hInputLength d₀
  have hTime : TPrep a ≤ cT * (8 * (x + 1)) ^ d₀ := by
    calc
      TPrep a ≤ cT * L ^ dT := hTbound a
      _ ≤ cT * (8 * (x + 1)) ^ d₀ := Nat.mul_le_mul_left cT hPowT
  have hSpace : SPrep a ≤ cS * (8 * (x + 1)) ^ d₀ := by
    calc
      SPrep a ≤ cS * L ^ dS := hSbound a
      _ ≤ cS * (8 * (x + 1)) ^ d₀ := Nat.mul_le_mul_left cS hPowS
  have hTotal : TPrep a + SPrep a ≤ c₀ * (x + 1) ^ d₀ := by
    calc
      TPrep a + SPrep a ≤
          cT * (8 * (x + 1)) ^ d₀ + cS * (8 * (x + 1)) ^ d₀ :=
        Nat.add_le_add hTime hSpace
      _ = c₀ * (x + 1) ^ d₀ := by
        simp [c₀, Nat.mul_pow, Nat.add_mul, Nat.mul_assoc]
  change TPrep a + SPrep a ≤ qPrep.eval x
  simpa [qPrep, c₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] using hTotal

/-- For
`shadowAliceActRaw_computableInO`: compute the parameter
arithmetic, phase updates, and action selection from the input and the prepared inner results.
Its cost is polynomial in the charged input measure plus the encoded prepared-result length. -/
private theorem shadowAliceRawAssemble_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qAssemble : Polynomial ℕ),
      ∃ TAssemble SAssemble, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowAliceRawAssemble P D_P C_P)
        encShadowAliceRawData
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        TAssemble SAssemble ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool)
          (z : ShadowAliceRawData),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let x := s.κ + C_N + w.length + (encShadowState s).length
        z.1 = (w, (s, ev)) →
          TAssemble z + SAssemble z ≤
            qAssemble.eval
              (x + (encShadowAliceRawData z).length) := by
  have hParams := shadowAliceAssembleParameters_computableInPolyTime hP
  have hSelect := shadowAliceAssembleSelect_computableInPolyTime
  let encData := encShadowAliceRawData
  let encParams := encShadowAliceAssembleParams
  let params := shadowAliceAssembleParameters P
  let select := shadowAliceAssembleSelect
  let pack : ShadowAliceRawData →
      ShadowAliceRawData ×
        ShadowAliceAssembleParams :=
    fun z => (z, params z.1)
  have hPack : Turing.MultiTapeTM.ComputableInPolyTime pack encData
      (Turing.MultiTapeTM.encProd encData encParams) := by
    dsimp [pack, encData, encParams]
    have hFirst : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : ShadowAliceRawData => z.1)
        encShadowAliceRawData
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))) :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    exact Turing.MultiTapeTM.ComputableInPolyTime.id'.prod (hParams.comp hFirst)
  have hComp : Turing.MultiTapeTM.ComputableInPolyTime (select ∘ pack) encData
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
    simpa [select, pack] using hSelect.comp hPack
  have hAssembleComp : Turing.MultiTapeTM.ComputableInPolyTime
      (shadowAliceRawAssemble P D_P C_P)
      encData
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
    apply hComp.of_enc_eq (g := shadowAliceRawAssemble P D_P C_P)
    intro z
    exact congrArg
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
      (shadowAliceRawAssemble_eq_select_parameters
        P D_P C_P z)
  obtain ⟨TAssemble, SAssemble, hT, hS, hAssembleComp⟩ := hAssembleComp.exists_computableInO
  obtain ⟨cT, dT, hTbound⟩ := hT.exists_le
  obtain ⟨cS, dS, hSbound⟩ := hS.exists_le
  let d₀ := max dT dS
  let qAssemble : Polynomial ℕ := Polynomial.C (cT + cS) *
    (Polynomial.X + Polynomial.C 1) ^ d₀
  refine ⟨qAssemble, TAssemble, SAssemble, hAssembleComp, ?_⟩
  intro m C_N d n r s ev z w x hz
  have hL : (encData z).length + 1 ≤
      (x + (encData z).length) + 1 := by omega
  have hdT : dT ≤ d₀ := Nat.le_max_left _ _
  have hdS : dS ≤ d₀ := Nat.le_max_right _ _
  have hpowT : ((encData z).length + 1) ^ dT ≤
      ((x + (encData z).length) + 1) ^ d₀ := by
    calc
      _ ≤ ((encData z).length + 1) ^ d₀ := Nat.pow_le_pow_right (by omega) hdT
      _ ≤ _ := Nat.pow_le_pow_left hL d₀
  have hpowS : ((encData z).length + 1) ^ dS ≤
      ((x + (encData z).length) + 1) ^ d₀ := by
    calc
      _ ≤ ((encData z).length + 1) ^ d₀ := Nat.pow_le_pow_right (by omega) hdS
      _ ≤ _ := Nat.pow_le_pow_left hL d₀
  have htime := hTbound z
  have hspace := hSbound z
  have htime' : TAssemble z ≤
      cT * ((x + (encData z).length + 1) ^ d₀) := by
    calc
      TAssemble z ≤ cT * ((encData z).length + 1) ^ dT := htime
      _ ≤ cT * ((x + (encData z).length + 1) ^ d₀) :=
        Nat.mul_le_mul_left cT hpowT
  have hspace' : SAssemble z ≤
      cS * ((x + (encData z).length + 1) ^ d₀) := by
    calc
      SAssemble z ≤ cS * ((encData z).length + 1) ^ dS := hspace
      _ ≤ cS * ((x + (encData z).length + 1) ^ d₀) :=
        Nat.mul_le_mul_left cS hpowS
  simp only [qAssemble, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_pow]
  calc
    TAssemble z + SAssemble z ≤
        cT * ((x + (encData z).length + 1) ^ d₀) +
          cS * ((x + (encData z).length + 1) ^ d₀) := Nat.add_le_add htime' hspace'
    _ = (cT + cS) * ((x + (encData z).length + 1) ^ d₀) := by rw [Nat.add_mul]

/-- For
`shadowAliceActRaw_computableInO`: identify the prepared
inner results followed by phase-controller assembly with the raw activation function. -/
private theorem shadowAliceActRaw_eq_assemble_prepare
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (a : List Bool × (ShadowState × Option Bool)) :
    shadowAliceRawAssemble P D_P C_P
        (shadowAliceRawPrepare P D_P C_P a) =
      shadowAliceActRaw P D_P C_P a := by
  -- selecting between the two precomputed inner steps is stepping on the selected event
  have hstep : ∀ (c : Bool) (A : PartyStep PartyState) (x : PartyState) (e : Option Bool),
      (if c = true then A.step x e else A.step x none) =
        A.step x (if c = true then e else none) := by
    intro c A x e
    cases c <;> rfl
  -- likewise for the two precomputed replays (`replicate (T + 1) none = none :: replicate T none`)
  have hreplay : ∀ (c : Bool) (A : PartyStep PartyState) (x : PartyState) (e : Option Bool)
      (T : ℕ),
      (if c = true then A.replay x (e :: List.replicate T none)
        else A.replay x (List.replicate (T + 1) none)) =
        A.replay x ((if c = true then e else none) :: List.replicate T none) := by
    intro c A x e T
    cases c <;> rfl
  obtain ⟨w, s, ev⟩ := a
  dsimp only [shadowAliceRawAssemble,
    shadowAliceRawPrepare,
    shadowAliceActRaw]
  -- the phase updates leave the inner party state unchanged: `s₂.innerPs = s.innerPs`
  simp only [apply_ite ShadowState.innerPs, ite_self, hstep, hreplay]

/-- For `shadowAliceActCore_computableInO`:
compile the raw (glue-free) activation core: the control flow, the phase updates, the computation
of the derived parameters from unary `κ` and binary `n`, and the inner party step/replay at budget
`κ ^ D_P + C_P`; it writes nothing of length about `C_N` (or `n`), and its time, space and output
length are bounded by a polynomial in `s.κ + C_N + |w| + |enc s|` (the charge `C_N` pays for
computing the parameter `ℓ = (C_N + 3) |n|`). -/
private theorem shadowAliceActRaw_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qR : Polynomial ℕ),
      ∃ TR SR, Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceActRaw P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TR SR ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TR (w, (s, ev)) + SR (w, (s, ev)) ≤
          qR.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  obtain ⟨qPrep, TPrep, SPrep, hPrepComp, hPrepBound⟩ :=
    shadowAliceRawPrepare_computableInO
      hP D_P C_P
  obtain ⟨qAssemble, TAssemble, SAssemble, hAssembleComp, hAssembleBound⟩ :=
    shadowAliceRawAssemble_computableInO
      hP D_P C_P
  let prep := shadowAliceRawPrepare
    P D_P C_P
  let assemble := shadowAliceRawAssemble
    P D_P C_P
  let TR : List Bool × (ShadowState × Option Bool) → ℕ := fun a =>
    TPrep a + TAssemble (prep a)
  let SR : List Bool × (ShadowState × Option Bool) → ℕ := fun a =>
    SPrep a + SAssemble (prep a)
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (assemble ∘ prep)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TR SR := by
    simpa [Function.comp_def, TR, SR, prep, assemble] using hAssembleComp.comp hPrepComp
  obtain ⟨cPrep, hLenPrep⟩ := hPrepComp.length_le
  let qArg := Polynomial.X + Polynomial.C (cPrep + 1) * (qPrep + 1)
  let qR : Polynomial ℕ := qPrep + qAssemble.comp qArg
  refine ⟨qR, TR, SR, ?_, ?_⟩
  · apply hComp.of_enc_eq (g := shadowAliceActRaw P D_P C_P)
    intro a
    change (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        (shadowAliceActRaw P D_P C_P a) =
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        (assemble (prep a))
    exact congrArg
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
      (shadowAliceActRaw_eq_assemble_prepare
        P D_P C_P a).symm
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    let a := (w, (s, ev))
    let x := s.κ + C_N + w.length + (encShadowState s).length
    have hPrepAt : TPrep a + SPrep a ≤ qPrep.eval x := by
      simpa [a, w, x] using hPrepBound m C_N d n r s ev
    have hSPrep : SPrep a ≤ qPrep.eval x := by omega
    let p := prep a
    have hMid : (encShadowAliceRawData p).length ≤
        cPrep * (SPrep a + 1) := hLenPrep a
    have hMidPlus :
        x + (encShadowAliceRawData p).length ≤
          qArg.eval x := by
      have hLenPlus :
          (encShadowAliceRawData p).length + 1 ≤
            (cPrep + 1) * (qPrep.eval x + 1) := by
        calc
          _ ≤ cPrep * (SPrep a + 1) + 1 := Nat.add_le_add_right hMid 1
          _ ≤ cPrep * (qPrep.eval x + 1) + 1 := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left cPrep
              (Nat.add_le_add_right hSPrep 1)) 1
          _ ≤ (cPrep + 1) * (qPrep.eval x + 1) := by nlinarith
      calc
        x + (encShadowAliceRawData p).length ≤
            x + (cPrep + 1) * (qPrep.eval x + 1) := by omega
        _ = qArg.eval x := by
          simp [qArg, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_X, Polynomial.eval_one]
    have hpInput : p.1 = (w, (s, ev)) := rfl
    have hAssembleAtPrep : TAssemble p + SAssemble p ≤
        qAssemble.eval
          (x + (encShadowAliceRawData p).length) :=
      hAssembleBound m C_N d n r s ev p hpInput
    have hAssemble' : TAssemble p + SAssemble p ≤
        (qAssemble.comp qArg).eval x := by
      rw [Polynomial.eval_comp]
      exact hAssembleAtPrep.trans (Polynomial.eval_mono qAssemble hMidPlus)
    change TPrep a + TAssemble p + (SPrep a + SAssemble p) ≤ qR.eval x
    calc
      TPrep a + TAssemble p + (SPrep a + SAssemble p) ≤
          qPrep.eval x + (qAssemble.comp qArg).eval x := by omega
      _ = qR.eval x := by simp [qR, Polynomial.eval_add]

private def shadowAliceGlueRows
    (P : Cslib.Crypto.MachineProtocol)
    (inp : List Bool × (ShadowState × Option Bool)) : List (List Bool) :=
  let w := inp.1
  let s := inp.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let rest := dα.2
  let κ := s.κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * s.nBin.size
  let sA := P.coinsA κ
  let masksFlat := rest.drop (sA ^ 2 + sA)
  Cslib.BitString.listRows ℓ keyL masksFlat

private def shadowAliceGlueRowsParse
    (inp : List Bool × (ShadowState × Option Bool)) :
    ℕ × (List Bool × (ShadowState × Option Bool)) :=
  let w := inp.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  (dc.1.foldr Nat.bit 0, (dα.2, inp.2))

private def shadowAliceGlueRowsOfParsed
    (P : Cslib.Crypto.MachineProtocol)
    (p : ℕ × (List Bool × (ShadowState × Option Bool))) : List (List Bool) :=
  let C_N := p.1
  let rest := p.2.1
  let s := p.2.2.1
  let ℓ := (C_N + 3) * s.nBin.size
  let keyL := P.keyLen s.κ
  let sA := P.coinsA s.κ
  let masksFlat := rest.drop (sA ^ 2 + sA)
  Cslib.BitString.listRows ℓ keyL masksFlat

/-- For
`shadowAliceGlueRows_computableInO`: decode the five
self-delimited header fields, convert the second field to its unary value, and retain the mask
remainder and activation payload within the charged input measure. -/
private theorem shadowAliceGlueRowsParse_computableInO
    : ∃ (q : Polynomial ℕ) (T S :
        (List Bool × (ShadowState × Option Bool)) → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowAliceGlueRowsParse
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))) T S ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        T (w, (s, ev)) + S (w, (s, ev)) ≤
          q.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  let encPayload := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encPayload
  let encTail := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encPayload
  let encBinary := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat encTail
  let encParsed := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encTail
  let d₁ : List Bool → List Bool × List Bool := decodeSelfDelimiting
  let d₂ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₁ w).2
  let d₃ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₂ w).2
  let d₄ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₃ w).2
  let d₅ : List Bool → List Bool × List Bool := fun w => decodeSelfDelimiting (d₄ w).2
  let parseBin : (List Bool × (ShadowState × Option Bool)) →
      ℕ × (List Bool × (ShadowState × Option Bool)) := fun inp =>
    (Turing.MultiTapeTM.ofBits ((d₂ inp.1).1), ((d₅ inp.1).2, inp.2))
  let parse :=
    shadowAliceGlueRowsParse
  have hDec : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  have hW : Turing.MultiTapeTM.ComputableInPolyTime Prod.fst encInput
      Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits encPayload
  have hD₁ : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => d₁ inp.1)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits) := by
    simpa [d₁, Function.comp_def] using hDec.comp hW
  have hD₂ : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => d₂ inp.1)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits) := by
    simpa [d₂, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₁)
  have hD₃ : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => d₃ inp.1)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits) := by
    simpa [d₃, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂)
  have hD₄ : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => d₄ inp.1)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits) := by
    simpa [d₄, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₃)
  have hD₅ : Turing.MultiTapeTM.ComputableInPolyTime (fun inp => d₅ inp.1)
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits) := by
    simpa [d₅, Function.comp_def] using hDec.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₄)
  have hCBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => (d₂ inp.1).1) encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => (d₅ inp.1).2) encInput Turing.MultiTapeTM.encBits := by
    simpa [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₅
  have hPayload : Turing.MultiTapeTM.ComputableInPolyTime Prod.snd encInput encPayload := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits encPayload
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp => Turing.MultiTapeTM.ofBits ((d₂ inp.1).1)) encInput
      Turing.MultiTapeTM.encNat := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hCBits
  have hBinary : Turing.MultiTapeTM.ComputableInPolyTime parseBin encInput encBinary := by
    dsimp [parseBin, encBinary, encTail]
    exact hValue.prod (hRest.prod hPayload)
  have hParseEq (inp : List Bool × (ShadowState × Option Bool)) :
      parse inp = parseBin inp := by
    rfl
  obtain ⟨dBin, eBin, hBinDegree⟩ := hBinary.exists_degree
  have hBinO := hBinDegree.inO
  obtain ⟨cBin, hBinLength⟩ := hBinO.length_le
  let binCost : (List Bool × (ShadowState × Option Bool)) → ℕ := fun inp =>
    ((encInput inp).length + 1) ^ dBin
  let convCost : (ℕ × (List Bool × (ShadowState × Option Bool))) → ℕ := fun z =>
    ((encBinary z).length + z.1) + (encBinary z).length
  let TParse : (List Bool × (ShadowState × Option Bool)) → ℕ := fun inp =>
    binCost inp + convCost (parseBin inp)
  let SParse : (List Bool × (ShadowState × Option Bool)) → ℕ := fun inp =>
    binCost inp + convCost (parseBin inp)
  have hFirstBin : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × (List Bool × (ShadowState × Option Bool)) => z.1)
      encBinary Turing.MultiTapeTM.encNat
      (fun z => (encBinary z).length) (fun z => (encBinary z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fst Turing.MultiTapeTM.encNat encTail
  have hFirstUnary : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × (List Bool × (ShadowState × Option Bool)) => z.1)
      encBinary Turing.MultiTapeTM.encUnary
      (fun z => (encBinary z).length + z.1)
      (fun z => (encBinary z).length + z.1) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hFirstBin
  have hTail : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × (List Bool × (ShadowState × Option Bool)) => z.2)
      encBinary encTail (fun z => (encBinary z).length) (fun z => (encBinary z).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.snd Turing.MultiTapeTM.encNat encTail
  have hConvert : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : ℕ × (List Bool × (ShadowState × Option Bool)) => z)
      encBinary encParsed convCost convCost := by
    have hPair := hFirstUnary.prod hTail
    exact hPair.of_enc_eq fun z => by cases z with | mk a b => rfl
  have hParseBin : Turing.MultiTapeTM.ComputableInOWithOutput parseBin encInput encParsed
      TParse SParse := by
    simpa [TParse, SParse, binCost, convCost, Function.comp_def, Nat.add_assoc] using
      hConvert.comp hBinO
  have hParseCert : Turing.MultiTapeTM.ComputableInOWithOutput parse encInput encParsed
      TParse SParse := by
    apply hParseBin.of_enc_eq
    intro inp
    exact congrArg encParsed (hParseEq inp)
  let qParse : Polynomial ℕ := Polynomial.C (4 + 12 * (cBin + 1) * 5 ^ dBin) *
    (Polynomial.X + 1) ^ (dBin + 1)
  refine ⟨qParse, TParse, SParse, hParseCert, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let inp := (w, (s, ev))
  let x := s.κ + C_N + w.length + (encShadowState s).length
  let z := parseBin inp
  have hFirst : z.1 = C_N := by
    simp [z, inp, w, parseBin, d₁, d₂, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append]
  have hInputFormula : (encInput inp).length =
      2 * inp.1.length + 2 * (encShadowState inp.2.1).length +
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool inp.2.2).length + 2 := by
    simp only [encInput, encPayload, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encBits_apply]
    omega
  have hOptionLen :
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length ≤ 2 := by
    cases ev <;> simp [Turing.MultiTapeTM.encSilentOption_none,
      Turing.MultiTapeTM.encSilentOption_some, Turing.MultiTapeTM.encBool_apply]
  have hInputLength : (encInput inp).length + 1 ≤ 5 * (x + 1) := by
    rw [hInputFormula]
    simp only [inp]
    omega
  have hBinCost : binCost inp = ((encInput inp).length + 1) ^ dBin := by
    rfl
  have hOut : (encBinary z).length ≤ cBin * (binCost inp + 1) := by
    simpa [z, TParse, SParse, binCost] using hBinLength inp
  have hConv : convCost z ≤ C_N + 2 * (cBin * (binCost inp + 1)) := by
    dsimp [convCost]
    rw [hFirst]
    have hOutZ : (encBinary z).length ≤ cBin * (binCost inp + 1) := hOut
    omega
  have hBinBound : binCost inp ≤ 5 ^ dBin * (x + 1) ^ dBin := by
    rw [hBinCost]
    calc
      _ ≤ (5 * (x + 1)) ^ dBin := Nat.pow_le_pow_left hInputLength dBin
      _ = 5 ^ dBin * (x + 1) ^ dBin := by rw [Nat.mul_pow]
  have hPow : binCost inp ≤ 5 ^ dBin * (x + 1) ^ (dBin + 1) := by
    calc
      _ ≤ 5 ^ dBin * (x + 1) ^ dBin := hBinBound
      _ ≤ 5 ^ dBin * (x + 1) ^ (dBin + 1) := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hR : x ≤ (x + 1) ^ (dBin + 1) := by
    calc
      x ≤ x + 1 := Nat.le_succ x
      _ = (x + 1) ^ 1 := by simp
      _ ≤ (x + 1) ^ (dBin + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPos : 1 ≤ (x + 1) ^ (dBin + 1) := Nat.one_le_pow _ _ (by omega)
  have hKPos : 1 ≤ 5 ^ dBin := Nat.one_le_pow _ _ (by decide)
  have hUnit : 1 ≤ 5 ^ dBin * (x + 1) ^ (dBin + 1) := by
    calc
      1 ≤ (x + 1) ^ (dBin + 1) := hPos
      _ ≤ 5 ^ dBin * (x + 1) ^ (dBin + 1) := by
        simpa only [Nat.one_mul] using
          Nat.mul_le_mul_right ((x + 1) ^ (dBin + 1)) hKPos
  have hPowPlus : binCost inp + 1 ≤
      2 * (5 ^ dBin * (x + 1) ^ (dBin + 1)) := by omega
  have hConvMul := Nat.mul_le_mul_left cBin hPowPlus
  have hConvTight : convCost z ≤ C_N + 4 * cBin * (5 ^ dBin * (x + 1) ^ (dBin + 1)) := by
    calc
      convCost z ≤ C_N + 2 * (cBin * (binCost inp + 1)) := hConv
      _ ≤ C_N + 2 * (cBin * (2 * (5 ^ dBin * (x + 1) ^ (dBin + 1)))) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hConvMul) C_N
      _ = C_N + 4 * cBin * (5 ^ dBin * (x + 1) ^ (dBin + 1)) := by ring
  have hC : C_N ≤ x := by dsimp [x]; omega
  have hBound : TParse inp + SParse inp ≤
      (4 + 12 * (cBin + 1) * 5 ^ dBin) * (x + 1) ^ (dBin + 1) := by
    dsimp [TParse, SParse]
    nlinarith [hConvTight, hPow, hR, hC]
  have hEval : qParse.eval x =
      (4 + 12 * (cBin + 1) * 5 ^ dBin) * (x + 1) ^ (dBin + 1) := by
    simp [qParse, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc
    TParse inp + SParse inp ≤
        (4 + 12 * (cBin + 1) * 5 ^ dBin) * (x + 1) ^ (dBin + 1) := hBound
    _ = qParse.eval x := hEval.symm
    _ = qParse.eval (s.κ + C_N + w.length + (encShadowState s).length) := by rfl

/-- For
`shadowAliceGlueRows_computableInO`: compute the
polynomial protocol width, the Goldreich--Levin row count, and the mask slice from a parsed unary
header, then assemble the rows with a bound polynomial in that parsed input's encoding length. -/
private theorem shadowAliceGlueRowsOfParsed_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (q : Polynomial ℕ) (T S :
        (ℕ × (List Bool × (ShadowState × Option Bool))) → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowAliceGlueRowsOfParsed P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) T S ∧
      ∀ (C_N : ℕ) (rest : List Bool) (s : ShadowState) (ev : Option Bool),
        T (C_N, (rest, (s, ev))) + S (C_N, (rest, (s, ev))) ≤
          q.eval ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
            (C_N, (rest, (s, ev)))).length) := by
  let encParsed := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let parsed : ℕ × (List Bool × (ShadowState × Option Bool)) → ℕ := fun p => p.1
  let rest : ℕ × (List Bool × (ShadowState × Option Bool)) → List Bool := fun p => p.2.1
  let state : ℕ × (List Bool × (ShadowState × Option Bool)) → ShadowState :=
    fun p => p.2.2.1
  let keyL := fun p => P.keyLen (state p).κ
  let rowCount := fun p => (parsed p + 3) * (state p).nBin.size
  let skip := fun p => (P.coinsA (state p).κ) ^ 2 + P.coinsA (state p).κ
  let masks := fun p => (rest p).drop (skip p)
  have hParsed : Turing.MultiTapeTM.ComputableInPolyTime parsed encParsed
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime rest encParsed
      Turing.MultiTapeTM.encBits := by
    fun_prop
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun p => (state p).κ) encParsed
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hKey : Turing.MultiTapeTM.ComputableInPolyTime keyL encParsed
      Turing.MultiTapeTM.encUnary := by
    exact (Cslib.Crypto.MachineProtocol.computableInPolyTime_keyLen hP).comp hκ
  have hCoins : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => P.coinsA (state p).κ) encParsed Turing.MultiTapeTM.encUnary :=
    hP.2.1.comp hκ
  have hNBin : Turing.MultiTapeTM.ComputableInPolyTime (fun p => (state p).nBin)
      encParsed Turing.MultiTapeTM.encNat := by
    fun_prop
  have hNSize : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => (state p).nBin.size) encParsed Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp hNBin
  have hRowCount : Turing.MultiTapeTM.ComputableInPolyTime rowCount encParsed
      Turing.MultiTapeTM.encUnary := by
    dsimp [rowCount, parsed, state]
    exact (hParsed.unary_add' (Turing.MultiTapeTM.ComputableInPolyTime.const 3)).unary_mul'
      hNSize
  have hSkip : Turing.MultiTapeTM.ComputableInPolyTime skip encParsed
      Turing.MultiTapeTM.encUnary := by
    simpa [skip, state, Nat.pow_two] using (hCoins.unary_mul' hCoins).unary_add' hCoins
  have hMasks : Turing.MultiTapeTM.ComputableInPolyTime masks encParsed
      Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hRest hSkip
  have hRowsPoly : Turing.MultiTapeTM.ComputableInPolyTime
      (shadowAliceGlueRowsOfParsed P)
      encParsed encRows := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => Cslib.BitString.listRows (rowCount p) (keyL p) (masks p)) encParsed encRows
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsRowsWithInput hRowCount hKey hMasks
  obtain ⟨T, S, hT, hS, hComp⟩ := hRowsPoly.exists_computableInO
  obtain ⟨cT, dT, hTBound⟩ := hT.exists_le
  obtain ⟨cS, dS, hSBound⟩ := hS.exists_le
  let q := Polynomial.C cT * (Polynomial.X + 1) ^ dT +
    Polynomial.C cS * (Polynomial.X + 1) ^ dS
  refine ⟨q, T, S, hComp, ?_⟩
  intro C_N rest s ev
  let p := (C_N, (rest, (s, ev)))
  have hTime := hTBound p
  have hSpace := hSBound p
  calc
    T p + S p ≤ cT * ((encParsed p).length + 1) ^ dT +
        cS * ((encParsed p).length + 1) ^ dS := Nat.add_le_add hTime hSpace
    _ = q.eval ((encParsed p).length) := by
      simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]

/-- Applies the activation glue to a party action, replacing a halted key by its
Goldreich–Levin bit string when the activation flag is true. -/
def shadowAliceActGlueApply
    (p : List (List Bool) × (ShadowState × (PartyAct × Bool))) :
    ShadowState × (PartyAct × Bool) :=
  let y := p.2
  match y.2.1, y.2.2 with
  | .halt k, true => (y.1, (.halt (Cslib.Crypto.glBits k p.1), true))
  | _, _ => y

/-- For `shadowAliceActGlue_computableInO`:
compute the Goldreich–Levin mask rows from the activation input. This isolates decoding the
charged header, determining the polynomial key width, slicing the masks and assembling the rows;
its resource bound is in the same charged measure as the glue theorem. -/
private theorem shadowAliceGlueRows_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (qR : Polynomial ℕ),
      ∃ TR SR, Turing.MultiTapeTM.ComputableInOWithOutput
        (shadowAliceGlueRows P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) TR SR ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TR (w, (s, ev)) + SR (w, (s, ev)) ≤
          qR.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  obtain ⟨qP, TP, SP, hParse, hParseBound⟩ :=
    shadowAliceGlueRowsParse_computableInO
  obtain ⟨qRows, TRows, SRows, hRows, hRowsBound⟩ :=
    shadowAliceGlueRowsOfParsed_computableInO
      hP
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encParsed := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let parse := shadowAliceGlueRowsParse
  let rowsFromParsed :=
    shadowAliceGlueRowsOfParsed P
  let T : (List Bool × (ShadowState × Option Bool)) → ℕ :=
    fun inp => TP inp + TRows (parse inp)
  let S : (List Bool × (ShadowState × Option Bool)) → ℕ :=
    fun inp => SP inp + SRows (parse inp)
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput (rowsFromParsed ∘ parse)
      encInput encRows T S := by
    simpa [T, S, Function.comp_def, encInput, encParsed, encRows, parse, rowsFromParsed]
      using hRows.comp hParse
  have hEq : (fun inp => rowsFromParsed (parse inp)) =
      shadowAliceGlueRows P := by
    funext inp
    dsimp [rowsFromParsed, parse,
      shadowAliceGlueRowsParse,
      shadowAliceGlueRowsOfParsed,
      shadowAliceGlueRows]
  have hCert : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceGlueRows P)
      encInput encRows T S := by
    apply hComp.of_enc_eq
    intro inp
    exact congrArg encRows (congrFun hEq inp).symm
  obtain ⟨cParsed, hParsedLength⟩ := hParse.length_le
  let qArg : Polynomial ℕ := Polynomial.C cParsed * (qP + 1)
  let qR : Polynomial ℕ := qP + qRows.comp qArg
  refine ⟨qR, T, S, hCert, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let inp := (w, (s, ev))
  let mid := parse inp
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hParseAt : TP inp + SP inp ≤ qP.eval x := by
    simpa [inp, w, x] using hParseBound m C_N d n r s ev
  have hSpace : SP inp ≤ qP.eval x := by omega
  have hMidLength : (encParsed mid).length ≤ cParsed * (qP.eval x + 1) := by
    calc
      _ ≤ cParsed * (SP inp + 1) := hParsedLength inp
      _ ≤ cParsed * (qP.eval x + 1) :=
        Nat.mul_le_mul_left cParsed (by omega)
  have hArgEval : qArg.eval x = cParsed * (qP.eval x + 1) := by
    simp [qArg, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one]
  have hMidArg : (encParsed mid).length ≤ qArg.eval x := by
    rw [hArgEval]
    exact hMidLength
  have hRowsAt : TRows mid + SRows mid ≤ qRows.eval (encParsed mid).length := by
    simpa [mid, encParsed, parse] using
      hRowsBound mid.1 mid.2.1 mid.2.2.1 mid.2.2.2
  have hRows' : TRows mid + SRows mid ≤ (qRows.comp qArg).eval x := by
    rw [Polynomial.eval_comp]
    exact hRowsAt.trans (Polynomial.monotone_eval qRows hMidArg)
  have hRowsOnInput : TRows (parse inp) + SRows (parse inp) ≤
      (qRows.comp qArg).eval x := by
    simpa [mid] using hRows'
  have hEval : qR.eval x = qP.eval x + (qRows.comp qArg).eval x := by
    simp [qR, Polynomial.eval_add]
  dsimp [T, S]
  calc
    TP inp + TRows (parse inp) + (SP inp + SRows (parse inp)) ≤
        qP.eval x + (qRows.comp qArg).eval x := by
      omega
    _ = qR.eval x := hEval.symm

/-- For `shadowAliceActGlueApply_computableInPolyTime`:
compute `glBits` for a key and its supplied row list, and encode the resulting bits as a halt
action. -/
private theorem glBitsHalt_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × List (List Bool) =>
        PartyAct.halt (Cslib.Crypto.glBits p.1 p.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)) encPartyAct := by
  exact Cslib.Kolmogorov.computableInPolyTime_partyActHalt
    Cslib.Crypto.computableInPolyTime_glBits

/-- For `shadowAliceActGlue_computableInO`:
apply `glBits` to a supplied row list when the action is a marked halt, and copy every other
action unchanged. The decoding and construction of the Goldreich–Levin rows are handled by the
preceding step. -/
theorem shadowAliceActGlueApply_computableInPolyTime :
    Turing.MultiTapeTM.ComputableInPolyTime
      shadowAliceActGlueApply
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) := by
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encActFlag := Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool
  let encStateActFlag := Turing.MultiTapeTM.encProd encShadowState encActFlag
  let encInput := Turing.MultiTapeTM.encProd encRows encStateActFlag
  let α := List (List Bool) × (ShadowState × (PartyAct × Bool))
  have hRest : Turing.MultiTapeTM.ComputableInPolyTime Prod.snd encInput encStateActFlag :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encRows encStateActFlag
  have hState : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α => p.2.1)
      encInput encShadowState := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encShadowState encActFlag).comp hRest
  have hActFlag : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α => p.2.2)
      encInput encActFlag := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd encShadowState encActFlag).comp hRest
  have hAction : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α => p.2.2.1)
      encInput encPartyAct := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encPartyAct Turing.MultiTapeTM.encBool).comp
      hActFlag
  have hFlag : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α => p.2.2.2)
      encInput Turing.MultiTapeTM.encBool := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd encPartyAct Turing.MultiTapeTM.encBool).comp
      hActFlag
  have hActCode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : PartyAct => encPartyAct a) encPartyAct Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.id' :
      Turing.MultiTapeTM.ComputableInPolyTime id encPartyAct encPartyAct).of_enc_eq
        (encD := Turing.MultiTapeTM.encBits) (g := fun a => encPartyAct a) (by intro a; rfl)
  let rawHalt : List Bool → Option (List Bool) := fun w =>
    if !w.getD 0 true && w.getD 1 false then some (w.drop 2) else none
  have hRawHalt : Turing.MultiTapeTM.ComputableInPolyTime rawHalt
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    dsimp [rawHalt]
    fun_prop
  have hHaltOut : Turing.MultiTapeTM.ComputableInPolyTime PartyAct.haltOut? encPartyAct
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) := by
    have h := hRawHalt.comp hActCode
    refine h.of_enc_eq
      (encD := Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits)
      (g := PartyAct.haltOut?) ?_
    intro a
    cases a <;> simp [rawHalt, encPartyAct, encPartyActFun, PartyAct.haltOut?]
  have hKeyOpt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α => PartyAct.haltOut? p.2.2.1) encInput
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits) :=
    hHaltOut.comp hAction
  have hRowsBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => z.1.1) (Turing.MultiTapeTM.encProd encInput
        Turing.MultiTapeTM.encBits) encRows := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encRows encStateActFlag).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encInput Turing.MultiTapeTM.encBits)
  have hKeyBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => z.2) (Turing.MultiTapeTM.encProd encInput
        Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encInput Turing.MultiTapeTM.encBits
  have hGlInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => (z.2, z.1.1))
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encRows) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hKeyBody hRowsBody
  have hHaltGl : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => PartyAct.halt (Cslib.Crypto.glBits z.2 z.1.1))
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits) encPartyAct := by
    exact glBitsHalt_computableInPolyTime.comp
      hGlInput
  have hFlagBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => z.1.2.2.2)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    exact hFlag.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encInput
      Turing.MultiTapeTM.encBits)
  have hActionBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool => z.1.2.2.1)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits) encPartyAct := by
    exact hAction.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encInput
      Turing.MultiTapeTM.encBits)
  have hBody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : α × List Bool =>
        if z.1.2.2.2 then PartyAct.halt (Cslib.Crypto.glBits z.2 z.1.1)
        else z.1.2.2.1)
      (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits) encPartyAct := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite' hFlagBody hHaltGl hActionBody
  have hNewAction : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α => (PartyAct.haltOut? p.2.2.1).elim p.2.2.1
        (fun k => if p.2.2.2 then PartyAct.halt (Cslib.Crypto.glBits k p.1)
          else p.2.2.1)) encInput encPartyAct := by
    exact hKeyOpt.optionElimWithInput hAction
      (body := fun p k => if p.2.2.2 then PartyAct.halt (Cslib.Crypto.glBits k p.1)
        else p.2.2.1) hBody
  have hOutput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α => (p.2.1, ( (PartyAct.haltOut? p.2.2.1).elim p.2.2.1
        (fun k => if p.2.2.2 then PartyAct.halt (Cslib.Crypto.glBits k p.1)
          else p.2.2.1), p.2.2.2))) encInput encStateActFlag := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hState (hNewAction.prod hFlag)
  have hEq : (fun p : α => (p.2.1, ((PartyAct.haltOut? p.2.2.1).elim p.2.2.1
      (fun k => if p.2.2.2 then PartyAct.halt (Cslib.Crypto.glBits k p.1)
        else p.2.2.1), p.2.2.2))) =
      shadowAliceActGlueApply := by
    funext p
    rcases p with ⟨rows, ⟨s, ⟨act, marked⟩⟩⟩
    cases act <;> cases marked <;>
      simp [shadowAliceActGlueApply,
        PartyAct.haltOut?]
  rw [← hEq]
  exact hOutput

/-- For `shadowAliceActGlue_computableInO`:
compose a polynomial-time postprocessing with an input computation whose time and space are
polynomially bounded on the charged family. The encoded intermediate output is charged by the
input computation's `ComputableInOWithOutput` certificate. -/
theorem computableInO_compose_computableInPolyTime
    {α β γ ι : Type} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {f : β → γ} {g : α → β} {T S : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encMid encOut)
    (hg : Turing.MultiTapeTM.ComputableInOWithOutput g encIn encMid T S)
    (family : ι → α) (μ : ι → ℕ) (p : Polynomial ℕ)
    (hBound : ∀ i, T (family i) + S (family i) ≤ p.eval (μ i)) :
    ∃ (q : Polynomial ℕ) (TF SF : α → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput (f ∘ g) encIn encOut TF SF ∧
      ∀ i, TF (family i) + SF (family i) ≤ q.eval (μ i) := by
  obtain ⟨d, _, hdeg⟩ := hf.exists_degree
  obtain ⟨c, hlen⟩ := hg.length_le
  let q := p + Polynomial.C 2 * (Polynomial.C (c + 1) * (p + 1)) ^ d
  let TF : α → ℕ := fun a => T a + ((encMid (g a)).length + 1) ^ d
  let SF : α → ℕ := fun a => S a + ((encMid (g a)).length + 1) ^ d
  have hcomp : Turing.MultiTapeTM.ComputableInOWithOutput (f ∘ g) encIn encOut TF SF := by
    simpa [TF, SF] using hdeg.inO.comp hg
  refine ⟨q, TF, SF, hcomp, ?_⟩
  intro i
  have hPBound := hBound i
  have hS : S (family i) ≤ p.eval (μ i) := by omega
  have hmid : (encMid (g (family i))).length ≤ c * (S (family i) + 1) := hlen _
  have hmid' : (encMid (g (family i))).length + 1 ≤
      (c + 1) * (p.eval (μ i) + 1) := by
    calc
      _ ≤ c * (S (family i) + 1) + 1 := Nat.add_le_add_right hmid 1
      _ ≤ c * (p.eval (μ i) + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left c (by omega)) 1
      _ ≤ c * (p.eval (μ i) + 1) + (p.eval (μ i) + 1) := by omega
      _ = (c + 1) * (p.eval (μ i) + 1) := by rw [Nat.add_mul, Nat.one_mul]
  have hpow := Nat.pow_le_pow_left hmid' d
  dsimp [TF, SF]
  rw [show q.eval (μ i) = p.eval (μ i) +
      2 * ((c + 1) * (p.eval (μ i) + 1)) ^ d by
        simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_one]]
  omega

/-- For `shadowAliceActCore_computableInO`:
compile the Goldreich-Levin glue on the input together with the raw core output: decode `C_N`
and `rest` from `w`, compute `ℓ = (C_N + 3) |n|` and `keyL` (polynomial in `κ`), slice `masksFlat`,
build `listRows ℓ keyL masksFlat` and apply `glBits` (polynomial time,
`computableInPolyTime_glBits`). The bound is polynomial in the charged measure plus the encoded
length of the raw core output (which contains the key `k`). -/
private theorem shadowAliceActGlue_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ (qG : Polynomial ℕ),
      ∃ TG SG, Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : (List Bool × (ShadowState × Option Bool)) × (ShadowState × (PartyAct × Bool)) =>
        shadowAliceActGlue P p.1 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TG SG ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool)
        (y : ShadowState × (PartyAct × Bool)),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TG ((w, (s, ev)), y) + SG ((w, (s, ev)), y) ≤
          qG.eval (s.κ + C_N + w.length + (encShadowState s).length +
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool) y).length) := by
  obtain ⟨qR, TR, SR, hRows, hRowsBound⟩ :=
    shadowAliceGlueRows_computableInO hP
  let encActivation := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encOutput := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encRows := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits
  let encInput := Turing.MultiTapeTM.encProd encActivation encOutput
  let encMiddle := Turing.MultiTapeTM.encProd encRows encOutput
  let rows := shadowAliceGlueRows P
  let apply := shadowAliceActGlueApply
  let pairMap : (List Bool × (ShadowState × Option Bool)) ×
      (ShadowState × (PartyAct × Bool)) → List (List Bool) ×
        (ShadowState × (PartyAct × Bool)) := fun p => (rows p.1, p.2)
  let Tpair := fun p : (List Bool × (ShadowState × Option Bool)) ×
      (ShadowState × (PartyAct × Bool)) =>
    (encInput p).length + TR p.1 + (encInput p).length
  let Spair := fun p : (List Bool × (ShadowState × Option Bool)) ×
      (ShadowState × (PartyAct × Bool)) =>
    (encInput p).length + SR p.1 + (encInput p).length
  have hFst : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst encInput encActivation
      (fun p => (encInput p).length) (fun p => (encInput p).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fst encActivation encOutput
  have hRowsOnPair : Turing.MultiTapeTM.ComputableInOWithOutput (fun p => rows p.1)
      encInput encRows (fun p => (encInput p).length + TR p.1)
      (fun p => (encInput p).length + SR p.1) := by
    simpa [rows, Function.comp_def] using hRows.comp hFst
  have hSnd : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd encInput encOutput
      (fun p => (encInput p).length) (fun p => (encInput p).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.snd encActivation encOutput
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput pairMap encInput encMiddle
      Tpair Spair := by
    simpa [pairMap, Tpair, Spair] using hRowsOnPair.prod hSnd
  have hApply :=
    shadowAliceActGlueApply_computableInPolyTime
  let indices := ℕ × ℕ × ℕ × ℕ × List Bool × ShadowState × Option Bool ×
    (ShadowState × (PartyAct × Bool))
  let family : indices →
      (List Bool × (ShadowState × Option Bool)) ×
        (ShadowState × (PartyAct × Bool)) := fun ⟨m, C_N, d, n, r, s, ev, y⟩ =>
    ((sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r, (s, ev)), y)
  let measure : indices → ℕ := fun ⟨m, C_N, d, n, r, s, ev, y⟩ =>
    s.κ + C_N + (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length +
      (encShadowState s).length + (encOutput y).length
  let qPair : Polynomial ℕ := qR + Polynomial.C 44 * (Polynomial.X + Polynomial.C 1)
  have hFamilyBound : ∀ i, Tpair (family i) + Spair (family i) ≤
      qPair.eval (measure i) := by
    intro i
    rcases i with ⟨m, C_N, d, n, r, s, ev, y⟩
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    let inp := (w, (s, ev))
    let z := (inp, y)
    let x := s.κ + C_N + w.length + (encShadowState s).length
    have hRowsCost := hRowsBound m C_N d n r s ev
    have hInputFormula : (encActivation inp).length =
        2 * inp.1.length + 2 * (encShadowState inp.2.1).length +
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool inp.2.2).length + 2 := by
      simp only [encActivation, Turing.MultiTapeTM.length_encProd,
        Turing.MultiTapeTM.encBits_apply]
      omega
    have hOptionLen :
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length ≤ 2 := by
      cases ev <;> simp [Turing.MultiTapeTM.encSilentOption_none,
        Turing.MultiTapeTM.encSilentOption_some, Turing.MultiTapeTM.encBool_apply]
    have hInputCost : (encActivation inp).length ≤ 5 * (x + 1) := by
      rw [hInputFormula]
      simp only [inp]
      omega
    have hFullInput : (encInput z).length ≤ 11 * (measure ⟨m, C_N, d, n, r, s, ev, y⟩ + 1) := by
      change (encInput (inp, y)).length ≤
        11 * (measure ⟨m, C_N, d, n, r, s, ev, y⟩ + 1)
      have hMeasure : measure ⟨m, C_N, d, n, r, s, ev, y⟩ =
          x + (encOutput y).length := by
        rfl
      rw [show (encInput (inp, y)).length =
        2 * (encActivation inp).length + 1 + (encOutput y).length by
          simp only [encInput, Turing.MultiTapeTM.length_encProd]]
      rw [hMeasure]
      omega
    have hFullInput' : (encInput (inp, y)).length ≤
        11 * (measure ⟨m, C_N, d, n, r, s, ev, y⟩ + 1) := by
      simpa only [z] using hFullInput
    have hx : x ≤ measure ⟨m, C_N, d, n, r, s, ev, y⟩ := by
      change x ≤ x + (encOutput y).length
      exact Nat.le_add_right _ _
    have hmono : qR.eval x ≤ qR.eval (measure ⟨m, C_N, d, n, r, s, ev, y⟩) :=
      Polynomial.monotone_eval qR hx
    have hRowsCost' : TR inp + SR inp ≤ qR.eval x := by
      simpa only [w, inp] using hRowsCost
    have hRowsCostZ : TR z.1 + SR z.1 ≤ qR.eval x := by
      simpa only [z] using hRowsCost'
    have hFullInputZ : (encInput z).length ≤
        11 * (measure ⟨m, C_N, d, n, r, s, ev, y⟩ + 1) := hFullInput
    have hPairCost : Tpair z + Spair z ≤
        qR.eval x + 44 * (measure ⟨m, C_N, d, n, r, s, ev, y⟩ + 1) := by
      dsimp [Tpair, Spair]
      omega
    have hEval : qPair.eval (measure ⟨m, C_N, d, n, r, s, ev, y⟩) =
        qR.eval (measure ⟨m, C_N, d, n, r, s, ev, y⟩) +
          44 * (measure ⟨m, C_N, d, n, r, s, ev, y⟩ + 1) := by
      simp [qPair]
    simpa [family, w, inp, z] using
      (hPairCost.trans (by rw [hEval]; omega))
  obtain ⟨qG, TG, SG, hGlue, hGlueBound⟩ :=
    computableInO_compose_computableInPolyTime
      hApply hPair family measure qPair
      hFamilyBound
  have hGlueEq : (fun p :
        (List Bool × (ShadowState × Option Bool)) ×
          (ShadowState × (PartyAct × Bool)) => apply (pairMap p)) =
      (fun p => shadowAliceActGlue P p.1 p.2) := by
    funext p
    rfl
  have hCert : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : (List Bool × (ShadowState × Option Bool)) ×
        (ShadowState × (PartyAct × Bool)) =>
          shadowAliceActGlue P p.1 p.2)
      encInput encOutput TG SG := by
    rw [← hGlueEq]
    exact hGlue
  refine ⟨qG, TG, SG, ?_, ?_⟩
  · simpa [encInput, encActivation, encOutput] using hCert
  · intro m C_N d n r s ev y
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    have h := hGlueBound (m, C_N, d, n, r, s, ev, y)
    simpa [family, measure, encOutput, w] using h

/-- For `shadowAliceActCore_computableInO`: the
padding-free core is the raw core followed by the Goldreich-Levin glue (the finish branches are
exactly the marked `halt` outputs). -/
private theorem shadowAliceActCore_eq_glue_raw
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (z : List Bool × (ShadowState × Option Bool)) :
    shadowAliceActCore P D_P C_P z =
      shadowAliceActGlue P z
        (shadowAliceActRaw P D_P C_P z) := by
  obtain ⟨w, s, ev⟩ := z
  unfold shadowAliceActCore
    shadowAliceActRaw
    shadowAliceActGlue
  extract_lets w' s' ev' dm dc dd dn dα C_N d rest n κ sA sB msgL keyL ℓ M padBit padPairs a
    masksFlat T PA finG s₁ s₂ counted ctr evIn r kA kB finR
  split_ifs <;> first | rfl | generalize r.2 = x; cases x <;> simp [finG, finR]

/-- For `shadowAliceActCore_computableInO`: the
activation input's product encoding has length linear in the word and state encodings, hence
polynomial in the charged measure. -/
private theorem length_encActivationInput_le
    (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool) :
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
      (w, (s, ev))).length ≤
        5 * (s.κ + C_N + w.length + (encShadowState s).length + 1) := by
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  have hev : (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length ≤ 2 := by
    cases ev <;> simp [Turing.MultiTapeTM.encSilentOption_none,
      Turing.MultiTapeTM.encSilentOption_some, Turing.MultiTapeTM.encBool_apply]
  simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encBits_apply]
  omega

/-- For `shadowAliceStep_computableInO_charged`: compile the
activation control flow and inner party computations with a polynomial resource bound in the
charged measure, returning the final zero padding as a separate, explicitly marked operation. -/
private theorem shadowAliceActCore_computableInO
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qCore : Polynomial ℕ),
      ∃ TC SC, Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceActCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TC SC ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TC (w, (s, ev)) + SC (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length) := by
  obtain ⟨qR, TR, SR, hR, hRb⟩ :=
    shadowAliceActRaw_computableInO hP D_P C_P
  obtain ⟨qG, TG, SG, hG, hGb⟩ :=
    shadowAliceActGlue_computableInO hP
  obtain ⟨cR, hcR⟩ := hR.length_le
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let raw := shadowAliceActRaw P D_P C_P
  have hPair := (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := encIn)).prod hR
  have hComp := hG.comp hPair
  have hEq : (fun p : (List Bool × (ShadowState × Option Bool)) ×
        (ShadowState × (PartyAct × Bool)) =>
        shadowAliceActGlue P p.1 p.2) ∘
      (fun a => (a, raw a)) =
      shadowAliceActCore P D_P C_P := by
    funext z
    exact (shadowAliceActCore_eq_glue_raw
      P D_P C_P z).symm
  rw [hEq] at hComp
  let qCore : Polynomial ℕ :=
    Polynomial.C 10 * Polynomial.X + Polynomial.C 10 + qR +
      qG.comp (Polynomial.X + Polynomial.C cR * (qR + 1))
  refine ⟨qCore, _, _, hComp, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hIn := length_encActivationInput_le
    m C_N d n r s ev
  have hR' := hRb m C_N d n r s ev
  have hG' := hGb m C_N d n r s ev (raw (w, (s, ev)))
  have hlen : (encOut (raw (w, (s, ev)))).length ≤ cR * (qR.eval x + 1) := by
    refine (hcR (w, (s, ev))).trans (Nat.mul_le_mul_left _ ?_)
    have : SR (w, (s, ev)) ≤ qR.eval x := by simp only [w, x] at hR' ⊢; omega
    omega
  have hmono : qG.eval (x + (encOut (raw (w, (s, ev)))).length) ≤
      qG.eval (x + cR * (qR.eval x + 1)) :=
    Polynomial.monotone_eval qG (by omega)
  have hEval : qCore.eval x = 10 * x + 10 + qR.eval x +
      qG.eval (x + cR * (qR.eval x + 1)) := by
    simp [qCore, Polynomial.eval_comp]
  have hid : (encIn (w, (s, ev))).length ≤ 5 * (x + 1) := hIn
  have hR2 : TR (w, (s, ev)) + SR (w, (s, ev)) ≤ qR.eval x := hR'
  have hTS : TG ((w, (s, ev)), raw (w, (s, ev))) + SG ((w, (s, ev)), raw (w, (s, ev))) ≤
      qG.eval (x + cR * (qR.eval x + 1)) := hG'.trans hmono
  change ((encIn (w, (s, ev))).length + TR (w, (s, ev)) +
      TG ((w, (s, ev)), raw (w, (s, ev)))) +
    ((encIn (w, (s, ev))).length + SR (w, (s, ev)) +
      SG ((w, (s, ev)), raw (w, (s, ev)))) ≤ qCore.eval x
  rw [hEval]
  omega

/-- For `shadowAliceActPad_core_eq_step`:
the padding wrapper preserves the state component of any marked activation core. -/
private theorem shadowAliceActPad_fst
    (inp : (List Bool × (ShadowState × Option Bool)) ×
      (ShadowState × (PartyAct × Bool))) :
    (shadowAliceActPad inp).1 = inp.2.1 := by
  rcases inp with ⟨z, result⟩
  rcases result with ⟨s', result⟩
  rcases result with ⟨act, addPadding⟩
  unfold shadowAliceActPad
  cases addPadding <;> cases act <;> rfl

/-- For `shadowAliceActPad_core_eq_step`:
the core and the original activation always return the same next shadow state. -/
private theorem shadowAliceActCore_fst_eq
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ z : List Bool × (ShadowState × Option Bool),
      (shadowAliceActCore P D_P C_P z).1 =
        (shadowAliceStep P D_P C_P z).1 := by
  intro z
  rcases z with ⟨w, s, ev⟩
  have fst_ite {α β : Type} {p : Prop} [Decidable p] (x y : α × β) :
      (if p then x else y).1 = if p then x.1 else y.1 := by
    by_cases hp : p <;> simp [hp]
  rw [shadowAliceStep.eq_1]
  unfold shadowAliceActCore
  extract_lets w1 s1 ev1 dm dc dd dn dα C_N d rest n κ sA sB msgL keyL ℓ M padBit
    padPairs a masksFlat T PA fin s₁ s₂ counted ctr evIn r k1 k2 fin2
  cases r.2 <;> simp [fst_ite]

/-- For `shadowAliceActPad_core_eq_step`:
when the core does not mark a key-output branch, its action is exactly the original action. -/
private theorem shadowAliceActCore_snd_eq_of_unmarked
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ z : List Bool × (ShadowState × Option Bool),
      (shadowAliceActCore P D_P C_P z).2.2 = false →
        (shadowAliceActCore P D_P C_P z).2.1 =
          (shadowAliceStep P D_P C_P z).2 := by
  intro z hUnmarked
  -- Branch by branch, the original activation is the deferred padding applied to the core.
  have hEq : ∀ a, shadowAliceStep P D_P C_P a =
      shadowAliceActPad
        (a, shadowAliceActCore P D_P C_P a) := by
    rintro ⟨w, s, ev⟩
    rw [shadowAliceStep.eq_1]
    unfold shadowAliceActCore shadowAliceActPad
    extract_lets w1 s1 ev1 dm dc dd dn dα C_N d rest n κ sA sB msgL keyL ℓ M padBit
      padPairs a masksFlat T PA fin s₁ s₂ counted ctr evIn r k1 k2 fin2 w3 s3 dm3 dc3
      dd3
    by_cases h0 : s₂.phase = 0
    · simp only [ite_eq_left h0]; rfl
    by_cases h1 : s₂.phase = 1
    · simp only [ite_eq_right h0, ite_eq_left h1]; rfl
    by_cases h2 : s₂.phase = 2
    · by_cases hc : ctr < msgL ∧ ctr % 2 = 0
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left hc]
        cases r.2 <;> rfl
      by_cases hc2 : ctr = msgL ∧ msgL % 2 = 0
      · by_cases hp : padBit = 1
        · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc,
            ite_eq_left hc2, ite_eq_left hp]; rfl
        · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc,
            ite_eq_left hc2, ite_eq_right hp]; rfl
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc,
          ite_eq_right hc2]; rfl
    · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; rfl
  rw [hEq z]
  -- With the flag `false`, the padding wrapper returns the core's action unchanged.
  generalize shadowAliceActCore P D_P C_P z = c at hUnmarked ⊢
  rcases c with ⟨s', act, flag⟩
  dsimp only at hUnmarked
  subst hUnmarked
  rfl

-- The nested conditional split needs extra heartbeats to normalize every output branch.
set_option maxHeartbeats 1600000 in
-- Needed to normalize the nested conditional branches.
/-- For `shadowAliceActPad_core_eq_step`:
when the core marks a key-output branch, deferred padding gives the original action. -/
private theorem shadowAliceActPad_snd_eq_of_marked
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ z : List Bool × (ShadowState × Option Bool),
      (shadowAliceActCore P D_P C_P z).2.2 = true →
        (shadowAliceActPad
          (z, shadowAliceActCore P D_P C_P z)).2 =
          (shadowAliceStep P D_P C_P z).2 := by
  intro z hMarked
  have hEq : ∀ a, shadowAliceStep P D_P C_P a =
      shadowAliceActPad
        (a, shadowAliceActCore P D_P C_P a) := by
    rintro ⟨w, s, ev⟩
    rw [shadowAliceStep.eq_1]
    unfold shadowAliceActCore shadowAliceActPad
    extract_lets w1 s1 ev1 dm dc dd dn dα C_N d rest n κ sA sB msgL keyL ℓ M padBit
      padPairs a masksFlat T PA fin s₁ s₂ counted ctr evIn r k1 k2 fin2 w3 s3 dm3 dc3
      dd3
    by_cases h0 : s₂.phase = 0
    · simp only [ite_eq_left h0]; rfl
    by_cases h1 : s₂.phase = 1
    · simp only [ite_eq_right h0, ite_eq_left h1]; rfl
    by_cases h2 : s₂.phase = 2
    · by_cases hc : ctr < msgL ∧ ctr % 2 = 0
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left hc]
        cases r.2 <;> rfl
      by_cases hc2 : ctr = msgL ∧ msgL % 2 = 0
      · by_cases hp : padBit = 1
        · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc,
            ite_eq_left hc2, ite_eq_left hp]; rfl
        · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc,
            ite_eq_left hc2, ite_eq_right hp]; rfl
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hc,
          ite_eq_right hc2]; rfl
    · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; rfl
  exact (congrArg Prod.snd (hEq z)).symm

/-- For `shadowAliceStep_computableInO_charged`: verify that
the marked activation core followed by its deferred padding is extensionally the original step,
including the unpadded `halt []` used when the inner party is stuck. -/
private theorem shadowAliceActPad_core_eq_step
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ z : List Bool × (ShadowState × Option Bool),
      shadowAliceActPad
        (z, shadowAliceActCore P D_P C_P z) =
          shadowAliceStep P D_P C_P z := by
  intro z
  have hState :=
    shadowAliceActCore_fst_eq
      (P := P) D_P C_P z
  have hPadState :
      (shadowAliceActPad
        (z, shadowAliceActCore P D_P C_P z)).1 =
          (shadowAliceActCore P D_P C_P z).1 := by
    exact shadowAliceActPad_fst
      (z, shadowAliceActCore P D_P C_P z)
  have hAction :
      (shadowAliceActPad
        (z, shadowAliceActCore P D_P C_P z)).2 =
          (shadowAliceStep P D_P C_P z).2 := by
    by_cases hFlag : (shadowAliceActCore P D_P C_P z).2.2 = true
    · exact shadowAliceActPad_snd_eq_of_marked
        (P := P) D_P C_P z hFlag
    · have hFalse :
          (shadowAliceActCore P D_P C_P z).2.2 = false := by
        cases h : (shadowAliceActCore P D_P C_P z).2.2 <;>
          simp_all
      simpa [shadowAliceActPad, hFlag] using
        shadowAliceActCore_snd_eq_of_unmarked
          (P := P) D_P C_P z hFalse
  refine Prod.ext ?_ hAction
  exact hPadState.trans hState

/-- For
`shadowAlicePaddedCore_computableInO_charged`: pair the input with its
activation-core result and bound the paired computation by a polynomial in the charged input
measure. -/
private theorem shadowAliceActPair_computableInO
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (qCore : Polynomial ℕ) (TC SC :
      (List Bool × (ShadowState × Option Bool)) → ℕ)
    (hCoreComp : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceActCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TC SC)
    (hCoreBound : ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState)
        (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TC (w, (s, ev)) + SC (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length)) :
    ∃ (qPair : Polynomial ℕ),
      ∃ TPair SPair,
        Turing.MultiTapeTM.ComputableInOWithOutput
          (fun z => (z, shadowAliceActCore P D_P C_P z))
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))) TPair SPair ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          let z := (w, (s, ev))
          let x := s.κ + C_N + w.length + (encShadowState s).length
          TPair z + SPair z ≤ qPair.eval x := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encOut := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let core := shadowAliceActCore P D_P C_P
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z => (z, core z)) encIn (Turing.MultiTapeTM.encProd encIn encOut)
      (fun z => (encIn z).length + TC z) (fun z => (encIn z).length + SC z) := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := encIn)).prod hCoreComp
  let qPair : Polynomial ℕ := Polynomial.C 10 * Polynomial.X + Polynomial.C 10 + qCore
  refine ⟨qPair, (fun z => (encIn z).length + TC z),
    (fun z => (encIn z).length + SC z), ?_, ?_⟩
  · simpa only [encIn, encOut, core] using hPair
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    let z := (w, (s, ev))
    let x := s.κ + C_N + w.length + (encShadowState s).length
    have hInput' : (encIn z).length ≤ 5 * (x + 1) := by
      have hev : (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool ev).length ≤ 2 := by
        cases ev <;> simp [Turing.MultiTapeTM.encSilentOption_none,
          Turing.MultiTapeTM.encSilentOption_some, Turing.MultiTapeTM.encBool_apply]
      simp only [encIn, z, Turing.MultiTapeTM.length_encProd,
        Turing.MultiTapeTM.encBits_apply]
      omega
    have hCore' : TC z + SC z ≤ qCore.eval x := by
      simpa [z, w, x] using hCoreBound m C_N d n r s ev
    have hEval : qPair.eval x = 10 * x + 10 + qCore.eval x := by
      simp [qPair, Polynomial.eval_add, Polynomial.eval_mul]
    change (encIn z).length + TC z + ((encIn z).length + SC z) ≤ qPair.eval x
    rw [hEval]
    omega

/-- The input of the padding postprocessor: the activation input together with the result of the
activation core. -/
private abbrev ShadowAlicePadInput :=
  ((List Bool × (ShadowState × Option Bool)) ×
    (ShadowState × (PartyAct × Bool)))

/-- The padding input after decoding the binary state length and the second and third header
fields of the framed word. -/
abbrev ShadowAlicePadParsed :=
  ((ℕ × (ℕ × ℕ)) × (ShadowState × (PartyAct × Bool)))

/-- The new state and action of an activation together with the zero suffix that is to be
appended to a halt output. -/
abbrev ShadowAlicePadWithSuffix :=
  ((ShadowState × PartyAct) × List Bool)

private def shadowAlicePadParse
    (z : ShadowAlicePadInput) :
    ShadowAlicePadParsed :=
  let w := z.1.1
  let s₀ := z.1.2.1
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  ((s₀.nBin, (dc.1.foldr Nat.bit 0, dd.1.foldr Nat.bit 0)), z.2)

/-- The zero suffix of the padding: on a marked `halt` it consists of `n - ℓ + d` zeros, where
`ℓ = (C_N + 3) |n|`, and it is empty for every other action. -/
def shadowAlicePadMakeSuffix
    (p : ShadowAlicePadParsed) :
    ShadowAlicePadWithSuffix :=
  let n := p.1.1
  let C_N := p.1.2.1
  let d := p.1.2.2
  let (sOut, (act, shouldPad)) := p.2
  let L := n - (C_N + 3) * n.size + d
  let zeros := match act with
    | .halt _ => if shouldPad then List.replicate L false else []
    | _ => []
  ((sOut, act), zeros)

/-- Append the computed suffix to the output of a `halt` action; `send` and `stuck` actions are
copied unchanged. -/
def shadowAlicePadAppendSuffix
    (p : ShadowAlicePadWithSuffix) :
    ShadowState × PartyAct :=
  let (sOut, act) := p.1
  (sOut, match act with
    | .send b => .send b
    | .halt out => .halt (out ++ p.2)
    | .stuck => .stuck)

/-- For
`shadowAliceActPad_computableInO`: decode
the second and third self-delimited header fields and preserve the supplied output data, with
polynomial cost in the complete encoded input size. -/
private theorem shadowAlicePadParse_computableInO :
    ∃ (k c : ℕ) (T S :
        ShadowAlicePadInput → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowAlicePadParse
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))) T S ∧
      ∀ z, T z + S z ≤
        c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) z).length +
          1) ^ k := by
  let encLeft := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))
  let encRight := Turing.MultiTapeTM.encProd encShadowState
    (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)
  let encInput := Turing.MultiTapeTM.encProd encLeft encRight
  let encNumbers := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
  let encParsed := Turing.MultiTapeTM.encProd encNumbers encRight
  let encDecode := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    Turing.MultiTapeTM.encBits
  let parse :=
    shadowAlicePadParse
  let d₁ : ShadowAlicePadInput →
      List Bool × List Bool := fun z => decodeSelfDelimiting z.1.1
  let d₂ : ShadowAlicePadInput →
      List Bool × List Bool := fun z => decodeSelfDelimiting (d₁ z).2
  let d₃ : ShadowAlicePadInput →
      List Bool × List Bool := fun z => decodeSelfDelimiting (d₂ z).2
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeSelfDelimiting
      Turing.MultiTapeTM.encBits encDecode :=
    Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  have hWord : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ShadowAlicePadInput =>
        z.1.1) encInput Turing.MultiTapeTM.encBits := by
    dsimp [encInput, encLeft, encRight]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool))).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encLeft encRight)
  have hD₁ : Turing.MultiTapeTM.ComputableInPolyTime d₁ encInput encDecode := by
    simpa only [d₁, Function.comp_def] using hDecode.comp hWord
  have hD₂ : Turing.MultiTapeTM.ComputableInPolyTime d₂ encInput encDecode := by
    simpa only [d₂, Function.comp_def] using hDecode.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₁)
  have hD₃ : Turing.MultiTapeTM.ComputableInPolyTime d₃ encInput encDecode := by
    simpa only [d₃, Function.comp_def] using hDecode.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hD₂)
  have hBits₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => (d₂ z).1) encInput Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp hD₂
  have hBits₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => (d₃ z).1) encInput Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp hD₃
  have hValue₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => (d₂ z).1.foldr Nat.bit 0) encInput Turing.MultiTapeTM.encNat := by
    simpa only [Function.comp_def, Turing.MultiTapeTM.ofBits] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hBits₂
  have hValue₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z => (d₃ z).1.foldr Nat.bit 0) encInput Turing.MultiTapeTM.encNat := by
    simpa only [Function.comp_def, Turing.MultiTapeTM.ofBits] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hBits₃
  have hStateN : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ShadowAlicePadInput =>
        z.1.2.1.nBin) encInput Turing.MultiTapeTM.encNat := by
    dsimp [encInput, encLeft, encRight]
    fun_prop
  have hOutput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ShadowAlicePadInput =>
        z.2) encInput encRight := by
    dsimp [encInput]
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd encLeft encRight
  have hParsed : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : ShadowAlicePadInput =>
        ((z.1.2.1.nBin, ((d₂ z).1.foldr Nat.bit 0, (d₃ z).1.foldr Nat.bit 0)), z.2))
      encInput encParsed := by
    dsimp [encParsed, encNumbers]
    exact (hStateN.prod (hValue₂.prod hValue₃)).prod hOutput
  have hParse : Turing.MultiTapeTM.ComputableInPolyTime parse encInput encParsed := by
    apply hParsed.of_enc_eq
    intro z
    rfl
  obtain ⟨T, S, hT, hS, hO⟩ := hParse.exists_computableInO
  obtain ⟨c, k, hBound⟩ :=
    Turing.MultiTapeTM.PolyBounded.exists_le (hT.add hS)
  exact ⟨k, c, T, S, hO, hBound⟩

/-- For `shadowAlicePadMakeSuffix_computableInO`: compute the binary padding
amount from the parsed natural fields with polynomial cost in the complete parsed encoding. -/
private theorem padBinaryAmount_computableInO :
    ∃ (k c : ℕ) (T S :
        ShadowAlicePadParsed → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun p => p.1.1 - (p.1.2.1 + 3) * p.1.1.size + p.1.2.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        Turing.MultiTapeTM.encNat T S ∧
      ∀ p, T p + S p ≤
        c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length +
          1) ^ k := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ShadowAlicePadParsed =>
        p.1.1 - (p.1.2.1 + 3) * p.1.1.size + p.1.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
      Turing.MultiTapeTM.encNat := by
    fun_prop
  obtain ⟨k, _, hdeg⟩ := h.exists_degree
  let B := fun p : ShadowAlicePadParsed =>
    ((Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length + 1) ^ k
  refine ⟨k, 2, B, B, ?_, ?_⟩
  · simpa [B] using hdeg.inO
  · intro p
    simp only [B]
    omega

/-- For `shadowAlicePadMakeSuffix_computableInO`:
turn an already computed binary padding amount into zero bits, charging linearly for the amount
only in the halt branch. -/
private theorem padEmitZeros_computableInO :
    ∃ (k c : ℕ) (T S :
        ShadowAlicePadParsed × ℕ → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun q => match q.1.2.2.1 with
          | .halt _ => if q.1.2.2.2 then List.replicate q.2 false else []
          | _ => [])
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encNat)
        Turing.MultiTapeTM.encBits T S ∧
      ∀ q, T q + S q ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encNat q).length + 1) ^ k *
        (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := by
  let Parsed := ShadowAlicePadParsed
  let encParsed := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encInput := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encNat
  let rawIsHalt : List Bool → Bool := fun w => !w.getD 0 true && w.getD 1 false
  let isHalt : PartyAct → Bool
    | .halt _ => true
    | _ => false
  let active : Parsed × ℕ → ℕ := fun q =>
    if isHalt q.1.2.2.1 && q.1.2.2.2 then q.2 else 0
  let emit : Parsed × ℕ → List Bool := fun q =>
    match q.1.2.2.1 with
    | .halt _ => if q.1.2.2.2 then List.replicate q.2 false else []
    | _ => []
  let factor : Parsed × ℕ → ℕ := fun q =>
    match q.1.2.2.1 with
    | .halt _ => q.2 + 1
    | _ => 1
  have hRaw : Turing.MultiTapeTM.ComputableInPolyTime rawIsHalt
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool := by
    dsimp [rawIsHalt]
    fun_prop
  have hEncode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : PartyAct => encPartyAct a) encPartyAct Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.id' :
      Turing.MultiTapeTM.ComputableInPolyTime id encPartyAct encPartyAct).of_enc_eq
        (encD := Turing.MultiTapeTM.encBits) (g := fun a => encPartyAct a)
        (by intro a; rfl)
  have hRawHalt := hRaw.comp hEncode
  have hIsHalt : Turing.MultiTapeTM.ComputableInPolyTime isHalt
      encPartyAct Turing.MultiTapeTM.encBool := by
    refine hRawHalt.of_enc_eq (g := isHalt) ?_
    intro a
    cases a <;> simp [isHalt, rawIsHalt, encPartyAct, encPartyActFun]
  have hAction : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => q.1.2.2.1) encInput encPartyAct := by
    dsimp [Parsed, encInput, encParsed]
    fun_prop
  have hHalt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => isHalt q.1.2.2.1) encInput Turing.MultiTapeTM.encBool := by
    simpa [Function.comp_def] using hIsHalt.comp hAction
  have hFlag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => q.1.2.2.2) encInput Turing.MultiTapeTM.encBool := by
    dsimp [Parsed, encInput, encParsed]
    fun_prop
  have hHaltFlag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => (isHalt q.1.2.2.1, q.1.2.2.2)) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool) :=
    hHalt.prod hFlag
  have hAnd : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Bool × Bool => p.1 && p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool)
      Turing.MultiTapeTM.encBool := by
    fun_prop
  have hCondition : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => isHalt q.1.2.2.1 && q.1.2.2.2)
      encInput Turing.MultiTapeTM.encBool := by
    simpa [Function.comp_def] using hAnd.comp hHaltFlag
  have hAmount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : Parsed × ℕ => q.2) encInput Turing.MultiTapeTM.encNat := by
    dsimp [encInput, encParsed]
    fun_prop
  have hActive : Turing.MultiTapeTM.ComputableInPolyTime active encInput
      Turing.MultiTapeTM.encNat := by
    dsimp [active]
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite' hCondition hAmount
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  obtain ⟨TG, SG, hTG, hSG, hGate⟩ := hActive.exists_computableInO
  have hUnary : Turing.MultiTapeTM.ComputableInOWithOutput active encInput
      Turing.MultiTapeTM.encUnary (fun q => TG q + active q) (fun q => SG q + active q) := by
    simpa only [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hGate)
  have hZerosDegree : Turing.MultiTapeTM.ComputableInDegree
      (fun n : ℕ => List.replicate n false) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits 1 1 := by
    let τ := Turing.MultiTapeTM.Internal.WordMachines.mapT (fun _ => false)
    have hrun (n : ℕ) : τ.run τ.q₀ (Turing.MultiTapeTM.encUnary n) =
        List.replicate n false := by
      change (Turing.MultiTapeTM.Internal.WordMachines.mapT (fun _ => false)).run ()
        (List.replicate n true) = List.replicate n false
      rw [Turing.MultiTapeTM.Internal.WordMachines.mapT_run]
      simp
    exact Turing.MultiTapeTM.ComputableInDegree.of_transducer τ fun n => (hrun n).symm
  have hZeros : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun n : ℕ => List.replicate n false) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits (fun n => (Turing.MultiTapeTM.encUnary n).length)
      (fun n => (Turing.MultiTapeTM.encUnary n).length) := hZerosDegree.inO_one
  have hComposite := hZeros.comp_linear hUnary
  have hOutputEq : ∀ q, List.replicate (active q) false = emit q := by
    intro q
    rcases q with ⟨p, L⟩
    rcases p with ⟨nd, sa⟩
    rcases nd with ⟨n, Cd⟩
    rcases Cd with ⟨C, d⟩
    rcases sa with ⟨s, ab⟩
    rcases ab with ⟨act, b⟩
    cases act <;> cases b <;> simp [active, emit, isHalt]
  let T : Parsed × ℕ → ℕ := fun q => TG q + active q
  let S : Parsed × ℕ → ℕ := fun q => SG q + active q
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput emit encInput
      Turing.MultiTapeTM.encBits T S := by
    refine hComposite.of_enc_eq (g := emit) ?_
    intro q
    exact congrArg Turing.MultiTapeTM.encBits (hOutputEq q).symm
  let N : Parsed × ℕ → ℕ := fun q => (encInput q).length + 1
  have hPolySum : Turing.MultiTapeTM.PolyBounded (fun q => (encInput q).length)
      (fun q => TG q + SG q) := hTG.add hSG
  obtain ⟨c₀, k₀, hGateBound⟩ := Turing.MultiTapeTM.PolyBounded.exists_le hPolySum
  refine ⟨k₀, c₀ + 2, T, S, ?_, ?_⟩
  · simpa [emit, encInput, encParsed] using hMachine
  · intro q
    have hN : 1 ≤ N q := by dsimp [N]; omega
    have hPow : 1 ≤ N q ^ k₀ := Nat.one_le_pow _ _ hN
    have hFactor : 1 ≤ factor q := by
      dsimp [factor]
      cases q.1.2.2.1 <;> simp
    have hActiveFactor : active q ≤ factor q := by
      rcases q with ⟨p, L⟩
      rcases p with ⟨nd, sa⟩
      rcases nd with ⟨n, Cd⟩
      rcases Cd with ⟨C, d⟩
      rcases sa with ⟨s, ab⟩
      rcases ab with ⟨act, b⟩
      cases act <;> cases b <;> simp [active, factor, isHalt]
    have hGateAt : TG q + SG q ≤ c₀ * N q ^ k₀ := by
      simpa [N] using hGateBound q
    have hMain : T q + S q ≤ c₀ * N q ^ k₀ + 2 * active q := by
      dsimp [T, S]
      omega
    have hActiveBound : active q ≤ N q ^ k₀ * factor q := by
      calc
        active q ≤ factor q := hActiveFactor
        _ ≤ N q ^ k₀ * factor q := by
          have h := Nat.mul_le_mul_right (factor q) hPow
          simpa using h
    have hPolyBound : c₀ * N q ^ k₀ ≤ c₀ * N q ^ k₀ * factor q := by
      have h := Nat.mul_le_mul_left (N q ^ k₀) hFactor
      have h' := Nat.mul_le_mul_left c₀ h
      simpa [Nat.mul_assoc] using h'
    have hEmitBound : 2 * active q ≤ 2 * N q ^ k₀ * factor q := by
      calc
        2 * active q ≤ 2 * (N q ^ k₀ * factor q) :=
          Nat.mul_le_mul_left 2 hActiveBound
        _ = 2 * N q ^ k₀ * factor q := by rw [Nat.mul_assoc]
    calc
      T q + S q ≤ c₀ * N q ^ k₀ + 2 * active q := hMain
      _ ≤ c₀ * N q ^ k₀ * factor q + 2 * N q ^ k₀ * factor q :=
        Nat.add_le_add hPolyBound hEmitBound
      _ = (c₀ + 2) * N q ^ k₀ * factor q := by ring
      _ = (c₀ + 2) *
          ((Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
                (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
            Turing.MultiTapeTM.encNat q).length + 1) ^ k₀ *
          (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := by
            simp [N, factor, encInput, encParsed]

/-- For `shadowAlicePadMakeSuffix_computableInO`:
copy the output state and action beside the computed zero suffix in linear resources. -/
private theorem padPackageOutput_computableInO :
    ∃ (c : ℕ) (T S :
        ShadowAlicePadParsed × List Bool → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun q => ((q.1.2.1, q.1.2.2.1), q.2))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits) T S ∧
      ∀ q, T q + S q ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encBits q).length + 1) := by
  let encNums := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
  let encActFlag := Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool
  let encRight := Turing.MultiTapeTM.encProd encShadowState encActFlag
  let encParsed := Turing.MultiTapeTM.encProd encNums encRight
  let encInput := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encBits
  let encOut := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let L := fun q :
      ShadowAlicePadParsed × List Bool =>
    (encInput q).length
  let hParsed : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst encInput encParsed L L :=
    Turing.MultiTapeTM.ComputableInOWithOutput.fst encParsed Turing.MultiTapeTM.encBits
  let hRight : Turing.MultiTapeTM.ComputableInOWithOutput (fun q => q.1.2)
      encInput encRight L L := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.snd encNums encRight).comp_linear hParsed
  let hState : Turing.MultiTapeTM.ComputableInOWithOutput (fun q => q.1.2.1)
      encInput encShadowState L L := by
    exact
      (Turing.MultiTapeTM.ComputableInOWithOutput.fst encShadowState encActFlag).comp_linear hRight
  let hActFlag : Turing.MultiTapeTM.ComputableInOWithOutput (fun q => q.1.2.2)
      encInput encActFlag L L := by
    exact
      (Turing.MultiTapeTM.ComputableInOWithOutput.snd encShadowState encActFlag).comp_linear hRight
  let hAct : Turing.MultiTapeTM.ComputableInOWithOutput (fun q => q.1.2.2.1)
      encInput encPartyAct L L := by
    exact (Turing.MultiTapeTM.ComputableInOWithOutput.fst encPartyAct
      Turing.MultiTapeTM.encBool).comp_linear hActFlag
  let hStateAct : Turing.MultiTapeTM.ComputableInOWithOutput (fun q => (q.1.2.1, q.1.2.2.1))
      encInput (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
      (fun q => L q + L q) (fun q => L q + L q) := hState.prod hAct
  let hSuffix : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd encInput
      Turing.MultiTapeTM.encBits L L :=
    Turing.MultiTapeTM.ComputableInOWithOutput.snd encParsed Turing.MultiTapeTM.encBits
  let T := fun q => (L q + L q) + L q
  let S := fun q => (L q + L q) + L q
  have hOut : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun q => ((q.1.2.1, q.1.2.2.1), q.2)) encInput encOut T S := by
    simpa [T, S, L, Function.comp_def, encInput, encOut, Nat.add_assoc] using
      hStateAct.prod hSuffix
  refine ⟨6, T, S, ?_, ?_⟩
  · simpa [encNums, encActFlag, encRight, encParsed, encInput, encOut, T, S] using hOut
  · intro q
    have hlen : (encInput q).length =
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
          Turing.MultiTapeTM.encBits q).length := rfl
    simp only [T, S, L]
    rw [← hlen]
    omega


set_option maxHeartbeats 1600000 in
-- The composed polynomial bound expands the nested exponents.
/-- For
`shadowAliceActPad_computableInO`: compute
the binary zero-padding amount from the parsed fields and produce a halt-only suffix, with a
polynomial overhead in parsed input size and a linear charge in the state length plus the decoded
third field. -/
private theorem shadowAlicePadMakeSuffix_computableInO :
    ∃ (k c : ℕ) (T S :
        ShadowAlicePadParsed → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowAlicePadMakeSuffix
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits) T S ∧
      ∀ p, T p + S p ≤
        c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) p).length +
          1) ^ k *
        (match p.2.2.1 with
          | .halt _ => p.1.1 + p.1.2.2 + 1
          | _ => 1) := by
  obtain ⟨k₁, c₁, T₁, S₁, h₁, h₁Bound⟩ :=
    padBinaryAmount_computableInO
  obtain ⟨k₂, c₂, T₂, S₂, h₂, h₂Bound⟩ :=
    padEmitZeros_computableInO
  obtain ⟨c₃, T₃, S₃, h₃, h₃Bound⟩ :=
    padPackageOutput_computableInO
  let encParsed := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encAmount := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encNat
  let encPayload := Turing.MultiTapeTM.encProd encParsed Turing.MultiTapeTM.encBits
  let encSuffix := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let amount := fun p : ShadowAlicePadParsed =>
    p.1.1 - (p.1.2.1 + 3) * p.1.1.size + p.1.2.2
  let emit := fun q :
      ShadowAlicePadParsed × ℕ =>
    match q.1.2.2.1 with
    | .halt _ => if q.1.2.2.2 then List.replicate q.2 false else []
    | _ => []
  let package := fun q :
      ShadowAlicePadParsed × List Bool =>
    ((q.1.2.1, q.1.2.2.1), q.2)
  let TA := fun p => (encParsed p).length + T₁ p
  let SA := fun p => (encParsed p).length + S₁ p
  let TE := fun p => TA p + T₂ (p, amount p)
  let SE := fun p => SA p + S₂ (p, amount p)
  let TP := fun p => (encParsed p).length + TE p
  let SP := fun p => (encParsed p).length + SE p
  let T := fun p => TP p + T₃ (p, emit (p, amount p))
  let S := fun p => SP p + S₃ (p, emit (p, amount p))
  let hid := Turing.MultiTapeTM.ComputableInOWithOutput.of_eq
    (f := id) (encIn := encParsed) (encMid := encParsed) (fun _ => rfl)
  have hAmountPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p => (p, amount p)) encParsed encAmount TA SA := by
    simpa [amount, TA, SA] using hid.prod h₁
  have hEmitComp : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p => emit (p, amount p)) encParsed Turing.MultiTapeTM.encBits TE SE := by
    simpa [Function.comp_def, amount, emit, TA, SA, TE, SE] using h₂.comp hAmountPair
  have hPayloadPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p => (p, emit (p, amount p))) encParsed encPayload TP SP := by
    simpa [amount, emit, TA, SA, TE, SE, TP, SP] using hid.prod hEmitComp
  have hCompose : Turing.MultiTapeTM.ComputableInOWithOutput
      (package ∘ (fun p => (p, emit (p, amount p)))) encParsed encSuffix T S := by
    simpa [Function.comp_def, amount, emit, package, TA, SA, TE, SE, TP, SP, T, S,
      Nat.add_assoc] using h₃.comp hPayloadPair
  have hEq : ∀ p, package (p, emit (p, amount p)) =
      shadowAlicePadMakeSuffix p := by
    intro p
    rcases p with ⟨⟨n, ⟨C_N, d⟩⟩, ⟨sOut, ⟨act, shouldPad⟩⟩⟩
    cases act <;> rfl
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowAlicePadMakeSuffix
      encParsed encSuffix T S :=
    hCompose.of_enc_eq (fun p => (congrArg encSuffix (hEq p)).symm)
  obtain ⟨cLA, hLA⟩ := hAmountPair.length_le
  obtain ⟨cLP, hLP⟩ := hPayloadPair.length_le
  let N := fun p => (encParsed p).length + 1
  let f := fun p : ShadowAlicePadParsed =>
    match p.2.2.1 with
    | .halt _ => p.1.1 + p.1.2.2 + 1
    | _ => 1
  let e₂ := (k₁ + 1) * k₂
  let k := k₁ + e₂ + 1
  let A := cLA * (c₁ + 2) + 1
  let B := c₁ + c₂ * A ^ k₂ + 3
  let c := 4 + c₁ + c₂ * A ^ k₂ + c₃ * (cLP * B + 1)
  refine ⟨k, c, T, S, hMachine, ?_⟩
  intro p
  let q := (p, amount p)
  let r := (p, emit q)
  let Q := N p ^ k * f p
  have hN : 1 ≤ N p := by dsimp [N]; omega
  have hf : 1 ≤ f p := by
    dsimp [f]
    cases p.2.2.1 <;> simp
  have h1Cost : T₁ p + S₁ p ≤ c₁ * N p ^ k₁ := by
    simpa [N, encParsed] using h₁Bound p
  have hS₁ : S₁ p ≤ c₁ * N p ^ k₁ := by omega
  have hExpA : 1 ≤ k₁ + 1 := by omega
  have hExpA' : k₁ ≤ k₁ + 1 := by omega
  have hNExpA : N p ≤ N p ^ (k₁ + 1) := by
    calc
      N p = N p ^ 1 := by simp
      _ ≤ N p ^ (k₁ + 1) := Nat.pow_le_pow_right (by omega : 0 < N p) hExpA
  have hNExpA' : N p ^ k₁ ≤ N p ^ (k₁ + 1) := by
    exact Nat.pow_le_pow_right (by omega : 0 < N p) hExpA'
  have hOneExpA : 1 ≤ N p ^ (k₁ + 1) := by
    exact Nat.one_le_pow _ _ (by omega)
  have hSpaceA : SA p + 1 ≤ (c₁ + 2) * N p ^ (k₁ + 1) := by
    dsimp [SA]
    have hlen : (encParsed p).length ≤ N p := by dsimp [N]; omega
    nlinarith
  have hAmountLength : (encAmount q).length + 1 ≤ A * N p ^ (k₁ + 1) := by
    have hlen := hLA p
    have hlen' : (encAmount q).length ≤ cLA * (SA p + 1) := by
      simpa only [q, amount] using hlen
    calc
      _ ≤ cLA * (SA p + 1) + 1 := by omega
      _ ≤ cLA * ((c₁ + 2) * N p ^ (k₁ + 1)) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cLA hSpaceA) 1
      _ ≤ A * N p ^ (k₁ + 1) := by
        dsimp [A]
        nlinarith [hOneExpA]
  have hAmountSmall : amount p ≤ p.1.1 + p.1.2.2 := by
    dsimp [amount]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  have hFactor :
      (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) ≤ f p := by
    dsimp [q, f]
    cases hact : p.2.2.1 <;> simp_all
  have h2Cost : T₂ q + S₂ q ≤ c₂ * A ^ k₂ * N p ^ e₂ * f p := by
    calc
      _ ≤ c₂ * ((encAmount q).length + 1) ^ k₂ *
          (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := h₂Bound q
      _ ≤ c₂ * (A * N p ^ (k₁ + 1)) ^ k₂ *
          (match q.1.2.2.1 with | .halt _ => q.2 + 1 | _ => 1) := by
        exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hAmountLength k₂))
      _ ≤ c₂ * (A * N p ^ (k₁ + 1)) ^ k₂ * f p :=
        Nat.mul_le_mul_left _ hFactor
      _ = c₂ * A ^ k₂ * N p ^ e₂ * f p := by
        rw [mul_pow, pow_mul]
        ring
  have hExpK : 1 ≤ k := by dsimp [k, e₂]; omega
  have hExpK₁ : k₁ ≤ k := by dsimp [k, e₂]; omega
  have hExpK₂ : e₂ ≤ k := by dsimp [k, e₂]; omega
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      1 ≤ N p ^ k := Nat.one_le_pow _ _ (by omega)
      _ ≤ N p ^ k * f p := Nat.le_mul_of_pos_right _ (by omega : 0 < f p)
  have hNQ : N p ≤ Q := by
    dsimp [Q]
    calc
      N p = N p ^ 1 := by simp
      _ ≤ N p ^ k := Nat.pow_le_pow_right (by omega : 0 < N p) hExpK
      _ ≤ N p ^ k * f p := Nat.le_mul_of_pos_right _ (by omega : 0 < f p)
  have hN₁Q : N p ^ k₁ ≤ Q := by
    dsimp [Q]
    calc
      N p ^ k₁ ≤ N p ^ k := Nat.pow_le_pow_right (by omega : 0 < N p) hExpK₁
      _ ≤ N p ^ k * f p := Nat.le_mul_of_pos_right _ (by omega : 0 < f p)
  have hN₂Q : N p ^ e₂ * f p ≤ Q := by
    dsimp [Q]
    exact Nat.mul_le_mul_right (f p)
      (Nat.pow_le_pow_right (by omega : 0 < N p) hExpK₂)
  have h2Scaled : T₂ q + S₂ q ≤ c₂ * A ^ k₂ * Q := by
    calc
      T₂ q + S₂ q ≤ c₂ * A ^ k₂ * (N p ^ e₂ * f p) := by
        simpa [Nat.mul_assoc] using h2Cost
      _ ≤ c₂ * A ^ k₂ * Q := Nat.mul_le_mul_left (c₂ * A ^ k₂) hN₂Q
  have hSpaceP : SP p + 1 ≤ B * Q := by
    have hS₂ : S₂ q ≤ c₂ * A ^ k₂ * Q := by omega
    dsimp [SP, SE, SA, B]
    have hlen : (encParsed p).length ≤ N p := by dsimp [N]; omega
    have hS₁Q : S₁ p ≤ c₁ * Q := by
      exact hS₁.trans (Nat.mul_le_mul_left c₁ hN₁Q)
    nlinarith [hNQ, hQ, hS₁Q, hS₂]
  have hPayloadLength : (encPayload r).length + 1 ≤ (cLP * B + 1) * Q := by
    have hlen := hLP p
    have hlen' : (encPayload r).length ≤ cLP * (SP p + 1) := by
      simpa only [r] using hlen
    calc
      _ ≤ cLP * (SP p + 1) + 1 := by omega
      _ ≤ cLP * (B * Q) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cLP hSpaceP) 1
      _ ≤ (cLP * B + 1) * Q := by
        dsimp [B]
        nlinarith [hQ]
  have h3Cost : T₃ r + S₃ r ≤ c₃ * (cLP * B + 1) * Q := by
    calc
      _ ≤ c₃ * ((encPayload r).length + 1) := h₃Bound r
      _ ≤ c₃ * ((cLP * B + 1) * Q) :=
        Nat.mul_le_mul_left c₃ hPayloadLength
      _ = c₃ * (cLP * B + 1) * Q := by ring
  have hAll : T p + S p ≤ 4 * (encParsed p).length +
      (T₁ p + S₁ p) + (T₂ q + S₂ q) + (T₃ r + S₃ r) := by
    simp only [T, S, TP, SP, TE, SE, TA, SA, q, r]
    omega
  have h1Scaled : T₁ p + S₁ p ≤ c₁ * Q :=
    h1Cost.trans (Nat.mul_le_mul_left c₁ hN₁Q)
  calc
    T p + S p ≤ 4 * (encParsed p).length +
        (T₁ p + S₁ p) + (T₂ q + S₂ q) + (T₃ r + S₃ r) := hAll
    _ ≤ 4 * Q + c₁ * Q + c₂ * A ^ k₂ * Q +
        c₃ * (cLP * B + 1) * Q := by
      have hlenQ : (encParsed p).length ≤ Q := by
        calc
          (encParsed p).length ≤ N p := by dsimp [N]; omega
          _ ≤ Q := hNQ
      nlinarith [h1Scaled, h2Scaled, h3Cost, hlenQ]
    _ = c * Q := by
      dsimp [c, B]
      ring
    _ = c * N p ^ k * f p := by
      simp [Q, N, f, Nat.mul_assoc]

/-- For
`shadowAliceActPad_computableInO`: copy the
output state and action, appending an already computed suffix only to a halt output, in linear time
and space in the encoded input. -/
private theorem shadowAlicePadAppendSuffix_computableInO :
    ∃ (c : ℕ) (T S :
        ShadowAlicePadWithSuffix → ℕ),
      Turing.MultiTapeTM.ComputableInOWithOutput
        shadowAlicePadAppendSuffix
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) T S ∧
      ∀ p, T p + S p ≤ c *
        ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
          Turing.MultiTapeTM.encBits p).length + 1) := by
  let encInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let L : ShadowAlicePadWithSuffix → ℕ :=
    fun p => (encInput p).length
  let rawEnc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  let rawLen : List Bool × List Bool → ℕ := fun p => (rawEnc p).length
  let rawAppendSuffix : (List Bool × List Bool) → List Bool := fun p =>
    if p.1.headD false then p.1
    else if p.1.tail.headD false then false :: true :: (p.1.drop 2 ++ p.2)
    else p.1
  let appendAct : PartyAct × List Bool → PartyAct := fun p =>
    match p.1 with
    | .send b => .send b
    | .halt out => .halt (out ++ p.2)
    | .stuck => .stuck
  let toRaw : PartyAct × List Bool → List Bool × List Bool :=
    fun p => (encPartyAct p.1, p.2)
  have hfst : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    simpa [rawEnc, rawLen] using
      Turing.MultiTapeTM.ComputableInOWithOutput.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits
  have hsnd : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    simpa [rawEnc, rawLen] using
      Turing.MultiTapeTM.ComputableInOWithOutput.snd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits
  have hheadF : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => w.headD false) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBool (fun w => w.length) (fun w => w.length) :=
    Turing.MultiTapeTM.Internal.DecoderWords.bool_degree.inO_one
  have htail : Turing.MultiTapeTM.ComputableInOWithOutput List.tail Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits (fun w => w.length) (fun w => w.length) :=
    Turing.MultiTapeTM.Internal.DecoderWords.tail_degree.inO_one
  have hfirst : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.headD false) rawEnc
      Turing.MultiTapeTM.encBool rawLen rawLen := by
    simpa [rawEnc, rawLen, Function.comp_def] using hheadF.comp_linear hfst
  have htailCode : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.tail) rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    simpa [rawEnc, rawLen, Function.comp_def] using htail.comp_linear hfst
  have hsecond : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.tail.headD false) rawEnc
      Turing.MultiTapeTM.encBool rawLen rawLen := by
    simpa [rawEnc, rawLen, Function.comp_def] using hheadF.comp_linear htailCode
  have hdrop : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.drop 2) rawEnc Turing.MultiTapeTM.encBits
      rawLen rawLen := by
    have h := htail.comp_linear htailCode
    exact h.of_enc_eq (encC := Turing.MultiTapeTM.encBits)
      (g := fun p => p.1.drop 2) (by
        intro p
        rcases p with ⟨w, s⟩
        cases w <;> simp [List.drop])
  have hjoined : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => p.1.drop 2 ++ p.2) rawEnc
      Turing.MultiTapeTM.encBits (fun p => rawLen p + rawLen p)
      (fun p => rawLen p + rawLen p) :=
    hdrop.append hsnd (fun _ => rfl)
  have hprefix : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun _ : List Bool × List Bool => ([false, true] : List Bool))
      rawEnc Turing.MultiTapeTM.encBits rawLen rawLen :=
    Turing.MultiTapeTM.ComputableInOWithOutput.const [false, true]
  have hprepend : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : List Bool × List Bool => [false, true] ++ (p.1.drop 2 ++ p.2))
      rawEnc Turing.MultiTapeTM.encBits
      (fun p => rawLen p + (rawLen p + rawLen p))
      (fun p => rawLen p + (rawLen p + rawLen p)) :=
    hprefix.append hjoined (fun _ => rfl)
  have hinner := Turing.MultiTapeTM.ComputableInOWithOutput.ite hsecond hprepend hfst
  have hall := Turing.MultiTapeTM.ComputableInOWithOutput.ite hfirst hfst hinner
  have hRaw0 := hall.of_enc_eq (encC := Turing.MultiTapeTM.encBits)
    (g := rawAppendSuffix) (by intro p; rfl)
  have hRaw : Turing.MultiTapeTM.ComputableInOWithOutput rawAppendSuffix rawEnc
      Turing.MultiTapeTM.encBits
      (fun p => 5 * rawLen p) (fun p => 5 * rawLen p) := by
    apply hRaw0.mono_le
    · intro p
      split_ifs <;> omega
    · intro p
      split_ifs <;> omega
  have hRawPull : Turing.MultiTapeTM.ComputableInOWithOutput (rawAppendSuffix ∘ toRaw)
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
      (fun p => 5 *
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits p).length)
      (fun p => 5 *
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits p).length) := by
    simpa [rawEnc, rawLen, toRaw, Function.comp_def, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply] using
      hRaw.of_encIn_eq (encD := Turing.MultiTapeTM.encProd encPartyAct
        Turing.MultiTapeTM.encBits) (g := toRaw) (by
          intro p
          simp [toRaw, rawEnc, Turing.MultiTapeTM.encProd_apply,
            Turing.MultiTapeTM.encBits_apply])
  have hAction0 := hRawPull.of_enc_eq (encC := encPartyAct) (g := appendAct) (by
    intro p
    rcases p with ⟨act, suff⟩
    cases act <;> simp [appendAct, rawAppendSuffix, toRaw, encPartyAct, encPartyActFun,
      List.drop])
  have hAction : Turing.MultiTapeTM.ComputableInOWithOutput appendAct
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits) encPartyAct
      (fun p => 5 *
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits p).length)
      (fun p => 5 *
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits p).length) := by
    simpa [toRaw, Function.comp_def, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply] using hAction0
  have hFirstPair : Turing.MultiTapeTM.ComputableInOWithOutput Prod.fst encInput
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct) L L := by
    simpa [encInput, L] using
      Turing.MultiTapeTM.ComputableInOWithOutput.fst
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  have hState : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : ShadowAlicePadWithSuffix =>
        p.1.1) encInput encShadowState L L := by
    simpa [Function.comp_def, encInput, L] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.fst encShadowState encPartyAct).comp_linear
        hFirstPair
  have hAct : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : ShadowAlicePadWithSuffix =>
        p.1.2) encInput encPartyAct L L := by
    simpa [Function.comp_def, encInput, L] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.snd encShadowState encPartyAct).comp_linear
        hFirstPair
  have hSuffix : Turing.MultiTapeTM.ComputableInOWithOutput Prod.snd encInput
      Turing.MultiTapeTM.encBits L L := by
    simpa [encInput, L] using
      Turing.MultiTapeTM.ComputableInOWithOutput.snd
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  have hActPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : ShadowAlicePadWithSuffix =>
        (p.1.2, p.2)) encInput
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits)
      (fun p => L p + L p) (fun p => L p + L p) :=
    hAct.prod hSuffix
  let cost := fun p => L p + ((L p + L p) +
    5 * (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits
      (p.1.2, p.2)).length)
  have hTotal : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : ShadowAlicePadWithSuffix =>
        (p.1.1, appendAct (p.1.2, p.2))) encInput
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct) cost cost := by
    simpa [cost, Function.comp_def] using hState.prod (hAction.comp hActPair)
  have hMidLen (p : ShadowAlicePadWithSuffix) :
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBits
        (p.1.2, p.2)).length ≤ L p := by
    simp only [L, encInput, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.encBits_apply]
    omega
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowAlicePadAppendSuffix
      encInput (Turing.MultiTapeTM.encProd encShadowState encPartyAct) cost cost :=
    hTotal.of_enc_eq (encC := Turing.MultiTapeTM.encProd encShadowState encPartyAct)
      (g := shadowAlicePadAppendSuffix)
      (by intro p; rfl)
  refine ⟨16, cost, cost, hMachine, ?_⟩
  intro p
  dsimp [cost]
  have hmid := hMidLen p
  dsimp [L, encInput] at hmid ⊢
  omega
private theorem shadowAliceActPad_computableInO :
    ∃ (qPad : Polynomial ℕ),
      ∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput
        shadowAliceActPad
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
      ∀ inp : ((List Bool × (ShadowState × Option Bool)) ×
          (ShadowState × (PartyAct × Bool))),
        TF inp + SF inp ≤
          qPad.eval ((Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd encShadowState
                (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) inp).length) *
            (match (shadowAliceActPad inp).2 with
              | .halt _ => inp.1.2.1.nBin +
                  ((decodeSelfDelimiting
                    (decodeSelfDelimiting
                      (decodeSelfDelimiting inp.1.1).2).2).1.foldr Nat.bit 0) + 1
              | _ => 1) := by
  obtain ⟨k₁, c₁, T₁, S₁, h₁, h₁Bound⟩ :=
    shadowAlicePadParse_computableInO
  obtain ⟨k₂, c₂, T₂, S₂, h₂, h₂Bound⟩ :=
    shadowAlicePadMakeSuffix_computableInO
  obtain ⟨c₃, T₃, S₃, h₃, h₃Bound⟩ :=
    shadowAlicePadAppendSuffix_computableInO
  let parse := shadowAlicePadParse
  let makeSuffix :=
    shadowAlicePadMakeSuffix
  let appendSuffix :=
    shadowAlicePadAppendSuffix
  let encInput := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encParsed := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))
    (Turing.MultiTapeTM.encProd encShadowState
      (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
  let encSuffix := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encShadowState encPartyAct) Turing.MultiTapeTM.encBits
  let encOut := Turing.MultiTapeTM.encProd encShadowState encPartyAct
  let T := fun z => T₁ z + T₂ (parse z) + T₃ (makeSuffix (parse z))
  let S := fun z => S₁ z + S₂ (parse z) + S₃ (makeSuffix (parse z))
  have hCompose : Turing.MultiTapeTM.ComputableInOWithOutput
      (appendSuffix ∘ makeSuffix ∘ parse) encInput encOut T S := by
    simpa [Function.comp_def, T, S, parse, makeSuffix, appendSuffix, Nat.add_assoc] using
      h₃.comp (h₂.comp h₁)
  have hEq : ∀ z, (appendSuffix ∘ makeSuffix ∘ parse) z =
      shadowAliceActPad z := by
    intro z
    rcases z with ⟨⟨w, ⟨s₀, ev⟩⟩, ⟨sOut, ⟨act, shouldPad⟩⟩⟩
    cases shouldPad <;> cases act <;>
      simp [Function.comp_def, parse, makeSuffix, appendSuffix,
        shadowAlicePadParse,
        shadowAlicePadMakeSuffix,
        shadowAlicePadAppendSuffix,
        shadowAliceActPad]
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput
      shadowAliceActPad encInput encOut T S :=
    hCompose.of_enc_eq (fun z => (congrArg encOut (hEq z)).symm)
  obtain ⟨cL, hL⟩ := h₁.length_le
  obtain ⟨cL₂, hL₂⟩ := h₂.length_le
  let A := cL * c₁ + cL + 1
  let k := k₁ * (k₂ + 1) + 1
  let c := c₁ + c₂ * A ^ k₂ +
    c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ + 1
  let qPad : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ k
  refine ⟨qPad, T, S, hMachine, ?_⟩
  intro inp
  let z := inp
  let p := parse z
  let d := (decodeSelfDelimiting
    (decodeSelfDelimiting (decodeSelfDelimiting z.1.1).2).2).1.foldr Nat.bit 0
  let f := match (shadowAliceActPad z).2 with
    | .halt _ => z.1.2.1.nBin + d + 1
    | _ => 1
  let N := (encInput z).length + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hParseCost : T₁ z + S₁ z ≤ c₁ * N ^ k₁ := by
    simpa only [N] using h₁Bound z
  have hParseOut : (encParsed p).length + 1 ≤ A * N ^ k₁ := by
    have hspace : S₁ z ≤ c₁ * N ^ k₁ := by omega
    have hlen : (encParsed p).length ≤ cL * (S₁ z + 1) := by
      change (encParsed (parse z)).length ≤ cL * (S₁ z + 1)
      exact hL z
    have hspace' : S₁ z + 1 ≤ c₁ * N ^ k₁ + 1 := Nat.add_le_add_right hspace 1
    have hmul := Nat.mul_le_mul_left cL hspace'
    have hpow : 1 ≤ N ^ k₁ := Nat.one_le_pow k₁ N (by omega)
    calc
      _ ≤ cL * (S₁ z + 1) + 1 := Nat.add_le_add_right hlen 1
      _ ≤ cL * (c₁ * N ^ k₁ + 1) + 1 := Nat.add_le_add_right hmul 1
      _ ≤ A * N ^ k₁ := by dsimp [A]; nlinarith
  have hpBound : T₂ p + S₂ p ≤
      c₂ * ((encParsed p).length + 1) ^ k₂ * f := by
    have h0 := h₂Bound p
    have hfield : p.1.1 = z.1.2.1.nBin ∧ p.1.2.2 = d := by
      simp [p, d, parse,
        shadowAlicePadParse]
    have hAct : p.2.2.1 = z.2.2.1 := by
      simp [p, parse,
        shadowAlicePadParse]
    have hF : (match p.2.2.1 with
        | .halt _ => p.1.1 + p.1.2.2 + 1
        | _ => 1) = f := by
      rw [hfield.1, hfield.2, hAct]
      change (match z.2.2.1 with
        | .halt _ => z.1.2.1.nBin + d + 1
        | _ => 1) = f
      dsimp [f]
      rcases z with ⟨⟨w, ⟨s₀, ev⟩⟩, ⟨sOut, ⟨act, shouldPad⟩⟩⟩
      cases shouldPad <;> cases act <;> rfl
    rw [hF] at h0
    exact h0
  have hf : 1 ≤ f := by
    dsimp [f]
    cases (shadowAliceActPad z).2 <;> simp
  have hSuffixOut : (encSuffix (makeSuffix p)).length + 1 ≤
      (cL₂ * c₂ + cL₂ + 2) * (A * N ^ k₁) ^ k₂ * f := by
    have hspace : S₂ p ≤ c₂ * ((encParsed p).length + 1) ^ k₂ * f := by
      have : T₂ p + S₂ p ≤ c₂ * ((encParsed p).length + 1) ^ k₂ * f := hpBound
      omega
    have hlen := hL₂ p
    have hNpow : 1 ≤ ((encParsed p).length + 1) ^ k₂ := by
      exact Nat.one_le_pow k₂ ((encParsed p).length + 1) (by omega)
    calc
      _ ≤ cL₂ * (S₂ p + 1) + 1 := Nat.add_le_add_right hlen 1
      _ ≤ cL₂ * (c₂ * ((encParsed p).length + 1) ^ k₂ * f + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cL₂ (Nat.add_le_add_right hspace 1)) 1
      _ ≤ (cL₂ * c₂ + cL₂ + 2) * ((encParsed p).length + 1) ^ k₂ * f := by
        have hprod : 1 ≤ ((encParsed p).length + 1) ^ k₂ * f := by
          calc
            1 ≤ ((encParsed p).length + 1) ^ k₂ := hNpow
            _ ≤ ((encParsed p).length + 1) ^ k₂ * f :=
              Nat.le_mul_of_pos_right _ (by omega : 0 < f)
        nlinarith [hprod]
      _ ≤ (cL₂ * c₂ + cL₂ + 2) * (A * N ^ k₁) ^ k₂ * f := by
        exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hParseOut k₂))
  have hParseScaled : T₁ z + S₁ z ≤ c₁ * N ^ k * f := by
    have hexp : k₁ ≤ k := by
      dsimp [k]
      calc
        k₁ = k₁ * 1 := by omega
        _ ≤ k₁ * (k₂ + 1) := Nat.mul_le_mul_left k₁ (by omega)
        _ ≤ k₁ * (k₂ + 1) + 1 := Nat.le_add_right _ _
    have hp : N ^ k₁ ≤ N ^ k := Nat.pow_le_pow_right (by omega : 0 < N) hexp
    calc
      _ ≤ c₁ * N ^ k₁ := hParseCost
      _ ≤ c₁ * N ^ k₁ * f := Nat.le_mul_of_pos_right _ (by omega : 0 < f)
      _ ≤ c₁ * N ^ k * f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
  have hTailExp : k₁ * k₂ ≤ k := by
    dsimp [k]
    calc
      k₁ * k₂ ≤ k₁ * (k₂ + 1) := Nat.mul_le_mul_left k₁ (by omega)
      _ ≤ k₁ * (k₂ + 1) + 1 := Nat.le_add_right _ _
  have hPostCost : T₃ (makeSuffix p) + S₃ (makeSuffix p) ≤
      c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k * f := by
    have h := h₃Bound (makeSuffix p)
    have hPow : (A * N ^ k₁) ^ k₂ = A ^ k₂ * N ^ (k₁ * k₂) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    calc
      _ ≤ c₃ * ((encSuffix (makeSuffix p)).length + 1) := h
      _ ≤ c₃ * ((cL₂ * c₂ + cL₂ + 2) *
          (A * N ^ k₁) ^ k₂ * f) := Nat.mul_le_mul_left c₃ hSuffixOut
      _ ≤ c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k * f := by
        have hNpow := Nat.pow_le_pow_right (by omega : 0 < N) hTailExp
        calc
          _ = (c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ (k₁ * k₂)) * f := by
            rw [hPow]
            ring
          _ ≤ (c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k) * f :=
            Nat.mul_le_mul_right f (Nat.mul_le_mul_left _ hNpow)
          _ = c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k * f := by ring
  have hp2'' : T₂ p + S₂ p ≤ c₂ * A ^ k₂ * N ^ k * f := by
    calc
      _ ≤ c₂ * ((encParsed p).length + 1) ^ k₂ * f := hpBound
      _ ≤ c₂ * (A * N ^ k₁) ^ k₂ * f := by
        exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hParseOut k₂))
      _ = c₂ * A ^ k₂ * N ^ (k₁ * k₂) * f := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
        ring
      _ ≤ c₂ * A ^ k₂ * N ^ k * f := by
        have hPowN := Nat.pow_le_pow_right (by omega : 0 < N) hTailExp
        exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left (c₂ * A ^ k₂) hPowN)
  have hAll : T z + S z ≤ c * N ^ k * f := by
    have hsum : T z + S z =
        (T₁ z + S₁ z) + (T₂ p + S₂ p) + (T₃ (makeSuffix p) + S₃ (makeSuffix p)) := by
      change (T₁ z + T₂ p + T₃ (makeSuffix p)) +
          (S₁ z + S₂ p + S₃ (makeSuffix p)) = _
      omega
    have hc : c * N ^ k * f =
        c₁ * N ^ k * f + c₂ * A ^ k₂ * N ^ k * f +
          c₃ * (cL₂ * c₂ + cL₂ + 2) * A ^ k₂ * N ^ k * f + N ^ k * f := by
      simp only [c]
      ring
    rw [hsum, hc]
    have : 0 ≤ N ^ k * f := Nat.zero_le _
    omega
  have hQ : qPad.eval ((encInput z).length) = c * N ^ k := by
    simp [qPad, N, Polynomial.eval_mul, Polynomial.eval_pow]
  calc
    T z + S z ≤ c * N ^ k * f := hAll
    _ = qPad.eval ((encInput z).length) * f := by rw [hQ]

/-- For
`shadowAliceActPad_computableInO_charged`: use the core's
charged output-length certificate and the input cost hypothesis to bound the encoded pair passed
to the padding postprocessor by a polynomial in the charged measure. -/
private theorem length_encPadInput_le
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (qCore : Polynomial ℕ) (TC SC :
      (List Bool × (ShadowState × Option Bool)) → ℕ)
    (hCore : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceActCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TC SC)
    (hCoreBound : ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState)
        (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TC (w, (s, ev)) + SC (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length)) :
    ∃ qInput : Polynomial ℕ,
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let a := (w, (s, ev))
        let v := shadowAliceActCore P D_P C_P a
        let x := s.κ + C_N + w.length + (encShadowState s).length
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
          (a, v)).length ≤ qInput.eval x := by
  obtain ⟨c, hc⟩ := hCore.length_le
  let qInput : Polynomial ℕ :=
    Polynomial.C 12 * Polynomial.X + Polynomial.C c * qCore + Polynomial.C (c + 11)
  refine ⟨qInput, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let a := (w, (s, ev))
  let v := shadowAliceActCore P D_P C_P a
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hIn := length_encActivationInput_le
    m C_N d n r s ev
  have hCoreB := hCoreBound m C_N d n r s ev
  have hSpace : SC a ≤ qCore.eval x := by
    have hCoreB' : TC a + SC a ≤ qCore.eval x := by
      simpa [a, w, x] using hCoreB
    omega
  have hOut :
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool) v).length ≤
        c * (qCore.eval x + 1) := by
    calc
      _ ≤ c * (SC a + 1) := by simpa [v] using hc a
      _ ≤ c * (qCore.eval x + 1) := Nat.mul_le_mul_left c (Nat.add_le_add_right hSpace 1)
  have hPair :
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
        (a, v)).length ≤ qInput.eval x := by
    rw [Turing.MultiTapeTM.length_encProd]
    simp only
    have hEval : qInput.eval x = 12 * x + c * qCore.eval x + (c + 11) := by
      simp [qInput]
    have hIn' :
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)) a).length ≤
          5 * (x + 1) := by
      simpa only [w, x] using hIn
    simp only [Nat.mul_add, Nat.mul_one] at hIn' hOut
    rw [hEval]
    omega
  exact hPair

/-- For
`shadowAlicePaddedCore_computableInO_charged`: compile the padding
postprocessor with cost polynomial in its encoded input length, multiplied by the returned halt
output-length charge. -/
private theorem shadowAliceActPad_computableInO_charged
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (qCore : Polynomial ℕ) (TC SC :
      (List Bool × (ShadowState × Option Bool)) → ℕ)
    (hCore : Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceActCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TC SC)
    (hCoreBound : ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState)
        (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TC (w, (s, ev)) + SC (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length)) :
    ∃ (qPad : Polynomial ℕ),
      ∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput
        shadowAliceActPad
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        let a := (w, (s, ev))
        let v := shadowAliceActCore P D_P C_P a
        let x := s.κ + C_N + w.length + (encShadowState s).length
        TF (a, v) + SF (a, v) ≤ qPad.eval x *
          (match (shadowAliceActPad (a, v)).2 with
            | .halt _ => s.nBin + d + 1
            | _ => 1) := by
  obtain ⟨qCompile, TF, SF, hPad, hPadBound⟩ :=
    shadowAliceActPad_computableInO
  obtain ⟨qInput, hInputLength⟩ :=
    length_encPadInput_le
      D_P C_P qCore TC SC hCore hCoreBound
  refine ⟨qCompile.comp qInput, TF, SF, hPad, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let a := (w, (s, ev))
  let v := shadowAliceActCore P D_P C_P a
  let x := s.κ + C_N + w.length + (encShadowState s).length
  let f := match (shadowAliceActPad (a, v)).2 with
    | .halt _ => s.nBin + d + 1
    | _ => 1
  have hPadCost := hPadBound (a, v)
  have hPadB : TF (a, v) + SF (a, v) ≤
      qCompile.eval ((Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
          (a, v)).length) * f := by
    simpa [f, a, w, sdNat, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits] using hPadCost
  have hLen := hInputLength m C_N d n r s ev
  have hMono := Polynomial.monotone_eval qCompile hLen
  calc
    TF (a, v) + SF (a, v) ≤
        qCompile.eval ((Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd encShadowState
              (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool))
            (a, v)).length) * f := hPadB
    _ ≤ qCompile.eval (qInput.eval x) * f := Nat.mul_le_mul_right _ hMono
    _ = (qCompile.comp qInput).eval x * f := by rw [Polynomial.eval_comp]

/-- For `shadowAliceStep_computableInO_charged`: compose the
charged-resource activation core with the marked halt-only zero-padding operation, charging its
output length in the halting case. -/
private theorem shadowAlicePaddedCore_computableInO_charged
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (hCore : ∃ (qCore : Polynomial ℕ),
      ∃ TC SC, Turing.MultiTapeTM.ComputableInOWithOutput
      (shadowAliceActCore P D_P C_P)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState
        (Turing.MultiTapeTM.encProd encPartyAct Turing.MultiTapeTM.encBool)) TC SC ∧
      ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        TC (w, (s, ev)) + SC (w, (s, ev)) ≤
          qCore.eval (s.κ + C_N + w.length + (encShadowState s).length)) :
    ∃ (qAct : Polynomial ℕ),
      ∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput
        (fun z => shadowAliceActPad
          (z, shadowAliceActCore P D_P C_P z))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TF (w, (s, ev)) + SF (w, (s, ev)) ≤
            qAct.eval (s.κ + C_N + w.length + (encShadowState s).length) *
              (match (shadowAliceActPad
                  ((w, (s, ev)),
                    shadowAliceActCore P D_P C_P (w, (s, ev)))).2 with
                | .halt _ => s.nBin + d + 1
                | _ => 1) := by
  obtain ⟨qCore, TC, SC, hCoreComp, hCoreBound⟩ := hCore
  obtain ⟨qPair, TPair, SPair, hPair, hPairBound⟩ :=
    shadowAliceActPair_computableInO
      D_P C_P qCore TC SC hCoreComp hCoreBound
  obtain ⟨qPad, TF, SF, hPad, hPadBound⟩ :=
    shadowAliceActPad_computableInO_charged
      D_P C_P qCore TC SC hCoreComp hCoreBound
  let core := shadowAliceActCore P D_P C_P
  let pad := shadowAliceActPad
  let pair := fun z => (z, core z)
  have hCompose : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z => pad (z, core z))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd encShadowState
          (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
      (Turing.MultiTapeTM.encProd encShadowState encPartyAct)
      (fun z => TPair z + TF (pair z)) (fun z => SPair z + SF (pair z)) := by
    simpa only [Function.comp_def, pair, core, pad] using hPad.comp hPair
  let qAct : Polynomial ℕ := qPair + qPad
  refine ⟨qAct, (fun z => TPair z + TF (pair z)),
    (fun z => SPair z + SF (pair z)), hCompose, ?_⟩
  intro m C_N d n r s ev
  let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
  let z := (w, (s, ev))
  let x := s.κ + C_N + w.length + (encShadowState s).length
  have hPairB : TPair z + SPair z ≤ qPair.eval x := by
    simpa [w, z, x] using hPairBound m C_N d n r s ev
  have hPadB : TF (pair z) + SF (pair z) ≤ qPad.eval x *
      (match (pad (pair z)).2 with
        | .halt _ => s.nBin + d + 1
        | _ => 1) := by
    simpa [w, z, x, pair, core, pad] using hPadBound m C_N d n r s ev
  let f := match (pad (pair z)).2 with
    | .halt _ => s.nBin + d + 1
    | _ => 1
  have hf : 1 ≤ f := by
    cases hAct : (pad (pair z)).2 <;> simp [f, hAct]
  have hPairScaled : qPair.eval x ≤ qPair.eval x * f := by
    simpa using Nat.mul_le_mul_left (qPair.eval x) hf
  calc
    TPair z + TF (pair z) + (SPair z + SF (pair z)) =
        (TPair z + SPair z) + (TF (pair z) + SF (pair z)) := by omega
    _ ≤ qPair.eval x + qPad.eval x * f := by
      exact Nat.add_le_add hPairB (by simpa [f] using hPadB)
    _ ≤ qPair.eval x * f + qPad.eval x * f :=
      Nat.add_le_add hPairScaled (Nat.le_refl _)
    _ = (qPair.eval x + qPad.eval x) * f := by rw [Nat.add_mul]
    _ = qAct.eval x * f := by simp [qAct, Polynomial.eval_add]

/-- For `computableInO_shadowAlice`: compile a single activation,
charging the one potentially long zero-padding output only when its action is `halt`. -/
private theorem shadowAliceStep_computableInO_charged
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (qAct : Polynomial ℕ),
      ∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput (shadowAliceStep P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TF (w, (s, ev)) + SF (w, (s, ev)) ≤
            qAct.eval (s.κ + C_N + w.length + (encShadowState s).length) *
              (match (shadowAliceStep P D_P C_P (w, (s, ev))).2 with
                | .halt _ => s.nBin + d + 1
                | _ => 1) := by
  let core := shadowAliceActCore P D_P C_P
  let pad := shadowAliceActPad
  have hCore := shadowAliceActCore_computableInO hP D_P C_P
  obtain ⟨qAct, TF, SF, hComp, hBound⟩ :=
    shadowAlicePaddedCore_computableInO_charged D_P C_P hCore
  have hEq : (fun z : List Bool × (ShadowState × Option Bool) => pad (z, core z)) =
      shadowAliceStep P D_P C_P := by
    funext z
    exact shadowAliceActPad_core_eq_step D_P C_P z
  refine ⟨qAct, TF, SF, ?_, ?_⟩
  · rw [hEq] at hComp
    exact hComp
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    have hb := hBound m C_N d n r s ev
    simpa only [w, ← hEq] using hb

/-- Resource bounds of the shadow Alice: her initial state is computable within
`qStep (rescale m n + C_N + |w|)`, she never gets stuck, and each activation is computable within
`qStep (κ + C_N + |w| + |state|)`, times `n + d + 1` on the halting activation. -/
theorem computableInO_shadowAlice {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly)
    (D_P C_P : ℕ) :
    ∃ (qStep : Polynomial ℕ),
      (∃ TI SI, Turing.MultiTapeTM.ComputableInOWithOutput (shadowAliceInit P D_P C_P)
        Turing.MultiTapeTM.encBits encShadowState TI SI ∧
        ∀ (m C_N d n : ℕ) (r : List Bool),
          TI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) +
              SI (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r) ≤
            qStep.eval (rescale m n + C_N +
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length)) ∧
      (∀ w s ev, (shadowAliceStep P D_P C_P (w, (s, ev))).2 ≠ .stuck) ∧
      (∃ TF SF, Turing.MultiTapeTM.ComputableInOWithOutput (shadowAliceStep P D_P C_P)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd encShadowState
            (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBool)))
        (Turing.MultiTapeTM.encProd encShadowState encPartyAct) TF SF ∧
        ∀ (m C_N d n : ℕ) (r : List Bool) (s : ShadowState) (ev : Option Bool),
          let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
          TF (w, (s, ev)) + SF (w, (s, ev)) ≤
            qStep.eval (s.κ + C_N + w.length + (encShadowState s).length) *
              (match (shadowAliceStep P D_P C_P (w, (s, ev))).2 with
                | .halt _ => s.nBin + d + 1
                | _ => 1)) := by
  obtain ⟨qInit, TI, SI, hInit, hInitBound⟩ :=
    computableInO_shadowAlice_initial hP D_P C_P
  obtain ⟨qAct, TF, SF, hAct, hActBound⟩ :=
    shadowAliceStep_computableInO_charged hP D_P C_P
  refine ⟨qInit + qAct + 1, ⟨TI, SI, hInit, ?_⟩,
    computableInO_shadowAlice_never_stuck D_P C_P, ⟨TF, SF, hAct, ?_⟩⟩
  · intro m C_N d n r
    have hle : qInit.eval (rescale m n + C_N +
        (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length) ≤
        (qInit + qAct + 1).eval (rescale m n + C_N +
          (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r).length) := by
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
    exact (hInitBound m C_N d n r).trans hle
  · intro m C_N d n r s ev
    let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
    have hle : qAct.eval (s.κ + C_N + w.length + (encShadowState s).length) ≤
        (qInit + qAct + 1).eval (s.κ + C_N + w.length + (encShadowState s).length) := by
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
    calc
      TF (w, (s, ev)) + SF (w, (s, ev)) ≤
          qAct.eval (s.κ + C_N + w.length + (encShadowState s).length) *
            (match (shadowAliceStep P D_P C_P (w, (s, ev))).2 with
              | .halt _ => s.nBin + d + 1
              | _ => 1) := hActBound m C_N d n r s ev
      _ ≤ (qInit + qAct + 1).eval
            (s.κ + C_N + w.length + (encShadowState s).length) *
            (match (shadowAliceStep P D_P C_P (w, (s, ev))).2 with
              | .halt _ => s.nBin + d + 1
              | _ => 1) := by
        exact Nat.mul_le_mul_right _ hle

end Cslib.Kolmogorov
