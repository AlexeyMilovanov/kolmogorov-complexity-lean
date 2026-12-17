/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import KolmogorovFrontier.NWDecoder.ReconstructionTM
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
public import CslibFrontier.Computability.Kolmogorov.MINKT
public import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
-- needs generated equations for NWParams.idxWidth, NWParams.advInv, NWParams.cols and NWParams.cell
import all KolmogorovFrontier.NWDecoder.WeakDesign
import KolmogorovFrontier.Shared.TimeBoundedLifts
import KolmogorovFrontier.Shared.IoPromise

/-!
# Compression from a test that avoids the Nisan–Wigderson generator

A polynomial-time test is run inside a description by a fixed program (`exists_testProgram`).
Descriptions of the Nisan–Wigderson decoder are wrapped so that the clock of the test is stored by
its binary exponent `j`: the description starts with the self-delimiting code of `j`, and the
wrapper computes the test clock and the unary condition `1^{2^j}` from it, so the clock costs
`O(log j)` bits (`hProgram`, `hDecoderFn`).

The main consequence (`exists_timeBoundedAt_le_of_avoid`): if a dense polynomial-time test accepts
no output of the generator built on the code of `x`, then `x` has a short time-bounded description.
Conversely, outputs of the generator are compressible (`exists_timeBoundedAt_nwOut_le`). The file
also contains the exhaustive search for `MINKT` and the reconstruction wire computed on lists.

## Main definitions

* `Cslib.Kolmogorov.Hirahara18.minktSearch`: exhaustive search for `MINKT`.
* `Cslib.Kolmogorov.Hirahara18.testAux`, `Cslib.Kolmogorov.Hirahara18.hProgram`,
  `Cslib.Kolmogorov.Hirahara18.hDecoderFn`: the condition of the test, the program layout with an
  exponent clock and its decoder.
* `Cslib.Kolmogorov.Hirahara18.nwOutDesc`: a description of a generator output.
* `Cslib.Kolmogorov.Hirahara18.wireList`: the reconstruction wire computed from `x`.

## Main results

* `Cslib.Kolmogorov.Hirahara18.exists_testProgram`: a fixed program runs a polynomial-time test.
* `Cslib.Kolmogorov.Hirahara18.exists_timeBoundedAt_le_of_avoid`: a dense test that avoids the
  generator compresses the message.
* `Cslib.Kolmogorov.Hirahara18.exists_timeBoundedAt_nwOut_le`: generator outputs are
  compressible.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Lemmas 3.9, 4.9, 4.10, 4.19 and Theorem 4.11.
-/

public section

namespace Cslib.Kolmogorov.Hirahara18

open Cslib.Kolmogorov.NW
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Exhaustive search for `MINKT` -/

/-- Exhaustive search for `MINKT`: some of the first `N` words, of length at most the size bound,
prints the string within the time bound. -/
def minktSearch (i : Cslib.Kolmogorov.MINKT.Instance) (N : ℕ) : Bool :=
  (List.range N).any fun j =>
    decide ((Cslib.Complexity.Ladner.word j).length ≤ i.size) &&
      (Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor (Cslib.Complexity.Ladner.word j)
        i.time == some i.string)

/-- With at least `2^{s+1}` candidates the search decides `MINKT` exactly. -/
theorem minktSearch_eq_true_iff {i : Cslib.Kolmogorov.MINKT.Instance} {N : ℕ}
    (hN : 2 ^ (i.size + 1) ≤ N) : minktSearch i N = true ↔ i ∈ Cslib.Kolmogorov.MINKT := by
  dsimp only [minktSearch]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Cslib.Kolmogorov.MINKT.mem_iff_exists_universalTMRunFor]
  refine ⟨fun ⟨j, _, hlen, hrun⟩ => ⟨Cslib.Complexity.Ladner.word j, hlen, hrun⟩, ?_⟩
  rintro ⟨p, hplen, hrun⟩
  refine ⟨Cslib.Complexity.Ladner.index p, ?_, ?_⟩
  · have hindex := Cslib.Complexity.Ladner.index_add_two_le p
    have hpow : 2 ^ (p.length + 1) ≤ 2 ^ (i.size + 1) := by gcongr
    omega
  · simpa only [Cslib.Complexity.Ladner.word_index] using ⟨hplen, hrun⟩

/-- The search is polynomial-time with the number of candidates in unary. -/
theorem computableInPolyTime_minktSearch {α : Type} {encIn : α ↪ List Bool}
    {f : α → Cslib.Kolmogorov.MINKT.Instance} {N : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f encIn Cslib.Kolmogorov.MINKT.enc)
    (hN : Turing.MultiTapeTM.ComputableInPolyTime N encIn Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => minktSearch (f a) (N a)) encIn
      Turing.MultiTapeTM.encBool := by
  dsimp only [minktSearch]
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => List.range (N a)) encIn (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hN
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.1)
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary) encIn :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst encIn Turing.MultiTapeTM.encUnary
  have hsnd : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2)
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encIn Turing.MultiTapeTM.encUnary
  have hinst := hf.comp hfst
  have hword := Cslib.Complexity.Ladner.computableInPolyTime_word.comp hsnd
  have hsize := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_size.comp hinst
  have htime := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_time.comp hinst
  have hstring := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string.comp hinst
  have hwordLength := (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
    Turing.MultiTapeTM.encBits).comp hword
  have hle : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => decide ((Cslib.Complexity.Ladner.word p.2).length ≤ (f p.1).size))
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_le.comp (hwordLength.prod hsize)
  have hrun := Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_universalTMRunFor.comp
    (hword.prod htime)
  have hsome := (Turing.MultiTapeTM.ComputableInPolyTime.optionSome
    Turing.MultiTapeTM.encBits).comp hstring
  have hmatch : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor
        (Cslib.Complexity.Ladner.word p.2) (f p.1).time == some (f p.1).string)
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.beq hrun hsome
  have htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ =>
        decide ((Cslib.Complexity.Ladner.word p.2).length ≤ (f p.1).size) &&
          Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor
            (Cslib.Complexity.Ladner.word p.2) (f p.1).time == some (f p.1).string)
      (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hle.prod hmatch)
  exact Turing.MultiTapeTM.ComputableInPolyTime.anyWithInput hrange htest

/-! ### Test programs -/

/-- The condition word `encProd encBits encBits (1^T, a)` of a test run. -/
def testAux (T : ℕ) (a : List Bool) : List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
    (List.replicate T true, a)

/-- For every polynomial-time test `g (T, (a, w))` there are a program `pD` and a polynomial `e`
such that `pD`, run for at least `e(T + |a| + |w|)` steps on `w` with condition `testAux T a`,
computes `g (T, (a, w))`. -/
theorem exists_testProgram {g : ℕ × (List Bool × List Bool) → Bool}
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool) :
    ∃ (pD : List Bool) (e : Polynomial ℕ), ∀ (T : ℕ) (a w : List Bool) (τ : ℕ),
      e.eval (T + a.length + w.length) ≤ τ →
      evalDetTest pD (testAux T a) τ w = g (T, (a, w)) := by
  let h : List Bool × (List Bool × List Bool) → List Bool := fun v =>
    [g ((Cslib.Encoding.undelimit v.2.2).length,
      (Cslib.Encoding.dropDelimited v.2.2, v.2.1))]
  have hh : Turing.MultiTapeTM.ComputableInPolyTime h
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits := by
    dsimp only [h]
    have htail := Turing.MultiTapeTM.ComputableInPolyTime.snd
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    have hw := (Turing.MultiTapeTM.ComputableInPolyTime.fst
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp htail
    have hy := (Turing.MultiTapeTM.ComputableInPolyTime.snd
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).comp htail
    have haux := Turing.MultiTapeTM.ComputableInPolyTime.undelimit.comp hy
    have hlen := (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
      Turing.MultiTapeTM.encBits).comp haux
    have hdrop := Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.comp hy
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsCons
      (hg.comp (hlen.prod (hdrop.prod hw)))
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  obtain ⟨T₀, S₀, hT₀, hS₀, hO⟩ := hh.exists_computableInO
  obtain ⟨c₁, hcomp, _⟩ := hO
  obtain ⟨k, State, hfinite, tm, htm⟩ := hcomp
  let : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c₂, d, hbound⟩ := hT₀.exists_le
  let e : Polynomial ℕ :=
    Polynomial.C c₁ * (Polynomial.C c₂ * (3 * Polynomial.X + 4) ^ d + 1)
  refine ⟨Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
    (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm)), e, ?_⟩
  intro T a w τ hτ
  let v : List Bool × (List Bool × List Bool) := ([], (w, testAux T a))
  let y' := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
    (w, testAux T a)
  have hlen : (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) v).length ≤
      3 * (T + a.length + w.length) + 3 := by
    simp [v, testAux, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply, Turing.MultiTapeTM.length_delimit,
      List.length_replicate]
    omega
  have hTbound : T₀ v ≤ c₂ * (3 * (T + a.length + w.length) + 4) ^ d := by
    calc
      T₀ v ≤ c₂ * ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits) v).length + 1) ^ d :=
        hbound v
      _ ≤ c₂ * (3 * (T + a.length + w.length) + 4) ^ d := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by omega) d
  have hclock : c₁ * (T₀ v + 1) ≤ e.eval (T + a.length + w.length) := by
    simpa [e] using
      Nat.mul_le_mul_left c₁ (Nat.add_le_add_right hTbound 1)
  have htime : c₁ * (T₀ v + 1) ≤ τ := hclock.trans hτ
  have hrun : h v ∈ tm.runFor
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits) v) τ := by
    change h v ∈ ((Cslib.Kolmogorov.DescriptionMethod.ofMultiTapeTM tm).run
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits) v)).runFor τ
    exact Cslib.Kolmogorov.DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr
      ⟨(htm v).2.1.mono htime, (htm v).1⟩
  have hrunEq : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
      (Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
        (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))) y' τ =
      some (h v) := by
    rw [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor]
    have hprogram : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram
        (Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
          (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))) y' =
        Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
          (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm)) ++
          Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            ([], y') := by
      have hund : Cslib.Encoding.undelimit
          (Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
            (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))) =
          Turing.MultiTapeTM.Universal.eDesc
            (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm) := by
        simp
      have hdrop : Cslib.Encoding.dropDelimited
          (Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
            (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))) = [] := by
        simpa only [List.append_nil] using
          (Cslib.Encoding.dropDelimited_delimit_append
            (Turing.MultiTapeTM.Universal.eDesc
              (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))
            ([] : List Bool))
      simp only [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram,
        hund, hdrop, Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply]
    rw [hprogram, Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor_delimit_eDesc_append]
    have hmem : h v ∈ tm.runFor
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits ([], y')) τ := by
      simpa [v, y'] using hrun
    simpa using hmem
  change (Cslib.Kolmogorov.NW.evalDetTest
    (Turing.MultiTapeTM.delimit (Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm)))
    (testAux T a) τ w) = g (T, (a, w))
  rw [Cslib.Kolmogorov.NW.evalDetTest, hrunEq]
  simp [h, v, testAux, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, List.length_replicate]

/-! ### Programs with an exponent clock -/

/-- The description `sdNat j ++ delimit a ++ w`, where `w` is the decoder program of the
Nisan–Wigderson reconstruction with test clock `0`. -/
def hProgram (pD : List Bool) (P : NWParams) (j : ℕ) (a : List Bool) (pos : ℕ)
    (wire : List Bool) (idx : ℕ) : List Bool :=
  Cslib.Kolmogorov.sdNat j ++ Cslib.Encoding.delimit a ++ nwProgram P 0 true pD pos wire idx

/-- The decoder of `hProgram`: read `j`, set the test clock to `e(2 · 2^j)` and the condition to
`testAux (2^j) a`, rewrite the clock field of the program, and run the reconstruction decoder. -/
def hDecoderFn (e : Polynomial ℕ) (u : List Bool) : List Bool :=
  let jr := Cslib.Kolmogorov.decodeSelfDelimiting u
  let j := Turing.MultiTapeTM.ofBits jr.1
  let h := decodeNWProgram (Cslib.Encoding.dropDelimited jr.2)
  nwDecoderFn
    (encNWProgram (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, e.eval (2 * 2 ^ j), h.2.2.2.2.2.2),
     testAux (2 ^ j) (Cslib.Encoding.undelimit jr.2))

/-- On `hProgram`, the decoder returns the output of the decoder core with test clock
`e(2 · 2^j)` and condition `testAux (2^j) a`. -/
theorem hDecoderFn_hProgram (e : Polynomial ℕ) (pD : List Bool) (P : NWParams) (j : ℕ)
    (a : List Bool) (pos : ℕ) (wire : List Bool) (idx : ℕ) :
    hDecoderFn e (hProgram pD P j a pos wire idx) =
      nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
        (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx) := by
  simp only [hDecoderFn, hProgram, List.append_assoc, Cslib.Kolmogorov.sdNat,
    Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
    Turing.MultiTapeTM.ofBits_bits, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append]
  rw [nwProgram, decodeNWProgram_encNWProgram]
  change nwDecoderFn (nwProgram P (e.eval (2 * 2 ^ j)) true pD pos wire idx,
      testAux (2 ^ j) a) =
    nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
      (bitsFixed (Nat.size P.m) pos ++ (wire ++ bitsFixed P.idxWidth idx))
  rw [nwDecoderFn, coreInOf]
  rw [nwProgram, decodeNWProgram_encNWProgram]
  simp [nwCore, CoreIn.params]

/-- The exact length of `hProgram`. -/
theorem length_hProgram (pD : List Bool) (P : NWParams) (j : ℕ) (a : List Bool) (pos : ℕ)
    (wire : List Bool) (idx : ℕ) :
    (hProgram pD P j a pos wire idx).length =
      (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + 1 +
        (2 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size P.msgLen +
          Nat.size P.epsInv + Nat.size pD.length) + 7) +
        1 + pD.length + Nat.size P.m + wire.length + P.idxWidth := by
  simp [hProgram, nwProgram, Turing.MultiTapeTM.encProd, Cslib.Encoding.length_delimit,
    bitsFixed, Nat.size_eq_bits_len]
  ring

/-- The width of the index field is at most `3 size m + 3 size epsInv + 3`. -/
theorem idxWidth_le (P : NWParams) :
    P.idxWidth ≤ 3 * Nat.size P.m + 3 * Nat.size P.epsInv + 3 := by
  rw [NWParams.idxWidth.eq_1, NWParams.advInv.eq_1]
  have hpow : (P.m * P.epsInv) ^ 3 < 2 ^ (3 * Nat.size (P.m * P.epsInv)) := by
    have hh := Nat.pow_lt_pow_left
      (Nat.lt_size_self (P.m * P.epsInv)) (by decide : 3 ≠ 0)
    simpa [Nat.pow_mul, Nat.mul_comm] using hh
  have hbound : 4 * (P.m * P.epsInv) ^ 3 <
      2 ^ (3 * Nat.size (P.m * P.epsInv) + 3) := by
    calc
      4 * (P.m * P.epsInv) ^ 3 < 4 * 2 ^ (3 * Nat.size (P.m * P.epsInv)) :=
        Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ ≤ 8 * 2 ^ (3 * Nat.size (P.m * P.epsInv)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (3 * Nat.size (P.m * P.epsInv) + 3) := by
        rw [Nat.pow_add]
        norm_num
        ring
  have hsize : Nat.size (4 * (P.m * P.epsInv) ^ 3) ≤
      3 * Nat.size (P.m * P.epsInv) + 3 := Nat.size_le.mpr hbound
  calc
    Nat.size (4 * (P.m * P.epsInv) ^ 3) ≤
        3 * Nat.size (P.m * P.epsInv) + 3 := hsize
    _ ≤ 3 * (Nat.size P.m + Nat.size P.epsInv) + 3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.size_mul_le P.m P.epsInv)) 3
    _ = 3 * Nat.size P.m + 3 * Nat.size P.epsInv + 3 := by ring

/-- The size measure `2^j + decodedSize w` of a description `sdNat j ++ delimit a ++ w`. -/
def hSize (u : List Bool) : ℕ :=
  2 ^ Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting u).1 +
    decodedSize (Cslib.Encoding.dropDelimited (Cslib.Kolmogorov.decodeSelfDelimiting u).2)

private def exists_computableInO_hDecoderFn_prep (e : Polynomial ℕ) (u : List Bool) :
    List Bool × List Bool :=
  let jr := Cslib.Kolmogorov.decodeSelfDelimiting u
  let j := Turing.MultiTapeTM.ofBits jr.1
  let h := decodeNWProgram (Cslib.Encoding.dropDelimited jr.2)
  (encNWProgram
      (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        e.eval (2 * 2 ^ j), h.2.2.2.2.2.2),
    testAux (2 ^ j) (Cslib.Encoding.undelimit jr.2))

private abbrev hDecoderParsed :=
  ℕ × (List Bool × (List Bool × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool)))

private abbrev hDecoderExpanded :=
  hDecoderParsed × (List Bool × ℕ)

private def encHDecoderParsed :
    hDecoderParsed ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encNWProgram))

private def encHDecoderExpanded :
    hDecoderExpanded ↪ List Bool :=
  Turing.MultiTapeTM.encProd encHDecoderParsed
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat)

private def parseHDecoderInput
    (u : List Bool) : hDecoderParsed :=
  let jr := Cslib.Kolmogorov.decodeSelfDelimiting u
  let w := Cslib.Encoding.dropDelimited jr.2
  (Turing.MultiTapeTM.ofBits jr.1,
    (Cslib.Encoding.undelimit jr.2, (w, decodeNWProgram w)))

/-- The size measure of a parsed tuple: `2^j + decodedSize w + |w| + |a|`. -/
private def hDecoderInputMeasure
    (v : hDecoderParsed) : ℕ :=
  2 ^ v.1 + decodedSize v.2.2.1 + v.2.2.1.length + v.2.1.length

private def expandHDecoderInput (e : Polynomial ℕ)
    (v : hDecoderParsed) :
    hDecoderExpanded :=
  (v, (List.replicate (2 ^ v.1) true, e.eval (2 * 2 ^ v.1)))

private def rebuildHDecoderInput
    (v : hDecoderExpanded) : List Bool × List Bool :=
  let h := v.1.2.2.2
  (encNWProgram (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      v.2.2, h.2.2.2.2.2.2),
    testAux v.2.1.length v.1.2.1)

/-- Parsing the self-delimiting prefix and seven NW header fields has polynomial cost in the
input length, including the cost of encoding the parsed fields. -/
private theorem parseInput_poly :
    ∃ p : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput
        parseHDecoderInput
        Turing.MultiTapeTM.encBits
        encHDecoderParsed
        (fun u => p.eval u.length) (fun u => p.eval u.length) := by
  let first : List Bool × List Bool → List Bool := fun x => x.1
  let second : List Bool × List Bool → List Bool := fun x => x.2
  let j : List Bool → ℕ := fun u =>
    Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting u).1
  let a : List Bool → List Bool := fun u =>
    Cslib.Encoding.undelimit (Cslib.Kolmogorov.decodeSelfDelimiting u).2
  let w : List Bool → List Bool := fun u =>
    Cslib.Encoding.dropDelimited (Cslib.Kolmogorov.decodeSelfDelimiting u).2
  have hSD := Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting
  have hFirst : Turing.MultiTapeTM.ComputableInPolyTime first
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits
  have hSecond : Turing.MultiTapeTM.ComputableInPolyTime second
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits
  have hOfBits : Turing.MultiTapeTM.ComputableInPolyTime Turing.MultiTapeTM.ofBits
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
      Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self
  have hj : Turing.MultiTapeTM.ComputableInPolyTime j Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := by
    exact hOfBits.comp (hFirst.comp hSD)
  have ha : Turing.MultiTapeTM.ComputableInPolyTime a Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by
    dsimp [a]
    exact Turing.MultiTapeTM.ComputableInPolyTime.undelimit.comp (hSecond.comp hSD)
  have hw : Turing.MultiTapeTM.ComputableInPolyTime w Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by
    dsimp [w]
    exact Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.comp (hSecond.comp hSD)
  let dropFrame : List Bool → List Bool := fun x => (readNat x).2
  let readField : List Bool → ℕ := fun x => (readNat x).1
  let tail₂ : List Bool → List Bool := fun x => dropFrame (dropFrame x)
  let tail₃ : List Bool → List Bool := fun x => dropFrame (tail₂ x)
  let tail₄ : List Bool → List Bool := fun x => dropFrame (tail₃ x)
  let tail₅ : List Bool → List Bool := fun x => dropFrame (tail₄ x)
  let tail₆ : List Bool → List Bool := fun x => dropFrame (tail₅ x)
  let tail₇ : List Bool → List Bool := fun x => dropFrame (tail₆ x)
  let field₂ : List Bool → ℕ := fun x => readField (dropFrame x)
  let field₃ : List Bool → ℕ := fun x => readField (tail₂ x)
  let field₄ : List Bool → ℕ := fun x => readField (tail₃ x)
  let field₅ : List Bool → ℕ := fun x => readField (tail₄ x)
  let field₆ : List Bool → ℕ := fun x => readField (tail₅ x)
  let field₇ : List Bool → ℕ := fun x => readField (tail₆ x)
  have hRead : Turing.MultiTapeTM.ComputableInPolyTime readNat
      Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits) := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun x => (Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit x),
        Turing.MultiTapeTM.dropDelimited x)) Turing.MultiTapeTM.encBits _
    exact (hOfBits.comp Turing.MultiTapeTM.ComputableInPolyTime.undelimit).prod
      Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited
  have hReadField : Turing.MultiTapeTM.ComputableInPolyTime readField
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [readField]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encNat
      Turing.MultiTapeTM.encBits).comp hRead
  have hDropFrame : Turing.MultiTapeTM.ComputableInPolyTime dropFrame
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [dropFrame]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encNat
      Turing.MultiTapeTM.encBits).comp hRead
  have hTail₂ : Turing.MultiTapeTM.ComputableInPolyTime tail₂
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [tail₂]
    exact hDropFrame.comp hDropFrame
  have hTail₃ : Turing.MultiTapeTM.ComputableInPolyTime tail₃
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [tail₃]
    exact hDropFrame.comp hTail₂
  have hTail₄ : Turing.MultiTapeTM.ComputableInPolyTime tail₄
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [tail₄]
    exact hDropFrame.comp hTail₃
  have hTail₅ : Turing.MultiTapeTM.ComputableInPolyTime tail₅
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [tail₅]
    exact hDropFrame.comp hTail₄
  have hTail₆ : Turing.MultiTapeTM.ComputableInPolyTime tail₆
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [tail₆]
    exact hDropFrame.comp hTail₅
  have hTail₇ : Turing.MultiTapeTM.ComputableInPolyTime tail₇
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    dsimp [tail₇]
    exact hDropFrame.comp hTail₆
  have hField₁ : Turing.MultiTapeTM.ComputableInPolyTime readField
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := hReadField
  have hField₂ : Turing.MultiTapeTM.ComputableInPolyTime field₂
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [field₂]
    exact hReadField.comp hDropFrame
  have hField₃ : Turing.MultiTapeTM.ComputableInPolyTime field₃
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [field₃]
    exact hReadField.comp hTail₂
  have hField₄ : Turing.MultiTapeTM.ComputableInPolyTime field₄
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [field₄]
    exact hReadField.comp hTail₃
  have hField₅ : Turing.MultiTapeTM.ComputableInPolyTime field₅
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [field₅]
    exact hReadField.comp hTail₄
  have hField₆ : Turing.MultiTapeTM.ComputableInPolyTime field₆
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [field₆]
    exact hReadField.comp hTail₅
  have hField₇ : Turing.MultiTapeTM.ComputableInPolyTime field₇
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
    dsimp [field₇]
    exact hReadField.comp hTail₆
  let decoded : List Bool → (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool) :=
    fun x => (readField x, (field₂ x, (field₃ x, (field₄ x,
      (field₅ x, (field₆ x, (field₇ x, tail₇ x)))))))
  have hDecoded : Turing.MultiTapeTM.ComputableInPolyTime decoded
      Turing.MultiTapeTM.encBits encNWProgram :=
    hField₁.prod (hField₂.prod (hField₃.prod (hField₄.prod
      (hField₅.prod (hField₆.prod (hField₇.prod hTail₇))))))
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeNWProgram
      Turing.MultiTapeTM.encBits encNWProgram := by
    apply hDecoded.of_enc_eq
    intro x
    simp [decoded, decodeNWProgram, readNat, readField, dropFrame,
      field₂, field₃, field₄, field₅, field₆, field₇,
      tail₂, tail₃, tail₄, tail₅, tail₆, tail₇]
  have hNW : Turing.MultiTapeTM.ComputableInPolyTime (fun u => decodeNWProgram (w u))
      Turing.MultiTapeTM.encBits encNWProgram := hDecode.comp hw
  let parseParts : List Bool →
      ℕ × (List Bool × (List Bool × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool))) :=
    fun u => (j u, (a u, (w u, decodeNWProgram (w u))))
  have hParts : Turing.MultiTapeTM.ComputableInPolyTime parseParts
      Turing.MultiTapeTM.encBits encHDecoderParsed :=
    hj.prod (ha.prod (hw.prod hNW))
  have hParse : Turing.MultiTapeTM.ComputableInPolyTime
      parseHDecoderInput
      Turing.MultiTapeTM.encBits encHDecoderParsed := by
    apply hParts.of_enc_eq
    intro u
    rfl
  obtain ⟨T, S, hT, hS, hO⟩ :=
    Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO hParse
  have hT' : Turing.MultiTapeTM.PolyBounded (fun u : List Bool => u.length) T := by
    simpa using hT
  have hS' : Turing.MultiTapeTM.PolyBounded (fun u : List Bool => u.length) S := by
    simpa using hS
  obtain ⟨cT, dT, hcT⟩ := hT'.exists_le
  obtain ⟨cS, dS, hcS⟩ := hS'.exists_le
  let pT : Polynomial ℕ := Polynomial.C cT * (Polynomial.X + 1) ^ dT
  let pS : Polynomial ℕ := Polynomial.C cS * (Polynomial.X + 1) ^ dS
  let p : Polynomial ℕ := pT + pS
  have hTle : ∀ u, T u ≤ p.eval u.length := by
    intro u
    calc
      T u ≤ cT * (u.length + 1) ^ dT := hcT u
      _ ≤ cT * (u.length + 1) ^ dT + cS * (u.length + 1) ^ dS := Nat.le_add_right _ _
      _ = p.eval u.length := by
        simp [p, pT, pS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
  have hSle : ∀ u, S u ≤ p.eval u.length := by
    intro u
    calc
      S u ≤ cS * (u.length + 1) ^ dS := hcS u
      _ ≤ cT * (u.length + 1) ^ dT + cS * (u.length + 1) ^ dS := Nat.le_add_left _ _
      _ = p.eval u.length := by
        simp [p, pT, pS, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
  exact ⟨p, hO.mono_le hTle hSle⟩

/-- The parsed data size is bounded by the input size measure. -/
private theorem parsedSize_le :
    ∀ u,
      hDecoderInputMeasure
          (parseHDecoderInput u) ≤
        hSize u + u.length := by
  intro u
  let r := (Cslib.Kolmogorov.decodeSelfDelimiting u).2
  have hr : r.length ≤ u.length := by
    dsimp [r, Cslib.Kolmogorov.decodeSelfDelimiting]
    simp only [List.length_drop]
    omega
  have hframe := Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le r
  have hund : (Cslib.Encoding.undelimit r).length ≤ r.length := by omega
  simp only [hDecoderInputMeasure,
    parseHDecoderInput, hSize]
  dsimp only [r] at hr hframe hund
  omega

/-- Produce the unary expansion of the parsed exponent while retaining the parsed tuple. -/
private theorem expandUnary_poly :
    ∃ p : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun v : hDecoderParsed =>
          (v, List.replicate (2 ^ v.1) true))
        encHDecoderParsed
        (Turing.MultiTapeTM.encProd
          encHDecoderParsed
          Turing.MultiTapeTM.encBits)
        (fun v => p.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length))
        (fun v => p.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length)) := by
  let encRest := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits encNWProgram)
  have hfst : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun v : hDecoderParsed => v.1)
      encHDecoderParsed Turing.MultiTapeTM.encNat
      (fun v => (encHDecoderParsed v).length)
      (fun v => (encHDecoderParsed v).length) := by
    exact Turing.MultiTapeTM.ComputableInOWithOutput.fst Turing.MultiTapeTM.encNat encRest
  have hnat := Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary.comp hfst
  have hpow := Turing.MultiTapeTM.ComputableInOWithOutput.unary_two_pow.comp hnat
  have hcopy : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun v : hDecoderParsed => v)
      encHDecoderParsed
      encHDecoderParsed
      (fun v => (encHDecoderParsed v).length)
      (fun v => (encHDecoderParsed v).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.of_eq (fun _ => rfl)
  have hpair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun v : hDecoderParsed => (v, 2 ^ v.1))
      encHDecoderParsed
      (Turing.MultiTapeTM.encProd
        encHDecoderParsed
        Turing.MultiTapeTM.encUnary)
      (fun v => (encHDecoderParsed v).length +
        ((encHDecoderParsed v).length + v.1 +
          ((v.1 + 1) * 2 ^ v.1)))
      (fun v => (encHDecoderParsed v).length +
        ((encHDecoderParsed v).length + v.1 +
          2 ^ v.1)) := by
    simpa only [Function.comp_def] using hcopy.prod hpow
  have hpair' := hpair.of_enc_eq
    (encC := Turing.MultiTapeTM.encProd
      encHDecoderParsed Turing.MultiTapeTM.encBits)
    (g := fun v : hDecoderParsed =>
      (v, List.replicate (2 ^ v.1) true)) (by
        intro v
        simp [Turing.MultiTapeTM.encProd_apply])
  let p : Polynomial ℕ :=
    Polynomial.C 4 * (Polynomial.X + 1) ^ 2
  refine ⟨p, hpair'.mono_le ?_ ?_⟩
  · intro v
    let m := hDecoderInputMeasure v +
      (encHDecoderParsed v).length
    have hpowLe : 2 ^ v.1 ≤ m := by
      dsimp [m, hDecoderInputMeasure]
      omega
    have hnPow : v.1 < 2 ^ v.1 := Nat.lt_two_pow_self
    have hnLe : v.1 ≤ m := hnPow.le.trans hpowLe
    have hlenLe :
        (encHDecoderParsed v).length ≤ m := by
      dsimp [m]
      omega
    have hmul : (v.1 + 1) * 2 ^ v.1 ≤ (m + 1) ^ 2 := by
      calc
        (v.1 + 1) * 2 ^ v.1 ≤ (m + 1) * (m + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ = (m + 1) ^ 2 := by ring
    have hpEval : p.eval m = 4 * (m + 1) ^ 2 := by
      simp [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
    change (encHDecoderParsed v).length +
        ((encHDecoderParsed v).length + v.1 +
          ((v.1 + 1) * 2 ^ v.1)) ≤ p.eval m
    rw [hpEval]
    nlinarith
  · intro v
    let m := hDecoderInputMeasure v +
      (encHDecoderParsed v).length
    have hpowLe : 2 ^ v.1 ≤ m := by
      dsimp [m, hDecoderInputMeasure]
      omega
    have hnPow : v.1 < 2 ^ v.1 := Nat.lt_two_pow_self
    have hnLe : v.1 ≤ m := hnPow.le.trans hpowLe
    have hlenLe :
        (encHDecoderParsed v).length ≤ m := by
      dsimp [m]
      omega
    have hpEval : p.eval m = 4 * (m + 1) ^ 2 := by
      simp [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
    change (encHDecoderParsed v).length +
        ((encHDecoderParsed v).length + v.1 +
          2 ^ v.1) ≤ p.eval m
    rw [hpEval]
    nlinarith

/-- Compute the binary clock from a unary exponent value, retaining both inputs in the result. -/
private theorem computeClock_poly
    (e : Polynomial ℕ) :
    ∃ p : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput
        (fun x : hDecoderParsed × List Bool =>
          (x.1, (x.2, e.eval (2 * x.2.length))))
        (Turing.MultiTapeTM.encProd
          encHDecoderParsed
          Turing.MultiTapeTM.encBits)
        encHDecoderExpanded
        (fun x => p.eval
          ((Turing.MultiTapeTM.encProd
            encHDecoderParsed
            Turing.MultiTapeTM.encBits x).length))
        (fun x => p.eval
          ((Turing.MultiTapeTM.encProd
            encHDecoderParsed
            Turing.MultiTapeTM.encBits x).length)) := by
  let encIn := Turing.MultiTapeTM.encProd
    encHDecoderParsed Turing.MultiTapeTM.encBits
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : hDecoderParsed × List Bool => x.1)
      encIn encHDecoderParsed :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst
      encHDecoderParsed Turing.MultiTapeTM.encBits
  have hsnd : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : hDecoderParsed × List Bool => x.2)
      encIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd
      encHDecoderParsed Turing.MultiTapeTM.encBits
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : hDecoderParsed × List Bool => x.2.length)
      encIn Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length Turing.MultiTapeTM.encBits).comp hsnd
  have hmul : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : hDecoderParsed × List Bool =>
        2 * x.2.length) encIn Turing.MultiTapeTM.encUnary := by
    simpa only [Function.comp_def] using
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.const 2).prod hlen))
  have heval := (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval e).comp hmul
  have hclock := Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp heval
  have hpoly : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : hDecoderParsed × List Bool =>
        (x.1, (x.2, e.eval (2 * x.2.length)))) encIn
      encHDecoderExpanded := by
    exact hfst.prod (hsnd.prod hclock)
  obtain ⟨t, s, htPoly, hsPoly, hmachine⟩ := hpoly.exists_computableInO
  obtain ⟨ct, dt, ht⟩ := htPoly.exists_le
  obtain ⟨cs, ds, hs⟩ := hsPoly.exists_le
  let p : Polynomial ℕ :=
    Polynomial.C ct * (Polynomial.X + 1) ^ dt +
      Polynomial.C cs * (Polynomial.X + 1) ^ ds
  have ht' : ∀ x, t x ≤ p.eval (encIn x).length := by
    intro x
    calc
      t x ≤ ct * ((encIn x).length + 1) ^ dt := ht x
      _ ≤ ct * ((encIn x).length + 1) ^ dt + cs * ((encIn x).length + 1) ^ ds :=
        Nat.le_add_right _ _
      _ = p.eval (encIn x).length := by
        simp [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
  have hs' : ∀ x, s x ≤ p.eval (encIn x).length := by
    intro x
    calc
      s x ≤ cs * ((encIn x).length + 1) ^ ds := hs x
      _ ≤ ct * ((encIn x).length + 1) ^ dt + cs * ((encIn x).length + 1) ^ ds :=
        Nat.le_add_left _ _
      _ = p.eval (encIn x).length := by
        simp [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
  exact ⟨p, hmachine.mono_le ht' hs'⟩

/-- Expanding the exponent to unary and computing its binary clock have polynomial cost in the
parsed size measure and encoded input length. -/
private theorem expandParsed_poly
    (e : Polynomial ℕ) :
    ∃ p : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput
        (expandHDecoderInput e)
        encHDecoderParsed
        encHDecoderExpanded
        (fun v => p.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length))
        (fun v => p.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length)) := by
  obtain ⟨p₁, h₁⟩ :=
    expandUnary_poly
  obtain ⟨p₂, h₂⟩ :=
    computeClock_poly e
  obtain ⟨c, hc⟩ := h₁.length_le
  let pLen : Polynomial ℕ := Polynomial.C c * (p₁ + 1)
  let p : Polynomial ℕ := p₁ + p₂.comp pLen
  have hfull := h₂.comp h₁
  have hbound : ∀ v,
      p₁.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length) +
        p₂.eval
          ((Turing.MultiTapeTM.encProd
            encHDecoderParsed
            Turing.MultiTapeTM.encBits
            (v, List.replicate (2 ^ v.1) true)).length) ≤
        p.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length) := by
    intro v
    let M := hDecoderInputMeasure v +
      (encHDecoderParsed v).length
    have hlen :
        (Turing.MultiTapeTM.encProd
          encHDecoderParsed
          Turing.MultiTapeTM.encBits
          (v, List.replicate (2 ^ v.1) true)).length ≤ pLen.eval M := by
      calc
        _ ≤ c * (p₁.eval M + 1) := by simpa [M] using hc v
        _ = pLen.eval M := by
          simp [pLen, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_one]
    have hp₂ := eval_mono_nat p₂ hlen
    change p₁.eval M + p₂.eval
      ((Turing.MultiTapeTM.encProd
        encHDecoderParsed
        Turing.MultiTapeTM.encBits
        (v, List.replicate (2 ^ v.1) true)).length) ≤ p.eval M
    rw [show p.eval M = p₁.eval M + p₂.eval (pLen.eval M) by
      simp [p, Polynomial.eval_add, Polynomial.eval_comp]]
    omega
  have hfull' := hfull.mono_le hbound hbound
  refine ⟨p, ?_⟩
  apply hfull'.of_enc_eq (g := expandHDecoderInput e)
  intro v
  simp [expandHDecoderInput]

/-- The framed NW program and condition word can be rebuilt in polynomial time and space. -/
private theorem rebuildInput_poly :
    ∃ p : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput
        rebuildHDecoderInput
        encHDecoderExpanded
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (fun v => p.eval
          (encHDecoderExpanded v).length)
        (fun v => p.eval
          (encHDecoderExpanded v).length) := by
  have hpoly : Turing.MultiTapeTM.ComputableInPolyTime
      rebuildHDecoderInput
      encHDecoderExpanded
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
    let progTuple :
        hDecoderExpanded →
          ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool := fun v =>
      let h := v.1.2.2.2
      (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, v.2.2,
        h.2.2.2.2.2.2)
    have htuple : Turing.MultiTapeTM.ComputableInPolyTime progTuple
        encHDecoderExpanded encNWProgram := by
      fun_prop
    have hprogram : Turing.MultiTapeTM.ComputableInPolyTime
        (fun v => encNWProgram (progTuple v))
        encHDecoderExpanded
        Turing.MultiTapeTM.encBits := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp
        (Turing.MultiTapeTM.ComputableInPolyTime.id'
          (encIn := encNWProgram))).comp htuple
    have hauxPair : Turing.MultiTapeTM.ComputableInPolyTime
        (fun v => (List.replicate v.2.1.length true, v.1.2.1))
        encHDecoderExpanded
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) := by
      fun_prop
    have haux : Turing.MultiTapeTM.ComputableInPolyTime
        (fun v => testAux v.2.1.length v.1.2.1)
        encHDecoderExpanded
        Turing.MultiTapeTM.encBits := by
      exact ((Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp
          (Turing.MultiTapeTM.ComputableInPolyTime.id'
            (encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              Turing.MultiTapeTM.encBits))).comp hauxPair).of_enc_eq fun v => by
        rfl
    change Turing.MultiTapeTM.ComputableInPolyTime
      rebuildHDecoderInput
      encHDecoderExpanded
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    unfold rebuildHDecoderInput
    exact (hprogram.prod haux).of_enc_eq fun v => by
      rfl
  obtain ⟨T, S, hT, hS, hO⟩ := hpoly.exists_computableInO
  obtain ⟨pT, hpT⟩ := hT.exists_polynomial
  obtain ⟨pS, hpS⟩ := hS.exists_polynomial
  let p : Polynomial ℕ := pT + pS
  refine ⟨p, hO.mono_le (fun v => ?_) (fun v => ?_)⟩
  · simp only [p, Polynomial.eval_add]
    exact (hpT v).trans (Nat.le_add_right _ _)
  · simp only [p, Polynomial.eval_add]
    exact (hpS v).trans (Nat.le_add_left _ _)

/-- Parsing and rebuilding the decoder input, including exponent and clock expansion, has
polynomial cost in the stated input size. -/
private theorem decoderPreprocessing_poly (e : Polynomial ℕ) :
    ∃ p : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput (exists_computableInO_hDecoderFn_prep e)
        Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (fun u => p.eval (hSize u + u.length))
        (fun u => p.eval (hSize u + u.length)) := by
  obtain ⟨p₁, h₁⟩ :=
    parseInput_poly
  obtain ⟨p₂, h₂⟩ :=
    expandParsed_poly e
  obtain ⟨p₃, h₃⟩ :=
    rebuildInput_poly
  obtain ⟨c₁, hc₁⟩ := h₁.length_le
  obtain ⟨c₂, hc₂⟩ := h₂.length_le
  let pM : Polynomial ℕ := Polynomial.X + Polynomial.C c₁ * (p₁ + 1)
  let pLen : Polynomial ℕ := Polynomial.C c₂ * (p₂.comp pM + 1)
  let p : Polynomial ℕ := p₁ + p₂.comp pM + p₃.comp pLen
  have hfull := h₃.comp (h₂.comp h₁)
  have hbound : ∀ u,
      p₁.eval u.length +
          p₂.eval
            (hDecoderInputMeasure
              (parseHDecoderInput u) +
              (encHDecoderParsed
                (parseHDecoderInput u)).length) +
          p₃.eval (encHDecoderExpanded
            (expandHDecoderInput e
              (parseHDecoderInput u))).length ≤
        p.eval (hSize u + u.length) := by
    intro u
    let H := hSize u + u.length
    let v := parseHDecoderInput u
    have hlen : u.length ≤ H := by dsimp [H]; omega
    have hmeasure :
        hDecoderInputMeasure v ≤ H := by
      simpa [v, H] using
        parsedSize_le u
    have hp₁ := eval_mono_nat p₁ hlen
    have hencP :
        (encHDecoderParsed v).length ≤
          c₁ * (p₁.eval H + 1) :=
      (hc₁ u).trans (Nat.mul_le_mul_left c₁ (Nat.add_le_add_right hp₁ 1))
    have hM2 :
        hDecoderInputMeasure v +
          (encHDecoderParsed v).length ≤
          pM.eval H := by
      simp only [pM, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_one]
      omega
    have hp₂ := eval_mono_nat p₂ hM2
    have hlenExpand :
        (encHDecoderExpanded
          (expandHDecoderInput e v)).length ≤
          pLen.eval H := by
      calc
        _ ≤ c₂ * (p₂.eval
            (hDecoderInputMeasure v +
              (encHDecoderParsed v).length) + 1) :=
          hc₂ v
        _ ≤ c₂ * (p₂.eval (pM.eval H) + 1) :=
          Nat.mul_le_mul_left c₂ (Nat.add_le_add_right hp₂ 1)
        _ = pLen.eval H := by
          simp [pLen, Polynomial.eval_mul, Polynomial.eval_comp]
    have hp₃ := eval_mono_nat p₃ hlenExpand
    have hpEval : p.eval H =
        p₁.eval H + p₂.eval (pM.eval H) + p₃.eval (pLen.eval H) := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_comp]
    change p₁.eval u.length +
        p₂.eval
          (hDecoderInputMeasure v +
            (encHDecoderParsed v).length) +
        p₃.eval (encHDecoderExpanded
          (expandHDecoderInput e v)).length ≤ p.eval H
    rw [hpEval]
    omega
  have hfull' := hfull.mono_le hbound hbound
  refine ⟨p, ?_⟩
  apply hfull'.of_enc_eq (g := exists_computableInO_hDecoderFn_prep e)
  intro u
  simp [Function.comp_def, exists_computableInO_hDecoderFn_prep,
    parseHDecoderInput,
    expandHDecoderInput,
    rebuildHDecoderInput, testAux]

/-- Replacing the sixth decoded header field by the new clock increases `decodedSize` by at most
that clock. -/
private theorem clockField_decodedSize_le (e : Polynomial ℕ) :
    ∀ u : List Bool,
      decodedSize (exists_computableInO_hDecoderFn_prep e u).1 ≤
        decodedSize (Cslib.Encoding.dropDelimited (Cslib.Kolmogorov.decodeSelfDelimiting u).2) +
          e.eval (2 * 2 ^ Turing.MultiTapeTM.ofBits
            (Cslib.Kolmogorov.decodeSelfDelimiting u).1) := by
  intro u
  simp only [exists_computableInO_hDecoderFn_prep, decodedSize,
    Cslib.Kolmogorov.NW.decodeNWProgram_encNWProgram]
  omega

/-- The reencoded NW program length is bounded by the old program length and new clock frame. -/
private theorem reencodedProgram_length_le (e : Polynomial ℕ) :
    ∀ u : List Bool,
      (exists_computableInO_hDecoderFn_prep e u).1.length ≤
        (Cslib.Encoding.dropDelimited (Cslib.Kolmogorov.decodeSelfDelimiting u).2).length +
          2 * e.eval (2 * 2 ^ Turing.MultiTapeTM.ofBits
            (Cslib.Kolmogorov.decodeSelfDelimiting u).1) + 7 := by
  intro u
  let jr := Cslib.Kolmogorov.decodeSelfDelimiting u
  let j := Turing.MultiTapeTM.ofBits jr.1
  let w := Cslib.Encoding.dropDelimited jr.2
  let h := decodeNWProgram w
  let E := e.eval (2 * 2 ^ j)
  change (encNWProgram (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    E, h.2.2.2.2.2.2)).length ≤ w.length + 2 * E + 7
  let w0 := w
  let w1 := Cslib.Encoding.dropDelimited w0
  let w2 := Cslib.Encoding.dropDelimited w1
  let w3 := Cslib.Encoding.dropDelimited w2
  let w4 := Cslib.Encoding.dropDelimited w3
  let w5 := Cslib.Encoding.dropDelimited w4
  let w6 := Cslib.Encoding.dropDelimited w5
  let n1 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w0)
  let n2 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w1)
  let n3 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w2)
  let n4 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w3)
  let n5 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w4)
  let n6 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w5)
  let n7 := Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w6)
  let body := Cslib.Encoding.dropDelimited w6
  have hh : h = (n1, n2, n3, n4, n5, n6, n7, body) := by
    simp [h, decodeNWProgram, readNat, w0, w1, w2, w3, w4, w5, w6,
      n1, n2, n3, n4, n5, n6, n7, body]
  have hparse (v : List Bool) :
      2 * Nat.size (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit v)) +
          (Cslib.Encoding.dropDelimited v).length ≤ v.length := by
    have hbits := Turing.MultiTapeTM.length_encNat_ofBits_le (Cslib.Encoding.undelimit v)
    have hsize : Nat.size (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit v)) ≤
        (Cslib.Encoding.undelimit v).length := by
      simpa [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len] using hbits
    have hframe := Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le v
    omega
  have hp0 := hparse w0
  have hp1 := hparse w1
  have hp2 := hparse w2
  have hp3 := hparse w3
  have hp4 := hparse w4
  have hp6 := hparse w6
  change 2 * Nat.size n1 + w1.length ≤ w.length at hp0
  change 2 * Nat.size n2 + w2.length ≤ w1.length at hp1
  change 2 * Nat.size n3 + w3.length ≤ w2.length at hp2
  change 2 * Nat.size n4 + w4.length ≤ w3.length at hp3
  change 2 * Nat.size n5 + w5.length ≤ w4.length at hp4
  change 2 * Nat.size n7 + body.length ≤ w6.length at hp6
  have hdrop : w6.length ≤ w5.length := by
    change (Cslib.Encoding.dropDelimited w5).length ≤ w5.length
    exact Turing.MultiTapeTM.length_dropDelimited_le w5
  have htel : 2 * Nat.size n1 + 2 * Nat.size n2 + 2 * Nat.size n3 +
      2 * Nat.size n4 + 2 * Nat.size n5 + 2 * Nat.size n7 + body.length ≤ w.length := by
    omega
  rw [hh]
  have hlen : (encNWProgram (n1, n2, n3, n4, n5, E, n7, body)).length =
      2 * (Nat.size n1 + Nat.size n2 + Nat.size n3 + Nat.size n4 + Nat.size n5 +
        Nat.size E + Nat.size n7) + 7 + body.length := by
    simp [encNWProgram, Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    ring
  have hsizeE : Nat.size E ≤ E := Nat.size_le.2 Nat.lt_two_pow_self
  rw [hlen]
  omega

/-- The condition word length is bounded using the two parsed pieces of the input suffix. -/
private theorem conditionWord_length_le (e : Polynomial ℕ) :
    ∀ u : List Bool,
      (exists_computableInO_hDecoderFn_prep e u).2.length ≤
          2 * 2 ^ Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting u).1 + 1 +
            (Cslib.Encoding.undelimit (Cslib.Kolmogorov.decodeSelfDelimiting u).2).length ∧
        (Cslib.Encoding.undelimit (Cslib.Kolmogorov.decodeSelfDelimiting u).2).length +
            (Cslib.Encoding.dropDelimited (Cslib.Kolmogorov.decodeSelfDelimiting u).2).length ≤
          u.length := by
  intro u
  constructor
  · simp [exists_computableInO_hDecoderFn_prep, testAux, Turing.MultiTapeTM.encProd,
      Cslib.Encoding.length_delimit]
  · let r := (Cslib.Kolmogorov.decodeSelfDelimiting u).2
    have hr : r.length ≤ u.length := by
      dsimp [r, Cslib.Kolmogorov.decodeSelfDelimiting]
      simp only [List.length_drop]
      omega
    have hframe := Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le r
    dsimp [r] at hframe hr
    omega

/-- The decoded size, reencoded program, and condition word satisfy a joint input-size bound. -/
private theorem reencodedSize_le (e : Polynomial ℕ) :
    ∀ u : List Bool,
      decodedSize (exists_computableInO_hDecoderFn_prep e u).1 +
          (exists_computableInO_hDecoderFn_prep e u).1.length +
            (exists_computableInO_hDecoderFn_prep e u).2.length ≤
        hSize u + 2 ^ Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting u).1 +
          u.length +
            3 * e.eval (2 * 2 ^ Turing.MultiTapeTM.ofBits
              (Cslib.Kolmogorov.decodeSelfDelimiting u).1) + 8 := by
  intro u
  have h2 := clockField_decodedSize_le e u
  have h3 := reencodedProgram_length_le e u
  obtain ⟨h4aux, h4rem⟩ := conditionWord_length_le e u
  simp only [hSize]
  omega

/-- The decoder is the NW decoder applied to the parsed and rebuilt input pair. -/
private theorem decoder_eq_nwDecoder_prep (e : Polynomial ℕ) :
    ∀ u : List Bool,
      Turing.MultiTapeTM.encBits (hDecoderFn e u) =
        Turing.MultiTapeTM.encBits ((nwDecoderFn ∘ exists_computableInO_hDecoderFn_prep e) u) := by
  intro u
  simp only [hDecoderFn, exists_computableInO_hDecoderFn_prep, Function.comp_apply]

/-- The decoder `hDecoderFn e` runs in time and space polynomial in `hSize u + |u|`. -/
theorem exists_computableInO_hDecoderFn (e : Polynomial ℕ) :
    ∃ pH : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput (hDecoderFn e)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (fun u => pH.eval (hSize u + u.length)) (fun u => pH.eval (hSize u + u.length)) := by
  obtain ⟨pPrep, hPrep⟩ :=
    decoderPreprocessing_poly e
  obtain ⟨pNw, hNw⟩ := Cslib.Kolmogorov.NW.exists_computableInO_nwDecoderFn
  let pSize : Polynomial ℕ :=
    Polynomial.C 8 + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 3 * (e.comp (Polynomial.C 2 * Polynomial.X))
  let pH : Polynomial ℕ := pPrep + pNw.comp pSize
  refine ⟨pH, ?_⟩
  have hComp := hNw.comp hPrep
  have hBound : ∀ u : List Bool,
      pPrep.eval (hSize u + u.length) + pNw.eval
          (decodedSize (exists_computableInO_hDecoderFn_prep e u).1 +
            (exists_computableInO_hDecoderFn_prep e u).1.length +
              (exists_computableInO_hDecoderFn_prep e u).2.length) ≤
        pH.eval (hSize u + u.length) := by
    intro u
    let H := hSize u + u.length
    let x := 2 ^ Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting u).1
    have hx : x ≤ hSize u := by
      dsimp [x, hSize]
      exact Nat.le_add_right _ _
    have hxH : x ≤ H := by dsimp [H]; omega
    have hEval := eval_mono_nat e (Nat.mul_le_mul_left 2 hxH)
    have hR := reencodedSize_le e u
    have hEval3 := Nat.mul_le_mul_left 3 hEval
    have hbound :
        decodedSize (exists_computableInO_hDecoderFn_prep e u).1 +
            (exists_computableInO_hDecoderFn_prep e u).1.length +
              (exists_computableInO_hDecoderFn_prep e u).2.length ≤
          2 * H + 3 * e.eval (2 * H) + 8 := by
      dsimp [H, x] at hR hEval3 hx
      have hlinear : hSize u + x + u.length ≤ 2 * H := by
        dsimp [H]
        omega
      calc
        _ ≤ hSize u + x + u.length + 3 * e.eval (2 * x) + 8 := hR
        _ ≤ 2 * H + 3 * e.eval (2 * H) + 8 := by omega
    have hpSize : pSize.eval H = 2 * H + 3 * e.eval (2 * H) + 8 := by
      simp [pSize, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
      ring
    have hmono := eval_mono_nat pNw hbound
    change pPrep.eval H + pNw.eval
      (decodedSize (exists_computableInO_hDecoderFn_prep e u).1 +
        (exists_computableInO_hDecoderFn_prep e u).1.length +
          (exists_computableInO_hDecoderFn_prep e u).2.length) ≤ pH.eval H
    rw [Polynomial.eval_add, Polynomial.eval_comp]
    exact Nat.add_le_add_left (by simpa [hpSize] using hmono) _
  have hCompBound := hComp.mono_le hBound hBound
  exact hCompBound.of_enc_eq (g := hDecoderFn e)
    (decoder_eq_nwDecoder_prep e)

/-- The description lemma: the output of the decoder core with test clock `e(2 · 2^j)` and
condition `testAux (2^j) a` has `K^τ` at most the length of `hProgram` plus a constant, at a clock
polynomial in `2^j + m + q + 2^{blockLen} + msgLen + epsInv + |pD| + |a| + |wire|`. -/
theorem exists_timeBoundedAt_nwCoreFn_le (e : Polynomial ℕ) :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (pD : List Bool) (P : NWParams) (j : ℕ) (a : List Bool) (pos : ℕ)
        (wire : List Bool) (idx : ℕ),
        Cslib.Kolmogorov.timeBoundedAt
          (pT.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
            pD.length + a.length + wire.length))
          (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
            (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) ≤
          (((hProgram pD P j a pos wire idx).length + c : ℕ) : ℕ∞) := by
  obtain ⟨pH, hpH⟩ := exists_computableInO_hDecoderFn e
  obtain ⟨c, hc⟩ := Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInO hpH
  let pT := Polynomial.C c * (pH.comp (11 * Polynomial.X + 20) + 1)
  refine ⟨pT, c, ?_⟩
  intro pD P j a pos wire idx
  let u := hProgram pD P j a pos wire idx
  let S := 2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
    pD.length + a.length + wire.length
  have hdec : decodeNWProgram (nwProgram P 0 true pD pos wire idx) =
      (P.m, P.q, P.blockLen, P.msgLen, P.epsInv, 0, pD.length,
        true :: (pD ++ bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) := by
    rw [nwProgram, decodeNWProgram_encNWProgram]
  have hsize : hSize u = 2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv := by
    simp [u, hSize, hProgram, Cslib.Kolmogorov.sdNat, decodedSize, hdec,
      Turing.MultiTapeTM.ofBits_bits,
      Cslib.Encoding.dropDelimited_delimit_append]
    omega
  have hsd : (Cslib.Kolmogorov.sdNat j).length ≤ 3 * 2 ^ j + 1 := by
    rw [Cslib.Kolmogorov.length_sdNat]
    have hj : Nat.size j ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    have hjj : Nat.size (Nat.size j) ≤ Nat.size j := Nat.size_le.mpr Nat.lt_two_pow_self
    have hjpow : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
    omega
  have hlen : u.length ≤ 10 * S + 20 := by
    change (hProgram pD P j a pos wire idx).length ≤ 10 * S + 20
    rw [length_hProgram]
    have hm : Nat.size P.m ≤ P.m := Nat.size_le.mpr Nat.lt_two_pow_self
    have hq : Nat.size P.q ≤ P.q := Nat.size_le.mpr Nat.lt_two_pow_self
    have hbpow : P.blockLen ≤ 2 ^ P.blockLen := Nat.lt_two_pow_self.le
    have hb : Nat.size P.blockLen ≤ 2 ^ P.blockLen :=
      Nat.size_le.mpr (lt_of_le_of_lt hbpow (Nat.lt_two_pow_self (n := 2 ^ P.blockLen)))
    have hmsg : Nat.size P.msgLen ≤ P.msgLen := Nat.size_le.mpr Nat.lt_two_pow_self
    have heps : Nat.size P.epsInv ≤ P.epsInv := Nat.size_le.mpr Nat.lt_two_pow_self
    have hpd : Nat.size pD.length ≤ pD.length := Nat.size_le.mpr Nat.lt_two_pow_self
    have hidx := idxWidth_le P
    dsimp [S]
    omega
  have harg : hSize u + u.length ≤ 11 * S + 20 := by
    rw [hsize]
    dsimp [S]
    omega
  have hclock : c * (pH.eval (hSize u + u.length) + 1) ≤ pT.eval S := by
    dsimp [pT]
    calc
      c * (pH.eval (hSize u + u.length) + 1) ≤
          c * (pH.eval (11 * S + 20) + 1) :=
        Nat.mul_le_mul_left c (Nat.add_le_add_right (eval_mono_nat pH harg) 1)
      _ = (Polynomial.C c * (pH.comp (11 * Polynomial.X + 20) + 1)).eval S := by
        simp [Polynomial.eval_mul, Polynomial.eval_comp]
  calc
    Cslib.Kolmogorov.timeBoundedAt (pT.eval S)
        (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
          (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) ≤
      Cslib.Kolmogorov.timeBoundedAt (c * (pH.eval (hSize u + u.length) + 1))
        (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
          (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) :=
      Cslib.Kolmogorov.timeBoundedAt_anti hclock
    _ = Cslib.Kolmogorov.timeBoundedAt (c * (pH.eval (hSize u + u.length) + 1))
        (hDecoderFn e u) := by
      rw [← hDecoderFn_hProgram e pD P j a pos wire idx]
    _ ≤ ((u.length + c : ℕ) : ℕ∞) := hc u
    _ = (((hProgram pD P j a pos wire idx).length + c : ℕ) : ℕ∞) := by
      rfl

/-- A dense test avoiding the generator yields a trial with the agreement required by the
reconstruction core. -/
private theorem exists_trial_agree_of_dense_avoidance
    {g : ℕ × (List Bool × List Bool) → Bool}
    (pD : List Bool) (τ : ℕ) (P : NWParams) (hP : P.Valid) (x a : List Bool) (j : ℕ)
    (hcompute : ∀ y : Fin P.m → Bool,
      evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) = g (2 ^ j, (a, List.ofFn y)))
    (hdens : (1 : ℝ) / P.epsInv ≤
      ((Finset.univ.filter fun y : Fin P.m → Bool =>
        g (2 ^ j, (a, List.ofFn y)) = true).dens : ℝ))
    (havoid : ∀ z : Fin P.seedLen → Bool,
      g (2 ^ j, (a, List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
        (weakDesign P hP) (codeFn P x) z))) = false) :
    ∃ t : Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m,
      (1 / 2 + 1 / (P.advInv : ℝ)) ≤
        (Cslib.Crypto.PRG.NisanWigderson.trialAgreement (weakDesign P hP) (codeFn P x)
          (fun y => evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) != true) t : ℝ) := by
  let G := Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)
  let gt : (Fin P.m → Bool) → Bool := fun y => g (2 ^ j, (a, List.ofFn y))
  have havoid' : ∀ z, gt (G z) = false := by
    intro z
    simpa [gt, G] using havoid z
  have hAdv := Cslib.Crypto.PRG.Generator.toReal_realExperiment_sub_toReal_idealExperiment_not
    G (test := gt) havoid'
  have hAdv' :
      (G.realExperiment (fun y : Fin P.m → Bool => PMF.pure
        (evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) != true)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment (fun y : Fin P.m → Bool => PMF.pure
          (evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) != true)) true).toReal =
        Finset.dens {y | gt y = true} := by
    simpa [gt, hcompute, Bool.bne_true] using hAdv
  have hdens' : (1 : ℝ) / P.epsInv ≤ (Finset.dens {y | gt y = true} : ℝ) := by
    simpa [gt] using hdens
  have hadvantage : (1 : ℝ) / P.epsInv ≤
      (G.realExperiment (fun y : Fin P.m → Bool => PMF.pure
        (evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) != true)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment (fun y : Fin P.m → Bool => PMF.pure
          (evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) != true)) true).toReal := by
    rw [hAdv']
    exact hdens'
  have hP0 := (NWParams.Valid.eq_1 P).mp hP
  obtain ⟨t, ht⟩ :=
    Cslib.Crypto.PRG.NisanWigderson.exists_half_add_div_le_trialAgreement
      (weakDesign P hP) (codeFn P x)
      (fun y => evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) != true)
      hP0.1 (ε := (1 : ℝ) / P.epsInv) hadvantage
  have hmR : (P.m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hP0.1)
  have heR : (P.epsInv : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hP0.2.2.1)
  have hfrac : (1 : ℝ) / (P.advInv : ℝ) =
      (1 / (P.epsInv : ℝ)) / P.m := by
    rw [NWParams.advInv.eq_1, Nat.cast_mul]
    field_simp
  refine ⟨t, ?_⟩
  rw [hfrac]
  exact ht

/-- A core description whose wire fits the reconstruction budget gives the claimed complexity
and clock bounds. -/
private theorem exists_coreDescription_of_wire_bound
    (e : Polynomial ℕ) (pD : List Bool) (pT₀ : Polynomial ℕ) (c₀ : ℕ)
    (hdesc : ∀ (pD : List Bool) (P : NWParams) (j : ℕ) (a : List Bool) (pos : ℕ)
      (wire : List Bool) (idx : ℕ),
      Cslib.Kolmogorov.timeBoundedAt
        (pT₀.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
          pD.length + a.length + wire.length))
        (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
          (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) ≤
        (((hProgram pD P j a pos wire idx).length + c₀ : ℕ) : ℕ∞)) :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (_hP : P.Valid) (x a : List Bool) (j pos idx : ℕ)
        (wire : List Bool),
        P.m + a.length ≤ 2 ^ j → wire.length ≤ P.bitsPot →
        nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
          (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx) = x →
        Cslib.Kolmogorov.timeBoundedAt
          (pT.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv)) x ≤
          ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
              Nat.size P.msgLen + Nat.size P.epsInv) +
            (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + c : ℕ) : ℕ∞) := by
  let q : Polynomial ℕ := Polynomial.C pD.length + 2 * Polynomial.X + Polynomial.X ^ 2
  let pT := pT₀.comp q
  let c := c₀ + 2 * Nat.size pD.length + pD.length + 12
  refine ⟨pT, c, fun P hP x a j pos idx wire hm hwire hcore => ?_⟩
  let S₀ := 2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv
  have hbounds := hP.bounds
  rcases hbounds with ⟨_, _, _, _, _, _, _, _, _, hblock, _, hbits⟩
  have ha : a.length ≤ S₀ := by dsimp [S₀]; omega
  have hmS : P.m ≤ S₀ := by dsimp [S₀]; omega
  have hpowS : 2 ^ P.blockLen ≤ S₀ := by dsimp [S₀]; omega
  have hwireS : wire.length ≤ S₀ ^ 2 := by
    calc
      wire.length ≤ P.bitsPot := hwire
      _ ≤ P.m * 2 ^ P.blockLen := hbits
      _ ≤ S₀ ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hmS hpowS
  have hS :
      2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
        pD.length + a.length + wire.length ≤ pD.length + 2 * S₀ + S₀ ^ 2 := by
    have hadd : a.length + wire.length ≤ S₀ + S₀ ^ 2 := Nat.add_le_add ha hwireS
    change S₀ + pD.length + a.length + wire.length ≤ pD.length + 2 * S₀ + S₀ ^ 2
    omega
  have hpoly : pT.eval S₀ = pT₀.eval (pD.length + 2 * S₀ + S₀ ^ 2) := by
    simp [pT, q, Polynomial.eval_comp]
  have htime :
      Cslib.Kolmogorov.timeBoundedAt (pT.eval S₀)
        (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
          (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) ≤
        (((hProgram pD P j a pos wire idx).length + c₀ : ℕ) : ℕ∞) := by
    rw [hpoly]
    exact (Cslib.Kolmogorov.timeBoundedAt_anti
      (eval_mono_nat pT₀ hS)).trans (hdesc pD P j a pos wire idx)
  have hlen : (hProgram pD P j a pos wire idx).length + c₀ ≤
      P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
        Nat.size P.msgLen + Nat.size P.epsInv) +
        (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + c := by
    rw [length_hProgram]
    have hidx := idxWidth_le P
    have hpDsize : Nat.size pD.length ≤ pD.length :=
      Nat.size_le.2 Nat.lt_two_pow_self
    dsimp [c]
    omega
  rw [← hcore]
  calc
    Cslib.Kolmogorov.timeBoundedAt (pT.eval S₀)
        (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD (testAux (2 ^ j) a)
          (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) ≤
        (((hProgram pD P j a pos wire idx).length + c₀ : ℕ) : ℕ∞) := htime
    _ ≤ ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
        Nat.size P.msgLen + Nat.size P.epsInv) + (Cslib.Kolmogorov.sdNat j).length +
        2 * a.length + c : ℕ) : ℕ∞) := by exact_mod_cast hlen

/-- Compression from avoidance: if the test `y ↦ g (2^j, (a, y))` accepts at least a `1/epsInv`
fraction of `{0,1}^m` and no output of the generator on the code of `x`, and `m + |a| ≤ 2^j`, then
`K^τ(x) ≤ bitsPot + 6 Σ size(parameters) + |sdNat j| + 2 |a| + c` for a clock `τ` polynomial in
`2^j + m + q + 2^{blockLen} + msgLen + epsInv`. -/
theorem exists_timeBoundedAt_le_of_avoid
    {g : ℕ × (List Bool × List Bool) → Bool}
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool) :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (hP : P.Valid) (x a : List Bool) (j : ℕ),
        x.length = P.msgLen → P.m + a.length ≤ 2 ^ j →
        (1 : ℝ) / P.epsInv ≤
          ((Finset.univ.filter fun y : Fin P.m → Bool =>
            g (2 ^ j, (a, List.ofFn y)) = true).dens : ℝ) →
        (∀ z : Fin P.seedLen → Bool,
          g (2 ^ j, (a, List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
            (weakDesign P hP) (codeFn P x) z))) = false) →
        Cslib.Kolmogorov.timeBoundedAt
          (pT.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv)) x ≤
          ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
              Nat.size P.msgLen + Nat.size P.epsInv) +
            (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + c : ℕ) : ℕ∞) := by
  obtain ⟨pD, e, hpD⟩ := exists_testProgram hg
  obtain ⟨pT₀, c₀, hdesc⟩ := exists_timeBoundedAt_nwCoreFn_le e
  obtain ⟨pT, c, hcompress⟩ :=
    exists_coreDescription_of_wire_bound e pD pT₀ c₀ hdesc
  refine ⟨pT, c, fun P hP x a j hx hm hdens havoid => ?_⟩
  let τ := e.eval (2 * 2 ^ j)
  have hquery (y : Fin P.m → Bool) :
      e.eval (2 ^ j + a.length + (List.ofFn y).length) ≤ τ := by
    have hlen : (List.ofFn y).length = P.m := by simp
    have hsmall : a.length + P.m ≤ 2 ^ j := by omega
    have harg : 2 ^ j + a.length + P.m ≤ 2 * 2 ^ j := by omega
    rw [hlen]
    exact eval_mono_nat e harg
  have hcompute (y : Fin P.m → Bool) :
      evalDetTest pD (testAux (2 ^ j) a) τ (List.ofFn y) =
        g (2 ^ j, (a, List.ofFn y)) := by
    exact hpD (2 ^ j) a (List.ofFn y) τ (by simpa [τ] using hquery y)
  obtain ⟨t, hagree⟩ := exists_trial_agree_of_dense_avoidance
    pD τ P hP x a j hcompute hdens havoid
  obtain ⟨idx, hidx, hdecode⟩ := Cslib.Kolmogorov.NW.nwCoreFn_spec hP hx τ true pD
    (testAux (2 ^ j) a) t hagree
  have hwire : (trialWire P hP (codeFn P x) t).length ≤ P.bitsPot := by
    calc
      (trialWire P hP (codeFn P x) t).length = wireLen P t.pos :=
        length_trialWire P hP (codeFn P x) t
      _ = Cslib.Crypto.PRG.NisanWigderson.reconstructionBits (weakDesign P hP) t.pos :=
        wireLen_eq P hP t.pos
      _ ≤ P.bitsPot := Cslib.Kolmogorov.NW.reconstructionBits_weakDesign_le P hP t.pos
  exact hcompress P hP x a j t.pos idx (trialWire P hP (codeFn P x) t) hm hwire hdecode

/-! ### Generator outputs are compressible -/

/-- The description of a generator output: `msgLen, q, blockLen, m` as framed binary numbers, then
the seed `z` (unframed), then a program `d₀` for the message. -/
def nwOutDesc (P : NWParams) (z d₀ : List Bool) : List Bool :=
  Cslib.Encoding.delimit P.msgLen.bits ++ Cslib.Encoding.delimit P.q.bits ++
    Cslib.Encoding.delimit P.blockLen.bits ++ Cslib.Encoding.delimit P.m.bits ++ z ++ d₀

/-- The machine reading `nwOutDesc` with the budget `B`: parse the four numbers, split seed and
program, run the program for `B` steps and apply the generator, if the parameters are within the
budget. -/
def nwOutFromDesc (Bw : ℕ × List Bool) : List Bool :=
  let r₁ := readNat Bw.2
  let r₂ := readNat r₁.2
  let r₃ := readNat r₂.2
  let r₄ := readNat r₃.2
  let d := (r₂.1 + 1) * r₃.1
  if r₁.1 ≤ Bw.1 ∧ r₂.1 ≤ Bw.1 ∧ r₄.1 ≤ Bw.1 ∧ r₃.1 < Nat.size Bw.1 then
    nwOut ⟨r₁.1, r₂.1, r₃.1, r₄.1, 1⟩
      ((Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor (r₄.2.drop d) Bw.1).getD [])
      (r₄.2.take d)
  else []

/-- The length of `nwOutDesc`. -/
theorem length_nwOutDesc (P : NWParams) (z d₀ : List Bool) :
    (nwOutDesc P z d₀).length =
      2 * (Nat.size P.msgLen + Nat.size P.q + Nat.size P.blockLen + Nat.size P.m) + 4 +
        z.length + d₀.length := by
  simp [nwOutDesc, Cslib.Encoding.length_delimit, Nat.size_eq_bits_len]; ring

/-- The descriptor decoder is polynomial-time on a unary budget and a bit-string description. -/
private theorem nwOutDecoder_polytime :
    Turing.MultiTapeTM.ComputableInPolyTime nwOutFromDesc
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  let inp := encProd encUnary encBits
  have hB : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) inp encUnary :=
    fst encUnary encBits
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) inp encBits :=
    snd encUnary encBits
  have hread : ComputableInPolyTime Cslib.Kolmogorov.NW.readNat encBits
      (encProd encNat encBits) := by
    unfold Cslib.Kolmogorov.NW.readNat
    exact (bitsToNat.comp undelimit).prod dropDelimited
  have hR1 := hread.comp hw
  have hn1 := hR1.fst'
  have hw1 := hR1.snd'
  have hR2 := hread.comp hw1
  have hn2 := hR2.fst'
  have hw2 := hR2.snd'
  have hR3 := hread.comp hw2
  have hn3 := hR3.fst'
  have hw3 := hR3.snd'
  have hR4 := hread.comp hw3
  have hn4 := hR4.fst'
  have hw4 := hR4.snd'
  have hBbin := unary_to_binary.comp hB
  have hBsize := (Turing.MultiTapeTM.ComputableInPolyTime.binary_size).comp hBbin
  have hn1U := binary_min_unary' hB hn1
  have hn2U := binary_min_unary' hB hn2
  have hn3U := binary_min_unary' hBsize hn3
  have hn4U := binary_min_unary' hB hn4
  have hqplus := unary_add.comp (hn2U.prod (const 1))
  have hd := unary_mul.comp (hqplus.prod hn3U)
  have hseed := bitsTakeWithInput hw4 hd
  have hd₀ := bitsDropWithInput hw4 hd
  have hrunOpt := Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_universalTMRunFor.comp
    (hd₀.prod hB)
  have hrun := optionGetDWithInput hrunOpt (const ([] : List Bool))
  have hparams := hn1U.prod (hn2U.prod (hn3U.prod (hn4U.prod hB)))
  have hwords := hrun.prod hseed
  have hcall := hparams.prod hwords
  have hNW := Cslib.Kolmogorov.NW.computableInPolyTime_nwOut.comp hcall
  have hle1 := binary_le' hn1 hBbin
  have hle2 := binary_le' hn2 hBbin
  have hle4 := binary_le' hn4 hBbin
  have hBsizeBin := unary_to_binary.comp hBsize
  have hlt3 := binary_lt' hn3 hBsizeBin
  have hab := bool_and.comp (hle1.prod hle2)
  have habc := bool_and.comp (hab.prod hle4)
  have hguard := bool_and.comp (habc.prod hlt3)
  have hguardD : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide ((readNat p.2).1 ≤ p.1 ∧
        (readNat (readNat p.2).2).1 ≤ p.1 ∧
        (readNat (readNat (readNat (readNat p.2).2).2).2).1 ≤ p.1 ∧
        (readNat (readNat (readNat p.2).2).2).1 < Nat.size p.1)) inp encBool := by
    exact hguard.of_enc_eq (by
      intro p
      cases h1 : decide ((readNat p.2).1 ≤ p.1)
      <;> cases h2 : decide ((readNat (readNat p.2).2).1 ≤ p.1)
      <;> cases h4 : decide ((readNat (readNat (readNat (readNat p.2).2).2).2).1 ≤ p.1)
      <;> cases h3 : decide ((readNat (readNat (readNat p.2).2).2).1 < Nat.size p.1)
      <;> apply congrArg Turing.MultiTapeTM.encBool
      <;> simp [h1, h2, h4, h3])
  have hout := hguardD.ite_decide hNW (const ([] : List Bool))
  exact hout.of_enc_eq (by
    intro p
    rcases p with ⟨B, w⟩
    dsimp only [nwOutFromDesc, Function.comp_def]
    by_cases hg : (readNat w).1 ≤ B ∧
        (readNat (readNat w).2).1 ≤ B ∧
        (readNat (readNat (readNat (readNat w).2).2).2).1 ≤ B ∧
        (readNat (readNat (readNat w).2).2).1 < Nat.size B
    · have h3 := hg.2.2.2
      have hpow : 2 ^ (readNat (readNat (readNat w).2).2).1 ≤ B := Nat.lt_size.mp h3
      have hmin : min B.size (readNat (readNat (readNat w).2).2).1 =
          (readNat (readNat (readNat w).2).2).1 := Nat.min_eq_right h3.le
      rw [hmin]
      simp [hg, hpow]
    · simp [hg])

/-- On a well-formed descriptor, the decoder with budget `2^k` returns the generator output. -/
private theorem nwOutDesc_decodes_output
    (P : NWParams) (x z d₀ : List Bool) (t k : ℕ)
    (hrun : Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor d₀ t = some x)
    (ht : t ≤ 2 ^ k) (hmsg : P.msgLen ≤ 2 ^ k) (hq : P.q ≤ 2 ^ k)
    (hm : P.m ≤ 2 ^ k) (hblock : 2 ^ P.blockLen ≤ 2 ^ k)
    (hz : z.length = P.seedLen) :
    nwOutFromDesc (2 ^ k, nwOutDesc P z d₀) = nwOut P x z := by
  have hblock' : P.blockLen ≤ k :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hblock
  have hruns : Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor d₀ (2 ^ k) = some x :=
    Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor_mono d₀ ht hrun
  have hd : (P.q + 1) * P.blockLen = P.seedLen := rfl
  have hlen : (P.q + 1) * P.blockLen = z.length := hd.trans hz.symm
  have htake : List.take ((P.q + 1) * P.blockLen) (z ++ d₀) = z := by
    rw [hlen]
    exact List.take_left' rfl
  have hdrop : List.drop ((P.q + 1) * P.blockLen) (z ++ d₀) = d₀ := by
    rw [hlen]
    exact List.drop_left' rfl
  have hguard : P.msgLen ≤ 2 ^ k ∧ P.q ≤ 2 ^ k ∧ P.m ≤ 2 ^ k ∧
      P.blockLen < Nat.size (2 ^ k) := by
    simp only [Nat.size_pow]
    omega
  simp [nwOutFromDesc, nwOutDesc, Cslib.Kolmogorov.NW.readNat,
    Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append,
    Turing.MultiTapeTM.ofBits_bits, hguard, htake, hdrop, hruns,
    Cslib.Kolmogorov.NW.nwOut_congr_epsInv]

/-- Generator outputs are compressible: if `d₀` prints `x` within `t ≤ 2^k` steps and the
parameters and `2^{blockLen}` are at most `2^k`, then `nwOut P x z` has `K` at most
`|sdNat k| + |nwOutDesc P z d₀| + c` at a clock polynomial in `2^k + |nwOutDesc P z d₀|`. -/
theorem exists_timeBoundedAt_nwOut_le :
    ∃ (q : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (x z d₀ : List Bool) (t k : ℕ),
        Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor d₀ t = some x → t ≤ 2 ^ k →
        P.msgLen ≤ 2 ^ k → P.q ≤ 2 ^ k → P.m ≤ 2 ^ k → 2 ^ P.blockLen ≤ 2 ^ k →
        z.length = P.seedLen →
        Cslib.Kolmogorov.timeBoundedAt (q.eval (2 ^ k + (nwOutDesc P z d₀).length)) (nwOut P x z) ≤
          (((Cslib.Kolmogorov.sdNat k).length + (nwOutDesc P z d₀).length + c : ℕ) : ℕ∞) := by
  obtain ⟨q, c, hq⟩ :=
    Cslib.Kolmogorov.exists_timeBoundedAt_le_of_twoPowParam
      (G := fun p : ℕ × List Bool => nwOutFromDesc p)
      nwOutDecoder_polytime
  refine ⟨q, c, fun P x z d₀ t k hrun ht hmsg hqBound hm hblock hz => ?_⟩
  have heval := nwOutDesc_decodes_output
    P x z d₀ t k hrun ht hmsg hqBound hm hblock hz
  rw [← heval]
  exact hq k (nwOutDesc P z d₀)

/-! ### The reconstruction wire on lists -/

/-- The seed bits of block `j` when the rows of block `i` are overwritten by the word `a` (indexed
by the overlap rows of `i` and `j`). -/
def blockWordExt (P : NWParams) (i j : ℕ) (a seed : List Bool) : List Bool :=
  (List.range P.blockLen).map fun r =>
    if min ((P.cols.getD j []).getD r 0) P.q = min ((P.cols.getD i []).getD r 0) P.q then
      a.getD ((overlapRows P i j).idxOf r) false
    else seed.getD (r * (P.q + 1) + min ((P.cols.getD j []).getD r 0) P.q) false

/-- The wire of the trial `(pos, seed, bit, pad)` for the code of `x`, computed on lists: for every
block `j < pos` the table of code bits over all words on the overlap rows, then the candidate bit,
then the padding bits after `pos`. -/
def wireList (P : NWParams) (x : List Bool) (pos : ℕ) (seed : List Bool) (bit : Bool)
    (pad : List Bool) : List Bool :=
  ((List.range pos).flatMap fun j =>
      (allWords (overlapRows P pos j).length).map fun a =>
        codeBit P x (blockWordExt P pos j a seed)) ++
    [bit] ++ (List.range (P.m - pos - 1)).map fun l => pad.getD (pos + 1 + l) false

/-- For each row, restricting the seed after overwriting the first block gives the list encoding
of the block word used in the wire table. -/
private theorem wireList_eq_trialWire_blockWord
    (P : NWParams) (hP : P.Valid) (i j : Fin P.m)
    (a : List Bool) (seed : Fin P.seedLen → Bool) :
    List.ofFn ((weakDesign P hP).restrict j
      ((weakDesign P hP).extend i (fillRows P i.val j.val a) seed)) =
        blockWordExt P i.val j.val a (List.ofFn seed) := by
  apply List.ext_get
  · simp [blockWordExt]
  · intro r hr₁ hr₂
    let r' : Fin P.blockLen := ⟨r, by simpa [blockWordExt] using hr₂⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, blockWordExt,
      List.getElem_map, List.getElem_range]
    change ((weakDesign P hP).restrict j
      ((weakDesign P hP).extend i (fillRows P i.val j.val a) seed)) r' = _
    rw [weakDesign_restrict]
    by_cases hcol : min ((P.cols.getD j.val []).getD r 0) P.q =
        min ((P.cols.getD i.val []).getD r 0) P.q
    · have hcell : P.cell r' (P.col j r') =
          ((weakDesign P hP).block i).orderEmbOfFin
            ((weakDesign P hP).card_block i) r' := by
        have hfin : P.col i r' = P.col j r' := Fin.ext hcol.symm
        rw [← hfin, ← congrFun (orderEmbOfFin_weakDesign P hP i) r']
      rw [hcell]
      rw [Cslib.Crypto.PRG.NisanWigderson.Design.extend_apply_orderEmbOfFin
        (weakDesign P hP) i (fillRows P i.val j.val a) seed r']
      rw [ite_eq_left hcol]
      simp [r', fillRows]
    · have hnot : P.cell r' (P.col j r') ∉ (weakDesign P hP).block i := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨r'', _, heq⟩
        have hinj := P.cell_injective heq
        have : r'' = r' := hinj.1
        subst r''
        have hv := congrArg Fin.val hinj.2
        exact hcol hv.symm
      rw [Cslib.Crypto.PRG.NisanWigderson.Design.extend_apply_of_notMem
        (weakDesign P hP) i (fillRows P i.val j.val a) seed hnot]
      rw [ite_eq_right hcol]
      have hindex :
          r * (P.q + 1) + min ((P.cols.getD j.val []).getD r 0) P.q < P.seedLen := by
        change (P.cell r' (P.col j r')).val < P.seedLen
        exact (P.cell r' (P.col j r')).isLt
      have hindex' : r * (P.q + 1) + min ((P.cols.getD j.val []).getD r 0) P.q <
          (List.ofFn seed).length := by simpa using hindex
      rw [List.getD_eq_getElem _ _ hindex', List.getElem_ofFn]
      rfl

/-- On a trial, `wireList` is the reconstruction wire of the generator on the code of `x`. -/
theorem wireList_eq_trialWire (P : NWParams) (hP : P.Valid) (x : List Bool)
    (t : Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) :
    wireList P x t.pos (List.ofFn t.seed) t.bit (List.ofFn t.pad) =
      trialWire P hP (codeFn P x) t := by
  have htable :
      List.flatMap (fun j => (allWords (overlapRows P t.pos j).length).map fun a =>
        codeBit P x (blockWordExt P t.pos j a (List.ofFn t.seed))) (List.range t.pos) =
      List.flatMap (fun j => (allWords (overlapRows P t.pos j).length).map fun a =>
        if hj : j < P.m then
          Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)
            ((weakDesign P hP).extend t.pos (fillRows P t.pos j a) t.seed) ⟨j, hj⟩
        else false) (List.range t.pos) := by
    apply List.flatMap_congr
    intro j hj
    have hjlt : j < P.m := by
      have := List.mem_range.mp hj
      omega
    apply List.map_congr_left
    intro a _
    rw [dite_eq_left hjlt]
    rw [Cslib.Crypto.PRG.NisanWigderson.generator_apply]
    simpa only [codeFn] using
      (congrArg (codeBit P x)
        (wireList_eq_trialWire_blockWord P hP t.pos ⟨j, hjlt⟩ a t.seed)).symm
  have hpad :
      List.map (fun l => (List.ofFn t.pad).getD (↑t.pos + 1 + l) false)
        (List.range (P.m - ↑t.pos - 1)) =
      List.map (fun l => if h : ↑t.pos + 1 + l < P.m then
        t.pad ⟨↑t.pos + 1 + l, h⟩ else false) (List.range (P.m - ↑t.pos - 1)) := by
    apply List.map_congr_left
    intro l hl
    have hlt : ↑t.pos + 1 + l < P.m := by
      have := List.mem_range.mp hl
      omega
    rw [dite_eq_left hlt]
    have hget : (List.ofFn t.pad).getD (↑t.pos + 1 + l) false =
        t.pad ⟨↑t.pos + 1 + l, hlt⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
      rw [List.getElem_ofFn]
    exact hget
  simp only [wireList, trialWire]
  rw [htable, hpad]

/-- For `pos < m`, the wire has length `wireLen P pos`. -/
theorem length_wireList (P : NWParams) (x : List Bool) {pos : ℕ} (hpos : pos < P.m)
    (seed : List Bool) (bit : Bool) (pad : List Bool) :
    (wireList P x pos seed bit pad).length = wireLen P pos := by
  have hwords : ∀ n, (allWords n).length = 2 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [allWords, List.length_flatMap]
        change ((allWords n).map (fun _ => 2)).sum = 2 ^ (n + 1)
        calc
          _ = (allWords n).length * 2 := by
            change (List.map (Function.const (List Bool) 2) (allWords n)).sum = _
            rw [List.map_const, List.sum_replicate, Nat.nsmul_eq_mul]
          _ = 2 ^ (n + 1) := by rw [ih, Nat.pow_succ]
  simp only [wireList, List.length_append, List.length_flatMap, List.length_map,
    List.length_range, List.length_cons, List.length_nil, hwords, wireLen, tableOffset]
  omega

/-- The overlap rows are computable by filtering the unary block-length range using the two
capped columns. -/
private theorem overlapRows_computableInPolyTime
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) {i j : α → ℕ}
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i input Turing.MultiTapeTM.encUnary)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j input Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun c => overlapRows (P c) (i c) (j c)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
  have hparams : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => ((P c).blockLen, (P c).q, (P c).m)) input
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) :=
    hP.blockLen.prod (hP.q.prod hP.m)
  have hcols : Turing.MultiTapeTM.ComputableInPolyTime (fun c => (P c).cols) input
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
    apply (Cslib.Kolmogorov.NW.computableInPolyTime_greedyCols.comp hparams).of_enc_eq
    intro c
    rfl
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hcols' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (P p.1).cols) inp
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) :=
    hcols.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hi' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => i p.1) inp
      Turing.MultiTapeTM.encUnary :=
    hi.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hj' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => j p.1) inp
      Turing.MultiTapeTM.encUnary :=
    hj.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hr : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
  have hcolsI := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcols' hi' []
  have hcolsJ := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcols' hj' []
  have hrowI := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsI hr 0
  have hrowJ := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsJ hr 0
  have hq : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => (P p.1).q) inp
      Turing.MultiTapeTM.encUnary :=
    hP.q.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hminI := Turing.MultiTapeTM.ComputableInPolyTime.unary_min.comp (hrowI.prod hq)
  have hminJ := Turing.MultiTapeTM.ComputableInPolyTime.unary_min.comp (hrowJ.prod hq)
  have htest := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hminI hminJ
  simpa [overlapRows] using Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hP.blockLen) htest

/-- Each extended block word is computable by mapping over the rows and choosing an overlap or
seed bit. -/
private theorem blockWordExt_computableInPolyTime
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) {i j : α → ℕ} {a seed : α → List Bool}
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i input Turing.MultiTapeTM.encUnary)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j input Turing.MultiTapeTM.encUnary)
    (ha : Turing.MultiTapeTM.ComputableInPolyTime a input Turing.MultiTapeTM.encBits)
    (hseed : Turing.MultiTapeTM.ComputableInPolyTime seed input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => blockWordExt (P c) (i c) (j c) (a c) (seed c)) input
      Turing.MultiTapeTM.encBits := by
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hrows := overlapRows_computableInPolyTime hP hi hj
  have hrows' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => overlapRows (P p.1) (i p.1) (j p.1)) inp
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    hrows.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hi' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => i p.1) inp
      Turing.MultiTapeTM.encUnary :=
    hi.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hj' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => j p.1) inp
      Turing.MultiTapeTM.encUnary :=
    hj.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hr : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
  have hcols0 : Turing.MultiTapeTM.ComputableInPolyTime (fun c => (P c).cols) input
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
    have hparams : Turing.MultiTapeTM.ComputableInPolyTime
        (fun c => ((P c).blockLen, (P c).q, (P c).m)) input
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) :=
      hP.blockLen.prod (hP.q.prod hP.m)
    apply (Cslib.Kolmogorov.NW.computableInPolyTime_greedyCols.comp hparams).of_enc_eq
    intro c
    rfl
  have hcols := hcols0.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hcolsI := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcols hi' []
  have hcolsJ := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcols hj' []
  have hrowI := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsI hr 0
  have hrowJ := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsJ hr 0
  have hq : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => (P p.1).q) inp
      Turing.MultiTapeTM.encUnary :=
    hP.q.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hminI := Turing.MultiTapeTM.ComputableInPolyTime.unary_min.comp (hrowI.prod hq)
  have hminJ := Turing.MultiTapeTM.ComputableInPolyTime.unary_min.comp (hrowJ.prod hq)
  have hsame := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hminJ hminI
  have hidx := Turing.MultiTapeTM.ComputableInPolyTime.idxOfWithInput hrows' hr
  have ha' := ha.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hreadA := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput ha' hidx false
  have hqOne := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hq
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hrowTimes := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hr hqOne
  have hseedIdx := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hrowTimes hminJ
  have hseed' := hseed.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hreadSeed := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hseed' hseedIdx false
  have hbit := hsame.ite hreadA hreadSeed
  have hbit' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => if min (((P p.1).cols.getD (j p.1) []).getD p.2 0) (P p.1).q =
        min (((P p.1).cols.getD (i p.1) []).getD p.2 0) (P p.1).q then
          (a p.1).getD ((overlapRows (P p.1) (i p.1) (j p.1)).idxOf p.2) false
        else (seed p.1).getD (p.2 * ((P p.1).q + 1) +
          min (((P p.1).cols.getD (j p.1) []).getD p.2 0) (P p.1).q) false) inp
      Turing.MultiTapeTM.encBool := by
    simpa only [Function.comp_def, beq_iff_eq] using hbit
  have hmap := Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
    (list := fun c : α => List.range (P c).blockLen)
    (f := fun c r =>
      if min (((P c).cols.getD (j c) []).getD r 0) (P c).q =
          min (((P c).cols.getD (i c) []).getD r 0) (P c).q then
        (a c).getD ((overlapRows (P c) (i c) (j c)).idxOf r) false
      else (seed c).getD (r * ((P c).q + 1) +
        min (((P c).cols.getD (j c) []).getD r 0) (P c).q) false)
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hP.blockLen) hbit'
  simpa [blockWordExt] using hmap

/-- The overlap words for earlier blocks and their corresponding code bits are computable. -/
private theorem wireTables_computableInPolyTime
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) {x seed : α → List Bool} {pos : α → ℕ}
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x input Turing.MultiTapeTM.encBits)
    (hseed : Turing.MultiTapeTM.ComputableInPolyTime seed input Turing.MultiTapeTM.encBits)
    (hpos : Turing.MultiTapeTM.ComputableInPolyTime pos input Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => (List.range (pos c)).flatMap fun j =>
        (allWords (overlapRows (P c) (pos c) j).length).map fun a =>
          codeBit (P c) (x c) (blockWordExt (P c) (pos c) j a (seed c))) input
      Turing.MultiTapeTM.encBits := by
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hP1 : ParamsPolyTime inp (fun p : α × ℕ => P p.1)
      (fun p => B p.1) :=
    ParamsPolyTime.comp hP
      (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hpos1 := hpos.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hj1 : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
  have hrows := overlapRows_computableInPolyTime hP1 hpos1 hj1
  have hrowsLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (overlapRows (P p.1) (pos p.1) p.2).length) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_list' hrows
  have hWords := Cslib.Kolmogorov.NW.computableInPolyTime_allWords hrowsLen hP1.budget
    (fun p => by
      have hlen : (overlapRows (P p.1) (pos p.1) p.2).length ≤ (P p.1).blockLen := by
        unfold overlapRows
        exact (List.length_filter_le _ _).trans (by simp)
      calc
        2 ^ (overlapRows (P p.1) (pos p.1) p.2).length ≤ 2 ^ (P p.1).blockLen :=
          Nat.pow_le_pow_right (by norm_num) hlen
        _ ≤ B p.1 := hP1.le_budget p)
  let inpA := Turing.MultiTapeTM.encProd inp Turing.MultiTapeTM.encBits
  have hp : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × ℕ) × List Bool => z.1) inpA inp :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encBits
  have hc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × ℕ) × List Bool => z.1.1) inpA input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary).comp hp
  have hj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × ℕ) × List Bool => z.1.2) inpA Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).comp hp
  have ha : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × ℕ) × List Bool => z.2) inpA Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd inp Turing.MultiTapeTM.encBits
  have hP2 : ParamsPolyTime inpA (fun z : (α × ℕ) × List Bool => P z.1.1)
      (fun z => B z.1.1) := ParamsPolyTime.comp hP1 hp
  have hx' := hx.comp hc
  have hseed' := hseed.comp hc
  have hpos' := hpos.comp hc
  have hblock := blockWordExt_computableInPolyTime hP2 hpos' hj ha hseed'
  have hcode := Cslib.Kolmogorov.NW.computableInPolyTime_codeBit hP2.msgLen hP2.blockLen
    hP2.budget hP2.le_budget hx' hblock
  have hinner : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (allWords (overlapRows (P p.1) (pos p.1) p.2).length).map fun a =>
        codeBit (P p.1) (x p.1) (blockWordExt (P p.1) (pos p.1) p.2 a (seed p.1))) inp
      Turing.MultiTapeTM.encBits := by
    simpa using Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput hWords hcode
  exact Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hpos) hinner

/-- The wire is polynomial-time computable from polynomial-time parameters (with a budget for
`2^{blockLen}`), message, position, seed, bit and padding. -/
theorem computableInPolyTime_wireList {α : Type} {input : α ↪ List Bool} {P : α → NWParams}
    {B : α → ℕ} (hP : ParamsPolyTime input P B) {x seed pad : α → List Bool} {pos : α → ℕ}
    {bit : α → Bool}
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x input Turing.MultiTapeTM.encBits)
    (hpos : Turing.MultiTapeTM.ComputableInPolyTime pos input Turing.MultiTapeTM.encUnary)
    (hseed : Turing.MultiTapeTM.ComputableInPolyTime seed input Turing.MultiTapeTM.encBits)
    (hbit : Turing.MultiTapeTM.ComputableInPolyTime bit input Turing.MultiTapeTM.encBool)
    (hpad : Turing.MultiTapeTM.ComputableInPolyTime pad input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => wireList (P c) (x c) (pos c) (seed c) (bit c) (pad c)) input
      Turing.MultiTapeTM.encBits := by
  have htables := wireTables_computableInPolyTime hP hx hseed hpos
  have hcount₁ := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hP.m hpos
  have hcount := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hcount₁
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hpadRange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hcount
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hpos' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => pos p.1) inp Turing.MultiTapeTM.encUnary :=
    hpos.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hl : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
  have hindex := Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hpos'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)) hl
  have hpad' := hpad.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary)
  have hpadRead := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hpad' hindex false
  have hpadRead' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (pad p.1).getD (pos p.1 + 1 + p.2) false) inp
      Turing.MultiTapeTM.encBool := by
    simpa only [Function.comp_def] using hpadRead
  have hpadding := Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
    (list := fun c : α => List.range ((P c).m - pos c - 1))
    (f := fun c l => (pad c).getD (pos c + 1 + l) false) hpadRange hpadRead'
  simpa [wireList, List.append_assoc] using
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend htables
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsCons hbit hpadding)

end Cslib.Kolmogorov.Hirahara18
