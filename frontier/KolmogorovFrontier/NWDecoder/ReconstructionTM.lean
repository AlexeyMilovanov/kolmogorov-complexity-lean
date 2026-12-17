/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import KolmogorovFrontier.NWDecoder.ConcatCode
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Sampling
public import CslibFrontier.Crypto.Primitives.PRG.Deterministic
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import KolmogorovFrontier.Shared.ProbabilisticMeasures
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
-- needs `greedyCols`, `NWParams.cols` and the generated `NWParams` field equations.
import all KolmogorovFrontier.NWDecoder.WeakDesign
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import KolmogorovFrontier.Shared.TimeBoundedLifts
import KolmogorovFrontier.Shared.SublinearTwoFrames
import KolmogorovFrontier.ProbKolmogorov.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# The Nisan–Wigderson decoder machine and time-bounded complexity bounds

The generator `nwOut` on lists outputs, for each block of the greedy weak design, the bit of the
concatenated codeword of `x` at the seed bits of the block. A deterministic test is a program `pD`
run conditionally for `t_D` steps. A reconstruction of the generator is written as a wire of
`reconstructionBits` bits; from it, the decoder tabulates the next-bit guess of the test on all
points, list decodes the table and returns the entry with a given index. A program for the decoder
is a header of seven binary numbers followed by the test, the position, the wire and the index.

If the test distinguishes the generator on the codeword of `x` with advantage `1/epsInv`, this gives
`K^t(x | aux) ≤ bitsPot + |pD| + 2 size |pD| + 6 Σ size(parameters) + c` for a polynomial clock `t`
in `m + q + 2^blockLen + |x| + |pD| + |aux| + t_D`, and the same bound for unconditional `K^t`, for
tests that avoid the generator, and for probabilistic `pK^t`.

## Main definitions

* `Cslib.Kolmogorov.NW.nwOut`: the generator on lists.
* `Cslib.Kolmogorov.NW.evalDetTest`: the deterministic test given by a program.
* `Cslib.Kolmogorov.NW.trialWire`, `Cslib.Kolmogorov.NW.wireGuess`: the wire format of a
  reconstruction and the guess read from it.
* `Cslib.Kolmogorov.NW.nwCore`, `Cslib.Kolmogorov.NW.nwProgram`,
  `Cslib.Kolmogorov.NW.nwDecoderFn`: the decoder core, the program layout and the decoder.

## Main results

* `Cslib.Kolmogorov.NW.nwOut_eq_generator`, `Cslib.Kolmogorov.NW.computableInPolyTime_nwOut`.
* `Cslib.Kolmogorov.NW.exists_computableInO_nwDecoderFn`: the decoder with an explicit time bound.
* `Cslib.Kolmogorov.NW.exists_condTimeBoundedAt_le_of_dens`,
  `Cslib.Kolmogorov.NW.exists_condTimeBoundedAt_le_of_avoid`,
  `Cslib.Kolmogorov.NW.exists_timeBoundedAt_le_of_dens`,
  `Cslib.Kolmogorov.NW.exists_condProbTimeBoundedAt_le_of_dens`: the complexity bounds.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Lemma 4.6 and Lemma 4.9.
-/

-- Keep definitions exposed so `nwOut_congr_epsInv` reduces its record update definitionally.
@[expose] public section

namespace Cslib.Kolmogorov.NW

/-! ### The generator on lists -/

/-- The seed bits of block `i`: row `r` reads the seed at `r (q + 1) + col i r`. -/
def blockWord (P : NWParams) (i : ℕ) (z : List Bool) : List Bool :=
  (List.range P.blockLen).map fun r =>
    z.getD (r * (P.q + 1) + min ((P.cols.getD i []).getD r 0) P.q) false

/-- The Nisan–Wigderson generator on lists: output bit `i < m` is the codeword bit of `x` at the
seed bits of block `i`. -/
def nwOut (P : NWParams) (x z : List Bool) : List Bool :=
  (List.range P.m).map fun i => codeBit P x (blockWord P i z)

/-- On seeds of length `seedLen`, `nwOut` is the generator of the weak design on the codeword. -/
theorem nwOut_eq_generator (P : NWParams) (hP : P.Valid) (x : List Bool)
    (_hx : x.length = P.msgLen) (z : Fin P.seedLen → Bool) :
    nwOut P x (List.ofFn z) =
      List.ofFn (fun i : Fin P.m =>
        Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x) z i) := by
  classical
  have hblock (i : Fin P.m) :
      blockWord P i.val (List.ofFn z) =
        List.ofFn ((weakDesign P hP).restrict i z) := by
    apply List.ext_getElem
    · simp [blockWord]
    · intro r hr₁ hr₂
      have hr : r < P.blockLen := by simpa [blockWord] using hr₁
      simp only [blockWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      change (List.ofFn z).getD
          (r * (P.q + 1) + min ((P.cols.getD i.val []).getD r 0) P.q) false =
        ((weakDesign P hP).restrict i z) ⟨r, hr⟩
      let r' : Fin P.blockLen := ⟨r, hr⟩
      have hcell : (P.cell r' (P.col i r') : ℕ) =
          r * (P.q + 1) + min ((P.cols.getD i.val []).getD r 0) P.q := by
        rw [NWParams.cell.eq_1]
        simp only [r']
        change r * (P.q + 1) + (P.col i r' : ℕ) = _
        rw [Cslib.Kolmogorov.NW.col_val]
        rw [NWParams.cols.eq_1, getD_greedyCols i.isLt]
        congr 1
        exact (Nat.min_eq_left (getD_greedyBlock_le P.blockLen P.q _ r)).symm
      have hindex : r * (P.q + 1) + min ((P.cols.getD i.val []).getD r 0) P.q <
          (List.ofFn z).length := by
        rw [List.length_ofFn]
        rw [← hcell]
        exact (P.cell r' (P.col i r')).isLt
      rw [List.getD_eq_getElem _ _ hindex, List.getElem_ofFn]
      have hfin : (⟨r * (P.q + 1) + min ((P.cols.getD i.val []).getD r 0) P.q,
          by simpa using hindex⟩ : Fin P.seedLen) = P.cell r' (P.col i r') := by
        apply Fin.ext
        exact hcell.symm
      rw [hfin]
      rw [Cslib.Crypto.PRG.NisanWigderson.Design.restrict_apply,
        orderEmbOfFin_weakDesign]
  apply List.ext_getElem
  · simp [nwOut]
  · intro i hi₁ hi₂
    have hi : i < P.m := by simpa [nwOut] using hi₁
    simp only [nwOut, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [Cslib.Crypto.PRG.NisanWigderson.generator_apply, codeFn]
    exact congrArg (codeBit P x) (hblock ⟨i, hi⟩)

/-- The input encoding `((msgLen, (q, (blockLen, (m, B)))), (x, z))` of the generator. -/
abbrev encNWCall :
    (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × List Bool) ↪ List Bool :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))))
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)

/-- The generator does not read `epsInv`. -/
theorem nwOut_congr_epsInv (P : NWParams) (e : ℕ) (x z : List Bool) :
    nwOut { P with epsInv := e } x z = nwOut P x z := by
  apply List.ext_getElem
  · simp [nwOut]
  · intro i hi₁ hi₂
    simp only [nwOut, List.getElem_map, List.getElem_range]
    simp only [codeBit, blockWord]
    congr 1

/-- The generator is computable in polynomial time, under the budget guard `2 ^ blockLen ≤ B`. -/
theorem computableInPolyTime_nwOut :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => if 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2 then
          nwOut ⟨c.1.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2.1, 1⟩ c.2.1 c.2.2 else [])
      encNWCall Turing.MultiTapeTM.encBits := by
  classical
  let α := (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) × (List Bool × List Bool)
  let β := α × ℕ
  let δ := α × (ℕ × ℕ)
  let g : α → Bool := fun c => decide (2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2)
  let P' : α → NWParams := fun c =>
    ⟨c.1.1, c.1.2.1, if g c then c.1.2.2.1 else 0, c.1.2.2.2.1, 1⟩
  let B' : α → ℕ := fun c => max c.1.2.2.2.2 1
  have hml : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.1.1) encNWCall Turing.MultiTapeTM.encUnary := by fun_prop
  have hq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.1.2.1) encNWCall Turing.MultiTapeTM.encUnary := by fun_prop
  have hbl : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.1.2.2.1) encNWCall Turing.MultiTapeTM.encUnary := by fun_prop
  have hm : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.1.2.2.2.1) encNWCall Turing.MultiTapeTM.encUnary := by fun_prop
  have hB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.1.2.2.2.2) encNWCall Turing.MultiTapeTM.encUnary := by fun_prop
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.2.1) encNWCall Turing.MultiTapeTM.encBits := by fun_prop
  have hz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.2.2) encNWCall Turing.MultiTapeTM.encBits := by fun_prop
  have hpow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => 2 ^ c.1.2.2.1) encNWCall Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow).comp hbl
  have hBbin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => c.1.2.2.2.2) encNWCall Turing.MultiTapeTM.encNat :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary).comp hB
  have hg : Turing.MultiTapeTM.ComputableInPolyTime g encNWCall
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_le' hpow hBbin
  have hbl' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => (P' c).blockLen) encNWCall Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => if g c then c.1.2.2.1 else 0) encNWCall Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.ite hg hbl
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
  have hPmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => (P' c).msgLen) encNWCall Turing.MultiTapeTM.encUnary := by
    simpa [P'] using hml
  have hPq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => (P' c).q) encNWCall Turing.MultiTapeTM.encUnary := by
    simpa [P'] using hq
  have hPm : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => (P' c).m) encNWCall Turing.MultiTapeTM.encUnary := by
    simpa [P'] using hm
  have hPbudget : Turing.MultiTapeTM.ComputableInPolyTime B' encNWCall
      Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_max' hB
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hPle : ∀ c : α, 2 ^ (P' c).blockLen ≤ B' c := by
    intro c
    by_cases h : 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2
    · simp [P', B', g, h]
    · simp [P', B', g, h]
  have hParams : ParamsPolyTime encNWCall P' B' :=
    ⟨hPmsg, hPq, hbl', hPm,
      Turing.MultiTapeTM.ComputableInPolyTime.const 1, hPbudget, hPle⟩
  have hcols : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => (P' c).cols) encNWCall
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
    convert computableInPolyTime_greedyCols.comp
      (hbl'.prod (hPq.prod hPm)) using 1
    · funext c
      rw [NWParams.cols.eq_1]
      rfl
  let encβ := Turing.MultiTapeTM.encProd encNWCall Turing.MultiTapeTM.encUnary
  let encδ := Turing.MultiTapeTM.encProd encNWCall
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
  have hcolsδ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => (P' p.1).cols) encδ
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
    exact hcols.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => p.2.1) encδ Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => p.2.2) encδ Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)
  have hcolsI : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => ((P' p.1).cols.getD p.2.1 [])) encδ
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsδ hi []
  have hcolsIR : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => ((P' p.1).cols.getD p.2.1 []).getD p.2.2 0) encδ
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsI hr 0
  have hqδ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => (P' p.1).q) encδ Turing.MultiTapeTM.encUnary := by
    exact hPq.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hqPlus : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => (P' p.1).q + 1) encδ Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hqδ
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hcolMin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => min (((P' p.1).cols.getD p.2.1 []).getD p.2.2 0) (P' p.1).q)
      encδ Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_min' hcolsIR hqδ
  have hmulIndex : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => p.2.2 * ((P' p.1).q + 1)) encδ Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hr hqPlus
  have hindex : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => p.2.2 * ((P' p.1).q + 1) +
        min (((P' p.1).cols.getD p.2.1 []).getD p.2.2 0) (P' p.1).q)
      encδ Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hmulIndex hcolMin
  have hzδ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => p.1.2.2) encδ Turing.MultiTapeTM.encBits := by
    exact hz.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hbitδ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : δ => p.1.2.2 |>.getD
        (p.2.2 * ((P' p.1).q + 1) +
          min (((P' p.1).cols.getD p.2.1 []).getD p.2.2 0) (P' p.1).q) false)
      encδ Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hzδ hindex false
  have hassoc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (p.1.1, (p.1.2, p.2)))
      (Turing.MultiTapeTM.encProd encβ Turing.MultiTapeTM.encUnary) encδ := by
    have hfirst : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => p.1.1)
        (Turing.MultiTapeTM.encProd encβ Turing.MultiTapeTM.encUnary) encNWCall := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encNWCall Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst encβ Turing.MultiTapeTM.encUnary)
    have hsecond : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => p.1.2)
        (Turing.MultiTapeTM.encProd encβ Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary := by
      exact
        (Turing.MultiTapeTM.ComputableInPolyTime.snd
          encNWCall Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst encβ Turing.MultiTapeTM.encUnary)
    have hthird : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => p.2)
        (Turing.MultiTapeTM.encProd encβ Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.snd encβ Turing.MultiTapeTM.encUnary
    exact hfirst.prod (hsecond.prod hthird)
  have hbitAssoc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (p.1.1.2.2).getD
        (p.2 * ((P' p.1.1).q + 1) +
          min (((P' p.1.1).cols.getD p.1.2 []).getD p.2 0) (P' p.1.1).q) false)
      (Turing.MultiTapeTM.encProd encβ Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by
    convert hbitδ.comp hassoc using 1; funext p; rfl
  have hrows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => List.range (P' p.1).blockLen) encβ
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_range'
      (hbl'.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
  have hword : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => blockWord (P' p.1) p.2 p.1.2.2) encβ
      Turing.MultiTapeTM.encBits := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : β => (List.range (P' p.1).blockLen).map
        (fun r => p.1.2.2.getD
          (r * ((P' p.1).q + 1) +
            min (((P' p.1).cols.getD p.2 []).getD r 0) (P' p.1).q) false))
      encβ Turing.MultiTapeTM.encBits
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput hrows hbitAssoc
  have hParamsβ : ParamsPolyTime encβ (fun p : β => P' p.1) (fun p => B' p.1) :=
    hParams.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hxβ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => p.1.2.1) encβ Turing.MultiTapeTM.encBits :=
    hx.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hcode : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => codeBit (P' p.1) p.1.2.1 (blockWord (P' p.1) p.2 p.1.2.2))
      encβ Turing.MultiTapeTM.encBool :=
    computableInPolyTime_codeBit hParamsβ.msgLen hParamsβ.blockLen hParamsβ.budget
      hParamsβ.le_budget hxβ hword
  have hrange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => List.range (P' c).m) encNWCall
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hParams.m
  have hout : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => nwOut (P' c) c.2.1 c.2.2) encNWCall
      Turing.MultiTapeTM.encBits := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : α => (List.range (P' c).m).map
        (fun i => codeBit (P' c) c.2.1 (blockWord (P' c) i c.2.2)))
      encNWCall Turing.MultiTapeTM.encBits
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput hrange hcode
  have hguarded := Turing.MultiTapeTM.ComputableInPolyTime.ite hg hout
    (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  have heq : (fun c : α => if g c then nwOut (P' c) c.2.1 c.2.2 else []) =
      (fun c => if 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2 then
        nwOut ⟨c.1.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2.1, 1⟩ c.2.1 c.2.2 else []) := by
    funext c
    by_cases h : 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2 <;> simp [g, P', h]
  exact heq ▸ hguarded

/-! ### The deterministic test -/

/-- The test accepts `w` iff the program `pD`, run conditionally on `(w, aux)` for `t_D` steps,
outputs `[true]`. -/
def evalDetTest (pD aux : List Bool) (t_D : ℕ) (w : List Bool) : Bool :=
  DescriptionMethod.condUniversalTMRunFor pD
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (w, aux))
    t_D == some [true]

/-- The test is computable in polynomial time in `(pD, aux, t_D, w)` with `t_D` in unary. -/
theorem computableInPolyTime_evalDetTest {α : Type} {input : α ↪ List Bool}
    {pD aux w : α → List Bool} {t : α → ℕ}
    (hpD : Turing.MultiTapeTM.ComputableInPolyTime pD input Turing.MultiTapeTM.encBits)
    (haux : Turing.MultiTapeTM.ComputableInPolyTime aux input Turing.MultiTapeTM.encBits)
    (ht : Turing.MultiTapeTM.ComputableInPolyTime t input Turing.MultiTapeTM.encUnary)
    (hw : Turing.MultiTapeTM.ComputableInPolyTime w input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => evalDetTest (pD a) (aux a) (t a) (w a)) input Turing.MultiTapeTM.encBool := by
  have hwa : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits (w a, aux a)) input Turing.MultiTapeTM.encBits := by
    simpa only [Function.comp_apply, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply] using
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
        (Turing.MultiTapeTM.ComputableInPolyTime.delimit.comp hw) haux)
  have hargs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (pD a, (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits (w a, aux a), t a))) input
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)) :=
    hpD.prod (hwa.prod ht)
  have hrun := DescriptionMethod.computableInPolyTime_condUniversalTMRunFor.comp hargs
  have hyes : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : α => some [true]) input
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const (some [true])
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun a => DescriptionMethod.condUniversalTMRunFor (pD a)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (w a, aux a)) (t a) == some [true]) input Turing.MultiTapeTM.encBool
  exact hrun.beq hyes

/-! ### The wire format of a reconstruction -/

section Wire
open Cslib.Crypto.PRG.NisanWigderson

/-- The rows, in increasing order, where blocks `i` and `j` have the same column. -/
def overlapRows (P : NWParams) (i j : ℕ) : List ℕ :=
  (List.range P.blockLen).filter fun r =>
    decide (min ((P.cols.getD i []).getD r 0) P.q = min ((P.cols.getD j []).getD r 0) P.q)

/-- The offset of table `j` in the wire of position `i`: `Σ_{j' < j} 2 ^ |overlapRows i j'|`. -/
def tableOffset (P : NWParams) (i j : ℕ) : ℕ :=
  ((List.range j).map fun j' => 2 ^ (overlapRows P i j').length).sum

/-- The length of the wire of position `i`: the tables, the candidate bit and the padding. -/
def wireLen (P : NWParams) (i : ℕ) : ℕ := tableOffset P i i + (P.m - i)

/-- The `m`-bit test input of the guess at position `i` and point `u`, read from the wire. -/
def wireQuery (P : NWParams) (i : ℕ) (wire u : List Bool) : List Bool :=
  (List.range P.m).map fun j =>
    if j < i then
      wire.getD (tableOffset P i j + (allWords (overlapRows P i j).length).idxOf
        ((overlapRows P i j).map fun r => u.getD r false)) false
    else if j = i then wire.getD (tableOffset P i i) false
    else wire.getD (tableOffset P i i + (j - i)) false

/-- The next-bit guess at the point `u`: the candidate bit if the test accepts the query, its
negation otherwise. -/
def wireGuess (P : NWParams) (test : List Bool → Bool) (i : ℕ) (wire u : List Bool) : Bool :=
  if test (wireQuery P i wire u) then wire.getD (tableOffset P i i) false
  else !(wire.getD (tableOffset P i i) false)

/-- The block assignment that reads the bits of `a` on the overlap rows of `i` and `j`. -/
def fillRows (P : NWParams) (i j : ℕ) (a : List Bool) : Fin P.blockLen → Bool :=
  fun r => a.getD ((overlapRows P i j).idxOf r.val) false

/-- The wire of a trial: for each `j < pos` the table of the generator bit `j` over all
assignments of the overlap rows, then the candidate bit, then the padding bits. -/
def trialWire (P : NWParams) (hP : P.Valid) (f : (Fin P.blockLen → Bool) → Bool)
    (t : Trial P.seedLen P.m) : List Bool :=
  ((List.range t.pos).flatMap fun j =>
      (allWords (overlapRows P t.pos j).length).map fun a =>
        if hj : j < P.m then
          generator (weakDesign P hP) f
            ((weakDesign P hP).extend t.pos (fillRows P t.pos j a) t.seed) ⟨j, hj⟩
        else false)
    ++ [t.bit] ++
    (List.range (P.m - t.pos - 1)).map fun l =>
      if h : t.pos + 1 + l < P.m then t.pad ⟨t.pos + 1 + l, h⟩ else false

/-- The wire length at position `i` is the size of a reconstruction at `i`. -/
theorem wireLen_eq (P : NWParams) (hP : P.Valid) (i : Fin P.m) :
    wireLen P i = reconstructionBits (weakDesign P hP) i := by
  classical
  have hColsMem (a : Fin P.m) : P.cols.getD a.val [] ∈ P.cols := by
    have hlen : P.cols.length = P.m := by
      simp [NWParams.cols.eq_1, length_greedyCols]
    have hidx : a.val < P.cols.length := by rw [hlen]; exact a.isLt
    rw [List.getD_eq_getElem _ _ hidx]
    exact List.getElem_mem hidx
  have hColsLen (a : Fin P.m) : (P.cols.getD a.val []).length = P.blockLen :=
    (mem_greedyCols (by simpa only [NWParams.cols.eq_1] using hColsMem a)).1
  have hColBound (a r : ℕ) (ha : a < P.m) :
      (P.cols.getD a []).getD r 0 ≤ P.q := by
    have hlen : P.cols.length = P.m := by
      simp [NWParams.cols.eq_1, length_greedyCols]
    have hidx : a < P.cols.length := by rw [hlen]; exact ha
    have hmem : P.cols.getD a [] ∈ P.cols := by
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    exact (mem_greedyCols (by simpa only [NWParams.cols.eq_1] using hmem)).2 r
  have hRowsLen (j : Fin i) :
      (overlapRows P i.val j.val).length =
        agreeCount (P.cols.getD i.val []) (P.cols.getD j.val []) := by
    unfold overlapRows agreeCount
    rw [hColsLen i]
    congr 1
    apply List.filter_congr
    intro r _hr
    rw [Nat.min_eq_left (hColBound i.val r i.isLt),
      Nat.min_eq_left (hColBound j.val r (by omega))]
  have hRowsCard (j : Fin i) :
      (overlapRows P i.val j.val).length =
        ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card := by
    calc
      (overlapRows P i.val j.val).length =
          agreeCount (P.cols.getD i.val []) (P.cols.getD j.val []) := hRowsLen j
      _ = ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card := by
        symm
        simpa using card_overlap_weakDesign P hP i (Fin.castLE i.isLt.le j)
  have hSumRange (n : ℕ) (f : ℕ → ℕ) :
      ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  have hTable : tableOffset P i.val i.val =
      ∑ j : Fin i, 2 ^ ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card := by
    unfold tableOffset
    rw [hSumRange i.val (fun j => 2 ^ (overlapRows P i.val j).length)]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => 2 ^ (overlapRows P i.val j).length) i]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRowsCard j]
  unfold wireLen reconstructionBits
  rw [hTable]

/-- The wire of a trial has length `wireLen` at its position. -/
theorem length_trialWire (P : NWParams) (hP : P.Valid) (f : (Fin P.blockLen → Bool) → Bool)
    (t : Trial P.seedLen P.m) : (trialWire P hP f t).length = wireLen P t.pos := by
  simp only [trialWire, List.length_append, List.length_singleton, List.length_flatMap,
    List.length_map, List.length_range, length_allWords, wireLen, tableOffset]
  omega

/-- Reading a flattened list at a table offset returns the corresponding table entry. -/
private theorem flatMap_getD_at_offset
    {α : Type} (n : ℕ) (B : ℕ → List α) (j e : ℕ) (d : α)
    (hj : j < n) (he : e < (B j).length) :
    ((List.range n).flatMap B).getD
        ((((List.range j).map fun k => (B k).length).sum) + e) d = (B j).getD e d ∧
      ((((List.range j).map fun k => (B k).length).sum) + e) <
        ((List.range n).flatMap B).length := by
  induction n generalizing j e with
  | zero => omega
  | succ n ih =>
    have hflat : (List.range (n + 1)).flatMap B =
        ((List.range n).flatMap B) ++ B n := by
      rw [List.range_succ, List.flatMap_append]
      simp
    by_cases hjn : j < n
    · have hrec := ih j e hjn he
      constructor
      · rw [hflat, List.getD_append _ _ _ _ hrec.2]
        exact hrec.1
      · rw [hflat, List.length_append]
        exact hrec.2.trans_le (Nat.le_add_right _ _)
    · have hjeq : j = n := by omega
      subst j
      have hlen : ((List.range n).flatMap B).length =
          ((List.range n).map fun k => (B k).length).sum := by
        simp only [List.length_flatMap]
      constructor
      · rw [hflat, List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]
        rw [hlen, Nat.add_sub_cancel_left]
      · rw [hflat, List.length_append, hlen]
        omega

/-- Reading a table offset and an index returns its entry from the flattened trial wire. -/
private theorem trialWire_getD_tableEntry (P : NWParams) (hP : P.Valid)
    (f : (Fin P.blockLen → Bool) → Bool) (t : Trial P.seedLen P.m)
    (j : Fin t.pos) (a : List Bool)
    (ha : a ∈ allWords (overlapRows P t.pos j).length) :
    (trialWire P hP f t).getD
      (tableOffset P t.pos j + (allWords (overlapRows P t.pos j).length).idxOf a) false =
      generator (weakDesign P hP) f
        ((weakDesign P hP).extend t.pos (fillRows P t.pos j a) t.seed)
        ⟨j, by omega⟩ := by
  classical
  let table : ℕ → List Bool := fun k =>
    (allWords (overlapRows P t.pos k).length).map fun w =>
      if hk : k < P.m then
        generator (weakDesign P hP) f
          ((weakDesign P hP).extend t.pos (fillRows P t.pos k w) t.seed) ⟨k, hk⟩
      else false
  let tabs := (List.range t.pos).flatMap table
  let words := allWords (overlapRows P t.pos j).length
  let e := words.idxOf a
  have he : e < words.length := by
    dsimp [e]
    exact List.idxOf_lt_length_of_mem ha
  have heTable : e < (table j).length := by
    simp [table, words, he]
  have hoffset : ((List.range j).map fun k => (table k).length).sum =
      tableOffset P t.pos j := by
    simp [table, tableOffset, length_allWords]
  have hread := flatMap_getD_at_offset
    t.pos table j e false j.isLt heTable
  rw [hoffset] at hread
  have hindex : tableOffset P t.pos j + e < tabs.length := by
    simpa [tabs] using hread.2
  let pads := (List.range (P.m - t.pos - 1)).map fun l =>
    if h : t.pos + 1 + l < P.m then t.pad ⟨t.pos + 1 + l, h⟩ else false
  change ((tabs ++ [t.bit]) ++ pads).getD (tableOffset P t.pos j + e) false = _
  have hprefix : tableOffset P t.pos j + e < (tabs ++ [t.bit]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [List.getD_append _ _ _ _ hprefix, List.getD_append _ _ _ _ hindex, hread.1]
  have hjP : (j : ℕ) < P.m := by omega
  have hword : (allWords (overlapRows P t.pos j).length)[e]'(by simpa [words] using he) = a := by
    dsimp [e, words]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have hmap : (table j).getD e false =
      generator (weakDesign P hP) f
        ((weakDesign P hP).extend t.pos (fillRows P t.pos j a) t.seed)
        ⟨j, by omega⟩ := by
    rw [List.getD_eq_getElem _ _ heTable]
    rw [List.getElem_map, hword]
    simp [hjP]
  exact hmap

/-- An earlier table offset reads the entry stored at the current block's overlap assignment. -/
private theorem trialWire_getD_overlapEntry (P : NWParams) (hP : P.Valid)
    (f : (Fin P.blockLen → Bool) → Bool) (t : Trial P.seedLen P.m)
    (x : Fin P.blockLen → Bool) (j : ℕ) (hj : j < t.pos) :
    (trialWire P hP f t).getD
      (tableOffset P t.pos j +
        (allWords (overlapRows P t.pos j).length).idxOf
          ((overlapRows P t.pos j).map fun r => (List.ofFn x).getD r false)) false =
      generator (weakDesign P hP) f
        ((weakDesign P hP).extend t.pos
          (fillRows P t.pos j
            ((overlapRows P t.pos j).map fun r => (List.ofFn x).getD r false)) t.seed)
        ⟨j, by omega⟩ := by
  let rows := overlapRows P t.pos j
  let a := rows.map fun r => (List.ofFn x).getD r false
  have ha : a ∈ allWords rows.length := by
    apply mem_allWords.mpr
    simp [a]
  exact trialWire_getD_tableEntry P hP f t ⟨j, hj⟩ a ha

/-- Filling overlap rows from `x` preserves the corresponding generator bit. -/
private theorem generator_extend_eq_of_overlap (P : NWParams) (hP : P.Valid)
    (f : (Fin P.blockLen → Bool) → Bool) (t : Trial P.seedLen P.m)
    (x : Fin P.blockLen → Bool) (j : ℕ) (hj : j < t.pos) :
    generator (weakDesign P hP) f
      ((weakDesign P hP).extend t.pos
        (fillRows P t.pos j
          ((overlapRows P t.pos j).map fun r => (List.ofFn x).getD r false)) t.seed)
        ⟨j, by omega⟩ =
    generator (weakDesign P hP) f
      ((weakDesign P hP).extend t.pos x t.seed) ⟨j, by omega⟩ := by
  classical
  let D := weakDesign P hP
  let j' : Fin P.m := ⟨j, by omega⟩
  let rows := overlapRows P t.pos j
  let a := rows.map fun r => (List.ofFn x).getD r false
  have hxy : ∀ k ∈ D.overlap t.pos j', fillRows P t.pos j a k = x k := by
    intro k hk
    have hk' : k ∈ Finset.univ.filter fun r : Fin P.blockLen => P.col t.pos r = P.col j' r := by
      rw [← weakDesign_overlap P hP t.pos j']
      exact hk
    have hcol : P.col t.pos k = P.col j' k := (Finset.mem_filter.mp hk').2
    have hrow : k.val ∈ rows := by
      change k.val ∈ (List.range P.blockLen).filter fun r =>
        decide (min ((P.cols.getD t.pos []).getD r 0) P.q =
          min ((P.cols.getD j' []).getD r 0) P.q)
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr k.isLt, ?_⟩
      have hmin₁ : min ((P.cols.getD t.pos []).getD k.val 0) P.q = P.col t.pos k := by
        rw [← col_val P t.pos k]
        exact Nat.min_eq_left (by have := (P.col t.pos k).isLt; omega)
      have hmin₂ : min ((P.cols.getD j' []).getD k.val 0) P.q = P.col j' k := by
        rw [← col_val P j' k]
        exact Nat.min_eq_left (by have := (P.col j' k).isLt; omega)
      rw [hmin₁, hmin₂, congrArg Fin.val hcol]
      simp
    have hidx : rows.idxOf k.val < rows.length := List.idxOf_lt_length_of_mem hrow
    have hread : a.getD (rows.idxOf k.val) false = x k := by
      rw [List.getD_eq_getElem _ _ (by simpa [a] using hidx)]
      dsimp only [a]
      rw [List.getElem_map, List.getElem_idxOf hidx]
      have hbit : (List.ofFn x).getD k.val false = x k := by
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp
      exact hbit
    change a.getD (rows.idxOf k.val) false = x k
    exact hread
  exact (Cslib.Crypto.PRG.NisanWigderson.dependsOn_generator_extend D f t.pos j' t.seed) hxy

/-- The candidate bit is stored at the wire position after the earlier tables. -/
private theorem trialWire_getD_candidate (P : NWParams) (hP : P.Valid)
    (f : (Fin P.blockLen → Bool) → Bool) (t : Trial P.seedLen P.m) :
    (trialWire P hP f t).getD (tableOffset P t.pos t.pos) false = t.bit := by
  let tabs := (List.range t.pos).flatMap fun j =>
    (allWords (overlapRows P t.pos j).length).map fun a =>
      if hj : j < P.m then
        generator (weakDesign P hP) f
          ((weakDesign P hP).extend t.pos (fillRows P t.pos j a) t.seed) ⟨j, hj⟩
      else false
  let pads := (List.range (P.m - t.pos - 1)).map fun l =>
    if h : t.pos + 1 + l < P.m then t.pad ⟨t.pos + 1 + l, h⟩ else false
  have htabs : tabs.length = tableOffset P t.pos t.pos := by
    simp [tabs, tableOffset, List.length_flatMap, List.length_map, length_allWords]
  change (tabs ++ [t.bit] ++ pads).getD (tableOffset P t.pos t.pos) false = t.bit
  have hbefore : tableOffset P t.pos t.pos < (tabs ++ [t.bit]).length := by
    simp only [List.length_append, List.length_singleton]
    rw [htabs]
    omega
  rw [List.getD_append _ _ _ _ hbefore]
  rw [List.getD_append_right _ _ _ _ (by simp [htabs])]
  simp [htabs]

/-- A query position after the candidate reads the corresponding padding bit. -/
private theorem trialWire_getD_padding (P : NWParams) (hP : P.Valid)
    (f : (Fin P.blockLen → Bool) → Bool) (t : Trial P.seedLen P.m)
    (j : Fin P.m) (hj : t.pos < j) :
    (trialWire P hP f t).getD
      (tableOffset P t.pos t.pos + ((j : ℕ) - t.pos)) false = t.pad j := by
  let tabs := (List.range t.pos).flatMap fun k =>
    (allWords (overlapRows P t.pos k).length).map fun a =>
      if hk : k < P.m then
        generator (weakDesign P hP) f
          ((weakDesign P hP).extend t.pos (fillRows P t.pos k a) t.seed) ⟨k, hk⟩
      else false
  let pads := (List.range (P.m - t.pos - 1)).map fun l =>
    if h : t.pos + 1 + l < P.m then t.pad ⟨t.pos + 1 + l, h⟩ else false
  have htabs : tabs.length = tableOffset P t.pos t.pos := by
    simp [tabs, tableOffset, List.length_flatMap, List.length_map, length_allWords]
  have hprefix : (tabs ++ [t.bit]).length = tableOffset P t.pos t.pos + 1 := by
    simp [htabs]
  change (tabs ++ [t.bit] ++ pads).getD
      (tableOffset P t.pos t.pos + ((j : ℕ) - t.pos)) false = t.pad j
  have hindex : (tabs ++ [t.bit]).length ≤
      tableOffset P t.pos t.pos + ((j : ℕ) - t.pos) := by
    rw [hprefix]
    omega
  rw [List.getD_append_right _ _ _ _ hindex]
  have hrem : tableOffset P t.pos t.pos + ((j : ℕ) - t.pos) -
      (tabs ++ [t.bit]).length = (j : ℕ) - t.pos - 1 := by
    rw [hprefix]
    omega
  rw [hrem]
  have hrem_lt : (j : ℕ) - t.pos - 1 < P.m - t.pos - 1 := by
    have := j.isLt
    have hjv : (t.pos : ℕ) < (j : ℕ) := by simpa only [Fin.lt_def] using hj
    omega
  have hrem_lt' : (j : ℕ) - t.pos - 1 < pads.length := by
    simpa [pads] using hrem_lt
  rw [List.getD_eq_getElem _ _ hrem_lt']
  simp only [pads, List.getElem_map, List.getElem_range]
  have hjv : (t.pos : ℕ) < (j : ℕ) := by simpa only [Fin.lt_def] using hj
  have hval : t.pos + 1 + ((j : ℕ) - t.pos - 1) = (j : ℕ) := by omega
  have hbound : t.pos + 1 + ((j : ℕ) - t.pos - 1) < P.m := by
    rw [hval]
    exact j.isLt
  have hfin : (⟨t.pos + 1 + ((j : ℕ) - t.pos - 1), hbound⟩ : Fin P.m) = j := by
    apply Fin.ext
    exact hval
  have hcond := hbound
  simp [hcond, hfin]

/-- Querying a trial wire gives its test input at each coordinate. -/
private theorem wireQuery_trialWire_eq (P : NWParams) (hP : P.Valid)
    (f : (Fin P.blockLen → Bool) → Bool) (t : Trial P.seedLen P.m)
    (x : Fin P.blockLen → Bool) :
    wireQuery P t.pos (trialWire P hP f t) (List.ofFn x) =
      List.ofFn (fun j : Fin P.m =>
        if hj : (j : ℕ) < t.pos then
          Fin.take t.pos t.pos.isLt.le
            (generator (weakDesign P hP) f
              ((weakDesign P hP).extend t.pos x t.seed)) ⟨j, hj⟩
        else if j = t.pos then t.bit else t.pad j) := by
  classical
  apply List.ext_getElem
  · simp [wireQuery]
  · intro j hj₁ hj₂
    have hjm : j < P.m := by simpa [wireQuery] using hj₁
    by_cases hpre : j < t.pos
    · simp only [wireQuery, List.getElem_map, List.getElem_range,
        List.getElem_ofFn, ite_eq_left hpre]
      rw [trialWire_getD_overlapEntry P hP f t x j hpre]
      simpa [Fin.take_apply, hpre] using
        (generator_extend_eq_of_overlap P hP f t x j hpre)
    · by_cases hcur : j = t.pos
      · simp only [wireQuery, List.getElem_map, List.getElem_range,
          List.getElem_ofFn, ite_eq_right hpre]
        simpa [hpre, hcur] using
          (trialWire_getD_candidate P hP f t)
      · simp only [wireQuery, List.getElem_map, List.getElem_range,
          List.getElem_ofFn, ite_eq_right hpre]
        have hposle : (t.pos : ℕ) ≤ j := Nat.le_of_not_gt hpre
        have hne : (t.pos : ℕ) ≠ j := by
          intro he
          exact hcur he.symm
        have hposlt : (t.pos : ℕ) < j := lt_of_le_of_ne hposle hne
        have hpos : t.pos < (⟨j, hjm⟩ : Fin P.m) := by
          exact Fin.lt_def.mpr hposlt
        have hcurFinNe : (⟨j, hjm⟩ : Fin P.m) ≠ t.pos := by
          intro he
          apply hcur
          exact congrArg Fin.val he
        have hpad := trialWire_getD_padding P hP f t ⟨j, hjm⟩ hpos
        simpa [hpre, hcur, hcurFinNe] using hpad

/-- On the wire of a trial, the guess is the trial's next-bit guess. -/
theorem wireGuess_trialWire (P : NWParams) (hP : P.Valid) (f : (Fin P.blockLen → Bool) → Bool)
    (test : List Bool → Bool) (t : Trial P.seedLen P.m) (x : Fin P.blockLen → Bool) :
    wireGuess P test t.pos (trialWire P hP f t) (List.ofFn x) =
      trialGuess (weakDesign P hP) f (fun y => test (List.ofFn y)) t x := by
  rw [wireGuess, wireQuery_trialWire_eq,
    trialWire_getD_candidate, trialGuess, Cslib.Crypto.PRG.nextBitGuess]

end Wire

/-- The overlap rows are computable in polynomial time from the two block indices. -/
private theorem computableInPolyTime_overlapRows
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) {i j : α → ℕ}
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i input Turing.MultiTapeTM.encUnary)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j input Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => overlapRows (P a) (i a) (j a)) input
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
  have hparams : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => ((P a).blockLen, (P a).q, (P a).m)) input
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)) :=
    hP.blockLen.prod (hP.q.prod hP.m)
  have hcols : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).cols) input
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
    apply (computableInPolyTime_greedyCols.comp hparams).of_enc_eq
    intro a
    rw [NWParams.cols.eq_1]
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
  have hminI := Turing.MultiTapeTM.ComputableInPolyTime.unary_min' hrowI hq
  have hminJ := Turing.MultiTapeTM.ComputableInPolyTime.unary_min' hrowJ hq
  have htest := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hminI hminJ
  simpa [overlapRows] using Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hP.blockLen) htest

/-- A table's unary offset is computable in polynomial time. -/
private theorem computableInPolyTime_wireGuess_tableOffset
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) {i j : α → ℕ}
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i input Turing.MultiTapeTM.encUnary)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j input Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => tableOffset (P a) (i a) (j a)) input
      Turing.MultiTapeTM.encUnary := by
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.1) inp input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary
  have hP' : ParamsPolyTime inp (fun p : α × ℕ => P p.1) (fun p => B p.1) :=
    ParamsPolyTime.comp hP hfst
  have hi' := hi.comp hfst
  have hj' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
  have hrows := computableInPolyTime_overlapRows hP' hi' hj'
  have hrowsLen := Turing.MultiTapeTM.ComputableInPolyTime.length_list' hrows
  have hpow := Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hrowsLen
  have hterm := Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded hpow
    hP'.budget (fun p => by
      have hlen : (overlapRows (P p.1) (i p.1) p.2).length ≤ (P p.1).blockLen := by
        unfold overlapRows
        exact (List.length_filter_le _ _).trans (by simp)
      calc
        2 ^ (overlapRows (P p.1) (i p.1) p.2).length ≤ 2 ^ (P p.1).blockLen :=
          Nat.pow_le_pow_right (by norm_num) hlen
        _ ≤ B p.1 := hP.le_budget p.1)
  let step : α → ℕ → ℕ → ℕ := fun a s j' => s + 2 ^ (overlapRows (P a) (i a) j').length
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => step p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd inp Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary := by
    have hp := Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary
    have hstate :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).comp hp
    have ha :=
      (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary).comp hp
    have hjj := Turing.MultiTapeTM.ComputableInPolyTime.snd inp Turing.MultiTapeTM.encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hstate.prod (hterm.comp (ha.prod hjj)))
  have hlist := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hj
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : α => 0) input
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 0
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (hinit := hinit) (hcompute := ⟨hlist, hstep, inferInstance, inferInstance⟩)
    (growth := B)
    ⟨hP.budget.polyBounded, fun a state value _ => by
      simp only [step, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      have hlen : (overlapRows (P a) (i a) value).length ≤ (P a).blockLen := by
        unfold overlapRows
        exact (List.length_filter_le _ _).trans (by simp)
      calc
        state + 2 ^ (overlapRows (P a) (i a) value).length ≤ state + 2 ^ (P a).blockLen :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by norm_num) hlen) state
        _ ≤ state + B a := Nat.add_le_add_left (hP.le_budget a) state⟩
  apply hfold.of_enc_eq
  intro a
  simp [tableOffset, step, List.sum_eq_foldl, List.foldl_map]

/-- The wire query is computable in polynomial time. -/
private theorem computableInPolyTime_wireQuery
    {α : Type} {input : α ↪ List Bool} {P : α → NWParams} {B : α → ℕ}
    (hP : ParamsPolyTime input P B) {pos : α → ℕ} {wire u : α → List Bool}
    (hpos : Turing.MultiTapeTM.ComputableInPolyTime pos input Turing.MultiTapeTM.encUnary)
    (hwire : Turing.MultiTapeTM.ComputableInPolyTime wire input Turing.MultiTapeTM.encBits)
    (hu : Turing.MultiTapeTM.ComputableInPolyTime u input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => wireQuery (P a) (pos a) (wire a) (u a)) input Turing.MultiTapeTM.encBits := by
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.1) inp input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary
  have hP' : ParamsPolyTime inp (fun p : α × ℕ => P p.1) (fun p => B p.1) :=
    ParamsPolyTime.comp hP hfst
  have hpos' := hpos.comp hfst
  have hj : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary
  have hrows := computableInPolyTime_overlapRows hP' hpos' hj
  have hrowsLen := Turing.MultiTapeTM.ComputableInPolyTime.length_list' hrows
  have hwords := computableInPolyTime_allWords hrowsLen hP'.budget (fun p => by
    have hlen : (overlapRows (P p.1) (pos p.1) p.2).length ≤ (P p.1).blockLen := by
      unfold overlapRows
      exact (List.length_filter_le _ _).trans (by simp)
    calc
      2 ^ (overlapRows (P p.1) (pos p.1) p.2).length ≤ 2 ^ (P p.1).blockLen :=
        Nat.pow_le_pow_right (by norm_num) hlen
      _ ≤ B p.1 := hP.le_budget p.1)
  have hwire' := hwire.comp hfst
  have hposJ := computableInPolyTime_wireGuess_tableOffset hP' hpos' hj
  have hposPos := computableInPolyTime_wireGuess_tableOffset hP' hpos' hpos'
  let inp₂ := Turing.MultiTapeTM.encProd inp Turing.MultiTapeTM.encUnary
  have hp := Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary
  have ha := (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary).comp hp
  have hU₂ := hu.comp ha
  have hr₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => p.2) inp₂ Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd inp Turing.MultiTapeTM.encUnary
  have hgetU := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hU₂ hr₂ false
  have hgetU' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (u p.1.1).getD p.2 false) inp₂ Turing.MultiTapeTM.encBool := by
    simpa only [Function.comp_apply] using hgetU
  have hqueryWord := Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
    (list := fun a : α × ℕ => overlapRows (P a.1) (pos a.1) a.2)
    (f := fun a r => (u a.1).getD r false) hrows hgetU'
  have hindex :=
    Turing.MultiTapeTM.ComputableInPolyTime.idxOfWithInput hwords hqueryWord
  have hBeforeIndex := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hposJ hindex
  have hBeforeRaw :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hwire' hBeforeIndex false
  have hlistBEq : (List.instBEq : BEq (List Bool)) =
      @instBEqOfDecidableEq (List Bool) inferInstance := by
    congrm BEq.mk ?_
    funext x y
    change (x == y) = _
    rw [Bool.eq_iff_iff, @beq_iff_eq _ (_), decide_eq_true_iff]
  have hBefore : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α × ℕ => (wire a.1).getD
        (tableOffset (P a.1) (pos a.1) a.2 +
          (allWords (overlapRows (P a.1) (pos a.1) a.2).length).idxOf
            ((overlapRows (P a.1) (pos a.1) a.2).map fun r => (u a.1).getD r false)) false)
      inp Turing.MultiTapeTM.encBool := by
    apply hBeforeRaw.of_enc_eq
    intro a
    simp only [Function.comp_apply]
    rw [← hlistBEq]
  have hMiddle := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hwire' hposPos false
  have hSub := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hj hpos'
  have hAfterIndex := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hposPos hSub
  have hAfter := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hwire' hAfterIndex false
  have hLt := Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hj hpos'
  have hEq := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hj hpos'
  have hBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => if p.2 < pos p.1 then
        (wire p.1).getD (tableOffset (P p.1) (pos p.1) p.2 +
          (allWords (overlapRows (P p.1) (pos p.1) p.2).length).idxOf
            ((overlapRows (P p.1) (pos p.1) p.2).map fun r =>
              (u p.1).getD r false)) false
      else if p.2 = pos p.1 then
        (wire p.1).getD (tableOffset (P p.1) (pos p.1) (pos p.1)) false
      else
        (wire p.1).getD (tableOffset (P p.1) (pos p.1) (pos p.1) +
          (p.2 - pos p.1)) false)
      inp Turing.MultiTapeTM.encBool := by
    exact hLt.ite_decide hBefore (hEq.ite_decide hMiddle hAfter)
  have hRange := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hP.m
  simpa [wireQuery] using Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
    hRange hBit

/-- The guess for the test `y ↦ evalDetTest pD aux t_D y != neg` is computable in polynomial
time. -/
theorem computableInPolyTime_wireGuess {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B)
    {pD aux wire u : α → List Bool} {tD pos : α → ℕ} {neg : α → Bool}
    (hpD : Turing.MultiTapeTM.ComputableInPolyTime pD input Turing.MultiTapeTM.encBits)
    (haux : Turing.MultiTapeTM.ComputableInPolyTime aux input Turing.MultiTapeTM.encBits)
    (htD : Turing.MultiTapeTM.ComputableInPolyTime tD input Turing.MultiTapeTM.encUnary)
    (hneg : Turing.MultiTapeTM.ComputableInPolyTime neg input Turing.MultiTapeTM.encBool)
    (hpos : Turing.MultiTapeTM.ComputableInPolyTime pos input Turing.MultiTapeTM.encUnary)
    (hwire : Turing.MultiTapeTM.ComputableInPolyTime wire input Turing.MultiTapeTM.encBits)
    (hu : Turing.MultiTapeTM.ComputableInPolyTime u input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => wireGuess (P a) (fun y => evalDetTest (pD a) (aux a) (tD a) y != neg a)
        (pos a) (wire a) (u a)) input Turing.MultiTapeTM.encBool := by
  have hOffset := computableInPolyTime_wireGuess_tableOffset hP hpos hpos
  have hQuery := computableInPolyTime_wireQuery hP hpos hwire hu
  have hTest := computableInPolyTime_evalDetTest hpD haux htD hQuery
  have hAccept := Turing.MultiTapeTM.ComputableInPolyTime.bne hTest hneg
  have hCandidate := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hwire hOffset false
  exact hAccept.ite hCandidate (Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hCandidate)

/-- The table offsets are computable in polynomial time in unary. -/
theorem computableInPolyTime_tableOffset {α : Type} {input : α ↪ List Bool}
    {P : α → NWParams} {B : α → ℕ} (hP : ParamsPolyTime input P B) {i j : α → ℕ}
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i input Turing.MultiTapeTM.encUnary)
    (hj : Turing.MultiTapeTM.ComputableInPolyTime j input Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => tableOffset (P a) (i a) (j a)) input
      Turing.MultiTapeTM.encUnary := by
  let inp := Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary
  let inpRow := Turing.MultiTapeTM.encProd inp Turing.MultiTapeTM.encUnary
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.1) inp input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary
  have hP' : ParamsPolyTime inp (fun p : α × ℕ => P p.1) (fun p => B p.1) :=
    hP.comp hfst
  have hi' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => i p.1) inp
      Turing.MultiTapeTM.encUnary := hi.comp hfst
  have hcols : Turing.MultiTapeTM.ComputableInPolyTime (fun a => (P a).cols) input
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
    exact (computableInPolyTime_greedyCols.comp (hP.blockLen.prod (hP.q.prod hP.m))).of_enc_eq
      fun a => by rfl
  have hcols' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => (P p.1).cols) inp
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) :=
    hcols.comp hfst
  have hj' : Turing.MultiTapeTM.ComputableInPolyTime (fun p : α × ℕ => p.2) inp
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.snd input _
  have hrows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => overlapRows (P p.1) (i p.1) p.2) inp
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    have hcolsRow := hcols'.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary)
    have hα : Turing.MultiTapeTM.ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.1.1)
        inpRow input := by
      exact hfst.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary)
    have hiRow := hi.comp hα
    have hjRow : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => p.1.2) inpRow Turing.MultiTapeTM.encUnary :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary)
    have hr : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : (α × ℕ) × ℕ => p.2) inpRow Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.snd inp Turing.MultiTapeTM.encUnary
    have hqRow := hP.q.comp hα
    have hcolsI := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsRow hiRow []
    have hcolsJ := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsRow hjRow []
    have hrowI := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsI hr 0
    have hrowJ := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hcolsJ hr 0
    have hminI := (Turing.MultiTapeTM.ComputableInPolyTime.unary_min).comp
      (hrowI.prod hqRow)
    have hminJ := (Turing.MultiTapeTM.ComputableInPolyTime.unary_min).comp
      (hrowJ.prod hqRow)
    have htest := Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hminI hminJ
    simpa [overlapRows] using Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hP'.blockLen) htest
  have hrowsLen := (Turing.MultiTapeTM.ComputableInPolyTime.length_list
    Turing.MultiTapeTM.encUnary).comp hrows
  have hpowBin := (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow).comp hrowsLen
  have hpow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : α × ℕ => 2 ^ (overlapRows (P p.1) (i p.1) p.2).length) inp
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded hpowBin hP'.budget
      (fun p => by
        have hlen : (overlapRows (P p.1) (i p.1) p.2).length ≤ (P p.1).blockLen := by
          unfold overlapRows
          exact (List.length_filter_le _ _).trans (by simp)
        exact (Nat.pow_le_pow_right (by decide) hlen).trans (hP'.le_budget p))
  let triple := Turing.MultiTapeTM.encProd inp Turing.MultiTapeTM.encUnary
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (α × ℕ) × ℕ => z.1.2 + 2 ^
        (overlapRows (P z.1.1) (i z.1.1) z.2).length) triple
      Turing.MultiTapeTM.encUnary := by
    have hstate : Turing.MultiTapeTM.ComputableInPolyTime (fun z : (α × ℕ) × ℕ => z.1.2)
        triple Turing.MultiTapeTM.encUnary :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd input Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary)
    have hctx : Turing.MultiTapeTM.ComputableInPolyTime
        (fun z : (α × ℕ) × ℕ => (z.1.1, z.2)) triple inp := by
      exact
        (hfst.comp
          (Turing.MultiTapeTM.ComputableInPolyTime.fst inp Turing.MultiTapeTM.encUnary)).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.snd inp Turing.MultiTapeTM.encUnary)
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hstate.prod (hpow.comp hctx))
  have hfold : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => (List.range (j a)).foldl
        (fun acc j' => acc + 2 ^ (overlapRows (P a) (i a) j').length) 0)
      input Turing.MultiTapeTM.encUnary := by
    apply Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
      (encA := Turing.MultiTapeTM.encUnary)
      (encL := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
      (encB := Turing.MultiTapeTM.encUnary) (list := fun a => List.range (j a))
      (init := fun _ => 0)
      (step := fun a acc j' => acc + 2 ^ (overlapRows (P a) (i a) j').length)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0)
      ⟨Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hj, hstep, inferInstance,
        inferInstance⟩
      (growth := fun a => B a + 1)
      ⟨(hP.budget.unary_add' (Turing.MultiTapeTM.ComputableInPolyTime.const 1)).polyBounded, ?_⟩
    intro a state value _
    simp only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
    have hlen : (overlapRows (P a) (i a) value).length ≤ (P a).blockLen := by
      unfold overlapRows
      exact (List.length_filter_le _ _).trans (by simp)
    have hpow' : 2 ^ (overlapRows (P a) (i a) value).length ≤ B a :=
      (Nat.pow_le_pow_right (by decide) hlen).trans (hP.le_budget a)
    omega
  exact hfold.of_enc_eq fun a => by
    unfold tableOffset
    rw [List.sum_eq_foldl, List.foldl_map]

/-! ### The decoder core -/

section Core
open Cslib.Crypto.PRG.NisanWigderson

/-- `n` in `w` bits, least significant first. -/
def bitsFixed (w n : ℕ) : List Bool := (List.range w).map n.testBit

/-- Reading back `n < 2 ^ w` from its `w` bits. -/
theorem ofBits_bitsFixed {w n : ℕ} (h : n < 2 ^ w) :
    Turing.MultiTapeTM.ofBits (bitsFixed w n) = n := by
  change ((List.range w).map n.testBit).foldr Nat.bit 0 = n
  exact Nat.foldr_bit_testBit (Nat.size_le.mpr h)

/-- `bitsFixed w n` has `w` bits. -/
theorem length_bitsFixed (w n : ℕ) : (bitsFixed w n).length = w := by
  rw [bitsFixed, List.length_map, List.length_range]

/-- The decoder core: parse the position, the wire and the index from `rest`, tabulate the guess
of the test `evalDetTest pD aux tD · != neg` on all points, list decode, and return the indexed
entry. -/
def nwCoreFn (P : NWParams) (tD : ℕ) (neg : Bool) (pD aux rest : List Bool) : List Bool :=
  let pos := Turing.MultiTapeTM.ofBits (rest.take (Nat.size P.m))
  let rest₁ := rest.drop (Nat.size P.m)
  let wire := rest₁.take (wireLen P pos)
  let idx := Turing.MultiTapeTM.ofBits ((rest₁.drop (wireLen P pos)).take P.idxWidth)
  (decodeList P (wordTable P (wireGuess P (fun y => evalDetTest pD aux tD y != neg) pos
    wire))).getD idx []

/-- Input of the core: `((msgLen, q, blockLen, m, epsInv, t_D, B), (neg, (pD, (aux, rest))))`. -/
abbrev CoreIn : Type :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Bool × List Bool × List Bool × List Bool)

/-- The encoding of the core input: seven unary numbers, a bit and three bit words. -/
abbrev encCoreIn : CoreIn ↪ List Bool :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
                Turing.MultiTapeTM.encUnary))))))
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))

/-- The parameters of a core input. -/
def CoreIn.params (c : CoreIn) : NWParams :=
  ⟨c.1.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2.1, c.1.2.2.2.2.1⟩

/-- The core with the budget guard `2 ^ blockLen ≤ B`. -/
def nwCore (c : CoreIn) : List Bool :=
  if 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2.2.2 then
    nwCoreFn c.params c.1.2.2.2.2.2.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  else []

/-- A parsed position, wire, and successful list-decoding index make the core return `x`. -/
private theorem nwCoreFn_eq_of_decodedIndex {P : NWParams} (hP : P.Valid) {x : List Bool}
    (tD : ℕ) (neg : Bool) (pD aux : List Bool) (t : Trial P.seedLen P.m) (idx : ℕ)
    (hidx : idx < 4 * P.advInv ^ 3)
    (hdecode : List.getD
      (decodeList P (wordTable P (wireGuess P
        (fun y => evalDetTest pD aux tD y != neg) t.pos (trialWire P hP (codeFn P x) t))))
      idx [] = x) :
    nwCoreFn P tD neg pD aux
      (bitsFixed (Nat.size P.m) t.pos ++
        trialWire P hP (codeFn P x) t ++ bitsFixed P.idxWidth idx) = x := by
  let wire := trialWire P hP (codeFn P x) t
  have hposPow : (t.pos : ℕ) < 2 ^ Nat.size P.m := by
    exact Nat.lt_of_lt_of_le t.pos.isLt (Nat.le_of_lt (Nat.lt_size_self P.m))
  have hidxPow : idx < 2 ^ P.idxWidth := by
    rw [NWParams.idxWidth.eq_1]
    exact Nat.lt_trans hidx (Nat.lt_size_self _)
  have hreadPos : Turing.MultiTapeTM.ofBits (bitsFixed (Nat.size P.m) t.pos) = t.pos :=
    ofBits_bitsFixed hposPow
  have hreadIdx : Turing.MultiTapeTM.ofBits (bitsFixed P.idxWidth idx) = idx :=
    ofBits_bitsFixed hidxPow
  have hwireLen : wire.length = wireLen P t.pos := by
    exact length_trialWire P hP (codeFn P x) t
  have hbodyTake :
      (bitsFixed (Nat.size P.m) t.pos ++ wire ++ bitsFixed P.idxWidth idx).take
        (Nat.size P.m) = bitsFixed (Nat.size P.m) t.pos := by
    rw [List.take_append_of_le_length (by simp [length_bitsFixed])]
    simp [length_bitsFixed]
  have hbodyDrop :
      (bitsFixed (Nat.size P.m) t.pos ++ wire ++ bitsFixed P.idxWidth idx).drop
        (Nat.size P.m) = wire ++ bitsFixed P.idxWidth idx := by
    rw [List.drop_append_of_le_length (by simp [length_bitsFixed])]
    simp [length_bitsFixed]
  have hwireTake : (wire ++ bitsFixed P.idxWidth idx).take (wireLen P t.pos) = wire := by
    rw [← hwireLen, List.take_append_length]
  have hwireDrop :
      (wire ++ bitsFixed P.idxWidth idx).drop (wireLen P t.pos) = bitsFixed P.idxWidth idx := by
    rw [← hwireLen, List.drop_append_length]
  have hidxRead : Turing.MultiTapeTM.ofBits
      (((wire ++ bitsFixed P.idxWidth idx).drop (wireLen P t.pos)).take P.idxWidth) = idx := by
    rw [hwireDrop, List.take_of_length_le (by simp [length_bitsFixed])]
    exact hreadIdx
  simp only [nwCoreFn, wire, hbodyTake, hreadPos, hbodyDrop, hwireTake, hidxRead, hdecode]

/-- Agreement above `1/2 + 1/advInv` yields an index for which the decoder core returns `x`.
This is the reconstruction conclusion of Lemma 4.6 in Hirahara's paper. -/
theorem nwCoreFn_spec {P : NWParams} (hP : P.Valid) {x : List Bool} (hx : x.length = P.msgLen)
    (tD : ℕ) (neg : Bool) (pD aux : List Bool) (t : Trial P.seedLen P.m)
    (hagree : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      (trialAgreement (weakDesign P hP) (codeFn P x)
        (fun y => evalDetTest pD aux tD (List.ofFn y) != neg) t : ℝ)) :
    ∃ idx < 4 * P.advInv ^ 3,
      nwCoreFn P tD neg pD aux
        (bitsFixed (Nat.size P.m) t.pos ++ trialWire P hP (codeFn P x) t ++
          bitsFixed P.idxWidth idx) = x := by
  classical
  let test : List Bool → Bool := fun y => evalDetTest pD aux tD y != neg
  let g : List Bool → Bool := wireGuess P test t.pos (trialWire P hP (codeFn P x) t)
  have htrial : trialAgreement (weakDesign P hP) (codeFn P x)
      (fun y => evalDetTest pD aux tD (List.ofFn y) != neg) t =
      (Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).dens := by
    unfold trialAgreement g test
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wireGuess_trialWire]
    exact eq_comm
  have hagree' : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      ((Finset.univ.filter fun u : Fin P.blockLen → Bool =>
        codeFn P x u = g (List.ofFn u)).dens : ℝ) := by
    simpa only [htrial] using hagree
  obtain ⟨idx, hidx, hdecode⟩ :=
    exists_lt_getD_decodeList_eq (P := P) hP hx (g := g) hagree'
  refine ⟨idx, hidx, ?_⟩
  exact nwCoreFn_eq_of_decodedIndex hP tD neg pD aux t idx hidx
    (by simpa [g, test] using hdecode)

end Core

/-- The decoder core is computable in polynomial time. -/
theorem computableInPolyTime_nwCore :
    Turing.MultiTapeTM.ComputableInPolyTime nwCore encCoreIn Turing.MultiTapeTM.encBits := by
  let gate : CoreIn → Bool := fun c => decide (2 ^ c.params.blockLen ≤ c.1.2.2.2.2.2.2)
  let par : CoreIn → NWParams := fun c =>
    { c.params with blockLen := if gate c then c.params.blockLen else 0 }
  let budget : CoreIn → ℕ := fun c => max c.1.2.2.2.2.2.2 1
  let tD : CoreIn → ℕ := fun c => c.1.2.2.2.2.2.1
  let neg : CoreIn → Bool := fun c => c.2.1
  let pD : CoreIn → List Bool := fun c => c.2.2.1
  let aux : CoreIn → List Bool := fun c => c.2.2.2.1
  let rest : CoreIn → List Bool := fun c => c.2.2.2.2
  have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => (c.params).msgLen) encCoreIn Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun c : CoreIn => c.1.1) _ _
    fun_prop
  have hq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => (c.params).q) encCoreIn Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun c : CoreIn => c.1.2.1) _ _
    fun_prop
  have hbl : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => c.params.blockLen) encCoreIn Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun c : CoreIn => c.1.2.2.1) _ _
    fun_prop
  have hm : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => (c.params).m) encCoreIn Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun c : CoreIn => c.1.2.2.2.1) _ _
    fun_prop
  have heps : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => (c.params).epsInv) encCoreIn Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun c : CoreIn => c.1.2.2.2.2.1) _ _
    fun_prop
  have hBraw : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => c.1.2.2.2.2.2.2) encCoreIn Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hB : Turing.MultiTapeTM.ComputableInPolyTime budget encCoreIn
      Turing.MultiTapeTM.encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun c : CoreIn => max c.1.2.2.2.2.2.2 1) _ _
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_max.comp
      (hBraw.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hgate : Turing.MultiTapeTM.ComputableInPolyTime gate encCoreIn
      Turing.MultiTapeTM.encBool := by
    dsimp [gate]
    exact Turing.MultiTapeTM.ComputableInPolyTime.binary_le'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hbl)
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hBraw)
  have hpar : ParamsPolyTime encCoreIn par budget := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hB, ?_⟩
    · simpa [par, CoreIn.params] using hmsg
    · simpa [par, CoreIn.params] using hq
    · simpa [par, gate, CoreIn.params] using
        (Turing.MultiTapeTM.ComputableInPolyTime.ite hgate hbl
          (Turing.MultiTapeTM.ComputableInPolyTime.const 0))
    · simpa [par, CoreIn.params] using hm
    · simpa [par, CoreIn.params] using heps
    · intro c
      by_cases hg : 2 ^ c.params.blockLen ≤ c.1.2.2.2.2.2.2
      · have hgateTrue : gate c = true := by simp [gate, hg]
        simpa [par, budget, hgateTrue, CoreIn.params] using
          (Nat.le_trans hg (Nat.le_max_left _ _))
      · have hgateFalse : gate c = false := by simp [gate, hg]
        simp [par, budget, hgateFalse]
  have htd : Turing.MultiTapeTM.ComputableInPolyTime tD encCoreIn
      Turing.MultiTapeTM.encUnary := by
    dsimp [tD]
    fun_prop
  have hneg : Turing.MultiTapeTM.ComputableInPolyTime neg encCoreIn
      Turing.MultiTapeTM.encBool := by
    dsimp [neg]
    fun_prop
  have hpD : Turing.MultiTapeTM.ComputableInPolyTime pD encCoreIn
      Turing.MultiTapeTM.encBits := by
    dsimp [pD]
    fun_prop
  have haux : Turing.MultiTapeTM.ComputableInPolyTime aux encCoreIn
      Turing.MultiTapeTM.encBits := by
    dsimp [aux]
    fun_prop
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime rest encCoreIn
      Turing.MultiTapeTM.encBits := by
    dsimp [rest]
    fun_prop
  have hsizeM : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => Nat.size ((par c).m)) encCoreIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hpar.m)
  have hposBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => (rest c).take (Nat.size ((par c).m))) encCoreIn
        Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hrest hsizeM
  have hposBin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m))))
      encCoreIn Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hposBits
  have hposCap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => 2 * (par c).m + 1) encCoreIn Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hpar.m).unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hpos : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m))))
      encCoreIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded hposBin hposCap
      (fun c => by
        calc
          Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m))) ≤
              2 ^ ((rest c).take (Nat.size ((par c).m))).length :=
            (Turing.MultiTapeTM.ofBits_lt_two_pow _).le
          _ ≤ 2 ^ Nat.size ((par c).m) := Nat.pow_le_pow_right (by omega) (by simp)
          _ ≤ 2 * (par c).m + 1 := Nat.two_pow_size_le _)
  have hE : Turing.MultiTapeTM.ComputableInPolyTime (fun c => (par c).advInv)
      encCoreIn Turing.MultiTapeTM.encUnary := by
    simpa only [NWParams.advInv.eq_1] using
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hpar.m hpar.epsInv)
  have hE3 : Turing.MultiTapeTM.ComputableInPolyTime (fun c => (par c).advInv ^ 3)
      encCoreIn Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 3).comp hE
  have hidxWidth : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => (par c).idxWidth) encCoreIn Turing.MultiTapeTM.encUnary := by
    convert Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
          (Turing.MultiTapeTM.ComputableInPolyTime.const 4) hE3))) using 1
    funext c
    simp only [Function.comp_apply, NWParams.idxWidth.eq_1]
  have hidxCap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => 8 * (par c).advInv ^ 3 + 1) encCoreIn Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 8) hE3).unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hrest₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => (rest c).drop (Nat.size ((par c).m))) encCoreIn
        Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hrest hsizeM
  have hwireLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => wireLen (par c)
        (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))
      encCoreIn Turing.MultiTapeTM.encUnary := by
    unfold wireLen
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (computableInPolyTime_tableOffset hpar hpos hpos)
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hpar.m hpos)
  have hwire : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => ((rest c).drop (Nat.size ((par c).m))).take
        (wireLen (par c)
          (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m))))))
      encCoreIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hrest₁ hwireLen
  have hrest₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => ((rest c).drop (Nat.size ((par c).m))).drop
        (wireLen (par c)
          (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m))))))
      encCoreIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hrest₁ hwireLen
  have hidxBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => (((rest c).drop (Nat.size ((par c).m))).drop
          (wireLen (par c)
            (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))).take
        ((par c).idxWidth)) encCoreIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hrest₂ hidxWidth
  have hidxBin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => Turing.MultiTapeTM.ofBits
        ((((rest c).drop (Nat.size ((par c).m))).drop
          (wireLen (par c)
            (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))).take
          ((par c).idxWidth))) encCoreIn Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hidxBits
  have hidx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => Turing.MultiTapeTM.ofBits
        ((((rest c).drop (Nat.size ((par c).m))).drop
          (wireLen (par c)
            (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))).take
          ((par c).idxWidth))) encCoreIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded hidxBin hidxCap
      (fun c => by
        calc
          Turing.MultiTapeTM.ofBits
              ((((rest c).drop (Nat.size ((par c).m))).drop
                (wireLen (par c)
                  (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))).take
                ((par c).idxWidth)) ≤
              2 ^ ((((rest c).drop (Nat.size ((par c).m))).drop
                (wireLen (par c)
                  (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))).take
                ((par c).idxWidth)).length :=
            (Turing.MultiTapeTM.ofBits_lt_two_pow _).le
          _ ≤ 2 ^ (par c).idxWidth := Nat.pow_le_pow_right (by omega) (by simp)
          _ ≤ 2 * (4 * (par c).advInv ^ 3) + 1 := by
            simpa only [NWParams.idxWidth.eq_1] using
              Nat.two_pow_size_le (4 * (par c).advInv ^ 3)
          _ = 8 * (par c).advInv ^ 3 + 1 := by ring)
  let posFn : CoreIn → ℕ := fun c =>
    Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))
  let wireFn : CoreIn → List Bool := fun c =>
    ((rest c).drop (Nat.size ((par c).m))).take (wireLen (par c) (posFn c))
  have hcallback : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : CoreIn × List Bool =>
        (z.2, wireGuess (par z.1)
          (fun y => evalDetTest (pD z.1) (aux z.1) (tD z.1) y != neg z.1)
          (posFn z.1) (wireFn z.1) z.2))
      (Turing.MultiTapeTM.encProd encCoreIn Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool) := by
    let fstC := Turing.MultiTapeTM.ComputableInPolyTime.fst encCoreIn Turing.MultiTapeTM.encBits
    let sndC := Turing.MultiTapeTM.ComputableInPolyTime.snd encCoreIn Turing.MultiTapeTM.encBits
    have hp' := hpar.comp fstC
    have hguess := computableInPolyTime_wireGuess hp'
      (hpD.comp fstC) (haux.comp fstC) (htd.comp fstC) (hneg.comp fstC)
      (hpos.comp fstC) (hwire.comp fstC) sndC
    exact sndC.prod hguess
  have hwords : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => allWords (par c).blockLen) encCoreIn
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_allWords hpar.blockLen hpar.budget hpar.le_budget
  have htable : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => wordTable (par c)
        (fun y => wireGuess (par c)
          (fun z => evalDetTest (pD c) (aux c) (tD c) z != neg c)
          (posFn c) (wireFn c) y)) encCoreIn
        (Turing.MultiTapeTM.encList
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool)) := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => ((allWords (par c).blockLen).map fun y =>
        (y, wireGuess (par c)
          (fun z => evalDetTest (pD c) (aux c) (tD c) z != neg c)
          (posFn c) (wireFn c) y)))
      _ _
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hwords hcallback
  have hdecoded := computableInPolyTime_decodeList hpar htable
  have hresult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => (decodeList (par c)
        (wordTable (par c)
          (fun y => wireGuess (par c)
            (fun z => evalDetTest (pD c) (aux c) (tD c) z != neg c)
            (posFn c) (wireFn c) y))).getD
            (Turing.MultiTapeTM.ofBits
              ((((rest c).drop (Nat.size ((par c).m))).drop
                (wireLen (par c)
                  (Turing.MultiTapeTM.ofBits ((rest c).take (Nat.size ((par c).m)))))).take
                ((par c).idxWidth))) [])
      encCoreIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hdecoded hidx []
  have hfn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => nwCoreFn (par c) (tD c) (neg c) (pD c) (aux c) (rest c))
      encCoreIn Turing.MultiTapeTM.encBits := by
    exact hresult
  have hguarded : Turing.MultiTapeTM.ComputableInPolyTime
      (fun c => if gate c then nwCoreFn (par c) (tD c) (neg c) (pD c) (aux c) (rest c) else [])
      encCoreIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.ite hgate hfn
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  have heq : nwCore = fun c =>
      if gate c then nwCoreFn (par c) (tD c) (neg c) (pD c) (aux c) (rest c) else [] := by
    funext c
    by_cases hg : 2 ^ c.params.blockLen ≤ c.1.2.2.2.2.2.2
    · have h : 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2.2.2 := by
        simpa [CoreIn.params] using hg
      have hgateTrue : gate c = true := by simp [gate, CoreIn.params, h]
      simp [nwCore, gate, par, tD, neg, pD, aux, rest, CoreIn.params, h]
    · have h : ¬ 2 ^ c.1.2.2.1 ≤ c.1.2.2.2.2.2.2 := by
        simpa [CoreIn.params] using hg
      have hgateFalse : gate c = false := by simp [gate, CoreIn.params, h]
      simp [nwCore, gate, CoreIn.params, h]
  rw [heq]
  exact hguarded

/-! ### Program layout -/

section Program
open Cslib.Crypto.PRG.NisanWigderson

/-- The program encoding: seven delimited binary numbers and a raw body. -/
abbrev encNWProgram : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
                Turing.MultiTapeTM.encBits))))))

/-- The decoder program: the header `(m, q, blockLen, msgLen, epsInv, t_D, |pD|)` and the body
`neg :: pD ++ position ++ wire ++ index`. -/
def nwProgram (P : NWParams) (tD : ℕ) (neg : Bool) (pD : List Bool) (pos : ℕ)
    (wire : List Bool) (idx : ℕ) : List Bool :=
  encNWProgram (P.m, P.q, P.blockLen, P.msgLen, P.epsInv, tD, pD.length,
    neg :: (pD ++ bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx))

/-- Read one delimited binary number. -/
def readNat (w : List Bool) : ℕ × List Bool :=
  (Turing.MultiTapeTM.ofBits (Cslib.Encoding.undelimit w), Cslib.Encoding.dropDelimited w)

/-- Total decoder of `encNWProgram`. -/
def decodeNWProgram (w : List Bool) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool :=
  let (n₁, w₁) := readNat w
  let (n₂, w₂) := readNat w₁
  let (n₃, w₃) := readNat w₂
  let (n₄, w₄) := readNat w₃
  let (n₅, w₅) := readNat w₄
  let (n₆, w₆) := readNat w₅
  let (n₇, w₇) := readNat w₆
  (n₁, n₂, n₃, n₄, n₅, n₆, n₇, w₇)

/-- The core input of a program and a condition (budget `2 ^ blockLen`). -/
def coreInOf (w aux : List Bool) : CoreIn :=
  let h := decodeNWProgram w
  let body := h.2.2.2.2.2.2.2
  ((h.2.2.2.1, h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2.1, 2 ^ h.2.2.1),
    (body.headD false, (body.drop 1).take h.2.2.2.2.2.2.1, aux,
      (body.drop 1).drop h.2.2.2.2.2.2.1))

/-- The decoder: run the core on the parsed program and the condition. -/
def nwDecoderFn (wa : List Bool × List Bool) : List Bool := nwCore (coreInOf wa.1 wa.2)

/-- Decoding inverts the program encoding. -/
theorem decodeNWProgram_encNWProgram (h : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool) :
    decodeNWProgram (encNWProgram h) = h := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, b⟩ := h
  simp [decodeNWProgram, readNat, encNWProgram, Turing.MultiTapeTM.encProd,
    Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append,
    Turing.MultiTapeTM.ofBits_bits]

/-- On a decoder program, the decoder runs the core on the body. -/
theorem nwDecoderFn_nwProgram (P : NWParams) (tD : ℕ) (neg : Bool) (pD aux : List Bool)
    (pos : ℕ) (wire : List Bool) (idx : ℕ) :
    nwDecoderFn (nwProgram P tD neg pD pos wire idx, aux) =
      nwCoreFn P tD neg pD aux
        (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx) := by
  change nwCore (coreInOf (nwProgram P tD neg pD pos wire idx) aux) = _
  rw [nwProgram, coreInOf, decodeNWProgram_encNWProgram]
  cases P; simp [nwCore, CoreIn.params, nwCoreFn]

/-- The length of a decoder program built from a trial. -/
theorem length_nwProgram_le {P : NWParams} (hP : P.Valid) (tD : ℕ) (neg : Bool) (pD : List Bool)
    (t : Trial P.seedLen P.m) (f : (Fin P.blockLen → Bool) → Bool) (idx : ℕ) :
    (nwProgram P tD neg pD t.pos (trialWire P hP f t) idx).length ≤
      P.bitsPot + pD.length + 2 * Nat.size pD.length +
        6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size P.msgLen +
          Nat.size P.epsInv + Nat.size tD) + 11 := by
  have hwire : (trialWire P hP f t).length ≤ P.bitsPot := by
    rw [length_trialWire, wireLen_eq]
    exact reconstructionBits_weakDesign_le P hP t.pos
  have hidx : P.idxWidth ≤ 3 * Nat.size P.m + 3 * Nat.size P.epsInv + 3 := by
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
  have hlen :
      (nwProgram P tD neg pD t.pos (trialWire P hP f t) idx).length =
        2 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size P.msgLen +
          Nat.size P.epsInv + Nat.size tD + Nat.size pD.length) + 7 +
          (1 + pD.length + Nat.size P.m + (trialWire P hP f t).length + P.idxWidth) := by
    simp [nwProgram, encNWProgram, Cslib.Encoding.length_delimit, length_bitsFixed,
      Nat.size_eq_bits_len]
    ring
  rw [hlen]
  omega

end Program

/-! ### The decoder machine -/

/-- The size `m + q + 2 ^ blockLen + msgLen + epsInv + t_D` of the numbers decoded from `w`. -/
def decodedSize (w : List Bool) : ℕ :=
  let h := decodeNWProgram w
  h.1 + h.2.1 + 2 ^ h.2.2.1 + h.2.2.2.1 + h.2.2.2.2.1 + h.2.2.2.2.2.1

private abbrev exists_computableInO_nwDecoderFn_Parsed :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
    (Bool × (List Bool × (List Bool × List Bool)))

private abbrev exists_computableInO_nwDecoderFn_encParsed :
    exists_computableInO_nwDecoderFn_Parsed ↪ List Bool :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
                Turing.MultiTapeTM.encNat))))))
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))

private def exists_computableInO_nwDecoderFn_parse
    (wa : List Bool × List Bool) : exists_computableInO_nwDecoderFn_Parsed :=
  let h := decodeNWProgram wa.1
  let body := h.2.2.2.2.2.2.2
  ((h.1, (h.2.1, (h.2.2.1, (h.2.2.2.1, (h.2.2.2.2.1,
      (h.2.2.2.2.2.1, h.2.2.2.2.2.2.1)))))),
    (body.headD false,
      ((body.drop 1).take h.2.2.2.2.2.2.1,
        (wa.2, (body.drop 1).drop h.2.2.2.2.2.2.1))))

private def exists_computableInO_nwDecoderFn_parsedSize
    (p : exists_computableInO_nwDecoderFn_Parsed) : ℕ :=
  p.1.1 + p.1.2.1 + 2 ^ p.1.2.2.1 + p.1.2.2.2.1 + p.1.2.2.2.2.1 +
    p.1.2.2.2.2.2.1 + p.2.2.1.length + p.2.2.2.1.length + p.2.2.2.2.length +
    (exists_computableInO_nwDecoderFn_encParsed p).length

private def exists_computableInO_nwDecoderFn_expand
    (p : exists_computableInO_nwDecoderFn_Parsed) : CoreIn :=
  let h := p.1
  ((h.2.2.2.1, (h.2.1, (h.2.2.1, (h.1, (h.2.2.2.2.1,
      (h.2.2.2.2.2.1, 2 ^ h.2.2.1)))))), p.2)

private abbrev exists_computableInO_nwDecoderFn_HeaderInput :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool) × List Bool

private abbrev exists_computableInO_nwDecoderFn_encHeaderInput :
    exists_computableInO_nwDecoderFn_HeaderInput ↪ List Bool :=
  Turing.MultiTapeTM.encProd encNWProgram Turing.MultiTapeTM.encBits

private abbrev exists_computableInO_nwDecoderFn_ParsedNums :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev exists_computableInO_nwDecoderFn_encParsedNums :
    exists_computableInO_nwDecoderFn_ParsedNums ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
              Turing.MultiTapeTM.encNat)))))

private def exists_computableInO_nwDecoderFn_header
    (wa : List Bool × List Bool) : exists_computableInO_nwDecoderFn_HeaderInput :=
  (decodeNWProgram wa.1, wa.2)

private def exists_computableInO_nwDecoderFn_splitBody
    (u : exists_computableInO_nwDecoderFn_HeaderInput) :
      exists_computableInO_nwDecoderFn_Parsed :=
  let h := u.1
  let body := h.2.2.2.2.2.2.2
  ((h.1, (h.2.1, (h.2.2.1, (h.2.2.2.1, (h.2.2.2.2.1,
      (h.2.2.2.2.2.1, h.2.2.2.2.2.2.1)))))),
    (body.headD false,
      ((body.drop 1).take h.2.2.2.2.2.2.1,
        (u.2, (body.drop 1).drop h.2.2.2.2.2.2.1))))

/-- The decoder header is computable in O time, with its resources polynomially bounded by the
decoded size and input lengths. -/
private theorem computableInO_decoderHeader :
    ∃ T S,
      Turing.MultiTapeTM.PolyBounded
        (fun wa => decodedSize wa.1 + wa.1.length + wa.2.length) T ∧
      Turing.MultiTapeTM.PolyBounded
        (fun wa => decodedSize wa.1 + wa.1.length + wa.2.length) S ∧
      Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_nwDecoderFn_header
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        exists_computableInO_nwDecoderFn_encHeaderInput T S := by
  let dropFrame : List Bool → List Bool := fun w => (readNat w).2
  let readField : List Bool → ℕ := fun w => (readNat w).1
  let tail₂ : List Bool → List Bool := fun w => dropFrame (dropFrame w)
  let tail₃ : List Bool → List Bool := fun w => dropFrame (tail₂ w)
  let tail₄ : List Bool → List Bool := fun w => dropFrame (tail₃ w)
  let tail₅ : List Bool → List Bool := fun w => dropFrame (tail₄ w)
  let tail₆ : List Bool → List Bool := fun w => dropFrame (tail₅ w)
  let tail₇ : List Bool → List Bool := fun w => dropFrame (tail₆ w)
  let field₂ : List Bool → ℕ := fun w => readField (dropFrame w)
  let field₃ : List Bool → ℕ := fun w => readField (tail₂ w)
  let field₄ : List Bool → ℕ := fun w => readField (tail₃ w)
  let field₅ : List Bool → ℕ := fun w => readField (tail₄ w)
  let field₆ : List Bool → ℕ := fun w => readField (tail₅ w)
  let field₇ : List Bool → ℕ := fun w => readField (tail₆ w)
  have hBitsToNat : Turing.MultiTapeTM.ComputableInPolyTime Turing.MultiTapeTM.ofBits
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInOWithOutput.bitsToNat.computableInPolyTime
      Turing.MultiTapeTM.PolyBounded.self Turing.MultiTapeTM.PolyBounded.self
  have hRead : Turing.MultiTapeTM.ComputableInPolyTime readNat Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits) := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun w => (Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit w),
        Turing.MultiTapeTM.dropDelimited w)) Turing.MultiTapeTM.encBits _
    exact (hBitsToNat.comp Turing.MultiTapeTM.ComputableInPolyTime.undelimit).prod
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
    fun w => (readField w, (field₂ w, (field₃ w, (field₄ w,
      (field₅ w, (field₆ w, (field₇ w, tail₇ w)))))))
  have hDecoded : Turing.MultiTapeTM.ComputableInPolyTime decoded
      Turing.MultiTapeTM.encBits encNWProgram := by
    exact hField₁.prod (hField₂.prod (hField₃.prod (hField₄.prod
      (hField₅.prod (hField₆.prod (hField₇.prod hTail₇))))))
  have hDecode : Turing.MultiTapeTM.ComputableInPolyTime decodeNWProgram
      Turing.MultiTapeTM.encBits encNWProgram := by
    apply hDecoded.of_enc_eq
    intro w
    simp [decoded, decodeNWProgram, readNat, readField, dropFrame,
      field₂, field₃, field₄, field₅, field₆, field₇,
      tail₂, tail₃, tail₄, tail₅, tail₆, tail₇]
  have hFirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun wa : List Bool × List Bool => wa.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits
  have hSecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun wa : List Bool × List Bool => wa.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits
  have hHeaderPoly : Turing.MultiTapeTM.ComputableInPolyTime
      exists_computableInO_nwDecoderFn_header
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      exists_computableInO_nwDecoderFn_encHeaderInput := by
    apply (hDecode.comp hFirst).prod hSecond |>.of_enc_eq
    intro wa
    rfl
  obtain ⟨T, S, hT₀, hS₀, hHeaderO₀⟩ :=
    Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO hHeaderPoly
  let M : (List Bool × List Bool) → ℕ :=
    fun wa => decodedSize wa.1 + wa.1.length + wa.2.length
  have hInputLength : Turing.MultiTapeTM.PolyBounded M
      (fun wa => (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits wa).length) := by
    apply Turing.MultiTapeTM.PolyBounded.of_forall_le 2 1
    intro wa
    rw [Turing.MultiTapeTM.length_encProd]
    simp only [Turing.MultiTapeTM.encBits_apply]
    dsimp [M]
    simp only [pow_one]
    omega
  refine ⟨T, S, ?_, ?_, hHeaderO₀⟩
  · simpa [M] using hT₀.comp hInputLength
  · simpa [M] using hS₀.comp hInputLength

/-- The decoder body split is computable in O time with polynomially bounded resources. -/
private theorem computableInO_decoderBodySplit :
    ∃ T S,
      Turing.MultiTapeTM.PolyBounded
        (fun u => (exists_computableInO_nwDecoderFn_encHeaderInput u).length) T ∧
      Turing.MultiTapeTM.PolyBounded
        (fun u => (exists_computableInO_nwDecoderFn_encHeaderInput u).length) S ∧
      Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_nwDecoderFn_splitBody
        exists_computableInO_nwDecoderFn_encHeaderInput
        exists_computableInO_nwDecoderFn_encParsed T S := by
  let body : exists_computableInO_nwDecoderFn_HeaderInput → List Bool :=
    fun u => u.1.2.2.2.2.2.2.2
  let bodyTail : exists_computableInO_nwDecoderFn_HeaderInput → List Bool :=
    fun u => (body u).drop 1
  let n₇ : exists_computableInO_nwDecoderFn_HeaderInput → ℕ :=
    fun u => u.1.2.2.2.2.2.2.1
  have hBody : Turing.MultiTapeTM.ComputableInPolyTime body
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encBits := by
    dsimp [body]
    fun_prop
  have hBodyTail : Turing.MultiTapeTM.ComputableInPolyTime bodyTail
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encBits := by
    dsimp [bodyTail]
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hBody
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hBodyTailLength : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u => (bodyTail u).length) exists_computableInO_nwDecoderFn_encHeaderInput
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hBodyTail
  have hn₇ : Turing.MultiTapeTM.ComputableInPolyTime n₇
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encNat := by
    dsimp [n₇]
    fun_prop
  have hCount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u => min (bodyTail u).length (n₇ u))
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hBodyTailLength hn₇
  have hTake : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u => (bodyTail u).take (min (bodyTail u).length (n₇ u)))
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hBodyTail hCount
  have hDrop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u => (bodyTail u).drop (min (bodyTail u).length (n₇ u)))
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hBodyTail hCount
  have hNeg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u => (body u).headD false)
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encBool := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hBody
      (Turing.MultiTapeTM.ComputableInPolyTime.const 0) false).of_enc_eq fun u => by
        cases body u <;> rfl
  have hAux : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u : exists_computableInO_nwDecoderFn_HeaderInput => u.2)
      exists_computableInO_nwDecoderFn_encHeaderInput Turing.MultiTapeTM.encBits := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd encNWProgram Turing.MultiTapeTM.encBits
  have hNums : Turing.MultiTapeTM.ComputableInPolyTime
      (fun u : exists_computableInO_nwDecoderFn_HeaderInput =>
        (u.1.1, (u.1.2.1, (u.1.2.2.1, (u.1.2.2.2.1,
          (u.1.2.2.2.2.1, (u.1.2.2.2.2.2.1, u.1.2.2.2.2.2.2.1)))))))
      exists_computableInO_nwDecoderFn_encHeaderInput
      exists_computableInO_nwDecoderFn_encParsedNums := by
    fun_prop
  have hSplitPoly : Turing.MultiTapeTM.ComputableInPolyTime
      exists_computableInO_nwDecoderFn_splitBody
      exists_computableInO_nwDecoderFn_encHeaderInput
      exists_computableInO_nwDecoderFn_encParsed := by
    apply (hNums.prod (hNeg.prod (hTake.prod (hAux.prod hDrop)))).of_enc_eq
    intro u
    simp [exists_computableInO_nwDecoderFn_splitBody, body, bodyTail, n₇,
      List.take_eq_take_min, List.drop_eq_drop_min, Nat.min_comm]
  exact Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO hSplitPoly

/-- A binary field read from a delimited input has an encoding no longer than that input. -/
private theorem natSize_le_delimitedLength
    (w : List Bool) :
    Nat.size (Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit w)) ≤ w.length := by
  apply Nat.size_le.mpr
  calc
    Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit w) <
        2 ^ (Turing.MultiTapeTM.undelimit w).length :=
      Turing.MultiTapeTM.ofBits_lt_two_pow _
    _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega)
      (Turing.MultiTapeTM.length_undelimit_le w)

/-- The size of parsed fields and their encoding is bounded by the decoded parameters and
lengths. -/
private theorem decoderParsedSizeBound :
    Turing.MultiTapeTM.PolyBounded
      (fun wa => decodedSize wa.1 + wa.1.length + wa.2.length)
      (fun wa => exists_computableInO_nwDecoderFn_parsedSize
        (exists_computableInO_nwDecoderFn_parse wa)) := by
  apply Turing.MultiTapeTM.PolyBounded.of_forall_le 60 1
  intro wa
  let w := wa.1
  let a := wa.2
  let p := exists_computableInO_nwDecoderFn_parse wa
  let body := (decodeNWProgram w).2.2.2.2.2.2.2
  let n₇ := (decodeNWProgram w).2.2.2.2.2.2.1
  let r₁ := Turing.MultiTapeTM.dropDelimited w
  let r₂ := Turing.MultiTapeTM.dropDelimited r₁
  let r₃ := Turing.MultiTapeTM.dropDelimited r₂
  let r₄ := Turing.MultiTapeTM.dropDelimited r₃
  let r₅ := Turing.MultiTapeTM.dropDelimited r₄
  let r₆ := Turing.MultiTapeTM.dropDelimited r₅
  let r₇ := Turing.MultiTapeTM.dropDelimited r₆
  have hr₁ : r₁.length ≤ w.length := by
    exact Turing.MultiTapeTM.length_dropDelimited_le w
  have hr₂ : r₂.length ≤ w.length := by
    exact (Turing.MultiTapeTM.length_dropDelimited_le r₁).trans hr₁
  have hr₃ : r₃.length ≤ w.length := by
    exact (Turing.MultiTapeTM.length_dropDelimited_le r₂).trans hr₂
  have hr₄ : r₄.length ≤ w.length := by
    exact (Turing.MultiTapeTM.length_dropDelimited_le r₃).trans hr₃
  have hr₅ : r₅.length ≤ w.length := by
    exact (Turing.MultiTapeTM.length_dropDelimited_le r₄).trans hr₄
  have hr₆ : r₆.length ≤ w.length := by
    exact (Turing.MultiTapeTM.length_dropDelimited_le r₅).trans hr₅
  have hr₇ : r₇.length ≤ w.length := by
    exact (Turing.MultiTapeTM.length_dropDelimited_le r₆).trans hr₆
  have hBody : body.length ≤ w.length := by
    change r₇.length ≤ w.length
    exact hr₇
  have hp₁ : p.2.2.1.length ≤ w.length := by
    change ((body.drop 1).take n₇).length ≤ w.length
    calc
      ((body.drop 1).take n₇).length ≤ (body.drop 1).length := by
        rw [List.length_take]
        exact Nat.min_le_right _ _
      _ ≤ body.length := by
        simpa only [List.length_drop] using (Nat.sub_le body.length 1)
      _ ≤ w.length := hBody
  have hp₃ : p.2.2.2.2.length ≤ w.length := by
    change ((body.drop 1).drop n₇).length ≤ w.length
    calc
      ((body.drop 1).drop n₇).length ≤ (body.drop 1).length := by
        simpa only [List.length_drop] using (Nat.sub_le (body.drop 1).length n₇)
      _ ≤ body.length := by
        simpa only [List.length_drop] using (Nat.sub_le body.length 1)
      _ ≤ w.length := hBody
  have hsize₁ : Nat.size p.1.1 ≤ w.length := by
    have hread : p.1.1 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit w) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat]
    rw [hread]
    exact natSize_le_delimitedLength w
  have hsize₂ : Nat.size p.1.2.1 ≤ w.length := by
    have hread : p.1.2.1 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit r₁) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat, r₁]
    rw [hread]
    exact (natSize_le_delimitedLength r₁).trans hr₁
  have hsize₃ : Nat.size p.1.2.2.1 ≤ w.length := by
    have hread : p.1.2.2.1 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit r₂) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat, r₁, r₂]
    rw [hread]
    exact (natSize_le_delimitedLength r₂).trans hr₂
  have hsize₄ : Nat.size p.1.2.2.2.1 ≤ w.length := by
    have hread : p.1.2.2.2.1 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit r₃) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat,
        r₁, r₂, r₃]
    rw [hread]
    exact (natSize_le_delimitedLength r₃).trans hr₃
  have hsize₅ : Nat.size p.1.2.2.2.2.1 ≤ w.length := by
    have hread : p.1.2.2.2.2.1 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit r₄) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat,
        r₁, r₂, r₃, r₄]
    rw [hread]
    exact (natSize_le_delimitedLength r₄).trans hr₄
  have hsize₆ : Nat.size p.1.2.2.2.2.2.1 ≤ w.length := by
    have hread : p.1.2.2.2.2.2.1 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit r₅) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat,
        r₁, r₂, r₃, r₄, r₅]
    rw [hread]
    exact (natSize_le_delimitedLength r₅).trans hr₅
  have hsize₇ : Nat.size p.1.2.2.2.2.2.2 ≤ w.length := by
    have hread : p.1.2.2.2.2.2.2 = Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.undelimit r₆) := by
      dsimp [p, exists_computableInO_nwDecoderFn_parse, decodeNWProgram, readNat,
        r₁, r₂, r₃, r₄, r₅, r₆]
    rw [hread]
    exact (natSize_le_delimitedLength r₆).trans hr₆
  have haux : p.2.2.2.1.length = a.length := by
    rfl
  have henc : (exists_computableInO_nwDecoderFn_encParsed p).length ≤
      40 * (w.length + a.length + 1) := by
    simp only [exists_computableInO_nwDecoderFn_encParsed, Turing.MultiTapeTM.length_encProd,
      Turing.MultiTapeTM.length_encNat_eq_size, Turing.MultiTapeTM.encBool_apply,
      Turing.MultiTapeTM.encBits_apply,
      List.length_singleton]
    omega
  have hsum : exists_computableInO_nwDecoderFn_parsedSize p ≤
      decodedSize w + (p.2.2.1.length + p.2.2.2.1.length + p.2.2.2.2.length) +
        (exists_computableInO_nwDecoderFn_encParsed p).length := by
    simp only [exists_computableInO_nwDecoderFn_parsedSize, p,
      exists_computableInO_nwDecoderFn_parse, decodedSize, w]
    omega
  have hsum' := hsum
  rw [haux] at hsum'
  have hbound : exists_computableInO_nwDecoderFn_parsedSize p ≤
      60 * (decodedSize w + w.length + a.length + 1) := by
    calc
      exists_computableInO_nwDecoderFn_parsedSize p ≤
          decodedSize w + (p.2.2.1.length + a.length + p.2.2.2.2.length) +
            (exists_computableInO_nwDecoderFn_encParsed p).length := hsum'
      _ ≤ 60 * (decodedSize w + w.length + a.length + 1) := by omega
  simpa [w, a, p] using hbound

private theorem computableInO_decoderParse :
    ∃ T S,
      Turing.MultiTapeTM.PolyBounded
        (fun wa => decodedSize wa.1 + wa.1.length + wa.2.length) T ∧
      Turing.MultiTapeTM.PolyBounded
        (fun wa => decodedSize wa.1 + wa.1.length + wa.2.length) S ∧
      Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_nwDecoderFn_parse
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        exists_computableInO_nwDecoderFn_encParsed T S ∧
      Turing.MultiTapeTM.PolyBounded
        (fun wa => decodedSize wa.1 + wa.1.length + wa.2.length)
        (fun wa => exists_computableInO_nwDecoderFn_parsedSize
          (exists_computableInO_nwDecoderFn_parse wa)) := by
  let M : (List Bool × List Bool) → ℕ :=
    fun wa => decodedSize wa.1 + wa.1.length + wa.2.length
  obtain ⟨T₁, S₁, hT₁, hS₁, hheader⟩ :=
    computableInO_decoderHeader
  obtain ⟨T₂, S₂, hT₂, hS₂, hsplit⟩ :=
    computableInO_decoderBodySplit
  have hHeaderOutput : Turing.MultiTapeTM.PolyBounded M
      (fun wa => (exists_computableInO_nwDecoderFn_encHeaderInput
        (exists_computableInO_nwDecoderFn_header wa)).length) := by
    obtain ⟨c, hc⟩ := hheader.length_le
    exact (Turing.MultiTapeTM.PolyBounded.const c).mul
      (hS₁.add (Turing.MultiTapeTM.PolyBounded.const 1)) |>.mono hc
  have hT₂ : Turing.MultiTapeTM.PolyBounded M
      (fun wa => T₂ (exists_computableInO_nwDecoderFn_header wa)) :=
    hT₂.comp hHeaderOutput
  have hS₂ : Turing.MultiTapeTM.PolyBounded M
      (fun wa => S₂ (exists_computableInO_nwDecoderFn_header wa)) :=
    hS₂.comp hHeaderOutput
  have hfull := hsplit.comp hheader
  have hT := hT₁.add hT₂
  have hS := hS₁.add hS₂
  have hparse : Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_nwDecoderFn_parse
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      exists_computableInO_nwDecoderFn_encParsed
      (fun wa => T₁ wa + T₂ (exists_computableInO_nwDecoderFn_header wa))
      (fun wa => S₁ wa + S₂ (exists_computableInO_nwDecoderFn_header wa)) := by
    apply hfull.of_enc_eq
    intro wa
    simp [exists_computableInO_nwDecoderFn_parse,
      exists_computableInO_nwDecoderFn_splitBody,
      exists_computableInO_nwDecoderFn_header]
  refine ⟨_, _, ?_, ?_, hparse,
    decoderParsedSizeBound⟩
  · simpa [M] using hT
  · simpa [M] using hS

/-- The parsed parameters can be reordered and expanded into unary core inputs in O time. -/
private theorem computableInO_decoderExpand :
    ∃ T S,
      Turing.MultiTapeTM.PolyBounded exists_computableInO_nwDecoderFn_parsedSize T ∧
      Turing.MultiTapeTM.PolyBounded exists_computableInO_nwDecoderFn_parsedSize S ∧
      Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_nwDecoderFn_expand
        exists_computableInO_nwDecoderFn_encParsed encCoreIn T S := by
  have h0 : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : exists_computableInO_nwDecoderFn_Parsed => p)
      exists_computableInO_nwDecoderFn_encParsed exists_computableInO_nwDecoderFn_encParsed
      (fun p => (exists_computableInO_nwDecoderFn_encParsed p).length)
      (fun p => (exists_computableInO_nwDecoderFn_encParsed p).length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.of_eq (fun _ => rfl)
  have hn1 := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp h0.fst'.fst'
  have hn2 := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp h0.fst'.snd'.fst'
  have hn3 := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp h0.fst'.snd'.snd'.fst'
  have hn4 := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp
    h0.fst'.snd'.snd'.snd'.fst'
  have hn5 := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp
    h0.fst'.snd'.snd'.snd'.snd'.fst'
  have hn6 := (Turing.MultiTapeTM.ComputableInOWithOutput.natToUnary).comp
    h0.fst'.snd'.snd'.snd'.snd'.snd'.fst'
  have hpow := (Turing.MultiTapeTM.ComputableInOWithOutput.unary_two_pow).comp hn3
  have hfull := (hn4.prod (hn2.prod (hn3.prod (hn1.prod (hn5.prod (hn6.prod hpow)))))).prod
    h0.snd'
  refine ⟨_, _, ?_, ?_,
    (hfull : Turing.MultiTapeTM.ComputableInOWithOutput exists_computableInO_nwDecoderFn_expand
      exists_computableInO_nwDecoderFn_encParsed encCoreIn _ _)⟩
  all_goals
    apply Turing.MultiTapeTM.PolyBounded.of_forall_le 40 2
    intro p
    have hn3 : p.1.2.2.1 < 2 ^ p.1.2.2.1 := Nat.lt_two_pow_self
    have hps : p.1.1 + p.1.2.1 + 2 ^ p.1.2.2.1 + p.1.2.2.2.1 + p.1.2.2.2.2.1 +
        p.1.2.2.2.2.2.1 + (exists_computableInO_nwDecoderFn_encParsed p).length ≤
        exists_computableInO_nwDecoderFn_parsedSize p := by
      unfold exists_computableInO_nwDecoderFn_parsedSize
      omega
    generalize exists_computableInO_nwDecoderFn_parsedSize p = ps at hps ⊢
    have hsq : (p.1.2.2.1 + 1) * 2 ^ p.1.2.2.1 ≤ ps * ps :=
      Nat.mul_le_mul (by omega) (by omega)
    clear hfull hpow hn1 hn2 hn4 hn5 hn6 h0
    simp only [Function.comp_apply]
    nlinarith

/-- The decoder runs in time and space polynomial in the decoded size and the input lengths. -/
theorem exists_computableInO_nwDecoderFn :
    ∃ pT₀ : Polynomial ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput nwDecoderFn
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits
        (fun wa => pT₀.eval (decodedSize wa.1 + wa.1.length + wa.2.length))
        (fun wa => pT₀.eval (decodedSize wa.1 + wa.1.length + wa.2.length)) := by
  classical
  let M : (List Bool × List Bool) → ℕ :=
    fun wa => decodedSize wa.1 + wa.1.length + wa.2.length
  obtain ⟨T₁, S₁, hT₁, hS₁, hparse, hparsedSize⟩ :=
    computableInO_decoderParse
  obtain ⟨T₂, S₂, hT₂, hS₂, hexpand⟩ :=
    computableInO_decoderExpand
  obtain ⟨T₃, S₃, hT₃, hS₃, hcore⟩ :=
    Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO computableInPolyTime_nwCore
  have hT₁' : Turing.MultiTapeTM.PolyBounded M T₁ := by
    simpa [M] using hT₁
  have hS₁' : Turing.MultiTapeTM.PolyBounded M S₁ := by
    simpa [M] using hS₁
  have hT₂' : Turing.MultiTapeTM.PolyBounded M
      (fun wa => T₂ (exists_computableInO_nwDecoderFn_parse wa)) := by
    simpa [M] using hT₂.comp hparsedSize
  have hS₂' : Turing.MultiTapeTM.PolyBounded M
      (fun wa => S₂ (exists_computableInO_nwDecoderFn_parse wa)) := by
    simpa [M] using hS₂.comp hparsedSize
  have hExpandLength : Turing.MultiTapeTM.PolyBounded
      exists_computableInO_nwDecoderFn_parsedSize
      (fun p => (encCoreIn (exists_computableInO_nwDecoderFn_expand p)).length) := by
    obtain ⟨c, hc⟩ := hexpand.length_le
    exact (Turing.MultiTapeTM.PolyBounded.const c).mul
      (hS₂.add (Turing.MultiTapeTM.PolyBounded.const 1)) |>.mono hc
  have hCoreInputSize : Turing.MultiTapeTM.PolyBounded M
      (fun wa => (encCoreIn (exists_computableInO_nwDecoderFn_expand
        (exists_computableInO_nwDecoderFn_parse wa))).length) := by
    simpa [M] using hExpandLength.comp hparsedSize
  have hT₃' : Turing.MultiTapeTM.PolyBounded M
      (fun wa => T₃ (exists_computableInO_nwDecoderFn_expand
        (exists_computableInO_nwDecoderFn_parse wa))) := hT₃.comp hCoreInputSize
  have hS₃' : Turing.MultiTapeTM.PolyBounded M
      (fun wa => S₃ (exists_computableInO_nwDecoderFn_expand
        (exists_computableInO_nwDecoderFn_parse wa))) := hS₃.comp hCoreInputSize
  have hpre := hexpand.comp hparse
  have hfull := hcore.comp hpre
  have hT := hT₁'.add hT₂' |>.add hT₃'
  have hS := hS₁'.add hS₂' |>.add hS₃'
  obtain ⟨cT, dT, hcT⟩ := hT.exists_le
  obtain ⟨cS, dS, hcS⟩ := hS.exists_le
  let pT₀ : Polynomial ℕ :=
    Polynomial.C (cT + cS + 1) * (Polynomial.X + Polynomial.C 1) ^ (dT + dS)
  have hpEval (n : ℕ) : pT₀.eval n = (cT + cS + 1) * (n + 1) ^ (dT + dS) := by
    simp [pT₀, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X]
  have hTle : ∀ wa, (T₁ wa + T₂ (exists_computableInO_nwDecoderFn_parse wa) +
      T₃ (exists_computableInO_nwDecoderFn_expand
        (exists_computableInO_nwDecoderFn_parse wa))) ≤ pT₀.eval (M wa) := by
    intro wa
    have h₁ := hcT wa
    rw [hpEval]
    have hpow₁ : (M wa + 1) ^ dT ≤ (M wa + 1) ^ (dT + dS) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    calc
      _ ≤ cT * (M wa + 1) ^ dT := by simpa [hT] using h₁
      _ ≤ (cT + cS + 1) * (M wa + 1) ^ (dT + dS) := by
        exact Nat.mul_le_mul (by omega) hpow₁
  have hSle : ∀ wa, (S₁ wa + S₂ (exists_computableInO_nwDecoderFn_parse wa) +
      S₃ (exists_computableInO_nwDecoderFn_expand
        (exists_computableInO_nwDecoderFn_parse wa))) ≤ pT₀.eval (M wa) := by
    intro wa
    have h₂ := hcS wa
    rw [hpEval]
    have hpow₂ : (M wa + 1) ^ dS ≤ (M wa + 1) ^ (dT + dS) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    calc
      _ ≤ cS * (M wa + 1) ^ dS := by simpa [hS] using h₂
      _ ≤ (cT + cS + 1) * (M wa + 1) ^ (dT + dS) := by
        exact Nat.mul_le_mul (by omega) hpow₂
  refine ⟨pT₀, ?_⟩
  have hmono := hfull.mono_le hTle hSle
  apply hmono.of_enc_eq
  intro wa
  simp [nwDecoderFn, exists_computableInO_nwDecoderFn_parse,
    exists_computableInO_nwDecoderFn_expand, coreInOf]

/-! ### Short programs and complexity bounds -/

/-- Evaluation of a polynomial with natural coefficients is monotone. -/
theorem eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- A short decoder program from a distinguisher: if the test
`y ↦ evalDetTest pD aux t_D y != neg` has advantage `≥ 1/epsInv` on the generator, some program
`w` of length `≤ bitsPot + |pD| + 2 size |pD| + 6 Σ size + c` makes the decoder output `x`, with
decoded size and length polynomial in `m + q + 2^blockLen + |x| + |pD| + t_D`. -/
theorem exists_nwProgram_of_advantage :
    ∃ (c : ℕ) (pB : Polynomial ℕ),
      ∀ (P : NWParams) (hP : P.Valid) (x aux : List Bool) (_hx : x.length = P.msgLen)
        (t_D : ℕ) (pD : List Bool) (neg : Bool)
        (_hadv : (1 : ℝ) / P.epsInv ≤
          ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
              (fun y => PMF.pure (evalDetTest pD aux t_D (List.ofFn y) != neg)) true).toReal -
            (Cslib.Crypto.PRG.Generator.idealExperiment
              (fun y : Fin P.m → Bool => PMF.pure (evalDetTest pD aux t_D (List.ofFn y) != neg))
              true).toReal),
        ∃ w : List Bool, nwDecoderFn (w, aux) = x ∧
          w.length ≤ P.bitsPot + pD.length + 2 * Nat.size pD.length +
            6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
              Nat.size P.epsInv + Nat.size t_D) + c ∧
          decodedSize w + w.length ≤
            pB.eval (P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + t_D) := by
  refine ⟨11, 20 * (Polynomial.X + 1) ^ 2, ?_⟩
  intro P hP x aux hx t_D pD neg hadv
  let test : (Fin P.m → Bool) → Bool := fun y =>
    evalDetTest pD aux t_D (List.ofFn y) != neg
  have hm : 0 < P.m := by
    rcases (NWParams.Valid.eq_1 P).mp hP with ⟨hm, _, _, _⟩
    exact hm
  have he : 0 < P.epsInv := by
    rcases (NWParams.Valid.eq_1 P).mp hP with ⟨_, _, he, _⟩
    exact he
  have hadv' : (1 : ℝ) / P.epsInv ≤
      ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
          (fun y => PMF.pure (test y)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment
          (fun y : Fin P.m → Bool => PMF.pure (test y)) true).toReal := by
    simpa [test] using hadv
  obtain ⟨t, ht⟩ :=
    Cslib.Crypto.PRG.NisanWigderson.exists_half_add_div_le_trialAgreement
      (weakDesign P hP) (codeFn P x) test hm (ε := (1 : ℝ) / P.epsInv) hadv'
  have hfrac : ((1 : ℝ) / P.epsInv) / P.m = 1 / (P.advInv : ℝ) := by
    have hmR : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have heR : (P.epsInv : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    rw [NWParams.advInv.eq_1]
    change (1 / (P.epsInv : ℝ)) / (P.m : ℝ) =
      1 / ((P.m * P.epsInv : ℕ) : ℝ)
    push_cast
    field_simp [hmR, heR]
  have hagree : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      (Cslib.Crypto.PRG.NisanWigderson.trialAgreement (weakDesign P hP) (codeFn P x)
        (fun y => evalDetTest pD aux t_D (List.ofFn y) != neg) t : ℝ) := by
    rw [hfrac.symm]
    exact ht
  obtain ⟨idx, hidx, hcore⟩ :=
    nwCoreFn_spec hP hx t_D neg pD aux t hagree
  let w := nwProgram P t_D neg pD t.pos
    (trialWire P hP (codeFn P x) t) idx
  have hdecode : decodeNWProgram w =
      (P.m, P.q, P.blockLen, P.msgLen, P.epsInv, t_D, pD.length,
        neg :: (pD ++ bitsFixed (Nat.size P.m) t.pos ++
          trialWire P hP (codeFn P x) t ++ bitsFixed P.idxWidth idx)) := by
    change decodeNWProgram (encNWProgram
      (P.m, P.q, P.blockLen, P.msgLen, P.epsInv, t_D, pD.length,
        neg :: (pD ++ bitsFixed (Nat.size P.m) t.pos ++
          trialWire P hP (codeFn P x) t ++ bitsFixed P.idxWidth idx))) = _
    exact decodeNWProgram_encNWProgram _
  have hsize : decodedSize w =
      P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv + t_D := by
    simp only [decodedSize, hdecode]
  have hlen0 : w.length ≤ P.bitsPot + pD.length + 2 * Nat.size pD.length +
      6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size P.msgLen +
        Nat.size P.epsInv + Nat.size t_D) + 11 := by
    simpa [w, hx] using
      (length_nwProgram_le hP t_D neg pD t (codeFn P x) idx)
  refine ⟨w, ?_, ?_, ?_⟩
  · dsimp [w]
    rw [nwDecoderFn_nwProgram]
    exact hcore
  · simpa [w, hx] using hlen0
  · let N := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + t_D
    let S := Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size P.msgLen +
      Nat.size P.epsInv + Nat.size t_D
    rcases NWParams.Valid.bounds hP with
      ⟨_, _, _, _, _, _, _, hePowField, hPowField, hblockPow, _, hbits⟩
    have hePow : P.epsInv ≤ 2 ^ P.blockLen := by
      exact hePowField.trans hPowField
    have hsizeNat (n : ℕ) : Nat.size n ≤ n :=
      Nat.size_le.2 Nat.lt_two_pow_self
    have hSraw : S ≤ P.m + P.q + P.blockLen + P.msgLen + P.epsInv + t_D := by
      have hmS := hsizeNat P.m
      have hqS := hsizeNat P.q
      have hblS := hsizeNat P.blockLen
      have hmsgS := hsizeNat P.msgLen
      have heS := hsizeNat P.epsInv
      have htS := hsizeNat t_D
      dsimp [S]
      omega
    have hS : S ≤ 2 * N := by
      calc
        S ≤ P.m + P.q + P.blockLen + P.msgLen + P.epsInv + t_D := hSraw
        _ ≤ P.m + P.q + 2 * (2 ^ P.blockLen) + P.msgLen + t_D := by
          have hblLe : P.blockLen ≤ 2 ^ P.blockLen := Nat.le_of_lt hblockPow
          omega
        _ ≤ 2 * N := by
          dsimp [N]
          rw [← hx]
          omega
    have hdecoded : decodedSize w ≤ 2 * N := by
      rw [hsize]
      calc
        P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv + t_D ≤
            P.m + P.q + 2 * (2 ^ P.blockLen) + P.msgLen + t_D := by omega
        _ ≤ 2 * N := by
          dsimp [N]
          rw [← hx]
          omega
    have hmN : P.m ≤ N := by dsimp [N]; omega
    have hpowN : 2 ^ P.blockLen ≤ N := by dsimp [N]; omega
    have hpN : pD.length ≤ N := by dsimp [N]; omega
    have hprod : P.m * 2 ^ P.blockLen ≤ N * N :=
      Nat.mul_le_mul hmN hpowN
    have hbitsN : P.bitsPot ≤ N * N := hbits.trans hprod
    have hsizep : Nat.size pD.length ≤ pD.length := hsizeNat pD.length
    have hpPart : pD.length + 2 * Nat.size pD.length ≤ 3 * N := by omega
    have hSPart : 6 * S ≤ 12 * N := by nlinarith [hS]
    have hlength : w.length ≤ N * N + 15 * N + 11 := by
      omega
    have hsum : decodedSize w + w.length ≤ N * N + 17 * N + 11 := by omega
    have hpoly : ∀ n : ℕ, n * n + 17 * n + 11 ≤ 20 * (n + 1) ^ 2 := by
      intro n
      nlinarith only [Nat.zero_le n, Nat.zero_le (n * n)]
    simpa [N] using hsum.trans (hpoly N)

/-- Conditional `K^t` from a distinguisher of the generator on the codeword of `x`. -/
theorem exists_condTimeBoundedAt_le_of_dens :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (hP : P.Valid) (x aux : List Bool)
        (_hx : x.length = P.msgLen) (t_D : ℕ) (pD : List Bool)
        (_hadv : (1 : ℝ) / P.epsInv ≤
          ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
              (fun y => PMF.pure (evalDetTest pD aux t_D (List.ofFn y))) true).toReal -
            (Cslib.Crypto.PRG.Generator.idealExperiment
              (fun y : Fin P.m → Bool => PMF.pure (evalDetTest pD aux t_D (List.ofFn y)))
              true).toReal),
        Cslib.Kolmogorov.condTimeBoundedAt
          (pT.eval (P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + aux.length + t_D))
          x aux ≤
          ((P.bitsPot + pD.length + 2 * Nat.size pD.length +
            6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
              Nat.size P.epsInv + Nat.size t_D) + c : ℕ) : ℕ∞) := by
  obtain ⟨pT₀, hdecoder⟩ := exists_computableInO_nwDecoderFn
  obtain ⟨c₁, hclock⟩ :=
    Cslib.Kolmogorov.exists_condTimeBoundedAt_le_of_computableInO hdecoder
  obtain ⟨c₀, pB, hprogram⟩ := exists_nwProgram_of_advantage
  refine ⟨Polynomial.C c₁ * (pT₀.comp (pB + Polynomial.X) + 1), c₀ + c₁,
    fun P hP x aux hx t_D pD hadv => ?_⟩
  have hadv' : (1 : ℝ) / P.epsInv ≤
      ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
          (fun y => PMF.pure (evalDetTest pD aux t_D (List.ofFn y) != false)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment
          (fun y : Fin P.m → Bool => PMF.pure (evalDetTest pD aux t_D (List.ofFn y) != false))
          true).toReal := by
    simpa only [Bool.bne_false] using hadv
  obtain ⟨w, hwdec, hwlen, hwsize⟩ := hprogram P hP x aux hx t_D pD false hadv'
  let n₀ := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + t_D
  let n := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + aux.length + t_D
  have hn : n₀ ≤ n := by
    dsimp [n₀, n]
    omega
  have haux : aux.length ≤ n := by
    dsimp [n]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hsize : decodedSize w + w.length + aux.length ≤
      (pB + Polynomial.X).eval n := by
    rw [Polynomial.eval_add, Polynomial.eval_X]
    exact (Nat.add_le_add_right hwsize aux.length).trans
      (Nat.add_le_add (eval_mono_nat pB hn) haux)
  have hstep : c₁ * (pT₀.eval (decodedSize w + w.length + aux.length) + 1) ≤
      (Polynomial.C c₁ * (pT₀.comp (pB + Polynomial.X) + 1)).eval n := by
    calc
      _ ≤ c₁ * (pT₀.eval ((pB + Polynomial.X).eval n) + 1) :=
        Nat.mul_le_mul_left c₁ (Nat.add_le_add_right (eval_mono_nat pT₀ hsize) 1)
      _ = (Polynomial.C c₁ * (pT₀.comp (pB + Polynomial.X) + 1)).eval n := by
        simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp]
  calc
    Cslib.Kolmogorov.condTimeBoundedAt
        ((Polynomial.C c₁ * (pT₀.comp (pB + Polynomial.X) + 1)).eval n) x aux ≤
        Cslib.Kolmogorov.condTimeBoundedAt
          (c₁ * (pT₀.eval (decodedSize w + w.length + aux.length) + 1)) x aux :=
      Cslib.Kolmogorov.condTimeBoundedAt_anti hstep
    _ = Cslib.Kolmogorov.condTimeBoundedAt
          (c₁ * (pT₀.eval (decodedSize w + w.length + aux.length) + 1))
          (nwDecoderFn (w, aux)) aux := by rw [hwdec]
    _ ≤ (w.length + c₁ : ℕ∞) := hclock w aux
    _ ≤ ((P.bitsPot + pD.length + 2 * Nat.size pD.length +
          6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
            Nat.size P.epsInv + Nat.size t_D) + (c₀ + c₁) : ℕ) : ℕ∞) := by
      exact_mod_cast (show w.length + c₁ ≤
        P.bitsPot + pD.length + 2 * Nat.size pD.length +
          6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
            Nat.size P.epsInv + Nat.size t_D) + (c₀ + c₁) by omega)

/-- Conditional `K^t` from a test that accepts at least a `1/epsInv` fraction of all `m`-bit
strings and no output of the generator. -/
theorem exists_condTimeBoundedAt_le_of_avoid :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (hP : P.Valid) (x aux : List Bool)
        (_hx : x.length = P.msgLen) (t_D : ℕ) (pD : List Bool)
        (_hdens : (1 : ℝ) / P.epsInv ≤
          ((Finset.univ.filter fun y : Fin P.m → Bool =>
            evalDetTest pD aux t_D (List.ofFn y) = true).dens : ℝ))
        (_havoid : ∀ z : Fin P.seedLen → Bool, evalDetTest pD aux t_D
          (List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x) z)) =
            false),
        Cslib.Kolmogorov.condTimeBoundedAt
          (pT.eval (P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + aux.length + t_D))
          x aux ≤
          ((P.bitsPot + pD.length + 2 * Nat.size pD.length +
            6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
              Nat.size P.epsInv + Nat.size t_D) + c : ℕ) : ℕ∞) := by
  obtain ⟨pT₀, hO⟩ := exists_computableInO_nwDecoderFn
  obtain ⟨c₁, htime⟩ :=
    Cslib.Kolmogorov.exists_condTimeBoundedAt_le_of_computableInO hO
  obtain ⟨c₀, pB, hshort⟩ := exists_nwProgram_of_advantage
  let pT : Polynomial ℕ := Polynomial.C c₁ * (pT₀.comp (pB + Polynomial.X) + 1)
  let c : ℕ := c₀ + c₁
  refine ⟨pT, c, ?_⟩
  intro P hP x aux hx t_D pD hdens havoid
  have hm : 0 < P.m := by
    rcases (NWParams.Valid.eq_1 P).mp hP with ⟨hm, _, _, _⟩
    exact hm
  have hblock : 2 ≤ P.blockLen := by
    rcases (NWParams.Valid.eq_1 P).mp hP with ⟨_, hb, _, _⟩
    exact hb
  let _ : Nonempty (Fin P.m) := ⟨⟨0, hm⟩⟩
  have hseed : 0 < P.seedLen := by
    rw [NWParams.seedLen.eq_1]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le (by decide) hblock)
  let _ : Nonempty (Fin P.seedLen) := ⟨⟨0, hseed⟩⟩
  have hdens' : (1 : ℝ) / P.epsInv ≤
      (Finset.dens {y : Fin P.m → Bool |
        evalDetTest pD aux t_D (List.ofFn y) = true} : ℝ) := by
    simpa using hdens
  have hadvEq := Cslib.Crypto.PRG.Generator.toReal_realExperiment_sub_toReal_idealExperiment_not
    (Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x))
    (test := fun y : Fin P.m → Bool => evalDetTest pD aux t_D (List.ofFn y)) havoid
  have hAdv : (1 : ℝ) / P.epsInv ≤
      ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
          (fun y => PMF.pure (evalDetTest pD aux t_D (List.ofFn y) != true)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment
          (fun y : Fin P.m → Bool => PMF.pure
            (evalDetTest pD aux t_D (List.ofFn y) != true)) true).toReal := by
    rw [show
      ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
          (fun y => PMF.pure (evalDetTest pD aux t_D (List.ofFn y) != true)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment
          (fun y : Fin P.m → Bool => PMF.pure
            (evalDetTest pD aux t_D (List.ofFn y) != true)) true).toReal =
        (Finset.dens {y : Fin P.m → Bool |
          evalDetTest pD aux t_D (List.ofFn y) = true} : ℝ) by simpa using hadvEq]
    exact hdens'
  obtain ⟨w, hw, hwlen, hwsize⟩ := hshort P hP x aux hx t_D pD true hAdv
  let A := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length
  let N := A + aux.length + t_D
  let M := A + t_D
  have hwsize' : decodedSize w + w.length ≤ pB.eval M := hwsize
  have hauxN : aux.length ≤ N := by
    change aux.length ≤ A + aux.length + t_D
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hMleN : M ≤ N := by
    change A + t_D ≤ A + aux.length + t_D
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  have hsum : decodedSize w + w.length + aux.length ≤ pB.eval N + N := by
    calc
      decodedSize w + w.length + aux.length ≤ pB.eval M + aux.length :=
        Nat.add_le_add_right hwsize' _
      _ ≤ pB.eval N + N := Nat.add_le_add (eval_mono_nat pB hMleN) hauxN
  have harg : decodedSize w + w.length + aux.length ≤ (pB + Polynomial.X).eval N := by
    rw [Polynomial.eval_add, Polynomial.eval_X]
    exact hsum
  have hclock : c₁ * (pT₀.eval (decodedSize w + w.length + aux.length) + 1) ≤ pT.eval N := by
    calc
      c₁ * (pT₀.eval (decodedSize w + w.length + aux.length) + 1) ≤
          c₁ * (pT₀.eval ((pB + Polynomial.X).eval N) + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (eval_mono_nat pT₀ harg) 1)
      _ = pT.eval N := by
        simp [pT, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_comp]
  have hrun := (Cslib.Kolmogorov.condTimeBoundedAt_anti hclock).trans (htime w aux)
  rw [hw] at hrun
  have hlenBound : w.length + c₁ ≤
      P.bitsPot + pD.length + 2 * Nat.size pD.length +
        6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
          Nat.size P.epsInv + Nat.size t_D) + c₀ + c₁ := by
    omega
  exact hrun.trans (Nat.cast_le.mpr (by simpa [c, Nat.add_assoc] using hlenBound))

/-- A short input to a polynomial-time decoder gives a time-bounded description of its output. -/
private theorem timeBoundedAt_le_of_decoder
    {F : List Bool → List Bool} {sz : List Bool → ℕ}
    (pT₀ pB : Polynomial ℕ)
    (hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
      (fun w => pT₀.eval (sz w + w.length))
      (fun w => pT₀.eval (sz w + w.length))) :
    ∃ (pT : Polynomial ℕ) (c : ℕ), ∀ (n s : ℕ) (x : List Bool),
      (∃ w, F w = x ∧ w.length ≤ s ∧ sz w + w.length ≤ pB.eval n) →
        Cslib.Kolmogorov.timeBoundedAt (pT.eval n) x ≤ ((s + c : ℕ) : ℕ∞) := by
  obtain ⟨c, htime⟩ :=
    Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInO hF
  refine ⟨Polynomial.C c * (pT₀.comp pB + 1), c, ?_⟩
  intro n s x hw
  obtain ⟨w, hFx, hlen, hsize⟩ := hw
  have hpoly := eval_mono_nat pT₀ hsize
  have hclock : c * (pT₀.eval (sz w + w.length) + 1) ≤
      (Polynomial.C c * (pT₀.comp pB + 1)).eval n := by
    calc
      c * (pT₀.eval (sz w + w.length) + 1) ≤
          c * (pT₀.eval (pB.eval n) + 1) :=
            Nat.mul_le_mul_left c (Nat.add_le_add_right hpoly 1)
      _ = (Polynomial.C c * (pT₀.comp pB + 1)).eval n := by simp
  calc
    Cslib.Kolmogorov.timeBoundedAt
        ((Polynomial.C c * (pT₀.comp pB + 1)).eval n) x ≤
        Cslib.Kolmogorov.timeBoundedAt
          (c * (pT₀.eval (sz w + w.length) + 1)) x :=
      Cslib.Kolmogorov.timeBoundedAt_anti hclock
    _ = Cslib.Kolmogorov.timeBoundedAt
        (c * (pT₀.eval (sz w + w.length) + 1)) (F w) := by rw [← hFx]
    _ ≤ ((w.length + c : ℕ) : ℕ∞) := htime w
    _ ≤ ((s + c : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.add_le_add_right hlen c

/-- Unconditional `K^t` from a distinguisher run on the empty condition. -/
theorem exists_timeBoundedAt_le_of_dens :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (hP : P.Valid) (x : List Bool)
        (_hx : x.length = P.msgLen) (t_D : ℕ) (pD : List Bool)
        (_hadv : (1 : ℝ) / P.epsInv ≤
          ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
              (fun y => PMF.pure (evalDetTest pD [] t_D (List.ofFn y))) true).toReal -
            (Cslib.Crypto.PRG.Generator.idealExperiment
              (fun y : Fin P.m → Bool => PMF.pure (evalDetTest pD [] t_D (List.ofFn y)))
              true).toReal),
        Cslib.Kolmogorov.timeBoundedAt
          (pT.eval (P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + t_D)) x ≤
          ((P.bitsPot + pD.length + 2 * Nat.size pD.length +
            6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
              Nat.size P.epsInv + Nat.size t_D) + c : ℕ) : ℕ∞) := by
  obtain ⟨pT₀, hDecoder⟩ := exists_computableInO_nwDecoderFn
  obtain ⟨c₀, pB, hShort⟩ := exists_nwProgram_of_advantage
  let F : List Bool → List Bool := fun w => nwDecoderFn (w, [])
  let pT₁ : Polynomial ℕ := pT₀ + Polynomial.C 2 * Polynomial.X
  have hPair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun w : List Bool => (w, [])) Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (fun w => w.length + w.length) (fun w => w.length + w.length) :=
    Turing.MultiTapeTM.ComputableInOWithOutput.prod Turing.MultiTapeTM.ComputableInOWithOutput.id'
      (Turing.MultiTapeTM.ComputableInOWithOutput.const [])
  have hComp : Turing.MultiTapeTM.ComputableInOWithOutput F
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
      (fun w => w.length + w.length +
        pT₀.eval (decodedSize w + w.length))
      (fun w => w.length + w.length +
        pT₀.eval (decodedSize w + w.length)) := by
    simpa [F, Function.comp_def] using hDecoder.comp hPair
  have hF : Turing.MultiTapeTM.ComputableInOWithOutput F
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
      (fun w => pT₁.eval (decodedSize w + w.length))
      (fun w => pT₁.eval (decodedSize w + w.length)) := by
    apply hComp.mono_le
    · intro w
      simp [pT₁]
      nlinarith [Nat.le_add_left (decodedSize w) w.length]
    · intro w
      simp [pT₁]
      nlinarith [Nat.le_add_left (decodedSize w) w.length]
  obtain ⟨pT, c₁, hTransfer⟩ :=
    timeBoundedAt_le_of_decoder pT₁ pB hF
  refine ⟨pT, c₀ + c₁, ?_⟩
  intro P hP x hx t_D pD hadv
  let N := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + t_D
  let L := P.bitsPot + pD.length + 2 * Nat.size pD.length +
    6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
      Nat.size P.epsInv + Nat.size t_D)
  let S := L + c₀
  have hadv' : (1 : ℝ) / P.epsInv ≤
      ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
          (fun y => PMF.pure (evalDetTest pD [] t_D (List.ofFn y) != false)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment
          (fun y : Fin P.m → Bool => PMF.pure
            (evalDetTest pD [] t_D (List.ofFn y) != false)) true).toReal := by
    simpa only [Bool.bne_false] using hadv
  obtain ⟨w, hwdec, hwlen, hwsize⟩ := hShort P hP x [] hx t_D pD false hadv'
  have hbound := hTransfer N S x ⟨w, by simpa [F] using hwdec, hwlen, by simpa [N] using hwsize⟩
  simpa [N, S, L, Nat.add_assoc] using hbound

/-- Probabilistic conditional `pK^t` from a distinguisher (the decoder ignores the coins). -/
theorem exists_condProbTimeBoundedAt_le_of_dens :
    ∃ (pT : Polynomial ℕ) (c : ℕ),
      ∀ (P : NWParams) (hP : P.Valid) (x aux : List Bool)
        (_hx : x.length = P.msgLen) (t_D : ℕ) (pD : List Bool)
        (_hadv : (1 : ℝ) / P.epsInv ≤
          ((Cslib.Crypto.PRG.NisanWigderson.generator (weakDesign P hP) (codeFn P x)).realExperiment
              (fun y => PMF.pure (evalDetTest pD aux t_D (List.ofFn y))) true).toReal -
            (Cslib.Crypto.PRG.Generator.idealExperiment
              (fun y : Fin P.m → Bool => PMF.pure (evalDetTest pD aux t_D (List.ofFn y)))
              true).toReal),
        Cslib.Kolmogorov.condProbTimeBoundedAt
          (pT.eval (P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + aux.length + t_D))
          x aux ≤
          ((P.bitsPot + pD.length + 2 * Nat.size pD.length +
            6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
              Nat.size P.epsInv + Nat.size t_D) + c : ℕ) : ℕ∞) := by
  classical
  obtain ⟨pDec, hDec⟩ := exists_computableInO_nwDecoderFn
  obtain ⟨cNW, pB, hNW⟩ := exists_nwProgram_of_advantage
  let G : List Bool × (List Bool × List Bool) → List Bool :=
    fun z => nwDecoderFn (z.1, z.2.1)
  let T : List Bool × (List Bool × List Bool) → ℕ := fun z =>
    z.1.length + (z.1.length + z.2.1.length) +
      pDec.eval (decodedSize z.1 + z.1.length + z.2.1.length)
  have hProj : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun z : List Bool × (List Bool × List Bool) => (z.1, z.2.1))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (fun z => z.1.length + (z.1.length + z.2.1.length))
      (fun z => z.1.length + (z.1.length + z.2.1.length)) := by
    simpa only [Turing.MultiTapeTM.encBits_apply] using
      (Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).prod
        (Turing.MultiTapeTM.ComputableInOWithOutput.sndAfterTwoFrames Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits)
  have hMachine : Turing.MultiTapeTM.ComputableInOWithOutput G
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits T T := by
    simpa only [Function.comp_def, G, T] using hDec.comp hProj
  obtain ⟨cLift, hLift⟩ :=
    Cslib.Kolmogorov.exists_condTimeBoundedAt_withCoins_le_of_computableInO hMachine
  let pWide : Polynomial ℕ :=
    2 * pB + Polynomial.X + pDec.comp (pB + Polynomial.X) + 1
  let pT : Polynomial ℕ := Polynomial.C cLift * pWide
  have hpWide (n : ℕ) : pWide.eval n =
      2 * pB.eval n + n + pDec.eval ((pB + Polynomial.X).eval n) + 1 := by
    simp [pWide, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_comp]
  have hpT (n : ℕ) : pT.eval n = cLift * pWide.eval n := by
    simp [pT, Polynomial.eval_mul]
  refine ⟨pT, cNW + cLift, ?_⟩
  intro P hP x aux hx t_D pD hadv
  let nBase := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + t_D
  let n := P.m + P.q + 2 ^ P.blockLen + x.length + pD.length + aux.length + t_D
  let base := P.bitsPot + pD.length + 2 * Nat.size pD.length +
      6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen + Nat.size x.length +
        Nat.size P.epsInv + Nat.size t_D)
  have hnBase : nBase ≤ n := by
    dsimp [nBase, n]
    omega
  have hAux : aux.length ≤ n := by
    dsimp [n]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  obtain ⟨w, hwDec, hwLen, hwSize⟩ := hNW P hP x aux hx t_D pD false (by
    simpa using hadv)
  have hwSizeN : decodedSize w + w.length ≤ pB.eval n := by
    exact (hwSize.trans (eval_mono_nat pB hnBase))
  have hwLenN : w.length ≤ pB.eval n := by
    exact (Nat.le_add_left _ _).trans hwSizeN
  have hInputBound : decodedSize w + w.length + aux.length ≤
      (pB + Polynomial.X).eval n := by
    rw [Polynomial.eval_add, Polynomial.eval_X]
    omega
  have hWideBound (r : List Bool) : T (w, (aux, r)) + 1 ≤ pWide.eval n := by
    rw [hpWide]
    dsimp [T]
    have hEval := eval_mono_nat pDec hInputBound
    omega
  have hClock (r : List Bool) : cLift * (T (w, (aux, r)) + 1) ≤ pT.eval n := by
    rw [hpT]
    exact Nat.mul_le_mul_left cLift (hWideBound r)
  have hKNat : w.length + cLift ≤ base + (cNW + cLift) := by
    dsimp [base]
    omega
  have hK : ((w.length + cLift : ℕ) : ℕ∞) ≤
      ((base + (cNW + cLift) : ℕ) : ℕ∞) := Nat.cast_le.mpr hKNat
  have hGood : ∀ r : Fin (pT.eval n) → Bool,
      Cslib.Kolmogorov.condTimeBoundedAt (pT.eval n) x
        (Cslib.Kolmogorov.withCoins aux (List.ofFn r)) ≤
          ((base + (cNW + cLift) : ℕ) : ℕ∞) := by
    intro r
    have h := hLift w aux (List.ofFn r) (pT.eval n) (hClock (List.ofFn r))
    change Cslib.Kolmogorov.condTimeBoundedAt (pT.eval n)
      (nwDecoderFn (w, aux)) (Cslib.Kolmogorov.withCoins aux (List.ofFn r)) ≤
        ((w.length + cLift : ℕ) : ℕ∞) at h
    rw [hwDec] at h
    exact h.trans hK
  have hMem : ((base + (cNW + cLift) : ℕ) : ℕ∞) ∈
      {k : ℕ∞ | 2 * 2 ^ (pT.eval n) ≤
        3 * (Finset.univ.filter fun r : Fin (pT.eval n) → Bool =>
          Cslib.Kolmogorov.condTimeBoundedAt (pT.eval n) x
            (Cslib.Kolmogorov.withCoins aux (List.ofFn r)) ≤ k).card} := by
    simp only [Set.mem_ofPred_eq]
    have hFilter : (Finset.univ.filter fun r : Fin (pT.eval n) → Bool =>
        Cslib.Kolmogorov.condTimeBoundedAt (pT.eval n) x
          (Cslib.Kolmogorov.withCoins aux (List.ofFn r)) ≤
            ((base + (cNW + cLift) : ℕ) : ℕ∞)) = Finset.univ := by
      apply Finset.filter_eq_self.mpr
      intro r hr
      exact hGood r
    rw [hFilter]
    have hCard : (Finset.univ : Finset (Fin (pT.eval n) → Bool)).card =
        2 ^ (pT.eval n) := by
      simp
    rw [hCard]
    omega
  change Cslib.Kolmogorov.coinQuantile (pT.eval n) 2 3
    (fun r => Cslib.Kolmogorov.condTimeBoundedAt (pT.eval n) x
      (Cslib.Kolmogorov.withCoins aux r)) ≤
        ((base + (cNW + cLift) : ℕ) : ℕ∞)
  unfold Cslib.Kolmogorov.coinQuantile
  exact sInf_le hMem

end Cslib.Kolmogorov.NW
