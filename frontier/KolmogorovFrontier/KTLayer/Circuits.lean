/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Advice
public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import KolmogorovFrontier.Shared.RAMeasures
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import KolmogorovFrontier.KTLayer.Basic
import KolmogorovFrontier.KTLayer.Simulator
import KolmogorovFrontier.KTLayer.Relations
import KolmogorovFrontier.Shared.IoPromise

/-!
# `KT` of truth tables versus circuit size

For a Boolean function `f` on `L` bits with truth table `x` (of length `2^L`), the circuit size of
`f` over the complete Boolean basis is at most a polynomial in `KT(x) + L`, and `KT(x)` is at most
a polynomial in the circuit size plus `L`. The first direction hard-wires a good random-access
program and its clock into a polynomial-size circuit family for the polynomial-time per-bit
simulation; the second feeds a circuit certificate as advice to a polynomial-time per-bit decider
and applies the lift from per-bit deciders. The additive `L` is necessary: `KT(x) ≥ L` for truth
tables.

## Main definitions

* `Cslib.Kolmogorov.ttEntry`: the truth-table entry decided by a program.
* `Cslib.Kolmogorov.circuitBit`, `Cslib.Kolmogorov.circuitAdvice`: the per-bit decider of a circuit
  certificate and its advice word.

## Main results

* `Cslib.Kolmogorov.exists_complexity_le_KT`: circuit size `≤ c (KT + L + 1)^e`.
* `Cslib.Kolmogorov.exists_KT_le_complexity`: `KT ≤ c (size + L + 1)^e`.

## References

* E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*, SICOMP 35(6):1467–1493, 2006.
-/

@[expose] public section

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-- The truth-table entry at the index given by the bits `v` according to program `p` with clock
`t`: whether `p` answers within `t` steps that position `ofBits v` holds `true`. -/
noncomputable def ttEntry (z : List Bool × (ℕ × List Bool)) : Bool :=
  decide (raAccept ∅ [] z.1 (Turing.MultiTapeTM.ofBits z.2.2) (some true) z.2.1 = some true)

/-- `ttEntry` is polynomial-time computable, with the clock in unary. -/
theorem computableInPolyTime_ttEntry :
    ComputableInPolyTime ttEntry (encProd encBits (encProd encUnary encBits)) encBool := by
  let encIn := encProd encBits (encProd encUnary encBits)
  have hprogram : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => z.1) encIn encBits :=
    ComputableInPolyTime.fst _ _
  have htail : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => z.2)
      encIn (encProd encUnary encBits) :=
    ComputableInPolyTime.snd _ _
  have hclock : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => z.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp htail
  have hword : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => z.2.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp htail
  have hindex : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => ofBits z.2.2) encIn encNat := by
    have hbits : ComputableInPolyTime ofBits encBits encNat :=
      ComputableInOWithOutput.bitsToNat.computableInPolyTime PolyBounded.self PolyBounded.self
    exact hbits.comp hword
  have hindexQuery : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => (ofBits z.2.2, some true))
      encIn (encProd encNat (encSilentOption encBool)) :=
    hindex.prod (ComputableInPolyTime.const (some true))
  have hrunInput : ComputableInPolyTime
      (fun z : List Bool × (ℕ × List Bool) => ([], (z.1, ((ofBits z.2.2, some true), z.2.1))))
      encIn (encProd encBits (encProd encBits
        (encProd (encProd encNat (encSilentOption encBool)) encUnary))) := by
    exact (ComputableInPolyTime.const ([] : List Bool)).prod
      (hprogram.prod (hindexQuery.prod hclock))
  have hrun := computableInPolyTime_raAccept.comp hrunInput
  change ComputableInPolyTime
    (fun z : List Bool × (ℕ × List Bool) =>
      decide (raAccept ∅ [] z.1 (ofBits z.2.2) (some true) z.2.1 = some true))
    encIn encBool
  exact hrun.decide_eq' (ComputableInPolyTime.const (some true))

/-- The circuit size of a Boolean function on `L` bits is at most `c (KT(x) + L + 1)^e`, where
`x` is its truth table. -/
theorem exists_complexity_le_KT :
    ∃ c e : ℕ, ∀ (L : ℕ) (f : Cslib.BooleanFunction L),
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (Cslib.Circuits.single f) ≤
        c * (KTNat (List.ofFn (Cslib.MCSP.truthTable L f)) + L + 1) ^ e := by
  classical
  obtain ⟨T, S, hT, -, htm⟩ := computableInPolyTime_ttEntry.exists_bounds
  obtain ⟨M, C, hM, hSlice⟩ :=
    Cslib.Circuits.Boolean.exists_complexity_slice_le_of_computableInTime htm
  obtain ⟨D, C', hTbound⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hT
  refine ⟨C * (3 + 2 ^ D + C') ^ 2 + 2, 2 * max D 1, ?_⟩
  intro L f
  let x := List.ofFn (Cslib.MCSP.truthTable L f)
  let K := KTNat x
  have hKT : KTWith ∅ [] x ≤ (K : ℕ∞) := by
    change KT x ≤ (KTNat x : ℕ∞)
    exact le_of_eq (natCast_KTNat x).symm
  obtain ⟨p, t, hgood, hpt⟩ :=
    (KTWith_le_natCast_iff (A := ∅) (y := []) (x := x) (k := K)).mp hKT
  let P := Cslib.Encoding.delimit p ++ Cslib.Encoding.delimit (List.replicate t true)
  have hencode (u : List Bool) :
      encProd encBits (encProd encUnary encBits) (p, (t, u)) = P ++ u := by
    simp [P, encProd_apply, encUnary_apply, List.append_assoc]
  have hlenx : x.length = 2 ^ L := by simp [x]
  have hentry (v : Cslib.BitString L) : ttEntry (p, (t, List.ofFn v)) = f v := by
    let i := Cslib.BitString.equivFin L v
    have hidxlt : i.val < x.length := by simp [x]
    have hlookup : x[i.val]? = some (f v) := by
      rw [List.getElem?_eq_getElem hidxlt]
      simp [x, i, Cslib.MCSP.truthTable_apply]
    have hgoodj := hgood i.val (Nat.le_of_lt hidxlt) (some true)
    have hacc :
        raAccept ∅ [] p (Turing.MultiTapeTM.ofBits (List.ofFn v)) (some true) t =
          some (f v) := by
      rw [Turing.MultiTapeTM.ofBits_ofFn]
      simpa [hlookup] using hgoodj
    simp [ttEntry, hacc]
  have hcorrect (r : Cslib.BitString L) :
      f r = true ↔ P ++ List.ofFn r ∈ M := by
    rw [← hentry r, ← hencode (List.ofFn r)]
    exact hM (p, (t, List.ofFn r))
  have hhardwire :
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single f) ≤
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (M.slice (P.length + L))) + 2 :=
    Cslib.Circuits.Boolean.complexity_le_of_append_take M P (le_refl L) (f := f) fun r => by
      rw [hcorrect r, List.take_of_length_le (by simp)]
  have hplen : P.length = 2 * p.length + 2 * t + 2 := by
    simp [P, length_delimit, List.length_append, List.length_replicate]
    omega
  let n := P.length + L
  let q := K + L + 1
  let E := max D 1
  have hn : n ≤ 2 * q := by
    dsimp [n, q]
    rw [hplen]
    omega
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hE : 1 ≤ E := le_max_right D 1
  have hDE : D ≤ E := le_max_left D 1
  have hqE : q ≤ q ^ E := by
    calc
      q = q ^ 1 := (Nat.pow_one q).symm
      _ ≤ q ^ E := Nat.pow_le_pow_right hq hE
  have hqD : q ^ D ≤ q ^ E := Nat.pow_le_pow_right hq hDE
  have hqEpos : 1 ≤ q ^ E := Nat.one_le_pow _ _ (by omega)
  have hC' : C' ≤ C' * q ^ E := by
    calc
      C' = C' * 1 := by simp
      _ ≤ C' * q ^ E := Nat.mul_le_mul_left C' hqEpos
  have hnqE : n ≤ 2 * q ^ E := by
    calc
      n ≤ 2 * q := hn
      _ ≤ 2 * q ^ E := Nat.mul_le_mul_left 2 hqE
  have hargPow : n ^ D ≤ (2 * q) ^ D := Nat.pow_le_pow_left hn D
  have hTn : T n ≤ 2 ^ D * q ^ E + C' * q ^ E := by
    calc
      T n ≤ n ^ D + C' := hTbound n
      _ ≤ (2 * q) ^ D + C' := Nat.add_le_add_right hargPow C'
      _ = 2 ^ D * q ^ D + C' := by rw [Nat.mul_pow]
      _ ≤ 2 ^ D * q ^ E + C' * q ^ E :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hqD) hC'
  have harg : n + T n + 1 ≤ (3 + 2 ^ D + C') * q ^ E := by
    calc
      n + T n + 1 ≤ 2 * q ^ E + (2 ^ D * q ^ E + C' * q ^ E) + q ^ E := by omega
      _ = (3 + 2 ^ D + C') * q ^ E := by ring
  have hpow : (n + T n + 1) ^ 2 ≤ (3 + 2 ^ D + C') ^ 2 * q ^ (2 * E) := by
    calc
      (n + T n + 1) ^ 2 ≤ ((3 + 2 ^ D + C') * q ^ E) ^ 2 :=
        Nat.pow_le_pow_left harg 2
      _ = (3 + 2 ^ D + C') ^ 2 * q ^ (2 * E) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 2]
  have hR : 1 ≤ q ^ (2 * E) := Nat.one_le_pow _ _ (by omega)
  have htwo : 2 ≤ 2 * q ^ (2 * E) := by
    calc
      2 = 2 * 1 := by omega
      _ ≤ 2 * q ^ (2 * E) := Nat.mul_le_mul_left 2 hR
  have hbound :
      C * (n + T n + 1) ^ 2 + 2 ≤
        (C * (3 + 2 ^ D + C') ^ 2 + 2) * q ^ (2 * E) := by
    calc
      C * (n + T n + 1) ^ 2 + 2 ≤
          C * ((3 + 2 ^ D + C') ^ 2 * q ^ (2 * E)) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C hpow) 2
      _ = (C * (3 + 2 ^ D + C') ^ 2) * q ^ (2 * E) + 2 := by rw [Nat.mul_assoc]
      _ ≤ (C * (3 + 2 ^ D + C') ^ 2) * q ^ (2 * E) + 2 * q ^ (2 * E) :=
        Nat.add_le_add_left htwo _
      _ = (C * (3 + 2 ^ D + C') ^ 2 + 2) * q ^ (2 * E) := by rw [Nat.add_mul]
  have hcomplexity :
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single f) ≤ C * (n + T n + 1) ^ 2 + 2 := by
    exact hhardwire.trans (Nat.add_le_add_right (hSlice n) 2)
  calc
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single f) ≤ C * (n + T n + 1) ^ 2 + 2 := hcomplexity
    _ ≤ (C * (3 + 2 ^ D + C') ^ 2 + 2) * q ^ (2 * E) := hbound

/-- Decode an advice word as `(L, s, certificate)`, with `L` and `s` in unary. -/
def circuitDec : List Bool → ℕ × (ℕ × List Bool) :=
  (Turing.MultiTapeTM.Decoder.pair Turing.MultiTapeTM.Decoder.unary
    (Turing.MultiTapeTM.Decoder.pair Turing.MultiTapeTM.Decoder.unary
      Turing.MultiTapeTM.Decoder.bits)).decode

/-- The per-bit decider of a circuit certificate: for an index `j < 2^L` it compares the candidate
with the value of the certified circuit on the `L` low bits of `j`; the index `2^L` holds the end
marker; larger indices are rejected. -/
def circuitBit (z : (ℕ × Option Bool) × List Bool) : Bool :=
  let L := (circuitDec z.2).1
  let s := (circuitDec z.2).2.1
  let w := (circuitDec z.2).2.2
  if Nat.size z.1.1 ≤ L then
    decide (z.1.2 = some (Cslib.Circuits.Boolean.evalAdvice s 0 w
      ((z.1.1.bits ++ List.replicate L false).take L)))
  else if z.1.1 = 2 ^ L then decide (z.1.2 = none) else false

/-- `circuitBit` is polynomial-time computable. -/
theorem computableInPolyTime_circuitBit : ComputableInPolyTime circuitBit encRAInput encBool := by
  have hdecode : ComputableInPolyTime (fun z : (ℕ × Option Bool) × List Bool =>
      circuitDec z.2) encRAInput (encProd encUnary (encProd encUnary encBits)) := by
    change ComputableInPolyTime
      ((Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.bits)).decode ∘
        fun z : (ℕ × Option Bool) × List Bool => z.2) encRAInput _
    exact
      ((Decoder.pair Decoder.unary
        (Decoder.pair Decoder.unary Decoder.bits)).computableInPolyTime).comp
      (ComputableInPolyTime.snd _ _)
  have hL := hdecode.fst'
  have hs := hdecode.snd'.fst'
  have hw := hdecode.snd'.snd'
  have hindex : ComputableInPolyTime (fun z : (ℕ × Option Bool) × List Bool => z.1.1)
      encRAInput encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hindexBits : ComputableInPolyTime
      (fun z : (ℕ × Option Bool) × List Bool => z.1.1.bits) encRAInput encBits := by
    have hbits : ComputableInPolyTime Nat.bits encNat encBits := by
      apply ComputableInPolyTime.of_eq
      intro n
      simp [encNat_apply]
    exact hbits.comp hindex
  have hsize : ComputableInPolyTime (fun z : (ℕ × Option Bool) × List Bool => Nat.size z.1.1)
      encRAInput encUnary := by
    have hlen := (ComputableInPolyTime.length_bits).comp hindexBits
    convert hlen using 1
    funext z
    simp [Nat.size_eq_bits_len]
  have hbound := ComputableInPolyTime.unary_le' hsize hL
  have hpad := ComputableInPolyTime.bitsAppend hindexBits
    ((ComputableInPolyTime.bitsReplicate false).comp hL)
  have hinput := ComputableInPolyTime.bitsTakeWithInput hpad hL
  have heval := Cslib.Circuits.Boolean.computableInPolyTime_evalAdvice hs
    (ComputableInPolyTime.const 0) hw hinput
  have hcandidate : ComputableInPolyTime
      (fun z : (ℕ × Option Bool) × List Bool => z.1.2) encRAInput
      (encSilentOption encBool) := by
    exact (ComputableInPolyTime.snd encNat (encSilentOption encBool)).comp
      (ComputableInPolyTime.fst _ _)
  have hvalue := ComputableInPolyTime.decide_eq' hcandidate
    ((ComputableInPolyTime.optionSome encBool).comp heval)
  have hpow := (ComputableInPolyTime.binary_two_pow).comp hL
  have hend := ComputableInPolyTime.decide_eq' hindex hpow
  have hmarker := ComputableInPolyTime.decide_eq' hcandidate
    (ComputableInPolyTime.const none)
  have hother := hend.ite' hmarker (ComputableInPolyTime.const false)
  convert hbound.ite' hvalue hother using 1
  funext z
  by_cases hsize : Nat.size z.1.1 ≤
      ((Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.bits)).decode z.2).1
  · simp [circuitBit, circuitDec, hsize]
  · by_cases hindex : z.1.1 =
        2 ^ ((Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.bits)).decode z.2).1
    · simp [circuitBit, circuitDec, hindex]
    · simp [circuitBit, circuitDec, hsize, hindex]

/-- The advice word of a circuit `C` on `L` inputs with size bound `s`. -/
def circuitAdvice (L s : ℕ)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature L 1) : List Bool :=
  encProd encUnary (encProd encUnary encBits)
    (L, (s, Cslib.Circuits.Boolean.certificate L s C.code.1 (C.outputs 0).toNat))

/-- With the advice of a circuit computing `f`, `circuitBit` answers every per-bit query on the
truth table of `f` correctly. -/
theorem circuitBit_spec {L s : ℕ} (f : Cslib.BooleanFunction L)
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature L 1)
    (hC : C.Computes Cslib.Circuits.Boolean.interpretation (Cslib.Circuits.single f))
    (hs : C.size ≤ s) {j : ℕ} (hj : j ≤ 2 ^ L) (b : Option Bool) :
    circuitBit ((j, b), circuitAdvice L s C) =
      decide ((List.ofFn (Cslib.MCSP.truthTable L f))[j]? = b) := by
  have hdec : circuitDec (circuitAdvice L s C) =
      (L, (s, Cslib.Circuits.Boolean.certificate L s C.code.1 (C.outputs 0).toNat)) := by
    unfold circuitDec circuitAdvice
    exact (Turing.MultiTapeTM.Decoder.pair Turing.MultiTapeTM.Decoder.unary
      (Turing.MultiTapeTM.Decoder.pair Turing.MultiTapeTM.Decoder.unary
        Turing.MultiTapeTM.Decoder.bits)).decode_enc _
  rw [circuitBit, hdec]
  by_cases hlt : j < 2 ^ L
  · have hsize : Nat.size j ≤ L := (Nat.size_le).2 hlt
    simp only [ite_eq_left hsize]
    let x : Cslib.BitString L := Cslib.BitString.ofList L j.bits
    have hjbits : j.bits.length ≤ L := by simpa [Nat.size_eq_bits_len] using hsize
    have hidx : Cslib.BitString.equivFin L x = ⟨j, hlt⟩ := by
      apply Fin.ext
      calc
        (Cslib.BitString.equivFin L x).val = Turing.MultiTapeTM.ofBits (List.ofFn x) :=
          (Turing.MultiTapeTM.ofBits_ofFn x).symm
        _ = Turing.MultiTapeTM.ofBits j.bits :=
          Turing.MultiTapeTM.ofBits_ofFn_ofList j.bits L hjbits
        _ = j := Turing.MultiTapeTM.ofBits_bits j
    have hx : x = (Cslib.BitString.equivFin L).symm ⟨j, hlt⟩ := by
      apply (Cslib.BitString.equivFin L).injective
      simpa using hidx
    have hv : List.ofFn x = (j.bits ++ List.replicate L false).take L :=
      Cslib.BitString.ofFn_ofList_eq_take L j.bits
    have hlen : ((j.bits ++ List.replicate L false).take L).length = L := by
      simp [List.length_take, List.length_append, List.length_replicate]
    have hread : Cslib.Circuits.Boolean.readCertificate L s
        (Cslib.Circuits.Boolean.certificate L s C.code.1 (C.outputs 0).toNat) =
        (C.code.1, (C.outputs 0).toNat) := by
      simpa using Cslib.Circuits.Boolean.readCertificate_certificate_code_append C hs []
    have heval : Cslib.Circuits.Boolean.evalAdvice s 0
        (Cslib.Circuits.Boolean.certificate L s C.code.1 (C.outputs 0).toNat)
        ((j.bits ++ List.replicate L false).take L) =
        C.eval Cslib.Circuits.Boolean.interpretation x 0 := by
      unfold Cslib.Circuits.Boolean.evalAdvice
      rw [hlen]
      simp only [Nat.mul_zero, List.drop_zero]
      rw [hread, ← hv, ← Cslib.Circuits.Circuit.eval_eq_evalOutput]
    have hCpoint : C.eval Cslib.Circuits.Boolean.interpretation x 0 = f x :=
      (Cslib.Circuits.Circuit.computes_single_iff.mp hC) x
    have hlookup : (List.ofFn (Cslib.MCSP.truthTable L f))[j]? = some (f x) := by
      rw [List.getElem?_eq_getElem (by simp [hlt])]
      simp [Cslib.MCSP.truthTable_apply, hx]
    rw [heval, hCpoint, hlookup]
    simp [eq_comm]
  · have heq : j = 2 ^ L := by omega
    have hsize : ¬ Nat.size j ≤ L := by
      rw [heq, Nat.size_pow]
      omega
    simp only [ite_eq_right hsize, ite_eq_left heq]
    rw [heq]
    simp [eq_comm]

/-- `KT` of the truth table of a Boolean function on `L` bits is at most
`c (size + L + 1)^e`, where `size` is its circuit size. -/
theorem exists_KT_le_complexity :
    ∃ c e : ℕ, ∀ (L : ℕ) (f : Cslib.BooleanFunction L),
      KT (List.ofFn (Cslib.MCSP.truthTable L f)) ≤
        ((c * (Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single f) + L + 1) ^ e : ℕ) : ℕ∞) := by
  obtain ⟨c₀, d₀, hLift⟩ := exists_KT_le_of_computableInPolyTime
    computableInPolyTime_circuitBit
  let c := 5 + c₀ * 7 ^ d₀
  let e := 2 * d₀ + 2
  refine ⟨c, e, ?_⟩
  intro L f
  let s := Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
    (Cslib.Circuits.single f)
  obtain ⟨C, hC, hCs⟩ := Cslib.Circuits.exists_computes_size_eq_complexity
    (I := Cslib.Circuits.Boolean.interpretation) (f := Cslib.Circuits.single f)
  let w := circuitAdvice L s C
  let x := List.ofFn (Cslib.MCSP.truthTable L f)
  let m := s + L + 1
  let q := w.length + Nat.size x.length + 1
  have hCsize : C.size ≤ s := by simpa [s] using hCs.le
  have hwlen : w.length = 2 * L + 2 * s + 2 + Cslib.Circuits.Boolean.certLength L s := by
    simp [w, circuitAdvice, encProd_apply, encUnary_apply, length_delimit,
      Cslib.Circuits.Boolean.length_certificate_code C hCsize]
    ring
  have hxlen : x.length = 2 ^ L := by simp [x]
  have hxsize : Nat.size x.length = L + 1 := by
    rw [hxlen, Nat.size_pow]
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmSq : m ≤ m ^ 2 := by
    calc
      m = m * 1 := by omega
      _ ≤ m * m := Nat.mul_le_mul_left m hm
      _ = m ^ 2 := by rw [pow_two]
  have hlinear : 2 * L + 2 * s + 2 ≤ 2 * m ^ 2 := by
    calc
      2 * L + 2 * s + 2 = 2 * m := by dsimp [m]; omega
      _ ≤ 2 * m ^ 2 := Nat.mul_le_mul_left 2 hmSq
  have hcert := Cslib.Circuits.Boolean.certLength_le_three_mul_sq L s
  have hwbound : w.length ≤ 5 * m ^ 2 := by
    rw [hwlen]
    have hcert' : Cslib.Circuits.Boolean.certLength L s ≤ 3 * m ^ 2 := by
      have hsum : L + s + 1 = m := by dsimp [m]; omega
      rw [← hsum]
      exact hcert
    omega
  have hqbound : q ≤ 7 * m ^ 2 := by
    dsimp [q]
    rw [hxsize]
    have hlinear' : L + 2 ≤ 2 * m ^ 2 := by
      calc
        L + 2 ≤ 2 * m := by dsimp [m]; omega
        _ ≤ 2 * m ^ 2 := Nat.mul_le_mul_left 2 hmSq
    omega
  have hcorrect : ∀ j ≤ x.length, ∀ b : Option Bool,
      circuitBit ((j, b), w) = decide (x[j]? = b) := by
    intro j hj b
    simpa [x, w] using
      (circuitBit_spec f C hC hCsize (j := j) (by simpa [hxlen] using hj) b)
  have hKT := hLift w x hcorrect
  have hqpow : q ^ d₀ ≤ 7 ^ d₀ * m ^ (2 * d₀) := by
    calc
      q ^ d₀ ≤ (7 * m ^ 2) ^ d₀ := Nat.pow_le_pow_left hqbound d₀
      _ = 7 ^ d₀ * m ^ (2 * d₀) := by rw [Nat.mul_pow, ← pow_mul]
  have hpowD : m ^ (2 * d₀) ≤ m ^ e :=
    Nat.pow_le_pow_right hm (by dsimp [e]; omega)
  have hpowTwo : m ^ 2 ≤ m ^ e :=
    Nat.pow_le_pow_right hm (by dsimp [e]; omega)
  have hmain : w.length + c₀ * q ^ d₀ ≤ c * m ^ e := by
    calc
      w.length + c₀ * q ^ d₀ ≤ 5 * m ^ 2 + c₀ * (7 ^ d₀ * m ^ (2 * d₀)) :=
        Nat.add_le_add hwbound (Nat.mul_le_mul_left c₀ hqpow)
      _ ≤ 5 * m ^ e + c₀ * (7 ^ d₀ * m ^ e) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 hpowTwo)
          (Nat.mul_le_mul_left c₀ (Nat.mul_le_mul_left (7 ^ d₀) hpowD))
      _ = c * m ^ e := by simp [c]; ring
  calc
    KT (List.ofFn (Cslib.MCSP.truthTable L f)) = KT x := by rfl
    _ ≤ ((w.length + c₀ * q ^ d₀ : ℕ) : ℕ∞) := hKT
    _ ≤ ((c * (Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single f) + L + 1) ^ e : ℕ) : ℕ∞) := by
      exact_mod_cast (by simpa [m, s, c, e] using hmain)

end Cslib.Kolmogorov
