/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Selector.DecodedSoundness
public import KolmogorovFrontier.RandomStringsOracle.Selector.FirstDifference
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq


/-!
# The two-key selector from its parts

The selector for two keys verifies both keys, searches the first variable at which the two
decoded polynomials differ, evaluates both keys there and at the requested label, and decides by
the rule of the first difference (Hirahara, *Identifying an honest `EXP^NP` oracle among many*,
CCC 2015, Section 4.1). All parts run on separate blocks of one word of coins, each at the error
exponent `s + 2`; the decision is a fixed function of their results. Every part that may err
errs with probability at most `2 ^ (-(s + 2))`, and at most three of them matter.

## Main definitions

* `Cslib.Complexity.MIP.labelPoint`, `Cslib.Complexity.MIP.preferredKey`,
  `Cslib.Complexity.MIP.pairDecision`.
* `Cslib.Complexity.MIP.pairCoins`, `Cslib.Complexity.MIP.pairRun`.

## Main results

* `Cslib.Complexity.MIP.pairDecision_eq`: the decision rule.
* `Cslib.Complexity.MIP.exists_program_pairRun`: the procedure is one polynomial-time oracle
  program.
* `Cslib.Complexity.MIP.card_pairRun_ne_le`: its error is at most `2 ^ (-s)` if one key is
  honest.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString MvPolynomial Probability Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Encoding (encNat encList encSum)
open scoped ENNReal

variable {q : Polynomial ℕ} {P : Packing q}

/-- The coordinates `0` and `1` of the Boolean point of the variable with the label `lab`. -/
def labelPoint (L lab : ℕ) : List ℕ :=
  List.ofFn fun j : Fin L => if lab.testBit j then 1 else 0

/-- The key preferred by the selector, `false` for the first key and `true` for the second, from
the verdicts `a₀`, `a₁` on the keys, the outcome `d` of the first-difference search and the values
`w₀`, `w₁` of the keys at the variable found. If only one key is accepted, it is preferred; if
both are, a refusing key loses, equal polynomials prefer the first key, and at a first difference
the key with the value `1` is preferred, then the key with the value `0`. -/
def preferredKey (a₀ a₁ : Bool) (d : Bool ⊕ Option ℕ) (w₀ w₁ : Option ℕ) : Bool :=
  if a₀ && a₁ then
    match d with
    | .inl b => !b
    | .inr none => false
    | .inr (some _) =>
      if w₀ = some 1 then false else if w₁ = some 1 then true
      else if w₀ = some 0 then false else true
  else a₁

/-- The answer of the selector from the verdicts on the keys, the outcome of the first-difference
search, the values of the keys at the variable found and their values `u₀`, `u₁` at the requested
label: `false` if no key is accepted; otherwise whether the preferred key has the value `1`, or,
if its evaluation is refused and the other key is accepted, whether the other key has it. -/
def pairDecision (a₀ a₁ : Bool) (d : Bool ⊕ Option ℕ) (w₀ w₁ u₀ u₁ : Option ℕ) : Bool :=
  (a₀ || a₁) &&
    match (if preferredKey a₀ a₁ d w₀ w₁ then u₁ else u₀) with
    | some v => decide (v = 1)
    | none =>
      (if preferredKey a₀ a₁ d w₀ w₁ then a₀ else a₁) &&
        decide ((if preferredKey a₀ a₁ d w₀ w₁ then u₀ else u₁) = some 1)

/-- The number of coins of the selector for two keys at the error exponent `s`: two blocks for
the verification of the keys, one for the first-difference search and four for the evaluations,
all at the error exponent `s + 2`. -/
def pairCoins (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (xs : Succinct3CNFInstance × ℕ) : ℕ :=
  2 * V.coins (xs.1, xs.2 + 2) + D.coins (xs.1, xs.2 + 2) + 4 * E.coins (xs.1, xs.2 + 2)

/-- The selector for two keys, on `((x, lab), s, c₀, c₁)` and a word `ρ` of coins with the oracle
`B`: `false` unless the instance is valid, has a positive number `L` of label bits and
`lab < 2 ^ L`; otherwise the decision from the verification of both keys, the first-difference
search, the evaluations of both keys at the variable found and at the label `lab`, run on
consecutive blocks of `ρ` at the error exponent `s + 2`. -/
noncomputable def pairRun (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (i : (Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool)
    (ρ : List Bool) : Bool :=
  let ((x, lab), s₀, c₀, c₁) := i
  let s := s₀ + 2
  let mV := V.coins (x, s)
  let mD := D.coins (x, s)
  let mE := E.coins (x, s)
  let e := 2 * mV + mD
  let d := Id.run (OracleComp.interpret (m := Id) (languageOracle B)
    (D.program ((x, s, c₀, c₁), (ρ.drop (2 * mV)).take mD)))
  let z := labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)
  let y := labelPoint x.labelBits lab
  x.valid && decide (0 < x.labelBits) && decide (lab < 2 ^ x.labelBits) &&
    pairDecision
      (V.proc.run B ((x, s, c₀), ρ.take mV))
      (V.proc.run B ((x, s, c₁), (ρ.drop mV).take mV))
      d
      (E.proc.run B ((x, s, c₀, z), (ρ.drop e).take mE))
      (E.proc.run B ((x, s, c₁, z), (ρ.drop (e + mE)).take mE))
      (E.proc.run B ((x, s, c₀, y), (ρ.drop (e + 2 * mE)).take mE))
      (E.proc.run B ((x, s, c₁, y), (ρ.drop (e + 3 * mE)).take mE))

private def pairRunProgram (V : KeyVerifier P) (E : PointEvaluator P)
    (D : DifferenceFinder P)
    (vProgram : (Succinct3CNFInstance × ℕ × List Bool) × List Bool → WordQueryComp Unit Bool)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ)) :
    ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool →
      WordQueryComp Unit Bool := fun t => do
  let i := t.1
  let ρ := t.2
  let x := i.1.1
  let lab := i.1.2
  let s := i.2.1 + 2
  let c₀ := i.2.2.1
  let c₁ := i.2.2.2
  let mV := V.coins (x, s)
  let mD := D.coins (x, s)
  let mE := E.coins (x, s)
  let e := 2 * mV + mD
  let d ← D.program ((x, s, c₀, c₁), (ρ.drop (2 * mV)).take mD)
  let z := labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)
  let y := labelPoint x.labelBits lab
  let a₀ ← vProgram ((x, s, c₀), ρ.take mV)
  let a₁ ← vProgram ((x, s, c₁), (ρ.drop mV).take mV)
  let w₀ ← eProgram ((x, s, c₀, z), (ρ.drop e).take mE)
  let w₁ ← eProgram ((x, s, c₁, z), (ρ.drop (e + mE)).take mE)
  let u₀ ← eProgram ((x, s, c₀, y), (ρ.drop (e + 2 * mE)).take mE)
  let u₁ ← eProgram ((x, s, c₁, y), (ρ.drop (e + 3 * mE)).take mE)
  pure (x.valid && decide (0 < x.labelBits) && decide (lab < 2 ^ x.labelBits) &&
    pairDecision a₀ a₁ d w₀ w₁ u₀ u₁)

/-- The difference-search program, with the first verifier's coin length and the assigned coin
slice prepared from the outer input, is strict polynomial time. -/
private theorem isOraclePPTOn_differenceCall
    (V : KeyVerifier P) (D : DifferenceFinder P) :
    IsOraclePPTOn
      (encProd (encProd (encProd encSuccinct3CNF encNat)
        (encProd encUnary (encProd encBits encBits))) encBits)
      (encSum encBool (encOption encNat))
      (fun t => OracleComp.interpret ProbOracleComp.query
        (D.program
          ((t.1.1.1, t.1.2.1 + 2, t.1.2.2.1, t.1.2.2.2),
            (t.2.drop (2 * V.coins (t.1.1.1, t.1.2.1 + 2))).take
              (D.coins (t.1.1.1, t.1.2.1 + 2))))) := by
  let inputEnc := encProd (encProd (encProd encSuccinct3CNF encNat)
    (encProd encUnary (encProd encBits encBits))) encBits
  have harg : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        (t.1.1.1, t.1.2.1 + 2)) inputEnc (encProd encSuccinct3CNF encUnary) := by
    fun_prop
  have hVcoins : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        V.coins (t.1.1.1, t.1.2.1 + 2)) inputEnc encUnary :=
    V.coins_polyTime.comp harg
  have hDcoins : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        D.coins (t.1.1.1, t.1.2.1 + 2)) inputEnc encUnary :=
    D.coins_polyTime.comp harg
  have hTwo : ComputableInPolyTime
      (fun _ : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool => 2)
      inputEnc encUnary := by
    fun_prop
  have hOffset := ComputableInPolyTime.unary_mul' hTwo hVcoins
  have hRho : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool => t.2)
      inputEnc encBits := by
    fun_prop
  have hDrop := ComputableInPolyTime.bitsDropWithInput hRho hOffset
  have hSlice := ComputableInPolyTime.bitsTakeWithInput hDrop hDcoins
  have hx : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        t.1.1.1) inputEnc encSuccinct3CNF := by
    fun_prop
  have hs : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        t.1.2.1 + 2) inputEnc encUnary := by
    fun_prop
  have hc₀ : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        t.1.2.2.1) inputEnc encBits := by
    fun_prop
  have hc₁ : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        t.1.2.2.2) inputEnc encBits := by
    fun_prop
  have hcall : ComputableInPolyTime
      (fun t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool =>
        (t.1.1.1, t.1.2.1 + 2, t.1.2.2.1, t.1.2.2.2)) inputEnc
      (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) :=
    hx.prod (hs.prod (hc₀.prod hc₁))
  let prepare : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool →
      (Succinct3CNFInstance × ℕ × List Bool × List Bool) × List Bool := fun t =>
    ((t.1.1.1, t.1.2.1 + 2, t.1.2.2.1, t.1.2.2.2),
      (t.2.drop (2 * V.coins (t.1.1.1, t.1.2.1 + 2))).take
        (D.coins (t.1.1.1, t.1.2.1 + 2)))
  have hprepare : ComputableInPolyTime
      prepare inputEnc
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits encBits))) encBits) :=
    hcall.prod hSlice
  exact IsOraclePPTOn.preprocess
    (program := fun i => OracleComp.interpret ProbOracleComp.query (D.program i))
    (prepare := prepare)
    D.program_polyTime hprepare


/-- Running the first key verifier on its assigned coin block, with the original input and the
difference-search result kept available, is strict polynomial time. -/
private theorem isOraclePPTOn_verifyFirstCall
    (V : KeyVerifier P)
    (vProgram : (Succinct3CNFInstance × ℕ × List Bool) × List Bool →
      WordQueryComp Unit Bool)
    (hv : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) encBool
      (fun i => OracleComp.interpret ProbOracleComp.query (vProgram i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encSum encBool (encOption encNat)))
      encBool
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let x := i.1.1
        let s := i.2.1 + 2
        let c₀ := i.2.2.1
        OracleComp.interpret ProbOracleComp.query
          (vProgram ((x, s, c₀), ρ.take (V.coins (x, s))))) := by
  let inputEnc := encProd (encProd (encProd encSuccinct3CNF encNat)
    (encProd encUnary (encProd encBits encBits))) encBits
  let fullEnc := encProd inputEnc (encSum encBool (encOption encNat))
  have hprepare : ComputableInPolyTime
      (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
          (Bool ⊕ Option ℕ) =>
        ((p.1.1.1.1, (p.1.1.2.1 + 2, p.1.1.2.2.1)),
          (p.1.2).take (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))))
      fullEnc (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) := by
    have hx : ComputableInPolyTime
        (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
            (Bool ⊕ Option ℕ) => p.1.1.1.1) fullEnc encSuccinct3CNF := by
      fun_prop
    have hs : ComputableInPolyTime
        (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
            (Bool ⊕ Option ℕ) => p.1.1.2.1 + 2) fullEnc encUnary := by
      fun_prop
    have hc : ComputableInPolyTime
        (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
            (Bool ⊕ Option ℕ) => p.1.1.2.2.1) fullEnc encBits := by
      fun_prop
    have hcoins : ComputableInPolyTime
        (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
            (Bool ⊕ Option ℕ) => V.coins (p.1.1.1.1, p.1.1.2.1 + 2)) fullEnc encUnary :=
      V.coins_polyTime.comp (hx.prod hs)
    have hρ : ComputableInPolyTime
        (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
            (Bool ⊕ Option ℕ) => p.1.2) fullEnc encBits := by
      fun_prop
    have hslice := ComputableInPolyTime.bitsTakeWithInput hρ hcoins
    exact ((hx.prod (hs.prod hc)).prod hslice)
  apply IsOraclePPTOn.preprocess hv
  exact hprepare

/-- Running the second key verifier on its disjoint coin block, retaining the previous values as
the sequential state, is strict polynomial time. -/
private theorem isOraclePPTOn_verifySecondCall
    (V : KeyVerifier P)
    (vProgram : (Succinct3CNFInstance × ℕ × List Bool) × List Bool →
      WordQueryComp Unit Bool)
    (hv : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) encBool
      (fun i => OracleComp.interpret ProbOracleComp.query (vProgram i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd (encSum encBool (encOption encNat)) encBool))
      encBool
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let x := i.1.1
        let s := i.2.1 + 2
        let c₁ := i.2.2.2
        OracleComp.interpret ProbOracleComp.query
          (vProgram ((x, s, c₁), (ρ.drop (V.coins (x, s))).take (V.coins (x, s))))) := by
  let inputEnc := encProd
    (encProd (encProd (encProd encSuccinct3CNF encNat)
      (encProd encUnary (encProd encBits encBits))) encBits)
    (encProd (encSum encBool (encOption encNat)) encBool)
  have hx : ComputableInPolyTime (fun p : _ => p.1.1.1.1) inputEnc encSuccinct3CNF := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : _ => p.1.1.2.1 + 2) inputEnc encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : _ => p.1.1.2.2.2) inputEnc encBits := by
    fun_prop
  have hrho : ComputableInPolyTime (fun p : _ => p.1.2) inputEnc encBits := by
    fun_prop
  have hcoins : ComputableInPolyTime
      (fun p : _ => V.coins (p.1.1.1.1, p.1.1.2.1 + 2)) inputEnc encUnary := by
    exact V.coins_polyTime.comp (hx.prod hs)
  have hslice : ComputableInPolyTime
      (fun p : _ => (p.1.2.drop (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))).take
        (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))) inputEnc encBits := by
    have hrhoLength : ComputableInPolyTime (fun p : _ => (p.1.2).length)
        inputEnc encUnary := by
      fun_prop
    have hcoinsBin := ComputableInPolyTime.unary_to_binary.comp hcoins
    have hcap := ComputableInPolyTime.binary_min_unary' hrhoLength hcoinsBin
    have hdrop := ComputableInPolyTime.bitsDropWithInput hrho hcap
    exact (ComputableInPolyTime.bitsTakeWithInput hdrop hcoins).of_enc_eq fun p => by
      simp only [encBits_apply, Function.comp_apply]
      apply congrArg (fun w : List Bool => w.take
        (V.coins (p.1.1.1.1, p.1.1.2.1 + 2)))
      rw [Nat.min_comm]
      exact List.drop_eq_drop_min
  have hprepare : ComputableInPolyTime
      (fun p : _ => ((p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.2),
        (p.1.2.drop (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))).take
          (V.coins (p.1.1.1.1, p.1.1.2.1 + 2)))) inputEnc
      (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) :=
    (hx.prod (hs.prod hc)).prod hslice
  exact IsOraclePPTOn.preprocess
    (program := fun i => OracleComp.interpret ProbOracleComp.query (vProgram i)) hv hprepare

private theorem computableInPolyTime_labelPoint :
    ComputableInPolyTime (fun p : ℕ × ℕ => labelPoint p.1 p.2)
      (encProd encUnary encNat) (encList encUnary) := by
  unfold labelPoint
  apply Circuit.computableInPolyTime_ofFn_unary (k := fun p : ℕ × ℕ => p.1)
  · fun_prop
  · fun_prop

private theorem computableInPolyTime_evalDiffFirstPrepare
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P) :
    ComputableInPolyTime
      (fun p : (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
          ((Bool ⊕ Option ℕ) × Bool) × Bool =>
        ((p.1.1.1.1, (p.1.1.2.1 + 2, (p.1.1.2.2.1,
          labelPoint p.1.1.1.1.labelBits
            (match p.2.1.1 with | .inr (some l) => l | _ => 0)))),
          (p.1.2.drop (2 * V.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
            D.coins (p.1.1.1.1, p.1.1.2.1 + 2))).take
              (E.coins (p.1.1.1.1, p.1.1.2.1 + 2))))
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool))
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits) := by
  let inputEnc := encProd
    (encProd (encProd (encProd encSuccinct3CNF encNat)
      (encProd encUnary (encProd encBits encBits))) encBits)
    (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool)
  have hx : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      p.1.1.1.1) inputEnc encSuccinct3CNF := by
    fun_prop
  have hL := encSuccinct3CNF_labelBits_polyTime hx
  have hd : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      p.2.1.1) inputEnc (encSum encBool (encOption encNat)) := by
    fun_prop
  have hget : ComputableInPolyTime
      (fun d : Bool ⊕ Option ℕ => match d with | .inr (some l) => l | _ => 0)
      (encSum encBool (encOption encNat)) encNat := by
    have h := ComputableInPolyTime.sumElim
      (encA := encBool) (encB := encOption encNat) (encC := encNat)
      (f := fun _ => 0) (g := fun o : Option ℕ => o.getD 0)
      (by fun_prop)
      (ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.id') (by fun_prop))
    convert h using 1
    funext d
    rcases d with b | _ | l <;> rfl
  have hl : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      labelPoint p.1.1.1.1.labelBits (match p.2.1.1 with | .inr (some l) => l | _ => 0))
      inputEnc (encList encUnary) :=
    computableInPolyTime_labelPoint.comp
      (hL.prod (hget.comp hd))
  have hs' : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      p.1.1.2.1) inputEnc encUnary := by
    fun_prop
  have htwo : ComputableInPolyTime (fun _ : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool => 2)
      inputEnc encUnary := by
    fun_prop
  have hs := ComputableInPolyTime.unary_add' hs' htwo
  have hc₀ : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      p.1.1.2.2.1) inputEnc encBits := by
    fun_prop
  have hρ : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      p.1.2) inputEnc encBits := by
    fun_prop
  have hmV : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      V.coins (p.1.1.1.1, p.1.1.2.1 + 2)) inputEnc encUnary :=
    V.coins_polyTime.comp (hx.prod hs)
  have hmD : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      D.coins (p.1.1.1.1, p.1.1.2.1 + 2)) inputEnc encUnary :=
    D.coins_polyTime.comp (hx.prod hs)
  have hmE : ComputableInPolyTime (fun p : (((Succinct3CNFInstance × ℕ) ×
      (ℕ × (List Bool × List Bool))) × List Bool) × ((Bool ⊕ Option ℕ) × Bool) × Bool =>
      E.coins (p.1.1.1.1, p.1.1.2.1 + 2)) inputEnc encUnary :=
    E.coins_polyTime.comp (hx.prod hs)
  have he := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' htwo hmV) hmD
  have hdrop := ComputableInPolyTime.bitsDropWithInput hρ he
  have hslice := ComputableInPolyTime.bitsTakeWithInput hdrop hmE
  exact (hx.prod (hs.prod (hc₀.prod hl))).prod hslice

/-- Evaluating the first key at the point reported by the difference search, using its assigned
evaluation coin block, is strict polynomial time. -/
private theorem isOraclePPTOn_evalDiffFirstCall
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ))
    (he : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits)
      (encOption encUnary)
      (fun i => OracleComp.interpret ProbOracleComp.query (eProgram i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool))
      (encOption encUnary)
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let d := p.2.1.1
        let x := i.1.1
        let s := i.2.1 + 2
        let c₀ := i.2.2.1
        let z := labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)
        let e := 2 * V.coins (x, s) + D.coins (x, s)
        OracleComp.interpret ProbOracleComp.query
          (eProgram ((x, s, c₀, z), (ρ.drop e).take (E.coins (x, s))))) := by
  apply IsOraclePPTOn.preprocess he
  exact computableInPolyTime_evalDiffFirstPrepare V E D

/-- The index of the variable found by the difference search, `0` if there is none. -/
private def differenceIndex
    (d : Bool ⊕ Option ℕ) : ℕ := match d with
      | .inr (some l) => l
      | _ => 0

@[fun_prop]
private theorem
    computableInPolyTime_differenceIndex :
    ComputableInPolyTime
      differenceIndex
      (encSum encBool (encOption encNat)) encNat := by
  have hRight : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
      (encOption encNat) encNat :=
    (ComputableInPolyTime.optionGetD encNat).comp
      ((ComputableInPolyTime.id' (encIn := encOption encNat)).prod
        (ComputableInPolyTime.const 0))
  convert (ComputableInPolyTime.sumElim (f := fun _ : Bool => 0)
    (g := fun o : Option ℕ => o.getD 0) (ComputableInPolyTime.const 0) hRight) using 1
  funext d
  cases d with
  | inl b => rfl
  | inr o => cases o <;> rfl

@[fun_prop]
private theorem
    computableInPolyTime_labelPoint_labelBits :
    ComputableInPolyTime
      (fun p : Succinct3CNFInstance × ℕ => labelPoint p.1.labelBits p.2)
      (encProd encSuccinct3CNF encNat) (encList encUnary) := by
  have hLabel : ComputableInPolyTime (fun p : Succinct3CNFInstance × ℕ => p.1.labelBits)
      (encProd encSuccinct3CNF encNat) encUnary :=
    encSuccinct3CNF_labelBits_polyTime (ComputableInPolyTime.fst encSuccinct3CNF encNat)
  have hRange : ComputableInPolyTime
      (fun p : Succinct3CNFInstance × ℕ => List.range p.1.labelBits)
      (encProd encSuccinct3CNF encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hLabel
  have hEntry : ComputableInPolyTime
      (fun p : (Succinct3CNFInstance × ℕ) × ℕ =>
        if p.1.2.testBit p.2 then 1 else 0)
      (encProd (encProd encSuccinct3CNF encNat) encUnary) encUnary := by
    have hBit : ComputableInPolyTime
        (fun p : (Succinct3CNFInstance × ℕ) × ℕ => p.1.2.testBit p.2)
        (encProd (encProd encSuccinct3CNF encNat) encUnary) encBool := by
      fun_prop
    exact (ComputableInPolyTime.of_finite
      (fun b : Bool => if b then 1 else 0) (encIn := encBool) (encOut := encUnary)).comp hBit
  have hMap := ComputableInPolyTime.mapWithInput
    (f := fun x i => if x.2.testBit i then 1 else 0) hRange hEntry
  convert hMap using 1
  funext p
  simp only [labelPoint, List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  simp only [Function.comp_def]

set_option maxHeartbeats 1600000 in
-- The preprocessing certificate unfolds `labelPoint` and several nested evaluator encodings.
private theorem isOraclePPTOn_evalDiffSecondCall
    (V : KeyVerifier P) (D : DifferenceFinder P) (E : PointEvaluator P)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ))
    (he : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits)
      (encOption encUnary)
      (fun i => OracleComp.interpret ProbOracleComp.query (eProgram i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd
          (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool)
          (encOption encUnary)))
      (encOption encUnary)
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let d := p.2.1.1.1
        let x := i.1.1
        let s := i.2.1 + 2
        let c₁ := i.2.2.2
        let z := labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)
        let e := 2 * V.coins (x, s) + D.coins (x, s)
        OracleComp.interpret ProbOracleComp.query
          (eProgram ((x, s, c₁, z),
            (ρ.drop (e + E.coins (x, s))).take (E.coins (x, s))))) := by
  let keyInputEnc := encProd encSuccinct3CNF encNat
  let keyCoinsEnc := encProd encBits encBits
  let keyParamsEnc := encProd encUnary keyCoinsEnc
  let inputBaseEnc := encProd keyInputEnc keyParamsEnc
  let inputRhoEnc := encProd inputBaseEnc encBits
  let differenceEnc := encSum encBool (encOption encNat)
  let stateFirstEnc := encProd differenceEnc encBool
  let stateSecondEnc := encProd stateFirstEnc encBool
  let stateEnc := encProd stateSecondEnc (encOption encUnary)
  let fullEnc := encProd inputRhoEnc stateEnc
  let evaluatorArgsEnc := encProd encSuccinct3CNF
    (encProd encUnary (encProd encBits (encList encUnary)))
  let evaluatorInputEnc := encProd evaluatorArgsEnc encBits
  let Source :=
    (((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
      ((((Bool ⊕ Option ℕ) × Bool) × Bool) × Option ℕ)
  have hInput : ComputableInPolyTime (fun p : Source => p.1.1) fullEnc inputBaseEnc := by
    exact (ComputableInPolyTime.fst inputBaseEnc encBits).comp
      (ComputableInPolyTime.fst inputRhoEnc stateEnc)
  have hX : ComputableInPolyTime (fun p : Source => p.1.1.1.1) fullEnc encSuccinct3CNF := by
    exact (ComputableInPolyTime.fst encSuccinct3CNF encNat).comp
      ((ComputableInPolyTime.fst keyInputEnc keyParamsEnc).comp hInput)
  have hSRaw : ComputableInPolyTime (fun p : Source => p.1.1.2.1) fullEnc encUnary := by
    exact (ComputableInPolyTime.fst encUnary keyCoinsEnc).comp
      ((ComputableInPolyTime.snd keyInputEnc keyParamsEnc).comp hInput)
  have hS := hSRaw.unary_add' (ComputableInPolyTime.const 2)
  have hC₁ : ComputableInPolyTime (fun p : Source => p.1.1.2.2.2) fullEnc encBits := by
    exact (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary keyCoinsEnc).comp
        ((ComputableInPolyTime.snd keyInputEnc keyParamsEnc).comp hInput))
  have hInputRho := ComputableInPolyTime.fst inputRhoEnc stateEnc
  have hRho : ComputableInPolyTime (fun p : Source => p.1.2) fullEnc encBits := by
    exact (ComputableInPolyTime.snd inputBaseEnc encBits).comp hInputRho
  have hState := ComputableInPolyTime.snd inputRhoEnc stateEnc
  have hDifference : ComputableInPolyTime (fun p : Source => p.2.1.1.1)
      fullEnc differenceEnc := by
    exact (ComputableInPolyTime.fst differenceEnc encBool).comp
      ((ComputableInPolyTime.fst stateFirstEnc encBool).comp
        ((ComputableInPolyTime.fst stateSecondEnc (encOption encUnary)).comp hState))
  have hDifferenceIndex :=
    computableInPolyTime_differenceIndex.comp
      hDifference
  have hZ :=
    computableInPolyTime_labelPoint_labelBits.comp
      (hX.prod hDifferenceIndex)
  have hCallArgs : ComputableInPolyTime
      (fun p : Source =>
        (p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.2,
          labelPoint p.1.1.1.1.labelBits
            (differenceIndex
              p.2.1.1.1))) fullEnc evaluatorArgsEnc := by
    exact hX.prod (hS.prod (hC₁.prod hZ))
  have hXS := hX.prod hS
  have hVCoin := V.coins_polyTime.comp hXS
  have hDCoin := D.coins_polyTime.comp hXS
  have hECoin := E.coins_polyTime.comp hXS
  have hOffset : ComputableInPolyTime
      (fun p : Source => 2 * V.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
        D.coins (p.1.1.1.1, p.1.1.2.1 + 2) + E.coins (p.1.1.1.1, p.1.1.2.1 + 2))
      fullEnc encUnary := by
    exact ((ComputableInPolyTime.const 2).unary_mul' hVCoin).unary_add' hDCoin |>.unary_add' hECoin
  have hSlice := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hRho hOffset) hECoin
  have hprepare : ComputableInPolyTime
      (fun p : Source =>
        ((p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.2,
            labelPoint p.1.1.1.1.labelBits
              (differenceIndex
                p.2.1.1.1)),
          (p.1.2.drop (2 * V.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
            D.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
            E.coins (p.1.1.1.1, p.1.1.2.1 + 2))).take
              (E.coins (p.1.1.1.1, p.1.1.2.1 + 2))))
      fullEnc evaluatorInputEnc := hCallArgs.prod hSlice
  exact he.preprocess hprepare

@[fun_prop] private theorem
    computableInPolyTime_labelPoint_evalLabelFirst :
    ComputableInPolyTime (fun p : ℕ × ℕ => labelPoint p.1 p.2)
      (encProd encUnary encNat) (encList encUnary) := by
  unfold labelPoint
  apply Circuit.computableInPolyTime_ofFn_unary (k := fun p : ℕ × ℕ => p.1)
  · fun_prop
  · fun_prop

private theorem computableInPolyTime_evalLabelFirstPrepare
    (V : KeyVerifier P) (D : DifferenceFinder P) (E : PointEvaluator P) :
    ComputableInPolyTime
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let x := i.1.1
        let lab := i.1.2
        let s := i.2.1 + 2
        let c₀ := i.2.2.1
        let e := 2 * V.coins (x, s) + D.coins (x, s)
        let y := labelPoint x.labelBits lab
        ((x, s, c₀, y), (ρ.drop (e + 2 * E.coins (x, s))).take (E.coins (x, s))))
      (encProd
        (encProd
          (encProd (encProd encSuccinct3CNF encNat)
            (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd
          (encProd
            (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool)
            (encOption encUnary))
          (encOption encUnary)))
      (encProd
        (encProd encSuccinct3CNF
          (encProd encUnary (encProd encBits (encList encUnary)))) encBits) := by
  let inputEnc := encProd
    (encProd
      (encProd (encProd encSuccinct3CNF encNat)
        (encProd encUnary (encProd encBits encBits))) encBits)
    (encProd
      (encProd
        (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool)
        (encOption encUnary))
      (encOption encUnary))
  have hx : ComputableInPolyTime (fun p => p.1.1.1.1) inputEnc encSuccinct3CNF := by
    fun_prop
  have hL : ComputableInPolyTime (fun p => p.1.1.1.1.labelBits) inputEnc encUnary :=
    encSuccinct3CNF_labelBits_polyTime hx
  have hlab : ComputableInPolyTime (fun p => p.1.1.1.2) inputEnc encNat := by
    fun_prop
  have hs' : ComputableInPolyTime (fun p => p.1.1.2.1) inputEnc encUnary := by
    fun_prop
  have htwo : ComputableInPolyTime (fun _ => 2) inputEnc encUnary := by
    fun_prop
  have hs := ComputableInPolyTime.unary_add' hs' htwo
  have hc₀ : ComputableInPolyTime (fun p => p.1.1.2.2.1) inputEnc encBits := by
    fun_prop
  have hρ : ComputableInPolyTime (fun p => p.1.2) inputEnc encBits := by
    fun_prop
  have hmV : ComputableInPolyTime (fun p => V.coins (p.1.1.1.1, p.1.1.2.1 + 2))
      inputEnc encUnary := by
    exact V.coins_polyTime.comp (hx.prod hs)
  have hmD : ComputableInPolyTime (fun p => D.coins (p.1.1.1.1, p.1.1.2.1 + 2))
      inputEnc encUnary := by
    exact D.coins_polyTime.comp (hx.prod hs)
  have hmE : ComputableInPolyTime (fun p => E.coins (p.1.1.1.1, p.1.1.2.1 + 2))
      inputEnc encUnary := by
    exact E.coins_polyTime.comp (hx.prod hs)
  have he : ComputableInPolyTime
      (fun p => 2 * V.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
        D.coins (p.1.1.1.1, p.1.1.2.1 + 2)) inputEnc encUnary := by
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' htwo hmV) hmD
  have hoffset : ComputableInPolyTime
      (fun p => (2 * V.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
        D.coins (p.1.1.1.1, p.1.1.2.1 + 2)) +
        2 * E.coins (p.1.1.1.1, p.1.1.2.1 + 2)) inputEnc encUnary := by
    exact ComputableInPolyTime.unary_add' he
      (ComputableInPolyTime.unary_mul' htwo hmE)
  have hy' : ComputableInPolyTime
      (fun p => labelPoint (p.1.1.1.1.labelBits) (p.1.1.1.2)) inputEnc
      (encList encUnary) := by
    exact computableInPolyTime_labelPoint_evalLabelFirst.comp
      (hL.prod hlab)
  have hdrop := ComputableInPolyTime.bitsDropWithInput hρ hoffset
  have hslice := ComputableInPolyTime.bitsTakeWithInput hdrop hmE
  exact (hx.prod (hs.prod (hc₀.prod hy'))).prod hslice

/-- Evaluating the first key at the requested label on the third disjoint evaluation block is
strict polynomial time. -/
private theorem isOraclePPTOn_evalLabelFirstCall
    (V : KeyVerifier P) (D : DifferenceFinder P) (E : PointEvaluator P)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ))
    (he : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits)
      (encOption encUnary)
      (fun i => OracleComp.interpret ProbOracleComp.query (eProgram i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd
          (encProd
            (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool)
            (encOption encUnary))
          (encOption encUnary)))
      (encOption encUnary)
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let x := i.1.1
        let lab := i.1.2
        let s := i.2.1 + 2
        let c₀ := i.2.2.1
        let e := 2 * V.coins (x, s) + D.coins (x, s)
        let y := labelPoint x.labelBits lab
        OracleComp.interpret ProbOracleComp.query
          (eProgram ((x, s, c₀, y),
            (ρ.drop (e + 2 * E.coins (x, s))).take (E.coins (x, s))))) := by
  apply IsOraclePPTOn.preprocess he
  exact computableInPolyTime_evalLabelFirstPrepare V D E

/-- The point associated with a binary label is computable from a unary width and a binary label.
This builds the list by mapping over the width, reading one label bit at a time. -/
private theorem computableInPolyTime_labelPoint_evalLabelSecond :
    ComputableInPolyTime (fun p : ℕ × ℕ => labelPoint p.1 p.2)
      (encProd encUnary encNat) (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
      (encProd encUnary encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)
  have hbit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => if p.1.2.testBit p.2 then 1 else 0)
      (encProd (encProd encUnary encNat) encUnary) encUnary := by
    have hnum : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
        (encProd (encProd encUnary encNat) encUnary) encNat := by
      exact (ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _)
    have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
        (encProd (encProd encUnary encNat) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have htest := ComputableInPolyTime.binary_testBit hnum hidx
    convert (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encUnary)
      (fun b : Bool => if b then 1 else 0)).comp htest using 2 with p
    cases h : p.1.2.testBit p.2 <;> simp [h]
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun p i => if p.2.testBit i then 1 else 0) hrange hbit
  have hfin (L : ℕ) : (List.finRange L).map Fin.val = List.range L := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  have hpoint (L lab : ℕ) :
      labelPoint L lab = (List.range L).map (fun i => if lab.testBit i then 1 else 0) := by
    rw [labelPoint, List.ofFn_eq_map, ← hfin]
    simp only [List.map_map]
    congr 1
  convert hmap using 1
  funext p
  exact hpoint p.1 p.2

/-- Evaluating the second key at the requested label on the fourth disjoint evaluation block is
strict polynomial time. -/
private theorem isOraclePPTOn_evalLabelSecondCall
    (V : KeyVerifier P) (D : DifferenceFinder P) (E : PointEvaluator P)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ))
    (he : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits)
      (encOption encUnary)
      (fun i => OracleComp.interpret ProbOracleComp.query (eProgram i))) :
    IsOraclePPTOn
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd
          (encProd
            (encProd
              (encProd (encProd (encSum encBool (encOption encNat)) encBool) encBool)
              (encOption encUnary))
            (encOption encUnary))
          (encOption encUnary)))
      (encOption encUnary)
      (fun p =>
        let i := p.1.1
        let ρ := p.1.2
        let x := i.1.1
        let lab := i.1.2
        let s := i.2.1 + 2
        let c₁ := i.2.2.2
        let e := 2 * V.coins (x, s) + D.coins (x, s)
        let y := labelPoint x.labelBits lab
        OracleComp.interpret ProbOracleComp.query
          (eProgram ((x, s, c₁, y),
            (ρ.drop (e + 3 * E.coins (x, s))).take (E.coins (x, s))))) := by
  let inputEnc := encProd (encProd (encProd encSuccinct3CNF encNat)
    (encProd encUnary (encProd encBits encBits))) encBits
  let dEnc := encSum encBool (encOption encNat)
  let stateEnc := encProd
    (encProd
      (encProd
        (encProd (encProd dEnc encBool) encBool)
        (encOption encUnary))
      (encOption encUnary))
    (encOption encUnary)
  let fullEnc := encProd inputEnc stateEnc
  have hx : ComputableInPolyTime (fun p => p.1.1.1.1) fullEnc encSuccinct3CNF := by
    fun_prop
  have hs : ComputableInPolyTime (fun p => p.1.1.2.1 + 2) fullEnc encUnary := by
    fun_prop
  have hc₁ : ComputableInPolyTime (fun p => p.1.1.2.2.2) fullEnc encBits := by
    fun_prop
  have hlab : ComputableInPolyTime (fun p => p.1.1.1.2) fullEnc encNat := by
    fun_prop
  have hρ : ComputableInPolyTime (fun p => p.1.2) fullEnc encBits := by
    fun_prop
  have hL : ComputableInPolyTime (fun p => p.1.1.1.1.labelBits) fullEnc encUnary :=
    (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp hx
  have hy : ComputableInPolyTime
      (fun p => labelPoint p.1.1.1.1.labelBits p.1.1.1.2) fullEnc (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_labelPoint_evalLabelSecond.comp (hL.prod hlab)
  have harg := hx.prod hs
  have hVcoins := V.coins_polyTime.comp harg
  have hDcoins := D.coins_polyTime.comp harg
  have hEcoins := E.coins_polyTime.comp harg
  have hTwoV := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const 2) hVcoins
  have heOffset := ComputableInPolyTime.unary_add' hTwoV hDcoins
  have hThreeE := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const 3) hEcoins
  have hoffset := ComputableInPolyTime.unary_add' heOffset hThreeE
  have hdrop := ComputableInPolyTime.bitsDropWithInput hρ hoffset
  have hslice := ComputableInPolyTime.bitsTakeWithInput hdrop hEcoins
  have hcall : ComputableInPolyTime
      (fun p => (p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.2,
        labelPoint p.1.1.1.1.labelBits p.1.1.1.2)) fullEnc
      (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) :=
    hx.prod (hs.prod (hc₁.prod hy))
  let prepare :
      ((((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
        (((((Bool ⊕ Option ℕ) × Bool) × Bool) × Option ℕ) × Option ℕ) × Option ℕ) →
      (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool := fun p =>
    ((p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.2,
      labelPoint p.1.1.1.1.labelBits p.1.1.1.2),
      (p.1.2.drop (2 * V.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
        D.coins (p.1.1.1.1, p.1.1.2.1 + 2) +
        3 * E.coins (p.1.1.1.1, p.1.1.2.1 + 2))).take
          (E.coins (p.1.1.1.1, p.1.1.2.1 + 2)))
  have hprepare : ComputableInPolyTime prepare fullEnc
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits) := by
    exact hcall.prod hslice
  exact IsOraclePPTOn.preprocess
    (program := fun i => OracleComp.interpret ProbOracleComp.query (eProgram i))
    (prepare := prepare) he hprepare

/-- The final validity guard and the fixed Boolean decision, computed from the original input and
all seven call results, are strict polynomial time. -/
private theorem isOraclePPTOn_finalDecision :
    ComputableInPolyTime
      (fun p =>
        let t := p.1
        let a := p.2
        let d := a.1.1.1.1.1.1
        let a₀ := a.1.1.1.1.1.2
        let a₁ := a.1.1.1.1.2
        let w₀ := a.1.1.1.2
        let w₁ := a.1.1.2
        let u₀ := a.1.2
        let u₁ := a.2
        let x := t.1.1.1
        let lab := t.1.1.2
        x.valid && decide (0 < x.labelBits) && decide (lab < 2 ^ x.labelBits) &&
          pairDecision a₀ a₁ d w₀ w₁ u₀ u₁)
      (encProd
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits)
        (encProd
          (encProd
            (encProd
              (encProd
                (encProd
                  (encProd (encSum encBool (encOption encNat)) encBool)
                  encBool)
                (encOption encUnary))
              (encOption encUnary))
            (encOption encUnary))
          (encOption encUnary)))
      encBool := by
  let inputEnc := encProd (encProd (encProd encSuccinct3CNF encNat)
    (encProd encUnary (encProd encBits encBits))) encBits
  let dEnc := encSum encBool (encOption encNat)
  let acc1Enc := encProd dEnc encBool
  let acc2Enc := encProd acc1Enc encBool
  let acc3Enc := encProd acc2Enc (encOption encUnary)
  let acc4Enc := encProd acc3Enc (encOption encUnary)
  let acc5Enc := encProd acc4Enc (encOption encUnary)
  let acc6Enc := encProd acc5Enc (encOption encUnary)
  let fullEnc := encProd inputEnc acc6Enc
  let InputType := ((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool
  let StateType := ((((((Bool ⊕ Option ℕ) × Bool) × Bool) × Option ℕ) × Option ℕ) ×
    Option ℕ) × Option ℕ
  let FullType := InputType × StateType
  let stateEnc : StateType ↪ List Bool := acc6Enc
  let fullEnc' : FullType ↪ List Bool := fullEnc
  let d : StateType → Bool ⊕ Option ℕ := fun a => a.1.1.1.1.1.1
  let a₀ : StateType → Bool := fun a => a.1.1.1.1.1.2
  let a₁ : StateType → Bool := fun a => a.1.1.1.1.2
  let w₀ : StateType → Option ℕ := fun a => a.1.1.1.2
  let w₁ : StateType → Option ℕ := fun a => a.1.1.2
  let u₀ : StateType → Option ℕ := fun a => a.1.2
  let u₁ : StateType → Option ℕ := fun a => a.2
  have hOptionEq (n : ℕ) (f : StateType → Option ℕ)
      (hf : ComputableInPolyTime f stateEnc (encOption encUnary)) :
      ComputableInPolyTime (fun a => decide (f a = some n)) stateEnc encBool := by
    have hbody : ComputableInPolyTime (fun p : StateType × ℕ => decide (p.2 = n))
        (encProd stateEnc encUnary) encBool :=
      ComputableInPolyTime.unary_decide_eq (by fun_prop)
        (ComputableInPolyTime.const (encIn := encProd stateEnc encUnary)
          (encOut := encUnary) n)
    have h := hf.optionElimWithInput
      (fallback := fun _ => false) (body := fun _ v => decide (v = n))
      (ComputableInPolyTime.const (encIn := stateEnc) (encOut := encBool) false) hbody
    exact h.of_enc_eq fun a => by cases f a <;> simp
  have hd : ComputableInPolyTime d stateEnc dEnc := by fun_prop
  have ha₀ : ComputableInPolyTime a₀ stateEnc encBool := by fun_prop
  have ha₁ : ComputableInPolyTime a₁ stateEnc encBool := by fun_prop
  have hw₀ : ComputableInPolyTime w₀ stateEnc (encOption encUnary) := by fun_prop
  have hw₁ : ComputableInPolyTime w₁ stateEnc (encOption encUnary) := by fun_prop
  have hu₀ : ComputableInPolyTime u₀ stateEnc (encOption encUnary) := by fun_prop
  have hu₁ : ComputableInPolyTime u₁ stateEnc (encOption encUnary) :=
    ComputableInPolyTime.snd acc5Enc (encOption encUnary)
  let w₀IsOne : StateType → Bool := fun a => decide (w₀ a = some 1)
  let w₁IsOne : StateType → Bool := fun a => decide (w₁ a = some 1)
  let w₀IsZero : StateType → Bool := fun a => decide (w₀ a = some 0)
  have hw₀IsOne : ComputableInPolyTime w₀IsOne stateEnc encBool := hOptionEq 1 w₀ hw₀
  have hw₁IsOne : ComputableInPolyTime w₁IsOne stateEnc encBool := hOptionEq 1 w₁ hw₁
  have hw₀IsZero : ComputableInPolyTime w₀IsZero stateEnc encBool := hOptionEq 0 w₀ hw₀
  let prefSome : StateType → Bool := fun a =>
    if w₀IsOne a then false else if w₁IsOne a then true else if w₀IsZero a then false else true
  have hprefSome : ComputableInPolyTime prefSome stateEnc encBool :=
    (hw₀IsOne.ite' (ComputableInPolyTime.const (encIn := stateEnc) false)
      (hw₁IsOne.ite' (ComputableInPolyTime.const (encIn := stateEnc) true)
        (hw₀IsZero.ite' (ComputableInPolyTime.const (encIn := stateEnc) false)
          (ComputableInPolyTime.const (encIn := stateEnc) true))))
  have hright : ComputableInPolyTime
      (fun p : StateType × Option ℕ => p.2.elim false (fun _ => prefSome p.1))
      (encProd stateEnc (encOption encNat)) encBool := by
    have hhasOption := ComputableInPolyTime.optionIsSome
      (ComputableInPolyTime.snd stateEnc (encOption encNat))
    have hrightSome := hprefSome.comp (ComputableInPolyTime.fst stateEnc (encOption encNat))
    exact ((hhasOption.ite' hrightSome
      (ComputableInPolyTime.const (encIn := encProd stateEnc (encOption encNat)) false)).of_enc_eq
        fun p => by cases p.2 <;> rfl)
  have hleft : ComputableInPolyTime (fun p : StateType × Bool => !p.2)
      (encProd stateEnc encBool) encBool := by fun_prop
  have hsum : ComputableInPolyTime
      (fun a => (d a).elim (fun b => !b) (fun o => o.elim false (fun _ => prefSome a)))
      stateEnc encBool := ComputableInPolyTime.sumElimWithInput hd hleft hright
  let pref : StateType → Bool := fun a => preferredKey (a₀ a) (a₁ a) (d a)
    (w₀ a) (w₁ a)
  have hpref : ComputableInPolyTime pref stateEnc encBool :=
    ((ha₀.bool_and' ha₁).ite' hsum ha₁).of_enc_eq fun a => by
      cases hdv : d a with
      | inl b => simp [pref, preferredKey, a₀, a₁, d, w₀, w₁, hdv]
      | inr out =>
        cases out with
        | none => simp [pref, preferredKey, a₀, a₁, d, w₀, w₁, hdv]
        | some l =>
          simp [pref, preferredKey, a₀, a₁, d, w₀, w₁, prefSome,
            w₀IsOne, w₁IsOne, w₀IsZero, hdv]
  have hselected : ComputableInPolyTime (fun a => if pref a then u₁ a else u₀ a)
      stateEnc (encOption encUnary) := hpref.ite' hu₁ hu₀
  have hotherBool : ComputableInPolyTime (fun a => if pref a then a₀ a else a₁ a)
      stateEnc encBool := hpref.ite' ha₀ ha₁
  have hotherOption : ComputableInPolyTime (fun a => if pref a then u₀ a else u₁ a)
      stateEnc (encOption encUnary) := hpref.ite' hu₀ hu₁
  have hotherIsOne := hOptionEq 1 (fun a => if pref a then u₀ a else u₁ a) hotherOption
  have hnone := hotherBool.bool_and' hotherIsOne
  have hsome : ComputableInPolyTime
      (fun p : StateType × ℕ => decide (p.2 = 1))
      (encProd stateEnc encUnary) encBool :=
    ComputableInPolyTime.unary_decide_eq (by fun_prop)
      (ComputableInPolyTime.const (encIn := encProd stateEnc encUnary)
        (encOut := encUnary) 1)
  have hinner : ComputableInPolyTime
      (fun a => (if pref a then u₁ a else u₀ a).elim
        ((if pref a then a₀ a else a₁ a) &&
          decide ((if pref a then u₀ a else u₁ a) = some 1))
        (fun v => decide (v = 1))) stateEnc encBool := by
    exact hselected.optionElimWithInput
      (fallback := fun a => (if pref a then a₀ a else a₁ a) &&
        decide ((if pref a then u₀ a else u₁ a) = some 1))
      (body := fun _ v => decide (v = 1)) hnone hsome
  have hdecision : ComputableInPolyTime
      (fun a => pairDecision (a₀ a) (a₁ a) (d a) (w₀ a) (w₁ a) (u₀ a) (u₁ a))
      stateEnc encBool := by
    exact ((ha₀.bool_or' ha₁).bool_and' hinner).of_enc_eq fun a => by
      simp only [pairDecision]
      cases (if preferredKey (a₀ a) (a₁ a) (d a) (w₀ a) (w₁ a) then u₁ a else u₀ a) <;> rfl
  have hx : ComputableInPolyTime
      (fun p : ((((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
        StateType) => p.1.1.1.1) fullEnc' encSuccinct3CNF := by fun_prop
  have hlab : ComputableInPolyTime
      (fun p : ((((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
        StateType) => p.1.1.1.2) fullEnc' encNat := by fun_prop
  have hvalid : ComputableInPolyTime
      (fun p : ((((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
        StateType) => p.1.1.1.1.valid) fullEnc' encBool :=
    Succinct3CNFInstance.computableInPolyTime_valid.comp hx
  have hlabelBits : ComputableInPolyTime
      (fun p : ((((Succinct3CNFInstance × ℕ) × (ℕ × (List Bool × List Bool))) × List Bool) ×
        StateType) => p.1.1.1.1.labelBits) fullEnc' encUnary :=
    encSuccinct3CNF_labelBits_polyTime hx
  have hpositive := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.const (encIn := fullEnc') 0) hlabelBits
  have hrange := ComputableInPolyTime.binary_lt' hlab
    (ComputableInPolyTime.binary_two_pow.comp hlabelBits)
  have hstate := hdecision.comp (ComputableInPolyTime.snd inputEnc stateEnc)
  exact (((hvalid.bool_and' hpositive).bool_and' hrange).bool_and' hstate).of_enc_eq
    (fun p => rfl)

/-- The fixed sequential composition of the difference search, the two key verifiers and the four
point evaluations is one strict polynomial-time oracle program. -/
private theorem isOraclePPTOn_pairRunProgram (V : KeyVerifier P) (E : PointEvaluator P)
    (D : DifferenceFinder P)
    (vProgram : (Succinct3CNFInstance × ℕ × List Bool) × List Bool → WordQueryComp Unit Bool)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ))
    (hv : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) encBool
      (fun i => OracleComp.interpret ProbOracleComp.query (vProgram i)))
    (he : IsOraclePPTOn
      (encProd (encProd encSuccinct3CNF
        (encProd encUnary (encProd encBits (encList encUnary)))) encBits)
      (encOption encUnary)
      (fun i => OracleComp.interpret ProbOracleComp.query (eProgram i))) :
    IsOraclePPTOn
      (encProd (encProd (encProd encSuccinct3CNF encNat)
        (encProd encUnary (encProd encBits encBits))) encBits) encBool
      (fun t => OracleComp.interpret ProbOracleComp.query
        (pairRunProgram V E D vProgram eProgram t)) := by
  let inputEnc := encProd (encProd (encProd encSuccinct3CNF encNat)
    (encProd encUnary (encProd encBits encBits))) encBits
  let dEnc := encSum encBool (encOption encNat)
  let acc1Enc := encProd dEnc encBool
  let acc2Enc := encProd acc1Enc encBool
  let acc3Enc := encProd acc2Enc (encOption encUnary)
  let acc4Enc := encProd acc3Enc (encOption encUnary)
  let acc5Enc := encProd acc4Enc (encOption encUnary)
  let acc6Enc := encProd acc5Enc (encOption encUnary)
  have hD := isOraclePPTOn_differenceCall V D
  have hV₀ := isOraclePPTOn_verifyFirstCall V vProgram hv
  have hV₀' : IsOraclePPTOn (encProd inputEnc dEnc) acc1Enc
      (fun p => (fun a₀ => (p.2, a₀)) <$>
        OracleComp.interpret ProbOracleComp.query
          (vProgram ((p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.1),
            p.1.2.take (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))))) := by
    exact IsOraclePPTOn.map_with hV₀ (f := fun p a₀ => (p.2, a₀)) (by fun_prop)
  have hDV₀ := IsOraclePPTOn.bind_with
    (second := fun t d => (fun a₀ => (d, a₀)) <$> OracleComp.interpret
      ProbOracleComp.query
      (vProgram ((t.1.1.1, t.1.2.1 + 2, t.1.2.2.1),
        t.2.take (V.coins (t.1.1.1, t.1.2.1 + 2))))) hD hV₀'
  have hV₁ := isOraclePPTOn_verifySecondCall V vProgram hv
  have hV₁' : IsOraclePPTOn (encProd inputEnc acc1Enc) acc2Enc
      (fun p => (fun a₁ => (p.2, a₁)) <$>
        OracleComp.interpret ProbOracleComp.query
          (vProgram ((p.1.1.1.1, p.1.1.2.1 + 2, p.1.1.2.2.2),
            (p.1.2.drop (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))).take
              (V.coins (p.1.1.1.1, p.1.1.2.1 + 2))))) := by
    exact IsOraclePPTOn.map_with hV₁ (f := fun p a₁ => (p.2, a₁)) (by fun_prop)
  have hDV₀V₁ := IsOraclePPTOn.bind_with
    (second := fun t acc => (fun a₁ => (acc, a₁)) <$> OracleComp.interpret
      ProbOracleComp.query
      (vProgram ((t.1.1.1, t.1.2.1 + 2, t.1.2.2.2),
        (t.2.drop (V.coins (t.1.1.1, t.1.2.1 + 2))).take
          (V.coins (t.1.1.1, t.1.2.1 + 2))))) hDV₀ hV₁'
  have hW₀ := isOraclePPTOn_evalDiffFirstCall
    V E D eProgram he
  have hW₀' := IsOraclePPTOn.map_with hW₀ (f := fun p w₀ => (p.2, w₀)) (by fun_prop)
  have hDV₀V₁W₀ := IsOraclePPTOn.bind_with
    (second := fun t acc =>
      let x := t.1.1.1
      let s := t.1.2.1 + 2
      let c₀ := t.1.2.2.1
      let d := acc.1.1
      let z := labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)
      let e := 2 * V.coins (x, s) + D.coins (x, s)
      (fun w₀ => (acc, w₀)) <$> OracleComp.interpret ProbOracleComp.query
        (eProgram ((x, s, c₀, z),
          (t.2.drop e).take (E.coins (x, s))))) hDV₀V₁ hW₀'
  have hW₁ := isOraclePPTOn_evalDiffSecondCall
    V D E eProgram he
  have hW₁' := IsOraclePPTOn.map_with hW₁ (f := fun p w₁ => (p.2, w₁)) (by fun_prop)
  have hDV₀V₁W₀W₁ := IsOraclePPTOn.bind_with
    (second := fun t acc =>
      let x := t.1.1.1
      let s := t.1.2.1 + 2
      let c₁ := t.1.2.2.2
      let d := acc.1.1.1
      let z := labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)
      let e := 2 * V.coins (x, s) + D.coins (x, s)
      (fun w₁ => (acc, w₁)) <$> OracleComp.interpret ProbOracleComp.query
        (eProgram ((x, s, c₁, z),
          (t.2.drop (e + E.coins (x, s))).take (E.coins (x, s))))) hDV₀V₁W₀ hW₁'
  have hu₀ := isOraclePPTOn_evalLabelFirstCall
    V D E eProgram he
  have hu₀' := IsOraclePPTOn.map_with hu₀ (f := fun p u₀ => (p.2, u₀)) (by fun_prop)
  have hDV₀V₁W₀W₁u₀ := IsOraclePPTOn.bind_with
    (second := fun t acc =>
      let x := t.1.1.1
      let lab := t.1.1.2
      let s := t.1.2.1 + 2
      let c₀ := t.1.2.2.1
      let e := 2 * V.coins (x, s) + D.coins (x, s)
      let y := labelPoint x.labelBits lab
      (fun u₀ => (acc, u₀)) <$> OracleComp.interpret ProbOracleComp.query
        (eProgram ((x, s, c₀, y),
          (t.2.drop (e + 2 * E.coins (x, s))).take (E.coins (x, s)))))
    hDV₀V₁W₀W₁ hu₀'
  have hu₁ := isOraclePPTOn_evalLabelSecondCall
    V D E eProgram he
  have hu₁' := IsOraclePPTOn.map_with hu₁ (f := fun p u₁ => (p.2, u₁)) (by fun_prop)
  have hchain := IsOraclePPTOn.bind_with
    (second := fun t acc =>
      let x := t.1.1.1
      let lab := t.1.1.2
      let s := t.1.2.1 + 2
      let c₁ := t.1.2.2.2
      let e := 2 * V.coins (x, s) + D.coins (x, s)
      let y := labelPoint x.labelBits lab
      (fun u₁ => (acc, u₁)) <$> OracleComp.interpret ProbOracleComp.query
        (eProgram ((x, s, c₁, y),
          (t.2.drop (e + 3 * E.coins (x, s))).take (E.coins (x, s)))))
    hDV₀V₁W₀W₁u₀ hu₁'
  have hfinish := isOraclePPTOn_finalDecision
  have hfinal := hchain.keep_input.map hfinish
  apply hfinal.congr
  intro t State oracle s
  simp [pairRunProgram, OracleComp.interpret_bind,
    bind_map_left, bind_pure_comp]

/-- The composed program interprets to `pairRun` for every language oracle, by the defining
semantics of the verifier and evaluator programs. -/
private theorem interpret_pairRunProgram_eq_pairRun (V : KeyVerifier P) (E : PointEvaluator P)
    (D : DifferenceFinder P)
    (vProgram : (Succinct3CNFInstance × ℕ × List Bool) × List Bool → WordQueryComp Unit Bool)
    (eProgram : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool →
      WordQueryComp Unit (Option ℕ))
    (hv : ∀ (B : Set (List Bool)) (i : (Succinct3CNFInstance × ℕ × List Bool) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B) (vProgram i) = V.proc.run B i)
    (he : ∀ (B : Set (List Bool))
      (i : (Succinct3CNFInstance × ℕ × List Bool × List ℕ) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B) (eProgram i) = E.proc.run B i) :
    ∀ (B : Set (List Bool))
      (t : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool),
      OracleComp.interpret (m := Id) (languageOracle B)
        (pairRunProgram V E D vProgram eProgram t) =
          pairRun V E D B t.1 t.2 := by
  intro B ⟨i, ρ⟩
  simp only [pairRunProgram, Prod.mk.eta, bind_pure_comp, OracleComp.interpret_bind, hv, he,
    OracleComp.interpret_map, pairRun]
  rfl

/-- The selector for two keys is one deterministic polynomial-time oracle program, the same for
every oracle. -/
theorem exists_program_pairRun (V : KeyVerifier P) (E : PointEvaluator P)
    (D : DifferenceFinder P) :
    ∃ program : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool →
        WordQueryComp Unit Bool,
      IsOraclePPTOn
        (encProd (encProd (encProd encSuccinct3CNF encNat)
          (encProd encUnary (encProd encBits encBits))) encBits) encBool
        (fun i => OracleComp.interpret ProbOracleComp.query (program i)) ∧
      ∀ (B : Set (List Bool)) (i : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) ×
          List Bool),
        OracleComp.interpret (m := Id) (languageOracle B) (program i) =
          pairRun V E D B i.1 i.2 := by
  obtain ⟨vProgram, hv, hvRun⟩ := NonadaptiveProc.exists_program V.proc
  obtain ⟨eProgram, he, heRun⟩ := NonadaptiveProc.exists_program E.proc
  refine ⟨pairRunProgram V E D vProgram eProgram, ?_, ?_⟩
  · exact isOraclePPTOn_pairRunProgram V E D vProgram eProgram hv he
  · exact interpret_pairRunProgram_eq_pairRun V E D vProgram eProgram hvRun heRun

/-- Finish the decision once the preferred key is known to be accepted and evaluated at `lab`. -/
private theorem pairDecision_eq_preferred (a₀ a₁ : Bool) (d : Bool ⊕ Option ℕ)
    (w₀ w₁ u₀ u₁ : Option ℕ) (k σ : Bool)
    (haccepted : (a₀ || a₁) = true)
    (hpreferred : preferredKey a₀ a₁ d w₀ w₁ = k)
    (hvalue : (if k then u₁ else u₀) = some (if σ then 1 else 0)) :
    pairDecision a₀ a₁ d w₀ w₁ u₀ u₁ = σ := by
  simp [pairDecision, haccepted, hpreferred, hvalue]

/-- The decision rule. Let `σ` be the largest satisfying assignment of `φ`,
let the key `k` be accepted with the values of `σ`, and let the other key, if it is accepted, have
values `a` or refuse, where `b ↦ decide (a b = 1)` satisfies `φ`, while the first-difference
search refuses the other key, reports equal values or reports the first variable at which the
values differ. Then the decision is the value of `σ` at the label `lab`. -/
theorem pairDecision_eq {L p : ℕ} [Fact p.Prime] {φ : Cslib.Logic.PL.CNF (BitString L)}
    {σ : BitString L → Bool} (hσ : IsLexMaxSat φ σ) (a : BitString L → ZMod p)
    (ha : φ.eval (fun b => decide (a b = 1)) = true) (k : Bool) (lab : ℕ)
    {a₀ a₁ : Bool} {d : Bool ⊕ Option ℕ} {w₀ w₁ u₀ u₁ : Option ℕ}
    (hk : (if k then a₁ else a₀) = true)
    (hkw : ∀ l, d = .inr (some l) →
      (if k then w₁ else w₀) = some (if σ (varOfLabel L l) then 1 else 0))
    (hku : (if k then u₁ else u₀) = some (if σ (varOfLabel L lab) then 1 else 0))
    (hother : (if k then a₀ else a₁) = true →
      (∀ b, d = .inl b → b = !k) ∧
      (d = .inr none → ∀ v, a v = if σ v then 1 else 0) ∧
      (∀ l, d = .inr (some l) →
        a (varOfLabel L l) ≠ (if σ (varOfLabel L l) then 1 else 0) ∧
          ∀ u, VarLT u (varOfLabel L l) → a u = if σ u then 1 else 0) ∧
      (∀ l v, d = .inr (some l) → (if k then w₀ else w₁) = some v →
        v = (a (varOfLabel L l)).val) ∧
      ∀ v, (if k then u₀ else u₁) = some v → v = (a (varOfLabel L lab)).val) :
    pairDecision a₀ a₁ d w₀ w₁ u₀ u₁ = σ (varOfLabel L lab) := by
  have haccepted : (a₀ || a₁) = true := by
    cases k with
    | false =>
        have ha₀ : a₀ = true := by simpa using hk
        simp [ha₀]
    | true =>
        have ha₁ : a₁ = true := by simpa using hk
        simp [ha₁]
  by_cases hotherAccepted : (if k then a₀ else a₁) = true
  · rcases hother hotherAccepted with ⟨hrefuse, hequal, hfirst, hwrel, hurel⟩
    have hboth : (a₀ && a₁) = true := by
      cases k with
      | false =>
          have ha₀ : a₀ = true := by simpa using hk
          have ha₁ : a₁ = true := by simpa using hotherAccepted
          simp [ha₀, ha₁]
      | true =>
          have ha₁ : a₁ = true := by simpa using hk
          have ha₀ : a₀ = true := by simpa using hotherAccepted
          simp [ha₀, ha₁]
    cases d with
    | inl b =>
        have hpreferred : preferredKey a₀ a₁ (.inl b) w₀ w₁ = k := by
          cases k with
          | false =>
              have ha₀ : a₀ = true := by simpa using hk
              have ha₁ : a₁ = true := by simpa using hotherAccepted
              have hb : b = true := by simpa using hrefuse b rfl
              simp [preferredKey, ha₀, ha₁, hb]
          | true =>
              have ha₀ : a₀ = true := by simpa using hotherAccepted
              have ha₁ : a₁ = true := by simpa using hk
              have hb : b = false := by simpa using hrefuse b rfl
              simp [preferredKey, ha₀, ha₁, hb]
        exact pairDecision_eq_preferred a₀ a₁ (.inl b) w₀ w₁ u₀ u₁ k
          (σ (varOfLabel L lab)) haccepted hpreferred hku
    | inr outcome =>
        cases outcome with
        | none =>
            have hpreferred : preferredKey a₀ a₁ (.inr none) w₀ w₁ = false := by
              simp [preferredKey, hboth]
            cases k with
            | false =>
                exact pairDecision_eq_preferred a₀ a₁ (.inr none) w₀ w₁ u₀ u₁ false
                  (σ (varOfLabel L lab)) haccepted hpreferred (by simpa using hku)
            | true =>
                have hu₁ : u₁ = some (if σ (varOfLabel L lab) then 1 else 0) := by
                  simpa using hku
                cases hu₀ : u₀ with
                | none =>
                    have ha₁ : a₁ = true := by simpa using hk
                    have hpreferred' : preferredKey a₀ true (.inr none) w₀ w₁ = false := by
                      simpa [ha₁] using hpreferred
                    simp [pairDecision, hpreferred', hu₁, ha₁]
                | some n =>
                    have hrel := hurel n (by simpa using hu₀)
                    have hassign := hequal rfl (varOfLabel L lab)
                    have hp : 1 < p := Nat.Prime.one_lt (Fact.out : Nat.Prime p)
                    have hn : n = if σ (varOfLabel L lab) then 1 else 0 := by
                      rw [hrel, hassign]
                      cases σ (varOfLabel L lab) <;>
                        simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
                    have hselected : (some n : Option ℕ) =
                        some (if σ (varOfLabel L lab) then 1 else 0) := by
                      rw [hn]
                    exact pairDecision_eq_preferred a₀ a₁ (.inr none) w₀ w₁ (some n) u₁ false
                      (σ (varOfLabel L lab)) haccepted hpreferred (by simpa using hselected)
        | some l =>
            have hl : (Sum.inr (some l) : Bool ⊕ Option ℕ) = .inr (some l) := rfl
            have hdiff := hfirst l hl
            have hfd := hσ.first_difference a ha (varOfLabel L l) hdiff.1 hdiff.2
            have hbadNe1 : a (varOfLabel L l) ≠ (1 : ZMod p) := by
              rcases hfd with ⟨_, hne⟩ | ⟨_, _, hne⟩ <;> exact hne
            have hp : 1 < p := Nat.Prime.one_lt (Fact.out : Nat.Prime p)
            have hbadValNe1 : (a (varOfLabel L l)).val ≠ 1 := by
              intro hv
              apply hbadNe1
              apply ZMod.val_injective p
              rw [hv, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
            have hbadW : (if k then w₀ else w₁) = none ∨
                ∃ v, (if k then w₀ else w₁) = some v ∧
                  v = (a (varOfLabel L l)).val := by
              cases hw : (if k then w₀ else w₁) with
              | none => exact Or.inl rfl
              | some v => exact Or.inr ⟨v, rfl, hwrel l v hl hw⟩
            have hbadWNe1 : (if k then w₀ else w₁) ≠ some 1 := by
              intro hw
              rcases hbadW with hnone | ⟨v, hv, hval⟩
              · rw [hnone] at hw
                cases hw
              · rw [hv] at hw
                cases hw
                exact hbadValNe1 hval.symm
            rcases hfd with ⟨hs, _⟩ | ⟨hs, hbadNe0, _⟩
            · have hpreferred : preferredKey a₀ a₁ (.inr (some l)) w₀ w₁ = k := by
                cases k with
                | false =>
                    have hw₀ : w₀ = some 1 := by simpa [hs] using hkw l hl
                    simp [preferredKey, hboth, hw₀]
                | true =>
                    have hw₁ : w₁ = some 1 := by simpa [hs] using hkw l hl
                    have hbadW₀Ne1 : w₀ ≠ some 1 := by simpa using hbadWNe1
                    simp [preferredKey, hboth, hbadW₀Ne1, hw₁]
              exact pairDecision_eq_preferred a₀ a₁ (.inr (some l)) w₀ w₁ u₀ u₁ k
                (σ (varOfLabel L lab)) haccepted hpreferred hku
            · have hbadValNe0 : (a (varOfLabel L l)).val ≠ 0 := by
                intro hv
                exact hbadNe0 ((ZMod.val_eq_zero _).mp hv)
              have hbadWNe0 : (if k then w₀ else w₁) ≠ some 0 := by
                intro hw
                rcases hbadW with hnone | ⟨v, hv, hval⟩
                · rw [hnone] at hw
                  cases hw
                · rw [hv] at hw
                  cases hw
                  exact hbadValNe0 hval.symm
              have hpreferred : preferredKey a₀ a₁ (.inr (some l)) w₀ w₁ = k := by
                cases k with
                | false =>
                    have hw₀ : w₀ = some 0 := by simpa [hs] using hkw l hl
                    have hbadW₁Ne1 : w₁ ≠ some 1 := by simpa using hbadWNe1
                    simp [preferredKey, hboth, hbadW₁Ne1, hw₀]
                | true =>
                    have hw₁ : w₁ = some 0 := by simpa [hs] using hkw l hl
                    have hbadW₀Ne1 : w₀ ≠ some 1 := by simpa using hbadWNe1
                    have hbadW₀Ne0 : w₀ ≠ some 0 := by simpa using hbadWNe0
                    simp [preferredKey, hboth, hbadW₀Ne1, hbadW₀Ne0, hw₁]
              exact pairDecision_eq_preferred a₀ a₁ (.inr (some l)) w₀ w₁ u₀ u₁ k
                (σ (varOfLabel L lab)) haccepted hpreferred hku
  · have hotherFalse : (if k then a₀ else a₁) = false := by
      cases h : (if k then a₀ else a₁) with
      | false => rfl
      | true => exact (hotherAccepted h).elim
    have hpreferred : preferredKey a₀ a₁ d w₀ w₁ = k := by
      cases k with
      | false =>
          have ha₀ : a₀ = true := by simpa using hk
          have ha₁ : a₁ = false := by simpa using hotherFalse
          simp [preferredKey, ha₀, ha₁]
      | true =>
          have ha₁ : a₁ = true := by simpa using hk
          have ha₀ : a₀ = false := by simpa using hotherFalse
          simp [preferredKey, ha₀, ha₁]
    exact pairDecision_eq_preferred a₀ a₁ d w₀ w₁ u₀ u₁ k
      (σ (varOfLabel L lab)) haccepted hpreferred hku

open Classical in
/-- When the selector's validity, positive-label-length, or in-range-label guard fails, both the
selector and the language answer are false on every coin word. -/
private theorem card_pairRun_ne_le_of_guard
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (hbad : x.valid = false ∨ x.labelBits = 0 ∨ 2 ^ x.labelBits ≤ lab) :
    2 ^ s * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤ 2 ^ pairCoins V E D (x, s) := by
  classical
  rcases hbad with hv | hL | hl
  · have hrun : ∀ ρ : BitString (pairCoins V E D (x, s)),
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) = false := by
      intro ρ
      simp [pairRun, hv]
    have hmem : (x, lab) ∉ LexMaxSuccinct3SAT := by
      intro hm
      change 0 < x.labelBits ∧ lab < 2 ^ x.labelBits ∧
        ∃ c : Circuit signature x.clauseBits (3 * (x.labelBits + 1)), c.code = x.code ∧
          ∃ σ, IsLexMaxSat (SuccinctVerifier.toCNF c) σ ∧
            σ (varOfLabel x.labelBits lab) = true at hm
      obtain ⟨_, _, c, hc, _, _⟩ := hm
      have hx := x.valid_eq_true_iff.mpr ⟨c, hc⟩
      rw [hv] at hx
      cases hx
    have hanswer : decide ((x, lab) ∈ LexMaxSuccinct3SAT) = false := by simp [hmem]
    have hcard : (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
          decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ρ _ => by
        simp [hrun ρ, hanswer])
    rw [hcard]
    exact Nat.zero_le _
  · have hrun : ∀ ρ : BitString (pairCoins V E D (x, s)),
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) = false := by
      intro ρ
      simp [pairRun, hL]
    have hmem : (x, lab) ∉ LexMaxSuccinct3SAT := by
      intro hm
      change 0 < x.labelBits ∧ lab < 2 ^ x.labelBits ∧ _ at hm
      omega
    have hanswer : decide ((x, lab) ∈ LexMaxSuccinct3SAT) = false := by simp [hmem]
    have hcard : (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
          decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ρ _ => by
        simp [hrun ρ, hanswer])
    rw [hcard]
    exact Nat.zero_le _
  · have hrun : ∀ ρ : BitString (pairCoins V E D (x, s)),
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) = false := by
      intro ρ
      simp [pairRun, Nat.not_lt.mpr hl]
    have hmem : (x, lab) ∉ LexMaxSuccinct3SAT := by
      intro hm
      change 0 < x.labelBits ∧ lab < 2 ^ x.labelBits ∧ _ at hm
      omega
    have hanswer : decide ((x, lab) ∈ LexMaxSuccinct3SAT) = false := by simp [hmem]
    have hcard : (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
          decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ρ _ => by
        simp [hrun ρ, hanswer])
    rw [hcard]
    exact Nat.zero_le _

open Classical in
/-- Count a bad event over two verifier blocks and arbitrary remaining coins. If every bad word
has at least one good verifier block, and each verifier accepts on at most a `2 ^ (-(s + 2))`
fraction of its block, the union bound gives the selector's `2 ^ (-s)` error bound. -/
private theorem card_filter_le_of_verifiers_sound (m r s : ℕ)
    (g₀ g₁ : List Bool → Bool) (bad : BitString (m + (m + r)) → Bool)
    (hbad : ∀ ρ, bad ρ = true →
      g₀ ((List.ofFn ρ).take m) = true ∨ g₁ (((List.ofFn ρ).drop m).take m) = true)
    (h₀ : 2 ^ (s + 2) *
      (Finset.univ.filter fun ρ : BitString m => g₀ (List.ofFn ρ) = true).card ≤ 2 ^ m)
    (h₁ : 2 ^ (s + 2) *
      (Finset.univ.filter fun ρ : BitString m => g₁ (List.ofFn ρ) = true).card ≤ 2 ^ m) :
    2 ^ s * (Finset.univ.filter fun ρ => bad ρ = true).card ≤ 2 ^ (m + (m + r)) := by
  classical
  let first : Finset (BitString (m + (m + r))) :=
    Finset.univ.filter fun ρ => g₀ ((List.ofFn ρ).take m) = true
  let second : Finset (BitString (m + (m + r))) :=
    Finset.univ.filter fun ρ => g₁ (((List.ofFn ρ).drop m).take m) = true
  let G₀ : Finset (BitString m) := Finset.univ.filter fun ρ => g₀ (List.ofFn ρ) = true
  let G₁ : Finset (BitString m) := Finset.univ.filter fun ρ => g₁ (List.ofFn ρ) = true
  have hsubset :
      (Finset.univ.filter fun ρ : BitString (m + (m + r)) => bad ρ = true) ⊆ first ∪ second := by
    intro ρ hρ
    have hρ' : bad ρ = true := (Finset.mem_filter.mp hρ).2
    rcases hbad ρ hρ' with hgood | hgood
    · exact Finset.mem_union_left second (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    · exact Finset.mem_union_right first (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
  have hcard :
      (Finset.univ.filter (fun ρ : BitString (m + (m + r)) => bad ρ = true)).card ≤
        first.card + second.card := by
    calc
      (Finset.univ.filter (fun ρ : BitString (m + (m + r)) => bad ρ = true)).card ≤
          (first ∪ second).card := Finset.card_le_card hsubset
      _ ≤ first.card + second.card := Finset.card_union_le _ _
  have hfirst : first.card = 2 ^ (m + r) * G₀.card := by
    dsimp [first, G₀]
    have h := BitString.card_filter_take (k := m) (K := m + (m + r)) (by omega)
      (fun bits => g₀ bits = true)
    have hexp : m + (m + r) - m = m + r := by omega
    simpa only [hexp] using h
  have hsecondPrefix :
      (Finset.univ.filter fun ρ : BitString (m + m) =>
        g₁ ((List.ofFn ρ).drop m) = true).card = 2 ^ m * G₁.card := by
    have hfilter :
        (Finset.univ.filter fun ρ : BitString (m + m) =>
          g₁ ((List.ofFn ρ).drop m) = true) =
        (Finset.univ.filter fun ρ : BitString (m + m) =>
          (fun (_ : List Bool) (v : List Bool) => g₁ v)
            ((List.ofFn ρ).take m) ((List.ofFn ρ).drop m) = true) := by
      ext ρ
      simp
    rw [hfilter, BitString.card_filter_ofFn_add m m (fun _ v => g₁ v = true)]
    simp [G₁, Fintype.card_bool, Fintype.card_fin]
  have hsecond : second.card = 2 ^ (m + r) * G₁.card := by
    let pre : Finset (BitString (m + m)) :=
      Finset.univ.filter fun ρ => g₁ ((List.ofFn ρ).drop m) = true
    have h := BitString.card_filter_take (k := m + m) (K := m + (m + r)) (by omega)
      (fun w => g₁ (w.drop m) = true)
    have hsub : m + (m + r) - (m + m) = r := by omega
    have hcount :
        (Finset.univ.filter fun ρ : BitString (m + (m + r)) =>
          g₁ (((List.ofFn ρ).take (m + m)).drop m) = true).card = 2 ^ r * pre.card := by
      simpa only [hsub, pre] using h
    have hevent :
        (Finset.univ.filter fun ρ : BitString (m + (m + r)) =>
          g₁ (((List.ofFn ρ).drop m).take m) = true) =
        (Finset.univ.filter fun ρ : BitString (m + (m + r)) =>
          g₁ (((List.ofFn ρ).take (m + m)).drop m) = true) := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.take_drop]
    have hpre : pre.card = 2 ^ m * G₁.card := by
      simpa only [pre] using hsecondPrefix
    calc
      second.card =
          (Finset.univ.filter fun ρ : BitString (m + (m + r)) =>
            g₁ (((List.ofFn ρ).take (m + m)).drop m) = true).card := by
        simpa [second] using congrArg Finset.card hevent
      _ = 2 ^ r * pre.card := hcount
      _ = 2 ^ r * (2 ^ m * G₁.card) := by rw [hpre]
      _ = 2 ^ (m + r) * G₁.card := by rw [Nat.pow_add]; ring
  have h0scaled : 4 * (2 ^ s * first.card) ≤ 2 ^ (m + (m + r)) := by
    rw [hfirst]
    have hp : 2 ^ (s + 2) = 2 ^ s * 4 := by simp [Nat.pow_add]
    calc
      4 * (2 ^ s * (2 ^ (m + r) * G₀.card)) =
          (2 ^ (s + 2) * G₀.card) * 2 ^ (m + r) := by rw [hp]; ring
      _ ≤ 2 ^ m * 2 ^ (m + r) := Nat.mul_le_mul_right _ h₀
      _ = 2 ^ (m + (m + r)) := by rw [← Nat.pow_add]
  have h1scaled : 4 * (2 ^ s * second.card) ≤ 2 ^ (m + (m + r)) := by
    rw [hsecond]
    have hp : 2 ^ (s + 2) = 2 ^ s * 4 := by simp [Nat.pow_add]
    calc
      4 * (2 ^ s * (2 ^ (m + r) * G₁.card)) =
          (2 ^ (s + 2) * G₁.card) * 2 ^ (m + r) := by rw [hp]; ring
      _ ≤ 2 ^ m * 2 ^ (m + r) := Nat.mul_le_mul_right _ h₁
      _ = 2 ^ (m + (m + r)) := by rw [← Nat.pow_add]
  have hsum : 4 * (2 ^ s * first.card + 2 ^ s * second.card) ≤
      2 * 2 ^ (m + (m + r)) := by
    calc
      4 * (2 ^ s * first.card + 2 ^ s * second.card) =
          4 * (2 ^ s * first.card) + 4 * (2 ^ s * second.card) := by ring
      _ ≤ 2 ^ (m + (m + r)) + 2 ^ (m + (m + r)) := Nat.add_le_add h0scaled h1scaled
      _ = 2 * 2 ^ (m + (m + r)) := by omega
  have hsum' : 2 ^ s * first.card + 2 ^ s * second.card ≤ 2 ^ (m + (m + r)) := by omega
  calc
    2 ^ s * (Finset.univ.filter (fun ρ : BitString (m + (m + r)) => bad ρ = true)).card ≤
        2 ^ s * (first.card + second.card) :=
      Nat.mul_le_mul_left _ hcard
    _ = 2 ^ s * first.card + 2 ^ s * second.card := by rw [Nat.mul_add]
    _ ≤ 2 ^ (m + (m + r)) := hsum'

open Classical in
/-- On an unsatisfiable instance, a wrong selector answer requires at least one of the two
verifiers to accept. The verifier soundness bound controls these two acceptance events. -/
private theorem card_pairRun_ne_le_of_unsat
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (hL : 0 < x.labelBits) (hlab : lab < 2 ^ x.labelBits)
    (hunsat : x ∉ Succinct3SAT) :
    2 ^ s * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤ 2 ^ pairCoins V E D (x, s) := by
  classical
  let m := V.coins (x, s + 2)
  let r := D.coins (x, s + 2) + 4 * E.coins (x, s + 2)
  let g₀ : List Bool → Bool := fun bits => V.proc.run B ((x, s + 2, c₀), bits)
  let g₁ : List Bool → Bool := fun bits => V.proc.run B ((x, s + 2, c₁), bits)
  let bad : BitString (m + (m + r)) → Bool := fun ρ =>
    decide (pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
      decide ((x, lab) ∈ LexMaxSuccinct3SAT))
  have hanswer : decide ((x, lab) ∈ LexMaxSuccinct3SAT) = false := by
    apply decide_eq_false
    intro hmem
    exact hunsat (mem_succinct3SAT_of_mem_lexMaxSuccinct3SAT hmem)
  have hunsatProb (c : List Bool) :
      acceptProb (proofRound x) (Prover.ofProof (keyProof P B x c)) ≤
        1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ := by
    apply acceptProb_proofRound_le
    intro h
    exact hunsat h.1
  have h₀ : 2 ^ (s + 2) *
      (Finset.univ.filter fun ρ : BitString m => g₀ (List.ofFn ρ) = true).card ≤ 2 ^ m := by
    simpa [m, g₀] using V.sound B x (s + 2) c₀ (hunsatProb c₀)
  have h₁ : 2 ^ (s + 2) *
      (Finset.univ.filter fun ρ : BitString m => g₁ (List.ofFn ρ) = true).card ≤ 2 ^ m := by
    simpa [m, g₁] using V.sound B x (s + 2) c₁ (hunsatProb c₁)
  have hbad : ∀ ρ : BitString (m + (m + r)), bad ρ = true →
      g₀ ((List.ofFn ρ).take m) = true ∨
        g₁ (((List.ofFn ρ).drop m).take m) = true := by
    intro ρ hρ
    have hrun : pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) = true := by
      dsimp [bad] at hρ
      rw [hanswer] at hρ
      simp only [decide_eq_true_eq] at hρ
      cases h : pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) <;> simp_all
    cases h₀ : V.proc.run B ((x, s + 2, c₀), (List.ofFn ρ).take m) <;>
      cases h₁ : V.proc.run B ((x, s + 2, c₁), ((List.ofFn ρ).drop m).take m) <;>
      simp_all [pairRun, pairDecision, g₀, g₁, m]
  have hcount := card_filter_le_of_verifiers_sound
    (m := m) (r := r) (s := s) (g₀ := g₀) (g₁ := g₁) (bad := bad) hbad h₀ h₁
  have hlen : pairCoins V E D (x, s) = m + (m + r) := by
    simp [pairCoins, m, r, Nat.two_mul, Nat.add_assoc]
  rw [hlen]
  simpa [bad, hanswer] using hcount

open Classical in
/-- Count words of coins by an event on either of the two aligned verifier blocks. -/
private theorem card_filter_drop_take_block
    {m n : ℕ} (hn : 2 * m ≤ n) (j : ℕ) (hj : j = 0 ∨ j = m)
    (G : List Bool → Prop) [DecidablePred G] :
    (Finset.univ.filter fun ρ : BitString n =>
      G (((List.ofFn ρ).drop j).take m)).card =
        2 ^ (n - m) * (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card := by
  classical
  rcases hj with hj0 | hjm
  · subst j
    have hm : m ≤ n := by omega
    simpa only [List.drop_zero] using BitString.card_filter_take (k := m) (K := n) hm G
  · subst j
    have hsplit := BitString.card_filter_take_drop (m := n) (a := m) (by omega)
      (fun _ => True) (fun u => G (u.take m))
    have hsuffix := BitString.card_filter_take (k := m) (K := n - m) (by omega) G
    have hprefix :
        (Finset.univ.filter fun u : BitString m => True).card = 2 ^ m := by
      simp
    have hsplit' :
        (Finset.univ.filter fun ρ : BitString n =>
          G (((List.ofFn ρ).drop m).take m)).card =
        (Finset.univ.filter fun u : BitString m => True).card *
          (Finset.univ.filter fun v : BitString (n - m) =>
            G ((List.ofFn v).take m)).card := by
      simpa only [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
        true_and, List.take_left'] using hsplit
    rw [hsuffix, hprefix] at hsplit'
    calc
      _ = 2 ^ m * (2 ^ ((n - m) - m) *
          (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card) := hsplit'
      _ = 2 ^ (n - m) *
          (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card := by
        calc
          _ = (2 ^ m * 2 ^ ((n - m) - m)) *
              (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card := by ring
          _ = 2 ^ (m + ((n - m) - m)) *
              (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card := by
            rw [← Nat.pow_add]
          _ = 2 ^ (n - m) *
              (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card := by
            have hexp : m + ((n - m) - m) = n - m := by omega
            rw [hexp]

open Classical in
/-- The point evaluator's field encoding of a label is `labelPoint`. -/
private theorem labelPoint_eq_ofFn_bitPoint_val
    {L p : ℕ} [Fact p.Prime] (lab : ℕ) :
    labelPoint L lab = List.ofFn (fun j : Fin L =>
      (bitPoint (R := ZMod p) (varOfLabel L lab) j).val) := by
  have hp : 1 < p := Nat.Prime.one_lt (Fact.out : Nat.Prime p)
  unfold labelPoint
  congr 1
  funext j
  cases hbit : lab.testBit j <;>
    simp [hbit, bitPoint, varOfLabel, bitVal, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hp]

private theorem eval_bitPoint_val_eq_ite
    {L p : ℕ} [Fact p.Prime]
    (A : MvPolynomial (Fin L) (ZMod p)) (σ : BitString L → Bool)
    (hAbool : ∀ b : BitString L,
      MvPolynomial.eval (bitPoint (R := ZMod p) b) A = if σ b then 1 else 0)
    (lab : ℕ) :
    (MvPolynomial.eval
      (bitPoint (R := ZMod p) (varOfLabel L lab)) A).val =
        if σ (varOfLabel L lab) then 1 else 0 := by
  rw [hAbool (varOfLabel L lab)]
  cases hs : σ (varOfLabel L lab) <;>
    simp [ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.Prime.one_lt (Fact.out : Nat.Prime p))]

private theorem proc_run_eq_some_of_exactCorrection
    (E : PointEvaluator P) (B : Set (List Bool)) (x : Succinct3CNFInstance)
    (s : ℕ) (c : List Bool) (p : ℕ) [Fact p.Prime]
    (hp : p = bertrandPrime x.fieldBound)
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hcorr : ExactCorrection (keyProof P B x c) A)
    (b : BitString x.labelBits) (v : ℕ)
    (hval : (MvPolynomial.eval (bitPoint b) A).val = v)
    (r : BitString (E.coins (x, s))) :
    E.proc.run B ((x, s, c,
      List.ofFn fun j => (bitPoint (R := ZMod p) b j).val), List.ofFn r) =
      some v := by
  have h := E.exact B x s c p hp A hcorr (bitPoint b) r
  rw [hval] at h
  exact h

open Classical in
/-- With the honest key accepted and its label evaluation exact, refusing the other verifier
makes the selector return the lexicographically maximal assignment at that label. -/
private theorem pairRun_eq_decide_of_rejected
    {h : List Bool × List Bool → Bool} (hh : IsLexMaxProof h q)
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool)
    (hk : if k then IsHonestKey (packedProof P h) P.lam B x c₁
      else IsHonestKey (packedProof P h) P.lam B x c₀)
    (hL : 0 < x.labelBits) (hlab : lab < 2 ^ x.labelBits)
    (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))) (hc : c.code = x.code)
    (σ : BitString x.labelBits → Bool)
    (hσ : IsLexMaxSat (SuccinctVerifier.toCNF c) σ)
    (ρ : BitString (pairCoins V E D (x, s)))
    (hotherRejects : V.proc.run B ((x, s + 2, if k then c₀ else c₁),
      (List.ofFn ρ).drop (if k then 0 else V.coins (x, s + 2)) |>.take
        (V.coins (x, s + 2))) = false) :
    pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) =
      decide ((x, lab) ∈ LexMaxSuccinct3SAT) := by
  let p := bertrandPrime x.fieldBound
  have hp : p = bertrandPrime x.fieldBound := rfl
  let _ : Fact p.Prime := ⟨(bertrandPrime_spec x.fieldBound_pos.ne').1⟩
  obtain ⟨A, hAmem, hAbool, hzero, hround, _hpoint, hcorr⟩ :=
    hh x c hc hL σ hσ p hp
  have hgood : IsHonestKey (packedProof P h) P.lam B x (if k then c₁ else c₀) := by
    cases k <;> simpa using hk
  have hkeyeq := keyProof_eq_of_honest P B x (if k then c₁ else c₀) hzero hgood
  have hroundGood : acceptProb (proofRound x)
      (Prover.ofProof (keyProof P B x (if k then c₁ else c₀))) = 1 := by
    rw [hkeyeq]
    exact hround
  have hcorrGood : ExactCorrection
      (keyProof P B x (if k then c₁ else c₀)) A := by
    rw [hkeyeq]
    exact hcorr
  have hvalid : x.valid = true := x.valid_eq_true_iff.mpr ⟨c, hc⟩
  have hmem : (x, lab) ∈ LexMaxSuccinct3SAT ↔
      σ (varOfLabel x.labelBits lab) = true := by
    unfold LexMaxSuccinct3SAT
    constructor
    · rintro ⟨_, _, c', hc', σ', hσ', hσ'lab⟩
      have hceq : c' = c := Circuit.code_injective (hc'.trans hc.symm)
      subst c'
      have hσeq : σ' = σ := (hσ.eq hσ').symm
      simpa [hσeq] using hσ'lab
    · intro hσlab
      exact ⟨hL, hlab, c, hc, σ, hσ, hσlab⟩
  have hanswer : decide ((x, lab) ∈ LexMaxSuccinct3SAT) =
      σ (varOfLabel x.labelBits lab) := by
    cases hs : σ (varOfLabel x.labelBits lab) <;> simp [hmem, hs]
  let mV := V.coins (x, s + 2)
  let mD := D.coins (x, s + 2)
  let mE := E.coins (x, s + 2)
  let e := 2 * mV + mD
  let total := pairCoins V E D (x, s)
  have htotal : 2 * mV ≤ total := by
    simp [total, pairCoins, mV]
    omega
  have hgoodVerifier (r : BitString mV) :
      V.proc.run B ((x, s + 2, if k then c₁ else c₀), List.ofFn r) = true :=
    V.complete B x (s + 2) (if k then c₁ else c₀) hroundGood r
  have hlabelPoint := labelPoint_eq_ofFn_bitPoint_val
    (L := x.labelBits) (p := p) lab
  have hgoodLabelEval (r : BitString mE) :
      E.proc.run B ((x, s + 2, if k then c₁ else c₀, labelPoint x.labelBits lab),
        List.ofFn r) = some (if σ (varOfLabel x.labelBits lab) then 1 else 0) := by
    rw [hlabelPoint]
    have hval := eval_bitPoint_val_eq_ite A σ hAbool lab
    exact proc_run_eq_some_of_exactCorrection E B x (s + 2)
      (if k then c₁ else c₀) p hp A hcorrGood (varOfLabel x.labelBits lab)
      (if σ (varOfLabel x.labelBits lab) then 1 else 0) hval r
  have hrun : ∀ ρ : BitString total,
      V.proc.run B ((x, s + 2, if k then c₀ else c₁),
        (List.ofFn ρ).drop (if k then 0 else mV) |>.take mV) = false →
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) =
        decide ((x, lab) ∈ LexMaxSuccinct3SAT) := by
    intro ρ hreject
    have hgoodBlock : V.proc.run B ((x, s + 2, if k then c₁ else c₀),
        (List.ofFn ρ).drop (if k then mV else 0) |>.take mV) = true := by
      have hoff : (if k then mV else 0) + mV ≤ total := by
        cases k with
        | false => simp; omega
        | true => simpa [Nat.two_mul] using htotal
      have hlen : (((List.ofFn ρ).drop (if k then mV else 0)).take mV).length = mV := by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      let r : BitString mV := BitString.ofList mV
        (((List.ofFn ρ).drop (if k then mV else 0)).take mV)
      have hr : List.ofFn r = ((List.ofFn ρ).drop (if k then mV else 0)).take mV :=
        BitString.ofFn_ofList hlen
      simpa [hr] using hgoodVerifier r
    let mV' := V.coins (x, s + 2)
    let mD' := D.coins (x, s + 2)
    let mE' := E.coins (x, s + 2)
    let e' := 2 * mV' + mD'
    let d := Id.run (OracleComp.interpret (m := Id) (languageOracle B)
      (D.program ((x, s + 2, c₀, c₁), (List.ofFn ρ).drop (2 * mV') |>.take mD')))
    let w₀ := E.proc.run B ((x, s + 2, c₀,
      labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)),
      (List.ofFn ρ).drop e' |>.take mE')
    let w₁ := E.proc.run B ((x, s + 2, c₁,
      labelPoint x.labelBits (match d with | .inr (some l) => l | _ => 0)),
      (List.ofFn ρ).drop (e' + mE') |>.take mE')
    let u₀ := E.proc.run B ((x, s + 2, c₀, labelPoint x.labelBits lab),
      (List.ofFn ρ).drop (e' + 2 * mE') |>.take mE')
    let u₁ := E.proc.run B ((x, s + 2, c₁, labelPoint x.labelBits lab),
      (List.ofFn ρ).drop (e' + 3 * mE') |>.take mE')
    let a₀ := V.proc.run B ((x, s + 2, c₀), (List.ofFn ρ).take mV')
    let a₁ := V.proc.run B ((x, s + 2, c₁), (List.ofFn ρ).drop mV' |>.take mV')
    have hoff₀ : e' + 2 * mE' + mE' ≤ total := by
      simp [e', total, pairCoins, mV', mD', mE']
      omega
    have hoff₁ : e' + 3 * mE' + mE' ≤ total := by
      simp [e', total, pairCoins, mV', mD', mE']
      omega
    have hlen₀ : (((List.ofFn ρ).drop (e' + 2 * mE')).take mE').length = mE' := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    have hlen₁ : (((List.ofFn ρ).drop (e' + 3 * mE')).take mE').length = mE' := by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    have hgoodEvalBlock (words : List Bool) (hw : words.length = mE') :
        E.proc.run B ((x, s + 2, if k then c₁ else c₀,
          labelPoint x.labelBits lab), words) =
          some (if σ (varOfLabel x.labelBits lab) then 1 else 0) := by
      let r : BitString mE' := BitString.ofList mE' words
      have hr : List.ofFn r = words := BitString.ofFn_ofList hw
      simpa [hr, mE'] using hgoodLabelEval r
    have hgoodU : (if k then u₁ else u₀) =
        some (if σ (varOfLabel x.labelBits lab) then 1 else 0) := by
      cases k with
      | false =>
          simpa [u₀, e', mE'] using hgoodEvalBlock
            (((List.ofFn ρ).drop (e' + 2 * mE')).take mE') hlen₀
      | true =>
          simpa [u₁, e', mE'] using hgoodEvalBlock
            (((List.ofFn ρ).drop (e' + 3 * mE')).take mE') hlen₁
    have haccepted : (a₀ || a₁) = true := by
      cases k with
      | false =>
          have hgoodA : a₀ = true := by simpa [a₀, mV', mV] using hgoodBlock
          have hbadA : a₁ = false := by simpa [a₁, mV', mV] using hreject
          simp [hgoodA, hbadA]
      | true =>
          have hgoodA : a₁ = true := by simpa [a₁, mV', mV] using hgoodBlock
          have hbadA : a₀ = false := by simpa [a₀, mV', mV] using hreject
          simp [hgoodA, hbadA]
    have hpreferred : preferredKey
        a₀ a₁ d w₀ w₁ = k := by
      cases k with
      | false =>
          have hgoodA : a₀ = true := by simpa [a₀, mV', mV] using hgoodBlock
          have hbadA : a₁ = false := by simpa [a₁, mV', mV] using hreject
          simp [preferredKey, hgoodA, hbadA]
      | true =>
          have hgoodA : a₁ = true := by simpa [a₁, mV', mV] using hgoodBlock
          have hbadA : a₀ = false := by simpa [a₀, mV', mV] using hreject
          simp [preferredKey, hgoodA, hbadA]
    have hdecision := pairDecision_eq_preferred
      a₀ a₁ d w₀ w₁ u₀ u₁ k (σ (varOfLabel x.labelBits lab))
      haccepted hpreferred hgoodU
    unfold pairRun
    simp only [hvalid, hL, hlab, decide_true, Bool.true_and]
    rw [hanswer]
    change pairDecision a₀ a₁ d w₀ w₁ u₀ u₁ = σ (varOfLabel x.labelBits lab)
    exact hdecision
  exact hrun ρ hotherRejects

open Classical in
/-- On a satisfiable instance, if the other key's proof is rejected by the round with the
verifier's soundness gap, its verifier accepts on only a small coin block; outside that event the
honest key decides the answer. -/
private theorem card_pairRun_ne_le_of_rejected
    {h : List Bool × List Bool → Bool} (hh : IsLexMaxProof h q)
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool)
    (hk : if k then IsHonestKey (packedProof P h) P.lam B x c₁
      else IsHonestKey (packedProof P h) P.lam B x c₀)
    (hL : 0 < x.labelBits) (hlab : lab < 2 ^ x.labelBits)
    (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))) (hc : c.code = x.code)
    (σ : BitString x.labelBits → Bool)
    (hσ : IsLexMaxSat (SuccinctVerifier.toCNF c) σ)
    (hacc : acceptProb (proofRound x)
      (Prover.ofProof (keyProof P B x (if k then c₀ else c₁))) ≤
        1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹) :
    2 ^ s * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤ 2 ^ pairCoins V E D (x, s) := by
  let mV := V.coins (x, s + 2)
  let total := pairCoins V E D (x, s)
  have htotal : 2 * mV ≤ total := by
    simp [total, pairCoins, mV]
    omega
  have hblockSound := V.sound B x (s + 2) (if k then c₀ else c₁) hacc
  let G : List Bool → Prop := fun words =>
    V.proc.run B ((x, s + 2, if k then c₀ else c₁), words) = true
  have hbadBlockCount : 2 ^ (s + 2) *
      (Finset.univ.filter fun r : BitString mV => G (List.ofFn r)).card ≤ 2 ^ mV := by
    simpa [G, mV] using hblockSound
  let j := if k then 0 else mV
  have hj : j = 0 ∨ j = mV := by
    dsimp [j]
    cases k <;> simp
  have hblockCount := card_filter_drop_take_block htotal j hj G
  have hcorrect : ∀ ρ : BitString total,
      V.proc.run B ((x, s + 2, if k then c₀ else c₁),
        (List.ofFn ρ).drop j |>.take mV) = false →
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) =
        decide ((x, lab) ∈ LexMaxSuccinct3SAT) := by
    intro ρ hreject
    have hreject' : V.proc.run B ((x, s + 2, if k then c₀ else c₁),
        (List.ofFn ρ).drop (if k then 0 else mV) |>.take mV) = false := by
      simpa [j] using hreject
    exact pairRun_eq_decide_of_rejected hh V E D B x lab s c₀ c₁ k hk
      hL hlab c hc σ hσ ρ hreject'
  have hsubset :
      (Finset.univ.filter fun ρ : BitString total =>
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
          decide ((x, lab) ∈ LexMaxSuccinct3SAT)) ⊆
      (Finset.univ.filter fun ρ : BitString total =>
        G (((List.ofFn ρ).drop j).take mV)) := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    by_contra hnot
    have hreject : V.proc.run B ((x, s + 2, if k then c₀ else c₁),
        (List.ofFn ρ).drop j |>.take mV) = false := by
      have hne : V.proc.run B ((x, s + 2, if k then c₀ else c₁),
          (List.ofFn ρ).drop j |>.take mV) ≠ true := by simpa [G] using hnot
      cases hrun : V.proc.run B ((x, s + 2, if k then c₀ else c₁),
          (List.ofFn ρ).drop j |>.take mV) <;> simp_all
    exact hρ (hcorrect ρ hreject)
  have hcard := Finset.card_le_card hsubset
  have hscaled : 2 ^ s *
      (Finset.univ.filter fun ρ : BitString total =>
        G (((List.ofFn ρ).drop j).take mV)).card ≤ 2 ^ total := by
    rw [hblockCount]
    have hpow : 2 ^ s ≤ 2 ^ (s + 2) := by
      calc
        2 ^ s = 2 ^ s * 1 := by simp
        _ ≤ 2 ^ s * 2 ^ 2 := Nat.mul_le_mul_left _ (by norm_num)
        _ = 2 ^ (s + 2) := by rw [← Nat.pow_add]
    calc
      _ ≤ 2 ^ (s + 2) *
          (2 ^ (total - mV) * (Finset.univ.filter fun r : BitString mV =>
            G (List.ofFn r)).card) := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (total - mV) *
          (2 ^ (s + 2) * (Finset.univ.filter fun r : BitString mV =>
            G (List.ofFn r)).card) := by ring
      _ ≤ 2 ^ (total - mV) * 2 ^ mV := Nat.mul_le_mul_left _ hbadBlockCount
      _ = 2 ^ total := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : mV ≤ total)]
  calc
    _ ≤ 2 ^ s *
        (Finset.univ.filter fun ρ : BitString total =>
          G (((List.ofFn ρ).drop j).take mV)).card := Nat.mul_le_mul_left _ hcard
    _ ≤ 2 ^ total := hscaled
    _ = 2 ^ pairCoins V E D (x, s) := rfl

open Classical in
/-- The three events that can spoil correctness are an incorrect difference search or an
incorrect returned value of the other key at the found or queried label. Evaluator refusals are
not counted as errors. -/
private noncomputable def pairRunBadEvents
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool) (p : ℕ) [Fact p.Prime]
    (A₀ A₁ : MvPolynomial (Fin x.labelBits) (ZMod p))
    (ρ : BitString (pairCoins V E D (x, s))) : Prop :=
  let r := List.ofFn ρ
  let mV := V.coins (x, s + 2)
  let mD := D.coins (x, s + 2)
  let mE := E.coins (x, s + 2)
  let d := OracleComp.interpret (m := Id) (languageOracle B)
    (D.program ((x, s + 2, c₀, c₁), (r.drop (2 * mV)).take mD))
  let ℓ := match d with | .inr (some l) => l | _ => 0
  let z := labelPoint x.labelBits ℓ
  let y := labelPoint x.labelBits lab
  let base := 2 * mV + mD
  let w := if k then
      E.proc.run B ((x, s + 2, c₀, z), (r.drop base).take mE)
    else
      E.proc.run B ((x, s + 2, c₁, z), (r.drop (base + mE)).take mE)
  let u := if k then
      E.proc.run B ((x, s + 2, c₀, y), (r.drop (base + 2 * mE)).take mE)
    else
      E.proc.run B ((x, s + 2, c₁, y), (r.drop (base + 3 * mE)).take mE)
  ¬DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ d ∨
      (∃ v, w = some v ∧ v ≠
        (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ℓ)) (if k then A₀ else A₁)).val) ∨
      (∃ v, u = some v ∧ v ≠
        (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) (if k then A₀ else A₁)).val)

open Classical in
/-- For fixed coins, when the difference search is correct and neither returned value of the
other key is wrong, the honest key and the first-difference decision rule return the language
answer. -/
private theorem pairRun_eq_decide_of_not_badEvents
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool) (k : Bool)
    (hL : 0 < x.labelBits) (hlab : lab < 2 ^ x.labelBits)
    (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))) (hc : c.code = x.code)
    (σ : BitString x.labelBits → Bool) (hσ : IsLexMaxSat (SuccinctVerifier.toCNF c) σ)
    (p : ℕ) [Fact p.Prime] (hp : p = bertrandPrime x.fieldBound)
    (Aₕ : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hAₕ : ∀ b : BitString x.labelBits,
      MvPolynomial.eval (bitPoint b) Aₕ = if σ b then 1 else 0)
    (hExact : ExactCorrection (keyProof P B x (if k then c₁ else c₀)) Aₕ)
    (hAccept : acceptProb (proofRound x)
      (Prover.ofProof (keyProof P B x (if k then c₁ else c₀))) = 1)
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hAsat : (SuccinctVerifier.toCNF c).eval
      (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) = true)
    (ρ : BitString (pairCoins V E D (x, s)))
    (hgood : ¬pairRunBadEvents
      V E D B x lab s c₀ c₁ k p (if k then A else Aₕ) (if k then Aₕ else A) ρ) :
    pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) =
      decide ((x, lab) ∈ LexMaxSuccinct3SAT) := by
  classical
  let mV := V.coins (x, s + 2)
  let mD := D.coins (x, s + 2)
  let mE := E.coins (x, s + 2)
  let total := pairCoins V E D (x, s)
  let r := List.ofFn ρ
  let e := 2 * mV + mD
  let d := OracleComp.interpret (m := Id) (languageOracle B)
    (D.program ((x, s + 2, c₀, c₁), (r.drop (2 * mV)).take mD))
  let ℓ := match d with | .inr (some l) => l | _ => 0
  let z := labelPoint x.labelBits ℓ
  let y := labelPoint x.labelBits lab
  let a₀ := V.proc.run B ((x, s + 2, c₀), r.take mV)
  let a₁ := V.proc.run B ((x, s + 2, c₁), (r.drop mV).take mV)
  let w₀ := E.proc.run B ((x, s + 2, c₀, z), (r.drop e).take mE)
  let w₁ := E.proc.run B ((x, s + 2, c₁, z), (r.drop (e + mE)).take mE)
  let u₀ := E.proc.run B ((x, s + 2, c₀, y), (r.drop (e + 2 * mE)).take mE)
  let u₁ := E.proc.run B ((x, s + 2, c₁, y), (r.drop (e + 3 * mE)).take mE)
  let A₀ := if k then A else Aₕ
  let A₁ := if k then Aₕ else A
  let otherW := if k then w₀ else w₁
  let otherU := if k then u₀ else u₁
  let honestKey := if k then c₁ else c₀
  let a : BitString x.labelBits → ZMod p := fun b => MvPolynomial.eval (bitPoint b) A
  have htotal : total = 2 * mV + mD + 4 * mE := by
    simp [total, pairCoins, mV, mD, mE]
  have hslice (off len : ℕ) (hoff : off + len ≤ total) :
      ((r.drop off).take len).length = len := by
    simp only [r, List.length_take, List.length_drop, List.length_ofFn]
    omega
  have hlenV₀ : (r.take mV).length = mV := by
    simpa using hslice 0 mV (by rw [htotal]; omega)
  have hlenV₁ : ((r.drop mV).take mV).length = mV :=
    hslice mV mV (by rw [htotal]; omega)
  have hlenE₀ : ((r.drop e).take mE).length = mE := by
    apply hslice
    simp only [e, htotal]
    omega
  have hlenE₁ : ((r.drop (e + mE)).take mE).length = mE := by
    apply hslice
    simp only [e, htotal]
    omega
  have hlenE₂ : ((r.drop (e + 2 * mE)).take mE).length = mE := by
    apply hslice
    simp only [e, htotal]
    omega
  have hlenE₃ : ((r.drop (e + 3 * mE)).take mE).length = mE := by
    apply hslice
    simp only [e, htotal]
    omega
  have hhonestV : (if k then a₁ else a₀) = true := by
    let words := if k then (r.drop mV).take mV else r.take mV
    have hwords : words.length = mV := by
      cases k <;> simp [words, hlenV₀, hlenV₁]
    let coins : BitString mV := BitString.ofList mV words
    have hcoins : List.ofFn coins = words := BitString.ofFn_ofList hwords
    have hcomplete := V.complete B x (s + 2) honestKey hAccept coins
    rw [hcoins] at hcomplete
    cases k <;> simpa [words, honestKey, a₀, a₁, r, mV] using hcomplete
  have hEval (b : BitString x.labelBits) (words : List Bool)
      (hw : words.length = mE) :
      E.proc.run B ((x, s + 2, honestKey,
        List.ofFn fun j => (bitPoint (R := ZMod p) b j).val), words) =
        some (MvPolynomial.eval (bitPoint b) Aₕ).val := by
    let coins : BitString mE := BitString.ofList mE words
    have hcoins : List.ofFn coins = words := BitString.ofFn_ofList hw
    have hexact := E.exact B x (s + 2) honestKey p hp Aₕ hExact (bitPoint b) coins
    rw [hcoins] at hexact
    exact hexact
  have hlabelPoint (l : ℕ) : labelPoint x.labelBits l =
      List.ofFn (fun j : Fin x.labelBits =>
        (bitPoint (R := ZMod p) (varOfLabel x.labelBits l) j).val) :=
    labelPoint_eq_ofFn_bitPoint_val l
  have hval (l : ℕ) :
      (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) Aₕ).val =
        if σ (varOfLabel x.labelBits l) then 1 else 0 :=
    eval_bitPoint_val_eq_ite Aₕ σ hAₕ l
  have hhonestAtLabel (words : List Bool) (hw : words.length = mE) :
      E.proc.run B ((x, s + 2, honestKey, y), words) =
        some (if σ (varOfLabel x.labelBits lab) then 1 else 0) := by
    change E.proc.run B ((x, s + 2, honestKey, labelPoint x.labelBits lab), words) = _
    rw [hlabelPoint lab, ← hval lab]
    exact hEval (varOfLabel x.labelBits lab) words hw
  have hhonestAtFound (l : ℕ) (words : List Bool) (hw : words.length = mE) :
      E.proc.run B ((x, s + 2, honestKey, labelPoint x.labelBits l), words) =
        some (if σ (varOfLabel x.labelBits l) then 1 else 0) := by
    rw [hlabelPoint l, ← hval l]
    exact hEval (varOfLabel x.labelBits l) words hw
  have hgoodExpanded :
      DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ d ∧
        (∀ v, otherW = some v → v =
          (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ℓ)) A).val) ∧
        (∀ v, otherU = some v → v =
          (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) A).val) := by
    cases k <;> simpa [pairRunBadEvents, r, mV, mD,
      mE, d, ℓ, z, y, e, A₀, A₁, otherW, otherU] using hgood
  have hDiff : DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁) A₀ A₁ d :=
    hgoodExpanded.1
  have hotherW : ∀ v, otherW = some v →
      v = (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ℓ)) A).val :=
    hgoodExpanded.2.1
  have hotherU : ∀ v, otherU = some v →
      v = (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) A).val :=
    hgoodExpanded.2.2
  have hkw : ∀ l, d = .inr (some l) →
      (if k then w₁ else w₀) = some (if σ (varOfLabel x.labelBits l) then 1 else 0) := by
    intro l hd
    cases k with
    | false =>
        have hvalW := hhonestAtFound l ((r.drop e).take mE) hlenE₀
        simpa [honestKey, w₀, z, ℓ, d, e, mV, mD, mE, hd] using hvalW
    | true =>
        have hvalW := hhonestAtFound l ((r.drop (e + mE)).take mE) hlenE₁
        simpa [honestKey, w₁, z, ℓ, d, e, mV, mD, mE, hd] using hvalW
  have hku : (if k then u₁ else u₀) =
      some (if σ (varOfLabel x.labelBits lab) then 1 else 0) := by
    cases k with
    | false =>
        have hvalU := hhonestAtLabel ((r.drop (e + 2 * mE)).take mE) hlenE₂
        simpa [honestKey, u₀, y, e, mV, mD, mE] using hvalU
    | true =>
        have hvalU := hhonestAtLabel ((r.drop (e + 3 * mE)).take mE) hlenE₃
        simpa [honestKey, u₁, y, e, mV, mD, mE] using hvalU
  have hsat : (SuccinctVerifier.toCNF c).eval
      (fun b => decide (a b = 1)) = true := by
    simpa [a] using hAsat
  have hother : (if k then a₀ else a₁) = true →
      (∀ b, d = .inl b → b = !k) ∧
      (d = .inr none → ∀ v, a v = if σ v then 1 else 0) ∧
      (∀ l, d = .inr (some l) →
        a (varOfLabel x.labelBits l) ≠
          (if σ (varOfLabel x.labelBits l) then 1 else 0) ∧
          ∀ u, VarLT u (varOfLabel x.labelBits l) → a u = if σ u then 1 else 0) ∧
      (∀ l v, d = .inr (some l) → (if k then w₀ else w₁) = some v →
        v = (a (varOfLabel x.labelBits l)).val) ∧
      ∀ v, (if k then u₀ else u₁) = some v → v = (a (varOfLabel x.labelBits lab)).val := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hd
      have hnotExact : ¬ExactCorrection
          (keyProof P B x (if b then c₁ else c₀)) (if b then A₁ else A₀) := by
        cases b with
        | false =>
            have hDiff' := hDiff
            rw [hd] at hDiff'
            change ¬ExactCorrection (keyProof P B x c₀) A₀ at hDiff'
            simpa [A₀, A₁] using hDiff'
        | true =>
            have hDiff' := hDiff
            rw [hd] at hDiff'
            change ¬ExactCorrection (keyProof P B x c₁) A₁ at hDiff'
            simpa [A₀, A₁] using hDiff'
      have hbne : b ≠ k := by
        intro hbk
        subst b
        cases k with
        | false => exact hnotExact (by simpa [A₀, A₁] using hExact)
        | true => exact hnotExact (by simpa [A₀, A₁] using hExact)
      cases k with
      | false =>
          cases b with
          | false => exact (hbne rfl).elim
          | true => rfl
      | true =>
          cases b with
          | false => rfl
          | true => exact (hbne rfl).elim
    · intro hd v
      have hEq : A₀ = A₁ := by
        have hDiff' := hDiff
        rw [hd] at hDiff'
        change A₀ = A₁ at hDiff'
        exact hDiff'
      have hAeq : A = Aₕ := by
        cases k with
        | false => simpa [A₀, A₁] using hEq.symm
        | true => simpa [A₀, A₁] using hEq
      change MvPolynomial.eval (bitPoint v) A = if σ v then 1 else 0
      rw [hAeq, hAₕ v]
    · intro l hd
      have hfirst :
          MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) A ≠
              MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) Aₕ ∧
            ∀ u : BitString x.labelBits, VarLT u (varOfLabel x.labelBits l) →
              MvPolynomial.eval (bitPoint u) A = MvPolynomial.eval (bitPoint u) Aₕ := by
        cases k with
        | false =>
            have hfirst' :
                MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) Aₕ ≠
                    MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) A ∧
                  ∀ u : BitString x.labelBits, VarLT u (varOfLabel x.labelBits l) →
                    MvPolynomial.eval (bitPoint u) Aₕ = MvPolynomial.eval (bitPoint u) A := by
              have hDiff' := hDiff
              rw [hd] at hDiff'
              change MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) Aₕ ≠
                  MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) A ∧
                ∀ u : BitString x.labelBits, VarLT u (varOfLabel x.labelBits l) →
                  MvPolynomial.eval (bitPoint u) Aₕ = MvPolynomial.eval (bitPoint u) A at hDiff'
              simpa [A₀, A₁] using hDiff'
            exact ⟨Ne.symm hfirst'.1, fun u hu => (hfirst'.2 u hu).symm⟩
        | true =>
            have hDiff' := hDiff
            rw [hd] at hDiff'
            change MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) A ≠
                MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) Aₕ ∧
              ∀ u : BitString x.labelBits, VarLT u (varOfLabel x.labelBits l) →
                MvPolynomial.eval (bitPoint u) A = MvPolynomial.eval (bitPoint u) Aₕ at hDiff'
            simpa [A₀, A₁] using hDiff'
      refine ⟨?_, ?_⟩
      · intro heq
        apply hfirst.1
        calc
          MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) A =
              if σ (varOfLabel x.labelBits l) then 1 else 0 := heq
          _ = MvPolynomial.eval (bitPoint (varOfLabel x.labelBits l)) Aₕ :=
            (hAₕ (varOfLabel x.labelBits l)).symm
      · intro u hu
        calc
          a u = MvPolynomial.eval (bitPoint u) A := rfl
          _ = MvPolynomial.eval (bitPoint u) Aₕ := hfirst.2 u hu
          _ = if σ u then 1 else 0 := hAₕ u
    · intro l v hd hv
      have hv' := hotherW v hv
      have hℓ : ℓ = l := by simp [ℓ, hd]
      simpa [otherW, a, hℓ] using hv'
    · intro v hv
      have hv' := hotherU v hv
      simpa [otherU, a] using hv'
  have hdecision := pairDecision_eq hσ a hsat k lab hhonestV hkw hku hother
  have hvalid : x.valid = true := x.valid_eq_true_iff.mpr ⟨c, hc⟩
  have hmem : (x, lab) ∈ LexMaxSuccinct3SAT ↔
      σ (varOfLabel x.labelBits lab) = true := by
    unfold LexMaxSuccinct3SAT
    constructor
    · rintro ⟨_, _, c', hc', σ', hσ', hσlab⟩
      have hceq : c' = c := Circuit.code_injective (hc'.trans hc.symm)
      subst c'
      have hσeq : σ' = σ := (hσ.eq hσ').symm
      simpa [hσeq] using hσlab
    · intro hσlab
      exact ⟨hL, hlab, c, hc, σ, hσ, hσlab⟩
  have hanswer : decide ((x, lab) ∈ LexMaxSuccinct3SAT) =
      σ (varOfLabel x.labelBits lab) := by
    cases hs : σ (varOfLabel x.labelBits lab) <;> simp [hmem, hs]
  have hrun : pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) =
      pairDecision a₀ a₁ d w₀ w₁ u₀ u₁ := by
    simp only [pairRun, hvalid, hL, hlab, decide_true, Bool.true_and,
      mV, mD, d, r]
    rfl
  calc
    pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) =
        pairDecision a₀ a₁ d w₀ w₁ u₀ u₁ := hrun
    _ = σ (varOfLabel x.labelBits lab) := hdecision
    _ = decide ((x, lab) ∈ LexMaxSuccinct3SAT) := hanswer.symm

/-- Count a bad event on one coin block when its conditional count is bounded for every fixed
prefix; the unused suffix contributes the same factor to every block outcome. -/
private theorem pow_mul_card_filter_block_le
    {a b c t : ℕ} (G : List Bool → List Bool → Prop)
    [∀ u v, Decidable (G u v)]
    (hG : ∀ u : BitString a,
      2 ^ t * (Finset.univ.filter fun v : BitString b =>
        G (List.ofFn u) (List.ofFn v)).card ≤ 2 ^ b) :
    2 ^ t * (Finset.univ.filter fun ρ : BitString (a + (b + c)) =>
      G ((List.ofFn ρ).take a) (((List.ofFn ρ).drop a).take b)).card ≤
        2 ^ (a + (b + c)) := by
  classical
  have hsplit := BitString.card_filter_ofFn_add a (b + c)
    (fun u v => G u (v.take b))
  have hcount :
      (Finset.univ.filter fun ρ : BitString (a + (b + c)) =>
        G ((List.ofFn ρ).take a) (((List.ofFn ρ).drop a).take b)).card =
      ∑ u : BitString a,
        (Finset.univ.filter fun v : BitString (b + c) =>
          G (List.ofFn u) ((List.ofFn v).take b)).card := by
    simpa only [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn] using hsplit
  have htail (u : BitString a) :
      (Finset.univ.filter fun v : BitString (b + c) =>
        G (List.ofFn u) ((List.ofFn v).take b)).card =
      2 ^ c * (Finset.univ.filter fun v : BitString b =>
        G (List.ofFn u) (List.ofFn v)).card := by
    simpa only [Nat.add_sub_cancel_left] using
      (BitString.card_filter_take (k := b) (K := b + c) (Nat.le_add_right b c)
        (fun v => G (List.ofFn u) v))
  calc
    2 ^ t * (Finset.univ.filter fun ρ : BitString (a + (b + c)) =>
        G ((List.ofFn ρ).take a) (((List.ofFn ρ).drop a).take b)).card =
      ∑ u : BitString a, 2 ^ c *
        (2 ^ t * (Finset.univ.filter fun v : BitString b =>
          G (List.ofFn u) (List.ofFn v)).card) := by
        rw [hcount, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [htail]
        ring
    _ ≤ ∑ u : BitString a, 2 ^ c * 2 ^ b :=
      Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hG u)
    _ = 2 ^ (a + (b + c)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      calc
        2 ^ a * (2 ^ c * 2 ^ b) = 2 ^ a * (2 ^ b * 2 ^ c) := by
          rw [Nat.mul_comm (2 ^ c) (2 ^ b)]
        _ = 2 ^ a * 2 ^ (b + c) := by rw [← Nat.pow_add]
        _ = 2 ^ (a + (b + c)) := by rw [← Nat.pow_add]

open Classical in
/-- The difference finder's error bound lifts from its coin block to the selector's full coin
word. -/
private theorem card_diffSearch_error_le
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool) (hL : 0 < x.labelBits) (p : ℕ) [Fact p.Prime]
    (hp : p = bertrandPrime x.fieldBound)
    (Aₕ A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hNearₕ : Near (keyProof P B x (if k then c₁ else c₀)) Aₕ)
    (hNear : Near (keyProof P B x (if k then c₀ else c₁)) A) :
    2 ^ (s + 2) * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      ¬DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁)
        (if k then A else Aₕ) (if k then Aₕ else A)
        (OracleComp.interpret (m := Id) (languageOracle B)
          (D.program ((x, s + 2, c₀, c₁),
            ((List.ofFn ρ).drop (2 * V.coins (x, s + 2))).take (D.coins (x, s + 2)))))).card ≤
      2 ^ pairCoins V E D (x, s) := by
  classical
  let mV := V.coins (x, s + 2)
  let mD := D.coins (x, s + 2)
  let mE := E.coins (x, s + 2)
  let G : List Bool → List Bool → Prop := fun _ bits =>
    ¬DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁)
      (if k then A else Aₕ) (if k then Aₕ else A)
      (OracleComp.interpret (m := Id) (languageOracle B)
        (D.program ((x, s + 2, c₀, c₁), bits)))
  have hNear₀ : Near (keyProof P B x c₀) (if k then A else Aₕ) := by
    cases k with
    | false => simpa using hNearₕ
    | true => simpa using hNear
  have hNear₁ : Near (keyProof P B x c₁) (if k then Aₕ else A) := by
    cases k with
    | false => simpa using hNear
    | true => simpa using hNearₕ
  have hblock (u : BitString (2 * mV)) :
      2 ^ (s + 2) * (Finset.univ.filter fun v : BitString mD =>
        G (List.ofFn u) (List.ofFn v)).card ≤ 2 ^ mD := by
    simpa [G, mV, mD] using
      D.correct B x (s + 2) c₀ c₁ p hp hL
        (if k then A else Aₕ) (if k then Aₕ else A) hNear₀ hNear₁
  have hcount := pow_mul_card_filter_block_le
    (a := 2 * mV) (b := mD) (c := 4 * mE) (t := s + 2) G hblock
  have hlen : pairCoins V E D (x, s) = 2 * mV + (mD + 4 * mE) := by
    simp [pairCoins, mV, mD, mE]
    omega
  rw [hlen]
  simpa [G, mV, mD] using hcount

open Classical in
/-- Bound on the coin words for which the other key's evaluation at the variable returned by the
difference search is wrong. -/
private theorem card_foundEval_error_le
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool) (p : ℕ) [Fact p.Prime]
    (hp : p = bertrandPrime x.fieldBound)
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hNear : Near (keyProof P B x (if k then c₀ else c₁)) A) :
    2 ^ (s + 2) * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      let d := OracleComp.interpret (m := Id) (languageOracle B)
        (D.program ((x, s + 2, c₀, c₁),
          ((List.ofFn ρ).drop (2 * V.coins (x, s + 2))).take (D.coins (x, s + 2))));
      let ell := match d with | .inr (some l) => l | _ => 0;
      let base := 2 * V.coins (x, s + 2) + D.coins (x, s + 2);
      ∃ v, E.proc.run B ((x, s + 2, if k then c₀ else c₁,
          labelPoint x.labelBits ell),
        ((List.ofFn ρ).drop (base + (if k then 0 else E.coins (x, s + 2)))).take
          (E.coins (x, s + 2))) = some v ∧
        v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ell)) A).val).card ≤
      2 ^ pairCoins V E D (x, s) := by
  classical
  cases k with
  | false =>
      let mV := V.coins (x, s + 2)
      let mD := D.coins (x, s + 2)
      let mE := E.coins (x, s + 2)
      let total := pairCoins V E D (x, s)
      let start := 2 * mV + mD + mE
      let tail := total - (start + mE)
      let G : List Bool → List Bool → Prop := fun pref bits =>
        let d := OracleComp.interpret (m := Id) (languageOracle B)
          (D.program ((x, s + 2, c₀, c₁), (pref.drop (2 * mV)).take mD))
        let ell := match d with | .inr (some l) => l | _ => 0
        ∃ v, E.proc.run B ((x, s + 2, c₁, labelPoint x.labelBits ell), bits) = some v ∧
          v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ell)) A).val
      have hnear (u : BitString start) :
          2 ^ (s + 2) * (Finset.univ.filter fun v : BitString mE =>
            G (List.ofFn u) (List.ofFn v)).card ≤ 2 ^ mE := by
        let d := OracleComp.interpret (m := Id) (languageOracle B)
          (D.program ((x, s + 2, c₀, c₁),
            ((List.ofFn u).drop (2 * mV)).take mD))
        let ell := match d with | .inr (some l) => l | _ => 0
        let z : Fin x.labelBits → ZMod p := bitPoint (varOfLabel x.labelBits ell)
        have hpoint : labelPoint x.labelBits ell =
            List.ofFn fun j : Fin x.labelBits => (z j).val := by
          exact labelPoint_eq_ofFn_bitPoint_val ell
        simpa [G, d, ell, z, mE, hpoint] using
          E.near B x (s + 2) c₁ p hp A hNear z
      have hle : start + mE ≤ total := by
        simp [start, total, pairCoins, mV, mD, mE]
        omega
      have hlength : start + (mE + tail) = total := by
        dsimp [tail]
        omega
      have hcount := pow_mul_card_filter_block_le
        (a := start) (b := mE) (c := tail) (t := s + 2) G hnear
      rw [hlength] at hcount
      have hDstart : 2 * mV + mD ≤ start := by dsimp [start]; omega
      have hDprefix (ρ : BitString total) :
          (((List.ofFn ρ).take start).drop (2 * mV)).take mD =
            ((List.ofFn ρ).drop (2 * mV)).take mD := by
        rw [List.drop_take, List.take_take]
        rw [Nat.min_eq_left (by omega : mD ≤ start - 2 * mV)]
      simpa [G, start, total, mV, mD, mE, hDprefix] using hcount
  | true =>
      let mV := V.coins (x, s + 2)
      let mD := D.coins (x, s + 2)
      let mE := E.coins (x, s + 2)
      let total := pairCoins V E D (x, s)
      let start := 2 * mV + mD
      let tail := total - (start + mE)
      let G : List Bool → List Bool → Prop := fun pref bits =>
        let d := OracleComp.interpret (m := Id) (languageOracle B)
          (D.program ((x, s + 2, c₀, c₁), (pref.drop (2 * mV)).take mD))
        let ell := match d with | .inr (some l) => l | _ => 0
        ∃ v, E.proc.run B ((x, s + 2, c₀, labelPoint x.labelBits ell), bits) = some v ∧
          v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ell)) A).val
      have hnear (u : BitString start) :
          2 ^ (s + 2) * (Finset.univ.filter fun v : BitString mE =>
            G (List.ofFn u) (List.ofFn v)).card ≤ 2 ^ mE := by
        let d := OracleComp.interpret (m := Id) (languageOracle B)
          (D.program ((x, s + 2, c₀, c₁),
            ((List.ofFn u).drop (2 * mV)).take mD))
        let ell := match d with | .inr (some l) => l | _ => 0
        let z : Fin x.labelBits → ZMod p := bitPoint (varOfLabel x.labelBits ell)
        have hpoint : labelPoint x.labelBits ell =
            List.ofFn fun j : Fin x.labelBits => (z j).val := by
          exact labelPoint_eq_ofFn_bitPoint_val ell
        simpa [G, d, ell, z, mE, hpoint] using
          E.near B x (s + 2) c₀ p hp A hNear z
      have hle : start + mE ≤ total := by
        simp [start, total, pairCoins, mV, mD, mE]
        omega
      have hlength : start + (mE + tail) = total := by
        dsimp [tail]
        omega
      have hcount := pow_mul_card_filter_block_le
        (a := start) (b := mE) (c := tail) (t := s + 2) G hnear
      rw [hlength] at hcount
      have hDstart : 2 * mV + mD ≤ start := by dsimp [start]; omega
      have hDprefix (ρ : BitString total) :
          (((List.ofFn ρ).take start).drop (2 * mV)).take mD =
            ((List.ofFn ρ).drop (2 * mV)).take mD := by
        rw [List.drop_take, List.take_take]
        rw [Nat.min_eq_left (by omega : mD ≤ start - 2 * mV)]
      simpa [G, start, total, mV, mD, mE, hDprefix] using hcount

open Classical in
/-- Bound on the coin words for which the other key's evaluation at the requested label is
wrong. -/
private theorem card_labelEval_error_le
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool) (p : ℕ) [Fact p.Prime]
    (hp : p = bertrandPrime x.fieldBound)
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hNear : Near (keyProof P B x (if k then c₀ else c₁)) A) :
    2 ^ (s + 2) * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      let mE := E.coins (x, s + 2);
      let base := 2 * V.coins (x, s + 2) + D.coins (x, s + 2);
      ∃ v, E.proc.run B ((x, s + 2, if k then c₀ else c₁,
          labelPoint x.labelBits lab),
        ((List.ofFn ρ).drop (base + (if k then 2 * mE else 3 * mE))).take mE) = some v ∧
        v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) A).val).card ≤
      2 ^ pairCoins V E D (x, s) := by
  classical
  cases k with
  | false =>
      let mV := V.coins (x, s + 2)
      let mD := D.coins (x, s + 2)
      let mE := E.coins (x, s + 2)
      let total := pairCoins V E D (x, s)
      let start := 2 * mV + mD + 3 * mE
      let tail := total - (start + mE)
      let G : List Bool → List Bool → Prop := fun _ bits =>
        ∃ v, E.proc.run B ((x, s + 2, c₁, labelPoint x.labelBits lab), bits) = some v ∧
          v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) A).val
      have hnear (u : BitString start) :
          2 ^ (s + 2) * (Finset.univ.filter fun v : BitString mE =>
            G (List.ofFn u) (List.ofFn v)).card ≤ 2 ^ mE := by
        let z : Fin x.labelBits → ZMod p := bitPoint (varOfLabel x.labelBits lab)
        have hpoint : labelPoint x.labelBits lab =
            List.ofFn fun j : Fin x.labelBits => (z j).val :=
          labelPoint_eq_ofFn_bitPoint_val lab
        simpa [G, mE, hpoint, z] using
          E.near B x (s + 2) c₁ p hp A hNear z
      have hle : start + mE ≤ total := by
        simp [start, total, pairCoins, mV, mD, mE]
        omega
      have hlength : start + (mE + tail) = total := by
        dsimp [tail]
        omega
      have hcount := pow_mul_card_filter_block_le
        (a := start) (b := mE) (c := tail) (t := s + 2) G hnear
      rw [hlength] at hcount
      simpa [G, start, total] using hcount
  | true =>
      let mV := V.coins (x, s + 2)
      let mD := D.coins (x, s + 2)
      let mE := E.coins (x, s + 2)
      let total := pairCoins V E D (x, s)
      let start := 2 * mV + mD + 2 * mE
      let tail := total - (start + mE)
      let G : List Bool → List Bool → Prop := fun _ bits =>
        ∃ v, E.proc.run B ((x, s + 2, c₀, labelPoint x.labelBits lab), bits) = some v ∧
          v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) A).val
      have hnear (u : BitString start) :
          2 ^ (s + 2) * (Finset.univ.filter fun v : BitString mE =>
            G (List.ofFn u) (List.ofFn v)).card ≤ 2 ^ mE := by
        let z : Fin x.labelBits → ZMod p := bitPoint (varOfLabel x.labelBits lab)
        have hpoint : labelPoint x.labelBits lab =
            List.ofFn fun j : Fin x.labelBits => (z j).val :=
          labelPoint_eq_ofFn_bitPoint_val lab
        simpa [G, mE, hpoint, z] using
          E.near B x (s + 2) c₀ p hp A hNear z
      have hle : start + mE ≤ total := by
        simp [start, total, pairCoins, mV, mD, mE]
        omega
      have hlength : start + (mE + tail) = total := by
        dsimp [tail]
        omega
      have hcount := pow_mul_card_filter_block_le
        (a := start) (b := mE) (c := tail) (t := s + 2) G hnear
      rw [hlength] at hcount
      simpa [G, start, total] using hcount

open Classical in
/-- The difference search and the two evaluations have a combined error count bounded by the sum
of their three separate coin-block error counts. -/
private theorem card_badEvents_le
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool) (k : Bool)
    (hL : 0 < x.labelBits) (p : ℕ) [Fact p.Prime]
    (hp : p = bertrandPrime x.fieldBound)
    (Aₕ A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hNearₕ : Near (keyProof P B x (if k then c₁ else c₀)) Aₕ)
    (hNear : Near (keyProof P B x (if k then c₀ else c₁)) A) :
    2 ^ (s + 2) * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      pairRunBadEvents
        V E D B x lab s c₀ c₁ k p (if k then A else Aₕ) (if k then Aₕ else A) ρ).card ≤
      3 * 2 ^ pairCoins V E D (x, s) := by
  classical
  let bad : BitString (pairCoins V E D (x, s)) → Prop := fun ρ =>
    pairRunBadEvents
      V E D B x lab s c₀ c₁ k p (if k then A else Aₕ) (if k then Aₕ else A) ρ
  let search : BitString (pairCoins V E D (x, s)) → Prop := fun ρ =>
    ¬DiffOutcomeOK (keyProof P B x c₀) (keyProof P B x c₁)
      (if k then A else Aₕ) (if k then Aₕ else A)
      (OracleComp.interpret (m := Id) (languageOracle B)
        (D.program ((x, s + 2, c₀, c₁),
          ((List.ofFn ρ).drop (2 * V.coins (x, s + 2))).take (D.coins (x, s + 2)))))
  let found : BitString (pairCoins V E D (x, s)) → Prop := fun ρ =>
    let d := OracleComp.interpret (m := Id) (languageOracle B)
      (D.program ((x, s + 2, c₀, c₁),
        ((List.ofFn ρ).drop (2 * V.coins (x, s + 2))).take (D.coins (x, s + 2))));
    let ell := match d with | .inr (some l) => l | _ => 0;
    let base := 2 * V.coins (x, s + 2) + D.coins (x, s + 2);
    ∃ v, E.proc.run B ((x, s + 2, if k then c₀ else c₁,
        labelPoint x.labelBits ell),
      ((List.ofFn ρ).drop (base + (if k then 0 else E.coins (x, s + 2)))).take
        (E.coins (x, s + 2))) = some v ∧
      v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits ell)) A).val
  let label : BitString (pairCoins V E D (x, s)) → Prop := fun ρ =>
    let mE := E.coins (x, s + 2);
    let base := 2 * V.coins (x, s + 2) + D.coins (x, s + 2);
    ∃ v, E.proc.run B ((x, s + 2, if k then c₀ else c₁,
        labelPoint x.labelBits lab),
      ((List.ofFn ρ).drop (base + (if k then 2 * mE else 3 * mE))).take mE) = some v ∧
      v ≠ (MvPolynomial.eval (bitPoint (varOfLabel x.labelBits lab)) A).val
  let F₀ := Finset.univ.filter search
  let F₁ := Finset.univ.filter found
  let F₂ := Finset.univ.filter label
  have hsubset : (Finset.univ.filter bad) ⊆ F₀ ∪ F₁ ∪ F₂ := by
    intro ρ hρ
    have hb := (Finset.mem_filter.mp hρ).2
    dsimp [bad, pairRunBadEvents] at hb
    rcases hb with hsearch | hrest
    · exact Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsearch⟩
    · rcases hrest with hfound | hlabel
      · exact Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            cases k <;> simpa [found] using hfound⟩
      · exact Finset.mem_union_right _ <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            cases k <;> simpa [label] using hlabel⟩
  have hcard : (Finset.univ.filter bad).card ≤ F₀.card + F₁.card + F₂.card := by
    calc
      (Finset.univ.filter bad).card ≤ (F₀ ∪ F₁ ∪ F₂).card := Finset.card_le_card hsubset
      _ ≤ (F₀ ∪ F₁).card + F₂.card := Finset.card_union_le _ _
      _ ≤ F₀.card + F₁.card + F₂.card := by
        exact Nat.add_le_add_right (Finset.card_union_le F₀ F₁) _
  have h₀ := card_diffSearch_error_le
    V E D B x s c₀ c₁ k hL p hp Aₕ A hNearₕ hNear
  have h₁ := card_foundEval_error_le
    V E D B x s c₀ c₁ k p hp A hNear
  have h₂ := card_labelEval_error_le
    V E D B x lab s c₀ c₁ k p hp A hNear
  have h₀' : 2 ^ (s + 2) * F₀.card ≤ 2 ^ pairCoins V E D (x, s) := by
    simpa [F₀, search] using h₀
  have h₁' : 2 ^ (s + 2) * F₁.card ≤ 2 ^ pairCoins V E D (x, s) := by
    simpa [F₁, found] using h₁
  have h₂' : 2 ^ (s + 2) * F₂.card ≤ 2 ^ pairCoins V E D (x, s) := by
    simpa [F₂, label] using h₂
  have hsum : 2 ^ (s + 2) * (F₀.card + F₁.card + F₂.card) ≤
      3 * 2 ^ pairCoins V E D (x, s) := by
    calc
      _ = (2 ^ (s + 2) * F₀.card + 2 ^ (s + 2) * F₁.card) +
          2 ^ (s + 2) * F₂.card := by ring
      _ ≤ (2 ^ pairCoins V E D (x, s) + 2 ^ pairCoins V E D (x, s)) +
          2 ^ pairCoins V E D (x, s) := Nat.add_le_add (Nat.add_le_add h₀' h₁') h₂'
      _ = 3 * 2 ^ pairCoins V E D (x, s) := by omega
  calc
    _ ≤ 2 ^ (s + 2) * (F₀.card + F₁.card + F₂.card) := Nat.mul_le_mul_left _ hcard
    _ ≤ 3 * 2 ^ pairCoins V E D (x, s) := hsum


open Classical in
/-- After the other key decodes to a nearby multilinear polynomial whose Boolean values satisfy
the formula, the difference search and the two relevant evaluations leave at most three error
events, each on a separate coin block. -/
private theorem card_pairRun_ne_le_of_decoded
    {h : List Bool × List Bool → Bool} (hh : IsLexMaxProof h q)
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (k : Bool)
    (hk : if k then IsHonestKey (packedProof P h) P.lam B x c₁
      else IsHonestKey (packedProof P h) P.lam B x c₀)
    (hL : 0 < x.labelBits) (hlab : lab < 2 ^ x.labelBits)
    (c : Circuit signature x.clauseBits (3 * (x.labelBits + 1))) (hc : c.code = x.code)
    (σ : BitString x.labelBits → Bool)
    (hσ : IsLexMaxSat (SuccinctVerifier.toCNF c) σ)
    (p : ℕ) [Fact p.Prime] (hp : p = bertrandPrime x.fieldBound)
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hNear : Near (keyProof P B x (if k then c₀ else c₁)) A)
    (hAsat : (SuccinctVerifier.toCNF c).eval
      (fun b => decide (MvPolynomial.eval (bitPoint b) A = 1)) = true) :
    2 ^ s * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤ 2 ^ pairCoins V E D (x, s) := by
  classical
  obtain ⟨Aₕ, hAₕdegree, hAₕ, hz, hAccept, hPoint, hExact⟩ :=
    hh x c hc hL σ hσ p hp
  have hHonest : IsHonestKey (packedProof P h) P.lam B x (if k then c₁ else c₀) := by
    cases k <;> simpa using hk
  have hKeyEq := keyProof_eq_of_honest P B x (if k then c₁ else c₀) hz hHonest
  have hExactKey : ExactCorrection
      (keyProof P B x (if k then c₁ else c₀)) Aₕ := by
    rw [hKeyEq]
    exact hExact
  have hAcceptKey : acceptProb (proofRound x)
      (Prover.ofProof (keyProof P B x (if k then c₁ else c₀))) = 1 := by
    rw [hKeyEq]
    exact hAccept
  have hNearₕ : Near (keyProof P B x (if k then c₁ else c₀)) Aₕ := by
    refine ⟨hAₕdegree, ?_⟩
    have hPointKey : proofPoint (keyProof P B x (if k then c₁ else c₀)) p =
        fun z => MvPolynomial.eval z Aₕ := by
      funext z
      rw [hKeyEq]
      exact hPoint z
    rw [hPointKey]
    simp only [hammingDist_self, CharP.cast_eq_zero, gt_iff_lt]
    have hpR : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Fact.out : Nat.Prime p).pos
    exact div_pos (pow_pos hpR _) (by positivity)
  have hCount := card_badEvents_le
    V E D B x lab s c₀ c₁ k hL p hp Aₕ A hNearₕ hNear
  let answer := decide ((x, lab) ∈ LexMaxSuccinct3SAT)
  let bad : BitString (pairCoins V E D (x, s)) → Prop := fun ρ =>
    pairRunBadEvents
      V E D B x lab s c₀ c₁ k p (if k then A else Aₕ) (if k then Aₕ else A) ρ
  have hsubset :
      Finset.univ.filter (fun ρ : BitString (pairCoins V E D (x, s)) =>
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠ answer) ⊆
      Finset.univ.filter bad := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    by_contra hnot
    have hgood := pairRun_eq_decide_of_not_badEvents
      V E D B x lab s c₀ c₁ k hL hlab c hc σ hσ p hp Aₕ hAₕ hExactKey hAcceptKey
      A hAsat ρ (by simpa [bad] using hnot)
    exact hρ (by simpa [answer] using hgood)
  have hcard := Finset.card_le_card hsubset
  have hscaled :
      4 * (2 ^ s * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
        pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠ answer).card) ≤
        4 * 2 ^ pairCoins V E D (x, s) := by
    calc
      _ = 2 ^ (s + 2) *
          (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
            pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠ answer).card := by
        rw [pow_add]
        norm_num
        ring
      _ ≤ 2 ^ (s + 2) * (Finset.univ.filter bad).card := Nat.mul_le_mul_left _ hcard
      _ ≤ 3 * 2 ^ pairCoins V E D (x, s) := by
        simpa [bad] using hCount
      _ ≤ 4 * 2 ^ pairCoins V E D (x, s) := by omega
  have := Nat.le_of_mul_le_mul_left hscaled (by omega : 0 < 4)
  simpa [answer] using this

open Classical in
/-- Correctness of the selector. If one of the two keys is honest for an honest table of the
largest satisfying assignment read on packed pairs, the selector errs on at most a `2 ^ (-s)`
fraction of the coins. An unsatisfiable instance needs an accepted key; on a satisfiable one the
other key is rejected, refuses, is found to equal the honest key, or loses at the first difference
by the decision rule, except when one of at most three parts errs. -/
theorem card_pairRun_ne_le {h : List Bool × List Bool → Bool} (hh : IsLexMaxProof h q)
    (V : KeyVerifier P) (E : PointEvaluator P) (D : DifferenceFinder P) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool)
    (hc : IsHonestKey (packedProof P h) P.lam B x c₀ ∨
      IsHonestKey (packedProof P h) P.lam B x c₁) :
    2 ^ s * (Finset.univ.filter fun ρ : BitString (pairCoins V E D (x, s)) =>
      pairRun V E D B ((x, lab), s, c₀, c₁) (List.ofFn ρ) ≠
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤ 2 ^ pairCoins V E D (x, s) := by
  classical
  cases hv : x.valid with
  | false =>
      exact card_pairRun_ne_le_of_guard V E D B x lab s c₀ c₁ (Or.inl hv)
  | true =>
      by_cases hL : 0 < x.labelBits
      · by_cases hlab : lab < 2 ^ x.labelBits
        · by_cases hsat : x ∈ Succinct3SAT
          · obtain ⟨c, hcode, hsatCNF⟩ := hsat
            obtain ⟨σ, hσ⟩ := exists_isLexMaxSat hsatCNF
            rcases hc with hkey | hkey
            · let k : Bool := false
              have hk : if k then IsHonestKey (packedProof P h) P.lam B x c₁
                    else IsHonestKey (packedProof P h) P.lam B x c₀ := by
                simpa [k] using hkey
              let p : ℕ := bertrandPrime x.fieldBound
              have hp : p = bertrandPrime x.fieldBound := rfl
              let _ : Fact p.Prime := ⟨(bertrandPrime_spec x.fieldBound_pos.ne').1⟩
              by_cases hacc : acceptProb (proofRound x)
                  (Prover.ofProof (keyProof P B x (if k then c₀ else c₁))) ≤
                    1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹
              · exact card_pairRun_ne_le_of_rejected hh V E D B x lab s c₀ c₁ k hk
                  hL hlab c hcode σ hσ hacc
              · have hlarge : 1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ <
                    acceptProb (proofRound x)
                      (Prover.ofProof (keyProof P B x (if k then c₀ else c₁))) :=
                  lt_of_not_ge hacc
                obtain ⟨A, hA, hdist, hAsat⟩ :=
                  exists_decoded_of_lt_acceptProb_proofRound
                    (keyProof P B x (if k then c₀ else c₁)) hp hL c hcode hlarge
                exact card_pairRun_ne_le_of_decoded hh V E D B x lab s c₀ c₁ k hk
                  hL hlab c hcode σ hσ p hp A ⟨hA, hdist⟩ hAsat
            · let k : Bool := true
              have hk : if k then IsHonestKey (packedProof P h) P.lam B x c₁
                    else IsHonestKey (packedProof P h) P.lam B x c₀ := by
                simpa [k] using hkey
              let p : ℕ := bertrandPrime x.fieldBound
              have hp : p = bertrandPrime x.fieldBound := rfl
              let _ : Fact p.Prime := ⟨(bertrandPrime_spec x.fieldBound_pos.ne').1⟩
              by_cases hacc : acceptProb (proofRound x)
                  (Prover.ofProof (keyProof P B x (if k then c₀ else c₁))) ≤
                    1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹
              · exact card_pairRun_ne_le_of_rejected hh V E D B x lab s c₀ c₁ k hk
                  hL hlab c hcode σ hσ hacc
              · have hlarge : 1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ <
                    acceptProb (proofRound x)
                      (Prover.ofProof (keyProof P B x (if k then c₀ else c₁))) :=
                  lt_of_not_ge hacc
                obtain ⟨A, hA, hdist, hAsat⟩ :=
                  exists_decoded_of_lt_acceptProb_proofRound
                    (keyProof P B x (if k then c₀ else c₁)) hp hL c hcode hlarge
                exact card_pairRun_ne_le_of_decoded hh V E D B x lab s c₀ c₁ k hk
                  hL hlab c hcode σ hσ p hp A ⟨hA, hdist⟩ hAsat
          · exact card_pairRun_ne_le_of_unsat V E D B x lab s c₀ c₁ hL hlab hsat
        · exact card_pairRun_ne_le_of_guard V E D B x lab s c₀ c₁
            (Or.inr (Or.inr (Nat.le_of_not_gt hlab)))
      · have hzero : x.labelBits = 0 := by omega
        exact card_pairRun_ne_le_of_guard V E D B x lab s c₀ c₁ (Or.inr (Or.inl hzero))


end Cslib.Complexity.MIP
