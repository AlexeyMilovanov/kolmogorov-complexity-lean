/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Computability.OracleRunComputable
public import KolmogorovFrontier.RandomStringsOracle.PCP.Defs
public import KolmogorovFrontier.RandomStringsOracle.PCP.Round
public import KolmogorovFrontier.RandomStringsOracle.PCP.TableSearch
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Data.BitString.Primrec
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Analysis.ENNRealOneSubInvPow

/-!
# From the round to a proof system with a computable honest proof

A *base proof system* is a nonadaptive verifier for succinct 3-satisfiability with perfect
completeness for some proof, soundness error `1 / 2` and queries of polynomially bounded length.
It is obtained from the round by repetition. An honest proof is found by exhaustive search over
the finitely many tables on the words that the verifier can ask, which gives one computable
function of the instance word and the address. Instance word and address are packed into words of
one length, and the error is reduced by repetition.

## Main definitions

* `Cslib.Complexity.MIP.BasePCP`, `Cslib.Complexity.MIP.Packing`,
  `Cslib.Complexity.MIP.packedProof`.

## Main results

* `Cslib.Complexity.MIP.exists_basePCP`, `Cslib.Complexity.MIP.exists_computable_baseProof`,
  `Cslib.Complexity.MIP.exists_packing`, `Cslib.Complexity.MIP.BasePCP.exists_oraclePCP`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Probability Turing.MultiTapeTM
open scoped ENNReal

open Classical in
/-- A base proof system: a nonadaptive verifier on an instance and a word of `coins x` random
bits, with queries of length at most `addressBound |x|`, perfect completeness for some proof on
satisfiable instances with a positive number of label bits, and soundness error `1 / 2`. -/
structure BasePCP where
  /-- The number of random bits. -/
  coins : Succinct3CNFInstance → ℕ
  /-- The verifier, on `(x, random bits)`. -/
  verifier : NonadaptiveProc (encProd encSuccinct3CNF encBits) encBool
  /-- A polynomial bound on the lengths of the queries. -/
  addressBound : Polynomial ℕ
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins encSuccinct3CNF encUnary
  /-- The queries have length at most `addressBound |x|`. -/
  length_query_le : ∀ (x : Succinct3CNFInstance) (ρ : BitString (coins x)) (j : ℕ),
    j < verifier.count (x, List.ofFn ρ) →
    (verifier.query ((x, List.ofFn ρ), j)).length ≤ addressBound.eval (encSuccinct3CNF x).length
  /-- Perfect completeness for some proof. -/
  complete : ∀ x : Succinct3CNFInstance, x ∈ Succinct3SAT → 0 < x.labelBits →
    ∃ B : Set (List Bool), ∀ ρ : BitString (coins x), verifier.run B (x, List.ofFn ρ) = true
  /-- Soundness error `1 / 2`. -/
  sound : ∀ (x : Succinct3CNFInstance) (B : Set (List Bool)), x ∉ Succinct3SAT →
    2 * (Finset.univ.filter fun ρ : BitString (coins x) =>
      verifier.run B (x, List.ofFn ρ) = true).card ≤ 2 ^ coins x

/-- Nodes 6.2, 6.3 and 6.7 (base proof system). The round, as a nonadaptive procedure, repeated
`2 · axisGapDenominator L` times. -/
theorem exists_basePCP : Nonempty BasePCP := by
  obtain ⟨m, P, q, hm, hq, hprob⟩ := exists_nonadaptive_proofRound
  let k : Succinct3CNFInstance → ℕ := fun x => 2 * axisGapDenominator x.labelBits
  have hk : ComputableInPolyTime k encSuccinct3CNF encUnary := by
    dsimp [k]
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (computableInPolyTime_axisGapDenominator.comp
        (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id'))
  have hcoins : ComputableInPolyTime (fun x => k x * m x) encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_mul' hk hm
  obtain ⟨V, hV⟩ := NonadaptiveProc.exists_forall_blocks (P := P) hm hk
  obtain ⟨qV, hqV⟩ := V.exists_length_query_le_of_coins hcoins
  refine ⟨{
    coins := fun x => k x * m x
    verifier := V
    addressBound := qV
    coins_polyTime := hcoins
    length_query_le := hqV
    complete := ?_
    sound := ?_
  }⟩
  · intro x hx hL
    obtain ⟨π, hπ⟩ := exists_acceptProb_proofRound_eq_one hx hL
    let B : Set (List Bool) := {w | π w = true}
    let G : List Bool → Prop := fun r => P.run B (x, r) = true
    have hcard : (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card =
        2 ^ m x := by
      have h := hprob x π
      have hprob' : acceptProb (proofRound x) (Prover.ofProof π) =
          (((Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card : ℕ) : ℝ≥0∞) /
            (((2 ^ m x : ℕ) : ℝ≥0∞)) := by
        simpa [G, B, Nat.cast_pow] using h
      have hden : 0 < 2 ^ m x := by positivity
      have hle :
          (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card ≤ 2 ^ m x := by
        have hle' :
            (((Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card : ℕ) : ℝ≥0∞) /
                (((2 ^ m x : ℕ) : ℝ≥0∞)) ≤
              (((1 : ℕ) : ℝ≥0∞) / (1 : ℕ)) := by
          rw [← hprob', hπ]
          norm_num
        have hnat := (ENNReal.natCast_div_le_natCast_div_iff
          (a := (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card)
          (b := 2 ^ m x) (c := 1) (d := 1) (by positivity) (by norm_num)).mp hle'
        simpa using hnat
      have hge : 2 ^ m x ≤
          (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card := by
        have hge' : (((1 : ℕ) : ℝ≥0∞) / (1 : ℕ)) ≤
            (((Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card : ℕ) : ℝ≥0∞) /
              (((2 ^ m x : ℕ) : ℝ≥0∞)) := by
          rw [← hprob', hπ]
          norm_num
        have hnat := (ENNReal.natCast_div_le_natCast_div_iff
          (a := 1) (b := 1)
          (c := (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card)
          (d := 2 ^ m x) (by norm_num) (by positivity)).mp hge'
        simpa using hnat
      omega
    have hgood : ∀ e : BitString (m x), G (List.ofFn e) := by
      intro e
      by_contra he
      have hssub :
          (Finset.univ.filter fun z : BitString (m x) => G (List.ofFn z)) ⊂ Finset.univ :=
        Finset.filter_ssubset.mpr ⟨e, Finset.mem_univ _, he⟩
      have hlt := Finset.card_lt_card hssub
      have hlt' :
          (Finset.univ.filter fun z : BitString (m x) => G (List.ofFn z)).card < 2 ^ m x := by
        simpa only [Finset.card_univ, Cslib.BitString.card] using hlt
      omega
    refine ⟨B, ?_⟩
    intro ρ
    have hrep : ∀ j < k x,
        P.run B (x, ((List.ofFn ρ).drop (j * m x)).take (m x)) = true := by
      intro j hj
      have hjm : j * m x + m x ≤ k x * m x := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right (m x) (Nat.succ_le_of_lt hj)
      have hblockLen : (((List.ofFn ρ).drop (j * m x)).take (m x)).length = m x := by
        have hdrop : m x ≤ k x * m x - j * m x := by omega
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        rw [Nat.min_eq_left hdrop]
      let ρ' : BitString (m x) := BitString.ofList (m x)
        (((List.ofFn ρ).drop (j * m x)).take (m x))
      have hρ' : List.ofFn ρ' = ((List.ofFn ρ).drop (j * m x)).take (m x) :=
        BitString.ofFn_ofList hblockLen
      simpa [hρ'] using hgood ρ'
    exact (hV B x (List.ofFn ρ)).2 hrep
  · intro x B hx
    classical
    let G : List Bool → Prop := fun r => P.run B (x, r) = true
    let c := (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card
    let π : List Bool → Bool := fun w => decide (w ∈ B)
    have hset : {w | π w = true} = B := by
      ext w
      simp [π]
    have hsingleCard : c =
        (Finset.univ.filter fun e : BitString (m x) =>
          P.run {w | π w = true} (x, List.ofFn e) = true).card := by
      change (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card = _
      apply congrArg Finset.card
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]
      rw [hset]
    have hprob' : acceptProb (proofRound x) (Prover.ofProof π) =
        (((Finset.univ.filter fun e : BitString (m x) =>
          P.run {w | π w = true} (x, List.ofFn e) = true).card : ℕ) : ℝ≥0∞) /
          (((2 ^ m x : ℕ) : ℝ≥0∞)) := by
      simpa [Nat.cast_pow] using hprob x π
    have hsingle :
        (c : ℝ≥0∞) / (((2 ^ m x : ℕ) : ℝ≥0∞)) ≤ 1 - (k x : ℝ≥0∞)⁻¹ := by
      rw [hsingleCard, ← hprob']
      exact acceptProb_proofRound_le (x := x) (by
        intro hs
        exact hx hs.1) π
    have hrepCard :
        (Finset.univ.filter fun r : BitString (k x * m x) =>
          V.run B (x, List.ofFn r) = true).card = c ^ k x := by
      calc
        _ = (Finset.univ.filter fun r : BitString (k x * m x) =>
            ∀ j < k x, P.run B (x,
              ((List.ofFn r).drop (j * m x)).take (m x)) = true).card := by
          apply congrArg Finset.card
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hV B x (List.ofFn r)
        _ = c ^ k x := by
          simpa only [G, c] using
            (card_filter_forall_block_eq (m := m x) (k := k x) G)
    change 2 *
      (Finset.univ.filter fun r : BitString (k x * m x) =>
        V.run B (x, List.ofFn r) = true).card ≤ 2 ^ (k x * m x)
    rw [hrepCard]
    have hpow :
        ((c : ℝ≥0∞) / (((2 ^ m x : ℕ) : ℝ≥0∞))) ^ k x ≤ (1 : ℝ≥0∞) / 2 := by
      exact (pow_le_pow_left' hsingle (k x)).trans <| by
        simpa [one_div] using
          (ENNReal.one_sub_inv_pow_le_inv_two (by
            dsimp [k, axisGapDenominator]
            positivity))
    have hfrac :
        ((c ^ k x : ℕ) : ℝ≥0∞) / ((((2 ^ m x) ^ k x : ℕ) : ℝ≥0∞)) ≤
          (((1 : ℕ) : ℝ≥0∞) / (2 : ℕ)) := by
      simpa [ENNReal.div_pow, Nat.cast_pow, one_div] using hpow
    have hnat := (ENNReal.natCast_div_le_natCast_div_iff
      (a := c ^ k x) (b := (2 ^ m x) ^ k x) (c := 1) (d := 2)
      (by positivity) (by norm_num)).mp hfrac
    have hnat' : 2 * c ^ k x ≤ (2 ^ m x) ^ k x := by
      simpa [Nat.mul_comm] using hnat
    calc
      2 * c ^ k x ≤ (2 ^ m x) ^ k x := hnat'
      _ = 2 ^ (m x * k x) := (Nat.pow_mul 2 (m x) (k x)).symm
      _ = 2 ^ (k x * m x) :=
        congrArg (fun n : ℕ => 2 ^ n) (Nat.mul_comm (m x) (k x))

/-- The verifier of a base proof system, with the proof read from a table, is computed on raw
words: the number of coins is a computable function of the code of the instance, and the run of
the verifier on `(x, r)`, with the proof read from the table `T` on the words of length at most
`addressBound |x|`, is a computable function of the code of `x`, the table and the word `r`. -/
theorem BasePCP.exists_computable_tableRun (V : BasePCP) :
    ∃ (rawCoins : List Bool → ℕ) (tableRun : List Bool × List Bool × List Bool → Bool),
      Computable rawCoins ∧ Computable tableRun ∧
        (∀ x : Succinct3CNFInstance, rawCoins (encSuccinct3CNF x) = V.coins x) ∧
        ∀ (x : Succinct3CNFInstance) (T r : List Bool),
          tableRun (encSuccinct3CNF x, T, r) = V.verifier.run
            {w | finiteProof (V.addressBound.eval (encSuccinct3CNF x).length) T w = true}
            (x, r) := by
  obtain ⟨rawCoinsWord, hrawCoinsWord, hrawCoinsWord_spec⟩ :=
    V.coins_polyTime.exists_primrec_raw
  let rawCoins : List Bool → ℕ := fun w => (rawCoinsWord w).length
  have hrawCoins : Computable rawCoins :=
    (Primrec.list_length.comp hrawCoinsWord).to_comp
  let encInput := encProd encSuccinct3CNF encBits
  let encQuery := encProd encInput encUnary
  let encCombine := encProd encInput encBits
  obtain ⟨rawCount, hrawCount, hrawCount_spec⟩ :=
    V.verifier.count_polyTime.exists_primrec_raw
  obtain ⟨rawQuery, hrawQuery, hrawQuery_spec⟩ :=
    V.verifier.query_polyTime.exists_primrec_raw
  obtain ⟨rawCombine, hrawCombine, hrawCombine_spec⟩ :=
    V.verifier.combine_polyTime.exists_primrec_raw
  let RawInput := List Bool × List Bool × List Bool
  let pairWord : RawInput → List Bool := fun z => Cslib.Encoding.delimit z.1 ++ z.2.2
  have hpairWord : Computable pairWord := by
    dsimp [pairWord]
    exact Computable.list_append.comp
      (Turing.MultiTapeTM.computable_delimit.comp Computable.fst)
      (Computable.snd.comp (Computable.snd : Computable fun z : RawInput => z.2))
  let countValue : RawInput → ℕ := fun z => (rawCount (pairWord z)).length
  have hcountValue : Computable countValue := by
    dsimp [countValue]
    exact (Primrec.list_length.comp hrawCount).to_comp.comp hpairWord
  let queryWord : RawInput × ℕ → List Bool := fun p =>
    Cslib.Encoding.delimit (pairWord p.1) ++ Turing.MultiTapeTM.encUnary p.2
  have hqueryWord : Computable queryWord := by
    dsimp [queryWord]
    exact Computable.list_append.comp
      (Turing.MultiTapeTM.computable_delimit.comp (hpairWord.comp Computable.fst))
      (Turing.MultiTapeTM.computable_encUnary.comp Computable.snd)
  have hqueryValue : Computable fun p : RawInput × ℕ => rawQuery (queryWord p) :=
    hrawQuery.to_comp.comp hqueryWord
  have hboundValue : Computable fun p : RawInput × ℕ =>
      V.addressBound.eval p.1.1.length := by
    exact (primrec_eval V.addressBound).to_comp.comp
      (Computable.list_length.comp (Computable.fst.comp Computable.fst))
  have htableValue : Computable fun p : RawInput × ℕ => p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hanswerValue : Computable fun p : RawInput × ℕ =>
      finiteProof (V.addressBound.eval p.1.1.length) p.1.2.1 (rawQuery (queryWord p)) :=
    computable_finiteProof hboundValue htableValue hqueryValue
  let answerAt : RawInput × ℕ → Bool := fun p =>
    finiteProof (V.addressBound.eval p.1.1.length) p.1.2.1 (rawQuery (queryWord p))
  have hanswerAt : Computable₂ (fun z : RawInput => fun j : ℕ => answerAt (z, j)) :=
    hanswerValue.to₂
  let answerList : RawInput → List Bool := fun z =>
    Nat.rec [] (fun j acc => acc ++ [answerAt (z, j)]) (countValue z)
  have hstepValue : Computable fun q : RawInput × (ℕ × List Bool) =>
      q.2.2 ++ [answerAt (q.1, q.2.1)] := by
    have hbit : Computable fun q : RawInput × (ℕ × List Bool) => answerAt (q.1, q.2.1) :=
      hanswerValue.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
    exact Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp hbit (Computable.const ([] : List Bool)))
  have hstep : Computable₂ fun z : RawInput => fun p : ℕ × List Bool =>
      p.2 ++ [answerAt (z, p.1)] := hstepValue.to₂
  have hanswerList : Computable answerList := by
    dsimp [answerList]
    exact Computable.nat_rec hcountValue (Computable.const []) hstep
  have hanswerList_spec (z : RawInput) :
      answerList z = (List.range (countValue z)).map (fun j => answerAt (z, j)) := by
    dsimp [answerList]
    let f : ℕ → Bool := fun j => answerAt (z, j)
    have aux (n : ℕ) :
        Nat.rec [] (fun j acc => acc ++ [f j]) n = (List.range n).map f := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.range_succ, List.map_append, ih]
    exact aux _
  let combineWord : RawInput → List Bool := fun z =>
    Cslib.Encoding.delimit (pairWord z) ++ answerList z
  have hcombineWord : Computable combineWord := by
    dsimp [combineWord]
    exact Computable.list_append.comp
      (Turing.MultiTapeTM.computable_delimit.comp hpairWord) hanswerList
  have hdecodeBool : Computable fun w : List Bool => w.headD false := by
    exact ((Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)).to_comp).of_eq
      (fun w => by cases w <;> rfl)
  let tableRun : RawInput → Bool := fun z => (rawCombine (combineWord z)).headD false
  have htableRun : Computable tableRun := by
    dsimp [tableRun]
    exact hdecodeBool.comp (hrawCombine.to_comp.comp hcombineWord)
  refine ⟨rawCoins, tableRun, hrawCoins, htableRun, ?_, ?_⟩
  · intro x
    change (rawCoinsWord (encSuccinct3CNF x)).length = V.coins x
    rw [hrawCoinsWord_spec x]
    simp [Turing.MultiTapeTM.encUnary_apply]
  · intro x T r
    classical
    let z : RawInput := (encSuccinct3CNF x, T, r)
    have hpair : pairWord z = encInput (x, r) := by
      simp [pairWord, z, encInput, Cslib.Encoding.encProd_apply]
    have hcountSpec : countValue z = V.verifier.count (x, r) := by
      dsimp [countValue]
      rw [hpair, hrawCount_spec (x, r)]
      simp [Turing.MultiTapeTM.encUnary_apply]
    have hqueryWordSpec (j : ℕ) :
        queryWord (z, j) = encQuery ((x, r), j) := by
      simp [queryWord, pairWord, z, encQuery, encInput, Cslib.Encoding.encProd_apply]
    have hanswerSpec (j : ℕ) :
        answerAt (z, j) = finiteProof
          (V.addressBound.eval (encSuccinct3CNF x).length) T
          (V.verifier.query ((x, r), j)) := by
      dsimp [answerAt]
      rw [hqueryWordSpec j, hrawQuery_spec ((x, r), j)]
      simp [z]
    have hanswers : answerList z =
        truthTableAnswers
          (V.verifier.query ⁻¹'
            {w | finiteProof (V.addressBound.eval (encSuccinct3CNF x).length) T w = true})
          V.verifier.count (x, r) := by
      rw [hanswerList_spec z, hcountSpec,
        Cslib.Complexity.truthTableAnswers_eq_map_range]
      apply List.map_congr_left
      intro j hj
      rw [hanswerSpec j]
      simp
    have hcombineInput : combineWord z = encCombine ((x, r), answerList z) := by
      simp [combineWord, encCombine, hpair, Cslib.Encoding.encProd_apply]
    have hrunTable : tableRun z = V.verifier.combine ((x, r), answerList z) := by
      change (rawCombine (combineWord z)).headD false = _
      rw [hcombineInput, hrawCombine_spec ((x, r), answerList z)]
      simp [Cslib.Encoding.encBool_apply]
    calc
      tableRun z = V.verifier.combine ((x, r), answerList z) := hrunTable
      _ = V.verifier.run
          {w | finiteProof (V.addressBound.eval (encSuccinct3CNF x).length) T w = true}
          (x, r) := by
        rw [NonadaptiveProc.run, ← hanswers]

/-- The test of a table against a base proof system: on the code of an instance `x` and a word
`T`, it says whether the verifier accepts on every word of coins when the proof is read from the
table `T` on the words of length at most `addressBound |x|`. The test is computable, since the
words of coins are finitely many. -/
theorem BasePCP.exists_computable_tableTest (V : BasePCP) :
    ∃ test : List Bool × List Bool → Bool, Computable test ∧
      ∀ (x : Succinct3CNFInstance) (T : List Bool),
        test (encSuccinct3CNF x, T) = true ↔
          ∀ ρ : BitString (V.coins x), V.verifier.run
            {w | finiteProof (V.addressBound.eval (encSuccinct3CNF x).length) T w = true}
            (x, List.ofFn ρ) = true := by
  obtain ⟨rawCoins, tableRun, hcoins, hrun, hcoins_spec, hrun_spec⟩ :=
    V.exists_computable_tableRun
  have htriple : Computable fun p : (List Bool × List Bool) × List Bool =>
      (p.1.1, p.1.2, p.2) :=
    Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
  have htestRun : Computable fun p : (List Bool × List Bool) × List Bool =>
      tableRun (p.1.1, p.1.2, p.2) := hrun.comp htriple
  have hgood : ComputablePred (Function.uncurry fun p : List Bool × List Bool =>
      fun r => tableRun (p.1, p.2, r) = true) := by
    exact Computable.computablePred htestRun
  have henumerate : Computable fun p : List Bool × List Bool =>
      Cslib.BitString.enumList (rawCoins p.1) :=
    Cslib.BitString.primrec_enumList.to_comp.comp (hcoins.comp Computable.fst)
  have hall : ComputablePred (fun p : List Bool × List Bool =>
      ∀ r ∈ Cslib.BitString.enumList (rawCoins p.1), tableRun (p.1, p.2, r) = true) := by
    have hbad : ComputablePred (fun p : List Bool × List Bool =>
        ∃ r ∈ Cslib.BitString.enumList (rawCoins p.1),
          ¬ tableRun (p.1, p.2, r) = true) :=
      ComputablePred.exists_mem_list hgood.not henumerate
    exact hbad.not.of_eq fun p => by simp only [not_exists, not_and, not_not]
  let test : List Bool × List Bool → Bool := fun p =>
    decide (∀ r ∈ Cslib.BitString.enumList (rawCoins p.1), tableRun (p.1, p.2, r) = true)
  have htest : Computable test := by
    dsimp only [test]
    exact hall.decide
  refine ⟨test, htest, fun x T => ?_⟩
  change (decide (∀ r ∈ Cslib.BitString.enumList (rawCoins (encSuccinct3CNF x)),
    tableRun (encSuccinct3CNF x, T, r) = true) = true) ↔ _
  rw [decide_eq_true_eq, hcoins_spec x]
  constructor
  · intro h ρ
    have hρ : List.ofFn ρ ∈ Cslib.BitString.enumList (V.coins x) := by
      rw [Cslib.BitString.mem_enumList]
      simp
    simpa only [hrun_spec x T (List.ofFn ρ)] using h (List.ofFn ρ) hρ
  · intro h r hr
    rw [Cslib.BitString.enumList_eq_map_ofFn] at hr
    obtain ⟨ρ, hρ, hword⟩ := List.mem_map.mp hr
    subst r
    rw [hrun_spec x T (List.ofFn ρ)]
    exact h ρ

/-- Lay out a Boolean proof in blocks by word length, ordered within each block by `binaryValue`. -/
private def proofTable (p : List Bool → Bool) : ℕ → List Bool
  | 0 => [p []]
  | n + 1 => proofTable p n ++
      List.ofFn (fun i : Fin (2 ^ (n + 1)) => p (Cslib.BitString.binaryWord (n + 1) i))

private theorem length_proofTable (p : List Bool → Bool) (n : ℕ) :
    (proofTable p n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [proofTable]
  | succ n ih =>
    simp only [proofTable, List.length_append, List.length_ofFn, ih]
    rw [Nat.pow_succ]
    omega

private theorem getD_proofTable_tableIndex (p : List Bool → Bool) {n : ℕ}
    {w : List Bool} (hw : w.length ≤ n) :
    (proofTable p n).getD (tableIndex w) false = p w := by
  induction n with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    simp [proofTable, tableIndex, Cslib.BitString.binaryValue]
  | succ n ih =>
    by_cases hwb : w.length ≤ n
    · have hidx : tableIndex w < (proofTable p n).length := by
        rw [length_proofTable]
        dsimp [tableIndex]
        have hv := Cslib.BitString.binaryValue_lt_two_pow w
        have hp : 2 ^ (w.length + 1) ≤ 2 ^ (n + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hsmall : 2 ^ w.length - 1 + Cslib.BitString.binaryValue w <
            2 ^ (w.length + 1) - 1 := by omega
        exact hsmall.trans_le (Nat.sub_le_sub_right hp 1)
      rw [proofTable, List.getD_append _ _ _ _ hidx, ih hwb]
    · have hlen : w.length = n + 1 := by omega
      have hval : Cslib.BitString.binaryValue w < 2 ^ (n + 1) := by
        simpa [hlen] using Cslib.BitString.binaryValue_lt_two_pow w
      have hidx : (proofTable p n).length ≤ tableIndex w := by
        rw [length_proofTable]
        dsimp [tableIndex]
        rw [hlen]
        omega
      rw [proofTable, List.getD_append_right _ _ _ _ hidx]
      simp only [length_proofTable, tableIndex, hlen,
        Nat.add_sub_cancel_left]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_ite]
      split_ifs
      · simp only [Option.getD_some]
        rw [← hlen, Cslib.BitString.binaryWord_binaryValue]

/-- On a satisfiable instance with a positive number of label bits, some table of length
`2 ^ (addressBound |x| + 1) - 1` is accepted on every word of coins: the table of a proof given by
completeness, restricted to the words of length at most `addressBound |x|`, which contain all the
queries. -/
theorem BasePCP.exists_finite_table (V : BasePCP) {x : Succinct3CNFInstance}
    (hx : x ∈ Succinct3SAT) (hL : 0 < x.labelBits) :
    ∃ T : List Bool,
      T.length = 2 ^ (V.addressBound.eval (encSuccinct3CNF x).length + 1) - 1 ∧
        ∀ ρ : BitString (V.coins x), V.verifier.run
          {w | finiteProof (V.addressBound.eval (encSuccinct3CNF x).length) T w = true}
          (x, List.ofFn ρ) = true := by
  classical
  obtain ⟨B, hB⟩ := V.complete x hx hL
  let p : List Bool → Bool := fun w => decide (w ∈ B)
  let b := V.addressBound.eval (encSuccinct3CNF x).length
  let T := proofTable p b
  refine ⟨T, ?_, ?_⟩
  · exact length_proofTable p b
  · intro ρ
    have hqueries : ∀ j < V.verifier.count (x, List.ofFn ρ),
        V.verifier.query ((x, List.ofFn ρ), j) ∈ B ↔
          V.verifier.query ((x, List.ofFn ρ), j) ∈
            {w | finiteProof b T w = true} := by
      intro j hj
      have hlen := V.length_query_le x ρ j hj
      change (V.verifier.query ((x, List.ofFn ρ), j)).length ≤ b at hlen
      have htable : T.getD (tableIndex (V.verifier.query ((x, List.ofFn ρ), j))) false =
          p (V.verifier.query ((x, List.ofFn ρ), j)) := by
        dsimp [T]
        exact getD_proofTable_tableIndex p hlen
      change V.verifier.query ((x, List.ofFn ρ), j) ∈ B ↔
        finiteProof b T (V.verifier.query ((x, List.ofFn ρ), j)) = true
      change V.verifier.query ((x, List.ofFn ρ), j) ∈ B ↔
        decide ((V.verifier.query ((x, List.ofFn ρ), j)).length ≤ b) &&
          T.getD (tableIndex (V.verifier.query ((x, List.ofFn ρ), j))) false = true
      rw [htable]
      simp [p, hlen]
    have hrun := V.verifier.run_congr (B := B)
      (B' := {w | finiteProof b T w = true}) (i := (x, List.ofFn ρ)) hqueries
    rw [← hrun]
    exact hB ρ

/-- An honest proof by exhaustive search. The verifier of a base proof system is realized by
machines on raw words, the words it can ask on an instance have bounded length, and the coin
words are finitely many; so the first table accepted on all coin words, in a fixed enumeration of
the tables on the words of bounded length, is a computable function of the instance word and the
address. -/
theorem exists_computable_baseProof (V : BasePCP) :
    ∃ h : List Bool × List Bool → Bool, Computable h ∧
      ∀ x : Succinct3CNFInstance, x ∈ Succinct3SAT → 0 < x.labelBits →
        ∀ ρ : BitString (V.coins x),
          V.verifier.run {w | h (encSuccinct3CNF x, w) = true} (x, List.ofFn ρ) = true := by
  obtain ⟨test, htest, hiff⟩ := V.exists_computable_tableTest
  have hb : Computable fun u : List Bool => V.addressBound.eval u.length :=
    (primrec_eval V.addressBound).to_comp.comp Computable.list_length
  refine ⟨fun p => finiteProof (V.addressBound.eval p.1.length)
    (searchTable test (fun u => V.addressBound.eval u.length) p.1) p.2, ?_, ?_⟩
  · have h₁ : Computable fun p : List Bool × List Bool => V.addressBound.eval p.1.length :=
      hb.comp Computable.fst
    have h₂ : Computable fun p : List Bool × List Bool =>
        searchTable test (fun u => V.addressBound.eval u.length) p.1 :=
      (computable_searchTable htest hb).comp Computable.fst
    exact computable_finiteProof h₁ h₂ Computable.snd
  · intro x hx hL ρ
    obtain ⟨T, hT, hrun⟩ := V.exists_finite_table hx hL
    have hs := searchTable_spec test (fun u => V.addressBound.eval u.length) (encSuccinct3CNF x)
      ⟨T, hT, (hiff x T).2 hrun⟩
    exact (hiff x (searchTable test (fun u => V.addressBound.eval u.length)
      (encSuccinct3CNF x))).1 hs ρ

/-- A packing of pairs (instance word, address) into words whose length depends on the length of
the instance word only, for addresses of length at most `q |u|`. -/
structure Packing (q : Polynomial ℕ) where
  /-- The length of the packed words. -/
  lam : Polynomial ℕ
  /-- The packing. -/
  pack : List Bool × List Bool → List Bool
  /-- The inverse of the packing. -/
  unpack : List Bool → Option (List Bool × List Bool)
  /-- The packing is computable in polynomial time. -/
  pack_polyTime : ComputableInPolyTime pack (encProd encBits encBits) encBits
  /-- The inverse is computable. -/
  unpack_computable : Computable unpack
  /-- The length of a packed pair. -/
  length_pack : ∀ u w : List Bool, w.length ≤ q.eval u.length →
    (pack (u, w)).length = lam.eval u.length
  /-- The inverse recovers the pair. -/
  unpack_pack : ∀ u w : List Bool, w.length ≤ q.eval u.length → unpack (pack (u, w)) = some (u, w)

/-- Node 6.8.2 (padded pairs). -/
theorem exists_packing (q : Polynomial ℕ) : Nonempty (Packing q) := by
  let lam : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * q + Polynomial.C 2
  let pack (p : List Bool × List Bool) : List Bool :=
    Cslib.Encoding.delimit p.1 ++ (Cslib.Encoding.delimit p.2 ++
      List.replicate (2 * (q.eval p.1.length - p.2.length)) false)
  let unpack (z : List Bool) : Option (List Bool × List Bool) :=
    some (Cslib.Encoding.undelimit z,
      Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited z))
  have hlen₁ : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.length) (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)
  have hlen₂ : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.length) (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)
  have hq : ComputableInPolyTime
      (fun p : List Bool × List Bool => q.eval p.1.length) (encProd encBits encBits) encUnary :=
    (ComputableInPolyTime.unary_eval q).comp hlen₁
  have hdiff : ComputableInPolyTime
      (fun p : List Bool × List Bool => q.eval p.1.length - p.2.length)
      (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.unary_sub.comp (hq.prod hlen₂)
  have hcount : ComputableInPolyTime
      (fun p : List Bool × List Bool => 2 * (q.eval p.1.length - p.2.length))
      (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encIn := encProd encBits encBits) 2).prod hdiff)
  have hpadding : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        List.replicate (2 * (q.eval p.1.length - p.2.length)) false)
      (encProd encBits encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hcount
  have hpack : ComputableInPolyTime pack (encProd encBits encBits) encBits := by
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp
      (ComputableInPolyTime.fst encBits encBits))
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp
        (ComputableInPolyTime.snd encBits encBits)) hpadding)
  have hdecode : Computable (fun z : List Bool =>
      (Cslib.Encoding.undelimit z,
        Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited z))) := by
    have hUndelimit : Computable Cslib.Encoding.undelimit := by
      apply IsComputable.computable_bits
      obtain ⟨t, s, _, _, h⟩ := ComputableInPolyTime.undelimit.exists_bounds
      exact h.isComputable
    have hDrop : Computable Cslib.Encoding.dropDelimited := by
      apply IsComputable.computable_bits
      obtain ⟨t, s, _, _, h⟩ := ComputableInPolyTime.dropDelimited.exists_bounds
      exact h.isComputable
    exact Computable.pair hUndelimit (hUndelimit.comp hDrop)
  have hunpack : Computable unpack := by
    dsimp [unpack]
    exact Computable.option_some.comp hdecode
  refine ⟨⟨lam, pack, unpack, hpack, hunpack, ?_, ?_⟩⟩
  · intro u w hw
    simp [pack, lam, Cslib.Encoding.length_delimit, List.length_replicate,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega
  · intro u w hw
    simp [pack, unpack, Cslib.Encoding.undelimit_delimit_append,
      Cslib.Encoding.dropDelimited_delimit_append]

/-- The function on packed words that reads a function of pairs; `false` on the words that are
not packed pairs. -/
def packedProof {q : Polynomial ℕ} (P : Packing q) (h : List Bool × List Bool → Bool)
    (w : List Bool) : Bool :=
  match P.unpack w with
  | none => false
  | some p => h p

/-- Reading a computable function of pairs through a packing gives a computable function on
packed words. -/
theorem computable_packedProof {q : Polynomial ℕ} (P : Packing q)
    {h : List Bool × List Bool → Bool} (hh : Computable h) : Computable (packedProof P h) := by
  exact (Computable.option_casesOn P.unpack_computable (Computable.const false)
    (hh.comp Computable.snd).to₂).of_eq fun w => by
      dsimp [packedProof]
      cases P.unpack w <;> rfl

/-- On a packed pair `(u, w)` with `w` within the length bound, `packedProof` returns the value of
the function on `(u, w)`. -/
theorem packedProof_pack {q : Polynomial ℕ} (P : Packing q) (h : List Bool × List Bool → Bool)
    {u w : List Bool} (hw : w.length ≤ q.eval u.length) :
    packedProof P h (P.pack (u, w)) = h (u, w) := by
  simp only [packedProof, P.unpack_pack u w hw]

/-- The verifier of a base proof system with packed queries and an error exponent in its input:
on `((x, s), random bits)` it asks the packed pairs `(x, w)` for the queries `w` of the base
verifier on `x` and the given random bits, and decides as the base verifier does. -/
theorem BasePCP.exists_packedVerifier (V : BasePCP) (P : Packing V.addressBound) :
    ∃ W : NonadaptiveProc (encProd (encProd encSuccinct3CNF encUnary) encBits) encBool,
      ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (r : List Bool),
        W.run B ((x, s), r) =
          V.verifier.run {w | P.pack (encSuccinct3CNF x, w) ∈ B} (x, r) := by
  let toBase : (Succinct3CNFInstance × ℕ) × List Bool →
      Succinct3CNFInstance × List Bool := fun p => (p.1.1, p.2)
  have hinput : ComputableInPolyTime toBase
      (encProd (encProd encSuccinct3CNF encUnary) encBits)
      (encProd encSuccinct3CNF encBits) := by
    exact ((ComputableInPolyTime.fst encSuccinct3CNF encUnary).comp
        (ComputableInPolyTime.fst (encProd encSuccinct3CNF encUnary) encBits)).prod
      (ComputableInPolyTime.snd (encProd encSuccinct3CNF encUnary) encBits)
  have hqueryInput : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × ℕ) × List Bool) × ℕ => (toBase p.1, p.2))
      (encProd (encProd (encProd encSuccinct3CNF encUnary) encBits) encUnary)
      (encProd (encProd encSuccinct3CNF encBits) encUnary) := by
    exact ((hinput.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))
  have hbaseQuery := V.verifier.query_polyTime.comp hqueryInput
  have hx : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × ℕ) × List Bool) × ℕ => (toBase p.1).1)
      (encProd (encProd (encProd encSuccinct3CNF encUnary) encBits) encUnary)
      encSuccinct3CNF := by
    exact (ComputableInPolyTime.fst _ _).comp
      (hinput.comp (ComputableInPolyTime.fst _ _))
  have hxBits : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × ℕ) × List Bool) × ℕ =>
        encSuccinct3CNF (toBase p.1).1)
      (encProd (encProd (encProd encSuccinct3CNF encUnary) encBits) encUnary) encBits :=
    hx.of_enc_eq (encD := encBits) (g := fun p => encSuccinct3CNF (toBase p.1).1)
      (fun _ => rfl)
  have hqueryPair := hxBits.prod hbaseQuery
  have hcombineInput : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × ℕ) × List Bool) × List Bool => (toBase p.1, p.2))
      (encProd (encProd (encProd encSuccinct3CNF encUnary) encBits) encBits)
      (encProd (encProd encSuccinct3CNF encBits) encBits) := by
    exact ((hinput.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))
  let W : NonadaptiveProc (encProd (encProd encSuccinct3CNF encUnary) encBits) encBool := {
    count := fun p => V.verifier.count (toBase p)
    query := fun p => P.pack (encSuccinct3CNF (toBase p.1).1,
      V.verifier.query (toBase p.1, p.2))
    combine := fun p => V.verifier.combine (toBase p.1, p.2)
    count_polyTime := V.verifier.count_polyTime.comp hinput
    query_polyTime := P.pack_polyTime.comp hqueryPair
    combine_polyTime := V.verifier.combine_polyTime.comp hcombineInput
  }
  refine ⟨W, ?_⟩
  intro B x s r
  have hAnswers :
      truthTableAnswers (W.query ⁻¹' B) W.count ((x, s), r) =
        truthTableAnswers (V.verifier.query ⁻¹'
          {w | P.pack (encSuccinct3CNF x, w) ∈ B}) V.verifier.count (x, r) := by
    classical
    rw [truthTableAnswers_eq_map_range, truthTableAnswers_eq_map_range]
    simp only [W, toBase, Set.mem_preimage, Set.mem_ofPred_eq]
  change V.verifier.combine ((x, r),
    truthTableAnswers (W.query ⁻¹' B) W.count ((x, s), r)) =
      V.verifier.combine ((x, r), truthTableAnswers (V.verifier.query ⁻¹'
        {w | P.pack (encSuccinct3CNF x, w) ∈ B}) V.verifier.count (x, r))
  rw [hAnswers]

/-- Nodes 6.7 and 6.9 (packing and amplification). A base proof system with an honest proof `h`
gives a proof system whose honest proof is `h` read on packed pairs: the verifier with packed
queries, repeated `s` times on independent coins. -/
theorem BasePCP.exists_oraclePCP (V : BasePCP) (P : Packing V.addressBound)
    {h : List Bool × List Bool → Bool}
    (hh : ∀ x : Succinct3CNFInstance, x ∈ Succinct3SAT → 0 < x.labelBits →
      ∀ ρ : BitString (V.coins x),
        V.verifier.run {w | h (encSuccinct3CNF x, w) = true} (x, List.ofFn ρ) = true) :
    Nonempty (OraclePCP (packedProof P h)) := by
  obtain ⟨W, hW⟩ := V.exists_packedVerifier P
  have hm : ComputableInPolyTime (fun i : Succinct3CNFInstance × ℕ => V.coins i.1)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    V.coins_polyTime.comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun i : Succinct3CNFInstance × ℕ => i.2)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hcoins : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ => i.2 * V.coins i.1)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp (hk.prod hm)
  obtain ⟨R, hR⟩ := NonadaptiveProc.exists_forall_blocks (P := W)
    (m := fun i : Succinct3CNFInstance × ℕ => V.coins i.1)
    (k := fun i : Succinct3CNFInstance × ℕ => i.2) hm hk
  refine ⟨{
    lam := P.lam
    coins := fun i => i.2 * V.coins i.1
    verifier := R
    coins_polyTime := hcoins
    complete := ?_
    sound := ?_
  }⟩
  · intro x s B hx hpos hagree ρ
    apply (hR B (x, s) (List.ofFn ρ)).2
    intro j hj
    let m := V.coins x
    let block := (List.ofFn ρ).drop (j * m) |>.take m
    have hjm : j * m + m ≤ s * m := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
    have hblockLen : block.length = m := by
      dsimp [block]
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      dsimp [m] at hjm ⊢
      omega
    let ρ' : BitString m := BitString.ofList m block
    have hρ' : List.ofFn ρ' = block := BitString.ofFn_ofList hblockLen
    have hquery : ∀ i < V.verifier.count (x, block),
        V.verifier.query ((x, block), i) ∈
            {w | P.pack (encSuccinct3CNF x, w) ∈ B} ↔
          V.verifier.query ((x, block), i) ∈
            {w | h (encSuccinct3CNF x, w) = true} := by
      intro i hi
      change P.pack (encSuccinct3CNF x, V.verifier.query ((x, block), i)) ∈ B ↔
        h (encSuccinct3CNF x, V.verifier.query ((x, block), i)) = true
      have hi' : i < V.verifier.count (x, List.ofFn ρ') := by simpa [hρ'] using hi
      have hlen := V.length_query_le x ρ' i hi'
      have hpackLen := P.length_pack (encSuccinct3CNF x)
        (V.verifier.query ((x, List.ofFn ρ'), i)) hlen
      have hsame : V.verifier.query ((x, block), i) =
          V.verifier.query ((x, List.ofFn ρ'), i) := by rw [hρ']
      rw [hsame]
      have hagreePack := hagree (P.pack (encSuccinct3CNF x,
        V.verifier.query ((x, List.ofFn ρ'), i))) hpackLen
      rw [packedProof_pack P h hlen] at hagreePack
      exact hagreePack
    have hrun := V.verifier.run_congr hquery
    have hhonest := hh x hx hpos ρ'
    rw [hW, hrun]
    simpa [hρ'] using hhonest
  · intro x s B hx
    let m := V.coins x
    let oracle : Set (List Bool) := {w | P.pack (encSuccinct3CNF x, w) ∈ B}
    let G : List Bool → Prop := fun r => W.run B ((x, s), r) = true
    have hsingleCard :
        (Finset.univ.filter fun e : BitString m => W.run B ((x, s), List.ofFn e) = true).card =
        (Finset.univ.filter fun e : BitString m =>
          V.verifier.run oracle (x, List.ofFn e) = true).card := by
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hW]
    have hsingle : 2 *
        (Finset.univ.filter fun e : BitString m => W.run B ((x, s), List.ofFn e) = true).card ≤
          2 ^ m := by
      have hs := V.sound x oracle hx
      rw [← hsingleCard] at hs
      simpa [m, oracle] using hs
    have hrepCard :
        (Finset.univ.filter fun r : BitString (s * m) =>
          R.run B ((x, s), List.ofFn r) = true).card =
        (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card ^ s := by
      calc
        _ = (Finset.univ.filter fun r : BitString (s * m) =>
            ∀ j < s, W.run B ((x, s),
              ((List.ofFn r).drop (j * m)).take m) = true).card := by
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hR B (x, s) (List.ofFn r)
        _ = (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card ^ s := by
          simpa only [G] using (card_filter_forall_block_eq (m := m) (k := s) G)
    change 2 ^ s *
      (Finset.univ.filter fun r : BitString (s * m) =>
        R.run B ((x, s), List.ofFn r) = true).card ≤ 2 ^ (s * m)
    rw [hrepCard]
    have hpow : 2 ^ s * (Finset.univ.filter fun e : BitString m =>
        G (List.ofFn e)).card ^ s ≤ 2 ^ (s * m) := by
      calc
        _ = (2 * (Finset.univ.filter fun e : BitString m =>
            G (List.ofFn e)).card) ^ s :=
          (Nat.mul_pow 2 _ s).symm
        _ ≤ (2 ^ m) ^ s := by gcongr
        _ = 2 ^ (s * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
    exact hpow

end Cslib.Complexity.MIP
