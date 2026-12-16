/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.CorrectionProbability
public import KolmogorovFrontier.RandomStringsOracle.PCP.Base
public import KolmogorovFrontier.RandomStringsOracle.Selector.DecodedSoundness
public import KolmogorovFrontier.RandomStringsOracle.Selector.Defs
public import KolmogorovFrontier.RandomStringsOracle.Selector.HonestTable
public import KolmogorovFrontier.RandomStringsOracle.Selector.TwoKeys
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse

/-!
# The selector for two keys, and from two keys to many

The honest proof of the selector is an explicit table for the **largest** satisfying assignment:
its point table is the multilinear extension of that assignment, the round accepts it on all
coins, and the correction procedure returns the value of the extension at every point of the
field, on all coins. Such a table is computable (`IsLexMaxProof`,
`exists_computable_isLexMaxProof`, from
`KolmogorovFrontier.RandomStringsOracle.Selector.HonestTable`).

A selector for two keys tests both candidate proofs by the amplified round; if both pass, it
finds the first variable at which the two decoded assignments differ, by identity tests on
subcubes with amplified evaluation, and prefers the key according to the decision rule
(Hirahara, *Identifying an honest `EXP^NP` oracle among many*, CCC 2015, Section 4.1; the parts
are in `KolmogorovFrontier.RandomStringsOracle.Selector.KeyTests`,
`KolmogorovFrontier.RandomStringsOracle.Selector.FirstDifference`
and `KolmogorovFrontier.RandomStringsOracle.Selector.TwoKeys`). A selector for many keys runs the
selector for two keys on all ordered pairs and takes a unanimous row (ECCC TR20-050, footnote 11).

## Main definitions

* `Cslib.Complexity.MIP.PairSelector`.

## Main results

* `Cslib.Complexity.MIP.exists_computable_isLexMaxProof`,
  `Cslib.Complexity.MIP.exists_pairSelector_of_isLexMaxProof`,
  `Cslib.Complexity.MIP.exists_pairSelector`,
  `Cslib.Complexity.MIP.PairSelector.exists_selector`.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open MvPolynomial Probability Turing.MultiTapeTM
open Cslib.Encoding (encNat)
open scoped ENNReal

/-- The explicit honest table. There is a computable honest table of
the largest satisfying assignment. The assignment is computed by exhaustive search; the layers
of the table are the multilinear extension, its restrictions to axis-parallel lines, the
coefficients of its restrictions to all lines, and the rows of the sum-check. -/
theorem exists_computable_isLexMaxProof :
    ∃ (h : List Bool × List Bool → Bool) (q : Polynomial ℕ),
      Computable h ∧ IsLexMaxProof h q := by
  obtain ⟨q, hq⟩ := exists_isHonestTable_truncate
  obtain ⟨tab, htab, htabσ⟩ := exists_computable_lexMaxTable
  obtain ⟨h, hcomp, hh⟩ := exists_computable_isHonestTable htab q
    fun x c hc hL σ hσ => by
      obtain ⟨π, hπ⟩ := exists_isHonestTable x c hc hL σ hσ
      refine ⟨_, hq x σ π hπ, fun y hy => ?_⟩
      simp only [decide_eq_false (Nat.not_le.mpr hy), Bool.false_and]
  refine ⟨h, q, hcomp, fun x c hc hL σ hσ p _ hp => ?_⟩
  obtain ⟨⟨hacc, hrest⟩, hzero⟩ := hh x c hc hL σ hσ.1 (htabσ x c hc hL σ hσ)
  obtain ⟨hpoint, hcorr⟩ := hrest p hp
  exact ⟨assignmentPoly p σ, multilinearExtension_mem_restrictDegree _,
    fun b => eval_multilinearExtension _ b, hzero, hacc, fun z => congrFun hpoint z, hcorr⟩

open Classical in
/-- A selector for two keys. Its input is an instance `x`, a label, an error exponent `s` (in
unary), two keys and a word of `coins (x, s)` random bits. If one of the two keys is honest for
`g` at the length `lam |x|`, the program errs on at most a `2 ^ (-s)` fraction of the random
words. -/
structure PairSelector (g : List Bool → Bool) where
  /-- The length of the words on which an honest key has to agree with `g`. -/
  lam : Polynomial ℕ
  /-- The number of random bits, on an instance and an error exponent. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The oracle program, on `(((x, lab), s, c₀, c₁), random bits)`. -/
  program : ((Succinct3CNFInstance × ℕ) × ℕ × List Bool × List Bool) × List Bool →
    WordQueryComp Unit Bool
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- The program is a deterministic polynomial-time oracle program. -/
  program_polyTime : IsOraclePPTOn
    (encProd (encProd (encProd encSuccinct3CNF encNat) (encProd encUnary (encProd encBits encBits)))
      encBits) encBool
    (fun i => OracleComp.interpret ProbOracleComp.query (program i))
  /-- Correctness with error `2 ^ (-s)`. -/
  correct : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab s : ℕ) (c₀ c₁ : List Bool),
    IsHonestKey g lam B x c₀ ∨ IsHonestKey g lam B x c₁ →
    2 ^ s * (Finset.univ.filter fun ρ : BitString (coins (x, s)) =>
      OracleComp.interpret (m := Id) (languageOracle B)
          (program (((x, lab), s, c₀, c₁), List.ofFn ρ)) ≠
        decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤ 2 ^ coins (x, s)

/-- The selector for two keys. For an honest table `h` of the largest satisfying
assignment and a packing of its addresses there is a selector for two keys whose honest function
is `h` read on packed pairs. -/
theorem exists_pairSelector_of_isLexMaxProof {h : List Bool × List Bool → Bool}
    {q : Polynomial ℕ} (hh : IsLexMaxProof h q) (P : Packing q) :
    Nonempty (PairSelector (packedProof P h)) := by
  obtain ⟨V⟩ := exists_keyVerifier P
  obtain ⟨E⟩ := exists_pointEvaluator P
  obtain ⟨T⟩ := E.exists_subcubeTester
  obtain ⟨D⟩ := T.exists_differenceFinder
  obtain ⟨program, hprogram, hrun⟩ := exists_program_pairRun V E D
  have hs : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => (xs.1, xs.2 + 2))
      (encProd encSuccinct3CNF encUnary) (encProd encSuccinct3CNF encUnary) :=
    (ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).unary_add' (.const 2))
  refine ⟨{
    lam := P.lam
    coins := pairCoins V E D
    program := program
    coins_polyTime := ?_
    program_polyTime := hprogram
    correct := fun B x lab s c₀ c₁ hc => ?_ }⟩
  · exact (((ComputableInPolyTime.const 2).unary_mul' (V.coins_polyTime.comp hs)).unary_add'
      (D.coins_polyTime.comp hs)).unary_add'
      ((ComputableInPolyTime.const 4).unary_mul' (E.coins_polyTime.comp hs))
  · simpa only [hrun] using card_pairRun_ne_le hh V E D B x lab s c₀ c₁ hc

/-- For two keys: there is a computable function with a selector for two
keys. -/
theorem exists_pairSelector :
    ∃ g : List Bool → Bool, Computable g ∧ Nonempty (PairSelector g) := by
  obtain ⟨h, q, hc, hh⟩ := exists_computable_isLexMaxProof
  obtain ⟨P⟩ := exists_packing q
  exact ⟨packedProof P h, computable_packedProof P hc, exists_pairSelector_of_isLexMaxProof hh P⟩

private def manyRowChoice (cs : List (List Bool))
    (answers : ℕ → ℕ → Bool) : Bool :=
  ((List.range cs.length).find? fun i =>
    (List.range cs.length).all fun j => decide (answers i j = answers i 0)).map
      (fun i => answers i 0) |>.getD false

private noncomputable def manyPairAnswer {g : List Bool → Bool}
    (P : PairSelector g) (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab M : ℕ)
    (cs : List (List Bool)) (ρ : List Bool) (i j : ℕ) : Bool :=
  if i < cs.length ∧ j < cs.length then
    let m := P.coins (x, 2 * M + 4)
    OracleComp.interpret (m := Id) (languageOracle B)
      (P.program (((x, lab), 2 * M + 4, cs.getD i [], cs.getD j []),
        (ρ.drop ((i * M + j) * m)).take m))
  else false

private noncomputable def manyRun {g : List Bool → Bool} (P : PairSelector g)
    (B : Set (List Bool)) (input : ((Succinct3CNFInstance × ℕ) × ℕ × List (List Bool)))
    (ρ : List Bool) : Bool :=
  let x := input.1.1
  let lab := input.1.2
  let M := input.2.1
  let cs := input.2.2
  manyRowChoice cs
    (manyPairAnswer P B x lab M cs ρ)

private noncomputable def manyProgram {g : List Bool → Bool} (P : PairSelector g)
    (z : ((Succinct3CNFInstance × ℕ) × ℕ × List (List Bool)) × List Bool) :
    WordQueryComp Unit Bool := by
  let input := z.1
  let ρ := z.2
  let x := input.1.1
  let lab := input.1.2
  let M := input.2.1
  let cs := input.2.2
  let m := P.coins (x, 2 * M + 4)
  exact (((List.range (M * M)).mapM fun n => do
      let i := n / M
      let j := n % M
      if i < cs.length ∧ j < cs.length then
        P.program (((x, lab), 2 * M + 4, cs.getD i [], cs.getD j []),
          (ρ.drop (n * m)).take m)
      else pure false).map fun (outs : List Bool) =>
      manyRowChoice cs (fun i j => outs.getD (i * M + j) false))

/-- The batched program (the pair program
`P.program` run, with the error exponent `2 M + 4` and the disjoint coin blocks
`(ρ.drop (n * m)).take m` of `m = P.coins (x, 2 M + 4)` bits, on the pair `(n / M, n % M)` of keys
for each `n < M * M`, then the first unanimous row of the answers) is one deterministic
polynomial-time oracle program. -/
private theorem isOraclePPTOn_manyProgram {g : List Bool → Bool}
    (P : PairSelector g) :
    IsOraclePPTOn
      (encProd (encProd (encProd encSuccinct3CNF encNat)
        (encProd encUnary (encList encBits))) encBits) encBool
      (fun z => OracleComp.interpret ProbOracleComp.query (manyProgram P z)) := by
  let inputEnc := encProd (encProd (encProd encSuccinct3CNF encNat)
    (encProd encUnary (encList encBits))) encBits
  let pairInputEnc := encProd inputEnc encNat
  have hM2 : ComputableInPolyTime (fun z : _ × List Bool => z.1.2.1 ^ 2)
      inputEnc encUnary := by
    fun_prop
  have hlist : ComputableInPolyTime (fun z : _ × List Bool =>
      List.range (z.1.2.1 * z.1.2.1)) inputEnc (encList encNat) := by
    simpa [Function.comp_def, pow_two] using
      (ComputableInPolyTime.range_binary.comp hM2)
  have hmarg : ComputableInPolyTime
      (fun p : (_ × List Bool) × ℕ =>
        (p.1.1.1.1, 2 * p.1.1.2.1 + 4)) pairInputEnc
      (encProd encSuccinct3CNF encUnary) := by
    fun_prop
  have hindex : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.2)
      pairInputEnc encNat := ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.1.1.2.1)
      pairInputEnc encUnary := by
    fun_prop
  have hMbin := ComputableInPolyTime.unary_to_binary.comp hM
  have hquot : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
      p.2 / p.1.1.2.1) pairInputEnc encNat :=
    ComputableInPolyTime.binary_div' hindex hMbin
  have hrem : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
      p.2 % p.1.1.2.1) pairInputEnc encNat :=
    ComputableInPolyTime.binary_mod' hindex hMbin
  have hkeys : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.1.1.2.2)
      pairInputEnc (encList encBits) := by
    fun_prop
  have hkey₀ := ComputableInPolyTime.listGetD_binary
    (encA := encBits) (encL := encList encBits) [] hkeys hquot
  have hkey₁ := ComputableInPolyTime.listGetD_binary
    (encA := encBits) (encL := encList encBits) [] hkeys hrem
  have hrho : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.1.2)
      pairInputEnc encBits := by
    fun_prop
  have hrhoLength : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.1.2.length)
      pairInputEnc encUnary := by
    fun_prop
  have hoffset : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.2 * (P.coins
      (p.1.1.1.1, 2 * p.1.1.2.1 + 4))) pairInputEnc encNat := by
    exact ComputableInPolyTime.binary_mul' hindex
      (ComputableInPolyTime.unary_to_binary.comp (P.coins_polyTime.comp hmarg))
  have hblock : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
      (p.1.2.drop (p.2 * (P.coins (p.1.1.1.1, 2 * p.1.1.2.1 + 4)))).take
        (P.coins (p.1.1.1.1, 2 * p.1.1.2.1 + 4))) pairInputEnc encBits := by
    have hcap := ComputableInPolyTime.binary_min_unary' hrhoLength hoffset
    have hdrop := ComputableInPolyTime.bitsDropWithInput hrho hcap
    have htake := ComputableInPolyTime.bitsTakeWithInput hdrop (P.coins_polyTime.comp hmarg)
    exact htake.of_enc_eq fun p => by
      simp only [encBits_apply, Function.comp_apply]
      apply congrArg (fun w : List Bool => w.take
        (P.coins (p.1.1.1.1, 2 * p.1.1.2.1 + 4)))
      rw [Nat.min_comm]
      exact List.drop_eq_drop_min
  have hprepare : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
      ((p.1.1.1, (2 * p.1.1.2.1 + 4, (p.1.1.2.2.getD (p.2 / p.1.1.2.1) [],
        p.1.1.2.2.getD (p.2 % p.1.1.2.1) []))),
        (p.1.2.drop (p.2 * (P.coins (p.1.1.1.1, 2 * p.1.1.2.1 + 4)))).take
          (P.coins (p.1.1.1.1, 2 * p.1.1.2.1 + 4)))) pairInputEnc
      (encProd (encProd (encProd encSuccinct3CNF encNat)
        (encProd encUnary (encProd encBits encBits))) encBits) := by
    have hxlab : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ => p.1.1.1)
        pairInputEnc (encProd encSuccinct3CNF encNat) := by
      fun_prop
    have hshift : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
        2 * p.1.1.2.1 + 4) pairInputEnc encUnary := by
      fun_prop
    exact ((hxlab.prod (hshift.prod (hkey₀.prod hkey₁))).prod hblock)
  have hcsLength : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
      p.1.1.2.2.length) pairInputEnc encUnary := by
    fun_prop
  have hcsLengthBin := ComputableInPolyTime.unary_to_binary.comp hcsLength
  have hbelow₀ := ComputableInPolyTime.binary_lt' hquot hcsLengthBin
  have hbelow₁ := ComputableInPolyTime.binary_lt' hrem hcsLengthBin
  have hcondition : ComputableInPolyTime (fun p : (_ × List Bool) × ℕ =>
      decide (p.2 / p.1.1.2.1 < p.1.1.2.2.length ∧
        p.2 % p.1.1.2.1 < p.1.1.2.2.length)) pairInputEnc encBool := by
    exact (ComputableInPolyTime.bool_and' hbelow₀ hbelow₁).of_enc_eq fun p =>
      congrArg encBool (by simp)
  have hyes := P.program_polyTime.preprocess hprepare
  have hno : IsOraclePPTOn (Operation := Unit) pairInputEnc encBool
      (fun _ => pure false) := by
    exact (ComputableInPolyTime.const false).isOraclePPTOn
  have hbody : IsOraclePPTOn pairInputEnc encBool (Function.uncurry fun z n =>
      if n / z.1.2.1 < z.1.2.2.length ∧ n % z.1.2.1 < z.1.2.2.length then
        OracleComp.interpret ProbOracleComp.query (P.program
          ((z.1.1, (2 * z.1.2.1 + 4,
            (z.1.2.2.getD (n / z.1.2.1) [], z.1.2.2.getD (n % z.1.2.1) []))),
            (z.2.drop (n * P.coins (z.1.1.1, 2 * z.1.2.1 + 4))).take
              (P.coins (z.1.1.1, 2 * z.1.2.1 + 4))))
      else pure false) := by
    exact IsOraclePPTOn.ite hcondition hyes hno
  have htraverse : IsOraclePPTOn inputEnc (encList encBool)
      (fun z => (List.range (z.1.2.1 * z.1.2.1)).mapM fun n =>
        if n / z.1.2.1 < z.1.2.2.length ∧ n % z.1.2.1 < z.1.2.2.length then
          OracleComp.interpret ProbOracleComp.query (P.program
            ((z.1.1, (2 * z.1.2.1 + 4,
              (z.1.2.2.getD (n / z.1.2.1) [], z.1.2.2.getD (n % z.1.2.1) []))),
              (z.2.drop (n * P.coins (z.1.1.1, 2 * z.1.2.1 + 4))).take
                (P.coins (z.1.1.1, 2 * z.1.2.1 + 4))))
        else pure false) := by
    refine IsOraclePPTOn.mapM_with_of_bounded_output (input := inputEnc)
      (item := encNat) (output := encBool) (fallback := 0) hlist hbody
      (ComputableInPolyTime.const 1) ?_
    intro z n b hb
    simp [encBool_apply]
  have hfinish : ComputableInPolyTime (fun p : (_ × List Bool) × List Bool =>
      manyRowChoice p.1.1.2.2
        (fun i j => p.2.getD (i * p.1.1.2.1 + j) false))
      (encProd inputEnc (encList encBool)) encBool := by
    unfold manyRowChoice
    fun_prop
  have hfinal := htraverse.map_with (f := fun z outs =>
      manyRowChoice z.1.2.2
        (fun i j => outs.getD (i * z.1.2.1 + j) false)) hfinish
  have hcommute (xs : List ℕ) (f : ℕ → WordQueryComp Unit Bool) :
      OracleComp.interpret ProbOracleComp.query (xs.mapM f) =
        xs.mapM fun n => OracleComp.interpret ProbOracleComp.query (f n) := by
    induction xs with
    | nil => simp only [List.mapM_nil, OracleComp.interpret_pure]
    | cons n xs ih =>
      simp only [List.mapM_cons, OracleComp.interpret_bind, ih,
        OracleComp.interpret_pure]
  apply hfinal.congr
  intro z State oracle s
  change ProbOracleComp.runWith oracle
      ((fun outs => manyRowChoice z.1.2.2
        (fun i j => outs.getD (i * z.1.2.1 + j) false)) <$>
        (List.range (z.1.2.1 * z.1.2.1)).mapM (fun n =>
          if n / z.1.2.1 < z.1.2.2.length ∧ n % z.1.2.1 < z.1.2.2.length then
            OracleComp.interpret ProbOracleComp.query (P.program
              ((z.1.1, (2 * z.1.2.1 + 4,
                (z.1.2.2.getD (n / z.1.2.1) [], z.1.2.2.getD (n % z.1.2.1) []))),
                (z.2.drop (n * P.coins (z.1.1.1, 2 * z.1.2.1 + 4))).take
                  (P.coins (z.1.1.1, 2 * z.1.2.1 + 4))))
          else pure false)) s =
    ProbOracleComp.runWith oracle
      (OracleComp.interpret ProbOracleComp.query
        ((fun outs => manyRowChoice z.1.2.2
          (fun i j => outs.getD (i * z.1.2.1 + j) false)) <$>
          (List.range (z.1.2.1 * z.1.2.1)).mapM (fun n =>
            if n / z.1.2.1 < z.1.2.2.length ∧ n % z.1.2.1 < z.1.2.2.length then
              P.program (((z.1.1, 2 * z.1.2.1 + 4,
                z.1.2.2.getD (n / z.1.2.1) [], z.1.2.2.getD (n % z.1.2.1) [])),
                (z.2.drop (n * P.coins (z.1.1.1, 2 * z.1.2.1 + 4))).take
                  (P.coins (z.1.1.1, 2 * z.1.2.1 + 4)))
            else pure false))) s
  rw [OracleComp.interpret_map]
  rw [hcommute (List.range (z.1.2.1 * z.1.2.1))]
  have hpointwise (n : ℕ) :
      (if n / z.1.2.1 < z.1.2.2.length ∧ n % z.1.2.1 < z.1.2.2.length then
        OracleComp.interpret ProbOracleComp.query (P.program
          ((z.1.1, (2 * z.1.2.1 + 4,
            (z.1.2.2.getD (n / z.1.2.1) [], z.1.2.2.getD (n % z.1.2.1) []))),
            (z.2.drop (n * P.coins (z.1.1.1, 2 * z.1.2.1 + 4))).take
              (P.coins (z.1.1.1, 2 * z.1.2.1 + 4))))
      else pure false) =
        OracleComp.interpret ProbOracleComp.query (if
          n / z.1.2.1 < z.1.2.2.length ∧ n % z.1.2.1 < z.1.2.2.length then
          P.program (((z.1.1.1, z.1.1.2), 2 * z.1.2.1 + 4,
            z.1.2.2.getD (n / z.1.2.1) [], z.1.2.2.getD (n % z.1.2.1) []),
            (z.2.drop (n * P.coins (z.1.1.1, 2 * z.1.2.1 + 4))).take
              (P.coins (z.1.1.1, 2 * z.1.2.1 + 4)))
        else pure false) := by
    split_ifs <;> simp
  rw [congrArg (fun f => (List.range (z.1.2.1 * z.1.2.1)).mapM f)
    (funext hpointwise)]

/-- When there are at most `M` keys, the
batched program computes, against the oracle `languageOracle B`, the first unanimous row of the
table of the pair answers (entry `(i, j)`: the pair program on keys `i`, `j` with coin block
number `i * M + j`). -/
private theorem interpret_manyProgram_eq_manyRun {g : List Bool → Bool}
    (P : PairSelector g) (B : Set (List Bool))
    (z : ((Succinct3CNFInstance × ℕ) × ℕ × List (List Bool)) × List Bool)
    (hcs : z.1.2.2.length ≤ z.1.2.1) :
    OracleComp.interpret (m := Id) (languageOracle B) (manyProgram P z) =
      manyRun P B z.1 z.2 := by
  obtain ⟨⟨⟨x, lab⟩, M, cs⟩, ρ⟩ := z
  simp only at hcs
  unfold manyProgram manyRun
  have hmap : ∀ (xs : List ℕ) (f : ℕ → WordQueryComp Unit Bool),
      OracleComp.interpret (m := Id) (languageOracle B) (xs.mapM f) =
        xs.map fun n => OracleComp.interpret (m := Id) (languageOracle B) (f n) := by
    intro xs f
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_pure,
        List.map_cons]
      rw [← ih]
      rfl
  refine (OracleComp.interpret_map (m := Id) _ _ _).trans ?_
  rw [hmap]
  have hcongr : ∀ (a b : ℕ → ℕ → Bool),
      (∀ i j, i < cs.length → j < cs.length → a i j = b i j) →
      manyRowChoice cs a = manyRowChoice cs b := by
    intro a b hab
    unfold manyRowChoice
    have key : ∀ l : List ℕ, (∀ i ∈ l, i < cs.length) →
        (l.find? fun i => (List.range cs.length).all fun j => decide (a i j = a i 0)).map
          (fun i => a i 0) =
        (l.find? fun i => (List.range cs.length).all fun j => decide (b i j = b i 0)).map
          (fun i => b i 0) := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons i l ih =>
        intro hl
        have hi : i < cs.length := hl i (List.mem_cons_self ..)
        have h0 : 0 < cs.length := lt_of_le_of_lt (Nat.zero_le i) hi
        have hpred : ((List.range cs.length).all fun j => decide (a i j = a i 0)) =
            ((List.range cs.length).all fun j => decide (b i j = b i 0)) := by
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range]
          refine forall_congr' fun j => imp_congr_right fun hj => ?_
          rw [hab i j hi hj, hab i 0 hi h0]
        rw [List.find?_cons, List.find?_cons, hpred]
        cases hb : ((List.range cs.length).all fun j => decide (b i j = b i 0))
        · exact ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
        · simp [hab i 0 hi h0]
    have := key (List.range cs.length) fun i hi => List.mem_range.mp hi
    rw [this]
  refine (hcongr _ _ ?_)
  intro i j hi hj
  have hiM : i < M := lt_of_lt_of_le hi hcs
  have hjM : j < M := lt_of_lt_of_le hj hcs
  have hij : i * M + j < M * M := by nlinarith
  have hdiv : (i * M + j) / M = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hjM, Nat.zero_add]
  have hmod : (i * M + j) % M = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjM]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hij,
    Option.map_some, Option.getD_some, hdiv, hmod, manyPairAnswer, hi, hj,
    and_self, ite_true]

private noncomputable def manyGoodPairs {g : List Bool → Bool}
    (P : PairSelector g) (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab M h : ℕ)
    (cs : List (List Bool)) (ρ : List Bool) : Prop := by
  classical
  exact ∀ i j, i < cs.length → j < cs.length → (i = h ∨ j = h) →
    manyPairAnswer P B x lab M cs ρ i j =
      decide ((x, lab) ∈ LexMaxSuccinct3SAT)

open Classical in
/-- For one ordered
pair meeting the honest key, the corresponding block of the independent coins errs on at most the
same fraction as a single run of the pair selector. -/
private theorem card_pairAnswer_ne_le_pow {g : List Bool → Bool}
    (P : PairSelector g) (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab M h : ℕ)
    (cs : List (List Bool)) (hcs : cs.length ≤ M)
    (hhonest : IsHonestKey g P.lam B x (cs.getD h [])) (i j : ℕ)
    (hi : i < cs.length) (hj : j < cs.length) (htouch : i = h ∨ j = h) :
    2 ^ (2 * M + 4) *
      (Finset.univ.filter fun ρ : BitString (M ^ 2 * P.coins (x, 2 * M + 4)) =>
        manyPairAnswer P B x lab M cs (List.ofFn ρ) i j ≠
          decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card ≤
      2 ^ (M ^ 2 * P.coins (x, 2 * M + 4)) := by
  classical
  let m := P.coins (x, 2 * M + 4)
  let N := M ^ 2 * m
  let s := 2 * M + 4
  let target := decide ((x, lab) ∈ LexMaxSuccinct3SAT)
  let run (w : List Bool) := OracleComp.interpret (m := Id) (languageOracle B)
    (P.program (((x, lab), s, cs.getD i [], cs.getD j []), w))
  let bad (w : List Bool) := run w ≠ target
  have hhonestPair : IsHonestKey g P.lam B x (cs.getD i []) ∨
      IsHonestKey g P.lam B x (cs.getD j []) := by
    rcases htouch with hiH | hjH
    · subst i
      exact Or.inl hhonest
    · subst j
      exact Or.inr hhonest
  have hsingle : 2 ^ s *
      (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card ≤ 2 ^ m := by
    simpa [bad, run, target, s, m] using
      (P.correct B x lab s (cs.getD i []) (cs.getD j []) hhonestPair)
  have hiM : i < M := lt_of_lt_of_le hi hcs
  have hjM : j < M := lt_of_lt_of_le hj hcs
  have hindex : i * M + j < M ^ 2 := by
    calc
      i * M + j < i * M + M := Nat.add_lt_add_left hjM _
      _ = (i + 1) * M := by simp [Nat.add_mul]
      _ ≤ M * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hiM)
      _ = M ^ 2 := by rw [pow_two]
  have hindexSucc : i * M + j + 1 ≤ M ^ 2 := Nat.succ_le_of_lt hindex
  have hblockEnd : (i * M + j) * m + m ≤ N := by
    calc
      (i * M + j) * m + m = (i * M + j + 1) * m := by simp [Nat.add_mul]
      _ ≤ M ^ 2 * m := Nat.mul_le_mul_right m hindexSucc
  let start := (i * M + j) * m
  have hstart : start ≤ N := by dsimp [start]; omega
  have htail : m ≤ N - start := by dsimp [start]; omega
  have htotalBlockCount :
      (Finset.univ.filter fun ρ : BitString N =>
        bad (((List.ofFn ρ).drop start).take m)).card =
        2 ^ (N - m) * (Finset.univ.filter fun ρ : BitString m =>
          bad (List.ofFn ρ)).card := by
    have hsplit := BitString.card_filter_take_drop hstart
      (fun _ : List Bool => True) (fun w : List Bool => bad (w.take m))
    have hsuffix := BitString.card_filter_take htail
      (fun w : List Bool => bad (w.take m))
    have hbaseCount :
        (Finset.univ.filter fun ρ : BitString m =>
          bad ((List.ofFn ρ).take m)).card =
        (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro ρ _
      rw [List.take_of_length_le (by simp)]
    have hsuffix' :
        (Finset.univ.filter fun ρ : BitString (N - start) =>
          bad ((List.ofFn ρ).take m)).card =
        2 ^ ((N - start) - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
      calc
        _ = (Finset.univ.filter fun ρ : BitString (N - start) =>
            bad (((List.ofFn ρ).take m).take m)).card := by
          apply congrArg Finset.card
          apply Finset.filter_congr
          intro ρ _
          rw [List.take_take, Nat.min_self]
        _ = 2 ^ ((N - start) - m) *
            (Finset.univ.filter fun ρ : BitString m =>
              bad ((List.ofFn ρ).take m)).card := hsuffix
        _ = 2 ^ ((N - start) - m) *
            (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card :=
          congrArg (fun n => 2 ^ ((N - start) - m) * n) hbaseCount
    have hprefix : (Finset.univ.filter fun ρ : BitString start => True).card = 2 ^ start := by
      simp [BitString]
    have hexponent : start + ((N - start) - m) = N - m := by omega
    calc
      _ = (Finset.univ.filter fun ρ : BitString N =>
          True ∧ bad (((List.ofFn ρ).drop start).take m)).card := by
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro ρ _
        simp
      _ = (Finset.univ.filter fun ρ : BitString start => True).card *
          (Finset.univ.filter fun ρ : BitString (N - start) =>
            bad ((List.ofFn ρ).take m)).card := by
        simpa using hsplit
      _ = 2 ^ start * (2 ^ ((N - start) - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) := by
        rw [hprefix]
        exact congrArg (fun n => 2 ^ start * n) hsuffix'
      _ = 2 ^ (N - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
        calc
          2 ^ start * (2 ^ ((N - start) - m) *
              (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) =
              (2 ^ start * 2 ^ ((N - start) - m)) *
                (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by ac_rfl
          _ = 2 ^ (N - m) *
              (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card := by
            rw [← pow_add, hexponent]
  have hanswer (ρ : BitString N) :
      manyPairAnswer P B x lab M cs (List.ofFn ρ) i j =
        run (((List.ofFn ρ).drop start).take m) := by
    simp [manyPairAnswer, run, start, m, s, hi, hj]
  have hscaled : 2 ^ s *
      (Finset.univ.filter fun ρ : BitString N =>
        manyPairAnswer P B x lab M cs (List.ofFn ρ) i j ≠ target).card ≤
      2 ^ N := by
    have hfilter :
        (Finset.univ.filter fun ρ : BitString N =>
          manyPairAnswer P B x lab M cs (List.ofFn ρ) i j ≠ target) =
        (Finset.univ.filter fun ρ : BitString N =>
          bad (((List.ofFn ρ).drop start).take m)) := by
      apply Finset.filter_congr
      intro ρ _
      simp only [hanswer, bad, run, target]
    rw [hfilter]
    rw [htotalBlockCount]
    calc
      2 ^ s * (2 ^ (N - m) *
          (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) =
          (2 ^ s * (Finset.univ.filter fun ρ : BitString m => bad (List.ofFn ρ)).card) *
            2 ^ (N - m) := by ac_rfl
      _ ≤ 2 ^ m * 2 ^ (N - m) := Nat.mul_le_mul_right _ hsingle
      _ = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le (by dsimp [N]; omega)]
  simpa [s, N, m] using hscaled

open Classical in
/-- Among the `M²` independent pair blocks,
the row and column meeting an honest key are all correct with probability at least `15/16`. The
statement applies to every admissible list and honest index; blocks for padded slots are unused
and impose no additional correctness condition. -/
private theorem le_card_manyGoodPairs {g : List Bool → Bool}
    (P : PairSelector g) (B : Set (List Bool)) (x : Succinct3CNFInstance) (lab M h : ℕ)
    (cs : List (List Bool)) (hcs : cs.length ≤ M) (hh : h < cs.length)
    (hhonest : IsHonestKey g P.lam B x (cs.getD h [])) :
    15 * 2 ^ (M ^ 2 * P.coins (x, 2 * M + 4)) ≤
      16 * (Finset.univ.filter fun ρ : BitString (M ^ 2 * P.coins (x, 2 * M + 4)) =>
        manyGoodPairs P B x lab M h cs (List.ofFn ρ)).card := by
  classical
  let m := P.coins (x, 2 * M + 4)
  let N := M ^ 2 * m
  let s := 2 * M + 4
  let target := decide ((x, lab) ∈ LexMaxSuccinct3SAT)
  let Good : BitString N → Prop := fun ρ =>
    manyGoodPairs P B x lab M h cs (List.ofFn ρ)
  let relevant (ij : Fin M × Fin M) : Prop :=
    ij.1.val < cs.length ∧ ij.2.val < cs.length ∧ (ij.1.val = h ∨ ij.2.val = h)
  let badPair (ij : Fin M × Fin M) (ρ : BitString N) : Prop :=
    relevant ij ∧
      manyPairAnswer P B x lab M cs (List.ofFn ρ) ij.1.val ij.2.val ≠ target
  have hpair (ij : Fin M × Fin M) : 2 ^ s *
      (Finset.univ.filter fun ρ : BitString N => badPair ij ρ).card ≤ 2 ^ N := by
    by_cases hrel : relevant ij
    · simpa [badPair, relevant, hrel, s, N, m] using
        (card_pairAnswer_ne_le_pow P B x lab M h cs hcs
          hhonest ij.1.val ij.2.val hrel.1 hrel.2.1 hrel.2.2)
    · simp [badPair, hrel, s, N]
  have hnotGood (ρ : BitString N) (hρ : ¬ Good ρ) : ∃ ij, badPair ij ρ := by
    change ¬ (∀ i j, i < cs.length → j < cs.length → (i = h ∨ j = h) →
      manyPairAnswer P B x lab M cs (List.ofFn ρ) i j = target) at hρ
    push Not at hρ
    obtain ⟨i, j, hi, hj, htouch, hwrong⟩ := hρ
    exact ⟨⟨⟨i, lt_of_lt_of_le hi hcs⟩, ⟨j, lt_of_lt_of_le hj hcs⟩⟩,
      ⟨⟨hi, hj, htouch⟩, hwrong⟩⟩
  have hbadSubset : (Finset.univ.filter fun ρ : BitString N => ¬ Good ρ) ⊆
      Finset.univ.filter fun ρ : BitString N => ∃ ij, badPair ij ρ := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    exact hnotGood ρ hρ
  have hanySubset : (Finset.univ.filter fun ρ : BitString N => ∃ ij, badPair ij ρ) ⊆
      Finset.univ.biUnion fun ij : Fin M × Fin M =>
        Finset.univ.filter fun ρ : BitString N => badPair ij ρ := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨ij, hbad⟩ := hρ
    exact Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  let anyBadCount := (Finset.univ.filter fun ρ : BitString N => ∃ ij, badPair ij ρ).card
  let badCount := (Finset.univ.filter fun ρ : BitString N => ¬ Good ρ).card
  have hunion : 2 ^ s * anyBadCount ≤ M ^ 2 * 2 ^ N := by
    calc
      2 ^ s * anyBadCount ≤ 2 ^ s *
          (Finset.univ.biUnion fun ij : Fin M × Fin M =>
            Finset.univ.filter fun ρ : BitString N => badPair ij ρ).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hanySubset)
      _ ≤ 2 ^ s * ∑ ij : Fin M × Fin M,
          (Finset.univ.filter fun ρ : BitString N => badPair ij ρ).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ ij : Fin M × Fin M, 2 ^ s *
          (Finset.univ.filter fun ρ : BitString N => badPair ij ρ).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _ij : Fin M × Fin M, 2 ^ N := by
        apply Finset.sum_le_sum
        intro ij _
        exact hpair ij
      _ = M ^ 2 * 2 ^ N := by simp [pow_two]
  have hMpos : 0 < M := by omega
  have hM2pos : 0 < M ^ 2 := by positivity
  have hbad_le : badCount ≤ anyBadCount := Finset.card_le_card hbadSubset
  have hcoeff : 16 * M ^ 2 ≤ 2 ^ s := by
    have hsquare := Nat.two_mul_sq_add_one_le_two_pow_two_mul M
    have hpow : M ^ 2 ≤ 2 ^ (2 * M) := by omega
    calc
      16 * M ^ 2 ≤ 16 * 2 ^ (2 * M) := Nat.mul_le_mul_left 16 hpow
      _ = 2 ^ (2 * M + 4) := by rw [pow_add]; norm_num; ring
      _ = 2 ^ s := by rfl
  have hbad_small : 16 * badCount ≤ 2 ^ N := by
    have hscaled : M ^ 2 * (16 * badCount) ≤ M ^ 2 * 2 ^ N := by
      calc
        M ^ 2 * (16 * badCount) = (16 * M ^ 2) * badCount := by ring
        _ ≤ 2 ^ s * badCount := Nat.mul_le_mul_right _ hcoeff
        _ ≤ 2 ^ s * anyBadCount := Nat.mul_le_mul_left _ hbad_le
        _ ≤ M ^ 2 * 2 ^ N := hunion
    exact Nat.le_of_mul_le_mul_left hscaled hM2pos
  let goodCount := (Finset.univ.filter fun ρ : BitString N => Good ρ).card
  have hpartition : goodCount + badCount = 2 ^ N := by
    simpa [goodCount, badCount, N, BitString] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString N))) (p := Good))
  have hresult : 15 * 2 ^ N ≤ 16 * goodCount := by omega
  simpa [goodCount, Good, N, m] using hresult

/-- If the honest row is unanimous and every
unanimous row agrees with it in the entry against the honest key, the first unanimous row returns
the target bit. -/
private theorem manyRowChoice_eq_of_honest_row (cs : List (List Bool))
    (answers : ℕ → ℕ → Bool) (h : ℕ) (target : Bool) (hh : h < cs.length)
    (hrow : ∀ j < cs.length, answers h j = target)
    (hcolumn : ∀ i < cs.length, answers i h = target) :
    manyRowChoice cs answers = target := by
  classical
  dsimp [manyRowChoice]
  let unanimous : ℕ → Bool := fun i =>
    (List.range cs.length).all fun j => decide (answers i j = answers i 0)
  have hUnanimous : unanimous h = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj' : j < cs.length := List.mem_range.mp hj
    have hzero : 0 < cs.length := lt_of_le_of_lt (Nat.zero_le h) hh
    simp [hrow j hj', hrow 0 hzero]
  have hSome : ((List.range cs.length).find? unanimous).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨h, List.mem_range.mpr hh, hUnanimous⟩
  cases hfind : (List.range cs.length).find? unanimous with
  | none => simp [hfind] at hSome
  | some i =>
    have hiUnanimous : unanimous i = true := List.find?_some hfind
    obtain ⟨_, n, hn, hget, _⟩ := (List.find?_eq_some_iff_getElem.mp hfind)
    have hni : n = i := by simpa only [List.getElem_range] using hget
    have hi : i < cs.length := by simpa [hni] using hn
    have hAtH : decide (answers i h = answers i 0) = true := by
      exact (List.all_eq_true.mp hiUnanimous) h (List.mem_range.mpr hh)
    have hEq : answers i h = answers i 0 := of_decide_eq_true hAtH
    simp only [Option.map_some, Option.getD_some]
    calc
      answers i 0 = answers i h := hEq.symm
      _ = target := hcolumn i hi

/-- Many keys (TR20-050, footnote 11). A selector for two keys gives a selector: run
it with the error exponent `2 M + 4` on all ordered pairs of the at most `M` keys, with
independent coins, and output the value of the first unanimous row (`false` if there is none).
The row of an honest key is unanimous and correct unless one of at most `M²` runs errs, and
every unanimous row agrees with it through its entry against the honest key. -/
theorem PairSelector.exists_selector {g : List Bool → Bool} (P : PairSelector g) :
    Nonempty (Selector g) := by
  classical
  have hprogram := isOraclePPTOn_manyProgram P
  let coins : Succinct3CNFInstance × ℕ → ℕ := fun xs =>
    xs.2 ^ 2 * P.coins (xs.1, 2 * xs.2 + 4)
  have hshift : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => (xs.1, 2 * xs.2 + 4))
      (encProd encSuccinct3CNF encUnary) (encProd encSuccinct3CNF encUnary) := by
    fun_prop
  have hM2 : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => xs.2 ^ 2)
      (encProd encSuccinct3CNF encUnary) encUnary := by
    fun_prop
  refine ⟨{
    lam := P.lam
    coins := coins
    program := manyProgram P
    coins_polyTime := ?_
    program_polyTime := hprogram
    correct := ?_
  }⟩
  · exact hM2.unary_mul' (P.coins_polyTime.comp hshift)
  · intro B x lab M cs hcs hhonest
    obtain ⟨c, hc, hhonest⟩ := hhonest
    obtain ⟨h, hh, hget⟩ := List.mem_iff_getElem.mp hc
    have hkey : cs.getD h [] = c := by
      rw [List.getD_eq_getElem cs [] hh, hget]
    have hhonest' : IsHonestKey g P.lam B x (cs.getD h []) := by
      rw [hkey]
      exact hhonest
    let target := decide ((x, lab) ∈ LexMaxSuccinct3SAT)
    have hgood := le_card_manyGoodPairs P B x lab M h cs hcs hh hhonest'
    let good : BitString (M ^ 2 * P.coins (x, 2 * M + 4)) → Prop := fun ρ =>
      manyGoodPairs P B x lab M h cs (List.ofFn ρ)
    let correct : BitString (M ^ 2 * P.coins (x, 2 * M + 4)) → Prop := fun ρ =>
      manyRun P B ((x, lab), M, cs) (List.ofFn ρ) = target
    have hsubset : (Finset.univ.filter good) ⊆ (Finset.univ.filter correct) := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hρ' := (Finset.mem_filter.mp hρ).2
      have hrow : ∀ j < cs.length,
          manyPairAnswer P B x lab M cs (List.ofFn ρ) h j = target := by
        intro j hj
        exact hρ' h j hh hj (Or.inl rfl)
      have hcolumn : ∀ i < cs.length,
          manyPairAnswer P B x lab M cs (List.ofFn ρ) i h = target := by
        intro i hi
        exact hρ' i h hi hh (Or.inr rfl)
      have hresult := manyRowChoice_eq_of_honest_row cs
        (fun i j => manyPairAnswer P B x lab M cs (List.ofFn ρ) i j)
        h target hh hrow hcolumn
      change manyRun P B ((x, lab), M, cs) (List.ofFn ρ) = target
      simpa [manyRun, target] using hresult
    have hcard := Finset.card_le_card hsubset
    change 15 * 2 ^ coins (x, M) ≤
      16 * (Finset.univ.filter fun ρ : BitString (coins (x, M)) =>
        OracleComp.interpret (m := Id) (languageOracle B)
          (manyProgram P (((x, lab), M, cs), List.ofFn ρ)) =
            decide ((x, lab) ∈ LexMaxSuccinct3SAT)).card
    simpa [coins, good, correct, target,
      interpret_manyProgram_eq_manyRun P B (z := (((x, lab), M, cs), _)) hcs] using
      hgood.trans (Nat.mul_le_mul_left 16 hcard)

end Cslib.Complexity.MIP
