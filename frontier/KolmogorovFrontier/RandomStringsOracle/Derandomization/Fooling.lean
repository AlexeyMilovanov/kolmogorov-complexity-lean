/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Classes.BPPWithOracle
public import KolmogorovFrontier.RandomStringsOracle.Computability.OracleRunComputable
public import KolmogorovFrontier.RandomStringsOracle.Derandomization.Advice
public import KolmogorovFrontier.RandomStringsOracle.Derandomization.Compression
public import KolmogorovFrontier.RandomStringsOracle.Derandomization.LongRandom
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# A randomized procedure with oracle `R_K` cannot distinguish the generator

A procedure that is polynomial time relative to the random strings is, on coin words of the
prescribed length, a test computable from short advice: the instance and the number of non-random
strings up to the length of the longest query. By the compression theorem it cannot distinguish
the Nisan–Wigderson generator built from a long random string.

## Main results

* `Cslib.Complexity.exists_normalForm_of_mem_BPPWithOracle`: a normal form of membership in
  `BPPWithOracle`.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_partrec_test`: the test is computable from short advice.
* `Cslib.Kolmogorov.le_length_nwMasks`, `Cslib.Kolmogorov.exists_two_pow_nwSeed_le`,
  `Cslib.Kolmogorov.exists_forall_advice_bound_lt`: the parameters.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_forall_abs_sub_lt`: fooling.
-/

@[expose] public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α : Type}

/-- For a polynomial-time word-query program on pairs (instance, coin word) and a polynomial coin
length `p`, there is a polynomial `q` bounding, against every answering function, the length of
every query asked on coin words of length `p(n)`, in terms of the instance length `n`. -/
theorem exists_queryBound_at_coinLength {enc : α ↪ List Bool}
    {program : α × List Bool → WordQueryComp Unit Bool}
    (hprogram : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (program x)))
    (p : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ (a : α) (r : BitString (p.eval (enc a).length))
      (answer : Unit × List Bool → List Bool),
      ∀ req ∈ OracleComp.queriesWith answer (program (a, List.ofFn r)),
        req.2.length ≤ q.eval (enc a).length := by
  obtain ⟨c, d, hbound⟩ := hprogram.query_bounds
  let rpoly : Polynomial ℕ := 2 * Polynomial.X + p + 2
  let q : Polynomial ℕ := Polynomial.C c * rpoly ^ d
  have hforallQueries {β : Type} (answer : Unit × List Bool → List Bool)
      (prog : WordQueryComp Unit β) {B : ℕ}
      (hsat : (OracleComp.interpret ProbOracleComp.query prog).QueriesSatisfy
        (fun request : Unit × List Bool => request.2.length ≤ B)) :
      ∀ req ∈ OracleComp.queriesWith answer prog, req.2.length ≤ B := by
    induction prog using PFunctor.FreeM.induction with
    | pure _ => simp
    | lift_bind query cont ih =>
      change (OracleComp.interpret ProbOracleComp.query
        (OracleComp.query query >>= cont)).QueriesSatisfy _ at hsat
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.query] at hsat
      obtain ⟨hquery, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hsat
      intro req hreq
      rcases List.mem_cons.mp
          ((OracleComp.queriesWith_query_bind answer query cont) ▸ hreq) with rfl | hreq
      · exact hquery
      · exact ih (answer query) (hcont (answer query)) req hreq
  refine ⟨q, ?_⟩
  intro a r answer req hreq
  have hquery := hforallQueries answer (program (a, List.ofFn r))
    (hbound (a, List.ofFn r)).2 req hreq
  have hinput : (encProd enc encBits (a, List.ofFn r)).length + 1 =
      rpoly.eval (enc a).length := by
    simp only [rpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, length_encProd, encBits_apply, List.length_ofFn]
    omega
  calc
    req.2.length ≤ c * ((encProd enc encBits (a, List.ofFn r)).length + 1) ^ d := hquery
    _ = q.eval (enc a).length := by
      rw [hinput]
      simp [q, Polynomial.eval_mul, Polynomial.eval_pow]

/-- A word-query program whose probabilistic oracle translation satisfies a query predicate also
satisfies it along every deterministic run. -/
private theorem queriesWith_length_le_of_queriesSatisfy
    {β : Type} {program : WordQueryComp Unit β}
    {answer : Unit × List Bool → List Bool} {bound : ℕ}
    (h : ProbOracleComp.QueriesSatisfy (fun q : Unit × List Bool => q.2.length ≤ bound)
      (OracleComp.interpret ProbOracleComp.query program)) :
    ∀ q ∈ OracleComp.queriesWith answer program, q.2.length ≤ bound := by
  induction program using PFunctor.FreeM.induction with
  | pure _ => simp
  | lift_bind q cont ih =>
    change (OracleComp.interpret ProbOracleComp.query
      (OracleComp.query q >>= cont)).QueriesSatisfy _ at h
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.query] at h
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    intro q' hq'
    rcases List.mem_cons.mp
      ((OracleComp.queriesWith_query_bind answer q cont) ▸ hq') with rfl | hq'
    · exact hq
    · exact ih (answer q) (hcont (answer q)) q' hq'

/-- Node 9.4.1 (normal form). A problem in `BPP` relative to `A` is decided with bounded error by
a deterministic polynomial-time word-query program whose coin length `p` is positive and such
that, on coin words of the prescribed length, every query asked against `A` has length at most
`p(n)`. -/
theorem exists_normalForm_of_mem_BPPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool}
    {L : Set α} (h : L ∈ BPPWithOracle A enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool)
      (program : α × List Bool → WordQueryComp Unit Bool),
      IsOraclePPTOn (encProd enc encBits) encBool
        (fun x => OracleComp.interpret ProbOracleComp.query (program x)) ∧
      (∀ x, OracleComp.interpret (m := Id) (languageOracle A) (program x) = V x) ∧
      DecidesWithBoundedError enc p V L ∧ (∀ n, 1 ≤ p.eval n) ∧
      ∀ (a : α) (r : BitString (p.eval (enc a).length)),
        ∀ q ∈ OracleComp.queriesWith (languageOracle A) (program (a, List.ofFn r)),
          q.2.length ≤ p.eval (enc a).length := by
  obtain ⟨p₀, V₀, hV₀, hdec₀⟩ := h
  obtain ⟨program₀, hprogram₀, hrun₀⟩ := hV₀
  obtain ⟨c, d, hquery₀⟩ := hprogram₀.isOraclePPTOn.query_bounds
  let coinCount : α × List Bool → ℕ := fun x => p₀.eval (enc x.1).length
  let truncate : α × List Bool → α × List Bool := fun x =>
    (x.1, x.2.take (coinCount x))
  let p : Polynomial ℕ := p₀ + Polynomial.C c *
    (2 * Polynomial.X + p₀ + 4) ^ d + 1
  let V : α × List Bool → Bool := fun x => V₀ (truncate x)
  let program : α × List Bool → WordQueryComp Unit Bool := fun x => program₀ (truncate x)
  have hcoinCount : ComputableInPolyTime coinCount (encProd enc encBits) encUnary := by
    dsimp [coinCount]
    exact (ComputableInPolyTime.unary_eval p₀).comp
      ((ComputableInPolyTime.encoding_length enc).comp
        (ComputableInPolyTime.fst enc encBits))
  have htruncate : ComputableInPolyTime truncate (encProd enc encBits)
      (encProd enc encBits) := by
    dsimp [truncate]
    exact (ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd enc encBits) hcoinCount)
  have hprogram : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (program x)) := by
    simpa only [program, Function.comp_apply] using
      hprogram₀.isOraclePPTOn.preprocess htruncate
  have hrun (x : α × List Bool) :
      OracleComp.interpret (m := Id) (languageOracle A) (program x) = V x :=
    hrun₀ (truncate x)
  have hpEval (n : ℕ) :
      p.eval n = p₀.eval n + c * (2 * n + p₀.eval n + 4) ^ d + 1 := by
    simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hp0 (n : ℕ) : p₀.eval n ≤ p.eval n := by
    rw [hpEval]
    omega
  have hpPos (n : ℕ) : 1 ≤ p.eval n := by
    rw [hpEval]
    omega
  have hdec : DecidesWithBoundedError enc p V L := by
    intro a
    constructor
    · intro ha
      have hbase := (hdec₀ a).1 ha
      have hcount :
          (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
            V (a, List.ofFn r) = true).card =
            2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
              (Finset.univ.filter fun r : BitString (p₀.eval (enc a).length) =>
                V₀ (a, List.ofFn r) = true).card := by
        change (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
          V₀ (a, (List.ofFn r).take (p₀.eval (enc a).length)) = true).card = _
        exact BitString.card_filter_take (hp0 (enc a).length)
          (fun w : List Bool => V₀ (a, w) = true)
      change 2 * 2 ^ p.eval (enc a).length ≤
        3 * (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn r) = true).card
      rw [hcount]
      have hpow :
          2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
              2 ^ p₀.eval (enc a).length = 2 ^ p.eval (enc a).length := by
        rw [← Nat.pow_add]
        congr 1
        have hk := hp0 (enc a).length
        omega
      calc
        2 * 2 ^ p.eval (enc a).length =
            2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
              (2 * 2 ^ p₀.eval (enc a).length) := by rw [← hpow]; ring
        _ ≤ 2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
            (3 * (Finset.univ.filter fun r : BitString (p₀.eval (enc a).length) =>
              V₀ (a, List.ofFn r) = true).card) :=
          Nat.mul_le_mul_left _ hbase
        _ = 3 * (2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
            (Finset.univ.filter fun r : BitString (p₀.eval (enc a).length) =>
              V₀ (a, List.ofFn r) = true).card) := by ring
    · intro ha
      have hbase := (hdec₀ a).2 ha
      have hcount :
          (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
            V (a, List.ofFn r) = false).card =
            2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
              (Finset.univ.filter fun r : BitString (p₀.eval (enc a).length) =>
                V₀ (a, List.ofFn r) = false).card := by
        change (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
          V₀ (a, (List.ofFn r).take (p₀.eval (enc a).length)) = false).card = _
        exact BitString.card_filter_take (hp0 (enc a).length)
          (fun w : List Bool => V₀ (a, w) = false)
      change 2 * 2 ^ p.eval (enc a).length ≤
        3 * (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn r) = false).card
      rw [hcount]
      have hpow :
          2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
              2 ^ p₀.eval (enc a).length = 2 ^ p.eval (enc a).length := by
        rw [← Nat.pow_add]
        congr 1
        have hk := hp0 (enc a).length
        omega
      calc
        2 * 2 ^ p.eval (enc a).length =
            2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
              (2 * 2 ^ p₀.eval (enc a).length) := by rw [← hpow]; ring
        _ ≤ 2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
            (3 * (Finset.univ.filter fun r : BitString (p₀.eval (enc a).length) =>
              V₀ (a, List.ofFn r) = false).card) :=
          Nat.mul_le_mul_left _ hbase
        _ = 3 * (2 ^ (p.eval (enc a).length - p₀.eval (enc a).length) *
            (Finset.univ.filter fun r : BitString (p₀.eval (enc a).length) =>
              V₀ (a, List.ofFn r) = false).card) := by ring
  refine ⟨p, V, program, hprogram, hrun, hdec, hpPos, ?_⟩
  intro a r q hq
  let n := (enc a).length
  let coins := List.ofFn r
  have hquery := hquery₀ (a, (coins.take (p₀.eval n)))
  have hqueries := queriesWith_length_le_of_queriesSatisfy
    (program := program₀ (a, coins.take (p₀.eval n))) (answer := languageOracle A)
    (bound := c * ((encProd enc encBits (a, coins.take (p₀.eval n))).length + 1) ^ d) hquery.2
  have hlen :
      (encProd enc encBits (a, coins.take (p₀.eval n))).length + 1 ≤
        2 * n + p₀.eval n + 4 := by
    simp only [length_encProd, encBits_apply]
    have ht := List.length_take_le (p₀.eval n) coins
    dsimp [n] at ht ⊢
    omega
  have hbound := hqueries q (by
    simpa [program, truncate, coinCount, coins, n] using hq)
  calc
    q.2.length ≤ c * ((encProd enc encBits (a, coins.take (p₀.eval n))).length + 1) ^ d :=
      hbound
    _ ≤ c * (2 * n + p₀.eval n + 4) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
    _ ≤ p.eval n := by
      rw [hpEval]
      dsimp [n]
      omega

end Cslib.Complexity

namespace Cslib.Kolmogorov

open DescriptionMethod BitString Cslib.Crypto.PRG.NisanWigderson Cslib.Complexity Probability
  Turing.MultiTapeTM

variable {U : DescriptionMethod (List Bool)} {α : Type}

/-- The advice word containing the instance encoding and the number of nonrandom strings lets a
partial recursive evaluator simulate the program on every prescribed coin word; this is the
simulation part of `exists_partrec_test`. -/
private theorem exists_partrec_simulator_of_advice (hU : IsOptimalPrefix U) {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool}
    {program : α × List Bool → WordQueryComp Unit Bool}
    (hprogram : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (program x)))
    (hV : ∀ x, OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (program x) =
      V x)
    (hq : ∀ (a : α) (r : BitString (p.eval (enc a).length)),
      ∀ q ∈ OracleComp.queriesWith (languageOracle (randomStrings U))
        (program (a, List.ofFn r)), q.2.length ≤ p.eval (enc a).length) :
    ∃ F : List Bool → List Bool →. Bool, Partrec₂ F ∧
      ∀ (a : α) (r : BitString (p.eval (enc a).length)),
        V (a, List.ofFn r) ∈ F
          (selfDelimitingCode (enc a) ++ (nonRandomCount U (p.eval (enc a).length)).bits)
          (List.ofFn r) := by
  obtain ⟨tbl, htbl, htbl_spec⟩ := hU.exists_partrec_nonRandomTable
  let g : List (List Bool) → List Bool → Bool := fun T w => decide (w ∉ T)
  have hmem : PrimrecRel (fun T : List (List Bool) => fun w : List Bool => w ∈ T) := by
    refine (PrimrecRel.exists_mem_list (R := fun x y : List Bool => x = y) Primrec.eq).of_eq ?_
    intro T w
    simp
  have hg : Computable₂ g := by
    apply Primrec₂.to_comp
    change Primrec fun z : List (List Bool) × List Bool => decide (z.2 ∉ z.1)
    exact (Primrec.not.comp hmem.decide).of_eq fun z => by simp
  obtain ⟨evalRaw, hevalRaw, hevalRaw_spec⟩ :=
    Cslib.Complexity.exists_computable_evalRaw hprogram hg
  have hpolyEval : ∀ q : Polynomial ℕ, Primrec fun n : ℕ => q.eval n := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g hf hg =>
      have hsum : Primrec fun n : ℕ => f.eval n + g.eval n := Primrec.nat_add.comp hf hg
      exact hsum.of_eq fun n => by rw [Polynomial.eval_add]
    | monomial d a =>
      have hpow : Primrec fun n : ℕ => n ^ d :=
        (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.id (Primrec.const d)
      have hmul : Primrec fun n : ℕ => a * n ^ d :=
        Primrec.nat_mul.comp (Primrec.const a) hpow
      exact hmul.of_eq fun n => by simp
  have hpoly := hpolyEval p
  have hdecode : Primrec fun z : List Bool × List Bool => decodeSelfDelimiting z.1 :=
    primrec_decodeSelfDelimiting.comp Primrec.fst
  have hparamQ : Primrec fun z : List Bool × List Bool =>
      p.eval ((decodeSelfDelimiting z.1).1.length) :=
    hpoly.comp (Primrec.list_length.comp (Primrec.fst.comp hdecode))
  have hparamN : Primrec fun z : List Bool × List Bool =>
      ((decodeSelfDelimiting z.1).2).foldr Nat.bit 0 :=
    Primrec.list_foldr_nat_bit.comp (Primrec.snd.comp hdecode)
  let tablePart : (List Bool × List Bool) →. List (List Bool) := fun z =>
    tbl (p.eval ((decodeSelfDelimiting z.1).1.length),
      ((decodeSelfDelimiting z.1).2).foldr Nat.bit 0)
  have htablePart : Partrec tablePart := by
    apply Partrec.comp htbl
    exact (Primrec.pair hparamQ hparamN).to_comp
  let raw : (List Bool × List Bool) → List Bool := fun z =>
    Cslib.Encoding.delimit (decodeSelfDelimiting z.1).1 ++ z.2
  have hraw : Computable raw := by
    dsimp [raw]
    have he : Computable fun z : List Bool × List Bool => (decodeSelfDelimiting z.1).1 :=
      (Primrec.fst.comp hdecode).to_comp
    have hsingleton : Primrec fun b : Bool => [true, b] := by
      exact (Primrec.list_cons.comp (Primrec.const true)
        (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
    have hdelimit : Primrec Cslib.Encoding.delimit := by
      change Primrec fun w : List Bool => w.flatMap (fun b => [true, b]) ++ [false]
      exact Primrec.list_append.comp
        (Primrec.list_flatMap Primrec.id ((hsingleton.comp Primrec.snd).to₂))
        (Primrec.const [false])
    exact Computable.list_append.comp
      (hdelimit.to_comp.comp he)
      Computable.snd
  have hhead : Computable fun w : List Bool => w.headD false :=
    ((Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)).to_comp).of_eq
      fun w => by cases w <;> rfl
  have hread : Computable fun z : (List Bool × List Bool) × List (List Bool) =>
      (evalRaw (z.2, raw z.1)).headD false :=
    hhead.comp (hevalRaw.comp (Computable.snd.pair (hraw.comp Computable.fst)))
  have hmap : Computable₂ fun z : List Bool × List Bool => fun T : List (List Bool) =>
      (evalRaw (T, raw z)).headD false := hread.to₂
  let F : List Bool → List Bool →. Bool := fun adv r =>
    (tablePart (adv, r)).map fun T => (evalRaw (T, raw (adv, r))).headD false
  have hF : Partrec₂ F := by
    change Partrec fun z : List Bool × List Bool =>
      (tablePart z).map fun T => (evalRaw (T, raw z)).headD false
    exact Partrec.map htablePart hmap
  refine ⟨F, hF, ?_⟩
  intro a r
  let q := p.eval (enc a).length
  let adv := selfDelimitingCode (enc a) ++ (nonRandomCount U q).bits
  let coins := List.ofFn r
  have hdecodeAdv : decodeSelfDelimiting adv = (enc a, (nonRandomCount U q).bits) := by
    simp [adv, decodeSelfDelimiting_selfDelimitingCode_append]
  have hparams :
      (p.eval ((decodeSelfDelimiting adv).1.length),
        ((decodeSelfDelimiting adv).2).foldr Nat.bit 0) =
        (q, nonRandomCount U q) := by
    simp [hdecodeAdv, q, Nat.foldr_bit_bits]
  obtain ⟨T, hT, hTspec⟩ := htbl_spec q
  have hTmem : T ∈ tablePart (adv, coins) := by
    change T ∈ tbl (p.eval ((decodeSelfDelimiting adv).1.length),
      ((decodeSelfDelimiting adv).2).foldr Nat.bit 0)
    rw [hparams]
    exact hT
  have hqueries : ∀ query ∈ OracleComp.queriesWith (languageOracle (randomStrings U))
      (program (a, coins)), query.2 ∈ {w | w ∉ T} ↔
        query.2 ∈ randomStrings U := by
    intro query hquery
    have hlen := hq a r query hquery
    constructor
    · intro hnotT
      by_contra hnotRandom
      apply hnotT
      exact (hTspec query.2).2 ⟨by simpa [q] using hlen, hnotRandom⟩
    · intro hrandom hTmem'
      exact ((hTspec query.2).1 hTmem').2 hrandom
  have hrun : OracleComp.interpret (m := Id)
      (fun query : Unit × List Bool => [g T query.2])
      (program (a, coins)) =
      OracleComp.interpret (m := Id) (languageOracle (randomStrings U))
        (program (a, coins)) := by
    have hOracle : (fun query : Unit × List Bool => [g T query.2]) =
        languageOracle {w | w ∉ T} := by
      funext query
      simp [g, languageOracle_apply]
    rw [hOracle]
    exact (interpret_languageOracle_congr (program (a, coins)) hqueries).1
  have hrawInput : encProd enc encBits (a, coins) = raw (adv, coins) := by
    simp [raw, adv, q, hdecodeAdv, encProd_apply, encBits_apply]
  change V (a, coins) ∈ (tablePart (adv, coins)).map
    (fun T => (evalRaw (T, raw (adv, coins))).headD false)
  apply (Part.mem_map_iff _).mpr
  refine ⟨T, hTmem, ?_⟩
  rw [← hrawInput, hevalRaw_spec T (a, coins)]
  simp only [encBool_apply, List.headD_cons]
  rw [hrun, hV]

/-- A fixed multiple of binary size is absorbed by the number it measures. -/
private lemma six_mul_size_le (n : ℕ) :
    6 * n.size ≤ n + 18 := by
  by_cases hn : n < 8
  · by_cases hn0 : n = 0
    · simp [hn0]
    · have hlog : Nat.log 2 n < 3 :=
        Nat.log_lt_of_lt_pow hn0 (by norm_num; omega)
      have hsize := Nat.size_le_log_two_add_one n
      omega
  · have hn0 : n ≠ 0 := by omega
    have hn2 : n / 2 ≠ 0 := by omega
    have hn4 : n / 4 ≠ 0 := by omega
    have hsize0 := Nat.size_div_two_add_one hn0
    have hsize2 := Nat.size_div_two_add_one hn2
    have hsize4 := Nat.size_div_two_add_one hn4
    have hdiv2 : n / 2 / 2 = n / 4 := by omega
    have hdiv4 : n / 4 / 2 = n / 8 := by omega
    rw [hdiv2] at hsize2
    rw [hdiv4] at hsize4
    have hsmall := Nat.size_le_self (n / 8)
    omega

/-- The encoded instance and nonrandom count have prefix-free complexity at most
`2n + 2p(n) + O(1)`; this is the complexity part of `exists_partrec_test`. -/
private theorem exists_ecomplexity_advice_le (hU : IsOptimalPrefix U)
    {enc : α ↪ List Bool} {p : Polynomial ℕ} :
    ∃ c : ℕ, ∀ a : α,
      U.ecomplexity
          (selfDelimitingCode (enc a) ++
            (nonRandomCount U (p.eval (enc a).length)).bits) ≤
        ((2 * (enc a).length + 2 * p.eval (enc a).length + c : ℕ) : ℕ∞) := by
  obtain ⟨c₀, hc₀⟩ := hU.exists_ecomplexity_le_length_add
  refine ⟨c₀ + 28, fun a => ?_⟩
  let n := (enc a).length
  let q := p.eval n
  let s := n + q + 2
  let w := selfDelimitingCode (enc a) ++ (nonRandomCount U q).bits
  have hns : n ≤ s := by dsimp [s]; omega
  have hsizeN : n.size ≤ s.size := Nat.size_le_size hns
  have hcount := nonRandomCount_lt_two_pow U q
  have hsizeCount : (nonRandomCount U q).size ≤ q + 1 :=
    Nat.size_le.2 (by simpa using hcount)
  have hlen : w.length ≤ s + 2 * s.size := by
    dsimp only [w, s]
    rw [List.length_append, length_selfDelimitingCode, Nat.size_eq_bits_len]
    calc
      n + (2 * n.size + 1) + (nonRandomCount U q).size ≤
          n + (2 * s.size + 1) + (q + 1) := by omega
      _ = n + q + 2 + 2 * s.size := by omega
  have hsizeDouble : (2 * s.size).size ≤ s.size + 2 := by
    calc
      (2 * s.size).size ≤ (2 : ℕ).size + s.size.size := Nat.size_mul_le ..
      _ ≤ s.size + 2 := by
        have htwo : (2 : ℕ).size ≤ 2 := Nat.size_le_self 2
        have hss := Nat.size_le_self s.size
        omega
  have hsizeW : w.length.size ≤ 2 * s.size + 3 := by
    calc
      w.length.size ≤ (s + 2 * s.size).size := Nat.size_le_size hlen
      _ ≤ s.size + (2 * s.size).size + 1 := Nat.size_add_le ..
      _ ≤ 2 * s.size + 3 := by omega
  have hcombined : w.length + 2 * w.length.size ≤ 2 * n + 2 * q + 28 := by
    have hsizeS := six_mul_size_le s
    dsimp [s] at hsizeS hsizeDouble hsizeW hlen ⊢
    omega
  calc
    U.ecomplexity w ≤ ((w.length + 2 * w.length.size + c₀ : ℕ) : ℕ∞) := hc₀ w
    _ ≤ ((2 * n + 2 * q + (c₀ + 28) : ℕ) : ℕ∞) := by
      exact_mod_cast (show w.length + 2 * w.length.size + c₀ ≤
        2 * n + 2 * q + (c₀ + 28) by omega)

/-- The test is computable from short advice. For a program in the normal form of
`exists_normalForm_of_mem_BPPWithOracle` with oracle the random strings, there are a partial
recursive `F`, an advice word `adv a` of complexity at most `2n + 2p(n) + O(1)` and, for every
instance `a` and every coin word `r` of the prescribed length, `F (adv a) r` is defined and equals
the output of the program on `(a, r)`. -/
theorem IsOptimalPrefix.exists_partrec_test (hU : IsOptimalPrefix U) {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool}
    {program : α × List Bool → WordQueryComp Unit Bool}
    (hprogram : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (program x)))
    (hV : ∀ x, OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (program x) =
      V x)
    (hq : ∀ (a : α) (r : BitString (p.eval (enc a).length)),
      ∀ q ∈ OracleComp.queriesWith (languageOracle (randomStrings U))
        (program (a, List.ofFn r)), q.2.length ≤ p.eval (enc a).length) :
    ∃ (F : List Bool → List Bool →. Bool) (adv : α → List Bool) (c : ℕ), Partrec₂ F ∧
      (∀ (a : α) (r : BitString (p.eval (enc a).length)),
        V (a, List.ofFn r) ∈ F (adv a) (List.ofFn r)) ∧
      ∀ a : α, U.ecomplexity (adv a) ≤
        ((2 * (enc a).length + 2 * p.eval (enc a).length + c : ℕ) : ℕ∞) := by
  let adv : α → List Bool := fun a =>
    selfDelimitingCode (enc a) ++ (nonRandomCount U (p.eval (enc a).length)).bits
  obtain ⟨F, hF, hsim⟩ := exists_partrec_simulator_of_advice hU hprogram hV hq
  obtain ⟨c, hc⟩ := exists_ecomplexity_advice_le hU
    (enc := enc) (p := p)
  exact ⟨F, adv, c, hF, by simpa [adv] using hsim, by simpa [adv] using hc⟩

/-- The reciprocal bias `κ = 50 M²` of the code, for `M` coins. -/
def drKappa (M : ℕ) : ℕ := 50 * M ^ 2

/-- The length `N = (n + M + 2) ^ 4` of the random string, for instances of length `n` and `M`
coins. -/
def drN (n M : ℕ) : ℕ := (n + M + 2) ^ 4

/-- The parameter `t` of the design is positive, at most the block size `h`, and `h ≤ 8 t`. -/
theorem nwArity_bounds (N κ : ℕ) :
    1 ≤ nwArity N κ ∧ nwArity N κ ≤ nwBlock N κ ∧
      nwBlock N κ ≤ 8 * nwArity N κ := by
  unfold nwArity nwBlock smallBiasDegree
  omega

/-- The overlap `t - 1` of the design satisfies `2 ^ (4 (t - 1)) ≤ max 1 (N κ)`. -/
theorem two_pow_four_mul_nwOverlap_le (N κ : ℕ) :
    2 ^ (4 * (nwArity N κ - 1)) ≤ max 1 (N * κ) := by
  have hexponent : 4 * (nwArity N κ - 1) ≤ Nat.log 2 (max 1 (N * κ)) := by
    unfold nwArity nwBlock smallBiasDegree
    have hdiv :
        ((2 * (Nat.log 2 (max 1 (N * κ)) + 1) + 7) / 8) * 8 ≤
          2 * (Nat.log 2 (max 1 (N * κ)) + 1) + 7 :=
      Nat.div_mul_le_self _ _
    omega
  calc
    2 ^ (4 * (nwArity N κ - 1)) ≤
        2 ^ Nat.log 2 (max 1 (N * κ)) :=
      Nat.pow_le_pow_right (by decide) hexponent
    _ ≤ max 1 (N * κ) :=
      Nat.pow_log_le_self 2 (by omega : max 1 (N * κ) ≠ 0)

/-- If `M ^ 4 ≤ N κ` then `M ≤ 2 ^ t`, `t` the parameter of the design. -/
theorem le_two_pow_nwArity {N κ M : ℕ} (h : M ^ 4 ≤ N * κ) :
    M ≤ 2 ^ nwArity N κ := by
  have hdegree : smallBiasDegree N κ ≤ 4 * nwArity N κ := by
    change smallBiasDegree N κ ≤
      4 * ((2 * smallBiasDegree N κ + 7) / 8)
    have hmod := Nat.mod_add_div (2 * smallBiasDegree N κ + 7) 8
    have hrem := Nat.mod_lt (2 * smallBiasDegree N κ + 7) (by decide : 0 < 8)
    omega
  have hlog : max 1 (N * κ) < 2 ^ smallBiasDegree N κ := by
    simpa [smallBiasDegree] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max 1 (N * κ))
  have hupper : max 1 (N * κ) < 2 ^ (4 * nwArity N κ) := by
    calc
      max 1 (N * κ) < 2 ^ smallBiasDegree N κ := hlog
      _ ≤ 2 ^ (4 * nwArity N κ) := Nat.pow_le_pow_right (by decide) hdegree
  have hpow : M ^ 4 ≤ (2 ^ nwArity N κ) ^ 4 := by
    apply Nat.le_of_lt
    calc
      M ^ 4 ≤ N * κ := h
      _ ≤ max 1 (N * κ) := le_max_right 1 (N * κ)
      _ < 2 ^ (4 * nwArity N κ) := hupper
      _ = 2 ^ (nwArity N κ * 4) := by congr 1; omega
      _ = (2 ^ nwArity N κ) ^ 4 := by rw [pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hpow

/-- The number `M 2 ^ (t - 1)` of data bits of a reconstruction, for the parameters `drN n M` and
`drKappa M`, is at most `3 (n + M + 2) ^ 3`. -/
theorem reconstructionCost_le_cubic (n : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    M * 2 ^ (nwArity (drN n M) (drKappa M) - 1) ≤ 3 * (n + M + 2) ^ 3 := by
  let s : ℕ := n + M + 2
  let t := nwArity (drN n M) (drKappa M)
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hspos : 0 < s := by omega
  have hMle : M ≤ s := by dsimp [s]; omega
  have hMpow : M ^ 6 ≤ s ^ 6 := Nat.pow_le_pow_left hMle 6
  have hmax : max 1 (drN n M * drKappa M) = drN n M * drKappa M := by
    apply max_eq_right
    have hN : 0 < drN n M := by
      unfold drN
      exact pow_pos (by dsimp [s] at hs; omega) 4
    have hκ : 0 < drKappa M := by
      unfold drKappa
      positivity
    have hprod : 0 < drN n M * drKappa M := Nat.mul_pos hN hκ
    omega
  have hOverlap := two_pow_four_mul_nwOverlap_le (drN n M) (drKappa M)
  have hpow : 2 ^ (4 * (t - 1)) ≤ drN n M * drKappa M := by
    simpa [hmax] using hOverlap
  have hfour : (M * 2 ^ (t - 1)) ^ 4 ≤ (3 * s ^ 3) ^ 4 := by
    calc
      (M * 2 ^ (t - 1)) ^ 4 = M ^ 4 * 2 ^ (4 * (t - 1)) := by
        rw [Nat.mul_pow, (Nat.pow_mul' 2 4 (t - 1)).symm]
      _ ≤ M ^ 4 * (drN n M * drKappa M) := Nat.mul_le_mul_left _ hpow
      _ = 50 * (M ^ 6 * s ^ 4) := by
        simp only [drN, drKappa]
        dsimp [s]
        ring
      _ ≤ 50 * (s ^ 6 * s ^ 4) :=
        Nat.mul_le_mul_left 50 (Nat.mul_le_mul_right (s ^ 4) hMpow)
      _ = 50 * s ^ 10 := by rw [← pow_add]
      _ ≤ 81 * s ^ 12 := by
        calc
          50 * s ^ 10 ≤ 50 * s ^ 12 :=
            Nat.mul_le_mul_left 50 (Nat.pow_le_pow_right hspos (by omega))
          _ ≤ 81 * s ^ 12 := Nat.mul_le_mul_right (s ^ 12) (by norm_num)
      _ = (3 * s ^ 3) ^ 4 := by
        symm
        calc
          (3 * s ^ 3) ^ 4 = 3 ^ 4 * (s ^ 3) ^ 4 := Nat.mul_pow _ _ _
          _ = 81 * s ^ 12 := by
            rw [show 3 ^ 4 = 81 by norm_num, ← Nat.pow_mul s 3 4]
  have hroot := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp hfour
  simpa [t, s] using hroot

/-- Node 9.4.3 (the design exists). If `M ^ 4 ≤ N κ` then the greedy design has at least `M`
masks. -/
theorem le_length_nwMasks {N κ M : ℕ} (h : M ^ 4 ≤ N * κ) : M ≤ (nwMasks N κ).length := by
  let t := nwArity N κ
  let n := nwBlock N κ
  obtain ⟨ht, htn, hblock⟩ := nwArity_bounds N κ
  have hM : M ≤ 2 ^ t := by
    simpa [t] using le_two_pow_nwArity h
  have hseed : n ≤ (2 ^ 17 + 1) * t := by
    calc
      n ≤ 8 * t := by simpa [n, t] using hblock
      _ ≤ (2 ^ 17 + 1) * t := Nat.mul_le_mul_right t (by norm_num)
  have hpow : 4 ^ n ≤ 2 ^ (16 * t) := by
    have hn : 2 * n ≤ 16 * t := by omega
    calc
      4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (16 * t) := Nat.pow_le_pow_right (by decide) hn
  have hbudget : 4 ^ n * M ≤ (2 ^ 17) ^ t := by
    calc
      4 ^ n * M ≤ 2 ^ (16 * t) * 2 ^ t := Nat.mul_le_mul hpow hM
      _ = 2 ^ (16 * t + t) := by rw [← pow_add]
      _ = 2 ^ (17 * t) := by congr 1; omega
      _ = (2 ^ 17) ^ t := by rw [← pow_mul]
  have hlen := le_length_greedyMasks (b := 2 ^ 17) ht htn hseed hbudget
  simpa [nwMasks, nwSeed, t, n] using hlen

/-- Node 9.4.3 (the number of seeds is polynomial). -/
theorem exists_two_pow_nwSeed_le : ∃ q : Polynomial ℕ, ∀ N κ : ℕ,
    2 ^ nwSeed N κ ≤ q.eval (N * κ) := by
  let q : Polynomial ℕ := (Polynomial.C 2 * (Polynomial.X + 1)) ^ (2 ^ 17 + 1)
  refine ⟨q, ?_⟩
  intro N κ
  have harity : nwArity N κ ≤ smallBiasDegree N κ := by
    unfold nwArity nwBlock
    omega
  have hlog : 2 ^ Nat.log 2 (max 1 (N * κ)) ≤ max 1 (N * κ) :=
    Nat.pow_log_le_self 2 (by omega : max 1 (N * κ) ≠ 0)
  have hmax : max 1 (N * κ) ≤ N * κ + 1 := by omega
  have hdegree : 2 ^ smallBiasDegree N κ ≤ 2 * (N * κ + 1) := by
    change 2 ^ (Nat.log 2 (max 1 (N * κ)) + 1) ≤ 2 * (N * κ + 1)
    rw [pow_succ]
    calc
      2 ^ Nat.log 2 (max 1 (N * κ)) * 2 ≤ max 1 (N * κ) * 2 :=
        Nat.mul_le_mul_right 2 hlog
      _ ≤ (N * κ + 1) * 2 := Nat.mul_le_mul_right 2 hmax
      _ = 2 * (N * κ + 1) := by omega
  have hseed : 2 ^ nwSeed N κ ≤ (2 * (N * κ + 1)) ^ (2 ^ 17 + 1) := by
    rw [nwSeed,
      show (2 ^ 17 + 1) * nwArity N κ = nwArity N κ * (2 ^ 17 + 1) by omega,
      pow_mul]
    calc
      (2 ^ nwArity N κ) ^ (2 ^ 17 + 1) ≤
          (2 ^ smallBiasDegree N κ) ^ (2 ^ 17 + 1) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) harity) _
      _ ≤ (2 * (N * κ + 1)) ^ (2 ^ 17 + 1) :=
        Nat.pow_le_pow_left hdegree _
  have hq : q.eval (N * κ) = (2 * (N * κ + 1)) ^ (2 ^ 17 + 1) := by
    simp only [q, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [hq]
  exact hseed

/-- Node 9.4.3 (the final inequality). For every constant `c` and all sufficiently long instances,
whatever the number `M ≥ 1` of coins, the bound of the compression theorem for advice of
complexity `2n + 2M + c` is below `N = drN n M`. -/
theorem exists_forall_advice_bound_lt (c : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M ≥ 1,
    2 * n + 2 * M + c + ((sdNat (drN n M)).length + (sdNat M).length +
      (sdNat (drKappa M)).length +
      (M.size + M * 2 ^ (nwArity (drN n M) (drKappa M) - 1) + 1) +
      Nat.clog 2 (drKappa M) + c) < drN n M := by
  refine ⟨c + 40, ?_⟩
  intro n hn M hM
  let s := n + M + 2
  have hs : c + 43 ≤ s := by
    dsimp [s]
    omega
  have hsOne : 1 ≤ s := by omega
  have hMleS : M ≤ s := by dsimp [s]; omega
  have hMsize : M.size ≤ s := (Nat.size_le_self M).trans hMleS
  have hNsize : (drN n M).size ≤ 4 * s + 1 := by
    dsimp [drN, s]
    calc
      ((n + M + 2) ^ 4).size ≤ 4 * (n + M + 2).size + 1 := Nat.size_pow_le _ _
      _ ≤ 4 * (n + M + 2) + 1 := by
        have := Nat.size_le_self (n + M + 2)
        omega
  have hκsize : (drKappa M).size ≤ 2 * s + 7 := by
    dsimp [drKappa]
    calc
      (50 * M ^ 2).size ≤ (50 : ℕ).size + (M ^ 2).size := Nat.size_mul_le _ _
      _ ≤ 6 + (2 * M.size + 1) := by
        exact Nat.add_le_add (by decide : (50 : ℕ).size ≤ 6) (Nat.size_pow_le M 2)
      _ ≤ 2 * s + 7 := by omega
  have hclog : Nat.clog 2 (drKappa M) ≤ 2 * s + 7 :=
    (Nat.clog_le_of_le_pow (Nat.lt_size_self (drKappa M)).le).trans hκsize
  have hlenN : (sdNat (drN n M)).length ≤ 12 * s + 4 := by
    rw [length_sdNat]
    have hNsizeSize := Nat.size_le_self (drN n M).size
    omega
  have hlenM : (sdNat M).length ≤ 3 * s + 1 := by
    rw [length_sdNat]
    have hMsizeSize := Nat.size_le_self M.size
    omega
  have hlenκ : (sdNat (drKappa M)).length ≤ 6 * s + 22 := by
    rw [length_sdNat]
    have hκsizeSize := Nat.size_le_self (drKappa M).size
    omega
  have hcost : M * 2 ^ (nwArity (drN n M) (drKappa M) - 1) ≤ 3 * s ^ 3 := by
    simpa [s] using (reconstructionCost_le_cubic n hM)
  have hbase : 2 * n + 2 * M ≤ 2 * s := by dsimp [s]; omega
  have htotal :
      2 * n + 2 * M + c + ((sdNat (drN n M)).length + (sdNat M).length +
        (sdNat (drKappa M)).length +
        (M.size + M * 2 ^ (nwArity (drN n M) (drKappa M) - 1) + 1) +
        Nat.clog 2 (drKappa M) + c) ≤ 3 * s ^ 3 + (26 * s + 35 + 2 * c) := by
    omega
  have hsmall : 3 * s ^ 3 + (26 * s + 35 + 2 * c) ≤ 3 * s ^ 3 + (28 * s + 35) := by
    omega
  have hs13 : 13 ≤ s := by omega
  have hsSq : 18 ≤ s ^ 2 := by
    have h := Nat.pow_le_pow_left hs13 2
    norm_num at h
    omega
  have h18s : 18 * s ≤ s ^ 3 := by
    have h := Nat.mul_le_mul_right s hsSq
    nlinarith [h]
  have h29s : 29 * s ≤ 3 * s ^ 3 := by
    have h := Nat.mul_le_mul_left 3 h18s
    omega
  have hlinear : 28 * s + 35 ≤ 29 * s := by
    have hs35 : 35 ≤ s := by omega
    omega
  have hcubic : 3 * s ^ 3 + (28 * s + 35) ≤ 6 * s ^ 3 := by
    calc
      3 * s ^ 3 + (28 * s + 35) ≤ 3 * s ^ 3 + 29 * s := Nat.add_le_add_left hlinear _
      _ ≤ 3 * s ^ 3 + 3 * s ^ 3 := Nat.add_le_add_left h29s _
      _ = 6 * s ^ 3 := by omega
  have h13s4 : 13 * s ^ 3 ≤ s ^ 4 := by
    have h := Nat.mul_le_mul_right (s ^ 3) hs13
    nlinarith [h]
  have hs3pos : 0 < s ^ 3 := by positivity
  have h6lt13 : 6 * s ^ 3 < 13 * s ^ 3 := by omega
  have hupper : 3 * s ^ 3 + (28 * s + 35) < s ^ 4 :=
    hcubic.trans_lt (h6lt13.trans_le h13s4)
  have hstrict :
      2 * n + 2 * M + c + ((sdNat (drN n M)).length + (sdNat M).length +
        (sdNat (drKappa M)).length +
        (M.size + M * 2 ^ (nwArity (drN n M) (drKappa M) - 1) + 1) +
        Nat.clog 2 (drKappa M) + c) < s ^ 4 :=
    (htotal.trans hsmall).trans_lt hupper
  simpa [s, drN] using hstrict

/-- Node 9.4.4 (fooling). For a program in the normal form with oracle the random strings and a
sequence `z` of random strings of every length, on all sufficiently long instances the acceptance
frequency over the outputs of the generator built from `z (drN n M)` differs from the acceptance
frequency over all coin words by less than `1/10`. -/
theorem IsOptimalPrefix.exists_forall_abs_sub_lt (hU : IsOptimalPrefix U) {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool}
    {program : α × List Bool → WordQueryComp Unit Bool}
    (hprogram : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (program x)))
    (hV : ∀ x, OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (program x) =
      V x)
    (hq : ∀ (a : α) (r : BitString (p.eval (enc a).length)),
      ∀ q ∈ OracleComp.queriesWith (languageOracle (randomStrings U))
        (program (a, List.ofFn r)), q.2.length ≤ p.eval (enc a).length)
    (hp : ∀ n, 1 ≤ p.eval n) {z : ℕ → List Bool}
    (hz : ∀ n, (z n).length = n ∧ z n ∈ randomStrings U) :
    ∃ n₀ : ℕ, ∀ (a : α) (n M : ℕ), n = (enc a).length → M = p.eval n → n₀ ≤ n →
      ∀ hM : M ≤ (nwMasks (drN n M) (drKappa M)).length,
        |((Finset.univ.filter fun s : BitString (nwSeed (drN n M) (drKappa M)) =>
            V (a, List.ofFn (generator (nwDesign (drN n M) (drKappa M) M hM)
              (sbCode (drN n M) (drKappa M) (z (drN n M))) s)) = true).card : ℝ) /
              2 ^ nwSeed (drN n M) (drKappa M) -
          ((Finset.univ.filter fun r : BitString M => V (a, List.ofFn r) = true).card : ℝ) /
            2 ^ M| < 1 / 10 := by
  obtain ⟨F, adv, c₁, hF, hvalue, hadv⟩ :=
    hU.exists_partrec_test hprogram hV hq
  obtain ⟨c₂, hcompress⟩ :=
    hU.exists_ecomplexity_le_of_generator_distinguished hF
  let c := max c₁ c₂
  obtain ⟨n₀, hn₀⟩ := exists_forall_advice_bound_lt c
  refine ⟨n₀, ?_⟩
  intro a n M hna hMn hn hM
  by_contra hnot
  let N := drN n M
  let κ := drKappa M
  have hMpos : 1 ≤ M := by
    rw [hMn, hna]
    exact hp _
  have hNpos : 1 ≤ N := by
    dsimp [N, drN]
    exact Nat.one_le_pow 4 (n + M + 2) (by omega)
  have hκ : 2 ≤ κ := by
    dsimp [κ, drKappa]
    nlinarith [hMpos]
  let test : BitString M → Bool := fun r => V (a, List.ofFn r)
  have hlenEq : p.eval (enc a).length = M := by
    rw [← hna, ← hMn]
  have htest : ∀ r : BitString M, test r ∈ F (adv a) (List.ofFn r) := by
    cases hlenEq
    intro r
    exact hvalue a r
  have hMne : (M : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < M))
  have hκreal : (κ : ℝ) = 50 * (M : ℝ) ^ 2 := by
    simp [κ, drKappa]
  have hηeq : (1 : ℝ) / (2 * (κ : ℝ)) = ((1 / 10 : ℝ) / (M : ℝ)) ^ 2 := by
    rw [hκreal]
    field_simp [hMne]
    ring
  have hη : (1 : ℝ) / (2 * (κ : ℝ)) ≤ ((1 / 10 : ℝ) / (M : ℝ)) ^ 2 := by
    rw [hηeq]
  have hbad : ¬
      |((Finset.univ.filter fun s : BitString (nwSeed N κ) =>
          test (generator (nwDesign N κ M hM) (sbCode N κ (z N)) s) = true).card : ℝ) /
          2 ^ nwSeed N κ -
        ((Finset.univ.filter fun r : BitString M => test r = true).card : ℝ) / 2 ^ M| <
          1 / 10 := by
    intro hlt
    exact hnot (by simpa [N, κ, test] using hlt)
  have hgap : (1 / 10 : ℝ) ≤
      |((Finset.univ.filter fun s : BitString (nwSeed N κ) =>
          test (generator (nwDesign N κ M hM) (sbCode N κ (z N)) s) = true).card : ℝ) /
          2 ^ nwSeed N κ -
        ((Finset.univ.filter fun r : BitString M => test r = true).card : ℝ) / 2 ^ M| := by
    exact le_of_not_gt hbad
  have hlength : (z N).length = N := (hz N).1
  let overhead : ℕ :=
    (sdNat N).length + (sdNat M).length + (sdNat κ).length +
      (M.size + M * 2 ^ (nwArity N κ - 1) + 1) + Nat.clog 2 κ
  have hcompressBound := hcompress N M κ hNpos hMpos hκ hM
    (adv a) (z N) test hlength htest (1 / 10 : ℝ) (by norm_num) hη hgap
  have hc₁ : c₁ ≤ c := Nat.le_max_left _ _
  have hc₂ : c₂ ≤ c := Nat.le_max_right _ _
  have hadvNat :
      2 * (enc a).length + 2 * p.eval (enc a).length + c₁ ≤ 2 * n + 2 * M + c := by
    rw [← hna, ← hMn]
    omega
  have hadv' : U.ecomplexity (adv a) ≤ ((2 * n + 2 * M + c : ℕ) : ℕ∞) := by
    calc
      U.ecomplexity (adv a) ≤
          ((2 * (enc a).length + 2 * p.eval (enc a).length + c₁ : ℕ) : ℕ∞) := hadv a
      _ ≤ ((2 * n + 2 * M + c : ℕ) : ℕ∞) := by exact_mod_cast hadvNat
  have hcostNat : overhead + c₂ ≤ overhead + c := Nat.add_le_add_left hc₂ overhead
  have hcost : ((overhead + c₂ : ℕ) : ℕ∞) ≤ ((overhead + c : ℕ) : ℕ∞) := by
    exact_mod_cast hcostNat
  have hcompressBound' : U.ecomplexity (z N) ≤
      U.ecomplexity (adv a) + ((overhead + c₂ : ℕ) : ℕ∞) := by
    exact hcompressBound
  have htotal : U.ecomplexity (z N) ≤
      ((2 * n + 2 * M + c + (overhead + c) : ℕ) : ℕ∞) := by
    calc
      U.ecomplexity (z N) ≤ U.ecomplexity (adv a) +
          ((overhead + c₂ : ℕ) : ℕ∞) := hcompressBound'
      _ ≤ ((2 * n + 2 * M + c : ℕ) : ℕ∞) +
          ((overhead + c : ℕ) : ℕ∞) := add_le_add hadv' hcost
      _ = ((2 * n + 2 * M + c + (overhead + c) : ℕ) : ℕ∞) := by simp
  have hbound := hn₀ n hn M hMpos
  have hboundNat : 2 * n + 2 * M + c + (overhead + c) < N := by
    exact hbound
  have hboundENat :
      ((2 * n + 2 * M + c + (overhead + c) : ℕ) : ℕ∞) < (N : ℕ∞) := by
    exact_mod_cast hboundNat
  have hrandom : (N : ℕ∞) ≤ U.ecomplexity (z N) := by
    have hmem := (hz N).2
    rw [mem_randomStrings] at hmem
    simpa [hlength] using hmem
  have hcontradiction : U.ecomplexity (z N) < (N : ℕ∞) :=
    lt_of_le_of_lt htotal hboundENat
  exact (not_lt_of_ge hrandom) hcontradiction

end Cslib.Kolmogorov
