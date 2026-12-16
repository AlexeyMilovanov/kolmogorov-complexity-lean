/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.MIP.ArithmeticRound
public import CslibFrontier.Computability.Complexity.Classes.MIP.AxisSoundness
public import CslibFrontier.Computability.Complexity.Classes.MIP.HonestProof
public import CslibFrontier.Computability.Complexity.Classes.MIP.PCP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Probability.PMF.Map
public import KolmogorovFrontier.RandomStringsOracle.Classes.CoinBlocks
public import KolmogorovFrontier.RandomStringsOracle.PCP.FlatRound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
-- needs the body of `arithmeticRound` and the private `verifyChallenges`
import all CslibFrontier.Computability.Complexity.Classes.MIP.ArithmeticRound
-- needs the body of `sampleTableauChallenges`
import all CslibFrontier.Computability.Complexity.Classes.MIP.Challenges
-- needs the body of `checkTerminal`
import all CslibFrontier.Computability.Complexity.Classes.MIP.Terminal
-- needs the body of `verifyConstraint`
import all CslibFrontier.Computability.Complexity.Classes.MIP.ConstraintCheck
-- needs the body of `correctAt` and the private `verdict` and `pointKeys`
import all CslibFrontier.Computability.Complexity.Classes.MIP.Correction

/-!
# One round of the proof-oracle verifier for succinct satisfiability, without adaptivity

The round of the library's proof-oracle verifier for succinct 3-satisfiability — the axis test
followed by the arithmetic test, on valid instances with a positive number of label bits — is
restated here (the library keeps it private), with its completeness and soundness against a
static proof. The round draws fair coins and reads the proof at addresses that are determined by
the instance and the coins; hence it is a nonadaptive procedure on the instance and a word of
coins, and its acceptance probability against a proof is the fraction of accepting words of
coins.

## Main definitions

* `Cslib.Complexity.MIP.proofRound`.

## Main results

* `Cslib.Complexity.MIP.exists_acceptProb_proofRound_eq_one`,
  `Cslib.Complexity.MIP.acceptProb_proofRound_le`: completeness and soundness of the round.
* `Cslib.Complexity.MIP.run_proofRound`: the round with all coins drawn first.
* `Cslib.Complexity.MIP.exists_nonadaptive_proofRound`: the round as a nonadaptive procedure.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Probability Turing.MultiTapeTM
open scoped ENNReal

/-- One round of the proof-oracle verifier: on a valid instance with a positive number of label
bits, the axis test and then the arithmetic test over the prime field chosen for the instance;
`false` on all other instances. -/
noncomputable def proofRound (x : Succinct3CNFInstance) : FunctionOracleComp Unit Bool :=
  if x.valid && decide (0 < x.labelBits) then do
    let ok ← axisRound x.labelBits (bertrandPrime x.fieldBound)
      (4 * axisGapDenominator x.labelBits).size
    if ok then
      arithmeticRound x (bertrandPrime x.fieldBound) (4 * axisGapDenominator x.labelBits).size
    else pure false
  else pure false

private abbrev proofRoundPrime (x : Succinct3CNFInstance) := bertrandPrime x.fieldBound

private abbrev proofRoundPrecision (x : Succinct3CNFInstance) :=
  (4 * axisGapDenominator x.labelBits).size

/-- The round is a polynomial-time oracle computation. -/
theorem isOraclePPTOn_proofRound : IsOraclePPTOn encSuccinct3CNF encBool proofRound := by
  have hL : ComputableInPolyTime Succinct3CNFInstance.labelBits encSuccinct3CNF encUnary :=
    encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id'
  have hp : ComputableInPolyTime proofRoundPrime encSuccinct3CNF encUnary :=
    ComputableInPolyTime.unary_bertrandPrime Succinct3CNFInstance.computableInPolyTime_fieldBound
  have hprec : ComputableInPolyTime proofRoundPrecision encSuccinct3CNF encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (computableInPolyTime_axisGapDenominator.comp hL)))
  have hguard := ComputableInPolyTime.bool_and' Succinct3CNFInstance.computableInPolyTime_valid
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hL)
  have halg := isOraclePPTOn_arithmeticRound (ComputableInPolyTime.id'
      (encIn := encSuccinct3CNF))
    (p := proofRoundPrime) (precision := proofRoundPrecision) hp hprec
  have hnext : IsOraclePPTOn (encProd encSuccinct3CNF encBool) encBool (fun q =>
      if q.2 then arithmeticRound q.1 (proofRoundPrime q.1) (proofRoundPrecision q.1)
      else pure false) :=
    IsOraclePPTOn.cond (ComputableInPolyTime.snd encSuccinct3CNF encBool)
      (halg.preprocess (ComputableInPolyTime.fst encSuccinct3CNF encBool))
      (ComputableInPolyTime.const false).isOraclePPTOn
  unfold proofRound
  exact IsOraclePPTOn.cond hguard
    ((isOraclePPTOn_axisRound hL hp hprec).bind_with
      (second := fun x ok => if ok then arithmeticRound x (proofRoundPrime x)
        (proofRoundPrecision x) else pure false)
      hnext) (ComputableInPolyTime.const false).isOraclePPTOn

/-- Perfect completeness of the round: a satisfiable instance with a positive number of label
bits has a proof that is accepted with probability one. -/
theorem exists_acceptProb_proofRound_eq_one {x : Succinct3CNFInstance} (hx : x ∈ Succinct3SAT)
    (hL : 0 < x.labelBits) :
    ∃ π : List Bool → Bool, acceptProb (proofRound x) (Prover.ofProof π) = 1 := by
  obtain ⟨c, hc, hsat⟩ := hx
  have : NeZero x.labelBits := ⟨hL.ne'⟩
  have : Fact (bertrandPrime x.fieldBound).Prime :=
    ⟨(bertrandPrime_spec x.fieldBound_pos.ne').1⟩
  obtain ⟨A, _, π, _, haxis, hcorrect, ht⟩ :=
    exists_honestProof_of_satisfiable (p := bertrandPrime x.fieldBound) c hsat
      (Succinct3CNFInstance.sumcheckDegree_eq c hc).ge
  refine ⟨π, ?_⟩
  change (((Prover.ofProof π).run (proofRound x) ()).map Prod.fst) true = 1
  simp only [proofRound, x.valid_eq_true_iff.mpr ⟨c, hc⟩, hL, decide_true, Bool.and_self,
    ↓reduceIte, Prover.run_bind, haxis, _root_.PMF.pure_bind,
    run_arithmeticRound_of_honest π c hc A hcorrect ht]
  simp

/-- Soundness of the round: on an instance that is not satisfiable, or has no label bits, every
proof is rejected with probability at least `1 / (2 · axisGapDenominator L)`. -/
theorem acceptProb_proofRound_le {x : Succinct3CNFInstance}
    (hx : ¬(x ∈ Succinct3SAT ∧ 0 < x.labelBits)) (π : List Bool → Bool) :
    acceptProb (proofRound x) (Prover.ofProof π) ≤
      1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ := by
  by_cases hvalid : (x.valid && decide (0 < x.labelBits)) = true
  · obtain ⟨hv, hl⟩ := Bool.and_eq_true_iff.mp hvalid
    have hpos := of_decide_eq_true hl
    have : NeZero x.labelBits := ⟨hpos.ne'⟩
    obtain ⟨c, hc⟩ := x.valid_eq_true_iff.mp hv
    have hunsat : ¬ (_root_.Cslib.Circuits.Boolean.SuccinctVerifier.toCNF c).Satisfiable :=
      fun hs => hx ⟨⟨c, hc, hs⟩, hpos⟩
    let p := bertrandPrime x.fieldBound
    let precision := (4 * axisGapDenominator x.labelBits).size
    obtain ⟨hp, hfield, _⟩ := bertrandPrime_spec x.fieldBound_pos.ne'
    have : Fact p.Prime := ⟨hp⟩
    change 1000 * (x.labelBits + 1) ^ 3 +
      100 * (x.sumcheckVars + 1) * (x.sumcheckDegree + 1) < p at hfield
    have hq : 1000 * (x.labelBits + 1) ^ 3 ≤ p := by omega
    have hsmall : x.labelBits + 1 < bertrandPrime x.fieldBound := by
      have := Nat.le_self_pow (a := x.labelBits + 1) (by decide : 3 ≠ 0)
      omega
    have hprime : 0 < p := hp.pos
    simp only [proofRound, hvalid, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    apply axisAnd_accept_le π hq
    intro A hA hnear
    have hreal := ENNReal.ofReal_le_ofReal (arithmeticError_le_half hfield hnear)
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hreal
    have h := (acceptProb_arithmeticRound_le π c hc hunsat hA hsmall precision).trans hreal
    unfold acceptProb at h
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (by norm_num) h
  · simp [acceptProb, proofRound, hvalid]

/-- The separate axis and point samplers decode the first block and the consecutive point blocks
of one uniform word. -/
private theorem eval_axisChallenge_eq_map_uniform
    (n p precision : ℕ) :
    let a := 1 + n.size + precision
    let u := n.size + p.size + precision
    ProbComp.eval (do
      let i ← OracleComp.replicate 1 (ProbComp.sampleModIndex a n)
      Prod.mk (i.headD 0) <$> OracleComp.replicate n (ProbComp.sampleModIndex u p)) =
    (PMF.uniformOfFintype (BitString (a + n * u))).map fun ρ =>
      (modIndexOf n ((List.ofFn ρ).take a), modIndexBlocks n u p a (List.ofFn ρ)) := by
  classical
  let a := 1 + n.size + precision
  let u := n.size + p.size + precision
  have haxis :
      ProbComp.eval (OracleComp.replicate 1 (ProbComp.sampleModIndex a n)) =
        (PMF.uniformOfFintype (BitString a)).map fun α =>
          [modIndexOf n (List.ofFn α)] := by
    rw [eval_replicate_sampleModIndex, Nat.one_mul]
    congr 1
    funext α
    simp only [modIndexBlocks, List.range_one, List.map_cons, List.map_nil,
      Nat.zero_add, Nat.zero_mul, List.drop_zero]
    rw [List.take_of_length_le (by simp)]
  have hpoint :
      ProbComp.eval (OracleComp.replicate n (ProbComp.sampleModIndex u p)) =
        (PMF.uniformOfFintype (BitString (n * u))).map fun β =>
          modIndexBlocks n u p 0 (List.ofFn β) :=
    eval_replicate_sampleModIndex n u p
  have hchallenge :
      ProbComp.eval (do
        let i ← OracleComp.replicate 1 (ProbComp.sampleModIndex a n)
        Prod.mk (i.headD 0) <$> OracleComp.replicate n (ProbComp.sampleModIndex u p)) =
      (PMF.uniformOfFintype (BitString (a + n * u))).map fun ρ =>
        (modIndexOf n ((List.ofFn ρ).take a),
          modIndexBlocks n u p a (List.ofFn ρ)) := by
    calc
      _ = (PMF.uniformOfFintype (BitString a)).bind fun α =>
            (PMF.uniformOfFintype (BitString (n * u))).bind fun β =>
              PMF.pure (modIndexOf n (List.ofFn α),
                modIndexBlocks n u p 0 (List.ofFn β)) := by
        simp only [ProbComp.eval_bind, ProbComp.eval_map, haxis, hpoint,
          ← PMF.bind_pure_comp,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.headD_cons]
      _ = (PMF.uniformOfFintype (BitString (a + n * u))).map fun ρ =>
            (modIndexOf n ((List.ofFn ρ).take a),
              modIndexBlocks n u p a (List.ofFn ρ)) := by
        rw [← PMF.bind_pure_comp]
        simp only [Function.comp_def]
        rw [uniformOfFintype_bind_append a (n * u) (fun bits =>
          PMF.pure (modIndexOf n (bits.take a), modIndexBlocks n u p a bits))]
        congr 1
        funext α
        congr 1
        funext β
        congr 1
        simp [modIndexBlocks, List.length_ofFn, ← List.drop_drop]
  simpa [a, u] using hchallenge

/-- The axis index and axis point are exactly the residues decoded from their consecutive coin
blocks. -/
private theorem run_axisRound_eq_uniform_bind (π : List Bool → Bool) (n p precision : ℕ) :
    let a := 1 + n.size + precision
    let u := n.size + p.size + precision
    (Prover.ofProof π).run (axisRound n p precision) () =
      (PMF.uniformOfFintype (BitString (a + n * u))).bind fun ρ =>
        (Prover.ofProof π).run
          (checkAxisAt p (modIndexOf n ((List.ofFn ρ).take a))
            (modIndexBlocks n u p a (List.ofFn ρ))) () := by
  classical
  let a := 1 + n.size + precision
  let u := n.size + p.size + precision
  rw [axisRound_eq_sample_bind_checkAxisAt n p precision, Prover.run_bind, Prover.run_sample,
    PMF.bind_map]
  change ((ProbComp.eval (do
      let i ← OracleComp.replicate 1
        (ProbComp.sampleModIndex (1 + n.size + precision) n)
      Prod.mk (i.headD 0) <$> OracleComp.replicate n
        (ProbComp.sampleModIndex (n.size + p.size + precision) p))).bind fun challenge =>
      (Prover.ofProof π).run (checkAxisAt p challenge.1 challenge.2) ()) = _
  rw [eval_axisChallenge_eq_map_uniform n p precision]
  simp only [PMF.bind_map, Function.comp_def]

/-- The pair of sampled challenge vectors is decoded from two consecutive fixed-width coin
blocks. -/
private theorem eval_sampleTableauChallenges_bind
    {α : Type} (R p precision : ℕ) (next : List ℕ × List ℕ → PMF α) :
    (ProbComp.eval (sampleTableauChallenges R p precision)).bind next =
      (PMF.uniformOfFintype (BitString (2 * (R * (R.size + p.size + precision))))).bind
        (fun β => next
          (modIndexBlocks R (R.size + p.size + precision) p 0 (List.ofFn β),
           modIndexBlocks R (R.size + p.size + precision) p
             (R * (R.size + p.size + precision)) (List.ofFn β))) := by
  classical
  unfold sampleTableauChallenges
  let w := R.size + p.size + precision
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind]
  change (ProbComp.eval (OracleComp.replicate R (ProbComp.sampleModIndex w p))).bind
      (fun r => ((ProbComp.eval (OracleComp.replicate R (ProbComp.sampleModIndex w p))).map
        (fun z => (r, z))).bind next) = _
  rw [eval_replicate_sampleModIndex]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  have blocks_append {count width bound : ℕ} (a b : List Bool)
      (ha : a.length = count * width) :
      modIndexBlocks count width bound 0 (a ++ b) = modIndexBlocks count width bound 0 a ∧
        modIndexBlocks count width bound (count * width) (a ++ b) =
          modIndexBlocks count width bound 0 b := by
    constructor
    · unfold modIndexBlocks
      apply List.map_congr_left
      intro j hj
      have hj' : j < count := List.mem_range.mp hj
      have hstart : j * width ≤ a.length := by
        rw [ha]
        exact Nat.mul_le_mul_right width hj'.le
      have hspan : j * width + width ≤ count * width := by
        calc
          j * width + width = (j + 1) * width := by simp [Nat.succ_mul]
          _ ≤ count * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj')
      have hdrop : width ≤ (a.drop (j * width)).length := by
        rw [List.length_drop, ha]
        omega
      simp only [Nat.zero_add]
      rw [List.drop_append_of_le_length hstart, List.take_append_of_le_length hdrop]
    · unfold modIndexBlocks
      apply List.map_congr_left
      intro j hj
      have htail : a.drop (count * width) = [] := by
        rw [← ha]
        exact List.drop_length
      rw [← List.drop_drop, List.drop_append_of_le_length (by rw [ha]), htail]
      simp
  let bitsEq : BitString (R * w + R * w) ≃ BitString (2 * (R * w)) :=
    { toFun := fun e i => e (Fin.cast (Nat.two_mul (R * w)) i)
      invFun := fun e i => e (Fin.cast (Nat.two_mul (R * w)).symm i)
      left_inv := by
        intro e
        funext i
        simp
      right_inv := by
        intro e
        funext i
        simp }
  let f : BitString (2 * (R * w)) → PMF α := fun β =>
    next (modIndexBlocks R w p 0 (List.ofFn β), modIndexBlocks R w p (R * w) (List.ofFn β))
  calc
    _ = (PMF.uniformOfFintype (BitString (R * w))).bind fun e =>
        (PMF.uniformOfFintype (BitString (R * w))).bind fun g =>
          next (modIndexBlocks R w p 0 (List.ofFn e ++ List.ofFn g),
            modIndexBlocks R w p (R * w) (List.ofFn e ++ List.ofFn g)) := by
      congr 1
      funext e
      congr 1
      funext g
      have h := blocks_append (count := R) (width := w) (bound := p)
        (List.ofFn e) (List.ofFn g) (by simp)
      rcases h with ⟨h₁, h₂⟩
      apply congrArg next
      exact Prod.ext h₁.symm h₂.symm
    _ = (PMF.uniformOfFintype (BitString (R * w + R * w))).bind
        (fun e => next (modIndexBlocks R w p 0 (List.ofFn e),
          modIndexBlocks R w p (R * w) (List.ofFn e))) := by
      exact (uniformOfFintype_bind_append (R * w) (R * w)
        (fun bits => next (modIndexBlocks R w p 0 bits,
          modIndexBlocks R w p (R * w) bits))).symm
    _ = (PMF.uniformOfFintype (BitString (R * w + R * w))).bind
        (fun e => f (bitsEq e)) := by
      congr 1
      funext e
      simp only [f]
      dsimp only [bitsEq, Equiv.coe_fn_mk]
      rw [← List.ofFn_congr (Nat.two_mul (R * w)).symm e]
    _ = (PMF.uniformOfFintype (BitString (2 * (R * w)))).bind f := by
      calc
        _ = ((PMF.uniformOfFintype (BitString (R * w + R * w))).map bitsEq).bind f := by
          exact (PMF.bind_map (PMF.uniformOfFintype (BitString (R * w + R * w))) bitsEq f).symm
        _ = _ := by rw [PMF.uniformOfFintype_map_equiv]

/-- Running the terminal checker samples three directions in reader order, then runs the
constraint check with the corresponding deterministic correction readers. -/
private theorem run_checkTerminal_eq_bind_correctAt
    (x : Succinct3CNFInstance) (π : List Bool → Bool) (p precision : ℕ) (r z : List ℕ)
    (claim : ℕ) :
    (Prover.ofProof π).run (checkTerminal x p precision r z claim) () =
      (ProbComp.eval (OracleComp.replicate x.labelBits
        (ProbComp.sampleModIndex (x.labelBits.size + p.size + precision) p))).bind
        fun d₀ => (ProbComp.eval (OracleComp.replicate x.labelBits
          (ProbComp.sampleModIndex (x.labelBits.size + p.size + precision) p))).bind
          fun d₁ => (ProbComp.eval (OracleComp.replicate x.labelBits
            (ProbComp.sampleModIndex (x.labelBits.size + p.size + precision) p))).bind
            fun d₂ => (Prover.ofProof π).run
              (verifyConstraint p x.clauseBits x.code.1 r z x.signWires claim fun j =>
                correctAt p x.labelBits
                  ((x.addressWires j).map fun w => z.getD w 0)
                  (![d₀, d₁, d₂] j)) () := by
  classical
  have run_correctAt (π : List Bool → Bool) (p n : ℕ) (point direction : List ℕ) (s : Unit) :
      (Prover.ofProof π).run (correctAt p n point direction) s =
        PMF.pure (verdict p n
          (List.ofFn fun i : Fin (QBFProtocol.replyLimit p n) =>
            π (encProd encBits encNat (correctionKey point direction, i.val)))
          ((pointKeys p n point direction).map fun key => ProofWord.value π key p.size), s) := by
    cases s
    simp only [correctAt, Prover.run_bind, ProofWord.run_readBits, PMF.pure_bind,
      ProofWord.run_readValues, Prover.run_pure]
  have hvec₀ (a b c : List ℕ) : ![a, b, c] (0 : Fin 3) = a := by rfl
  have hvec₁ (a b c : List ℕ) : ![a, b, c] (1 : Fin 3) = b := by rfl
  have hvec₂ (a b c : List ℕ) : ![a, b, c] (2 : Fin 3) = c := by rfl
  unfold checkTerminal
  simp only [verifyConstraint, Prover.run_bind, Prover.run_map, correctPoint,
    Prover.run_sample, _root_.PMF.map_bind, _root_.PMF.bind_map, PMF.bind_bind,
    run_correctAt, PMF.pure_bind, PMF.pure_map, Function.comp_def, hvec₀, hvec₁, hvec₂]

/-- Three independently sampled correction directions are read from consecutive blocks of one
uniform word, with the three readers receiving the blocks in order. -/
private theorem bind_three_modIndexBlocks_eq_uniform
    {α : Type} (L u p : ℕ) (next : (Fin 3 → List ℕ) → PMF α) :
    (((PMF.uniformOfFintype (BitString (L * u))).map
        (modIndexBlocks L u p 0 ∘ List.ofFn)).bind fun d₀ =>
      ((PMF.uniformOfFintype (BitString (L * u))).map
        (modIndexBlocks L u p 0 ∘ List.ofFn)).bind fun d₁ =>
        ((PMF.uniformOfFintype (BitString (L * u))).map
          (modIndexBlocks L u p 0 ∘ List.ofFn)).bind fun d₂ =>
          next ![d₀, d₁, d₂]) =
    (PMF.uniformOfFintype (BitString (3 * (L * u)))).bind fun γ =>
      next (fun j => modIndexBlocks L u p (j.val * (L * u)) (List.ofFn γ)) := by
  classical
  let N := L * u
  have hlen : 3 * N = N + (N + N) := by dsimp [N]; omega
  let bitsEq : BitString (N + (N + N)) ≃ BitString (3 * N) :=
    { toFun := fun e i => e (Fin.cast hlen i)
      invFun := fun e i => e (Fin.cast hlen.symm i)
      left_inv := by
        intro e
        funext i
        simp
      right_inv := by
        intro e
        funext i
        simp }
  let sampleBits (bits : List Bool) := modIndexBlocks L u p 0 bits
  let decode (bits : List Bool) : Fin 3 → List ℕ :=
    fun j => modIndexBlocks L u p (j.val * N) bits
  let nextBits (γ : BitString (3 * N)) := next (decode (List.ofFn γ))
  have blocksPrefix (a b : List Bool) (hspan : N ≤ a.length) :
      modIndexBlocks L u p 0 (a ++ b) = modIndexBlocks L u p 0 a := by
    unfold modIndexBlocks
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < L := List.mem_range.mp hj
    have hrow : j * u + u ≤ a.length := by
      calc
        j * u + u = (j + 1) * u := by simp [Nat.add_mul]
        _ ≤ L * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt hjlt)
        _ ≤ a.length := by simpa [N] using hspan
    have hdrop : u ≤ (a.drop (j * u)).length := by
      simp only [List.length_drop]
      omega
    change modIndexOf p (((a ++ b).drop (0 + j * u)).take u) =
      modIndexOf p ((a.drop (0 + j * u)).take u)
    simp only [Nat.zero_add]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length hdrop]
  have blocksSuffix (offset : ℕ) (a b : List Bool) (hstart : a.length ≤ offset) :
      modIndexBlocks L u p offset (a ++ b) =
        modIndexBlocks L u p (offset - a.length) b := by
    unfold modIndexBlocks
    refine List.map_congr_left fun j hj => ?_
    have hindex : a.length ≤ offset + j * u := by omega
    have hoff : offset + j * u - a.length = (offset - a.length) + j * u := by omega
    change modIndexOf p (((a ++ b).drop (offset + j * u)).take u) =
      modIndexOf p ((b.drop ((offset - a.length) + j * u)).take u)
    rw [List.drop_append, List.drop_eq_nil_of_le hindex, List.nil_append, hoff]
  have layout (a b c : List Bool) (ha : a.length = N) (hb : b.length = N)
      (hc : c.length = N) :
      decode (a ++ b ++ c) = ![sampleBits a, sampleBits b, sampleBits c] := by
    have h0 : modIndexBlocks L u p 0 (a ++ b ++ c) = modIndexBlocks L u p 0 a := by
      rw [List.append_assoc]
      exact blocksPrefix a (b ++ c) (by rw [ha])
    have h1 : modIndexBlocks L u p N (a ++ b ++ c) = modIndexBlocks L u p 0 b := by
      rw [List.append_assoc]
      calc
        _ = modIndexBlocks L u p (N - a.length) (b ++ c) :=
          blocksSuffix N a (b ++ c) (by rw [ha])
        _ = modIndexBlocks L u p 0 (b ++ c) := by rw [ha]; simp
        _ = modIndexBlocks L u p 0 b := blocksPrefix b c (by rw [hb])
    have hab : (a ++ b).length = N + N := by simp [ha, hb]
    have h2 : modIndexBlocks L u p (N + N) (a ++ b ++ c) =
        modIndexBlocks L u p 0 c := by
      calc
        _ = modIndexBlocks L u p (N + N - (a ++ b).length) c :=
          blocksSuffix (N + N) (a ++ b) c (by rw [hab])
        _ = modIndexBlocks L u p 0 c := by rw [hab]; simp
    funext j
    fin_cases j
    · simpa [decode, sampleBits] using h0
    · simpa [decode, sampleBits, N] using h1
    · simpa [decode, sampleBits, N, Nat.two_mul] using h2
  have hsplit :
      (((PMF.uniformOfFintype (BitString N)).map (sampleBits ∘ List.ofFn)).bind fun d₀ =>
        ((PMF.uniformOfFintype (BitString N)).map (sampleBits ∘ List.ofFn)).bind fun d₁ =>
          ((PMF.uniformOfFintype (BitString N)).map (sampleBits ∘ List.ofFn)).bind fun d₂ =>
            next ![d₀, d₁, d₂]) =
      (PMF.uniformOfFintype (BitString N)).bind fun e₀ =>
        (PMF.uniformOfFintype (BitString N)).bind fun e₁ =>
          (PMF.uniformOfFintype (BitString N)).bind fun e₂ =>
            next (decode (List.ofFn e₀ ++ List.ofFn e₁ ++ List.ofFn e₂)) := by
    simp only [PMF.bind_map, Function.comp_def]
    congr 1
    funext e₀
    congr 1
    funext e₁
    congr 1
    funext e₂
    exact congrArg next (layout (List.ofFn e₀) (List.ofFn e₁) (List.ofFn e₂)
      (by simp [N]) (by simp [N]) (by simp [N])).symm
  calc
    _ = (PMF.uniformOfFintype (BitString N)).bind fun e₀ =>
          (PMF.uniformOfFintype (BitString N)).bind fun e₁ =>
            (PMF.uniformOfFintype (BitString N)).bind fun e₂ =>
              next (decode (List.ofFn e₀ ++ List.ofFn e₁ ++ List.ofFn e₂)) := hsplit
    _ = (PMF.uniformOfFintype (BitString N)).bind fun e₀ =>
          (PMF.uniformOfFintype (BitString (N + N))).bind fun bits =>
            next (decode (List.ofFn e₀ ++ List.ofFn bits)) := by
      congr 1
      funext e₀
      simpa only [List.append_assoc] using
        (uniformOfFintype_bind_append N N
          (fun bits => next (decode (List.ofFn e₀ ++ bits)))).symm
    _ = (PMF.uniformOfFintype (BitString (N + (N + N)))).bind fun e =>
          next (decode (List.ofFn e)) :=
      (uniformOfFintype_bind_append N (N + N) (fun bits => next (decode bits))).symm
    _ = (PMF.uniformOfFintype (BitString (3 * N))).bind nextBits := by
      calc
        _ = ((PMF.uniformOfFintype (BitString (N + (N + N)))).map bitsEq).bind nextBits := by
          rw [PMF.bind_map]
          congr 1
          funext e
          congr 1
          apply congrArg decode
          exact List.ofFn_congr hlen.symm e
        _ = _ := by rw [PMF.uniformOfFintype_map_equiv]

/-- The three terminal correction samplers are one uniform block, drawn before the sumcheck
transcript and used by the three readers in order. -/
private theorem run_verifyChallenges_eq_uniform_bind
    (x : Succinct3CNFInstance) (π : List Bool → Bool) (p precision : ℕ) (r z : List ℕ) :
    (Prover.ofProof π).run (verifyChallenges x p precision r z) () =
      (PMF.uniformOfFintype
        (BitString (3 * (x.labelBits * (x.labelBits.size + p.size + precision))))).bind
        fun γ => (Prover.ofProof π).run (do
          let t ← SumcheckProof.verifyRounds p r x.sumcheckDegree p.size z
          if t.ok then
            verifyConstraint p x.clauseBits x.code.1 r z x.signWires t.claim fun j =>
              correctAt p x.labelBits
                ((x.addressWires j).map fun w => z.getD w 0)
                (modIndexBlocks x.labelBits (x.labelBits.size + p.size + precision) p
                  (j.val * (x.labelBits * (x.labelBits.size + p.size + precision)))
                  (List.ofFn γ))
          else pure false) () := by
  classical
  simp only [verifyChallenges, Prover.run_bind, SumcheckProof.run_verifyRounds,
    PMF.pure_bind]
  by_cases hok : (SumcheckProof.transcript π p r x.sumcheckDegree p.size z).ok
  · simp only [hok, ↓reduceIte]
    rw [run_checkTerminal_eq_bind_correctAt]
    simp only [eval_replicate_sampleModIndex]
    let next : (Fin 3 → List ℕ) → PMF (Bool × Unit) := fun ds =>
      (Prover.ofProof π).run (verifyConstraint p x.clauseBits x.code.1 r z x.signWires
        (SumcheckProof.transcript π p r x.sumcheckDegree p.size z).claim
        fun j => correctAt p x.labelBits
          ((x.addressWires j).map fun w => z.getD w 0) (ds j)) ()
    have hmerge := bind_three_modIndexBlocks_eq_uniform
      x.labelBits (x.labelBits.size + p.size + precision) p next
    simpa [next, Function.comp_def] using hmerge
  · have hokFalse : (SumcheckProof.transcript π p r x.sumcheckDegree p.size z).ok = false :=
      Bool.eq_false_of_not_eq_true hok
    simp only [hokFalse, Bool.false_eq_true, ↓reduceIte, Prover.run_pure, PMF.bind_const]

/-- After the axis test, the arithmetic and terminal phases use the two arithmetic blocks and the
three correction blocks of one fixed round. -/
private theorem run_arithmeticRound_eq_uniform_bind (x : Succinct3CNFInstance)
    (π : List Bool → Bool) (p precision : ℕ) :
    let L := x.labelBits
    let R := x.sumcheckVars
    let u := L.size + p.size + precision
    let v := R.size + p.size + precision
    (Prover.ofProof π).run (arithmeticRound x p precision) () =
      (PMF.uniformOfFintype (BitString (2 * (R * v)))).bind fun β =>
        (PMF.uniformOfFintype (BitString (3 * (L * u)))).bind fun γ =>
          (Prover.ofProof π).run (do
            let r := modIndexBlocks R v p 0 (List.ofFn β)
            let z := modIndexBlocks R v p (R * v) (List.ofFn β)
            let t ← SumcheckProof.verifyRounds p r x.sumcheckDegree p.size z
            if t.ok then
              verifyConstraint p x.clauseBits x.code.1 r z x.signWires t.claim fun j =>
                correctAt p L ((x.addressWires j).map fun w => z.getD w 0)
                  (modIndexBlocks L u p (j.val * (L * u)) (List.ofFn γ))
            else pure false) () := by
  classical
  let L := x.labelBits
  let R := x.sumcheckVars
  let u := L.size + p.size + precision
  let v := R.size + p.size + precision
  unfold arithmeticRound
  simp only [Prover.run_bind, Prover.run_sample, PMF.bind_map]
  change (ProbComp.eval (sampleTableauChallenges R p precision)).bind
    (fun rz => (Prover.ofProof π).run (verifyChallenges x p precision rz.1 rz.2) ()) = _
  rw [eval_sampleTableauChallenges_bind R p precision
    (fun rz => (Prover.ofProof π).run (verifyChallenges x p precision rz.1 rz.2) ())]
  simp_rw [run_verifyChallenges_eq_uniform_bind x π p precision]
  dsimp [L, R, u, v]
  simp only [Prover.run_bind]

/-- Decoding one full coin word gives exactly the axis, arithmetic and direction blocks supplied
to the fixed round. -/
private theorem run_fixedRound_roundChallenges_append (x : Succinct3CNFInstance)
    (π : List Bool → Bool)
    (α : BitString (1 + x.labelBits.size + (4 * axisGapDenominator x.labelBits).size +
      x.labelBits * (x.labelBits.size + (bertrandPrime x.fieldBound).size +
        (4 * axisGapDenominator x.labelBits).size)))
    (β : BitString (2 * (x.sumcheckVars * (x.sumcheckVars.size +
      (bertrandPrime x.fieldBound).size + (4 * axisGapDenominator x.labelBits).size))))
    (γ : BitString (3 * (x.labelBits * (x.labelBits.size +
      (bertrandPrime x.fieldBound).size + (4 * axisGapDenominator x.labelBits).size)))) :
    let L := x.labelBits
    let R := x.sumcheckVars
    let p := bertrandPrime x.fieldBound
    let s := (4 * axisGapDenominator L).size
    let a := 1 + L.size + s
    let u := L.size + p.size + s
    let v := R.size + p.size + s
    let coins := List.ofFn α ++ List.ofFn β ++ List.ofFn γ
    (Prover.ofProof π).run (fixedRound x (roundChallenges x coins)) () =
      (Prover.ofProof π).run (do
        if x.valid && decide (0 < x.labelBits) then do
          let ok ← checkAxisAt p (modIndexOf L ((List.ofFn α).take a))
            (modIndexBlocks L u p a (List.ofFn α))
          if ok then do
            let r := modIndexBlocks R v p 0 (List.ofFn β)
            let z := modIndexBlocks R v p (R * v) (List.ofFn β)
            let t ← SumcheckProof.verifyRounds p r x.sumcheckDegree p.size z
            if t.ok then
              verifyConstraint p x.clauseBits x.code.1 r z x.signWires t.claim fun j =>
                correctAt p L ((x.addressWires j).map fun w => z.getD w 0)
                  (modIndexBlocks L u p (j.val * (L * u)) (List.ofFn γ))
            else pure false
          else pure false
        else pure false) () := by
  classical
  dsimp only
  let L := x.labelBits
  let R := x.sumcheckVars
  let p := bertrandPrime x.fieldBound
  let s := (4 * axisGapDenominator L).size
  let a := 1 + L.size + s
  let u := L.size + p.size + s
  let v := R.size + p.size + s
  let αbits := List.ofFn α
  let βbits := List.ofFn β
  let γbits := List.ofFn γ
  let coins := αbits ++ βbits ++ γbits
  have hαlen : αbits.length = a + L * u := by
    dsimp [αbits, a, L, u, s, p]
    simp
  have hβlen : βbits.length = 2 * (R * v) := by
    dsimp [βbits, R, v, p, s, L]
    simp
  have hγlen : γbits.length = 3 * (L * u) := by
    dsimp [γbits, L, u, p, s]
    simp
  have hcoinsRight : coins = αbits ++ (βbits ++ γbits) := by
    simp only [coins, List.append_assoc]
  have hcoinsLeft : coins = (αbits ++ βbits) ++ γbits := rfl
  have blocksPrefix (count width bound offset : ℕ) (xs ys : List Bool)
      (hspan : offset + count * width ≤ xs.length) :
      modIndexBlocks count width bound offset (xs ++ ys) =
        modIndexBlocks count width bound offset xs := by
    unfold modIndexBlocks
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < count := List.mem_range.mp hj
    have hrow : offset + j * width + width ≤ xs.length := by
      calc
        offset + j * width + width = offset + (j + 1) * width := by
          rw [Nat.add_mul]
          simp [Nat.add_assoc]
        _ ≤ offset + count * width := Nat.add_le_add_left
          (Nat.mul_le_mul_right width (Nat.succ_le_of_lt hjlt)) _
        _ ≤ xs.length := hspan
    have hdrop : width ≤ (xs.drop (offset + j * width)).length := by
      simp only [List.length_drop]
      omega
    change modIndexOf bound (((xs ++ ys).drop (offset + j * width)).take width) =
      modIndexOf bound ((xs.drop (offset + j * width)).take width)
    rw [List.drop_append]
    exact congrArg (modIndexOf bound) (List.take_append_of_le_length hdrop)
  have blocksSuffix (count width bound offset : ℕ) (xs ys : List Bool)
      (hstart : xs.length ≤ offset)
      (hspan : offset - xs.length + count * width ≤ ys.length) :
      modIndexBlocks count width bound offset (xs ++ ys) =
        modIndexBlocks count width bound (offset - xs.length) ys := by
    unfold modIndexBlocks
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < count := List.mem_range.mp hj
    have hblock : (offset - xs.length) + j * width + width ≤ ys.length := by
      calc
        (offset - xs.length) + j * width + width =
            (offset - xs.length) + (j + 1) * width := by
          rw [Nat.add_mul]
          simp [Nat.add_assoc]
        _ ≤ (offset - xs.length) + count * width := Nat.add_le_add_left
          (Nat.mul_le_mul_right width (Nat.succ_le_of_lt hjlt)) _
        _ ≤ ys.length := hspan
    have hindex : xs.length ≤ offset + j * width := by omega
    have hindexEq : offset + j * width - xs.length =
        (offset - xs.length) + j * width := by omega
    have hxs : xs.drop (offset + j * width) = [] :=
      List.drop_eq_nil_of_le hindex
    change modIndexOf bound (((xs ++ ys).drop (offset + j * width)).take width) =
      modIndexOf bound ((ys.drop ((offset - xs.length) + j * width)).take width)
    rw [List.drop_append, hxs, List.nil_append, hindexEq]
  have hAxisTake : coins.take a = αbits.take a := by
    rw [hcoinsRight, List.take_append_of_le_length (by rw [hαlen]; omega)]
  have haxis : modIndexOf L (coins.take a) = modIndexOf L (αbits.take a) := by
    rw [hAxisTake]
  have hpoint : modIndexBlocks L u p a coins = modIndexBlocks L u p a αbits := by
    rw [hcoinsRight]
    apply blocksPrefix
    rw [hαlen]
  have hexternal :
      modIndexBlocks R v p (a + L * u) coins = modIndexBlocks R v p 0 βbits := by
    rw [hcoinsRight]
    have hstart : αbits.length ≤ a + L * u := by rw [hαlen]
    have hshift : a + L * u - αbits.length = 0 := by rw [hαlen]; omega
    have hspan : a + L * u - αbits.length + R * v ≤ (βbits ++ γbits).length := by
      rw [hshift, List.length_append, hβlen]
      omega
    rw [blocksSuffix R v p (a + L * u) αbits (βbits ++ γbits) hstart hspan,
      hshift]
    apply blocksPrefix
    rw [hβlen]
    omega
  have hchallenges :
      modIndexBlocks R v p (a + L * u + R * v) coins =
        modIndexBlocks R v p (R * v) βbits := by
    rw [hcoinsRight]
    have hstart : αbits.length ≤ a + L * u + R * v := by rw [hαlen]; omega
    have hshift : a + L * u + R * v - αbits.length = R * v := by
      rw [hαlen]
      omega
    have hspan : a + L * u + R * v - αbits.length + R * v ≤
        (βbits ++ γbits).length := by
      rw [hshift, List.length_append, hβlen]
      omega
    rw [blocksSuffix R v p (a + L * u + R * v) αbits (βbits ++ γbits) hstart hspan,
      hshift]
    apply blocksPrefix
    rw [hβlen]
    omega
  have hdirections :
      (List.range 3).map (fun j => modIndexBlocks L u p
        (a + L * u + 2 * (R * v) + j * (L * u)) coins) =
      (List.range 3).map (fun j => modIndexBlocks L u p (j * (L * u)) γbits) := by
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < 3 := List.mem_range.mp hj
    let offset := a + L * u + 2 * (R * v) + j * (L * u)
    have hprefixLen : (αbits ++ βbits).length = a + L * u + 2 * (R * v) := by
      simp only [List.length_append, hαlen, hβlen]
    have hstart : (αbits ++ βbits).length ≤ offset := by
      rw [hprefixLen]
      dsimp [offset]
      omega
    have hshift : offset - (αbits ++ βbits).length = j * (L * u) := by
      rw [hprefixLen]
      dsimp [offset]
      omega
    have hmul : j * (L * u) + L * u ≤ 3 * (L * u) := by
      calc
        j * (L * u) + L * u = (j + 1) * (L * u) := by
          rw [Nat.add_mul]
          simp
        _ ≤ 3 * (L * u) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hjlt)
    have hspan : offset - (αbits ++ βbits).length + L * u ≤ γbits.length := by
      rw [hshift, hγlen]
      exact hmul
    change modIndexBlocks L u p offset ((αbits ++ βbits) ++ γbits) =
      modIndexBlocks L u p (j * (L * u)) γbits
    rw [← hcoinsLeft]
    rw [blocksSuffix L u p offset (αbits ++ βbits) γbits hstart hspan, hshift]
  have hch : roundChallenges x coins =
      { axis := modIndexOf L (αbits.take a)
        point := modIndexBlocks L u p a αbits
        external := modIndexBlocks R v p 0 βbits
        challenges := modIndexBlocks R v p (R * v) βbits
        directions := (List.range 3).map fun j =>
          modIndexBlocks L u p (j * (L * u)) γbits } := by
    simp only [roundChallenges, RoundChallenges.mk.injEq]
    exact ⟨by simpa only [L, R, p, s, a, u, v, coins, αbits] using haxis,
      by simpa only [L, R, p, s, a, u, v, coins, αbits] using hpoint,
      by simpa only [L, R, p, s, a, u, v, coins, αbits, βbits] using hexternal,
      by simpa only [L, R, p, s, a, u, v, coins, αbits, βbits] using hchallenges,
      by simpa only [L, R, p, s, a, u, v, coins, γbits] using hdirections⟩
  rw [hch]
  simp [fixedRound, L, R, p, s, a, u, v, αbits, βbits, γbits,
    List.getD_eq_getElem?_getD]

/-- Three independent uniform blocks are one uniform word, split in the same order. -/
private theorem bind_uniform_append_three {β : Type} (a b c : ℕ)
    (f : List Bool → PMF β) :
    ((PMF.uniformOfFintype (BitString a)).bind fun α =>
      (PMF.uniformOfFintype (BitString b)).bind fun β =>
        (PMF.uniformOfFintype (BitString c)).bind fun γ =>
          f (List.ofFn α ++ List.ofFn β ++ List.ofFn γ)) =
    ((PMF.uniformOfFintype (BitString (a + (b + c)))).bind fun ρ => f (List.ofFn ρ)) := by
  calc
    _ = (PMF.uniformOfFintype (BitString a)).bind fun α =>
          (PMF.uniformOfFintype (BitString (b + c))).bind fun δ =>
            f (List.ofFn α ++ List.ofFn δ) := by
      congr 1
      funext α
      simpa only [List.append_assoc] using
        (uniformOfFintype_bind_append b c
          (fun bits => f (List.ofFn α ++ bits))).symm
    _ = _ := (uniformOfFintype_bind_append a (b + c) f).symm

/-- Independent coin blocks commute past a phase whose distribution does not depend on those
blocks. -/
private theorem bind_comm_independent_blocks
    {α β γ δ : Type} (axis : PMF α) (first : PMF β) (second : PMF γ)
    (next : α → β → γ → PMF δ) :
    first.bind (fun b => second.bind fun c => axis.bind fun a => next a b c) =
    axis.bind (fun a => first.bind fun b => second.bind fun c => next a b c) := by
  calc
    _ = first.bind fun b => axis.bind fun a => second.bind fun c => next a b c := by
      congr 1
      funext b
      exact (PMF.bind_comm axis second (fun a c => next a b c)).symm
    _ = _ := (PMF.bind_comm axis first (fun a b =>
      second.bind fun c => next a b c)).symm

/-- The round may draw all its coins first: against a static proof, its distribution is that of
the round with the drawn values decoded from a uniformly random word of `roundCoins x` bits. Each
draw of the round is the residue of a block of fair bits of a fixed width, and the blocks that are
not read because an earlier test rejected do not change the distribution. -/
theorem run_proofRound (x : Succinct3CNFInstance) (π : List Bool → Bool) :
    (Prover.ofProof π).run (proofRound x) () =
      (PMF.uniformOfFintype (BitString (roundCoins x))).bind fun ρ =>
        (Prover.ofProof π).run (fixedRound x (roundChallenges x (List.ofFn ρ))) () := by
  classical
      let L := x.labelBits
      let R := x.sumcheckVars
      let p := bertrandPrime x.fieldBound
      let s := (4 * axisGapDenominator L).size
      let a := 1 + L.size + s
      let u := L.size + p.size + s
      let v := R.size + p.size + s
      let A := a + L * u
      let B := 2 * (R * v)
      let C := 3 * (L * u)
      have hcoinlen : roundCoins x = A + (B + C) := by
        dsimp [roundCoins, A, B, C, a, u, v, L, R, p, s]
        ring
      by_cases hguard : (x.valid && decide (0 < x.labelBits)) = true
      · simp only [proofRound, hguard, ↓reduceIte, Prover.run_bind]
        obtain ⟨hvalidBool, hpositiveBool⟩ := Bool.and_eq_true_iff.mp hguard
        rw [run_axisRound_eq_uniform_bind π x.labelBits (bertrandPrime x.fieldBound)
          (4 * axisGapDenominator x.labelBits).size]
        rw [hcoinlen]
        rw [← bind_uniform_append_three A B C
          (fun bits => (Prover.ofProof π).run
            (fixedRound x (roundChallenges x bits)) ())]
        simp_rw [run_fixedRound_roundChallenges_append]
        simp only [hvalidBool, hpositiveBool, Bool.and_self, ↓reduceIte, Prover.run_bind,
          PMF.bind_bind]
        apply congrArg (PMF.bind (PMF.uniformOfFintype (BitString A)))
        funext α
        rw [bind_comm_independent_blocks]
        apply congrArg (PMF.bind ((Prover.ofProof π).run
          (checkAxisAt (bertrandPrime x.fieldBound)
            (modIndexOf x.labelBits
              ((List.ofFn α).take (1 + x.labelBits.size +
                (4 * axisGapDenominator x.labelBits).size)))
            (modIndexBlocks x.labelBits
              (x.labelBits.size + (bertrandPrime x.fieldBound).size +
                (4 * axisGapDenominator x.labelBits).size)
              (bertrandPrime x.fieldBound)
              (1 + x.labelBits.size + (4 * axisGapDenominator x.labelBits).size)
              (List.ofFn α))) ()))
        funext q
        cases q with
        | mk outcome state =>
          cases outcome with
          | false =>
            simp [Prover.run_pure]
          | true =>
            cases state
            simp only [↓reduceIte]
            rw [run_arithmeticRound_eq_uniform_bind x π p s]
      · have hfalse : (x.valid && decide (0 < x.labelBits)) = false := by
          cases h : (x.valid && decide (0 < x.labelBits)) <;> simp_all
        simp [proofRound, fixedRound, hfalse, Prover.run_pure]

open Classical in
/-- The round without adaptivity. There are a number `m x` of coins, computable in polynomial
time in unary, a nonadaptive procedure on an instance and a word of coins, and a polynomial
bound on the lengths of its queries, such that against every proof the acceptance probability
of the round is the fraction of the words of `m x` coins on which the procedure accepts. All
coins are drawn first; the addresses of the axis test, of the rows of the
sum-check and of the correction depend on the instance and on the coins only; a rejection of an
earlier phase is taken into account by the combiner. -/
theorem exists_nonadaptive_proofRound :
    ∃ (m : Succinct3CNFInstance → ℕ)
      (P : NonadaptiveProc (encProd encSuccinct3CNF encBits) encBool) (q : Polynomial ℕ),
      ComputableInPolyTime m encSuccinct3CNF encUnary ∧
      (∀ (x : Succinct3CNFInstance) (ρ : BitString (m x)) (j : ℕ),
        j < P.count (x, List.ofFn ρ) →
        (P.query ((x, List.ofFn ρ), j)).length ≤ q.eval (encSuccinct3CNF x).length) ∧
      ∀ (x : Succinct3CNFInstance) (π : List Bool → Bool),
        acceptProb (proofRound x) (Prover.ofProof π) =
          ((Finset.univ.filter fun ρ : BitString (m x) =>
            P.run {w | π w = true} (x, List.ofFn ρ) = true).card : ℝ≥0∞) / 2 ^ m x := by
  obtain ⟨P₀, hP₀⟩ := exists_nonadaptive_fixedRound
  have hf : ComputableInPolyTime
      (fun z : Succinct3CNFInstance × List Bool => (z.1, roundChallenges z.1 z.2))
      (encProd encSuccinct3CNF encBits) (encProd encSuccinct3CNF encRoundChallenges) :=
    (ComputableInPolyTime.fst _ _).prod computableInPolyTime_roundChallenges
  obtain ⟨q, hq⟩ :=
    (P₀.preprocess hf).exists_length_query_le_of_coins computableInPolyTime_roundCoins
  refine ⟨roundCoins, P₀.preprocess hf, q, computableInPolyTime_roundCoins, hq, fun x π => ?_⟩
  have hrun : (Prover.ofProof π).run (proofRound x) () =
      (PMF.uniformOfFintype (BitString (roundCoins x))).map fun ρ =>
        ((P₀.preprocess hf).run {w | π w = true} (x, List.ofFn ρ), ()) := by
    rw [run_proofRound, ← PMF.bind_pure_comp]
    congr 1
    funext ρ
    rw [hP₀, Function.comp_apply, NonadaptiveProc.run_preprocess]
  rw [acceptProb, hrun, PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_apply,
    Cslib.BitString.card, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_pow,
    Nat.cast_ofNat]
  rfl

end Cslib.Complexity.MIP
