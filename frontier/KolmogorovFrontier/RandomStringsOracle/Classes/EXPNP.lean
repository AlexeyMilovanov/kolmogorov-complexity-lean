/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# `EXP` relative to an oracle and `EXP ^ NP`

The library has `E` relative to an oracle (`EWithOracle`, clock `2 ^ O(n)`). The library also
defines `EXPWithOracle A enc` with clock `2 ^ poly(n)`, and this file defines
`EXPNP enc = ⋃ A ∈ NP, EXPWithOracle A enc`.

## Main definitions

* `Cslib.Complexity.EXPNP`.

## Main results

* `Cslib.Complexity.EXP_subset_EXPNP`, `Cslib.Complexity.NEXP_subset_EXPNP`,
  `Cslib.Complexity.ENP_subset_EXPNP`: the class contains what it should.
* `Cslib.Probability.IsOraclePolyExpTimeOn.query_bounds`: the number and the length of the
  requests are bounded by the clock.
-/

@[expose] public section

namespace Cslib

namespace Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

section Normalization

open Cslib.Complexity

variable {Operation α β γ : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}

open Turing.MultiTapePTM.Internal.Oracle _root_.Turing.MultiTapeMachine in
/-- A run of a finite oracle machine whose start word and clock are both polynomial-time
computable from the input is clean (`IsTidyOraclePPTOn`); the proof of
`isOraclePPTOn_runOracle_pair` below uses it. -/
private theorem isTidyOraclePPTOn_runOracle_of_polyTime {k : ℕ} {Control : Type}
    [Finite Operation] [Finite Control] {a : Type} {inp : a ↪ List Bool}
    (machine : Turing.MultiTapePTM k Bool Control Operation)
    {word : a → List Bool} {clock : a → ℕ}
    (hword : ComputableInPolyTime word inp encBits)
    (hclock : ComputableInPolyTime clock inp encUnary) :
    IsTidyOraclePPTOn inp encBits (fun x : a => machine.runOracle (clock x) (word x)) := by
  let _ := Fintype.ofFinite Operation
  obtain ⟨cf, hconfigurationSize⟩ :=
    length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  have hclockPoly : PolyBounded (fun x => (inp x).length) clock := by
    simpa only [encUnary_apply, List.length_replicate] using hclock.polyBounded_length
  have hwordPoly : PolyBounded (fun x => (inp x).length) (fun x => (word x).length) := by
    simpa only [encBits_apply, Function.Embedding.coe_refl, id_eq] using hword.polyBounded_length
  have hstart : ComputableInPolyTime
      (fun x => FiniteConfig.init (k := k) (Oracle := Operation) machine.initial (word x))
      inp encFiniteConfig := by
    have h0 : ComputableInPolyTime
        (fun w : List Bool => FiniteConfig.init (k := k) (Oracle := Operation) machine.initial w)
        encBits encFiniteConfig := by fun_prop
    exact h0.comp hword
  let step (x : a) (cfg : FiniteConfig k Bool Control Operation) :
      FunctionOracleComp Operation (FiniteConfig k Bool Control Operation) :=
    machine.finiteStep (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op query => List.take (clock x) <$> ProbOracleComp.query
        (spec := fun _ : Operation × List Bool => List Bool) (op, query)) cfg
  have hstep : IsTidyOraclePPTOn (encProd inp encFiniteConfig) encFiniteConfig
      (fun pair => step pair.1 pair.2) :=
    (IsTidyOraclePPTOn.finiteStep machine).preprocess
      (prepare := fun pair : a × FiniteConfig k Bool Control Operation =>
        (clock pair.1, pair.2))
      (ComputableInPolyTime.prod (hclock.comp (ComputableInPolyTime.fst inp encFiniteConfig))
        (ComputableInPolyTime.snd inp encFiniteConfig))
  have hloop := (IsTidyOraclePPTOn.iterateWith_spec hclock hstart hstep
    (fun x i cfg => FiniteConfig.SpaceBound (word x).length i (clock x) cfg)
    (fun x => FiniteConfig.spaceBound_init _ _ _)
    (by
      intro x i cfg _ hcfg next hnext
      cases hstate : cfg.tapes.state <;>
        simp only [step, MultiTapeMachine.finiteStep, hstate] at hnext
      · exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸
          hcfg.mono le_rfl (Nat.le_succ i) le_rfl
      obtain ⟨action, _, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      cases action with
      | step action symbol move =>
        exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸ hcfg.step action symbol move
      | query channel control =>
        obtain ⟨answer, hanswer, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hanswer
        exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸
          hcfg.receive channel control _ (List.length_take_le _ _))
    (size := fun x => cf * ((word x).length + clock x + clock x + 1))
    ((PolyBounded.const cf).mul
      ((hwordPoly.add hclockPoly |>.add hclockPoly).add (.const 1)))
    (fun x i cfg hi hcfg => (hconfigurationSize _ _ _ cfg hcfg).trans
      (Nat.mul_le_mul_left cf (by lia)))).1
  refine (hloop.map (by fun_prop : ComputableInPolyTime
    (fun cfg : FiniteConfig k Bool Control Operation => cfg.tapes.output)
    encFiniteConfig encBits)).congr fun x State oracle s => ?_
  rw [← finiteRunFrom_take_runOracle]
  rfl

/-- A fixed finite oracle machine, run with a clock given in unary together with its input, is a
polynomial-time oracle computation of the pair (input, clock). -/
theorem isOraclePPTOn_runOracle_pair {k : ℕ} {Control : Type}
    [Finite Operation] [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Operation) :
    IsOraclePPTOn (encProd encBits encUnary) encBits
      (fun p : List Bool × ℕ => machine.runOracle p.2 p.1) := by
  have hword : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      (encProd encBits encUnary) encBits := ComputableInPolyTime.fst encBits encUnary
  have hclock : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
      (encProd encBits encUnary) encUnary := ComputableInPolyTime.snd encBits encUnary
  exact (isTidyOraclePPTOn_runOracle_of_polyTime machine hword hclock).isOraclePPTOn

private theorem preprocess_expPoly_clock_bound (p : Polynomial ℕ) (C c₂ d₂ : ℕ) :
    ∃ c d : ℕ, ∀ n : ℕ,
      5 * (C * (2 ^ p.eval n + 1)) + c₂ * (C * (2 ^ p.eval n + 1) + 1) ^ d₂ + 9 ≤
        c * 2 ^ ((n + 1) ^ d) := by
  obtain ⟨c₀, e, hp⟩ :=
    polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
  let D := c₀ + e
  let A := C * (2 ^ c₀ + 1) + 1
  let B := 5 * A + c₂ * A ^ d₂ + 9
  refine ⟨B * 2 ^ (d₂ + 1), D + d₂ + 1, fun n => ?_⟩
  let X := n + 1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hq : p.eval n ≤ c₀ + X ^ D := by
    by_cases hn : n = 0
    · subst n
      calc
        p.eval 0 ≤ c₀ * (0 + 1) ^ e := hp 0
        _ ≤ c₀ + (0 + 1) ^ D := by simp
    · have hX2 : 2 ≤ X := by dsimp [X]; omega
      have hcoeff : c₀ ≤ X ^ c₀ := by
        calc
          c₀ ≤ 2 ^ c₀ := Nat.lt_two_pow_self.le
          _ ≤ X ^ c₀ := Nat.pow_le_pow_left hX2 _
      calc
        p.eval n ≤ c₀ * X ^ e := hp n
        _ ≤ X ^ c₀ * X ^ e := Nat.mul_le_mul_right _ hcoeff
        _ = X ^ D := by rw [← Nat.pow_add]
        _ ≤ c₀ + X ^ D := Nat.le_add_left _ _
  let R := 2 ^ (X ^ D)
  have hR : 1 ≤ R := Nat.one_le_two_pow
  have h2q : 2 ^ p.eval n ≤ 2 ^ c₀ * R := by
    calc
      2 ^ p.eval n ≤ 2 ^ (c₀ + X ^ D) := Nat.pow_le_pow_right (by norm_num) hq
      _ = 2 ^ c₀ * R := by simp [R, pow_add]
  have hfirst : C * (2 ^ p.eval n + 1) + 1 ≤ A * R := by
    calc
      C * (2 ^ p.eval n + 1) + 1 ≤ C * (2 ^ c₀ * R + 1) + 1 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.add_le_add_right h2q 1)) 1
      _ ≤ C * (2 ^ c₀ * R + R) + R := by
        exact Nat.add_le_add (Nat.mul_le_mul_left C (Nat.add_le_add_left hR _)) hR
      _ = A * R := by dsimp [A]; ring
  have hfirst' : C * (2 ^ p.eval n + 1) ≤ A * R := by omega
  have hRpow : R ≤ R ^ (d₂ + 1) := Nat.le_self_pow (by omega) R
  have hRpow1 : 1 ≤ R ^ (d₂ + 1) := Nat.one_le_pow _ _ hR
  have hpower :
      (C * (2 ^ p.eval n + 1) + 1) ^ d₂ ≤ (A ^ d₂) * R ^ (d₂ + 1) := by
    calc
      _ ≤ (A * R) ^ d₂ := Nat.pow_le_pow_left hfirst d₂
      _ = A ^ d₂ * R ^ d₂ := by rw [Nat.mul_pow]
      _ ≤ A ^ d₂ * R ^ (d₂ + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (by omega))
  have hcost :
      5 * (C * (2 ^ p.eval n + 1)) +
          c₂ * (C * (2 ^ p.eval n + 1) + 1) ^ d₂ + 9 ≤
        B * R ^ (d₂ + 1) := by
    have hlin :
        5 * (C * (2 ^ p.eval n + 1)) ≤ 5 * A * R ^ (d₂ + 1) := by
      calc
        _ ≤ (5 * A) * R := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 5 hfirst'
        _ ≤ 5 * A * R ^ (d₂ + 1) := Nat.mul_le_mul_left _ hRpow
    have hpoly :
        c₂ * (C * (2 ^ p.eval n + 1) + 1) ^ d₂ ≤
          c₂ * A ^ d₂ * R ^ (d₂ + 1) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left c₂ hpower
    have hconst : 9 ≤ 9 * R ^ (d₂ + 1) := by
      simpa using Nat.mul_le_mul_left 9 hRpow1
    calc
      _ ≤ (5 * A) * R ^ (d₂ + 1) +
          (c₂ * A ^ d₂) * R ^ (d₂ + 1) + 9 * R ^ (d₂ + 1) := by
        exact Nat.add_le_add (Nat.add_le_add hlin hpoly) hconst
      _ = B * R ^ (d₂ + 1) := by dsimp [B]; ring
  have hexp :
      (d₂ + 1) * X ^ D ≤ (d₂ + 1) + X ^ (D + d₂ + 1) := by
    by_cases hn : n = 0
    · simp [hn, X]
    · have hX2 : 2 ≤ X := by dsimp [X]; omega
      have hcoeff : d₂ + 1 ≤ X ^ (d₂ + 1) := by
        calc
          d₂ + 1 ≤ 2 ^ (d₂ + 1) := Nat.lt_two_pow_self.le
          _ ≤ X ^ (d₂ + 1) := Nat.pow_le_pow_left hX2 _
      calc
        (d₂ + 1) * X ^ D ≤ X ^ (d₂ + 1) * X ^ D := Nat.mul_le_mul_right _ hcoeff
        _ = X ^ (D + d₂ + 1) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ (d₂ + 1) + X ^ (D + d₂ + 1) := Nat.le_add_left _ _
  calc
    _ ≤ B * R ^ (d₂ + 1) := hcost
    _ ≤ B * (2 ^ (d₂ + 1) * 2 ^ (X ^ (D + d₂ + 1))) := by
      calc
        B * R ^ (d₂ + 1) = B * 2 ^ ((d₂ + 1) * X ^ D) := by
          simp [R, ← Nat.pow_mul, Nat.mul_comm]
        _ ≤ B * 2 ^ ((d₂ + 1) + X ^ (D + d₂ + 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
        _ = B * (2 ^ (d₂ + 1) * 2 ^ (X ^ (D + d₂ + 1))) := by rw [pow_add]
    _ = (B * 2 ^ (d₂ + 1)) * 2 ^ (X ^ (D + d₂ + 1)) := by ring
    _ = (B * 2 ^ (d₂ + 1)) * 2 ^ ((n + 1) ^ (D + d₂ + 1)) := by rfl

private theorem IsOraclePPTOn.preprocess_polyExp
    {program : β → FunctionOracleComp Operation γ} {prepare : α → β}
    {S : α → ℕ} (p : Polynomial ℕ)
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInOWithOutput prepare input middle
      (fun a => 2 ^ p.eval (input a).length) S) :
    IsOraclePolyExpTimeOn input output (fun a => program (prepare a)) := by
  classical
  obtain ⟨hops, k₂, Control₂, hfinite₂, target, c₂, d₂, htarget⟩ := hprogram.oraclePhase
  obtain ⟨C, ⟨k₁, State₁, hfinite₁, tm, htm⟩, -⟩ := Internal.NormalForm.inO hprepare
  obtain ⟨c, d, hclock⟩ := preprocess_expPoly_clock_bound p C c₂ d₂
  let source : MultiTapePTM k₁ Bool State₁ Operation := ofDeterministic tm
  let firstTime : α → ℕ := fun a => C * (2 ^ p.eval (input a).length + 1)
  have hsource (a : α) : source.ComputesTidily (input a) (firstTime a)
      (pure (middle (prepare a))) :=
    ComputesTidily.of_deterministic (htm a)
  let continuation : List Bool → FunctionOracleComp Operation (List Bool) :=
    Function.extend middle (fun b => output <$> program b) (fun _ => pure [])
  have hcontinuation (b : β) : continuation (middle b) = output <$> program b :=
    middle.injective.extend_apply _ _ b
  have hclock' (n : ℕ) :
      5 * (C * (2 ^ p.eval n + 1)) + c₂ * (C * (2 ^ p.eval n + 1) + 1) ^ d₂ + 9 ≤
        (2 * c) * 2 ^ (2 ^ d * n ^ d) := by
    calc
      _ ≤ c * 2 ^ ((n + 1) ^ d) := hclock n
      _ ≤ (2 * c) * 2 ^ (2 ^ d * n ^ d) := by
        by_cases hn : n = 0
        · subst n
          by_cases hd : d = 0 <;> simp [hd] <;> omega
        · have hn' : 1 ≤ n := by omega
          have hbase : n + 1 ≤ 2 * n := by omega
          have hexp : (n + 1) ^ d ≤ 2 ^ d * n ^ d := by
            calc
              (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left hbase d
              _ = 2 ^ d * n ^ d := by rw [Nat.mul_pow]
          calc
            c * 2 ^ ((n + 1) ^ d) ≤ c * 2 ^ (2 ^ d * n ^ d) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
            _ ≤ (2 * c) * 2 ^ (2 ^ d * n ^ d) :=
              Nat.mul_le_mul_right _ (by omega)
  refine ⟨hops, _, _, inferInstance, target.tidyComp source true, 2 * c, 2 ^ d, d, ?_⟩
  intro a State oracle s
  have hcomp := (hsource a).comp true (prog₂ := continuation)
    (t₂ := c₂ * (firstTime a + 1) ^ d₂)
    (fun word State oracle s s' hword => by
      have hlen := (hsource a).length_output_le oracle s hword
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hword
      obtain ⟨rfl, -⟩ := hword
      rw [hcontinuation]
      exact (htarget (prepare a)).mono (Nat.mul_le_mul_left c₂
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d₂)))
  simpa only [pure_bind, hcontinuation] using
    ((hcomp.mono (hclock' ((input a).length))).runOracle oracle s).symm

/-- A polynomial-time oracle program applied after a deterministic preparation computable in time
`2 ^ p(n)` has the certificate `IsOraclePolyExpTimeOn`. -/
theorem IsOraclePPTOn.preprocess_expPoly
    {program : β → FunctionOracleComp Operation γ} {prepare : α → β}
    {S : α → ℕ} (p : Polynomial ℕ)
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare : ComputableInOWithOutput prepare input middle
      (fun a => 2 ^ p.eval (input a).length) S) :
    IsOraclePolyExpTimeOn input output (fun a => program (prepare a)) :=
  hprogram.preprocess_polyExp p hprepare

/-- A finite oracle machine bounds the number and length of its requests by its running clock. -/
theorem IsOraclePolyExpTimeOn.query_bounds {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → FunctionOracleComp Operation β}
    (h : IsOraclePolyExpTimeOn input output program) :
    ∃ c d e : ℕ, ∀ a : α,
      ProbOracleComp.IsQueryBounded (program a)
          (c * 2 ^ (d * (input a).length ^ e)) ∧
        ProbOracleComp.QueriesSatisfy
          (fun request => request.2.length ≤ c * 2 ^ (d * (input a).length ^ e))
          (program a) := by
  obtain ⟨_, k, Control, _, machine, c, d, e, hrun⟩ := h
  refine ⟨c, d, e, fun a => ?_⟩
  let Q := c * 2 ^ (d * (input a).length ^ e)
  obtain ⟨hcalls, hsize⟩ := machine.query_bounds_runOracle Q (input a)
  have htranscript (State : Type)
      (oracle : Operation × List Bool → StateT State PMF (List Bool))
      (s s' : State) (result : List Bool)
      (transcript : OracleComp.Transcript (fun _ : Operation × List Bool => List Bool))
      (hmem : (result, s', transcript) ∈ (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (output <$> program a) (s, [])).support) :
      transcript.length ≤ Q ∧ ∀ entry ∈ transcript, entry.1.2.length ≤ Q := by
    rw [hrun a (State × OracleComp.Transcript
      (fun _ : Operation × List Bool => List Bool)) (OracleComp.withTranscript oracle) (s, [])]
      at hmem
    exact ⟨hcalls.length_transcript_le oracle hmem,
      hsize.forall_mem_transcript oracle hmem⟩
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mp
      (ProbOracleComp.isQueryBounded_of_length_transcript_le fun State oracle s s' result
        transcript hmem => (htranscript State oracle s s' result transcript hmem).1),
    (OracleComp.queriesSatisfy_map_iff _ _).mp
      (ProbOracleComp.queriesSatisfy_of_forall_mem_transcript fun State oracle s s' result
        transcript hmem => (htranscript State oracle s s' result transcript hmem).2)⟩

private theorem deterministic_query_bounds_pullback_count
    {Operation β : Type} {program : Complexity.WordQueryComp Operation β} {Q : ℕ}
    (hcount : ProbOracleComp.IsQueryBounded
      (OracleComp.interpret ProbOracleComp.query program) Q) :
    OracleComp.IsQueryBounded program Q := by
  revert Q hcount
  induction program using OracleComp.induction with
  | pure a =>
    intro Q hcount
    exact OracleComp.IsCostBounded.pure a Q
  | query_bind q cont ih =>
    intro Q hcount
    have hstep : OracleComp.IsCostBounded
        (Sum.elim (fun _ : ℕ => 0) (fun _ : Operation × List Bool => 1))
        (OracleComp.query (Sum.inr q) >>= fun answer =>
          OracleComp.interpret ProbOracleComp.query (cont answer)) Q := by
      simpa only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, ProbOracleComp.query] using hcount
    obtain ⟨hq, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hstep
    apply OracleComp.IsCostBounded.liftBind_iff.mpr
    constructor
    · simpa only [Sum.elim_inr] using hq
    · intro answer
      have hcont' : ProbOracleComp.IsQueryBounded
          (OracleComp.interpret ProbOracleComp.query (cont answer)) (Q - 1) := by
        simpa only [ProbOracleComp.IsQueryBounded, Sum.elim_inr,
          PFunctor.FreeM.pure_bind] using hcont answer
      exact ih answer hcont'

private theorem deterministic_query_bounds_pullback_length
    {Operation β : Type} {program : Complexity.WordQueryComp Operation β} {Q : ℕ}
    (hlen : ProbOracleComp.QueriesSatisfy
      (fun q : Operation × List Bool => q.2.length ≤ Q)
      (OracleComp.interpret ProbOracleComp.query program)) :
    OracleComp.QueriesSatisfy (fun q : Operation × List Bool => q.2.length ≤ Q) program := by
  classical
  revert Q hlen
  induction program using OracleComp.induction with
  | pure a =>
    intro Q hlen
    exact OracleComp.QueriesSatisfy.pure a
  | query_bind q cont ih =>
    intro Q hlen
    have hstep : OracleComp.QueriesSatisfy
        (Sum.elim (fun _ : ℕ => True)
          (fun q : Operation × List Bool => q.2.length ≤ Q))
        (OracleComp.query (Sum.inr q) >>= fun answer =>
          OracleComp.interpret ProbOracleComp.query (cont answer)) := by
      simpa only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, ProbOracleComp.QueriesSatisfy,
        ProbOracleComp.query] using hlen
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hstep
    apply OracleComp.QueriesSatisfy.liftBind_iff.mpr
    constructor
    · exact hq
    · intro answer
      have hcont' : ProbOracleComp.QueriesSatisfy
          (fun q : Operation × List Bool => q.2.length ≤ Q)
          (OracleComp.interpret ProbOracleComp.query (cont answer)) := by
        simpa only [ProbOracleComp.QueriesSatisfy,
          PFunctor.FreeM.pure_bind] using hcont answer
      exact ih answer hcont'

/-- Query bounds for a deterministic word-query program with the certificate
`IsOraclePolyExpTimeOn`: on every path and whatever the answers, at most `c * 2 ^ (d * n ^ e)`
requests, each of at most that length. -/
theorem IsOraclePolyExpTimeOn.deterministic_query_bounds
    {encOut : β ↪ List Bool} {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyExpTimeOn input encOut
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ c d e : ℕ, ∀ a,
      OracleComp.IsQueryBounded (program a)
        (c * 2 ^ (d * (input a).length ^ e)) ∧
      OracleComp.QueriesSatisfy
        (fun q => q.2.length ≤ c * 2 ^ (d * (input a).length ^ e))
        (program a) := by
  obtain ⟨c, d, e, hbounds⟩ := IsOraclePolyExpTimeOn.query_bounds h
  refine ⟨c, d, e, fun a => ?_⟩
  obtain ⟨hcount, hlen⟩ := hbounds a
  exact ⟨deterministic_query_bounds_pullback_count hcount,
    deterministic_query_bounds_pullback_length hlen⟩

/-- `Cslib.Probability.IsOraclePPTOn.exists_run_pure_false_stateM` with the clock
`c * 2 ^ (d * n ^ e)`: a finite machine whose run with every coin fixed to `false` returns,
against every deterministic stateful oracle, the encoded result of the program and the same final
state. -/
theorem IsOraclePolyExpTimeOn.exists_run_pure_false_stateM
    {encOut : β ↪ List Bool} {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyExpTimeOn input encOut
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Operation) (c d e : ℕ),
      ∀ a (σ : Type) (step : Operation × List Bool → σ → List Bool × σ) (s : σ),
        (OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
          (machine.run (pure false) (fun op word => OracleComp.query (op, word))
            (c * 2 ^ (d * (input a).length ^ e)) (input a))).run s =
        Prod.map encOut id
          ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _))
            (program a)).run s) := by
  obtain ⟨-, k, Control, hfinite, machine, c, d, e, h⟩ := h
  refine ⟨k, Control, hfinite, machine, c, d, e, fun a σ step s => ?_⟩
  have run_interpret_interpret_query_stateM {γ : Type}
      (program : WordQueryComp Operation γ) (s : σ) :
      (OracleComp.interpret (OracleComp.sumHandler
        (fun n => StateT.lift (ProbComp.unifOracle n))
        (fun q s => PMF.pure (step q s)))
        (OracleComp.interpret ProbOracleComp.query program)).run s =
        PMF.pure ((OracleComp.interpret (m := StateM σ)
          (fun q => (step q : StateM σ _)) program).run s) := by
    rw [OracleComp.interpret_interpret]
    simp only [ProbOracleComp.interpret_query]
    induction program using PFunctor.FreeM.induction generalizing s with
    | pure b => rfl
    | lift_bind q cont ih =>
      rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
        OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind]
      exact (PMF.pure_bind _ _).trans (ih _ _)
  have hcert := h a σ (fun q s => PMF.pure (step q s)) s
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, StateT.run_map, run_interpret_interpret_query_stateM,
    PMF.monad_map_eq_map, PMF.pure_map] at hcert
  have hmem := MultiTapePTM.mem_support_runConfigFrom_pure_stateM machine false step s
    (c * 2 ^ (d * (input a).length ^ e)) (machine.initialConfig (input a))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  rw [← PMF.mem_support_pure_iff, Prod.map_def]
  dsimp only [id]
  rw [hcert]
  simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  exact ⟨_, hmem, rfl⟩

end Normalization

end Probability

namespace Complexity

open Probability Turing.MultiTapeTM

variable {α β : Type}

/-- Membership in `EXPWithOracle A enc` unfolded: `L` is decided by a function computable in time
`2 ^ poly(n)` relative to `A`. -/
theorem mem_EXPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ EXPWithOracle A enc ↔ ∃ f : α → Bool,
      ComputableInPolyExpTimeWithOracle A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true :=
  Iff.rfl

/-- **`EXP ^ NP`**: the problems decidable in time `2 ^ poly(n)` relative to some oracle language
in `NP`. The requests may have length `2 ^ poly(n)`. -/
def EXPNP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, EXPWithOracle A enc

/-- `L ∈ EXPNP enc` iff `L ∈ EXPWithOracle A enc` for some oracle language `A ∈ NP`. -/
theorem mem_EXPNP {enc : α ↪ List Bool} {L : Set α} :
    L ∈ EXPNP enc ↔ ∃ A ∈ NP encBits, L ∈ EXPWithOracle A enc := by
  simp only [EXPNP, Set.mem_iUnion, exists_prop]

/-- A deterministic preparation computable in time `O(2 ^ ((n + 1) ^ d))` followed by a problem
in `P` relative to `A` gives a problem in `EXP` relative to `A`. -/
theorem preimage_mem_EXPWithOracle {α β : Type} {A : Set (List Bool)} {enc : α ↪ List Bool}
    {middle : β ↪ List Bool} {M : Set β} {prepare : α → β} {S : α → ℕ} {d : ℕ}
    (hM : M ∈ PWithOracle A middle)
    (hprepare : Turing.MultiTapeTM.ComputableInOWithOutput prepare enc middle
      (fun a => 2 ^ (((enc a).length + 1) ^ d)) S) :
    prepare ⁻¹' M ∈ EXPWithOracle A enc := by
  obtain ⟨f, hf, hM⟩ := hM
  obtain ⟨program, hprogram, hcompute⟩ := hf
  refine ⟨f ∘ prepare, ⟨fun a => program (prepare a), ?_, ?_⟩, ?_⟩
  · exact IsOraclePPTOn.preprocess_polyExp (prepare := prepare)
      (p := (Polynomial.X + 1) ^ d)
      (hprogram := IsOraclePolyTimeOn.isOraclePPTOn hprogram) (hprepare := by
        simpa only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one] using hprepare)
  · intro a
    exact hcompute (prepare a)
  · intro a
    change prepare a ∈ M ↔ f (prepare a) = true
    exact hM (prepare a)

/-- Node 2.4(a). `E ^ NP ⊆ EXP ^ NP`. -/
theorem ENP_subset_EXPNP (enc : α ↪ List Bool) : ENP enc ⊆ EXPNP enc := by
  intro L hL
  obtain ⟨A, hA, hL⟩ := mem_ENP.mp hL
  exact mem_EXPNP.mpr ⟨A, hA, EWithOracle_subset_EXPWithOracle A enc hL⟩

/-- Node 2.4(a). `EXP ⊆ EXP ^ NP`. -/
theorem EXP_subset_EXPNP (enc : α ↪ List Bool) : EXP enc ⊆ EXPNP enc := by
  intro L hL
  exact mem_EXPNP.mpr ⟨∅, P_subset_NP (enc := encBits) empty_mem_P,
    EXP_subset_EXPWithOracle ∅ enc hL⟩

/-- Node 2.4(a). `NEXP ⊆ EXP ^ NP`, by the standard padding argument. -/
theorem NEXP_subset_EXPNP (enc : α ↪ List Bool) : NEXP enc ⊆ EXPNP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NEXP_iff.mp hA
  let f : ℕ → ℕ := fun n => (n + 1) ^ (k + 1)
  have hk' : A ∈ NTIME enc (fun n => 2 ^ f n) := by
    apply (NTIME_mono (enc := enc) (t₁ := fun n => 2 ^ n ^ k)
      (t₂ := fun n => 2 ^ f n) (by
        intro n
        apply Nat.pow_le_pow_right (by norm_num)
        calc
          n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
          _ ≤ (n + 1) ^ (k + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    exact hk
  obtain ⟨B, hB, hAB⟩ := exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME
    (A := A) (t := fun n => 2 ^ f n) hk'
  obtain ⟨d, S, hpad⟩ := exists_computableInO_delimit_append_two_pow
    (enc := enc) (f := f) (by fun_prop) (by
      intro n
      dsimp [f]
      exact (Nat.le_succ n).trans
        (Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)))
  have hA_eq : A = (fun a => delimit (enc a) ++
      List.replicate (2 ^ f (enc a).length) true) ⁻¹' B := by
    ext a
    exact (hAB a _ (List.length_replicate.trans_ge le_rfl)).symm
  rw [hA_eq]
  refine mem_EXPNP.mpr ⟨B, hB, ?_⟩
  exact preimage_mem_EXPWithOracle (A := B) (enc := enc) (M := B)
    (prepare := fun a => delimit (enc a) ++
      List.replicate (2 ^ f (enc a).length) true) (d := d + (k + 1))
    (mem_PWithOracle_self B)
    (hpad.mono_time (2 ^ d) (fun a => by
      dsimp [f]
      let m := (enc a).length + 1
      have hexp : d * m ^ (k + 1) ≤ d + m ^ (d + (k + 1)) := by
        by_cases hm : m = 1
        · rw [hm]
          simp
        · have hm₂ : 2 ≤ m := by omega
          have hd : d ≤ m ^ d := by
            calc
              d ≤ 2 ^ d := (Nat.lt_two_pow_self : d < 2 ^ d).le
              _ ≤ m ^ d := Nat.pow_le_pow_left (by omega) d
          calc
            d * m ^ (k + 1) ≤ m ^ d * m ^ (k + 1) := Nat.mul_le_mul_right _ hd
            _ = m ^ (d + (k + 1)) := by rw [← pow_add]
            _ ≤ d + m ^ (d + (k + 1)) := Nat.le_add_left _ _
      calc
        2 ^ (d * m ^ (k + 1)) ≤ 2 ^ (d + m ^ (d + (k + 1))) :=
          Nat.pow_le_pow_right (by norm_num) hexp
        _ = 2 ^ d * 2 ^ (m ^ (d + (k + 1))) := by rw [pow_add]
        _ ≤ 2 ^ d * (2 ^ (m ^ (d + (k + 1))) + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

end Complexity

end Cslib
