/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- needs the bodies of `shadowParams`, `shadowRealExperiment`, and `shadowExperiment`.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowRun
public import KolmogorovFrontier.KeyAgreementHardness.ShadowPrograms
public import KolmogorovFrontier.KeyAgreementHardness.ShadowSampler
public import KolmogorovFrontier.KeyAgreementHardness.ShadowDistinguisher
-- needs the body of `shadowDistinguisher` and `glHybridLaw_shadowDistinguisher`.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowDistinguisher
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
-- needs the body of `firstHashPreimage`.
import all KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.KeyAgreementConverse.Replay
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
import CslibFrontier.Probability.PMF.Filter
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
# The good event of the real shadow experiment

The advantage of the distinguisher is bounded from below pointwise, in terms of the mass of the
yes-instances in the real experiment and of the instances that are not no-instances in the ideal
experiment. In the real experiment the *good event* (an accepted, incompressible shadow instance of
a transcript whose two keys agree) has noticeable mass.

## Main definitions

* `Cslib.Kolmogorov.ShadowGood`: the good event of the real experiment.

## Main results

* `Cslib.Kolmogorov.glAdvantage_shadowDistinguisher_ge_of_bounds`: the pointwise lower bound of the
  Goldreich–Levin advantage.
* `Cslib.Kolmogorov.shadowReal_good_prob_ge`: if the disagreement is eventually at most `1 / 80`,
  the real experiment eventually puts mass at least `1 / (8 RA RB)` on the good event.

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

/-! ### Advantage of the distinguisher -/

/-- Averaging pointwise verifier error bounds over real and ideal experiment outcomes gives a lower
bound on the distinguisher's advantage. -/
private theorem glAdvantage_lower_bound_of_event_masses
    {α : Type} (μ ν : PMF α) (accepted : α → Bool) (inst : α → Triple)
    (verifier : Triple → PMF Bool) {Yset Nset : Set Triple} {c d e : ℝ}
    (hreal : c ≤ (μ.toOuterMeasure
      {a | accepted a = true ∧ inst a ∈ Yset}).toReal)
    (hideal : (ν.toOuterMeasure
      {a | accepted a = true ∧ inst a ∉ Nset}).toReal ≤ d)
    (herrY : ∀ i ∈ Yset, (verifier i false).toReal ≤ e)
    (herrN : ∀ i ∈ Nset, (verifier i true).toReal ≤ e)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 1) :
    (1 - e) * c - d - e ≤
      (μ.bind (fun a => if accepted a then verifier (inst a) else PMF.pure false) true).toReal -
        (ν.bind
          (fun a => if accepted a then verifier (inst a) else PMF.pure false) true).toReal := by
  classical
  let kernel := fun a : α =>
    if accepted a then verifier (inst a) else PMF.pure false
  let good : Set α := {a | accepted a = true ∧ inst a ∈ Yset}
  let bad : Set α := {a | accepted a = true ∧ inst a ∉ Nset}
  change c ≤ (μ.toOuterMeasure good).toReal at hreal
  change (ν.toOuterMeasure bad).toReal ≤ d at hideal
  have hgoodStep : ∀ a ∈ μ.support, a ∈ good →
      1 - e ≤ ((kernel a).toOuterMeasure {true}).toReal := by
    intro a _ ha
    have hacc : accepted a = true := ha.1
    have hi : inst a ∈ Yset := ha.2
    have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false (verifier (inst a))
    have herr := herrY (inst a) hi
    have hv : 1 - e ≤ (verifier (inst a) true).toReal := by
      have hsum' : (verifier (inst a) true).toReal +
          (verifier (inst a) false).toReal = 1 := hsum
      linarith
    simpa [kernel, hacc] using hv
  have hrealMass := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    μ kernel good {true} (sub_nonneg.mpr he₁) hreal hgoodStep
  have hrealBound : (1 - e) * c ≤ (μ.bind kernel true).toReal := by
    simpa only [PMF.toOuterMeasure_apply_singleton, mul_comm] using hrealMass
  have hbadStep : ∀ a ∈ ν.support, a ∈ bad →
      ((kernel a).toOuterMeasure {true}).toReal ≤ 1 := by
    intro a _ ha
    have hacc : accepted a = true := ha.1
    simpa [kernel, hacc] using
      Cslib.Probability.PMF.toReal_apply_le_one (verifier (inst a)) true
  have hnotBadStep : ∀ a ∈ ν.support, a ∉ bad →
      ((kernel a).toOuterMeasure {true}).toReal ≤ e := by
    intro a _ ha
    by_cases hacc : accepted a = true
    · have hi : inst a ∈ Nset := by
        by_contra hnot
        exact ha ⟨hacc, hnot⟩
      simpa [kernel, hacc] using herrN (inst a) hi
    · have hacc' : accepted a = false := Bool.eq_false_of_not_eq_true hacc
      simpa [kernel, hacc'] using he₀
  have hidealMass := Cslib.Probability.PMF.toOuterMeasure_bind_toReal_le_mul_add_mul
    ν kernel bad {true} (show 0 ≤ (1 : ℝ) by norm_num) he₀ hbadStep hnotBadStep
  have hbadComplement : (ν.toOuterMeasure badᶜ).toReal ≤ 1 :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_one ν badᶜ
  have hidealBound : (ν.bind kernel true).toReal ≤ d + e := by
    have hprod := mul_le_mul_of_nonneg_right hbadComplement he₀
    calc
      (ν.bind kernel true).toReal ≤
          (ν.toOuterMeasure bad).toReal * 1 + (ν.toOuterMeasure badᶜ).toReal * e := by
        simpa only [PMF.toOuterMeasure_apply_singleton] using hidealMass
      _ ≤ d + e := by nlinarith [hideal, hprod]
  linarith

/-- Pointwise advantage: if the real experiment puts mass at least `1 / (8 RA RB)` on accepted
instances in `Yset`, the ideal experiment puts mass at most `1 / (128 RA RB)` on accepted
instances outside `Nset`, and the verifier errs with probability at most
`e ≤ 1 / (144 RA RB)` on `Yset` and `Nset`, then the distinguisher has Goldreich–Levin advantage
at least `1 / (10 RA RB)`. -/
theorem glAdvantage_shadowDistinguisher_ge_of_bounds {P : Cslib.Crypto.MachineProtocol}
    {m C_N n : ℕ} {p_amp : Polynomial ℕ} {V_amp : Triple × List Bool → Bool}
    {Yset Nset : Set Triple} {e : ℝ}
    (hreal : let sp := shadowParams P m C_N n
      1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m C_N n).toOuterMeasure
          {out | out.accepted ∧ out.inst ∈ Yset}).toReal)
    (hideal : let sp := shadowParams P m C_N n
      ((shadowIdealExperiment P m C_N n).toOuterMeasure
          {out | out.accepted ∧ out.inst ∉ Nset}).toReal ≤ 1 / (128 * (sp.RA : ℝ) * sp.RB))
    (herrY : ∀ i ∈ Yset, (((Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map
        fun r => V_amp (i, r)) false).toReal ≤ e)
    (herrN : ∀ i ∈ Nset, (((Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map
        fun r => V_amp (i, r)) true).toReal ≤ e)
    (he₀ : 0 ≤ e)
    (he : let sp := shadowParams P m C_N n
      e ≤ 1 / (144 * (sp.RA : ℝ) * sp.RB)) :
    let sp := shadowParams P m C_N n
    1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
      Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
        ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
        sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n) := by
  dsimp only at hreal hideal he ⊢
  let sp := shadowParams P m C_N n
  let R : ℝ := (sp.RA : ℝ) * sp.RB
  let μR := shadowRealExperiment P m C_N n
  let μI := shadowIdealExperiment P m C_N n
  let verifier := fun i : Triple =>
    (Cslib.BitString.uniformList (p_amp.eval (5 * n + 2))).map fun r => V_amp (i, r)
  have hden8 : 8 * R = 8 * (sp.RA : ℝ) * sp.RB := by
    dsimp [R]
    ring
  have hden128 : 128 * R = 128 * (sp.RA : ℝ) * sp.RB := by
    dsimp [R]
    ring
  have hden144 : 144 * R = 144 * (sp.RA : ℝ) * sp.RB := by
    dsimp [R]
    ring
  have hrealRaw : 1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
      (μR.toOuterMeasure {out | out.accepted ∧ out.inst ∈ Yset}).toReal := by
    simpa [sp, μR, shadowRealExperiment] using hreal
  have hidealRaw :
      (μI.toOuterMeasure {out | out.accepted ∧ out.inst ∉ Nset}).toReal ≤
        1 / (128 * (sp.RA : ℝ) * sp.RB) := by
    simpa [sp, μI, shadowIdealExperiment] using hideal
  have heRaw : e ≤ 1 / (144 * (sp.RA : ℝ) * sp.RB) := by
    simpa [sp] using he
  have hreal' : 1 / (8 * R) ≤
      (μR.toOuterMeasure {out | out.accepted ∧ out.inst ∈ Yset}).toReal := by
    rw [hden8]
    exact hrealRaw
  have hideal' :
      (μI.toOuterMeasure {out | out.accepted ∧ out.inst ∉ Nset}).toReal ≤ 1 / (128 * R) := by
    rw [hden128]
    exact hidealRaw
  have he' : e ≤ 1 / (144 * R) := by
    rw [hden144]
    exact heRaw
  have hRA : 2 ≤ sp.RA := by
    simpa only [sp, shadowParams] using
      Cslib.Probability.two_le_dyadicSize (P.coinsA (rescale m n))
  have hRB : 2 ≤ sp.RB := by
    simpa only [sp, shadowParams] using
      Cslib.Probability.two_le_dyadicSize (P.coinsB (rescale m n))
  have hR4N : 4 ≤ sp.RA * sp.RB := by
    calc
      4 = 2 * 2 := by norm_num
      _ ≤ sp.RA * sp.RB := Nat.mul_le_mul hRA hRB
  have hR4 : 4 ≤ R := by
    dsimp [R]
    exact_mod_cast hR4N
  have hRpos : 0 < R := by linarith
  have hc : 0 ≤ 1 / (8 * R) := by positivity
  have hd : 0 ≤ 1 / (128 * R) := by positivity
  have he0 : 0 ≤ e := he₀
  have he1 : e ≤ 1 := by
    calc
      e ≤ 1 / (144 * R) := he'
      _ ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        norm_num
        linarith
  have hagg : (1 - e) * (1 / (8 * R)) - 1 / (128 * R) - e ≤
      (μR.bind
          (fun out => if out.accepted then verifier out.inst else PMF.pure false) true).toReal -
        (μI.bind
          (fun out => if out.accepted then verifier out.inst else PMF.pure false) true).toReal := by
    apply glAdvantage_lower_bound_of_event_masses
      μR μI (fun out => out.accepted) (fun out => out.inst) verifier
      hreal' hideal'
      (by simpa [verifier] using herrY) (by simpa [verifier] using herrN)
      he0 he1
  have hsmall : e / (8 * R) ≤ 1 / (4608 * R) := by
    calc
      e / (8 * R) ≤ (1 / (144 * R)) / (8 * R) :=
        div_le_div_of_nonneg_right he' (by positivity)
      _ = 1 / (1152 * R ^ 2) := by ring
      _ ≤ 1 / (4608 * R) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [sq_nonneg (R - 4)]
  have hcoeff : (1 : ℝ) / 10 ≤ 15 / 128 - 1 / 4608 - 1 / 144 := by norm_num
  have hconst : 1 / (10 * R) ≤
      15 / (128 * R) - 1 / (4608 * R) - 1 / (144 * R) := by
    have h := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ 1 / R by positivity)
    convert h using 1 <;> field_simp
  have hnum : 1 / (10 * R) ≤ (1 - e) * (1 / (8 * R)) - 1 / (128 * R) - e := by
    have hrewrite : (1 - e) * (1 / (8 * R)) - 1 / (128 * R) - e =
        15 / (128 * R) - e / (8 * R) - e := by ring
    rw [hrewrite]
    linarith
  have hprob : 1 / (10 * R) ≤
      |(Cslib.Crypto.glHybridLaw (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute (shadowParams P m C_N n).κ).map
            fun o => (o.transcript, o.aliceKey))
          (shadowParams P m C_N n).keyL (shadowParams P m C_N n).ℓ
          (shadowDistCoins P m C_N p_amp n) (shadowParams P m C_N n).ℓ true).toReal -
        (Cslib.Crypto.glHybridLaw (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute (shadowParams P m C_N n).κ).map
            fun o => (o.transcript, o.aliceKey))
          (shadowParams P m C_N n).keyL (shadowParams P m C_N n).ℓ
          (shadowDistCoins P m C_N p_amp n) 0 true).toReal| := by
    have hrealCouple :
        Cslib.Crypto.glHybridLaw (shadowDistinguisher P m C_N p_amp V_amp n)
            ((P.toKeyExchange.execute (shadowParams P m C_N n).κ).map
              fun o => (o.transcript, o.aliceKey))
            (shadowParams P m C_N n).keyL (shadowParams P m C_N n).ℓ
            (shadowDistCoins P m C_N p_amp n) (shadowParams P m C_N n).ℓ =
          μR.bind (fun out => if out.accepted then verifier out.inst else PMF.pure false) := by
      simpa [μR, shadowRealExperiment] using
        (glHybridLaw_shadowDistinguisher P m C_N p_amp V_amp n true)
    have hidealCouple :
        Cslib.Crypto.glHybridLaw (shadowDistinguisher P m C_N p_amp V_amp n)
            ((P.toKeyExchange.execute (shadowParams P m C_N n).κ).map
              fun o => (o.transcript, o.aliceKey))
            (shadowParams P m C_N n).keyL (shadowParams P m C_N n).ℓ
            (shadowDistCoins P m C_N p_amp n) 0 =
          μI.bind (fun out => if out.accepted then verifier out.inst else PMF.pure false) := by
      simpa [μI, shadowIdealExperiment] using
        (glHybridLaw_shadowDistinguisher P m C_N p_amp V_amp n false)
    rw [hrealCouple, hidealCouple]
    simpa [μR, μI, verifier] using
      (hnum.trans hagg).trans (le_abs_self _)
  have hden10 : 10 * R = 10 * (sp.RA : ℝ) * sp.RB := by
    dsimp [R]
    ring
  unfold Cslib.Crypto.glAdvantage
  rw [← hden10]
  exact hprob

/-- The good event of the real experiment: the outcome is accepted, its transcript has plain
complexity at least `N₀ - 6`, and it is the shadow instance of a transcript `π`, coins in the
rectangle of `π` with equal keys, guessed lengths in range and words of the nominal lengths. -/
def ShadowGood (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (out : ShadowOutcome) : Prop :=
  let sp := shadowParams P m C_N n
  out.accepted = true ∧ ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain out.inst.1 ∧
  ∃ (π : List Bool) (a' : Fin sp.sA → Bool) (b' : Fin sp.sB → Bool) (α β : ℕ)
    (h g masksFlat : List Bool),
    a' ∈ P.aliceCoins sp.κ π ∧ b' ∈ P.bobCoins sp.κ π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
    h.length = sp.sA ^ 2 ∧ g.length = sp.sB ^ 2 ∧ masksFlat.length = sp.ℓ * sp.keyL ∧
    (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1 =
      (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2 ∧
    out.inst =
      (buildShadowTranscript sp h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a'))
          masksFlat g (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
        Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
            (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
          List.replicate (n - sp.ℓ) false,
        Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
            (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
          List.replicate (n - sp.ℓ) false)

/-- The accepted real-experiment outcomes with a witness of the exact form used by `ShadowGood`,
before its plain-complexity condition. The witness guesses are the logarithms of the two coin
rectangle sizes, its coins are the canonical `firstHashPreimage` choices, and those coins' keys
agree. -/
private def shadowReal_good_prob_ge_candidate (P : Cslib.Crypto.MachineProtocol)
    (m C_N n : ℕ) (out : ShadowOutcome) : Prop :=
  let sp := shadowParams P m C_N n
  out.accepted = true ∧
  ∃ (π : List Bool) (a' : Fin sp.sA → Bool) (b' : Fin sp.sB → Bool) (α β : ℕ)
    (h g masksFlat : List Bool),
    (a' ∈ P.aliceCoins sp.κ π ∧ b' ∈ P.bobCoins sp.κ π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
      h.length = sp.sA ^ 2 ∧ g.length = sp.sB ^ 2 ∧ masksFlat.length = sp.ℓ * sp.keyL ∧
      (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1 =
        (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2 ∧
      out.inst =
        (buildShadowTranscript sp h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a'))
            masksFlat g (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
          Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
            List.replicate (n - sp.ℓ) false,
          Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
            List.replicate (n - sp.ℓ) false)) ∧
    α = Nat.log 2 (P.aliceCoins sp.κ π).card ∧
    β = Nat.log 2 (P.bobCoins sp.κ π).card ∧
    Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) α h
      (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
    Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) β g
      (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'

/-- The conditional experiment law after fixing one honest protocol outcome. -/
private noncomputable def
    sgHW_fixedExecutionLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ)
    (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
    PMF ShadowOutcome := do
  let sp := shadowParams P m C_N n
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  let zt := Cslib.Crypto.glBits o.aliceKey
      (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ) false
  pure ⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
    (buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) o.transcript, zt, zt)⟩

/-- The accepted hash-preimage witness event whose transcript is fixed by the honest execution. -/
private def
    sgHW_fixedExecutionEvent
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ)
    (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) : Set ShadowOutcome :=
  {out | out.accepted = true ∧
    ∃ (a' : Fin (shadowParams P m C_N n).sA → Bool)
      (b' : Fin (shadowParams P m C_N n).sB → Bool) (α β : ℕ)
      (h g masksFlat z : List Bool),
      a' ∈ P.aliceCoins (shadowParams P m C_N n).κ o.transcript ∧
      b' ∈ P.bobCoins (shadowParams P m C_N n).κ o.transcript ∧
      α ≤ (shadowParams P m C_N n).sA ∧ β ≤ (shadowParams P m C_N n).sB ∧
      h.length = (shadowParams P m C_N n).sA ^ 2 ∧
      g.length = (shadowParams P m C_N n).sB ^ 2 ∧
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL ∧
      out.inst = (buildShadowTranscript (shadowParams P m C_N n) h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) o.transcript, z, z) ∧
      α = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ o.transcript).card ∧
      β = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ o.transcript).card ∧
      Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins (shadowParams P m C_N n).κ o.transcript)
        α h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
      Cslib.Kolmogorov.firstHashPreimage (P.bobCoins (shadowParams P m C_N n).κ o.transcript)
        β g (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'}

/-- A word of length `k` has point mass `2⁻ᵏ` under the uniform length-`k` word law. -/
private theorem uniformList_pointMass
    {k : ℕ} {word : List Bool} (hw : word.length = k) :
    ((Cslib.BitString.uniformList k).toOuterMeasure {word}).toReal =
      (2 : ℝ)⁻¹ ^ k := by
  classical
  let q₀ : Cslib.BitString k := Cslib.BitString.ofList k word
  have hq₀ : List.ofFn q₀ = word := Cslib.BitString.ofFn_ofList hw
  have hfilter :
      Finset.univ.filter (fun q : Cslib.BitString k => List.ofFn q = word) = {q₀} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply List.ofFn_injective
      rw [Cslib.BitString.ofFn_ofList hw]
      exact h
    · intro h
      subst q
      exact hq₀
  have hmass : Cslib.BitString.uniformList k word =
      (1 : ENNReal) / (2 : ENNReal) ^ k := by
    have h := Cslib.BitString.uniformList_map_apply id k word
    simp only [PMF.map_id, id_eq] at h
    rw [hfilter] at h
    simpa using h
  rw [PMF.toOuterMeasure_apply_singleton, hmass]
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]

private noncomputable def
    sgHW_fixedExecutionGuessLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ)
    (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
    (masksFlat : List Bool) : PMF ShadowOutcome := do
  let sp := shadowParams P m C_N n
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let α := Nat.log 2 (P.aliceCoins sp.κ o.transcript).card
  let β := Nat.log 2 (P.bobCoins sp.κ o.transcript).card
  let zt := Cslib.Crypto.glBits o.aliceKey
      (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ) false
  pure ⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
    (buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) o.transcript, zt, zt)⟩

private theorem firstHashPreimage_success_prob
    {s α : ℕ} (A : Finset (Fin s → Bool)) (hα : α ≤ s) (hcard : 2 ^ α ≤ A.card) :
    (1 / 2 : ℝ) ≤ ((((Cslib.BitString.uniformList (s ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList s).map fun w => (h, w)).toOuterMeasure
      {p : List Bool × List Bool |
        (Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α)).isSome = true})).toReal := by
  have hmain := Cslib.Kolmogorov.prob_isSome_firstHashPreimage_ge_half hα hcard
  have hlaw : (((Cslib.BitString.uniformList (s ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList s).map fun w => (h, w)).map
        (fun p : List Bool × List Bool =>
          (Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α)).isSome)) =
      (Cslib.BitString.uniformList (s * s)).bind fun h =>
        (Cslib.BitString.uniformList α).map fun w =>
          (Cslib.Kolmogorov.firstHashPreimage A α h w).isSome := by
    rw [PMF.map_bind, pow_two]
    congr 1
    funext h
    rw [PMF.map_comp, ← Cslib.BitString.uniformList_take hα, PMF.map_comp]
    rfl
  have h1 : ((((Cslib.BitString.uniformList (s ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList s).map fun w => (h, w)).toOuterMeasure
      {p : List Bool × List Bool |
        (Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α)).isSome = true})) =
      (((Cslib.BitString.uniformList (s ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList s).map fun w => (h, w)).map
        (fun p : List Bool × List Bool =>
          (Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α)).isSome)) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [h1, hlaw]
  exact hmain

private theorem pair_lengths_of_mem_support
    {k l : ℕ} {p : List Bool × List Bool}
    (hp : p ∈ ((Cslib.BitString.uniformList k).bind fun h =>
      (Cslib.BitString.uniformList l).map fun w => (h, w)).support) :
    p.1.length = k ∧ p.2.length = l := by
  rw [PMF.mem_support_bind_iff] at hp
  rcases hp with ⟨h, hh, hp⟩
  rw [PMF.mem_support_map_iff] at hp
  rcases hp with ⟨w, hw, rfl⟩
  exact ⟨Cslib.BitString.length_of_mem_support_uniformList hh,
    Cslib.BitString.length_of_mem_support_uniformList hw⟩

private theorem fixedExecution_log_bounds
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ}
    (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
    (ho : o ∈ (P.toKeyExchange.execute (shadowParams P m C_N n).κ).support) :
    Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ o.transcript).card ≤
        (shadowParams P m C_N n).sA ∧
      Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ o.transcript).card ≤
        (shadowParams P m C_N n).sB ∧
      2 ^ Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ o.transcript).card ≤
        (P.aliceCoins (shadowParams P m C_N n).κ o.transcript).card ∧
      2 ^ Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ o.transcript).card ≤
        (P.bobCoins (shadowParams P m C_N n).κ o.transcript).card := by
  classical
  let sp := shadowParams P m C_N n
  have ho' := ho
  change o ∈ (PMF.bind (Cslib.BitString.uniformList sp.sA) fun rA =>
      PMF.bind (Cslib.BitString.uniformList sp.sB) fun rB =>
        PMF.pure ⟨(P.outcome sp.κ rA rB).1, (P.outcome sp.κ rA rB).2.1,
          (P.outcome sp.κ rA rB).2.2⟩).support at ho'
  rw [PMF.mem_support_bind_iff] at ho'
  rcases ho' with ⟨rA, hrA, ho'⟩
  rw [PMF.mem_support_bind_iff] at ho'
  rcases ho' with ⟨rB, hrB, ho'⟩
  rw [PMF.mem_support_pure_iff] at ho'
  have hrAlen : rA.length = sp.sA :=
    Cslib.BitString.length_of_mem_support_uniformList hrA
  have hrBlen : rB.length = sp.sB :=
    Cslib.BitString.length_of_mem_support_uniformList hrB
  have htrans : (P.outcome sp.κ rA rB).1 = o.transcript := by
    have h := congrArg Cslib.Crypto.KeyExchange.Outcome.transcript ho'
    exact h.symm
  let a := Cslib.BitString.ofList sp.sA rA
  let b := Cslib.BitString.ofList sp.sB rB
  have haList : List.ofFn a = rA := Cslib.BitString.ofFn_ofList hrAlen
  have hbList : List.ofFn b = rB := Cslib.BitString.ofFn_ofList hrBlen
  have htrans' : (P.outcome sp.κ (List.ofFn a) (List.ofFn b)).1 = o.transcript := by
    simpa [haList, hbList] using htrans
  have hrect := (P.outcome_mem_rect_iff sp.κ o.transcript a b).1.mp htrans'
  have hA : (P.aliceCoins sp.κ o.transcript).Nonempty := ⟨a, hrect.1⟩
  have hB : (P.bobCoins sp.κ o.transcript).Nonempty := ⟨b, hrect.2⟩
  have hcardA : (P.aliceCoins sp.κ o.transcript).card ≤ 2 ^ sp.sA := by
    calc
      _ ≤ Fintype.card (Fin sp.sA → Bool) := Finset.card_le_univ _
      _ = 2 ^ sp.sA := by simp
  have hcardB : (P.bobCoins sp.κ o.transcript).card ≤ 2 ^ sp.sB := by
    calc
      _ ≤ Fintype.card (Fin sp.sB → Bool) := Finset.card_le_univ _
      _ = 2 ^ sp.sB := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      Nat.log 2 (P.aliceCoins sp.κ o.transcript).card ≤ Nat.log 2 (2 ^ sp.sA) :=
        Nat.log_mono_right hcardA
      _ = sp.sA := Nat.log_pow (by decide) _
  · calc
      Nat.log 2 (P.bobCoins sp.κ o.transcript).card ≤ Nat.log 2 (2 ^ sp.sB) :=
        Nat.log_mono_right hcardB
      _ = sp.sB := Nat.log_pow (by decide) _
  · exact Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hA)
  · exact Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hB)

/-- For a fixed supported execution and correctly sized mask block, the two independent
hash-preimage searches succeed together with probability at least a quarter when the length guesses
are logarithms of the respective coin-set sizes. -/
private theorem fixedExecution_guess_search_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ}
    (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
    (ho : o ∈ (P.toKeyExchange.execute (shadowParams P m C_N n).κ).support)
    (masksFlat : List Bool)
    (hmf : masksFlat.length = (shadowParams P m C_N n).ℓ *
      (shadowParams P m C_N n).keyL) :
    1 / 4 ≤
      ((sgHW_fixedExecutionGuessLaw
        P m C_N n o masksFlat).toOuterMeasure
        (sgHW_fixedExecutionEvent
          P m C_N n o)).toReal := by
  classical
  obtain ⟨hαle, hβle, hαcard, hβcard⟩ :=
    fixedExecution_log_bounds
      o ho
  let sp := shadowParams P m C_N n
  let α := Nat.log 2 (P.aliceCoins sp.κ o.transcript).card
  let β := Nat.log 2 (P.bobCoins sp.κ o.transcript).card
  let zt := Cslib.Crypto.glBits o.aliceKey
      (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ) false
  let QA : PMF (List Bool × List Bool) := (Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
    (Cslib.BitString.uniformList sp.sA).map fun w => (h, w)
  let QB : PMF (List Bool × List Bool) := (Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
    (Cslib.BitString.uniformList sp.sB).map fun v => (g, v)
  let preA : Set (List Bool × List Bool) :=
    {p | (Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ o.transcript) α p.1
      (p.2.take α)).isSome = true}
  let preB : Set (List Bool × List Bool) :=
    {p | (Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ o.transcript) β p.1
      (p.2.take β)).isSome = true}
  let ev := sgHW_fixedExecutionEvent
    P m C_N n o
  let outOf (p q : List Bool × List Bool) : ShadowOutcome :=
    ⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
      (buildShadowTranscript sp p.1 (p.2.take α) masksFlat q.1 (q.2.take β) o.transcript,
        zt, zt)⟩
  have hlaw :
      sgHW_fixedExecutionGuessLaw
        P m C_N n o masksFlat = QA.bind fun p => QB.bind fun q => PMF.pure (outOf p q) := by
    simp only [sgHW_fixedExecutionGuessLaw,
      QA, QB, outOf, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rfl
  have hA := firstHashPreimage_success_prob
    (P.aliceCoins sp.κ o.transcript) hαle hαcard
  have hB := firstHashPreimage_success_prob
    (P.bobCoins sp.κ o.transcript) hβle hβcard
  have hmem (p q : List Bool × List Bool) (hp : p ∈ QA.support) (hq : q ∈ QB.support)
      (hpa : p ∈ preA) (hqb : q ∈ preB) : outOf p q ∈ ev := by
    obtain ⟨hp1, hp2⟩ :=
      pair_lengths_of_mem_support hp
    obtain ⟨hq1, hq2⟩ :=
      pair_lengths_of_mem_support hq
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp hpa
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hqb
    have hfa : Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ o.transcript) α p.1
        (p.2.take α) = some a' := ha'
    have hfb : Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ o.transcript) β q.1
        (q.2.take β) = some b' := hb'
    unfold Cslib.Kolmogorov.firstHashPreimage at hfa hfb
    have hma := List.mem_of_find?_eq_some hfa
    have hmb := List.mem_of_find?_eq_some hfb
    have hea := List.find?_some hfa
    have heb := List.find?_some hfb
    have heqA : Cslib.BitString.LinearHash.wordHash α p.1 (List.ofFn a') = p.2.take α :=
      beq_iff_eq.mp hea
    have heqB : Cslib.BitString.LinearHash.wordHash β q.1 (List.ofFn b') = q.2.take β :=
      beq_iff_eq.mp heb
    simp only [ev,
      sgHW_fixedExecutionEvent,
      Set.mem_ofPred_eq]
    refine ⟨decide_eq_true ⟨hαle, hβle⟩, a', b', α, β, p.1, q.1, masksFlat, zt,
      Finset.mem_toList.mp hma, Finset.mem_toList.mp hmb, hαle, hβle, hp1, hq1, hmf, ?_,
      rfl, rfl, ?_, ?_⟩
    · change (buildShadowTranscript sp p.1 (p.2.take α) masksFlat q.1 (q.2.take β) o.transcript,
        zt, zt) = (buildShadowTranscript sp p.1
          (Cslib.BitString.LinearHash.wordHash α p.1 (List.ofFn a')) masksFlat q.1
          (Cslib.BitString.LinearHash.wordHash β q.1 (List.ofFn b')) o.transcript, zt, zt)
      rw [heqA, heqB]
    · change Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ o.transcript) α p.1
        (Cslib.BitString.LinearHash.wordHash α p.1 (List.ofFn a')) = some a'
      rw [heqA]
      exact hfa
    · change Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ o.transcript) β q.1
        (Cslib.BitString.LinearHash.wordHash β q.1 (List.ofFn b')) = some b'
      rw [heqB]
      exact hfb
  have hpure (p q : List Bool × List Bool) (hp : p ∈ QA.support) (hq : q ∈ QB.support)
      (hpa : p ∈ preA) (hqb : q ∈ preB) :
      (1 : ℝ) ≤ ((PMF.pure (outOf p q)).toOuterMeasure ev).toReal := by
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (hmem p q hp hq hpa hqb)]
    simp
  have hinner (p : List Bool × List Bool) (hp : p ∈ QA.support) (hpa : p ∈ preA) :
      (1 / 2 : ℝ) * 1 ≤
        ((QB.bind fun q => PMF.pure (outOf p q)).toOuterMeasure ev).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul QB (fun q => PMF.pure (outOf p q)) preB ev
      (by norm_num) hB (fun q hq hqb => hpure p q hp hq hpa hqb)
  have hfin := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul QA
    (fun p => QB.bind fun q => PMF.pure (outOf p q)) preA ev (by norm_num) hA hinner
  rw [hlaw]
  linarith

/-- For a fixed supported honest execution, the independent length guesses and hash-preimage
searches give the conditional mass bound, with witnesses tied to that execution's transcript. -/
private theorem fixedExecution_event_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ}
    (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
    (ho : o ∈ (P.toKeyExchange.execute (shadowParams P m C_N n).κ).support) :
    1 / (4 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) ≤
      ((sgHW_fixedExecutionLaw
        P m C_N n o).toOuterMeasure
        (sgHW_fixedExecutionEvent
          P m C_N n o)).toReal := by
  classical
  let sp := shadowParams P m C_N n
  let μMask := Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let μA := Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let μB := Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let α := Nat.log 2 (P.aliceCoins sp.κ o.transcript).card
  let β := Nat.log 2 (P.bobCoins sp.κ o.transcript).card
  let αBits := Cslib.BitString.binaryWord (Nat.log 2 sp.sA + 1) α
  let βBits := Cslib.BitString.binaryWord (Nat.log 2 sp.sB + 1) β
  have ho' := ho
  change o ∈ (PMF.bind (Cslib.BitString.uniformList sp.sA) fun rA =>
      PMF.bind (Cslib.BitString.uniformList sp.sB) fun rB =>
        PMF.pure ⟨(P.outcome sp.κ rA rB).1, (P.outcome sp.κ rA rB).2.1,
          (P.outcome sp.κ rA rB).2.2⟩).support at ho'
  rw [PMF.mem_support_bind_iff] at ho'
  rcases ho' with ⟨rA, hrA, ho'⟩
  rw [PMF.mem_support_bind_iff] at ho'
  rcases ho' with ⟨rB, hrB, ho'⟩
  rw [PMF.mem_support_pure_iff] at ho'
  have hrAlen : rA.length = sp.sA :=
    Cslib.BitString.length_of_mem_support_uniformList hrA
  have hrBlen : rB.length = sp.sB :=
    Cslib.BitString.length_of_mem_support_uniformList hrB
  have htrans : (P.outcome sp.κ rA rB).1 = o.transcript := by
    have h := congrArg Cslib.Crypto.KeyExchange.Outcome.transcript ho'
    exact h.symm
  let a := Cslib.BitString.ofList sp.sA rA
  let b := Cslib.BitString.ofList sp.sB rB
  have haList : List.ofFn a = rA := Cslib.BitString.ofFn_ofList hrAlen
  have hbList : List.ofFn b = rB := Cslib.BitString.ofFn_ofList hrBlen
  have htrans' : (P.outcome sp.κ (List.ofFn a) (List.ofFn b)).1 = o.transcript := by
    simpa [haList, hbList] using htrans
  have hrect := (P.outcome_mem_rect_iff sp.κ o.transcript a b).1.mp htrans'
  have hA : (P.aliceCoins sp.κ o.transcript).Nonempty := ⟨a, hrect.1⟩
  have hB : (P.bobCoins sp.κ o.transcript).Nonempty := ⟨b, hrect.2⟩
  have hcardA : (P.aliceCoins sp.κ o.transcript).card ≤ 2 ^ sp.sA := by
    calc
      _ ≤ Fintype.card (Fin sp.sA → Bool) := Finset.card_le_univ _
      _ = 2 ^ sp.sA := by simp
  have hcardB : (P.bobCoins sp.κ o.transcript).card ≤ 2 ^ sp.sB := by
    calc
      _ ≤ Fintype.card (Fin sp.sB → Bool) := Finset.card_le_univ _
      _ = 2 ^ sp.sB := by simp
  have hαle : α ≤ sp.sA := by
    dsimp [α]
    calc
      Nat.log 2 (P.aliceCoins sp.κ o.transcript).card ≤ Nat.log 2 (2 ^ sp.sA) :=
        Nat.log_mono_right hcardA
      _ = sp.sA := Nat.log_pow (by decide) _
  have hβle : β ≤ sp.sB := by
    dsimp [β]
    calc
      Nat.log 2 (P.bobCoins sp.κ o.transcript).card ≤ Nat.log 2 (2 ^ sp.sB) :=
        Nat.log_mono_right hcardB
      _ = sp.sB := Nat.log_pow (by decide) _
  have hαcard : 2 ^ α ≤ (P.aliceCoins sp.κ o.transcript).card := by
    dsimp [α]
    exact Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hA)
  have hβcard : 2 ^ β ≤ (P.bobCoins sp.κ o.transcript).card := by
    dsimp [β]
    exact Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hB)
  have hαbitsLen : αBits.length = Nat.log 2 sp.sA + 1 := by
    apply Cslib.BitString.length_binaryWord
    exact lt_of_le_of_lt hαle (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hβbitsLen : βBits.length = Nat.log 2 sp.sB + 1 := by
    apply Cslib.BitString.length_binaryWord
    exact lt_of_le_of_lt hβle (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hαdecode : Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits = α := by
    rw [Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_binaryWord,
      Nat.min_eq_right (by omega)]
  have hβdecode : Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits = β := by
    rw [Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_binaryWord,
      Nat.min_eq_right (by omega)]
  have hguessA : 1 / (sp.RA : ℝ) ≤ (μA.toOuterMeasure {αBits}).toReal := by
    have hpoint := uniformList_pointMass
      (word := αBits) hαbitsLen
    rw [hpoint]
    simp [sp, shadowParams, Cslib.Probability.dyadicSize]
  have hguessB : 1 / (sp.RB : ℝ) ≤ (μB.toOuterMeasure {βBits}).toReal := by
    have hpoint := uniformList_pointMass
      (word := βBits) hβbitsLen
    rw [hpoint]
    simp [sp, shadowParams, Cslib.Probability.dyadicSize]
  let rest (masksFlat αBits' βBits' : List Bool) : PMF ShadowOutcome := do
    let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
    let wRaw ← Cslib.BitString.uniformList sp.sA
    let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
    let vRaw ← Cslib.BitString.uniformList sp.sB
    let α' := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits'
    let β' := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits'
    let zt := Cslib.Crypto.glBits o.aliceKey
        (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ) false
    pure ⟨decide (α' ≤ sp.sA ∧ β' ≤ sp.sB),
      (buildShadowTranscript sp h (wRaw.take α') masksFlat g (vRaw.take β') o.transcript, zt, zt)⟩
  have hK : sgHW_fixedExecutionLaw
      P m C_N n o = μMask.bind fun masksFlat => μA.bind fun αBits' =>
        μB.bind fun βBits' => rest masksFlat αBits' βBits' := by
    dsimp [sgHW_fixedExecutionLaw,
      μMask, μA, μB, rest, sp]
  have hrest (masksFlat : List Bool) (hmasks : masksFlat ∈ μMask.support) :
      1 / (4 * (sp.RA : ℝ) * sp.RB) ≤
        ((μA.bind fun αBits' => μB.bind fun βBits' =>
          rest masksFlat αBits' βBits').toOuterMeasure
          (sgHW_fixedExecutionEvent
            P m C_N n o)).toReal := by
    have hbeta : (1 / (sp.RB : ℝ)) * (1 / 4) ≤
        ((μB.bind fun βBits' => rest masksFlat αBits βBits').toOuterMeasure
          (sgHW_fixedExecutionEvent
            P m C_N n o)).toReal := by
      apply Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul μB
        (fun βBits' => rest masksFlat αBits βBits') {βBits}
        (sgHW_fixedExecutionEvent
          P m C_N n o) (by positivity)
      · exact hguessB
      · intro βBits' hβBits' hβmem
        have hβeq : βBits' = βBits := by simpa using hβmem
        subst βBits'
        have hrestEq : rest masksFlat αBits βBits =
            sgHW_fixedExecutionGuessLaw
              P m C_N n o masksFlat := by
          dsimp only [rest]
          rw [hαdecode, hβdecode]
          rfl
        rw [hrestEq]
        exact fixedExecution_guess_search_mass
          o ho masksFlat (Cslib.BitString.length_of_mem_support_uniformList hmasks)
    have halpha : (1 / (sp.RA : ℝ)) * (1 / (4 * (sp.RB : ℝ))) ≤
        ((μA.bind fun αBits' => μB.bind fun βBits' =>
          rest masksFlat αBits' βBits').toOuterMeasure
          (sgHW_fixedExecutionEvent
            P m C_N n o)).toReal := by
      apply Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul μA
        (fun αBits' => μB.bind fun βBits' => rest masksFlat αBits' βBits') {αBits}
        (sgHW_fixedExecutionEvent
          P m C_N n o) (by positivity)
      · exact hguessA
      · intro αBits' hαBits' hαmem
        have hαeq : αBits' = αBits := by simpa using hαmem
        subst αBits'
        simpa [mul_assoc] using hbeta
    have hmul : (1 / (sp.RA : ℝ)) * (1 / (4 * (sp.RB : ℝ))) =
        1 / (4 * (sp.RA : ℝ) * sp.RB) := by ring
    rw [← hmul]
    exact halpha
  have hmask : 1 * (1 / (4 * (sp.RA : ℝ) * sp.RB)) ≤
      ((μMask.bind fun masksFlat => μA.bind fun αBits' =>
        μB.bind fun βBits' => rest masksFlat αBits' βBits').toOuterMeasure
        (sgHW_fixedExecutionEvent
          P m C_N n o)).toReal := by
    apply Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul μMask
      (fun masksFlat => μA.bind fun αBits' => μB.bind fun βBits' =>
        rest masksFlat αBits' βBits') Set.univ
      (sgHW_fixedExecutionEvent
        P m C_N n o) (by positivity)
    · have hμuniv : μMask.toOuterMeasure Set.univ = 1 :=
        (μMask.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
      rw [hμuniv]
      norm_num
    · intro masksFlat hmasks hmem
      exact hrest masksFlat hmasks
  rw [← hK] at hmask
  have hfinal : 1 / (4 * (sp.RA : ℝ) * sp.RB) ≤
      ((sgHW_fixedExecutionLaw
        P m C_N n o).toOuterMeasure
        (sgHW_fixedExecutionEvent
          P m C_N n o)).toReal := by
    nlinarith [hmask]
  simpa [sp] using hfinal

/-- The correct logarithmic guesses occur with mass `1 / (RA * RB)`, and both independent
hash-preimage searches succeed with probability at least one half. -/
private theorem sgHW
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} :
    1 / (4 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) ≤
      ((shadowRealExperiment P m C_N n).toOuterMeasure
        {out | out.accepted = true ∧
          ∃ (π : List Bool) (a' : Fin (shadowParams P m C_N n).sA → Bool)
            (b' : Fin (shadowParams P m C_N n).sB → Bool) (α β : ℕ)
            (h g masksFlat z : List Bool),
            a' ∈ P.aliceCoins (shadowParams P m C_N n).κ π ∧
            b' ∈ P.bobCoins (shadowParams P m C_N n).κ π ∧
            α ≤ (shadowParams P m C_N n).sA ∧ β ≤ (shadowParams P m C_N n).sB ∧
            h.length = (shadowParams P m C_N n).sA ^ 2 ∧
            g.length = (shadowParams P m C_N n).sB ^ 2 ∧
            masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL ∧
            out.inst =
              (buildShadowTranscript (shadowParams P m C_N n) h
                (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
                (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π, z, z) ∧
            α = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card ∧
            β = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card ∧
            Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins (shadowParams P m C_N n).κ π) α h
              (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
            Cslib.Kolmogorov.firstHashPreimage (P.bobCoins (shadowParams P m C_N n).κ π) β g
              (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'}).toReal := by
  classical
  let sp := shadowParams P m C_N n
  let μ := P.toKeyExchange.execute sp.κ
  let K := sgHW_fixedExecutionLaw
    P m C_N n
  let E : Set ShadowOutcome := {out | out.accepted = true ∧
    ∃ (π : List Bool) (a' : Fin sp.sA → Bool) (b' : Fin sp.sB → Bool) (α β : ℕ)
      (h g masksFlat z : List Bool),
      a' ∈ P.aliceCoins sp.κ π ∧ b' ∈ P.bobCoins sp.κ π ∧
      α ≤ sp.sA ∧ β ≤ sp.sB ∧ h.length = sp.sA ^ 2 ∧ g.length = sp.sB ^ 2 ∧
      masksFlat.length = sp.ℓ * sp.keyL ∧
      out.inst = (buildShadowTranscript sp h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π, z, z) ∧
      α = Nat.log 2 (P.aliceCoins sp.κ π).card ∧
      β = Nat.log 2 (P.bobCoins sp.κ π).card ∧
      Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) α h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
      Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) β g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'}
  have hdecomp : shadowRealExperiment P m C_N n = μ.bind K := by
    change (P.toKeyExchange.execute sp.κ).bind (fun o => _) =
      (P.toKeyExchange.execute sp.κ).bind K
    apply congrArg (PMF.bind μ)
    funext o
    simp [K,
      sgHW_fixedExecutionLaw,
      PMF.bind_const]
  have hsubset (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      sgHW_fixedExecutionEvent
          P m C_N n o ⊆ E := by
    intro out hout
    rcases hout with ⟨hacc, a', b', α, β, h, g, masksFlat, z,
      ha, hb, hα, hβ, hh, hg, hmf, houtInst, hαlog, hβlog, hfirstA, hfirstB⟩
    refine ⟨hacc, o.transcript, a', b', α, β, h, g, masksFlat, z, ?_⟩
    exact ⟨ha, hb, hα, hβ, hh, hg, hmf, houtInst, hαlog, hβlog, hfirstA, hfirstB⟩
  have hbound :
      1 * (1 / (4 * (sp.RA : ℝ) * sp.RB)) ≤ ((μ.bind K).toOuterMeasure E).toReal := by
    apply Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul μ K Set.univ E (by positivity)
      (by
        have hμuniv : μ.toOuterMeasure Set.univ = 1 :=
          (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
        rw [hμuniv]
        norm_num)
    intro o ho _
    have hfixed :=
      fixedExecution_event_mass
        o ho
    have hfixed' :
        1 / (4 * (sp.RA : ℝ) * sp.RB) ≤
          ((K o).toOuterMeasure
            (sgHW_fixedExecutionEvent
              P m C_N n o)).toReal := by
      simpa [K, sp] using hfixed
    have hmono : (K o).toOuterMeasure
        (sgHW_fixedExecutionEvent
          P m C_N n o) ≤ (K o).toOuterMeasure E :=
      (K o).toOuterMeasure.mono (hsubset o)
    exact hfixed'.trans
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top (K o) E) hmono)
  rw [hdecomp]
  simpa [E, sp] using hbound

private def sgML_supportedTranscripts
    (P : Cslib.Crypto.MachineProtocol) (κ : ℕ) : Finset (List Bool) :=
  Finset.univ.image fun ab : (Fin (P.coinsA κ) → Bool) × (Fin (P.coinsB κ) → Bool) =>
    (P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)).1

/-- The accepted hash-preimage witness event with its inner protocol transcript fixed. -/
private def sgML_witnessAtTranscript
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (π : List Bool) :
    Set ShadowOutcome :=
  {out | out.accepted = true ∧
    ∃ (a' : Fin (shadowParams P m C_N n).sA → Bool)
      (b' : Fin (shadowParams P m C_N n).sB → Bool) (α β : ℕ)
      (h g masksFlat z : List Bool),
      a' ∈ P.aliceCoins (shadowParams P m C_N n).κ π ∧
      b' ∈ P.bobCoins (shadowParams P m C_N n).κ π ∧
      α ≤ (shadowParams P m C_N n).sA ∧ β ≤ (shadowParams P m C_N n).sB ∧
      h.length = (shadowParams P m C_N n).sA ^ 2 ∧
      g.length = (shadowParams P m C_N n).sB ^ 2 ∧
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL ∧
      out.inst =
        (buildShadowTranscript (shadowParams P m C_N n) h
          (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
          (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π, z, z) ∧
      α = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card ∧
      β = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card ∧
      Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins (shadowParams P m C_N n).κ π) α h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
      Cslib.Kolmogorov.firstHashPreimage (P.bobCoins (shadowParams P m C_N n).κ π) β g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'}

/-- The transcript-sliced part of the bad hash-preimage event. -/
private def sgML_badAtTranscript
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (π : List Bool) :
    Set ShadowOutcome :=
  {out | out ∈
      sgML_witnessAtTranscript
        P m C_N n π ∧
    ¬ shadowReal_good_prob_ge_candidate P m C_N n out}

/-- On the support, the inner transcript in a hash-preimage witness is the transcript of the sampled
protocol execution. -/
private theorem witness_transcript_mem_supported
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} {out : ShadowOutcome}
    (hout : out ∈ (shadowRealExperiment P m C_N n).support) {π : List Bool}
    (hw : out ∈
      sgML_witnessAtTranscript
        P m C_N n π) :
    π ∈ sgML_supportedTranscripts
      P (shadowParams P m C_N n).κ := by
  classical
  let sp := shadowParams P m C_N n
  change out ∈ (PMF.bind (P.toKeyExchange.execute sp.κ) (fun o => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨o, ho, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.ℓ * sp.keyL))
    (fun masksFlat => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨masksFlat, hmf, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.ℓ)
    (fun u => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨u, hu, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1))
    (fun αBits => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨αBits, hαBits, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1))
    (fun βBits => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨βBits, hβBits, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.sA ^ 2))
    (fun h => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨h, hh, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.sA)
    (fun wRaw => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨wRaw, hwRaw, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.sB ^ 2))
    (fun g => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨g, hg, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.sB)
    (fun vRaw => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨vRaw, hvRaw, hout⟩
  change out ∈ (PMF.pure _).support at hout
  rw [PMF.mem_support_pure_iff] at hout
  cases hout
  rcases hw with ⟨hacc, a', b', αw, βw, hw, gw, mfW, zW, haW, hbW,
    hαW, hβW, hhW, hgW, hmfW, hinst, hαeq, hβeq, hfirstA, hfirstB⟩
  let αs := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let βs := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  have hacc' : αs ≤ sp.sA ∧ βs ≤ sp.sB := by
    change decide (αs ≤ sp.sA ∧ βs ≤ sp.sB) = true at hacc
    exact of_decide_eq_true hacc
  have hhLen := Cslib.BitString.length_of_mem_support_uniformList hh
  have hmfLen := Cslib.BitString.length_of_mem_support_uniformList hmf
  have hgLen := Cslib.BitString.length_of_mem_support_uniformList hg
  have hwRawLen := Cslib.BitString.length_of_mem_support_uniformList hwRaw
  have hvRawLen := Cslib.BitString.length_of_mem_support_uniformList hvRaw
  have hblockAw : (wRaw.take αs).length ≤ sp.sA :=
    (List.length_take_le _ _).trans hacc'.1
  have hblockBv : (vRaw.take βs).length ≤ sp.sB :=
    (List.length_take_le _ _).trans hacc'.2
  have hlenA : sp.lenA = sp.sA ^ 2 + (sp.sA + 1) + sp.ℓ * sp.keyL := by
    simp [sp, shadowParams, pow_two]
  have hlenB : sp.lenB = sp.sB ^ 2 + (sp.sB + 1) := by
    simp [sp, shadowParams, pow_two]
  have hM : sp.lenA ≤ sp.M ∧ sp.lenB ≤ sp.M :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  have hinstFirst := congrArg Prod.fst hinst
  change buildShadowTranscript sp h (wRaw.take αs) masksFlat g (vRaw.take βs) o.transcript =
    buildShadowTranscript sp hw (Cslib.BitString.LinearHash.wordHash αw hw (List.ofFn a'))
      mfW gw (Cslib.BitString.LinearHash.wordHash βw gw (List.ofFn b')) π at hinstFirst
  have hinj := buildShadowTranscript_injective sp hhLen hblockAw hmfLen hgLen hblockBv
    hhW (by rw [Cslib.BitString.LinearHash.length_wordHash]; exact hαW) hmfW hgW
    (by rw [Cslib.BitString.LinearHash.length_wordHash]; exact hβW)
    hlenA hlenB hM hinstFirst
  rcases hinj with ⟨_, _, _, _, _, hπSample⟩
  change o ∈ (PMF.bind (Cslib.BitString.uniformList (P.coinsA sp.κ))
    (fun rA => _)).support at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨rA, hra, ho⟩
  change o ∈ (PMF.bind (Cslib.BitString.uniformList (P.coinsB sp.κ))
    (fun rB => _)).support at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨rB, hrb, ho⟩
  change o ∈ (PMF.pure _).support at ho
  rw [PMF.mem_support_pure_iff] at ho
  have hraLen := Cslib.BitString.length_of_mem_support_uniformList hra
  have hrbLen := Cslib.BitString.length_of_mem_support_uniformList hrb
  cases ho
  obtain ⟨a, rfl⟩ :=
    samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists hraLen
  obtain ⟨b, rfl⟩ :=
    samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists hrbLen
  have hπActual : (P.outcome sp.κ (List.ofFn a) (List.ofFn b)).1 = π := by
    simpa using hπSample
  apply Finset.mem_image.mpr
  refine ⟨(a, b), Finset.mem_univ _, ?_⟩
  simpa [sgML_supportedTranscripts] using
    hπActual

private structure sgTS_Trace
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) where
  o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)
  masksFlat : List Bool
  u : List Bool
  αBits : List Bool
  βBits : List Bool
  h : List Bool
  wRaw : List Bool
  g : List Bool
  vRaw : List Bool

private noncomputable def
    sgTS_traceLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) :
    PMF (sgTS_Trace
      P m C_N n) := do
  let sp := shadowParams P m C_N n
  let o ← P.toKeyExchange.execute sp.κ
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let u ← Cslib.BitString.uniformList sp.ℓ
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  pure ⟨o, masksFlat, u, αBits, βBits, h, wRaw, g, vRaw⟩

private noncomputable def
    sgTS_traceOutput
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ)
    (t : sgTS_Trace
      P m C_N n) : ShadowOutcome := by
  let sp := shadowParams P m C_N n
  let o := t.o
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) t.αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) t.βBits
  let z := Cslib.Crypto.glBits o.aliceKey (Cslib.BitString.listRows sp.ℓ sp.keyL t.masksFlat) ++
    List.replicate (n - sp.ℓ) false
  exact ⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
    (buildShadowTranscript sp t.h (t.wRaw.take α) t.masksFlat t.g (t.vRaw.take β) o.transcript,
      z, z)⟩

private theorem sgTS_traceLaw_map_traceOutput
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) :
    (sgTS_traceLaw
      P m C_N n).map
      (sgTS_traceOutput
        P m C_N n) = shadowRealExperiment P m C_N n := by
  classical
  simp [sgTS_traceLaw,
    sgTS_traceOutput,
    shadowRealExperiment, shadowExperiment, PMF.map_bind, PMF.bind_const]

private def
    sgTS_traceModeBad
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (π mode : List Bool)
    (t : sgTS_Trace
      P m C_N n) : Prop :=
  let sp := shadowParams P m C_N n
  let κ := sp.κ
  let A := P.aliceCoins κ π
  let B := P.bobCoins κ π
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) t.αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) t.βBits
  t.o.transcript = π ∧
    α ≤ sp.sA ∧ β ≤ sp.sB ∧
    α = Nat.log 2 A.card ∧ β = Nat.log 2 B.card ∧
    ∃ a' b',
      Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
      Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
      (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf κ π a' ≠ mode ∨
        P.bobKeyOf κ π b' ≠ mode)

/-- Alice's first-hash-preimage point-mass under the independent hash seed and truncated digest. -/
private noncomputable def sgU_aliceHashPointMass
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (π : List Bool)
    (a : Fin (shadowParams P m C_N n).sA → Bool) : ℝ := by
  classical
  let sp := shadowParams P m C_N n
  let A := P.aliceCoins sp.κ π
  let α := Nat.log 2 A.card
  exact (((Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
    (Cslib.BitString.uniformList sp.sA).map fun w =>
      decide (Cslib.Kolmogorov.firstHashPreimage A α h (w.take α) = some a)) true).toReal

/-- Bob's first-hash-preimage point-mass under the independent hash seed and truncated digest. -/
private noncomputable def sgU_bobHashPointMass
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) (π : List Bool)
    (b : Fin (shadowParams P m C_N n).sB → Bool) : ℝ := by
  classical
  let sp := shadowParams P m C_N n
  let B := P.bobCoins sp.κ π
  let β := Nat.log 2 B.card
  exact (((Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
    (Cslib.BitString.uniformList sp.sB).map fun v =>
      decide (Cslib.Kolmogorov.firstHashPreimage B β g (v.take β) = some b)) true).toReal

/-- The trace law assigns a fixed transcript the probability of its coin rectangle. -/
private theorem trace_transcript_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool) :
    ((sgTS_traceLaw
      P m C_N n).toOuterMeasure {t | t.o.transcript = π}).toReal =
      (((P.aliceCoins (shadowParams P m C_N n).κ π).card *
        (P.bobCoins (shadowParams P m C_N n).κ π).card : ℝ) /
        2 ^ (P.coinsA (shadowParams P m C_N n).κ +
          P.coinsB (shadowParams P m C_N n).κ)) := by
  classical
  let sp := shadowParams P m C_N n
  let μ := sgTS_traceLaw
    P m C_N n
  have hmap : μ.map (fun t => t.o.transcript) =
      (P.toKeyExchange.execute sp.κ).map Cslib.Crypto.KeyExchange.Outcome.transcript := by
    simp [μ,
      sgTS_traceLaw,
      PMF.map_bind, PMF.bind_const]
    rfl
  have hevent :
      {t : sgTS_Trace
        P m C_N n | t.o.transcript = π} =
      (fun t : sgTS_Trace
        P m C_N n => t.o.transcript) ⁻¹' ({π} : Set (List Bool)) := by
    ext t
    simp
  rw [hevent, ← PMF.toOuterMeasure_map_apply, hmap,
    PMF.toOuterMeasure_apply_singleton]
  exact P.transcript_prob_eq_card_rect sp.κ π

/-- Marginalizing the auxiliary trace fields leaves the honest outcome event. -/
private theorem trace_mismatch_marginal
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    ((sgTS_traceLaw
      P m C_N n).toOuterMeasure
      {t | t.o.transcript = π ∧ t.o.aliceKey ≠ mode}).toReal =
      ((P.toKeyExchange.execute sp.κ).toOuterMeasure
        {o | o.transcript = π ∧ o.aliceKey ≠ mode}).toReal := by
  classical
  intro sp
  have hmap : (sgTS_traceLaw
      P m C_N n).map
      (fun t => t.o) = P.toKeyExchange.execute sp.κ := by
    simp [sgTS_traceLaw,
      PMF.map_bind, PMF.bind_const]
    rfl
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

/-- The honest outcome event is counted by the bad Alice coordinates times Bob's transcript
slice. -/
private theorem execution_mismatch_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let B := P.bobCoins sp.κ π
    ((P.toKeyExchange.execute sp.κ).toOuterMeasure
      {o | o.transcript = π ∧ o.aliceKey ≠ mode}).toReal =
      (((A.filter fun a => P.aliceKeyOf sp.κ π a ≠ mode).card * B.card : ℝ) /
        2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) := by
  classical
  intro sp A B
  let κ := sp.κ
  let α := Fin (P.coinsA κ) → Bool
  let β := Fin (P.coinsB κ) → Bool
  let f : α × β → Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) := fun ab =>
    let o := P.outcome κ (List.ofFn ab.1) (List.ofFn ab.2)
    ⟨o.1, o.2.1, o.2.2⟩
  have hexec : P.toKeyExchange.execute κ =
      (Cslib.Probability.PMF.uniformOfFintype (α × β)).map f := by
    change ((Cslib.BitString.uniformList (P.coinsA κ)).bind fun rA =>
      (Cslib.BitString.uniformList (P.coinsB κ)).bind fun rB =>
        PMF.pure (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
          (P.outcome κ rA rB).2.2⟩ :
            Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))) = _
    change ((Cslib.Probability.PMF.uniformOfFintype α).map List.ofFn).bind
        (fun rA => ((Cslib.Probability.PMF.uniformOfFintype β).map List.ofFn).bind
          (fun rB => PMF.pure (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
            (P.outcome κ rA rB).2.2⟩ :
              Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)))) = _
    simp only [PMF.bind_map, Function.comp_def]
    change (Cslib.Probability.PMF.uniformOfFintype α).bind
        (fun a => (Cslib.Probability.PMF.uniformOfFintype β).bind
          (fun b => PMF.pure (f (a, b)))) = _
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
    change (Cslib.Probability.PMF.uniformOfFintype α).bind
        (fun a => (Cslib.Probability.PMF.uniformOfFintype β).map
          (fun b => f (a, b))) =
      ((Cslib.Probability.PMF.uniformOfFintype α).bind
        (fun a => (Cslib.Probability.PMF.uniformOfFintype β).map
          (fun b => (a, b)))).map f
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  have hcard : Fintype.card (α × β) = 2 ^ (P.coinsA κ + P.coinsB κ) := by
    simp only [α, β, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← Nat.pow_add]
  have hcardR : (Fintype.card (α × β) : ℝ) = (2 : ℝ) ^ (P.coinsA κ + P.coinsB κ) := by
    exact_mod_cast hcard
  have hevent :
      (Finset.univ.filter fun ab : α × β =>
        ab ∈ f ⁻¹' {o | o.transcript = π ∧ o.aliceKey ≠ mode}) =
      (A.filter fun a => P.aliceKeyOf κ π a ≠ mode) ×ˢ B := by
    ext ab
    rcases ab with ⟨a, b⟩
    have h := P.outcome_mem_rect_iff κ π a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Set.mem_preimage,
      Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨htr, hne⟩
      have hrect := h.1.mp htr
      have hout := h.2 hrect.1 hrect.2
      refine ⟨⟨hrect.1, ?_⟩, hrect.2⟩
      have hk : (P.outcome κ (List.ofFn a) (List.ofFn b)).2.1 = P.aliceKeyOf κ π a := by
        rw [hout]
      rw [← hk]
      exact hne
    · rintro ⟨⟨ha, hne⟩, hb⟩
      have hout := h.2 ha hb
      refine ⟨h.1.mpr ⟨ha, hb⟩, ?_⟩
      have hk : (P.outcome κ (List.ofFn a) (List.ofFn b)).2.1 = P.aliceKeyOf κ π a := by
        rw [hout]
      rw [hk]
      exact hne
  rw [hexec, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hevent, Finset.card_product,
    hcardR]
  norm_cast

/-- The honest Alice-key mismatch slice is bounded by the rectangle mass times Alice's bad
coordinate fraction. -/
private theorem trace_mismatch_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool)
    (hA : (P.aliceCoins (shadowParams P m C_N n).κ π).Nonempty) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let B := P.bobCoins sp.κ π
    ((sgTS_traceLaw
      P m C_N n).toOuterMeasure
      {t | t.o.transcript = π ∧ t.o.aliceKey ≠ mode}).toReal ≤
      ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) *
        (((A.filter fun a => P.aliceKeyOf sp.κ π a ≠ mode).card : ℝ) / A.card) := by
  classical
  intro sp A B
  have htrace :=
    trace_mismatch_marginal
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hcount :=
    execution_mismatch_mass
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hAcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hA)
  have hden : (2 : ℝ) ^ (P.coinsA sp.κ + P.coinsB sp.κ) ≠ 0 := by positivity
  have hratio :
      (((A.filter fun a => P.aliceKeyOf sp.κ π a ≠ mode).card * B.card : ℝ) /
          2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) =
        ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) *
          (((A.filter fun a => P.aliceKeyOf sp.κ π a ≠ mode).card : ℝ) / A.card) := by
    field_simp
  rw [htrace, hcount, hratio]

/-- Each fixed Alice preimage is produced with at most twice the uniform mass of an element of the
transcript rectangle. -/
private theorem alice_hash_preimage_mass_bound
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool)
    (hα : Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card ≤
      (shadowParams P m C_N n).sA) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let pA : (Fin sp.sA → Bool) → ℝ :=
      sgU_aliceHashPointMass
        P m C_N n π
    ∀ a ∈ A, 0 ≤ pA a ∧ pA a ≤ 2 / (A.card : ℝ) := by
  classical
  intro sp A pA a ha
  have hAcard : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hlaw : ((Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList sp.sA).map fun w =>
        decide (Cslib.Kolmogorov.firstHashPreimage A (Nat.log 2 A.card) h
          (w.take (Nat.log 2 A.card)) = some a)) =
      (Cslib.BitString.uniformList (sp.sA * sp.sA)).bind fun h =>
        (Cslib.BitString.uniformList (Nat.log 2 A.card)).map fun w =>
          decide (Cslib.Kolmogorov.firstHashPreimage A (Nat.log 2 A.card) h w = some a) := by
    rw [pow_two]
    congr 1
    funext h
    rw [← Cslib.BitString.uniformList_take hα, PMF.map_comp]
    rfl
  have hpA : pA a = (((Cslib.BitString.uniformList (sp.sA * sp.sA)).bind fun h =>
        (Cslib.BitString.uniformList (Nat.log 2 A.card)).map fun w =>
          decide (Cslib.Kolmogorov.firstHashPreimage A (Nat.log 2 A.card) h w = some a))
        true).toReal := by
    rw [← hlaw]
    unfold pA
      sgU_aliceHashPointMass
    congr!
  refine ⟨by rw [hpA]; exact ENNReal.toReal_nonneg, ?_⟩
  rw [hpA]
  refine le_trans (Cslib.Kolmogorov.prob_firstHashPreimage_eq_some_le A a) ?_
  have hlt : A.card < 2 ^ (Nat.log 2 A.card + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hltR : (A.card : ℝ) < 2 ^ (Nat.log 2 A.card + 1) := by exact_mod_cast hlt
  have hAR : (0 : ℝ) < A.card := by exact_mod_cast hAcard
  rw [le_div_iff₀ hAR, inv_pow]
  have hpos : (0 : ℝ) < 2 ^ Nat.log 2 A.card := by positivity
  rw [pow_succ] at hltR
  rw [inv_mul_le_iff₀ hpos]
  linarith

/-- Each fixed Bob preimage is produced with at most twice the uniform mass of an element of the
transcript rectangle. -/
private theorem bob_hash_preimage_mass_bound
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool)
    (hβ : Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card ≤
      (shadowParams P m C_N n).sB) :
    let sp := shadowParams P m C_N n
    let B := P.bobCoins sp.κ π
    let pB : (Fin sp.sB → Bool) → ℝ :=
      sgU_bobHashPointMass
        P m C_N n π
    ∀ b ∈ B, 0 ≤ pB b ∧ pB b ≤ 2 / (B.card : ℝ) := by
  classical
  intro sp B pB b hb
  have hBcard : 0 < B.card := Finset.card_pos.mpr ⟨b, hb⟩
  have hBcardR : (0 : ℝ) < B.card := by exact_mod_cast hBcard
  set β := Nat.log 2 B.card with hβdef
  have hpB : pB b = (((Cslib.BitString.uniformList (sp.sB * sp.sB)).bind fun g =>
      (Cslib.BitString.uniformList β).map fun v =>
        decide (Cslib.Kolmogorov.firstHashPreimage B β g v = some b)) true).toReal := by
    have hlaw : ((Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
        (Cslib.BitString.uniformList sp.sB).map fun v =>
          decide (Cslib.Kolmogorov.firstHashPreimage B β g (v.take β) = some b)) =
        ((Cslib.BitString.uniformList (sp.sB * sp.sB)).bind fun g =>
          (Cslib.BitString.uniformList β).map fun v =>
            decide (Cslib.Kolmogorov.firstHashPreimage B β g v = some b)) := by
      rw [pow_two]
      congr 1
      funext g
      rw [← Cslib.BitString.uniformList_take hβ, PMF.map_comp]
      rfl
    have h0 : pB b = (((Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
        (Cslib.BitString.uniformList sp.sB).map fun v =>
          decide (Cslib.Kolmogorov.firstHashPreimage B β g (v.take β) = some b)) true).toReal := by
      simp only [pB]
      unfold sgU_bobHashPointMass
      dsimp only
      congr!
    rw [h0, hlaw]
  refine ⟨by rw [hpB]; exact ENNReal.toReal_nonneg, ?_⟩
  rw [hpB]
  refine le_trans (Cslib.Kolmogorov.prob_firstHashPreimage_eq_some_le B b) ?_
  have hlt : B.card < 2 ^ (β + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hltR : (B.card : ℝ) < 2 ^ (β + 1) := by exact_mod_cast hlt
  rw [inv_pow, le_div_iff₀ hBcardR]
  have h2 : (0 : ℝ) < 2 ^ β := by positivity
  rw [pow_succ] at hltR
  rw [inv_mul_le_iff₀ h2]
  linarith

/-- Independence of the protocol execution and Alice's hash trace factors the transcript slice from
the hash-witness mismatch event. -/
private theorem alice_trace_independent_factorization
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let α := Nat.log 2 A.card
    let μ := sgTS_traceLaw
      P m C_N n
    let hashLaw := (Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList sp.sA).map fun w => (h, w)
    (μ.toOuterMeasure
      {t | t.o.transcript = π ∧ ∃ a',
        Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
          P.aliceKeyOf sp.κ π a' ≠ mode}).toReal =
      (μ.toOuterMeasure {t | t.o.transcript = π}).toReal *
        (hashLaw.toOuterMeasure
          {p : List Bool × List Bool | ∃ a',
            Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a' ∧
              P.aliceKeyOf sp.κ π a' ≠ mode}).toReal := by
  classical
  intro sp A α μ hashLaw
  let ρ := P.toKeyExchange.execute sp.κ
  let E : Set (List Bool × List Bool) :=
    {p | ∃ a',
      Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a' ∧
        P.aliceKeyOf sp.κ π a' ≠ mode}
  have hmap : μ.map (fun t => (t.o, (t.h, t.wRaw))) =
      ρ.bind (fun o => hashLaw.map (fun p => (o, p))) := by
    simp [μ,
      sgTS_traceLaw,
      ρ, hashLaw, sp, PMF.map, PMF.bind_bind, PMF.bind_const, PMF.pure_bind, Function.comp_def]
  have hmarg : μ.map (fun t => t.o) = ρ := by
    simp [μ,
      sgTS_traceLaw,
      ρ, sp, PMF.map_bind, PMF.bind_const]
  have hslice : μ.toOuterMeasure {t | t.o.transcript = π} =
      ρ.toOuterMeasure {o | o.transcript = π} := by
    rw [← hmarg, PMF.toOuterMeasure_map_apply]
    rfl
  have hmass : μ.toOuterMeasure {t | t.o.transcript = π ∧ (t.h, t.wRaw) ∈ E} =
      ρ.toOuterMeasure {o | o.transcript = π} * hashLaw.toOuterMeasure E := by
    rw [← Cslib.Probability.PMF.toOuterMeasure_bind_pair_prod,
      ← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  change (μ.toOuterMeasure {t | t.o.transcript = π ∧ (t.h, t.wRaw) ∈ E}).toReal =
    (μ.toOuterMeasure {t | t.o.transcript = π}).toReal *
      (hashLaw.toOuterMeasure E).toReal
  rw [hmass, ENNReal.toReal_mul, hslice]

/-- Partitioning the hash-witness mismatch event by its unique returned Alice coin gives its
mass. -/
private theorem alice_hash_witness_partition
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let α := Nat.log 2 A.card
    let pA : (Fin sp.sA → Bool) → ℝ :=
      sgU_aliceHashPointMass
        P m C_N n π
    let hashLaw := (Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
      (Cslib.BitString.uniformList sp.sA).map fun w => (h, w)
    (hashLaw.toOuterMeasure
      {p : List Bool × List Bool | ∃ a',
        Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a' ∧
          P.aliceKeyOf sp.κ π a' ≠ mode}).toReal =
      ∑ a ∈ A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode), pA a := by
  classical
  intro sp A α pA hashLaw
  let bad := A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode)
  let E (a : Fin (P.coinsA sp.κ) → Bool) : Set (List Bool × List Bool) :=
    {p | Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a}
  have hevent :
      {p : List Bool × List Bool | ∃ a',
        Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a' ∧
          P.aliceKeyOf sp.κ π a' ≠ mode} = ⋃ a ∈ bad, E a := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨a, ha, hbad⟩
      have hmem : a ∈ A :=
        Finset.mem_toList.mp (List.mem_of_find?_eq_some ha)
      exact ⟨a, Finset.mem_filter.mpr ⟨hmem, hbad⟩, ha⟩
    · rintro ⟨a, ha, hfirst⟩
      exact ⟨a, hfirst, (Finset.mem_filter.mp ha).2⟩
  have hdisjoint : (bad : Set (Fin (P.coinsA sp.κ) → Bool)).PairwiseDisjoint E := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro p hpa hpb
    exact hab (Option.some.inj (hpa.symm.trans hpb))
  have hmass (a : Fin sp.sA → Bool) :
      (hashLaw.toOuterMeasure (E a)).toReal = pA a := by
    have hmap :
        hashLaw.map (fun p : List Bool × List Bool =>
          decide (Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a)) =
        (Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
          (Cslib.BitString.uniformList sp.sA).map fun w =>
            decide (Cslib.Kolmogorov.firstHashPreimage A α h (w.take α) = some a) := by
      simp only [hashLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (hashLaw.toOuterMeasure (E a)).toReal =
      (((Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
        (Cslib.BitString.uniformList sp.sA).map fun w =>
          decide (Cslib.Kolmogorov.firstHashPreimage A α h (w.take α) = some a)) true).toReal
    rw [← hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    apply congrArg hashLaw.toOuterMeasure
    ext p
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    rfl
  rw [hevent, Cslib.Probability.PMF.toOuterMeasure_biUnion_finset hashLaw bad hdisjoint,
    ENNReal.toReal_sum (fun a _ => Cslib.Probability.PMF.toOuterMeasure_ne_top hashLaw (E a))]
  exact Finset.sum_congr (by dsimp only [bad]) fun a _ => hmass a

/-- The Alice hash-witness mismatch slice is bounded by its rectangle mass times the weighted bad
Alice-key mass. -/
private theorem alice_hash_mismatch_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let B := P.bobCoins sp.κ π
    let α := Nat.log 2 A.card
    let pA : (Fin sp.sA → Bool) → ℝ :=
      sgU_aliceHashPointMass
        P m C_N n π
    ((sgTS_traceLaw
      P m C_N n).toOuterMeasure
      {t | t.o.transcript = π ∧ ∃ a',
        Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
          P.aliceKeyOf sp.κ π a' ≠ mode}).toReal ≤
      ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) *
      (∑ a ∈ A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode), pA a) := by
  classical
  let sp := shadowParams P m C_N n
  let A := P.aliceCoins sp.κ π
  let B := P.bobCoins sp.κ π
  let α := Nat.log 2 A.card
  let pA : (Fin sp.sA → Bool) → ℝ :=
    sgU_aliceHashPointMass
      P m C_N n π
  let μ := sgTS_traceLaw
    P m C_N n
  let hashLaw := (Cslib.BitString.uniformList (sp.sA ^ 2)).bind fun h =>
    (Cslib.BitString.uniformList sp.sA).map fun w => (h, w)
  have hfactor :=
    alice_trace_independent_factorization
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hpartition :=
    alice_hash_witness_partition
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hslice :=
    trace_transcript_mass
      (P := P) (m := m) (C_N := C_N) (n := n) π
  calc
    (μ.toOuterMeasure
        {t | t.o.transcript = π ∧ ∃ a',
          Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
            P.aliceKeyOf sp.κ π a' ≠ mode}).toReal =
        (μ.toOuterMeasure {t | t.o.transcript = π}).toReal *
          (hashLaw.toOuterMeasure
            {p : List Bool × List Bool | ∃ a',
              Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a' ∧
                P.aliceKeyOf sp.κ π a' ≠ mode}).toReal := by
      simpa [μ, hashLaw, A, α, sp] using hfactor
    _ = ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) *
        (∑ a ∈ A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode), pA a) := by
      rw [show (μ.toOuterMeasure {t | t.o.transcript = π}).toReal =
        ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) by
          simpa [μ, A, B, sp] using hslice]
      rw [show (hashLaw.toOuterMeasure
        {p : List Bool × List Bool | ∃ a',
          Cslib.Kolmogorov.firstHashPreimage A α p.1 (p.2.take α) = some a' ∧
            P.aliceKeyOf sp.κ π a' ≠ mode}).toReal =
          ∑ a ∈ A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode), pA a by
          simpa [hashLaw, A, α, pA, sp] using hpartition]
    _ ≤ ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) *
        (∑ a ∈ A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode), pA a) := le_rfl

/-- In the trace law the execution `o` is independent of
Bob's hash trace `(g, vRaw)`. -/
private theorem trace_bob_hash_independent_factor
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool)
    (T : Set (List Bool × List Bool)) :
    let sp := shadowParams P m C_N n
    let hashLaw := (Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
      (Cslib.BitString.uniformList sp.sB).map fun v => (g, v)
    (sgTS_traceLaw
      P m C_N n).toOuterMeasure {t | t.o.transcript = π ∧ (t.g, t.vRaw) ∈ T} =
      (sgTS_traceLaw
        P m C_N n).toOuterMeasure {t | t.o.transcript = π} * hashLaw.toOuterMeasure T := by
  classical
  intro sp hashLaw
  let μ := sgTS_traceLaw
    P m C_N n
  have hmap : μ.map (fun t => (t.o, (t.g, t.vRaw))) =
      (P.toKeyExchange.execute sp.κ).bind (fun o => hashLaw.map (fun p => (o, p))) := by
    simp only [μ, hashLaw,
      sgTS_traceLaw,
      Probability.PMF.monad_pure_eq_pure, Probability.PMF.monad_bind_eq_bind, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    refine congrArg _ (funext fun o => congrArg _ (funext fun g => ?_))
    rw [PMF.map_comp]
    rfl
  have key : ∀ S : Set (List Bool × List Bool),
      μ.toOuterMeasure {t | t.o.transcript = π ∧ (t.g, t.vRaw) ∈ S} =
        (P.toKeyExchange.execute sp.κ).toOuterMeasure {o | o.transcript = π} *
          hashLaw.toOuterMeasure S := by
    intro S
    have hev : {t : sgTS_Trace
          P m C_N n | t.o.transcript = π ∧ (t.g, t.vRaw) ∈ S} =
        (fun t : sgTS_Trace
          P m C_N n => (t.o, (t.g, t.vRaw))) ⁻¹'
          {q : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) ×
            (List Bool × List Bool) | q.1.transcript = π ∧ q.2 ∈ S} := by
      ext t; simp
    rw [hev, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun o => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ho : o.transcript = π
    · have : (fun p : List Bool × List Bool => (o, p)) ⁻¹'
          {q : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) ×
            (List Bool × List Bool) | q.1.transcript = π ∧ q.2 ∈ S} = S := by
        ext p; simp [ho]
      rw [this]
      simp [Set.indicator, ho]
    · have : (fun p : List Bool × List Bool => (o, p)) ⁻¹'
          {q : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) ×
            (List Bool × List Bool) | q.1.transcript = π ∧ q.2 ∈ S} = ∅ := by
        ext p; simp [ho]
      rw [this]
      simp [Set.indicator, ho]
  have h1 := key T
  have h2 := key Set.univ
  have hu : hashLaw.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
  rw [hu, mul_one] at h2
  simp only [Set.mem_univ, and_true] at h2
  rw [h1, h2]

/-- Independence of the protocol execution and Bob's hash trace factors the transcript slice from
the hash-witness mismatch event. -/
private theorem bob_trace_independent_factorization
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let B := P.bobCoins sp.κ π
    let β := Nat.log 2 B.card
    let μ := sgTS_traceLaw
      P m C_N n
    let hashLaw := (Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
      (Cslib.BitString.uniformList sp.sB).map fun v => (g, v)
    (μ.toOuterMeasure
      {t | t.o.transcript = π ∧ ∃ b',
        Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
          P.bobKeyOf sp.κ π b' ≠ mode}).toReal =
      (μ.toOuterMeasure {t | t.o.transcript = π}).toReal *
        (hashLaw.toOuterMeasure
          {p : List Bool × List Bool | ∃ b',
            Cslib.Kolmogorov.firstHashPreimage B β p.1 (p.2.take β) = some b' ∧
              P.bobKeyOf sp.κ π b' ≠ mode}).toReal := by
  intro sp B β μ hashLaw
  have h :=
    trace_bob_hash_independent_factor
      (P := P) (m := m) (C_N := C_N) (n := n) π
      {p : List Bool × List Bool | ∃ b',
        Cslib.Kolmogorov.firstHashPreimage B β p.1 (p.2.take β) = some b' ∧
          P.bobKeyOf sp.κ π b' ≠ mode}
  have h' : μ.toOuterMeasure
      {t | t.o.transcript = π ∧ ∃ b',
        Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
          P.bobKeyOf sp.κ π b' ≠ mode} =
      μ.toOuterMeasure {t | t.o.transcript = π} *
        hashLaw.toOuterMeasure
          {p : List Bool × List Bool | ∃ b',
            Cslib.Kolmogorov.firstHashPreimage B β p.1 (p.2.take β) = some b' ∧
              P.bobKeyOf sp.κ π b' ≠ mode} := h
  rw [h', ENNReal.toReal_mul]

/-- Partitioning the hash-witness mismatch event by its unique returned Bob coin gives its mass. -/
private theorem bob_hash_witness_partition
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let B := P.bobCoins sp.κ π
    let β := Nat.log 2 B.card
    let pB : (Fin sp.sB → Bool) → ℝ :=
      sgU_bobHashPointMass
        P m C_N n π
    let hashLaw := (Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
      (Cslib.BitString.uniformList sp.sB).map fun v => (g, v)
    (hashLaw.toOuterMeasure
      {p : List Bool × List Bool | ∃ b',
        Cslib.Kolmogorov.firstHashPreimage B β p.1 (p.2.take β) = some b' ∧
          P.bobKeyOf sp.κ π b' ≠ mode}).toReal =
      ∑ b ∈ B.filter (fun b => P.bobKeyOf sp.κ π b ≠ mode), pB b := by
  classical
  intro sp B β pB hashLaw
  let G : List Bool × List Bool → Option (Fin (P.coinsB sp.κ) → Bool) := fun p =>
    Cslib.Kolmogorov.firstHashPreimage B β p.1 (p.2.take β)
  let S := B.filter (fun b => P.bobKeyOf sp.κ π b ≠ mode)
  have hpB : ∀ b : Fin (P.coinsB sp.κ) → Bool, pB b = ((hashLaw.map G) (some b)).toReal := by
    intro b
    have : (hashLaw.map G) (some b) =
        (((Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
          (Cslib.BitString.uniformList sp.sB).map fun v =>
            decide (Cslib.Kolmogorov.firstHashPreimage B β g (v.take β) = some b)) true) := by
      have e1 : ((Cslib.BitString.uniformList (sp.sB ^ 2)).bind fun g =>
          (Cslib.BitString.uniformList sp.sB).map fun v =>
            decide (Cslib.Kolmogorov.firstHashPreimage B β g (v.take β) = some b)) =
          hashLaw.map (fun p => decide (G p = some b)) := by
        simp only [hashLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, G]
      rw [e1, ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      congr 1
      ext p
      simp
    rw [this]
    simp only [pB,
      sgU_bobHashPointMass]
    congr 3
    funext g
    congr 1
    funext v
    exact decide_eq_decide.mpr Iff.rfl
  have hset : {p : List Bool × List Bool | ∃ b',
        Cslib.Kolmogorov.firstHashPreimage B β p.1 (p.2.take β) = some b' ∧
          P.bobKeyOf sp.κ π b' ≠ mode} =
      G ⁻¹' ((S.image some : Finset (Option (Fin (P.coinsB sp.κ) → Bool))) :
      Set (Option (Fin (P.coinsB sp.κ) → Bool))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_image, S,
      Finset.mem_filter, G]
    constructor
    · rintro ⟨b', hb', hne⟩
      refine ⟨b', ⟨?_, hne⟩, hb'.symm⟩
      have := List.mem_of_find?_eq_some hb'
      simpa using this
    · rintro ⟨b', ⟨_, hne⟩, hb'⟩
      exact ⟨b', hb'.symm, hne⟩
  rw [hset, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_finset,
    Finset.sum_image (fun x _ y _ h => Option.some_injective _ h)]
  rw [ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ _)]
  refine Finset.sum_congr ?_ (fun b _ => (hpB b).symm)
  rfl

/-- The Bob hash-witness mismatch slice is bounded by its rectangle mass times the weighted bad
Bob-key mass. -/
private theorem bob_hash_mismatch_mass
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    let A := P.aliceCoins sp.κ π
    let B := P.bobCoins sp.κ π
    let β := Nat.log 2 B.card
    let pB : (Fin sp.sB → Bool) → ℝ :=
      sgU_bobHashPointMass
        P m C_N n π
    ((sgTS_traceLaw
      P m C_N n).toOuterMeasure
      {t | t.o.transcript = π ∧ ∃ b',
        Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
          P.bobKeyOf sp.κ π b' ≠ mode}).toReal ≤
      ((A.card * B.card : ℝ) / 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) *
        (∑ b ∈ B.filter (fun b => P.bobKeyOf sp.κ π b ≠ mode), pB b) := by
  classical
  intro sp A B β pB
  have hfactor :=
    bob_trace_independent_factorization
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hpartition :=
    bob_hash_witness_partition
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hslice :=
    trace_transcript_mass
      (P := P) (m := m) (C_N := C_N) (n := n) π
  refine le_of_eq ?_
  refine hfactor.trans ?_
  rw [hpartition, hslice]

/-- Before sampling the independent length guesses, a transcript's coin and hash trace has bad mass
at most five times its disagreement mass. -/
private theorem sgU
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool) :
    ∃ mode : List Bool,
      ((sgTS_traceLaw
        P m C_N n).toOuterMeasure
        {t | let sp := shadowParams P m C_N n
          let A := P.aliceCoins sp.κ π
          let B := P.bobCoins sp.κ π
          let α := Nat.log 2 A.card
          let β := Nat.log 2 B.card
          t.o.transcript = π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
            ∃ a' b',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
              (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
                P.bobKeyOf sp.κ π b' ≠ mode)}).toReal ≤
        5 * ((((P.aliceCoins (shadowParams P m C_N n).κ π ×ˢ
            P.bobCoins (shadowParams P m C_N n).κ π).filter
              fun ab => P.aliceKeyOf (shadowParams P m C_N n).κ π ab.1 ≠
                P.bobKeyOf (shadowParams P m C_N n).κ π ab.2).card : ℝ) /
          2 ^ (P.coinsA (shadowParams P m C_N n).κ +
            P.coinsB (shadowParams P m C_N n).κ)) := by
  classical
  let sp := shadowParams P m C_N n
  let A := P.aliceCoins sp.κ π
  let B := P.bobCoins sp.κ π
  let α := Nat.log 2 A.card
  let β := Nat.log 2 B.card
  let bad := (A ×ˢ B).filter fun ab =>
    P.aliceKeyOf sp.κ π ab.1 ≠ P.bobKeyOf sp.κ π ab.2
  let den : ℝ := 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)
  let rectMass : ℝ := (A.card * B.card : ℝ) / den
  let δ : ℝ := (bad.card : ℝ) / (A.card * B.card)
  let μ := sgTS_traceLaw
    P m C_N n
  let pA : (Fin sp.sA → Bool) → ℝ :=
    sgU_aliceHashPointMass
      P m C_N n π
  let pB : (Fin sp.sB → Bool) → ℝ :=
    sgU_bobHashPointMass
      P m C_N n π
  let ev : List Bool → Set
      (sgTS_Trace
        P m C_N n) := fun mode =>
    {t | t.o.transcript = π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
      ∃ a' b',
        Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
        Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
        (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
          P.bobKeyOf sp.κ π b' ≠ mode)}
  have hslice :=
    trace_transcript_mass
      (P := P) (m := m) (C_N := C_N) (n := n) π
  have htrans : (μ.toOuterMeasure {t | t.o.transcript = π}).toReal = rectMass := by
    simpa [rectMass, den, A, B, sp, μ] using hslice
  have hevle : ∀ mode, (μ.toOuterMeasure (ev mode)).toReal ≤ rectMass := by
    intro mode
    rw [← htrans]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _) ?_
    apply μ.toOuterMeasure.mono
    intro t ht
    exact ht.1
  have hdenpos : 0 < den := by
    dsimp [den]
    positivity
  have hrect0 : 0 ≤ rectMass := by
    dsimp [rectMass]
    positivity
  suffices hmain : ∃ mode : List Bool, (μ.toOuterMeasure (ev mode)).toReal ≤
      5 * ((bad.card : ℝ) / den) from hmain
  by_cases hempty : A.card = 0 ∨ B.card = 0
  · refine ⟨[], ?_⟩
    have hr0 : rectMass = 0 := by
      dsimp [rectMass]
      rcases hempty with h0 | h0 <;> simp [h0]
    have h1 := hevle []
    have hnonneg : 0 ≤ 5 * ((bad.card : ℝ) / den) := by positivity
    linarith
  · have hA : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (fun h => hempty (Or.inl h)))
    have hB : B.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (fun h => hempty (Or.inr h)))
    have hAB : (A.card * B.card : ℝ) ≠ 0 := by
      have hAc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
      have hBc : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
      positivity
    have hlogA : α ≤ sp.sA := by
      calc
        α = Nat.log 2 A.card := rfl
        _ ≤ Nat.log 2 (2 ^ sp.sA) := Nat.log_mono_right (by
          calc
            A.card ≤ Fintype.card (Fin sp.sA → Bool) := Finset.card_le_univ _
            _ = 2 ^ sp.sA := by simp)
        _ = sp.sA := by simp
    have hlogB : β ≤ sp.sB := by
      calc
        β = Nat.log 2 B.card := rfl
        _ ≤ Nat.log 2 (2 ^ sp.sB) := Nat.log_mono_right (by
          calc
            B.card ≤ Fintype.card (Fin sp.sB → Bool) := Finset.card_le_univ _
            _ = 2 ^ sp.sB := by simp)
        _ = sp.sB := by simp
    have hδnonneg : 0 ≤ δ := by
      dsimp [δ]
      positivity
    have hidentity : rectMass * (5 * δ) = 5 * ((bad.card : ℝ) / den) := by
      dsimp [rectMass, δ]
      field_simp
    by_cases hlarge : 1 / 3 ≤ δ
    · refine ⟨[], ?_⟩
      have h1 := hevle []
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ 5 * δ by linarith) hrect0
      rw [hidentity] at hmul
      linarith
    · have hsmall : δ < 1 / 3 := lt_of_not_ge hlarge
      obtain ⟨mode, hmodeA, hmodeB, hmodeWeighted⟩ :=
        Cslib.Kolmogorov.exists_common_mode_of_rect hA hB
          (fun a => P.aliceKeyOf sp.κ π a) (fun b => P.bobKeyOf sp.κ π b)
      refine ⟨mode, ?_⟩
      have hpA :=
        alice_hash_preimage_mass_bound
          (P := P) (m := m) (C_N := C_N) (n := n) π hlogA
      have hpB :=
        bob_hash_preimage_mass_bound
          (P := P) (m := m) (C_N := C_N) (n := n) π hlogB
      have hscore := hmodeWeighted pA pB hsmall (fun a ha => hpA a ha) (fun b hb => hpB b hb)
      have hcoin :=
        trace_mismatch_mass
          (P := P) (m := m) (C_N := C_N) (n := n) π mode hA
      have hAlice :=
        alice_hash_mismatch_mass
          (P := P) (m := m) (C_N := C_N) (n := n) π mode
      have hBob :=
        bob_hash_mismatch_mass
          (P := P) (m := m) (C_N := C_N) (n := n) π mode
      -- union bound
      have hcover : ∀ t ∈ ev mode,
          t ∈ ({t | t.o.transcript = π ∧ t.o.aliceKey ≠ mode} :
              Set (sgTS_Trace
                P m C_N n)) ∨
          t ∈ ({t | t.o.transcript = π ∧ ∃ a',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                P.aliceKeyOf sp.κ π a' ≠ mode} :
              Set (sgTS_Trace
                P m C_N n)) ∨
          t ∈ ({t | t.o.transcript = π ∧ ∃ b',
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                P.bobKeyOf sp.κ π b' ≠ mode} :
              Set (sgTS_Trace
                P m C_N n)) := by
        intro t ht
        rcases ht with ⟨htr, _, _, a', b', hAfirst, hBfirst, hbad⟩
        rcases hbad with ho | ha | hb
        · exact Or.inl ⟨htr, ho⟩
        · exact Or.inr (Or.inl ⟨htr, a', hAfirst, ha⟩)
        · exact Or.inr (Or.inr ⟨htr, b', hBfirst, hb⟩)
      have hcover12 := fun t (ht : t ∈ ev mode) =>
        (hcover t ht)
      have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_add μ
        (E := ev mode)
        (s := {t | t.o.transcript = π ∧ t.o.aliceKey ≠ mode})
        (t := {t | t.o.transcript = π ∧ ∃ a',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                P.aliceKeyOf sp.κ π a' ≠ mode} ∪
            {t | t.o.transcript = π ∧ ∃ b',
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                P.bobKeyOf sp.κ π b' ≠ mode})
        (fun t ht => by
          rcases hcover t ht with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h))
      have hsum2 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_add μ
        (E := {t | t.o.transcript = π ∧ ∃ a',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                P.aliceKeyOf sp.κ π a' ≠ mode} ∪
            {t | t.o.transcript = π ∧ ∃ b',
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                P.bobKeyOf sp.κ π b' ≠ mode})
        (s := {t | t.o.transcript = π ∧ ∃ a',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                P.aliceKeyOf sp.κ π a' ≠ mode})
        (t := {t | t.o.transcript = π ∧ ∃ b',
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                P.bobKeyOf sp.κ π b' ≠ mode})
        (fun t ht => ht)
      have hsum1' := hsum1
      have hfinal :
          (μ.toOuterMeasure (ev mode)).toReal ≤ rectMass * (5 * δ) := by
        have hc : (μ.toOuterMeasure {t | t.o.transcript = π ∧ t.o.aliceKey ≠ mode}).toReal ≤
            rectMass * (((A.filter fun a => P.aliceKeyOf sp.κ π a ≠ mode).card : ℝ) / A.card) :=
          hcoin
        have hAl : (μ.toOuterMeasure {t | t.o.transcript = π ∧ ∃ a',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                P.aliceKeyOf sp.κ π a' ≠ mode}).toReal ≤
            rectMass * (∑ a ∈ A.filter (fun a => P.aliceKeyOf sp.κ π a ≠ mode), pA a) :=
          hAlice
        have hBo : (μ.toOuterMeasure {t | t.o.transcript = π ∧ ∃ b',
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                P.bobKeyOf sp.κ π b' ≠ mode}).toReal ≤
            rectMass * (∑ b ∈ B.filter (fun b => P.bobKeyOf sp.κ π b ≠ mode), pB b) :=
          hBob
        have hsc := mul_le_mul_of_nonneg_left hscore hrect0
        nlinarith [hsum1, hsum2, hc, hAl, hBo, hsc]
      rw [← hidentity]
      exact hfinal

/-- For a fixed mode, imposing the two correct bounded length guesses costs the independent factor
`1 / (RA * RB)`. -/
private theorem mode_bad_mass_of_length_guesses
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π mode : List Bool) :
    let sp := shadowParams P m C_N n
    ((sgTS_traceLaw
      P m C_N n).toOuterMeasure
      {t | sgTS_traceModeBad
        P m C_N n π mode t}).toReal ≤
      (1 / ((sp.RA : ℝ) * sp.RB)) *
        ((sgTS_traceLaw
          P m C_N n).toOuterMeasure
          {t | let A := P.aliceCoins sp.κ π
            let B := P.bobCoins sp.κ π
            let α := Nat.log 2 A.card
            let β := Nat.log 2 B.card
            t.o.transcript = π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
              ∃ a' b',
                Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
                  P.bobKeyOf sp.κ π b' ≠ mode)}).toReal := by
  classical
  let sp := shadowParams P m C_N n
  let α := Nat.log 2 (P.aliceCoins sp.κ π).card
  let β := Nat.log 2 (P.bobCoins sp.κ π).card
  let kA := Nat.log 2 sp.sA + 1
  let kB := Nat.log 2 sp.sB + 1
  let μA := Cslib.BitString.uniformList kA
  let μB := Cslib.BitString.uniformList kB
  let dA := fun a : List Bool => Cslib.BitString.boundedBinaryValue (sp.sA + 1) a
  let dB := fun b : List Bool => Cslib.BitString.boundedBinaryValue (sp.sB + 1) b
  let E : Set (sgTS_Trace
      P m C_N n) :=
    {t | let A := P.aliceCoins sp.κ π
      let B := P.bobCoins sp.κ π
      let α := Nat.log 2 A.card
      let β := Nat.log 2 B.card
      t.o.transcript = π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
        ∃ a' b',
          Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
          Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
          (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
            P.bobKeyOf sp.κ π b' ≠ mode)}
  let Bad := {t |
    sgTS_traceModeBad
      P m C_N n π mode t}
  let μTrace := sgTS_traceLaw
    P m C_N n
  let μPrefix : PMF (Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) ×
      (List Bool × List Bool)) := do
    let o ← P.toKeyExchange.execute sp.κ
    let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
    let u ← Cslib.BitString.uniformList sp.ℓ
    pure (o, (masksFlat, u))
  let μRest : PMF ((List Bool × List Bool) × (List Bool × List Bool)) := do
    let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
    let wRaw ← Cslib.BitString.uniformList sp.sA
    let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
    let vRaw ← Cslib.BitString.uniformList sp.sB
    pure ((h, wRaw), (g, vRaw))
  let mkTrace := fun (x : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) ×
      (List Bool × List Bool)) (a b : List Bool)
      (r : (List Bool × List Bool) × (List Bool × List Bool)) =>
    (⟨x.1, x.2.1, x.2.2, a, b, r.1.1, r.1.2, r.2.1, r.2.2⟩ :
      sgTS_Trace
        P m C_N n)
  let μBase : PMF (sgTS_Trace
      P m C_N n) :=
    μPrefix.bind fun x => μRest.map fun r => mkTrace x [] [] r
  let fill := fun (t : sgTS_Trace
      P m C_N n) (a b : List Bool) =>
    (⟨t.o, t.masksFlat, t.u, a, b, t.h, t.wRaw, t.g, t.vRaw⟩ :
      sgTS_Trace
        P m C_N n)
  let μKernel := fun t => μA.bind fun a => μB.map fun b => fill t a b
  have hflat : μTrace = μPrefix.bind fun x => μA.bind fun a => μB.bind fun b =>
      μRest.map fun r => mkTrace x a b r := by
    simp [μTrace,
      sgTS_traceLaw,
      μPrefix, μA, μB, μRest, mkTrace, sp, kA, kB, PMF.map, PMF.bind_bind, Function.comp_def]
  have hcomm (x : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) ×
      (List Bool × List Bool)) :
      (μA.bind fun a => μB.bind fun b => μRest.map fun r => mkTrace x a b r) =
        (μRest.bind fun r => μA.bind fun a => μB.map fun b => mkTrace x a b r) := by
    calc
      _ = μA.bind fun a => μB.bind fun b =>
          μRest.bind fun r => PMF.pure (mkTrace x a b r) := rfl
      _ = μA.bind fun a => μRest.bind fun r =>
          μB.bind fun b => PMF.pure (mkTrace x a b r) := by
            apply congrArg (PMF.bind μA)
            funext a
            exact PMF.bind_comm μB μRest fun b r => PMF.pure (mkTrace x a b r)
      _ = μRest.bind fun r => μA.bind fun a =>
          μB.bind fun b => PMF.pure (mkTrace x a b r) :=
            PMF.bind_comm μA μRest fun a r =>
              μB.bind fun b => PMF.pure (mkTrace x a b r)
      _ = μRest.bind fun r => μA.bind fun a =>
          μB.map fun b => mkTrace x a b r := rfl
  have hLaw : μTrace = μBase.bind μKernel := by
    calc
      _ = μPrefix.bind fun x => μA.bind fun a => μB.bind fun b =>
          μRest.map fun r => mkTrace x a b r := hflat
      _ = μPrefix.bind fun x => μRest.bind fun r => μA.bind fun a =>
          μB.map fun b => mkTrace x a b r := by
            apply congrArg (PMF.bind μPrefix)
            funext x
            exact hcomm x
      _ = μBase.bind μKernel := by
            simp [μBase, μKernel, μPrefix, μRest, μA, μB, mkTrace, fill,
              PMF.bind_bind, PMF.map_bind, PMF.pure_bind]
  have hbad_iff (t : sgTS_Trace
      P m C_N n) (a b : List Bool) :
      fill t a b ∈ Bad ↔ t ∈ E ∧ dA a = α ∧ dB b = β := by
    simp only [Bad, Set.mem_ofPred_eq, E, dA, dB, α, β, fill,
      sgTS_traceModeBad,
      sp]
    constructor
    · rintro ⟨htrans, hAguess, hBguess, hAeq, hBeq, a', b', hfa, hfb, hmode⟩
      rw [hAeq] at hfa
      rw [hBeq] at hfb
      refine ⟨⟨htrans, ?_, ?_, ⟨a', b', hfa, hfb, hmode⟩⟩, hAeq, hBeq⟩
      · simpa [hAeq] using hAguess
      · simpa [hBeq] using hBguess
    · rintro ⟨⟨htrans, hαbound, hβbound, a', b', hfa, hfb, hmode⟩, hAeq, hBeq⟩
      rw [← hAeq] at hfa
      rw [← hBeq] at hfb
      refine ⟨htrans, ?_, ?_, hAeq, hBeq, a', b', hfa, hfb, hmode⟩
      · simpa [hAeq] using hαbound
      · simpa [hBeq] using hβbound
  have hEfill (t : sgTS_Trace
      P m C_N n) (a b : List Bool) : fill t a b ∈ E ↔ t ∈ E := by
    simp [E, fill, sp]
  have hcardA : (P.aliceCoins sp.κ π).card ≤ 2 ^ sp.sA := by
    calc
      _ ≤ Fintype.card (Fin sp.sA → Bool) := Finset.card_le_univ _
      _ = 2 ^ sp.sA := by simp
  have hcardB : (P.bobCoins sp.κ π).card ≤ 2 ^ sp.sB := by
    calc
      _ ≤ Fintype.card (Fin sp.sB → Bool) := Finset.card_le_univ _
      _ = 2 ^ sp.sB := by simp
  have hαle : α ≤ sp.sA := by
    dsimp [α]
    calc
      _ ≤ Nat.log 2 (2 ^ sp.sA) := Nat.log_mono_right hcardA
      _ = sp.sA := Nat.log_pow (by decide) _
  have hβle : β ≤ sp.sB := by
    dsimp [β]
    calc
      _ ≤ Nat.log 2 (2 ^ sp.sB) := Nat.log_mono_right hcardB
      _ = sp.sB := Nat.log_pow (by decide) _
  have hαlt : α < 2 ^ kA := by
    dsimp [kA]
    exact lt_of_le_of_lt hαle (Nat.lt_pow_succ_log_self (by norm_num) sp.sA)
  have hβlt : β < 2 ^ kB := by
    dsimp [kB]
    exact lt_of_le_of_lt hβle (Nat.lt_pow_succ_log_self (by norm_num) sp.sB)
  let wordA := Cslib.BitString.binaryWord kA α
  let wordB := Cslib.BitString.binaryWord kB β
  have hwordA : wordA.length = kA := Cslib.BitString.length_binaryWord hαlt
  have hwordB : wordB.length = kB := Cslib.BitString.length_binaryWord hβlt
  have hdecodeA (a : List Bool) (ha : a ∈ μA.support) (hd : dA a = α) : a = wordA := by
    have hlen := Cslib.BitString.length_of_mem_support_uniformList ha
    change Cslib.BitString.boundedBinaryValue (sp.sA + 1) a = α at hd
    rw [Cslib.BitString.boundedBinaryValue_eq] at hd
    have hval : Cslib.BitString.binaryValue a = α := by
      by_cases hv : Cslib.BitString.binaryValue a < sp.sA + 1
      · rw [Nat.min_eq_right (Nat.le_of_lt hv)] at hd
        exact hd
      · rw [Nat.min_eq_left (Nat.le_of_not_gt hv)] at hd
        omega
    apply Cslib.BitString.binaryValue_injective_of_length_eq
    · rw [hlen, hwordA]
    · simpa [wordA, Cslib.BitString.binaryValue_binaryWord] using hval
  have hdecodeB (b : List Bool) (hb : b ∈ μB.support) (hd : dB b = β) : b = wordB := by
    have hlen := Cslib.BitString.length_of_mem_support_uniformList hb
    change Cslib.BitString.boundedBinaryValue (sp.sB + 1) b = β at hd
    rw [Cslib.BitString.boundedBinaryValue_eq] at hd
    have hval : Cslib.BitString.binaryValue b = β := by
      by_cases hv : Cslib.BitString.binaryValue b < sp.sB + 1
      · rw [Nat.min_eq_right (Nat.le_of_lt hv)] at hd
        exact hd
      · rw [Nat.min_eq_left (Nat.le_of_not_gt hv)] at hd
        omega
    apply Cslib.BitString.binaryValue_injective_of_length_eq
    · rw [hlen, hwordB]
    · simpa [wordB, Cslib.BitString.binaryValue_binaryWord] using hval
  have hAprob : μA.toOuterMeasure {a | dA a = α} ≤
      (1 : ENNReal) / (2 : ENNReal) ^ kA := by
    calc
      _ = μA.toOuterMeasure ({a | dA a = α} ∩ μA.support) := by
        rw [PMF.toOuterMeasure_apply_inter_support]
      _ ≤ μA.toOuterMeasure {wordA} :=
        μA.toOuterMeasure.mono fun a ha => by
          rcases (Set.mem_inter_iff a _ _).mp ha with ⟨hdecode, hsupport⟩
          exact Set.mem_singleton_iff.mpr (hdecodeA a hsupport hdecode)
      _ ≤ (1 : ENNReal) / (2 : ENNReal) ^ kA := by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact Cslib.BitString.uniformList_apply_le kA wordA
  have hBprob : μB.toOuterMeasure {b | dB b = β} ≤
      (1 : ENNReal) / (2 : ENNReal) ^ kB := by
    calc
      _ = μB.toOuterMeasure ({b | dB b = β} ∩ μB.support) := by
        rw [PMF.toOuterMeasure_apply_inter_support]
      _ ≤ μB.toOuterMeasure {wordB} :=
        μB.toOuterMeasure.mono fun b hb => by
          rcases (Set.mem_inter_iff b _ _).mp hb with ⟨hdecode, hsupport⟩
          exact Set.mem_singleton_iff.mpr (hdecodeB b hsupport hdecode)
      _ ≤ (1 : ENNReal) / (2 : ENNReal) ^ kB := by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact Cslib.BitString.uniformList_apply_le kB wordB
  let q := ((1 : ENNReal) / (2 : ENNReal) ^ kA) *
    ((1 : ENNReal) / (2 : ENNReal) ^ kB)
  have hkernelBad (t : sgTS_Trace
      P m C_N n) (ht : t ∈ E) :
      (μKernel t).toOuterMeasure Bad ≤ q := by
    apply Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal μA
      (fun a => μB.map fun b => fill t a b) {a | dA a = α} Bad
    · exact hAprob
    · intro a _ ha
      have hacorrect : dA a = α := by simpa using ha
      have hpre : (fun b => fill t a b) ⁻¹' Bad = {b | dB b = β} := by
        ext b
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [hbad_iff]
        simp [ht, hacorrect]
      rw [PMF.toOuterMeasure_map_apply, hpre]
      exact hBprob
    · intro a _ ha
      have haincorrect : dA a ≠ α := by simpa using ha
      have hpre : (fun b => fill t a b) ⁻¹' Bad = ∅ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_empty_iff_false]
        rw [hbad_iff]
        simp [ht, haincorrect]
      rw [PMF.toOuterMeasure_map_apply, hpre]
      simp
  have hkernelBadZero (t : sgTS_Trace
      P m C_N n) (ht : t ∉ E) : (μKernel t).toOuterMeasure Bad = 0 := by
    have hinner (a : List Bool) :
        (μB.map fun b => fill t a b).toOuterMeasure Bad = 0 := by
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun b => fill t a b) ⁻¹' Bad = ∅ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_empty_iff_false]
        rw [hbad_iff]
        simp [ht]
      rw [hpre]
      simp
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [hinner]
    simp
  have hkernelE (t : sgTS_Trace
      P m C_N n) (ht : t ∈ E) : (μKernel t).toOuterMeasure E = 1 := by
    have hμA : μA.toOuterMeasure Set.univ = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff μA Set.univ).2 (Set.subset_univ _)
    have hinner (a : List Bool) :
        (μB.map fun b => fill t a b).toOuterMeasure E = 1 := by
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun b => fill t a b) ⁻¹' E = Set.univ := by
        ext b
        simp [hEfill, ht]
      rw [hpre]
      exact (PMF.toOuterMeasure_apply_eq_one_iff μB Set.univ).2 (Set.subset_univ _)
    have hlow := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal μA
      (fun a => μB.map fun b => fill t a b) Set.univ E le_rfl
      (fun a _ _ => by rw [hinner])
    have hlow' : (1 : ENNReal) ≤ (μKernel t).toOuterMeasure E := by
      rw [← hμA]
      simpa only [mul_one, μKernel] using hlow
    have hupper : (μKernel t).toOuterMeasure E ≤ 1 := by
      calc
        _ ≤ (μKernel t).toOuterMeasure Set.univ :=
          (μKernel t).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff (μKernel t) Set.univ).2
          (Set.subset_univ _)
    exact le_antisymm hupper hlow'
  have hbadMass :
      (μTrace.toOuterMeasure Bad) ≤ μBase.toOuterMeasure E * q := by
    rw [hLaw]
    exact Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal μBase μKernel E Bad
      le_rfl (fun t _ ht => hkernelBad t ht) (fun t _ ht => hkernelBadZero t ht)
  have hgoodMass : μBase.toOuterMeasure E ≤ μTrace.toOuterMeasure E := by
    rw [hLaw]
    have h := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal μBase μKernel E E
      le_rfl (fun t _ ht => by rw [hkernelE t ht])
    simpa only [mul_one] using h
  have hqreal : q.toReal =
      (1 / (2 : ℝ) ^ kA) * (1 / (2 : ℝ) ^ kB) := by
    simp [q, ENNReal.toReal_mul]
  have hRA : (sp.RA : ℝ) = (2 : ℝ) ^ kA := by
    simp [sp, shadowParams, kA, Cslib.Probability.dyadicSize]
  have hRB : (sp.RB : ℝ) = (2 : ℝ) ^ kB := by
    simp [sp, shadowParams, kB, Cslib.Probability.dyadicSize]
  have hcoeff : q.toReal = 1 / ((sp.RA : ℝ) * sp.RB) := by
    rw [hqreal, hRA, hRB]
    ring
  have hfactor_nonneg : 0 ≤ (1 / ((sp.RA : ℝ) * sp.RB)) := by
    have hRApos : 0 < (sp.RA : ℝ) := by
      change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
    have hRBpos : 0 < (sp.RB : ℝ) := by
      change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
    exact le_of_lt (div_pos one_pos (mul_pos hRApos hRBpos))
  have htop : μBase.toOuterMeasure E * q ≠ ⊤ :=
    ENNReal.mul_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top μBase E)
      (by
        change ((1 : ENNReal) / (2 : ENNReal) ^ kA) *
          ((1 : ENNReal) / (2 : ENNReal) ^ kB) ≠ ⊤
        exact ENNReal.mul_ne_top
          (ENNReal.div_ne_top ENNReal.one_ne_top (by simp))
          (ENNReal.div_ne_top ENNReal.one_ne_top (by simp)) )
  calc
    _ ≤ (μBase.toOuterMeasure E).toReal * q.toReal := by
      have h := ENNReal.toReal_mono htop hbadMass
      simpa only [ENNReal.toReal_mul] using h
    _ = (1 / ((sp.RA : ℝ) * sp.RB)) * (μBase.toOuterMeasure E).toReal := by
      rw [hcoeff]
      ring
    _ ≤ (1 / ((sp.RA : ℝ) * sp.RB)) * (μTrace.toOuterMeasure E).toReal :=
      mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μTrace E) hgoodMass)
        hfactor_nonneg

/-- On the explicit coin-and-hash trace, correct length guesses and preimage witnesses fail the
common mode with probability at most five times the transcript's disagreement mass, scaled by the
two dyadic guess probabilities. -/
private theorem sgC
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool) :
    ∃ mode : List Bool,
      ((sgTS_traceLaw
        P m C_N n).toOuterMeasure
        {t | sgTS_traceModeBad
          P m C_N n π mode t}).toReal ≤
        (5 / (((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB)) *
          ((((P.aliceCoins (shadowParams P m C_N n).κ π ×ˢ
              P.bobCoins (shadowParams P m C_N n).κ π).filter
                fun ab => P.aliceKeyOf (shadowParams P m C_N n).κ π ab.1 ≠
                  P.bobKeyOf (shadowParams P m C_N n).κ π ab.2).card : ℝ) /
            2 ^ (P.coinsA (shadowParams P m C_N n).κ +
              P.coinsB (shadowParams P m C_N n).κ)) := by
  classical
  let sp := shadowParams P m C_N n
  obtain ⟨mode, hunscaled⟩ :=
    sgU
      (P := P) (m := m) (C_N := C_N) (n := n) π
  have hscaled :=
    mode_bad_mass_of_length_guesses
      (P := P) (m := m) (C_N := C_N) (n := n) π mode
  have hRApos : 0 < (sp.RA : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
  have hRBpos : 0 < (sp.RB : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
  have hnonneg : 0 ≤ (1 / ((sp.RA : ℝ) * sp.RB)) :=
    le_of_lt (div_pos one_pos (mul_pos hRApos hRBpos))
  let badCard : ℝ :=
    (((P.aliceCoins sp.κ π ×ˢ P.bobCoins sp.κ π).filter
      fun ab => P.aliceKeyOf sp.κ π ab.1 ≠ P.bobKeyOf sp.κ π ab.2).card : ℝ)
  let coinDenom : ℝ := 2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)
  refine ⟨mode, ?_⟩
  have hscaled' := by simpa only [sp] using hscaled
  have hunscaled' :
      ((sgTS_traceLaw
        P m C_N n).toOuterMeasure
        {t | let A := P.aliceCoins sp.κ π
          let B := P.bobCoins sp.κ π
          let α := Nat.log 2 A.card
          let β := Nat.log 2 B.card
          t.o.transcript = π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
            ∃ a' b',
              Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
              Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
              (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
                P.bobKeyOf sp.κ π b' ≠ mode)}).toReal ≤ 5 * (badCard / coinDenom) := by
    simpa [sp, badCard, coinDenom] using hunscaled
  calc
    _ ≤ (1 / ((sp.RA : ℝ) * sp.RB)) *
        ((sgTS_traceLaw
          P m C_N n).toOuterMeasure
          {t | let A := P.aliceCoins sp.κ π
            let B := P.bobCoins sp.κ π
            let α := Nat.log 2 A.card
            let β := Nat.log 2 B.card
            t.o.transcript = π ∧ α ≤ sp.sA ∧ β ≤ sp.sB ∧
              ∃ a' b',
                Cslib.Kolmogorov.firstHashPreimage A α t.h (t.wRaw.take α) = some a' ∧
                Cslib.Kolmogorov.firstHashPreimage B β t.g (t.vRaw.take β) = some b' ∧
                (t.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
                  P.bobKeyOf sp.κ π b' ≠ mode)}).toReal := hscaled'
    _ ≤ (1 / ((sp.RA : ℝ) * sp.RB)) * (5 * (badCard / coinDenom)) :=
      mul_le_mul_of_nonneg_left hunscaled' hnonneg
    _ = (5 / ((sp.RA : ℝ) * sp.RB)) * (badCard / coinDenom) := by ring

/-- Support and transcript injectivity identify every bad output witness with the sampled hash
preimages, and failure of the candidate forces at least one of the three keys to differ from any
fixed common mode. -/
private theorem trace_witness_implies_mode_bad
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} {π mode : List Bool}
    {t : sgTS_Trace
      P m C_N n}
    (ht : t ∈ (sgTS_traceLaw
      P m C_N n).support)
    (hout : sgTS_traceOutput
      P m C_N n t ∈
      sgML_badAtTranscript
          P m C_N n π) :
    sgTS_traceModeBad
      P m C_N n π mode t := by
  classical
  let sp := shadowParams P m C_N n
  let trace := t
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) t.αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) t.βBits
  change t ∈ (PMF.bind (P.toKeyExchange.execute sp.κ) (fun o => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨o, ho, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList (sp.ℓ * sp.keyL))
    (fun masksFlat => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨masksFlat, hMasks, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList sp.ℓ)
    (fun u => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨u, hu, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1))
    (fun αBits => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨αBits, hαBits, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1))
    (fun βBits => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨βBits, hβBits, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList (sp.sA ^ 2))
    (fun h => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨h, hh, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList sp.sA)
    (fun wRaw => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨wRaw, hwRaw, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList (sp.sB ^ 2))
    (fun g => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨g, hg, ht⟩
  change t ∈ (PMF.bind (Cslib.BitString.uniformList sp.sB)
    (fun vRaw => _)).support at ht
  rw [PMF.mem_support_bind_iff] at ht
  rcases ht with ⟨vRaw, hvRaw, ht⟩
  change t ∈ (PMF.pure _).support at ht
  rw [PMF.mem_support_pure_iff] at ht
  cases ht
  change sgTS_traceOutput
      P m C_N n trace ∈
    sgML_badAtTranscript
      P m C_N n π at hout
  rcases hout with ⟨hwitness, hnotCandidate⟩
  change (sgTS_traceOutput
      P m C_N n trace).accepted = true ∧
    ∃ (a' : Fin sp.sA → Bool) (b' : Fin sp.sB → Bool) (αw βw : ℕ)
      (hw gw mfW zW : List Bool),
      a' ∈ P.aliceCoins sp.κ π ∧ b' ∈ P.bobCoins sp.κ π ∧
      αw ≤ sp.sA ∧ βw ≤ sp.sB ∧ hw.length = sp.sA ^ 2 ∧
      gw.length = sp.sB ^ 2 ∧ mfW.length = sp.ℓ * sp.keyL ∧
      (sgTS_traceOutput
        P m C_N n trace).inst =
        (buildShadowTranscript sp hw
          (Cslib.BitString.LinearHash.wordHash αw hw (List.ofFn a')) mfW gw
          (Cslib.BitString.LinearHash.wordHash βw gw (List.ofFn b')) π, zW, zW) ∧
      αw = Nat.log 2 (P.aliceCoins sp.κ π).card ∧
      βw = Nat.log 2 (P.bobCoins sp.κ π).card ∧
      Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) αw hw
        (Cslib.BitString.LinearHash.wordHash αw hw (List.ofFn a')) = some a' ∧
      Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) βw gw
        (Cslib.BitString.LinearHash.wordHash βw gw (List.ofFn b')) = some b' at hwitness
  rcases hwitness with ⟨haccepted, a', b', αw, βw, hw, gw, mfW, zW,
    haW, hbW, hαW, hβW, hhW, hgW, hmfW, hinst, hαeqW, hβeqW, hfirstAW, hfirstBW⟩
  have hrange : α ≤ sp.sA ∧ β ≤ sp.sB := by
    change decide (α ≤ sp.sA ∧ β ≤ sp.sB) = true at haccepted
    exact of_decide_eq_true haccepted
  have hhLen := Cslib.BitString.length_of_mem_support_uniformList hh
  have hMasksLen := Cslib.BitString.length_of_mem_support_uniformList hMasks
  have hgLen := Cslib.BitString.length_of_mem_support_uniformList hg
  have hwRawLen := Cslib.BitString.length_of_mem_support_uniformList hwRaw
  have hvRawLen := Cslib.BitString.length_of_mem_support_uniformList hvRaw
  have hblockW : (wRaw.take α).length ≤ sp.sA :=
    (List.length_take_le _ _).trans hrange.1
  have hblockV : (vRaw.take β).length ≤ sp.sB :=
    (List.length_take_le _ _).trans hrange.2
  have hlenA : sp.lenA = sp.sA ^ 2 + (sp.sA + 1) + sp.ℓ * sp.keyL := by
    simp [sp, shadowParams, pow_two]
  have hlenB : sp.lenB = sp.sB ^ 2 + (sp.sB + 1) := by
    simp [sp, shadowParams, pow_two]
  have hM : sp.lenA ≤ sp.M ∧ sp.lenB ≤ sp.M :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  have hinstFirst := congrArg Prod.fst hinst
  change buildShadowTranscript sp trace.h (trace.wRaw.take α) trace.masksFlat trace.g
      (trace.vRaw.take β) trace.o.transcript =
    buildShadowTranscript sp hw
      (Cslib.BitString.LinearHash.wordHash αw hw (List.ofFn a')) mfW gw
      (Cslib.BitString.LinearHash.wordHash βw gw (List.ofFn b')) π at hinstFirst
  have hinj := buildShadowTranscript_injective sp hhLen hblockW hMasksLen hgLen hblockV
    hhW (by rw [Cslib.BitString.LinearHash.length_wordHash]; exact hαW) hmfW hgW
    (by rw [Cslib.BitString.LinearHash.length_wordHash]; exact hβW)
    hlenA hlenB hM hinstFirst
  rcases hinj with ⟨hhEq, hwEq, hmfEq, hgEq, hvEq, hπEq⟩
  have hαEq : α = αw := by
    have h := congrArg List.length hwEq
    rw [List.length_take, hwRawLen, Nat.min_eq_left hrange.1] at h
    rw [Cslib.BitString.LinearHash.length_wordHash] at h
    exact h
  have hβEq : β = βw := by
    have h := congrArg List.length hvEq
    rw [List.length_take, hvRawLen, Nat.min_eq_left hrange.2] at h
    rw [Cslib.BitString.LinearHash.length_wordHash] at h
    exact h
  have hfirstATrace :
      Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) α trace.h
        (trace.wRaw.take α) = some a' := by
    change Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) α h
      (wRaw.take α) = some a'
    rw [hhEq, hwEq, hαEq]
    exact hfirstAW
  have hfirstBTrace :
      Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) β trace.g
        (trace.vRaw.take β) = some b' := by
    change Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) β g
      (vRaw.take β) = some b'
    rw [hgEq, hvEq, hβEq]
    exact hfirstBW
  have hαLog : α = Nat.log 2 (P.aliceCoins sp.κ π).card := hαEq.trans hαeqW
  have hβLog : β = Nat.log 2 (P.bobCoins sp.κ π).card := hβEq.trans hβeqW
  have hkeysBad :
      trace.o.aliceKey ≠ mode ∨ P.aliceKeyOf sp.κ π a' ≠ mode ∨
        P.bobKeyOf sp.κ π b' ≠ mode := by
    by_contra hbad
    have hAlice : trace.o.aliceKey = mode := by
      by_contra hne
      exact hbad (Or.inl hne)
    have hKeyA : P.aliceKeyOf sp.κ π a' = mode := by
      by_contra hne
      exact hbad (Or.inr (Or.inl hne))
    have hKeyB : P.bobKeyOf sp.κ π b' = mode := by
      by_contra hne
      exact hbad (Or.inr (Or.inr hne))
    have houtcome :=
      (P.outcome_mem_rect_iff sp.κ π a' b').2 haW hbW
    have hOutcomeA :
        (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1 =
          P.aliceKeyOf sp.κ π a' := by
      exact congrArg (fun x : Triple => x.2.1) houtcome
    have hOutcomeB :
        (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2 =
          P.bobKeyOf sp.κ π b' := by
      exact congrArg (fun x : Triple => x.2.2) houtcome
    have hkeyEq :
        (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1 =
          (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2 := by
      calc
        _ = P.aliceKeyOf sp.κ π a' := hOutcomeA
        _ = mode := hKeyA
        _ = P.bobKeyOf sp.κ π b' := hKeyB.symm
        _ = _ := hOutcomeB.symm
    have hz : zW =
        Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
            (Cslib.BitString.listRows sp.ℓ sp.keyL mfW) ++
          List.replicate (n - sp.ℓ) false := by
      have hproj := congrArg (fun x : Triple => x.2.1) hinst
      change Cslib.Crypto.glBits trace.o.aliceKey
          (Cslib.BitString.listRows sp.ℓ sp.keyL trace.masksFlat) ++
            List.replicate (n - sp.ℓ) false = zW at hproj
      calc
        zW = Cslib.Crypto.glBits trace.o.aliceKey
              (Cslib.BitString.listRows sp.ℓ sp.keyL trace.masksFlat) ++
                List.replicate (n - sp.ℓ) false := hproj.symm
        _ = Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows sp.ℓ sp.keyL mfW) ++
                List.replicate (n - sp.ℓ) false := by
          have hkey : trace.o.aliceKey =
              (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1 := by
            calc
              trace.o.aliceKey = mode := hAlice
              _ = P.aliceKeyOf sp.κ π a' := hKeyA.symm
              _ = _ := hOutcomeA.symm
          have hgl : Cslib.Crypto.glBits trace.o.aliceKey
                (Cslib.BitString.listRows sp.ℓ sp.keyL trace.masksFlat) =
              Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
                (Cslib.BitString.listRows sp.ℓ sp.keyL mfW) := by
            calc
              _ = Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
                    (Cslib.BitString.listRows sp.ℓ sp.keyL trace.masksFlat) :=
                congrArg (fun k : List Bool => Cslib.Crypto.glBits k
                  (Cslib.BitString.listRows sp.ℓ sp.keyL trace.masksFlat)) hkey
              _ = _ := congrArg (fun mf : List Bool => Cslib.Crypto.glBits
                (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
                (Cslib.BitString.listRows sp.ℓ sp.keyL mf)) hmfEq
          exact congrArg (fun z : List Bool => z ++ List.replicate (n - sp.ℓ) false) hgl
    have hinstCandidate :
        (sgTS_traceOutput
          P m C_N n trace).inst =
          (buildShadowTranscript sp hw
            (Cslib.BitString.LinearHash.wordHash αw hw (List.ofFn a')) mfW gw
            (Cslib.BitString.LinearHash.wordHash βw gw (List.ofFn b')) π,
            Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
                (Cslib.BitString.listRows sp.ℓ sp.keyL mfW) ++
              List.replicate (n - sp.ℓ) false,
            Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
                (Cslib.BitString.listRows sp.ℓ sp.keyL mfW) ++
              List.replicate (n - sp.ℓ) false) := by
      calc
        _ = (buildShadowTranscript sp hw
              (Cslib.BitString.LinearHash.wordHash αw hw (List.ofFn a')) mfW gw
              (Cslib.BitString.LinearHash.wordHash βw gw (List.ofFn b')) π, zW, zW) := hinst
        _ = _ := by rw [hz]
    have hCandidate : shadowReal_good_prob_ge_candidate P m C_N n
        (sgTS_traceOutput
          P m C_N n trace) := by
      refine ⟨haccepted, π, a', b', αw, βw, hw, gw, mfW, ?_⟩
      refine ⟨?_, hαeqW, hβeqW, hfirstAW, hfirstBW⟩
      exact ⟨haW, hbW, hαW, hβW, hhW, hgW, hmfW, hkeyEq, hinstCandidate⟩
    exact hnotCandidate hCandidate
  dsimp [sgTS_traceModeBad]
  exact ⟨hπEq, hrange.1, hrange.2, hαLog, hβLog, a', b', hfirstATrace,
    hfirstBTrace, hkeysBad⟩

/-- For one fixed inner
transcript, the common-mode estimate bounds bad hash-preimage witnesses by five times that
transcript's disagreement mass, multiplied by the probability of the two correct length guesses.
-/
private theorem sgTS
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} (π : List Bool) :
    ((shadowRealExperiment P m C_N n).toOuterMeasure
      (sgML_badAtTranscript
        P m C_N n π)).toReal ≤
      (5 / (((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB)) *
        ((((P.aliceCoins (shadowParams P m C_N n).κ π ×ˢ
            P.bobCoins (shadowParams P m C_N n).κ π).filter
              fun ab => P.aliceKeyOf (shadowParams P m C_N n).κ π ab.1 ≠
                P.bobKeyOf (shadowParams P m C_N n).κ π ab.2).card : ℝ) /
          2 ^ (P.coinsA (shadowParams P m C_N n).κ +
            P.coinsB (shadowParams P m C_N n).κ)) := by
  classical
  let law :=
    sgTS_traceLaw
      P m C_N n
  let outFn :=
    sgTS_traceOutput
      P m C_N n
  let bad := sgML_badAtTranscript
    P m C_N n π
  obtain ⟨mode, hmode⟩ :=
    sgC
      (P := P) (m := m) (C_N := C_N) (n := n) π
  let modeBad := {t | sgTS_traceModeBad
    P m C_N n π mode t}
  have hmap : law.map outFn = shadowRealExperiment P m C_N n := by
    simpa [law, outFn] using
      (sgTS_traceLaw_map_traceOutput
        P m C_N n)
  have hcover : ({t | outFn t ∈ bad} ∩ law.support) ⊆ modeBad := by
    intro t ht
    exact trace_witness_implies_mode_bad
      ht.2 ht.1
  have hmono : law.toOuterMeasure {t | outFn t ∈ bad} ≤ law.toOuterMeasure modeBad :=
    PMF.toOuterMeasure_mono law hcover
  have hreal : (law.toOuterMeasure {t | outFn t ∈ bad}).toReal ≤
      (law.toOuterMeasure modeBad).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top law modeBad) hmono
  have hmass :
      ((shadowRealExperiment P m C_N n).toOuterMeasure bad).toReal ≤
        (law.toOuterMeasure modeBad).toReal := by
    calc
      _ = (law.toOuterMeasure {t | outFn t ∈ bad}).toReal := by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
        rfl
      _ ≤ _ := hreal
  have hresult :
      ((shadowRealExperiment P m C_N n).toOuterMeasure bad).toReal ≤
        (5 / (((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB)) *
          ((((P.aliceCoins (shadowParams P m C_N n).κ π ×ˢ
              P.bobCoins (shadowParams P m C_N n).κ π).filter
                fun ab => P.aliceKeyOf (shadowParams P m C_N n).κ π ab.1 ≠
                  P.bobKeyOf (shadowParams P m C_N n).κ π ab.2).card : ℝ) /
            2 ^ (P.coinsA (shadowParams P m C_N n).κ +
              P.coinsB (shadowParams P m C_N n).κ)) := hmass.trans hmode
  simpa [bad] using hresult

/-- Conditioned on the correct length guesses,
the common-mode lemma bounds the mass of preimage-witness outcomes that do not certify the full
candidate by `1 / (16 * RA * RB)`. -/
private theorem sgML
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ}
    (hdis : P.toKeyExchange.disagreement (shadowParams P m C_N n).κ ≤ 1 / 80) :
    ((shadowRealExperiment P m C_N n).toOuterMeasure
      {out | (out.accepted = true ∧
        ∃ (π : List Bool) (a' : Fin (shadowParams P m C_N n).sA → Bool)
          (b' : Fin (shadowParams P m C_N n).sB → Bool) (α β : ℕ)
          (h g masksFlat z : List Bool),
          a' ∈ P.aliceCoins (shadowParams P m C_N n).κ π ∧
          b' ∈ P.bobCoins (shadowParams P m C_N n).κ π ∧
          α ≤ (shadowParams P m C_N n).sA ∧ β ≤ (shadowParams P m C_N n).sB ∧
          h.length = (shadowParams P m C_N n).sA ^ 2 ∧
          g.length = (shadowParams P m C_N n).sB ^ 2 ∧
          masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL ∧
          out.inst =
            (buildShadowTranscript (shadowParams P m C_N n) h
              (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
              (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π, z, z) ∧
          α = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card ∧
          β = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card ∧
          Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins (shadowParams P m C_N n).κ π) α h
            (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
          Cslib.Kolmogorov.firstHashPreimage (P.bobCoins (shadowParams P m C_N n).κ π) β g
            (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'
        ) ∧ ¬ shadowReal_good_prob_ge_candidate P m C_N n out}).toReal ≤
      1 / (16 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) := by
  classical
  let sp := shadowParams P m C_N n
  let μ := shadowRealExperiment P m C_N n
  let B : Set ShadowOutcome := {out | (out.accepted = true ∧
    ∃ (π : List Bool) (a' : Fin sp.sA → Bool) (b' : Fin sp.sB → Bool) (α β : ℕ)
      (h g masksFlat z : List Bool),
      a' ∈ P.aliceCoins sp.κ π ∧ b' ∈ P.bobCoins sp.κ π ∧
      α ≤ sp.sA ∧ β ≤ sp.sB ∧ h.length = sp.sA ^ 2 ∧ g.length = sp.sB ^ 2 ∧
      masksFlat.length = sp.ℓ * sp.keyL ∧
      out.inst =
        (buildShadowTranscript sp h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a'))
          masksFlat g (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π, z, z) ∧
      α = Nat.log 2 (P.aliceCoins sp.κ π).card ∧
      β = Nat.log 2 (P.bobCoins sp.κ π).card ∧
      Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) α h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
      Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) β g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b') ∧
      ¬ shadowReal_good_prob_ge_candidate P m C_N n out}
  let T := sgML_supportedTranscripts
    P sp.κ
  let F := fun π : List Bool =>
    sgML_badAtTranscript
      P m C_N n π
  have hcover : B ∩ μ.support ⊆ ⋃ π ∈ T, F π := by
    intro out hout
    rcases hout.1 with ⟨⟨hacc, π, a', b', α, β, h, g, masksFlat, z,
      ha, hb, hα, hβ, hh, hg, hmf, hinst, hαeq, hβeq, hfirstA, hfirstB⟩, hnotC⟩
    have hwitness : out ∈
        sgML_witnessAtTranscript
          P m C_N n π := by
      refine ⟨hacc, ?_⟩
      exact ⟨a', b', α, β, h, g, masksFlat, z, ha, hb, hα, hβ, hh, hg, hmf, hinst,
        hαeq, hβeq, hfirstA, hfirstB⟩
    have hπ : π ∈ T := by
      simpa [T] using
        (witness_transcript_mem_supported
          hout.2 hwitness)
    have hbad : out ∈ F π := by
      exact ⟨hwitness, hnotC⟩
    exact Set.mem_iUnion₂.mpr ⟨π, hπ, hbad⟩
  have hmeasure : (μ.toOuterMeasure B).toReal ≤
      (μ.toOuterMeasure (⋃ π ∈ T, F π)).toReal := by
    have hmono : μ.toOuterMeasure B ≤ μ.toOuterMeasure (⋃ π ∈ T, F π) :=
      PMF.toOuterMeasure_mono μ hcover
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _) hmono
  have hunion : (μ.toOuterMeasure (⋃ π ∈ T, F π)).toReal ≤
      ∑ π ∈ T, (μ.toOuterMeasure (F π)).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ T F
  have hlocal (π : List Bool) (hπ : π ∈ T) :
      (μ.toOuterMeasure (F π)).toReal ≤
        (5 / ((sp.RA : ℝ) * sp.RB)) *
          ((((P.aliceCoins sp.κ π ×ˢ P.bobCoins sp.κ π).filter
              fun ab => P.aliceKeyOf sp.κ π ab.1 ≠ P.bobKeyOf sp.κ π ab.2).card : ℝ) /
            2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) := by
    simpa [F, μ] using
      (sgTS
        (P := P) (m := m) (C_N := C_N) (n := n) π)
  have hsum :
      (∑ π ∈ T, (μ.toOuterMeasure (F π)).toReal) ≤
        (5 / ((sp.RA : ℝ) * sp.RB)) * (P.toKeyExchange.disagreement sp.κ).toReal := by
    calc
      (∑ π ∈ T, (μ.toOuterMeasure (F π)).toReal) ≤
          ∑ π ∈ T, (5 / ((sp.RA : ℝ) * sp.RB)) *
            ((((P.aliceCoins sp.κ π ×ˢ P.bobCoins sp.κ π).filter
                fun ab => P.aliceKeyOf sp.κ π ab.1 ≠ P.bobKeyOf sp.κ π ab.2).card : ℝ) /
              2 ^ (P.coinsA sp.κ + P.coinsB sp.κ)) := by
        exact Finset.sum_le_sum fun π hπ => hlocal π hπ
      _ = (5 / ((sp.RA : ℝ) * sp.RB)) *
          (P.toKeyExchange.disagreement sp.κ).toReal := by
        simp only [T,
          sgML_supportedTranscripts]
        rw [← Finset.mul_sum, Cslib.Crypto.MachineProtocol.disagreement_eq_sum_rect]
  have hdisReal : (P.toKeyExchange.disagreement sp.κ).toReal ≤ (1 / 80 : ℝ) := by
    have h := ENNReal.toReal_mono (by norm_num : (1 / 80 : ENNReal) ≠ ⊤) hdis
    simpa using h
  have hRApos : 0 < (sp.RA : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
  have hRBpos : 0 < (sp.RB : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
  have hRpos : 0 < (sp.RA : ℝ) * sp.RB := mul_pos hRApos hRBpos
  have hnumeric :
      (5 / ((sp.RA : ℝ) * sp.RB)) * (P.toKeyExchange.disagreement sp.κ).toReal ≤
        1 / (16 * (sp.RA : ℝ) * sp.RB) := by
    calc
      _ ≤ (5 / ((sp.RA : ℝ) * sp.RB)) * (1 / 80 : ℝ) :=
        mul_le_mul_of_nonneg_left hdisReal (by positivity)
      _ = 1 / (16 * (sp.RA : ℝ) * sp.RB) := by
        field_simp; ring
  have hresult : (μ.toOuterMeasure B).toReal ≤
      1 / (16 * (sp.RA : ℝ) * sp.RB) := hmeasure.trans (hunion.trans (hsum.trans hnumeric))
  simpa [B, μ, sp] using hresult

/-- After the guess-length, hash-preimage and common-mode estimates, the canonical-witness event has
mass at least `3 / (16 RA RB)`. -/
private theorem sgCW
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ}
    (hdis : P.toKeyExchange.disagreement (shadowParams P m C_N n).κ ≤ 1 / 80) :
    3 / (16 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) ≤
      ((shadowRealExperiment P m C_N n).toOuterMeasure
        {out | shadowReal_good_prob_ge_candidate P m C_N n out}).toReal := by
  classical
  let sp := shadowParams P m C_N n
  let μ := shadowRealExperiment P m C_N n
  let C : Set ShadowOutcome := {out | shadowReal_good_prob_ge_candidate P m C_N n out}
  let E : Set ShadowOutcome :=
    {out | out.accepted = true ∧
      ∃ (π : List Bool) (a' : Fin sp.sA → Bool) (b' : Fin sp.sB → Bool) (α β : ℕ)
        (h g masksFlat z : List Bool),
        a' ∈ P.aliceCoins sp.κ π ∧ b' ∈ P.bobCoins sp.κ π ∧
        α ≤ sp.sA ∧ β ≤ sp.sB ∧ h.length = sp.sA ^ 2 ∧ g.length = sp.sB ^ 2 ∧
        masksFlat.length = sp.ℓ * sp.keyL ∧
        out.inst =
          (buildShadowTranscript sp h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a'))
            masksFlat g (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π, z, z) ∧
        α = Nat.log 2 (P.aliceCoins sp.κ π).card ∧ β = Nat.log 2 (P.bobCoins sp.κ π).card ∧
        Cslib.Kolmogorov.firstHashPreimage (P.aliceCoins sp.κ π) α h
          (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) = some a' ∧
        Cslib.Kolmogorov.firstHashPreimage (P.bobCoins sp.κ π) β g
          (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) = some b'}
  let B : Set ShadowOutcome := {out | out ∈ E ∧ out ∉ C}
  have hmassE : 1 / (4 * (sp.RA : ℝ) * sp.RB) ≤ (μ.toOuterMeasure E).toReal := by
    simpa [E, μ, sp] using
      (sgHW
        (P := P) (m := m) (C_N := C_N) (n := n))
  have hmassB : (μ.toOuterMeasure B).toReal ≤
      1 / (16 * (sp.RA : ℝ) * sp.RB) := by
    simpa [B, E, C, μ, sp] using
      (sgML
        (P := P) (m := m) (C_N := C_N) (n := n) hdis)
  have hcover : ∀ out ∈ E, out ∈ C ∨ out ∈ B := by
    intro out hout
    by_cases hC : out ∈ C
    · exact Or.inl hC
    · exact Or.inr ⟨hout, hC⟩
  have hsum : (μ.toOuterMeasure E).toReal ≤
      (μ.toOuterMeasure C).toReal + (μ.toOuterMeasure B).toReal := by
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono (s₁ := E) (s₂ := C ∪ B) hcover)).trans ?_
    exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le C B)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ C)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ B)
  have hRApos : 0 < (sp.RA : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
  have hRBpos : 0 < (sp.RB : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
  have hconst :
      3 / (16 * (sp.RA : ℝ) * sp.RB) + 1 / (16 * (sp.RA : ℝ) * sp.RB) =
        1 / (4 * (sp.RA : ℝ) * sp.RB) := by
    have hden : 16 * (sp.RA : ℝ) * sp.RB ≠ 0 := by positivity
    field_simp
    ring
  have hresult : 3 / (16 * (sp.RA : ℝ) * sp.RB) ≤ (μ.toOuterMeasure C).toReal := by
    linarith
  simpa [C, μ, sp] using hresult

/-- Transcript incompressibility loses at most `1 / (16 RA RB)` mass from the canonical-witness
event. -/
private theorem shadowReal_good_prob_low_complexity_loss
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) (m C_N : ℕ) :
    ∀ n : ℕ, let sp := shadowParams P m C_N n
    ((shadowRealExperiment P m C_N n).toOuterMeasure
      {out | shadowReal_good_prob_ge_candidate P m C_N n out ∧
        ¬ (((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain out.inst.1)}).toReal ≤
      1 / (16 * (sp.RA : ℝ) * sp.RB) := by
  intro n
  dsimp only
  classical
  let sp := shadowParams P m C_N n
  let μ := samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
    (shadowSamplerCoins P m C_N) n
  let S : Set (List Bool) := {y | ∃ (π h w masksFlat g v : List Bool),
    (P.aliceCoins sp.κ π).Nonempty ∧ (P.bobCoins sp.κ π).Nonempty ∧
    w.length = Nat.log 2 (P.aliceCoins sp.κ π).card ∧
    v.length = Nat.log 2 (P.bobCoins sp.κ π).card ∧
    h.length = sp.sA ^ 2 ∧ g.length = sp.sB ^ 2 ∧
    masksFlat.length = sp.ℓ * sp.keyL ∧
    y = buildShadowTranscript sp h w masksFlat g v π}
  let E : Set ShadowOutcome := {out |
    shadowReal_good_prob_ge_candidate P m C_N n out ∧
      ¬ (((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain out.inst.1)}
  let F : Set (List Bool) := {y ∈ S | plain y < ((sp.N₀ - 6 : ℕ) : ℕ∞)}
  by_cases hN : 6 ≤ sp.N₀
  · have hpoint : ∀ y ∈ S, (μ y).toReal ≤
        4 / ((sp.RA : ℝ) * sp.RB) * (2 : ℝ)⁻¹ ^ sp.N₀ := by
      intro y hy
      rcases hy with ⟨π, h, w, masksFlat, g, v, hA, hB, hw, hv, hh, hg, hmf, rfl⟩
      exact samplerLaw_shadowTranscriptSampler_le hT hA hB hw hv hh hg hmf
    have hmap : (shadowRealExperiment P m C_N n).map
        (fun out => if out.accepted then out.inst.1 else []) = μ := by
      simpa [shadowRealExperiment, μ] using
        (map_shadowExperiment_eq_samplerLaw hT m C_N n true)
    have hcover : ∀ out ∈ E,
        (if out.accepted then out.inst.1 else []) ∈ F := by
      intro out hout
      rcases hout with ⟨hcand, hlow⟩
      rcases hcand with ⟨hacc, π, a', b', α, β, h, g, masksFlat, hbase,
        hα, hβ, hpreA, hpreB⟩
      rcases hbase with ⟨ha, hb, hαle, hβle, hh, hg, hmf, hkeys, hout⟩
      have hA : (P.aliceCoins sp.κ π).Nonempty := ⟨a', ha⟩
      have hB : (P.bobCoins sp.κ π).Nonempty := ⟨b', hb⟩
      have hw : (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')).length =
          Nat.log 2 (P.aliceCoins sp.κ π).card := by
        rw [Cslib.BitString.LinearHash.length_wordHash, hα]
      have hv : (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')).length =
          Nat.log 2 (P.bobCoins sp.κ π).card := by
        rw [Cslib.BitString.LinearHash.length_wordHash, hβ]
      have hS : out.inst.1 ∈ S := by
        refine ⟨π, h, Cslib.BitString.LinearHash.wordHash α h (List.ofFn a'),
          masksFlat, g, Cslib.BitString.LinearHash.wordHash β g (List.ofFn b'),
          hA, hB, hw, hv, hh, hg, hmf, ?_⟩
        exact congrArg Prod.fst hout
      have hplain : plain out.inst.1 < ((sp.N₀ - 6 : ℕ) : ℕ∞) :=
        lt_of_not_ge hlow
      simpa [F, hacc] using (show out.inst.1 ∈ S ∧
          plain out.inst.1 < ((sp.N₀ - 6 : ℕ) : ℕ∞) from ⟨hS, hplain⟩)
    have hE : (shadowRealExperiment P m C_N n).toOuterMeasure E ≤
        (shadowRealExperiment P m C_N n).toOuterMeasure
          ((fun out => if out.accepted then out.inst.1 else []) ⁻¹' F) :=
      (shadowRealExperiment P m C_N n).toOuterMeasure.mono hcover
    have hmassMap : ((shadowRealExperiment P m C_N n).map
        (fun out => if out.accepted then out.inst.1 else [])).toOuterMeasure F =
          μ.toOuterMeasure F := by rw [hmap]
    have hmass : ((shadowRealExperiment P m C_N n).toOuterMeasure E).toReal ≤
        (μ.toOuterMeasure F).toReal := by
      calc
        _ ≤ ((shadowRealExperiment P m C_N n).toOuterMeasure
            ((fun out => if out.accepted then out.inst.1 else []) ⁻¹' F)).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _ ) hE
        _ = (μ.toOuterMeasure F).toReal := by
          rw [← hmassMap, PMF.toOuterMeasure_map_apply]
    let r := sp.N₀ - 6
    let low : Set (List Bool) := {y | plain y < (r : ℕ∞)}
    have hlow : low.encard < 2 ^ r := by
      simpa [low, plain] using
        (DescriptionMethod.universalTM.encard_setOf_ecomplexity_lt r)
    have hlowFinite : low.Finite :=
      (Set.encard_lt_top_iff).mp (hlow.trans (ENat.natCast_lt_top _))
    let T := hlowFinite.toFinset.filter fun y => y ∈ S
    have hlowCard : hlowFinite.toFinset.card < 2 ^ r := by
      exact_mod_cast (show (hlowFinite.toFinset.card : ℕ∞) < 2 ^ r by
        rw [← hlowFinite.encard_eq_coe_toFinset_card]
        exact hlow)
    have hTcard : T.card ≤ 2 ^ r :=
      (Finset.card_filter_le _ _).trans hlowCard.le
    have hsub : ∀ y ∈ F, ∃ z ∈ T, y ∈ ({z} : Set (List Bool)) := by
      intro y hy
      have hyLow : y ∈ low := by
        simpa [low, r] using hy.2
      exact ⟨y, Finset.mem_filter.mpr ⟨hlowFinite.mem_toFinset.mpr hyLow, hy.1⟩,
        by simp⟩
    let q := 4 / ((sp.RA : ℝ) * sp.RB) * (2 : ℝ)⁻¹ ^ sp.N₀
    have hRApos : 0 < (sp.RA : ℝ) := by
      change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
    have hRBpos : 0 < (sp.RB : ℝ) := by
      change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
    have hq : 0 ≤ q := by positivity
    have hTmass : (μ.toOuterMeasure F).toReal ≤ T.card * q :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul μ T
        (fun z => ({z} : Set (List Bool))) hsub (by
          intro z hz
          have hzS : z ∈ S := (Finset.mem_filter.mp hz).2
          simpa [q, PMF.toOuterMeasure_apply_singleton] using hpoint z hzS)
    have hTcardReal : (T.card : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hTcard
    have hpow : (2 : ℝ) ^ r * q =
        1 / (16 * (sp.RA : ℝ) * sp.RB) := by
      have hr : r + 6 = sp.N₀ := by dsimp [r]; omega
      dsimp [q]
      rw [← hr, inv_pow, pow_add]
      norm_num
      field_simp [ne_of_gt hRApos, ne_of_gt hRBpos]
      ring
    calc
      ((shadowRealExperiment P m C_N n).toOuterMeasure E).toReal ≤
          (μ.toOuterMeasure F).toReal := hmass
      _ ≤ T.card * q := hTmass
      _ ≤ (2 : ℝ) ^ r * q := mul_le_mul_of_nonneg_right hTcardReal hq
      _ = 1 / (16 * (sp.RA : ℝ) * sp.RB) := hpow
  · have hzero : sp.N₀ - 6 = 0 := by omega
    have hEempty : E = ∅ := by
      ext out
      constructor
      · intro hout
        exact False.elim (hout.2 (by rw [hzero]; exact bot_le))
      · simp
    change ((shadowRealExperiment P m C_N n).toOuterMeasure E).toReal ≤ _
    rw [hEempty]
    have hRApos : 0 < (sp.RA : ℝ) := by
      change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
    have hRBpos : 0 < (sp.RB : ℝ) := by
      change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
      exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
    have hnonneg : 0 ≤ 1 / (16 * (sp.RA : ℝ) * sp.RB) := by positivity
    simpa using hnonneg

/-- If the disagreement is eventually at most `1 / 80`, then eventually the real experiment
puts mass at least `1 / (8 RA RB)` on the good event. -/
theorem shadowReal_good_prob_ge {P : Cslib.Crypto.MachineProtocol}
    (hdis : ∀ᶠ κ : ℕ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 80)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) {m : ℕ} (hm : 1 ≤ m) (C_N : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m C_N n).toOuterMeasure
          {out | ShadowGood P m C_N n out}).toReal := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hdis
  have hrescale : ∀ᶠ n : ℕ in Filter.atTop,
      K ≤ (shadowParams P m C_N n).κ :=
    rescale_eventually_ge m K hm
  have hdisN : ∀ᶠ n : ℕ in Filter.atTop,
      P.toKeyExchange.disagreement (shadowParams P m C_N n).κ ≤ 1 / 80 := by
    filter_upwards [hrescale] with n hn
    exact hK _ hn
  filter_upwards [hdisN, Filter.eventually_atTop.2 ⟨0,
    fun n _ => shadowReal_good_prob_low_complexity_loss hT m C_N n⟩]
    with n hdisn hlow
  let sp := shadowParams P m C_N n
  let μ := shadowRealExperiment P m C_N n
  let C : Set ShadowOutcome :=
    {out | shadowReal_good_prob_ge_candidate P m C_N n out}
  let G : Set ShadowOutcome := {out | ShadowGood P m C_N n out}
  let B : Set ShadowOutcome :=
    {out | shadowReal_good_prob_ge_candidate P m C_N n out ∧
      ¬ (((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain out.inst.1)}
  have hcover : ∀ out ∈ C, out ∈ G ∨ out ∈ B := by
    intro out hout
    change shadowReal_good_prob_ge_candidate P m C_N n out at hout
    by_cases hcomp : ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain out.inst.1
    · left
      rcases hout with ⟨hacc, π, a', b', α, β, h, g, masksFlat,
        hbase, hαlog, hβlog, hfirstA, hfirstB⟩
      rcases hbase with ⟨ha, hb, hα, hβ, hh, hg, hmf, hkeys, houtInst⟩
      change ShadowGood P m C_N n out
      dsimp [ShadowGood]
      exact ⟨hacc, hcomp,
        ⟨π, a', b', α, β, h, g, masksFlat, ha, hb, hα, hβ, hh, hg, hmf, hkeys, houtInst⟩⟩
    · right
      exact ⟨hout, hcomp⟩
  have hsum : (μ.toOuterMeasure C).toReal ≤
      (μ.toOuterMeasure G).toReal + (μ.toOuterMeasure B).toReal := by
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (μ.toOuterMeasure.mono (s₁ := C) (s₂ := G ∪ B) hcover)).trans ?_
    exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le G B)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ G)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ B)
  have hmassC : 3 / (16 * (sp.RA : ℝ) * sp.RB) ≤ (μ.toOuterMeasure C).toReal := by
    simpa [C, μ, sp] using
      (sgCW (P := P) (m := m)
        (C_N := C_N) (n := n) hdisn)
  have hmassB : (μ.toOuterMeasure B).toReal ≤ 1 / (16 * (sp.RA : ℝ) * sp.RB) := by
    simpa [B, μ, sp] using hlow
  have hRApos : 0 < (sp.RA : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sA : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sA
  have hRBpos : 0 < (sp.RB : ℝ) := by
    change 0 < (Cslib.Probability.dyadicSize sp.sB : ℝ)
    exact_mod_cast Cslib.Probability.dyadicSize_pos sp.sB
  have hconst : 3 / (16 * (sp.RA : ℝ) * sp.RB) -
      1 / (16 * (sp.RA : ℝ) * sp.RB) = 1 / (8 * (sp.RA : ℝ) * sp.RB) := by
    have hden : 16 * (sp.RA : ℝ) * sp.RB ≠ 0 := by positivity
    field_simp
    ring
  have hresult : 1 / (8 * (sp.RA : ℝ) * sp.RB) ≤ (μ.toOuterMeasure G).toReal := by
    linarith
  simpa [G, μ, sp] using hresult

end Cslib.Kolmogorov
