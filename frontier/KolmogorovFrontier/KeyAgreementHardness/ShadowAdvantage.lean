/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- needs the bodies of `shadowParams` and `rescale` for simplification.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowRun
public import KolmogorovFrontier.KeyAgreementHardness.ShadowPrograms
public import KolmogorovFrontier.KeyAgreementHardness.ShadowSampler
public import KolmogorovFrontier.KeyAgreementHardness.ShadowDistinguisher
public import KolmogorovFrontier.KeyAgreementHardness.ShadowGood
-- needs the body of `ShadowGood` to extract its conjunctions.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowGood
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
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
# Advantage of the shadow distinguisher

The shadow instance of the real experiment is a yes-instance of `RIKtP` with noticeable probability,
and the instance of the ideal experiment is a no-instance with overwhelming probability. A verifier
that decides the promise problem on infinitely many lengths therefore gives the distinguisher a
noticeable Goldreich–Levin advantage on infinitely many lengths.

## Main results

* `Cslib.Kolmogorov.shadowReal_yes_prob_ge`: the real YES bound.
* `Cslib.Kolmogorov.shadowIdeal_not_no_prob_le`: the ideal NO bound.
* `Cslib.Kolmogorov.glAdvantage_shadowDistinguisher_frequently_ge`: the distinguisher has advantage
  at least `1 / (10 RA RB)` for infinitely many lengths.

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

/-- A superlinear time budget eventually dominates `n * rescale(m,n)^D₂` for sufficiently large
`m`. -/
private theorem real_yes_time_budget
    {D₂ : ℕ} {t : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      n * (rescale m n) ^ D₂ ≤ t n := by
  let m₀ := max 1 ⌈(D₂ : ℝ) / ε⌉₊
  refine ⟨m₀, ?_⟩
  intro m hm
  have hmPos : 1 ≤ m := (le_max_left 1 _).trans hm
  have hmCeil : ⌈(D₂ : ℝ) / ε⌉₊ ≤ m := (le_max_right 1 _).trans hm
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hExponent : (D₂ : ℝ) / (m : ℝ) ≤ ε := by
    apply (div_le_iff₀ hmReal).2
    have hceil : (D₂ : ℝ) / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hmCeil)
    have hmul := mul_le_mul_of_nonneg_right hceil hε.le
    have heq : (D₂ : ℝ) = ((D₂ : ℝ) / ε) * ε := by field_simp
    linarith
  filter_upwards [ht, Filter.eventually_ge_atTop (1 : ℕ)] with n htn hn
  have hrescale := (rescale_pow_le hmPos hn).1
  have hrescaleReal : ((rescale m n : ℕ) : ℝ) ^ m ≤ (n : ℝ) := by
    exact_mod_cast hrescale
  have hrescaleRpow : ((rescale m n : ℕ) : ℝ) ^ (m : ℝ) ≤ (n : ℝ) := by
    simpa only [Real.rpow_natCast] using hrescaleReal
  have hκnonneg : (0 : ℝ) ≤ (rescale m n : ℕ) := Nat.cast_nonneg _
  have hκpowEq : ((rescale m n : ℕ) : ℝ) ^ D₂ =
      (((rescale m n : ℕ) : ℝ) ^ (m : ℝ)) ^ ((D₂ : ℝ) / (m : ℝ)) := by
    have hmne : (m : ℝ) ≠ 0 := by positivity
    have hexp : (D₂ : ℝ) / (m : ℝ) * (m : ℝ) = (D₂ : ℝ) := by
      field_simp
    calc
      _ = ((rescale m n : ℕ) : ℝ) ^ (D₂ : ℝ) := by
        rw [Real.rpow_natCast]
      _ = ((rescale m n : ℕ) : ℝ) ^
          ((D₂ : ℝ) / (m : ℝ) * (m : ℝ)) := by rw [hexp]
      _ = (((rescale m n : ℕ) : ℝ) ^ ((D₂ : ℝ) / (m : ℝ))) ^ (m : ℝ) :=
        Real.rpow_mul hκnonneg _ _
      _ = (((rescale m n : ℕ) : ℝ) ^ (m : ℝ)) ^ ((D₂ : ℝ) / (m : ℝ)) := by
        rw [Real.rpow_natCast, Real.rpow_pow_comm hκnonneg, ← Real.rpow_natCast]
  have hκpow : ((rescale m n : ℕ) : ℝ) ^ D₂ ≤ (n : ℝ) ^ ε := by
    calc
      _ = (((rescale m n : ℕ) : ℝ) ^ (m : ℝ)) ^ ((D₂ : ℝ) / (m : ℝ)) := hκpowEq
      _ ≤ (n : ℝ) ^ ((D₂ : ℝ) / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hrescaleRpow (by positivity)
      _ ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hExponent
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmul : (n : ℝ) * (n : ℝ) ^ ε = (n : ℝ) ^ (1 + ε) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ε := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hnPos]
  have hreal : (n : ℝ) * ((rescale m n : ℕ) : ℝ) ^ D₂ ≤ (n : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hκpow (by positivity)
      _ = (n : ℝ) ^ (1 + ε) := hmul
  have hcast : ((n * (rescale m n) ^ D₂ : ℕ) : ℝ) ≤ t n := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hreal.trans htn
  exact_mod_cast hcast

open Filter Asymptotics in
/-- For positive `A`, `log₂ (A log₂ n + 1)` is eventually bounded by any positive multiple of
`log₂ n`. -/
private theorem
    affine_log_small
    {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (A * Real.logb 2 (n : ℝ) + 1) ≤ η * Real.logb 2 (n : ℝ) := by
  have hf : Tendsto (fun x : ℝ => A * x + 1) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro y
    have hX : y ≤ A * max 0 ((y - 1) / A) + 1 := by
      have hmax : (y - 1) / A ≤ max 0 ((y - 1) / A) := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hmax hA.le
      have hcancel : ((y - 1) / A) * A = y - 1 := by field_simp
      nlinarith
    filter_upwards [eventually_ge_atTop (max 0 ((y - 1) / A))] with x hx
    have hmul := mul_le_mul_of_nonneg_left hx hA.le
    change y ≤ A * x + 1
    nlinarith
  have hfO : (fun x : ℝ => A * x + 1) =O[atTop] fun x => x := by
    refine IsBigO.of_bound (A + 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hf0 : 0 ≤ A * x + 1 := by positivity
    rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hx0]
    nlinarith
  have hlog : (fun x : ℝ => Real.log (A * x + 1)) =o[atTop] fun x => x :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hf).trans_isBigO hfO
  have hlogb : (fun x : ℝ => Real.logb 2 (A * x + 1)) =o[atTop] fun x => x := by
    have hh := hlog.const_mul_left (1 / Real.log 2)
    convert hh using 1
    ext x
    simp [Real.logb, div_eq_mul_inv]
    ring
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall :
      (fun n : ℕ => Real.logb 2 (A * Real.logb 2 (n : ℝ) + 1)) =o[atTop]
        fun n => Real.logb 2 (n : ℝ) := hlogb.comp_tendsto hlogn
  have hb := hsmall.bound hη
  have hnlarge := hlogn.eventually_ge_atTop (1 : ℝ)
  refine (hb.and hnlarge).mono ?_
  intro n hn
  obtain ⟨hbn, hlogn_n⟩ := hn
  have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
  have harg : 1 ≤ A * Real.logb 2 (n : ℝ) + 1 := by nlinarith [hA]
  have hleft : 0 ≤ Real.logb 2 (A * Real.logb 2 (n : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two harg
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hl0] at hbn
  exact hbn

/-- The `sdNat n` header length is at most `(1 + ε) log₂ n` up to any fixed additive cost. -/
private theorem
    sdNat_length_bound
    {ε : ℝ} (hε : 0 < ε) (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (((sdNat n).length + C : ℕ) : ℝ) ≤ (1 + ε) * Real.logb 2 n := by
  let A : ℝ := 2
  let D : ℝ := 4 + C
  have hA : 0 < A := by norm_num [A]
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall :=
    affine_log_small
      (A := A) (η := ε / 8) hA (by positivity)
  have hlarge := hlogn.eventually_ge_atTop (max 1 (D / (ε / 2)))
  filter_upwards [hsmall, hlarge] with n hsmalln hlargen
  let logn : ℝ := Real.logb 2 (n : ℝ)
  have hlogn1 : 1 ≤ logn := le_trans (le_max_left 1 _) hlargen
  have hlognD : D / (ε / 2) ≤ logn := le_trans (le_max_right 1 _) hlargen
  have hnpos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    norm_num [logn, hn0] at hlogn1
  have hlogn0 : 0 ≤ logn := by linarith
  have hsizeN : (Nat.size n : ℝ) ≤ logn + 1 := by
    have hs := Nat.size_le_log_two_add_one n
    have hsR : (Nat.size n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hs
    have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
    calc
      (Nat.size n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := hsR
      _ ≤ logn + 1 := by dsimp [logn]; linarith
  have hsizeNpos : 0 < (Nat.size n : ℝ) := by
    exact_mod_cast (Nat.size_pos.mpr hnpos)
  have harg : (Nat.size n : ℝ) ≤ A * logn + 1 := by
    have hAeq : A = 2 := by rfl
    rw [hAeq]
    nlinarith [hsizeN, hlogn1]
  have hsmall' : Real.logb 2 (A * logn + 1) ≤ (ε / 8) * logn := by
    simpa [logn] using hsmalln
  have hsizeSize : (Nat.size (Nat.size n) : ℝ) ≤ (ε / 8) * logn + 1 := by
    have hs := Nat.size_le_log_two_add_one (Nat.size n)
    have hsR : (Nat.size (Nat.size n) : ℝ) ≤
        (Nat.log 2 (Nat.size n) : ℝ) + 1 := by exact_mod_cast hs
    have hnatlog : (Nat.log 2 (Nat.size n) : ℝ) ≤
        Real.logb 2 (Nat.size n : ℝ) := Real.natLog_le_logb (Nat.size n) 2
    have hmono : Real.logb 2 (Nat.size n : ℝ) ≤ Real.logb 2 (A * logn + 1) :=
      Real.logb_le_logb_of_le one_lt_two hsizeNpos harg
    linarith [hsR, hnatlog, hmono]
  have hlen : ((sdNat n).length : ℝ) ≤
      logn + 2 * ((ε / 8) * logn) + 4 := by
    rw [length_sdNat]
    push_cast
    nlinarith [hsizeN, hsizeSize]
  have hconst : (4 + (C : ℝ)) ≤ (ε / 2) * logn := by
    have hmul := mul_le_mul_of_nonneg_left hlognD
      (by positivity : 0 ≤ ε / 2)
    have heq : (ε / 2) * (D / (ε / 2)) = D := by
      field_simp [ne_of_gt (by positivity : (ε / 2 : ℝ) > 0)]
    dsimp [D] at hmul ⊢
    rw [heq] at hmul
    exact hmul
  calc
    (((sdNat n).length + C : ℕ) : ℝ) = (sdNat n).length + C := by push_cast; rfl
    _ ≤ logn + 2 * ((ε / 8) * logn) + 4 + C := by linarith [hlen]
    _ ≤ (1 + ε) * logn := by nlinarith [hconst, hlogn0, hε]

/-- The self-delimiting header lengths fit in the logarithmic program budget. -/
private theorem
    real_yes_header_budget
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ,
      P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {σY : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σY n)
    (C_N c_hdr : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length + c_hdr ≤
          σY n := by
  let m₀ : ℕ := max 1 ⌈(24 * (D₃ : ℝ)) / η⌉₊
  refine ⟨m₀, ?_⟩
  intro m hm
  have hmPos : 1 ≤ m := (le_max_left 1 _).trans hm
  have hmCeil : ⌈(24 * (D₃ : ℝ)) / η⌉₊ ≤ m :=
    (le_max_right 1 _).trans hm
  have hmReal : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hceil : (24 * (D₃ : ℝ)) / η ≤ (m : ℝ) := by
    calc
      _ ≤ (⌈(24 * (D₃ : ℝ)) / η⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil _
      _ ≤ (m : ℝ) := by exact_mod_cast hmCeil
  have hceilMul := mul_le_mul_of_nonneg_right hceil hη.le
  have hcancel : ((24 * (D₃ : ℝ)) / η) * η = 24 * (D₃ : ℝ) := by
    field_simp [ne_of_gt hη]
  rw [hcancel] at hceilMul
  have hratio' : (6 * (D₃ : ℝ)) / (m : ℝ) ≤ η / 4 := by
    apply (div_le_iff₀ hmReal).2
    nlinarith [hceilMul]
  have hratio : 6 * ((D₃ : ℝ) / (m : ℝ)) ≤ η / 4 := by
    calc
      _ = (6 * (D₃ : ℝ)) / (m : ℝ) := by field_simp [ne_of_gt hmReal]
      _ ≤ η / 4 := hratio'
  let cParty : ℕ := 3 * D₃ + 3 * Nat.size D₃ + 7
  let R : ℕ := 6 + 2 * cParty + 2 * (sdNat m).length +
    2 * (sdNat C_N).length + 2 * (sdNat 0).length + c_hdr
  have hsdn :=
    sdNat_length_bound
      (ε := η / 8) (by positivity) R
  filter_upwards [hsdn, Filter.eventually_atTop.2 ⟨1, fun _ hn => hn⟩, hY]
    with n hsdn hn hYn
  let sp := shadowParams P m C_N n
  let j : ℕ := Nat.log 2 n / m
  have hκ : sp.κ = 2 ^ j := by
    simp [sp, shadowParams, rescale, j]
  have hsizeκ : sp.κ.size = j + 1 := by
    rw [hκ, Nat.size_pow]
  have hsA : sp.sA ≤ sp.κ ^ D₃ + D₃ := by
    have hsum : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
      simpa [sp, shadowParams] using hbnd (rescale m n)
    omega
  have hsB : sp.sB ≤ sp.κ ^ D₃ + D₃ := by
    have hsum : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
      simpa [sp, shadowParams] using hbnd (rescale m n)
    omega
  have hsizeParty (x : ℕ) (hx : x ≤ sp.κ ^ D₃ + D₃) :
      Nat.size x ≤ D₃ * sp.κ.size + Nat.size D₃ + 2 := by
    have hpow := Nat.size_pow_le sp.κ D₃
    have hmax : max (Nat.size (sp.κ ^ D₃)) (Nat.size D₃) ≤
        D₃ * sp.κ.size + Nat.size D₃ + 1 := by
      apply max_le
      · omega
      · omega
    calc
      Nat.size x ≤ Nat.size (sp.κ ^ D₃ + D₃) := Nat.size_le_size hx
      _ ≤ max (Nat.size (sp.κ ^ D₃)) (Nat.size D₃) + 1 :=
        Nat.size_add_le_max _ _
      _ ≤ D₃ * sp.κ.size + Nat.size D₃ + 2 := Nat.add_le_add_right hmax 1
  have hdivNat : m * j ≤ Nat.log 2 n := by
    simpa [j, Nat.mul_comm] using Nat.mul_div_le (Nat.log 2 n) m
  have hdivR : (m : ℝ) * (j : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast hdivNat
  have hnatLog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
  have hjR : (j : ℝ) ≤ Real.logb 2 n / (m : ℝ) := by
    apply (le_div_iff₀ hmReal).2
    calc
      (j : ℝ) * (m : ℝ) = (m : ℝ) * (j : ℝ) := mul_comm _ _
      _ ≤ (Nat.log 2 n : ℝ) := hdivR
      _ ≤ Real.logb 2 n := hnatLog
  have hcoef : (D₃ : ℝ) * (j : ℝ) ≤
      ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 n := by
    calc
      _ ≤ (D₃ : ℝ) * (Real.logb 2 n / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hjR (by positivity)
      _ = ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 n := by
        field_simp [ne_of_gt hmReal]
  have hsizePartyReal (x : ℕ) (hx : x ≤ sp.κ ^ D₃ + D₃) :
      (Nat.size x : ℝ) ≤ ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 n +
        (D₃ : ℝ) + (Nat.size D₃ : ℝ) + 2 := by
    have hsize := hsizeParty x hx
    rw [hsizeκ] at hsize
    have hsizeR : (Nat.size x : ℝ) ≤
        (D₃ : ℝ) * ((j : ℝ) + 1) + (Nat.size D₃ : ℝ) + 2 := by
      exact_mod_cast hsize
    nlinarith [hsizeR, hcoef]
  have hlenPartyNat (x : ℕ) : (sdNat x).length ≤ 3 * Nat.size x + 1 := by
    rw [length_sdNat]
    have hss : (Nat.size x).size ≤ Nat.size x :=
      Nat.size_le.mpr (Nat.lt_two_pow_self (n := Nat.size x))
    omega
  have hlenParty (x : ℕ) (hx : x ≤ sp.κ ^ D₃ + D₃) :
      ((sdNat x).length : ℝ) ≤
        3 * ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 n + (cParty : ℝ) := by
    have hlenR : ((sdNat x).length : ℝ) ≤ 3 * (Nat.size x : ℝ) + 1 := by
      exact_mod_cast hlenPartyNat x
    have hsizeR := hsizePartyReal x hx
    simp only [cParty, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlenR hsizeR ⊢
    nlinarith [hlenR, hsizeR]
  have hAB : (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
      6 * ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 n + 2 * (cParty : ℝ) := by
    have hA := hlenParty sp.sA hsA
    have hB := hlenParty sp.sB hsB
    push_cast
    simp only [cParty, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hA hB ⊢
    nlinarith [hA, hB]
  have hlog0 : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  have hsmall : 6 * ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 n ≤
      η / 4 * Real.logb 2 n := mul_le_mul_of_nonneg_right hratio hlog0
  have hsdnR : ((sdNat n).length : ℝ) + (R : ℝ) ≤
      (1 + η / 8) * Real.logb 2 n := by
    simpa only [one_mul, Nat.cast_add] using hsdn
  have hN : 2 * ((sdNat n).length : ℝ) + (R : ℝ) ≤
      (2 + η / 4) * Real.logb 2 n := by
    have hRnonneg : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
    nlinarith [hsdnR]
  have hR : (R : ℝ) = 6 + 2 * (cParty : ℝ) +
      2 * ((sdNat m).length : ℝ) + 2 * ((sdNat C_N).length : ℝ) +
      2 * ((sdNat 0).length : ℝ) + c_hdr := by
    simp [R, cParty]
  have hheadEq :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
        c_hdr : ℕ) : ℝ) =
      2 * ((sdNat n).length : ℝ) + (R : ℝ) +
        (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) - 2 * (cParty : ℝ) := by
    push_cast
    rw [hR]
    ring
  have hover :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
        c_hdr : ℕ) : ℝ) ≤ (2 + η / 2) * Real.logb 2 n := by
    rw [hheadEq]
    nlinarith [hN, hAB, hsmall]
  have hheadR :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
        c_hdr : ℕ) : ℝ) ≤ (σY n : ℝ) := by
    exact hover.trans (by nlinarith [hYn, hlog0, hη])
  exact_mod_cast hheadR

/-- The self-delimiting descriptions of the compiled shadow parties fit in the logarithmic `σY`
budget when the plain-complexity lower bound in `ShadowGood` holds. -/
private theorem real_yes_program_budget
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {σY : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σY n)
    (C_N c_hdr : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ∀ π : List Bool,
        ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ plain π → π.length = n →
        ∀ L : ℕ,
          L ≤ sp.N₀ + 2 * (sdNat n).length + (sdNat sp.sA).length +
            (sdNat sp.sB).length + 2 * (sdNat m).length +
            2 * (sdNat C_N).length + 2 * (sdNat 0).length + c_hdr →
          L ≤ plainNat π + σY n := by
  obtain ⟨m₀, hheader⟩ :=
    real_yes_header_budget
      hbnd hη hY C_N c_hdr
  refine ⟨m₀, ?_⟩
  intro m hm
  filter_upwards [hheader m hm] with n hheader
  intro sp π hplain hπ L hL
  have hplain' : ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ (plainNat π : ℕ∞) := by
    simpa only [← natCast_plainNat] using hplain
  have hplainNat : sp.N₀ - 6 ≤ plainNat π := by exact_mod_cast hplain'
  have hN₀ : sp.N₀ ≤ plainNat π + 6 := by omega
  have hheader' :
      6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length + c_hdr ≤
          σY n := by
    simpa only [sp] using hheader
  omega

/-- The shadow-party programs can be compiled within the `t` and `σY` budgets for every good
outcome. -/
private theorem real_yes_programs_fit_budgets
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {t σY : ℕ → ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σY n)
    (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      let _sp := shadowParams P m C_N n
      ∀ out, ShadowGood P m C_N n out →
        interactive t out.inst.1 out.inst.2.1 out.inst.2.2 ≤
          plain out.inst.1 + (σY n : ℕ∞) := by
  obtain ⟨dA, dB, D₂, D₃, c_hdr, hbnd, hrun⟩ :=
    exists_shadowPartyDescs hP hfix D_P C_P hT
  obtain ⟨mTime, htime⟩ :=
    real_yes_time_budget
      (D₂ := D₂) hε ht
  obtain ⟨mLog, hlog⟩ :=
    real_yes_program_budget
      hbnd hη hY C_N c_hdr
  let m₀ := max (2 * D₃ + 2) (max mTime mLog)
  refine ⟨m₀, fun m hm => ?_⟩
  have hmD : 2 * D₃ + 1 ≤ m := by
    dsimp [m₀] at hm
    omega
  have hmTime : mTime ≤ m := by
    dsimp [m₀] at hm
    omega
  have hmLog : mLog ≤ m := by
    dsimp [m₀] at hm
    omega
  have hparams := shadowParams_length_eq (P := P) (D₃ := D₃) (C₃ := D₃)
    (m := m) (C_N := C_N) hP hmD hbnd
  filter_upwards [hparams, hrun m C_N 0 hmD (by omega), htime m hmTime,
    hlog m hmLog] with n hparams hr hclock hbudget
  let sp := shadowParams P m C_N n
  intro out houtGood
  rcases houtGood with ⟨_, hplain, hwitness⟩
  rcases hwitness with
    ⟨π, a', b', α, β, h, g, masksFlat, ha, hb, hα, hβ, hh, hg, hmf, hkeys, hinst⟩
  have hπ : π.length = sp.msgL := by
    have hπ' := (stepRun_shadowParties_innerRun hfix (hT sp.κ) ha hb).2
    simpa [sp, shadowParams] using hπ'
  have hwLen : (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')).length ≤ sp.sA := by
    rw [Cslib.BitString.LinearHash.length_wordHash]
    exact hα
  have hvLen : (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')).length ≤ sp.sB := by
    rw [Cslib.BitString.LinearHash.length_wordHash]
    exact hβ
  let blockA := h ++ wpad sp.sA
    (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) ++ masksFlat
  let blockB := g ++ wpad sp.sB
    (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b'))
  have hblockA : blockA.length = sp.lenA := by
    simp only [blockA, List.length_append, hh, length_wpad hwLen, hmf]
    simp [sp, shadowParams, pow_two]
  have hblockB : blockB.length = sp.lenB := by
    simp only [blockB, List.length_append, hg, length_wpad hvLen]
    simp [sp, shadowParams, pow_two]
  have hleA : sp.lenA ≤ sp.M := by
    change sp.lenA ≤ max sp.lenA sp.lenB
    exact Nat.le_max_left _ _
  have hleB : sp.lenB ≤ sp.M := by
    change sp.lenB ≤ max sp.lenA sp.lenB
    exact Nat.le_max_right _ _
  let paddedA := blockA ++ List.replicate (sp.M - blockA.length) false
  let paddedB := blockB ++ List.replicate (sp.M - blockB.length) false
  have hpaddedA : paddedA.length = sp.M := by
    simp only [paddedA, List.length_append, List.length_replicate, hblockA]
    omega
  have hpaddedB : paddedB.length = sp.M := by
    simp only [paddedB, List.length_append, List.length_replicate, hblockB]
    omega
  have hinter : (interleave paddedA paddedB).length = 2 * sp.M := by
    calc
      _ = 2 * paddedA.length := length_interleave (by rw [hpaddedA, hpaddedB])
      _ = 2 * sp.M := by rw [hpaddedA]
  have htranscript :
      (buildShadowTranscript sp h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π).length = n := by
    have hbuild : buildShadowTranscript sp h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π =
        interleave paddedA paddedB ++ List.replicate (2 * sp.padPairs) false ++
          π ++ List.replicate sp.padBit false := rfl
    rw [hbuild]
    simp only [List.length_append, List.length_replicate]
    rw [hinter, hπ]
    have hlen := hparams.1
    change 2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n at hlen
    omega
  have hπlen : out.inst.1.length = n := by
    rw [hinst]
    exact htranscript
  have hplainNat : sp.N₀ - 6 ≤ plainNat out.inst.1 := by
    have hplain' : ((sp.N₀ - 6 : ℕ) : ℕ∞) ≤ (plainNat out.inst.1 : ℕ∞) := by
      simpa only [← natCast_plainNat] using hplain
    exact_mod_cast hplain'
  have hclock : n * sp.κ ^ D₂ ≤ t n := by
    simpa [sp, shadowParams] using hclock
  let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
    (sdNat m ++ sdNat C_N ++ sdNat 0 ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat)
  let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
    (sdNat m ++ sdNat C_N ++ sdNat 0 ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
  obtain ⟨_, hProg, _⟩ := hr ha hb hα hβ hh hg hmf (t n) hclock
  have hRun' : interactiveRunFor pA pB (t n) =
      some (out.inst.1, out.inst.2.1, out.inst.2.2) := by
    cases hO : P.outcome sp.κ (List.ofFn a') (List.ofFn b') with
    | mk fst rest =>
      cases rest with
      | mk kA kB =>
        have hO' : P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b') =
            (fst, kA, kB) := by simpa [sp] using hO
        have hkeys' : kA = kB := by simpa [hO'] using hkeys
        have hprojA : (P.outcome (shadowParams P m C_N n).κ
            (List.ofFn a') (List.ofFn b')).2.1 = kA := by
          have := congrArg (fun o : Triple => o.2.1) hO'
          simpa using this
        have hprojB : (P.outcome (shadowParams P m C_N n).κ
            (List.ofFn a') (List.ofFn b')).2.2 = kB := by
          have := congrArg (fun o : Triple => o.2.2) hO'
          simpa using this
        obtain ⟨hRun, _, _⟩ := hr ha hb hα hβ hh hg hmf (t n) hclock
        rw [hinst]
        dsimp
        convert hRun using 1
        all_goals try rfl
        simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_zero]
        constructor
        · rfl
        constructor
        · exact congrArg (fun k => Cslib.Crypto.glBits k
            (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
              (shadowParams P m C_N n).keyL masksFlat) ++ List.replicate (n - sp.ℓ) false)
            rfl
        · exact congrArg (fun k => Cslib.Crypto.glBits k
            (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
              (shadowParams P m C_N n).keyL masksFlat) ++ List.replicate (n - sp.ℓ) false)
            (Eq.trans (Eq.trans hprojA hkeys') hprojB.symm)
  have hbudget' := hbudget out.inst.1 hplain hπlen
    (pA.length + pB.length) hProg
  have hIK : interactiveAt (t n) out.inst.1 out.inst.2.1 out.inst.2.2 ≤
      ((plainNat out.inst.1 + σY n : ℕ) : ℕ∞) :=
    (interactiveAt_le_natCast_iff).2 ⟨pA, pB, hRun', hbudget'⟩
  calc
    interactive t out.inst.1 out.inst.2.1 out.inst.2.2 =
        interactiveAt (t n) out.inst.1 out.inst.2.1 out.inst.2.2 := by
          simp only [interactive, hπlen]
    _ ≤ ((plainNat out.inst.1 + σY n : ℕ) : ℕ∞) := hIK
    _ = plain out.inst.1 + (σY n : ℕ∞) := by
          rw [Nat.cast_add, natCast_plainNat]

/-- A good outcome yields compiled shadow-party programs with the stated length bounds. -/
private theorem good_outcome_program_bounds
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    (C_N : ℕ) :
    ∃ (D₂ D₃ c_hdr : ℕ),
      (∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) ∧
      ∀ m : ℕ, 2 * D₃ + 1 ≤ m → ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ out, ShadowGood P m C_N n out →
          ∃ pA pB : List Bool,
            interactiveRunFor pA pB (n * sp.κ ^ D₂) = some out.inst ∧
            pA.length + pB.length ≤
              sp.N₀ + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
                2 * (sdNat m).length + 2 * (sdNat C_N).length +
                2 * (sdNat 0).length + c_hdr ∧
            pA.length ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
              3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
              (sdNat 0).length := by
  obtain ⟨dA, dB, D₂, D₃, c_hdr, hbnd, hrun⟩ :=
    exists_shadowPartyDescs hP hfix D_P C_P hT
  refine ⟨D₂, D₃, c_hdr, hbnd, ?_⟩
  intro m hm
  filter_upwards [hrun m C_N 0 hm (by omega)] with n hrun
  intro sp out houtGood
  rcases houtGood with
    ⟨_, _, ⟨π, a', b', α, β, h, g, masksFlat, ha, hb, hα, hβ, hh, hg, hmf, hkey,
      houtInst⟩⟩
  let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
    (sdNat m ++ sdNat C_N ++ sdNat 0 ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat)
  let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
    (sdNat m ++ sdNat C_N ++ sdNat 0 ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
  cases hO : P.outcome sp.κ (List.ofFn a') (List.ofFn b') with
  | mk fst rest =>
    cases rest with
    | mk kA kB =>
      have hO' : P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b') =
          (fst, kA, kB) := by simpa [sp] using hO
      have hkeys' : kA = kB := by simpa [hO'] using hkey
      have hprojA : (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.1 = kA := by
        have := congrArg (fun o : Triple => o.2.1) hO'
        simpa using this
      have hprojB : (P.outcome (shadowParams P m C_N n).κ
          (List.ofFn a') (List.ofFn b')).2.2 = kB := by
        have := congrArg (fun o : Triple => o.2.2) hO'
        simpa using this
      have hr := hrun ha hb hα hβ hh hg hmf (n * sp.κ ^ D₂) (by rfl)
      refine ⟨pA, pB, ?_, hr.2.1, hr.2.2⟩
      rw [houtInst]
      convert hr.1 using 1
      all_goals try rfl
      simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_zero]
      constructor
      · rfl
      constructor
      · exact congrArg (fun k => Cslib.Crypto.glBits k
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++ List.replicate (n - sp.ℓ) false)
          rfl
      · exact congrArg (fun k => Cslib.Crypto.glBits k
          (Cslib.BitString.listRows (shadowParams P m C_N n).ℓ
            (shadowParams P m C_N n).keyL masksFlat) ++ List.replicate (n - sp.ℓ) false)
          (Eq.trans (Eq.trans hprojA hkeys') hprojB.symm)

/-- The two protocol coin descriptions are bounded by their rescaled logarithmic rate. -/
private theorem
    coin_description_length_bound
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ,
      P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {ε : ℝ} (hε : 0 < ε) (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m → ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
        (2 * (D₃ : ℝ) / (m : ℝ) + ε) * Real.logb 2 n := by
  refine ⟨0, ?_⟩
  intro m hm hmD₃
  have hmpos : 1 ≤ m := by omega
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogT : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  rcases Nat.eq_zero_or_pos D₃ with hD₃ | hD₃
  · subst D₃
    have hlarge := hlogT.eventually_ge_atTop (8 / ε)
    filter_upwards [hlarge] with n hn
    let sp := shadowParams P m C_N n
    have hsum : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ 1 := by
      simpa [sp, shadowParams] using hbnd (rescale m n)
    have hsA : sp.sA ≤ 1 := by omega
    have hsB : sp.sB ≤ 1 := by omega
    have hlenA : (sdNat sp.sA).length ≤ 4 := by
      calc
        _ ≤ (sdNat 1).length := length_sdNat_mono hsA
        _ = 4 := by norm_num [length_sdNat]
    have hlenB : (sdNat sp.sB).length ≤ 4 := by
      calc
        _ ≤ (sdNat 1).length := length_sdNat_mono hsB
        _ = 4 := by norm_num [length_sdNat]
    have hlenAr : ((sdNat sp.sA).length : ℝ) ≤ 4 := by exact_mod_cast hlenA
    have hlenBr : ((sdNat sp.sB).length : ℝ) ≤ 4 := by exact_mod_cast hlenB
    have hsumLen :
        (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤ 8 := by
      push_cast
      linarith
    let logn : ℝ := Real.logb 2 (n : ℝ)
    have hconst : 8 ≤ ε * logn := by
      calc
        8 = ε * (8 / ε) := by field_simp [ne_of_gt hε]
        _ ≤ ε * logn := by
          dsimp [logn]
          exact mul_le_mul_of_nonneg_left hn hε.le
    have hlogsmall :
        (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤ ε * logn :=
      hsumLen.trans hconst
    simpa [logn] using hlogsmall
  · have hD₃real : (0 : ℝ) < (D₃ : ℝ) := by exact_mod_cast hD₃
    let δ : ℝ := ε * (m : ℝ) / (2 * (D₃ : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hcoeff : (1 + δ) * ((D₃ : ℝ) / (m : ℝ)) =
        (D₃ : ℝ) / (m : ℝ) + ε / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hmreal, ne_of_gt hD₃real]
    have hcode := eventually_length_sdNat_le_logb (D₃ + 1) (by omega)
      (ε := δ) hδ 0
    obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hcode
    let K : ℕ := max 1 x₀
    have hNthreshold : ∀ᶠ n : ℕ in Filter.atTop, (2 * K) ^ m ≤ n :=
      Filter.eventually_atTop.2 ⟨(2 * K) ^ m, fun _ hn => hn⟩
    have hlarge : ∀ᶠ n : ℕ in Filter.atTop, K ≤ rescale m n := by
      refine Filter.eventually_atTop.2 ⟨(2 * K) ^ m, ?_⟩
      intro n hn
      have hKpos : 1 ≤ K := by dsimp [K]; omega
      have hnpos : 1 ≤ n := by
        have hpowpos : 1 ≤ (2 * K) ^ m := Nat.one_le_pow _ _ (by omega)
        omega
      have hrescale := rescale_pow_le hmpos hnpos
      by_contra hκ
      have hκlt : rescale m n < K := Nat.lt_of_not_ge hκ
      have hbase : 2 * rescale m n ≤ 2 * K := Nat.mul_le_mul_left 2 hκlt.le
      have hpow : (2 * rescale m n) ^ m ≤ (2 * K) ^ m :=
        Nat.pow_le_pow_left hbase m
      omega
    filter_upwards [hlarge, hNthreshold] with n hK hnThreshold
    let sp := shadowParams P m C_N n
    have hnpos : 1 ≤ n := by
      have hpowpos : 1 ≤ (2 * K) ^ m := Nat.one_le_pow _ _ (by omega)
      exact hpowpos.trans hnThreshold
    have hrescale := rescale_pow_le hmpos hnpos
    have hκpos : 1 ≤ sp.κ := by
      dsimp [sp, shadowParams, rescale]
      exact Nat.one_le_pow _ _ (by decide)
    have hpowpos : 1 ≤ sp.κ ^ D₃ := Nat.one_le_pow D₃ sp.κ hκpos
    have hxlarge : x₀ ≤ sp.κ ^ D₃ := by
      have hKκ : K ≤ sp.κ := by simpa [sp, shadowParams] using hK
      have hκpow : sp.κ ≤ sp.κ ^ D₃ := by
        calc
          sp.κ = sp.κ ^ 1 := by simp
          _ ≤ sp.κ ^ D₃ := Nat.pow_le_pow_right (by omega) (by omega)
      exact (le_max_right 1 x₀).trans (hKκ.trans hκpow)
    have hsum : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
      simpa [sp, shadowParams] using hbnd (rescale m n)
    have hDle : D₃ ≤ D₃ * sp.κ ^ D₃ := by
      calc
        D₃ = D₃ * 1 := by simp
        _ ≤ D₃ * sp.κ ^ D₃ := Nat.mul_le_mul_left D₃ hpowpos
    have hcoinA : sp.sA ≤ (D₃ + 1) * sp.κ ^ D₃ := by
      calc
        sp.sA ≤ sp.κ ^ D₃ + D₃ := by omega
        _ ≤ sp.κ ^ D₃ + D₃ * sp.κ ^ D₃ := Nat.add_le_add_left hDle _
        _ = (D₃ + 1) * sp.κ ^ D₃ := by ring
    have hcoinB : sp.sB ≤ (D₃ + 1) * sp.κ ^ D₃ := by
      calc
        sp.sB ≤ sp.κ ^ D₃ + D₃ := by omega
        _ ≤ sp.κ ^ D₃ + D₃ * sp.κ ^ D₃ := Nat.add_le_add_left hDle _
        _ = (D₃ + 1) * sp.κ ^ D₃ := by ring
    have henc := hx₀ (sp.κ ^ D₃) hxlarge
    have henc' : ((sdNat ((D₃ + 1) * sp.κ ^ D₃)).length : ℝ) ≤
        (1 + δ) * Real.logb 2 ((sp.κ ^ D₃ : ℕ) : ℝ) := by
      simpa using henc
    have hlenA : (sdNat sp.sA).length ≤ (sdNat ((D₃ + 1) * sp.κ ^ D₃)).length :=
      length_sdNat_mono hcoinA
    have hlenB : (sdNat sp.sB).length ≤ (sdNat ((D₃ + 1) * sp.κ ^ D₃)).length :=
      length_sdNat_mono hcoinB
    have hpowReal : (sp.κ : ℝ) ^ m ≤ (n : ℝ) := by
      exact_mod_cast hrescale.1
    have hlogpow := Real.logb_le_logb_of_le one_lt_two (by positivity :
      0 < (sp.κ : ℝ) ^ m) hpowReal
    rw [Real.logb_pow] at hlogpow
    have hlogκ : Real.logb 2 (sp.κ : ℝ) ≤ Real.logb 2 (n : ℝ) / (m : ℝ) := by
      apply (le_div_iff₀ hmreal).2
      simpa [mul_comm] using hlogpow
    have hlogD : Real.logb 2 ((sp.κ ^ D₃ : ℕ) : ℝ) =
        (D₃ : ℝ) * Real.logb 2 (sp.κ : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow]
    have hlognonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hnpos)
    have hxlog : Real.logb 2 ((sp.κ ^ D₃ : ℕ) : ℝ) ≤
        ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 (n : ℝ) := by
      rw [hlogD]
      calc
        (D₃ : ℝ) * Real.logb 2 (sp.κ : ℝ) ≤
            (D₃ : ℝ) * (Real.logb 2 (n : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogκ (by positivity)
        _ = ((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 (n : ℝ) := by
          field_simp [ne_of_gt hmreal]
    have hcoinALength : ((sdNat sp.sA).length : ℝ) ≤
        ((D₃ : ℝ) / (m : ℝ) + ε / 2) * Real.logb 2 (n : ℝ) := by
      calc
        _ ≤ ((sdNat ((D₃ + 1) * sp.κ ^ D₃)).length : ℝ) := by exact_mod_cast hlenA
        _ ≤ (1 + δ) * Real.logb 2 ((sp.κ ^ D₃ : ℕ) : ℝ) := henc'
        _ ≤ (1 + δ) * (((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hxlog (by positivity)
        _ = ((1 + δ) * ((D₃ : ℝ) / (m : ℝ))) * Real.logb 2 (n : ℝ) := by ring
        _ = ((D₃ : ℝ) / (m : ℝ) + ε / 2) * Real.logb 2 (n : ℝ) := by rw [hcoeff]
    have hcoinBLength : ((sdNat sp.sB).length : ℝ) ≤
        ((D₃ : ℝ) / (m : ℝ) + ε / 2) * Real.logb 2 (n : ℝ) := by
      calc
        _ ≤ ((sdNat ((D₃ + 1) * sp.κ ^ D₃)).length : ℝ) := by exact_mod_cast hlenB
        _ ≤ (1 + δ) * Real.logb 2 ((sp.κ ^ D₃ : ℕ) : ℝ) := henc'
        _ ≤ (1 + δ) * (((D₃ : ℝ) / (m : ℝ)) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hxlog (by positivity)
        _ = ((1 + δ) * ((D₃ : ℝ) / (m : ℝ))) * Real.logb 2 (n : ℝ) := by ring
        _ = ((D₃ : ℝ) / (m : ℝ) + ε / 2) * Real.logb 2 (n : ℝ) := by rw [hcoeff]
    have hsumLength :
        (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
          (2 * (D₃ : ℝ) / (m : ℝ) + ε) * Real.logb 2 (n : ℝ) := by
      push_cast
      calc
        (sdNat sp.sA).length + (sdNat sp.sB).length ≤
            ((D₃ : ℝ) / (m : ℝ) + ε / 2) * Real.logb 2 (n : ℝ) +
              ((D₃ : ℝ) / (m : ℝ) + ε / 2) * Real.logb 2 (n : ℝ) :=
          add_le_add hcoinALength hcoinBLength
        _ = (2 * (D₃ : ℝ) / (m : ℝ) + ε) * Real.logb 2 (n : ℝ) := by ring
    simpa [sp, shadowParams] using hsumLength

/-- Natural-number bound on Alice's program length, in terms of `K (|n|₂ + 1) 2 ^ (2 D q)`. -/
private theorem
    pA_length_nat_bound
    (C_N c_hdr m D q n pA_len : ℕ)
    (hpA : pA_len ≤ (C_N + 3) * (n.size + 1) * ((2 ^ q) ^ D + D + 1) ^ 2 +
          3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
          (sdNat 0).length) :
    pA_len ≤
      ((C_N + 3) * (D + 2) ^ 2 + 9 +
        (c_hdr + (sdNat m).length + (sdNat C_N).length + (sdNat 0).length)) *
        ((n.size + 1) * 2 ^ (2 * D * q)) := by
  set S := n.size + 1 with hS
  set T := 2 ^ (2 * D * q) with hT
  set X := (2 ^ q) ^ D with hX
  set H := c_hdr + (sdNat m).length + (sdNat C_N).length + (sdNat 0).length with hH
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  have hXT : X ^ 2 = T := by
    rw [hX, hT, ← pow_mul, ← pow_mul]; congr 1; ring
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hS1 : 1 ≤ S := by omega
  have h1 : X + D + 1 ≤ (D + 2) * X := by nlinarith
  have h2 : (X + D + 1) ^ 2 ≤ (D + 2) ^ 2 * T := by
    calc (X + D + 1) ^ 2 ≤ ((D + 2) * X) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (D + 2) ^ 2 * T := by rw [mul_pow, hXT]
  have h3 : (C_N + 3) * S * (X + D + 1) ^ 2 ≤ (C_N + 3) * (D + 2) ^ 2 * (S * T) := by
    calc (C_N + 3) * S * (X + D + 1) ^ 2 ≤ (C_N + 3) * S * ((D + 2) ^ 2 * T) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have h4 : 3 * (sdNat n).length ≤ 9 * S := by
    have := length_sdNat n
    have h5 : n.size.size ≤ n.size := Nat.size_le_self _
    omega
  have hST : S ≤ S * T := Nat.le_mul_of_pos_right _ hT1
  have h6 : 9 * S + H ≤ (9 + H) * (S * T) := by nlinarith
  have : pA_len ≤ (C_N + 3) * (D + 2) ^ 2 * (S * T) + (9 + H) * (S * T) := by
    have e : pA_len ≤ (C_N + 3) * S * (X + D + 1) ^ 2 + 3 * (sdNat n).length + H := by
      simpa [hH, add_assoc] using hpA
    omega
  calc pA_len ≤ _ := this
    _ = _ := by ring

/-- Real bound on the binary size of Alice's program length. -/
private theorem
    pA_length_log_bound
    (K D m q n pA_len : ℕ) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hx : 1 ≤ Real.logb 2 (n : ℝ))
    (hpA : pA_len ≤ K * ((n.size + 1) * 2 ^ (2 * D * q)))
    (hq : q * m ≤ Nat.log 2 n) :
    (pA_len.size : ℝ) ≤ 1 + Real.logb 2 K + Real.logb 2 (2 * Real.logb 2 (n : ℝ) + 1) +
      2 * (D : ℝ) / m * Real.logb 2 (n : ℝ) := by
  set x := Real.logb 2 (n : ℝ) with hxdef
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp [hxdef] at hx
    norm_num at hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnatlog : (Nat.log 2 n : ℝ) ≤ x := Real.natLog_le_logb n 2
  have hsize : (n.size : ℝ) ≤ x + 1 := by
    have hs := Nat.size_le_log_two_add_one n
    have : (n.size : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hs
    linarith
  have hqx : (q : ℝ) * m ≤ x := by
    have : (q : ℝ) * m ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hq
    linarith
  have hqx' : 2 * (D : ℝ) * q ≤ 2 * (D : ℝ) / m * x := by
    have h1 : (q : ℝ) ≤ x / m := by rw [le_div_iff₀ hmR]; exact hqx
    have h2 : 2 * (D : ℝ) * q ≤ 2 * (D : ℝ) * (x / m) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc 2 * (D : ℝ) * q ≤ 2 * (D : ℝ) * (x / m) := h2
      _ = 2 * (D : ℝ) / m * x := by ring
  set M : ℕ := K * ((n.size + 1) * 2 ^ (2 * D * q)) with hM
  have hMpos : 0 < M := by
    have : 0 < (n.size + 1) * 2 ^ (2 * D * q) := by positivity
    exact Nat.mul_pos hK this
  have hlogmono : Nat.log 2 pA_len ≤ Nat.log 2 M := Nat.log_mono_right hpA
  have hsz := Nat.size_le_log_two_add_one pA_len
  have hlogM : (Nat.log 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) := Real.natLog_le_logb M 2
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hSpos : (0 : ℝ) < (n.size : ℝ) + 1 := by positivity
  have hlogeq : Real.logb 2 (M : ℝ) =
      Real.logb 2 K + Real.logb 2 ((n.size : ℝ) + 1) + 2 * (D : ℝ) * q := by
    have hcast : (M : ℝ) = (K : ℝ) * (((n.size : ℝ) + 1) * 2 ^ (2 * D * q)) := by
      simp [hM]
    rw [hcast, Real.logb_mul hKpos.ne' (by positivity), Real.logb_mul hSpos.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    push_cast
    ring
  have hlogS : Real.logb 2 ((n.size : ℝ) + 1) ≤ Real.logb 2 (2 * x + 1) :=
    Real.logb_le_logb_of_le one_lt_two hSpos (by linarith)
  have h1 : (Nat.log 2 pA_len : ℝ) ≤ (Nat.log 2 M : ℝ) := by exact_mod_cast hlogmono
  have h2 : (pA_len.size : ℝ) ≤ (Nat.log 2 pA_len : ℝ) + 1 := by exact_mod_cast hsz
  linarith

/-- Alice's integer program-length description has bounded code length from its polynomial bound. -/
private theorem
    pA_code_length_bound
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    {ε : ℝ} (hε : 0 < ε) (C_N c_hdr : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m → ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ∀ pA_len : ℕ,
        pA_len ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
          3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
          (sdNat 0).length →
        ((sdNat pA_len).length : ℝ) ≤
          (2 * (D₃ : ℝ) / (m : ℝ) + ε) * Real.logb 2 n := by
  refine ⟨0, ?_⟩
  intro m _ hmD
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = (C_N + 3) * (D₃ + 2) ^ 2 + 9 + (c_hdr + (sdNat m).length +
    (sdNat C_N).length + (sdNat 0).length) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by omega
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + Real.logb 2 K := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hK1)
    rw [hE]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (D₃ : ℝ) / m := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hs1 :=
    affine_log_small
      (A := 2) (η := δ) (by norm_num) hδ0
  have hs2 :=
    affine_log_small
      (A := c + E + δ) (η := δ) (by positivity) hδ0
  have hlogT : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hl := hlogT.eventually_ge_atTop (max 1 ((E + 3) / (ε / 2)))
  filter_upwards [hs1, hs2, hl] with n hs1 hs2 hl
  intro sp pA_len hpA
  have hpA' : pA_len ≤ (C_N + 3) * (n.size + 1) * ((2 ^ (Nat.log 2 n / m)) ^ D₃ + D₃ + 1) ^ 2 +
          3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
          (sdNat 0).length := hpA
  have hnat :=
    pA_length_nat_bound
      C_N c_hdr m D₃ (Nat.log 2 n / m) n pA_len hpA'
  rw [← hKdef] at hnat
  have hq : (Nat.log 2 n / m) * m ≤ Nat.log 2 n := Nat.div_mul_le_self _ _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.logb 2 (n : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hs1 hs2 hl
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hl
  have hP :=
    pA_length_log_bound
      K D₃ m (Nat.log 2 n / m) n pA_len hK1 hm1 (by rw [← hx]; exact hx1) hnat hq
  rw [← hx, ← hE, ← hc] at hP
  have hx0 : 0 ≤ x := by linarith
  have hxc : (E + 3) ≤ ε / 2 * x := by
    have h := le_trans (le_max_right _ _) hl
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ε / 2)
    have heq : ε / 2 * ((E + 3) / (ε / 2)) = E + 3 := by field_simp
    linarith
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (pA_len.size : ℝ) := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hlog2x : Real.logb 2 (2 * x + 1) ≤ δ * x := hs1
  have hP' : P ≤ c * x + E + δ * x := by
    linarith
  have hPx : P + 1 ≤ (c + E + δ) * x + 1 := by nlinarith
  have hP0 : (0 : ℝ) ≤ P := by rw [hPdef]; positivity
  have hsizesize : ((pA_len.size.size : ℕ) : ℝ) ≤ δ * x + 1 := by
    have h1 : pA_len.size.size ≤ (pA_len.size + 1).size :=
      Nat.size_le_size (Nat.le_succ _)
    have h2 := Nat.size_le_log_two_add_one (pA_len.size + 1)
    have h3 : (Nat.log 2 (pA_len.size + 1) : ℝ) ≤ Real.logb 2 ((pA_len.size + 1 : ℕ) : ℝ) :=
      Real.natLog_le_logb _ 2
    have h4 : Real.logb 2 ((pA_len.size + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((c + E + δ) * x + 1) := by
      apply Real.logb_le_logb_of_le one_lt_two
      · exact_mod_cast Nat.succ_pos _
      · push_cast; rw [← hPdef]; exact hPx
    have h5 : (pA_len.size.size : ℝ) ≤ ((pA_len.size + 1).size : ℝ) := by exact_mod_cast h1
    have h6 : ((pA_len.size + 1).size : ℝ) ≤ (Nat.log 2 (pA_len.size + 1) : ℝ) + 1 := by
      exact_mod_cast h2
    have h7 : Real.logb 2 ((c + E + δ) * x + 1) ≤ δ * x := hs2
    linarith
  have hlen : ((sdNat pA_len).length : ℝ) = P + 2 * (pA_len.size.size : ℝ) + 1 := by
    rw [length_sdNat, hPdef]; push_cast; ring
  rw [hlen, ← hx, ← hc]
  have hεx : 0 ≤ ε * x := by positivity
  have hδx : δ * x = ε / 8 * x := by rw [hδ]
  nlinarith [hP', hsizesize, hxc, hεx, hδx]

/-- The self-delimiting descriptions' logarithmic overhead fits in the `σN` budget. -/
private theorem plain_code_budget
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    {σN : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σN n)
    (C_N c_hdr c_enc : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 2 * D₃ + 1 ≤ m → ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ∀ pA_len : ℕ,
        pA_len ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
          3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
          (sdNat 0).length →
        6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
          2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
          c_hdr + (sdNat pA_len).length + c_enc < σN n := by
  obtain ⟨mCoin, hCoin⟩ :=
    coin_description_length_bound
      hbnd (by linarith : 0 < η / 32) C_N
  obtain ⟨mPcode, hPcode⟩ :=
    pA_code_length_bound
      (by linarith : 0 < η / 32) C_N c_hdr
  let mCoef : ℕ := ⌈(32 * (D₃ : ℝ)) / η⌉₊
  refine ⟨max mCoin (max mPcode mCoef), ?_⟩
  intro m hm hmD₃
  have hmCoin : mCoin ≤ m := (le_max_left _ _).trans hm
  have hmPcode : mPcode ≤ m :=
    (le_max_left mPcode mCoef).trans
      ((le_max_right mCoin (max mPcode mCoef)).trans hm)
  have hmCoef : mCoef ≤ m :=
    (le_max_right mPcode mCoef).trans
      ((le_max_right mCoin (max mPcode mCoef)).trans hm)
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmCoef' : ⌈(32 * (D₃ : ℝ)) / η⌉₊ ≤ m := by
    simpa [mCoef] using hmCoef
  have hmceil : (32 * (D₃ : ℝ)) / η ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hmCoef')
  have hmceil' := mul_le_mul_of_nonneg_right hmceil hη.le
  have hceilEq : ((32 * (D₃ : ℝ)) / η) * η = 32 * (D₃ : ℝ) := by
    field_simp [ne_of_gt hη]
  have hDmargin : 4 * (D₃ : ℝ) / (m : ℝ) ≤ η / 8 := by
    apply (div_le_iff₀ hmreal).2
    nlinarith [hmceil', hceilEq]
  have hcoinEvent := hCoin m hmCoin hmD₃
  have hpcodeEvent := hPcode m hmPcode hmD₃
  have hcode := eventually_length_sdNat_le_logb 1 (by norm_num)
    (ε := η / 4) (by linarith) 0
  let cFixed : ℕ := 6 + 2 * (sdNat m).length + 2 * (sdNat C_N).length +
    2 * (sdNat 0).length + c_hdr + c_enc
  have hlogT : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.logb 2 (n : ℝ) :=
    hlogT.eventually_ge_atTop 1
  have hfixed : ∀ᶠ n : ℕ in Filter.atTop,
      ((cFixed : ℕ) : ℝ) ≤ η / 16 * Real.logb 2 (n : ℝ) := by
    filter_upwards [hlogT.eventually_ge_atTop (16 * ((cFixed : ℕ) : ℝ) / η)] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ η / 16)
    have heq : η / 16 * (16 * ((cFixed : ℕ) : ℝ) / η) = ((cFixed : ℕ) : ℝ) := by
      field_simp [ne_of_gt hη]
    nlinarith
  filter_upwards [hcoinEvent, hpcodeEvent, hcode, hlog, hN, hfixed]
    with n hcoin hpcode hcode hlog hNn hfixed
  intro sp pA_len hpA
  have hcoin' :
      (((sdNat sp.sA).length + (sdNat sp.sB).length : ℕ) : ℝ) ≤
        (2 * (D₃ : ℝ) / (m : ℝ) + η / 32) * Real.logb 2 (n : ℝ) := by
    simpa only [sp] using hcoin
  have hpcode' : ((sdNat pA_len).length : ℝ) ≤
      (2 * (D₃ : ℝ) / (m : ℝ) + η / 32) * Real.logb 2 (n : ℝ) := by
    simpa only [sp] using hpcode pA_len hpA
  have hcode' : ((sdNat n).length : ℝ) ≤ (1 + η / 4) * Real.logb 2 (n : ℝ) := by
    simpa only [one_mul, Nat.add_zero] using hcode
  have hover :
      ((6 + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
        c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ) ≤
      η / 4 * Real.logb 2 (n : ℝ) := by
    have hcodes :
        (((sdNat sp.sA).length + (sdNat sp.sB).length +
          (sdNat pA_len).length : ℕ) : ℝ) ≤
          3 * η / 16 * Real.logb 2 (n : ℝ) := by
      push_cast at hcoin' hpcode'
      push_cast
      have hcoeff : 2 * (2 * (D₃ : ℝ) / (m : ℝ) + η / 32) ≤ 3 * η / 16 := by
        calc
          _ = 4 * (D₃ : ℝ) / (m : ℝ) + η / 16 := by ring
          _ = η / 16 + 4 * (D₃ : ℝ) / (m : ℝ) := by ring
          _ ≤ η / 16 + η / 8 := add_le_add_right hDmargin (η / 16)
          _ = 3 * η / 16 := by ring
      have hcoeffMul := mul_le_mul_of_nonneg_right hcoeff
        (by linarith : 0 ≤ Real.logb 2 (n : ℝ))
      have hsum := add_le_add hcoin' hpcode'
      nlinarith [hsum, hcoeffMul]
    dsimp [cFixed] at hfixed
    push_cast at hcodes hfixed
    push_cast
    nlinarith [hcodes, hfixed]
  have htotal :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
        c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ) ≤
        (2 + 3 * η / 4) * Real.logb 2 (n : ℝ) := by
    push_cast at hover hcode'
    push_cast
    linarith [hover, hcode']
  have hstrict :
      ((6 + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
        2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat 0).length +
        c_hdr + (sdNat pA_len).length + c_enc : ℕ) : ℝ) <
        (2 + η) * Real.logb 2 (n : ℝ) := by
    calc
      _ ≤ (2 + 3 * η / 4) * Real.logb 2 (n : ℝ) := htotal
      _ < (2 + η) * Real.logb 2 (n : ℝ) := by
        have hcoeff : 2 + 3 * η / 4 < 2 + η := by linarith
        have hlogpos : 0 < Real.logb 2 (n : ℝ) := by linarith
        exact mul_lt_mul_of_pos_right hcoeff hlogpos
  have hNreal : (2 + η) * Real.logb 2 (n : ℝ) ≤ (σN n : ℝ) := by
    exact_mod_cast hNn
  exact_mod_cast hstrict.trans_le hNreal

/-- The good transcript's plain complexity and the shadow-party program lengths keep its encoded
triple below the `σN` threshold. -/
private theorem good_transcript_complexity_bound
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {σN : ℕ → ℕ} {η : ℝ} (hη : 0 < η)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σN n)
    (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      let _sp := shadowParams P m C_N n
      ∀ out, ShadowGood P m C_N n out →
        plain (Cslib.Crypto.encBitsTriple out.inst) <
          plain out.inst.1 + (σN n : ℕ∞) := by
  obtain ⟨D₂, D₃, c_hdr, hbnd, hrun⟩ :=
    good_outcome_program_bounds
      hP hfix hT C_N
  obtain ⟨c_enc, hcompress⟩ := exists_plain_encBitsTriple_le
  obtain ⟨mBudget, hbudget⟩ :=
    plain_code_budget
      (P := P) (D₃ := D₃) hbnd hη hN C_N c_hdr c_enc
  refine ⟨max (2 * D₃ + 1) mBudget, ?_⟩
  intro m hm
  have hmD₃ : 2 * D₃ + 1 ≤ m := (le_max_left _ _).trans hm
  have hmBudget : mBudget ≤ m := (le_max_right _ _).trans hm
  filter_upwards [hrun m hmD₃, hbudget m hmBudget hmD₃] with n hrun hbudget
  intro out houtGood
  obtain ⟨pA, pB, hrunOut, hbounds⟩ := hrun out houtGood
  rcases hbounds with ⟨hprog, hpA⟩
  rcases houtGood with ⟨_, hplain, _⟩
  let sp := shadowParams P m C_N n
  have hplainNat : (shadowParams P m C_N n).N₀ ≤ plainNat out.inst.1 + 6 := by
    have hplain' : (shadowParams P m C_N n).N₀ - 6 ≤ plainNat out.inst.1 := by
      have hplainCast : (((shadowParams P m C_N n).N₀ - 6 : ℕ) : ℕ∞) ≤
          (plainNat out.inst.1 : ℕ∞) := by
        simpa only [← natCast_plainNat] using hplain
      exact_mod_cast hplainCast
    omega
  have hover := hbudget pA.length hpA
  change pA.length + pB.length ≤
    (shadowParams P m C_N n).N₀ + 2 * (sdNat n).length +
      (sdNat (shadowParams P m C_N n).sA).length +
      (sdNat (shadowParams P m C_N n).sB).length +
      2 * (sdNat m).length + 2 * (sdNat C_N).length +
      2 * (sdNat 0).length + c_hdr at hprog
  change 6 + 2 * (sdNat n).length +
      (sdNat (shadowParams P m C_N n).sA).length +
      (sdNat (shadowParams P m C_N n).sB).length +
      2 * (sdNat m).length + 2 * (sdNat C_N).length +
      2 * (sdNat 0).length + c_hdr + (sdNat pA.length).length + c_enc < σN n at hover
  have hcost : pA.length + pB.length + (sdNat pA.length).length + c_enc <
      plainNat out.inst.1 + σN n := by
    omega
  have hcostCast :
      ((pA.length + pB.length + (sdNat pA.length).length + c_enc : ℕ) : ℕ∞) <
        ((plainNat out.inst.1 + σN n : ℕ) : ℕ∞) := by
    exact_mod_cast hcost
  have hcomp := hcompress (n * sp.κ ^ D₂) pA pB out.inst hrunOut
  calc
    plain (Cslib.Crypto.encBitsTriple out.inst) ≤
        ((pA.length + pB.length + (sdNat pA.length).length + c_enc : ℕ) : ℕ∞) := hcomp
    _ < ((plainNat out.inst.1 + σN n : ℕ) : ℕ∞) := hcostCast
    _ = plain out.inst.1 + (σN n : ℕ∞) := by
      simp only [Nat.cast_add, natCast_plainNat]

/-- Real YES bound: for every large enough root exponent `m`, eventually the real experiment puts
mass at least `1 / (8 RA RB)` on accepted yes-instances of `RIKtP` restricted to `QDelta`, of
encoded length `5 n + 2`. -/
theorem shadowReal_yes_prob_ge {P : Cslib.Crypto.MachineProtocol}
    (hP : P.IsPoly) (hfix : P.FixedLength)
    (hdis : ∀ᶠ κ : ℕ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 80)
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {t σY σN Δ : ℕ → ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σY n)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) * Real.logb 2 n ≤ σN n)
    (C_N : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m C_N n).toOuterMeasure
          {out | out.accepted ∧
            (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 ∧
            out.inst ∈ ((RIKtP t σY σN).restrict (QDelta t Δ)).yes}).toReal := by
  obtain ⟨_, _, _, D₃, _, hbnd, _⟩ := exists_shadowPartyDescs hP hfix D_P C_P hT
  obtain ⟨mInt, hInt⟩ :=
    real_yes_programs_fit_budgets hP hfix hT hε hη ht hY C_N
  obtain ⟨mPlain, hPlain⟩ :=
    good_transcript_complexity_bound hP hfix hT hη hN C_N
  let m₀ := max mInt (max mPlain (2 * D₃ + 2))
  refine ⟨m₀, fun m hm => ?_⟩
  have hmInt : mInt ≤ m := (le_max_left mInt _).trans hm
  have hmPlain : mPlain ≤ m :=
    (le_max_left mPlain (2 * D₃ + 2)).trans ((le_max_right mInt _).trans hm)
  have hmD : 2 * D₃ + 2 ≤ m :=
    (le_max_right mPlain (2 * D₃ + 2)).trans ((le_max_right mInt _).trans hm)
  have hmBound : 2 * D₃ + 1 ≤ m := by omega
  have hlen := shadowParams_length_eq hP (D₃ := D₃) (C₃ := D₃) (m := m) (C_N := C_N)
    hmBound hbnd
  have hDpos : 1 ≤ 2 * D₃ + 2 := by omega
  have hmpos : 1 ≤ m := hDpos.trans hmD
  have hgood := shadowReal_good_prob_ge (P := P) hdis hT hmpos C_N
  filter_upwards [hInt m hmInt, hPlain m hmPlain, hlen, hgood] with n hint hplain hparams hprob
  let μ := shadowRealExperiment P m C_N n
  let G : Set ShadowOutcome := {out | ShadowGood P m C_N n out}
  let S : Set ShadowOutcome := {out | out.accepted ∧
    (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 ∧
    out.inst ∈ ((RIKtP t σY σN).restrict (QDelta t Δ)).yes}
  change 1 / (8 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) ≤
    (μ.toOuterMeasure G).toReal at hprob
  have hsubset : G ∩ μ.support ⊆ S := by
    rintro out ⟨houtGood, houtSupport⟩
    have houtGood' := houtGood
    rcases houtGood with ⟨haccepted, _, _⟩
    obtain ⟨hπ, hEq, hxlen, henc⟩ :=
      shadowExperiment_inst_of_accepted hfix true hparams houtSupport haccepted
    have hinteractive := hint out houtGood'
    have hplain' := hplain out houtGood'
    have hrawYes : out.inst ∈ rikYesRaw t σY := by
      change out.inst.1.length = out.inst.2.1.length ∧
        out.inst.2.1.length = out.inst.2.2.length ∧
        interactive t out.inst.1 out.inst.2.1 out.inst.2.2 ≤
          plain out.inst.1 + (σY out.inst.1.length : ℕ∞)
      refine ⟨hπ.trans hxlen.symm, congrArg List.length hEq, ?_⟩
      simpa [hπ] using hinteractive
    have hnotNo : out.inst ∉ rikNoRaw σN := by
      intro hno
      have hnoBound := hno.2.2
      have hstrict : plain (Cslib.Crypto.encBitsTriple out.inst) <
          plain out.inst.1 + (σN out.inst.1.length : ℕ∞) := by
        simpa [hπ] using hplain'
      exact (not_lt_of_ge hnoBound) hstrict
    have hq : out.inst ∈ QDelta t Δ := by
      change out.inst.2.1 = out.inst.2.2 ∨ _
      exact Or.inl hEq
    refine ⟨haccepted, henc, ?_⟩
    change out.inst ∈ (rikYesRaw t σY \ rikNoRaw σN) ∩ QDelta t Δ
    exact ⟨⟨hrawYes, hnotNo⟩, hq⟩
  have hmeasure : μ.toOuterMeasure G ≤ μ.toOuterMeasure S :=
    PMF.toOuterMeasure_mono μ hsubset
  exact hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ S)
    hmeasure)

private noncomputable def shadowIdeal_not_no_prob_le_idealYLaw
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) : PMF (List Bool) :=
  (shadowIdealExperiment P m C_N n).map
    (fun out => if out.accepted then Cslib.Crypto.encBitsTriple out.inst else [])

private noncomputable def shadowIdeal_not_no_prob_le_surpriseTail
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) : Set (List Bool) :=
  {y | (plainNat y : ℝ) <
    -Real.logb 2 (shadowIdeal_not_no_prob_le_idealYLaw P m C_N n y).toReal -
      ((((5 * n + 3 + copyOverhead) * (shadowParams P m C_N n).RA *
        (shadowParams P m C_N n).RB).size + 8 : ℕ) : ℝ)}

/-- The sampled shadow transcript has a plain description bounded by its sampler surprise,
uniformly in the length. -/
private theorem sampler_surprise_code_bound
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly)
    {D_P C_P D₃ m C_N : ℕ} (hm : 2 * D₃ + 2 ≤ m) :
    ∃ c_E : ℕ, ∀ n : ℕ, ∀ y : List Bool,
      0 < samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
        (shadowSamplerCoins P m C_N) n y →
      plain y ≤
        (((sdNat n).length +
          ⌈-Real.logb 2
            (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
              (shadowSamplerCoins P m C_N) n y).toReal⌉₊ + c_E : ℕ) : ℕ∞) := by
  have hmpos : 1 ≤ m := by omega
  obtain ⟨hF, hR⟩ := computable_shadowTranscriptSampler hP D_P C_P m C_N hmpos
  obtain ⟨c_E, hE⟩ := exists_plain_le_sdNat_add_neg_logb hF hR
  exact ⟨c_E, hE⟩

/-- Every supported ideal outcome stores a padded uniform word whose length-`ℓ` prefix is the
sampled word. -/
private theorem supported_uniform_prefix
    {P : Cslib.Crypto.MachineProtocol} (m C_N n : ℕ)
    {out : ShadowOutcome} (hout : out ∈ (shadowIdealExperiment P m C_N n).support) :
    ∃ u : List Bool, u.length = (shadowParams P m C_N n).ℓ ∧
      out.inst.2.1 = u ++ List.replicate
        (n - (shadowParams P m C_N n).ℓ) false := by
  classical
  let sp := shadowParams P m C_N n
  change out ∈ (shadowExperiment P m C_N n false).support at hout
  change out ∈ (PMF.bind (P.toKeyExchange.execute sp.κ) (fun o => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨o, ho, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList (sp.ℓ * sp.keyL))
    (fun masksFlat => _)).support at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨masksFlat, hmf, hout⟩
  change out ∈ (PMF.bind (Cslib.BitString.uniformList sp.ℓ) (fun u => _)).support at hout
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
  exact ⟨u, Cslib.BitString.length_of_mem_support_uniformList hu, rfl⟩

/-- The independent uniform block factors from the transcript event mass and contributes one
uniform-word point mass. -/
private noncomputable def
    ideal_factor_core
    (P : Cslib.Crypto.MachineProtocol) (sp : ShadowParams) :
    PMF (Bool × List Bool) := do
  let o ← P.toKeyExchange.execute sp.κ
  let masksFlat ← Cslib.BitString.uniformList (sp.ℓ * sp.keyL)
  let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
  let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
  let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
  let wRaw ← Cslib.BitString.uniformList sp.sA
  let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
  let vRaw ← Cslib.BitString.uniformList sp.sB
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  pure (decide (α ≤ sp.sA ∧ β ≤ sp.sB),
    buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) o.transcript)

-- The nested PMF bind reassociation generates a large congruence goal that exceeds the default.
set_option maxHeartbeats 1600000 in
-- The nested PMF bind reassociation generates a large congruence goal that exceeds the default.
private theorem ideal_factor_law
    {P : Cslib.Crypto.MachineProtocol} (m C_N n : ℕ) :
    shadowIdealExperiment P m C_N n =
      (ideal_factor_core
        P (shadowParams P m C_N n)).bind fun t =>
          (Cslib.BitString.uniformList (shadowParams P m C_N n).ℓ).map fun u =>
            ⟨t.1, (t.2, u ++ List.replicate
              (n - (shadowParams P m C_N n).ℓ) false,
              u ++ List.replicate (n - (shadowParams P m C_N n).ℓ) false)⟩ := by
  classical
  let sp := shadowParams P m C_N n
  rw [shadowIdealExperiment, shadowExperiment]
  dsimp [ideal_factor_core]
  simp only [PMF.bind_bind]
  apply congrArg (PMF.bind (P.toKeyExchange.execute sp.κ))
  funext o
  apply congrArg (PMF.bind (Cslib.BitString.uniformList (sp.ℓ * sp.keyL)))
  funext masksFlat
  let rest : PMF (List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) := do
    let αBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sA + 1)
    let βBits ← Cslib.BitString.uniformList (Nat.log 2 sp.sB + 1)
    let h ← Cslib.BitString.uniformList (sp.sA ^ 2)
    let wRaw ← Cslib.BitString.uniformList sp.sA
    let g ← Cslib.BitString.uniformList (sp.sB ^ 2)
    let vRaw ← Cslib.BitString.uniformList sp.sB
    pure (αBits, βBits, h, wRaw, g, vRaw)
  let post : List Bool →
      (List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) → ShadowOutcome :=
    fun u coins =>
      match coins with
      | (αBits, βBits, h, wRaw, g, vRaw) =>
          let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
          let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
          ⟨decide (α ≤ sp.sA ∧ β ≤ sp.sB),
            (buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) o.transcript,
              u ++ List.replicate (n - sp.ℓ) false,
              u ++ List.replicate (n - sp.ℓ) false)⟩
  calc
    _ = PMF.bind (Cslib.BitString.uniformList sp.ℓ) (fun u =>
        PMF.bind rest (fun coins => PMF.pure (post u coins))) := by
      simp [rest, post, sp, PMF.bind_bind]
    _ = PMF.bind rest (fun coins =>
        PMF.bind (Cslib.BitString.uniformList sp.ℓ) (fun u => PMF.pure (post u coins))) :=
      PMF.bind_comm (Cslib.BitString.uniformList sp.ℓ) rest
        (fun u coins => PMF.pure (post u coins))
    _ = _ := by simp [rest, post, sp, PMF.map, PMF.bind_bind, Function.comp_def]

private theorem ideal_uniform_factorization
    {P : Cslib.Crypto.MachineProtocol} (m C_N n : ℕ)
    (π u : List Bool) :
    ((shadowIdealExperiment P m C_N n).toOuterMeasure
      {out | out.accepted = true ∧ out.inst.1 = π ∧
        (out.inst.2.1).take (shadowParams P m C_N n).ℓ = u}).toReal ≤
      ((shadowIdealExperiment P m C_N n).toOuterMeasure
        {out | out.accepted = true ∧ out.inst.1 = π}).toReal *
        (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := by
  classical
  let sp := shadowParams P m C_N n
  let μbase :=
    ideal_factor_core P sp
  let uniform := Cslib.BitString.uniformList sp.ℓ
  let branch : Bool × List Bool → PMF ShadowOutcome := fun t =>
    uniform.map fun w =>
      ⟨t.1, (t.2, w ++ List.replicate (n - sp.ℓ) false,
        w ++ List.replicate (n - sp.ℓ) false)⟩
  let project : ShadowOutcome → Bool × List Bool := fun out => (out.accepted, out.inst.1)
  let pre : Set (Bool × List Bool) := {t | t.1 = true ∧ t.2 = π}
  let prefixEvent : Set ShadowOutcome :=
    {out | out.accepted = true ∧ out.inst.1 = π ∧ out.inst.2.1.take sp.ℓ = u}
  let transcriptEvent : Set ShadowOutcome :=
    {out | out.accepted = true ∧ out.inst.1 = π}
  let q : ENNReal := (1 : ENNReal) / 2 ^ sp.ℓ
  have hlaw : shadowIdealExperiment P m C_N n = μbase.bind branch := by
    simpa [μbase, branch, sp] using
      ideal_factor_law
        (P := P) m C_N n
  have hmap : (μbase.bind branch).map project = μbase := by
    rw [PMF.map_bind]
    have hconst : ∀ t, (branch t).map project = PMF.pure t := by
      intro t
      simp [branch, project, PMF.map, PMF.bind_const, Function.comp_def]
    simp [hconst]
  have hright :
      ((shadowIdealExperiment P m C_N n).toOuterMeasure transcriptEvent).toReal =
        (μbase.toOuterMeasure pre).toReal := by
    calc
      _ = (((shadowIdealExperiment P m C_N n).map project).toOuterMeasure pre).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      _ = (((μbase.bind branch).map project).toOuterMeasure pre).toReal := by rw [hlaw]
      _ = _ := by rw [hmap]
  have hmassENN :
      (shadowIdealExperiment P m C_N n).toOuterMeasure prefixEvent ≤
        μbase.toOuterMeasure pre * q := by
    rw [hlaw]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal
      μbase branch pre prefixEvent le_rfl ?_ ?_
    · intro t ht htpre
      rcases t with ⟨accepted, transcript⟩
      rcases htpre with ⟨haccepted, htranscript⟩
      let fill : List Bool → ShadowOutcome := fun w =>
        ⟨accepted, (transcript, w ++ List.replicate (n - sp.ℓ) false,
          w ++ List.replicate (n - sp.ℓ) false)⟩
      change (uniform.map fill).toOuterMeasure prefixEvent ≤ q
      rw [PMF.toOuterMeasure_map_apply]
      have hincl : fill ⁻¹' prefixEvent ∩ uniform.support ⊆ {u} := by
        intro w hw
        rcases hw with ⟨hwEvent, hwSupport⟩
        have hevent : fill w ∈ prefixEvent := Set.mem_preimage.mp hwEvent
        have hevent' : accepted = true ∧ transcript = π ∧
            (w ++ List.replicate (n - sp.ℓ) false).take sp.ℓ = u := by
          simpa [fill, prefixEvent] using hevent
        have hprefix : (w ++ List.replicate (n - sp.ℓ) false).take sp.ℓ = u := by
          exact hevent'.2.2
        have hlen := Cslib.BitString.length_of_mem_support_uniformList hwSupport
        have htake : (w ++ List.replicate (n - sp.ℓ) false).take sp.ℓ = w :=
          List.take_left' hlen
        rw [htake] at hprefix
        exact hprefix
      calc
        uniform.toOuterMeasure (fill ⁻¹' prefixEvent) ≤ uniform.toOuterMeasure {u} :=
          PMF.toOuterMeasure_mono uniform hincl
        _ = uniform u := uniform.toOuterMeasure_apply_singleton u
        _ ≤ q := by exact Cslib.BitString.uniformList_apply_le sp.ℓ u
    · intro t ht htpre
      rcases t with ⟨accepted, transcript⟩
      change ¬ (accepted = true ∧ transcript = π) at htpre
      let fill : List Bool → ShadowOutcome := fun w =>
        ⟨accepted, (transcript, w ++ List.replicate (n - sp.ℓ) false,
          w ++ List.replicate (n - sp.ℓ) false)⟩
      change (uniform.map fill).toOuterMeasure prefixEvent = 0
      rw [PMF.toOuterMeasure_map_apply]
      apply (PMF.toOuterMeasure_apply_eq_zero_iff uniform _).2
      rw [Set.disjoint_left]
      intro w hwSupport hwEvent
      have hevent : fill w ∈ prefixEvent := Set.mem_preimage.mp hwEvent
      have hevent' : accepted = true ∧ transcript = π ∧
          (w ++ List.replicate (n - sp.ℓ) false).take sp.ℓ = u := by
        simpa [fill, prefixEvent] using hevent
      have hproj : accepted = true ∧ transcript = π := by
        exact ⟨hevent'.1, hevent'.2.1⟩
      exact htpre hproj
  have htop : μbase.toOuterMeasure pre * q ≠ ⊤ :=
    ENNReal.mul_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top μbase pre) (by simp [q])
  have hreal :
      ((shadowIdealExperiment P m C_N n).toOuterMeasure prefixEvent).toReal ≤
        (μbase.toOuterMeasure pre).toReal * q.toReal := by
    have h := ENNReal.toReal_mono htop hmassENN
    simpa only [ENNReal.toReal_mul] using h
  have hscale : q.toReal = (2 : ℝ)⁻¹ ^ sp.ℓ := by
    simp [q]
  calc
    ((shadowIdealExperiment P m C_N n).toOuterMeasure prefixEvent).toReal ≤
        (μbase.toOuterMeasure pre).toReal * q.toReal := hreal
    _ = ((shadowIdealExperiment P m C_N n).toOuterMeasure transcriptEvent).toReal *
        (2 : ℝ)⁻¹ ^ sp.ℓ := by rw [← hright, hscale]


/-- The accepted transcript event is bounded by the transcript sampler after discarding rejected
outcomes. -/
private theorem accepted_prefix_mass
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) (m C_N n : ℕ)
    (π u : List Bool) :
    ((shadowIdealExperiment P m C_N n).toOuterMeasure
      {out | out.accepted = true ∧ out.inst.1 = π ∧
        (out.inst.2.1).take (shadowParams P m C_N n).ℓ = u}).toReal ≤
      (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
        (shadowSamplerCoins P m C_N) n π).toReal *
        (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := by
  classical
  let exp := shadowIdealExperiment P m C_N n
  let image : ShadowOutcome → List Bool :=
    fun out => if out.accepted then out.inst.1 else []
  have hfactor := ideal_uniform_factorization
    (P := P) m C_N n π u
  have hsubset : {out | out.accepted = true ∧ out.inst.1 = π} ∩ exp.support ⊆
      image ⁻¹' {π} := by
    intro out hout
    rcases hout with ⟨⟨hacc, hπ⟩, _⟩
    change image out = π
    simp [image, hacc, hπ]
  have hmeasure :
      exp.toOuterMeasure {out | out.accepted = true ∧ out.inst.1 = π} ≤
        (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n).toOuterMeasure {π} := by
    calc
      exp.toOuterMeasure {out | out.accepted = true ∧ out.inst.1 = π} ≤
          exp.toOuterMeasure (image ⁻¹' {π}) := PMF.toOuterMeasure_mono exp hsubset
      _ = (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n).toOuterMeasure {π} := by
        calc
          _ = (exp.map image).toOuterMeasure {π} :=
            (PMF.toOuterMeasure_map_apply image exp {π}).symm
          _ = _ := by
            rw [show exp = shadowIdealExperiment P m C_N n from rfl,
              ← map_shadowExperiment_eq_samplerLaw hT m C_N n false]
  have htranscript :
      (exp.toOuterMeasure {out | out.accepted = true ∧ out.inst.1 = π}).toReal ≤
        (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n π).toReal := by
    have h := ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top
        (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n) {π}) hmeasure
    simpa only [PMF.toOuterMeasure_apply_singleton] using h
  calc
    _ ≤ (exp.toOuterMeasure {out | out.accepted = true ∧ out.inst.1 = π}).toReal *
        (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := hfactor
    _ ≤ (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n π).toReal *
        (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := by
      exact mul_le_mul_of_nonneg_right htranscript (by positivity)

/-- In the ideal experiment, the encoded instance has transcript-sampler mass times at most the
mass of one uniform `ℓ`-bit string. -/
private theorem ideal_point_mass
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) (m C_N n : ℕ)
    {out : ShadowOutcome} (hout : out ∈ (shadowIdealExperiment P m C_N n).support) :
    (shadowIdeal_not_no_prob_le_idealYLaw P m C_N n
      (Cslib.Crypto.encBitsTriple out.inst)).toReal ≤
      (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
        (shadowSamplerCoins P m C_N) n out.inst.1).toReal *
        (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := by
  classical
  let sp := shadowParams P m C_N n
  let y := Cslib.Crypto.encBitsTriple out.inst
  let image : ShadowOutcome → List Bool :=
    fun x => if x.accepted then Cslib.Crypto.encBitsTriple x.inst else []
  obtain ⟨u, hu, hprefixSource⟩ :=
    supported_uniform_prefix m C_N n hout
  have hprefix : (out.inst.2.1).take sp.ℓ = u := by
    rw [hprefixSource]
    exact List.take_left' hu
  have hlenY : y.length =
      2 * out.inst.1.length + 2 * out.inst.2.1.length + out.inst.2.2.length + 2 := by
    simp [y, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply, Turing.MultiTapeTM.length_delimit,
      List.length_append]
    omega
  have hyne : y ≠ [] := by
    intro hy
    have h := congrArg List.length hy
    simp only [List.length_nil] at h
    omega
  have hsubset : image ⁻¹' {y} ∩ (shadowIdealExperiment P m C_N n).support ⊆
      {x | x.accepted = true ∧ x.inst.1 = out.inst.1 ∧
        (x.inst.2.1).take sp.ℓ = u} := by
    intro x hx
    rcases hx with ⟨hx, _⟩
    cases haccx : x.accepted with
    | false =>
        have hnil : ([] : List Bool) = y := by simpa [image, haccx] using hx
        exact (hyne hnil.symm).elim
    | true =>
        have henc : Cslib.Crypto.encBitsTriple x.inst = y := by
          simpa [image, haccx, y] using hx
        have hinst : x.inst = out.inst := Cslib.Crypto.encBitsTriple.injective henc
        refine ⟨haccx, congrArg Prod.fst hinst, ?_⟩
        simpa [hinst] using hprefix
  have hmass :
      (shadowIdeal_not_no_prob_le_idealYLaw P m C_N n y).toReal =
        ((shadowIdealExperiment P m C_N n).toOuterMeasure (image ⁻¹' {y})).toReal := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    change (((shadowIdealExperiment P m C_N n).map image).toOuterMeasure {y}).toReal = _
    rw [PMF.toOuterMeasure_map_apply]
  rw [hmass]
  calc
    ((shadowIdealExperiment P m C_N n).toOuterMeasure (image ⁻¹' {y})).toReal ≤
        ((shadowIdealExperiment P m C_N n).toOuterMeasure
          {x | x.accepted = true ∧ x.inst.1 = out.inst.1 ∧
            (x.inst.2.1).take sp.ℓ = u}).toReal := by
      apply ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      exact PMF.toOuterMeasure_mono _ hsubset
    _ ≤ (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n out.inst.1).toReal * (2 : ℝ)⁻¹ ^ sp.ℓ := by
      exact accepted_prefix_mass
        hT m C_N n out.inst.1 u

/-- The surprise tail bound controls the ideal encoded-instance law using its eventual length bound
and the chosen encoding slack. -/
private theorem ideal_tail_mass
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 2 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((shadowIdeal_not_no_prob_le_idealYLaw P m C_N n).toOuterMeasure
        (shadowIdeal_not_no_prob_le_surpriseTail P m C_N n)).toReal ≤
        1 / (128 * ((shadowParams P m C_N n).RA : ℝ) * (shadowParams P m C_N n).RB) := by
  have hlen := shadowParams_length_eq (D₃ := D₃) (C₃ := D₃) (m := m)
    (C_N := C_N) hP (by omega) hbnd
  filter_upwards [hlen] with n hlen
  let law := shadowIdeal_not_no_prob_le_idealYLaw P m C_N n
  let sp := shadowParams P m C_N n
  let A := (5 * n + 3 + copyOverhead) * sp.RA * sp.RB
  let k := A.size + 8
  have hsupport : ∀ y ∈ law.support, y.length ≤ 5 * n + 2 := by
    intro y hy
    change y ∈ ((shadowIdealExperiment P m C_N n).map
      (fun out : ShadowOutcome =>
        if out.accepted then Cslib.Crypto.encBitsTriple out.inst
        else ([] : List Bool))).support at hy
    obtain ⟨out, hout, hxy⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    by_cases hacc : out.accepted = true
    · have hshape := shadowExperiment_inst_of_accepted hfix false hlen hout hacc
      rw [← hxy]
      simpa [law, shadowIdeal_not_no_prob_le_idealYLaw, hacc] using hshape.2.2.2.le
    · have hacc' : out.accepted = false := by
        cases hv : out.accepted with
        | false => rfl
        | true => exact (hacc hv).elim
      have hyEq : y = [] := by simpa [hacc'] using hxy.symm
      rw [hyEq]
      simp
  have htail := prob_plain_lt_neg_logb_le hsupport k
  have htail' :
      (law.toOuterMeasure (shadowIdeal_not_no_prob_le_surpriseTail P m C_N n)).toReal ≤
        (((5 * n + 2 : ℕ) : ℝ) + copyOverhead + 1) *
          (2 : ℝ) ^ (1 - (k : ℤ)) := by
    change (law.toOuterMeasure
      {y | (plainNat y : ℝ) < -Real.logb 2 (law y).toReal - (k : ℝ)}).toReal ≤ _
    exact htail
  have hA_lt : A < 2 ^ A.size := Nat.lt_size_self A
  have hA_lt_real : (A : ℝ) < (2 : ℝ) ^ A.size := by exact_mod_cast hA_lt
  have hA_real : (A : ℝ) = (5 * n + 3 + copyOverhead : ℕ) *
      (sp.RA : ℝ) * sp.RB := by
    dsimp [A, sp]
    push_cast
    ring
  have hpow : (2 : ℝ) ^ (1 - (k : ℤ)) =
      1 / (128 * (2 : ℝ) ^ A.size) := by
    rw [show (1 : ℤ) - (k : ℤ) = -((A.size + 7 : ℕ) : ℤ) by
      dsimp [k]; omega]
    rw [← Real.rpow_intCast]
    push_cast
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (A.size : ℝ) + 7 = ((A.size + 7 : ℕ) : ℝ) by norm_num [Nat.cast_add]]
    rw [Real.rpow_natCast]
    rw [pow_add]
    norm_num
    field_simp
  have hnum : (5 * n + 3 + copyOverhead : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) ≤
      1 / (128 * (sp.RA : ℝ) * sp.RB) := by
    rw [hpow]
    calc
      _ = (5 * n + 3 + copyOverhead : ℝ) / (128 * (2 : ℝ) ^ A.size) := by ring
      _ ≤ 1 / (128 * (sp.RA : ℝ) * sp.RB) := by
        have hRA : 0 < (sp.RA : ℝ) := by
          exact_mod_cast Cslib.Probability.dyadicSize_pos (P.coinsA sp.κ)
        have hRB : 0 < (sp.RB : ℝ) := by
          exact_mod_cast Cslib.Probability.dyadicSize_pos (P.coinsB sp.κ)
        apply (div_le_div_iff₀ (by positivity)
          (by positivity : 0 < 128 * (sp.RA : ℝ) * sp.RB)).2
        have hprod :
            (5 * n + 3 + copyOverhead : ℝ) * (128 * (sp.RA : ℝ) * sp.RB) =
              128 * (A : ℝ) := by
          calc
            _ = (5 * n + 3 + copyOverhead : ℝ) * (sp.RA : ℝ) * sp.RB * 128 := by ring
            _ = (A : ℝ) * 128 := by
              dsimp [A]
              push_cast
              ring
            _ = 128 * (A : ℝ) := by ring
        rw [hprod]
        nlinarith [hA_lt_real]
  change (law.toOuterMeasure (shadowIdeal_not_no_prob_le_surpriseTail P m C_N n)).toReal ≤ _
  calc
    _ ≤ (((5 * n + 2 : ℕ) : ℝ) + copyOverhead + 1) *
        (2 : ℝ) ^ (1 - (k : ℤ)) := htail'
    _ = (5 * n + 3 + copyOverhead : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ)) := by
      congr 1
      push_cast
      ring
    _ ≤ 1 / (128 * (sp.RA : ℝ) * sp.RB) := hnum

/-- At one length, the sampler code bound, point-mass estimate and slack budget turn being outside
the surprise tail into the NO inequality for an accepted supported outcome. -/
private theorem outside_tail_implies_no
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N : ℕ}
    {t σY σN Δ : ℕ → ℕ} (c_E : ℕ)
    (hcode : ∀ n : ℕ, ∀ y : List Bool,
      0 < samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
        (shadowSamplerCoins P m C_N) n y →
      plain y ≤
        (((sdNat n).length +
          ⌈-Real.logb 2
            (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
              (shadowSamplerCoins P m C_N) n y).toReal⌉₊ + c_E : ℕ) : ℕ∞))
    (hpoint : ∀ n : ℕ, ∀ out : ShadowOutcome,
      out ∈ (shadowIdealExperiment P m C_N n).support → out.accepted = true →
      (shadowIdeal_not_no_prob_le_idealYLaw P m C_N n
        (Cslib.Crypto.encBitsTriple out.inst)).toReal ≤
        (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n out.inst.1).toReal *
          (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ)
    {n : ℕ} {out : ShadowOutcome}
    (hout : out ∈ (shadowIdealExperiment P m C_N n).support)
    (hacc : out.accepted = true)
    (hshape : out.inst.1.length = n ∧ out.inst.2.1 = out.inst.2.2 ∧
      out.inst.2.1.length = n)
    (hbudget : (sdNat n).length + c_E + 1 +
        ((5 * n + 3 + copyOverhead) * (shadowParams P m C_N n).RA *
          (shadowParams P m C_N n).RB).size + 8 + σN n ≤
      (shadowParams P m C_N n).ℓ)
    (houtside : Cslib.Crypto.encBitsTriple out.inst ∉
      shadowIdeal_not_no_prob_le_surpriseTail P m C_N n) :
    out.inst ∈ ((RIKtP t σY σN).restrict (QDelta t Δ)).no := by
  let y := Cslib.Crypto.encBitsTriple out.inst
  let μ := shadowIdeal_not_no_prob_le_idealYLaw P m C_N n
  let ν := samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
    (shadowSamplerCoins P m C_N) n
  let k := ((5 * n + 3 + copyOverhead) * (shadowParams P m C_N n).RA *
    (shadowParams P m C_N n).RB).size + 8
  have hy : y ∈ μ.support := by
    change y ∈ ((shadowIdealExperiment P m C_N n).map
      (fun x : ShadowOutcome =>
        if x.accepted then Cslib.Crypto.encBitsTriple x.inst else [])).support
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨out, hout, by simp [y, hacc]⟩
  have hμpos : 0 < (μ y).toReal :=
    ENNReal.toReal_pos (PMF.mem_support_iff μ y |>.mp hy) (PMF.apply_ne_top μ y)
  have hpt : (μ y).toReal ≤ (ν out.inst.1).toReal *
      (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := by
    simpa [μ, ν, y] using hpoint n out hout hacc
  have hνpos : 0 < (ν out.inst.1).toReal := by
    by_contra h
    have hzero : (ν out.inst.1).toReal = 0 := by
      apply le_antisymm
      · exact le_of_not_gt h
      · exact ENNReal.toReal_nonneg
    have hle : (μ y).toReal ≤ 0 := by simpa [hzero] using hpt
    exact (not_le_of_gt hμpos) hle
  have hνmass : 0 < ν out.inst.1 := by
    by_contra hνnot
    have hνzero : ν out.inst.1 = 0 := le_antisymm (not_lt.mp hνnot) bot_le
    simp [hνzero] at hνpos
  have hlog : -Real.logb 2 (ν out.inst.1).toReal +
      (shadowParams P m C_N n).ℓ ≤ -Real.logb 2 (μ y).toReal := by
    have hlog' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hμpos hpt
    have hlogEq : Real.logb 2
        ((ν out.inst.1).toReal * (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ) =
        Real.logb 2 (ν out.inst.1).toReal - (shadowParams P m C_N n).ℓ := by
      rw [Real.logb_mul hνpos.ne' (by positivity), Real.logb_pow,
        Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      norm_num
      ring
    rw [hlogEq] at hlog'
    linarith
  have htail : -Real.logb 2 (μ y).toReal - (k : ℝ) ≤ (plainNat y : ℝ) := by
    change ¬ ((plainNat y : ℝ) <
      -Real.logb 2 (μ y).toReal - (k : ℝ)) at houtside
    exact le_of_not_gt houtside
  have hsurprise : -Real.logb 2 (ν out.inst.1).toReal +
      (shadowParams P m C_N n).ℓ ≤ (plainNat y : ℝ) + k := by
    linarith
  have hνsurprise : 0 ≤ -Real.logb 2 (ν out.inst.1).toReal := by
    apply neg_nonneg.mpr
    exact Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg
      (Cslib.Probability.PMF.toReal_apply_le_one ν out.inst.1)
  have hceil : (⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ : ℝ) +
      (shadowParams P m C_N n).ℓ ≤ (plainNat y : ℝ) + k + 1 := by
    have hc := Nat.ceil_lt_add_one hνsurprise
    linarith
  have hceilNat :
      ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ + (shadowParams P m C_N n).ℓ ≤
        plainNat y + k + 1 := by
    exact_mod_cast hceil
  have hcost : (sdNat n).length + c_E +
      ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ + σN n ≤ plainNat y := by
    omega
  have hcode' := hcode n out.inst.1 hνmass
  have hcost' : ((sdNat n).length +
      ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ + c_E + σN n : ℕ) ≤ plainNat y := by
    omega
  have hcostCast :
      (((sdNat n).length + ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ +
        c_E + σN n : ℕ) : ℕ∞) ≤ plain y := by
    calc
      (((sdNat n).length + ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ +
        c_E + σN n : ℕ) : ℕ∞) ≤ (plainNat y : ℕ∞) := Nat.cast_le.mpr hcost'
      _ = plain y := natCast_plainNat y
  have hcomplex : plain out.inst.1 + (σN n : ℕ∞) ≤ plain y := by
    calc
      plain out.inst.1 + (σN n : ℕ∞) ≤
          (((sdNat n).length +
            ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ + c_E : ℕ) : ℕ∞) +
            (σN n : ℕ∞) := add_le_add hcode' le_rfl
      _ = (((sdNat n).length +
          ⌈-Real.logb 2 (ν out.inst.1).toReal⌉₊ + c_E + σN n : ℕ) : ℕ∞) := by
            push_cast
            congr 1
      _ ≤ plain y := hcostCast
  have hraw : out.inst ∈ rikNoRaw σN := by
    change out.inst.1.length = out.inst.2.1.length ∧
      out.inst.2.1.length = out.inst.2.2.length ∧
      plain out.inst.1 + (σN out.inst.1.length : ℕ∞) ≤
        plain (Cslib.Crypto.encBitsTriple out.inst)
    refine ⟨?_, ?_, ?_⟩
    · rw [hshape.1, hshape.2.2]
    · rw [hshape.2.1]
    · simpa [y, hshape.1] using hcomplex
  change out.inst ∈ rikNoRaw σN ∩ QDelta t Δ
  exact ⟨hraw, Or.inl hshape.2.1⟩

/-- The parameter growth bounds make the code overhead, surprise slack and threshold fit in `ℓ`
for all sufficiently large lengths. -/
private theorem eventual_no_coding_budget
    {P : Cslib.Crypto.MachineProtocol} {D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 2 ≤ m) {σN : ℕ → ℕ}
    (hNup : ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C_N * Nat.log 2 n)
    (c_E : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (sdNat n).length + c_E + 1 +
        ((5 * n + 3 + copyOverhead) * (shadowParams P m C_N n).RA *
          (shadowParams P m C_N n).RB).size + 8 + σN n ≤
        (shadowParams P m C_N n).ℓ := by
  have hmpos : 1 ≤ m := by omega
  have hDhalf : 2 * D₃ + 1 ≤ m := by omega
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hNup
  let δ : ℝ := 1 / (4 * (m : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcodeEvent := eventually_length_sdNat_le_logb 1 (by norm_num) hδ (c_E + 1)
  have hlogT : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  let B : ℕ := (copyOverhead + 8) * (4 * (D₃ + 2) ^ 2)
  let Kreal : ℝ := Real.logb 2 (B : ℝ) + 9
  let gap : ℝ := 1 / (2 * (m : ℝ))
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hmarginEvent : ∀ᶠ n : ℕ in Filter.atTop, Kreal ≤ gap * Real.logb 2 (n : ℝ) := by
    filter_upwards [hlogT.eventually_ge_atTop (Kreal / gap)] with n hn
    calc
      Kreal = (Kreal / gap) * gap := by field_simp [hgap.ne']
      _ ≤ Real.logb 2 (n : ℝ) * gap :=
        mul_le_mul_of_nonneg_right hn hgap.le
      _ = gap * Real.logb 2 (n : ℝ) := by ring
  have hrootCoeffNat : 2 * D₃ + 1 ≤ m := hDhalf
  have hrootCoeffReal : (2 * (D₃ : ℝ) + 1) ≤ (m : ℝ) := by
    exact_mod_cast hrootCoeffNat
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hdivCoeff : ((2 * (D₃ : ℝ) + 1) / (m : ℝ)) ≤ 1 :=
    (div_le_iff₀ hmreal).2 (by nlinarith [hrootCoeffReal])
  have hcoeff : 1 + (2 * (D₃ : ℝ)) / (m : ℝ) ≤ 2 - 1 / (m : ℝ) := by
    have hident : 1 + (2 * (D₃ : ℝ)) / (m : ℝ) =
        1 + ((2 * (D₃ : ℝ) + 1) / (m : ℝ) - 1 / (m : ℝ)) := by
      field_simp [hmreal.ne']
      ring
    rw [hident]
    linarith
  have hcodeEvent' : ∀ᶠ n : ℕ in Filter.atTop,
      (((sdNat n).length + c_E + 1 : ℕ) : ℝ) ≤ (1 + δ) * Real.logb 2 (n : ℝ) := by
    simpa [δ, Nat.one_mul, Nat.add_assoc] using hcodeEvent
  filter_upwards [hNup, hcodeEvent', hmarginEvent,
    Filter.eventually_ge_atTop (max 1 K)] with n hNupN hcodeN hmargin hn
  have hnpos : 1 ≤ n := le_trans (le_max_left 1 K) hn
  have hnK : K ≤ n := le_trans (le_max_right 1 K) hn
  have hNupN' := hK n hnK
  let sp := shadowParams P m C_N n
  let κ := sp.κ
  let A := (5 * n + 3 + copyOverhead) * sp.RA * sp.RB
  have hκpos : 1 ≤ κ := by
    dsimp [κ, sp, shadowParams, rescale]
    exact Nat.one_le_pow _ _ (by decide)
  have hκpow : κ ^ D₃ * κ ^ D₃ = κ ^ (2 * D₃) := by
    rw [← pow_add]
    congr 1
    omega
  have hfields : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ κ ^ D₃ + D₃ := by
    simpa [sp, κ, shadowParams] using hbnd (rescale m n)
  have hsA : sp.sA ≤ κ ^ D₃ + D₃ := by omega
  have hsB : sp.sB ≤ κ ^ D₃ + D₃ := by omega
  have honePow : 1 ≤ κ ^ D₃ := Nat.one_le_pow _ _ hκpos
  have hDterm : D₃ + 1 ≤ (D₃ + 1) * κ ^ D₃ := by
    calc
      D₃ + 1 = (D₃ + 1) * 1 := by omega
      _ ≤ (D₃ + 1) * κ ^ D₃ := Nat.mul_le_mul_left _ honePow
  have hparamsA : sp.sA + 1 ≤ (D₃ + 2) * κ ^ D₃ := by
    calc
      sp.sA + 1 ≤ κ ^ D₃ + D₃ + 1 := Nat.add_le_add_right hsA 1
      _ = κ ^ D₃ + (D₃ + 1) := by omega
      _ ≤ κ ^ D₃ + (D₃ + 1) * κ ^ D₃ := Nat.add_le_add_left hDterm _
      _ = (D₃ + 2) * κ ^ D₃ := by ring
  have hparamsB : sp.sB + 1 ≤ (D₃ + 2) * κ ^ D₃ := by
    calc
      sp.sB + 1 ≤ κ ^ D₃ + D₃ + 1 := Nat.add_le_add_right hsB 1
      _ = κ ^ D₃ + (D₃ + 1) := by omega
      _ ≤ κ ^ D₃ + (D₃ + 1) * κ ^ D₃ := Nat.add_le_add_left hDterm _
      _ = (D₃ + 2) * κ ^ D₃ := by ring
  have hRA : sp.RA ≤ 2 * ((D₃ + 2) * κ ^ D₃) := by
    calc
      sp.RA ≤ 2 * (sp.sA + 1) := by
        change Cslib.Probability.dyadicSize sp.sA ≤ 2 * (sp.sA + 1)
        exact Cslib.Probability.dyadicSize_le sp.sA
      _ ≤ 2 * ((D₃ + 2) * κ ^ D₃) := Nat.mul_le_mul_left 2 hparamsA
  have hRB : sp.RB ≤ 2 * ((D₃ + 2) * κ ^ D₃) := by
    calc
      sp.RB ≤ 2 * (sp.sB + 1) := by
        change Cslib.Probability.dyadicSize sp.sB ≤ 2 * (sp.sB + 1)
        exact Cslib.Probability.dyadicSize_le sp.sB
      _ ≤ 2 * ((D₃ + 2) * κ ^ D₃) := Nat.mul_le_mul_left 2 hparamsB
  have hRprod : sp.RA * sp.RB ≤ 4 * (D₃ + 2) ^ 2 * κ ^ (2 * D₃) := by
    calc
      sp.RA * sp.RB ≤
          (2 * ((D₃ + 2) * κ ^ D₃)) * (2 * ((D₃ + 2) * κ ^ D₃)) :=
        Nat.mul_le_mul hRA hRB
      _ = 4 * (D₃ + 2) ^ 2 * κ ^ (2 * D₃) := by
        rw [← hκpow]
        ring
  have hfactor : 5 * n + 3 + copyOverhead ≤ (copyOverhead + 8) * n := by
    have hcn : copyOverhead + 3 ≤ (copyOverhead + 3) * n := by
      simpa using Nat.mul_le_mul_left (copyOverhead + 3) hnpos
    calc
      5 * n + 3 + copyOverhead = 5 * n + (copyOverhead + 3) := by omega
      _ ≤ 5 * n + (copyOverhead + 3) * n := Nat.add_le_add_left hcn _
      _ = (copyOverhead + 8) * n := by ring
  have hAupper : A ≤ B * n * κ ^ (2 * D₃) := by
    calc
      A = (5 * n + 3 + copyOverhead) * (sp.RA * sp.RB) := by
        simp [A, Nat.mul_assoc]
      _ ≤ ((copyOverhead + 8) * n) * (4 * (D₃ + 2) ^ 2 * κ ^ (2 * D₃)) :=
        Nat.mul_le_mul hfactor hRprod
      _ = B * n * κ ^ (2 * D₃) := by
        dsimp [B]
        ring
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκreal : 0 < (κ : ℝ) := by exact_mod_cast hκpos
  have hBreal : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hRApos : 0 < sp.RA := by
    change 0 < Cslib.Probability.dyadicSize sp.sA
    exact Cslib.Probability.dyadicSize_pos sp.sA
  have hRBpos : 0 < sp.RB := by
    change 0 < Cslib.Probability.dyadicSize sp.sB
    exact Cslib.Probability.dyadicSize_pos sp.sB
  have hApos : 0 < A := by dsimp [A]; positivity
  have hAreal : 0 < (A : ℝ) := by exact_mod_cast hApos
  have hAupperReal : (A : ℝ) ≤ (B : ℝ) * (n : ℝ) *
      (κ : ℝ) ^ (2 * D₃) := by exact_mod_cast hAupper
  have hlogProd : Real.logb 2 ((B : ℝ) * (n : ℝ) * (κ : ℝ) ^ (2 * D₃)) =
      Real.logb 2 (B : ℝ) + Real.logb 2 (n : ℝ) +
        (2 * (D₃ : ℝ)) * Real.logb 2 (κ : ℝ) := by
    rw [Real.logb_mul (mul_ne_zero hBreal.ne' hnreal.ne') (by positivity)]
    rw [Real.logb_mul hBreal.ne' hnreal.ne', Real.logb_pow]
    push_cast
    ring
  have hpowle : (κ : ℝ) ^ m ≤ (n : ℝ) := by
    exact_mod_cast (rescale_pow_le hmpos (by omega : 1 ≤ n)).1
  have hlogPow : (m : ℝ) * Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (κ : ℝ) ^ m) hpowle
    simpa [Real.logb_pow] using h
  have hlogκ : Real.logb 2 (κ : ℝ) ≤ Real.logb 2 (n : ℝ) / (m : ℝ) :=
    (le_div_iff₀ hmreal).2 (by simpa [mul_comm] using hlogPow)
  have hlogA : Real.logb 2 (A : ℝ) ≤
      Real.logb 2 (B : ℝ) + (1 + (2 * (D₃ : ℝ)) / (m : ℝ)) *
        Real.logb 2 (n : ℝ) := by
    calc
      Real.logb 2 (A : ℝ) ≤
          Real.logb 2 ((B : ℝ) * (n : ℝ) * (κ : ℝ) ^ (2 * D₃)) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hAreal hAupperReal
      _ = Real.logb 2 (B : ℝ) + Real.logb 2 (n : ℝ) +
          (2 * (D₃ : ℝ)) * Real.logb 2 (κ : ℝ) := hlogProd
      _ ≤ Real.logb 2 (B : ℝ) + Real.logb 2 (n : ℝ) +
          (2 * (D₃ : ℝ)) *
            (Real.logb 2 (n : ℝ) / (m : ℝ)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogκ (by positivity))
      _ = Real.logb 2 (B : ℝ) +
          (1 + (2 * (D₃ : ℝ)) / (m : ℝ)) * Real.logb 2 (n : ℝ) := by ring
  have hsizeA : (A.size : ℝ) ≤ Real.logb 2 (A : ℝ) + 1 := by
    calc
      (A.size : ℝ) ≤ (Nat.log 2 A : ℝ) + 1 := by
        exact_mod_cast (Nat.size_le_log_two_add_one A)
      _ ≤ Real.logb 2 (A : ℝ) + 1 := by
        exact add_le_add (Real.natLog_le_logb A 2) le_rfl
  have hcoeffMul :
      (1 + (2 * (D₃ : ℝ)) / (m : ℝ)) * Real.logb 2 (n : ℝ) ≤
        (2 - 1 / (m : ℝ)) * Real.logb 2 (n : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff (Real.logb_nonneg one_lt_two (by exact_mod_cast hnpos))
  have hsizeA8 : ((A.size + 8 : ℕ) : ℝ) ≤
      (2 - 1 / (m : ℝ)) * Real.logb 2 (n : ℝ) + Kreal := by
    have h := hsizeA
    have h' := hlogA
    dsimp [Kreal]
    push_cast
    linarith
  have hgapn : Kreal ≤ gap * Real.logb 2 (n : ℝ) := hmargin
  have hcoefFinal : 2 - 1 / (m : ℝ) + gap = 2 - 1 / (2 * (m : ℝ)) := by
    dsimp [gap]
    field_simp [hmreal.ne']
    ring
  have hsizeA8' : ((A.size + 8 : ℕ) : ℝ) ≤
      (2 - 1 / (2 * (m : ℝ))) * Real.logb 2 (n : ℝ) := by
    calc
      _ ≤ (2 - 1 / (m : ℝ)) * Real.logb 2 (n : ℝ) + Kreal := hsizeA8
      _ ≤ (2 - 1 / (m : ℝ)) * Real.logb 2 (n : ℝ) +
          gap * Real.logb 2 (n : ℝ) := add_le_add le_rfl hgapn
      _ = (2 - 1 / (2 * (m : ℝ))) * Real.logb 2 (n : ℝ) := by rw [← add_mul, hcoefFinal]
  have hsigReal : (σN n : ℝ) ≤ (C_N : ℝ) * Real.logb 2 (n : ℝ) := by
    have hlogNat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.natLog_le_logb n 2
    have hNupReal : (σN n : ℝ) ≤ (C_N : ℝ) * (Nat.log 2 n : ℝ) := by
      exact_mod_cast hNupN'
    calc
      (σN n : ℝ) ≤ (C_N : ℝ) * (Nat.log 2 n : ℝ) := hNupReal
      _ ≤ (C_N : ℝ) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogNat (by positivity)
  have htotalReal :
      (((sdNat n).length + c_E + 1 + A.size + 8 + σN n : ℕ) : ℝ) ≤
        (C_N + 3 : ℝ) * Real.logb 2 (n : ℝ) := by
    have hcodeN' := hcodeN
    push_cast at hcodeN'
    have hlognNonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hnpos : (1 : ℝ) ≤ (n : ℝ))
    have hsumCoeff : (1 + δ) + (2 - 1 / (2 * (m : ℝ))) + (C_N : ℝ) ≤
        (C_N + 3 : ℝ) := by
      calc
        (1 + δ) + (2 - 1 / (2 * (m : ℝ))) + (C_N : ℝ) =
            (C_N : ℝ) + 3 - 1 / (4 * (m : ℝ)) := by
              dsimp [δ]
              field_simp [hmreal.ne']
              ring
        _ ≤ (C_N + 3 : ℝ) := by
          have hnonneg : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
          linarith
    calc
      (((sdNat n).length + c_E + 1 + A.size + 8 + σN n : ℕ) : ℝ) =
          ((sdNat n).length : ℝ) + c_E + 1 + (A.size : ℝ) + 8 + σN n := by
            push_cast
            ring
      _ ≤ ((1 + δ) * Real.logb 2 (n : ℝ)) +
          (2 - 1 / (2 * (m : ℝ))) * Real.logb 2 (n : ℝ) +
            (C_N : ℝ) * Real.logb 2 (n : ℝ) := by
        nlinarith [hcodeN', hsizeA8', hsigReal]
      _ = ((1 + δ) + (2 - 1 / (2 * (m : ℝ))) + (C_N : ℝ)) *
          Real.logb 2 (n : ℝ) := by ring
      _ ≤ (C_N + 3 : ℝ) * Real.logb 2 (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsumCoeff hlognNonneg
  have hLsize : Real.logb 2 (n : ℝ) ≤ (n.size : ℝ) := by
    have hnpow : (n : ℝ) < (2 : ℝ) ^ n.size := by
      exact_mod_cast Nat.lt_size_self n
    have hloglt := Real.logb_lt_logb one_lt_two hnreal hnpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hloglt
    simpa using hloglt.le
  have hbudgetReal :
      (((sdNat n).length + c_E + 1 + A.size + 8 + σN n : ℕ) : ℝ) ≤
        (C_N + 3 : ℝ) * (n.size : ℝ) := by
    calc
      _ ≤ (C_N + 3 : ℝ) * Real.logb 2 (n : ℝ) := htotalReal
      _ ≤ (C_N + 3 : ℝ) * (n.size : ℝ) :=
        mul_le_mul_of_nonneg_left hLsize (by positivity)
  have hbudgetNat :
      (sdNat n).length + c_E + 1 + A.size + 8 + σN n ≤ (C_N + 3) * n.size := by
    exact_mod_cast hbudgetReal
  change (sdNat n).length + c_E + 1 + A.size + 8 + σN n ≤ (C_N + 3) * n.size
  exact hbudgetNat

/-- Coding the sampled transcript and using the uniform-string point-mass bound shows that an
accepted outcome outside the surprise tail is a NO instance. -/
private theorem no_probability_outside_tail
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D_P C_P D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 2 ≤ m) {t σY σN Δ : ℕ → ℕ}
    (hNup : ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C_N * Nat.log 2 n)
    (c_E : ℕ)
    (hcode : ∀ n : ℕ, ∀ y : List Bool,
      0 < samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
        (shadowSamplerCoins P m C_N) n y →
      plain y ≤
        (((sdNat n).length +
          ⌈-Real.logb 2
            (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
              (shadowSamplerCoins P m C_N) n y).toReal⌉₊ + c_E : ℕ) : ℕ∞))
    (hpoint : ∀ n : ℕ, ∀ out : ShadowOutcome,
      out ∈ (shadowIdealExperiment P m C_N n).support → out.accepted = true →
      (shadowIdeal_not_no_prob_le_idealYLaw P m C_N n
        (Cslib.Crypto.encBitsTriple out.inst)).toReal ≤
        (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n out.inst.1).toReal *
          (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ out : ShadowOutcome, out ∈ (shadowIdealExperiment P m C_N n).support →
        out.accepted = true →
        out.inst ∉ ((RIKtP t σY σN).restrict (QDelta t Δ)).no →
        Cslib.Crypto.encBitsTriple out.inst ∈
      shadowIdeal_not_no_prob_le_surpriseTail P m C_N n := by
  have hlen := shadowParams_length_eq (P := P) (D₃ := D₃) (C₃ := D₃)
    (m := m) (C_N := C_N) hP (by omega) hbnd
  have hbudget :=
    eventual_no_coding_budget
      hbnd hm hNup c_E
  filter_upwards [hlen, hbudget] with n hlen hbudget
  intro out hout hacc hnotNo
  obtain ⟨hπlen, hxy, hzlen, _⟩ :=
    shadowExperiment_inst_of_accepted hfix false hlen hout hacc
  have hshape : out.inst.1.length = n ∧ out.inst.2.1 = out.inst.2.2 ∧
      out.inst.2.1.length = n := ⟨hπlen, hxy, hzlen⟩
  by_contra houtside
  have hno := outside_tail_implies_no
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N)
    (t := t) (σY := σY) (σN := σN) (Δ := Δ) (n := n) (out := out)
    c_E hcode hpoint hout hacc hshape hbudget houtside
  exact hnotNo hno

/-- Ideal NO bound: if `σN n ≤ C_N log₂ n` eventually and `m ≥ 2 D₃ + 2`, then eventually the
ideal experiment puts mass at most `1 / (128 RA RB)` on accepted instances that are not
no-instances. -/
theorem shadowIdeal_not_no_prob_le {P : Cslib.Crypto.MachineProtocol}
    (hP : P.IsPoly) (hfix : P.FixedLength) {D_P C_P D₃ m C_N : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 2 ≤ m) {t σY σN Δ : ℕ → ℕ}
    (hNup : ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C_N * Nat.log 2 n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ((shadowIdealExperiment P m C_N n).toOuterMeasure
        {out | out.accepted ∧ out.inst ∉ ((RIKtP t σY σN).restrict (QDelta t Δ)).no}).toReal ≤
        1 / (128 * (sp.RA : ℝ) * sp.RB) := by
  obtain ⟨c_E, hcode⟩ :=
    sampler_surprise_code_bound hP hm
  have hpoint : ∀ n : ℕ, ∀ out : ShadowOutcome,
      out ∈ (shadowIdealExperiment P m C_N n).support → out.accepted = true →
      (shadowIdeal_not_no_prob_le_idealYLaw P m C_N n
        (Cslib.Crypto.encBitsTriple out.inst)).toReal ≤
        (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
          (shadowSamplerCoins P m C_N) n out.inst.1).toReal *
          (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).ℓ := by
    intro n out hout hacc
    exact ideal_point_mass hT m C_N n hout
  filter_upwards
    [ideal_tail_mass hP hfix hbnd hm,
      no_probability_outside_tail hP hfix hbnd hm hNup
        c_E hcode hpoint] with n htail houtside
  let exp := shadowIdealExperiment P m C_N n
  let image := fun out : ShadowOutcome =>
    if out.accepted then Cslib.Crypto.encBitsTriple out.inst else []
  let bad : Set ShadowOutcome :=
    {out | out.accepted ∧ out.inst ∉ ((RIKtP t σY σN).restrict (QDelta t Δ)).no}
  let tail := shadowIdeal_not_no_prob_le_surpriseTail P m C_N n
  have hsub : bad ∩ exp.support ⊆ image ⁻¹' tail := by
    intro out hout
    rcases hout with ⟨⟨hacc, hnotNo⟩, hsupp⟩
    change out.accepted = true at hacc
    have htail' := houtside out hsupp hacc hnotNo
    change image out ∈ tail
    simpa [image, tail, hacc] using htail'
  have hprob : (exp.toOuterMeasure bad).toReal ≤
      ((shadowIdeal_not_no_prob_le_idealYLaw P m C_N n).toOuterMeasure tail).toReal := by
    calc
      (exp.toOuterMeasure bad).toReal =
          (exp.toOuterMeasure (bad ∩ exp.support)).toReal := by
            rw [PMF.toOuterMeasure_apply_inter_support]
      _ ≤ (exp.toOuterMeasure (image ⁻¹' tail)).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono exp hsub
      _ = ((shadowIdeal_not_no_prob_le_idealYLaw P m C_N n).toOuterMeasure tail).toReal := by
        dsimp [exp, image, shadowIdeal_not_no_prob_le_idealYLaw]
        rw [PMF.toOuterMeasure_map_apply]
  simpa [exp, bad, tail, shadowIdeal_not_no_prob_le_idealYLaw,
    shadowIdeal_not_no_prob_le_surpriseTail] using hprob.trans htail

/-- Frequent advantage: given the real YES and ideal NO bounds and an amplified slice solver,
for infinitely many `n` the distinguisher has Goldreich–Levin advantage at least
`1 / (10 RA RB)`. -/
theorem glAdvantage_shadowDistinguisher_frequently_ge
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    {D₃ m C_N : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (hm : 2 * D₃ + 1 ≤ m)
    {t σY σN Δ : ℕ → ℕ} {p_amp : Polynomial ℕ} {V_amp : Triple × List Bool → Bool}
    (hreal : ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      1 / (8 * (sp.RA : ℝ) * sp.RB) ≤
        ((shadowRealExperiment P m C_N n).toOuterMeasure
          {out | out.accepted ∧ (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 ∧
            out.inst ∈ ((RIKtP t σY σN).restrict (QDelta t Δ)).yes}).toReal)
    (hideal : ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      ((shadowIdealExperiment P m C_N n).toOuterMeasure
        {out | out.accepted ∧ out.inst ∉ ((RIKtP t σY σN).restrict (QDelta t Δ)).no}).toReal ≤
        1 / (128 * (sp.RA : ℝ) * sp.RB))
    (hslice : ∃ᶠ ms : ℕ in Filter.atTop,
      (((RIKtP t σY σN).restrict (QDelta t Δ)).restrict
        (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple ms)).promise.Nonempty ∧
      ∀ a : Triple, (Cslib.Crypto.encBitsTriple a).length = ms →
        (a ∈ ((RIKtP t σY σN).restrict (QDelta t Δ)).yes →
          (((Finset.univ.filter fun r : Fin (p_amp.eval ms) → Bool =>
              V_amp (a, List.ofFn r) = false).card : ℝ) / 2 ^ (p_amp.eval ms)) ≤
            (2 : ℝ)⁻¹ ^ ms) ∧
        (a ∈ ((RIKtP t σY σN).restrict (QDelta t Δ)).no →
          (((Finset.univ.filter fun r : Fin (p_amp.eval ms) → Bool =>
              V_amp (a, List.ofFn r) = true).card : ℝ) / 2 ^ (p_amp.eval ms)) ≤
            (2 : ℝ)⁻¹ ^ ms)) :
    ∃ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      1 / (10 * (sp.RA : ℝ) * sp.RB) ≤
        Cslib.Crypto.glAdvantage (shadowDistinguisher P m C_N p_amp V_amp n)
          ((P.toKeyExchange.execute sp.κ).map (fun o => (o.transcript, o.aliceKey)))
          sp.keyL sp.ℓ (shadowDistCoins P m C_N p_amp n) := by
  let Q := (RIKtP t σY σN).restrict (QDelta t Δ)
  have hshape {a : Triple} (ha : a ∈ Q.promise) :
      a.1.length = a.2.1.length ∧ a.2.1.length = a.2.2.length := by
    change a ∈ ((RIKtP t σY σN).yes ∩ QDelta t Δ) ∪
      ((RIKtP t σY σN).no ∩ QDelta t Δ) at ha
    rcases ha with hy | hn
    · have hy' := hy.1
      rcases hy' with ⟨hy, _⟩
      simp only [rikYesRaw, Set.mem_ofPred_eq] at hy
      exact ⟨hy.1, hy.2.1⟩
    · have hn' := hn.1
      change a ∈ rikNoRaw σN at hn'
      simp only [rikNoRaw, Set.mem_ofPred_eq] at hn'
      exact ⟨hn'.1, hn'.2.1⟩
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      ∀ a : Triple, (Cslib.Crypto.encBitsTriple a).length = 5 * n + 2 →
        (a ∈ Q.yes →
          (((Finset.univ.filter fun r : Fin (p_amp.eval (5 * n + 2)) → Bool =>
              V_amp (a, List.ofFn r) = false).card : ℝ) / 2 ^ (p_amp.eval (5 * n + 2))) ≤
            (2 : ℝ)⁻¹ ^ (5 * n + 2)) ∧
        (a ∈ Q.no →
          (((Finset.univ.filter fun r : Fin (p_amp.eval (5 * n + 2)) → Bool =>
              V_amp (a, List.ofFn r) = true).card : ℝ) / 2 ^ (p_amp.eval (5 * n + 2))) ≤
            (2 : ℝ)⁻¹ ^ (5 * n + 2)) := by
    rw [Filter.frequently_atTop] at hslice ⊢
    intro N
    obtain ⟨ms, hms, ⟨hne, herr⟩⟩ := hslice (5 * N + 2)
    rcases hne with ⟨a, ha⟩
    change a ∈
      ((Q.yes ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple ms) ∪
        (Q.no ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple ms)) at ha
    have hlen : (Cslib.Crypto.encBitsTriple a).length = ms := by
      rcases ha with hy | hn
      · exact hy.2
      · exact hn.2
    have haPromise : a ∈ Q.promise := by
      change a ∈ Q.yes ∪ Q.no
      rcases ha with hy | hn
      · exact Or.inl hy.1
      · exact Or.inr hn.1
    obtain ⟨heq₁, heq₂⟩ := hshape haPromise
    have henc : (Cslib.Crypto.encBitsTriple a).length = 5 * a.1.length + 2 := by
      simp [Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.encProd_apply,
        Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.length_delimit, heq₁, heq₂]
      omega
    have hms : ms = 5 * a.1.length + 2 := hlen.symm.trans henc
    have hN : N ≤ a.1.length := by omega
    refine ⟨a.1.length, by omega, ?_⟩
    intro b hb
    have hbms : (Cslib.Crypto.encBitsTriple b).length = ms := by omega
    constructor
    · intro hy
      rw [← hms]
      exact (herr b hbms).1 hy
    · intro hn
      rw [← hms]
      exact (herr b hbms).2 hn
  have hlen := shadowParams_length_eq (D₃ := D₃) (C₃ := D₃) (m := m)
    (C_N := C_N) hP hm hbnd
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ)⁻¹ ^ (5 * n + 2) ≤
        1 / (144 * ((shadowParams P m C_N n).RA : ℝ) *
          (shadowParams P m C_N n).RB) := by
    filter_upwards [Filter.eventually_atTop.2
      ⟨max 12 (D₃ + 1), fun _ hn => hn⟩] with n hn
    have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hn
    have hnD : D₃ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : 1 ≤ n := by omega
    let sp := shadowParams P m C_N n
    have hκpos : 1 ≤ sp.κ := by
      change 1 ≤ 2 ^ (Nat.log 2 n / m)
      exact Nat.one_le_pow' _ _
    have hκm : sp.κ ^ m ≤ n := by
      change (rescale m n) ^ m ≤ n
      exact (rescale_pow_le (by omega) hnpos).1
    have hκD : sp.κ ^ D₃ ≤ n := by
      calc
        sp.κ ^ D₃ ≤ sp.κ ^ m := pow_le_pow_right' hκpos (by omega)
        _ ≤ n := hκm
    have hsum := hbnd sp.κ
    have hA : P.coinsA sp.κ ≤ n + D₃ := by omega
    have hB : P.coinsB sp.κ ≤ n + D₃ := by omega
    have hRA : sp.RA ≤ 2 * (n + D₃ + 1) := by
      change Cslib.Probability.dyadicSize (P.coinsA sp.κ) ≤ _
      calc
        _ ≤ 2 * (P.coinsA sp.κ + 1) := Cslib.Probability.dyadicSize_le _
        _ ≤ 2 * (n + D₃ + 1) := Nat.mul_le_mul_left 2 (by omega)
    have hRB : sp.RB ≤ 2 * (n + D₃ + 1) := by
      change Cslib.Probability.dyadicSize (P.coinsB sp.κ) ≤ _
      calc
        _ ≤ 2 * (P.coinsB sp.κ + 1) := Cslib.Probability.dyadicSize_le _
        _ ≤ 2 * (n + D₃ + 1) := Nat.mul_le_mul_left 2 (by omega)
    have hRAn : sp.RA ≤ 4 * n := by omega
    have hRBn : sp.RB ≤ 4 * n := by omega
    have hprod : sp.RA * sp.RB ≤ 16 * n ^ 2 := by
      calc
        sp.RA * sp.RB ≤ (4 * n) * (4 * n) := Nat.mul_le_mul hRAn hRBn
        _ = 16 * n ^ 2 := by ring
    have hpowSq : n ^ 2 ≤ 2 ^ (2 * n) := by
      have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul n
      omega
    have hpow2304 : 2304 ≤ 2 ^ n := by
      calc
        2304 ≤ 2 ^ 12 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right' (by norm_num) hn12
    have hpowNat : 2304 * n ^ 2 ≤ 2 ^ (3 * n) := by
      calc
        2304 * n ^ 2 ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul hpow2304 hpowSq
        _ = 2 ^ (3 * n) := by rw [← pow_add]; congr 1; omega
    have hprodCast : (sp.RA : ℝ) * (sp.RB : ℝ) ≤ 16 * (n : ℝ) ^ 2 := by
      exact_mod_cast hprod
    have hden : 144 * (sp.RA : ℝ) * (sp.RB : ℝ) ≤ 2304 * (n : ℝ) ^ 2 := by
      calc
        144 * (sp.RA : ℝ) * (sp.RB : ℝ) =
            144 * ((sp.RA : ℝ) * (sp.RB : ℝ)) := by ring
        _ ≤ 144 * (16 * (n : ℝ) ^ 2) := by gcongr
        _ = 2304 * (n : ℝ) ^ 2 := by ring
    have hpowCast : 2304 * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * n) := by
      exact_mod_cast hpowNat
    have hinv := one_div_le_one_div_of_le
      (by positivity : 0 < 2304 * (n : ℝ) ^ 2) hpowCast
    have hRApos : 0 < sp.RA := by
      change 0 < Cslib.Probability.dyadicSize (P.coinsA sp.κ)
      exact Nat.zero_lt_of_lt (Cslib.Probability.lt_dyadicSize _)
    have hRBpos : 0 < sp.RB := by
      change 0 < Cslib.Probability.dyadicSize (P.coinsB sp.κ)
      exact Nat.zero_lt_of_lt (Cslib.Probability.lt_dyadicSize _)
    have hdenPos : 0 < 144 * (sp.RA : ℝ) * (sp.RB : ℝ) := by positivity
    have hinv' := one_div_le_one_div_of_le hdenPos hden
    have hdecay : (2 : ℝ)⁻¹ ^ (5 * n + 2) ≤ (2 : ℝ)⁻¹ ^ (3 * n) := by
      rw [show 5 * n + 2 = 3 * n + (2 * n + 2) by omega, pow_add]
      have hbase : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
      have htail : (2 : ℝ)⁻¹ ^ (2 * n + 2) ≤ 1 :=
        pow_le_one₀ (by positivity) hbase
      calc
        (2 : ℝ)⁻¹ ^ (3 * n) * (2 : ℝ)⁻¹ ^ (2 * n + 2) ≤
            (2 : ℝ)⁻¹ ^ (3 * n) * 1 :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (3 * n) := by ring
    calc
      (2 : ℝ)⁻¹ ^ (5 * n + 2) ≤ (2 : ℝ)⁻¹ ^ (3 * n) := hdecay
      _ = 1 / (2 : ℝ) ^ (3 * n) := by simp
      _ ≤ 1 / (2304 * (n : ℝ) ^ 2) := hinv
      _ ≤ 1 / (144 * (sp.RA : ℝ) * (sp.RB : ℝ)) := hinv'
  have hevent := hreal.and (hideal.and (hlen.and
    (hsmall.and (Filter.eventually_ge_atTop 1))) )
  have hall := hfreq.and_eventually hevent
  refine hall.mono ?_
  rintro n ⟨hgood, hr, hi, hl, hs, hn1⟩
  have hnone : ∀ (real : Bool) {out : ShadowOutcome},
      out ∈ (shadowExperiment P m C_N n real).support → out.accepted = true →
        out.inst.1.length = n ∧ out.inst.2.1 = out.inst.2.2 ∧ out.inst.2.1.length = n ∧
          (Cslib.Crypto.encBitsTriple out.inst).length = 5 * n + 2 :=
    fun real out ho ha => shadowExperiment_inst_of_accepted hfix real hl ho ha
  refine glAdvantage_shadowDistinguisher_ge_of_bounds (P := P) (m := m) (C_N := C_N)
    (n := n) (p_amp := p_amp) (V_amp := V_amp)
    (Yset := {i : Triple | (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2 ∧ i ∈ Q.yes})
    (Nset := {i : Triple | (Cslib.Crypto.encBitsTriple i).length = 5 * n + 2 ∧ i ∈ Q.no})
    (e := (2 : ℝ)⁻¹ ^ (5 * n + 2)) ?_ ?_ ?_ ?_ (by positivity) hs
  · simpa [Q] using hr
  · refine le_trans (ENNReal.toReal_mono ?_ ?_) hi
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (((shadowIdealExperiment P m C_N n).toOuterMeasure.mono (Set.subset_univ _)).trans
          (((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le))
    · apply PMF.toOuterMeasure_mono
      rintro out ⟨⟨hacc, hnot⟩, hsupp⟩
      obtain ⟨_, _, _, henc⟩ := hnone false hsupp hacc
      refine ⟨hacc, fun hno => hnot ⟨henc, hno⟩⟩
  · intro i hiY
    obtain ⟨hlenI, hyes⟩ := hiY
    rw [Cslib.BitString.uniformList_map_apply]
    have herr := (hgood i hlenI).1 hyes
    change _ ≤ (2 : ℝ)⁻¹ ^ (5 * n + 2)
    simpa [ENNReal.toReal_div] using herr
  · intro i hiN
    obtain ⟨hlenI, hno⟩ := hiN
    rw [Cslib.BitString.uniformList_map_apply]
    have herr := (hgood i hlenI).2 hno
    change _ ≤ (2 : ℝ)⁻¹ ^ (5 * n + 2)
    simpa [ENNReal.toReal_div] using herr

end Cslib.Kolmogorov
