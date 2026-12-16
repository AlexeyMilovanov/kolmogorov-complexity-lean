/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementConverse.Replay
-- needs the bodies of `aliceEvents` and `bobEvents` in the polynomial-time proofs.
import all KolmogorovFrontier.KeyAgreementConverse.Replay
public import KolmogorovFrontier.KeyAgreementAmp.Operations
public import KolmogorovFrontier.KeyAgreementHardness.Hardness
public import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime

/-!
# The replay-and-reconcile key-agreement protocol

A weak key-agreement protocol built from the interactive Kolmogorov problem. In the first phase
each party samples a short program (a length index and a pool of `2 n` bits) and replays it,
for `T n` steps, against the messages of the other party; at the end each party outputs the first
output of its replay, and Bob corrects his output by running a short conditional program (an index
whose value `0` means "no correction"). In the second phase a universal-hash equality test removes
the runs in which the two outputs differ: Alice sends a random seed and the hash of her output,
Bob answers with one acceptance bit, and both parties output their value if the test accepted and
`0^n` otherwise. The disagreement of the protocol is at most `2^{-hashLen n}`.

## Main definitions

* `Cslib.Crypto.RikParams`: the parameters (clock, hash length, correction budget) and their
  length schedules.
* `Cslib.Crypto.rikPhase1`: the replay phase, with its coin layout and Bob's correction.
* `Cslib.Crypto.eqTest`, `Cslib.Crypto.rikProtocol`: the equality test and the weak protocol.
* `Cslib.Crypto.rikCanon`: the transcript of an accepting run.

## Main results

* `Cslib.Crypto.rikProtocol_isPoly`, `Cslib.Crypto.rikProtocol_keyLength`: the protocol is
  polynomial-time and its keys have length `n`.
* `Cslib.Crypto.rikProtocol_run_good`: on coins that select a run of a program pair and a
  correct correction, the transcript is canonical and both keys are the first output.
* `Cslib.Crypto.uniformList_wordHash_collision_le`: the word hash is two-universal.
* `Cslib.Crypto.rikProtocol_disagreement_le`: disagreement at most `2^{-hashLen n}`.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Protocol 4.2.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Appendix D.
-/

@[expose] public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov

namespace Cslib.Crypto

/-- The parameters of the weak protocol: the clock `n ^ timeDeg + timeAdd`, the hash exponent
`hashNum / hashDen` and the correction exponent `corrNum / corrDen`. -/
structure RikParams where
  /-- The degree of the clock. -/
  timeDeg : ℕ
  /-- The additive constant of the clock. -/
  timeAdd : ℕ
  /-- The numerator of the hash exponent. -/
  hashNum : ℕ
  /-- The denominator of the hash exponent. -/
  hashDen : ℕ
  /-- The numerator of the correction exponent. -/
  corrNum : ℕ
  /-- The denominator of the correction exponent. -/
  corrDen : ℕ

namespace RikParams

/-- Validity of parameters: a positive hash exponent and positive denominators. -/
def Valid (p : RikParams) : Prop := 0 < p.hashNum ∧ 0 < p.hashDen ∧ 0 < p.corrDen

/-- The clock `T n = n ^ timeDeg + timeAdd`. -/
def T (p : RikParams) (n : ℕ) : ℕ := n ^ p.timeDeg + p.timeAdd

/-- The hash length `⌈(hashNum / hashDen) (⌊log₂ n⌋ + 1)⌉`. -/
def hashLen (p : RikParams) (n : ℕ) : ℕ :=
  (p.hashNum * (Nat.log 2 n + 1) + p.hashDen - 1) / p.hashDen

/-- The length budget of the correction program, `⌊(corrNum / corrDen) ⌊log₂ n⌋⌋`. -/
def corrLen (p : RikParams) (n : ℕ) : ℕ := p.corrNum * Nat.log 2 n / p.corrDen

/-- The length of the index of a program length `≤ 2 n`. -/
def idxLen (n : ℕ) : ℕ := Nat.log 2 (2 * n) + 1

/-- The length of an index that can represent every value from `0` through `corrLen n + 1`. -/
def corrIdxLen (p : RikParams) (n : ℕ) : ℕ := Nat.log 2 (p.corrLen n + 1) + 1

/-- The description cost: two length indices, the correction index and the correction budget. -/
def costLen (p : RikParams) (n : ℕ) : ℕ := 2 * idxLen n + p.corrIdxLen n + p.corrLen n

/-- The number of bits Alice sends in the equality test: a seed of `hashLen n · n` bits and a
digest of `hashLen n` bits. -/
def eqLen (p : RikParams) (n : ℕ) : ℕ := p.hashLen n * n + p.hashLen n

/-- The hash exponent `hashNum / hashDen` as a real number. -/
noncomputable def hashExp (p : RikParams) : ℝ := (p.hashNum : ℝ) / p.hashDen

/-- The correction exponent `corrNum / corrDen` as a real number. -/
noncomputable def corrExp (p : RikParams) : ℝ := (p.corrNum : ℝ) / p.corrDen

/-- All length schedules are computable in polynomial time from unary to unary. -/
theorem computableInPolyTime_schedules (p : RikParams) :
    Turing.MultiTapeTM.ComputableInPolyTime p.T Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime p.hashLen Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime p.corrLen Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime idxLen Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime p.corrIdxLen Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime p.eqLen Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary := by
  have hH : Turing.MultiTapeTM.ComputableInPolyTime p.hashLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary := by unfold hashLen; polytime
  refine ⟨?_, hH, ?_, ?_, ?_, ?_⟩
  · unfold T; polytime
  · unfold corrLen; polytime
  · unfold idxLen; polytime
  · unfold corrIdxLen corrLen; polytime
  · unfold eqLen
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hH .id') hH

/-- Every program length `≤ 2 n` fits into the length index. -/
theorem lt_two_pow_idxLen (n : ℕ) : 2 * n < 2 ^ idxLen n :=
  Nat.lt_pow_succ_log_self (by norm_num) (2 * n)

/-- Every correction index value `≤ corrLen n + 1` fits into the correction index. -/
theorem lt_two_pow_corrIdxLen (p : RikParams) (n : ℕ) : p.corrLen n + 1 < 2 ^ p.corrIdxLen n :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- For valid parameters the hash length is positive. -/
theorem one_le_hashLen {p : RikParams} (hp : p.Valid) (n : ℕ) : 1 ≤ p.hashLen n := by
  rcases hp with ⟨hnum, hden, _⟩
  unfold hashLen
  apply (Nat.le_div_iff_mul_le hden).2
  have hprod : 0 < p.hashNum * (Nat.log 2 n + 1) :=
    Nat.mul_pos hnum (Nat.succ_pos _)
  omega

/-- For valid parameters and `n ≥ 1`, `2^{-hashLen n} ≤ n^{-hashExp}`. -/
theorem two_pow_neg_hashLen_le {p : RikParams} (hp : p.Valid) {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ENNReal)⁻¹) ^ p.hashLen n ≤ ENNReal.ofReal ((n : ℝ) ^ (-p.hashExp)) := by
  have hnum : 0 < p.hashNum := hp.1
  have hden : 0 < p.hashDen := hp.2.1
  have hdenR : 0 < (p.hashDen : ℝ) := Nat.cast_pos.mpr hden
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let a : ℕ := p.hashNum * (Nat.log 2 n + 1)
  let b : ℕ := p.hashDen
  have hdiv := Nat.mod_add_div (a + b - 1) b
  have hrem := Nat.mod_lt (a + b - 1) (show 0 < b by simp [b, hden])
  have hquot : a ≤ b * ((a + b - 1) / b) := by omega
  have hquot' : a ≤ b * p.hashLen n := by
    simpa [a, b, RikParams.hashLen] using hquot
  have hquotR : (a : ℝ) ≤ (p.hashDen : ℝ) * (p.hashLen n : ℝ) := by
    exact_mod_cast hquot'
  have hratio : (a : ℝ) / (p.hashDen : ℝ) ≤ (p.hashLen n : ℝ) := by
    rw [div_le_iff₀ hdenR]
    nlinarith [hquotR]
  have hratioEq : (p.hashExp * ((Nat.log 2 n + 1 : ℕ) : ℝ)) =
      (a : ℝ) / (p.hashDen : ℝ) := by
    dsimp [RikParams.hashExp, a]
    push_cast
    ring
  have hlog : Real.logb 2 (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hpow : n < 2 ^ (Nat.log 2 n + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) n
    have hpowR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast hpow
    calc
      Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.logb_lt_logb (by norm_num) hnR hpowR
      _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow]
        simp
  have hexp_nonneg : 0 ≤ p.hashExp := by
    dsimp [RikParams.hashExp]
    positivity
  have hbound : p.hashExp * Real.logb 2 (n : ℝ) ≤ (p.hashLen n : ℝ) := by
    calc
      p.hashExp * Real.logb 2 (n : ℝ) ≤
          p.hashExp * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog.le hexp_nonneg
      _ = (a : ℝ) / (p.hashDen : ℝ) := hratioEq
      _ ≤ (p.hashLen n : ℝ) := hratio
  have hpowId : (2 : ℝ) ^ (-(p.hashLen n : ℝ)) = ((2 : ℝ)⁻¹) ^ p.hashLen n := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hleft : ((2 : ENNReal)⁻¹) ^ p.hashLen n =
      ENNReal.ofReal ((2 : ℝ) ^ (-(p.hashLen n : ℝ))) := by
    have hbase : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    calc
      ((2 : ENNReal)⁻¹) ^ p.hashLen n =
          (ENNReal.ofReal ((2 : ℝ)⁻¹)) ^ p.hashLen n := by rw [hbase]
      _ = ENNReal.ofReal (((2 : ℝ)⁻¹) ^ p.hashLen n) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(p.hashLen n : ℝ))) := by rw [hpowId.symm]
  have hreal : (2 : ℝ) ^ (-(p.hashLen n : ℝ)) ≤ (n : ℝ) ^ (-p.hashExp) := by
    calc
      (2 : ℝ) ^ (-(p.hashLen n : ℝ)) ≤
          (2 : ℝ) ^ (-(p.hashExp * Real.logb 2 (n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hbound)
      _ = (n : ℝ) ^ (-p.hashExp) := by
        rw [show -(p.hashExp * Real.logb 2 (n : ℝ)) =
          Real.logb 2 (n : ℝ) * (-p.hashExp) by ring,
          Real.rpow_mul (by norm_num) (Real.logb 2 (n : ℝ)) (-p.hashExp),
          Real.rpow_logb (by norm_num) (by norm_num) hnR]
  calc
    ((2 : ENNReal)⁻¹) ^ p.hashLen n = ENNReal.ofReal ((2 : ℝ) ^ (-(p.hashLen n : ℝ))) := hleft
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (-p.hashExp)) := ENNReal.ofReal_le_ofReal hreal

private lemma eventually_le_corrLen_div_lower (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≥ (a : ℝ) / (b : ℝ) - 1 := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hm : a % b < b := Nat.mod_lt _ (by omega)
  have hnat : a < b * (a / b + 1) := by
    calc
      a = a % b + b * (a / b) := (Nat.mod_add_div a b).symm
      _ < b + b * (a / b) := Nat.add_lt_add_right hm _
      _ = b * (a / b + 1) := by ring
  have hnatR : (a : ℝ) < (b : ℝ) * ((a / b : ℕ) + 1) := by
    exact_mod_cast hnat
  have hdiv : (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hbR).2
    nlinarith [hnatR]
  linarith

/-- If `d < corrExp` and eventually `Δ n ≤ d log₂ n`, then eventually `Δ n ≤ corrLen n`. -/
theorem eventually_le_corrLen {p : RikParams} (hp : p.Valid) {Δ : ℕ → ℕ} {d : ℝ}
    (hd : d < p.corrExp)
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n) :
    ∀ᶠ n : ℕ in Filter.atTop, Δ n ≤ p.corrLen n := by
  have hcorrDen : 0 < p.corrDen := hp.2.2
  have hcorrExp_nonneg : 0 ≤ p.corrExp := by
    unfold corrExp
    positivity
  have hgap : 0 < p.corrExp - d := by linarith
  have hlogLarge : ∀ᶠ n : ℕ in Filter.atTop,
      p.corrExp + 1 ≤ (p.corrExp - d) * Real.logb 2 n := by
    have hlogTendsto : Filter.Tendsto (fun n : ℕ => Real.logb 2 n)
        Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [hlogTendsto.eventually_ge_atTop
      ((p.corrExp + 1) / (p.corrExp - d))] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn (le_of_lt hgap)
    have hcancel : (p.corrExp - d) * ((p.corrExp + 1) / (p.corrExp - d)) =
        p.corrExp + 1 := by
      field_simp
    linarith
  filter_upwards [hΔ, hlogLarge] with n hΔn hlogn
  have hlogFloor : Real.logb 2 n < (Nat.log 2 n : ℝ) + 1 := by
    have hfloorNat : ⌊Real.logb 2 (n : ℝ)⌋₊ = Nat.log 2 n :=
      Real.natFloor_logb_natCast 2 n
    have hlt := Nat.lt_floor_add_one (Real.logb 2 (n : ℝ))
    rw [hfloorNat] at hlt
    exact hlt
  have hfloor : ((p.corrNum * Nat.log 2 n / p.corrDen : ℕ) : ℝ) ≥
      p.corrExp * (Nat.log 2 n : ℝ) - 1 := by
    have hdivfloor := eventually_le_corrLen_div_lower
      (p.corrNum * Nat.log 2 n) p.corrDen hcorrDen
    have hdivfloor' : ((p.corrNum * Nat.log 2 n / p.corrDen : ℕ) : ℝ) ≥
        (p.corrNum : ℝ) * (Nat.log 2 n : ℝ) / (p.corrDen : ℝ) - 1 := by
      simpa only [Nat.cast_mul] using hdivfloor
    calc
      ((p.corrNum * Nat.log 2 n / p.corrDen : ℕ) : ℝ) ≥
          (p.corrNum : ℝ) * (Nat.log 2 n : ℝ) / (p.corrDen : ℝ) - 1 := hdivfloor'
      _ = p.corrExp * (Nat.log 2 n : ℝ) - 1 := by
        simp [corrExp]
        ring
  have hbudget : p.corrExp * Real.logb 2 n - p.corrExp - 1 ≤
      (p.corrLen n : ℝ) := by
    have hloggap : Real.logb 2 n - 1 ≤ (Nat.log 2 n : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hloggap hcorrExp_nonneg
    calc
      p.corrExp * Real.logb 2 n - p.corrExp - 1 =
          p.corrExp * (Real.logb 2 n - 1) - 1 := by ring
      _ ≤ p.corrExp * (Nat.log 2 n : ℝ) - 1 := by linarith
      _ ≤ ((p.corrNum * Nat.log 2 n / p.corrDen : ℕ) : ℝ) := hfloor
      _ = (p.corrLen n : ℝ) := by rfl
  have hgapBound : d * Real.logb 2 n ≤
      p.corrExp * Real.logb 2 n - p.corrExp - 1 := by
    nlinarith [hlogn]
  have hreal : (Δ n : ℝ) ≤ (p.corrLen n : ℝ) :=
    hΔn.trans (hgapBound.trans hbudget)
  exact_mod_cast hreal

/-- For `β = bNum / bDen` and `n ≥ 1`: `2 ^ ⌊bNum ⌊log₂ n⌋ / bDen⌋ ≤ n ^ β`, and
`⌊bNum ⌊log₂ n⌋ / bDen⌋ ≥ β log₂ n - β - 1`. -/
theorem two_pow_secLog_le (bNum bDen : ℕ) (hb : 0 < bDen) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (bNum * Nat.log 2 n / bDen) ≤ (n : ℝ) ^ ((bNum : ℝ) / bDen) ∧
      (bNum : ℝ) / bDen * Real.logb 2 n - (bNum : ℝ) / bDen - 1 ≤
        ((bNum * Nat.log 2 n / bDen : ℕ) : ℝ) := by
  let ℓ : ℕ := Nat.log 2 n
  let β : ℝ := (bNum : ℝ) / bDen
  have hn0 : n ≠ 0 := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hℓpowNat : 2 ^ ℓ ≤ n := by
    dsimp [ℓ]
    exact Nat.pow_log_le_self 2 hn0
  have hℓpow : (2 : ℝ) ^ (ℓ : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hℓpowNat
  have hsuccpowNat : n < 2 ^ (ℓ + 1) := by
    dsimp [ℓ]
    simpa [Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (b := 2) (by omega) n)
  have hsuccpow : (n : ℝ) < (2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hsuccpowNat
  have hloglo : (ℓ : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      (ℓ : ℝ) = Real.logb 2 ((2 : ℝ) ^ (ℓ : ℝ)) := by
        symm
        exact Real.logb_rpow (by norm_num) (by norm_num)
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hℓpow
  have hloghi : Real.logb 2 (n : ℝ) < (ℓ : ℝ) + 1 := by
    calc
      Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ)) :=
        Real.logb_lt_logb (by norm_num) hnR hsuccpow
      _ = (ℓ : ℝ) + 1 := by
        rw [Real.logb_rpow (by norm_num) (by norm_num)]
        simp
  have hβnonneg : 0 ≤ β := by dsimp [β]; positivity
  have hExp : ((bNum * ℓ / bDen : ℕ) : ℝ) ≤ β * Real.logb 2 (n : ℝ) := by
    calc
      ((bNum * ℓ / bDen : ℕ) : ℝ) ≤ ((bNum * ℓ : ℕ) : ℝ) / (bDen : ℝ) := Nat.cast_div_le
      _ = β * (ℓ : ℝ) := by
        dsimp [β]
        push_cast
        ring
      _ ≤ β * Real.logb 2 (n : ℝ) := mul_le_mul_of_nonneg_left hloglo hβnonneg
  constructor
  · calc
      (2 : ℝ) ^ (bNum * ℓ / bDen : ℕ) = (2 : ℝ) ^ ((bNum * ℓ / bDen : ℕ) : ℝ) :=
        (Real.rpow_natCast (2 : ℝ) (bNum * ℓ / bDen)).symm
      _ ≤ (2 : ℝ) ^ (β * Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      _ = (n : ℝ) ^ β := by
        calc
          (2 : ℝ) ^ (β * Real.logb 2 (n : ℝ)) =
              (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * β) := by rw [mul_comm]
          _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ β :=
            Real.rpow_mul (by norm_num) _ _
          _ = (n : ℝ) ^ β := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hnR]
  · have hmod : (bNum * ℓ) % bDen < bDen := Nat.mod_lt _ (by omega)
    have hmodR : (((bNum * ℓ) % bDen : ℕ) : ℝ) < (bDen : ℝ) := by exact_mod_cast hmod
    have hdivid : (((bNum * ℓ) % bDen : ℕ) : ℝ) +
        (bDen : ℝ) * ((bNum * ℓ / bDen : ℕ) : ℝ) = ((bNum * ℓ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (bNum * ℓ) bDen)
    have hmul : ((bNum * ℓ : ℕ) : ℝ) <
        (((bNum * ℓ / bDen : ℕ) : ℝ) + 1) * (bDen : ℝ) := by
      nlinarith
    have hq : ((bNum * ℓ : ℕ) : ℝ) / (bDen : ℝ) <
        ((bNum * ℓ / bDen : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ (by exact_mod_cast hb)).2 hmul
    have hfloor : β * (ℓ : ℝ) - 1 ≤ ((bNum * ℓ / bDen : ℕ) : ℝ) := by
      have hq' : β * (ℓ : ℝ) < ((bNum * ℓ / bDen : ℕ) : ℝ) + 1 := by
        calc
          β * (ℓ : ℝ) = ((bNum * ℓ : ℕ) : ℝ) / (bDen : ℝ) := by
            dsimp [β]
            push_cast
            ring
          _ < _ := hq
      linarith
    have hlogfloor : β * Real.logb 2 (n : ℝ) - β ≤ β * (ℓ : ℝ) := by
      have hmulLog : β * (Real.logb 2 (n : ℝ) - 1) ≤ β * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hβnonneg
      nlinarith
    linarith

end RikParams

open Filter Asymptotics in
/-- For positive `C` and `η`, `log₂ (C log₂ n + 1)` is eventually at most `η log₂ n`. -/
private theorem eventually_logb_affine_le_mul_logb {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (C * Real.logb 2 (n : ℝ) + 1) ≤ η * Real.logb 2 (n : ℝ) := by
  have hf : Tendsto (fun x : ℝ => C * x + 1) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro y
    have hX : y ≤ C * max 0 ((y - 1) / C) + 1 := by
      have hmax : (y - 1) / C ≤ max 0 ((y - 1) / C) := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hmax hC.le
      have hcancel : ((y - 1) / C) * C = y - 1 := by field_simp
      nlinarith
    filter_upwards [eventually_ge_atTop (max 0 ((y - 1) / C))] with x hx
    have hmul := mul_le_mul_of_nonneg_left hx hC.le
    change y ≤ C * x + 1
    nlinarith
  have hfO : (fun x : ℝ => C * x + 1) =O[atTop] fun x => x := by
    refine IsBigO.of_bound (C + 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hf0 : 0 ≤ C * x + 1 := by positivity
    rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hx0]
    nlinarith
  have hlog : (fun x : ℝ => Real.log (C * x + 1)) =o[atTop] fun x => x := by
    exact (Real.isLittleO_log_id_atTop.comp_tendsto hf).trans_isBigO hfO
  have hlogb : (fun x : ℝ => Real.logb 2 (C * x + 1)) =o[atTop] fun x => x := by
    have hh := hlog.const_mul_left (1 / Real.log 2)
    convert hh using 1
    ext x
    simp [Real.logb, div_eq_mul_inv]
    ring
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall :
      (fun n : ℕ => Real.logb 2 (C * Real.logb 2 (n : ℝ) + 1)) =o[atTop]
        fun n => Real.logb 2 (n : ℝ) := by
    exact hlogb.comp_tendsto hlogn
  have hb := hsmall.bound hη
  have hnlarge := hlogn.eventually_ge_atTop (1 : ℝ)
  refine (hb.and hnlarge).mono ?_
  intro n hn
  obtain ⟨hbn, hlogn_n⟩ := hn
  have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
  have harg : 1 ≤ C * Real.logb 2 (n : ℝ) + 1 := by nlinarith [hC]
  have hleft : 0 ≤ Real.logb 2 (C * Real.logb 2 (n : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two harg
  rw [Real.norm_of_nonneg hleft, Real.norm_of_nonneg hl0] at hbn
  exact hbn


/-- For every `η > 0`, eventually `costLen n ≤ (2 + corrExp + η) log₂ n`. -/
theorem RikParams.eventually_costLen_le {p : RikParams} (hp : p.Valid) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, (p.costLen n : ℝ) ≤ (2 + p.corrExp + η) * Real.logb 2 n := by
  let C : ℝ := max p.corrExp 1
  have hcorrExp : 0 ≤ p.corrExp := by
    unfold Cslib.Crypto.RikParams.corrExp
    positivity
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCorrC : p.corrExp ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hden : 0 < (p.corrDen : ℝ) := by exact_mod_cast hp.2.2
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall := eventually_logb_affine_le_mul_logb hCpos (half_pos hη)
  have hlarge := hlogn.eventually_ge_atTop (10 / η)
  have hposη : 0 < η / 2 := by positivity
  have hconst_eq : η / 2 * (10 / η) = 5 := by
    field_simp [ne_of_gt hη]
    norm_num
  have hnat := Filter.eventually_ge_atTop (1 : ℕ)
  filter_upwards [hnat, hsmall, hlarge] with n hn hsmalln hlargen
  let logn : ℝ := Real.logb 2 (n : ℝ)
  have hn0 : n ≠ 0 := by omega
  have hlog : (Nat.log 2 n : ℝ) ≤ logn := by
    dsimp [logn]
    exact Real.natLog_le_logb n 2
  have hηscale : 0 < 10 / η := by positivity
  have hlog0 : 0 < logn := by
    dsimp [logn]
    exact lt_of_lt_of_le hηscale hlargen
  have hidx : RikParams.idxLen n = Nat.log 2 n + 2 := by
    unfold RikParams.idxLen
    rw [Nat.mul_comm, Nat.log_mul_base one_lt_two hn0]
  have hidxR : (RikParams.idxLen n : ℝ) ≤ logn + 2 := by
    rw [hidx]
    push_cast
    linarith
  have hcorr : (p.corrLen n : ℝ) ≤ p.corrExp * logn := by
    calc
      (p.corrLen n : ℝ) ≤ ((p.corrNum * Nat.log 2 n : ℕ) : ℝ) / (p.corrDen : ℝ) := by
        simpa [RikParams.corrLen] using
          (Nat.cast_div_le (m := p.corrNum * Nat.log 2 n) (n := p.corrDen))
      _ = (p.corrNum : ℝ) * (Nat.log 2 n : ℝ) / (p.corrDen : ℝ) := by simp
      _ ≤ (p.corrNum : ℝ) * logn / (p.corrDen : ℝ) := by
        apply div_le_div_of_nonneg_right ?_ hden.le
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = p.corrExp * logn := by
        simp [RikParams.corrExp]
        ring
  have hci : (p.corrIdxLen n : ℝ) ≤ Real.logb 2 (p.corrExp * logn + 1) + 1 := by
    unfold RikParams.corrIdxLen
    have harg : ((p.corrLen n + 1 : ℕ) : ℝ) ≤ p.corrExp * logn + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [hcorr]
    have hnatlog : (Nat.log 2 (p.corrLen n + 1) : ℝ) ≤
        Real.logb 2 ((p.corrLen n : ℝ) + 1) := by
      have hh := Real.natLog_le_logb (p.corrLen n + 1) 2
      norm_num at hh
      simpa only [Nat.cast_add, Nat.cast_one] using hh
    have hmono := Real.logb_le_logb_of_le one_lt_two (by positivity) harg
    have hmono' : Real.logb 2 ((p.corrLen n : ℝ) + 1) ≤
        Real.logb 2 (p.corrExp * logn + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hmono
    push_cast
    linarith
  have hargC : p.corrExp * logn + 1 ≤ C * logn + 1 := by
    have := mul_le_mul_of_nonneg_right hCorrC hlog0.le
    linarith
  have hciC : (p.corrIdxLen n : ℝ) ≤ Real.logb 2 (C * logn + 1) + 1 := by
    have hmono := Real.logb_le_logb_of_le one_lt_two (by positivity) hargC
    linarith [hci]
  have htotal : (p.costLen n : ℝ) ≤ (2 + p.corrExp) * logn + 5 +
      Real.logb 2 (C * logn + 1) := by
    unfold RikParams.costLen
    push_cast
    calc
      2 * (RikParams.idxLen n : ℝ) + (p.corrIdxLen n : ℝ) + (p.corrLen n : ℝ) ≤
          2 * (logn + 2) + (Real.logb 2 (C * logn + 1) + 1) + p.corrExp * logn := by
            nlinarith [hidxR, hciC, hcorr]
      _ = (2 + p.corrExp) * logn + 5 + Real.logb 2 (C * logn + 1) := by ring
  have hsmalln : Real.logb 2 (C * logn + 1) ≤ η / 2 * logn := by
    simpa [logn] using hsmalln
  have hconst : 5 ≤ η / 2 * logn := by
    calc
      5 = η / 2 * (10 / η) := hconst_eq.symm
      _ ≤ η / 2 * logn := mul_le_mul_of_nonneg_left hlargen hposη.le
  have hfinal : (p.costLen n : ℝ) ≤ (2 + p.corrExp + η) * logn := by
    calc
      (p.costLen n : ℝ) ≤ (2 + p.corrExp) * logn + 5 +
          Real.logb 2 (C * logn + 1) := htotal
      _ ≤ (2 + p.corrExp) * logn + η / 2 * logn + η / 2 * logn := by
        linarith
      _ = (2 + p.corrExp + η) * logn := by ring
  simpa [logn] using hfinal


private theorem eventually_hashLen_le_pointwise {p : RikParams} (hp : p.Valid) (n : ℕ) :
    (p.hashLen n : ℝ) ≤ p.hashExp * (Nat.log 2 n + 1) + 1 := by
  unfold RikParams.hashLen
  have hb : (0 : ℝ) < (p.hashDen : ℝ) := by exact_mod_cast hp.2.1
  have hnum : p.hashNum * (Nat.log 2 n + 1) + p.hashDen - 1 ≤
      p.hashNum * (Nat.log 2 n + 1) + p.hashDen := by omega
  calc
    (((p.hashNum * (Nat.log 2 n + 1) + p.hashDen - 1) / p.hashDen : ℕ) : ℝ) ≤
        ((p.hashNum * (Nat.log 2 n + 1) + p.hashDen - 1 : ℕ) : ℝ) / p.hashDen := Nat.cast_div_le
    _ ≤ ((p.hashNum * (Nat.log 2 n + 1) + p.hashDen : ℕ) : ℝ) / p.hashDen :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnum) hb.le
    _ = p.hashExp * (Nat.log 2 n + 1) + 1 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      unfold RikParams.hashExp
      field_simp

/-- For every `η > 0`, eventually `hashLen n ≤ (hashExp + η) log₂ n`. -/
theorem RikParams.eventually_hashLen_le {p : RikParams} (hp : p.Valid) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, (p.hashLen n : ℝ) ≤ (p.hashExp + η) * Real.logb 2 n := by
  have hcoef : 0 ≤ p.hashExp := by
    unfold RikParams.hashExp
    positivity
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      (p.hashExp + 1) / η ≤ Real.logb 2 n := by
    exact (((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop ((p.hashExp + 1) / η))
  filter_upwards [hlarge] with n hn
  have hconst : p.hashExp + 1 ≤ η * Real.logb 2 n := by
    calc
      p.hashExp + 1 = η * ((p.hashExp + 1) / η) := by field_simp [ne_of_gt hη]
      _ ≤ η * Real.logb 2 n := mul_le_mul_of_nonneg_left hn hη.le
  calc
    (p.hashLen n : ℝ) ≤ p.hashExp * (Nat.log 2 n + 1) + 1 :=
      eventually_hashLen_le_pointwise hp n
    _ ≤ p.hashExp * (Real.logb 2 n + 1) + 1 := by
      calc
        p.hashExp * ((Nat.log 2 n : ℝ) + 1) + 1 =
            p.hashExp * (Nat.log 2 n : ℝ) + (p.hashExp + 1) := by ring
        _ ≤ p.hashExp * Real.logb 2 n + (p.hashExp + 1) := by
          have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
          have hmul := mul_le_mul_of_nonneg_left hlog hcoef
          linarith [hmul]
        _ = p.hashExp * (Real.logb 2 n + 1) + 1 := by ring
    _ = p.hashExp * Real.logb 2 n + (p.hashExp + 1) := by ring
    _ ≤ p.hashExp * Real.logb 2 n + η * Real.logb 2 n := by linarith [hconst]
    _ = (p.hashExp + η) * Real.logb 2 n := by ring

/-- For every `η > 0`, eventually the self-delimiting code of `n` has length at most
`(1 + η) log₂ n`. -/
theorem eventually_length_sdNat_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Cslib.Kolmogorov.sdNat n).length : ℝ) ≤ (1 + η) * Real.logb 2 n := by
  have hlogn : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have hsmall := eventually_logb_affine_le_mul_logb
    (C := 1) (η := η / 4) one_pos (by positivity)
  have hlarge := hlogn.eventually_ge_atTop (8 / η)
  filter_upwards [hsmall, hlarge] with n hsmalln hlargen
  let logn : ℝ := Real.logb 2 (n : ℝ)
  have hnpos : 0 < n := by
    have hηscale : 0 < 8 / η := by positivity
    have : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le hηscale hlargen
    by_contra hn
    have hn0 : n = 0 := by omega
    simp [hn0] at this
  have hsizeN : (Nat.size n : ℝ) ≤ logn + 1 := by
    have hs := Nat.size_le_log_two_add_one n
    have hsR : (Nat.size n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hs
    have hnatlog : (Nat.log 2 n : ℝ) ≤ logn := by
      dsimp [logn]
      exact Real.natLog_le_logb n 2
    linarith
  have hsizeN_pos : (0 : ℝ) < (Nat.size n : ℝ) := by
    exact_mod_cast (Nat.size_pos.mpr hnpos)
  have hsizeSize : (Nat.size (Nat.size n) : ℝ) ≤
      Real.logb 2 (logn + 1) + 1 := by
    have hs := Nat.size_le_log_two_add_one (Nat.size n)
    have hsR : (Nat.size (Nat.size n) : ℝ) ≤
        (Nat.log 2 (Nat.size n) : ℝ) + 1 := by exact_mod_cast hs
    have hnatlog : (Nat.log 2 (Nat.size n) : ℝ) ≤ Real.logb 2 (Nat.size n : ℝ) :=
      Real.natLog_le_logb (Nat.size n) 2
    have hmono : Real.logb 2 (Nat.size n : ℝ) ≤ Real.logb 2 (logn + 1) :=
      Real.logb_le_logb_of_le one_lt_two hsizeN_pos hsizeN
    linarith
  have hsmall' : Real.logb 2 (logn + 1) ≤ η / 4 * logn := by
    simpa [logn] using hsmalln
  have hconst_eq : η / 2 * (8 / η) = 4 := by
    field_simp [ne_of_gt hη]
    norm_num
  have hconst : 4 ≤ η / 2 * logn := by
    calc
      4 = η / 2 * (8 / η) := hconst_eq.symm
      _ ≤ η / 2 * logn := mul_le_mul_of_nonneg_left hlargen (by positivity)
  have hlen : ((Cslib.Kolmogorov.sdNat n).length : ℝ) ≤
      logn + 2 * Real.logb 2 (logn + 1) + 4 := by
    rw [Cslib.Kolmogorov.length_sdNat]
    push_cast
    nlinarith [hsizeN, hsizeSize]
  calc
    ((Cslib.Kolmogorov.sdNat n).length : ℝ) ≤
        logn + 2 * Real.logb 2 (logn + 1) + 4 := hlen
    _ ≤ logn + η / 2 * logn + η / 2 * logn := by nlinarith [hsmall']
    _ = (1 + η) * logn := by ring

/-- If eventually `f n ≤ C log₂ n`, then for every `η > 0` eventually the self-delimiting code
of `f n` has length at most `η log₂ n`. -/
theorem eventually_length_sdNat_comp_le {f : ℕ → ℕ} {C : ℝ}
    (hf : ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) ≤ C * Real.logb 2 n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ((Cslib.Kolmogorov.sdNat (f n)).length : ℝ) ≤ η * Real.logb 2 n := by
  let K : ℝ := max C 1
  have hK : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCK : C ≤ K := le_max_left _ _
  have hlogTendsto : Filter.Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop
  have hsmall := eventually_logb_affine_le_mul_logb hK (by positivity : 0 < η / 6)
  have hlogLarge := hlogTendsto.eventually_ge_atTop (1 : ℝ)
  have hlogConst := hlogTendsto.eventually_ge_atTop (8 / η)
  filter_upwards [hf, hsmall, hlogLarge, hlogConst] with n hfn hsmalln hlogn hlogConstn
  let logn : ℝ := Real.logb 2 (n : ℝ)
  have hlogn0 : 0 ≤ logn := by dsimp [logn]; linarith
  have hsmalln' : Real.logb 2 (K * logn + 1) ≤ η / 6 * logn := by
    simpa [logn] using hsmalln
  have harg : (f n : ℝ) + 1 ≤ K * logn + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hCK hlogn0
    linarith
  have hmono : Real.logb 2 ((f n : ℝ) + 1) ≤ Real.logb 2 (K * logn + 1) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) harg
  have hsizeReal : (Nat.size (f n) : ℝ) ≤ Real.logb 2 ((f n : ℝ) + 1) + 1 := by
    have hsizeMono : Nat.size (f n) ≤ Nat.size (f n + 1) :=
      Nat.size_le_size (Nat.le_succ _)
    have hsizeEq : Nat.size (f n + 1) = Nat.log 2 (f n + 1) + 1 :=
      Nat.size_eq_log_two_add_one (by omega)
    have hnatlog : (Nat.log 2 (f n + 1) : ℝ) ≤
        Real.logb 2 ((f n + 1 : ℕ) : ℝ) := Real.natLog_le_logb _ _
    calc
      (Nat.size (f n) : ℝ) ≤ (Nat.size (f n + 1) : ℝ) := by exact_mod_cast hsizeMono
      _ = (Nat.log 2 (f n + 1) : ℝ) + 1 := by rw [hsizeEq]; norm_num
      _ ≤ Real.logb 2 ((f n + 1 : ℕ) : ℝ) + 1 := by linarith
      _ = Real.logb 2 ((f n : ℝ) + 1) + 1 := by norm_num
  have hsize2 : Nat.size (Nat.size (f n)) ≤ Nat.size (f n) :=
    Nat.size_le.mpr (Nat.lt_two_pow_self (n := Nat.size (f n)))
  have hlenNat : (Cslib.Kolmogorov.sdNat (f n)).length ≤ 3 * Nat.size (f n) + 1 := by
    rw [Cslib.Kolmogorov.length_sdNat]
    omega
  have hlenReal : ((Cslib.Kolmogorov.sdNat (f n)).length : ℝ) ≤
      3 * (Nat.size (f n) : ℝ) + 1 := by exact_mod_cast hlenNat
  have htotal : ((Cslib.Kolmogorov.sdNat (f n)).length : ℝ) ≤
      3 * Real.logb 2 ((f n : ℝ) + 1) + 4 := by
    calc
      ((Cslib.Kolmogorov.sdNat (f n)).length : ℝ) ≤ 3 * (Nat.size (f n) : ℝ) + 1 := hlenReal
      _ ≤ 3 * (Real.logb 2 ((f n : ℝ) + 1) + 1) + 1 := by nlinarith
      _ = 3 * Real.logb 2 ((f n : ℝ) + 1) + 4 := by ring
  have hconstEq : η / 2 * (8 / η) = 4 := by
    field_simp [ne_of_gt hη]
    norm_num
  have hconst : 4 ≤ η / 2 * logn := by
    calc
      4 = η / 2 * (8 / η) := hconstEq.symm
      _ ≤ η / 2 * logn := mul_le_mul_of_nonneg_left hlogConstn (by positivity)
  calc
    ((Cslib.Kolmogorov.sdNat (f n)).length : ℝ) ≤
        3 * Real.logb 2 ((f n : ℝ) + 1) + 4 := htotal
    _ ≤ 3 * (η / 6 * logn) + η / 2 * logn := by nlinarith [hmono, hsmalln', hconst]
    _ = η * Real.logb 2 n := by dsimp [logn]; ring

/-- The word `z` cut or padded with `false` to length `n`. -/
def padTo (n : ℕ) (z : List Bool) : List Bool := (z ++ List.replicate n false).take n

/-- Alice's program: the prefix of her pool (the coins after the length index) whose length is
the value of the length index. -/
def aliceProg (n : ℕ) (r : List Bool) : List Bool :=
  (r.drop (RikParams.idxLen n)).take
    (Cslib.BitString.binaryValue (r.take (RikParams.idxLen n)))

/-- Bob's program: the prefix of his pool of `2 n` bits whose length is the value of the length
index. -/
def bobProg (n : ℕ) (r : List Bool) : List Bool :=
  ((r.drop (RikParams.idxLen n)).take (2 * n)).take
    (Cslib.BitString.binaryValue (r.take (RikParams.idxLen n)))

/-- The value of Bob's correction index. -/
def corrIdx (p : RikParams) (n : ℕ) (r : List Bool) : ℕ :=
  Cslib.BitString.binaryValue ((r.drop (RikParams.idxLen n + 2 * n)).take (p.corrIdxLen n))

/-- Bob's correction pool: the coins after the correction index. -/
def corrPool (p : RikParams) (n : ℕ) (r : List Bool) : List Bool :=
  r.drop (RikParams.idxLen n + 2 * n + p.corrIdxLen n)

/-- Bob's correction of his raw output `y`: unchanged if the correction index is `0`, otherwise
the output of the prefix of the correction pool of length `index - 1`, run conditionally on `y`
for `T n` steps (and `y` itself if that run does not halt). -/
def correct (p : RikParams) (n : ℕ) (r y : List Bool) : List Bool :=
  if corrIdx p n r = 0 then y
  else (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
    ((corrPool p n r).take (corrIdx p n r - 1)) y (p.T n)).getD y

/-- The replay phase: `n` rounds in which the speaking party replays its sampled program for
`T n` steps on its events of the transcript so far and sends the bit of its corresponding action;
at the end each party outputs the first output of its replay (Bob after his correction), cut or
padded to length `n`. -/
def rikPhase1 (p : RikParams) : AltProtocol where
  rounds n := n
  coinsA n := RikParams.idxLen n + 2 * n
  coinsB n := RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n
  msgA n _ r τ := Cslib.Kolmogorov.sentBit
    (Cslib.Kolmogorov.progReplay (aliceProg n r) (p.T n) (Cslib.Kolmogorov.aliceEvents τ))
    (τ.length / 2)
  msgB n _ r τ := Cslib.Kolmogorov.sentBit
    (Cslib.Kolmogorov.progReplay (bobProg n r) (p.T n) (Cslib.Kolmogorov.bobEvents τ))
    (τ.length / 2)
  outA n _ r τ := padTo n (Cslib.Kolmogorov.firstHalt
    (Cslib.Kolmogorov.progReplay (aliceProg n r) (p.T n)
      (Cslib.Kolmogorov.aliceEvents τ ++ List.replicate (4 * p.T n + 4) none)))
  outB n _ r τ := padTo n (correct p n r (Cslib.Kolmogorov.firstHalt
    (Cslib.Kolmogorov.progReplay (bobProg n r) (p.T n)
      (Cslib.Kolmogorov.bobEvents τ ++ List.replicate (4 * p.T n + 4) none))))

/-- `padTo n` produces words of length `n`. -/
theorem length_padTo (n : ℕ) (z : List Bool) : (padTo n z).length = n := by
  simp [padTo]

/-- `padTo n` leaves words of length `n` unchanged. -/
theorem padTo_of_length {n : ℕ} {z : List Bool} (hz : z.length = n) : padTo n z = z := by
  subst hz; simp [padTo]

/-- Alice's coins `binaryWord (idxLen n) |pA| ++ pA ++ rest` select the program `pA`. -/
theorem aliceProg_coins {n : ℕ} {pA rest : List Bool} (hpA : pA.length ≤ 2 * n) :
    aliceProg n (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ rest) = pA := by
  have hlt : pA.length < 2 ^ RikParams.idxLen n := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * n)
    unfold RikParams.idxLen; omega
  have hw := Cslib.BitString.length_binaryWord hlt
  simp only [aliceProg, List.append_assoc]
  rw [List.take_left' hw, List.drop_left' hw, Cslib.BitString.binaryValue_binaryWord,
    List.take_left' rfl]

/-- Bob's coins `binaryWord (idxLen n) |pB| ++ pB ++ rest` select the program `pB`. -/
theorem bobProg_coins {n : ℕ} {pB rest : List Bool} (hpB : pB.length ≤ 2 * n) :
    bobProg n (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ rest) = pB := by
  have hlt : pB.length < 2 ^ RikParams.idxLen n := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * n)
    unfold RikParams.idxLen; omega
  have hw := Cslib.BitString.length_binaryWord hlt
  simp only [bobProg, List.append_assoc]
  rw [List.take_left' hw, List.drop_left' hw, Cslib.BitString.binaryValue_binaryWord,
    List.take_take, Nat.min_eq_left hpB, List.take_left' rfl]

/-- The equality test: Alice sends a seed `h` of `hashLen n · n` bits followed by the digest
`wordHash (hashLen n) h xa` of her private input, one bit per even round; Bob sends `false` in
every odd round except the last, where he sends whether the digest of his private input under the
received seed equals the received digest. If the last bit is `true` both parties output their
private inputs, otherwise `0^n`. -/
def eqTest (p : RikParams) : AltProtocol where
  rounds n := 2 * p.eqLen n
  coinsA n := p.hashLen n * n
  coinsB _ := 0
  msgA n x r τ :=
    (r ++ Cslib.BitString.LinearHash.wordHash (p.hashLen n) r x).getD (τ.length / 2) false
  msgB n x _ τ :=
    decide (τ.length + 1 = 2 * p.eqLen n) &&
      decide (Cslib.BitString.LinearHash.wordHash (p.hashLen n)
          ((Cslib.Kolmogorov.evenBits τ).take (p.hashLen n * n)) x =
        (Cslib.Kolmogorov.evenBits τ).drop (p.hashLen n * n))
  outA n x _ τ := if τ.getLastD false then x else List.replicate n false
  outB n x _ τ := if τ.getLastD false then x else List.replicate n false

/-- The weak protocol: the replay phase followed by the equality test on its outputs. -/
def rikProtocol (p : RikParams) : AltProtocol := (rikPhase1 p).seq (eqTest p)

/-- The transcript of the weak protocol when the replay phase produced `π` and the equality test
with seed `h` and digest `w` accepted. -/
def rikCanon (p : RikParams) (n : ℕ) (π h w : List Bool) : List Bool :=
  π ++ List.replicate (n % 2) false ++
    Cslib.Kolmogorov.interleave (h ++ w) (List.replicate (p.eqLen n - 1) false ++ [true])

/-- The canonical transcript has length `n + n % 2 + 2 eqLen n`. -/
theorem length_rikCanon {p : RikParams} {n : ℕ} {π h w : List Bool} (hπ : π.length = n)
    (hh : h.length = p.hashLen n * n) (hw : w.length = p.hashLen n) (hL : 1 ≤ p.eqLen n) :
    (rikCanon p n π h w).length = n + n % 2 + 2 * p.eqLen n := by
  have hA : (h ++ w).length = p.eqLen n := by
    simp [RikParams.eqLen, hh, hw]
  have hB : (List.replicate (p.eqLen n - 1) false ++ [true]).length = p.eqLen n := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hInterleave := Cslib.Kolmogorov.length_interleave (hA.trans hB.symm)
  simp only [rikCanon, List.length_append, List.length_replicate]
  rw [hπ, hInterleave, hA]

/-- The correction program selected from the correction pool is computable in polynomial time. -/
private theorem corrProgram_isPoly (p : RikParams) :
    ComputableInPolyTime
      (fun q : ℕ × (List Bool × List Bool) =>
        (corrPool p q.1 q.2.1).take (corrIdx p q.1 q.2.1 - 1))
      (encProd encUnary (encProd encBits encBits)) encBits := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, _, _, hIdxLen, hCorrIdxLen, _⟩
  let δ := ℕ × (List Bool × List Bool)
  let encCorrect : δ ↪ List Bool := encProd encUnary (encProd encBits encBits)
  have hTakeCapSub (l : List Bool) (v : ℕ) :
      l.take (v - 1) = l.take (min (l.length + 1) v - 1) := by
    by_cases h : v ≤ l.length + 1
    · rw [Nat.min_eq_right h]
    · have hlen : l.length + 1 ≤ v := by omega
      rw [Nat.min_eq_left hlen]
      rw [List.take_of_length_le (by omega : l.length ≤ v - 1)]
      rw [show l.length + 1 - 1 = l.length by omega, List.take_of_length_le le_rfl]
  have hN : ComputableInPolyTime (fun q : δ => q.1) encCorrect encUnary := by
    change ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => q.1)
      encCorrect encUnary
    fun_prop
  have hR : ComputableInPolyTime (fun q : δ => q.2.1) encCorrect encBits := by
    change ComputableInPolyTime (fun q : ℕ × (List Bool × List Bool) => q.2.1)
      encCorrect encBits
    fun_prop
  have hIdx := hIdxLen.comp hN
  have hTwice := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
  have hPrefix := ComputableInPolyTime.unary_add' hIdx hTwice
  have hCorrLen := hCorrIdxLen.comp hN
  have hIdxBits := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hR hPrefix) hCorrLen
  have hIdxValue : ComputableInPolyTime (fun q : δ => corrIdx p q.1 q.2.1)
      encCorrect encNat := by
    change ComputableInPolyTime
      (fun q : δ => Cslib.BitString.binaryValue
        ((q.2.1.drop (RikParams.idxLen q.1 + 2 * q.1)).take (p.corrIdxLen q.1)))
      encCorrect encNat
    exact ComputableInPolyTime.bitsBinaryValue.comp hIdxBits
  have hPoolStart := ComputableInPolyTime.unary_add' hPrefix hCorrLen
  have hPool : ComputableInPolyTime (fun q : δ => corrPool p q.1 q.2.1)
      encCorrect encBits := by
    change ComputableInPolyTime
      (fun q : δ => q.2.1.drop (RikParams.idxLen q.1 + 2 * q.1 + p.corrIdxLen q.1))
      encCorrect encBits
    exact ComputableInPolyTime.bitsDropWithInput hR hPoolStart
  have hPoolLength := ComputableInPolyTime.length_bits.comp hPool
  have hPoolLengthPlus := ComputableInPolyTime.unary_add' hPoolLength
    (ComputableInPolyTime.const 1)
  have hIndexCap : ComputableInPolyTime
      (fun q : δ => min ((corrPool p q.1 q.2.1).length + 1) (corrIdx p q.1 q.2.1))
      encCorrect encUnary := ComputableInPolyTime.binary_min_unary' hPoolLengthPlus hIdxValue
  have hProgramBounded : ComputableInPolyTime
      (fun q : δ => (corrPool p q.1 q.2.1).take
        (min ((corrPool p q.1 q.2.1).length + 1) (corrIdx p q.1 q.2.1) - 1))
      encCorrect encBits :=
    ComputableInPolyTime.bitsTakeWithInput hPool
      (ComputableInPolyTime.unary_sub' hIndexCap (ComputableInPolyTime.const 1))
  exact hProgramBounded.of_enc_eq fun q =>
    hTakeCapSub (corrPool p q.1 q.2.1) (corrIdx p q.1 q.2.1)

set_option maxHeartbeats 1600000 in
  -- Replay composition needs the higher heartbeat limit.
/-- The replay phase is polynomial-time. -/
theorem rikPhase1_isPoly (p : RikParams) : (rikPhase1 p).IsPoly := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨hT, _, hCorrLen, hIdxLen, hCorrIdxLen, _⟩
  have hTakeCap (l : List Bool) (v : ℕ) :
      l.take v = l.take (min l.length v) := by
    by_cases h : l.length ≤ v
    · rw [Nat.min_eq_left h, List.take_of_length_le h, List.take_of_length_le le_rfl]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
  unfold AltProtocol.IsPoly
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary
    exact ComputableInPolyTime.id'
  · change ComputableInPolyTime (fun n : ℕ => RikParams.idxLen n + 2 * n)
      encUnary encUnary
    have h2n : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        ComputableInPolyTime.id'
    exact ComputableInPolyTime.unary_add' hIdxLen h2n
  · change ComputableInPolyTime
      (fun n : ℕ => RikParams.idxLen n + 2 * n + p.corrIdxLen n + p.corrLen n)
      encUnary encUnary
    have h2n : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        ComputableInPolyTime.id'
    have hA : ComputableInPolyTime (fun n : ℕ => RikParams.idxLen n + 2 * n)
        encUnary encUnary := ComputableInPolyTime.unary_add' hIdxLen h2n
    have hC : ComputableInPolyTime (fun n : ℕ => p.corrIdxLen n + p.corrLen n)
        encUnary encUnary := ComputableInPolyTime.unary_add' hCorrIdxLen hCorrLen
    have hAC : ComputableInPolyTime
        (fun n : ℕ => RikParams.idxLen n + 2 * n + p.corrIdxLen n)
        encUnary encUnary := ComputableInPolyTime.unary_add' hA hCorrIdxLen
    exact ComputableInPolyTime.unary_add' hAC hCorrLen
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hR : ComputableInPolyTime (fun a : γ => a.2.2.1) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hIdx : ComputableInPolyTime (fun a : γ => RikParams.idxLen a.1) encInput encUnary :=
      hIdxLen.comp hN
    have hCount : ComputableInPolyTime (fun a : γ => 2 * a.1) encInput encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
    have hPrefix : ComputableInPolyTime (fun a : γ => a.2.2.1.take (RikParams.idxLen a.1))
        encInput encBits := ComputableInPolyTime.bitsTakeWithInput hR hIdx
    have hValue : ComputableInPolyTime
        (fun a : γ => Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
        encInput encNat := ComputableInPolyTime.bitsBinaryValue.comp hPrefix
    have hPool0 : ComputableInPolyTime
        (fun a : γ => a.2.2.1.drop (RikParams.idxLen a.1)) encInput encBits :=
      ComputableInPolyTime.bitsDropWithInput hR hIdx
    have hPool0Len : ComputableInPolyTime
        (fun a : γ => (a.2.2.1.drop (RikParams.idxLen a.1)).length)
        encInput encUnary := ComputableInPolyTime.length_bits.comp hPool0
    have hBound : ComputableInPolyTime
        (fun a : γ => min (a.2.2.1.drop (RikParams.idxLen a.1)).length
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1))))
        encInput encUnary := ComputableInPolyTime.binary_min_unary' hPool0Len hValue
    have hAliceProgram : ComputableInPolyTime
        (fun a : γ => aliceProg a.1 a.2.2.1) encInput encBits := by
      have h := ComputableInPolyTime.bitsTakeWithInput hPool0 hBound
      exact h.of_enc_eq fun a => by
        exact hTakeCap (a.2.2.1.drop (RikParams.idxLen a.1))
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
    have hBobPool : ComputableInPolyTime
        (fun a : γ => (a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1))
        encInput encBits := ComputableInPolyTime.bitsTakeWithInput hPool0 hCount
    have hBobPoolLen : ComputableInPolyTime
        (fun a : γ => ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1)).length)
        encInput encUnary := ComputableInPolyTime.length_bits.comp hBobPool
    have hBobBound : ComputableInPolyTime
        (fun a : γ => min ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1)).length
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1))))
        encInput encUnary := ComputableInPolyTime.binary_min_unary' hBobPoolLen hValue
    have hBobProgram : ComputableInPolyTime
        (fun a : γ => bobProg a.1 a.2.2.1) encInput encBits := by
      have h := ComputableInPolyTime.bitsTakeWithInput hBobPool hBobBound
      exact h.of_enc_eq fun a => by
        exact hTakeCap ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1))
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
    change ComputableInPolyTime
      (fun a : γ => Cslib.Kolmogorov.sentBit
        (Cslib.Kolmogorov.progReplay (aliceProg a.1 a.2.2.1) (p.T a.1)
          (Cslib.Kolmogorov.aliceEvents a.2.2.2)) (a.2.2.2.length / 2))
      encInput encBool
    have hTn : ComputableInPolyTime (fun a : γ => p.T a.1) encInput encUnary := hT.comp hN
    have hOddIndexed (t : List Bool) :
        Cslib.Kolmogorov.oddBits t =
          (List.range (t.length / 2)).map (fun i => t.getD (2 * i + 1) false) := by
      induction t using List.twoStepInduction with
      | nil => simp [Cslib.Kolmogorov.oddBits]
      | singleton b => simp [Cslib.Kolmogorov.oddBits]
      | cons_cons b₀ b₁ rest ih _ =>
        have hlen : (rest.length + 2) / 2 = rest.length / 2 + 1 := by omega
        simp [Cslib.Kolmogorov.oddBits, hlen, List.range_succ_eq_map,
          Nat.mul_succ, ih]
    have hAliceEventsCore : ComputableInPolyTime
        (fun t : List Bool =>
          (none :: (List.range (t.length / 2)).map
            (fun i => some (t.getD (2 * i + 1) false)) : List (Option Bool)))
        encBits (encList (encSilentOption encBool)) := by
      polytime
    have hAliceEvents : ComputableInPolyTime Cslib.Kolmogorov.aliceEvents encBits
        (encList (encSilentOption encBool)) := by
      exact hAliceEventsCore.of_enc_eq fun t => by
        exact congrArg (encList (encSilentOption encBool)) (by
          simp only [Cslib.Kolmogorov.aliceEvents, hOddIndexed, List.map_map,
            Function.comp_def])
    have hAliceEvents' : ComputableInPolyTime
        (fun a : γ => Cslib.Kolmogorov.aliceEvents a.2.2.2)
        encInput (encList (encSilentOption encBool)) := hAliceEvents.comp hTau
    have hTauLength : ComputableInPolyTime (fun a : γ => a.2.2.2.length)
        encInput encUnary := ComputableInPolyTime.length_bits.comp hTau
    have hTwo : ComputableInPolyTime (fun _ : γ => 2) encInput encUnary :=
      ComputableInPolyTime.const 2
    have hRoundIndex : ComputableInPolyTime (fun a : γ => a.2.2.2.length / 2)
        encInput encUnary := ComputableInPolyTime.unary_div' hTauLength hTwo
    have hReplay : ComputableInPolyTime
        (fun a : γ => Cslib.Kolmogorov.progReplay (aliceProg a.1 a.2.2.1)
          (p.T a.1) (Cslib.Kolmogorov.aliceEvents a.2.2.2))
        encInput (encList Cslib.Kolmogorov.encPartyAct) :=
      Cslib.Kolmogorov.computableInPolyTime_progReplay.comp
        (hAliceProgram.prod (hTn.prod hAliceEvents'))
    exact Cslib.Kolmogorov.computableInPolyTime_sentBit.comp (hReplay.prod hRoundIndex)
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hR : ComputableInPolyTime (fun a : γ => a.2.2.1) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hIdx : ComputableInPolyTime (fun a : γ => RikParams.idxLen a.1) encInput encUnary :=
      hIdxLen.comp hN
    have hCount : ComputableInPolyTime (fun a : γ => 2 * a.1) encInput encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
    have hPrefix : ComputableInPolyTime (fun a : γ => a.2.2.1.take (RikParams.idxLen a.1))
        encInput encBits := ComputableInPolyTime.bitsTakeWithInput hR hIdx
    have hValue : ComputableInPolyTime
        (fun a : γ => Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
        encInput encNat := ComputableInPolyTime.bitsBinaryValue.comp hPrefix
    have hPool0 : ComputableInPolyTime
        (fun a : γ => a.2.2.1.drop (RikParams.idxLen a.1)) encInput encBits :=
      ComputableInPolyTime.bitsDropWithInput hR hIdx
    have hBobPool : ComputableInPolyTime
        (fun a : γ => (a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1))
        encInput encBits := ComputableInPolyTime.bitsTakeWithInput hPool0 hCount
    have hBobPoolLen : ComputableInPolyTime
        (fun a : γ => ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1)).length)
        encInput encUnary := ComputableInPolyTime.length_bits.comp hBobPool
    have hBound : ComputableInPolyTime
        (fun a : γ => min ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1)).length
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1))))
        encInput encUnary := ComputableInPolyTime.binary_min_unary' hBobPoolLen hValue
    have hBobProgram : ComputableInPolyTime
        (fun a : γ => bobProg a.1 a.2.2.1) encInput encBits := by
      have h := ComputableInPolyTime.bitsTakeWithInput hBobPool hBound
      exact h.of_enc_eq fun a => by
        exact hTakeCap ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1))
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
    change ComputableInPolyTime
      (fun a : γ => Cslib.Kolmogorov.sentBit
        (Cslib.Kolmogorov.progReplay (bobProg a.1 a.2.2.1) (p.T a.1)
          (Cslib.Kolmogorov.bobEvents a.2.2.2)) (a.2.2.2.length / 2))
      encInput encBool
    have hTn : ComputableInPolyTime (fun a : γ => p.T a.1) encInput encUnary := hT.comp hN
    have hEvenIndexed (t : List Bool) :
        Cslib.Kolmogorov.evenBits t =
          (List.range ((t.length + 1) / 2)).map (fun i => t.getD (2 * i) false) := by
      induction t using List.twoStepInduction with
      | nil => simp [Cslib.Kolmogorov.evenBits]
      | singleton b => simp [Cslib.Kolmogorov.evenBits]
      | cons_cons b₀ b₁ rest ih _ =>
        have hlen : (rest.length + 2 + 1) / 2 = (rest.length + 1) / 2 + 1 := by omega
        simp [Cslib.Kolmogorov.evenBits, hlen, List.range_succ_eq_map,
          Nat.mul_succ, ih]
    have hBobEventsCore : ComputableInPolyTime
        (fun t : List Bool =>
          ((List.range ((t.length + 1) / 2)).map
            (fun i => some (t.getD (2 * i) false)) : List (Option Bool)))
        encBits (encList (encSilentOption encBool)) := by
      polytime
    have hBobEvents : ComputableInPolyTime Cslib.Kolmogorov.bobEvents encBits
        (encList (encSilentOption encBool)) := by
      exact hBobEventsCore.of_enc_eq fun t => by
        exact congrArg (encList (encSilentOption encBool)) (by
          simp only [Cslib.Kolmogorov.bobEvents, hEvenIndexed, List.map_map,
            Function.comp_def])
    have hBobEvents' : ComputableInPolyTime
        (fun a : γ => Cslib.Kolmogorov.bobEvents a.2.2.2)
        encInput (encList (encSilentOption encBool)) := hBobEvents.comp hTau
    have hTauLength : ComputableInPolyTime (fun a : γ => a.2.2.2.length)
        encInput encUnary := ComputableInPolyTime.length_bits.comp hTau
    have hTwo : ComputableInPolyTime (fun _ : γ => 2) encInput encUnary :=
      ComputableInPolyTime.const 2
    have hRoundIndex : ComputableInPolyTime (fun a : γ => a.2.2.2.length / 2)
        encInput encUnary := ComputableInPolyTime.unary_div' hTauLength hTwo
    have hReplay : ComputableInPolyTime
        (fun a : γ => Cslib.Kolmogorov.progReplay (bobProg a.1 a.2.2.1)
          (p.T a.1) (Cslib.Kolmogorov.bobEvents a.2.2.2))
        encInput (encList Cslib.Kolmogorov.encPartyAct) :=
      Cslib.Kolmogorov.computableInPolyTime_progReplay.comp
        (hBobProgram.prod (hTn.prod hBobEvents'))
    exact Cslib.Kolmogorov.computableInPolyTime_sentBit.comp (hReplay.prod hRoundIndex)
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hR : ComputableInPolyTime (fun a : γ => a.2.2.1) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTn : ComputableInPolyTime (fun a : γ => p.T a.1) encInput encUnary := hT.comp hN
    have hIdx : ComputableInPolyTime (fun a : γ => RikParams.idxLen a.1)
        encInput encUnary := hIdxLen.comp hN
    have hPrefix := ComputableInPolyTime.bitsTakeWithInput hR hIdx
    have hValue := ComputableInPolyTime.bitsBinaryValue.comp hPrefix
    have hPool0 := ComputableInPolyTime.bitsDropWithInput hR hIdx
    have hPool0Length := ComputableInPolyTime.length_bits.comp hPool0
    have hBound := ComputableInPolyTime.binary_min_unary' hPool0Length hValue
    have hAliceProgram : ComputableInPolyTime
        (fun a : γ => aliceProg a.1 a.2.2.1) encInput encBits := by
      exact (ComputableInPolyTime.bitsTakeWithInput hPool0 hBound).of_enc_eq fun a =>
        hTakeCap (a.2.2.1.drop (RikParams.idxLen a.1))
          (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
    have hOddIndexed (t : List Bool) :
        Cslib.Kolmogorov.oddBits t =
          (List.range (t.length / 2)).map (fun i => t.getD (2 * i + 1) false) := by
      induction t using List.twoStepInduction with
      | nil => simp [Cslib.Kolmogorov.oddBits]
      | singleton b => simp [Cslib.Kolmogorov.oddBits]
      | cons_cons b₀ b₁ rest ih _ =>
        have hlen : (rest.length + 2) / 2 = rest.length / 2 + 1 := by omega
        simp [Cslib.Kolmogorov.oddBits, hlen, List.range_succ_eq_map,
          Nat.mul_succ, ih]
    have hAliceEventsCore : ComputableInPolyTime
        (fun t : List Bool =>
          (none :: (List.range (t.length / 2)).map
            (fun i => some (t.getD (2 * i + 1) false)) : List (Option Bool)))
        encBits (encList (encSilentOption encBool)) := by polytime
    have hAliceEvents : ComputableInPolyTime Cslib.Kolmogorov.aliceEvents encBits
        (encList (encSilentOption encBool)) := by
      exact hAliceEventsCore.of_enc_eq fun t => by
        simp only [Cslib.Kolmogorov.aliceEvents, hOddIndexed, List.map_map,
          Function.comp_def]
    have hEvents := hAliceEvents.comp hTau
    have hExtendCore : ComputableInPolyTime
        (fun q : ℕ × List (Option Bool) =>
          q.2 ++ List.replicate (4 * q.1 + 4) none)
        (encProd encUnary (encList (encSilentOption encBool)))
        (encList (encSilentOption encBool)) := by polytime
    have hExtend := hExtendCore.comp (hTn.prod hEvents)
    have hNUnary : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := hN
    have hPadCore : ComputableInPolyTime
        (fun q : ℕ × List Bool => (q.2 ++ List.replicate q.1 false).take q.1)
        (encProd encUnary encBits) encBits := by polytime
    change ComputableInPolyTime
      (fun a : γ => padTo a.1 (Cslib.Kolmogorov.firstHalt
        (Cslib.Kolmogorov.progReplay (aliceProg a.1 a.2.2.1) (p.T a.1)
          (Cslib.Kolmogorov.aliceEvents a.2.2.2 ++
            List.replicate (4 * p.T a.1 + 4) none)))) encInput encBits
    have hReplay := Cslib.Kolmogorov.computableInPolyTime_progReplay.comp
      (hAliceProgram.prod (hTn.prod hExtend))
    have hFirst := Cslib.Kolmogorov.computableInPolyTime_firstHalt.comp hReplay
    exact hPadCore.comp (hNUnary.prod hFirst)
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    -- The correction is computed in the smaller input context `(n, (coins, rawOutput))`.
    let δ := ℕ × (List Bool × List Bool)
    let encCorrect : δ ↪ List Bool := encProd encUnary (encProd encBits encBits)
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hR : ComputableInPolyTime (fun a : γ => a.2.2.1) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hYD : ComputableInPolyTime (fun a : δ => a.2.2) encCorrect encBits := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × List Bool) => a.2.2)
        encCorrect encBits
      fun_prop
    have hND : ComputableInPolyTime (fun a : δ => a.1) encCorrect encUnary := by
      change ComputableInPolyTime (fun a : ℕ × (List Bool × List Bool) => a.1)
        encCorrect encUnary
      fun_prop
    have hProgram := corrProgram_isPoly p
    have hTnD : ComputableInPolyTime (fun a : δ => p.T a.1) encCorrect encUnary := hT.comp hND
    have hRun : ComputableInPolyTime
        (fun a : δ => Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
          ((corrPool p a.1 a.2.1).take (corrIdx p a.1 a.2.1 - 1)) a.2.2 (p.T a.1))
        encCorrect (encSilentOption encBits) := by
      polytime
    have hRunGetD : ComputableInPolyTime
        (fun a : δ => (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
          ((corrPool p a.1 a.2.1).take (corrIdx p a.1 a.2.1 - 1)) a.2.2
          (p.T a.1)).getD a.2.2)
        encCorrect encBits := by
      have hBody : ComputableInPolyTime (fun a : δ × List Bool => a.2)
          (encProd encCorrect encBits) encBits := by fun_prop
      have hElim := ComputableInPolyTime.optionElimWithInput
        (body := fun (_ : δ) (value : List Bool) => value) hRun hYD hBody
      exact hElim.of_enc_eq fun a => by
        cases Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
          ((corrPool p a.1 a.2.1).take (corrIdx p a.1 a.2.1 - 1)) a.2.2 (p.T a.1) <;> rfl
    have hIsZero : ComputableInPolyTime (fun a : δ => decide (corrIdx p a.1 a.2.1 = 0))
        encCorrect encBool := by
      have hND : ComputableInPolyTime (fun a : δ => a.1) encCorrect encUnary := by
        change ComputableInPolyTime (fun a : ℕ × (List Bool × List Bool) => a.1)
          encCorrect encUnary
        fun_prop
      have hRD : ComputableInPolyTime (fun a : δ => a.2.1) encCorrect encBits := by
        change ComputableInPolyTime (fun a : ℕ × (List Bool × List Bool) => a.2.1)
          encCorrect encBits
        fun_prop
      have hIdxD := hIdxLen.comp hND
      have hTwoND := ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const 2) hND
      have hCorrBase := ComputableInPolyTime.unary_add' hIdxD hTwoND
      have hCorrIdxLenD := hCorrIdxLen.comp hND
      have hCorrIdxBits := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hRD hCorrBase) hCorrIdxLenD
      have hCorrIdx : ComputableInPolyTime (fun a : δ => corrIdx p a.1 a.2.1)
          encCorrect encNat := by
        change ComputableInPolyTime
          (fun a : δ => Cslib.BitString.binaryValue
            ((a.2.1.drop (RikParams.idxLen a.1 + 2 * a.1)).take (p.corrIdxLen a.1)))
          encCorrect encNat
        exact ComputableInPolyTime.bitsBinaryValue.comp hCorrIdxBits
      exact ComputableInPolyTime.decide_eq' hCorrIdx (ComputableInPolyTime.const 0)
    have hCorrect : ComputableInPolyTime (fun a : δ => correct p a.1 a.2.1 a.2.2)
        encCorrect encBits := by
      change ComputableInPolyTime (fun a : δ =>
        if corrIdx p a.1 a.2.1 = 0 then a.2.2 else
          (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
            ((corrPool p a.1 a.2.1).take (corrIdx p a.1 a.2.1 - 1)) a.2.2
            (p.T a.1)).getD a.2.2) encCorrect encBits
      exact hIsZero.ite_decide hYD hRunGetD
    have hTn : ComputableInPolyTime (fun a : γ => p.T a.1) encInput encUnary := hT.comp hN
    have hBobEventsCore : ComputableInPolyTime
        (fun t : List Bool =>
          ((List.range ((t.length + 1) / 2)).map
            (fun i => some (t.getD (2 * i) false)) : List (Option Bool)))
        encBits (encList (encSilentOption encBool)) := by
      polytime
    have hEvenIndexed (t : List Bool) :
        Cslib.Kolmogorov.evenBits t =
          (List.range ((t.length + 1) / 2)).map (fun i => t.getD (2 * i) false) := by
      induction t using List.twoStepInduction with
      | nil => simp [Cslib.Kolmogorov.evenBits]
      | singleton b => simp [Cslib.Kolmogorov.evenBits]
      | cons_cons b₀ b₁ rest ih _ =>
        have hlen : (rest.length + 2 + 1) / 2 = (rest.length + 1) / 2 + 1 := by omega
        simp [Cslib.Kolmogorov.evenBits, hlen, List.range_succ_eq_map,
          Nat.mul_succ, ih]
    have hBobEvents : ComputableInPolyTime Cslib.Kolmogorov.bobEvents encBits
        (encList (encSilentOption encBool)) := by
      exact hBobEventsCore.of_enc_eq fun t => by
        exact congrArg (encList (encSilentOption encBool)) (by
          simp only [Cslib.Kolmogorov.bobEvents, hEvenIndexed, List.map_map,
            Function.comp_def])
    have hBobEvents' : ComputableInPolyTime
        (fun a : γ => Cslib.Kolmogorov.bobEvents a.2.2.2)
        encInput (encList (encSilentOption encBool)) := by
      have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
        change ComputableInPolyTime (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
          AltProtocol.encPartyIn encBits
        fun_prop
      exact hBobEvents.comp hTau
    have hExtendCore : ComputableInPolyTime
        (fun q : ℕ × List (Option Bool) => q.2 ++ List.replicate (4 * q.1 + 4) none)
        (encProd encUnary (encList (encSilentOption encBool)))
        (encList (encSilentOption encBool)) := by polytime
    have hExtend := hExtendCore.comp (hTn.prod hBobEvents')
    have hReplay : ComputableInPolyTime
        (fun a : γ => Cslib.Kolmogorov.progReplay (bobProg a.1 a.2.2.1)
          (p.T a.1) (Cslib.Kolmogorov.bobEvents a.2.2.2 ++ List.replicate (4 * p.T a.1 + 4) none))
        encInput (encList Cslib.Kolmogorov.encPartyAct) := by
      have hBobProgram : ComputableInPolyTime (fun a : γ => bobProg a.1 a.2.2.1)
          encInput encBits := by
        have hIdx : ComputableInPolyTime (fun a : γ => RikParams.idxLen a.1)
            encInput encUnary := hIdxLen.comp hN
        have hCount : ComputableInPolyTime (fun a : γ => 2 * a.1)
            encInput encUnary := ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.const 2) hN
        have hPool0 : ComputableInPolyTime
            (fun a : γ => a.2.2.1.drop (RikParams.idxLen a.1)) encInput encBits :=
          ComputableInPolyTime.bitsDropWithInput hR hIdx
        have hPool := ComputableInPolyTime.bitsTakeWithInput hPool0 hCount
        have hPoolLen := ComputableInPolyTime.length_bits.comp hPool
        have hPrefix := ComputableInPolyTime.bitsTakeWithInput hR hIdx
        have hValue := ComputableInPolyTime.bitsBinaryValue.comp hPrefix
        have hBound := ComputableInPolyTime.binary_min_unary' hPoolLen hValue
        exact (ComputableInPolyTime.bitsTakeWithInput hPool hBound).of_enc_eq fun a =>
          hTakeCap ((a.2.2.1.drop (RikParams.idxLen a.1)).take (2 * a.1))
            (Cslib.BitString.binaryValue (a.2.2.1.take (RikParams.idxLen a.1)))
      exact Cslib.Kolmogorov.computableInPolyTime_progReplay.comp
        (hBobProgram.prod (hTn.prod hExtend))
    have hFirst := Cslib.Kolmogorov.computableInPolyTime_firstHalt.comp hReplay
    have hCorrectApplied : ComputableInPolyTime
        (fun a : γ => correct p a.1 a.2.2.1 (Cslib.Kolmogorov.firstHalt
          (Cslib.Kolmogorov.progReplay (bobProg a.1 a.2.2.1) (p.T a.1)
            (Cslib.Kolmogorov.bobEvents a.2.2.2 ++
              List.replicate (4 * p.T a.1 + 4) none)))) encInput encBits := by
      exact hCorrect.comp (hN.prod (hR.prod hFirst))
    have hPadCore : ComputableInPolyTime
        (fun q : ℕ × List Bool => (q.2 ++ List.replicate q.1 false).take q.1)
        (encProd encUnary encBits) encBits := by polytime
    change ComputableInPolyTime
      (fun a : γ => padTo a.1 (correct p a.1 a.2.2.1
        (Cslib.Kolmogorov.firstHalt (Cslib.Kolmogorov.progReplay
          (bobProg a.1 a.2.2.1) (p.T a.1)
          (Cslib.Kolmogorov.bobEvents a.2.2.2 ++
            List.replicate (4 * p.T a.1 + 4) none))))) encInput encBits
    exact hPadCore.comp (hN.prod hCorrectApplied)

/-- The equality test is polynomial-time. -/
theorem eqTest_isPoly (p : RikParams) : (eqTest p).IsPoly := by
  rcases RikParams.computableInPolyTime_schedules p with
    ⟨_, hHash, _, _, _, hEqLen⟩
  unfold AltProtocol.IsPoly
  refine ⟨?_, ?_, ComputableInPolyTime.const 0, ?_, ?_, ?_, ?_⟩
  · change ComputableInPolyTime (fun n : ℕ => 2 * p.eqLen n) encUnary encUnary
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hEqLen
  · change ComputableInPolyTime (fun n : ℕ => p.hashLen n * n) encUnary encUnary
    exact ComputableInPolyTime.unary_mul' hHash ComputableInPolyTime.id'
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hX : ComputableInPolyTime (fun a : γ => a.2.1) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hR : ComputableInPolyTime (fun a : γ => a.2.2.1) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hHashParam : ComputableInPolyTime (fun a : γ => p.hashLen a.1)
        encInput encUnary := hHash.comp hN
    have hWord := Cslib.BitString.LinearHash.computableInPolyTime_wordHash
      hHashParam hR hX
    have hTauLength : ComputableInPolyTime (fun a : γ => a.2.2.2.length)
        encInput encUnary := (ComputableInPolyTime.length_bits).comp hTau
    have hTwo : ComputableInPolyTime (fun _ : γ => 2) encInput encUnary :=
      ComputableInPolyTime.const 2
    have hIndex := ComputableInPolyTime.unary_div' hTauLength hTwo
    have hMsg := ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.bitsAppend hR hWord) hIndex false
    change ComputableInPolyTime
      (fun a : γ => (a.2.2.1 ++
        Cslib.BitString.LinearHash.wordHash (p.hashLen a.1) a.2.2.1 a.2.1).getD
          (a.2.2.2.length / 2) false) encInput encBool
    exact hMsg
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hX : ComputableInPolyTime (fun a : γ => a.2.1) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hHashParam : ComputableInPolyTime (fun a : γ => p.hashLen a.1)
        encInput encUnary := hHash.comp hN
    have hTauLength : ComputableInPolyTime (fun a : γ => a.2.2.2.length)
        encInput encUnary := (ComputableInPolyTime.length_bits).comp hTau
    have hTauLengthPlus := ComputableInPolyTime.unary_add' hTauLength
      (ComputableInPolyTime.const 1)
    have hRoundCount := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) (hEqLen.comp hN)
    have hLengthTest := ComputableInPolyTime.unary_decide_eq hTauLengthPlus hRoundCount
    have evenBits_indexed (t : List Bool) :
        Cslib.Kolmogorov.evenBits t =
          (List.range ((t.length + 1) / 2)).map (fun i => t.getD (2 * i) false) := by
      induction t using List.twoStepInduction with
      | nil => simp [Cslib.Kolmogorov.evenBits]
      | singleton b => simp [Cslib.Kolmogorov.evenBits]
      | cons_cons b₀ b₁ rest ih _ =>
        have hlen : (rest.length + 2 + 1) / 2 = (rest.length + 1) / 2 + 1 := by omega
        simp [Cslib.Kolmogorov.evenBits, hlen, List.range_succ_eq_map, Nat.mul_succ, ih]
    have hEven : ComputableInPolyTime (fun a : γ => Cslib.Kolmogorov.evenBits a.2.2.2)
        encInput encBits := by
      simp only [evenBits_indexed]
      polytime
    have hWidth := ComputableInPolyTime.unary_mul' hHashParam hN
    have hTaken := ComputableInPolyTime.bitsTakeWithInput hEven hWidth
    have hDropped := ComputableInPolyTime.bitsDropWithInput hEven hWidth
    have hDigest := Cslib.BitString.LinearHash.computableInPolyTime_wordHash
      hHashParam hTaken hX
    have hDigestEq := hDigest.decide_eq' hDropped
    have hMsg := ComputableInPolyTime.bool_and.comp (hLengthTest.prod hDigestEq)
    change ComputableInPolyTime
      (fun a : γ => decide (a.2.2.2.length + 1 = 2 * p.eqLen a.1) &&
        decide (Cslib.BitString.LinearHash.wordHash (p.hashLen a.1)
          ((Cslib.Kolmogorov.evenBits a.2.2.2).take (p.hashLen a.1 * a.1)) a.2.1 =
          (Cslib.Kolmogorov.evenBits a.2.2.2).drop (p.hashLen a.1 * a.1)))
      encInput encBool
    exact hMsg
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hX : ComputableInPolyTime (fun a : γ => a.2.1) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hLast : ComputableInPolyTime (fun a : γ => a.2.2.2.getLastD false)
        encInput encBool := by
      simp only [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
        ← List.headD_eq_head?_getD]
      exact (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.bitsReverse.comp hTau)
    have hReplicate : ComputableInPolyTime (fun a : γ => List.replicate a.1 false)
        encInput encBits := (ComputableInPolyTime.bitsReplicate false).comp hN
    change ComputableInPolyTime
      (fun a : γ => if a.2.2.2.getLastD false then a.2.1 else List.replicate a.1 false)
      encInput encBits
    exact (hLast.ite' hX hReplicate).of_enc_eq fun a => by
      cases a.2.2.2.getLastD false <;> rfl
  · let γ := ℕ × (List Bool × (List Bool × List Bool))
    let encInput : γ ↪ List Bool := AltProtocol.encPartyIn
    have hN : ComputableInPolyTime (fun a : γ => a.1) encInput encUnary := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.1)
        AltProtocol.encPartyIn encUnary
      fun_prop
    have hX : ComputableInPolyTime (fun a : γ => a.2.1) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.1)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hTau : ComputableInPolyTime (fun a : γ => a.2.2.2) encInput encBits := by
      change ComputableInPolyTime
        (fun a : ℕ × (List Bool × (List Bool × List Bool)) => a.2.2.2)
        AltProtocol.encPartyIn encBits
      fun_prop
    have hLast : ComputableInPolyTime (fun a : γ => a.2.2.2.getLastD false)
        encInput encBool := by
      simp only [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
        ← List.headD_eq_head?_getD]
      exact (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.bitsReverse.comp hTau)
    have hReplicate : ComputableInPolyTime (fun a : γ => List.replicate a.1 false)
        encInput encBits := (ComputableInPolyTime.bitsReplicate false).comp hN
    change ComputableInPolyTime
      (fun a : γ => if a.2.2.2.getLastD false then a.2.1 else List.replicate a.1 false)
      encInput encBits
    exact (hLast.ite' hX hReplicate).of_enc_eq fun a => by
      cases a.2.2.2.getLastD false <;> rfl

/-- The weak protocol is polynomial-time. -/
theorem rikProtocol_isPoly (p : RikParams) : (rikProtocol p).IsPoly := by
  unfold rikProtocol
  exact AltProtocol.isPoly_seq (rikPhase1_isPoly p) (eqTest_isPoly p)

/-- Both keys of the weak protocol have length `n`. -/
theorem rikProtocol_keyLength (p : RikParams) : (rikProtocol p).KeyLength id := by
  intro n rA rB hrA hrB
  have hphase :
      ((rikPhase1 p).run n [] [] (rA.take ((rikPhase1 p).coinsA n))
        (rB.take ((rikPhase1 p).coinsB n))).2.1.length = n ∧
      ((rikPhase1 p).run n [] [] (rA.take ((rikPhase1 p).coinsA n))
        (rB.take ((rikPhase1 p).coinsB n))).2.2.length = n := by
    constructor <;> simp [AltProtocol.run, rikPhase1, length_padTo]
  have heq : ∀ xA xB rA' rB', xA.length = n → xB.length = n →
      ((eqTest p).run n xA xB rA' rB').2.1.length = n ∧
        ((eqTest p).run n xA xB rA' rB').2.2.length = n := by
    intro xA xB rA' rB' hxA hxB
    simp only [AltProtocol.run, eqTest]
    split <;> simp [hxA, hxB]
  rw [rikProtocol, AltProtocol.run_seq]
  exact heq _ _ _ _ hphase.1 hphase.2

/-- Both outputs of the replay phase have length `n`, for all coins and private inputs. -/
theorem length_rikPhase1_run (p : RikParams) (n : ℕ) (xA xB rA rB : List Bool) :
    ((rikPhase1 p).run n xA xB rA rB).2.1.length = n ∧
      ((rikPhase1 p).run n xA xB rA rB).2.2.length = n := by
  constructor <;> simp [AltProtocol.run, rikPhase1, length_padTo]

/-- Coins that select a program pair running to `(π, x, y)` within `T n` steps replay that run:
the replay phase has transcript `π`, Alice outputs `x`, and Bob outputs his correction of `y`. -/
theorem rikPhase1_run_of_interactiveRunFor {p : RikParams} {n : ℕ}
    {pA pB π x y zA zB rC xA xB : List Bool}
    (hrun : Cslib.Kolmogorov.interactiveRunFor pA pB (p.T n) = some (π, x, y))
    (hπ : π.length = n) (hx : x.length = n)
    (hpA : pA.length ≤ 2 * n) (hpB : pB.length ≤ 2 * n)
    (_hzA : zA.length = 2 * n - pA.length)
    (_hzB : zB.length = 2 * n - pB.length) :
    (rikPhase1 p).run n xA xB
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA)
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC) =
      (π, x, padTo n (correct p n
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC) y)) := by
  have hprogA : aliceProg n
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA) = pA :=
    aliceProg_coins hpA
  have hprogB : bobProg n
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC) = pB := by
    simpa only [List.append_assoc] using
      (bobProg_coins (n := n) (pB := pB) (rest := zB ++ rC) hpB)
  have htrace := Cslib.Kolmogorov.progReplay_trace hrun
  have hbit : ∀ (i : ℕ) (hi : i < π.length), π[i] =
      if i % 2 = 0 then (rikPhase1 p).msgA n xA
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA) (π.take i)
      else (rikPhase1 p).msgB n xB
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC)
        (π.take i) := by
    intro i hi
    by_cases heven : i % 2 = 0
    · let j := i / 2
      have hij : i = 2 * j := by dsimp [j]; omega
      have hj : 2 * j < π.length := by omega
      have hdiv : (2 * j) / 2 = j := by omega
      have htakeLen : (π.take (2 * j)).length = 2 * j := by
        simp [List.length_take, Nat.min_eq_left hj.le]
      have hmsgIdx : (π.take (2 * j)).length / 2 = j := by rw [htakeLen]; omega
      rw [ite_eq_left heven]
      simp only [rikPhase1]
      simpa only [hij, hdiv, htakeLen, hmsgIdx, hprogA] using (htrace.1 j hj).symm
    · let j := i / 2
      have hij : i = 2 * j + 1 := by
        have hiMod : i % 2 = 1 := by omega
        dsimp [j]
        omega
      have hj : 2 * j + 1 < π.length := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      have htakeLen : (π.take (2 * j + 1)).length = 2 * j + 1 := by
        simp [List.length_take, Nat.min_eq_left hj.le]
      have hmsgIdx : (π.take (2 * j + 1)).length / 2 = j := by rw [htakeLen]; omega
      rw [ite_eq_right heven]
      simp only [rikPhase1]
      simpa only [hij, hdiv, htakeLen, hmsgIdx, hprogB] using (htrace.2.1 j hj).symm
  have htrans : (rikPhase1 p).transcript n xA xB
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA)
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC) = π := by
    apply AltProtocol.transcript_eq_of_spec
    · simpa [rikPhase1] using hπ
    · exact hbit
  have hhaltA : Cslib.Kolmogorov.firstHalt
      (Cslib.Kolmogorov.progReplay pA (p.T n)
        (Cslib.Kolmogorov.aliceEvents π ++ List.replicate (4 * p.T n + 4) none)) = x :=
    htrace.2.2.1
  have hhaltB : Cslib.Kolmogorov.firstHalt
      (Cslib.Kolmogorov.progReplay pB (p.T n)
        (Cslib.Kolmogorov.bobEvents π ++ List.replicate (4 * p.T n + 4) none)) = y :=
    htrace.2.2.2
  change ((rikPhase1 p).transcript n xA xB
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA)
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC),
    (rikPhase1 p).outA n xA
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA)
      ((rikPhase1 p).transcript n xA xB
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA)
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC)),
    (rikPhase1 p).outB n xB
      (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC)
      ((rikPhase1 p).transcript n xA xB
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pA.length ++ pA ++ zA)
        (Cslib.BitString.binaryWord (RikParams.idxLen n) pB.length ++ pB ++ zB ++ rC))) = _
  rw [htrans]
  simp only [rikPhase1, hprogA, hprogB, hhaltA, hhaltB]
  rw [padTo_of_length hx]

/-- A correction index `|q| + 1` followed by a program `q` that computes `x` from `y` within
`T n` steps corrects `y` to `x`. -/
theorem correct_coins {p : RikParams} {n : ℕ} {pre q rest y x : List Bool}
    (hpre : pre.length = RikParams.idxLen n + 2 * n) (hq : q.length ≤ p.corrLen n)
    (hrun : Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor q y (p.T n) = some x) :
    correct p n (pre ++ Cslib.BitString.binaryWord (p.corrIdxLen n) (q.length + 1) ++ q ++ rest) y
      = x := by
  have hlt : q.length + 1 < 2 ^ p.corrIdxLen n := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p.corrLen n + 1)
    unfold RikParams.corrIdxLen; omega
  have hw := Cslib.BitString.length_binaryWord hlt
  have hidx : corrIdx p n
      (pre ++ Cslib.BitString.binaryWord (p.corrIdxLen n) (q.length + 1) ++ q ++ rest) =
      q.length + 1 := by
    simp only [corrIdx, List.append_assoc]
    rw [List.drop_left' hpre, List.take_left' hw, Cslib.BitString.binaryValue_binaryWord]
  have hpool : corrPool p n
      (pre ++ Cslib.BitString.binaryWord (p.corrIdxLen n) (q.length + 1) ++ q ++ rest) =
      q ++ rest := by
    simp only [corrPool, List.append_assoc]
    rw [← List.drop_drop, List.drop_left' hpre, List.drop_left' hw]
  unfold correct
  rw [hidx, hpool]
  simp [hrun]

/-- The correction index `0` leaves Bob's output unchanged. -/
theorem correct_coins_zero {p : RikParams} {n : ℕ} {pre rest y : List Bool}
    (hpre : pre.length = RikParams.idxLen n + 2 * n) :
    correct p n (pre ++ Cslib.BitString.binaryWord (p.corrIdxLen n) 0 ++ rest) y = y := by
  have hw : (Cslib.BitString.binaryWord (p.corrIdxLen n) 0).length = p.corrIdxLen n :=
    Cslib.BitString.length_binaryWord (Nat.two_pow_pos _)
  unfold correct corrIdx
  simp only [List.append_assoc]
  rw [List.drop_left' hpre, List.take_left' hw, Cslib.BitString.binaryValue_binaryWord]
  simp

/-- The run of the equality test on a seed `h` of length `hashLen n · n`: Alice sends `h` and
the digest of `xa`, Bob's last bit is the acceptance bit `acc`, and the outputs are the private
inputs if `acc` and `0^n` otherwise. -/
theorem eqTest_run {p : RikParams} (hp : p.Valid) {n : ℕ}
    {h xa yb : List Bool} (hh : h.length = p.hashLen n * n) :
    let m := p.hashLen n
    let acc := decide (Cslib.BitString.LinearHash.wordHash m h yb =
      Cslib.BitString.LinearHash.wordHash m h xa)
    (eqTest p).run n xa yb h [] =
      (Cslib.Kolmogorov.interleave (h ++ Cslib.BitString.LinearHash.wordHash m h xa)
          (List.replicate (p.eqLen n - 1) false ++ [acc]),
        if acc then xa else List.replicate n false,
        if acc then yb else List.replicate n false) := by
  let m := p.hashLen n
  let L := p.eqLen n
  let acc := decide (Cslib.BitString.LinearHash.wordHash m h yb =
    Cslib.BitString.LinearHash.wordHash m h xa)
  let a := h ++ Cslib.BitString.LinearHash.wordHash m h xa
  let b := List.replicate (L - 1) false ++ [acc]
  let t := Cslib.Kolmogorov.interleave a b
  have hm : 1 ≤ m := RikParams.one_le_hashLen hp n
  have hL : L = m * n + m := by
    simp [L, m, RikParams.eqLen]
  have hLpos : 1 ≤ L := by rw [hL]; omega
  have ha : a.length = L := by
    simp [a, L, m, RikParams.eqLen, hh]
  have hb : b.length = L := by
    simp [b, Nat.sub_add_cancel hLpos]
  have hab : a.length = b.length := ha.trans hb.symm
  have htlen : t.length = (eqTest p).rounds n := by
    change t.length = 2 * p.eqLen n
    calc
      t.length = 2 * a.length := Cslib.Kolmogorov.length_interleave hab
      _ = 2 * p.eqLen n := by simp [ha, L]
  have hbit : ∀ (i : ℕ) (hi : i < t.length), t[i] =
      if i % 2 = 0 then (eqTest p).msgA n xa h (t.take i)
      else (eqTest p).msgB n yb [] (t.take i) := by
    intro i hi
    have hi' : i < 2 * L := by
      rw [htlen] at hi
      change i < 2 * p.eqLen n at hi
      simpa [L] using hi
    have hj : i / 2 < L := by omega
    have hEvenBound : i / 2 < (Cslib.Kolmogorov.evenBits t).length := by
      rw [Cslib.Kolmogorov.length_evenBits, htlen]
      change i / 2 < (2 * p.eqLen n + 1) / 2
      omega
    have hOddBound : i / 2 < (Cslib.Kolmogorov.oddBits t).length := by
      rw [Cslib.Kolmogorov.length_oddBits, htlen]
      rw [show (eqTest p).rounds n = 2 * L by rfl]
      omega
    have htakeLen : (t.take i).length = i := by
      rw [List.length_take]
      exact Nat.min_eq_left hi.le
    by_cases he : i % 2 = 0
    · have hEven : a.getD (i / 2) false = t[2 * (i / 2)] := by
        calc
          a.getD (i / 2) false = (Cslib.Kolmogorov.evenBits t).getD (i / 2) false := by
            rw [← Cslib.Kolmogorov.evenBits_interleave hab]
          _ = (Cslib.Kolmogorov.evenBits t)[i / 2] :=
            List.getD_eq_getElem _ _ hEvenBound
          _ = t[2 * (i / 2)] :=
            Cslib.Kolmogorov.getElem_evenBits t (i / 2) (by omega)
      have hti : t[i] = a[i / 2] := by
        have hidx : i = 2 * (i / 2) := by omega
        have hval : t[i] = t[2 * (i / 2)]'(by omega) := by
          calc
            t[i] = t.getD i false := (List.getD_eq_getElem _ _ hi).symm
            _ = t.getD (2 * (i / 2)) false := by rw [hidx]; congr 1; omega
            _ = t[2 * (i / 2)] := List.getD_eq_getElem _ _ (by omega)
        calc
          t[i] = t[2 * (i / 2)] := hval
          _ = a.getD (i / 2) false := hEven.symm
          _ = a[i / 2] := List.getD_eq_getElem _ _ (by rw [ha]; exact hj)
      have hidx : i / 2 < a.length := by rw [ha]; exact hj
      have hmsg : (eqTest p).msgA n xa h (t.take i) = a[i / 2] := by
        dsimp [eqTest]
        rw [htakeLen, List.getD_eq_getElem _ _ hidx]
      calc
        t[i] = a[i / 2] := hti
        _ = (eqTest p).msgA n xa h (t.take i) := hmsg.symm
        _ = if i % 2 = 0 then (eqTest p).msgA n xa h (t.take i)
            else (eqTest p).msgB n yb [] (t.take i) := by simp [he]
    · have hOdd : b.getD (i / 2) false = t[2 * (i / 2) + 1] := by
        calc
          b.getD (i / 2) false = (Cslib.Kolmogorov.oddBits t).getD (i / 2) false := by
            rw [← Cslib.Kolmogorov.oddBits_interleave hab]
          _ = (Cslib.Kolmogorov.oddBits t)[i / 2] :=
            List.getD_eq_getElem _ _ hOddBound
          _ = t[2 * (i / 2) + 1] :=
            Cslib.Kolmogorov.getElem_oddBits t (i / 2) (by omega)
      have hti : t[i] = b[i / 2] := by
        have hidx : i = 2 * (i / 2) + 1 := by omega
        have hval : t[i] = t[2 * (i / 2) + 1]'(by omega) := by
          calc
            t[i] = t.getD i false := (List.getD_eq_getElem _ _ hi).symm
            _ = t.getD (2 * (i / 2) + 1) false := by rw [hidx]; congr 1; omega
            _ = t[2 * (i / 2) + 1] := List.getD_eq_getElem _ _ (by omega)
        calc
          t[i] = t[2 * (i / 2) + 1] := hval
          _ = b.getD (i / 2) false := hOdd.symm
          _ = b[i / 2] := List.getD_eq_getElem _ _ (by rw [hb]; exact hj)
      by_cases hlast : i / 2 = L - 1
      · have hE : Cslib.Kolmogorov.evenBits (t.take i) = a := by
          rw [show i = 2 * (L - 1) + 1 by omega]
          rw [Cslib.Kolmogorov.evenBits_take_two_mul_add_one,
            Cslib.Kolmogorov.evenBits_interleave hab,
            Nat.sub_add_cancel hLpos]
          exact List.take_of_length_le (by rw [ha])
        have hseed : (Cslib.Kolmogorov.evenBits (t.take i)).take (m * n) = h := by
          rw [hE]
          exact List.take_left' hh
        have hdigest : (Cslib.Kolmogorov.evenBits (t.take i)).drop (m * n) =
            Cslib.BitString.LinearHash.wordHash m h xa := by
          rw [hE]
          exact List.drop_left' hh
        have hmsg : (eqTest p).msgB n yb [] (t.take i) = acc := by
          dsimp [eqTest]
          rw [htakeLen]
          have hround : i + 1 = 2 * p.eqLen n := by
            change i + 1 = 2 * L
            omega
          have hdec : decide (i + 1 = 2 * p.eqLen n) = true := by simp [hround]
          rw [hdec, hseed, hdigest]
          simp only [m, acc, Bool.true_and]
        have hbLast : b[L - 1] = acc := by
          dsimp [b]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [ite_eq_right he]
        calc
          t[i] = b[i / 2] := hti
          _ = acc := by simpa [hlast] using hbLast
          _ = (eqTest p).msgB n yb [] (t.take i) := hmsg.symm
      · have hjlt : i / 2 < L - 1 := by omega
        have hmsg : (eqTest p).msgB n yb [] (t.take i) = false := by
          dsimp [eqTest]
          rw [htakeLen]
          have hcond : i + 1 ≠ 2 * p.eqLen n := by
            change i + 1 ≠ 2 * L
            omega
          simp [hcond]
        have hbFalse : b[i / 2] = false := by
          dsimp [b]
          rw [List.getElem_append_left (by simpa using hjlt)]
          simp
        rw [ite_eq_right he]
        calc
          t[i] = b[i / 2] := hti
          _ = false := hbFalse
          _ = (eqTest p).msgB n yb [] (t.take i) := hmsg.symm
  have htrans : (eqTest p).transcript n xa yb h [] = t :=
    AltProtocol.transcript_eq_of_spec htlen hbit
  have hlastPos : 2 * (L - 1) + 1 < t.length := by
    rw [htlen, show (eqTest p).rounds n = 2 * L by rfl]
    omega
  have hoddLast : b.getD (L - 1) false = t[2 * (L - 1) + 1]'hlastPos := by
    have hbound : L - 1 < (Cslib.Kolmogorov.oddBits t).length := by
      rw [Cslib.Kolmogorov.length_oddBits, htlen,
        show (eqTest p).rounds n = 2 * L by rfl]
      omega
    calc
      b.getD (L - 1) false = (Cslib.Kolmogorov.oddBits t).getD (L - 1) false := by
        rw [← Cslib.Kolmogorov.oddBits_interleave hab]
      _ = (Cslib.Kolmogorov.oddBits t)[L - 1] :=
        List.getD_eq_getElem _ _ hbound
      _ = t[2 * (L - 1) + 1] :=
        Cslib.Kolmogorov.getElem_oddBits t (L - 1) hlastPos
  have hbLast : b[L - 1] = acc := by
    dsimp [b]
    rw [List.getElem_append_right (by simp)]
    simp
  have hlast : t.getLastD false = acc := by
    have hindex : t.length - 1 = 2 * (L - 1) + 1 := by
      rw [htlen, show (eqTest p).rounds n = 2 * L by rfl]
      omega
    calc
      t.getLastD false = t.getLast?.getD false := by rw [List.getLastD_eq_getLast?]
      _ = t[t.length - 1]?.getD false := by rw [List.getLast?_eq_getElem?]
      _ = t[2 * (L - 1) + 1]'hlastPos := by
        rw [hindex]
        simp only [List.getElem?_eq_getElem hlastPos, Option.getD_some]
      _ = b.getD (L - 1) false := hoddLast.symm
      _ = b[L - 1] := List.getD_eq_getElem _ _ (by rw [hb]; omega)
      _ = acc := hbLast
  dsimp only
  change (eqTest p).run n xa yb h [] =
    (t, if acc then xa else List.replicate n false,
      if acc then yb else List.replicate n false)
  change ((eqTest p).transcript n xa yb h [],
    (eqTest p).outA n xa h ((eqTest p).transcript n xa yb h []),
    (eqTest p).outB n yb [] ((eqTest p).transcript n xa yb h [])) = _
  rw [htrans]
  simp only [eqTest, hlast]

/-- If the replay phase ends with both parties holding `x`, then the weak protocol with a seed
`h` of length `hashLen n · n` has the canonical transcript and both keys equal `x`. -/
theorem rikProtocol_run_good {p : RikParams} (hp : p.Valid) {n : ℕ}
    {rA rB h π x : List Bool}
    (hrA : rA.length = (rikPhase1 p).coinsA n)
    (hrB : rB.length = (rikPhase1 p).coinsB n)
    (hph1 : (rikPhase1 p).run n [] [] rA rB = (π, x, x))
    (_hπ : π.length = n) (hh : h.length = p.hashLen n * n) :
    (rikProtocol p).run n [] [] (rA ++ h) rB =
      (rikCanon p n π h
          (Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x), x, x) := by
  have hAtake : (rA ++ h).take ((rikPhase1 p).coinsA n) = rA :=
    List.take_left' hrA
  have hBtake : rB.take ((rikPhase1 p).coinsB n) = rB := by
    rw [← hrB]
    exact List.take_of_length_le (le_rfl)
  have hAdrop : (rA ++ h).drop ((rikPhase1 p).coinsA n) = h :=
    List.drop_left' hrA
  have hBdrop : rB.drop ((rikPhase1 p).coinsB n) = [] := by
    rw [← hrB, List.drop_length]
  have hEq : (eqTest p).run n x x h [] =
      (Cslib.Kolmogorov.interleave
          (h ++ Cslib.BitString.LinearHash.wordHash (p.hashLen n) h x)
          (List.replicate (p.eqLen n - 1) false ++ [true]), x, x) := by
    simpa using (eqTest_run hp (n := n) (h := h) (xa := x) (yb := x) hh)
  rw [rikProtocol, AltProtocol.run_seq]
  simp only [hAtake, hBtake, hAdrop, hBdrop, hph1, hEq]
  rfl

/-- For distinct words `xa ≠ yb` of length `n`, a uniform seed of `m n` bits makes their word
hashes collide with probability at most `2^{-m}`. -/
theorem uniformList_wordHash_collision_le {n m : ℕ} {xa yb : List Bool}
    (hx : xa.length = n) (hy : yb.length = n) (hne : xa ≠ yb) :
    (Cslib.BitString.uniformList (m * n)).toOuterMeasure
        {h | Cslib.BitString.LinearHash.wordHash m h xa =
          Cslib.BitString.LinearHash.wordHash m h yb} ≤
      ((2 : ENNReal)⁻¹) ^ m := by
  classical
  let u : Cslib.BitString n := Cslib.BitString.ofList n xa
  let v : Cslib.BitString n := Cslib.BitString.ofList n yb
  have hxa : List.ofFn u = xa := Cslib.BitString.ofFn_ofList hx
  have hyb : List.ofFn v = yb := Cslib.BitString.ofFn_ofList hy
  have huv : u ≠ v := by
    intro huv
    apply hne
    rw [← hxa, ← hyb, huv]
  have hevent :
      {r : Cslib.BitString (m * n) |
        Cslib.BitString.LinearHash.wordHash m (List.ofFn r) xa =
          Cslib.BitString.LinearHash.wordHash m (List.ofFn r) yb} =
      {r | Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) u =
        Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) v} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    rw [← hxa, ← hyb, Cslib.BitString.LinearHash.wordHash_eq_ofFn,
      Cslib.BitString.LinearHash.wordHash_eq_ofFn]
    simp only [Cslib.BitString.ofList_ofFn]
    constructor
    · intro heq
      exact List.ofFn_injective heq
    · intro h
      exact congrArg List.ofFn h
  have hprob :
      (Cslib.BitString.uniformList (m * n)).toOuterMeasure
          {h | Cslib.BitString.LinearHash.wordHash m h xa =
            Cslib.BitString.LinearHash.wordHash m h yb} =
        (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString (m * n))).toOuterMeasure
          {r | Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) u =
            Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) v} := by
    rw [Cslib.BitString.uniformList, PMF.toOuterMeasure_map_apply]
    exact congrArg _ hevent
  have hcollision := Cslib.BitString.LinearHash.isTwoUniversal_flat n m u v huv
  have hcollision' :
    (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString (m * n))).toOuterMeasure
          {r | Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) u =
            Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) v} ≤
        (Fintype.card (Cslib.BitString m) : ENNReal)⁻¹ := by
    simpa only [Cslib.BitString.blocksEquiv_apply] using hcollision
  calc
    (Cslib.BitString.uniformList (m * n)).toOuterMeasure
        {h | Cslib.BitString.LinearHash.wordHash m h xa =
          Cslib.BitString.LinearHash.wordHash m h yb} =
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString (m * n))).toOuterMeasure
        {r | Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) u =
          Cslib.BitString.LinearHash.hash (Cslib.BitString.block r) v} := hprob
    _ ≤ (Fintype.card (Cslib.BitString m) : ENNReal)⁻¹ := hcollision'
    _ = ((2 : ENNReal)⁻¹) ^ m := by
      simp [ENNReal.inv_pow]

private theorem rikProtocol_disagreement_le_hash_test_bound {p : RikParams} (hp : p.Valid)
    (n : ℕ) {xa yb : List Bool} (hxa : xa.length = n) (hyb : yb.length = n) :
    (Cslib.BitString.uniformList (p.hashLen n * n)).toOuterMeasure
      {h | ((eqTest p).run n xa yb h []).2.1 ≠ ((eqTest p).run n xa yb h []).2.2} ≤
      ((2 : ENNReal)⁻¹) ^ p.hashLen n := by
  let m := p.hashLen n
  let μ := Cslib.BitString.uniformList (m * n)
  have hbad : μ.toOuterMeasure
      {h | ((eqTest p).run n xa yb h []).2.1 ≠ ((eqTest p).run n xa yb h []).2.2} =
      μ.toOuterMeasure {h | h.length = m * n ∧
        ((eqTest p).run n xa yb h []).2.1 ≠ ((eqTest p).run n xa yb h []).2.2} := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    ext h
    change (h ∈ {h | ((eqTest p).run n xa yb h []).2.1 ≠
        ((eqTest p).run n xa yb h []).2.2} ∧ h ∈ μ.support) ↔
      (h ∈ {h | h.length = m * n ∧ ((eqTest p).run n xa yb h []).2.1 ≠
        ((eqTest p).run n xa yb h []).2.2} ∧ h ∈ μ.support)
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hdis, hh⟩
      exact ⟨⟨Cslib.BitString.mem_support_uniformList_iff.mp hh, hdis⟩, hh⟩
    · rintro ⟨⟨_, hdis⟩, hh⟩
      exact ⟨hdis, hh⟩
  by_cases hxy : xa = yb
  · rw [hbad]
    have hempty : {h | h.length = m * n ∧
        ((eqTest p).run n xa yb h []).2.1 ≠ ((eqTest p).run n xa yb h []).2.2} = ∅ := by
      ext h
      constructor
      · intro hh
        rcases hh with ⟨hh, hdis⟩
        have hrun := eqTest_run hp (n := n) (h := h) (xa := xa) (yb := yb) hh
        rw [hrun] at hdis
        simp [hxy] at hdis
      · intro hh
        cases hh
    rw [hempty]
    simp
  · rw [hbad]
    calc
      μ.toOuterMeasure {h | h.length = m * n ∧
          ((eqTest p).run n xa yb h []).2.1 ≠ ((eqTest p).run n xa yb h []).2.2} ≤
        μ.toOuterMeasure {h | Cslib.BitString.LinearHash.wordHash m h xa =
          Cslib.BitString.LinearHash.wordHash m h yb} := by
            apply μ.toOuterMeasure.mono
            intro h hh
            rcases hh with ⟨hh, hdis⟩
            have hrun := eqTest_run hp (n := n) (h := h) (xa := xa) (yb := yb) hh
            rw [hrun] at hdis
            by_cases hcollision : Cslib.BitString.LinearHash.wordHash m h yb =
                Cslib.BitString.LinearHash.wordHash m h xa
            · exact hcollision.symm
            · have hcollision' : Cslib.BitString.LinearHash.wordHash (p.hashLen n) h yb ≠
                  Cslib.BitString.LinearHash.wordHash (p.hashLen n) h xa := by
                simpa [m] using hcollision
              simp [hcollision'] at hdis
      _ ≤ ((2 : ENNReal)⁻¹) ^ m := by
        exact uniformList_wordHash_collision_le hxa hyb hxy

/-- The keys of the weak protocol disagree with probability at most `2^{-hashLen n}`. -/
theorem rikProtocol_disagreement_le {p : RikParams} (hp : p.Valid) (n : ℕ) :
    (rikProtocol p).toKeyExchange.disagreement n ≤ ((2 : ENNReal)⁻¹) ^ p.hashLen n := by
  let μA := Cslib.BitString.uniformList ((rikPhase1 p).coinsA n)
  let μB := Cslib.BitString.uniformList ((rikPhase1 p).coinsB n)
  let μH := Cslib.BitString.uniformList ((eqTest p).coinsA n)
  let F : List Bool → List Bool → List Bool →
      Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
    fun rA rB h =>
    let oQ := (rikPhase1 p).run n [] [] rA rB
    let oR := (eqTest p).run n oQ.2.1 oQ.2.2 h []
    ⟨oQ.1 ++ List.replicate ((rikPhase1 p).rounds n % 2) false ++ oR.1,
      oR.2.1, oR.2.2⟩
  have hexec : (rikProtocol p).toKeyExchange.execute n =
      μA.bind fun rA => μB.bind fun rB => μH.map (F rA rB) := by
    rw [rikProtocol, Cslib.Crypto.AltProtocol.execute_seq]
    simp only [eqTest, Cslib.BitString.uniformList_zero]
    congr 1
    funext rA
    congr 1
    funext rB
    rw [← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro h hh
    calc
      (PMF.pure []).bind (fun rB₂ => PMF.pure
          { transcript := ((rikPhase1 p).run n [] [] rA rB).1 ++
              List.replicate ((rikPhase1 p).rounds n % 2) false ++
              ((eqTest p).run n ((rikPhase1 p).run n [] [] rA rB).2.1
                ((rikPhase1 p).run n [] [] rA rB).2.2 h rB₂).1,
            aliceKey := ((eqTest p).run n ((rikPhase1 p).run n [] [] rA rB).2.1
                ((rikPhase1 p).run n [] [] rA rB).2.2 h rB₂).2.1,
            bobKey := ((eqTest p).run n ((rikPhase1 p).run n [] [] rA rB).2.1
                ((rikPhase1 p).run n [] [] rA rB).2.2 h rB₂).2.2 }) =
        (PMF.pure []).bind (fun _ => PMF.pure (F rA rB h)) := by
          apply Cslib.Probability.PMF.bind_congr_on_support
          intro rB₂ hrB₂
          congr 1
      _ = PMF.pure (F rA rB h) := by simp
  rw [Cslib.Crypto.KeyExchange.disagreement, hexec, PMF.toOuterMeasure_bind_apply]
  let bound := ((2 : ENNReal)⁻¹) ^ p.hashLen n
  calc
    ∑' rA, μA rA * (μB.bind fun rB => μH.map (F rA rB)).toOuterMeasure
        {o | o.aliceKey ≠ o.bobKey} ≤ ∑' rA, μA rA * bound := by
      apply tsum_le_tsum
      intro rA
      apply mul_le_mul_right
      have hcont : (μB.bind fun rB => μH.map (F rA rB)).toOuterMeasure
          {o | o.aliceKey ≠ o.bobKey} ≤ bound := by
        rw [PMF.toOuterMeasure_bind_apply]
        calc
          ∑' rB, μB rB * (μH.map (F rA rB)).toOuterMeasure
              {o | o.aliceKey ≠ o.bobKey} ≤ ∑' rB, μB rB * bound := by
            apply tsum_le_tsum
            intro rB
            apply mul_le_mul_right
            rw [PMF.toOuterMeasure_map_apply]
            let oQ := (rikPhase1 p).run n [] [] rA rB
            have hlen := length_rikPhase1_run p n [] [] rA rB
            have hstep := rikProtocol_disagreement_le_hash_test_bound hp n hlen.1 hlen.2
            change (Cslib.BitString.uniformList (p.hashLen n * n)).toOuterMeasure
              {h | ((eqTest p).run n oQ.2.1 oQ.2.2 h []).2.1 ≠
                ((eqTest p).run n oQ.2.1 oQ.2.2 h []).2.2} ≤ bound
            exact hstep
          _ = bound := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact hcont
    _ = bound := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = ((2 : ENNReal)⁻¹) ^ p.hashLen n := rfl

/-- Eventually the keys of the weak protocol disagree with probability at most `n^{-hashExp}`. -/
theorem rikProtocol_disagreement_le_rpow {p : RikParams} (hp : p.Valid) :
    ∀ᶠ n : ℕ in Filter.atTop, (rikProtocol p).toKeyExchange.disagreement n ≤
      ENNReal.ofReal ((n : ℝ) ^ (-p.hashExp)) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  exact (rikProtocol_disagreement_le hp n).trans
    (RikParams.two_pow_neg_hashLen_le hp hn)

end Cslib.Crypto
