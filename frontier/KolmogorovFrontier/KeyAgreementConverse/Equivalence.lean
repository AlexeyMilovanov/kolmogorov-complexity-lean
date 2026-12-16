/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementConverse.HeavySet
import KolmogorovFrontier.KeyAgreementAmp.Holenstein
import KolmogorovFrontier.KeyAgreementHardness.Hardness

/-!
# Key agreement from the hardness of the interactive Kolmogorov problem; the equivalence

If the promise problem `RIKtP` restricted to `QDelta` is not in `IoPromiseBPP`, then key agreement
exists: suitable rational parameters make the replay-and-reconcile protocol a weak key-agreement
protocol (disagreement at most `n^{-α}`, guessing bound `1 - n^{-β}`, `0 < β < α`), which is then
amplified. Together with the converse direction this gives the equivalence of key agreement with
the hardness of `RIKtP` on `QDelta` for logarithmic thresholds `c1 log n`, `c2 log n` with
`c2 > c1 + 2 d + 3`.

## Main results

* `Cslib.Crypto.keyAgreementExists_of_not_mem_ioPromiseBPP`: hardness implies key agreement.
* `Cslib.Crypto.keyAgreementExists_of_not_mem_ioPromiseBPP_log`: the logarithmic-threshold form.
* `Cslib.Crypto.keyAgreementExists_iff_not_mem_ioPromiseBPP`: the full equivalence.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Theorems 1.3, 3.4
  and 4.1.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Appendix D.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov

namespace Cslib.Crypto

/-- If `0 ≤ c1`, `0 ≤ d` and `c1 + 2 d + 3 < c2`, then for any clock constants `D, C` there are
valid parameters with clock `n ^ D + C` and a rational `β = bNum / bDen` with `d < corrExp`,
`c1 + corrExp + 3 < β`, `0 < β < hashExp` and `hashExp + d < c2`. -/
theorem exists_rikParams {c1 c2 d : ℝ} (hc1 : 0 ≤ c1) (hd : 0 ≤ d)
    (hc : c1 + 2 * d + 3 < c2) (D C : ℕ) :
    ∃ (p : RikParams) (bNum bDen : ℕ), p.Valid ∧ p.timeDeg = D ∧ p.timeAdd = C ∧
      0 < bDen ∧ d < p.corrExp ∧ c1 + p.corrExp + 3 < (bNum : ℝ) / bDen ∧
      0 < (bNum : ℝ) / bDen ∧ (bNum : ℝ) / bDen < p.hashExp ∧ p.hashExp + d < c2 := by
  let δ : ℝ := (c2 - c1 - 2 * d - 3) / 3
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hcδ : c1 + 2 * d + 3 + 3 * δ = c2 := by
    dsimp [δ]
    ring
  obtain ⟨q₁, hq₁lo, hq₁hi⟩ :=
    exists_rat_btwn (show d < d + δ by linarith)
  have hq₂interval : c1 + (q₁ : ℝ) + 3 < c1 + d + δ + 3 := by
    linarith
  obtain ⟨q₂, hq₂lo, hq₂hi⟩ := exists_rat_btwn hq₂interval
  have hq₂lt : (q₂ : ℝ) < c2 - d := by
    linarith [hq₁hi, hq₂hi, hcδ, hδ]
  obtain ⟨q₃, hq₃lo, hq₃hi⟩ := exists_rat_btwn hq₂lt
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by linarith
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := by linarith
  have hq₃pos : (0 : ℝ) < (q₃ : ℝ) := lt_trans hq₂pos hq₃lo
  have hq₁posQ : (0 : ℚ) < q₁ := by exact_mod_cast hq₁pos
  have hq₂posQ : (0 : ℚ) < q₂ := by exact_mod_cast hq₂pos
  have hq₃posQ : (0 : ℚ) < q₃ := by exact_mod_cast hq₃pos
  have hq₁ratio : ((q₁.num.toNat : ℕ) : ℝ) / (q₁.den : ℝ) = (q₁ : ℝ) := by
    have hnum : ((q₁.num.toNat : ℕ) : ℤ) = q₁.num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq₁posQ.le)
    rw [show ((q₁.num.toNat : ℕ) : ℝ) = ((q₁.num : ℤ) : ℝ) by exact_mod_cast hnum,
      Rat.cast_def]
  have hq₂ratio : ((q₂.num.toNat : ℕ) : ℝ) / (q₂.den : ℝ) = (q₂ : ℝ) := by
    have hnum : ((q₂.num.toNat : ℕ) : ℤ) = q₂.num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq₂posQ.le)
    rw [show ((q₂.num.toNat : ℕ) : ℝ) = ((q₂.num : ℤ) : ℝ) by exact_mod_cast hnum,
      Rat.cast_def]
  have hq₃ratio : ((q₃.num.toNat : ℕ) : ℝ) / (q₃.den : ℝ) = (q₃ : ℝ) := by
    have hnum : ((q₃.num.toNat : ℕ) : ℤ) = q₃.num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq₃posQ.le)
    rw [show ((q₃.num.toNat : ℕ) : ℝ) = ((q₃.num : ℤ) : ℝ) by exact_mod_cast hnum,
      Rat.cast_def]
  have hq₃num : 0 < q₃.num := Rat.num_pos.mpr hq₃posQ
  have hq₃numNat : 0 < q₃.num.toNat := by
    have hq₃numNatZ : (0 : ℤ) < (q₃.num.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hq₃num.le]
      exact hq₃num
    exact_mod_cast hq₃numNatZ
  let p : RikParams :=
    ⟨D, C, q₃.num.toNat, q₃.den, q₁.num.toNat, q₁.den⟩
  refine ⟨p, q₂.num.toNat, q₂.den, ?_, rfl, rfl, q₂.den_pos, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < q₃.num.toNat ∧ 0 < q₃.den ∧ 0 < q₁.den
    exact ⟨hq₃numNat, q₃.den_pos, q₁.den_pos⟩
  · change d < ((q₁.num.toNat : ℕ) : ℝ) / (q₁.den : ℝ)
    rw [hq₁ratio]
    exact hq₁lo
  · change c1 + ((q₁.num.toNat : ℕ) : ℝ) / (q₁.den : ℝ) + 3 <
      ((q₂.num.toNat : ℕ) : ℝ) / (q₂.den : ℝ)
    rw [hq₁ratio, hq₂ratio]
    exact hq₂lo
  · rw [hq₂ratio]
    exact hq₂pos
  · change ((q₂.num.toNat : ℕ) : ℝ) / (q₂.den : ℝ) <
      ((q₃.num.toNat : ℕ) : ℝ) / (q₃.den : ℝ)
    rw [hq₂ratio, hq₃ratio]
    exact hq₃lo
  · change ((q₃.num.toNat : ℕ) : ℝ) / (q₃.den : ℝ) + d < c2
    rw [hq₃ratio]
    linarith

/-- Hardness of `RIKtP` restricted to `QDelta` implies key agreement, for a polynomially bounded
time bound `t`, thresholds `σY ≤ c1 log n`, `c2 log n ≤ σN = O(log n)` and `Δ ≤ d log n` with
`c1 + 2 d + 3 < c2`. -/
theorem keyAgreementExists_of_not_mem_ioPromiseBPP {t σY σN Δ : ℕ → ℕ}
    (ht : Cslib.PolynomiallyBounded t) {c1 c2 d : ℝ} (hc1 : 0 ≤ c1) (hd : 0 ≤ d)
    (hc : c1 + 2 * d + 3 < c2)
    (hY : ∀ᶠ n : ℕ in Filter.atTop, (σY n : ℝ) ≤ c1 * Real.logb 2 n)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, c2 * Real.logb 2 n ≤ σN n)
    (hNup : ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, σN n ≤ C * Nat.log 2 n)
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n)
    (hhard : (Cslib.Kolmogorov.RIKtP t σY σN).restrict (Cslib.Kolmogorov.QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple) :
    Cslib.Crypto.KeyAgreementExists := by
  obtain ⟨D, C, hDC⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded ht
  obtain ⟨p, bNum, bDen, hp, hD, hC, hbDen, hdc, hβ', hβ0, hβα, hc2⟩ :=
    exists_rikParams hc1 hd hc D C
  have hT : ∀ n, t n ≤ p.T n := fun n => by
    simp only [RikParams.T, hD, hC]; exact hDC n
  exact AltProtocol.keyAgreementExists_of_weak (rikProtocol_isPoly p) (rikProtocol_keyLength p)
    Turing.MultiTapeTM.ComputableInPolyTime.id' hβ0 hβα (rikProtocol_disagreement_le_rpow hp)
    (rikProtocol_guessBound hp hT hbDen hβ' hY hΔ hdc hN hc2 hNup hhard)

/-- Hardness of `RIKtP` with logarithmic thresholds `⌊c1 log₂ n⌋`, `⌊c2 log₂ n⌋`, restricted to
`QDelta`, implies key agreement when `c1 + 2 d + 3 < c2`. -/
theorem keyAgreementExists_of_not_mem_ioPromiseBPP_log {c1 c2 d : ℝ} (hc1 : 0 ≤ c1)
    (hd : 0 ≤ d) (hc : c1 + 2 * d + 3 < c2) {t Δ : ℕ → ℕ} (ht : Cslib.PolynomiallyBounded t)
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n)
    (hhard : (Cslib.Kolmogorov.RIKtP t (Cslib.Kolmogorov.logThreshold c1)
        (Cslib.Kolmogorov.logThreshold c2)).restrict (Cslib.Kolmogorov.QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple) :
    Cslib.Crypto.KeyAgreementExists := by
  have hc' : c1 + 2 * d + 3 < (c2 + c1 + 2 * d + 3) / 2 := by linarith
  have hc'' : (c2 + c1 + 2 * d + 3) / 2 < c2 := by linarith
  exact keyAgreementExists_of_not_mem_ioPromiseBPP ht hc1 hd hc'
    (Filter.Eventually.of_forall fun n => logThreshold_le_real c1 hc1 n)
    (eventually_real_le_logThreshold hc'') (exists_logThreshold_le_mul_natLog c2) hΔ hhard

/-- Key agreement exists if and only if `RIKtP` with thresholds `⌊c1 log₂ n⌋`, `⌊c2 log₂ n⌋`,
restricted to `QDelta`, is not in `IoPromiseBPP`, for `2 < c1`, `0 ≤ d`, `c1 + 2 d + 3 < c2`, a
polynomially bounded time bound `t ≥ n^{1+ε}` and `Δ ≤ d log₂ n`. -/
theorem keyAgreementExists_iff_not_mem_ioPromiseBPP
    {c1 c2 d ε : ℝ} (hc1 : 2 < c1) (hd : 0 ≤ d) (hc : c1 + 2 * d + 3 < c2) (hε : 0 < ε)
    {t Δ : ℕ → ℕ} (htp : Cslib.PolynomiallyBounded t)
    (ht : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ t n)
    (hΔ : ∀ᶠ n : ℕ in Filter.atTop, (Δ n : ℝ) ≤ d * Real.logb 2 n) :
    Cslib.Crypto.KeyAgreementExists ↔
      (Cslib.Kolmogorov.RIKtP t (Cslib.Kolmogorov.logThreshold c1)
        (Cslib.Kolmogorov.logThreshold c2)).restrict (Cslib.Kolmogorov.QDelta t Δ) ∉
        Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  constructor
  · intro hKA
    exact Cslib.Kolmogorov.RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_log hKA hc1
      (by linarith) hε ht
  · exact keyAgreementExists_of_not_mem_ioPromiseBPP_log (le_of_lt (lt_trans two_pos hc1)) hd hc
      htp hΔ

end Cslib.Crypto
