/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import KolmogorovFrontier.NWDecoder.WeakDesign
-- Needs the definition bodies of `NWParams.seedLen` and `NWParams.bitsPot`.
import all KolmogorovFrontier.NWDecoder.WeakDesign
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Parameters of the Nisan–Wigderson generator for Hirahara's reductions

With `lg n = ⌊log₂ n⌋ + 1` and the block length `blk n = 10 lg n + 54`, three parameter tuples of
the Nisan–Wigderson generator are fixed, together with all the arithmetic they need:

* `sqrtParams`: the parameters of the additive gap `s + C (lg n (√s + 1) + lg² n)`; generator
  outputs fall below the randomness threshold `m − c √m log m`, and the description of a string
  that avoids the generator fits the gap;
* `mulParams`: the parameters of the multiplicative gap `s · 2^{⌊log n⌋/k + 1}`, with the potential
  bound `bitsPot ≤ s · 2^{⌊log n⌋/k}`;
* `prgParams`: the parameters used to derandomize the one-sided verifier, with
  `bitsPot ≤ 4 M²`.

## Main definitions

* `Cslib.Kolmogorov.Hirahara18.lg`, `Cslib.Kolmogorov.Hirahara18.blk`,
  `Cslib.Kolmogorov.Hirahara18.sqrtGap`.
* `Cslib.Kolmogorov.Hirahara18.sqrtParams`, `Cslib.Kolmogorov.Hirahara18.marginConst`,
  `Cslib.Kolmogorov.Hirahara18.mulParams`, `Cslib.Kolmogorov.Hirahara18.prgParams`.

## Main results

* `Cslib.Kolmogorov.Hirahara18.valid_of_le`: a validity criterion.
* `Cslib.Kolmogorov.Hirahara18.sqrtParams_avoid`, `Cslib.Kolmogorov.Hirahara18.sqrtParams_length`.
* `Cslib.Kolmogorov.Hirahara18.bitsPot_mulParams_le`, `Cslib.Kolmogorov.Hirahara18.prgParams_valid`,
  `Cslib.Kolmogorov.Hirahara18.bitsPot_prgParams_le`,
  `Cslib.Kolmogorov.Hirahara18.exists_prg_threshold`.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Corollary 4.12, Lemma 4.20 and Theorem 4.24.
-/

@[expose] public section

namespace Cslib.Kolmogorov.Hirahara18

open Cslib.Kolmogorov.NW

/-! ### The additive gap -/

/-- `lg n = ⌊log₂ n⌋ + 1`, the bit length of `n` for `n ≥ 1`. -/
def lg (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- The block length `10 lg n + 54`. -/
def blk (n : ℕ) : ℕ := 10 * lg n + 54

/-- The additive gap `s + C (lg n (⌊√s⌋ + 1) + lg² n)`. -/
def sqrtGap (C n s : ℕ) : ℕ :=
  s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) + (Nat.log 2 n + 1) ^ 2)

/-- The gap is at least `s`. -/
theorem le_sqrtGap (C : ℕ) : ∀ n s, s ≤ sqrtGap C n s := fun _ _ => Nat.le_add_right _ _

/-- The parameters for the additive gap: message length `n`, `q = ⌊√s⌋ + blk n`, block length
`blk n`, output length `m = s + (q + 1) blk n + KA lg n (⌊√s⌋ + 1 + lg n)`, `epsInv = 6`. -/
def sqrtParams (KA n s : ℕ) : NWParams :=
  ⟨n, Nat.sqrt s + blk n, blk n,
    s + (Nat.sqrt s + blk n + 1) * blk n + KA * lg n * (Nat.sqrt s + 1 + lg n), 6⟩

/-- Parameters with message length `n ≥ 1`, block length `blk n`, `1 ≤ m ≤ 8 n` and
`1 ≤ epsInv ≤ 6` are valid. -/
theorem valid_of_le {P : NWParams} {n : ℕ} (_hn : 1 ≤ n) (hmsg : P.msgLen = n)
    (hbl : P.blockLen = blk n) (hm1 : 1 ≤ P.m) (hm : P.m ≤ 8 * n)
    (he1 : 1 ≤ P.epsInv) (he : P.epsInv ≤ 6) : P.Valid := by
  have hlog : n < 2 ^ lg n := by
    unfold lg
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hblock : 2 ≤ P.blockLen := by
    rw [hbl, blk]
    dsimp [lg]
    omega
  have hs : P.blockLen / 2 = 5 * lg n + 27 := by
    rw [hbl, blk]
    omega
  have hspos : 0 < P.blockLen / 2 := by
    rw [hs]
    omega
  have hsone : 1 ≤ P.blockLen / 2 := by omega
  have hcoeff : (P.msgLen + P.blockLen / 2 - 1) / (P.blockLen / 2) ≤ n := by
    rw [hmsg, Nat.div_le_iff_le_mul_add_pred hspos]
    have hmul : n ≤ (P.blockLen / 2) * n := by
      calc
        n = 1 * n := by omega
        _ ≤ (P.blockLen / 2) * n := Nat.mul_le_mul_right n hsone
    omega
  have hcoeff1 :
      (n + (5 * lg n + 27) - 1) / (5 * lg n + 27) + 1 ≤ 2 ^ lg n := by
    have h := Nat.add_le_add_right hcoeff 1
    rw [hmsg, hs] at h
    omega
  have hmexp : P.m < 2 ^ (lg n + 3) := by
    calc
      P.m ≤ 8 * n := hm
      _ < 8 * 2 ^ lg n := Nat.mul_lt_mul_of_pos_left hlog (by norm_num)
      _ = 2 ^ (lg n + 3) := by
        rw [show lg n + 3 = 3 + lg n by omega, pow_add]
        norm_num
  have hmpow : P.m ^ 4 ≤ 2 ^ (4 * (lg n + 3)) := by
    calc
      P.m ^ 4 ≤ (2 ^ (lg n + 3)) ^ 4 := Nat.pow_le_pow_left hmexp.le 4
      _ = 2 ^ ((lg n + 3) * 4) := by rw [pow_mul]
      _ = 2 ^ (4 * (lg n + 3)) := by congr 1; omega
  have hepow : P.epsInv ^ 4 ≤ 1296 := by
    calc
      P.epsInv ^ 4 ≤ 6 ^ 4 := Nat.pow_le_pow_left he 4
      _ = 1296 := by norm_num
  have hprod :
      16 * P.m ^ 4 * P.epsInv ^ 4 *
          ((n + (5 * lg n + 27) - 1) / (5 * lg n + 27) + 1) ≤
        16 * 2 ^ (4 * (lg n + 3)) * 1296 * 2 ^ lg n := by
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · apply Nat.mul_le_mul
        · exact le_rfl
        · exact hmpow
      · exact hepow
    · exact hcoeff1
  change 0 < P.m ∧ 2 ≤ P.blockLen ∧ 0 < P.epsInv ∧
      let s := P.blockLen / 2
      let k := (P.msgLen + s - 1) / s
      16 * P.m ^ 4 * P.epsInv ^ 4 * (k + 1) ≤ 2 ^ s
  refine ⟨by omega, hblock, by omega, ?_⟩
  dsimp only
  rw [hmsg, hs]
  calc
    16 * P.m ^ 4 * P.epsInv ^ 4 *
        ((n + (5 * lg n + 27) - 1) / (5 * lg n + 27) + 1) ≤
      16 * 2 ^ (4 * (lg n + 3)) * 1296 * 2 ^ lg n := hprod
    _ = 20736 * 2 ^ (5 * lg n + 12) := by
      calc
        _ = 20736 * (2 ^ (4 * (lg n + 3)) * 2 ^ lg n) := by ring
        _ = 20736 * 2 ^ (4 * (lg n + 3) + lg n) := by rw [← pow_add]
        _ = 20736 * 2 ^ (5 * lg n + 12) := by
          rw [show 4 * (lg n + 3) + lg n = 5 * lg n + 12 by omega]
    _ ≤ 2 ^ 15 * 2 ^ (5 * lg n + 12) := by
      exact Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (5 * lg n + 27) := by
      calc
        2 ^ 15 * 2 ^ (5 * lg n + 12) = 2 ^ (15 + (5 * lg n + 12)) := by
          rw [← pow_add]
        _ = 2 ^ (5 * lg n + 27) := by congr 1; omega

/-- `2^{blk n} ≤ 2^{54} (2n + 2)^{10}`. -/
theorem two_pow_blk_le (n : ℕ) : 2 ^ blk n ≤ 2 ^ 54 * (2 * n + 2) ^ 10 := by
  have hlog : 2 ^ lg n ≤ 2 * n + 2 := by
    unfold lg
    rw [pow_succ]
    by_cases hn : n = 0
    · simp [hn]
    · have h := Nat.pow_log_le_self 2 hn
      omega
  calc
    2 ^ blk n = 2 ^ (10 * lg n + 54) := by rfl
    _ = 2 ^ (10 * lg n) * 2 ^ 54 := by rw [pow_add]
    _ = 2 ^ 54 * (2 ^ lg n) ^ 10 := by
      rw [show 10 * lg n = lg n * 10 by omega, ← pow_mul]
      ring
    _ ≤ 2 ^ 54 * (2 * n + 2) ^ 10 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 10)

/-- For `n ≥ 2^{20}`, `lg n ≤ ⌊√⌊√n⌋⌋`. -/
theorem lg_le_sqrt_sqrt {n : ℕ} (hn : 2 ^ 20 ≤ n) : lg n ≤ Nat.sqrt (Nat.sqrt n) := by
  let ell := Nat.log 2 n
  let a := ell / 4
  have hell20 : 20 ≤ ell := by
    have h := Nat.log_mono_right (b := 2) hn
    have hlogpow : Nat.log 2 (2 ^ 20) = 20 := Nat.log_pow (by decide : 1 < 2) 20
    rw [hlogpow] at h
    exact h
  have hpow : 2 ^ ell ≤ n := by
    dsimp [ell]
    exact Nat.pow_log_le_self 2 (by omega)
  have ha5 : 5 ≤ a := by
    dsimp [a]
    omega
  have hexp : ∀ k, 5 ≤ k → 4 * k + 4 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hfour : 4 ≤ 2 ^ k := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          4 * (k + 1) + 4 = 4 * k + 4 + 4 := by omega
          _ ≤ 2 ^ k + 4 := Nat.add_le_add_right ih 4
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hfour _
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hlinear : ell + 1 ≤ 2 ^ a := by
    have hdiv : 4 * a ≤ ell := by
      dsimp [a]
      simpa [Nat.mul_comm] using Nat.div_mul_le_self ell 4
    have hmod : ell % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hdecomp : ell % 4 + 4 * a = ell := by
      dsimp [a]
      exact Nat.mod_add_div ell 4
    have hu : ell < 4 * (a + 1) := by omega
    have hlarge := hexp a ha5
    omega
  have hpow4 : 2 ^ (4 * a) ≤ n := by
    calc
      2 ^ (4 * a) ≤ 2 ^ ell := Nat.pow_le_pow_right (by decide) (by
        dsimp [a]
        simpa [Nat.mul_comm] using Nat.div_mul_le_self ell 4)
      _ ≤ n := hpow
  have hroot : 2 ^ (2 * a) ≤ Nat.sqrt n := by
    apply Nat.le_sqrt'.2
    calc
      (2 ^ (2 * a)) ^ 2 = 2 ^ ((2 * a) * 2) := by rw [← pow_mul]
      _ = 2 ^ (4 * a) := by congr 1; omega
      _ ≤ n := hpow4
  have hrootroot : 2 ^ a ≤ Nat.sqrt (Nat.sqrt n) := by
    apply Nat.le_sqrt'.2
    calc
      (2 ^ a) ^ 2 = 2 ^ (a * 2) := by rw [← pow_mul]
      _ = 2 ^ (2 * a) := by congr 1; omega
      _ ≤ Nat.sqrt n := hroot
  calc
    lg n = ell + 1 := by rfl
    _ ≤ 2 ^ a := hlinear
    _ ≤ Nat.sqrt (Nat.sqrt n) := hrootroot

private lemma sqrtParams_m_le_formula (KA n s : ℕ) :
    (sqrtParams KA n s).m ≤
      s + (4096 + KA) * lg n * (Nat.sqrt s + 1 + lg n) := by
  have hL : 1 ≤ lg n := by
    unfold lg
    omega
  have hb : blk n ≤ 64 * lg n := by
    unfold blk
    omega
  have hfactor : Nat.sqrt s + blk n + 1 ≤ 64 * (Nat.sqrt s + 1 + lg n) := by
    omega
  have hprod :
      (Nat.sqrt s + blk n + 1) * blk n ≤
        4096 * lg n * (Nat.sqrt s + 1 + lg n) := by
    calc
      (Nat.sqrt s + blk n + 1) * blk n ≤
          (64 * (Nat.sqrt s + 1 + lg n)) * (64 * lg n) :=
        Nat.mul_le_mul hfactor hb
      _ = 4096 * lg n * (Nat.sqrt s + 1 + lg n) := by ring
  change s + (Nat.sqrt s + blk n + 1) * blk n +
      KA * lg n * (Nat.sqrt s + 1 + lg n) ≤ _
  calc
    s + (Nat.sqrt s + blk n + 1) * blk n +
        KA * lg n * (Nat.sqrt s + 1 + lg n) ≤
      s + 4096 * lg n * (Nat.sqrt s + 1 + lg n) +
        KA * lg n * (Nat.sqrt s + 1 + lg n) := by
          exact Nat.add_le_add_right (Nat.add_le_add_left hprod s) _
    _ = s + (4096 + KA) * lg n * (Nat.sqrt s + 1 + lg n) := by ring

private lemma lg_mul_sqrt_s_le_of_large_n_and_s_le (n s : ℕ)
    (hn20 : 2 ^ 20 ≤ n) (hs : s ≤ 2 * n) :
    lg n * (Nat.sqrt s + 1 + lg n) ≤ 9 * Nat.sqrt (Nat.sqrt n) ^ 3 := by
  let r := Nat.sqrt (Nat.sqrt n)
  have h1024 : 1024 ≤ Nat.sqrt n := by
    apply (Nat.le_sqrt').2
    nlinarith [hn20]
  have hr32 : 32 ≤ r := by
    apply (Nat.le_sqrt').2
    nlinarith [h1024]
  have hL : lg n ≤ r := by
    simpa [r] using lg_le_sqrt_sqrt hn20
  have hsmallroot : Nat.sqrt n < (r + 1) ^ 2 := by
    simpa [r] using Nat.lt_succ_sqrt' (Nat.sqrt n)
  have hnroot : n < (r + 1) ^ 4 := by
    calc
      n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
      _ ≤ ((r + 1) ^ 2) ^ 2 :=
        Nat.pow_le_pow_left (by omega : Nat.sqrt n + 1 ≤ (r + 1) ^ 2) 2
      _ = (r + 1) ^ 4 := by ring
  have hsroot : Nat.sqrt s ≤ 8 * r ^ 2 := by
    have h2root : Nat.sqrt (2 * n) < 2 * (r + 1) ^ 2 := by
      apply (Nat.sqrt_lt').2
      calc
        2 * n < 2 * (r + 1) ^ 4 :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 hnroot
        _ ≤ 4 * (r + 1) ^ 4 := by omega
        _ = (2 * (r + 1) ^ 2) ^ 2 := by ring
    have hrootmono : Nat.sqrt s ≤ Nat.sqrt (2 * n) := Nat.sqrt_le_sqrt hs
    have hrplus : r + 1 ≤ 2 * r := by omega
    have hpow : (r + 1) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left hrplus 2
    have hbound : 2 * (r + 1) ^ 2 ≤ 8 * r ^ 2 := by nlinarith [hpow]
    omega
  have hquad : 1 + r ≤ r ^ 2 := by nlinarith [hr32]
  have hsum : Nat.sqrt s + 1 + lg n ≤ 8 * r ^ 2 + 1 + r := by omega
  have hprod :
      lg n * (Nat.sqrt s + 1 + lg n) ≤ r * (8 * r ^ 2 + 1 + r) :=
    Nat.mul_le_mul hL hsum
  calc
    lg n * (Nat.sqrt s + 1 + lg n) ≤ r * (8 * r ^ 2 + 1 + r) := hprod
    _ = 8 * r ^ 3 + r * (1 + r) := by ring
    _ ≤ 8 * r ^ 3 + r * r ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left r hquad) _
    _ = 9 * r ^ 3 := by ring

private lemma c_add_mul_sqrt_s_le_of_a_bound (D c₀ a n : ℕ)
    (ha : 9 * D + c₀ + 1 ≤ a) (hn : a ^ 4 ≤ n) :
    c₀ + D * (9 * Nat.sqrt (Nat.sqrt n) ^ 3) ≤ n := by
  let r := Nat.sqrt (Nat.sqrt n)
  have ha2 : a ^ 2 ≤ Nat.sqrt n := by
    apply (Nat.le_sqrt').2
    calc
      (a ^ 2) ^ 2 = a ^ 4 := by ring
      _ ≤ n := hn
  have har : a ≤ r := by
    simpa [r] using (Nat.le_sqrt').2 ha2
  have hroot1 : r ^ 2 ≤ Nat.sqrt n := by
    simpa [r] using Nat.sqrt_le' (Nat.sqrt n)
  have hroot2 : r ^ 4 ≤ (Nat.sqrt n) ^ 2 := by
    have h := Nat.pow_le_pow_left hroot1 2
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt n) ^ 2 := h
  have hr4 : r ^ 4 ≤ n := hroot2.trans (Nat.sqrt_le' n)
  have hr3pos : 1 ≤ r ^ 3 := by
    have ha1 : 1 ≤ a := by omega
    have : 1 ≤ r := ha1.trans har
    nlinarith
  have hc : 9 * D + c₀ ≤ a := by omega
  have hcscale : c₀ ≤ c₀ * r ^ 3 := by
    calc
      c₀ = c₀ * 1 := by ring
      _ ≤ c₀ * r ^ 3 := Nat.mul_le_mul_left c₀ hr3pos
  calc
    c₀ + D * (9 * r ^ 3) = 9 * D * r ^ 3 + c₀ := by ring
    _ ≤ 9 * D * r ^ 3 + c₀ * r ^ 3 := Nat.add_le_add_left hcscale _
    _ = (9 * D + c₀) * r ^ 3 := by ring
    _ ≤ a * r ^ 3 := Nat.mul_le_mul_right _ hc
    _ ≤ r * r ^ 3 := Nat.mul_le_mul_right _ har
    _ = r ^ 4 := by ring
    _ ≤ n := hr4

/-- For all large `n` and `s ≤ n + c₀`, the output length of `sqrtParams KA n s` is at most
`2 n`. -/
theorem exists_sqrtParams_m_le (KA c₀ : ℕ) :
    ∃ n₁ : ℕ, ∀ n s, n₁ ≤ n → s ≤ n + c₀ → (sqrtParams KA n s).m ≤ 2 * n := by
  refine ⟨max (2 ^ 20) ((9 * (4096 + KA) + c₀ + 1) ^ 4), ?_⟩
  intro n s hn hs
  have hn20 : 2 ^ 20 ≤ n := (le_max_left _ _).trans hn
  have hna : (9 * (4096 + KA) + c₀ + 1) ^ 4 ≤ n := (le_max_right _ _).trans hn
  have hca : c₀ ≤ 9 * (4096 + KA) + c₀ + 1 := by omega
  have ha1 : 1 ≤ 9 * (4096 + KA) + c₀ + 1 := by omega
  have hpow : 9 * (4096 + KA) + c₀ + 1 ≤
      (9 * (4096 + KA) + c₀ + 1) ^ 4 := le_self_pow ha1 (by norm_num)
  have hcn : c₀ ≤ n := hca.trans (hpow.trans hna)
  have hs2 : s ≤ 2 * n := by omega
  have hgrowth := lg_mul_sqrt_s_le_of_large_n_and_s_le n s hn20 hs2
  have hdom := c_add_mul_sqrt_s_le_of_a_bound (4096 + KA) c₀
    (9 * (4096 + KA) + c₀ + 1) n (by omega) hna
  have hcost : c₀ + (4096 + KA) * (lg n * (Nat.sqrt s + 1 + lg n)) ≤ n := by
    calc
      c₀ + (4096 + KA) * (lg n * (Nat.sqrt s + 1 + lg n)) ≤
          c₀ + (4096 + KA) * (9 * Nat.sqrt (Nat.sqrt n) ^ 3) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hgrowth) _
      _ ≤ n := hdom
  have hformula := sqrtParams_m_le_formula KA n s
  calc
    (sqrtParams KA n s).m ≤
        s + (4096 + KA) * lg n * (Nat.sqrt s + 1 + lg n) := hformula
    _ = s + (4096 + KA) * (lg n * (Nat.sqrt s + 1 + lg n)) := by ring
    _ ≤ n + c₀ + (4096 + KA) * (lg n * (Nat.sqrt s + 1 + lg n)) :=
      Nat.add_le_add_right hs _
    _ ≤ 2 * n := by omega

/-- The margin constant `64 (c + 1)² + 4097 + 2 e + 2`. -/
def marginConst (c e : ℕ) : ℕ := 64 * (c + 1) ^ 2 + 4097 + 2 * e + 2

/-- With the margin constant `marginConst c e` and `m ≤ 2 n`, the seed length plus `s` plus
`e lg n` is below `m − c ⌊√m⌋ ⌊log₂ m⌋`. -/
theorem sqrtParams_avoid (c e : ℕ) {n s : ℕ} (_hn : 1 ≤ n)
    (hm : (sqrtParams (marginConst c e) n s).m ≤ 2 * n) :
    s + (sqrtParams (marginConst c e) n s).seedLen + e * lg n <
    (sqrtParams (marginConst c e) n s).m -
      c * (Nat.sqrt (sqrtParams (marginConst c e) n s).m *
        Nat.log 2 (sqrtParams (marginConst c e) n s).m) := by
  let K := marginConst c e
  let L := lg n
  let u := Nat.sqrt s + 1 + L
  let m := (sqrtParams K n s).m
  let d := (sqrtParams K n s).seedLen
  let A := K * L * u
  let κ := Nat.sqrt (4097 + K)
  let p := c * (Nat.sqrt m * Nat.log 2 m)
  change s + d + e * L < m - p
  have hL : 1 ≤ L := by
    dsimp [L, lg]
    omega
  have hu : 1 ≤ u := by
    dsimp [u]
    omega
  have hK4097 : 4097 ≤ K := by
    dsimp [K, marginConst]
    omega
  have hKsquare : 64 * (c + 1) ^ 2 ≤ K := by
    dsimp [K, marginConst]
    omega
  have hKe : 2 * (e + 1) ≤ K := by
    dsimp [K, marginConst]
    omega
  have hsltu : s < u ^ 2 := by
    dsimp [u]
    have hroot : s < (Nat.sqrt s + 1) ^ 2 := Nat.lt_succ_sqrt' s
    have hle : Nat.sqrt s + 1 ≤ Nat.sqrt s + 1 + L := by omega
    exact hroot.trans_le (Nat.pow_le_pow_left hle 2)
  have hLu : L ≤ u := by
    dsimp [u]
    omega
  have hmformula : m = s + d + A := by
    simp [m, d, A, K, L, u, sqrtParams, NWParams.seedLen]
  have hmBound : m ≤ (4097 + K) * u ^ 2 := by
    have hparam := sqrtParams_m_le_formula K n s
    have hparam' : m ≤ s + (4096 + K) * L * u := by
      simpa [m, u] using hparam
    calc
      m ≤ s + (4096 + K) * L * u := hparam'
      _ ≤ u ^ 2 + (4096 + K) * u ^ 2 := by
        apply Nat.add_le_add hsltu.le
        calc
          (4096 + K) * L * u = (4096 + K) * (L * u) := by ring
          _ ≤ (4096 + K) * (u * u) :=
            Nat.mul_le_mul_left (4096 + K) (Nat.mul_le_mul_right u hLu)
          _ = (4096 + K) * u ^ 2 := by rw [pow_two]
      _ = (4097 + K) * u ^ 2 := by ring
  have hκsq : κ ^ 2 ≤ 4097 + K := by
    simpa [κ] using Nat.sqrt_le' (4097 + K)
  have hκlt : 4097 + K < (κ + 1) ^ 2 := by
    simpa [κ] using Nat.lt_succ_sqrt' (4097 + K)
  have hmSq : m < ((κ + 1) * u) ^ 2 := by
    calc
      m ≤ (4097 + K) * u ^ 2 := hmBound
      _ < (κ + 1) ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hκlt (by positivity)
      _ = ((κ + 1) * u) ^ 2 := by ring
  have hsqrt : Nat.sqrt m ≤ (κ + 1) * u := by
    have h := (Nat.sqrt_lt').2 hmSq
    omega
  have hnPow : n < 2 ^ L := by
    dsimp [L, lg]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have h2nPow : 2 * n < 2 ^ (L + 1) := by
    calc
      2 * n < 2 * 2 ^ L :=
        (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 hnPow
      _ = 2 ^ (L + 1) := by rw [pow_succ]; ring
  have hb : 0 < blk n := by
    unfold blk
    omega
  have hdpos : 0 < d := by
    dsimp [d, sqrtParams, NWParams.seedLen]
    exact Nat.mul_pos (by omega) hb
  have hmpos : 0 < m := by
    rw [hmformula]
    omega
  have hloglt : Nat.log 2 m < L + 1 :=
    Nat.log_lt_of_lt_pow (by omega) (hm.trans_lt h2nPow)
  have hlog : Nat.log 2 m ≤ L := by omega
  have hKtwice : 4097 + K ≤ 2 * K := by omega
  have hκbound : κ ^ 2 ≤ 2 * K := hκsq.trans hKtwice
  have hcSquare : 64 * c ^ 2 ≤ K := by
    calc
      64 * c ^ 2 ≤ 64 * (c + 1) ^ 2 :=
        Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ K := hKsquare
  have hckSq : (8 * c * κ) ^ 2 ≤ (2 * K) ^ 2 := by
    calc
      (8 * c * κ) ^ 2 = (64 * c ^ 2) * κ ^ 2 := by ring
      _ ≤ K * (2 * K) := Nat.mul_le_mul hcSquare hκbound
      _ ≤ (2 * K) * (2 * K) := Nat.mul_le_mul_right (2 * K) (by omega)
      _ = (2 * K) ^ 2 := by ring
  have hck : 8 * c * κ ≤ 2 * K :=
    (Nat.pow_le_pow_iff_left (a := 8 * c * κ) (b := 2 * K) (n := 2)
      (by norm_num)).1 hckSq
  have h8c : 8 * c ≤ K := by
    have haux : 8 * c ≤ 64 * (c + 1) ^ 2 := by nlinarith
    exact haux.trans hKsquare
  have h8eConst : 8 * (e + 1) ≤ 4 * K := by
    calc
      8 * (e + 1) = 4 * (2 * (e + 1)) := by ring
      _ ≤ 4 * K := Nat.mul_le_mul_left 4 hKe
  have hconst : 8 * c * (κ + 1) ≤ 3 * K := by
    calc
      8 * c * (κ + 1) = 8 * c * κ + 8 * c := by ring
      _ ≤ 2 * K + K := Nat.add_le_add hck h8c
      _ = 3 * K := by ring
  have hp : p ≤ c * ((κ + 1) * u * L) := by
    dsimp [p]
    exact Nat.mul_le_mul_left c (Nat.mul_le_mul hsqrt hlog)
  have hp8 : 8 * p ≤ 3 * A := by
    calc
      8 * p ≤ 8 * (c * ((κ + 1) * u * L)) := Nat.mul_le_mul_left 8 hp
      _ = (8 * c * (κ + 1)) * (u * L) := by ring
      _ ≤ (3 * K) * (u * L) := Nat.mul_le_mul_right (u * L) hconst
      _ = 3 * A := by simp [A]; ring
  have huL : 1 ≤ u * L := by
    calc
      1 = 1 * 1 := by omega
      _ ≤ 1 * L := Nat.mul_le_mul_left 1 hL
      _ ≤ u * L := Nat.mul_le_mul_right L hu
  have heLle : e * L ≤ e * u * L := by
    calc
      e * L = e * 1 * L := by ring
      _ ≤ e * u * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left e hu)
  have heplus : e * L + 1 ≤ (e + 1) * u * L := by
    calc
      e * L + 1 ≤ e * u * L + u * L := Nat.add_le_add heLle huL
      _ = (e + 1) * u * L := by ring
  have h8e : 8 * (e * L) + 8 ≤ 4 * A := by
    calc
      8 * (e * L) + 8 = 8 * (e * L + 1) := by ring
      _ ≤ 8 * ((e + 1) * u * L) := Nat.mul_le_mul_left 8 heplus
      _ = (8 * (e + 1)) * (u * L) := by ring
      _ ≤ (4 * K) * (u * L) := Nat.mul_le_mul_right (u * L) h8eConst
      _ = 4 * A := by simp [A]; ring
  have hsum : 8 * (p + e * L) + 8 ≤ 7 * A := by
    calc
      8 * (p + e * L) + 8 = 8 * p + (8 * (e * L) + 8) := by ring
      _ ≤ 3 * A + 4 * A := Nat.add_le_add hp8 h8e
      _ = 7 * A := by ring
  have hpenalty : p + e * L < A := by omega
  rw [Nat.lt_sub_iff_add_lt]
  rw [hmformula]
  omega

/-- The potential of `sqrtParams K n s` plus `e' lg n` fits the additive gap with the constant
`129 (4097 + K) + e'`. -/
theorem sqrtParams_length (K e' n s : ℕ) :
    (sqrtParams K n s).bitsPot + e' * lg n ≤ sqrtGap (129 * (4097 + K) + e') n s := by
  let r := Nat.sqrt s
  let L := lg n
  let b := blk n
  let u := r + 1 + L
  let α := 4096 + K
  let P := sqrtParams K n s
  have hL : 1 ≤ L := by
    dsimp [L, lg]
    omega
  have hL_b : L ≤ b := by
    dsimp [b, blk]
    omega
  have hb : b ≤ P.q + 1 := by
    dsimp [P, sqrtParams]
    omega
  have hbits : P.bitsPot ≤ P.m + 2 * P.m * b / (P.q + 1) := by
    have hh := NWParams.bitsPot_le_bits P hb
    change P.bitsPot ≤ P.m + 2 * P.m * blk n / (P.q + 1) at hh
    simpa [b] using hh
  have hm : P.m ≤ s + α * L * u := by
    simpa [P, α, L, u] using sqrtParams_m_le_formula K n s
  have hs : s < (r + 1) ^ 2 := by
    simpa [r] using Nat.lt_succ_sqrt' s
  have hru : r + 1 ≤ u := by
    dsimp [u]
    omega
  have hm_factor : P.m ≤ u * (r + 1 + α * L) := by
    have hsq : (r + 1) ^ 2 ≤ u * (r + 1) := by
      simpa [pow_two] using Nat.mul_le_mul_right (r + 1) hru
    calc
      P.m ≤ s + α * L * u := hm
      _ ≤ (r + 1) ^ 2 + α * L * u :=
        Nat.add_le_add_right (Nat.le_of_lt hs) _
      _ ≤ u * (r + 1) + u * (α * L) := by
        apply Nat.add_le_add hsq
        nlinarith [Nat.zero_le (α * L * u)]
      _ = u * (r + 1 + α * L) := by ring
  have hden : u ≤ P.q + 1 := by
    dsimp [u, P, sqrtParams]
    omega
  let v := r + 1 + α * L
  have hm_den : P.m ≤ (P.q + 1) * v := by
    dsimp [v]
    exact hm_factor.trans (Nat.mul_le_mul_right _ hden)
  have hover_div : 2 * P.m * b / (P.q + 1) ≤ 2 * b * v := by
    apply Nat.div_le_of_le_mul
    calc
      2 * P.m * b = (2 * b) * P.m := by ring
      _ ≤ (2 * b) * ((P.q + 1) * v) := Nat.mul_le_mul_left _ hm_den
      _ = (P.q + 1) * (2 * b * v) := by ring
  have hb2 : 2 * b ≤ 128 * L := by
    dsimp [b, blk]
    omega
  have hv : v ≤ (α + 1) * u := by
    dsimp [v]
    have hα : 1 ≤ α + 1 := by omega
    have hfirst : r + 1 ≤ (α + 1) * (r + 1) := by
      calc
        r + 1 = 1 * (r + 1) := by omega
        _ ≤ (α + 1) * (r + 1) := Nat.mul_le_mul_right _ hα
    have hsecond : α * L ≤ (α + 1) * L :=
      Nat.mul_le_mul_right L (Nat.le_succ α)
    calc
      r + 1 + α * L ≤ (α + 1) * (r + 1) + (α + 1) * L :=
        Nat.add_le_add hfirst hsecond
      _ = (α + 1) * u := by dsimp [u]; ring
  have hover : 2 * P.m * b / (P.q + 1) ≤ 128 * (α + 1) * (L * u) := by
    calc
      2 * P.m * b / (P.q + 1) ≤ 2 * b * v := hover_div
      _ ≤ 128 * L * ((α + 1) * u) := Nat.mul_le_mul hb2 hv
      _ = 128 * (α + 1) * (L * u) := by ring
  have hpot : P.bitsPot ≤ P.m + 128 * (α + 1) * (L * u) :=
    hbits.trans (Nat.add_le_add_left hover P.m)
  have he : e' * L ≤ e' * (L * u) := by
    apply Nat.mul_le_mul_left
    calc
      L = L * 1 := by omega
      _ ≤ L * u := Nat.mul_le_mul_left L (by dsimp [u]; omega)
  have hmain : P.bitsPot + e' * L ≤
      s + (α + 128 * (α + 1) + e') * (L * u) := by
    calc
      P.bitsPot + e' * L ≤ (P.m + 128 * (α + 1) * (L * u)) + e' * L :=
        Nat.add_le_add_right hpot _
      _ ≤ (s + α * (L * u)) + 128 * (α + 1) * (L * u) + e' * L := by
        have hm' : P.m ≤ s + α * (L * u) := by
          simpa [Nat.mul_assoc] using hm
        exact Nat.add_le_add_right (Nat.add_le_add hm' (le_refl _)) _
      _ ≤ (s + α * (L * u)) + 128 * (α + 1) * (L * u) + e' * (L * u) :=
        Nat.add_le_add_left he _
      _ = s + (α + 128 * (α + 1) + e') * (L * u) := by ring
  have hcoef : α + 128 * (α + 1) + e' ≤ 129 * (4097 + K) + e' := by
    dsimp [α]
    omega
  calc
    P.bitsPot + e' * L ≤ s + (α + 128 * (α + 1) + e') * (L * u) := hmain
    _ ≤ s + (129 * (4097 + K) + e') * (L * u) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (L * u) hcoef) _
    _ = sqrtGap (129 * (4097 + K) + e') n s := by
      simp [sqrtGap, L, u, r, lg]
      ring

/-! ### The multiplicative gap -/

/-- The parameters for the multiplicative gap: message length `n`, `q = 40 k − 1`, block length
`blk n`, output length `4 s`, `epsInv = 3`. -/
def mulParams (k n s : ℕ) : NWParams := ⟨n, 40 * k - 1, blk n, 4 * s, 3⟩

private theorem four_mul_pow_le_ratio_pow_le_four_rpow (Q b : ℕ) (hQ : 1 ≤ Q) :
    (((Q + 1 : ℕ) : ℝ) / (Q : ℝ)) ^ b ≤ (4 : ℝ) ^ ((b : ℝ) / (Q : ℝ)) := by
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let x : ℝ := ((Q + 1 : ℕ) : ℝ) / (Q : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxsub : x - 1 = 1 / (Q : ℝ) := by
    dsimp [x]
    push_cast
    field_simp
    ring
  have hlog : Real.log x ≤ 1 / (Q : ℝ) := by
    calc
      Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
      _ = 1 / (Q : ℝ) := hxsub
  have hpow : x ^ b = Real.exp ((b : ℝ) * Real.log x) := by
    calc
      x ^ b = (Real.exp (Real.log x)) ^ b := by rw [Real.exp_log hx]
      _ = Real.exp ((b : ℝ) * Real.log x) := by rw [← Real.exp_natCast_mul]
  have hpow_le : x ^ b ≤ Real.exp ((b : ℝ) / (Q : ℝ)) := by
    rw [hpow]
    apply Real.exp_le_exp.mpr
    calc
      (b : ℝ) * Real.log x ≤ (b : ℝ) * (1 / (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b)
      _ = (b : ℝ) / (Q : ℝ) := by ring
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).2
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hexp_le_four (y : ℝ) (hy : 0 ≤ y) : Real.exp y ≤ (4 : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply Real.exp_le_exp.mpr
    calc
      y = 1 * y := by ring
      _ ≤ Real.log 4 * y := mul_le_mul_of_nonneg_right hlog4 hy
  exact hpow_le.trans (hexp_le_four _ (by positivity))

/-- For `k ≥ 1` and `⌊log₂ n⌋ ≥ 6 k + 7`,
`4 (40 k + 1)^{blk n} ≤ 2^{⌊log₂ n⌋ / k} (40 k)^{blk n}`. -/
theorem four_mul_pow_le {k n : ℕ} (hk : 1 ≤ k) (hn : 6 * k + 7 ≤ Nat.log 2 n) :
    4 * (40 * k + 1) ^ blk n ≤ 2 ^ (Nat.log 2 n / k) * (40 * k) ^ blk n := by
  let ell := Nat.log 2 n
  let Q := 40 * k
  let b := blk n
  let a := ell / k
  have hkpos : 0 < k := by omega
  have hQpos : 0 < Q := by dsimp [Q]; omega
  have hQcast : (Q : ℝ) = 40 * (k : ℝ) := by dsimp [Q]; norm_num
  have hbcast : (b : ℝ) = 10 * (ell : ℝ) + 64 := by
    dsimp [b, blk, lg, ell]
    push_cast
    ring
  have hdivlt : ell < (a + 1) * k := by
    simpa [a, Nat.add_mul] using (Nat.lt_div_mul_add (a := ell) (b := k) hkpos)
  have hdivltR : (ell : ℝ) < ((a : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hdivlt
  have hratio : (ell : ℝ) / (k : ℝ) < (a : ℝ) + 1 :=
    (div_lt_iff₀ (by exact_mod_cast hkpos)).2 (by nlinarith)
  have hmargin : (ell : ℝ) / (2 * (k : ℝ)) - 3 - 16 / (5 * (k : ℝ)) > 0 := by
    have hlow : (6 * (k : ℝ) + 7) / (2 * (k : ℝ)) ≤ (ell : ℝ) / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    have heq : (6 * (k : ℝ) + 7) / (2 * (k : ℝ)) - 3 - 16 / (5 * (k : ℝ)) =
        3 / (10 * (k : ℝ)) := by field_simp; ring
    have hpos : (0 : ℝ) < 3 / (10 * (k : ℝ)) := by positivity
    linarith
  have hexp : 2 + 2 * ((b : ℝ) / (Q : ℝ)) ≤ (a : ℝ) := by
    rw [hbcast, hQcast]
    have hratcalc : 2 * ((10 * (ell : ℝ) + 64) / (40 * (k : ℝ))) =
        (ell : ℝ) / (2 * (k : ℝ)) + 16 / (5 * (k : ℝ)) := by field_simp; ring
    rw [hratcalc]
    have heq : (ell : ℝ) / (k : ℝ) = 2 * ((ell : ℝ) / (2 * (k : ℝ))) := by
      field_simp
    nlinarith [heq, hratio, hmargin]
  have hratioPow := four_mul_pow_le_ratio_pow_le_four_rpow Q b (by dsimp [Q]; omega)
  have hscale : (4 : ℝ) * (4 : ℝ) ^ ((b : ℝ) / (Q : ℝ)) =
      (2 : ℝ) ^ (2 + 2 * ((b : ℝ) / (Q : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    calc
      (4 : ℝ) * Real.exp (Real.log 4 * ((b : ℝ) / (Q : ℝ))) =
          Real.exp (Real.log 4) * Real.exp (Real.log 4 * ((b : ℝ) / (Q : ℝ))) := by
            congr 1
            exact (Real.exp_log (by norm_num : (0 : ℝ) < 4)).symm
      _ = Real.exp (Real.log 4 + Real.log 4 * ((b : ℝ) / (Q : ℝ))) :=
        (Real.exp_add _ _).symm
      _ = Real.exp (Real.log 2 * (2 + 2 * ((b : ℝ) / (Q : ℝ)))) := by
        rw [hlog]
        (congr 1; ring)
  have hreal : (4 : ℝ) * (((Q + 1 : ℕ) : ℝ) / (Q : ℝ)) ^ b ≤ (2 : ℝ) ^ (a : ℝ) := by
    calc
      _ ≤ 4 * (4 : ℝ) ^ ((b : ℝ) / (Q : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hratioPow (by norm_num)
      _ = (2 : ℝ) ^ (2 + 2 * ((b : ℝ) / (Q : ℝ))) := hscale
      _ ≤ (2 : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hrealMul := mul_le_mul_of_nonneg_right hreal (show 0 ≤ (Q : ℝ) ^ b by positivity)
  have hrealNat : (4 : ℝ) * ((Q + 1 : ℕ) : ℝ) ^ b ≤ ((2 ^ a : ℕ) : ℝ) * (Q : ℝ) ^ b := by
    calc
      (4 : ℝ) * ((Q + 1 : ℕ) : ℝ) ^ b =
          ((4 : ℝ) * (((Q + 1 : ℕ) : ℝ) / (Q : ℝ)) ^ b) * (Q : ℝ) ^ b := by
            rw [div_pow]
            field_simp
      _ ≤ ((2 : ℝ) ^ (a : ℝ)) * (Q : ℝ) ^ b := hrealMul
      _ = ((2 ^ a : ℕ) : ℝ) * (Q : ℝ) ^ b := by rw [Real.rpow_natCast]; norm_num
  have hNat : 4 * (Q + 1) ^ b ≤ 2 ^ a * Q ^ b := by exact_mod_cast hrealNat
  simpa [Q, b, a, ell, blk, lg] using hNat

/-- For `k ≥ 1` and `⌊log₂ n⌋ ≥ 6 k + 7`, the potential of `mulParams k n s` is at most
`s · 2^{⌊log₂ n⌋ / k}`. -/
theorem bitsPot_mulParams_le {k n s : ℕ} (hk : 1 ≤ k) (hn : 6 * k + 7 ≤ Nat.log 2 n) :
    (mulParams k n s).bitsPot ≤ s * 2 ^ (Nat.log 2 n / k) := by
  have hQ : 1 ≤ 40 * k := by omega
  change (4 * s * (40 * k - 1 + 2) ^ blk n / (40 * k - 1 + 1) ^ blk n) ≤ _
  have hq1 : 40 * k - 1 + 1 = 40 * k := Nat.sub_add_cancel hQ
  have hq2 : 40 * k - 1 + 2 = 40 * k + 1 := by omega
  rw [hq1, hq2]
  have hmain := four_mul_pow_le hk hn
  apply Nat.div_le_of_le_mul
  calc
    4 * s * (40 * k + 1) ^ blk n = s * (4 * (40 * k + 1) ^ blk n) := by ring
    _ ≤ s * (2 ^ (Nat.log 2 n / k) * (40 * k) ^ blk n) :=
      Nat.mul_le_mul_left s hmain
    _ = (40 * k) ^ blk n * (s * 2 ^ (Nat.log 2 n / k)) := by ring

/-! ### The derandomization parameters -/

/-- The parameters of the derandomization: message length `M⁴`, `q = 31`, block length
`16 lg M + 18`, output length `M`, `epsInv = 2`. -/
def prgParams (M : ℕ) : NWParams := ⟨M ^ 4, 31, 16 * lg M + 18, M, 2⟩

/-- `prgParams M` is valid for `M ≥ 1`. -/
theorem prgParams_valid {M : ℕ} (hM : 1 ≤ M) : (prgParams M).Valid := by
  change 0 < M ∧ 2 ≤ 16 * lg M + 18 ∧ 0 < 2 ∧
    let s := (16 * lg M + 18) / 2
    let k := (M ^ 4 + s - 1) / s
    16 * M ^ 4 * 2 ^ 4 * (k + 1) ≤ 2 ^ s
  have hL : 1 ≤ lg M := by
    unfold lg
    omega
  have hMlt : M < 2 ^ lg M := by
    unfold lg
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hM4 : M ^ 4 ≤ 2 ^ (4 * lg M) := by
    calc
      M ^ 4 ≤ (2 ^ lg M) ^ 4 := Nat.pow_le_pow_left hMlt.le 4
      _ = 2 ^ (4 * lg M) := by
        rw [← pow_mul]
        congr 1
        omega
  refine ⟨by omega, by omega, by norm_num, ?_⟩
  dsimp only
  have hs : (16 * lg M + 18) / 2 = 8 * lg M + 9 := by omega
  rw [hs]
  let s := 8 * lg M + 9
  let k := (M ^ 4 + s - 1) / s
  change 16 * M ^ 4 * 2 ^ 4 * (k + 1) ≤ 2 ^ s
  have hspos : 1 ≤ s := by
    dsimp [s]
    omega
  have hM4pos : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
  have hdiv : k ≤ M ^ 4 := by
    dsimp [k]
    apply Nat.div_le_of_le_mul
    have htail : s - 1 ≤ M ^ 4 * (s - 1) := by
      simpa using Nat.mul_le_mul_right (s - 1) hM4pos
    calc
      M ^ 4 + s - 1 = M ^ 4 + (s - 1) := by omega
      _ ≤ M ^ 4 + M ^ 4 * (s - 1) := Nat.add_le_add_left htail _
      _ = M ^ 4 * (s - 1) + M ^ 4 := by omega
      _ = M ^ 4 * s := by
        have heq : s - 1 + 1 = s := by omega
        calc
          M ^ 4 * (s - 1) + M ^ 4 = M ^ 4 * (s - 1 + 1) := by
            rw [Nat.mul_add]
            omega
          _ = M ^ 4 * s := by rw [heq]
      _ = s * M ^ 4 := Nat.mul_comm _ _
  have hpowpos : 1 ≤ 2 ^ (4 * lg M) := Nat.one_le_pow _ _ (by norm_num)
  have hkplus : k + 1 ≤ 2 ^ (4 * lg M + 1) := by
    calc
      k + 1 ≤ M ^ 4 + 1 := Nat.add_le_add_right hdiv 1
      _ ≤ 2 ^ (4 * lg M) + 1 := Nat.add_le_add_right hM4 1
      _ ≤ 2 ^ (4 * lg M) * 2 := by omega
      _ = 2 ^ (4 * lg M + 1) := by rw [pow_succ]
  have hM4k : M ^ 4 * (k + 1) ≤ 2 ^ (4 * lg M) * 2 ^ (4 * lg M + 1) :=
    Nat.mul_le_mul hM4 hkplus
  calc
    16 * M ^ 4 * 2 ^ 4 * (k + 1) = (16 * 2 ^ 4) * (M ^ 4 * (k + 1)) := by ring
    _ ≤ 2 ^ 8 * (2 ^ (4 * lg M) * 2 ^ (4 * lg M + 1)) := by
      rw [show 16 * 2 ^ 4 = 2 ^ 8 by norm_num]
      exact Nat.mul_le_mul_left _ hM4k
    _ = (2 ^ 8 * 2 ^ (4 * lg M)) * 2 ^ (4 * lg M + 1) := by ring
    _ = 2 ^ s := by
      rw [← pow_add, ← pow_add]
      congr 1
      dsimp [s]
      omega

private lemma bitsPot_prgParams_le_pow (k : ℕ) (hk : 2 ≤ k) :
    33 ^ (16 * k + 2) ≤ 2 ^ k * 32 ^ (16 * k + 2) := by
  have hbase : 3 * 33 ^ 16 ≤ 5 * 32 ^ 16 := by norm_num
  have hpow : 3 ^ k * 33 ^ (16 * k) ≤ 5 ^ k * 32 ^ (16 * k) := by
    have h := Nat.pow_le_pow_left hbase k
    calc
      3 ^ k * 33 ^ (16 * k) = (3 * 33 ^ 16) ^ k := by
        rw [pow_mul, mul_pow]
      _ ≤ (5 * 32 ^ 16) ^ k := h
      _ = 5 ^ k * 32 ^ (16 * k) := by rw [mul_pow, pow_mul]
  have hk' : k = 2 + (k - 2) := by omega
  have hsplit5 : 5 ^ k = 5 ^ 2 * 5 ^ (k - 2) := by
    calc
      5 ^ k = 5 ^ (2 + (k - 2)) := congrArg (fun n => 5 ^ n) hk'
      _ = 5 ^ 2 * 5 ^ (k - 2) := pow_add _ _ _
  have hsplit6 : (2 * 3) ^ k = (2 * 3) ^ 2 * (2 * 3) ^ (k - 2) := by
    calc
      (2 * 3) ^ k = (2 * 3) ^ (2 + (k - 2)) := congrArg (fun n => (2 * 3) ^ n) hk'
      _ = (2 * 3) ^ 2 * (2 * 3) ^ (k - 2) := pow_add _ _ _
  have hsmall : 33 ^ 2 * 5 ^ 2 ≤ 32 ^ 2 * (2 * 3) ^ 2 := by norm_num
  have htail : 5 ^ (k - 2) ≤ (2 * 3) ^ (k - 2) := by
    exact Nat.pow_le_pow_left (by norm_num) _
  have hrem : 33 ^ 2 * 5 ^ k ≤ 32 ^ 2 * (2 * 3) ^ k := by
    calc
      33 ^ 2 * 5 ^ k = (33 ^ 2 * 5 ^ 2) * 5 ^ (k - 2) := by rw [hsplit5]; ring
      _ ≤ (32 ^ 2 * (2 * 3) ^ 2) * (2 * 3) ^ (k - 2) := Nat.mul_le_mul hsmall htail
      _ = 32 ^ 2 * (2 * 3) ^ k := by rw [hsplit6]; ring
  have hmul : 3 ^ k * 33 ^ (16 * k + 2) ≤ 3 ^ k * (2 ^ k * 32 ^ (16 * k + 2)) := by
    calc
      3 ^ k * 33 ^ (16 * k + 2) = (3 ^ k * 33 ^ (16 * k)) * 33 ^ 2 := by
        rw [pow_add]
        ring
      _ ≤ (5 ^ k * 32 ^ (16 * k)) * 33 ^ 2 := Nat.mul_le_mul_right _ hpow
      _ = (33 ^ 2 * 5 ^ k) * 32 ^ (16 * k) := by ring
      _ ≤ (32 ^ 2 * (2 * 3) ^ k) * 32 ^ (16 * k) := Nat.mul_le_mul_right _ hrem
      _ = 3 ^ k * (2 ^ k * 32 ^ (16 * k + 2)) := by
        rw [mul_pow, pow_add]
        ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))

/-- The potential of `prgParams M` is at most `4 M²`. -/
theorem bitsPot_prgParams_le (M : ℕ) : (prgParams M).bitsPot ≤ 4 * M ^ 2 := by
  by_cases hM : M = 0
  · subst M
    simp [prgParams, NWParams.bitsPot]
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    let k := lg M + 1
    have hk : 2 ≤ k := by dsimp [k, lg]; omega
    have hb : 16 * lg M + 18 = 16 * k + 2 := by dsimp [k]; omega
    have hlog : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 hM
    have h2lg : 2 ^ lg M ≤ 2 * M := by
      unfold lg
      rw [pow_succ]
      calc
        2 ^ Nat.log 2 M * 2 ≤ M * 2 := Nat.mul_le_mul_right 2 hlog
        _ = 2 * M := by omega
    have h2k : 2 ^ k ≤ 4 * M := by
      dsimp [k]
      rw [pow_succ]
      calc
        2 ^ lg M * 2 ≤ (2 * M) * 2 := Nat.mul_le_mul_right 2 h2lg
        _ ≤ 4 * M := by omega
    change M * 33 ^ (16 * lg M + 18) / 32 ^ (16 * lg M + 18) ≤ 4 * M ^ 2
    rw [hb]
    apply Nat.div_le_of_le_mul
    calc
      M * 33 ^ (16 * k + 2) ≤ M * ((4 * M) * 32 ^ (16 * k + 2)) :=
        Nat.mul_le_mul_left M ((bitsPot_prgParams_le_pow k hk).trans
          (Nat.mul_le_mul_right _ h2k))
      _ = 32 ^ (16 * k + 2) * (4 * M ^ 2) := by ring

/-- For every `c, e` and all large `M`,
`4 M² + 2 M + e lg M < M⁴ − c ⌊√(M⁴)⌋ ⌊log₂ (M⁴)⌋`. -/
theorem exists_prg_threshold (c e : ℕ) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      4 * M ^ 2 + 2 * M + e * lg M < M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) := by
  refine ⟨4 * c + e + 7, ?_⟩
  intro M hM
  have hMpos : 1 ≤ M := by omega
  let L := lg M
  have hL : L ≤ M := by
    dsimp [L, lg]
    have h := Nat.log_lt_self 2 (x := M) (by omega)
    omega
  have hML : M < 2 ^ L := by
    dsimp [L, lg]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hpow : M ^ 4 < 2 ^ (4 * L) := by
    calc
      M ^ 4 < (2 ^ L) ^ 4 := by gcongr
      _ = 2 ^ (4 * L) := by
        rw [show 4 * L = L * 4 by omega, ← pow_mul]
  have hlog : Nat.log 2 (M ^ 4) < 4 * L :=
    Nat.log_lt_of_lt_pow (by positivity) hpow
  have hsqrt : Nat.sqrt (M ^ 4) = M ^ 2 := by
    rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, Nat.sqrt_eq']
  have hMleM2 : M ≤ M ^ 2 := by
    calc
      M = M * 1 := by omega
      _ ≤ M * M := Nat.mul_le_mul_left M hMpos
      _ = M ^ 2 := by simp [pow_two]
  have hM2leM3 : M ^ 2 ≤ M ^ 3 := by
    calc
      M ^ 2 = M ^ 2 * 1 := by omega
      _ ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) hMpos
      _ = M ^ 3 := by ring
  have hMleM3 : M ≤ M ^ 3 := hMleM2.trans hM2leM3
  have hLleM3 : L ≤ M ^ 3 := hL.trans hMleM3
  have hLM2 : L * M ^ 2 ≤ M ^ 3 := by
    calc
      L * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) hL
      _ = M ^ 3 := by ring
  have hpot1 : c * (M ^ 2 * Nat.log 2 (M ^ 4)) ≤ (4 * c) * (L * M ^ 2) := by
    nlinarith [Nat.mul_le_mul_left (c * M ^ 2) hlog.le]
  have hpot2 : (4 * c) * (L * M ^ 2) ≤ (4 * c) * M ^ 3 :=
    Nat.mul_le_mul_left (4 * c) hLM2
  have hterms :
      4 * M ^ 2 + 2 * M + e * L + c * (M ^ 2 * Nat.log 2 (M ^ 4)) ≤
        4 * M ^ 3 + 2 * M ^ 3 + e * M ^ 3 + 4 * c * M ^ 3 := by
    nlinarith [Nat.mul_le_mul_left 4 hM2leM3,
      Nat.mul_le_mul_left 2 hMleM3,
      Nat.mul_le_mul_left e hLleM3,
      hpot1, hpot2]
  have hcoef : 4 + 2 + e + 4 * c < M := by omega
  have hmain :
      4 * M ^ 2 + 2 * M + e * L + c * (M ^ 2 * Nat.log 2 (M ^ 4)) < M ^ 4 := by
    calc
      _ ≤ 4 * M ^ 3 + 2 * M ^ 3 + e * M ^ 3 + 4 * c * M ^ 3 := hterms
      _ = (4 + 2 + e + 4 * c) * M ^ 3 := by ring
      _ < M * M ^ 3 := Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = M ^ 4 := by ring
  rw [Nat.lt_sub_iff_add_lt]
  simpa [L, hsqrt] using hmain

end Cslib.Kolmogorov.Hirahara18
