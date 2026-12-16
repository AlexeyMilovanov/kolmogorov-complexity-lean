/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.OneWay.Weak
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import KolmogorovFrontier.Shared.TimeBoundedLifts
-- Needs the body of `Cslib.Kolmogorov.PolySoI` to apply its defining universal quantifier.
import all KolmogorovFrontier.Shared.TimeBoundedLifts
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Probability.UniformNat
import KolmogorovFrontier.SymmetryOfInfo.Forward

/-!
# Polynomial-time symmetry of information refutes one-way functions

If polynomial-time symmetry of information holds, then no function is one-way, not even weakly.

For a polynomial-time `f` and an input `x` of length `n` with image `z = f x`, symmetry of
information applied to the pair `⟨f x, x⟩`, whose complexity is at most `n + O(1)`, gives
`K(z) + K(x | z) ≤ n + O(log n)`. For at least half of the inputs the image is *good*: `K(z)` is
at least `n - log #f⁻¹(z) - O(log n)`. Then every preimage of a good image has a program of
`log #f⁻¹(z) + O(log n)` bits given `z`, and one program length carries an inverse-polynomial share
of these programs. The inverter guesses a program length and a random program, and runs the
program on `z`; it finds a preimage with inverse-polynomial probability at every input length.

## Main definitions

* `Cslib.Crypto.SoIInv.soiInverter`: the program-guessing inverter.

## Main results

* `Cslib.Crypto.SoIInv.le_succProbability_soiInverter`: under `PolySoI` the inverter succeeds
  with inverse-polynomial probability at every length.
* `Cslib.Crypto.not_oneWay_of_polySoI`, `Cslib.Crypto.not_exists_weakOneWay_of_polySoI`.

## References

* L. Longpré, S. Mocas, *Symmetry of information and one-way functions*, IPL 46(2):95–100, 1993.
* L. Longpré, O. Watanabe, *On symmetry of information and polynomial time invertibility*,
  Inf. Comput. 121(1):14–22, 1995.
* S. Hirahara, R. Ilango, Z. Lu, M. Nanashima, I. C. Oliveira, *A duality between one-way
  functions and average-case symmetry of information*, STOC 2023 (ECCC TR23-035).
-/

public section

open scoped ENNReal NNReal

namespace Cslib.Crypto.SoIInv

/-- Under `PolySoI`, for polynomial-time `f` there are `q` and `c` such that for every `x`, with
`N := |f x| + |x|`, `K^{q(N)}(f x) + K^{q(N)}(x | f x) ≤ |x| + c ⌊log₂ (N + 1)⌋ + c`. -/
theorem exists_image_soi_le (h : Cslib.Kolmogorov.PolySoI)
    {f : List Bool → List Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ x : List Bool,
      Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) +
          Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x (f x) ≤
        ((x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c : ℕ) : ℕ∞) := by
  let G : List Bool → List Bool := fun x =>
    Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (f x, x)
  have hG : Turing.MultiTapeTM.ComputableInPolyTime G Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits := by
    exact (hf.prod Turing.MultiTapeTM.ComputableInPolyTime.id').of_enc_eq fun _ => rfl
  obtain ⟨pG, cG, hpG_ge, hpG_mono, hpG⟩ :=
    Cslib.Kolmogorov.exists_timeBounded_of_computableInPolyTime hG
  obtain ⟨q, c₁, hsoi⟩ := h pG
  refine ⟨q, c₁ + cG, fun x => ?_⟩
  let N := (f x).length + x.length
  have hxN : x.length ≤ N := Nat.le_add_left _ _
  have hpair : Cslib.Kolmogorov.timeBoundedAt (pG.eval N) (G x) ≤
      ((x.length + cG : ℕ) : ℕ∞) := by
    have hstep : pG.eval x.length ≤ (fun _ : ℕ => pG.eval N) (G x).length := by
      exact hpG_mono hxN
    simpa only [Cslib.Kolmogorov.timeBounded_eq_timeBoundedAt,
      Turing.MultiTapeTM.encBits_apply] using
      hpG (t := fun _ : ℕ => pG.eval N) x hstep
  have hmain := hsoi (f x) x
  have hconst : x.length + cG + (c₁ * Nat.log 2 (N + 1) + c₁) ≤
      x.length + (c₁ + cG) * Nat.log 2 (N + 1) + (c₁ + cG) := by
    nlinarith [Nat.zero_le (cG * Nat.log 2 (N + 1))]
  calc
    Cslib.Kolmogorov.timeBoundedAt (q.eval N) (f x) +
        Cslib.Kolmogorov.condTimeBoundedAt (q.eval N) x (f x)
      ≤ Cslib.Kolmogorov.timeBoundedAt (pG.eval N) (G x) +
          ((c₁ * Nat.log 2 (N + 1) + c₁ : ℕ) : ℕ∞) := by
        simpa [N, G] using hmain
    _ ≤ ((x.length + cG : ℕ) : ℕ∞) +
          ((c₁ * Nat.log 2 (N + 1) + c₁ : ℕ) : ℕ∞) :=
        add_le_add hpair le_rfl
    _ ≤ ((x.length + (c₁ + cG) * Nat.log 2 (N + 1) + (c₁ + cG) : ℕ) : ℕ∞) := by
        exact_mod_cast hconst

/-- Call an input `x` of length `n` bad if for some `s`, `K^T(f x) ≤ s` and
`2^{s + size n + 2} · #f⁻¹(f x) < 2^n` (preimages of length `n`). At most half of the inputs of
length `n` are bad. -/
private theorem bad_score_lt (f : List Bool → List Bool) (T n : ℕ)
    {x : List Bool}
    (hx : x.length = n ∧ ∃ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (s : ℕ∞) ∧
      2 ^ (s + Nat.size n + 2) * {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard <
        2 ^ n) :
    (Cslib.Kolmogorov.timeBoundedAt T (f x)).toNat < n := by
  obtain ⟨hxlen, s, hK, hbad⟩ := hx
  let F : Set (List Bool) := {x' | x'.length = n ∧ f x' = f x}
  have hxF : x ∈ F := by simp [F, hxlen]
  have hFfin : F.Finite := by
    apply (List.finite_length_eq Bool n).subset
    intro x' hx'
    exact hx'.1
  have hFpos : 1 ≤ F.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hxF hFfin)
  have hpow : 2 ^ (s + Nat.size n + 2) ≤ 2 ^ (s + Nat.size n + 2) * F.ncard := by
    calc
      _ = 2 ^ (s + Nat.size n + 2) * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ hFpos
  have hsn : s + Nat.size n + 2 < n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans_lt hbad)
  have hscore : (Cslib.Kolmogorov.timeBoundedAt T (f x)).toNat ≤ s :=
    ENat.toNat_le_of_le_natCast hK
  omega

private theorem bad_image_card_le (f : List Bool → List Bool) (T n j : ℕ)
    (B : Set (List Bool))
    (hBscore : ∀ x ∈ B, (Cslib.Kolmogorov.timeBoundedAt T (f x)).toNat = j)
    (hBbad : ∀ x ∈ B, ∃ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (s : ℕ∞) ∧
      2 ^ (s + Nat.size n + 2) * {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard <
        2 ^ n) :
    (f '' B).ncard ≤ 2 ^ (j + 1) := by
  classical
  let C : Set (List Bool) := {z | Cslib.Kolmogorov.timeBoundedAt T z ≤ (j : ℕ∞)}
  have hCenc : C.encard < (2 ^ (j + 1) : ℕ∞) := by
    simpa [C] using
      (Cslib.Kolmogorov.encard_setOf_timeBoundedAt_le_lt
        (enc := id) (fun _ _ h => h) T j)
  have hCfin : C.Finite := Set.finite_of_encard_le_coe hCenc.le
  have hCcard : C.ncard < 2 ^ (j + 1) := by
    have h : (C.ncard : ℕ∞) < (2 ^ (j + 1) : ℕ∞) := by
      simpa [hCfin.cast_ncard_eq] using hCenc
    exact_mod_cast h
  have hsub : f '' B ⊆ C := by
    rintro z ⟨x, hxB, rfl⟩
    obtain ⟨s, hK, _⟩ := hBbad x hxB
    have htop : Cslib.Kolmogorov.timeBoundedAt T (f x) ≠ ⊤ := by
      intro htop
      rw [htop] at hK
      simp at hK
    have hKeq : Cslib.Kolmogorov.timeBoundedAt T (f x) =
        (Cslib.Kolmogorov.timeBoundedAt T (f x)).toNat :=
      (ENat.natCast_toNat htop).symm
    change Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (j : ℕ∞)
    rw [hKeq, hBscore x hxB]
  exact (Set.ncard_le_ncard hsub hCfin).trans hCcard.le

private theorem bad_bucket_fiber_card_le
    (f : List Bool → List Bool) (T n j : ℕ) (B : Set (List Bool))
    (hBfin : B.Finite) (hBlen : ∀ x ∈ B, x.length = n)
    (hBscore : ∀ x ∈ B, (Cslib.Kolmogorov.timeBoundedAt T (f x)).toNat = j)
    (hBbad : ∀ x ∈ B, ∃ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (s : ℕ∞) ∧
      2 ^ (s + Nat.size n + 2) * {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard <
        2 ^ n) :
    2 ^ (j + Nat.size n + 2) * B.ncard ≤ (f '' B).ncard * 2 ^ n := by
  classical
  let Y : Set (List Bool) := f '' B
  let FB : Finset (List Bool) := hBfin.toFinset
  let FY : Finset (List Bool) := (hBfin.image f).toFinset
  let G : List Bool → Set (List Bool) := fun z => {x | x ∈ B ∧ f x = z}
  let F : List Bool → Set (List Bool) := fun z => {x | x.length = n ∧ f x = z}
  have hYeq : (FY : Set (List Bool)) = Y := by
    ext z
    simp [FY, Y]
  have hmaps : Set.MapsTo f (FB : Set (List Bool)) (FY : Set (List Bool)) := by
    intro x hx
    rw [hYeq]
    exact ⟨x, by simpa [FB] using hx, rfl⟩
  have hcardFib : FB.card = ∑ z ∈ FY, (FB.filter fun x => f x = z).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hBcard : B.ncard = FB.card := Set.ncard_eq_toFinset_card B hBfin
  have hYcard : Y.ncard = FY.card := by
    rw [← Set.ncard_coe_finset FY, hYeq]
  have hGfin (z : List Bool) : (G z).Finite := by
    apply hBfin.subset
    intro x hx
    exact hx.1
  have hFfin (z : List Bool) : (F z).Finite := by
    apply (List.finite_length_eq Bool n).subset
    intro x hx
    exact hx.1
  have hGcard (z : List Bool) : (FB.filter fun x => f x = z).card = (G z).ncard := by
    rw [Set.ncard_eq_toFinset_card (G z) (hGfin z)]
    congr 1
    ext x
    simp [FB, G]
  have hGsub (z : List Bool) : G z ⊆ F z := by
    intro x hx
    exact ⟨hBlen x hx.1, hx.2⟩
  have hFiberBound (z : List Bool) (hz : z ∈ Y) :
      2 ^ (j + Nat.size n + 2) * (F z).ncard ≤ 2 ^ n := by
    obtain ⟨x, hxB, rfl⟩ := hz
    obtain ⟨s, hK, hsmall⟩ := hBbad x hxB
    have hjs : j ≤ s := by
      have h := ENat.toNat_le_of_le_natCast hK
      simpa [hBscore x hxB] using h
    have hsmall' :
        2 ^ (s + Nat.size n + 2) * (F (f x)).ncard < 2 ^ n := by
      simpa [F] using hsmall
    calc
      2 ^ (j + Nat.size n + 2) * (F (f x)).ncard ≤
          2 ^ (s + Nat.size n + 2) * (F (f x)).ncard :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ 2 ^ n := hsmall'.le
  have hGbound (z : List Bool) (hz : z ∈ Y) :
      2 ^ (j + Nat.size n + 2) * (G z).ncard ≤ 2 ^ n := by
    calc
      _ ≤ 2 ^ (j + Nat.size n + 2) * (F z).ncard :=
        Nat.mul_le_mul_left _ (Set.ncard_le_ncard (hGsub z) (hFfin z))
      _ ≤ 2 ^ n := hFiberBound z hz
  calc
    2 ^ (j + Nat.size n + 2) * B.ncard =
        2 ^ (j + Nat.size n + 2) * FB.card := by rw [hBcard]
    _ = 2 ^ (j + Nat.size n + 2) *
        (∑ z ∈ FY, (FB.filter fun x => f x = z).card) := by rw [hcardFib]
    _ = ∑ z ∈ FY, 2 ^ (j + Nat.size n + 2) * (FB.filter fun x => f x = z).card := by
      rw [Finset.mul_sum]
    _ ≤ ∑ z ∈ FY, 2 ^ n := by
      apply Finset.sum_le_sum
      intro z hz
      rw [hGcard z]
      exact hGbound z (hYeq ▸ hz)
    _ = FY.card * 2 ^ n := by simp
    _ = Y.ncard * 2 ^ n := by rw [hYcard]

/-- At most half of the length-`n` inputs have an image whose complexity is too small relative
to the number of its length-`n` preimages. -/
theorem two_mul_ncard_bad_le (f : List Bool → List Bool) (T n : ℕ) :
    2 * {x : List Bool | x.length = n ∧ ∃ s : ℕ,
        Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (s : ℕ∞) ∧
        2 ^ (s + Nat.size n + 2) * {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard <
          2 ^ n}.ncard ≤
      2 ^ n := by
  classical
  let X : Set (List Bool) :=
    {x | x.length = n ∧ ∃ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (s : ℕ∞) ∧
      2 ^ (s + Nat.size n + 2) * {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard <
        2 ^ n}
  let score : List Bool → ℕ := fun x => (Cslib.Kolmogorov.timeBoundedAt T (f x)).toNat
  let bucket : ℕ → Set (List Bool) := fun j => {x | x ∈ X ∧ score x = j}
  have hXfin : X.Finite := by
    apply (List.finite_length_eq Bool n).subset
    intro x hx
    exact hx.1
  have hscorelt : ∀ x ∈ X, score x < n := by
    intro x hx
    exact bad_score_lt f T n hx
  have hBfin (j : ℕ) : (bucket j).Finite := by
    apply hXfin.subset
    intro x hx
    exact hx.1
  have hBlen (j : ℕ) : ∀ x ∈ bucket j, x.length = n := by
    intro x hx
    exact hx.1.1
  have hBscore (j : ℕ) : ∀ x ∈ bucket j, score x = j := by
    intro x hx
    exact hx.2
  have hBbad (j : ℕ) : ∀ x ∈ bucket j, ∃ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt T (f x) ≤ (s : ℕ∞) ∧
      2 ^ (s + Nat.size n + 2) * {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard <
        2 ^ n := by
    intro x hx
    exact hx.1.2
  have hBucketFiber (j : ℕ) :
      2 ^ (j + Nat.size n + 2) * (bucket j).ncard ≤ (f '' bucket j).ncard * 2 ^ n := by
    exact bad_bucket_fiber_card_le f T n j (bucket j)
      (hBfin j) (hBlen j) (hBscore j) (hBbad j)
  have hBucketImage (j : ℕ) : (f '' bucket j).ncard ≤ 2 ^ (j + 1) := by
    exact bad_image_card_le f T n j (bucket j)
      (hBscore j) (hBbad j)
  have hBucketBound (j : ℕ) :
      2 ^ (Nat.size n + 2) * (bucket j).ncard ≤ 2 ^ (n + 1) := by
    have hraw :
        2 ^ (j + Nat.size n + 2) * (bucket j).ncard ≤ 2 ^ (j + 1) * 2 ^ n :=
      (hBucketFiber j).trans (Nat.mul_le_mul_right _ (hBucketImage j))
    have hfactor :
        2 ^ j * (2 ^ (Nat.size n + 2) * (bucket j).ncard) ≤
          2 ^ j * 2 ^ (n + 1) := by
      simpa [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        using hraw
    exact Nat.le_of_mul_le_mul_left hfactor (by positivity)
  have hsum : X.ncard = ∑ j ∈ Finset.range n, (bucket j).ncard := by
    let FX := hXfin.toFinset
    have hmaps : Set.MapsTo score (FX : Set (List Bool)) (Finset.range n : Set ℕ) := by
      intro x hx
      apply Finset.mem_range.mpr
      exact hscorelt x (by simpa [FX] using hx)
    rw [Set.ncard_eq_toFinset_card X hXfin]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Set.ncard_eq_toFinset_card (bucket j) (hBfin j)]
    congr 1
    ext x
    simp [bucket, FX, score]
  have htotal : 2 ^ (Nat.size n + 2) * X.ncard ≤ n * 2 ^ (n + 1) := by
    calc
      _ = ∑ j ∈ Finset.range n, 2 ^ (Nat.size n + 2) * (bucket j).ncard := by
        rw [hsum, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range n, 2 ^ (n + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hBucketBound j
      _ = n * 2 ^ (n + 1) := by simp
  have hsize : n + 1 ≤ 2 ^ Nat.size n := Nat.succ_le_of_lt (Nat.lt_size_self n)
  have hd : 4 * (n + 1) ≤ 2 ^ (Nat.size n + 2) := by
    calc
      4 * (n + 1) ≤ 4 * 2 ^ Nat.size n := Nat.mul_le_mul_left _ hsize
      _ = 2 ^ (Nat.size n + 2) := by rw [Nat.pow_add]; ring
  have hmul : (2 * (n + 1)) * (2 * X.ncard) ≤ (2 * (n + 1)) * 2 ^ n := by
    calc
      _ = 4 * (n + 1) * X.ncard := by ring
      _ ≤ 2 ^ (Nat.size n + 2) * X.ncard := Nat.mul_le_mul_right _ hd
      _ ≤ n * 2 ^ (n + 1) := htotal
      _ ≤ (2 * (n + 1)) * 2 ^ n := by
        calc
          n * 2 ^ (n + 1) = (2 * n) * 2 ^ n := by rw [Nat.pow_succ]; ring
          _ ≤ (2 * (n + 1)) * 2 ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ n))
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- If `F` is a nonempty finite set and `ℓ ≤ L` with `2^{ℓ i} ≤ M · #F` on `F`, then some length
`j ≤ L` satisfies `2^j ≤ (L + 1) · M · #{i ∈ F | ℓ i = j}`. -/
theorem exists_heavy_length {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (ℓ : ι → ℕ) (L M : ℕ) (hℓ : ∀ i ∈ F, ℓ i ≤ L) (hM : ∀ i ∈ F, 2 ^ ℓ i ≤ M * F.card) :
    ∃ j ≤ L, 2 ^ j ≤ (L + 1) * M * (F.filter fun i => ℓ i = j).card := by
  classical
  let w : ι → ℕ := fun i => 2 ^ (L - ℓ i)
  have hcard : 0 < F.card := Finset.card_pos.mpr hF
  have hweighted :
      F.card * 2 ^ L ≤ (M * (∑ i ∈ F, w i)) * F.card := by
    calc
      F.card * 2 ^ L = ∑ i ∈ F, 2 ^ L := by
        symm
        exact Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ ∑ i ∈ F, w i * (M * F.card) := Finset.sum_le_sum fun i hi => by
        dsimp [w]
        calc
          2 ^ L = 2 ^ (L - ℓ i) * 2 ^ ℓ i := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (hℓ i hi)]
          _ ≤ 2 ^ (L - ℓ i) * (M * F.card) :=
            Nat.mul_le_mul_left _ (hM i hi)
      _ = (M * (∑ i ∈ F, w i)) * F.card := by
        calc
          _ = (∑ i ∈ F, w i) * (M * F.card) := by
            symm
            exact Finset.sum_mul F w (M * F.card)
          _ = _ := by ring
  have hlarge : 2 ^ L ≤ M * (∑ i ∈ F, w i) := by
    apply Nat.le_of_mul_le_mul_right ?_ hcard
    calc
      2 ^ L * F.card = F.card * 2 ^ L := Nat.mul_comm _ _
      _ ≤ (M * (∑ i ∈ F, w i)) * F.card := hweighted
  by_contra hnone
  have hgroup :
      (∑ j ∈ Finset.range (L + 1),
        (F.filter fun i => ℓ i = j).card * 2 ^ (L - j)) = ∑ i ∈ F, w i := by
    calc
      _ = ∑ j ∈ Finset.range (L + 1), ∑ i ∈ F with ℓ i = j, w i := by
        apply Finset.sum_congr rfl
        intro j hj
        symm
        exact Finset.sum_const_nat fun i hi => by
          dsimp [w]
          rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ F, w i :=
        Finset.sum_fiberwise_of_maps_to
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hℓ i hi))) w
  have hnotj (j : ℕ) (hj : j ∈ Finset.range (L + 1)) :
      ((L + 1) * M * (F.filter fun i => ℓ i = j).card) < 2 ^ j := by
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply Nat.lt_of_not_ge
    intro hle
    exact hnone ⟨j, hjL, hle⟩
  have hterm (j : ℕ) (hj : j ∈ Finset.range (L + 1)) :
      (((L + 1) * M * (F.filter fun i => ℓ i = j).card) * 2 ^ (L - j)) < 2 ^ L := by
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      _ < 2 ^ j * 2 ^ (L - j) :=
        (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 (hnotj j hj)
      _ = 2 ^ L := by rw [← Nat.pow_add, Nat.add_sub_of_le hjL]
  have hstrictsum := Finset.sum_lt_sum_of_nonempty
    (s := Finset.range (L + 1))
    (f := fun j => ((L + 1) * M * (F.filter fun i => ℓ i = j).card) * 2 ^ (L - j))
    (g := fun _ => 2 ^ L)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩ hterm
  have hstrictupper :
      ((L + 1) * M) * (∑ j ∈ Finset.range (L + 1),
        (F.filter fun i => ℓ i = j).card * 2 ^ (L - j)) < (L + 1) * 2 ^ L := by
    calc
      _ = ∑ j ∈ Finset.range (L + 1),
          (((L + 1) * M * (F.filter fun i => ℓ i = j).card) * 2 ^ (L - j)) := by
        symm
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ < ∑ j ∈ Finset.range (L + 1), 2 ^ L := hstrictsum
      _ = (L + 1) * 2 ^ L := by
        calc
          _ = (Finset.range (L + 1)).card * 2 ^ L :=
            Finset.sum_const_nat fun _ _ => rfl
          _ = (L + 1) * 2 ^ L := by simp
  have hstrictupper' : ((L + 1) * M) * (∑ i ∈ F, w i) < (L + 1) * 2 ^ L := by
    simpa only [hgroup] using hstrictupper
  have hlower : (L + 1) * 2 ^ L ≤ ((L + 1) * M) * (∑ i ∈ F, w i) := by
    calc
      _ ≤ (L + 1) * (M * (∑ i ∈ F, w i)) := Nat.mul_le_mul_left _ hlarge
      _ = _ := by ring
  exact (not_lt_of_ge hlower hstrictupper')

/-- The program-guessing inverter: on `(n, z)`, with `L := Lp(n + |z|)`, it draws a capped index
`j ≤ L + 1` (including the sentinel `L + 1`) and a uniform `r ∈ {0,1}^L`, runs the conditional
universal machine on `r.take j` with condition `z` for `Qp(n + |z|)` steps, and outputs the result
(`[]` if it does not halt). At the sentinel, `r.take j = r`. -/
noncomputable def soiInverter (Lp Qp : Polynomial ℕ) : Cslib.Crypto.Inverter := fun n z => do
  let j ← Cslib.ProbComp.sampleBoundedIndex (Lp.eval (n + z.length) + 1)
  (fun r => (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (r.take j) z
      (Qp.eval (n + z.length))).getD []) <$>
    Cslib.BitString.sampleList (Lp.eval (n + z.length))

/-- The program-length budget `(c + 1) X + 2 c`. -/
noncomputable def lenPoly (c : ℕ) : Polynomial ℕ :=
  Polynomial.C (c + 1) * Polynomial.X + Polynomial.C (2 * c)

/-- The inverter's input size, program-length bound, clock, and capped length bound are
computable in polynomial time from the unary input length and condition. -/
private theorem inverter_input_computations (Lp Qp : Polynomial ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : ℕ × List Bool => a.1 + a.2.length)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : ℕ × List Bool => Lp.eval (a.1 + a.2.length))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : ℕ × List Bool => Qp.eval (a.1 + a.2.length))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : ℕ × List Bool => Lp.eval (a.1 + a.2.length) + 1)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
  have hN : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : ℕ × List Bool => a.1 + a.2.length) encInput Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
          Turing.MultiTapeTM.encBits).prod
        ((Turing.MultiTapeTM.ComputableInPolyTime.encoding_length Turing.MultiTapeTM.encBits).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encBits)))
  have hL : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : ℕ × List Bool => Lp.eval (a.1 + a.2.length)) encInput
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval Lp).comp hN
  have hQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : ℕ × List Bool => Qp.eval (a.1 + a.2.length)) encInput
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval Qp).comp hN
  exact ⟨hN, hL, hQ, Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hL⟩

/-- The conditional universal-machine callback, with its polynomial clock and fallback output,
is computable in polynomial time. -/
private theorem inverter_callback_isPolyTime (Lp Qp : Polynomial ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
        (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
          (p.2.take p.1.2) p.1.1.2 (Qp.eval (p.1.1.1 + p.1.1.2.length))).getD [])
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
  let encPairInput := Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encUnary
  let encCallback := Turing.MultiTapeTM.encProd encPairInput Turing.MultiTapeTM.encBits
  obtain ⟨_, _, hQ, _⟩ := inverter_input_computations Lp Qp
  have hTake : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.2.take p.1.2)
      encCallback Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encPairInput Turing.MultiTapeTM.encBits)
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd encInput Turing.MultiTapeTM.encUnary).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst encPairInput Turing.MultiTapeTM.encBits))
  have hA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1)
      encCallback encInput := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encInput Turing.MultiTapeTM.encUnary).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encPairInput Turing.MultiTapeTM.encBits)
  have hCondition : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => p.1.1.2)
      encCallback Turing.MultiTapeTM.encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits).comp hA
  have hClock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => Qp.eval (p.1.1.1 + p.1.1.2.length))
      encCallback Turing.MultiTapeTM.encUnary := hQ.comp hA
  have hRun := Cslib.Kolmogorov.DescriptionMethod.computableInPolyTime_condUniversalTMRunFor.comp
    (hTake.prod (hCondition.prod hClock))
  exact (Turing.MultiTapeTM.ComputableInPolyTime.optionGetD Turing.MultiTapeTM.encBits).comp
    (hRun.prod (Turing.MultiTapeTM.ComputableInPolyTime.const (encIn := encCallback) []))

/-- The sampled-program computation used as the continuation after the length draw. -/
private noncomputable def inverter_second_stage (Lp Qp : Polynomial ℕ)
    (p : (ℕ × List Bool) × ℕ) : Cslib.ProbComp (List Bool) :=
  (fun r => (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
    (r.take p.2) p.1.2 (Qp.eval (p.1.1 + p.1.2.length))).getD []) <$>
    Cslib.BitString.sampleList (Lp.eval (p.1.1 + p.1.2.length))

/-- The program-guessing inverter is uniform strict probabilistic polynomial-time. -/
theorem isPPT_soiInverter (Lp Qp : Polynomial ℕ) :
    Cslib.Probability.IsPPT Turing.MultiTapeTM.encBits (soiInverter Lp Qp) := by
  let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
  let encPairInput := Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encUnary
  obtain ⟨_, hL, _, hBound⟩ := inverter_input_computations Lp Qp
  have hLength : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ => Lp.eval (p.1.1 + p.1.2.length))
      encPairInput Turing.MultiTapeTM.encUnary :=
    hL.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encInput Turing.MultiTapeTM.encUnary)
  have hFirst := Cslib.Probability.isPPTOn_sampleBoundedIndex hBound
  have hSecond : Cslib.Probability.IsPPTOn encPairInput Turing.MultiTapeTM.encBits
      (inverter_second_stage Lp Qp) := by
    change Cslib.Probability.IsPPTOn encPairInput Turing.MultiTapeTM.encBits
      (fun p : (ℕ × List Bool) × ℕ =>
        (fun r => (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor
          (r.take p.2) p.1.2 (Qp.eval (p.1.1 + p.1.2.length))).getD []) <$>
            Cslib.BitString.sampleList (Lp.eval (p.1.1 + p.1.2.length)))
    exact Cslib.Probability.IsPPTOn.of_seeded hLength
      (inverter_callback_isPolyTime Lp Qp)
  have hTotal := hFirst.bind_with
    (second := fun p j => inverter_second_stage Lp Qp (p, j))
    hSecond
  exact hTotal.isPPT.congr (fun _ _ => rfl)

/-- Fix `j ≤ L := Lp(n + |z|)`. If `Prog` is a finite set of programs of length `j`, each of which,
run on `z` for `Qp(n + |z|)` steps, outputs a member of `F`, then the inverter on `(n, z)` outputs
a member of `F` with probability at least `#Prog / (2^j · dyadicSize (L + 1))`. -/
theorem le_eval_soiInverter (Lp Qp : Polynomial ℕ) (n : ℕ) (z : List Bool)
    (F : Set (List Bool)) (j : ℕ) (hj : j ≤ Lp.eval (n + z.length))
    (Prog : Finset (List Bool))
    (hProg : ∀ p ∈ Prog, p.length = j ∧ ∃ x' ∈ F,
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor p z (Qp.eval (n + z.length)) =
        some x') :
    (Prog.card : ℝ≥0∞) /
        (2 ^ j * (Cslib.Probability.dyadicSize (Lp.eval (n + z.length) + 1) : ℝ≥0∞)) ≤
      (Cslib.ProbComp.eval (soiInverter Lp Qp n z)).toOuterMeasure F := by
  let L := Lp.eval (n + z.length)
  let Q := Qp.eval (n + z.length)
  let g : ℕ → List Bool → List Bool := fun k r =>
    (Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (r.take k) z Q).getD []
  have hEval : Cslib.ProbComp.eval (soiInverter Lp Qp n z) =
      (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex (L + 1))).bind
        (fun k => (Cslib.BitString.uniformList L).map (g k)) := by
    simp [soiInverter, L, Q, g, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_map,
      Cslib.BitString.eval_sampleList]
  have hmass (p : List Bool) (hp : p ∈ Prog) :
      Cslib.BitString.uniformList j p = (1 : ℝ≥0∞) / 2 ^ j := by
    have hlen : p.length = j := (hProg p hp).1
    have hcount : (Finset.univ.filter fun r : Fin j → Bool => List.ofFn r = p).card = 1 := by
      apply Finset.card_eq_one.mpr
      let w : Fin j → Bool := fun i => p.get (Fin.cast hlen.symm i)
      have hw : List.ofFn w = p := by
        change List.ofFn (fun i : Fin j => p.get (Fin.cast hlen.symm i)) = p
        rw [← List.ofFn_congr hlen p.get]
        exact List.ofFn_get p
      refine ⟨w, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        apply List.ofFn_injective
        rw [hr, hw]
      · intro hr
        rw [hr, hw]
    have h := Cslib.BitString.uniformList_map_apply id j p
    simpa only [PMF.map_id, id_eq, hcount, Nat.cast_one] using h
  have hprefix : (Cslib.BitString.uniformList L).toOuterMeasure
        {r | r.take j ∈ (Prog : Set (List Bool))} =
      (Cslib.BitString.uniformList j).toOuterMeasure (Prog : Set (List Bool)) := by
    calc
      _ = (PMF.map (List.take j) (Cslib.BitString.uniformList L)).toOuterMeasure
            (Prog : Set (List Bool)) := by
          rw [PMF.toOuterMeasure_map_apply]
          rfl
      _ = _ := by rw [Cslib.BitString.uniformList_take hj]
  have hbranch : ((Cslib.BitString.uniformList L).map (g j)).toOuterMeasure F ≥
      (Prog.card : ℝ≥0∞) / 2 ^ j := by
    calc
      ((Cslib.BitString.uniformList L).map (g j)).toOuterMeasure F =
          (Cslib.BitString.uniformList L).toOuterMeasure {r | g j r ∈ F} := by
            rw [PMF.toOuterMeasure_map_apply]
            rfl
      _ ≥ (Cslib.BitString.uniformList L).toOuterMeasure
          {r | r.take j ∈ (Prog : Set (List Bool))} := by
        apply PMF.toOuterMeasure_mono
        intro r hr
        rcases hr with ⟨hr, _⟩
        rcases hProg (r.take j) hr with ⟨_, x', hx', hrun⟩
        simpa [g, Q, hrun] using hx'
      _ = (Cslib.BitString.uniformList j).toOuterMeasure (Prog : Set (List Bool)) := hprefix
      _ = ∑ p ∈ Prog, Cslib.BitString.uniformList j p :=
        PMF.toOuterMeasure_apply_finset _ _
      _ = (Prog.card : ℝ≥0∞) / 2 ^ j := by
        calc
          ∑ p ∈ Prog, Cslib.BitString.uniformList j p =
              ∑ _p ∈ Prog, (1 : ℝ≥0∞) / 2 ^ j := by
                apply Finset.sum_congr rfl
                intro p hp
                exact hmass p hp
          _ = (Prog.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ j) := by simp
          _ = (Prog.card : ℝ≥0∞) / 2 ^ j := by
            simp [div_eq_mul_inv]
  have hjlt : j < L + 1 := Nat.lt_succ_of_le (by simpa [L] using hj)
  have hindex :
      (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex (L + 1))) j =
        (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)⁻¹ := by
    rw [Cslib.ProbComp.eval_sampleBoundedIndex_lt (L + 1) j hjlt]
  have hpow0 : (2 : ℝ≥0∞) ^ j ≠ 0 := by positivity
  have hpowTop : (2 : ℝ≥0∞) ^ j ≠ ∞ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ENNReal.natCast_ne_top (2 ^ j)
  have hinv :
      ((2 : ℝ≥0∞) ^ j * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞))⁻¹ =
        ((2 : ℝ≥0∞) ^ j)⁻¹ * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)⁻¹ := by
    exact ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowTop)
  rw [hEval, PMF.toOuterMeasure_bind_apply]
  calc
    (Prog.card : ℝ≥0∞) /
        ((2 : ℝ≥0∞) ^ j * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)) =
      (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)⁻¹ *
        ((Prog.card : ℝ≥0∞) / 2 ^ j) := by
          simp only [div_eq_mul_inv]
          rw [hinv]
          ac_rfl
    _ = (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex (L + 1))) j *
          ((Prog.card : ℝ≥0∞) / 2 ^ j) := by rw [← hindex]
    _ ≤ (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex (L + 1))) j *
          ((Cslib.BitString.uniformList L).map (g j)).toOuterMeasure F := by
          gcongr
    _ ≤ ∑' k, (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex (L + 1))) k *
          ((Cslib.BitString.uniformList L).map (g k)).toOuterMeasure F :=
            le_tsum (f := fun k =>
              (Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex (L + 1))) k *
                ((Cslib.BitString.uniformList L).map (g k)).toOuterMeasure F) j

/-- Extract the exact finite image complexity at `q(|z| + n)`, transfer its upper bound to the
larger clock from `pf`, and apply the good-image hypothesis at that exact complexity. -/
private theorem good_image_complexity_bound {f : List Bool → List Bool}
    {q pf : Polynomial ℕ} {c : ℕ}
    (hsoi : ∀ x : List Bool,
      Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) +
          Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x (f x) ≤
        ((x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c : ℕ) : ℕ∞))
    (hpf : ∀ x : List Bool, (f x).length ≤ pf.eval x.length) (x : List Bool)
    (hgood : ∀ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt (q.eval (pf.eval x.length + x.length)) (f x) ≤ (s : ℕ∞) →
      2 ^ x.length ≤ 2 ^ (s + Nat.size x.length + 2) *
        {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard) :
    ∃ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) = (s : ℕ∞) ∧
      Cslib.Kolmogorov.timeBoundedAt (q.eval (pf.eval x.length + x.length)) (f x) ≤ (s : ℕ∞) ∧
      s ≤ x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c ∧
      2 ^ x.length ≤ 2 ^ (s + Nat.size x.length + 2) *
        {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := by
  let t := Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x)
  let R := x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c
  have htBound : t ≤ (R : ℕ∞) := by
    dsimp [t, R]
    exact le_self_add.trans (hsoi x)
  have htFinite : t ≠ ⊤ := by
    intro ht
    rw [ht] at htBound
    simp at htBound
  let s := t.toNat
  have hsExact : t = (s : ℕ∞) := by
    dsimp [s]
    exact (ENat.natCast_toNat htFinite).symm
  have hsBound : s ≤ R := by
    apply ENat.natCast_le_natCast.mp
    calc
      (s : ℕ∞) = t := hsExact.symm
      _ ≤ (R : ℕ∞) := htBound
  have hclock : q.eval ((f x).length + x.length) ≤
      q.eval (pf.eval x.length + x.length) := by
    apply Polynomial.monotone_eval
    exact Nat.add_le_add_right (hpf x) _
  have hslow :
      Cslib.Kolmogorov.timeBoundedAt (q.eval (pf.eval x.length + x.length)) (f x) ≤ (s : ℕ∞) := by
    rw [← hsExact]
    exact Cslib.Kolmogorov.timeBoundedAt_anti hclock
  exact ⟨s, hsExact, hslow, hsBound, hgood s hslow⟩

/-- For each length-`n` preimage, choose a conditional program that outputs it and bound its
length and contribution to the count of descriptions. -/
private theorem good_preimage_descriptions {f : List Bool → List Bool}
    {q : Polynomial ℕ} {c : ℕ}
    (hsoi : ∀ x : List Bool,
      Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) +
          Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x (f x) ≤
        ((x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c : ℕ) : ℕ∞))
    (x : List Bool) (s : ℕ)
    (hs : Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) =
      (s : ℕ∞))
    (hsBound : s ≤ x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c)
    (hgoodCount : 2 ^ x.length ≤ 2 ^ (s + Nat.size x.length + 2) *
      {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard) :
    ∃ p : List Bool → List Bool,
      ∀ x' : List Bool, x'.length = x.length → f x' = f x →
        (p x').length ≤ (lenPoly c).eval (x.length + (f x).length) ∧
        2 ^ (p x').length ≤
          2 ^ (Nat.size x.length + 2 + c + c * Nat.log 2 ((f x).length + x.length + 1)) *
            {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (p x') (f x)
          (q.eval (x.length + (f x).length)) = some x' := by
  classical
  let e := c * Nat.log 2 ((f x).length + x.length + 1) + c
  let d := Nat.size x.length + 2
  let R := x.length + e
  let E := d + e
  have hsR : s ≤ R := by
    dsimp [R, e]
    omega
  have hlog : Nat.log 2 ((f x).length + x.length + 1) ≤ (f x).length + x.length := by
    have hlt : Nat.log 2 (Nat.succ ((f x).length + x.length)) <
        Nat.succ ((f x).length + x.length) := by
      simpa using Nat.log_lt_self 2 (Nat.succ_ne_zero ((f x).length + x.length))
    simpa only [Nat.add_one] using Nat.le_of_lt_succ hlt
  have hlogMul : c * Nat.log 2 ((f x).length + x.length + 1) ≤
      c * ((f x).length + x.length) := Nat.mul_le_mul_left c hlog
  have hRLe : R ≤ (c + 1) * (x.length + (f x).length) + 2 * c := by
    dsimp [R, e]
    nlinarith [hlogMul]
  have hLenPoly : R ≤ (lenPoly c).eval (x.length + (f x).length) := by
    calc
      R ≤ (c + 1) * (x.length + (f x).length) + 2 * c := hRLe
      _ = (lenPoly c).eval (x.length + (f x).length) := by simp [lenPoly]
  have hcond (x' : List Bool) (hlen : x'.length = x.length) (hfx : f x' = f x) :
      Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x' (f x) ≤
        ((R - s : ℕ) : ℕ∞) := by
    have hsoi' := hsoi x'
    rw [hfx, hlen, hs] at hsoi'
    have hsum : (s : ℕ∞) +
        Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x' (f x) ≤
        (R : ℕ∞) := by
      simpa [R, e, Nat.add_assoc] using hsoi'
    have hsub := ENat.le_sub_of_add_le_left (a := (s : ℕ∞))
      (b := Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x' (f x))
      (c := (R : ℕ∞)) (by simp) hsum
    calc
      _ ≤ (R : ℕ∞) - (s : ℕ∞) := hsub
      _ = ((R - s : ℕ) : ℕ∞) := by rw [← ENat.natCast_sub]
  have hclock : q.eval (x.length + (f x).length) = q.eval ((f x).length + x.length) :=
    congrArg q.eval (Nat.add_comm _ _)
  have hcond' (x' : List Bool) (hlen : x'.length = x.length) (hfx : f x' = f x) :
      Cslib.Kolmogorov.condTimeBoundedAt (q.eval (x.length + (f x).length)) x' (f x) ≤
        ((R - s : ℕ) : ℕ∞) := by
    rw [hclock]
    exact hcond x' hlen hfx
  have hprog (x' : List Bool) (hlen : x'.length = x.length) (hfx : f x' = f x) :
      ∃ p : List Bool, p.length ≤ R - s ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor p (f x)
          (q.eval (x.length + (f x).length)) = some x' := by
    obtain ⟨p, hpLen, hpRun⟩ :=
      (Cslib.Kolmogorov.condTimeBoundedAt_le_natCast_iff.mp (hcond' x' hlen hfx))
    refine ⟨p, hpLen, ?_⟩
    simpa [Cslib.Kolmogorov.DescriptionMethod.condUniversalTM_runFor] using hpRun
  let p : List Bool → List Bool := fun x' =>
    if hx : x'.length = x.length ∧ f x' = f x then Classical.choose (hprog x' hx.1 hx.2)
    else []
  have hpSpec (x' : List Bool) (hlen : x'.length = x.length) (hfx : f x' = f x) :
      (p x').length ≤ R - s ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (p x') (f x)
          (q.eval (x.length + (f x).length)) = some x' := by
    dsimp [p]
    rw [dite_eq_left ⟨hlen, hfx⟩]
    exact Classical.choose_spec (hprog x' hlen hfx)
  have hLenBound (x' : List Bool) (hlen : x'.length = x.length) (hfx : f x' = f x) :
      (p x').length ≤ (lenPoly c).eval (x.length + (f x).length) :=
    (hpSpec x' hlen hfx).1.trans ((Nat.sub_le _ _).trans hLenPoly)
  have hWeightBound (x' : List Bool) (hlen : x'.length = x.length) (hfx : f x' = f x) :
      2 ^ (p x').length ≤
        2 ^ (Nat.size x.length + 2 + c + c * Nat.log 2 ((f x).length + x.length + 1)) *
          {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := by
    let m := (p x').length
    have hm : m ≤ R - s := (hpSpec x' hlen hfx).1
    have hms : m + s ≤ x.length + e := by
      calc
        m + s ≤ (R - s) + s := Nat.add_le_add_right hm s
        _ = R := Nat.sub_add_cancel hsR
        _ = x.length + e := rfl
    have hpow : 2 ^ (m + s) ≤ 2 ^ (x.length + e) :=
      Nat.pow_le_pow_right (by decide) hms
    have hgoodMul : 2 ^ (x.length + e) ≤ 2 ^ (s + d + e) *
        {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := by
      calc
        2 ^ (x.length + e) = 2 ^ x.length * 2 ^ e := by rw [Nat.pow_add]
        _ ≤ (2 ^ (s + d) * {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard) * 2 ^ e :=
          Nat.mul_le_mul_right _ hgoodCount
        _ = (2 ^ (s + d) * 2 ^ e) *
            {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := by ac_rfl
        _ = 2 ^ (s + d + e) *
            {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := by
          simp [Nat.pow_add, Nat.add_assoc, Nat.mul_assoc]
    have hcancel : 2 ^ s * 2 ^ m ≤ 2 ^ s * (2 ^ E *
        {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard) := by
      calc
        2 ^ s * 2 ^ m = 2 ^ (s + m) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ (m + s) := by rw [Nat.add_comm]
        _ ≤ 2 ^ (x.length + e) := hpow
        _ ≤ 2 ^ (s + d + e) *
            {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := hgoodMul
        _ = 2 ^ s * (2 ^ E *
            {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard) := by
          have hExp : s + d + e = s + E := by dsimp [E, d]; omega
          rw [hExp, Nat.pow_add]
          ac_rfl
    have hweight : 2 ^ m ≤ 2 ^ E *
        {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard :=
      Nat.le_of_mul_le_mul_left hcancel (by positivity : 0 < 2 ^ s)
    have hE : E = Nat.size x.length + 2 + c + c * Nat.log 2 ((f x).length + x.length + 1) := by
      dsimp [E, d, e]
      omega
    simpa [m, hE] using hweight
  exact ⟨p, fun x' hlen hfx =>
    ⟨hLenBound x' hlen hfx, hWeightBound x' hlen hfx, (hpSpec x' hlen hfx).2⟩⟩

/-- Mapping selected inputs to their programs gives a program set of equal size, since deterministic
execution makes the map injective. -/
private theorem good_preimage_program_set {f : List Bool → List Bool}
    (z : List Bool) (qClock n j : ℕ) (F : Finset (Cslib.BitString n))
    (p : List Bool → List Bool)
    (hPre : ∀ w ∈ F, f (List.ofFn w) = z)
    (hRun : ∀ w ∈ F,
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (p (List.ofFn w)) z qClock =
        some (List.ofFn w))
    (hBucket : ∀ w ∈ F, (p (List.ofFn w)).length = j) :
    ∃ Prog : Finset (List Bool),
      Prog.card = F.card ∧
      ∀ r ∈ Prog, r.length = j ∧ ∃ y : List Bool, f y = z ∧
        Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor r z qClock = some y := by
  classical
  have hinj : Set.InjOn (fun w : Cslib.BitString n => p (List.ofFn w)) (↑F : Set _) := by
    intro u hu v hv huv
    have hrunEq := congrArg (fun r =>
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor r z qClock) huv
    rw [hRun u hu, hRun v hv] at hrunEq
    have hout : List.ofFn u = List.ofFn v := Option.some.inj hrunEq
    exact List.ofFn_injective hout
  refine ⟨F.image (fun w => p (List.ofFn w)), ?_, ?_⟩
  · exact Finset.card_image_of_injOn hinj
  · intro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨hBucket w hw, List.ofFn w, hPre w hw, ?_⟩
    exact hRun w hw

/-- The heavy-length inequality bounds the reciprocal sampling denominator by the selected mass. -/
private theorem heavy_length_probability_bound (L M j a : ℕ)
    (hHeavy : 2 ^ j ≤ (L + 1) * M * a) :
    (((Cslib.Probability.dyadicSize (L + 1) * (L + 1) * M : ℕ) : ℝ≥0∞))⁻¹ ≤
      (a : ℝ≥0∞) / (2 ^ j * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)) := by
  let D := Cslib.Probability.dyadicSize (L + 1) * (L + 1) * M
  let B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ j * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)
  have hM : M ≠ 0 := by
    intro h
    simp [h] at hHeavy
  have hD : D ≠ 0 := by
    dsimp [D]
    apply Nat.mul_ne_zero
    · apply Nat.mul_ne_zero
      · exact (Cslib.Probability.dyadicSize_pos (L + 1)).ne'
      · omega
    · exact hM
  have hD' : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD
  have hDtop : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hB0 : B ≠ 0 := by
    dsimp [B]
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    · exact_mod_cast (Cslib.Probability.dyadicSize_pos (L + 1)).ne'
  have hBtop : B ≠ ⊤ := by
    dsimp [B]
    exact ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
  have hHeavyCast : (2 : ℝ≥0∞) ^ j ≤ (((L + 1) * M * a : ℕ) : ℝ≥0∞) := by
    calc
      (2 : ℝ≥0∞) ^ j = ((2 ^ j : ℕ) : ℝ≥0∞) := by norm_cast
      _ ≤ (((L + 1) * M * a : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hHeavy
  have hProduct : B ≤ (D : ℝ≥0∞) * a := by
    dsimp [B]
    calc
      (2 ^ j : ℝ≥0∞) * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞) ≤
          ((L + 1) * M * a : ℕ) * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_right hHeavyCast (by positivity)
      _ = (D : ℝ≥0∞) * a := by
        push_cast
        simp [D, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBtop)]
  rw [ENNReal.inv_mul_le_iff hD' hDtop]
  exact hProduct

/-- Let `q, c` witness symmetry of information on the pairs `(f x, x)` and let `|f x| ≤ pf(|x|)`.
If the image `z = f x` of `x` (of length `n`) is good, i.e. `K^{q(pf(n) + n)}(z) ≤ s` implies
`2^n ≤ 2^{s + size n + 2} · #f⁻¹(z)` (preimages of length `n`), then the inverter with budget
`lenPoly c` and clock `q` outputs a preimage of `z` with probability at least
`1 / (dyadicSize (L + 1) · (L + 1) · 2^{size n + 2 + c + c ⌊log₂ (N + 1)⌋})`, where
`N = |z| + n` and `L = (lenPoly c)(n + |z|)`. -/
theorem le_success_of_good {f : List Bool → List Bool}
    {q pf : Polynomial ℕ} {c : ℕ}
    (hsoi : ∀ x : List Bool,
      Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) +
          Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x (f x) ≤
        ((x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c : ℕ) : ℕ∞))
    (hpf : ∀ x : List Bool, (f x).length ≤ pf.eval x.length) (x : List Bool)
    (hgood : ∀ s : ℕ,
      Cslib.Kolmogorov.timeBoundedAt (q.eval (pf.eval x.length + x.length)) (f x) ≤ (s : ℕ∞) →
      2 ^ x.length ≤ 2 ^ (s + Nat.size x.length + 2) *
        {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard) :
    (((Cslib.Probability.dyadicSize ((lenPoly c).eval (x.length + (f x).length) + 1) *
          ((lenPoly c).eval (x.length + (f x).length) + 1) *
          2 ^ (Nat.size x.length + 2 + c + c * Nat.log 2 ((f x).length + x.length + 1)) : ℕ) :
        ℝ≥0∞))⁻¹ ≤
      (Cslib.ProbComp.eval (soiInverter (lenPoly c) q x.length (f x))).toOuterMeasure
        {x' | f x' = f x} := by
  classical
  let n := x.length
  let z := f x
  let L := (lenPoly c).eval (n + z.length)
  let E := Nat.size n + 2 + c + c * Nat.log 2 (z.length + n + 1)
  let M := 2 ^ E
  obtain ⟨s, hsExact, hsSlow, hsBound, hgoodCount⟩ :=
    good_image_complexity_bound hsoi hpf x hgood
  obtain ⟨p, hp⟩ :=
    good_preimage_descriptions hsoi x s hsExact hsBound hgoodCount
  let F : Finset (Cslib.BitString n) :=
    Finset.univ.filter fun w => f (List.ofFn w) = z
  let G : Finset (List Bool) := F.image List.ofFn
  have hG : {y : List Bool | y.length = n ∧ f y = z} = (G : Set (List Bool)) := by
    ext y
    constructor
    · intro hy
      apply Finset.mem_image.mpr
      refine ⟨Cslib.BitString.ofList n y, ?_, Cslib.BitString.ofFn_ofList hy.1⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [Cslib.BitString.ofFn_ofList hy.1] using hy.2⟩
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨w, hw, hwy⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hw⟩
      constructor
      · rw [← hwy]
        simp
      · rw [← hwy]
        exact hw
  have hGcard : G.card = F.card := by
    dsimp [G]
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    exact List.ofFn_injective huv
  have hcardF : {y : List Bool | y.length = n ∧ f y = z}.ncard = F.card := by
    calc
      _ = (G : Set (List Bool)).ncard := congrArg Set.ncard hG
      _ = G.card := Set.ncard_coe_finset G
      _ = F.card := hGcard
  have hF : F.Nonempty := by
    refine ⟨Cslib.BitString.ofList n x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Cslib.BitString.ofFn_ofList rfl]
  have hLen : ∀ w ∈ F, (p (List.ofFn w)).length ≤ L := by
    intro w hw
    have hwLen : (List.ofFn w).length = n := by simp
    have hwMap := (Finset.mem_filter.mp hw).2
    exact (hp (List.ofFn w) hwLen (by simpa [z] using hwMap)).1
  have hWeight : ∀ w ∈ F, 2 ^ (p (List.ofFn w)).length ≤ M * F.card := by
    intro w hw
    have hwLen : (List.ofFn w).length = n := by simp
    have hwMap := (Finset.mem_filter.mp hw).2
    have h := (hp (List.ofFn w) hwLen (by simpa [z] using hwMap)).2.1
    rw [hcardF] at h
    simpa [M, E, n, z] using h
  obtain ⟨j, hj, hHeavy⟩ :=
    exists_heavy_length F hF (fun w => (p (List.ofFn w)).length) L M hLen hWeight
  let A := F.filter fun w => (p (List.ofFn w)).length = j
  have hPre : ∀ w ∈ A, f (List.ofFn w) = z := by
    intro w hw
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have hRun : ∀ w ∈ A,
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor (p (List.ofFn w)) z
        (q.eval (n + z.length)) = some (List.ofFn w) := by
    intro w hw
    have hwF := (Finset.mem_filter.mp hw).1
    have hwLen : (List.ofFn w).length = n := by simp
    have hwMap := (Finset.mem_filter.mp hwF).2
    exact (hp (List.ofFn w) hwLen (by simpa [z] using hwMap)).2.2
  have hBucket : ∀ w ∈ A, (p (List.ofFn w)).length = j := by
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  obtain ⟨Prog, hcardProg, hProg⟩ :=
    good_preimage_program_set z (q.eval (n + z.length)) n j A p hPre hRun hBucket
  have hProg' : ∀ r ∈ Prog, r.length = j ∧ ∃ y' ∈ {y' | f y' = z},
      Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor r z
        (q.eval (n + z.length)) = some y' := by
    intro r hr
    obtain ⟨hrLen, y', hy, hrun⟩ := hProg r hr
    exact ⟨hrLen, y', by simpa [z] using hy, hrun⟩
  have hmass := le_eval_soiInverter (lenPoly c) q n z {y' | f y' = z} j
    (by simpa [L] using hj) Prog hProg'
  have hfrac := heavy_length_probability_bound L M j A.card hHeavy
  have hmass' : (A.card : ℝ≥0∞) /
      (2 ^ j * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)) ≤
        (Cslib.ProbComp.eval (soiInverter (lenPoly c) q n z)).toOuterMeasure
          {y' | f y' = z} := by
    simpa [hcardProg] using hmass
  have hfrac' :
      (((Cslib.Probability.dyadicSize (L + 1) * (L + 1) * M : ℕ) : ℝ≥0∞))⁻¹ ≤
        (A.card : ℝ≥0∞) /
          (2 ^ j * (Cslib.Probability.dyadicSize (L + 1) : ℝ≥0∞)) := by
    simpa using hfrac
  simpa [L, M, E, n, z] using hfrac'.trans hmass'

/-- Symmetry of information and an output-length bound give polynomial pointwise success for every
input whose image has enough complexity relative to its preimage count. -/
private theorem soiInverter_success_on_good_inputs
    {f : List Bool → List Bool} (q pf : Polynomial ℕ) (c : ℕ)
    (hsoi : ∀ x : List Bool,
      Cslib.Kolmogorov.timeBoundedAt (q.eval ((f x).length + x.length)) (f x) +
          Cslib.Kolmogorov.condTimeBoundedAt (q.eval ((f x).length + x.length)) x (f x) ≤
        ((x.length + c * Nat.log 2 ((f x).length + x.length + 1) + c : ℕ) : ℕ∞))
    (hpf : ∀ x : List Bool, (f x).length ≤ pf.eval x.length) :
    ∃ (Lp Rp : Polynomial ℕ), (∀ n, 0 < Rp.eval n) ∧ ∀ n : ℕ, ∀ x : List Bool,
      x.length = n →
      (∀ s : ℕ,
        Cslib.Kolmogorov.timeBoundedAt (q.eval (pf.eval n + n)) (f x) ≤ (s : ℕ∞) →
        2 ^ n ≤ 2 ^ (s + Nat.size n + 2) *
          {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard) →
      (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ ≤
        (Cslib.ProbComp.eval (soiInverter Lp q n (f x))).toOuterMeasure
          {x' | f x' = f x} := by
  let S : Polynomial ℕ := pf + Polynomial.X
  let Lmax : Polynomial ℕ := (lenPoly c).comp S
  let B : Polynomial ℕ := S + Polynomial.C 1
  let Lp : Polynomial ℕ := lenPoly c
  let Rp : Polynomial ℕ :=
    Polynomial.C 2 * (Lmax + Polynomial.C 2) * (Lmax + Polynomial.C 1) *
      Polynomial.C 4 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) *
        Polynomial.C (2 ^ c) * B ^ c
  refine ⟨Lp, Rp, ?_, ?_⟩
  · intro n
    simp [Rp, Lmax, B, S, Polynomial.eval_comp]
  · intro n x hxn hgood
    have hfxLen : (f x).length ≤ pf.eval n := by
      simpa [hxn] using hpf x
    have hN : (f x).length + x.length ≤ pf.eval n + n := by
      rw [hxn]
      exact Nat.add_le_add hfxLen le_rfl
    let L := (lenPoly c).eval (x.length + (f x).length)
    let D := Cslib.Probability.dyadicSize (L + 1) * (L + 1) *
      2 ^ (Nat.size x.length + 2 + c + c *
        Nat.log 2 ((f x).length + x.length + 1))
    have harg : x.length + (f x).length ≤ pf.eval n + n := by
      rw [hxn]
      calc
        n + (f x).length ≤ n + pf.eval n := Nat.add_le_add_left hfxLen n
        _ = pf.eval n + n := Nat.add_comm _ _
    have hL : L ≤ Lmax.eval n := by
      dsimp [L]
      have hmono := (lenPoly c).monotone_eval harg
      simpa [Lmax, S, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hmono
    have hgoodx : ∀ s : ℕ,
        Cslib.Kolmogorov.timeBoundedAt (q.eval (pf.eval x.length + x.length)) (f x) ≤
          (s : ℕ∞) →
        2 ^ x.length ≤ 2 ^ (s + Nat.size x.length + 2) *
          {x' : List Bool | x'.length = x.length ∧ f x' = f x}.ncard := by
      intro s hs
      have h := hgood s (by simpa [hxn] using hs)
      simpa [hxn] using h
    have hsuccess := le_success_of_good (f := f) (q := q) (pf := pf) (c := c)
      hsoi hpf x hgoodx
    have hsize : 2 ^ Nat.size x.length ≤ 2 * n + 1 := by
      rw [hxn]
      by_cases hn : n = 0
      · simp [hn]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hsizepos : 0 < Nat.size n := Nat.size_pos.mpr hnpos
        have hpow : 2 ^ (Nat.size n - 1) ≤ n :=
          Nat.lt_size.mp (Nat.sub_lt hsizepos (by decide))
        have hsizeeq : Nat.size n = Nat.size n - 1 + 1 := by omega
        rw [hsizeeq, pow_succ]
        omega
    have hlogbase :
        2 ^ Nat.log 2 ((f x).length + x.length + 1) ≤
          pf.eval n + n + 1 := by
      calc
        2 ^ Nat.log 2 ((f x).length + x.length + 1) ≤
            (f x).length + x.length + 1 :=
          Nat.pow_log_le_self 2 (by omega)
        _ ≤ pf.eval n + n + 1 := Nat.add_le_add_right hN 1
    have hlogpow :
        2 ^ (c * Nat.log 2 ((f x).length + x.length + 1)) ≤
          (pf.eval n + n + 1) ^ c := by
      calc
        2 ^ (c * Nat.log 2 ((f x).length + x.length + 1)) =
            (2 ^ Nat.log 2 ((f x).length + x.length + 1)) ^ c := by
          rw [Nat.mul_comm, ← Nat.pow_mul]
        _ ≤ (pf.eval n + n + 1) ^ c := Nat.pow_le_pow_left hlogbase c
    have hexp :
        2 ^ (Nat.size x.length + 2 + c + c *
          Nat.log 2 ((f x).length + x.length + 1)) =
        2 ^ Nat.size x.length * (4 * (2 ^ c *
          2 ^ (c * Nat.log 2 ((f x).length + x.length + 1)))) := by
      calc
        _ = 2 ^ Nat.size x.length * 2 ^ (2 + c +
            c * Nat.log 2 ((f x).length + x.length + 1)) := by
          rw [show Nat.size x.length + 2 + c + c *
              Nat.log 2 ((f x).length + x.length + 1) =
              Nat.size x.length + (2 + c +
                c * Nat.log 2 ((f x).length + x.length + 1)) by omega,
            Nat.pow_add]
        _ = 2 ^ Nat.size x.length *
            (2 ^ 2 * 2 ^ (c + c * Nat.log 2 ((f x).length + x.length + 1))) := by
          rw [show 2 + c + c * Nat.log 2 ((f x).length + x.length + 1) =
              2 + (c + c * Nat.log 2 ((f x).length + x.length + 1)) by omega,
            Nat.pow_add]
        _ = 2 ^ Nat.size x.length * (4 * (2 ^ c *
            2 ^ (c * Nat.log 2 ((f x).length + x.length + 1)))) := by
          rw [Nat.pow_add]
          norm_num
    have hpow :
        2 ^ (Nat.size x.length + 2 + c + c *
          Nat.log 2 ((f x).length + x.length + 1)) ≤
        4 * (2 * n + 1) * 2 ^ c * (pf.eval n + n + 1) ^ c := by
      calc
        _ = 2 ^ Nat.size x.length * (4 * (2 ^ c *
            2 ^ (c * Nat.log 2 ((f x).length + x.length + 1)))) := hexp
        _ ≤ 2 ^ Nat.size x.length * (4 * (2 ^ c * (pf.eval n + n + 1) ^ c)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlogpow))
        _ ≤ (2 * n + 1) * (4 * (2 ^ c * (pf.eval n + n + 1) ^ c)) :=
          Nat.mul_le_mul_right _ hsize
        _ = 4 * (2 * n + 1) * 2 ^ c * (pf.eval n + n + 1) ^ c := by ring
    have hdyadic : Cslib.Probability.dyadicSize (L + 1) ≤
        2 * (Lmax.eval n + 2) := by
      calc
        _ ≤ 2 * (L + 2) := Cslib.Probability.dyadicSize_le (L + 1)
        _ ≤ 2 * (Lmax.eval n + 2) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_right hL 2)
    have hLplus : L + 1 ≤ Lmax.eval n + 1 := Nat.add_le_add_right hL 1
    have hD : D ≤ Rp.eval n := by
      calc
        D ≤ (2 * (Lmax.eval n + 2)) * (Lmax.eval n + 1) *
            (4 * (2 * n + 1) * 2 ^ c * (pf.eval n + n + 1) ^ c) := by
          dsimp [D]
          exact Nat.mul_le_mul (Nat.mul_le_mul hdyadic hLplus) hpow
        _ = Rp.eval n := by
          simp [Rp, Lmax, B, S, Polynomial.eval_comp]
          ring
    have hsuccess' : ((D : ℕ) : ℝ≥0∞)⁻¹ ≤
        (Cslib.ProbComp.eval (soiInverter Lp q n (f x))).toOuterMeasure
          {x' | f x' = f x} := by
      simpa [D, L, Lp, hxn] using hsuccess
    have hinv : (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ ≤ ((D : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_le_inv]
      exact_mod_cast hD
    exact hinv.trans hsuccess'

/-- Averaging pointwise success over the good inputs gives an inverse-polynomial success bound. -/
private theorem soiInverter_average_success_of_good_inputs
    {f : List Bool → List Bool} (Lp Qp Rp : Polynomial ℕ) (T : ℕ → ℕ)
    (hRp : ∀ n, 0 < Rp.eval n)
    (hpoint : ∀ n : ℕ, ∀ x : List Bool, x.length = n →
      (∀ s : ℕ,
        Cslib.Kolmogorov.timeBoundedAt (T n) (f x) ≤ (s : ℕ∞) →
        2 ^ n ≤ 2 ^ (s + Nat.size n + 2) *
          {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard) →
      (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ ≤
        (Cslib.ProbComp.eval (soiInverter Lp Qp n (f x))).toOuterMeasure
          {x' | f x' = f x}) :
    ∀ n : ℕ,
      (((2 * Rp.eval n : ℕ) : ℝ≥0))⁻¹ ≤
        Cslib.Crypto.Game.succProbability
          (Cslib.ProbComp.eval (Cslib.Crypto.inversionGame f (soiInverter Lp Qp) n)) := by
  classical
  intro n
  let badPred : List Bool → Prop := fun x => ∃ s : ℕ,
    Cslib.Kolmogorov.timeBoundedAt (T n) (f x) ≤ (s : ℕ∞) ∧
      2 ^ (s + Nat.size n + 2) *
          {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard < 2 ^ n
  let goodPred : List Bool → Prop := fun x => ∀ s : ℕ,
    Cslib.Kolmogorov.timeBoundedAt (T n) (f x) ≤ (s : ℕ∞) →
      2 ^ n ≤ 2 ^ (s + Nat.size n + 2) *
        {x' : List Bool | x'.length = n ∧ f x' = f x}.ncard
  let bad : Set (List Bool) := {x | x.length = n ∧ badPred x}
  let good : Set (List Bool) := {x | x.length = n ∧ goodPred x}
  let words := Cslib.BitString.wordsOfLength n
  let badWords := words.filter badPred
  let goodWords := words.filter goodPred
  have hgood_iff (x : List Bool) : goodPred x ↔ ¬ badPred x := by
    constructor
    · intro hg ⟨s, hK, hlt⟩
      exact (Nat.not_lt_of_ge (hg s hK)) hlt
    · intro hnot s hK
      by_contra hle
      exact hnot ⟨s, hK, Nat.lt_of_not_ge hle⟩
  have hbad_bound : 2 * bad.ncard ≤ 2 ^ n := by
    simpa only [bad, badPred] using two_mul_ncard_bad_le f (T n) n
  have hbadWords_set : (badWords : Set (List Bool)) = bad := by
    ext x
    simp [badWords, words, bad, badPred, Cslib.BitString.mem_wordsOfLength]
  have hgoodWords_set : (goodWords : Set (List Bool)) = good := by
    ext x
    simp [goodWords, words, good, goodPred, Cslib.BitString.mem_wordsOfLength]
  have hbad_card : bad.ncard = badWords.card := by
    calc
      bad.ncard = (badWords : Set (List Bool)).ncard := by rw [hbadWords_set]
      _ = badWords.card := Set.ncard_coe_finset badWords
  have hgood_card : good.ncard = goodWords.card := by
    calc
      good.ncard = (goodWords : Set (List Bool)).ncard := by rw [hgoodWords_set]
      _ = goodWords.card := Set.ncard_coe_finset goodWords
  have hpartition : badWords.card + goodWords.card = words.card := by
    simpa only [badWords, goodWords, hgood_iff] using
      (Finset.card_filter_add_card_filter_not (s := words) badPred)
  have htotal_card : bad.ncard + good.ncard = 2 ^ n := by
    calc
      bad.ncard + good.ncard = badWords.card + goodWords.card := by rw [hbad_card, hgood_card]
      _ = words.card := hpartition
      _ = 2 ^ n := Cslib.BitString.card_wordsOfLength n
  have hgood_card_lower : 2 ^ n ≤ 2 * goodWords.card := by
    rw [← hgood_card]
    omega
  let μ : PMF (List Bool) := Cslib.BitString.uniformList n
  let ν : PMF Bool := Cslib.ProbComp.eval
    (Cslib.Crypto.inversionGame f (soiInverter Lp Qp) n)
  let p : List Bool → ℝ≥0∞ := fun x =>
    (Cslib.ProbComp.eval (soiInverter Lp Qp n (f x))).toOuterMeasure
      {x' | f x' = f x}
  have hν : ν = μ.bind fun x =>
      PMF.map (fun x' => f x' == f x)
        (Cslib.ProbComp.eval (soiInverter Lp Qp n (f x))) := by
    simp only [ν, μ, Cslib.Crypto.inversionGame, Cslib.ProbComp.eval_inversionExperiment,
      Cslib.BitString.eval_sampleList, Cslib.Crypto.inversionExperiment_eq_bind_map]
  have hmass_eq : ν.toOuterMeasure {true} = ∑' x, μ x * p x := by
    rw [hν, PMF.toOuterMeasure_bind_apply]
    apply tsum_congr
    intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun x' => f x' == f x) ⁻¹' ({true} : Set Bool) =
        {x' | f x' = f x} := by
      ext x'
      change (f x' == f x) = true ↔ f x' = f x
      exact beq_iff_eq
    rw [hpre]
  have hμ_mass (x : List Bool) (hx : x.length = n) :
      μ x = 1 / (2 ^ n : ℝ≥0∞) := by
    have hmap := Cslib.BitString.uniformList_map_apply id n x
    simp only [PMF.map_id, id_eq] at hmap
    have hcount :
        (Finset.univ.filter fun r : Fin n → Bool => List.ofFn r = x).card = 1 := by
      apply Finset.card_eq_one.mpr
      let w : Fin n → Bool := fun i => x.get (Fin.cast hx.symm i)
      have hw : List.ofFn w = x := by
        change List.ofFn (fun i : Fin n => x.get (Fin.cast hx.symm i)) = x
        rw [← List.ofFn_congr hx x.get]
        exact List.ofFn_get x
      refine ⟨w, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        apply List.ofFn_injective
        rw [hr, hw]
      · intro hr
        rw [hr]
        exact hw
    rw [hmap, hcount]
    simp
  have hpoint_good (x : List Bool) (hx : x ∈ goodWords) :
      (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ ≤ p x := by
    have hmem := Finset.mem_filter.mp hx
    have hxlen : x.length = n := by
      simpa [words, Cslib.BitString.mem_wordsOfLength] using hmem.1
    have hgood : goodPred x := hmem.2
    simpa [p] using hpoint n x hxlen hgood
  have hterm (x : List Bool) (hx : x ∈ goodWords) :
      (1 / (2 ^ n : ℝ≥0∞)) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ ≤ μ x * p x := by
    have hmem := Finset.mem_filter.mp hx
    have hxlen : x.length = n := by
      simpa [words, Cslib.BitString.mem_wordsOfLength] using hmem.1
    calc
      _ = μ x * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ := by rw [hμ_mass x hxlen]
      _ ≤ μ x * p x := by gcongr; exact hpoint_good x hx
  have hsum_lower :
      (goodWords.card : ℝ≥0∞) *
          ((1 / (2 ^ n : ℝ≥0∞)) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹) ≤
        ∑ x ∈ goodWords, μ x * p x := by
    calc
      _ = ∑ x ∈ goodWords,
          (1 / (2 ^ n : ℝ≥0∞)) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ := by simp
      _ ≤ ∑ x ∈ goodWords, μ x * p x := by
        apply Finset.sum_le_sum
        intro x hx
        exact hterm x hx
  have hpow_ne_zero : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have hpow_ne_top : (2 ^ n : ℝ≥0∞) ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hgood_card_cast : (2 ^ n : ℝ≥0∞) ≤ 2 * (goodWords.card : ℝ≥0∞) := by
    exact_mod_cast hgood_card_lower
  have hhalf_le_card_div : (1 / 2 : ℝ≥0∞) ≤
      (goodWords.card : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top)]
    have hmul := (ENNReal.inv_mul_le_iff (x := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)).2
      hgood_card_cast
    simpa only [one_div] using hmul
  have hdenom : ((2 * Rp.eval n : ℕ) : ℝ≥0∞)⁻¹ =
      (1 / 2 : ℝ≥0∞) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ := by
    have hR_ne_zero : ((Rp.eval n : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hRp n))
    have hR_ne_top : ((Rp.eval n : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inr hR_ne_top) (Or.inr hR_ne_zero)]
    norm_num [one_div]
  have hnumeric : ((2 * Rp.eval n : ℕ) : ℝ≥0∞)⁻¹ ≤
      (goodWords.card : ℝ≥0∞) *
        ((1 / (2 ^ n : ℝ≥0∞)) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹) := by
    calc
      _ = (1 / 2 : ℝ≥0∞) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ := hdenom
      _ ≤ ((goodWords.card : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)) *
            (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹ := by gcongr
      _ = _ := by simp [div_eq_mul_inv, mul_assoc]
  have hmass : ((2 * Rp.eval n : ℕ) : ℝ≥0∞)⁻¹ ≤ ν.toOuterMeasure {true} := by
    calc
      _ ≤ (goodWords.card : ℝ≥0∞) *
          ((1 / (2 ^ n : ℝ≥0∞)) * (((Rp.eval n : ℕ) : ℝ≥0∞))⁻¹) := hnumeric
      _ ≤ ∑ x ∈ goodWords, μ x * p x := hsum_lower
      _ ≤ ∑' x, μ x * p x := sum_le_tsum goodWords
      _ = ν.toOuterMeasure {true} := hmass_eq.symm
  have hmass_true : ((2 * Rp.eval n : ℕ) : ℝ≥0∞)⁻¹ ≤ ν true := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using hmass
  have htoNNReal := ENNReal.toNNReal_mono (ν.apply_ne_top true) hmass_true
  simpa only [ν, Cslib.Crypto.Game.succProbability, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast] using htoNNReal

/-- Under `PolySoI`, for every polynomial-time `f` there are polynomials `Lp, Qp, Pp` with
`Pp(n) > 0` such that the program-guessing inverter inverts `f` with probability at least
`1 / Pp(n)` at every input length `n`. -/
theorem le_succProbability_soiInverter (h : Cslib.Kolmogorov.PolySoI)
    {f : List Bool → List Bool}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits) :
    ∃ (Lp Qp Pp : Polynomial ℕ), (∀ n, 0 < Pp.eval n) ∧ ∀ n : ℕ,
      (((Pp.eval n : ℕ) : ℝ≥0))⁻¹ ≤
        Cslib.Crypto.Game.succProbability
          (Cslib.ProbComp.eval (Cslib.Crypto.inversionGame f (soiInverter Lp Qp) n)) := by
  obtain ⟨q, c, hsoi⟩ := exists_image_soi_le h hf
  obtain ⟨pf, hpf⟩ := hf.exists_polynomial_eval_length_le Polynomial.X
  have hpf' : ∀ x : List Bool, (f x).length ≤ pf.eval x.length := by
    intro x
    simpa only [Polynomial.eval_X, Turing.MultiTapeTM.encBits_apply] using hpf x
  obtain ⟨Lp, Rp, hRp, hpoint⟩ :=
    soiInverter_success_on_good_inputs q pf c hsoi hpf'
  let Pp : Polynomial ℕ := Polynomial.C 2 * Rp
  refine ⟨Lp, q, Pp, ?_, ?_⟩
  · intro n
    simp only [Pp, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_pos (by decide) (hRp n)
  · intro n
    have hbound := soiInverter_average_success_of_good_inputs
      (f := f) Lp q Rp (fun n => q.eval (pf.eval n + n)) hRp
      (by
        intro n x hx hgood
        exact hpoint n x hx hgood) n
    simpa only [Pp, Polynomial.eval_mul, Polynomial.eval_C] using hbound

end Cslib.Crypto.SoIInv

namespace Cslib.Crypto

/-- If polynomial-time symmetry of information holds, no function is one-way. -/
theorem not_oneWay_of_polySoI (h : Cslib.Kolmogorov.PolySoI)
    (f : List Bool → List Bool) : ¬ Cslib.Crypto.OneWay f := by
  intro hOW
  obtain ⟨Lp, Qp, Pp, hPp, hsuccess⟩ :=
    Cslib.Crypto.SoIInv.le_succProbability_soiInverter h hOW.polyTime
  let P : ℕ → ℝ≥0 := fun n => ((Pp.eval n : ℕ) : ℝ≥0)
  let ε : ℕ → ℝ≥0 := fun n =>
    Cslib.Crypto.Game.succProbability
      (Cslib.ProbComp.eval (Cslib.Crypto.inversionGame f
        (Cslib.Crypto.SoIInv.soiInverter Lp Qp) n))
  have hPbound : Cslib.Crypto.PolynomiallyBoundedNNReal P := by
    refine ⟨fun n => Pp.eval n, Cslib.PolynomiallyBounded.polynomial_eval Pp, ?_⟩
    intro n
    rfl
  have hPpos : ∀ n, 0 < P n := by
    intro n
    change (0 : ℝ≥0) < ((Pp.eval n : ℕ) : ℝ≥0)
    exact_mod_cast hPp n
  have hsuccess' : ∀ n, (P n)⁻¹ ≤ ε n := by
    intro n
    simpa [P, ε] using hsuccess n
  have hε : Cslib.Crypto.Negligible ε :=
    hOW.inversion_negligible (Cslib.Crypto.SoIInv.soiInverter Lp Qp)
      (Cslib.Crypto.SoIInv.isPPT_soiInverter Lp Qp)
  have hfrequent : ∃ᶠ n in Filter.atTop, 0 < P n ∧ (P n)⁻¹ ≤ ε n :=
    Filter.Frequently.of_forall fun n => ⟨hPpos n, hsuccess' n⟩
  exact Cslib.Crypto.not_negligible_of_frequently_inv_le hPbound hfrequent hε

/-- If polynomial-time symmetry of information holds, no function is weakly one-way. -/
theorem not_exists_weakOneWay_of_polySoI (h : Cslib.Kolmogorov.PolySoI) :
    ¬ ∃ f : List Bool → List Bool, Cslib.Crypto.WeakOneWay f := by
  rintro ⟨f, hf⟩
  obtain ⟨F, hF⟩ := Cslib.Crypto.exists_oneWay_of_exists_weakOneWay ⟨f, hf⟩
  exact not_oneWay_of_polySoI h F hF

end Cslib.Crypto
