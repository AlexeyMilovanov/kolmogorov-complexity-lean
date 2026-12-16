/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Reconstruction
public import KolmogorovFrontier.RandomStringsOracle.Derandomization.SmallBiasCode
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Card.Arithmetic
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Computability.Primrec.List
import CslibFrontier.Foundations.Data.BitString.Primrec
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec

/-!
# Nisan–Wigderson reconstruction in description-length form

If a test computable from an advice word `w` distinguishes the Nisan–Wigderson generator built
from the small-bias codeword of a string `z`, then `z` has a short description relative to `w`:
the reconstruction of the generator, a sign, and the index of `z` in the list of messages whose
codeword agrees with the reconstructed predictor.

## Main definitions

* `Cslib.Kolmogorov.nwBlock`, `Cslib.Kolmogorov.nwArity`, `Cslib.Kolmogorov.nwSeed`,
  `Cslib.Kolmogorov.nwMasks`, `Cslib.Kolmogorov.nwDesign`: the design family, fixed before the
  constant of the compression theorem.

## Main results

* `Cslib.Kolmogorov.exists_reconstruction_card_agree`: reconstruction in counting form.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_ecomplexity_le_of_generator_distinguished`: the
  compression theorem.
-/

@[expose] public section

namespace Cslib.Crypto.PRG.NisanWigderson

private def natCard_reconstruction_le_data {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (i : Fin m) :=
  ((j : Fin i) → (D.overlap i (Fin.castLE i.isLt.le j) → Bool) → Bool) ×
    Bool × ({j : Fin m // i < j} → Bool)

private def natCard_reconstruction_le_equiv {ℓ n a m : ℕ} (D : Design ℓ n a m) :
    Reconstruction D ≃ Sigma (natCard_reconstruction_le_data D) where
  toFun R := ⟨R.pos, (R.table, R.bit, R.tail)⟩
  invFun R := ⟨R.1, R.2.1, R.2.2.1, R.2.2.2⟩
  left_inv R := by cases R; rfl
  right_inv R := by cases R; rfl

private theorem natCard_reconstruction_le_data_card {ℓ n a m : ℕ}
    (D : Design ℓ n a m) (i : Fin m) :
    Nat.card (natCard_reconstruction_le_data D i) = 2 ^ reconstructionBits D i := by
  classical
  have htail : Fintype.card {j : Fin m // i < j} = m - (i : ℕ) - 1 := by
    have h := Fintype.card_coe (Finset.Ioi i)
    have hcard : Fintype.card {j : Fin m // i < j} = m - 1 - (i : ℕ) := by
      simpa [Finset.mem_Ioi] using h
    omega
  have hpow : 2 * 2 ^ (m - (i : ℕ) - 1) = 2 ^ (m - (i : ℕ)) := by
    calc
      2 * 2 ^ (m - (i : ℕ) - 1) = 2 ^ (m - (i : ℕ) - 1) * 2 := by omega
      _ = 2 ^ (m - (i : ℕ) - 1 + 1) := by rw [pow_succ]
      _ = 2 ^ (m - (i : ℕ)) := by congr 2; omega
  simp [natCard_reconstruction_le_data, reconstructionBits, Nat.card_eq_fintype_card,
    htail, Finset.prod_pow_eq_pow_sum, hpow, ← pow_add]

/-- There are finitely many reconstructions for a design. -/
theorem finite_reconstruction {ℓ n a m : ℕ} (D : Design ℓ n a m) :
    Finite (Reconstruction D) := by
  classical
  let Fiber : (i : Fin m) → Type := fun i =>
    ((j : Fin i) → (D.overlap i (Fin.castLE i.isLt.le j) → Bool) → Bool) ×
      (Bool × ({j : Fin m // i < j} → Bool))
  have hFiber : ∀ i, Finite (Fiber i) := by
    intro i
    dsimp [Fiber]
    infer_instance
  let _ : ∀ i, Finite (Fiber i) := hFiber
  have : Finite (Σ i, Fiber i) := inferInstance
  apply Finite.of_injective (β := Σ i : Fin m, Fiber i) (fun R : Reconstruction D =>
    ⟨R.pos, (R.table, R.bit, R.tail)⟩)
  intro R S h
  cases R with
  | mk rpos rtable rbit rtail =>
    cases S with
    | mk spos stable sbit stail =>
      dsimp [Fiber] at h
      rcases Sigma.mk.inj_iff.mp h with ⟨hpos, hdata⟩
      cases hpos
      have hdata : (rtable, rbit, rtail) = (stable, sbit, stail) := eq_of_heq hdata
      rcases Prod.mk.inj hdata with ⟨htable, hbitTail⟩
      rcases Prod.mk.inj hbitTail with ⟨hbit, htail⟩
      cases htable
      cases hbit
      cases htail
      rfl

/-- There are at most `m 2 ^ (m 2 ^ a)` reconstructions for a design with `m` outputs and overlap
`a`: a position and at most `m 2 ^ a` bits. -/
theorem natCard_reconstruction_le {ℓ n a m : ℕ} (D : Design ℓ n a m) :
    Nat.card (Reconstruction D) ≤ m * 2 ^ (m * 2 ^ a) := by
  classical
  let _ : ∀ i : Fin m, Finite (natCard_reconstruction_le_data D i) := fun i => by
    let _ : Fintype (natCard_reconstruction_le_data D i) := by
      unfold natCard_reconstruction_le_data
      infer_instance
    exact Finite.of_fintype _
  rw [Nat.card_congr (natCard_reconstruction_le_equiv D), Nat.card_sigma]
  calc
    ∑ i : Fin m, Nat.card (natCard_reconstruction_le_data D i) =
        ∑ i : Fin m, 2 ^ reconstructionBits D i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact natCard_reconstruction_le_data_card D i
    _ ≤ ∑ _i : Fin m, 2 ^ (m * 2 ^ a) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.pow_le_pow_right two_pos (reconstructionBits_le D i)
    _ = m * 2 ^ (m * 2 ^ a) := by simp

end Cslib.Crypto.PRG.NisanWigderson

namespace Cslib.Kolmogorov

open DescriptionMethod BitString Cslib.Crypto.PRG.NisanWigderson

variable {U : DescriptionMethod (List Bool)}

/-- The block size of the design: the number of input bits of the codeword `sbCode N κ z`. -/
abbrev nwBlock (N κ : ℕ) : ℕ := 2 * smallBiasDegree N κ

/-- The parameter `t = ⌈h / 8⌉` of the design, `h` the block size; the overlap is `t - 1`. -/
def nwArity (N κ : ℕ) : ℕ := (nwBlock N κ + 7) / 8

/-- The seed length of the design: `(2 ^ 17 + 1) t`. -/
def nwSeed (N κ : ℕ) : ℕ := (2 ^ 17 + 1) * nwArity N κ

/-- The masks of the greedy design with seed length `nwSeed`, block size `nwBlock` and overlap
`nwArity - 1`. -/
def nwMasks (N κ : ℕ) : List (List Bool) :=
  greedyMasks (nwSeed N κ) (nwBlock N κ) (nwArity N κ - 1)

/-- The design of the first `M` masks of `nwMasks N κ`. -/
def nwDesign (N κ M : ℕ) (h : M ≤ (nwMasks N κ).length) :
    Design (nwSeed N κ) (nwBlock N κ) (nwArity N κ - 1) M :=
  Design.greedy _ _ _ M h

/-- Node 9.3.3 (reconstruction, counting form). If a test distinguishes the generator of the design
`D` built from `f` from the uniform distribution with gap `η`, then some reconstruction, up to a
sign, agrees with `f` on at least a `1/2 + η/m` fraction of the inputs. -/
theorem exists_reconstruction_card_agree {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) (test : BitString m → Bool) (hm : 0 < m) {η : ℝ}
    (hη : η ≤ |((Finset.univ.filter fun s : BitString ℓ =>
        test (generator D f s) = true).card : ℝ) / 2 ^ ℓ -
      ((Finset.univ.filter fun r : BitString m => test r = true).card : ℝ) / 2 ^ m|) :
    ∃ (ρ : Reconstruction D) (e : Bool), (1 / 2 + η / m) * 2 ^ n ≤
      ((Finset.univ.filter fun x : BitString n =>
        Bool.xor e (ρ.guess test x) = f x).card : ℝ) := by
  let gap : ℝ :=
    ((generator D f).realExperiment (fun y => PMF.pure (test y)) true).toReal -
      (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal
  let testComp : BitString m → Bool := fun y => !test y
  have hηAdv : η ≤ (generator D f).advantage (fun y => PMF.pure (test y)) := by
    rw [Cslib.Crypto.PRG.Generator.advantage_pure_eq]
    exact hη
  have hηGap : η ≤ |gap| := by
    simpa [gap, Cslib.Crypto.PRG.Generator.advantage] using hηAdv
  have hcompGap :
      ((generator D f).realExperiment (fun y => PMF.pure (testComp y)) true).toReal -
          (Cslib.Crypto.PRG.Generator.idealExperiment
            (fun y => PMF.pure (testComp y)) true).toReal = -gap := by
    dsimp [testComp, gap]
    simp only [Cslib.Crypto.PRG.Generator.toReal_realExperiment_pure,
      Cslib.Crypto.PRG.Generator.toReal_idealExperiment_pure]
    have hgen :
        (Finset.dens {s : BitString ℓ | test (generator D f s) = true} : ℝ) +
          Finset.dens {s : BitString ℓ | test (generator D f s) = false} = 1 := by
      norm_cast
      simpa using Finset.dens_filter_add_dens_filter_not_eq_dens (s := Finset.univ)
        (fun s : BitString ℓ => test (generator D f s) = true)
    have hideal :
        (Finset.dens {r : BitString m | test r = true} : ℝ) +
          Finset.dens {r : BitString m | test r = false} = 1 := by
      norm_cast
      simpa using Finset.dens_filter_add_dens_filter_not_eq_dens (s := Finset.univ)
        (fun r : BitString m => test r = true)
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    linarith
  by_cases hgap : 0 ≤ gap
  · have hε : η ≤ gap := by
      rw [abs_of_nonneg hgap] at hηGap
      exact hηGap
    obtain ⟨i, w, r, u, hagree⟩ :=
      exists_half_add_div_le_card_nextBitGuess_eq D f test hm hε
    let t : Trial ℓ m := ⟨i, w, r, u⟩
    let ρ : Reconstruction D := Reconstruction.ofTrial D f t
    have hρ (x : BitString n) :
        ρ.guess test x =
          Cslib.Crypto.PRG.nextBitGuess test i r u
            (Fin.take i i.isLt.le (generator D f (D.extend i x w))) := by
      change (Reconstruction.ofTrial D f t).guess test x = _
      rw [Reconstruction.guess_ofTrial]
      rfl
    have hfrac :
        1 / 2 + η / m ≤
          ((Finset.univ.filter fun x : BitString n => ρ.guess test x = f x).card : ℝ) / 2 ^ n := by
      simpa only [hρ] using hagree
    have hcount :
        (1 / 2 + η / m) * 2 ^ n ≤
          ((Finset.univ.filter fun x : BitString n => ρ.guess test x = f x).card : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hfrac
    refine ⟨ρ, false, ?_⟩
    simpa using hcount
  · have hε : η ≤
        ((generator D f).realExperiment (fun y => PMF.pure (testComp y)) true).toReal -
          (Cslib.Crypto.PRG.Generator.idealExperiment
            (fun y => PMF.pure (testComp y)) true).toReal := by
      rw [hcompGap]
      have hηneg : η ≤ -gap := by
        simpa only [abs_of_neg (lt_of_not_ge hgap)] using hηGap
      exact hηneg
    obtain ⟨i, w, r, u, hagree⟩ :=
      exists_half_add_div_le_card_nextBitGuess_eq D f testComp hm hε
    let t : Trial ℓ m := ⟨i, w, r, u⟩
    let ρ : Reconstruction D := Reconstruction.ofTrial D f t
    have hρ (x : BitString n) :
        ρ.guess testComp x =
          Cslib.Crypto.PRG.nextBitGuess testComp i r u
            (Fin.take i i.isLt.le (generator D f (D.extend i x w))) := by
      change (Reconstruction.ofTrial D f t).guess testComp x = _
      rw [Reconstruction.guess_ofTrial]
      rfl
    have hnext (j : Fin m) (b : Bool) (v : Fin m → Bool) (x : Fin j → Bool) :
        Cslib.Crypto.PRG.nextBitGuess testComp j b v x =
          !Cslib.Crypto.PRG.nextBitGuess test j b v x := by
      let y : Fin m → Bool := fun k =>
        if hk : (k : ℕ) < j then x ⟨k, hk⟩ else if k = j then b else v k
      change (if !test y then b else !b) = !(if test y then b else !b)
      cases ht : test y <;> cases b <;> rfl
    have hflip (x : BitString n) : ρ.guess testComp x = !(ρ.guess test x) := by
      simpa only [Reconstruction.guess] using
        hnext ρ.pos ρ.bit ρ.pad (fun j => ρ.table j fun k => x k)
    have hfrac :
        1 / 2 + η / m ≤
          ((Finset.univ.filter fun x : BitString n =>
            ρ.guess testComp x = f x).card : ℝ) / 2 ^ n := by
      simpa only [hρ] using hagree
    have hfrac' :
        1 / 2 + η / m ≤
          ((Finset.univ.filter fun x : BitString n =>
            Bool.xor true (ρ.guess test x) = f x).card : ℝ) / 2 ^ n := by
      simpa only [hflip, Bool.true_xor] using hfrac
    have hcount :
        (1 / 2 + η / m) * 2 ^ n ≤
          ((Finset.univ.filter fun x : BitString n =>
            Bool.xor true (ρ.guess test x) = f x).card : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hfrac'
    exact ⟨ρ, true, hcount⟩

/-- The little-endian binary index of a truth table row, ordering overlap coordinates increasingly.
This avoids choosing an arbitrary enumeration of a finite type. -/
private def exists_primrec_reconstructionEvaluator_assignmentIndex
    {α : Type} [LinearOrder α] (s : Finset α) (y : s → Bool) : ℕ :=
  (List.ofFn fun i : Fin s.card => y (s.orderIsoOfFin rfl i)).foldr Nat.bit 0

/-- Decode the first `M.size` bits as a little-endian position (reduced modulo `M`). The remaining
bits are split into `M` slots of width `2 ^ (nwArity N κ - 1)`: an earlier slot is read as a truth
table indexed by the increasing-order overlap assignment, while the position and later slots use
their first bit for the candidate and padding bits. -/
private def exists_primrec_reconstructionEvaluator_decode
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (hMpos : 0 < M) (b : List Bool) :
    Reconstruction (nwDesign N κ M hM) := by
  let D := nwDesign N κ M hM
  let data := b.drop M.size
  let width := 2 ^ (nwArity N κ - 1)
  let rawPos := (b.take M.size).foldr Nat.bit 0
  let pos : Fin M := ⟨rawPos % M, Nat.mod_lt _ hMpos⟩
  exact {
    pos := pos
    table := fun j y =>
      data.getD
        (j.val * width + exists_primrec_reconstructionEvaluator_assignmentIndex
          (D.overlap pos (Fin.castLE pos.isLt.le j)) y)
        false
    bit := data.getD (pos.val * width) false
    tail := fun j => data.getD (j.val.val * width) false
  }

/-- Apply the decoded reconstruction to the input. The supplied test table is indexed in the
`BitString.equivFin` order of `enum M`; malformed parameters or zero `M` return `false`. -/
private def exists_primrec_reconstructionEvaluator_ev
    (input : ((ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool)) : Bool := by
  rcases input with ⟨⟨N, M, κ⟩, b, tests, x⟩
  by_cases hM : M ≤ (nwMasks N κ).length
  · by_cases hMpos : 0 < M
    · exact (exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b).guess
        (fun r => tests.getD (BitString.equivFin M r).val false)
        (fun j => x.getD j.val false)
    · exact false
  · exact false

private def reconstructionAssignmentIndexList
    (masks : List (List Bool)) (p j : ℕ) (x : List Bool) : ℕ :=
  let maskP := masks.getD p []
  let maskJ := masks.getD j []
  let supportP := (List.range maskP.length).filter fun k => maskP.getD k false
  let overlapRanks := (List.range supportP.length).filter fun r =>
    maskJ.getD (supportP.getD r 0) false
  (overlapRanks.map fun r => x.getD r false).foldr Nat.bit 0

private def reconstructionListEvaluator
    (input : ((ℕ × ℕ × ℕ) × List (List Bool) × ℕ × List Bool × List Bool × List Bool)) : Bool := by
  rcases input with ⟨⟨_N, M, _κ⟩, masks, width, b, tests, x⟩
  by_cases hM : M ≤ masks.length
  · by_cases hMpos : 0 < M
    · let data := b.drop M.size
      let p := (b.take M.size).foldr Nat.bit 0 % M
      let candidate := data.getD (p * width) false
      let word : List Bool := (List.range M).map fun i =>
        if i < p then
          data.getD (i * width +
            reconstructionAssignmentIndexList
              masks p i x) false
        else if i = p then candidate
        else data.getD (i * width) false
      let accepted := tests.getD (word.foldr Nat.bit 0) false
      exact if accepted then candidate else !candidate
    · exact false
  · exact false

private def countTrueFoldl
    (l : List Bool) : ℕ := l.foldl (fun n b => n + b.toNat) 0

private theorem
    primrec_countTrueFoldl :
    Primrec countTrueFoldl := by
  unfold countTrueFoldl
  have hstep : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) => p.1 + p.2.toNat) := by
    apply Primrec₂.mk
    exact Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

private theorem
    foldl_toNat_add_eq_add_count
    (l : List Bool) (n : ℕ) :
    l.foldl (fun n b => n + b.toNat) n = n + l.count true := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    cases b <;> simp
    omega

private theorem
    countTrueFoldl_eq_count
    (l : List Bool) :
    countTrueFoldl l =
      l.count true := by
  simp [countTrueFoldl,
    foldl_toNat_add_eq_add_count]

private def overlapFoldStep
    (p : (List Bool × ℕ) × Bool) : List Bool × ℕ :=
  if p.1.1.length = 0 then p.1
  else (p.1.1.drop 1, p.1.2 + (p.2 && p.1.1.getD 0 false).toNat)

private theorem
    primrec_overlapFoldStep :
    Primrec overlapFoldStep := by
  unfold overlapFoldStep
  have hw : Primrec (fun p : (List Bool × ℕ) × Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hzero : PrimrecPred (fun p : (List Bool × ℕ) × Bool => p.1.1.length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp hw) (Primrec.const 0)
  have hkeep : Primrec (fun p : (List Bool × ℕ) × Bool => p.1) := Primrec.fst
  have htail : Primrec (fun p : (List Bool × ℕ) × Bool => p.1.1.drop 1) :=
    Primrec.list_drop.comp (Primrec.const 1) hw
  have hbit : Primrec (fun p : (List Bool × ℕ) × Bool => p.2) := Primrec.snd
  have hhead : Primrec (fun p : (List Bool × ℕ) × Bool => p.1.1.getD 0 false) :=
    (Primrec.list_getD false).comp hw (Primrec.const 0)
  have hcount : Primrec (fun p : (List Bool × ℕ) × Bool => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hinc : Primrec (fun p : (List Bool × ℕ) × Bool => p.2 && p.1.1.getD 0 false) :=
    Primrec.and.comp hbit hhead
  have hval : Primrec (fun p : (List Bool × ℕ) × Bool =>
      (p.2 && p.1.1.getD 0 false).toNat) := (Primrec.dom_bool Bool.toNat).comp hinc
  have hadd : Primrec (fun p : (List Bool × ℕ) × Bool =>
      p.1.2 + (p.2 && p.1.1.getD 0 false).toNat) := Primrec.nat_add.comp hcount hval
  have hconsume := Primrec.pair htail hadd
  exact Primrec.ite hzero hkeep hconsume

private def overlapCountFoldl
    (p : List Bool × List Bool) : ℕ :=
  (p.1.foldl (fun s b =>
    overlapFoldStep (s, b))
    (p.2, 0)).2

private theorem
    primrec_overlapCountFoldl :
    Primrec
      overlapCountFoldl := by
  unfold overlapCountFoldl
  have hstep : Primrec₂ (fun (_ : List Bool × List Bool) (q : (List Bool × ℕ) × Bool) =>
      overlapFoldStep q) := by
    apply Primrec₂.mk
    exact
      primrec_overlapFoldStep.comp
        Primrec.snd
  have hfold : Primrec (fun p : List Bool × List Bool =>
      p.1.foldl (fun s b =>
        overlapFoldStep (s, b))
        (p.2, 0)) :=
    Primrec.list_foldl Primrec.fst (Primrec.pair Primrec.snd (Primrec.const 0)) hstep
  exact Primrec.snd.comp hfold

private theorem foldl_overlapFoldStep_eq_add_overlapCount
    (v w : List Bool) (n : ℕ) :
    (v.foldl (fun s b =>
      overlapFoldStep (s, b))
      (w, n)).2 = n + overlapCount v w := by
  induction v generalizing w n with
  | nil => simp [overlapCount]
  | cons b v ih =>
    cases w with
    | nil =>
      change (v.foldl (fun s b =>
        overlapFoldStep (s, b))
        (overlapFoldStep
          (([], n), b))).2 = n + overlapCount (b :: v) []
      have hs : overlapFoldStep
          (([], n), b) = ([], n) := by
        simp [overlapFoldStep]
      rw [hs, ih [] n]
      simp [overlapCount]
    | cons c w =>
      change (v.foldl (fun s b =>
        overlapFoldStep (s, b))
        (overlapFoldStep
          ((c :: w, n), b))).2 = n + overlapCount (b :: v) (c :: w)
      have hs : overlapFoldStep
          ((c :: w, n), b) = (w, n + (b && c).toNat) := by
        simp [overlapFoldStep]
      rw [hs, ih w (n + (b && c).toNat)]
      cases hbc : (b && c) <;> simp [overlapCount, hbc]
      omega

private theorem
    overlapCountFoldl_eq_overlapCount
    (v w : List Bool) :
    overlapCountFoldl (v, w) =
      overlapCount v w := by
  simpa
    [overlapCountFoldl] using
    foldl_overlapFoldStep_eq_add_overlapCount v w 0

private theorem
    primrec_greedyStep_args :
    Primrec (fun p : ((ℕ × ℕ) × List (List Bool)) × List Bool =>
      greedyStep p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let Input := ((ℕ × ℕ) × List (List Bool)) × List Bool
  have hw : Primrec (fun p : Input => p.2) := Primrec.snd
  have hkept : Primrec (fun p : Input => p.1.2) := Primrec.snd.comp Primrec.fst
  have hn : Primrec (fun p : Input => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun p : Input => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcountAux :=
    Primrec.comp
      primrec_countTrueFoldl
      hw
  have hcount : Primrec (fun p : Input => p.2.count true) :=
    hcountAux.of_eq fun p =>
      countTrueFoldl_eq_count p.2
  have hcountOk : PrimrecPred (fun p : Input => p.2.count true = p.1.1.1) :=
    Primrec.eq.comp hcount hn
  have hval : Primrec (fun q : Input × List Bool => overlapCount q.1.2 q.2) := by
    have hp : Primrec (fun q : Input × List Bool => (q.1.2, q.2)) :=
      Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hcomp := Primrec.comp
      primrec_overlapCountFoldl
      hp
    exact hcomp.of_eq fun q =>
        overlapCountFoldl_eq_overlapCount
          q.1.2 q.2
  have hbound : Primrec (fun q : Input × List Bool =>
      decide (overlapCount q.1.2 q.2 ≤ q.1.1.1.2)) := by
    exact Primrec.nat_le.decide.comp hval
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hper : Primrec₂ (fun p : Input => fun v : List Bool =>
      decide (overlapCount p.2 v ≤ p.1.1.2)) := by
    apply Primrec₂.mk
    exact hbound
  have hAllBool : Primrec (fun p : Input =>
      p.1.2.all (fun v => decide (overlapCount p.2 v ≤ p.1.1.2))) :=
    Primrec.list_all hkept hper
  have hAllEq : PrimrecPred (fun p : Input =>
      p.1.2.all (fun v => decide (overlapCount p.2 v ≤ p.1.1.2)) = true) :=
    Primrec.eq.comp hAllBool (Primrec.const true)
  have hAll : PrimrecPred (fun p : Input =>
      ∀ v ∈ p.1.2, overlapCount p.2 v ≤ p.1.1.2) := by
    exact hAllEq.of_eq fun p => by simp [List.all_eq_true]
  have hgood := hcountOk.and hAll
  have happend : Primrec (fun p : Input => p.1.2 ++ [p.2]) :=
    Primrec.list_append.comp hkept
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hkeep : Primrec (fun p : Input => p.1.2) := hkept
  exact (Primrec.ite hgood happend hkeep).of_eq fun p => rfl

private theorem
    primrec_greedyMasks_args :
    Primrec (fun p : (ℕ × ℕ) × ℕ => greedyMasks p.1.1 p.1.2 p.2) := by
  have hEnum : Primrec (fun p : (ℕ × ℕ) × ℕ => Cslib.BitString.enumList p.1.1) :=
    Cslib.BitString.primrec_enumList.comp (Primrec.fst.comp Primrec.fst)
  have harg : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (List (List Bool) × List Bool) =>
      (((q.1.1.2, q.1.2), q.2.1), q.2.2)) := by
    exact Primrec.pair
      (Primrec.pair
        (Primrec.pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hStep : Primrec₂ (fun p : (ℕ × ℕ) × ℕ =>
      fun q : List (List Bool) × List Bool =>
        greedyStep p.1.2 p.2 q.1 q.2) := by
    apply Primrec₂.mk
    exact
      primrec_greedyStep_args.comp
        harg
  exact (Primrec.list_foldl hEnum (Primrec.const []) hStep).of_eq fun p => rfl

private theorem
    primrec_smallBiasDegree_args :
    Primrec (fun p : ℕ × ℕ => smallBiasDegree p.1 p.2) := by
  have hmul : Primrec (fun p : ℕ × ℕ => p.1 * p.2) :=
    Primrec.nat_mul.comp Primrec.fst Primrec.snd
  have hmax : Primrec (fun p : ℕ × ℕ => max 1 (p.1 * p.2)) :=
    Primrec.nat_max.comp (Primrec.const 1) hmul
  have hsize : Primrec (fun p : ℕ × ℕ => Nat.size (max 1 (p.1 * p.2))) :=
    Nat.primrec_size.comp hmax
  exact hsize.of_eq fun p => by
    simp only [smallBiasDegree]
    exact Nat.size_eq_log_two_add_one (by omega : max 1 (p.1 * p.2) ≠ 0)

/-- The greedy mask list and the slot width are primitive recursive functions of the two
parameters. -/
private theorem primrec_nwMasks_width :
    Primrec (fun p : ℕ × ℕ =>
      (nwMasks p.1 p.2, 2 ^ (nwArity p.1 p.2 - 1))) := by
  have hblock : Primrec (fun p : ℕ × ℕ => nwBlock p.1 p.2) := by
    change Primrec (fun p : ℕ × ℕ => 2 * smallBiasDegree p.1 p.2)
    exact Primrec.nat_mul.comp (Primrec.const 2)
      primrec_smallBiasDegree_args
  have harity : Primrec (fun p : ℕ × ℕ => nwArity p.1 p.2) := by
    change Primrec (fun p : ℕ × ℕ => (nwBlock p.1 p.2 + 7) / 8)
    exact Primrec.nat_div.comp
      (Primrec.nat_add.comp hblock (Primrec.const 7)) (Primrec.const 8)
  have hseed : Primrec (fun p : ℕ × ℕ => nwSeed p.1 p.2) := by
    change Primrec (fun p : ℕ × ℕ => (2 ^ 17 + 1) * nwArity p.1 p.2)
    exact Primrec.nat_mul.comp (Primrec.const (2 ^ 17 + 1)) harity
  have hoverlap : Primrec (fun p : ℕ × ℕ => nwArity p.1 p.2 - 1) :=
    Primrec.nat_sub.comp harity (Primrec.const 1)
  have hparams : Primrec (fun p : ℕ × ℕ =>
      ((nwSeed p.1 p.2, nwBlock p.1 p.2), nwArity p.1 p.2 - 1)) :=
    Primrec.pair (Primrec.pair hseed hblock) hoverlap
  have hmasks : Primrec (fun p : ℕ × ℕ =>
      greedyMasks (nwSeed p.1 p.2) (nwBlock p.1 p.2) (nwArity p.1 p.2 - 1)) :=
    primrec_greedyMasks_args.comp
      hparams
  have hwidth : Primrec (fun p : ℕ × ℕ => 2 ^ (nwArity p.1 p.2 - 1)) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) hoverlap
  exact (Primrec.pair hmasks hwidth).of_eq fun p => rfl

namespace primrec_reconstructionListEvaluator

/-- The list implementation of the overlap assignment index is primitive recursive. -/
private theorem assignmentIndexList_primrec :
    Primrec (fun q : List (List Bool) × ℕ × ℕ × List Bool =>
      reconstructionAssignmentIndexList
        q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let maskP : (List (List Bool) × ℕ × ℕ × List Bool) → List Bool :=
    fun q => q.1.getD q.2.1 []
  let maskJ : (List (List Bool) × ℕ × ℕ × List Bool) → List Bool :=
    fun q => q.1.getD q.2.2.1 []
  have hMaskP : Primrec maskP :=
    (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hMaskJ : Primrec maskJ :=
    (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hSupportRel : PrimrecRel fun k : ℕ => fun mask : List Bool =>
      mask.getD k false = true := by
    have hRead : Primrec fun q : ℕ × List Bool => q.2.getD q.1 false :=
      (Primrec.list_getD false).comp Primrec.snd Primrec.fst
    have hDecide : Primrec fun q : ℕ × List Bool => decide (q.2.getD q.1 false = true) := by
      exact (Primrec.eq (α := Bool)).decide.comp hRead (Primrec.const true)
    exact hDecide.to₂.primrecRel
  let supportPositions : (List (List Bool) × ℕ × ℕ × List Bool) → List ℕ := fun q =>
    (List.range (maskP q).length).filter fun k => (maskP q).getD k false
  have hRangeP : Primrec fun q : List (List Bool) × ℕ × ℕ × List Bool =>
      List.range (maskP q).length :=
    Primrec.list_range.comp (Primrec.list_length.comp hMaskP)
  have hSupport : Primrec supportPositions := by
    exact (PrimrecRel.listFilter hSupportRel).comp hRangeP hMaskP
  let overlapRanks : (List (List Bool) × ℕ × ℕ × List Bool) → List ℕ := fun q =>
    (List.range (supportPositions q).length).filter fun r =>
      (maskJ q).getD ((supportPositions q).getD r 0) false
  have hOverlapRel : PrimrecRel fun r : ℕ => fun z : List Bool × List ℕ =>
      z.1.getD (z.2.getD r 0) false = true := by
    let index : ℕ × (List Bool × List ℕ) → ℕ := fun z => z.2.2.getD z.1 0
    have hIndex : Primrec index :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    let read : ℕ × (List Bool × List ℕ) → Bool := fun z => z.2.1.getD (index z) false
    have hRead : Primrec read :=
      (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.snd) hIndex
    have hDecide : Primrec fun z : ℕ × (List Bool × List ℕ) => decide (read z = true) := by
      exact (Primrec.eq (α := Bool)).decide.comp hRead (Primrec.const true)
    exact hDecide.to₂.primrecRel
  have hRangeRanks : Primrec fun q : List (List Bool) × ℕ × ℕ × List Bool =>
      List.range (supportPositions q).length :=
    Primrec.list_range.comp (Primrec.list_length.comp hSupport)
  have hMaskAndSupport : Primrec fun q : List (List Bool) × ℕ × ℕ × List Bool =>
      (maskJ q, supportPositions q) :=
    Primrec.pair hMaskJ hSupport
  have hOverlapRanks : Primrec overlapRanks :=
    (PrimrecRel.listFilter hOverlapRel).comp hRangeRanks hMaskAndSupport
  have hX : Primrec fun z : (List (List Bool) × ℕ × ℕ × List Bool) × ℕ =>
      z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hBitAtRank : Primrec₂ fun q : List (List Bool) × ℕ × ℕ × List Bool =>
      fun r : ℕ => q.2.2.2.getD r false := by
    exact Primrec₂.mk <| (Primrec.list_getD false).comp hX Primrec.snd
  have hMappedBits : Primrec fun q : List (List Bool) × ℕ × ℕ × List Bool =>
      (overlapRanks q).map fun r => q.2.2.2.getD r false :=
    Primrec.list_map hOverlapRanks hBitAtRank
  exact Primrec.list_foldr_nat_bit.comp hMappedBits

end primrec_reconstructionListEvaluator

/-- The decoder's list-based computation, given its parameters, masks, slot width and raw words,
is primitive recursive. -/
private theorem primrec_reconstructionListEvaluator :
    Primrec reconstructionListEvaluator := by
  let Q := ℕ × List (List Bool) × ℕ × List Bool × List Bool × List Bool
  let evaluator : Q → Bool := fun q =>
    if q.1 ≤ q.2.1.length then
      if 0 < q.1 then
        let data := q.2.2.2.1.drop q.1.size
        let p := (q.2.2.2.1.take q.1.size).foldr Nat.bit 0 % q.1
        let candidate := data.getD (p * q.2.2.1) false
        let word : List Bool := (List.range q.1).map fun i =>
          if i < p then
            data.getD (i * q.2.2.1 +
              reconstructionAssignmentIndexList
                q.2.1 p i q.2.2.2.2.2) false
          else if i = p then candidate
          else data.getD (i * q.2.2.1) false
        let accepted := q.2.2.2.2.1.getD (word.foldr Nat.bit 0) false
        if accepted then candidate else !candidate
      else false
    else false
  have hM : Primrec fun q : Q => q.1 := Primrec.fst
  have hMasks : Primrec fun q : Q => q.2.1 := Primrec.fst.comp Primrec.snd
  have hWidth : Primrec fun q : Q => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hB : Primrec fun q : Q => q.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hTests : Primrec fun q : Q => q.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hSize : Primrec fun q : Q => q.1.size := Nat.primrec_size.comp hM
  have hData : Primrec fun q : Q => q.2.2.2.1.drop q.1.size :=
    Primrec.list_drop.comp hSize hB
  have hTake : Primrec fun q : Q => q.2.2.2.1.take q.1.size :=
    Primrec.list_take.comp hSize hB
  have hRaw : Primrec fun q : Q => (q.2.2.2.1.take q.1.size).foldr Nat.bit 0 :=
    Primrec.list_foldr_nat_bit.comp hTake
  have hPosition : Primrec fun q : Q =>
      (q.2.2.2.1.take q.1.size).foldr Nat.bit 0 % q.1 :=
    Primrec.nat_mod.comp hRaw hM
  let position : Q → ℕ := fun q => (q.2.2.2.1.take q.1.size).foldr Nat.bit 0 % q.1
  let data : Q → List Bool := fun q => q.2.2.2.1.drop q.1.size
  let candidate : Q → Bool := fun q => (data q).getD (position q * q.2.2.1) false
  let word : Q → List Bool := fun q => (List.range q.1).map fun i =>
    if i < position q then
      (data q).getD
        (i * q.2.2.1 +
          reconstructionAssignmentIndexList
            q.2.1 (position q) i q.2.2.2.2.2) false
    else if i = position q then candidate q
    else (data q).getD (i * q.2.2.1) false
  let wordValue : Q → ℕ := fun q => (word q).foldr Nat.bit 0
  have hCandidate : Primrec fun q : Q =>
      candidate q := by
    exact (Primrec.list_getD false).comp hData
      (Primrec.nat_mul.comp hPosition hWidth)
  have hMapInput : Primrec fun z : Q × ℕ =>
      (z.1.2.1, (position z.1, (z.2, z.1.2.2.2.2.2))) := by
    exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) <|
      Primrec.pair (hPosition.comp Primrec.fst) <|
        Primrec.pair Primrec.snd
          (Primrec.snd.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  let index : Q × ℕ → ℕ := fun z =>
      reconstructionAssignmentIndexList
        z.1.2.1 (position z.1) z.2 z.1.2.2.2.2.2
  have hIndex : Primrec index :=
    open primrec_reconstructionListEvaluator in
    assignmentIndexList_primrec.comp hMapInput
  let slotIndex : Q × ℕ → ℕ := fun z => z.2 * z.1.2.2.1 + index z
  have hSlotIndex : Primrec slotIndex :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      hIndex
  have hDataOnPair : Primrec fun z : Q × ℕ => z.1.2.2.2.1.drop z.1.1.size :=
    hData.comp Primrec.fst
  let earlierSlot : Q × ℕ → Bool := fun z =>
    (z.1.2.2.2.1.drop z.1.1.size).getD (slotIndex z) false
  have hEarlierSlot : Primrec earlierSlot := by
    exact (Primrec.list_getD false).comp hDataOnPair hSlotIndex
  let tailIndex : Q × ℕ → ℕ := fun z => z.2 * z.1.2.2.1
  have hTailIndex : Primrec tailIndex :=
    Primrec.nat_mul.comp Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  let tailSlot : Q × ℕ → Bool := fun z =>
    (z.1.2.2.2.1.drop z.1.1.size).getD (tailIndex z) false
  have hTailSlot : Primrec tailSlot := by
    exact (Primrec.list_getD false).comp hDataOnPair hTailIndex
  have hEarlier : PrimrecPred fun z : Q × ℕ => z.2 < position z.1 :=
    Primrec.nat_lt.comp Primrec.snd (hPosition.comp Primrec.fst)
  have hAtPosition : PrimrecPred fun z : Q × ℕ => z.2 = position z.1 :=
    Primrec.eq.comp Primrec.snd (hPosition.comp Primrec.fst)
  have hCandidateOnPair : Primrec fun z : Q × ℕ => candidate z.1 :=
    hCandidate.comp Primrec.fst
  have hWordEntry : Primrec fun z : Q × ℕ =>
      if z.2 < position z.1 then earlierSlot z
      else if z.2 = position z.1 then candidate z.1 else tailSlot z := by
    exact Primrec.ite hEarlier hEarlierSlot (Primrec.ite hAtPosition hCandidateOnPair hTailSlot)
  have hWord : Primrec word := by
    exact Primrec.list_map (Primrec.list_range.comp hM) hWordEntry.to₂
  have hWordValue : Primrec wordValue :=
    Primrec.list_foldr_nat_bit.comp hWord
  let acceptedValue : Q → Bool := fun q => q.2.2.2.2.1.getD (wordValue q) false
  have hAcceptedValue : Primrec acceptedValue :=
    (Primrec.list_getD false).comp hTests hWordValue
  have hAccepted : PrimrecPred fun q : Q => acceptedValue q = true := by
    exact Primrec.primrecPred <|
      (Primrec.eq (α := Bool)).decide.comp hAcceptedValue (Primrec.const true)
  have hAnswer : Primrec fun q : Q =>
      if acceptedValue q = true then candidate q else !candidate q :=
    Primrec.ite hAccepted hCandidate (Primrec.not.comp hCandidate)
  have hPositive : PrimrecPred fun q : Q => 0 < q.1 :=
    Primrec.nat_lt.comp (Primrec.const 0) hM
  have hValid : PrimrecPred fun q : Q => q.1 ≤ q.2.1.length :=
    Primrec.nat_le.comp hM (Primrec.list_length.comp hMasks)
  have hEvaluator : Primrec evaluator := by
    dsimp [evaluator]
    exact Primrec.ite hValid
      (Primrec.ite hPositive hAnswer (Primrec.const false)) (Primrec.const false)
  have hRepack : Primrec fun input :
      ((ℕ × ℕ × ℕ) × List (List Bool) × ℕ × List Bool × List Bool × List Bool) =>
        (input.1.2.1,
          (input.2.1,
            (input.2.2.1,
              (input.2.2.2.1, (input.2.2.2.2.1, input.2.2.2.2.2))))) := by
    exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) <|
      Primrec.pair (Primrec.fst.comp Primrec.snd) <|
        Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) <|
          Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) <|
            Primrec.pair
              (Primrec.fst.comp
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
              (Primrec.snd.comp
                (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (hEvaluator.comp hRepack).of_eq fun input => by
    rcases input with ⟨⟨N, M, κ⟩, masks, width, b, tests, x⟩
    simp [reconstructionListEvaluator, evaluator]

namespace ev_eq_reconstructionListEvaluator

/-- The sorted positions of a mask are exactly the range positions where it is true. -/
private theorem range_filter_getD_eq_sort_maskBlock
    {ℓ : ℕ} (w : List Bool) (hw : w.length = ℓ) :
    (List.range w.length).filter (fun k => w.getD k false) =
      (maskBlock ℓ w).sort.map Fin.val := by
  set l := (List.range w.length).filter fun k => w.getD k false
  have hset : (maskBlock ℓ w).map Fin.valEmbedding = l.toFinset := by
    ext k
    simp only [Finset.mem_map, mem_maskBlock, Fin.valEmbedding_apply,
      List.mem_toFinset, l, List.mem_filter, List.mem_range, hw]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨h ▸ i.isLt, h ▸ hi⟩,
      fun ⟨hk, hi⟩ => ⟨⟨k, hk⟩, hi, rfl⟩⟩
  have h := StrictMonoOn.map_finsetSort Fin.valEmbedding (maskBlock ℓ w)
    fun _ _ _ _ h => h
  rw [hset] at h
  exact (h.trans ((List.toFinset_sort _ (List.nodup_range.filter _)).2
    ((List.pairwise_lt_range.filter _).imp le_of_lt))).symm

/-- For every earlier mask, the finite-set overlap assignment index is the list index of its
shared true positions. -/
private theorem assignmentIndex_eq_assignmentIndexList
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (p : Fin M) (j : Fin p)
    (x : List Bool) :
    exists_primrec_reconstructionEvaluator_assignmentIndex
        ((nwDesign N κ M hM).overlap p (Fin.castLE p.isLt.le j))
        (fun k => x.getD k.val false) =
      reconstructionAssignmentIndexList
        (nwMasks N κ) p.val j.val x := by
  classical
  let ℓ := nwSeed N κ
  let n := nwBlock N κ
  let masks := nwMasks N κ
  let maskP := masks.getD p.val []
  let j' : Fin M := Fin.castLE p.isLt.le j
  let maskJ := masks.getD j'.val []
  let supportP := (List.range maskP.length).filter fun k => maskP.getD k false
  let overlapRanks := (List.range supportP.length).filter fun r =>
    maskJ.getD (supportP.getD r 0) false
  let D := nwDesign N κ M hM
  let O := D.overlap p j'
  have hp : p.val < masks.length := by
    dsimp [masks]
    omega
  have hj : j'.val < masks.length := by
    dsimp [j', masks]
    omega
  have hgetP : masks[p.val] = maskP := by
    dsimp [maskP]
    exact (List.getD_eq_getElem (l := masks) (d := []) hp).symm
  have hgetJ : masks[j'.val] = maskJ := by
    dsimp [maskJ]
    exact (List.getD_eq_getElem (l := masks) (d := []) hj).symm
  have hMaskP : maskP ∈ nwMasks N κ := by
    dsimp [maskP, masks]
    rw [List.getD_eq_getElem (l := nwMasks N κ) (d := []) hp]
    exact List.getElem_mem _
  have hMaskJ : maskJ ∈ nwMasks N κ := by
    dsimp [maskJ, masks]
    rw [List.getD_eq_getElem (l := nwMasks N κ) (d := []) hj]
    exact List.getElem_mem _
  have hlenP : maskP.length = ℓ := by
    exact length_of_mem_greedyMasks hMaskP
  have hnP : maskP.count true = n := by
    exact count_of_mem_greedyMasks hMaskP
  have hcardP : (maskBlock ℓ maskP).card = n := by
    rw [← count_true_eq_card_maskBlock_of_length hlenP, hnP]
  have hsupportSorted : supportP = (maskBlock ℓ maskP).sort.map Fin.val := by
    dsimp [supportP]
    exact range_filter_getD_eq_sort_maskBlock maskP hlenP
  have hsupportOfFn :
      List.ofFn (fun k : Fin n => ((maskBlock ℓ maskP).orderEmbOfFin hcardP k).val) =
        supportP := by
    rw [Finset.ofFn_orderEmbOfFin (maskBlock ℓ maskP) hcardP Fin.val]
    exact hsupportSorted.symm
  have hsupportLen : supportP.length = n := by
    simpa using (congrArg List.length hsupportOfFn).symm
  have horder (k : Fin n) :
      ((maskBlock ℓ maskP).orderEmbOfFin hcardP k).val = supportP.getD k.val 0 := by
    have h := congrArg (fun l : List ℕ => l.getD k.val 0) hsupportOfFn
    simpa only [List.getD_ofFn_of_lt _ k.isLt] using h
  have hblockP : D.block p = maskBlock ℓ maskP := by
    dsimp [D, nwDesign, Design.greedy, Design.ofMasks]
    change maskBlock ℓ (masks[p.val]) = maskBlock ℓ maskP
    exact congrArg (maskBlock ℓ) hgetP
  have hblockJ : D.block j' = maskBlock ℓ maskJ := by
    dsimp [D, nwDesign, Design.greedy, Design.ofMasks]
    change maskBlock ℓ (masks[j'.val]) = maskBlock ℓ maskJ
    exact congrArg (maskBlock ℓ) hgetJ
  have horderD (k : Fin n) :
      ((D.block p).orderEmbOfFin (D.card_block p) k).val =
        supportP.getD k.val 0 := by
    simpa only [hblockP] using horder k
  have hOmem (k : Fin n) :
      k ∈ O ↔ maskJ.getD (supportP.getD k.val 0) false = true := by
    simp only [O, Design.overlap, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hblockJ]
    rw [mem_maskBlock]
    rw [horderD k]
  have hOverlapSort : O.sort.map Fin.val = overlapRanks := by
    unfold overlapRanks
    rw [Finset.sort_eq_filter_finRange,
      List.map_filter (fun i : Fin n => decide (i ∈ O)) Fin.val_injective,
      List.map_coe_finRange_eq_range, hsupportLen]
    apply List.filter_congr
    intro r hr
    have hrn : r < n := List.mem_range.mp hr
    have hpred : (∃ k : Fin n, k ∈ O ∧ k.val = r) ↔
        maskJ.getD (supportP.getD r 0) false = true := by
      constructor
      · rintro ⟨k, hk, hkr⟩
        have hkr' : k = (⟨r, hrn⟩ : Fin n) := Fin.ext hkr
        subst k
        exact (hOmem _).mp hk
      · intro hr'
        refine ⟨⟨r, hrn⟩, (hOmem _).mpr hr', rfl⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hpred
  have hIndex :
      exists_primrec_reconstructionEvaluator_assignmentIndex O
          (fun k => x.getD k.val false) =
        (O.sort.map fun k : Fin n => x.getD k.val false).foldr Nat.bit 0 := by
    unfold exists_primrec_reconstructionEvaluator_assignmentIndex
    change (List.ofFn fun i : Fin O.card =>
      x.getD (O.orderEmbOfFin (rfl : O.card = O.card) i).val false).foldr Nat.bit 0 = _
    rw [Finset.ofFn_orderEmbOfFin O rfl (fun k : Fin n => x.getD k.val false)]
  calc
    exists_primrec_reconstructionEvaluator_assignmentIndex O
        (fun k => x.getD k.val false) =
      (O.sort.map fun k : Fin n => x.getD k.val false).foldr Nat.bit 0 := hIndex
    _ = (overlapRanks.map fun r => x.getD r false).foldr Nat.bit 0 := by
      congr 1
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map fun r => x.getD r false) hOverlapSort
    _ = reconstructionAssignmentIndexList
        (nwMasks N κ) p.val j.val x := by
      simp [reconstructionAssignmentIndexList,
        masks, maskP, maskJ, j', supportP, overlapRanks]

/-- Under the valid-input conditions and the overlap-index correspondence, the two evaluator
branches agree. -/
private theorem ev_eq_listEvaluator_of_valid
    (input : ((ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool))
    (hM : input.1.2.1 ≤ (nwMasks input.1.1 input.1.2.2).length)
    (hpos : 0 < input.1.2.1)
    (hAssignment : ∀ (p : Fin input.1.2.1) (j : Fin p) (x : List Bool),
      exists_primrec_reconstructionEvaluator_assignmentIndex
          ((nwDesign input.1.1 input.1.2.2 input.1.2.1 hM).overlap p
            (Fin.castLE p.isLt.le j))
          (fun k => x.getD k.val false) =
        reconstructionAssignmentIndexList
          (nwMasks input.1.1 input.1.2.2) p.val j.val x) :
    exists_primrec_reconstructionEvaluator_ev input =
      reconstructionListEvaluator
        (input.1,
          (nwMasks input.1.1 input.1.2.2,
            (2 ^ (nwArity input.1.1 input.1.2.2 - 1),
              (input.2.1, (input.2.2.1, input.2.2.2))))) := by
  classical
  rcases input with ⟨⟨N, M, κ⟩, b, tests, x⟩
  let width := 2 ^ (nwArity N κ - 1)
  let data := b.drop M.size
  let pos := (b.take M.size).foldr Nat.bit 0 % M
  have hMpos : 0 < M := by simpa using hpos
  let posFin : Fin M := ⟨pos, Nat.mod_lt _ hMpos⟩
  let R := exists_primrec_reconstructionEvaluator_decode N M κ hM hpos b
  let candidate := data.getD (pos * width) false
  let word : List Bool := (List.range M).map fun i =>
    if i < pos then
      data.getD (i * width +
        reconstructionAssignmentIndexList
          (nwMasks N κ) pos i x) false
    else if i = pos then candidate
    else data.getD (i * width) false
  have hposVal : R.pos.val = pos := by
    simp [R, exists_primrec_reconstructionEvaluator_decode, pos]
  have hbit : R.bit = candidate := by
    simp [R, exists_primrec_reconstructionEvaluator_decode, data, candidate, pos, width]
  have htable (j : Fin R.pos) :
      R.table j (fun k => x.getD k.val false) =
        data.getD (j.val * width +
          reconstructionAssignmentIndexList
            (nwMasks N κ) pos j.val x) false := by
    simpa [R, exists_primrec_reconstructionEvaluator_decode, data, width, pos] using
      congrArg (fun n => data.getD (j.val * width + n) false)
        (hAssignment R.pos j x)
  let testWord : Fin M → Bool := fun i =>
    if hi : (i : ℕ) < R.pos then
      R.table ⟨i.val, hi⟩ (fun k => x.getD k.val false)
    else if i = R.pos then R.bit else R.pad i
  have hword : List.ofFn testWord = word := by
    apply List.ext_getElem (by simp [word])
    intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    have hiM : i < M := by simpa [word] using hi₂
    by_cases hi : i < pos
    · have hri : i < R.pos.val := by simpa [hposVal] using hi
      simpa [testWord, word, hi, hposVal] using
        htable (⟨i, hri⟩ : Fin R.pos)
    · by_cases heq : i = pos
      · let iFin : Fin M := ⟨i, hiM⟩
        have hieq : iFin = R.pos := by
          apply Fin.ext
          simp [iFin, hposVal, heq]
        have hnot : ¬ i < R.pos.val := by simp [hposVal, heq]
        have hentry : testWord iFin = R.bit := by
          simp [testWord, iFin, hieq]
        have hreplace : iFin = posFin := by
          apply Fin.ext
          simp [iFin, posFin, heq]
        rw [hreplace] at hentry
        simpa [word, hi, heq, candidate, hbit] using hentry
      · have hgt : R.pos.val < i := by omega
        let iFin : Fin M := ⟨i, hiM⟩
        have hne : iFin ≠ R.pos := by
          intro he
          apply heq
          have hval : i = pos := by
            simpa [iFin, hposVal] using congrArg Fin.val he
          exact hval
        have hnot : ¬ i < R.pos.val := by omega
        have hfinlt : R.pos < iFin := Fin.lt_def.mpr (by change R.pos.val < i; exact hgt)
        have hnotFin : ¬ iFin < R.pos := not_lt_of_ge (le_of_lt hfinlt)
        have hentry : testWord iFin = R.pad iFin := by
          simp [testWord, iFin, hnotFin, hne]
        have hpad : R.pad iFin = data.getD (i * width) false := by
          simp only [Reconstruction.pad, dite_eq_left hfinlt]
          simp [R, exists_primrec_reconstructionEvaluator_decode, data, width, iFin]
        simpa [word, hi, heq, iFin] using hentry.trans hpad
  have hfold (v : Fin M → Bool) :
      (List.ofFn v).foldr Nat.bit 0 = (BitString.equivFin M v).val := by
    calc
      (List.ofFn v).foldr Nat.bit 0 = BitString.lsbValue (List.ofFn v) :=
        (BitString.lsbValue_eq_foldr_bit _).symm
      _ = (BitString.equivFin M v).val := BitString.lsbValue_ofFn v
  have hindex : (BitString.equivFin M testWord).val = word.foldr Nat.bit 0 := by
    calc
      (BitString.equivFin M testWord).val = (List.ofFn testWord).foldr Nat.bit 0 :=
        (hfold testWord).symm
      _ = word.foldr Nat.bit 0 := congrArg (fun l : List Bool => l.foldr Nat.bit 0) hword
  simp only [exists_primrec_reconstructionEvaluator_ev, dite_eq_left hM, dite_eq_left hpos]
  simp only [reconstructionListEvaluator,
    dite_eq_left hM, dite_eq_left hpos]
  change
    (if tests.getD (BitString.equivFin M testWord).val false then R.bit else !R.bit) =
      (if tests.getD (word.foldr Nat.bit 0) false then candidate else !candidate)
  rw [hindex, hbit]

end ev_eq_reconstructionListEvaluator

private theorem ev_eq_reconstructionListEvaluator
    (input : ((ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool)) :
    exists_primrec_reconstructionEvaluator_ev input =
      reconstructionListEvaluator
        (input.1,
          (nwMasks input.1.1 input.1.2.2,
            (2 ^ (nwArity input.1.1 input.1.2.2 - 1),
              (input.2.1, (input.2.2.1, input.2.2.2))))) := by
  by_cases hM : input.1.2.1 ≤ (nwMasks input.1.1 input.1.2.2).length
  · by_cases hpos : 0 < input.1.2.1
    · open ev_eq_reconstructionListEvaluator in
      apply ev_eq_listEvaluator_of_valid input hM hpos
      intro p j x
      open ev_eq_reconstructionListEvaluator in
      exact assignmentIndex_eq_assignmentIndexList input.1.1 input.1.2.1 input.1.2.2 hM p j x
    · simp [exists_primrec_reconstructionEvaluator_ev,
        reconstructionListEvaluator, hM, hpos]
  · simp [exists_primrec_reconstructionEvaluator_ev,
      reconstructionListEvaluator, hM]

/-- The uniform decoder built from the parameters and the serialized data word is primitive
recursive. -/
private theorem primrec_reconstructionEv :
    Primrec exists_primrec_reconstructionEvaluator_ev := by
  have hparams := primrec_nwMasks_width
  have hNκ : Primrec (fun input : ((ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool) =>
      (input.1.1, input.1.2.2)) :=
    Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hmaskWidth := hparams.comp hNκ
  have hmasks := Primrec.fst.comp hmaskWidth
  have hwidth := Primrec.snd.comp hmaskWidth
  have hInput : Primrec (fun input : ((ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool) =>
      (input.1, (nwMasks input.1.1 input.1.2.2,
        (2 ^ (nwArity input.1.1 input.1.2.2 - 1),
          (input.2.1, (input.2.2.1, input.2.2.2)))))) := by
    exact Primrec.pair Primrec.fst <| Primrec.pair hmasks <| Primrec.pair hwidth <| Primrec.pair
          (Primrec.fst.comp Primrec.snd) <| Primrec.pair
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hlist :=
    primrec_reconstructionListEvaluator.comp hInput
  exact hlist.of_eq fun input =>
    (ev_eq_reconstructionListEvaluator input).symm

/-- For positive output length, every data word decodes to a reconstruction whose guess is
computed by the evaluator. -/
private theorem exists_reconstruction_ev_eq_guess
    (N M κ : ℕ) (hMpos : 0 < M) (hM : M ≤ (nwMasks N κ).length) (b : List Bool) :
    ∃ ρ : Reconstruction (nwDesign N κ M hM),
      ∀ (test : BitString M → Bool) (x : BitString (nwBlock N κ)),
        exists_primrec_reconstructionEvaluator_ev
          ((N, M, κ), b, (enum M).map test, List.ofFn x) = ρ.guess test x := by
  classical
  refine ⟨exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b, ?_⟩
  intro test x
  simp [exists_primrec_reconstructionEvaluator_ev,
    exists_primrec_reconstructionEvaluator_decode, hM, hMpos,
    Reconstruction.guess, BitString.enum_eq_ofFn]

private theorem foldr_bit_ofFn_eq_ofBits
    {w : ℕ} (f : Fin w → Bool) :
    (List.ofFn f).foldr Nat.bit 0 = Nat.ofBits f := by
  induction w with
  | zero => simp [Nat.ofBits]
  | succ w ih =>
    rw [List.ofFn_succ, List.foldr_cons, Nat.bit_val, Nat.ofBits_succ]
    congr 1
    simpa [Function.comp_def] using ih (f ∘ Fin.succ)

private theorem assignmentIndex_eq_ofBits
    {α : Type} [LinearOrder α] (s : Finset α) (y : s → Bool) :
    exists_primrec_reconstructionEvaluator_assignmentIndex s y =
      Nat.ofBits (fun i : Fin s.card => y (s.orderIsoOfFin rfl i)) := by
  exact foldr_bit_ofFn_eq_ofBits _

private def dataWordSlot
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
    (ρ : Reconstruction (nwDesign N κ M hM)) (j : Fin M)
    (r : Fin (2 ^ (nwArity N κ - 1))) : Bool :=
  if hj : j < ρ.pos then
    let j' : Fin ρ.pos := ⟨j.val, Fin.lt_def.mp hj⟩
    let s := (nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j')
    ρ.table j' (fun y => r.val.testBit ((s.orderIsoOfFin rfl).symm y).val)
  else if _hc : j = ρ.pos then
    if r.val = 0 then ρ.bit else false
  else if ht : ρ.pos < j then
    if r.val = 0 then ρ.tail ⟨j, ht⟩ else false
  else false

private def reconstructionDataWord
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
    (ρ : Reconstruction (nwDesign N κ M hM)) : List Bool :=
  let width := 2 ^ (nwArity N κ - 1)
  List.ofFn fun q : Fin (M * width) =>
    let j : Fin M := ⟨q.val / width, by
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).2 q.isLt⟩
    let r : Fin width := ⟨q.val % width, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩
    dataWordSlot N M κ hM ρ j r

private theorem length_reconstructionDataWord
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
    (ρ : Reconstruction (nwDesign N κ M hM)) :
    (reconstructionDataWord N M κ hM ρ).length =
      M * 2 ^ (nwArity N κ - 1) := by
  simp [reconstructionDataWord]

private theorem getD_reconstructionDataWord_slot
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
    (ρ : Reconstruction (nwDesign N κ M hM)) (j : Fin M)
    (r : Fin (2 ^ (nwArity N κ - 1))) :
    (reconstructionDataWord N M κ hM ρ).getD
      (j.val * 2 ^ (nwArity N κ - 1) + r.val) false =
    dataWordSlot N M κ hM ρ j r := by
  let width := 2 ^ (nwArity N κ - 1)
  have hwpos : 0 < width := by dsimp [width]; positivity
  have hidx : j.val * width + r.val < M * width := by
    calc
      j.val * width + r.val < j.val * width + width := Nat.add_lt_add_left r.isLt _
      _ = (j.val + 1) * width := by rw [Nat.succ_mul]
      _ ≤ M * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt j.isLt)
  have hdiv : (j.val * width + r.val) / width = j.val := by
    rw [Nat.mul_comm j.val width, Nat.mul_add_div hwpos, Nat.div_eq_of_lt r.isLt,
      Nat.add_zero]
  have hmod : (j.val * width + r.val) % width = r.val := by
    calc
      (j.val * width + r.val) % width = (width * j.val + r.val) % width := by
        rw [Nat.mul_comm j.val width]
      _ = (r.val + width * j.val) % width := by rw [Nat.add_comm]
      _ = r.val % width := Nat.add_mul_mod_self_left _ _ _
      _ = r.val := Nat.mod_eq_of_lt r.isLt
  unfold reconstructionDataWord
  rw [List.getD_ofFn_of_lt _ hidx false]
  have hdiv' : (j.val * width + r.val) / (2 ^ (nwArity N κ - 1)) = j.val := by
    simpa [width] using hdiv
  have hmod' : (j.val * width + r.val) % (2 ^ (nwArity N κ - 1)) = r.val := by
    simpa [width] using hmod
  simp only [hdiv', hmod']

private theorem getD_reconstructionDataWord_table
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
    (ρ : Reconstruction (nwDesign N κ M hM)) (j : Fin ρ.pos)
    (y : (nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j) → Bool) :
    (reconstructionDataWord N M κ hM ρ).getD
      (j.val * 2 ^ (nwArity N κ - 1) +
        exists_primrec_reconstructionEvaluator_assignmentIndex
          ((nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j)) y) false =
      ρ.table j y := by
  let D := nwDesign N κ M hM
  let s := D.overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j)
  let width := 2 ^ (nwArity N κ - 1)
  have hcard : s.card ≤ nwArity N κ - 1 := by
    exact D.card_overlap_le (Fin.ne_of_gt j.isLt)
  have hindex : exists_primrec_reconstructionEvaluator_assignmentIndex s y < width := by
    rw [assignmentIndex_eq_ofBits]
    exact (Nat.ofBits_lt_two_pow _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)
  let r : Fin width := ⟨exists_primrec_reconstructionEvaluator_assignmentIndex s y, hindex⟩
  have hbefore : Fin.castLE ρ.pos.isLt.le j < ρ.pos :=
    Fin.lt_def.mpr (by simp)
  have hrow : ∀ k : s, r.val.testBit ((s.orderIsoOfFin rfl).symm k).val = y k := by
    intro k
    dsimp only [r]
    rw [assignmentIndex_eq_ofBits]
    simp
  have hslot : dataWordSlot N M κ hM ρ
      (Fin.castLE ρ.pos.isLt.le j) r = ρ.table j y := by
    simp only [dataWordSlot, dite_eq_left hbefore]
    congr 1
    funext k
    exact hrow k
  rw [← hslot]
  simpa [D, s, width, r] using
    getD_reconstructionDataWord_slot N M κ hM ρ
      (Fin.castLE ρ.pos.isLt.le j) r

/-- The reconstruction's overlap tables, candidate bit, and tail bits fit in a fixed-width data
suffix. -/
private theorem exists_data_of_reconstruction
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
    (ρ : Reconstruction (nwDesign N κ M hM)) :
    ∃ data : List Bool,
      data.length = M * 2 ^ (nwArity N κ - 1) ∧
      (∀ j : Fin ρ.pos, ∀ y :
        (nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j) → Bool,
        data.getD (j.val * 2 ^ (nwArity N κ - 1) +
          exists_primrec_reconstructionEvaluator_assignmentIndex
            ((nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j)) y) false =
          ρ.table j y) ∧
      data.getD (ρ.pos.val * 2 ^ (nwArity N κ - 1)) false = ρ.bit ∧
      (∀ j : {j : Fin M // ρ.pos < j},
        data.getD (j.val.val * 2 ^ (nwArity N κ - 1)) false = ρ.tail j) := by
  refine ⟨reconstructionDataWord N M κ hM ρ,
    length_reconstructionDataWord N M κ hM ρ, ?_, ?_, ?_⟩
  · intro j y
    exact getD_reconstructionDataWord_table N M κ hM ρ j y
  · let width := 2 ^ (nwArity N κ - 1)
    let r : Fin width := ⟨0, by dsimp [width]; positivity⟩
    have hslot : dataWordSlot N M κ hM ρ ρ.pos r =
        ρ.bit := by
      simp [dataWordSlot, r]
    rw [← hslot]
    simpa [width, r] using
      getD_reconstructionDataWord_slot N M κ hM ρ ρ.pos r
  · intro j
    let width := 2 ^ (nwArity N κ - 1)
    let r : Fin width := ⟨0, by dsimp [width]; positivity⟩
    have hslot : dataWordSlot N M κ hM ρ j.val r =
        ρ.tail j := by
      have hlt : ρ.pos < j.val := j.property
      have hnotBefore : ¬ j.val < ρ.pos := by
        have hjval := Fin.lt_def.mp hlt
        omega
      dsimp only [dataWordSlot]
      simp only [dite_eq_right (fun hh => by exact hnotBefore (Fin.lt_def.mp hh)),
        dite_eq_right (ne_of_gt hlt), dite_eq_left hlt]
      simp [r]
    rw [← hslot]
    simpa [width, r] using
      getD_reconstructionDataWord_slot N M κ hM ρ j.val r

/-- When the position prefix and suffix reads match the fields of a reconstruction, the decoder
returns it. -/
private theorem decode_eq_of_fields_eq
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (hMpos : 0 < M)
    (ρ : Reconstruction (nwDesign N κ M hM)) (b data : List Bool)
    (hraw : (b.take M.size).foldr Nat.bit 0 % M = ρ.pos.val)
    (hdrop : b.drop M.size = data)
    (htable : ∀ j : Fin ρ.pos, ∀ y :
        (nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j) → Bool,
      data.getD (j.val * 2 ^ (nwArity N κ - 1) +
        exists_primrec_reconstructionEvaluator_assignmentIndex
          ((nwDesign N κ M hM).overlap ρ.pos (Fin.castLE ρ.pos.isLt.le j)) y) false =
        ρ.table j y)
    (hbit : data.getD (ρ.pos.val * 2 ^ (nwArity N κ - 1)) false = ρ.bit)
    (htail : ∀ j : {j : Fin M // ρ.pos < j},
      data.getD (j.val.val * 2 ^ (nwArity N κ - 1)) false = ρ.tail j) :
    exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b = ρ := by
  classical
  cases ρ with
  | mk pos table bit tail =>
    have hpos : (⟨(b.take M.size).foldr Nat.bit 0 % M, Nat.mod_lt _ hMpos⟩ : Fin M) = pos :=
      Fin.ext hraw
    cases hpos
    simp only [exists_primrec_reconstructionEvaluator_decode, hdrop]
    rw [Reconstruction.mk.injEq]
    constructor
    · rfl
    · constructor
      · exact heq_of_eq (funext fun j => funext fun y => htable j y)
      · constructor
        · exact hbit
        · exact heq_of_eq (funext fun j => htail j)

/-- Every reconstruction has a fixed-width data word that the decoder reads back as that
reconstruction. -/
private theorem exists_data_decode_eq
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (hMpos : 0 < M)
    (ρ : Reconstruction (nwDesign N κ M hM)) :
    ∃ b : List Bool, b.length = M.size + M * 2 ^ (nwArity N κ - 1) ∧
      exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b = ρ := by
  obtain ⟨data, hdataLen, htable, hbit, htail⟩ :=
    exists_data_of_reconstruction N M κ hM ρ
  have hposSize : ρ.pos.val.size ≤ M.size := by
    apply Nat.size_le.2
    exact ρ.pos.isLt.trans (Nat.lt_size_self M)
  let posBits := ρ.pos.val.bits ++ List.replicate (M.size - ρ.pos.val.size) false
  let b := posBits ++ data
  have hposBitsLen : posBits.length = M.size := by
    simp [posBits, Nat.size_eq_bits_len]
    omega
  have hposBitsVal : posBits.foldr Nat.bit 0 = ρ.pos.val := by
    simp [posBits, List.foldr_append]
  have hbLen : b.length = M.size + M * 2 ^ (nwArity N κ - 1) := by
    simp [b, hposBitsLen, hdataLen]
  have hdrop : b.drop M.size = data := by
    change (posBits ++ data).drop M.size = data
    rw [List.drop_append_of_le_length (by omega : M.size ≤ posBits.length)]
    simp [hposBitsLen]
  have hraw : (b.take M.size).foldr Nat.bit 0 % M = ρ.pos.val := by
    change ((posBits ++ data).take M.size).foldr Nat.bit 0 % M = ρ.pos.val
    rw [List.take_append_of_le_length (by omega : M.size ≤ posBits.length)]
    rw [List.take_of_length_le (by omega : posBits.length ≤ M.size)]
    rw [hposBitsVal, Nat.mod_eq_of_lt ρ.pos.isLt]
  refine ⟨b, hbLen, ?_⟩
  exact decode_eq_of_fields_eq
    N M κ hM hMpos ρ b data hraw hdrop htable hbit htail

/-- A uniform evaluator of reconstructions of the designs `nwDesign N κ M`: a primitive recursive
function of the parameters, a data word of `size M + M 2 ^ a` bits, the table of the test along
`enum M` and an input, such that every reconstruction is represented by some data word and every
data word of that length represents some reconstruction (for `0 < M`). -/
theorem exists_primrec_reconstructionEvaluator :
    ∃ ev : ((ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool) → Bool,
      Primrec ev ∧ (∀ (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length)
        (ρ : Reconstruction (nwDesign N κ M hM)),
        ∃ b : List Bool, b.length = M.size + M * 2 ^ (nwArity N κ - 1) ∧
          ∀ (test : BitString M → Bool) (x : BitString (nwBlock N κ)),
            ev ((N, M, κ), b, (enum M).map test, List.ofFn x) = ρ.guess test x) ∧
      (∀ (N M κ : ℕ), 0 < M → ∀ (hM : M ≤ (nwMasks N κ).length)
        (b : List Bool), b.length = M.size + M * 2 ^ (nwArity N κ - 1) →
        ∃ ρ : Reconstruction (nwDesign N κ M hM),
          ∀ (test : BitString M → Bool) (x : BitString (nwBlock N κ)),
            ev ((N, M, κ), b, (enum M).map test, List.ofFn x) = ρ.guess test x) := by
  refine ⟨exists_primrec_reconstructionEvaluator_ev,
    primrec_reconstructionEv, ?_, ?_⟩
  · intro N M κ hM ρ
    by_cases hMpos : 0 < M
    · obtain ⟨b, hb, hdecode⟩ :=
        exists_data_decode_eq N M κ hM hMpos ρ
      refine ⟨b, hb, ?_⟩
      intro test x
      simp [exists_primrec_reconstructionEvaluator_ev, hM, hMpos, hdecode,
        BitString.enum_eq_ofFn]
    · have hMzero : M = 0 := by omega
      subst M
      cases ρ with
      | mk pos table bit tail => exact Fin.elim0 pos
  · intro N M κ hMpos hM b hb
    exact exists_reconstruction_ev_eq_guess N M κ hMpos hM b

/-- Little-endian bits of `n`, truncated to `k` bits. -/
private def exists_computable_evalReconstruction_bitsOf (k n : ℕ) : List Bool :=
  (List.range k).map fun i => Nat.bodd (n / 2 ^ i)

private theorem exists_computable_evalReconstruction_bitsOf_length (k n : ℕ) :
    (exists_computable_evalReconstruction_bitsOf k n).length = k := by
  simp [exists_computable_evalReconstruction_bitsOf]

private theorem exists_computable_evalReconstruction_bitsOf_succ (k n : ℕ) :
    exists_computable_evalReconstruction_bitsOf (k + 1) n =
      Nat.bodd n :: exists_computable_evalReconstruction_bitsOf k (n / 2) := by
  simp only [exists_computable_evalReconstruction_bitsOf, List.range_succ_eq_map,
    List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp [Function.comp, pow_succ, Nat.div_div_eq_div_mul, mul_comm]

private theorem exists_computable_evalReconstruction_bitsOf_foldr (k n : ℕ) :
    (exists_computable_evalReconstruction_bitsOf k n).foldr Nat.bit 0 = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [exists_computable_evalReconstruction_bitsOf, Nat.mod_one]
  | succ k ih =>
    rw [exists_computable_evalReconstruction_bitsOf_succ, List.foldr_cons, ih, pow_succ',
      Nat.mod_mul, Nat.bit_val]
    have : (Nat.bodd n).toNat = n % 2 := by
      rw [Nat.mod_two_of_bodd]
    omega

private theorem exists_computable_evalReconstruction_primrec_bitsOf :
    Primrec₂ exists_computable_evalReconstruction_bitsOf := by
  unfold exists_computable_evalReconstruction_bitsOf
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  refine Primrec.nat_bodd.comp ?_
  exact Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
    (hpow.comp (Primrec.const 2) Primrec.snd)

/-- The decoded reconstruction from a data word and a position. -/
private def exists_computable_evalReconstruction_mk
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (data : List Bool) (pos : Fin M) :
    Reconstruction (nwDesign N κ M hM) :=
  let D := nwDesign N κ M hM
  let width := 2 ^ (nwArity N κ - 1)
  { pos := pos
    table := fun j y =>
      data.getD
        (j.val * width + exists_primrec_reconstructionEvaluator_assignmentIndex
          (D.overlap pos (Fin.castLE pos.isLt.le j)) y)
        false
    bit := data.getD (pos.val * width) false
    tail := fun j => data.getD (j.val.val * width) false }

private theorem exists_computable_evalReconstruction_decode_congr
    (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (hMpos : 0 < M) (b b' : List Bool)
    (hdrop : b.drop M.size = b'.drop M.size)
    (hpos : (b.take M.size).foldr Nat.bit 0 % M = (b'.take M.size).foldr Nat.bit 0 % M) :
    exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b =
      exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b' := by
  have e1 : exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b =
      exists_computable_evalReconstruction_mk N M κ hM (b.drop M.size)
        ⟨(b.take M.size).foldr Nat.bit 0 % M, Nat.mod_lt _ hMpos⟩ := rfl
  have e2 : exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos b' =
      exists_computable_evalReconstruction_mk N M κ hM (b'.drop M.size)
        ⟨(b'.take M.size).foldr Nat.bit 0 % M, Nat.mod_lt _ hMpos⟩ := rfl
  rw [e1, e2, hdrop]
  exact congrArg (exists_computable_evalReconstruction_mk N M κ hM (b'.drop M.size))
    (Fin.ext hpos)

/-- A computable evaluator of signed reconstructions: every reconstruction of `nwDesign N κ M`
with a sign `e` is represented, for a given test, by a position below `M` and a word of exactly
`M 2 ^ a` bits, and the evaluator computes the signed guess from the table of the test. -/
theorem exists_computable_evalReconstruction :
    ∃ evalRec : (ℕ × ℕ × ℕ) × (ℕ × List Bool × Bool) × List Bool × List Bool → Bool,
      Computable evalRec ∧
      ∀ (N M κ : ℕ) (hM : M ≤ (nwMasks N κ).length) (test : BitString M → Bool)
        (ρ : Reconstruction (nwDesign N κ M hM)) (e : Bool),
        ∃ (pos : ℕ) (bits : List Bool), pos < M ∧
          bits.length = M * 2 ^ (nwArity N κ - 1) ∧
          ∀ x : BitString (nwBlock N κ),
            evalRec ((N, M, κ), (pos, bits, e), (BitString.enum M).map test, List.ofFn x) =
              Bool.xor e (ρ.guess test x) := by
  classical
  refine ⟨fun inp => Bool.xor inp.2.1.2.2 (exists_primrec_reconstructionEvaluator_ev
      (inp.1, exists_computable_evalReconstruction_bitsOf inp.1.2.1.size inp.2.1.1 ++
        inp.2.1.2.1, inp.2.2.1, inp.2.2.2)), ?_, ?_⟩
  · apply Primrec.to_comp
    have h1 : Primrec (fun inp : (ℕ × ℕ × ℕ) × (ℕ × List Bool × Bool) × List Bool × List Bool =>
        exists_computable_evalReconstruction_bitsOf inp.1.2.1.size inp.2.1.1) :=
      exists_computable_evalReconstruction_primrec_bitsOf.comp
        (Nat.primrec_size.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have h2 : Primrec (fun inp : (ℕ × ℕ × ℕ) × (ℕ × List Bool × Bool) × List Bool × List Bool =>
        (inp.1, exists_computable_evalReconstruction_bitsOf inp.1.2.1.size inp.2.1.1 ++
          inp.2.1.2.1, inp.2.2.1, inp.2.2.2)) :=
      Primrec.pair Primrec.fst (Primrec.pair
        (Primrec.list_append.comp h1 (Primrec.fst.comp (Primrec.snd.comp
          (Primrec.fst.comp Primrec.snd))))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    exact (Primrec.dom_bool₂ Bool.xor).comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (primrec_reconstructionEv.comp h2)
  · intro N M κ hM test ρ e
    have hMpos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h
        exact (Fin.elim0 ρ.pos)
      · exact h
    obtain ⟨b, hb, hdec⟩ :=
      exists_data_decode_eq N M κ hM hMpos ρ
    have hsize : M.size ≤ b.length := by omega
    have hlt : (b.take M.size).foldr Nat.bit 0 % M < M := Nat.mod_lt _ hMpos
    have hMsize : M < 2 ^ M.size := Nat.lt_size_self M
    refine ⟨(b.take M.size).foldr Nat.bit 0 % M, b.drop M.size, hlt, by simp [hb], ?_⟩
    intro x
    have hdec' : exists_primrec_reconstructionEvaluator_decode N M κ hM hMpos
        (exists_computable_evalReconstruction_bitsOf M.size
          ((b.take M.size).foldr Nat.bit 0 % M) ++ b.drop M.size) = ρ := by
      rw [← hdec]
      apply exists_computable_evalReconstruction_decode_congr
      · simp [exists_computable_evalReconstruction_bitsOf_length]
      · rw [List.take_left' (exists_computable_evalReconstruction_bitsOf_length _ _),
          exists_computable_evalReconstruction_bitsOf_foldr,
          Nat.mod_eq_of_lt (hlt.trans hMsize), Nat.mod_mod]
    simp [exists_primrec_reconstructionEvaluator_ev, hM, hMpos, hdec', BitString.enum_eq_ofFn]

private noncomputable def exists_rePred_compressionCandidates_goodMessages
    (N κ : ℕ) (g : BitString (nwBlock N κ) → Bool) : Set (List Bool) :=
  {z | z.length = N ∧
    let agr := (Finset.univ.filter fun x : BitString (nwBlock N κ) =>
      g x = sbCode N κ z x).card
    2 ^ nwBlock N κ ≤ 2 * agr ∧
      2 * (2 ^ nwBlock N κ) ^ 2 ≤ (2 * agr - 2 ^ nwBlock N κ) ^ 2 * κ}

private noncomputable def exists_rePred_compressionCandidates_family
    {F : List Bool → List Bool →. Bool}
    (a : List Bool × (Fin 3 → ℕ)) : Set (List Bool) :=
  {z | 1 ≤ a.2 0 ∧ 1 ≤ a.2 1 ∧ 2 ≤ a.2 2 ∧ z.length = a.2 0 ∧
    ∃ hM : a.2 1 ≤ (nwMasks (a.2 0) (a.2 2)).length,
      ∃ test : BitString (a.2 1) → Bool,
        (∀ r : BitString (a.2 1), test r ∈ F a.1 (List.ofFn r)) ∧
        ∃ ρ : Reconstruction (nwDesign (a.2 0) (a.2 2) (a.2 1) hM), ∃ e : Bool,
          z ∈ exists_rePred_compressionCandidates_goodMessages (a.2 0) (a.2 2)
            (fun x => Bool.xor e (ρ.guess test x))}

private def IsTestTable
    {F : List Bool → List Bool →. Bool}
    (q : (List Bool × ℕ) × List Bool) : Prop :=
  q.2.length = 2 ^ q.1.2 ∧
    ∀ r : BitString q.1.2,
      q.2.getD (equivFin q.1.2 r).val false ∈ F q.1.1 (List.ofFn r)

private noncomputable def compressionCandidatesEvaluator :=
  Classical.choose exists_primrec_reconstructionEvaluator

private noncomputable def compressionCandidatesCodeSearch
    (q : ((List Bool × (Fin 3 → ℕ)) × List Bool) × List Bool) : Prop := by
  rcases q with ⟨⟨⟨w, params⟩, z⟩, tests⟩
  let N := params 0
  let M := params 1
  let κ := params 2
  exact tests.length = 2 ^ M ∧ 1 ≤ N ∧ 1 ≤ M ∧ 2 ≤ κ ∧ z.length = N ∧
    ∃ hM : M ≤ (nwMasks N κ).length,
      ∃ b : List Bool, b.length = M.size + M * 2 ^ (nwArity N κ - 1) ∧
        ∃ e : Bool,
          z ∈ exists_rePred_compressionCandidates_goodMessages N κ
            (fun x => Bool.xor e
              (compressionCandidatesEvaluator
                ((N, M, κ), b,
                  (enum M).map fun r => tests.getD (equivFin M r).val false,
                  List.ofFn x)))

/-- The finite table of a partial test is recursively enumerable exactly when all of its entries
halt. -/
private theorem rePred_isTestTable
    {F : List Bool → List Bool →. Bool} (hF : Partrec₂ F) :
    REPred fun q : (List Bool × ℕ) × List Bool =>
      IsTestTable (F := F) q := by
  classical
  let α := (List Bool × ℕ) × List Bool
  let γ := (List Bool × List Bool) × Bool
  have hEval : Partrec fun q : γ => F q.1.1 q.1.2 := by
    exact hF.comp (Computable.fst.comp (Computable.fst.comp Computable.id))
      (Computable.snd.comp (Computable.fst.comp Computable.id))
  have hEq : Computable fun q : γ × Bool => decide (q.1.2 = q.2) := by
    exact (Primrec.eq.decide.to_comp).comp
      (Computable.snd.comp (Computable.fst.comp Computable.id))
      (Computable.snd.comp Computable.id)
  have hCheck : Partrec fun q : γ × Bool =>
      bif decide (q.1.2 = q.2) then Part.some () else Part.none :=
    Partrec.cond hEq (Partrec.const' (Part.some ())) Partrec.none
  have hGraphPart : Partrec fun q : γ =>
      (F q.1.1 q.1.2).bind fun b =>
        bif decide (q.2 = b) then Part.some () else Part.none := by
    exact Partrec.bind hEval hCheck.to₂
  have hGraph : REPred fun q : γ => q.2 ∈ F q.1.1 q.1.2 := by
    apply hGraphPart.dom_re.of_eq
    intro q
    rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨u, hmem⟩
      rcases Part.mem_bind_iff.mp hmem with ⟨b, hb, hcheck⟩
      by_cases h : q.2 = b
      · simpa [h] using hb
      · simp [h] at hcheck
    · intro hb
      refine ⟨(), ?_⟩
      rw [Part.mem_bind_iff]
      refine ⟨q.2, hb, ?_⟩
      simp
  obtain ⟨S, hS, hSiff⟩ := hGraph.exists_computablePred
  let Q : α × List ℕ → Prop := fun z =>
    z.1.2.length = 2 ^ z.1.1.2 ∧
      ∀ i < 2 ^ z.1.1.2,
        S (((z.1.1.1, (BitString.enumList z.1.1.2).getD i []),
          z.1.2.getD i false)) (z.2.getD i 0)
  have hW : Computable fun z : (α × List ℕ) × ℕ => z.1.1.1.1 := by
    exact Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp Computable.id)))
  have hM : Computable fun z : (α × List ℕ) × ℕ => z.1.1.1.2 := by
    exact Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp Computable.id)))
  have hTests : Computable fun z : (α × List ℕ) × ℕ => z.1.1.2 := by
    exact Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hKs : Computable fun z : (α × List ℕ) × ℕ => z.1.2 :=
    Computable.snd.comp Computable.fst
  have hi : Computable fun z : (α × List ℕ) × ℕ => z.2 := Computable.snd
  have hEnum : Computable fun z : (α × List ℕ) × ℕ => BitString.enumList (z.1.1.1.2) :=
    (BitString.primrec_enumList.to_comp).comp hM
  have hWord : Computable fun z : (α × List ℕ) × ℕ =>
      (BitString.enumList (z.1.1.1.2)).getD z.2 [] :=
    (Primrec.list_getD []).to_comp.comp hEnum hi
  have hExpected : Computable fun z : (α × List ℕ) × ℕ => z.1.1.2.getD z.2 false :=
    (Primrec.list_getD false).to_comp.comp hTests hi
  have hStage : Computable fun z : (α × List ℕ) × ℕ => z.1.2.getD z.2 0 :=
    (Primrec.list_getD 0).to_comp.comp hKs hi
  have hGraphInput : Computable fun z : (α × List ℕ) × ℕ =>
      (((z.1.1.1.1, (BitString.enumList (z.1.1.1.2)).getD z.2 []),
        z.1.1.2.getD z.2 false), z.1.2.getD z.2 0) := by
    exact Computable.pair
      (Computable.pair (Computable.pair hW hWord) hExpected) hStage
  have hSAtIndex : ComputablePred (Function.uncurry fun z : α × List ℕ => fun i =>
      S (((z.1.1.1, (BitString.enumList z.1.1.2).getD i []),
        z.1.2.getD i false)) (z.2.getD i 0)) := by
    exact hS.comp hGraphInput
  have hPow₂ : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hPow : Computable fun z : α × List ℕ => 2 ^ z.1.1.2 :=
    hPow₂.comp (Computable.const 2) (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hTableLength : Computable fun z : α × List ℕ => z.1.2.length :=
    Computable.list_length.comp (Computable.snd.comp Computable.fst)
  have hLength : ComputablePred fun z : α × List ℕ =>
      z.1.2.length = 2 ^ z.1.1.2 := by
    apply Computable.computablePred
    exact (Primrec.eq.decide.to_comp).comp hTableLength hPow
  have hAllStages : ComputablePred fun z : α × List ℕ =>
      ∀ i < 2 ^ z.1.1.2,
        S (((z.1.1.1, (BitString.enumList z.1.1.2).getD i []),
          z.1.2.getD i false)) (z.2.getD i 0) :=
    ComputablePred.forall_lt hSAtIndex hPow
  have hQ : ComputablePred Q := by
    dsimp [Q]
    exact Cslib.ForMathlib.ComputablePred.and hLength hAllStages
  have hExists : REPred fun q : α => ∃ ks : List ℕ, Q (q, ks) :=
    Cslib.ForMathlib.ComputablePred.rePred_exists hQ
  have hEquiv (q : α) : (∃ ks : List ℕ, Q (q, ks)) ↔
      IsTestTable (F := F) q := by
    constructor
    · rintro ⟨ks, hlen, hstages⟩
      refine ⟨hlen, ?_⟩
      intro r
      let i := equivFin q.1.2 r
      have hword : (BitString.enumList q.1.2).getD i.val [] = List.ofFn r := by
        rw [BitString.enumList_eq_ofFn, List.getD_ofFn]
        simp [i]
      have hgraph := (hSiff
        (((q.1.1, (BitString.enumList q.1.2).getD i.val []),
          q.2.getD i.val false))).mpr ⟨ks.getD i.val 0, hstages i.val i.isLt⟩
      change q.2.getD (equivFin q.1.2 r).val false ∈ F q.1.1 (List.ofFn r)
      rw [← hword]
      exact hgraph
    · rintro ⟨hlen, hall⟩
      have hAt (i : Fin (2 ^ q.1.2)) :
          q.2.getD i.val false ∈ F q.1.1 ((BitString.enumList q.1.2).getD i.val []) := by
        let r : BitString q.1.2 := (equivFin q.1.2).symm i
        have hword : (BitString.enumList q.1.2).getD i.val [] = List.ofFn r := by
          rw [BitString.enumList_eq_ofFn, List.getD_ofFn]
        have hindex : (equivFin q.1.2 r).val = i.val := by simp [r]
        have hr := hall r
        rw [hindex] at hr
        rw [← hword] at hr
        exact hr
      have hStagesExist (i : Fin (2 ^ q.1.2)) :
          ∃ k, S (((q.1.1, (BitString.enumList q.1.2).getD i.val []),
            q.2.getD i.val false)) k :=
        (hSiff (((q.1.1, (BitString.enumList q.1.2).getD i.val []),
          q.2.getD i.val false))).mp (hAt i)
      let f : Fin (2 ^ q.1.2) → ℕ := fun i => Classical.choose (hStagesExist i)
      refine ⟨List.ofFn f, hlen, ?_⟩
      intro i hi
      have hspec : S
          (((q.1.1, (BitString.enumList q.1.2).getD i []), q.2.getD i false))
          (f ⟨i, hi⟩) := by
        exact Classical.choose_spec (hStagesExist ⟨i, hi⟩)
      rw [List.getD_ofFn f ⟨i, hi⟩ 0]
      exact hspec
  exact hExists.of_eq hEquiv

namespace computablePred_codeSearch

private abbrev Q : Type :=
  ((List Bool × (Fin 3 → ℕ)) × List Bool) × List Bool

private theorem ev_primrec :
    Primrec compressionCandidatesEvaluator :=
  (Classical.choose_spec exists_primrec_reconstructionEvaluator).1

private def tau (M : ℕ) (tests : List Bool) : List Bool :=
  (List.range (2 ^ M)).map fun i => tests.getD i false

private theorem tau_primrec : Primrec fun p : ℕ × List Bool => tau p.1 p.2 := by
  unfold tau
  have h2 : Primrec fun p : ℕ × List Bool => 2 ^ p.1 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.fst
  exact Primrec.list_map (Primrec.list_range.comp h2)
    ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

private theorem tau_eq (M : ℕ) (tests : List Bool) :
    (enum M).map (fun r => tests.getD (equivFin M r).val false) = tau M tests := by
  unfold tau
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [BitString.enum_eq_ofFn]

private noncomputable def agr
    (a : (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool) : ℕ :=
  ((BitString.enumList (nwBlock a.1.1 a.1.2.2)).map fun x =>
    cond (decide (Bool.xor a.2.2.2.1
      (compressionCandidatesEvaluator
        (a.1, a.2.2.1, tau a.1.2.1 a.2.1, x)) = lookupTable a.2.2.2.2 x)) 1 0).sum

private theorem agr_primrec : Primrec agr := by
  unfold agr
  let A := (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool
  have hN : Primrec fun a : A => a.1.1 := Primrec.fst.comp Primrec.fst
  have hM : Primrec fun a : A => a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hκ : Primrec fun a : A => a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htests : Primrec fun a : A => a.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun a : A => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have he : Primrec fun a : A => a.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have htab : Primrec fun a : A => a.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hblock : Primrec fun a : A => nwBlock a.1.1 a.1.2.2 := by
    change Primrec fun a : A => 2 * smallBiasDegree a.1.1 a.1.2.2
    have hsbd : Primrec fun p : ℕ × ℕ => smallBiasDegree p.1 p.2 :=
      primrec_smallBiasDegree_args
    exact Primrec.nat_mul.comp (Primrec.const 2) (hsbd.comp (Primrec.pair hN hκ))
  have hlist : Primrec fun a : A => BitString.enumList (nwBlock a.1.1 a.1.2.2) :=
    BitString.primrec_enumList.comp hblock
  have hbody : Primrec fun p : A × List Bool =>
      cond (decide (Bool.xor p.1.2.2.2.1
      (compressionCandidatesEvaluator
        (p.1.1, p.1.2.2.1, tau p.1.1.2.1 p.1.2.1, p.2)) = lookupTable p.1.2.2.2.2 p.2)) 1 0 := by
    have hp1 : Primrec fun p : A × List Bool => p.1 := Primrec.fst
    have hx : Primrec fun p : A × List Bool => p.2 := Primrec.snd
    have htau : Primrec fun p : A × List Bool => tau p.1.1.2.1 p.1.2.1 :=
      tau_primrec.comp (Primrec.pair (hM.comp hp1) (htests.comp hp1))
    have hev : Primrec fun p : A × List Bool =>
        compressionCandidatesEvaluator
        (p.1.1, p.1.2.2.1, tau p.1.1.2.1 p.1.2.1, p.2) :=
      ev_primrec.comp (Primrec.pair (Primrec.fst.comp hp1)
        (Primrec.pair (hb.comp hp1) (Primrec.pair htau hx)))
    have hxor : Primrec fun p : A × List Bool => Bool.xor p.1.2.2.2.1
        (compressionCandidatesEvaluator
        (p.1.1, p.1.2.2.1, tau p.1.1.2.1 p.1.2.1, p.2)) :=
      (Primrec.dom_bool₂ Bool.xor).comp (he.comp hp1) hev
    have hlk : Primrec fun p : A × List Bool => lookupTable p.1.2.2.2.2 p.2 :=
      ((Primrec.list_getD false).comp (htab.comp hp1)
        (Primrec.list_foldr_nat_bit.comp hx)).of_eq fun _ => rfl
    exact Primrec.cond (Primrec.eq.decide.comp hxor hlk) (Primrec.const 1) (Primrec.const 0)
  exact Primrec.list_sum (Primrec.list_map hlist hbody.to₂)

private theorem sum_cond {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun x => cond (decide (p x)) 1 0).sum = l.countP (fun x => decide (p x)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : p a <;> simp [h, add_comm]

private theorem agr_eq (N M κ : ℕ) (tests b : List Bool) (e : Bool) (z : List Bool) :
    agr ((N, M, κ), tests, b, e, (enum (nwBlock N κ)).map (sbCode N κ z)) =
      (Finset.univ.filter fun x : BitString (nwBlock N κ) =>
        Bool.xor e (compressionCandidatesEvaluator
          ((N, M, κ), b, (enum M).map (fun r => tests.getD (equivFin M r).val false),
            List.ofFn x)) = sbCode N κ z x).card := by
  classical
  rw [tau_eq]
  unfold agr
  simp only
  rw [sum_cond, BitString.countP_enumList]
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [decide_eq_true_iff, BitString.lookupTable_table_sbCode]

private def candA (a : (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool) : Prop :=
  2 ^ nwBlock a.1.1 a.1.2.2 ≤ 2 * agr a ∧
    2 * (2 ^ nwBlock a.1.1 a.1.2.2) ^ 2 ≤
      (2 * agr a - 2 ^ nwBlock a.1.1 a.1.2.2) ^ 2 * a.1.2.2

private noncomputable def candB
    (a : (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool) : Bool :=
  decide (2 ^ nwBlock a.1.1 a.1.2.2 ≤ 2 * agr a) &&
    decide (2 * (2 ^ nwBlock a.1.1 a.1.2.2) ^ 2 ≤
      (2 * agr a - 2 ^ nwBlock a.1.1 a.1.2.2) ^ 2 * a.1.2.2)

private abbrev cand (a : (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool) : Prop :=
  candB a = true

private theorem cand_iff (a : (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool) :
    cand a ↔ candA a := by
  change candB a = true ↔ _
  simp [candB, candA]

private theorem good_iff (N M κ : ℕ) (tests b : List Bool) (e : Bool) (z : List Bool) :
    z ∈ exists_rePred_compressionCandidates_goodMessages N κ
        (fun x => Bool.xor e
          (compressionCandidatesEvaluator
            ((N, M, κ), b, (enum M).map fun r => tests.getD (equivFin M r).val false,
              List.ofFn x))) ↔
      z.length = N ∧
        cand ((N, M, κ), tests, b, e, (enum (nwBlock N κ)).map (sbCode N κ z)) := by
  rw [cand_iff]
  simp only [exists_rePred_compressionCandidates_goodMessages, Set.mem_ofPred_eq, candA]
  rw [agr_eq]

private theorem cand_primrec : Primrec candB := by
  unfold candB
  let A := (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool
  have hblock : Primrec fun a : A => nwBlock a.1.1 a.1.2.2 := by
    change Primrec fun a : A => 2 * smallBiasDegree a.1.1 a.1.2.2
    have hsbd : Primrec fun p : ℕ × ℕ => smallBiasDegree p.1 p.2 :=
      primrec_smallBiasDegree_args
    exact Primrec.nat_mul.comp (Primrec.const 2)
      (hsbd.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hpow : Primrec fun a : A => 2 ^ nwBlock a.1.1 a.1.2.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) hblock
  have hagr2 : Primrec fun a : A => 2 * agr a :=
    Primrec.nat_mul.comp (Primrec.const 2) agr_primrec
  have hκ : Primrec fun a : A => a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hsq : Primrec fun a : A => 2 * (2 ^ nwBlock a.1.1 a.1.2.2) ^ 2 :=
    Primrec.nat_mul.comp (Primrec.const 2)
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hpow (Primrec.const 2))
  have hr : Primrec fun a : A =>
      (2 * agr a - 2 ^ nwBlock a.1.1 a.1.2.2) ^ 2 * a.1.2.2 :=
    Primrec.nat_mul.comp ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
      (Primrec.nat_sub.comp hagr2 hpow) (Primrec.const 2)) hκ
  exact Primrec.and.comp (Primrec.nat_le.decide.comp hpow hagr2)
    (Primrec.nat_le.decide.comp hsq hr)

private theorem table_computable :
    Computable fun q : Q =>
      (enum (nwBlock (q.1.1.2 0) (q.1.1.2 2))).map (sbCode (q.1.1.2 0) (q.1.1.2 2) q.1.2) := by
  have hin : Computable (Cslib.Encoding.encProd
      (Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.computable_encProd
      (Turing.MultiTapeTM.computable_encProd Turing.MultiTapeTM.computable_encUnary
        Turing.MultiTapeTM.computable_encUnary) Computable.id
  have hc := (computableInPolyTime_table_sbCode).isComputable.computable_enc hin
  have hparams : Computable fun q : Q => q.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.id))
  have hN : Computable fun q : Q => q.1.1.2 0 :=
    Primrec.fin_app.to_comp.comp hparams (Computable.const 0)
  have hκ : Computable fun q : Q => q.1.1.2 2 :=
    Primrec.fin_app.to_comp.comp hparams (Computable.const 2)
  have hz : Computable fun q : Q => q.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.id)
  have hmap : Computable fun q : Q => ((q.1.1.2 0, q.1.1.2 2), q.1.2) :=
    Computable.pair (Computable.pair hN hκ) hz
  exact (hc.comp hmap).of_eq fun _ => rfl

private def arg (p : Q × List Bool) (b : List Bool) (e : Bool) :
    (ℕ × ℕ × ℕ) × List Bool × List Bool × Bool × List Bool :=
  ((p.1.1.1.2 0, p.1.1.1.2 1, p.1.1.1.2 2), p.1.2, b, e, p.2)

private theorem arg_primrec :
    Primrec fun x : (Q × List Bool) × List Bool × Bool => arg x.1 x.2.1 x.2.2 := by
  unfold arg
  have hpar : Primrec fun x : (Q × List Bool) × List Bool × Bool => x.1.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hN : Primrec fun x : (Q × List Bool) × List Bool × Bool => x.1.1.1.1.2 0 :=
    Primrec.fin_app.comp hpar (Primrec.const 0)
  have hM : Primrec fun x : (Q × List Bool) × List Bool × Bool => x.1.1.1.1.2 1 :=
    Primrec.fin_app.comp hpar (Primrec.const 1)
  have hκ : Primrec fun x : (Q × List Bool) × List Bool × Bool => x.1.1.1.1.2 2 :=
    Primrec.fin_app.comp hpar (Primrec.const 2)
  exact Primrec.pair (Primrec.pair hN (Primrec.pair hM hκ))
    (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))))

private theorem exists_mem {α β : Type} [Primcodable α] [Primcodable β]
    {R : α → β → Prop} (hR : PrimrecRel R) {f : β → List α} (hf : Primrec f) :
    PrimrecPred fun y => ∃ a ∈ f y, R a y :=
  (PrimrecRel.exists_mem_list hR).comp hf Primrec.id

private theorem search_primrec :
    PrimrecPred fun p : Q × List Bool =>
      ((p.1.2.length = 2 ^ p.1.1.1.2 1 ∧ 1 ≤ p.1.1.1.2 0 ∧ 1 ≤ p.1.1.1.2 1 ∧
          2 ≤ p.1.1.1.2 2 ∧ p.1.1.2.length = p.1.1.1.2 0 ∧
            p.1.1.1.2 1 ≤ (nwMasks (p.1.1.1.2 0) (p.1.1.1.2 2)).length) ∧
        ∃ b ∈ BitString.enumList
            ((p.1.1.1.2 1).size + p.1.1.1.2 1 * 2 ^ (nwArity (p.1.1.1.2 0) (p.1.1.1.2 2) - 1)),
          ∃ e ∈ ([false, true] : List Bool), cand (arg p b e)) := by
  let P := Q × List Bool
  have hpar : Primrec fun p : P => p.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hN : Primrec fun p : P => p.1.1.1.2 0 := Primrec.fin_app.comp hpar (Primrec.const 0)
  have hM : Primrec fun p : P => p.1.1.1.2 1 := Primrec.fin_app.comp hpar (Primrec.const 1)
  have hκ : Primrec fun p : P => p.1.1.1.2 2 := Primrec.fin_app.comp hpar (Primrec.const 2)
  have htests : Primrec fun p : P => p.1.2 := Primrec.snd.comp Primrec.fst
  have hz : Primrec fun p : P => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hpow2 : Primrec fun p : P => 2 ^ p.1.1.1.2 1 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) hM
  have hparams := primrec_nwMasks_width.comp
    (Primrec.pair hN hκ)
  have hmasks : Primrec fun p : P => (nwMasks (p.1.1.1.2 0) (p.1.1.1.2 2)).length :=
    Primrec.list_length.comp (Primrec.fst.comp hparams)
  have hwidth : Primrec fun p : P => 2 ^ (nwArity (p.1.1.1.2 0) (p.1.1.1.2 2) - 1) :=
    Primrec.snd.comp hparams
  have hguards : PrimrecPred fun p : P =>
      p.1.2.length = 2 ^ p.1.1.1.2 1 ∧ 1 ≤ p.1.1.1.2 0 ∧ 1 ≤ p.1.1.1.2 1 ∧
          2 ≤ p.1.1.1.2 2 ∧ p.1.1.2.length = p.1.1.1.2 0 ∧
            p.1.1.1.2 1 ≤ (nwMasks (p.1.1.1.2 0) (p.1.1.1.2 2)).length :=
    (Primrec.eq.comp (Primrec.list_length.comp htests) hpow2).and <|
      (Primrec.nat_le.comp (Primrec.const 1) hN).and <|
      (Primrec.nat_le.comp (Primrec.const 1) hM).and <|
      (Primrec.nat_le.comp (Primrec.const 2) hκ).and <|
      (Primrec.eq.comp (Primrec.list_length.comp hz) hN).and <|
      Primrec.nat_le.comp hM hmasks
  have hlen : Primrec fun p : P =>
      (p.1.1.1.2 1).size + p.1.1.1.2 1 * 2 ^ (nwArity (p.1.1.1.2 0) (p.1.1.1.2 2) - 1) :=
    Primrec.nat_add.comp (Nat.primrec_size.comp hM) (Primrec.nat_mul.comp hM hwidth)
  have hwords : Primrec fun p : P => BitString.enumList
      ((p.1.1.1.2 1).size + p.1.1.1.2 1 * 2 ^ (nwArity (p.1.1.1.2 0) (p.1.1.1.2 2) - 1)) :=
    BitString.primrec_enumList.comp hlen
  have hR : PrimrecRel fun (e : Bool) (w : P × List Bool) => cand (arg w.1 w.2 e) :=
    Primrec.eq.comp
      (cand_primrec.comp
        (arg_primrec.comp
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.pair (Primrec.snd.comp Primrec.snd) Primrec.fst))))
      (Primrec.const true)
  have hE : PrimrecPred fun w : P × List Bool =>
      ∃ e ∈ ([false, true] : List Bool), cand (arg w.1 w.2 e) :=
    exists_mem
      (R := fun (e : Bool) (w : P × List Bool) => cand (arg w.1 w.2 e))
      (f := fun _ => ([false, true] : List Bool)) hR (Primrec.const [false, true])
  have hR2 : PrimrecRel fun (b : List Bool) (p : P) =>
      ∃ e ∈ ([false, true] : List Bool), cand (arg p b e) :=
    PrimrecPred.comp (f := fun x : List Bool × P => (x.2, x.1)) hE
      (Primrec.pair Primrec.snd Primrec.fst)
  exact hguards.and (exists_mem hR2 hwords)

private theorem char (q : Q) :
    compressionCandidatesCodeSearch q ↔
      ((q.2.length = 2 ^ q.1.1.2 1 ∧ 1 ≤ q.1.1.2 0 ∧ 1 ≤ q.1.1.2 1 ∧
          2 ≤ q.1.1.2 2 ∧ q.1.2.length = q.1.1.2 0 ∧
            q.1.1.2 1 ≤ (nwMasks (q.1.1.2 0) (q.1.1.2 2)).length) ∧
        ∃ b ∈ BitString.enumList
            ((q.1.1.2 1).size + q.1.1.2 1 * 2 ^ (nwArity (q.1.1.2 0) (q.1.1.2 2) - 1)),
          ∃ e ∈ ([false, true] : List Bool),
            cand ((q.1.1.2 0, q.1.1.2 1, q.1.1.2 2), q.2, b, e,
              (enum (nwBlock (q.1.1.2 0) (q.1.1.2 2))).map
                (sbCode (q.1.1.2 0) (q.1.1.2 2) q.1.2))) := by
  classical
  rcases q with ⟨⟨⟨w, params⟩, z⟩, tests⟩
  change (tests.length = 2 ^ params 1 ∧ 1 ≤ params 0 ∧ 1 ≤ params 1 ∧ 2 ≤ params 2 ∧
      z.length = params 0 ∧
      ∃ hM : params 1 ≤ (nwMasks (params 0) (params 2)).length,
        ∃ b : List Bool,
          b.length = (params 1).size + params 1 * 2 ^ (nwArity (params 0) (params 2) - 1) ∧
          ∃ e : Bool,
            z ∈ exists_rePred_compressionCandidates_goodMessages (params 0) (params 2)
              (fun x => Bool.xor e
                (compressionCandidatesEvaluator
                  ((params 0, params 1, params 2), b,
                    (enum (params 1)).map fun r => tests.getD (equivFin (params 1) r).val false,
                    List.ofFn x)))) ↔ _
  constructor
  · rintro ⟨htests, hN, hM, hκ, hz, hbound, b, hb, e, hgood⟩
    refine ⟨⟨htests, hN, hM, hκ, hz, hbound⟩, b, BitString.mem_enumList.mpr hb, e, ?_, ?_⟩
    · cases e <;> simp
    · exact ((good_iff _ _ _ tests b e z).mp hgood).2
  · rintro ⟨⟨htests, hN, hM, hκ, hz, hbound⟩, b, hb, e, he, hcand⟩
    refine ⟨htests, hN, hM, hκ, hz, hbound, b, BitString.length_of_mem_enumList hb, e, ?_⟩
    exact (good_iff _ _ _ tests b e z).mpr ⟨hz, hcand⟩

end computablePred_codeSearch

/-- After the finite test table is given, fixed-width reconstruction words and signs form a
bounded computable search. -/
private theorem
    computablePred_codeSearch :
    ComputablePred fun q : ((List Bool × (Fin 3 → ℕ)) × List Bool) × List Bool =>
      compressionCandidatesCodeSearch q := by
  open computablePred_codeSearch in
  have hmap : Computable fun q : ((List Bool × (Fin 3 → ℕ)) × List Bool) × List Bool =>
      (q, (enum (nwBlock (q.1.1.2 0) (q.1.1.2 2))).map
        (sbCode (q.1.1.2 0) (q.1.1.2 2) q.1.2)) :=
    Computable.pair Computable.id table_computable
  open computablePred_codeSearch in
  exact (search_primrec.computablePred.comp hmap).of_eq fun q => (char q).symm

/-- A total finite test table and a fixed-width reconstruction word encode exactly the semantic
witnesses in the candidate family. -/
private theorem mem_family_iff_exists_tests
    {F : List Bool → List Bool →. Bool}
    (p : (List Bool × (Fin 3 → ℕ)) × List Bool) :
    p.2 ∈ exists_rePred_compressionCandidates_family (F := F) p.1 ↔
      ∃ tests : List Bool,
        IsTestTable (F := F)
          ((p.1.1, p.1.2 1), tests) ∧
        compressionCandidatesCodeSearch (p, tests) := by
  classical
  rcases p with ⟨⟨w, params⟩, z⟩
  let N := params 0
  let M := params 1
  let κ := params 2
  have hEvalSpec := Classical.choose_spec exists_primrec_reconstructionEvaluator
  constructor
  · intro hp
    simp only [exists_rePred_compressionCandidates_family, Set.mem_ofPred_eq] at hp
    rcases hp with ⟨hN, hMpos, hκ, hz, hbound, test, htest, ρ, e, hgood⟩
    let tests := (enum M).map test
    have htestsLen : tests.length = 2 ^ M := by simp [tests]
    have htestsGet (r : BitString M) :
        tests.getD (equivFin M r).val false = test r := by
      simp [tests, BitString.enum_eq_ofFn]
    have htable :
        IsTestTable (F := F)
          ((w, M), tests) := by
      refine ⟨htestsLen, ?_⟩
      intro r
      rw [htestsGet]
      exact htest r
    obtain ⟨b, hb, hbEval⟩ := hEvalSpec.2.1 N M κ hbound ρ
    refine ⟨tests, htable, ?_⟩
    dsimp [compressionCandidatesCodeSearch]
    refine ⟨htestsLen, hN, hMpos, hκ, hz, hbound, b, hb, e, ?_⟩
    have htestsEq :
        (enum M).map (fun r => tests.getD (equivFin M r).val false) =
          (enum M).map test := by
      apply List.map_congr_left
      intro r hr
      exact htestsGet r
    have hpred :
        (fun x => Bool.xor e
          (compressionCandidatesEvaluator
            ((N, M, κ), b,
              (enum M).map fun r => tests.getD (equivFin M r).val false,
              List.ofFn x))) =
        (fun x => Bool.xor e (ρ.guess test x)) := by
      funext x
      rw [htestsEq]
      exact congrArg (Bool.xor e) (hbEval test x)
    rw [hpred]
    exact hgood
  · rintro ⟨tests, htable, hsearch⟩
    have htestsLen := htable.1
    let test : BitString M → Bool := fun r => tests.getD (equivFin M r).val false
    have htestF (r : BitString M) : test r ∈ F w (List.ofFn r) := by
      simpa [test] using htable.2 r
    dsimp [compressionCandidatesCodeSearch] at hsearch
    rcases hsearch with ⟨_, hN, hMpos, hκ, hz, hbound, b, hb, e, hgood⟩
    obtain ⟨ρ, hρEval⟩ := hEvalSpec.2.2 N M κ (by omega) hbound b hb
    have hpred :
        (fun x => Bool.xor e
          (compressionCandidatesEvaluator
            ((N, M, κ), b,
              (enum M).map fun r => tests.getD (equivFin M r).val false,
              List.ofFn x))) =
        (fun x => Bool.xor e (ρ.guess test x)) := by
      funext x
      have htestsEq :
          (enum M).map (fun r => tests.getD (equivFin M r).val false) =
            (enum M).map test := by
        apply List.map_congr_left
        intro r hr
        rfl
      rw [htestsEq]
      change Bool.xor e
          (compressionCandidatesEvaluator
            ((N, M, κ), b, (enum M).map test, List.ofFn x)) = _
      exact congrArg (Bool.xor e) (hρEval test x)
    have hgood' : z ∈ exists_rePred_compressionCandidates_goodMessages N κ
        (fun x => Bool.xor e (ρ.guess test x)) := by
      rw [← hpred]
      exact hgood
    exact ⟨hN, hMpos, hκ, hz, hbound, test, htestF, ρ, e, hgood'⟩

/-- The fixed-width reconstruction codes and a finite table of the partial test give a uniform
r.e. candidate family. -/
private theorem rePred_mem_candidateFamily
    {F : List Bool → List Bool →. Bool} (hF : Partrec₂ F) :
    REPred fun p : (List Bool × (Fin 3 → ℕ)) × List Bool =>
      p.2 ∈ exists_rePred_compressionCandidates_family (F := F) p.1 := by
  classical
  let α := (List Bool × (Fin 3 → ℕ)) × List Bool
  let β := List Bool
  have hTableRE :=
    rePred_isTestTable hF
  obtain ⟨R, hR, hRiff⟩ := REPred.exists_computablePred hTableRE
  have hRcomp : ComputablePred fun q : α × (β × ℕ) =>
      R ((q.1.1.1, q.1.1.2 1), q.2.1) q.2.2 := by
    have hw : Computable fun q : α × (β × ℕ) => q.1.1.1 := by
      exact Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.id))
    have hM : Computable fun q : α × (β × ℕ) => q.1.1.2 1 := by
      exact Primrec.fin_app.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.id)))
        (Computable.const 1)
    have htests : Computable fun q : α × (β × ℕ) => q.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.id)
    have hk : Computable fun q : α × (β × ℕ) => q.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.id)
    have hmap : Computable fun q : α × (β × ℕ) =>
        (((q.1.1.1, q.1.1.2 1), q.2.1), q.2.2) :=
      Computable.pair (Computable.pair (Computable.pair hw hM) htests) hk
    simpa [Function.uncurry] using hR.comp hmap
  have hCcomp : ComputablePred fun q : α × (β × ℕ) =>
      compressionCandidatesCodeSearch
        (q.1, q.2.1) := by
    apply
      computablePred_codeSearch.comp
    exact Computable.pair Computable.fst (Computable.fst.comp Computable.snd)
  have hjoint : ComputablePred (Function.uncurry fun p : α => fun t : β × ℕ =>
      R ((p.1.1, p.1.2 1), t.1) t.2 ∧
        compressionCandidatesCodeSearch (p, t.1)) := by
    exact Cslib.ForMathlib.ComputablePred.and hRcomp hCcomp
  have hproj : REPred fun p : α => ∃ t : β × ℕ,
      R ((p.1.1, p.1.2 1), t.1) t.2 ∧
        compressionCandidatesCodeSearch (p, t.1) :=
    Cslib.ForMathlib.ComputablePred.rePred_exists hjoint
  apply hproj.of_eq
  intro p
  rw [mem_family_iff_exists_tests]
  constructor
  · rintro ⟨⟨tests, k⟩, hk, hsearch⟩
    exact ⟨tests, (hRiff ((p.1.1, p.1.2 1), tests)).mpr ⟨k, hk⟩, hsearch⟩
  · rintro ⟨tests, htests, hsearch⟩
    rcases (hRiff ((p.1.1, p.1.2 1), tests)).mp htests with ⟨k, hk⟩
    exact ⟨(tests, k), hk, hsearch⟩

/-- A fixed predictor has at most `κ` messages satisfying the integer agreement threshold, by the
binary Johnson bound. -/
private theorem encard_goodMessages_le
    {N κ : ℕ} (hκ : 2 ≤ κ) (g : BitString (nwBlock N κ) → Bool) :
    (exists_rePred_compressionCandidates_goodMessages N κ g).encard ≤ κ := by
  classical
  let h := nwBlock N κ
  let B : ℕ := 2 ^ h
  let ε : ℝ := Real.sqrt (1 / (2 * (κ : ℝ)))
  have hBcard : Fintype.card (BitString h) = B := by simp [B, h, BitString]
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hεpos : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hεsq : ε ^ 2 = 1 / (2 * (κ : ℝ)) := by
    change (Real.sqrt (1 / (2 * (κ : ℝ)))) ^ 2 = _
    rw [Real.sq_sqrt (by positivity)]
  have hεκ : 1 / (2 * (κ : ℝ)) ≤ ε ^ 2 := by rw [hεsq]
  let S : Set (List Bool) := {z | z.length = N ∧
    (hammingDist (sbCode N κ z) g : ℝ) ≤ (1 / 2 - ε) * (B : ℝ)}
  have hsubset : exists_rePred_compressionCandidates_goodMessages N κ g ⊆ S := by
    intro z hz
    change z.length = N ∧ _ at hz
    rcases hz with ⟨hzlen, hgood⟩
    dsimp only at hgood
    rcases hgood with ⟨hfirst, hsecond⟩
    let agr : ℕ := (Finset.univ.filter fun x : BitString h =>
      g x = sbCode N κ z x).card
    have hfirst' : B ≤ 2 * agr := by simpa [agr, B, h] using hfirst
    have hsecond' : 2 * B ^ 2 ≤ (2 * agr - B) ^ 2 * κ := by
      simpa [agr, B, h] using hsecond
    have hagree : (Finset.univ.filter fun x : BitString h =>
        sbCode N κ z x = g x).card = agr := by simp [agr, eq_comm]
    have hdist : hammingDist (sbCode N κ z) g =
        (Finset.univ.filter fun x : BitString h =>
          sbCode N κ z x ≠ g x).card := by
      unfold hammingDist
      rfl
    have hpartition :
        (Finset.univ.filter fun x : BitString h => sbCode N κ z x = g x).card +
          (Finset.univ.filter fun x : BitString h => sbCode N κ z x ≠ g x).card = B := by
      rw [Finset.card_filter_add_card_filter_not]
      simp [B, hBcard]
    have hpartR :
        ((Finset.univ.filter fun x : BitString h => sbCode N κ z x = g x).card : ℝ) +
          ((Finset.univ.filter fun x : BitString h => sbCode N κ z x ≠ g x).card : ℝ) = B := by
      exact_mod_cast hpartition
    have hcount : (hammingDist (sbCode N κ z) g : ℝ) + (agr : ℝ) = B := by
      rw [hdist, ← hagree]
      linarith [hpartR]
    have hsubcast : ((2 * agr - B : ℕ) : ℝ) = 2 * (agr : ℝ) - (B : ℝ) := by
      rw [Nat.cast_sub (by omega : B ≤ 2 * agr)]
      push_cast
      ring
    have hsecondR :
        2 * (B : ℝ) ^ 2 ≤ (2 * (agr : ℝ) - (B : ℝ)) ^ 2 * (κ : ℝ) := by
      rw [← hsubcast]
      exact_mod_cast hsecond'
    have hscale : 2 * (B : ℝ) ^ 2 / (κ : ℝ) ≤
        (2 * (agr : ℝ) - (B : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hκpos]
      exact hsecondR
    have hrootSq : (2 * ε * (B : ℝ)) ^ 2 = 2 * (B : ℝ) ^ 2 / (κ : ℝ) := by
      calc
        (2 * ε * (B : ℝ)) ^ 2 = 4 * ε ^ 2 * (B : ℝ) ^ 2 := by ring
        _ = 4 * (1 / (2 * (κ : ℝ))) * (B : ℝ) ^ 2 := by rw [hεsq]
        _ = 2 * (B : ℝ) ^ 2 / (κ : ℝ) := by field_simp; ring
    have hgapSq : (2 * ε * (B : ℝ)) ^ 2 ≤
        (2 * (agr : ℝ) - (B : ℝ)) ^ 2 := hrootSq ▸ hscale
    have hleft : 0 ≤ 2 * ε * (B : ℝ) := by positivity
    have hright : 0 ≤ 2 * (agr : ℝ) - (B : ℝ) := by
      exact_mod_cast (show 0 ≤ 2 * agr - B by omega)
    have hgap : 2 * ε * (B : ℝ) ≤ 2 * (agr : ℝ) - (B : ℝ) :=
      (sq_le_sq₀ hleft hright).1 hgapSq
    have hagreeBound :
        (hammingDist (sbCode N κ z) g : ℝ) ≤ (1 / 2 - ε) * (B : ℝ) := by
      nlinarith [hcount, hgap]
    exact ⟨hzlen, by simpa [S, B, h] using hagreeBound⟩
  have hSfinite : S.Finite := by
    apply (List.finite_length_eq Bool N).subset
    intro z hz
    exact hz.1
  have hj := Cslib.BitString.ncard_setOf_hammingDist_sbCode_le_mul_lt_one
    hκ hεpos hεκ g
  have hscale : (S.ncard : ℝ) * (1 / (κ : ℝ)) < 1 := by
    have heq : 2 * ε ^ 2 = 1 / (κ : ℝ) := by rw [hεsq]; field_simp
    simpa [S, B, h, heq] using hj
  have hncard : (S.ncard : ℝ) < κ := by
    calc
      (S.ncard : ℝ) = (S.ncard : ℝ) * (1 / (κ : ℝ)) * (κ : ℝ) := by
        field_simp [ne_of_gt hκpos]
      _ < 1 * (κ : ℝ) := mul_lt_mul_of_pos_right hscale hκpos
      _ = κ := by ring
  have hSbound : S.encard ≤ κ :=
    Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨hSfinite, by exact_mod_cast hncard.le⟩
  exact (Set.encard_mono hsubset).trans hSbound

/-- The union over the reconstructions and signs costs `M.size + M * 2 ^ a + 1` bits; the final
`clog` term pays for the at most `κ` messages contributed by each fixed predictor. -/
private theorem encard_family_le_of_goodMessages_le
    {F : List Bool → List Bool →. Bool}
    (hlist : ∀ (N M κ : ℕ), 1 ≤ N → 1 ≤ M → 2 ≤ κ →
      ∀ hM : M ≤ (nwMasks N κ).length,
        ∀ (w : List Bool) (test : BitString M → Bool),
          (∀ r : BitString M, test r ∈ F w (List.ofFn r)) →
          ∀ (ρ : Reconstruction (nwDesign N κ M hM)) (e : Bool),
            (exists_rePred_compressionCandidates_goodMessages N κ
              (fun x => Bool.xor e (ρ.guess test x))).encard ≤ κ) :
    ∀ a, (exists_rePred_compressionCandidates_family (F := F) a).encard ≤
      2 ^ (((a.2 1).size + (a.2 1) * 2 ^ (nwArity (a.2 0) (a.2 2) - 1) + 1) +
        Nat.clog 2 (a.2 2)) := by
  classical
  intro a
  by_cases hN : 1 ≤ a.2 0
  · by_cases hMpos : 1 ≤ a.2 1
    · by_cases hκ : 2 ≤ a.2 2
      · by_cases hparams : ∃ hM : a.2 1 ≤ (nwMasks (a.2 0) (a.2 2)).length,
          ∃ test : BitString (a.2 1) → Bool,
            ∀ r : BitString (a.2 1), test r ∈ F a.1 (List.ofFn r)
        · obtain ⟨hM, test, htest⟩ := hparams
          let N := a.2 0
          let M := a.2 1
          let κ := a.2 2
          let D := nwDesign N κ M hM
          let fiber : Reconstruction D × Bool → Set (List Bool) := fun p =>
            exists_rePred_compressionCandidates_goodMessages N κ
              (fun x => Bool.xor p.2 (p.1.guess test x))
          let U : Set (List Bool) := ⋃ p : Reconstruction D × Bool, fiber p
          have hsubset : exists_rePred_compressionCandidates_family (F := F) a ⊆ U := by
            intro z hz
            simp only [exists_rePred_compressionCandidates_family, Set.mem_ofPred_eq] at hz
            rcases hz with ⟨_, _, _, _, hM', test', htest', ρ, e, hmem⟩
            have htestEq : test' = test := by
              funext r
              exact Part.mem_unique (htest' r) (htest r)
            have hMEq : hM' = hM := Subsingleton.elim _ _
            subst test'
            subst hM'
            change z ∈ U
            simp only [U, Set.mem_iUnion]
            exact ⟨(ρ, e), by simpa [fiber] using hmem⟩
          let _ : Finite (Reconstruction D) := finite_reconstruction D
          let _ : Fintype (Reconstruction D) := Fintype.ofFinite _
          have hrec : Fintype.card (Reconstruction D) ≤ M * 2 ^ (M * 2 ^ (nwArity N κ - 1)) := by
            simpa only [Nat.card_eq_fintype_card] using natCard_reconstruction_le D
          have hfiber :
              (∑ p : Reconstruction D × Bool, (fiber p).encard) ≤
                (Fintype.card (Reconstruction D × Bool) : ℕ∞) * κ := by
            calc
              _ ≤ ∑ _p : Reconstruction D × Bool, (κ : ℕ∞) := by
                apply Finset.sum_le_sum
                intro p hp
                exact_mod_cast hlist N M κ hN hMpos hκ hM a.1 test htest p.1 p.2
              _ = _ := by simp
          have hU : U.encard ≤ (Fintype.card (Reconstruction D × Bool) : ℕ∞) * κ := by
            calc
              U.encard ≤ ∑ p ∈ (Finset.univ : Finset (Reconstruction D × Bool)),
                  (fiber p).encard := by
                simpa [U] using Finset.univ.set_encard_biUnion_le fiber
              _ = ∑ p : Reconstruction D × Bool, (fiber p).encard := by simp
              _ ≤ _ := hfiber
          have hcount : Fintype.card (Reconstruction D × Bool) * κ ≤
              2 ^ (M.size + M * 2 ^ (nwArity N κ - 1) + 1 + Nat.clog 2 κ) := by
            rw [Fintype.card_prod, Fintype.card_bool]
            have hMpow : M ≤ 2 ^ M.size := Nat.le_of_lt (Nat.lt_size_self M)
            have hκpow : κ ≤ 2 ^ Nat.clog 2 κ := Nat.le_pow_clog Nat.one_lt_two κ
            have hrec' : Fintype.card (Reconstruction D) ≤
                2 ^ M.size * 2 ^ (M * 2 ^ (nwArity N κ - 1)) := by
              exact hrec.trans (Nat.mul_le_mul_right _ hMpow)
            calc
              Fintype.card (Reconstruction D) * 2 * κ ≤
                  (2 ^ M.size) * (2 ^ (M * 2 ^ (nwArity N κ - 1))) * 2 *
                    (2 ^ Nat.clog 2 κ) := by
                calc
                  Fintype.card (Reconstruction D) * 2 * κ =
                      Fintype.card (Reconstruction D) * (2 * κ) := by ring
                  _ ≤ (2 ^ M.size * 2 ^ (M * 2 ^ (nwArity N κ - 1))) *
                      (2 * 2 ^ Nat.clog 2 κ) :=
                    Nat.mul_le_mul hrec' (Nat.mul_le_mul_left 2 hκpow)
                  _ = _ := by ring
              _ = 2 ^ (M.size + M * 2 ^ (nwArity N κ - 1) + 1 + Nat.clog 2 κ) := by
                simp only [pow_add, pow_one]
          have hU' : U.encard ≤
              2 ^ (M.size + M * 2 ^ (nwArity N κ - 1) + 1 + Nat.clog 2 κ) := by
            exact hU.trans (by exact_mod_cast hcount)
          calc
            (exists_rePred_compressionCandidates_family (F := F) a).encard ≤ U.encard :=
              Set.encard_mono hsubset
            _ ≤ _ := by simpa [N, M, κ] using hU'
        · have hempty : exists_rePred_compressionCandidates_family (F := F) a = ∅ := by
            ext z
            simp only [exists_rePred_compressionCandidates_family, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, iff_false]
            intro hz
            rcases hz with ⟨_, _, _, _, hM, test, htest, _, _, _⟩
            exact hparams ⟨hM, test, htest⟩
          simp [hempty]
      · simp [exists_rePred_compressionCandidates_family, hκ]
    · simp [exists_rePred_compressionCandidates_family, hMpos]
  · simp [exists_rePred_compressionCandidates_family, hN]

/-- A uniformly recursively enumerable family of small sets of candidates for the compression
theorem: for valid parameters it contains every message `z` of length `N` whose codeword agrees
with a signed reconstruction for a test computed from `w` on a fraction at least `1/2 + 1/√(2κ)`
of the positions, written in integers. -/
theorem exists_rePred_compressionCandidates {F : List Bool → List Bool →. Bool}
    (hF : Partrec₂ F) :
    ∃ W : List Bool × (Fin 3 → ℕ) → Set (List Bool),
      (REPred fun p : (List Bool × (Fin 3 → ℕ)) × List Bool => p.2 ∈ W p.1) ∧
      (∀ a, (W a).encard ≤
        2 ^ (((a.2 1).size + (a.2 1) * 2 ^ (nwArity (a.2 0) (a.2 2) - 1) + 1) +
          Nat.clog 2 (a.2 2))) ∧
      ∀ (N M κ : ℕ), 1 ≤ N → 1 ≤ M → 2 ≤ κ → ∀ hM : M ≤ (nwMasks N κ).length,
        ∀ (w z : List Bool) (test : BitString M → Bool), z.length = N →
          (∀ r : BitString M, test r ∈ F w (List.ofFn r)) →
          ∀ (ρ : Reconstruction (nwDesign N κ M hM)) (e : Bool),
            let agr := (Finset.univ.filter fun x : BitString (nwBlock N κ) =>
              Bool.xor e (ρ.guess test x) = sbCode N κ z x).card
            2 ^ nwBlock N κ ≤ 2 * agr →
            2 * (2 ^ nwBlock N κ) ^ 2 ≤ (2 * agr - 2 ^ nwBlock N κ) ^ 2 * κ →
            z ∈ W (w, ![N, M, κ]) := by
  classical
  let W : List Bool × (Fin 3 → ℕ) → Set (List Bool) :=
    exists_rePred_compressionCandidates_family (F := F)
  refine ⟨W, ?_, ?_, ?_⟩
  · exact rePred_mem_candidateFamily hF
  · apply encard_family_le_of_goodMessages_le
    intro N M κ hN hMpos hκ hM w test htest ρ e
    exact encard_goodMessages_le hκ _
  · intro N M κ hN hMpos hκ hM w z test hz htest ρ e agr hfirst hsecond
    change z ∈ exists_rePred_compressionCandidates_family (F := F) (w, ![N, M, κ])
    simp only [exists_rePred_compressionCandidates_family, Set.mem_ofPred_eq]
    refine ⟨hN, hMpos, hκ, hz, hM, test, htest, ρ, e, ?_⟩
    change z ∈ exists_rePred_compressionCandidates_goodMessages N κ
      (fun x => Bool.xor e (ρ.guess test x))
    exact ⟨hz, hfirst, hsecond⟩

private theorem primrec_candidateExponent :
    Primrec (fun a : List Bool × (Fin 3 → ℕ) =>
      ((a.2 1).size + (a.2 1) * 2 ^ (nwArity (a.2 0) (a.2 2) - 1) + 1) +
        Nat.clog 2 (a.2 2)) := by
  have hdegree : Primrec (fun p : ℕ × ℕ => smallBiasDegree p.1 p.2) := by
    have hclog : ∀ n : ℕ, 1 ≤ n → Nat.clog 2 (n + 1) = Nat.log 2 n + 1 := by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      have hpow : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := by
        have hh := Nat.lt_pow_succ_log_self Nat.one_lt_two n
        simpa only [Nat.succ_eq_add_one] using Nat.succ_le_iff.mpr hh
      have hlow : Nat.log 2 n < Nat.clog 2 (n + 1) := by
        rw [Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
        exact (Nat.pow_log_le_self 2 hn0).trans_lt (Nat.lt_succ_self n)
      exact Nat.le_antisymm (Nat.clog_le_of_le_pow hpow) (by omega)
    let hprod : Primrec (fun p : ℕ × ℕ => p.1 * p.2) := Primrec.nat_mul
    let hmax : Primrec (fun p : ℕ × ℕ => max 1 (p.1 * p.2)) :=
      Primrec.nat_max.comp (Primrec.const 1) hprod
    let hsucc : Primrec (fun p : ℕ × ℕ => max 1 (p.1 * p.2) + 1) :=
      Primrec.succ.comp hmax
    exact Nat.primrec_clog_two.comp hsucc |>.of_eq fun p => by
      rcases p with ⟨N, κ⟩
      change Nat.clog 2 (max 1 (N * κ) + 1) = smallBiasDegree N κ
      dsimp [smallBiasDegree]
      exact hclog _ (le_max_left 1 (N * κ))
  have hArity : Primrec (fun p : ℕ × ℕ => nwArity p.1 p.2) := by
    have hsum : Primrec (fun p : ℕ × ℕ => 2 * smallBiasDegree p.1 p.2 + 7) := by
      exact Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hdegree) (Primrec.const 7)
    exact Primrec.nat_div.comp hsum (Primrec.const 8) |>.of_eq fun _ => rfl
  have heval (i : Fin 3) :
      Primrec (fun a : List Bool × (Fin 3 → ℕ) => a.2 i) :=
    Primrec.fin_app.comp (Primrec.snd.comp Primrec.id) (Primrec.const i)
  let n := heval 0
  let m := heval 1
  let k := heval 2
  let hN : Primrec (fun a : List Bool × (Fin 3 → ℕ) => nwArity (a.2 0) (a.2 2)) :=
    hArity.comp (Primrec.pair n k)
  let ha : Primrec (fun a : List Bool × (Fin 3 → ℕ) => nwArity (a.2 0) (a.2 2) - 1) :=
    Primrec.nat_sub.comp hN (Primrec.const 1)
  let hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let hp : Primrec (fun a : List Bool × (Fin 3 → ℕ) => 2 ^ (nwArity (a.2 0) (a.2 2) - 1)) :=
    hpow.comp (Primrec.const 2) ha
  let hs : Primrec (fun a : List Bool × (Fin 3 → ℕ) => (a.2 1).size) :=
    Nat.primrec_size.comp m
  let hc : Primrec (fun a : List Bool × (Fin 3 → ℕ) => Nat.clog 2 (a.2 2)) :=
    Nat.primrec_clog_two.comp k
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp hs (Primrec.nat_mul.comp m hp)) (Primrec.const 1)) hc

private theorem exists_reconstruction_agree_of_abs_diff_ge
    {N M κ : ℕ} (hMpos : 1 ≤ M) (hκ : 2 ≤ κ)
    (hM : M ≤ (nwMasks N κ).length) (z : List Bool) (test : BitString M → Bool)
    (η : ℝ) (hηpos : 0 < η) (hηsq : 1 / (2 * κ : ℝ) ≤ (η / M) ^ 2)
    (hη : η ≤ |((Finset.univ.filter fun s : BitString (nwSeed N κ) =>
        test (generator (nwDesign N κ M hM) (sbCode N κ z) s) = true).card : ℝ) /
          2 ^ nwSeed N κ -
        ((Finset.univ.filter fun r : BitString M => test r = true).card : ℝ) / 2 ^ M|) :
    ∃ (ρ : Reconstruction (nwDesign N κ M hM)) (e : Bool),
      let agr := (Finset.univ.filter fun x : BitString (nwBlock N κ) =>
        Bool.xor e (ρ.guess test x) = sbCode N κ z x).card
      2 ^ nwBlock N κ ≤ 2 * agr ∧
        2 * (2 ^ nwBlock N κ) ^ 2 ≤ (2 * agr - 2 ^ nwBlock N κ) ^ 2 * κ := by
  obtain ⟨ρ, e, hagree⟩ := exists_reconstruction_card_agree
    (nwDesign N κ M hM) (sbCode N κ z) test (by omega) hη
  let B : ℕ := 2 ^ nwBlock N κ
  let A : ℕ := (Finset.univ.filter fun x : BitString (nwBlock N κ) =>
    Bool.xor e (ρ.guess test x) = sbCode N κ z x).card
  let q : ℝ := η / (M : ℝ)
  have hMreal : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hqpos : 0 < q := div_pos hηpos hMreal
  have hqsq : 1 / (2 * (κ : ℝ)) ≤ q ^ 2 := by simpa [q] using hηsq
  have hagree' : (1 / 2 + q) * (B : ℝ) ≤ (A : ℝ) := by
    simpa [q, B, A] using hagree
  have hqB : 0 ≤ q * (B : ℝ) := mul_nonneg hqpos.le (by positivity)
  have hfirstR : (B : ℝ) ≤ 2 * (A : ℝ) := by nlinarith
  have hgaplarge : 2 * q * (B : ℝ) ≤ 2 * (A : ℝ) - (B : ℝ) := by nlinarith
  have hleft : 0 ≤ 2 * q * (B : ℝ) := by positivity
  have hright : 0 ≤ 2 * (A : ℝ) - (B : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hqsq (show 0 ≤ 2 * (κ : ℝ) by positivity)
  have hqκ : (2 : ℝ) ≤ 4 * q ^ 2 * (κ : ℝ) := by
    have hscaled : 1 ≤ q ^ 2 * (2 * (κ : ℝ)) := by
      calc
        1 = (1 / (2 * (κ : ℝ))) * (2 * (κ : ℝ)) := by field_simp
        _ ≤ q ^ 2 * (2 * (κ : ℝ)) := hmul
    nlinarith
  have hsq : (2 * q * (B : ℝ)) ^ 2 ≤ (2 * (A : ℝ) - (B : ℝ)) ^ 2 :=
    (sq_le_sq₀ hleft hright).2 hgaplarge
  have hsecondR : 2 * (B : ℝ) ^ 2 ≤ (2 * (A : ℝ) - (B : ℝ)) ^ 2 * (κ : ℝ) := by
    calc
      2 * (B : ℝ) ^ 2 ≤ (4 * q ^ 2 * (κ : ℝ)) * (B : ℝ) ^ 2 := by
        have hmul' := mul_le_mul_of_nonneg_right hqκ (sq_nonneg (B : ℝ))
        nlinarith
      _ = (2 * q * (B : ℝ)) ^ 2 * (κ : ℝ) := by ring
      _ ≤ (2 * (A : ℝ) - (B : ℝ)) ^ 2 * (κ : ℝ) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
  have hfirst : B ≤ 2 * A := by exact_mod_cast hfirstR
  have hsecond : 2 * B ^ 2 ≤ (2 * A - B) ^ 2 * κ := by
    exact_mod_cast hsecondR
  refine ⟨ρ, e, ?_⟩
  dsimp only
  exact ⟨by simpa [A, B] using hfirst, by simpa [A, B] using hsecond⟩

/-- Node 9.3.4 (compression). Let `F` be a partial recursive function of an advice word and a
test input. There is a constant `c` such that for all `N, M ≥ 1`, `κ ≥ 2` with `M` at most the
number of masks, every advice `w`, every string `z` of length `N` and every `η > 0` with
`1/(2κ) ≤ (η/M)²`: if the test `F w`, defined on all inputs of length `M`, distinguishes the
generator built from the codeword of `z` with gap `η`, then
`K z ≤ K w + |sd N| + |sd M| + |sd κ| + (size M + M 2^a + 1) + clog₂ κ + c`, where `a` is the
overlap of the design. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_of_generator_distinguished
    (hU : IsOptimalPrefix U) {F : List Bool → List Bool →. Bool} (hF : Partrec₂ F) :
    ∃ c : ℕ, ∀ (N M κ : ℕ), 1 ≤ N → 1 ≤ M → 2 ≤ κ → ∀ hM : M ≤ (nwMasks N κ).length,
      ∀ (w z : List Bool) (test : BitString M → Bool), z.length = N →
        (∀ r : BitString M, test r ∈ F w (List.ofFn r)) →
        ∀ η : ℝ, 0 < η → 1 / (2 * κ : ℝ) ≤ (η / M) ^ 2 →
          η ≤ |((Finset.univ.filter fun s : BitString (nwSeed N κ) =>
              test (generator (nwDesign N κ M hM) (sbCode N κ z) s) = true).card : ℝ) /
                2 ^ nwSeed N κ -
            ((Finset.univ.filter fun r : BitString M => test r = true).card : ℝ) / 2 ^ M| →
          U.ecomplexity z ≤ U.ecomplexity w +
            (((sdNat N).length + (sdNat M).length + (sdNat κ).length +
              (M.size + M * 2 ^ (nwArity N κ - 1) + 1) + Nat.clog 2 κ + c : ℕ) : ℕ∞) := by
  classical
  obtain ⟨W, hW, hcard, hcontains⟩ := exists_rePred_compressionCandidates hF
  let t : List Bool × (Fin 3 → ℕ) → ℕ := fun a =>
    ((a.2 1).size + (a.2 1) * 2 ^ (nwArity (a.2 0) (a.2 2) - 1) + 1) +
      Nat.clog 2 (a.2 2)
  have ht : Computable t := by
    dsimp [t]
    exact primrec_candidateExponent.to_comp
  have hcard' : ∀ a, (W a).encard ≤ 2 ^ t a := by
    intro a
    simpa [t] using hcard a
  obtain ⟨c, hbound⟩ :=
    hU.exists_ecomplexity_le_ecomplexity_add_sum_sdNat hW ht hcard'
  refine ⟨c, ?_⟩
  intro N M κ hN hMpos hκ hM w z test hz htest η hηpos hηsq hη
  obtain ⟨ρ, e, hAgree⟩ :=
    exists_reconstruction_agree_of_abs_diff_ge
      hMpos hκ hM z test η hηpos hηsq hη
  have hzW : z ∈ W (w, ![N, M, κ]) := by
    exact hcontains N M κ hN hMpos hκ hM w z test hz htest ρ e hAgree.1 hAgree.2
  have hresult := hbound w ![N, M, κ] z hzW
  have hlength :
      (∑ i : Fin 3, (sdNat (![N, M, κ] i)).length) + t (w, ![N, M, κ]) + c =
        (sdNat N).length + (sdNat M).length + (sdNat κ).length +
          (M.size + M * 2 ^ (nwArity N κ - 1) + 1) + Nat.clog 2 κ + c := by
    simp [t, Fin.sum_univ_succ]
    omega
  rw [← hlength]
  exact hresult

end Cslib.Kolmogorov
