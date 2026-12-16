/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Classes.Nonadaptive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Blocks of coins

Counting over words of coins that are split into blocks: two blocks, `k` blocks of equal length
with a conjunction, a disjunction or a majority of events of the blocks; and the nonadaptive
procedure that runs a given procedure on each of `k` blocks of coins and accepts if all runs
accept.

## Main results

* `Cslib.Complexity.card_filter_append_ge`: two blocks.
* `Cslib.Complexity.card_filter_forall_block_eq`: independent repetitions multiply.
* `Cslib.Complexity.card_filter_exists_block_ge`: `3 L` repetitions of an event of probability
  `1 / L`.
* `Cslib.Complexity.card_filter_half_bad_blocks_le`: the tail bound for a majority.
* `Cslib.Complexity.NonadaptiveProc.exists_forall_blocks`: repetition of a nonadaptive procedure.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

open Classical in
/-- Counting over two blocks of coins: if at least `a` words `e` of `m₁` bits are good, and for
every good `e` at least `b` words `ρ` of `m₂` bits satisfy `P e ρ`, then at least `a * b` words
of `m₁ + m₂` bits satisfy `P` on their two blocks. -/
theorem card_filter_append_ge {m₁ m₂ a b : ℕ} {G : BitString m₁ → Prop}
    {P : List Bool → List Bool → Prop} (hG : a ≤ (Finset.univ.filter G).card)
    (hP : ∀ e : BitString m₁, G e →
      b ≤ (Finset.univ.filter fun ρ : BitString m₂ => P (List.ofFn e) (List.ofFn ρ)).card) :
    a * b ≤ (Finset.univ.filter fun r : BitString (m₁ + m₂) =>
      P ((List.ofFn r).take m₁) ((List.ofFn r).drop m₁)).card := by
  rw [BitString.card_filter_ofFn_add m₁ m₂ P]
  calc
    a * b ≤ (Finset.univ.filter G).card * b := Nat.mul_le_mul_right _ hG
    _ = ∑ e ∈ (Finset.univ.filter G), b := by simp
    _ ≤ ∑ e ∈ (Finset.univ.filter G),
        (Finset.univ.filter fun ρ : BitString m₂ => P (List.ofFn e) (List.ofFn ρ)).card := by
      apply Finset.sum_le_sum
      intro e he
      exact hP e (Finset.mem_filter.mp he).2
    _ ≤ ∑ e : BitString m₁,
        (Finset.univ.filter fun ρ : BitString m₂ => P (List.ofFn e) (List.ofFn ρ)).card := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

open Classical in
/-- Independent repetitions: the words of `k` blocks of `m` bits all of whose blocks are good are
counted by the `k`-th power of the number of good words of `m` bits. -/
theorem card_filter_forall_block_eq {m k : ℕ} (G : List Bool → Prop) :
    (Finset.univ.filter fun r : BitString (k * m) =>
      ∀ j < k, G (((List.ofFn r).drop (j * m)).take m)).card =
      (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card ^ k := by
  classical
  let g : BitString m → Prop := fun e => G (List.ofFn e)
  have hpred (r : BitString (k * m)) :
      (∀ j < k, G (((List.ofFn r).drop (j * m)).take m)) ↔
        ∀ i : Fin k, g (BitString.block r i) := by
    constructor
    · intro h i
      simpa [g, BitString.listBlock, ← BitString.listBlock_ofFn] using h i i.isLt
    · intro h j hj
      simpa [g, BitString.listBlock, ← BitString.listBlock_ofFn] using h ⟨j, hj⟩
  calc
    _ = (Finset.univ.filter fun r : BitString (k * m) =>
        ∀ i : Fin k, g (BitString.block r i)).card := by
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpred r
    _ = (Finset.univ.filter fun e : BitString m => g e).card ^ k := by
      simpa only [g] using (BitString.card_filter_forall_block k m g)

private lemma card_filter_exists_block_ge_ratio {L r : ℕ}
    (hL : 0 < L) (hr : 3 * L ≤ r) :
    8 * (L - 1) ^ r ≤ L ^ r := by
  by_cases hLone : L = 1
  · subst L
    have hrpos : 0 < r := by omega
    simp [Nat.zero_pow hrpos]
  have hLtwo : 2 ≤ L := by omega
  have hLpos : 1 ≤ L := by omega
  have hbern : (L - 1) ^ L + L * (L - 1) ^ (L - 1) ≤ L ^ L := by
    simpa [Nat.sub_add_cancel hLpos] using
      (pow_add_mul_le_add_pow (a := L - 1) (b := 1) (by omega) (by omega) L)
  have hterm : (L - 1) ^ L ≤ L * (L - 1) ^ (L - 1) := by
    calc
      (L - 1) ^ L = (L - 1) ^ (L - 1 + 1) := by congr 1; omega
      _ = (L - 1) ^ (L - 1) * (L - 1) := by rw [pow_succ]
      _ ≤ (L - 1) ^ (L - 1) * L :=
        Nat.mul_le_mul_left _ (Nat.sub_le L 1)
      _ = L * (L - 1) ^ (L - 1) := by ac_rfl
  have hhalf : 2 * (L - 1) ^ L ≤ L ^ L := by
    calc
      2 * (L - 1) ^ L = (L - 1) ^ L + (L - 1) ^ L := by omega
      _ ≤ (L - 1) ^ L + L * (L - 1) ^ (L - 1) := Nat.add_le_add_left hterm _
      _ ≤ L ^ L := hbern
  have hbase : 8 * (L - 1) ^ (3 * L) ≤ L ^ (3 * L) := by
    simpa [Nat.mul_pow, pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (Nat.pow_le_pow_left hhalf 3)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  calc
    8 * (L - 1) ^ (3 * L + d) =
        8 * ((L - 1) ^ (3 * L) * (L - 1) ^ d) := by rw [pow_add]
    _ =
        (8 * (L - 1) ^ (3 * L)) * (L - 1) ^ d := by ac_rfl
    _ ≤ L ^ (3 * L) * (L - 1) ^ d := Nat.mul_le_mul_right _ hbase
    _ ≤ L ^ (3 * L) * L ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le L 1) d)
    _ = L ^ (3 * L + d) := by rw [← pow_add]

private lemma card_filter_exists_block_ge_count_bound {L r bad total : ℕ}
    (hL : 0 < L) (hr : 3 * L ≤ r)
    (hbad : L * bad ≤ (L - 1) * total) :
    8 * bad ^ r ≤ total ^ r := by
  have hpow : bad ^ r * L ^ r ≤ total ^ r * (L - 1) ^ r := by
    simpa [Nat.mul_pow, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (Nat.pow_le_pow_left hbad r)
  have hratio := card_filter_exists_block_ge_ratio hL hr
  have hcomp : (8 * bad ^ r) * L ^ r ≤ total ^ r * L ^ r := by
    calc
      (8 * bad ^ r) * L ^ r = 8 * (bad ^ r * L ^ r) := by ac_rfl
      _ ≤ 8 * (total ^ r * (L - 1) ^ r) := Nat.mul_le_mul_left 8 hpow
      _ = total ^ r * (8 * (L - 1) ^ r) := by ac_rfl
      _ ≤ total ^ r * L ^ r := Nat.mul_le_mul_left _ hratio
  exact Nat.le_of_mul_le_mul_right hcomp (Nat.pow_pos hL)

open Classical in
/-- Independent repetitions: if at least a `1 / L` fraction of the words of `m` bits are good,
then among `r ≥ 3 L` independent words some word is good with probability at least `7 / 8`
(the failure probability is at most `(1 - 1 / L) ^ (3 L) ≤ e⁻³`). -/
theorem card_filter_exists_block_ge {m L r : ℕ} {G : List Bool → Prop}
    (hG : 2 ^ m ≤ L * (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card)
    (hr : 3 * L ≤ r) :
    7 * 2 ^ (r * m) ≤
      8 * (Finset.univ.filter fun e : BitString (r * m) =>
        ∃ j < r, G (((List.ofFn e).drop (j * m)).take m)).card := by
  classical
  let good : ℕ := (Finset.univ.filter fun e : BitString m => G (List.ofFn e)).card
  let bad : ℕ := (@Finset.filter (BitString m) (fun e => ¬ G (List.ofFn e))
    (fun e => Classical.propDecidable (¬ G (List.ofFn e))) Finset.univ).card
  let total : ℕ := (Finset.univ : Finset (BitString m)).card
  let blockGood : BitString (r * m) → Prop := fun e =>
    ∃ j < r, G (((List.ofFn e).drop (j * m)).take m)
  let goodBlocks : ℕ := (Finset.univ.filter blockGood).card
  let badBlocks : ℕ := (Finset.univ.filter fun e => ¬ blockGood e).card
  let totalBlocks : ℕ := (Finset.univ : Finset (BitString (r * m))).card
  have hL : 0 < L := by
    by_contra hn
    have hLzero : L = 0 := by omega
    subst L
    have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
    omega
  have htotal : total = 2 ^ m := by
    simp [total, BitString]
  have hbadFilter :
      Finset.univ.filter (fun e : BitString m => ¬ G (List.ofFn e)) =
        @Finset.filter (BitString m) (fun e => ¬ G (List.ofFn e))
          (fun e => Classical.propDecidable (¬ G (List.ofFn e))) Finset.univ := by
    ext e
    simp
  have hpart : good +
      (Finset.univ.filter fun e : BitString m => ¬ G (List.ofFn e)).card = total := by
    simpa [good, total, BitString] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString m)))
        (p := fun e => G (List.ofFn e)))
  have hpartition : good + bad = total := by
    calc
      good + bad = good +
          (Finset.univ.filter fun e : BitString m => ¬ G (List.ofFn e)).card := by
        congr 1
        exact (congrArg Finset.card hbadFilter).symm
      _ = total := hpart
  have hgood : good + bad ≤ L * good := by
    calc
      good + bad = 2 ^ m := by rw [hpartition, htotal]
      _ ≤ L * good := by simpa [good] using hG
  have hLrepr : L = (L - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ L)).symm
  have hmulrepr : L * good = (L - 1) * good + good := by
    rw [hLrepr, Nat.add_mul]
    simp
  have hbadGood : bad ≤ (L - 1) * good := by
    rw [hmulrepr] at hgood
    omega
  have hbad : L * bad ≤ (L - 1) * 2 ^ m := by
    calc
      L * bad = (L - 1) * bad + bad := by
        rw [hLrepr, Nat.add_mul]
        simp
      _ = bad + (L - 1) * bad := by omega
      _ ≤ (L - 1) * good + (L - 1) * bad :=
        Nat.add_le_add_right hbadGood ((L - 1) * bad)
      _ = (L - 1) * (good + bad) := by rw [Nat.mul_add]
      _ = (L - 1) * 2 ^ m := by rw [hpartition, htotal]
  have hfailPow : badBlocks = bad ^ r := by
    let blockBad : BitString (r * m) → Prop := fun e =>
      ∀ j < r, ¬ G (((List.ofFn e).drop (j * m)).take m)
    let qDec : DecidablePred blockBad := fun e =>
      @Nat.decidableBallLT r
        (fun j _ => ¬ G (((List.ofFn e).drop (j * m)).take m))
        (fun j _ => Classical.propDecidable (¬ G (((List.ofFn e).drop (j * m)).take m)))
    let wordBad : BitString m → Prop := fun e => ¬ G (List.ofFn e)
    let wordBadDec : DecidablePred wordBad := fun e => Classical.propDecidable (wordBad e)
    have hfilter :
        Finset.univ.filter (fun e : BitString (r * m) => ¬ blockGood e) =
          Finset.univ.filter blockBad := by
      apply Finset.filter_congr
      intro e he
      simp [blockGood, blockBad]
    have hcount :
        (@Finset.filter (BitString (r * m)) blockBad qDec Finset.univ).card =
          (@Finset.filter (BitString m) wordBad wordBadDec Finset.univ).card ^ r :=
      card_filter_forall_block_eq (m := m) (k := r) (fun s => ¬ G s)
    calc
      badBlocks = (Finset.univ.filter fun e : BitString (r * m) => ¬ blockGood e).card := rfl
      _ = (Finset.univ.filter blockBad).card := congrArg Finset.card hfilter
      _ = (@Finset.filter (BitString (r * m)) blockBad qDec Finset.univ).card := by
        exact congrArg Finset.card
          (Finset.filter_congr_decidable Finset.univ blockBad qDec).symm
      _ = (@Finset.filter (BitString m) wordBad wordBadDec Finset.univ).card ^ r := hcount
      _ = bad ^ r := by
        rfl
  have hsplitBlocks : goodBlocks + badBlocks = totalBlocks := by
    simpa [goodBlocks, badBlocks, totalBlocks, blockGood] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString (r * m))))
        (p := fun e : BitString (r * m) => blockGood e))
  have htotalBlocks : totalBlocks = 2 ^ (r * m) := by
    simp [totalBlocks, BitString]
  have hnum : 8 * bad ^ r ≤ (2 ^ m) ^ r :=
    card_filter_exists_block_ge_count_bound hL hr hbad
  have hbadBound : 8 * badBlocks ≤ totalBlocks := by
    rw [hfailPow, htotalBlocks]
    calc
      8 * bad ^ r ≤ (2 ^ m) ^ r := hnum
      _ = 2 ^ (r * m) := by
        rw [← pow_mul]
        exact congrArg (fun n : ℕ => 2 ^ n) (Nat.mul_comm m r)
  have hsuccess : 7 * totalBlocks ≤ 8 * goodBlocks := by omega
  rw [← htotalBlocks]
  change 7 * totalBlocks ≤ 8 * goodBlocks
  exact hsuccess

private theorem two_pow_mul_card_filter_half_bad_le
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {M : ℕ} (G : Finset Ω)
    (hBad : 16 * (Fintype.card Ω - G.card) ≤ Fintype.card Ω) :
    2 ^ M * (Finset.univ.filter fun ω : Fin M → Ω =>
      M ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card).card ≤ Fintype.card Ω ^ M := by
  classical
  let N := Fintype.card Ω
  have hGN : G.card ≤ N := Finset.card_le_univ G
  have hGpart : N - G.card + G.card = N := Nat.sub_add_cancel hGN
  have hGhalf : N ≤ 2 * G.card := by omega
  have hprod : 16 * G.card * (N - G.card) ≤ N ^ 2 := by
    calc
      16 * G.card * (N - G.card) = G.card * (16 * (N - G.card)) := by ring
      _ ≤ G.card * N := Nat.mul_le_mul_left _ hBad
      _ ≤ N * N := Nat.mul_le_mul_right N hGN
      _ = N ^ 2 := by rw [pow_two]
  have hpartition {n : ℕ} (ω : Fin n → Ω) :
      (Finset.univ.filter fun i : Fin n => ω i ∈ G).card +
        (Finset.univ.filter fun i : Fin n => ω i ∉ G).card = n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => ω i ∈ G)
    simpa using h
  have hEven (r : ℕ) :
      2 ^ (2 * r) * (Finset.univ.filter fun ω : Fin (2 * r) → Ω =>
        2 * r ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card).card ≤ N ^ (2 * r) := by
    have hset :
        (Finset.univ.filter fun ω : Fin (2 * r) → Ω =>
          2 * r ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card) =
        (Finset.univ.filter fun ω : Fin (2 * r) → Ω =>
          (Finset.univ.filter fun i => ω i ∈ G).card ≤ r) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := hpartition ω
      omega
    have htail := _root_.Cslib.card_filter_card_filter_le_le_pow G hGhalf r
    have hpow : 2 ^ (2 * r) = 4 ^ r := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      rw [← pow_mul]
    calc
      2 ^ (2 * r) * _ = 4 ^ r *
          (Finset.univ.filter fun ω : Fin (2 * r) → Ω =>
            (Finset.univ.filter fun i => ω i ∈ G).card ≤ r).card := by rw [hpow, hset]
      _ ≤ 4 ^ r * (4 * G.card * (N - G.card)) ^ r := Nat.mul_le_mul_left _ htail
      _ = (16 * G.card * (N - G.card)) ^ r := by
        rw [← mul_pow]
        congr 1
        ring
      _ ≤ (N ^ 2) ^ r := Nat.pow_le_pow_left hprod r
      _ = N ^ (2 * r) := by rw [pow_mul]
  have hshape : ∃ r, M = 2 * r ∨ M = 2 * r + 1 := by
    rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, Or.inl (by omega)⟩
    · exact ⟨r, Or.inr (by omega)⟩
  obtain ⟨r, hr | hr⟩ := hshape
  · subst M
    exact hEven r
  · subst M
    let A : Finset (Fin (2 * r + 1) → Ω) :=
      Finset.univ.filter fun ω => (Finset.univ.filter fun i => ω i ∈ G).card ≤ r
    let E : Finset (Fin (2 * (r + 1)) → Ω) :=
      Finset.univ.filter fun ω => (Finset.univ.filter fun i => ω i ∈ G).card ≤ r + 1
    have hA :
        (Finset.univ.filter fun ω : Fin (2 * r + 1) → Ω =>
          2 * r + 1 ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card) = A := by
      ext ω
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := hpartition ω
      omega
    have hE : E =
        (Finset.univ.filter fun ω : Fin (2 * (r + 1)) → Ω =>
          2 * (r + 1) ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card) := by
      ext ω
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := hpartition ω
      omega
    have hEbound : 2 ^ (2 * (r + 1)) * E.card ≤ N ^ (2 * (r + 1)) := by
      rw [hE]
      exact hEven (r + 1)
    let f : Ω × (Fin (2 * r + 1) → Ω) ≃ (Fin (2 * (r + 1)) → Ω) :=
      Fin.snocEquiv (fun _ : Fin ((2 * r + 1) + 1) => Ω)
    have himage : (Finset.univ ×ˢ A).image f ⊆ E := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      have hpA : p.2 ∈ A := (Finset.mem_product.mp hp).2
      let tau : Fin (2 * (r + 1)) → Ω :=
        Fin.snoc (α := fun _ : Fin ((2 * r + 1) + 1) => Ω) p.2 p.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E]
      change (Finset.univ.filter fun i : Fin (2 * (r + 1)) =>
        tau i ∈ G).card ≤ r + 1
      have hold := hpartition p.2
      have hnew := hpartition tau
      have hbadle :
          (Finset.univ.filter fun i : Fin (2 * r + 1) => p.2 i ∉ G).card ≤
            (Finset.univ.filter fun i : Fin (2 * (r + 1)) => tau i ∉ G).card := by
        apply Finset.card_le_card_of_injOn Fin.castSucc
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          change (Fin.snoc (α := fun _ : Fin ((2 * r + 1) + 1) => Ω) p.2 p.1 i.castSucc) ∉ G
          simpa only [Fin.snoc_castSucc] using hi
        · intro i hi j hj hij
          exact (Fin.castSucc_injective (2 * r + 1)) hij
      have hold' : (Finset.univ.filter fun i : Fin (2 * r + 1) => p.2 i ∈ G).card ≤ r := by
        simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hpA
      have hnew' :
          (Finset.univ.filter fun i : Fin (2 * (r + 1)) => tau i ∈ G).card +
            (Finset.univ.filter fun i : Fin (2 * (r + 1)) => tau i ∉ G).card =
              2 * (r + 1) := by simpa [tau] using hnew
      omega
    have hcount : N * A.card ≤ E.card := by
      have hcard := Finset.card_le_card himage
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_product,
        Finset.card_univ] at hcard
      simpa [N] using hcard
    rw [hA]
    have hscaled :
        N * (2 ^ (2 * (r + 1)) * A.card) ≤ N * N ^ (2 * r + 1) := by
      calc
        N * (2 ^ (2 * (r + 1)) * A.card) =
            2 ^ (2 * (r + 1)) * (N * A.card) := by ring
        _ ≤ 2 ^ (2 * (r + 1)) * E.card := Nat.mul_le_mul_left _ hcount
        _ ≤ N ^ (2 * (r + 1)) := hEbound
        _ = N * N ^ (2 * r + 1) := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ]
          ring
    have hcancel := Nat.le_of_mul_le_mul_left hscaled (Fintype.card_pos_iff.mpr ‹Nonempty Ω›)
    have hpow : 2 ^ (2 * r + 1) ≤ 2 ^ (2 * (r + 1)) := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ]
      calc
        2 ^ (2 * r + 1) = 2 ^ (2 * r + 1) * 1 := by simp
        _ ≤ 2 ^ (2 * r + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    calc
      2 ^ (2 * r + 1) * _ ≤ 2 ^ (2 * (r + 1)) * A.card :=
        Nat.mul_le_mul_right _ hpow
      _ ≤ N ^ (2 * r + 1) := hcancel

private theorem card_filter_half_bad_blocks_le_range_fin {M : ℕ} (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.range M).filter P).card =
      (Finset.univ.filter fun i : Fin M => P i.val).card := by
  classical
  refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)⟩)
    ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hj).2
  · intro j hj k hk h
    exact congrArg Fin.val h
  · intro i hi
    refine ⟨i.val, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩

open Classical in
/-- The tail bound for a majority: if at most a `1 / 16` fraction of the words of `m` bits are
bad, then among `M` independent words at least half are bad with probability at most `2 ^ (-M)`
(at most `C(M, ⌈M / 2⌉) · 16 ^ (-⌈M / 2⌉) ≤ 2 ^ M · 4 ^ (-M)`). -/
theorem card_filter_half_bad_blocks_le {m M : ℕ} {Bad : List Bool → Prop}
    (hBad : 16 * (Finset.univ.filter fun e : BitString m => Bad (List.ofFn e)).card ≤ 2 ^ m) :
    2 ^ M * (Finset.univ.filter fun r : BitString (M * m) =>
      M ≤ 2 * ((Finset.range M).filter fun j =>
        Bad (((List.ofFn r).drop (j * m)).take m)).card).card ≤ 2 ^ (M * m) := by
  classical
  let G : Finset (BitString m) :=
    Finset.univ.filter fun e => ¬Bad (List.ofFn e)
  let B : Finset (BitString m) :=
    Finset.univ.filter fun e => Bad (List.ofFn e)
  let N := Fintype.card (BitString m)
  have hN : N = 2 ^ m := by simp [N]
  have hparts : B.card + G.card = N := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString m))) (p := fun e => Bad (List.ofFn e))
    simpa [B, G, N] using h
  have hbad : 16 * B.card ≤ N := by simpa [B, hN] using hBad
  have hsub : N - G.card = B.card := by omega
  have hAux : 16 * (Fintype.card (BitString m) - G.card) ≤ Fintype.card (BitString m) := by
    change 16 * (N - G.card) ≤ N
    rw [hsub, hN]
    exact hBad
  let badRangeCount (r : BitString (M * m)) :=
    ((Finset.range M).filter fun j =>
      Bad (((List.ofFn r).drop (j * m)).take m)).card
  let badBlockCount (r : BitString (M * m)) :=
    (Finset.univ.filter fun i : Fin M =>
      Bad (List.ofFn (BitString.block r i))).card
  have hcount (r : BitString (M * m)) : badRangeCount r = badBlockCount r := by
    unfold badRangeCount badBlockCount
    rw [card_filter_half_bad_blocks_le_range_fin]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Bad (BitString.listBlock m (List.ofFn r) i.val) ↔ _
    rw [BitString.listBlock_ofFn r i]
  have hset :
      (Finset.univ.filter fun r : BitString (M * m) => M ≤ 2 * badRangeCount r) =
      (Finset.univ.filter fun r : BitString (M * m) => M ≤ 2 * badBlockCount r) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcount r]
  have hblocks :
      (Finset.univ.filter fun r : BitString (M * m) => M ≤ 2 * badBlockCount r).card =
      (Finset.univ.filter fun ω : Fin M → BitString m =>
        M ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card).card := by
    apply Finset.card_equiv (BitString.blocksEquiv (m := M) (k := m))
    intro r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.blocksEquiv_apply]
    simp [badBlockCount, G]
  calc
    2 ^ M * (Finset.univ.filter fun r : BitString (M * m) => M ≤ 2 * badRangeCount r).card =
        2 ^ M * (Finset.univ.filter fun ω : Fin M → BitString m =>
          M ≤ 2 * (Finset.univ.filter fun i => ω i ∉ G).card).card := by
            rw [hset, hblocks]
    _ ≤ Fintype.card (BitString m) ^ M := two_pow_mul_card_filter_half_bad_le G hAux
    _ = 2 ^ (M * m) := by
      change N ^ M = 2 ^ (M * m)
      rw [hN, ← pow_mul, Nat.mul_comm]

/-- Repetition of a nonadaptive procedure: for a procedure `P` on an input and a word of coins,
and numbers `m i` of coins and `k i` of repetitions computable in polynomial time in unary, one
nonadaptive procedure runs `P` on each of the first `k i` blocks of `m i` coins and accepts if
all runs accept. -/
theorem NonadaptiveProc.exists_forall_blocks {I : Type} {encI : I ↪ List Bool}
    (P : NonadaptiveProc (encProd encI encBits) encBool) {m k : I → ℕ}
    (hm : ComputableInPolyTime m encI encUnary) (hk : ComputableInPolyTime k encI encUnary) :
    ∃ P' : NonadaptiveProc (encProd encI encBits) encBool,
      ∀ (B : Set (List Bool)) (i : I) (r : List Bool),
        P'.run B (i, r) = true ↔
          ∀ j < k i, P.run B (i, (r.drop (j * m i)).take (m i)) = true := by
  let items : I × List Bool → List (I × List Bool) := fun p =>
    (List.range (k p.1)).map fun j =>
      (p.1, (p.2.drop (j * m p.1)).take (m p.1))
  have hitems : ComputableInPolyTime items (encProd encI encBits)
      (encList (encProd encI encBits)) := by
    have hrange : ComputableInPolyTime (fun p : I × List Bool => List.range (k p.1))
        (encProd encI encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp (hk.comp (ComputableInPolyTime.fst encI encBits))
    have hstep : ComputableInPolyTime
        (fun p : (I × List Bool) × ℕ =>
          (p.1.1, (p.1.2.drop (p.2 * m p.1.1)).take (m p.1.1)))
        (encProd (encProd encI encBits) encUnary) (encProd encI encBits) := by
      have hinput := ComputableInPolyTime.fst (encProd encI encBits) encUnary
      have hi := (ComputableInPolyTime.fst encI encBits).comp hinput
      have hbits := (ComputableInPolyTime.snd encI encBits).comp hinput
      have hindex := ComputableInPolyTime.snd (encProd encI encBits) encUnary
      have hmarg := hm.comp hi
      have hstart := ComputableInPolyTime.unary_mul.comp (hindex.prod hmarg)
      have hdrop := ComputableInPolyTime.bitsDropWithInput hbits hstart
      have htake := ComputableInPolyTime.bitsTakeWithInput hdrop hmarg
      exact hi.prod htake
    dsimp only [items]
    exact ComputableInPolyTime.mapWithInput hrange hstep
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map (P := P) (items := items) hitems
  have hall : ComputableInPolyTime
      (fun p : (I × List Bool) × List Bool => p.2.all id)
      (encProd (encProd encI encBits) (encList encBool)) encBool := by
    apply ComputableInPolyTime.allWithInput
    · exact ComputableInPolyTime.snd _ _
    · exact ComputableInPolyTime.id'.comp (ComputableInPolyTime.snd _ _)
  obtain ⟨P', hP'⟩ := NonadaptiveProc.exists_map_with (P := Q)
    (f := fun p : (I × List Bool) × List Bool => p.2.all id) hall
  refine ⟨P', ?_⟩
  intro B i r
  rw [hP' B (i, r), hQ B (i, r)]
  simp only [items, List.all_map, Function.comp_def, List.all_eq_true, List.mem_range]
  simp only [id_eq]

end Cslib.Complexity
