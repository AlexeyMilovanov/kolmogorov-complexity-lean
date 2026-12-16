/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.PCP.Base
public import KolmogorovFrontier.RandomStringsOracle.Selector.HonestTable
public import KolmogorovFrontier.RandomStringsOracle.Selector.Queries
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Analysis.ENNRealOneSubInvPow
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Proofs read through keys: verification and amplified evaluation

A key `c` of a family oracle `B` defines a proof on an instance `x`: the bit at an address `y` of
length at most `q |x|` is the answer of `B` to the key and the packed pair `(x, y)`; longer
addresses are answered `false`. For an honest key this proof is the honest table. Two
nonadaptive procedures read such proofs: a verifier of keys, which repeats the round on
independent coins, and an evaluator, which runs the correction procedure on independent coins and
returns a value only when a strict majority of the runs return it. A dishonest proof can make
every run of the correction refuse; the evaluator then refuses too, and its error counts only
wrong returned values.

## Main definitions

* `Cslib.Complexity.MIP.IsHonestKey`, `Cslib.Complexity.MIP.keyProof`.
* `Cslib.Complexity.MIP.Near`.
* `Cslib.Complexity.MIP.KeyVerifier`, `Cslib.Complexity.MIP.PointEvaluator`.

## Main results

* `Cslib.Complexity.MIP.keyProof_eq_of_honest`: the proof of an honest key.
* `Cslib.Complexity.MIP.exists_keyVerifier`: verification of keys.
* `Cslib.Complexity.MIP.exists_pointEvaluator`: amplified evaluation with refusal.
-/

@[expose] public section

namespace Cslib.Complexity.MIP

open Cslib Cslib.BitString MvPolynomial Probability Turing.MultiTapeTM
open Cslib.Encoding (encNat encList)
open scoped ENNReal

variable {q : Polynomial ℕ}

/-- The key `c` is honest for `g` at the length `lam |x|` in the family oracle `B`. -/
def IsHonestKey (g : List Bool → Bool) (lam : Polynomial ℕ) (B : Set (List Bool))
    (x : Succinct3CNFInstance) (c : List Bool) : Prop :=
  ∀ w : List Bool, w.length = lam.eval (encSuccinct3CNF x).length →
    (encProd encBits encBits (c, w) ∈ B ↔ g w = true)

@[fun_prop] private theorem computableInPolyTime_modIndexOf :
    ComputableInPolyTime (fun z : ℕ × List Bool => modIndexOf z.1 z.2)
      (encProd encUnary encBits) encUnary := by
  unfold modIndexOf
  apply ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.fst encUnary encBits)
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.snd encUnary encBits))
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encBits))

private theorem computableInPolyTime_modIndexBlocks :
    ComputableInPolyTime
      (fun z : ℕ × (ℕ × (ℕ × (ℕ × List Bool))) =>
        modIndexBlocks z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encBits))))
      (encList encUnary) := by
  unfold modIndexBlocks
  fun_prop

private theorem computableInPolyTime_modIndexBlocksWithInput
    {α : Type} {enc : α ↪ List Bool} {count width bound offset : α → ℕ}
    {word : α → List Bool}
    (hcount : ComputableInPolyTime count enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hbound : ComputableInPolyTime bound enc encUnary)
    (hoffset : ComputableInPolyTime offset enc encUnary)
    (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime
      (fun x => modIndexBlocks (count x) (width x) (bound x) (offset x) (word x))
      enc (encList encUnary) := by
  exact computableInPolyTime_modIndexBlocks.comp
    (hcount.prod (hwidth.prod (hbound.prod (hoffset.prod hword))))

open Classical in
/-- The proof read through the key `c` of the family oracle `B` on the instance `x`: the bit at
an address `y` of length at most `q |x|` is the answer of `B` to `c` and the packed pair
`(x, y)`, and the bit at a longer address is `false`. -/
noncomputable def keyProof (P : Packing q) (B : Set (List Bool)) (x : Succinct3CNFInstance)
    (c y : List Bool) : Bool :=
  decide (y.length ≤ q.eval (encSuccinct3CNF x).length ∧
    encProd encBits encBits (c, P.pack (encSuccinct3CNF x, y)) ∈ B)

/-- The proof read through a key that is honest for `h` read on packed pairs is the
proof `h (x, ·)`, if `h (x, ·)` vanishes on the addresses longer than `q |x|`. -/
theorem keyProof_eq_of_honest {h : List Bool × List Bool → Bool} (P : Packing q)
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (c : List Bool)
    (hz : ∀ y : List Bool, q.eval (encSuccinct3CNF x).length < y.length →
      h (encSuccinct3CNF x, y) = false)
    (hc : IsHonestKey (packedProof P h) P.lam B x c) :
    keyProof P B x c = fun y => h (encSuccinct3CNF x, y) := by
  classical
  funext y
  change decide (y.length ≤ q.eval (encSuccinct3CNF x).length ∧
    encProd encBits encBits (c, P.pack (encSuccinct3CNF x, y)) ∈ B) =
      h (encSuccinct3CNF x, y)
  by_cases hy : y.length ≤ q.eval (encSuccinct3CNF x).length
  · have hlen : (P.pack (encSuccinct3CNF x, y)).length =
        P.lam.eval (encSuccinct3CNF x).length :=
      P.length_pack (encSuccinct3CNF x) y hy
    have hcPack := hc (P.pack (encSuccinct3CNF x, y)) hlen
    have hpack : packedProof P h (P.pack (encSuccinct3CNF x, y)) =
        h (encSuccinct3CNF x, y) :=
      packedProof_pack P h hy
    have hmem :
        encProd encBits encBits (c, P.pack (encSuccinct3CNF x, y)) ∈ B ↔
          h (encSuccinct3CNF x, y) = true := by
      change
        (encProd encBits encBits (c, P.pack (encSuccinct3CNF x, y)) ∈ B ↔
          packedProof P h (P.pack (encSuccinct3CNF x, y)) = true) at hcPack
      rw [hpack] at hcPack
      exact hcPack
    cases hh : h (encSuccinct3CNF x, y)
    · have hnot : ¬ encProd encBits encBits (c, P.pack (encSuccinct3CNF x, y)) ∈ B := by
        intro hB
        have htrue := hmem.mp hB
        exact Bool.noConfusion (htrue.symm.trans hh)
      apply decide_eq_false
      intro hconj
      exact hnot hconj.2
    · have hB : encProd encBits encBits (c, P.pack (encSuccinct3CNF x, y)) ∈ B :=
        hmem.mpr hh
      rw [decide_eq_true_eq]
      exact ⟨hy, hB⟩
  · have hlong : q.eval (encSuccinct3CNF x).length < y.length := by
      omega
    rw [hz y hlong]
    apply decide_eq_false
    intro hconj
    exact hy hconj.1

/-- The point table of the proof `π` over `ZMod p` is close to the multilinear polynomial `A`:
they differ at fewer than a `1 / (100 (L + 1))` fraction of the points. -/
def Near {L p : ℕ} [Fact p.Prime] (π : List Bool → Bool) (A : MvPolynomial (Fin L) (ZMod p)) :
    Prop :=
  A ∈ restrictDegree (Fin L) (ZMod p) 1 ∧
    (hammingDist (proofPoint π p) (fun z => eval z A) : ℝ) < (p : ℝ) ^ L / (100 * (L + 1))

/-- A verifier of keys: a nonadaptive procedure on an instance `x`, an error exponent `s` (in
unary), a key and a word of `coins (x, s)` random bits. It accepts on all coins a key whose proof
the round accepts with probability one, and on at most a `2 ^ (-s)` fraction of the coins a key
whose proof the round rejects with probability at least `1 / (2 · axisGapDenominator L)`. -/
structure KeyVerifier (P : Packing q) where
  /-- The number of random bits, on an instance and an error exponent. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The procedure, on `((x, s, c), random bits)`. -/
  proc : NonadaptiveProc
    (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) encBool
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- Completeness: a key whose proof is accepted with probability one is accepted on all
  coins. -/
  complete : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool),
    acceptProb (proofRound x) (Prover.ofProof (keyProof P B x c)) = 1 →
    ∀ ρ : BitString (coins (x, s)), proc.run B ((x, s, c), List.ofFn ρ) = true
  /-- Soundness with error `2 ^ (-s)`. -/
  sound : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool),
    acceptProb (proofRound x) (Prover.ofProof (keyProof P B x c)) ≤
      1 - (((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞))⁻¹ →
    2 ^ s * (Finset.univ.filter fun ρ : BitString (coins (x, s)) =>
      proc.run B ((x, s, c), List.ofFn ρ) = true).card ≤ 2 ^ coins (x, s)

/-- A nonadaptive procedure on the instance can be relabelled so that its queries are answered
by the key oracle through the packing, with out-of-range addresses answered `false` as in
`keyProof`. -/
private theorem exists_nonadaptiveProc_run_keyProof_eq (P : Packing q)
    (R : NonadaptiveProc (encProd encSuccinct3CNF encBits) encBool) :
    ∃ Q : NonadaptiveProc
        (encProd (encProd encSuccinct3CNF (encProd encUnary encBits)) encBits) encBool,
      ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c r : List Bool),
        Q.run B ((x, (s, c)), r) =
          R.run {y | keyProof P B x c y = true} (x, r) := by
  classical
  let encKeyInput := encProd encSuccinct3CNF (encProd encUnary encBits)
  let encInput := encProd encKeyInput encBits
  let encQueryInput := encProd encInput encBits
  let toRound : (Succinct3CNFInstance × (ℕ × List Bool)) × List Bool →
      Succinct3CNFInstance × List Bool := fun p => (p.1.1, p.2)
  have hToRound : ComputableInPolyTime toRound encInput
      (encProd encSuccinct3CNF encBits) := by
    exact ((ComputableInPolyTime.fst encSuccinct3CNF (encProd encUnary encBits)).comp
        (ComputableInPolyTime.fst encKeyInput encBits)).prod
      (ComputableInPolyTime.snd encKeyInput encBits)
  let queryMap : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool →
      List Bool := fun p => encProd encBits encBits
        (p.1.1.2.2, P.pack (encSuccinct3CNF p.1.1.1, p.2))
  let queryGuard :
      ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool → Bool :=
    fun p => decide (p.2.length ≤ q.eval (encSuccinct3CNF p.1.1.1).length)
  have hInstance : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        p.1.1.1) encQueryInput encSuccinct3CNF := by
    exact (ComputableInPolyTime.fst encSuccinct3CNF (encProd encUnary encBits)).comp
      ((ComputableInPolyTime.fst encKeyInput encBits).comp
        (ComputableInPolyTime.fst encInput encBits))
  have hInstanceBits : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        encSuccinct3CNF p.1.1.1) encQueryInput encBits :=
    ComputableInPolyTime.encoding_comp hInstance
  have hAddress : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool => p.2)
      encQueryInput encBits := ComputableInPolyTime.snd encInput encBits
  have hPacked : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        P.pack (encSuccinct3CNF p.1.1.1, p.2)) encQueryInput encBits :=
    P.pack_polyTime.comp (hInstanceBits.prod hAddress)
  have hKey : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        p.1.1.2.2) encQueryInput encBits := by
    exact (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.snd encSuccinct3CNF (encProd encUnary encBits)).comp
        ((ComputableInPolyTime.fst encKeyInput encBits).comp
          (ComputableInPolyTime.fst encInput encBits)))
  have hQueryMap : ComputableInPolyTime queryMap encQueryInput encBits := by
    exact ComputableInPolyTime.encoding_comp (hKey.prod hPacked)
  have hAddressLength : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        p.2.length) encQueryInput encUnary :=
    ComputableInPolyTime.length_bits.comp hAddress
  have hInstanceLength : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        (encSuccinct3CNF p.1.1.1).length) encQueryInput encUnary :=
    (ComputableInPolyTime.encoding_length encSuccinct3CNF).comp hInstance
  have hAddressBound : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × List Bool)) × List Bool) × List Bool =>
        q.eval (encSuccinct3CNF p.1.1.1).length) encQueryInput encUnary :=
    (ComputableInPolyTime.unary_eval q).comp hInstanceLength
  have hQueryGuard : ComputableInPolyTime queryGuard encQueryInput encBool := by
    exact ComputableInPolyTime.unary_le' hAddressLength hAddressBound
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_relabel (R.preprocess hToRound)
    hQueryMap hQueryGuard
  refine ⟨Q, ?_⟩
  intro B x s c r
  let relabeledOracle : Set (List Bool) := {y |
    queryGuard (((x, (s, c)), r), y) = true ∧ queryMap (((x, (s, c)), r), y) ∈ B}
  let keyOracle : Set (List Bool) := {y | keyProof P B x c y = true}
  have horacle : relabeledOracle = keyOracle := by
    ext y
    simp [relabeledOracle, keyOracle, queryGuard, queryMap, keyProof]
  calc
    Q.run B ((x, (s, c)), r) =
        (R.preprocess hToRound).run relabeledOracle ((x, (s, c)), r) := by
          simpa only [relabeledOracle] using hQ B ((x, (s, c)), r)
    _ = R.run relabeledOracle (x, r) := rfl
    _ = R.run keyOracle (x, r) := by rw [horacle]

open Classical in
/-- A set of `m`-bit coin strings with uniform probability one contains every `m`-bit string. -/
private theorem mem_of_card_div_two_pow_eq_one {m : ℕ} (S : Finset (BitString m))
    (hS : (S.card : ℝ≥0∞) / 2 ^ m = 1) :
    ∀ ρ : BitString m, ρ ∈ S := by
  classical
  have hcardENN : (S.card : ℝ≥0∞) = (2 ^ m : ℝ≥0∞) :=
    (ENNReal.div_eq_one_iff (pow_ne_zero _ (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (by simp)).mp hS
  have hcard : S.card = 2 ^ m := by
    exact_mod_cast hcardENN
  have hU : (Finset.univ : Finset (BitString m)).card = 2 ^ m := by simp [BitString]
  intro ρ
  by_contra hρ
  have hproper : S ≠ (Finset.univ : Finset (BitString m)) := by
    intro h
    have : ρ ∈ S := by rw [h]; exact Finset.mem_univ _
    exact hρ this
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, hproper⟩)
  rw [hcard, hU] at hlt
  omega

/-- Independent repetition for `N (s + 1)` blocks turns acceptance probability at most
`1 - 1 / N` into the stated `2 ^ (-s)` error bound. -/
private theorem two_pow_mul_pow_le_of_div_le_one_sub_inv (N s m a : ℕ) (hN : 2 ≤ N)
    (hprob : (a : ℝ≥0∞) / 2 ^ m ≤ 1 - (N : ℝ≥0∞)⁻¹) :
    2 ^ s * a ^ (N * (s + 1)) ≤ 2 ^ (m * (N * (s + 1))) := by
  have hbase : ((a : ℝ≥0∞) / 2 ^ m) ^ N ≤ 1 / (2 : ℝ≥0∞) := by
    calc
      ((a : ℝ≥0∞) / 2 ^ m) ^ N ≤ (1 - (N : ℝ≥0∞)⁻¹) ^ N :=
        pow_le_pow_left' hprob N
      _ ≤ 1 / (2 : ℝ≥0∞) := by
        simpa [one_div] using ENNReal.one_sub_inv_pow_le_inv_two (by omega : N ≠ 0)
  have hfull : ((a : ℝ≥0∞) / 2 ^ m) ^ (N * (s + 1)) ≤
      1 / (2 : ℝ≥0∞) ^ (s + 1) := by
    calc
      ((a : ℝ≥0∞) / 2 ^ m) ^ (N * (s + 1)) =
          (((a : ℝ≥0∞) / 2 ^ m) ^ N) ^ (s + 1) := by rw [← pow_mul]
      _ ≤ (1 / (2 : ℝ≥0∞)) ^ (s + 1) := pow_le_pow_left' hbase (s + 1)
      _ = 1 / (2 : ℝ≥0∞) ^ (s + 1) := by simp [one_div, ENNReal.inv_pow]
  have hfrac : (a ^ (N * (s + 1)) : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) ^ (N * (s + 1)) ≤
      1 / (2 ^ (s + 1) : ℝ≥0∞) := by
    rw [← ENNReal.div_pow]
    exact hfull
  have hfracNat : ((a ^ (N * (s + 1)) : ℕ) : ℝ≥0∞) /
      ((2 ^ m) ^ (N * (s + 1)) : ℕ) ≤
      ((1 : ℕ) : ℝ≥0∞) / (2 ^ (s + 1) : ℕ) := by
    simp only [Nat.cast_pow, Nat.cast_two]
    simpa only [Nat.cast_one] using hfrac
  have hnat := (ENNReal.natCast_div_le_natCast_div_iff
    (a := a ^ (N * (s + 1))) (b := (2 ^ m) ^ (N * (s + 1)))
    (c := 1) (d := 2 ^ (s + 1)) (by positivity) (by positivity)).mp hfracNat
  have hstrong : 2 ^ (s + 1) * a ^ (N * (s + 1)) ≤ (2 ^ m) ^ (N * (s + 1)) := by
    simpa [Nat.mul_comm] using hnat
  have hstrong' : 2 ^ (s + 1) * a ^ (N * (s + 1)) ≤
      2 ^ (m * (N * (s + 1))) := by
    simpa only [Nat.pow_mul] using hstrong
  exact (Nat.mul_le_mul_right (a ^ (N * (s + 1)))
    (Nat.pow_le_pow_right (by omega) (by omega))).trans hstrong'

/-- Verification of keys. The round in nonadaptive form, with the queries read
through the key, repeated `2 · axisGapDenominator L · (s + 1)` times on independent coins; the
key is accepted if all repetitions accept. -/
theorem exists_keyVerifier (P : Packing q) : Nonempty (KeyVerifier P) := by
  classical
  obtain ⟨m, R, qRound, hm, _hbound, hround⟩ := exists_nonadaptive_proofRound
  obtain ⟨Q, hQ⟩ := exists_nonadaptiveProc_run_keyProof_eq P R
  let Input := Succinct3CNFInstance × (ℕ × List Bool)
  let encInput := encProd encSuccinct3CNF (encProd encUnary encBits)
  let repetitions (i : Input) : ℕ := 2 * axisGapDenominator i.1.labelBits * (i.2.1 + 1)
  have hm' : ComputableInPolyTime (fun i : Input => m i.1) encInput encUnary :=
    hm.comp (ComputableInPolyTime.fst encSuccinct3CNF (encProd encUnary encBits))
  have hL : ComputableInPolyTime (fun i : Input => i.1.labelBits) encInput encUnary :=
    (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp
      (ComputableInPolyTime.fst encSuccinct3CNF (encProd encUnary encBits))
  have hD : ComputableInPolyTime (fun i : Input => axisGapDenominator i.1.labelBits)
      encInput encUnary := computableInPolyTime_axisGapDenominator.comp hL
  have hs : ComputableInPolyTime (fun i : Input => i.2.1) encInput encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.snd encSuccinct3CNF (encProd encUnary encBits))
  have hsPlus : ComputableInPolyTime (fun i : Input => i.2.1 + 1) encInput encUnary :=
    ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)
  have hTwoD : ComputableInPolyTime (fun i : Input => 2 * axisGapDenominator i.1.labelBits)
      encInput encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hD
  have hk : ComputableInPolyTime repetitions encInput encUnary :=
    ComputableInPolyTime.unary_mul' hTwoD hsPlus
  obtain ⟨Rrep, hRrep⟩ := NonadaptiveProc.exists_forall_blocks (P := Q)
    (m := fun i : Input => m i.1) (k := repetitions) hm' hk
  have hCoinsL : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ => i.1.labelBits)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    (encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id').comp
      (ComputableInPolyTime.fst encSuccinct3CNF encUnary)
  have hCoinsD : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ => axisGapDenominator i.1.labelBits)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    computableInPolyTime_axisGapDenominator.comp hCoinsL
  have hCoinsS : ComputableInPolyTime (fun i : Succinct3CNFInstance × ℕ => i.2)
      (encProd encSuccinct3CNF encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hCoinsSPlus : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ => i.2 + 1)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hCoinsS (ComputableInPolyTime.const 1)
  have hCoinsTwoD : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ => 2 * axisGapDenominator i.1.labelBits)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hCoinsD
  have hCoinsK : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ => 2 * axisGapDenominator i.1.labelBits * (i.2 + 1))
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' hCoinsTwoD hCoinsSPlus
  have hCoinsM : ComputableInPolyTime (fun i : Succinct3CNFInstance × ℕ => m i.1)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    hm.comp (ComputableInPolyTime.fst encSuccinct3CNF encUnary)
  have hCoins : ComputableInPolyTime
      (fun i : Succinct3CNFInstance × ℕ =>
        (2 * axisGapDenominator i.1.labelBits * (i.2 + 1)) * m i.1)
      (encProd encSuccinct3CNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul.comp (hCoinsK.prod hCoinsM)
  refine ⟨{
    coins := fun i => (2 * axisGapDenominator i.1.labelBits * (i.2 + 1)) * m i.1
    proc := Rrep
    coins_polyTime := hCoins
    complete := ?_
    sound := ?_
  }⟩
  · intro B x s c hcomplete ρ
    let π : List Bool → Bool := keyProof P B x c
    let good : Finset (BitString (m x)) := Finset.univ.filter fun e =>
      R.run {w | π w = true} (x, List.ofFn e) = true
    have hprob := hround x π
    have hcoinProb : (good.card : ℝ≥0∞) / 2 ^ m x = 1 := by
      rw [← hprob]
      exact hcomplete
    have hsingle := mem_of_card_div_two_pow_eq_one
      good hcoinProb
    have hblocks := hRrep B (x, (s, c)) (List.ofFn ρ)
    apply hblocks.mpr
    intro j hj
    let block := ((List.ofFn ρ).drop (j * m x)).take (m x)
    have hjm : j * m x + m x ≤ repetitions (x, (s, c)) * m x := by
      simpa [Nat.add_mul] using
        Nat.mul_le_mul_right (m x) (Nat.succ_le_of_lt hj)
    have hblockLen : block.length = m x := by
      dsimp [block]
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      dsimp [repetitions] at hjm
      omega
    let e : BitString (m x) := BitString.ofList (m x) block
    have he : List.ofFn e = block := BitString.ofFn_ofList hblockLen
    rw [hQ B x s c block, ← he]
    exact (Finset.mem_filter.mp (hsingle e)).2
  · intro B x s c hreject
    let π : List Bool → Bool := keyProof P B x c
    let k := repetitions (x, (s, c))
    let a := (Finset.univ.filter fun e : BitString (m x) =>
      R.run {w | π w = true} (x, List.ofFn e) = true).card
    have hprob := hround x π
    have hsingleBound : (a : ℝ≥0∞) / 2 ^ m x ≤
        1 - ((2 * axisGapDenominator x.labelBits : ℕ) : ℝ≥0∞)⁻¹ := by
      change acceptProb (proofRound x) (Prover.ofProof π) ≤ _ at hreject
      rw [hprob] at hreject
      exact hreject
    have hN : 2 ≤ 2 * axisGapDenominator x.labelBits := by
      have hDpos : 0 < axisGapDenominator x.labelBits := by
        unfold axisGapDenominator
        positivity
      have hD : 1 ≤ axisGapDenominator x.labelBits := by omega
      omega
    have htail := two_pow_mul_pow_le_of_div_le_one_sub_inv
      (2 * axisGapDenominator x.labelBits) s (m x) a hN hsingleBound
    have hrepCard :
        (Finset.univ.filter fun ρ : BitString (k * m x) =>
          Rrep.run B ((x, (s, c)), List.ofFn ρ) = true).card = a ^ k := by
      let G : List Bool → Prop := fun r => Q.run B ((x, (s, c)), r) = true
      have hsingleCard :
          (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card = a := by
        apply congrArg Finset.card
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]
        rw [hQ B x s c (List.ofFn e)]
      calc
        _ = (Finset.univ.filter fun ρ : BitString (k * m x) =>
            ∀ j < k, G (((List.ofFn ρ).drop (j * m x)).take (m x))).card := by
              apply congrArg Finset.card
              ext ρ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hRrep B (x, (s, c)) (List.ofFn ρ)
        _ = (Finset.univ.filter fun e : BitString (m x) => G (List.ofFn e)).card ^ k := by
              simpa only [G] using (card_filter_forall_block_eq (m := m x) (k := k) G)
        _ = a ^ k := by rw [hsingleCard]
    change 2 ^ s *
      (Finset.univ.filter fun ρ : BitString (k * m x) =>
        Rrep.run B ((x, (s, c)), List.ofFn ρ) = true).card ≤ 2 ^ (k * m x)
    rw [hrepCard]
    simpa [k, repetitions, Nat.mul_comm] using htail

open Classical in
/-- An evaluator of proofs read through keys: a nonadaptive procedure on an instance `x`, an
error exponent `s` (in unary), a key, a point given by its coordinates and a word of `coins (x, s)`
random bits, returning a value or a refusal. If the correction procedure is exact for `A` on the
proof of the key, it returns the value of `A` on all coins; if the point table of the proof is
close to a multilinear `A`, it returns a value other than that of `A` on at most a `2 ^ (-s)`
fraction of the coins. -/
structure PointEvaluator (P : Packing q) where
  /-- The number of random bits, on an instance and an error exponent. -/
  coins : Succinct3CNFInstance × ℕ → ℕ
  /-- The procedure, on `((x, s, c, point), random bits)`. -/
  proc : NonadaptiveProc
    (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits (encList encUnary))))
      encBits) (encOption encUnary)
  /-- The number of random bits is computable in polynomial time, in unary. -/
  coins_polyTime : ComputableInPolyTime coins (encProd encSuccinct3CNF encUnary) encUnary
  /-- An exact correction is never refused and never wrong. -/
  exact : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool) (p : ℕ)
    [Fact p.Prime], p = bertrandPrime x.fieldBound →
    ∀ A : MvPolynomial (Fin x.labelBits) (ZMod p), ExactCorrection (keyProof P B x c) A →
    ∀ (z : Fin x.labelBits → ZMod p) (ρ : BitString (coins (x, s))),
      proc.run B ((x, s, c, List.ofFn fun j => (z j).val), List.ofFn ρ) = some (eval z A).val
  /-- Near a multilinear polynomial, a wrong value is returned with probability at most
  `2 ^ (-s)`. -/
  near : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool) (p : ℕ)
    [Fact p.Prime], p = bertrandPrime x.fieldBound →
    ∀ A : MvPolynomial (Fin x.labelBits) (ZMod p), Near (keyProof P B x c) A →
    ∀ z : Fin x.labelBits → ZMod p,
      2 ^ s * (Finset.univ.filter fun ρ : BitString (coins (x, s)) =>
        ∃ v, proc.run B ((x, s, c, List.ofFn fun j => (z j).val), List.ofFn ρ) = some v ∧
          v ≠ (eval z A).val).card ≤ 2 ^ coins (x, s)

private abbrev exists_pointEvaluator_oneInput :=
  Succinct3CNFInstance × (List Bool × List ℕ)

private abbrev exists_pointEvaluator_oneInputEnc :=
  encProd encSuccinct3CNF (encProd encBits (encList encUnary))

private def exists_pointEvaluator_majority (M : ℕ) (answers : List (Option ℕ)) : Option ℕ :=
  if answers.any (fun a => a.isNone) then none
  else (answers.filterMap id).find? fun v =>
    decide (M < 2 * (answers.filter (fun a => a = some v)).length)

/-- A strict majority of identical successful answers returns that answer. -/
private theorem majority_replicate_some {M v : ℕ}
    (hM : 0 < M) :
    exists_pointEvaluator_majority M (List.replicate M (some v)) = some v := by
  unfold exists_pointEvaluator_majority
  have hnone : (List.replicate M (some v)).any (fun a => a.isNone) = false := by simp
  rw [hnone]
  have hcount : ((List.replicate M (some v)).filter (fun a => a = some v)).length = M := by
    simp
  have hpred : decide (M < 2 *
      ((List.replicate M (some v)).filter (fun a => a = some v)).length) = true := by
    rw [hcount]
    simp only [decide_eq_true_eq]
    omega
  have hfind : (List.replicate M v).find? (fun w => decide (M < 2 *
      ((List.replicate M (some v)).filter (fun a => a = some w)).length)) = some v := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hpred, ⟨0, ?_, ?_, ?_⟩⟩
    · simpa using hM
    · simp
    · intro j hj
      omega
  simpa using hfind

open Classical in
/-- There is a keyed nonadaptive correction run whose output law, when its coin tape is uniform,
is the law of `correctPoint` at precision `5`. -/
private theorem exists_keyedCorrectionRun_law (P : Packing q) :
    ∃ (m : Succinct3CNFInstance → ℕ)
      (E : NonadaptiveProc (encProd exists_pointEvaluator_oneInputEnc encBits)
        (encOption encUnary)),
      ComputableInPolyTime m encSuccinct3CNF encUnary ∧
      (∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (c : List Bool) (p : ℕ)
          [Fact p.Prime],
        p = bertrandPrime x.fieldBound →
        ∀ (z : Fin x.labelBits → ZMod p),
          (PMF.uniformOfFintype (BitString (m x))).map (fun ρ =>
            E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ)) =
          (((Prover.ofProof (keyProof P B x c)).run
            (correctPoint p x.labelBits 5 (List.ofFn fun j => (z j).val)) ()).map Prod.fst)) := by
  classical
  let prime (x : Succinct3CNFInstance) := bertrandPrime x.fieldBound
  let width (x : Succinct3CNFInstance) := x.labelBits.size + (prime x).size + 5
  let m (x : Succinct3CNFInstance) := x.labelBits * width x
  have hPrime : ComputableInPolyTime prime encSuccinct3CNF encUnary := by
    exact ComputableInPolyTime.unary_bertrandPrime
      Succinct3CNFInstance.computableInPolyTime_fieldBound
  have hLabels : ComputableInPolyTime Succinct3CNFInstance.labelBits
      encSuccinct3CNF encUnary :=
    encSuccinct3CNF_labelBits_polyTime ComputableInPolyTime.id'
  have hSize {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) :
      ComputableInPolyTime (fun x => (f x).size) enc encUnary := by
    exact ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hf)
  have hWidthGeneric {α : Type} {enc : α ↪ List Bool} {L p : α → ℕ}
      (hL : ComputableInPolyTime L enc encUnary)
      (hp : ComputableInPolyTime p enc encUnary) :
      ComputableInPolyTime (fun x => (L x).size + (p x).size + 5) enc encUnary := by
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hSize hL) (hSize hp))
      (ComputableInPolyTime.const 5)
  have hWidth : ComputableInPolyTime width encSuccinct3CNF encUnary := by
    change ComputableInPolyTime
      (fun x : Succinct3CNFInstance => x.labelBits.size + (prime x).size + 5)
      encSuccinct3CNF encUnary
    exact hWidthGeneric hLabels hPrime
  have hm : ComputableInPolyTime m encSuccinct3CNF encUnary := by
    dsimp [m]
    exact ComputableInPolyTime.unary_mul' hLabels hWidth
  let encRunInput := encProd exists_pointEvaluator_oneInputEnc encBits
  let CorrectInput := ℕ × (ℕ × (List ℕ × List ℕ))
  let encCorrectInput := encProd encUnary
    (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
  have hx : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool => z.1.1)
      encRunInput encSuccinct3CNF := by fun_prop
  have hPrimeInput : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool =>
        bertrandPrime z.1.1.fieldBound) encRunInput encUnary :=
    ComputableInPolyTime.unary_bertrandPrime
      (Succinct3CNFInstance.computableInPolyTime_fieldBound.comp hx)
  have hLabelsInput : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool => z.1.1.labelBits)
      encRunInput encUnary := hLabels.comp hx
  have hWidthInput : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool => z.1.1.labelBits.size +
        (bertrandPrime z.1.1.fieldBound).size + 5) encRunInput encUnary := by
    exact hWidthGeneric hLabelsInput hPrimeInput
  have hDirectionOffset : ComputableInPolyTime
      (fun _ : exists_pointEvaluator_oneInput × List Bool => 0)
      encRunInput encUnary := ComputableInPolyTime.const 0
  have hDirectionWord : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool => z.2)
      encRunInput encBits := ComputableInPolyTime.snd _ _
  have hDirection : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool => modIndexBlocks z.1.1.labelBits
        (z.1.1.labelBits.size + (bertrandPrime z.1.1.fieldBound).size + 5)
        (bertrandPrime z.1.1.fieldBound) 0 z.2)
      encRunInput (encList encUnary) := by
    exact computableInPolyTime_modIndexBlocksWithInput
      hLabelsInput hWidthInput hPrimeInput hDirectionOffset hDirectionWord
  have hPointInput : ComputableInPolyTime
      (fun z : exists_pointEvaluator_oneInput × List Bool => z.1.2.2)
      encRunInput (encList encUnary) := by fun_prop
  let toCorrect : (exists_pointEvaluator_oneInput × List Bool) → CorrectInput := fun z =>
    (prime z.1.1, (z.1.1.labelBits, (z.1.2.2,
      modIndexBlocks z.1.1.labelBits (width z.1.1) (prime z.1.1) 0 z.2)))
  have hToCorrect : ComputableInPolyTime toCorrect encRunInput encCorrectInput := by
    dsimp [toCorrect]
    simpa [prime, width] using
      hPrimeInput.prod (hLabelsInput.prod (hPointInput.prod hDirection))
  obtain ⟨Q, hQ⟩ := exists_nonadaptive_correctAt
  let queryMap : (exists_pointEvaluator_oneInput × List Bool) × List Bool → List Bool := fun z =>
    encProd encBits encBits (z.1.1.2.1,
      P.pack (encSuccinct3CNF z.1.1.1, z.2))
  let queryGuard : (exists_pointEvaluator_oneInput × List Bool) × List Bool → Bool := fun z =>
    decide (z.2.length ≤ q.eval (encSuccinct3CNF z.1.1.1).length)
  have hQueryInstance : ComputableInPolyTime
      (fun z : (exists_pointEvaluator_oneInput × List Bool) × List Bool => z.1.1.1)
      (encProd encRunInput encBits) encSuccinct3CNF := by fun_prop
  have hQueryInstanceBits := ComputableInPolyTime.encoding_comp hQueryInstance
  have hQueryAddress : ComputableInPolyTime
      (fun z : (exists_pointEvaluator_oneInput × List Bool) × List Bool => z.2)
      (encProd encRunInput encBits) encBits := ComputableInPolyTime.snd _ _
  have hQueryKey : ComputableInPolyTime
      (fun z : (exists_pointEvaluator_oneInput × List Bool) × List Bool => z.1.1.2.1)
      (encProd encRunInput encBits) encBits := by fun_prop
  have hPackedQuery := P.pack_polyTime.comp (hQueryInstanceBits.prod hQueryAddress)
  have hQueryMap : ComputableInPolyTime queryMap
      (encProd encRunInput encBits) encBits := by
    dsimp [queryMap]
    exact ComputableInPolyTime.encoding_comp (hQueryKey.prod hPackedQuery)
  have hQueryAddressLength := ComputableInPolyTime.length_bits.comp hQueryAddress
  have hQueryInstanceLength :=
    (ComputableInPolyTime.encoding_length encSuccinct3CNF).comp hQueryInstance
  have hQueryBound := (ComputableInPolyTime.unary_eval q).comp hQueryInstanceLength
  have hQueryGuard : ComputableInPolyTime queryGuard
      (encProd encRunInput encBits) encBool := by
    dsimp [queryGuard]
    exact ComputableInPolyTime.unary_le' hQueryAddressLength hQueryBound
  obtain ⟨E, hE⟩ :=
    (Q.preprocess hToCorrect).exists_relabel hQueryMap hQueryGuard
  have hOracle (B : Set (List Bool)) (x : Succinct3CNFInstance)
      (c : List Bool) (point : List ℕ) (rho : List Bool) :
      {y | queryGuard (((x, (c, point)), rho), y) = true ∧
        queryMap (((x, (c, point)), rho), y) ∈ B} =
      {y | keyProof P B x c y = true} := by
    ext y
    simp [queryGuard, queryMap, keyProof]
  have hRun (B : Set (List Bool)) (x : Succinct3CNFInstance)
      (c : List Bool) (point : List ℕ) (rho : List Bool) :
      E.run B ((x, (c, point)), rho) =
        Q.run {y | keyProof P B x c y = true}
          (prime x, (x.labelBits, (point,
            modIndexBlocks x.labelBits (width x) (prime x) 0 rho))) := by
    calc
      E.run B ((x, (c, point)), rho) =
          (Q.preprocess hToCorrect).run
            {y | queryGuard (((x, (c, point)), rho), y) = true ∧
              queryMap (((x, (c, point)), rho), y) ∈ B}
            ((x, (c, point)), rho) := hE B _
      _ = Q.run
          {y | queryGuard (((x, (c, point)), rho), y) = true ∧
            queryMap (((x, (c, point)), rho), y) ∈ B}
          (toCorrect ((x, (c, point)), rho)) := rfl
      _ = Q.run {y | keyProof P B x c y = true}
          (prime x, (x.labelBits, (point,
            modIndexBlocks x.labelBits (width x) (prime x) 0 rho))) := by
        rw [hOracle]
  refine ⟨m, E, hm, ?_⟩
  intro B x c p hp hpEq z
  let : Fact p.Prime := hp
  let point := List.ofFn fun j => (z j).val
  let proofOracle : Set (List Bool) := {y | keyProof P B x c y = true}
  let w := x.labelBits.size + p.size + 5
  have hmval : m x = x.labelBits * w := by
    simp [m, width, prime, w, hpEq]
  have hQrun (direction : List ℕ) :
      (Prover.ofProof (keyProof P B x c)).run
        (correctAt p x.labelBits point direction) () =
        PMF.pure (Q.run proofOracle
          (p, (x.labelBits, (point, direction))), ()) := by
    exact hQ (keyProof P B x c) p x.labelBits point direction
  have hLeft :
      (PMF.uniformOfFintype (BitString (m x))).map (fun rho =>
        E.run B ((x, (c, point)), List.ofFn rho)) =
      (PMF.uniformOfFintype
        (BitString (x.labelBits * w))).map (fun rho =>
          Q.run proofOracle (p,
            (x.labelBits, (point, modIndexBlocks x.labelBits w
              p 0 (List.ofFn rho))))) := by
    rw [hmval]
    congr 1
    funext rho
    simpa [point, width, prime, w, hpEq] using hRun B x c point (List.ofFn rho)
  have hRight :
      (((Prover.ofProof (keyProof P B x c)).run
        (correctPoint p x.labelBits 5 point) ()).map Prod.fst) =
      (PMF.uniformOfFintype
        (BitString (x.labelBits * w))).map (fun rho =>
          Q.run proofOracle (p,
            (x.labelBits, (point, modIndexBlocks x.labelBits w
              p 0 (List.ofFn rho))))) := by
    simp only [correctPoint, Prover.run_bind, Prover.run_sample,
      _root_.PMF.bind_map, hQrun]
    rw [PMF.map_bind]
    simp only [Function.comp_apply, PMF.pure_map]
    change (ProbComp.eval
      (OracleComp.replicate x.labelBits (ProbComp.sampleModIndex w p))).bind
        (PMF.pure ∘ fun direction =>
          Q.run proofOracle (p, (x.labelBits, (point, direction)))) = _
    rw [PMF.bind_pure_comp]
    rw [eval_replicate_sampleModIndex]
    simp only [PMF.map_comp, Function.comp_def]
  simpa [point] using hLeft.trans hRight.symm

/-- If the output law under uniform tapes puts mass one on the expected value, every individual
tape returns it. -/
private theorem eq_some_of_map_uniformOfFintype_eq
    {m : ℕ} (run : BitString m → Option ℕ) (μ : PMF (Option ℕ)) (v : ℕ)
    (hlaw : (PMF.uniformOfFintype (BitString m)).map run = μ)
    (hμ : μ (some v) = 1) : ∀ ρ : BitString m, run ρ = some v := by
  intro ρ
  have hmem : run ρ ∈ ((PMF.uniformOfFintype (BitString m)).map run).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨ρ, by simp, rfl⟩
  rw [hlaw, (PMF.apply_eq_one_iff μ (some v)).mp hμ] at hmem
  simpa using hmem

open Classical in
/-- The `correctPoint_wrong_le` probability bound transfers through the fair-tape output law and
becomes a bound on the finite count of coin tapes returning a wrong value. -/
private theorem card_filter_wrong_le_of_correctPoint_law
    (P : Packing q) (m : Succinct3CNFInstance → ℕ)
    (E : NonadaptiveProc (encProd exists_pointEvaluator_oneInputEnc encBits)
      (encOption encUnary))
    (hlaw : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (c : List Bool) (p : ℕ)
        [Fact p.Prime],
      p = bertrandPrime x.fieldBound →
      ∀ (z : Fin x.labelBits → ZMod p),
        (PMF.uniformOfFintype (BitString (m x))).map (fun ρ =>
          E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ)) =
        (((Prover.ofProof (keyProof P B x c)).run
          (correctPoint p x.labelBits 5 (List.ofFn fun j => (z j).val)) ()).map Prod.fst))
    (B : Set (List Bool)) (x : Succinct3CNFInstance) (c : List Bool) (p : ℕ)
    [Fact p.Prime] (hp : p = bertrandPrime x.fieldBound)
    (A : MvPolynomial (Fin x.labelBits) (ZMod p))
    (hA : Near (keyProof P B x c) A) (z : Fin x.labelBits → ZMod p) :
    16 * (Finset.univ.filter fun ρ : BitString (m x) =>
      ∃ v, E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ) = some v ∧
        v ≠ (eval z A).val).card ≤ 2 ^ m x := by
  let run : BitString (m x) → Option ℕ := fun ρ =>
    E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ)
  let wrong : Set (Option ℕ) := {o | ∃ v, o = some v ∧ v ≠ (eval z A).val}
  have hfield := (bertrandPrime_spec x.fieldBound_pos.ne').2.1
  have hsmall : x.labelBits + 1 < p := by
    rw [hp]
    have hpow := Nat.le_self_pow (a := x.labelBits + 1) (by decide : 3 ≠ 0)
    change 1000 * (x.labelBits + 1) ^ 3 +
      100 * (x.sumcheckVars + 1) * (x.sumcheckDegree + 1) <
        bertrandPrime x.fieldBound at hfield
    omega
  have hf : Cslib.Code.IsMultilinear (fun y : Fin x.labelBits → ZMod p => eval y A) :=
    Cslib.Code.isMultilinear_eval_of_mem_restrictDegree hA.1
  have hbound := correctPoint_wrong_le (keyProof P B x c) hsmall
    (f := fun y : Fin x.labelBits → ZMod p => eval y A) hf z 5
  let μ : PMF (Option ℕ) :=
    (((Prover.ofProof (keyProof P B x c)).run
      (correctPoint p x.labelBits 5 (List.ofFn fun j => (z j).val)) ()).map Prod.fst)
  have hboundR :
      (μ.toOuterMeasure wrong).toReal ≤
        ((x.labelBits + 1 : ℝ) *
          (hammingDist (proofPoint (keyProof P B x c) p)
            (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ) /
            (p : ℝ) ^ x.labelBits + 1 / (2 : ℝ) ^ 5) := by
    have h := hbound
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hdenENN : ((p : ℝ≥0∞) ^ x.labelBits) ≠ 0 := by positivity
    have hnumENN :
        ((x.labelBits + 1 : ℝ≥0∞) *
          (hammingDist (proofPoint (keyProof P B x c) p)
            (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ≥0∞)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
    ennreal_to_real at h
    simpa [μ, wrong] using h
  have hdist := hA.2
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hden : 0 < (p : ℝ) ^ x.labelBits := pow_pos (by exact_mod_cast hp0) _
  have hNearScaled :
      (x.labelBits + 1 : ℝ) *
        (hammingDist (proofPoint (keyProof P B x c) p)
          (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ) /
        (p : ℝ) ^ x.labelBits < 1 / 100 := by
    have hscaled :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 100 * (x.labelBits + 1))).1 hdist
    have hfrac :
        (x.labelBits + 1 : ℝ) *
          (hammingDist (proofPoint (keyProof P B x c) p)
            (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ) <
          (1 / 100 : ℝ) * (p : ℝ) ^ x.labelBits := by
      calc
        _ < (p : ℝ) ^ x.labelBits / 100 := by
          apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
          calc
            _ = (hammingDist (proofPoint (keyProof P B x c) p)
                (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ) *
                (100 * (x.labelBits + 1)) := by ring
            _ < (p : ℝ) ^ x.labelBits := hscaled
        _ = (1 / 100 : ℝ) * (p : ℝ) ^ x.labelBits := by ring
    exact (div_lt_iff₀ hden).2 hfrac
  have hsmallError :
      ((x.labelBits + 1 : ℝ) *
        (hammingDist (proofPoint (keyProof P B x c) p)
          (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ) /
        (p : ℝ) ^ x.labelBits + 1 / (2 : ℝ) ^ 5) < 1 / 16 := by
    have hs :
        (x.labelBits + 1 : ℝ) *
          (hammingDist (proofPoint (keyProof P B x c) p)
            (fun y : Fin x.labelBits → ZMod p => eval y A) : ℝ) /
          (p : ℝ) ^ x.labelBits + 1 / 32 < 1 / 16 := by
      have hs1 := add_lt_add_left hNearScaled (1 / 32 : ℝ)
      have hs2 : (1 / 100 : ℝ) + 1 / 32 < 1 / 16 := by norm_num
      exact lt_trans hs1 hs2
    simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using hs
  have hLawRun : (PMF.uniformOfFintype (BitString (m x))).map run = μ := by
    simpa [run, μ] using hlaw B x c p hp z
  have hwrong :
      ((PMF.uniformOfFintype (BitString (m x))).toOuterMeasure {ρ | run ρ ∈ wrong}).toReal
        ≤ 1 / 16 := by
    calc
      _ = ((((PMF.uniformOfFintype (BitString (m x))).map run).toOuterMeasure wrong).toReal) := by
        congr 1
        simpa only [Set.preimage] using
          (PMF.toOuterMeasure_map_apply run (PMF.uniformOfFintype (BitString (m x))) wrong).symm
      _ = (μ.toOuterMeasure wrong).toReal := by rw [hLawRun]
      _ ≤ 1 / 16 := le_trans hboundR hsmallError.le
  have hcount :=
    PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le
      (P := fun ρ : BitString (m x) => run ρ ∈ wrong) hwrong
  have hcount' :
      ((Finset.univ.filter fun ρ : BitString (m x) => run ρ ∈ wrong).card : ℝ) ≤
        (2 : ℝ) ^ m x * (1 / 16) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat] using hcount
  have hfinal :
      (16 : ℝ) *
        ((Finset.univ.filter fun ρ : BitString (m x) => run ρ ∈ wrong).card : ℝ) ≤
        (2 : ℝ) ^ m x := by
    calc
      _ ≤ 16 * ((2 : ℝ) ^ m x * (1 / 16)) :=
        mul_le_mul_of_nonneg_left hcount' (by norm_num)
      _ = _ := by ring
  simpa only [run, wrong] using (by exact_mod_cast hfinal)

open Classical in
/-- One correction run at precision `5` is a keyed nonadaptive procedure with its directions
supplied by an explicit fair coin tape. Exact correction makes every tape return the target
value, and closeness makes the fraction of tapes returning a wrong value at most `1/16`. -/
private theorem exists_singleRunEvaluator (P : Packing q) :
    ∃ (m : Succinct3CNFInstance → ℕ)
      (E : NonadaptiveProc (encProd exists_pointEvaluator_oneInputEnc encBits)
        (encOption encUnary)),
      ComputableInPolyTime m encSuccinct3CNF encUnary ∧
      (∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (c : List Bool) (p : ℕ)
          [Fact p.Prime],
        p = bertrandPrime x.fieldBound →
        ∀ A : MvPolynomial (Fin x.labelBits) (ZMod p),
          ExactCorrection (keyProof P B x c) A →
          ∀ (z : Fin x.labelBits → ZMod p) (ρ : BitString (m x)),
            E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ) =
              some (eval z A).val) ∧
      (∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (c : List Bool) (p : ℕ)
          [Fact p.Prime],
        p = bertrandPrime x.fieldBound →
        ∀ A : MvPolynomial (Fin x.labelBits) (ZMod p),
          Near (keyProof P B x c) A →
          ∀ z : Fin x.labelBits → ZMod p,
            16 * (Finset.univ.filter fun ρ : BitString (m x) =>
              ∃ v, E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ) =
                some v ∧ v ≠ (eval z A).val).card ≤ 2 ^ m x) := by
  obtain ⟨m, E, hm, hlaw⟩ := exists_keyedCorrectionRun_law P
  refine ⟨m, E, hm, ?_, ?_⟩
  · intro B x c p hp hpEq A hA z ρ
    let : Fact p.Prime := hp
    have hmass := hA z 5
    exact eq_some_of_map_uniformOfFintype_eq
      (fun ρ => E.run B ((x, (c, List.ofFn fun j => (z j).val)), List.ofFn ρ))
      (((Prover.ofProof (keyProof P B x c)).run
        (correctPoint p x.labelBits 5 (List.ofFn fun j => (z j).val)) ()).map Prod.fst)
      ((eval z A).val) (hlaw B x c p hpEq z) hmass ρ
  · intro B x c p hp hpEq A hA z
    let : Fact p.Prime := hp
    exact card_filter_wrong_le_of_correctPoint_law
      P m E hlaw B x c p hpEq A hA z

open Classical in
/-- `s + 1` one-run evaluators on consecutive independent coin blocks can be batched into one
procedure that combines their answers by strict majority, refusing if a run refuses or no value
has a strict majority. -/
private theorem exists_repeatedEvaluator_majority
    (m : Succinct3CNFInstance → ℕ)
    (E : NonadaptiveProc (encProd exists_pointEvaluator_oneInputEnc encBits)
      (encOption encUnary))
    (hm : ComputableInPolyTime m encSuccinct3CNF encUnary) :
    ∃ (proc : NonadaptiveProc
        (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
          (encList encUnary)))) encBits) (encOption encUnary)),
      ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ =>
        (xs.2 + 1) * m xs.1) (encProd encSuccinct3CNF encUnary) encUnary ∧
      (∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool)
          (point : List ℕ) (ρ : BitString ((s + 1) * m x)),
        proc.run B ((x, (s, (c, point))), List.ofFn ρ) =
          exists_pointEvaluator_majority (s + 1) ((List.range (s + 1)).map fun j =>
            E.run B ((x, (c, point)),
              ((List.ofFn ρ).drop (j * m x)).take (m x)))) ∧
      (∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool)
          (point : List ℕ) (v : ℕ),
        (∀ ρ : BitString (m x), E.run B ((x, (c, point)), List.ofFn ρ) = some v) →
        ∀ ρ : BitString ((s + 1) * m x),
          proc.run B ((x, (s, (c, point))), List.ofFn ρ) = some v) ∧
      (∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool)
          (point : List ℕ) (v expected : ℕ) (ρ : BitString ((s + 1) * m x)),
        proc.run B ((x, (s, (c, point))), List.ofFn ρ) = some v →
        v ≠ expected →
        s + 1 ≤ 2 * ((Finset.range (s + 1)).filter fun j =>
          ∃ w, E.run B ((x, (c, point)),
            ((List.ofFn ρ).drop (j * m x)).take (m x)) = some w ∧ w ≠ expected).card) := by
  let encOuter := encProd encSuccinct3CNF
    (encProd encUnary (encProd encBits (encList encUnary)))
  let encInput := encProd encOuter encBits
  let items : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) →
      List (exists_pointEvaluator_oneInput × List Bool) := fun p =>
    (List.range (p.1.2.1 + 1)).map fun j =>
      ((p.1.1, (p.1.2.2.1, p.1.2.2.2)),
        (p.2.drop (j * m p.1.1)).take (m p.1.1))
  have hnum : ComputableInPolyTime
      (fun p : (Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool =>
        p.1.2.1 + 1) encInput encUnary := by
    exact ComputableInPolyTime.unary_add'
      (by fun_prop) (ComputableInPolyTime.const 1)
  have hrange : ComputableInPolyTime
      (fun p : (Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool =>
        List.range (p.1.2.1 + 1)) encInput (encList encUnary) :=
    ComputableInPolyTime.range.comp hnum
  have hstep : ComputableInPolyTime
      (fun p : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) × ℕ =>
        ((p.1.1.1, (p.1.1.2.2.1, p.1.1.2.2.2)),
          (p.1.2.drop (p.2 * m p.1.1.1)).take (m p.1.1.1)))
      (encProd encInput encUnary)
      (encProd exists_pointEvaluator_oneInputEnc encBits) := by
    have hhead : ComputableInPolyTime
        (fun p : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) × ℕ =>
          (p.1.1.1, (p.1.1.2.2.1, p.1.1.2.2.2)))
        (encProd encInput encUnary) exists_pointEvaluator_oneInputEnc := by
      fun_prop
    have hx : ComputableInPolyTime
        (fun p : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) × ℕ =>
          p.1.1.1) (encProd encInput encUnary) encSuccinct3CNF := by
      fun_prop
    have hcoin : ComputableInPolyTime
        (fun p : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) × ℕ =>
          p.1.2) (encProd encInput encUnary) encBits := by
      exact (ComputableInPolyTime.snd encOuter encBits).comp
        (ComputableInPolyTime.fst encInput encUnary)
    have hj : ComputableInPolyTime
        (fun p : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) × ℕ =>
          p.2) (encProd encInput encUnary) encUnary :=
      ComputableInPolyTime.snd encInput encUnary
    have hmarg := hm.comp hx
    have hstart : ComputableInPolyTime
        (fun p : ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) × ℕ =>
          p.2 * m p.1.1.1) (encProd encInput encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp (hj.prod hmarg)
    have hdrop := ComputableInPolyTime.bitsDropWithInput hcoin hstart
    have htake := ComputableInPolyTime.bitsTakeWithInput hdrop hmarg
    exact hhead.prod htake
  have hitems : ComputableInPolyTime items encInput
      (encList (encProd exists_pointEvaluator_oneInputEnc encBits)) := by
    dsimp only [items]
    exact ComputableInPolyTime.mapWithInput hrange hstep
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map (P := E) (items := items) hitems
  let combineMajority :
      (((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) ×
        List (Option ℕ)) → Option ℕ := fun p =>
      exists_pointEvaluator_majority (p.1.1.2.1 + 1) p.2
  have hcombine : ComputableInPolyTime combineMajority
      (encProd encInput (encList (encOption encUnary))) (encOption encUnary) := by
    let encFull := encProd encInput (encList (encOption encUnary))
    let Full := ((Succinct3CNFInstance × (ℕ × (List Bool × List ℕ))) × List Bool) ×
      List (Option ℕ)
    let encFullNat := encProd encFull encUnary
    let candidates : Full → List ℕ := fun p =>
      (p.2.filter Option.isSome).map (fun a => a.getD 0)
    let guard : Full → Bool := fun p => p.2.any Option.isNone
    let test : Full × ℕ → Bool := fun z => decide
      (z.1.1.1.2.1 + 1 < 2 * (z.1.2.filter (fun a => a = some z.2)).length)
    let findAnswer : Full → Option ℕ := fun p =>
      (candidates p).find? (fun v => test (p, v))
    have hCandidates : ∀ answers : List (Option ℕ),
        (answers.filter Option.isSome).map (fun a => a.getD 0) = answers.filterMap id := by
      intro answers
      induction answers with
      | nil => rfl
      | cons a answers ih => cases a <;> simp [ih]
    have hlist : ComputableInPolyTime
        (fun p : Full => p.2) encFull (encList (encOption encUnary)) :=
      ComputableInPolyTime.snd encInput (encList (encOption encUnary))
    have hfilter : ComputableInPolyTime
        (fun p : Full => p.2.filter Option.isSome) encFull
          (encList (encOption encUnary)) := by
      exact (ComputableInPolyTime.filter (by fun_prop)).comp hlist
    have hget : ComputableInPolyTime (fun a : Option ℕ => a.getD 0)
        (encOption encUnary) encUnary := by
      fun_prop
    have hcandidates : ComputableInPolyTime candidates encFull (encList encUnary) := by
      dsimp only [candidates]
      exact ComputableInPolyTime.mapWithInput hfilter (by fun_prop)
    have hguard : ComputableInPolyTime guard encFull encBool := by
      dsimp only [guard]
      exact ComputableInPolyTime.anyWithInput hlist (by fun_prop)
    have hanswerList : ComputableInPolyTime
        (fun z : (Full × ℕ) => z.1.2.filter (fun a => a = some z.2)) encFullNat
          (encList (encOption encUnary)) := by
      have hinput : ComputableInPolyTime (fun z : Full × ℕ => z.1)
          encFullNat encFull := ComputableInPolyTime.fst encFull encUnary
      have hlist' : ComputableInPolyTime (fun z : Full × ℕ => z.1.2)
          encFullNat (encList (encOption encUnary)) := hlist.comp hinput
      exact ComputableInPolyTime.filterWithInput hlist' (by fun_prop)
    have hcount : ComputableInPolyTime
        (fun z : Full × ℕ => (z.1.2.filter (fun a => a = some z.2)).length)
        encFullNat encUnary :=
      (ComputableInPolyTime.length_list (encOption encUnary)).comp hanswerList
    let encRest := encProd encUnary (encProd encBits (encList encUnary))
    have hfull : ComputableInPolyTime (fun z : Full × ℕ => z.1)
        encFullNat encFull := ComputableInPolyTime.fst encFull encUnary
    have hin : ComputableInPolyTime (fun z : Full × ℕ => z.1.1)
        encFullNat encInput :=
      (ComputableInPolyTime.fst encInput (encList (encOption encUnary))).comp hfull
    have houter : ComputableInPolyTime (fun z : Full × ℕ => z.1.1.1)
        encFullNat encOuter :=
      (ComputableInPolyTime.fst encOuter encBits).comp hin
    have hrest : ComputableInPolyTime (fun z : Full × ℕ => z.1.1.1.2)
        encFullNat encRest :=
      (ComputableInPolyTime.snd encSuccinct3CNF encRest).comp houter
    have hs : ComputableInPolyTime (fun z : Full × ℕ => z.1.1.1.2.1)
        encFullNat encUnary :=
      (ComputableInPolyTime.fst encUnary (encProd encBits (encList encUnary))).comp hrest
    have hM : ComputableInPolyTime (fun z : Full × ℕ => z.1.1.1.2.1 + 1)
        encFullNat encUnary := by
      exact ComputableInPolyTime.unary_add'
        hs (ComputableInPolyTime.const 1)
    have htwice := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) hcount
    have htest : ComputableInPolyTime test encFullNat encBool := by
      dsimp only [test]
      exact ComputableInPolyTime.unary_lt.comp (hM.prod htwice)
    have hfind : ComputableInPolyTime findAnswer encFull (encOption encUnary) := by
      dsimp only [findAnswer]
      exact ComputableInPolyTime.findWithInput hcandidates htest
    have himplemented : ComputableInPolyTime
        (fun p : Full => if guard p then none else findAnswer p)
        encFull (encOption encUnary) :=
      hguard.ite (ComputableInPolyTime.const none) hfind
    have hsame (p : Full) : combineMajority p =
        (if guard p then none else findAnswer p) := by
      dsimp only [combineMajority, exists_pointEvaluator_majority, guard, findAnswer,
        candidates, test]
      by_cases hg : p.2.any (fun a => a.isNone) = true
      · simp [hg]
      · have hfalse : p.2.any (fun a => a.isNone) = false :=
          Bool.eq_false_of_not_eq_true hg
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [← hCandidates p.2]
    exact himplemented.of_enc_eq fun p => congrArg (encOption encUnary) (hsame p)
  obtain ⟨R, hR⟩ := NonadaptiveProc.exists_map_with (P := Q)
    (f := combineMajority) hcombine
  let proc := R
  have hcoins : ComputableInPolyTime
      (fun xs : Succinct3CNFInstance × ℕ => (xs.2 + 1) * m xs.1)
      (encProd encSuccinct3CNF encUnary) encUnary := by
    have hs : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => xs.2 + 1)
        (encProd encSuccinct3CNF encUnary) encUnary := by
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.snd encSuccinct3CNF encUnary)
        (ComputableInPolyTime.const 1)
    have hm' : ComputableInPolyTime (fun xs : Succinct3CNFInstance × ℕ => m xs.1)
        (encProd encSuccinct3CNF encUnary) encUnary :=
      hm.comp (ComputableInPolyTime.fst encSuccinct3CNF encUnary)
    exact ComputableInPolyTime.unary_mul' hs hm'
  have hRun (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ)
      (c : List Bool) (point : List ℕ) (ρ : BitString ((s + 1) * m x)) :
      proc.run B ((x, (s, (c, point))), List.ofFn ρ) =
        exists_pointEvaluator_majority (s + 1) ((List.range (s + 1)).map fun j =>
          E.run B ((x, (c, point)),
            ((List.ofFn ρ).drop (j * m x)).take (m x))) := by
    rw [hR B _, hQ B _]
    simp only [combineMajority, items, List.map_map, Function.comp_def]
  refine ⟨proc, hcoins, hRun, ?_, ?_⟩
  · intro B x s c point v hExact ρ
    rw [hRun]
    have hEach : ∀ j < s + 1, E.run B ((x, (c, point)),
        ((List.ofFn ρ).drop (j * m x)).take (m x)) = some v := by
      intro j hj
      have hjm : j * m x + m x ≤ (s + 1) * m x := by
        have hmul := Nat.mul_le_mul_right (m x) (Nat.succ_le_of_lt hj)
        simpa [Nat.succ_mul, Nat.add_comm] using hmul
      have hblockLen : (((List.ofFn ρ).drop (j * m x)).take (m x)).length = m x := by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      let e : BitString (m x) := BitString.ofList (m x)
        (((List.ofFn ρ).drop (j * m x)).take (m x))
      have he : List.ofFn e = ((List.ofFn ρ).drop (j * m x)).take (m x) :=
        BitString.ofFn_ofList hblockLen
      rw [← he]
      exact hExact e
    have hanswers : ((List.range (s + 1)).map fun j =>
        E.run B ((x, (c, point)),
          ((List.ofFn ρ).drop (j * m x)).take (m x))) =
        List.replicate (s + 1) (some v) := by
      apply List.ext_getElem (by simp)
      intro j hj₁ hj₂
      simpa using hEach j (by simpa using hj₁)
    rw [hanswers]
    exact majority_replicate_some (by omega)
  · intro B x s c point v expected ρ hproc hwrong
    have hmajor : exists_pointEvaluator_majority (s + 1)
        ((List.range (s + 1)).map fun j =>
          E.run B ((x, (c, point)),
            ((List.ofFn ρ).drop (j * m x)).take (m x))) = some v :=
      (hRun B x s c point ρ).symm.trans hproc
    let answer : ℕ → Option ℕ := fun j =>
      E.run B ((x, (c, point)), ((List.ofFn ρ).drop (j * m x)).take (m x))
    let answers : List (Option ℕ) := (List.range (s + 1)).map answer
    have hmajor' : exists_pointEvaluator_majority (s + 1) answers = some v := by
      simpa only [answers, answer] using hmajor
    have hnone : answers.any (fun a => a.isNone) = false := by
      by_contra hn
      have hn' : answers.any (fun a => a.isNone) = true := by
        cases h : answers.any (fun a => a.isNone) <;> simp_all
      simp [exists_pointEvaluator_majority, hn'] at hmajor'
    have hfind : (answers.filterMap id).find? (fun w => decide ((s + 1) <
        2 * (answers.filter (fun a => a = some w)).length)) = some v := by
      simpa [exists_pointEvaluator_majority, hnone] using hmajor'
    have hstrict : s + 1 < 2 * (answers.filter (fun a => a = some v)).length := by
      have hp := List.find?_some hfind
      simpa only [decide_eq_true_eq] using hp
    have hlenV : (answers.filter (fun a => a = some v)).length =
        ((List.range (s + 1)).filter fun j => answer j = some v).length := by
      simp only [answers, answer, ← List.countP_eq_length_filter, List.countP_map]
      rfl
    have hlenCardV : ((List.range (s + 1)).filter
        (fun j => answer j = some v)).length =
        ((Finset.range (s + 1)).filter fun j => answer j = some v).card := by
      rw [(List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm]
      simp [List.toFinset_range]
    have hsubset : ((Finset.range (s + 1)).filter
        (fun j => answer j = some v)) ⊆
        ((Finset.range (s + 1)).filter fun j =>
          ∃ w, answer j = some w ∧ w ≠ expected) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨hj, hanswer⟩
      exact ⟨hj, ⟨v, hanswer, hwrong⟩⟩
    have hcard := Finset.card_le_card hsubset
    have hmajorityBound : s + 1 ≤ 2 *
        ((Finset.range (s + 1)).filter fun j =>
          ∃ w, answer j = some w ∧ w ≠ expected).card := by
      rw [hlenV, hlenCardV] at hstrict
      omega
    simpa only [answer] using hmajorityBound

open Classical in
/-- A wrong strict majority among `s + 1` independent runs requires at least half the runs to
return a wrong value. Combined with the single-run `1/16` bound, the binomial tail gives error
at most `2^-s`. -/
private theorem card_filter_wrong_majority_le
    (m : Succinct3CNFInstance → ℕ)
    (E : NonadaptiveProc (encProd exists_pointEvaluator_oneInputEnc encBits)
      (encOption encUnary))
    (proc : NonadaptiveProc
      (encProd (encProd encSuccinct3CNF (encProd encUnary (encProd encBits
        (encList encUnary)))) encBits) (encOption encUnary))
    (hMajority : ∀ (B : Set (List Bool)) (x : Succinct3CNFInstance) (s : ℕ) (c : List Bool)
        (point : List ℕ) (v expected : ℕ) (ρ : BitString ((s + 1) * m x)),
      proc.run B ((x, (s, (c, point))), List.ofFn ρ) = some v →
      v ≠ expected →
      s + 1 ≤ 2 * ((Finset.range (s + 1)).filter fun j =>
        ∃ w, E.run B ((x, (c, point)),
          ((List.ofFn ρ).drop (j * m x)).take (m x)) = some w ∧ w ≠ expected).card)
    {B : Set (List Bool)} {x : Succinct3CNFInstance} {s : ℕ} {c : List Bool}
    {point : List ℕ} {expected : ℕ}
    (hBad : 16 * (Finset.univ.filter fun e : BitString (m x) =>
      ∃ v, E.run B ((x, (c, point)), List.ofFn e) = some v ∧ v ≠ expected).card ≤ 2 ^ m x) :
    2 ^ s * (Finset.univ.filter fun r : BitString ((s + 1) * m x) =>
      ∃ v, proc.run B ((x, (s, (c, point))), List.ofFn r) = some v ∧ v ≠ expected).card ≤
      2 ^ ((s + 1) * m x) := by
  let Bad : List Bool → Prop := fun w =>
    ∃ v, E.run B ((x, (c, point)), w) = some v ∧ v ≠ expected
  have hTail := card_filter_half_bad_blocks_le (m := m x) (M := s + 1)
    (Bad := Bad) (by simpa only [Bad] using hBad)
  have hsubset :
      (Finset.univ.filter fun r : BitString ((s + 1) * m x) =>
        ∃ v, proc.run B ((x, (s, (c, point))), List.ofFn r) = some v ∧ v ≠ expected).card ≤
      (Finset.univ.filter fun r : BitString ((s + 1) * m x) =>
        s + 1 ≤ 2 * ((Finset.range (s + 1)).filter fun j =>
          Bad (((List.ofFn r).drop (j * m x)).take (m x))).card).card := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨v, hrun, hneq⟩ := hr
    exact hMajority B x s c point v expected r hrun hneq
  have hpow : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hTail' : 2 ^ (s + 1) *
      (Finset.univ.filter fun r : BitString ((s + 1) * m x) =>
        s + 1 ≤ 2 * ((Finset.range (s + 1)).filter fun j =>
          Bad (((List.ofFn r).drop (j * m x)).take (m x))).card).card ≤
      2 ^ ((s + 1) * m x) := by
    simpa only [Bad] using hTail
  have hfirst := Nat.mul_le_mul_left (2 ^ s) hsubset
  have hsecond := Nat.mul_le_mul_right
    (Finset.univ.filter fun r : BitString ((s + 1) * m x) =>
      s + 1 ≤ 2 * ((Finset.range (s + 1)).filter fun j =>
        Bad (((List.ofFn r).drop (j * m x)).take (m x))).card).card hpow
  exact hfirst.trans (hsecond.trans hTail')

/-- Amplified evaluation with refusal. Run the correction procedure at precision `5`
on the proof of the key `s + 1` times on independent coins, the directions decoded from fair coins
as in the correction procedure; return the value returned by more than half of the runs, and
refuse if some run refuses or no value has a strict majority. -/
theorem exists_pointEvaluator (P : Packing q) : Nonempty (PointEvaluator P) := by
  obtain ⟨m, E, hm, hExact, hNear⟩ := exists_singleRunEvaluator P
  obtain ⟨proc, hcoins, _hRun, hRepeatedExact, hMajority⟩ :=
    exists_repeatedEvaluator_majority m E hm
  let coins : Succinct3CNFInstance × ℕ → ℕ := fun xs => (xs.2 + 1) * m xs.1
  refine ⟨PointEvaluator.mk coins proc hcoins ?_ ?_⟩
  · intro B x s c p hp hpEq A hA z ρ
    let : Fact p.Prime := hp
    exact hRepeatedExact B x s c (List.ofFn fun j => (z j).val) (eval z A).val
      (fun ρ' => hExact B x c p hpEq A hA z ρ') ρ
  · intro B x s c p hp hpEq A hA z
    let : Fact p.Prime := hp
    have hsingle := hNear B x c p hpEq A hA z
    exact card_filter_wrong_majority_le m E proc
      (fun B' x' s' c' point' v expected ρ =>
        hMajority B' x' s' c' point' v expected ρ)
      (B := B) (x := x) (s := s) (c := c)
      (point := List.ofFn fun j => (z j).val) (expected := (eval z A).val) hsingle

end Cslib.Complexity.MIP
