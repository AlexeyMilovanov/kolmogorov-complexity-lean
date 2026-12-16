/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import KolmogorovFrontier.Shared.DistinguishingMeasures
-- Needs the body of `DistinguishesWith` to prove the compiled program distinguishes its target.
import all KolmogorovFrontier.Shared.DistinguishingMeasures
import CslibFrontier.Computability.Complexity.Classes.Tally
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.ShortWords
import KolmogorovFrontier.Distinguishing.Basic
import KolmogorovFrontier.Distinguishing.SingleQueryGadget

/-!
# Modular fingerprints and the oracle bound of Buhrman, Fortnow and Laplante

Every member `x` of a set `A` is separated from the other members of `A` of its length `n` by a
modulus `m + 1` with `m < n (d − 1) + 7`, where `d = ‖A^{=n}‖`. The data of the distinguishing
program for `x` are the bits of `m` and of the residue `r = val(x) mod (m + 1)` in two blocks of
the same length, at most `2 log d + 2 log n + 10` bits. The program accepts a candidate `z` when
`val(z) mod (m + 1) = r` and `z ∈ A`; with the single-query oracle compiler this gives, for every
oracle `A` and every `x ∈ A`, `CD^{t,A}(x) ≤ 2 log ‖A^{=|x|}‖ + 2 log |x| + O(1)` in polynomial
time `t` (Lemma 3.2 of Buhrman, Fortnow and Laplante). The modulus comes from a Chebyshev bound on
`lcm(1, …, M)` instead of the prime number theorem.

## Main definitions

* `Cslib.Kolmogorov.bflData`: the data word made of the bits of `m` and of `r`.
* `Cslib.Kolmogorov.bflResidueOK`: the residue check.
* `Cslib.Kolmogorov.bflQuery`, `Cslib.Kolmogorov.bflDecide`: the oracle query of the program and
  the program with a membership test in place of the oracle.

## Main results

* `Cslib.Kolmogorov.exists_modulus_separating`: a small separating modulus.
* `Cslib.Kolmogorov.exists_bflData_length_le`: the data and their length.
* `Cslib.Kolmogorov.computableInPolyTime_bflResidueOK`: the residue check is polynomial-time.
* `Cslib.Kolmogorov.exists_cdLenOracleAt_le`: the oracle bound.

## References

* H. Buhrman, L. Fortnow, S. Laplante, *Resource-bounded Kolmogorov complexity revisited*,
  SIAM J. Comput. 31(3), 2002.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace Cslib.Kolmogorov

open Cslib.BitString (binaryValue binaryWord)

/-- For every set `A` and `x ∈ A` there is `m < |x| (d − 1) + 7`, with `d = ‖A^{=|x|}‖`, such
that no other member of `A` of length `|x|` has the residue of `x` modulo `m + 1`. -/
theorem exists_modulus_separating (A : Set (List Bool)) {x : List Bool} (hx : x ∈ A) :
    ∃ m < x.length * ({z | z ∈ A ∧ z.length = x.length}.ncard - 1) + 7,
      ∀ z ∈ A, z.length = x.length → z ≠ x →
        binaryValue z % (m + 1) ≠ binaryValue x % (m + 1) := by
  classical
  let slice : Set (List Bool) := {z | z ∈ A ∧ z.length = x.length}
  let S : Set (List Bool) := A \ {x}
  let d := slice.ncard
  have hfinite : slice.Finite :=
    (List.finite_length_eq Bool x.length).subset fun _ hz => hz.2
  have hxSlice : x ∈ slice := by simp [slice, hx]
  have hdpos : 0 < d := by
    simpa [d] using (Set.ncard_pos hfinite).2 ⟨x, hxSlice⟩
  have hs : ∀ T : Finset (List Bool),
      (∀ w ∈ T, w ∈ S ∧ w.length = x.length) → T.card ≤ d - 1 := by
    intro T hT
    have hxnot : x ∉ T := by
      intro hxT
      have hxS : x ∈ S := (hT x hxT).1
      simp [S] at hxS
    have hsubset : (↑(insert x T) : Set (List Bool)) ⊆ slice := by
      intro w hw
      simp only [Finset.mem_coe, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hxSlice
      · exact ⟨(hT w hw).1.1, (hT w hw).2⟩
    have hcard : (insert x T).card ≤ d := by
      calc
        (insert x T).card = ((↑(insert x T) : Set (List Bool)).ncard) :=
          (Set.ncard_coe_finset _).symm
        _ ≤ slice.ncard := Set.ncard_le_ncard hsubset hfinite
        _ = d := rfl
    rw [Finset.card_insert_of_notMem hxnot] at hcard
    omega
  have hu : x ∉ S := by simp [S]
  obtain ⟨m, hm, hnot⟩ :=
    Cslib.Complexity.Tally.exists_fingerprint_notMem
      (S := S) (u := x) (s := d - 1) (M := x.length * (d - 1) + 7)
      hs (by rfl) hu
  refine ⟨m, ?_, ?_⟩
  · simpa [d, slice] using hm
  · intro z hz hlen hzx heq
    have hzS : z ∈ S := by simp [S, hz, hzx]
    have hfp : Cslib.Complexity.Tally.fingerprint z m =
        Cslib.Complexity.Tally.fingerprint x m := by
      simp [Cslib.Complexity.Tally.fingerprint, hlen,
        Cslib.Complexity.Tally.residue_eq, heq]
    have hmem : Cslib.Complexity.Tally.fingerprint x m ∈
        Cslib.Complexity.Tally.fingerprints S := by
      exact ⟨z, hzS, m, hfp⟩
    exact hnot hmem

/-- The data word of the distinguishing program: the bits of `m` and of `r`, most significant
first, each in a block of length `size m`. -/
def bflData (m r : ℕ) : List Bool := binaryWord m.size m ++ binaryWord m.size r

/-- For `r ≤ m`, the data word `bflData m r` has length `2 size m`, its first half encodes `m`
and its second half encodes `r`. -/
theorem bflData_spec {m r : ℕ} (hr : r ≤ m) :
    (bflData m r).length = 2 * m.size ∧
      binaryValue ((bflData m r).take ((bflData m r).length / 2)) = m ∧
      binaryValue ((bflData m r).drop ((bflData m r).length / 2)) = r := by
  have hm : m < 2 ^ m.size := Nat.lt_size_self m
  have hr' : r < 2 ^ m.size := hr.trans_lt hm
  have hlenm := Cslib.BitString.length_binaryWord hm
  have hlenr := Cslib.BitString.length_binaryWord hr'
  have hdata : (bflData m r).length = 2 * m.size := by
    simp [bflData, hlenm, hlenr]
    omega
  have hhalf : (bflData m r).length / 2 = m.size := by
    rw [hdata]
    omega
  refine ⟨hdata, ?_, ?_⟩
  · rw [hhalf]
    change binaryValue ((binaryWord m.size m ++ binaryWord m.size r).take m.size) = m
    rw [List.take_left' hlenm, Cslib.BitString.binaryValue_binaryWord]
  · rw [hhalf]
    change binaryValue ((binaryWord m.size m ++ binaryWord m.size r).drop m.size) = r
    rw [List.drop_left' hlenm, Cslib.BitString.binaryValue_binaryWord]

/-- `size (n e + 6) ≤ log n + log (e + 1) + 5`. -/
theorem size_mul_add_six_le (n e : ℕ) :
    (n * e + 6).size ≤ Nat.log 2 n + Nat.log 2 (e + 1) + 5 := by
  let a := Nat.log 2 n
  let b := Nat.log 2 (e + 1)
  apply Nat.size_le.2
  have hn : n < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have he : e < 2 ^ (b + 1) :=
    (Nat.lt_succ_self e).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (e + 1))
  have hmul := Nat.mul_lt_mul'' hn he
  have hmul' : n * e < 2 ^ (a + b + 2) := by
    rw [← Nat.pow_add, show a + 1 + (b + 1) = a + b + 2 by omega] at hmul
    exact hmul
  have hpow : 1 ≤ 2 ^ (a + b + 2) := Nat.one_le_two_pow
  calc
    n * e + 6 < 2 ^ (a + b + 2) + 6 := Nat.add_lt_add_right hmul' 6
    _ ≤ 8 * 2 ^ (a + b + 2) := by omega
    _ = 2 ^ ((a + b + 2) + 3) := by
      calc
        8 * 2 ^ (a + b + 2) = 2 ^ (a + b + 2) * 8 := Nat.mul_comm _ _
        _ = 2 ^ (a + b + 2) * 2 ^ 3 := by norm_num
        _ = 2 ^ ((a + b + 2) + 3) := (Nat.pow_add 2 (a + b + 2) 3).symm
    _ = 2 ^ (a + b + 5) := by congr 1

/-- For every set `A` and `x ∈ A` there are `r ≤ m` such that the data word `bflData m r` has
length at most `2 log ‖A^{=|x|}‖ + 2 log |x| + 10`, every input `⟨bflData m r, ⟨z, []⟩⟩` with
`|z| = |x|` has length at most `10 |x| + 22`, and a member `z` of `A` of length `|x|` has residue
`r` modulo `m + 1` exactly when `z = x`. -/
theorem exists_bflData_length_le (A : Set (List Bool)) {x : List Bool} (hx : x ∈ A) :
    ∃ m r : ℕ, r ≤ m ∧
      (bflData m r).length ≤
        2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard + 2 * Nat.log 2 x.length + 10 ∧
      (∀ z : List Bool, z.length = x.length →
        (encProd encBits encBits (bflData m r, encProd encBits encBits (z, []))).length ≤
          10 * x.length + 22) ∧
      ∀ z ∈ A, z.length = x.length → (binaryValue z % (m + 1) = r ↔ z = x) := by
  classical
  let n := x.length
  let S : Set (List Bool) := {z | z ∈ A ∧ z.length = n}
  let d := S.ncard
  have hfinite : S.Finite := (List.finite_length_eq Bool n).subset fun _ hz => hz.2
  have hxS : x ∈ S := by simp [S, n, hx]
  have hdpos : 0 < d := by
    simpa [d] using (Set.ncard_pos hfinite).2 ⟨x, hxS⟩
  have hdge : 1 ≤ d := Nat.succ_le_of_lt hdpos
  obtain ⟨m, hm, hsep⟩ := exists_modulus_separating A hx
  change m < n * (d - 1) + 7 at hm
  have hm' : m ≤ n * (d - 1) + 6 := by omega
  let r := binaryValue x % (m + 1)
  have hr : r ≤ m := by
    dsimp [r]
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  have hlenSet : {z : List Bool | z.length = n}.Finite := List.finite_length_eq Bool n
  have hsubset : S ⊆ {z : List Bool | z.length = n} := fun _ hz => hz.2
  have hdle : d ≤ 2 ^ n := by
    calc
      d ≤ ({z : List Bool | z.length = n}.ncard) := Set.ncard_le_ncard hsubset hlenSet
      _ = 2 ^ n := by
        have hcast : (({z : List Bool | z.length = n}.ncard : ℕ) : ℕ∞) =
            (2 ^ n : ℕ∞) := by
          rw [hlenSet.cast_ncard_eq, Cslib.BitString.encard_setOf_length_eq]
        exact_mod_cast hcast
  have hdltpow : d < 2 ^ (n + 1) := by
    calc
      d ≤ 2 ^ n := hdle
      _ < 2 ^ n * 2 := by
        have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      _ = 2 ^ (n + 1) := by rw [pow_succ]
  have hlogd : Nat.log 2 d ≤ n := by
    have h := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero n) hdltpow
    exact Nat.lt_succ_iff.mp h
  have hlogn : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hsize : m.size ≤ Nat.log 2 n + Nat.log 2 d + 5 := by
    calc
      m.size ≤ (n * (d - 1) + 6).size := Nat.size_le_size hm'
      _ ≤ Nat.log 2 n + Nat.log 2 ((d - 1) + 1) + 5 := size_mul_add_six_le n (d - 1)
      _ = Nat.log 2 n + Nat.log 2 d + 5 := by rw [Nat.sub_add_cancel hdge]
  have hdataLen := (bflData_spec hr).1
  have hdataBound : (bflData m r).length ≤
      2 * Nat.log 2 d + 2 * Nat.log 2 n + 10 := by
    rw [hdataLen]
    omega
  have hdataShort : (bflData m r).length ≤ 4 * n + 10 := by omega
  refine ⟨m, r, hr, hdataBound, ?_, ?_⟩
  · intro z hz
    have hz' : z.length = n := by simpa [n] using hz
    calc
      (encProd encBits encBits
        (bflData m r, encProd encBits encBits (z, []))).length =
          2 * (bflData m r).length + 1 + (2 * z.length + 1 + 0) := by
            change (Cslib.Encoding.delimit (bflData m r) ++
              (Cslib.Encoding.delimit z ++ [])).length = _
            simp [Cslib.Encoding.length_delimit]
      _ ≤ 10 * n + 22 := by rw [hz']; omega
  · intro z hz hzlen
    constructor
    · intro hzres
      by_contra hzx
      have hneq := hsep z hz hzlen hzx
      exact hneq (by simpa [r] using hzres)
    · intro hzx
      subst z
      rfl

/-- The residue check on a data word `w` and a candidate `z`: the residue of `z` modulo one plus
the value of the first half of `w` equals the value of the second half of `w`. -/
def bflResidueOK (wz : List Bool × List Bool) : Bool :=
  decide (binaryValue wz.2 % (binaryValue (wz.1.take (wz.1.length / 2)) + 1) =
    binaryValue (wz.1.drop (wz.1.length / 2)))

/-- The oracle query of the distinguishing program on the encoded condition `c = ⟨z, []⟩`:
`true :: z` if the residue check passes, and `[false]` otherwise. -/
def bflQuery (wc : List Bool × List Bool) : List Bool :=
  if bflResidueOK (wc.1, Cslib.Encoding.undelimit wc.2) then
    true :: Cslib.Encoding.undelimit wc.2 else [false]

/-- The distinguishing program with a membership test `fA` in place of the oracle: accept the
candidate when it passes the membership test and the residue check. -/
def bflDecide (fA : List Bool → Bool) (wc : List Bool × List Bool) : List Bool :=
  [fA (Cslib.Encoding.undelimit wc.2) && bflResidueOK (wc.1, Cslib.Encoding.undelimit wc.2)]

/-- The residue check is computable in polynomial time. -/
theorem computableInPolyTime_bflResidueOK :
    ComputableInPolyTime bflResidueOK (encProd encBits encBits) encBool := by
  let hw := Turing.MultiTapeTM.ComputableInPolyTime.fst encBits encBits
  let hhalf := (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 2).comp
    (Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hw)
  let htake := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hw hhalf
  let hdrop := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hw hhalf
  let hleft := Turing.MultiTapeTM.ComputableInPolyTime.bitsBinaryValue.comp htake
  let hright := Turing.MultiTapeTM.ComputableInPolyTime.bitsBinaryValue.comp hdrop
  let hvalue := Turing.MultiTapeTM.ComputableInPolyTime.bitsBinaryValue.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.snd encBits encBits)
  let hmodulus := Turing.MultiTapeTM.ComputableInPolyTime.binary_add' hleft
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  let hresidue := Turing.MultiTapeTM.ComputableInPolyTime.binary_mod' hvalue hmodulus
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun wz : List Bool × List Bool =>
      decide (binaryValue wz.2 % (binaryValue (wz.1.take (wz.1.length / 2)) + 1) =
        binaryValue (wz.1.drop (wz.1.length / 2))))
    (encProd encBits encBits) encBool
  exact Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hresidue hright

/-- The oracle query is computable in polynomial time. -/
theorem computableInPolyTime_bflQuery :
    ComputableInPolyTime bflQuery (encProd encBits encBits) encBits := by
  let hpair := (ComputableInPolyTime.fst encBits encBits).prod
    (ComputableInPolyTime.undelimit.comp
      (ComputableInPolyTime.snd encBits encBits))
  exact (ComputableInPolyTime.ite'
    (computableInPolyTime_bflResidueOK.comp hpair)
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.undelimit.comp
        (ComputableInPolyTime.snd encBits encBits)))
    (ComputableInPolyTime.const [false])).of_enc_eq fun ⟨w, c⟩ => by
      rfl

/-- With a polynomial-time membership test, the distinguishing program is computable in
polynomial time. -/
theorem computableInPolyTime_bflDecide {fA : List Bool → Bool}
    (hfA : ComputableInPolyTime fA encBits encBool) :
    ComputableInPolyTime (bflDecide fA) (encProd encBits encBits) encBits := by
  let hCandidate : ComputableInPolyTime
      (fun wc : List Bool × List Bool => Cslib.Encoding.undelimit wc.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encBits encBits)
  let hInput : ComputableInPolyTime
      (fun wc : List Bool × List Bool => (wc.1, Cslib.Encoding.undelimit wc.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.fst encBits encBits).prod hCandidate
  let hMember : ComputableInPolyTime
      (fun wc : List Bool × List Bool => fA (Cslib.Encoding.undelimit wc.2))
      (encProd encBits encBits) encBool := hfA.comp hCandidate
  let hResidue : ComputableInPolyTime
      (fun wc : List Bool × List Bool =>
        bflResidueOK (wc.1, Cslib.Encoding.undelimit wc.2))
      (encProd encBits encBits) encBool := computableInPolyTime_bflResidueOK.comp hInput
  have hAnd := ComputableInPolyTime.bool_and' hMember hResidue
  have hList : ComputableInPolyTime (fun wc : List Bool × List Bool =>
      [fA (Cslib.Encoding.undelimit wc.2) &&
        bflResidueOK (wc.1, Cslib.Encoding.undelimit wc.2)])
      (encProd encBits encBits) encBits :=
    (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp hAnd
  exact hList.of_enc_eq fun wc => by
    simp only [bflDecide]

/-- On the data word `bflData m r` with `r ≤ m`, the residue check tests
`val(z) mod (m + 1) = r`. -/
theorem bflResidueOK_bflData {m r : ℕ} (hr : r ≤ m) (z : List Bool) :
    bflResidueOK (bflData m r, z) = decide (binaryValue z % (m + 1) = r) := by
  have hm_lt : m < 2 ^ m.size := Nat.lt_size_self m
  have hr_lt : r < 2 ^ m.size := lt_of_le_of_lt hr hm_lt
  have hm_len := Cslib.BitString.length_binaryWord hm_lt
  have hr_len := Cslib.BitString.length_binaryWord hr_lt
  have hlen : (bflData m r).length = 2 * m.size := by
    simp only [bflData, List.length_append, hm_len, hr_len]
    omega
  have hhalf : (bflData m r).length / 2 = m.size := by omega
  have htake : (bflData m r).take ((bflData m r).length / 2) = binaryWord m.size m := by
    rw [hhalf, bflData]
    exact List.take_left' hm_len
  have hdrop : (bflData m r).drop ((bflData m r).length / 2) = binaryWord m.size r := by
    rw [hhalf, bflData]
    exact List.drop_left' hm_len
  unfold bflResidueOK
  rw [htake, hdrop, Cslib.BitString.binaryValue_binaryWord,
    Cslib.BitString.binaryValue_binaryWord]

/-- Lemma 3.2 of Buhrman, Fortnow and Laplante, uniformly in the oracle: there are a polynomial
`q` and a constant `c` such that for every set `A`, every `x ∈ A` and every `t ≥ q(|x|)`,
`CD^{t,A}(x) ≤ 2 log ‖A^{=|x|}‖ + 2 log |x| + c`. -/
theorem exists_cdLenOracleAt_le :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (A : Set (List Bool)) (x : List Bool), x ∈ A →
      ∀ t : ℕ, q.eval x.length ≤ t →
        cdLenOracleAt A t x [] ≤
          ((2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
            2 * Nat.log 2 x.length + c : ℕ) : ℕ∞) := by
  classical
  obtain ⟨hdr, pT, hcompiler⟩ :=
    exists_condOracleRunFor_singleQuery (F := bflQuery) computableInPolyTime_bflQuery
  let q : Polynomial ℕ := pT.comp (10 * Polynomial.X + 22)
  refine ⟨q, 10 + hdr.length, ?_⟩
  intro A x hx t ht
  obtain ⟨m, r, hr, hwlen, hinput, hres⟩ := exists_bflData_length_le A hx
  let w := bflData m r
  have hdist : DistinguishesWith (condOracleRunFor A) {z | z.length = x.length} t
      (hdr ++ w) x [] := by
    intro z hz
    have htime : pT.eval
        (encProd encBits encBits (w, encProd encBits encBits (z, []))).length ≤ t := by
      calc
        pT.eval (encProd encBits encBits (w, encProd encBits encBits (z, []))).length
            ≤ pT.eval (10 * x.length + 22) :=
              Polynomial.monotone_eval pT (hinput z hz)
        _ = q.eval x.length := by simp [q, Polynomial.eval_comp]
        _ ≤ t := ht
    obtain ⟨β, hrun, hβ⟩ :=
      hcompiler A w (encProd encBits encBits (z, [])) t htime
    have hquery : bflQuery (w, encProd encBits encBits (z, [])) =
        (if binaryValue z % (m + 1) = r then true :: z else [false]) := by
      simp [bflQuery, w, encProd_apply, encBits_apply, bflResidueOK_bflData hr]
    have hβ' : β = true ↔ binaryValue z % (m + 1) = r ∧ z ∈ A := by
      rw [hβ, hquery]
      by_cases hresidue : binaryValue z % (m + 1) = r <;> simp [hresidue]
    have hres' : (binaryValue z % (m + 1) = r ∧ z ∈ A) ↔ z = x := by
      constructor
      · rintro ⟨hval, hzA⟩
        exact (hres z hzA hz).mp hval
      · intro hzx
        subst z
        exact ⟨(hres x hx rfl).mpr rfl, hx⟩
    refine ⟨[β], hrun, ?_⟩
    simpa using hβ'.trans hres'
  calc
    cdLenOracleAt A t x [] ≤ ((hdr ++ w).length : ℕ∞) := by
      change cdLenWith (condOracleRunFor A) t x [] ≤ _
      exact cdLenWith_le_length hdist
    _ = ((w.length + hdr.length : ℕ) : ℕ∞) := by
      simp [List.length_append, Nat.add_comm]
    _ ≤ ((2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
        2 * Nat.log 2 x.length + (10 + hdr.length) : ℕ) : ℕ∞) := by
      exact_mod_cast (show w.length + hdr.length ≤
        2 * Nat.log 2 {z | z ∈ A ∧ z.length = x.length}.ncard +
          2 * Nat.log 2 x.length + (10 + hdr.length) by
        dsimp [w]
        omega)

end Cslib.Kolmogorov
