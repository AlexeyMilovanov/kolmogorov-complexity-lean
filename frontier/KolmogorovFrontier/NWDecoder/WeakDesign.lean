/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Reconstruction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Parameters of the Nisan–Wigderson decoder and a greedy weak design

The parameters of the generator are a message length `msgLen`, a seed grid of `blockLen` rows and
`q + 1` columns, an output length `m` and an inverse advantage `epsInv`. Block `i` of the design
takes one cell in every row of the grid; the columns are chosen row by row by the method of
conditional expectations, minimizing the weight `Σ_{j < i, S_j[r] = c} 2^{|S_i ∩ S_j|}` of the
partial block. The potential inequality
`(q + 1)^ℓ · Σ_{j < i} 2^{|S_i ∩ S_j|} ≤ i · (q + 2)^ℓ` (`ℓ = blockLen`) bounds the size of every
reconstruction of the design by `⌊m (q + 2)^ℓ / (q + 1)^ℓ⌋`, for all parameters.

## Main definitions

* `Cslib.Kolmogorov.NW.NWParams`: the parameters, with `Valid`, `seedLen`, `bitsPot`, `bits` and
  the derived quantities of the list decoder.
* `Cslib.Kolmogorov.NW.greedyCols`: the greedy column lists.
* `Cslib.Kolmogorov.NW.weakDesign`: the row design of the greedy columns.

## Main results

* `Cslib.Kolmogorov.NW.NWParams.bitsPot_le_bits`: `bitsPot ≤ m + 2mℓ/(q + 1)` when `ℓ ≤ q + 1`.
* `Cslib.Kolmogorov.NW.NWParams.Valid.bounds`: arithmetic consequences of `Valid`.
* `Cslib.Kolmogorov.NW.potential_greedyBlock`: the potential inequality.
* `Cslib.Kolmogorov.NW.reconstructionBits_weakDesign_le`: every reconstruction of the design has at
  most `bitsPot` bits.
* `Cslib.Kolmogorov.NW.computableInPolyTime_greedyCols`: the columns in polynomial time.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Definition 4.3 and Lemma 4.4.
-/

public section

namespace Cslib.Kolmogorov.NW

/-- Parameters of the Nisan–Wigderson generator on a codeword: message length, number of seed
columns minus one, block length (number of seed rows), output length and inverse advantage. -/
structure NWParams where
  /-- The length of the message `x`. -/
  msgLen : ℕ
  /-- The seed grid has `q + 1` columns. -/
  q : ℕ
  /-- The block length `ℓ`: the seed grid has `ℓ` rows. -/
  blockLen : ℕ
  /-- The output length of the generator. -/
  m : ℕ
  /-- The inverse of the advantage of the test. -/
  epsInv : ℕ

namespace NWParams

/-- Validity of the parameters: `m > 0`, `blockLen ≥ 2`, `epsInv > 0` and
`16 m⁴ epsInv⁴ (k + 1) ≤ 2 ^ s` with `s = ⌊blockLen / 2⌋` and `k = ⌈msgLen / s⌉`. -/
def Valid (P : NWParams) : Prop :=
  0 < P.m ∧ 2 ≤ P.blockLen ∧ 0 < P.epsInv ∧
  let s := P.blockLen / 2
  let k := (P.msgLen + s - 1) / s
  16 * P.m ^ 4 * P.epsInv ^ 4 * (k + 1) ≤ 2 ^ s

/-- The seed length `(q + 1) · blockLen`. -/
def seedLen (P : NWParams) : ℕ := (P.q + 1) * P.blockLen

/-- The potential bound `⌊m (q + 2)^ℓ / (q + 1)^ℓ⌋` on the size of a reconstruction. -/
def bitsPot (P : NWParams) : ℕ :=
  P.m * (P.q + 2) ^ P.blockLen / (P.q + 1) ^ P.blockLen

/-- The bound `m + ⌊2 m ℓ / (q + 1)⌋`. -/
def bits (P : NWParams) : ℕ :=
  P.m + 2 * P.m * P.blockLen / (P.q + 1)

/-- `s`: the degree of the field `GF(2 ^ s)` of the outer code. -/
def fieldDeg (P : NWParams) : ℕ := P.blockLen / 2

/-- `k`: the number of `s`-bit message symbols. -/
def numCoeffs (P : NWParams) : ℕ := (P.msgLen + P.fieldDeg - 1) / P.fieldDeg

/-- `E = m · epsInv`: the decoder works at agreement `1/2 + 1/E`. -/
def advInv (P : NWParams) : ℕ := P.m * P.epsInv

/-- The Sudan weight `max k 1` (the messages are polynomials of degree `< k ≤ weight`). -/
def weight (P : NWParams) : ℕ := max P.numCoeffs 1

/-- `A₀ = ⌈2 ^ s / E⌉`, the agreement threshold of the outer decoder. -/
def agreeMin (P : NWParams) : ℕ := (2 ^ P.fieldDeg + P.advInv - 1) / P.advInv

/-- The weighted degree `D = A₀ - 1` of the Sudan interpolant. -/
def sudanDeg (P : NWParams) : ℕ := P.agreeMin - 1

/-- The number of bits of the list index. -/
def idxWidth (P : NWParams) : ℕ := Nat.size (4 * P.advInv ^ 3)

/-- The number of points in one Hadamard block: `2 ^ (blockLen - s)`. -/
def blockPts (P : NWParams) : ℕ := 2 ^ (P.blockLen - P.fieldDeg)

end NWParams

namespace NWParams

private theorem bitsPot_le_bits_aux_key (q ell : ℕ) (h : ell ≤ q + 1) :
    (q + 2) ^ ell * (q + 1) ≤ (q + 1 + 2 * ell) * (q + 1) ^ ell := by
  have hn : (0 : ℝ) < q + 1 := by positivity
  have hell : (ell : ℝ) ≤ q + 1 := by exact_mod_cast h
  have hy : 0 ≤ (ell : ℝ) / (q + 1) := by positivity
  have hy1 : (ell : ℝ) / (q + 1) ≤ 1 := by
    rw [div_le_iff₀ hn]
    simpa [one_mul] using hell
  have hstep : 1 + 1 / (q + 1 : ℝ) ≤ Real.exp (1 / (q + 1 : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (q + 1 : ℝ))]
  have hpow :
      (1 + 1 / (q + 1 : ℝ)) ^ ell ≤ Real.exp (1 / (q + 1 : ℝ)) ^ ell :=
    pow_le_pow_left₀ (by positivity) hstep ell
  have hexpPow : Real.exp (1 / (q + 1 : ℝ)) ^ ell =
      Real.exp ((ell : ℝ) / (q + 1)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hconvex := convexOn_exp.2 (by simp : (0 : ℝ) ∈ Set.univ)
    (by simp : (1 : ℝ) ∈ Set.univ) (by linarith) hy
    (by ring : (1 - (ell : ℝ) / (q + 1)) + (ell : ℝ) / (q + 1) = 1)
  have hlin : Real.exp ((ell : ℝ) / (q + 1)) ≤
      (1 - (ell : ℝ) / (q + 1)) + (ell : ℝ) / (q + 1) * Real.exp 1 := by
    simpa [smul_eq_mul, Real.exp_zero] using hconvex
  have hconv : Real.exp ((ell : ℝ) / (q + 1)) ≤
      1 + 2 * ((ell : ℝ) / (q + 1)) := by
    calc
      _ ≤ (1 - (ell : ℝ) / (q + 1)) + (ell : ℝ) / (q + 1) * Real.exp 1 := hlin
      _ ≤ 1 + 2 * ((ell : ℝ) / (q + 1)) := by
        have hprod := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hy
        nlinarith
  have hratio : (1 + 1 / (q + 1 : ℝ)) ^ ell ≤
      1 + 2 * ((ell : ℝ) / (q + 1)) := by
    calc
      _ ≤ Real.exp (1 / (q + 1 : ℝ)) ^ ell := hpow
      _ = Real.exp ((ell : ℝ) / (q + 1)) := hexpPow
      _ ≤ 1 + 2 * ((ell : ℝ) / (q + 1)) := hconv
  have hbase : ((q + 2 : ℝ) / (q + 1)) = 1 + 1 / (q + 1 : ℝ) := by
    field_simp
    ring
  have hright : ((q + 1 + 2 * ell : ℕ) : ℝ) / (q + 1) =
      1 + 2 * ((ell : ℝ) / (q + 1)) := by
    push_cast
    field_simp
  have hfrac : ((q + 2 : ℝ) / (q + 1)) ^ ell ≤
      ((q + 1 + 2 * ell : ℕ) : ℝ) / (q + 1) := by
    rw [hbase, hright]
    exact hratio
  rw [div_pow] at hfrac
  have hcross := (div_le_div_iff₀ (pow_pos hn ell) hn).1 hfrac
  exact_mod_cast hcross

end NWParams

/-- If `blockLen ≤ q + 1`, then `⌊m (q + 2)^ℓ / (q + 1)^ℓ⌋ ≤ m + ⌊2 m ℓ / (q + 1)⌋`. -/
theorem NWParams.bitsPot_le_bits (P : NWParams) (h : P.blockLen ≤ P.q + 1) :
    P.bitsPot ≤ P.bits := by
  change P.m * (P.q + 2) ^ P.blockLen / (P.q + 1) ^ P.blockLen ≤
    P.m + 2 * P.m * P.blockLen / (P.q + 1)
  let n := P.q + 1
  let a := P.m * (P.q + 2) ^ P.blockLen
  let b := (P.q + 1) ^ P.blockLen
  let c := P.m * (P.q + 1) + 2 * P.m * P.blockLen
  have hn : 0 < n := by dsimp [n]; omega
  have hkey := NWParams.bitsPot_le_bits_aux_key P.q P.blockLen h
  have hmul : a * n ≤ c * b := by
    change P.m * (P.q + 2) ^ P.blockLen * (P.q + 1) ≤
      (P.m * (P.q + 1) + 2 * P.m * P.blockLen) * (P.q + 1) ^ P.blockLen
    calc
      _ = P.m * ((P.q + 2) ^ P.blockLen * (P.q + 1)) := by ring
      _ ≤ P.m * ((P.q + 1 + 2 * P.blockLen) * (P.q + 1) ^ P.blockLen) :=
        Nat.mul_le_mul_left _ hkey
      _ = _ := by ring
  have hfloor : (a / b * b) * n ≤ c * b := by
    calc
      (a / b * b) * n ≤ a * n := Nat.mul_le_mul_right n (Nat.div_mul_le_self a b)
      _ ≤ c * b := hmul
  have hcancel : a / b * n ≤ c := by
    apply Nat.le_of_mul_le_mul_right (c := b) ?_ (Nat.pow_pos hn)
    calc
      (a / b * n) * b = (a / b * b) * n := by ring
      _ ≤ c * b := hfloor
  have hquotient : a / b ≤ c / n := (Nat.le_div_iff_mul_le hn).2 hcancel
  have hsplit : c / n = P.m + 2 * P.m * P.blockLen / n := by
    dsimp [c, n]
    have hnum : P.m * (P.q + 1) + 2 * P.m * P.blockLen =
        2 * P.m * P.blockLen + (P.q + 1) * P.m := by ring
    rw [hnum, Nat.add_mul_div_left _ _ hn]
    exact Nat.add_comm _ _
  simpa [a, b, n] using hquotient.trans_eq hsplit

/-- Arithmetic consequences of validity: `s ≥ 1`, `E ≥ 1`, `16 E⁴ (k + 1) ≤ 2^s`, `E ≤ 2^s`,
`2s ≤ ℓ ≤ 2s + 1`, `m, epsInv ≤ 2^s ≤ 2^ℓ`, `ℓ < 2^ℓ`, `msgLen ≤ k s` and `bitsPot ≤ m 2^ℓ`. -/
theorem NWParams.Valid.bounds {P : NWParams} (hP : P.Valid) :
    1 ≤ P.fieldDeg ∧ 1 ≤ P.advInv ∧
    16 * P.advInv ^ 4 * (P.numCoeffs + 1) ≤ 2 ^ P.fieldDeg ∧
    P.advInv ≤ 2 ^ P.fieldDeg ∧ 2 * P.fieldDeg ≤ P.blockLen ∧
    P.blockLen - P.fieldDeg ≤ P.fieldDeg + 1 ∧
    P.m ≤ 2 ^ P.fieldDeg ∧ P.epsInv ≤ 2 ^ P.fieldDeg ∧
    2 ^ P.fieldDeg ≤ 2 ^ P.blockLen ∧ P.blockLen < 2 ^ P.blockLen ∧
    P.msgLen ≤ P.numCoeffs * P.fieldDeg ∧
    P.bitsPot ≤ P.m * 2 ^ P.blockLen := by
  rcases hP with ⟨hm, hb, he, hV⟩
  let s := P.blockLen / 2
  let k := (P.msgLen + s - 1) / s
  have hs : P.fieldDeg = s := by simp [NWParams.fieldDeg, s]
  have hk : P.numCoeffs = k := by simp [NWParams.numCoeffs, hs, k]
  have hvalid : 16 * P.m ^ 4 * P.epsInv ^ 4 * (k + 1) ≤ 2 ^ s := by
    simpa [s, k] using hV
  have hsOne : 1 ≤ s := by
    dsimp [s]
    omega
  have hEOne : 1 ≤ P.advInv := by
    change 1 ≤ P.m * P.epsInv
    have hpos := Nat.mul_pos hm he
    omega
  have hEpow : P.advInv ≤ P.advInv ^ 4 := Nat.le_self_pow (by norm_num) _
  have hscale : P.advInv ^ 4 ≤ 16 * P.advInv ^ 4 * (k + 1) := by
    calc
      P.advInv ^ 4 ≤ P.advInv ^ 4 * 16 := Nat.le_mul_of_pos_right _ (by norm_num)
      _ ≤ P.advInv ^ 4 * 16 * (k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega : 0 < k + 1)
      _ = 16 * P.advInv ^ 4 * (k + 1) := by ring
  have hvalidAdv : 16 * P.advInv ^ 4 * (k + 1) ≤ 2 ^ s := by
    simpa [NWParams.advInv, Nat.mul_pow, Nat.mul_assoc] using hvalid
  have hEbound : P.advInv ≤ 2 ^ s := by
    exact hEpow.trans (hscale.trans hvalidAdv)
  have hmE : P.m ≤ P.advInv := by
    change P.m ≤ P.m * P.epsInv
    exact Nat.le_mul_of_pos_right _ he
  have heE : P.epsInv ≤ P.advInv := by
    rw [NWParams.advInv, Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ hm
  have hdegLe : P.fieldDeg ≤ P.blockLen := by
    rw [hs]
    exact Nat.div_le_self _ _
  have hdiv : s * 2 + P.blockLen % 2 = P.blockLen := by
    simpa [s, Nat.mul_comm] using Nat.div_add_mod P.blockLen 2
  have hmod : P.blockLen % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmsg : P.msgLen ≤ P.numCoeffs * P.fieldDeg := by
    rw [hk, hs]
    have hdivmsg : k * s + (P.msgLen + s - 1) % s = P.msgLen + s - 1 := by
      simpa [k, Nat.mul_comm] using Nat.div_add_mod (P.msgLen + s - 1) s
    have hmodmsg : (P.msgLen + s - 1) % s < s := Nat.mod_lt _ (by omega)
    omega
  have hratio : P.q + 2 ≤ 2 * (P.q + 1) := by omega
  have hpow : (P.q + 2) ^ P.blockLen ≤ (2 * (P.q + 1)) ^ P.blockLen :=
    Nat.pow_le_pow_left hratio P.blockLen
  have hbits : P.bitsPot ≤ P.m * 2 ^ P.blockLen := by
    dsimp [NWParams.bitsPot]
    apply Nat.div_le_of_le_mul
    calc
      P.m * (P.q + 2) ^ P.blockLen ≤ P.m * (2 * (P.q + 1)) ^ P.blockLen :=
        Nat.mul_le_mul_left _ hpow
      _ = (P.q + 1) ^ P.blockLen * (P.m * 2 ^ P.blockLen) := by
        rw [Nat.mul_pow]
        ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmsg, hbits⟩
  · rw [hs]
    exact hsOne
  · exact hEOne
  · exact hvalidAdv
  · exact hEbound
  · rw [hs]
    omega
  · rw [hs]
    omega
  · exact hmE.trans hEbound
  · exact heE.trans hEbound
  · exact Nat.pow_le_pow_right (by norm_num) hdegLe
  · exact Nat.lt_two_pow_self

/-! ### Greedy columns -/

/-- The number of rows `r < |l|` in which the column lists `l` and `c` agree. -/
def agreeCount (l c : List ℕ) : ℕ :=
  ((List.range l.length).filter fun r => decide (l.getD r 0 = c.getD r 0)).length

/-- The weight of column `c` for the next row `|l|` of a partial block `l`:
`Σ_{cj ∈ prev, cj[|l|] = c} 2 ^ agreeCount l cj`. -/
def rowWeight (prev : List (List ℕ)) (l : List ℕ) (c : ℕ) : ℕ :=
  ((prev.filter fun cj => decide (cj.getD l.length 0 = c)).map fun cj => 2 ^ agreeCount l cj).sum

/-- The least column `c ≤ q` of minimal weight for the next row. -/
def bestCol (q : ℕ) (prev : List (List ℕ)) (l : List ℕ) : ℕ :=
  (List.range (q + 1)).foldl
    (fun best c => if rowWeight prev l c < rowWeight prev l best then c else best) 0

/-- Extend a partial block by its best column for the next row. -/
def greedyStep (q : ℕ) (prev : List (List ℕ)) (l : List ℕ) : List ℕ := l ++ [bestCol q prev l]

/-- The block of `ℓ` rows chosen greedily against the earlier blocks `prev`. -/
def greedyBlock (ℓ q : ℕ) (prev : List (List ℕ)) : List ℕ :=
  (List.range ℓ).foldl (fun l _ => greedyStep q prev l) []

/-- The `m` greedy blocks, each chosen against the previous ones. -/
def greedyCols (ℓ q m : ℕ) : List (List ℕ) :=
  (List.range m).foldl (fun prev _ => prev ++ [greedyBlock ℓ q prev]) []

/-- The greedy block is the `ℓ`-th iterate of the greedy step on the empty block. -/
theorem greedyBlock_eq_iterate (ℓ q : ℕ) (prev : List (List ℕ)) :
    greedyBlock ℓ q prev = (greedyStep q prev)^[ℓ] [] := by
  induction ℓ with
  | zero =>
      simp [greedyBlock]
  | succ ℓ ih =>
      calc
        greedyBlock (ℓ + 1) q prev = greedyStep q prev (greedyBlock ℓ q prev) := by
          simp [greedyBlock, List.range_succ, List.foldl_append]
        _ = (greedyStep q prev)^[ℓ + 1] [] := by
          rw [Function.iterate_succ_apply', ← ih]

/-- A greedy block has `ℓ` entries. -/
theorem length_greedyBlock (ℓ q : ℕ) (prev : List (List ℕ)) :
    (greedyBlock ℓ q prev).length = ℓ := by
  induction ℓ with
  | zero => simp [greedyBlock]
  | succ ℓ ih =>
      have h : greedyBlock (ℓ + 1) q prev =
          greedyStep q prev (greedyBlock ℓ q prev) := by
        simp [greedyBlock, List.range_succ, List.foldl_append]
      rw [h]
      simp [greedyStep, ih]

/-- The best column is at most `q`. -/
theorem bestCol_le (q : ℕ) (prev : List (List ℕ)) (l : List ℕ) : bestCol q prev l ≤ q := by
  unfold bestCol
  have hfold : ∀ (cs : List ℕ) (b : ℕ),
      (∀ c ∈ cs, c ≤ q) → b ≤ q →
        cs.foldl
          (fun best c => if rowWeight prev l c < rowWeight prev l best then c else best) b ≤ q := by
    intro cs
    induction cs with
    | nil =>
        intro b _ hb
        simpa using hb
    | cons c cs ih =>
        intro b hmem hb
        simp only [List.foldl_cons]
        apply ih
        · intro d hd
          exact hmem d (by simp [hd])
        · by_cases hlt : rowWeight prev l c < rowWeight prev l b
          · simp [hlt, hmem c (by simp)]
          · simp [hlt, hb]
  apply hfold
  · intro c hc
    exact Nat.le_of_lt_succ (List.mem_range.mp hc)
  · exact Nat.zero_le _

private theorem rowWeight_bestCol_le_foldl_min (prev : List (List ℕ)) (l : List ℕ)
    (cs : List ℕ) (b : ℕ) :
    rowWeight prev l (cs.foldl
      (fun best c => if rowWeight prev l c < rowWeight prev l best then c else best) b) ≤
        rowWeight prev l b ∧
      ∀ c ∈ cs, rowWeight prev l (cs.foldl
        (fun best c => if rowWeight prev l c < rowWeight prev l best then c else best) b) ≤
          rowWeight prev l c := by
  induction cs generalizing b with
  | nil =>
      simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases h : rowWeight prev l x < rowWeight prev l b
      · simp only [ite_eq_left h]
        have htail := ih x
        constructor
        · exact htail.1.trans (Nat.le_of_lt h)
        · intro c hc
          rcases List.mem_cons.mp hc with hc | hc
          · simpa [hc] using htail.1
          · exact htail.2 c hc
      · simp only [ite_eq_right h]
        have htail := ih b
        constructor
        · exact htail.1
        · intro c hc
          rcases List.mem_cons.mp hc with hc | hc
          · subst c
            exact htail.1.trans (Nat.le_of_not_gt h)
          · exact htail.2 c hc

/-- The best column has the least weight among the columns `c ≤ q`. -/
theorem rowWeight_bestCol_le (q : ℕ) (prev : List (List ℕ)) (l : List ℕ) {c : ℕ} (hc : c ≤ q) :
    rowWeight prev l (bestCol q prev l) ≤ rowWeight prev l c := by
  unfold bestCol
  have hmin := rowWeight_bestCol_le_foldl_min prev l (List.range (q + 1)) 0
  apply hmin.2 c
  exact List.mem_range.mpr (by omega)

/-- Every entry of a greedy block (with default `0`) is at most `q`. -/
theorem getD_greedyBlock_le (ℓ q : ℕ) (prev : List (List ℕ)) (r : ℕ) :
    (greedyBlock ℓ q prev).getD r 0 ≤ q := by
  unfold greedyBlock
  have hfold : ∀ (cs : List ℕ) (l : List ℕ),
      (∀ r, l.getD r 0 ≤ q) →
        ∀ r, (cs.foldl (fun l _ => greedyStep q prev l) l).getD r 0 ≤ q := by
    intro cs
    induction cs with
    | nil =>
        intro l hl r
        simpa using hl r
    | cons c cs ih =>
        intro l hl r
        simp only [List.foldl_cons]
        apply ih
        intro r'
        unfold greedyStep
        by_cases hlt : r' < l.length
        · rw [List.getD_append _ _ _ _ hlt]
          exact hl r'
        · have hge : l.length ≤ r' := Nat.le_of_not_gt hlt
          rw [List.getD_append_right _ _ _ _ hge]
          by_cases heq : r' = l.length
          · subst r'
            simpa [Nat.sub_self] using (bestCol_le q prev l)
          · have hdelta : 1 ≤ r' - l.length := by omega
            have hdefault : ([bestCol q prev l] : List ℕ).length ≤ r' - l.length := by
              simp
              omega
            rw [List.getD_eq_default _ _ hdefault]
            exact Nat.zero_le _
  apply hfold
  · intro r
    simp

/-- The greedy columns grow by one greedy block at a time. -/
theorem greedyCols_succ (ℓ q m : ℕ) :
    greedyCols ℓ q (m + 1) = greedyCols ℓ q m ++ [greedyBlock ℓ q (greedyCols ℓ q m)] := by
  simp only [greedyCols, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- There are `m` greedy blocks. -/
theorem length_greedyCols (ℓ q m : ℕ) : (greedyCols ℓ q m).length = m := by
  have hsucc (n : ℕ) :
      greedyCols ℓ q (n + 1) =
        greedyCols ℓ q n ++ [greedyBlock ℓ q (greedyCols ℓ q n)] := by
    simp [greedyCols, List.range_succ, List.foldl_append]
  induction m with
  | zero => simp [greedyCols]
  | succ m ih =>
      rw [hsucc m, List.length_append, List.length_singleton, ih]

/-- The first `i ≤ m` greedy blocks do not depend on `m`. -/
theorem take_greedyCols {ℓ q m i : ℕ} (hi : i ≤ m) :
    (greedyCols ℓ q m).take i = greedyCols ℓ q i := by
  induction m with
  | zero =>
      have hi0 : i = 0 := by omega
      subst i
      simp [greedyCols]
  | succ m ih =>
      by_cases him : i ≤ m
      · rw [greedyCols_succ,
          List.take_append_of_le_length (by simpa [length_greedyCols] using him)]
        exact ih him
      · have hieq : i = m + 1 := by omega
        subst i
        simp only [List.take_eq_self_iff, length_greedyCols]
        omega

/-- Block `i < m` is the greedy block against the first `i` blocks. -/
theorem getD_greedyCols {ℓ q m i : ℕ} (hi : i < m) :
    (greedyCols ℓ q m).getD i [] = greedyBlock ℓ q (greedyCols ℓ q i) := by
  have hsucc (n : ℕ) :
      greedyCols ℓ q (n + 1) =
        greedyCols ℓ q n ++ [greedyBlock ℓ q (greedyCols ℓ q n)] := by
    simp [greedyCols, List.range_succ, List.foldl_append]
  have hlen : ∀ n, (greedyCols ℓ q n).length = n := by
    intro n
    induction n with
    | zero => simp [greedyCols]
    | succ n ih =>
        rw [hsucc n, List.length_append, List.length_singleton, ih]
  induction m with
  | zero => omega
  | succ m ih =>
      rw [hsucc m]
      by_cases him : i < m
      · have hleft : i < (greedyCols ℓ q m).length := by
          rw [hlen]
          exact him
        rw [List.getD_append _ _ _ _ hleft]
        exact ih him
      · have hieq : i = m := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by rw [hlen m])]
        rw [hlen m]
        simp

/-- Every greedy block has `ℓ` entries, all at most `q`. -/
theorem mem_greedyCols {ℓ q m : ℕ} {c : List ℕ} (hc : c ∈ greedyCols ℓ q m) :
    c.length = ℓ ∧ ∀ r, c.getD r 0 ≤ q := by
  induction m with
  | zero =>
      simp [greedyCols] at hc
  | succ m ih =>
      rw [greedyCols_succ] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih hc
      · simp only [List.mem_singleton] at hc
        subst c
        exact ⟨length_greedyBlock ℓ q _, fun r => getD_greedyBlock_le ℓ q _ r⟩

private theorem potential_agreeCount_append_eq (l c : List ℕ) (b : ℕ) :
    agreeCount (l ++ [b]) c =
      agreeCount l c + if c.getD l.length 0 = b then 1 else 0 := by
  classical
  unfold agreeCount
  rw [List.length_append, List.length_singleton]
  rw [List.range_succ, List.filter_append, List.length_append]
  have hprefix :
      List.filter (fun r => decide ((l ++ [b]).getD r 0 = c.getD r 0)) (List.range l.length) =
        List.filter (fun r => decide (l.getD r 0 = c.getD r 0)) (List.range l.length) := by
    apply List.filter_congr
    intro r hr
    rw [List.getD_append _ _ _ _ (List.mem_range.mp hr)]
  rw [hprefix]
  have hnew : (l ++ [b]).getD l.length 0 = b := by
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp
  have htail :
      (List.filter (fun r => decide ((l ++ [b]).getD r 0 = c.getD r 0)) [l.length]).length =
        (if c.getD l.length 0 = b then 1 else 0) := by
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
    rw [hnew]
    by_cases h : b = c[l.length]?.getD 0
    · simp [h]
    · have h' : c[l.length]?.getD 0 ≠ b := fun heq => h heq.symm
      simp [h, h']
  rw [htail]

private theorem potential_sum_update_eq (prev : List (List ℕ)) (l : List ℕ)
    (b : ℕ) :
    (prev.map fun c => 2 ^ agreeCount (l ++ [b]) c).sum =
      (prev.map fun c => 2 ^ agreeCount l c).sum + rowWeight prev l b := by
  classical
  have hmap : prev.map (fun c => 2 ^ agreeCount (l ++ [b]) c) =
      prev.map (fun c => 2 ^ agreeCount l c +
        if c.getD l.length 0 = b then 2 ^ agreeCount l c else 0) := by
    apply List.map_congr_left
    intro c hc
    rw [potential_agreeCount_append_eq]
    by_cases h : c.getD l.length 0 = b
    · have h' : c[l.length]?.getD 0 = b := by simpa using h
      simp [h', pow_add]
      ring
    · have h' : ¬c[l.length]?.getD 0 = b := by simpa using h
      simp [h']
  rw [hmap, List.sum_map_add]
  congr 1
  unfold rowWeight
  rw [List.sum_map_ite]
  simp

private theorem potential_rowWeight_sum_eq (q : ℕ) (prev : List (List ℕ))
    (l : List ℕ) (hbound : ∀ c ∈ prev, c.getD l.length 0 ≤ q) :
    ((List.range (q + 1)).map fun b => rowWeight prev l b).sum =
      (prev.map fun c => 2 ^ agreeCount l c).sum := by
  classical
  induction prev with
  | nil => simp [rowWeight]
  | cons c cs ih =>
      have hc : c.getD l.length 0 ≤ q := hbound c (by simp)
      have hcs : ∀ c' ∈ cs, c'.getD l.length 0 ≤ q := by
        intro c' hc'
        exact hbound c' (by simp [hc'])
      have ih := ih hcs
      have hrow (b : ℕ) : rowWeight (c :: cs) l b =
          (if c.getD l.length 0 = b then 2 ^ agreeCount l c else 0) + rowWeight cs l b := by
        change ((List.filter (fun cj => decide (cj.getD l.length 0 = b)) (c :: cs)).map
            (fun cj => 2 ^ agreeCount l cj)).sum = _
        by_cases h : c.getD l.length 0 = b
        · have h' : c[l.length]?.getD 0 = b := by simpa using h
          simp [rowWeight, h']
        · have h' : ¬c[l.length]?.getD 0 = b := by simpa using h
          simp [rowWeight, h']
      have hterm :
          ((List.range (q + 1)).map fun b =>
            if c.getD l.length 0 = b then 2 ^ agreeCount l c else 0).sum =
              2 ^ agreeCount l c := by
        rw [List.sum_map_range_eq_sum_range]
        rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))]
      have hmap : (List.range (q + 1)).map (fun b => rowWeight (c :: cs) l b) =
          (List.range (q + 1)).map (fun b =>
            (if c.getD l.length 0 = b then 2 ^ agreeCount l c else 0) +
              rowWeight cs l b) := by
        apply List.map_congr_left
        intro b hb
        exact hrow b
      rw [hmap, List.sum_map_add, hterm, ih]
      simp

private theorem potential_bestCol_bound (ℓ q : ℕ)
    (prev : List (List ℕ)) (l : List ℕ)
    (hl : l.length < ℓ)
    (hprev : ∀ c ∈ prev, ℓ ≤ c.length ∧ ∀ r < ℓ, c.getD r 0 ≤ q) :
    (q + 1) * rowWeight prev l (bestCol q prev l) ≤
      (prev.map fun c => 2 ^ agreeCount l c).sum := by
  have hbound : ∀ c ∈ prev, c.getD l.length 0 ≤ q := by
    intro c hc
    have hclen := (hprev c hc).1
    have hrow := (hprev c hc).2 l.length (by omega)
    simpa using hrow
  have havg := potential_rowWeight_sum_eq q prev l hbound
  have hmin : ∀ b ∈ List.range (q + 1),
      rowWeight prev l (bestCol q prev l) ≤ rowWeight prev l b := by
    intro b hb
    apply rowWeight_bestCol_le
    exact Nat.le_of_lt_succ (List.mem_range.mp hb)
  have hsum := List.sum_le_sum hmin
  have hconst : ∀ n : ℕ, ∀ w : ℕ, ((List.range n).map fun _ => w).sum = n * w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
        intro w
        rw [List.range_succ, List.map_append, List.sum_append]
        simp [Nat.succ_mul]
  calc
    (q + 1) * rowWeight prev l (bestCol q prev l) =
        ((List.range (q + 1)).map fun _ => rowWeight prev l (bestCol q prev l)).sum :=
      (hconst (q + 1) _).symm
    _ ≤ ((List.range (q + 1)).map fun b => rowWeight prev l b).sum := hsum
    _ = (prev.map fun c => 2 ^ agreeCount l c).sum := havg

/-- The potential inequality: if the earlier blocks have at least `ℓ` rows with entries `≤ q`,
the new greedy block satisfies
`(q + 1)^ℓ · Σ_{c ∈ prev} 2 ^ agreeCount new c ≤ (q + 2)^ℓ · |prev|`. -/
theorem potential_greedyBlock (ℓ q : ℕ) (prev : List (List ℕ))
    (hprev : ∀ c ∈ prev, ℓ ≤ c.length ∧ ∀ r < ℓ, c.getD r 0 ≤ q) :
    (q + 1) ^ ℓ * (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum ≤
      (q + 2) ^ ℓ * prev.length := by
  induction ℓ with
  | zero => simp [greedyBlock, agreeCount]
  | succ ℓ ih =>
      have hprev' : ∀ c ∈ prev, ℓ ≤ c.length ∧ ∀ r < ℓ, c.getD r 0 ≤ q := by
        intro c hc
        refine ⟨Nat.le_trans (Nat.le_succ ℓ) (hprev c hc).1, ?_⟩
        intro r hr
        exact (hprev c hc).2 r (by omega)
      have ih := ih hprev'
      have hblock : greedyBlock (ℓ + 1) q prev =
          greedyStep q prev (greedyBlock ℓ q prev) := by
        simp [greedyBlock, List.range_succ, List.foldl_append]
      have hlen : (greedyBlock ℓ q prev).length < ℓ + 1 := by
        rw [length_greedyBlock]
        omega
      have hstep := potential_bestCol_bound (ℓ + 1) q prev
        (greedyBlock ℓ q prev) hlen hprev
      have hupdate := potential_sum_update_eq prev
        (greedyBlock ℓ q prev) (bestCol q prev (greedyBlock ℓ q prev))
      have hpotential :
          (q + 1) * (prev.map fun c => 2 ^ agreeCount (greedyBlock (ℓ + 1) q prev) c).sum ≤
            (q + 2) * (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum := by
        rw [hblock, greedyStep, hupdate]
        calc
          (q + 1) * ((prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum +
                  rowWeight prev (greedyBlock ℓ q prev)
                    (bestCol q prev (greedyBlock ℓ q prev))) =
                (q + 1) * (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum +
                (q + 1) * rowWeight prev (greedyBlock ℓ q prev)
                    (bestCol q prev (greedyBlock ℓ q prev)) := by rw [Nat.mul_add]
          _ ≤ (q + 1) * (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum +
                (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum :=
              Nat.add_le_add_left hstep _
          _ = (q + 2) * (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum := by ring
      calc
        (q + 1) ^ (ℓ + 1) *
            (prev.map fun c => 2 ^ agreeCount (greedyBlock (ℓ + 1) q prev) c).sum
            = (q + 1) ^ ℓ * ((q + 1) *
                (prev.map fun c => 2 ^ agreeCount (greedyBlock (ℓ + 1) q prev) c).sum) := by
              rw [pow_succ]
              ring
        _ ≤ (q + 1) ^ ℓ * ((q + 2) *
              (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum) :=
            Nat.mul_le_mul_left _ hpotential
        _ = (q + 2) * ((q + 1) ^ ℓ *
              (prev.map fun c => 2 ^ agreeCount (greedyBlock ℓ q prev) c).sum) := by ring
        _ ≤ (q + 2) * ((q + 2) ^ ℓ * prev.length) := Nat.mul_le_mul_left _ ih
        _ = (q + 2) ^ (ℓ + 1) * prev.length := by rw [pow_succ]; ring

/-! ### The row design -/

/-- The greedy column lists of the parameters. -/
def NWParams.cols (P : NWParams) : List (List ℕ) := greedyCols P.blockLen P.q P.m

/-- The column of block `i` in row `r` (capped at `q`). -/
def NWParams.col (P : NWParams) (i : Fin P.m) (r : Fin P.blockLen) : Fin (P.q + 1) :=
  ⟨min ((P.cols.getD i []).getD r 0) P.q, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- The seed position `r (q + 1) + c` of row `r`, column `c`. -/
def NWParams.cell (P : NWParams) (r : Fin P.blockLen) (c : Fin (P.q + 1)) : Fin P.seedLen :=
  ⟨r * (P.q + 1) + c, by
    have hr := r.isLt; have hc := c.isLt
    unfold NWParams.seedLen; nlinarith⟩

/-- Cells of a lower row come first. -/
theorem NWParams.cell_lt_cell (P : NWParams) {r r' : Fin P.blockLen} (h : r < r')
    (c c' : Fin (P.q + 1)) : P.cell r c < P.cell r' c' := by
  change r.val * (P.q + 1) + c.val < r'.val * (P.q + 1) + c'.val
  have hr : r.val + 1 ≤ r'.val := Nat.succ_le_of_lt h
  have hc : c.val < P.q + 1 := c.isLt
  calc
    r.val * (P.q + 1) + c.val < r.val * (P.q + 1) + (P.q + 1) :=
      Nat.add_lt_add_left hc _
    _ = (r.val + 1) * (P.q + 1) := by rw [Nat.add_mul, one_mul]
    _ ≤ r'.val * (P.q + 1) := Nat.mul_le_mul_right _ hr
    _ ≤ r'.val * (P.q + 1) + c'.val := Nat.le_add_right _ _

/-- A cell determines its row and column. -/
theorem NWParams.cell_injective (P : NWParams) {r r' : Fin P.blockLen} {c c' : Fin (P.q + 1)}
    (h : P.cell r c = P.cell r' c') : r = r' ∧ c = c' := by
  have hr : r = r' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (NWParams.cell_lt_cell P hlt c c')) h
    · exact (ne_of_lt (NWParams.cell_lt_cell P hgt c' c)) h.symm
  subst r'
  constructor
  · rfl
  · apply Fin.ext
    have hv : r.val * (P.q + 1) + (c : ℕ) = r.val * (P.q + 1) + (c' : ℕ) := by
      simpa [NWParams.cell] using congrArg Fin.val h
    exact Nat.add_left_cancel hv

/-- The weak design whose block `i` is `{cell r (col i r) | r < blockLen}`. The validity
hypothesis is not used by the construction. -/
def weakDesign (P : NWParams) (_hP : P.Valid) :
    Cslib.Crypto.PRG.NisanWigderson.Design P.seedLen P.blockLen P.blockLen P.m where
  block i := Finset.univ.image fun r => P.cell r (P.col i r)
  card_block i := by
    rw [Finset.card_image_of_injective _ fun r r' h => (P.cell_injective h).1,
      Finset.card_univ, Fintype.card_fin]
  card_inter_le {i j} _ := by
    refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
    rw [Finset.card_image_of_injective _ fun r r' h => (P.cell_injective h).1,
      Finset.card_univ, Fintype.card_fin]

/-- The positions of block `i` in increasing order are `r ↦ cell r (col i r)`. -/
theorem orderEmbOfFin_weakDesign (P : NWParams) (hP : P.Valid) (i : Fin P.m) :
    ⇑(((weakDesign P hP).block i).orderEmbOfFin ((weakDesign P hP).card_block i)) =
      fun r => P.cell r (P.col i r) :=
  (Finset.orderEmbOfFin_unique ((weakDesign P hP).card_block i)
    (fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r))
    (fun _ _ h => P.cell_lt_cell h _ _)).symm

/-- The restriction of a seed to block `i` reads the cell `cell r (col i r)` in row `r`. -/
theorem weakDesign_restrict (P : NWParams) (hP : P.Valid) (i : Fin P.m) {α : Type*}
    (z : Fin P.seedLen → α) (r : Fin P.blockLen) :
    (weakDesign P hP).restrict i z r = z (P.cell r (P.col i r)) := by
  rw [Cslib.Crypto.PRG.NisanWigderson.Design.restrict_apply]
  exact congrArg z (congrFun (orderEmbOfFin_weakDesign P hP i) r)

/-- The overlap of blocks `i` and `j` is the set of rows where their columns agree. -/
theorem weakDesign_overlap (P : NWParams) (hP : P.Valid) (i j : Fin P.m) :
    (weakDesign P hP).overlap i j = Finset.univ.filter fun r => P.col i r = P.col j r := by
  ext r
  simp only [Cslib.Crypto.PRG.NisanWigderson.Design.overlap,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [orderEmbOfFin_weakDesign P hP i]
  change P.cell r (P.col i r) ∈
    Finset.univ.image (fun r : Fin P.blockLen => P.cell r (P.col j r)) ↔
      P.col i r = P.col j r
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r', h⟩
    have hc := (P.cell_injective h).2
    have hr := (P.cell_injective h).1
    subst r'
    exact hc.symm
  · intro h
    exact ⟨r, congrArg (P.cell r) h.symm⟩

/-- The column of block `i` in row `r` is the entry of the greedy column list (no capping). -/
theorem col_val (P : NWParams) (i : Fin P.m) (r : Fin P.blockLen) :
    (P.col i r : ℕ) = (P.cols.getD i []).getD r 0 := by
  change min (((greedyCols P.blockLen P.q P.m).getD i.val []).getD r.val 0) P.q =
    ((greedyCols P.blockLen P.q P.m).getD i.val []).getD r.val 0
  rw [getD_greedyCols i.isLt]
  apply Nat.min_eq_left
  exact getD_greedyBlock_le P.blockLen P.q _ r.val

/-- The size of the overlap of blocks `i` and `j` is the agreement count of their column lists. -/
theorem card_overlap_weakDesign (P : NWParams) (hP : P.Valid) (i j : Fin P.m) :
    ((weakDesign P hP).overlap i j).card = agreeCount (P.cols.getD i []) (P.cols.getD j []) := by
  have hcols_len : P.cols.length = P.m := by
    simp [NWParams.cols, length_greedyCols]
  have hmem_i : P.cols.getD i.val [] ∈ P.cols :=
    List.getD_mem [] (by rw [hcols_len]; exact i.isLt)
  have hlen_i : (P.cols.getD i.val []).length = P.blockLen :=
    (mem_greedyCols hmem_i).1
  have hcnt : agreeCount (P.cols.getD i.val []) (P.cols.getD j.val []) =
      ∑ r ∈ Finset.range P.blockLen,
        if (P.cols.getD i.val []).getD r 0 = (P.cols.getD j.val []).getD r 0 then 1 else 0 := by
    unfold agreeCount
    rw [hlen_i]
    rw [List.length_filter_eq_sum]
    rw [List.sum_map_range_eq_sum_range]
    simp
  have hfilter : Finset.univ.filter (fun r : Fin P.blockLen => P.col i r = P.col j r) =
      Finset.univ.filter (fun r : Fin P.blockLen =>
        (P.cols.getD i.val []).getD r.val 0 = (P.cols.getD j.val []).getD r.val 0) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    rw [col_val, col_val]
  have hcard : (Finset.univ.filter (fun r : Fin P.blockLen =>
        (P.cols.getD i.val []).getD r.val 0 = (P.cols.getD j.val []).getD r.val 0)).card =
      ∑ r ∈ Finset.range P.blockLen,
        if (P.cols.getD i.val []).getD r 0 = (P.cols.getD j.val []).getD r 0 then 1 else 0 := by
    rw [Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range
      (fun r : ℕ =>
        if (P.cols.getD i.val []).getD r 0 = (P.cols.getD j.val []).getD r 0 then 1 else 0)
      P.blockLen
  rw [weakDesign_overlap, hfilter, hcard]
  exact hcnt.symm

/-- Every reconstruction of the greedy weak design has at most
`⌊m (q + 2)^ℓ / (q + 1)^ℓ⌋` bits. -/
theorem reconstructionBits_weakDesign_le (P : NWParams) (hP : P.Valid)
    (i : Fin P.m) :
    Cslib.Crypto.PRG.NisanWigderson.reconstructionBits (weakDesign P hP) i ≤ P.bitsPot := by
  let prev := greedyCols P.blockLen P.q (i : ℕ)
  let block := greedyBlock P.blockLen P.q prev
  let tableWeight (c : List ℕ) := 2 ^ agreeCount block c
  have hprevLen : prev.length = (i : ℕ) := by
    simp [prev, length_greedyCols]
  have hblock : P.cols.getD (i : ℕ) [] = block := by
    simpa [NWParams.cols, prev, block] using
      (getD_greedyCols (ℓ := P.blockLen) (q := P.q) (m := P.m) i.isLt)
  have htable :
      (∑ j : Fin i,
        2 ^ ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card) =
        (prev.map tableWeight).sum := by
    calc
      _ = ∑ j : Fin i, tableWeight (prev.getD (j : ℕ) []) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [card_overlap_weakDesign]
        have hprevj : prev.getD (j : ℕ) [] = P.cols.getD (j : ℕ) [] := by
          have hleft := getD_greedyCols (ℓ := P.blockLen) (q := P.q)
            (m := (i : ℕ)) (i := (j : ℕ)) j.isLt
          have hright := getD_greedyCols (ℓ := P.blockLen) (q := P.q)
            (m := P.m) (i := (j : ℕ)) (by omega)
          simpa [prev, NWParams.cols] using hleft.trans hright.symm
        rw [hblock, hprevj]
        rfl
      _ = ∑ j ∈ Finset.range (i : ℕ), tableWeight (prev.getD j []) := by
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ => tableWeight (prev.getD j [])) _
      _ = ∑ j ∈ Finset.range prev.length, tableWeight (prev.getD j []) := by
        rw [← hprevLen]
      _ = (prev.map tableWeight).sum :=
        List.sum_range_getD_eq_sum_map prev [] tableWeight
  have hprev : ∀ c ∈ prev,
      P.blockLen ≤ c.length ∧ ∀ r < P.blockLen, c.getD r 0 ≤ P.q := by
    intro c hc
    rcases mem_greedyCols hc with ⟨hlen, hle⟩
    exact ⟨by omega, fun r hr => hle r⟩
  have hpotential := potential_greedyBlock P.blockLen P.q prev hprev
  have htableBound :
      (P.q + 1) ^ P.blockLen * (∑ j : Fin i,
        2 ^ ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card) ≤
        (P.q + 2) ^ P.blockLen * (i : ℕ) := by
    calc
      _ = (P.q + 1) ^ P.blockLen * (prev.map tableWeight).sum := by rw [htable]
      _ ≤ (P.q + 2) ^ P.blockLen * prev.length := hpotential
      _ = (P.q + 2) ^ P.blockLen * (i : ℕ) := by rw [hprevLen]
  have hfactor : (P.q + 1) ^ P.blockLen ≤ (P.q + 2) ^ P.blockLen := by
    exact Nat.pow_le_pow_left (by omega) P.blockLen
  have htotal : (P.q + 1) ^ P.blockLen *
      ((∑ j : Fin i,
        2 ^ ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card) +
        (P.m - (i : ℕ))) ≤ (P.q + 2) ^ P.blockLen * P.m := by
    calc
      _ = (P.q + 1) ^ P.blockLen *
          (∑ j : Fin i, 2 ^ ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card) +
          (P.q + 1) ^ P.blockLen * (P.m - (i : ℕ)) := by rw [Nat.mul_add]
      _ ≤ (P.q + 2) ^ P.blockLen * (i : ℕ) +
          (P.q + 2) ^ P.blockLen * (P.m - (i : ℕ)) := by
        exact Nat.add_le_add htableBound (Nat.mul_le_mul_right _ hfactor)
      _ = (P.q + 2) ^ P.blockLen * P.m := by
        rw [← Nat.mul_add, Nat.add_sub_of_le i.isLt.le]
  change (∑ j : Fin i,
      2 ^ ((weakDesign P hP).overlap i (Fin.castLE i.isLt.le j)).card +
      (P.m - (i : ℕ))) ≤
    P.m * (P.q + 2) ^ P.blockLen / (P.q + 1) ^ P.blockLen
  apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < P.q + 1) P.blockLen)).2
  simpa only [Nat.mul_comm] using htotal

/-- The agreement count of two unary-encoded column lists is computable in polynomial time. -/
private theorem computableInPolyTime_agreeCount :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × List ℕ => agreeCount p.1 p.2)
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
      Turing.MultiTapeTM.encUnary := by
  unfold agreeCount
  fun_prop

/-- A row weight is computable in polynomial time from an agreement-count routine. -/
private theorem computableInPolyTime_rowWeight_of_agreeCount
    (hAgree : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List ℕ × List ℕ => agreeCount p.1 p.2)
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
      Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => rowWeight p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
        Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encNat := by
  let encCol := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let encRows := Turing.MultiTapeTM.encList encCol
  let encInput := Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encRows encCol)
    Turing.MultiTapeTM.encUnary
  have hPrev : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.1) encInput encRows :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst encRows encCol).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst (Turing.MultiTapeTM.encProd encRows encCol)
        Turing.MultiTapeTM.encUnary)
  have hLine : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => p.1.2) encInput encCol :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd encRows encCol).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst (Turing.MultiTapeTM.encProd encRows encCol)
        Turing.MultiTapeTM.encUnary)
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => p.2) encInput Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hTest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ =>
        decide (p.2.getD p.1.1.2.length 0 = p.1.2))
      (Turing.MultiTapeTM.encProd encInput encCol) Turing.MultiTapeTM.encBool := by
    have hOrig : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => p.1)
        (Turing.MultiTapeTM.encProd encInput encCol) encInput :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hList : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => p.2)
        (Turing.MultiTapeTM.encProd encInput encCol) encCol :=
      Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
    have hIndex : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => p.1.1.2.length)
        (Turing.MultiTapeTM.encProd encInput encCol) Turing.MultiTapeTM.encUnary := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.length Turing.MultiTapeTM.encUnary).comp
        (hLine.comp hOrig)
    have hLeft := Turing.MultiTapeTM.ComputableInPolyTime.listGetDWithInput hList hIndex 0
    have hRight : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => p.1.2)
        (Turing.MultiTapeTM.encProd encInput encCol) Turing.MultiTapeTM.encUnary := by
      exact hValue.comp hOrig
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hLeft hRight
  have hFiltered : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        p.1.1.filter (fun cj => decide (cj.getD p.1.2.length 0 = p.2)))
      encInput encRows :=
    Turing.MultiTapeTM.ComputableInPolyTime.filterWithInput hPrev hTest
  have hAgreement : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ => agreeCount p.1.1.2 p.2)
      (Turing.MultiTapeTM.encProd encInput encCol) Turing.MultiTapeTM.encUnary :=
    hAgree.comp ((hLine.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encInput encCol)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encInput encCol))
  have hTerms : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ =>
        (p.1.1.filter (fun cj => decide (cj.getD p.1.2.length 0 = p.2))).map
          (fun cj => 2 ^ agreeCount p.1.2 cj))
      encInput (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hFiltered
      ((Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow).comp hAgreement)
  have hSum := (Turing.MultiTapeTM.ComputableInPolyTime.binary_sum).comp hTerms
  exact hSum.of_enc_eq (fun _ => rfl)

/-- The least-weight column is computable in polynomial time given a polynomial-time row-weight
routine. -/
private theorem computableInPolyTime_bestCol_of_rowWeight
    (hWeight : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List (List ℕ) × List ℕ) × ℕ => rowWeight p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
          (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
        Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encNat) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ => bestCol p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
      Turing.MultiTapeTM.encUnary := by
  let Input := (ℕ × List (List ℕ)) × List ℕ
  let StepInput := (Input × ℕ) × ℕ
  let encCol := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let encRows := Turing.MultiTapeTM.encList encCol
  let encHead := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encRows
  let encIn := Turing.MultiTapeTM.encProd encHead encCol
  let encWeight := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encRows encCol) Turing.MultiTapeTM.encUnary
  let encStep := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary)
    Turing.MultiTapeTM.encUnary
  let step (p : Input) (best c : ℕ) : ℕ :=
    if rowWeight p.1.2 p.2 c < rowWeight p.1.2 p.2 best then c else best
  have hQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ => p.1.1) encIn
      Turing.MultiTapeTM.encUnary := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary encRows).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encHead encCol)
  have hRange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ => List.range (p.1.1 + 1)) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.range.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_succ.comp hQ)
  have hInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput => p.1.1) encStep encIn := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn Turing.MultiTapeTM.encUnary).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
  have hHead : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput => p.1.1.1) encStep encHead := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.fst encHead encCol).comp hInput
  have hPrev : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput => p.1.1.1.2) encStep encRows := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary encRows).comp
      hHead
  have hLine : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput => p.1.1.2) encStep encCol := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd encHead encCol).comp hInput
  have hValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput => p.2) encStep
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput => p.1.2) encStep
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn Turing.MultiTapeTM.encUnary).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd encIn Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
  have hCandidateArgs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput =>
        ((p.1.1.1.2, p.1.1.2), p.2)) encStep encWeight :=
    (hPrev.prod hLine).prod hValue
  have hStateArgs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput =>
        ((p.1.1.1.2, p.1.1.2), p.1.2)) encStep encWeight :=
    (hPrev.prod hLine).prod hState
  have hLess : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput =>
        decide (rowWeight p.1.1.1.2 p.1.1.2 p.2 < rowWeight p.1.1.1.2 p.1.1.2 p.1.2))
      encStep Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.binary_lt.comp
      ((hWeight.comp hCandidateArgs).prod (hWeight.comp hStateArgs))
  have hStep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : StepInput =>
        step p.1.1 p.1.2 p.2) encStep Turing.MultiTapeTM.encUnary := by
    simpa [step] using hLess.ite_decide hValue hState
  have hInit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : Input => 0) encIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.const 0
  have hPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encIn p).length)
      (fun p : Input => p.1.1 + 1) :=
    hQ.polyBounded.add (.const 1)
  have hGrowth : ∀ (p : Input) (state c : ℕ),
      c ∈ List.range (p.1.1 + 1) →
        (Turing.MultiTapeTM.encUnary (step p state c)).length ≤
          (Turing.MultiTapeTM.encUnary state).length + (p.1.1 + 1) := by
    intro p state c hc
    have hc_le : c ≤ p.1.1 := Nat.le_of_lt_succ (List.mem_range.mp hc)
    by_cases hlt : rowWeight p.1.2 p.2 c < rowWeight p.1.2 p.2 state
    · simp [step, hlt, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      omega
    · simp [step, hlt, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  have hFold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (hinit := hInit) (hcompute := ⟨hRange, hStep, inferInstance, inferInstance⟩)
    (growth := fun p : Input => p.1.1 + 1)
    ⟨hPoly, hGrowth⟩
  simpa [bestCol, step, Input, StepInput, encIn, encHead, encCol, encRows] using hFold

set_option maxHeartbeats 1000000 in
-- The nested computability composition in this proof exceeds the default heartbeat limit.
/-- A greedy block is computable in polynomial time given a polynomial-time best-column routine. -/
private theorem computableInPolyTime_greedyBlock_of_bestCol
    (hBest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ => bestCol p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)))
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary))
      Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => greedyBlock p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
  let encCol := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let encRows := Turing.MultiTapeTM.encList encCol
  let encIn := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) encRows
  let encStepIn := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd encIn encCol) Turing.MultiTapeTM.encUnary
  let step (p : (ℕ × ℕ) × List (List ℕ)) (state : List ℕ) (_ : ℕ) :=
    state ++ [bestCol p.1.2 p.2 state]
  have hPair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => p.1) encIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.2) encIn
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hPair
  have hEll : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => p.1.1) encIn
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hPair
  have hRange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => List.range p.1.1) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.range.comp hEll
  have hInit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × List (List ℕ) => ([] : List ℕ)) encIn encCol :=
    Turing.MultiTapeTM.ComputableInPolyTime.const []
  have hOrig : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => z.1.1) encStepIn encIn :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn encCol).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst (Turing.MultiTapeTM.encProd encIn encCol)
        Turing.MultiTapeTM.encUnary)
  have hOrigPair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => z.1.1.1) encStepIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      encRows).comp hOrig
  have hStepQ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => z.1.1.1.2) encStepIn
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hOrigPair
  have hStepRows : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => z.1.1.2) encStepIn encRows :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      encRows).comp hOrig
  have hState : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => z.1.2) encStepIn encCol :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn encCol).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd encIn encCol) Turing.MultiTapeTM.encUnary)
  have hBestArgs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        ((z.1.1.1.2, z.1.1.2), z.1.2)) encStepIn
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary encRows) encCol) := by
    exact (hStepQ.prod hStepRows).prod hState
  have hBestValue : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        bestCol z.1.1.1.2 z.1.1.2 z.1.2) encStepIn Turing.MultiTapeTM.encUnary := by
    exact hBest.comp hBestArgs
  have hSingleton : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        [bestCol z.1.1.1.2 z.1.1.2 z.1.2]) encStepIn encCol := by
    simpa using Turing.MultiTapeTM.ComputableInPolyTime.cons' hBestValue
      (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List ℕ))
  have hStep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        z.1.2 ++ [bestCol z.1.1.1.2 z.1.1.2 z.1.2]) encStepIn encCol := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.listAppend'
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd encIn encCol).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst
          (Turing.MultiTapeTM.encProd encIn encCol) Turing.MultiTapeTM.encUnary)) hSingleton
  have hGrowthPoly : Turing.MultiTapeTM.PolyBounded (fun p => (encIn p).length)
      (fun p : (ℕ × ℕ) × List (List ℕ) => 2 * p.1.2 + 4) := by
    exact ((Turing.MultiTapeTM.PolyBounded.const 2).mul hQ.polyBounded).add (.const 4)
  have hFold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (step := step)
    (hinit := hInit)
    (hcompute := ⟨hRange, hStep, inferInstance, inferInstance⟩)
    (growth := fun p : (ℕ × ℕ) × List (List ℕ) => 2 * p.1.2 + 4)
    ⟨hGrowthPoly, fun p state i _ => by
      have hbest : bestCol p.1.2 p.2 state ≤ p.1.2 := bestCol_le _ _ _
      simp only [step, encCol, Turing.MultiTapeTM.encList_append, List.length_append,
        Turing.MultiTapeTM.encList_cons, Turing.MultiTapeTM.encList_nil,
        List.append_nil, Turing.MultiTapeTM.length_delimit,
        Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      omega⟩
  simpa [greedyBlock, greedyStep, step, encIn, encCol, encRows] using hFold

/-- Appending a computed greedy block to the previous blocks is polynomial-time, with polynomial
growth in the fold state. -/
private theorem computableInPolyTime_greedyCols_extend_of_greedyBlock
    (hBlock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ) => greedyBlock p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) :
    let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    let encPrev := Turing.MultiTapeTM.encList
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ =>
          p.1.2 ++ [greedyBlock p.1.1.1 p.1.1.2.1 p.1.2])
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) encPrev ∧
      Turing.MultiTapeTM.PolyBounded (fun p : ℕ × ℕ × ℕ => (encIn p).length)
        (fun p => 2 * (p.1 * (2 * p.2.1 + 4) + 1) + 1) ∧
      (∀ (p : ℕ × ℕ × ℕ) (prev : List (List ℕ)),
        (encPrev (prev ++ [greedyBlock p.1 p.2.1 prev])).length ≤
        (encPrev prev).length + (2 * (p.1 * (2 * p.2.1 + 4) + 1) + 1)) := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
  let encBlock := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let encPrev := Turing.MultiTapeTM.encList encBlock
  refine ⟨?_, ?_, ?_⟩
  · have hOuter : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => p.1)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd encIn encPrev) :=
      Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    have hTriple : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) encIn :=
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encIn encPrev).comp hOuter
    have hEll : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1.1)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary :=
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)).comp
        hTriple
    have hPair : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1.2)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)).comp
        hTriple
    have hQ : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.1.2.1)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary :=
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary).comp hPair
    have hPrev : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ => p.1.2)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) encPrev :=
      (Turing.MultiTapeTM.ComputableInPolyTime.snd encIn encPrev).comp hOuter
    have hHead : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ =>
          greedyBlock p.1.1.1 p.1.1.2.1 p.1.2)
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) encBlock := by
      exact hBlock.comp (hEll.prod hQ |>.prod hPrev)
    have hSingleton : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × List (List ℕ)) × ℕ =>
          [greedyBlock p.1.1.1 p.1.1.2.1 p.1.2])
        (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encProd encIn encPrev)
          Turing.MultiTapeTM.encUnary) (Turing.MultiTapeTM.encList encBlock) := by
      simpa using Turing.MultiTapeTM.ComputableInPolyTime.cons' hHead
        (Turing.MultiTapeTM.ComputableInPolyTime.const
          (encOut := Turing.MultiTapeTM.encList encBlock) ([] : List (List ℕ)))
    simpa [encPrev] using Turing.MultiTapeTM.ComputableInPolyTime.listAppend' hPrev hSingleton
  · apply Turing.MultiTapeTM.PolyBounded.of_forall_le 8 2
    intro p
    have hEll : p.1 ≤ (encIn p).length := by
      change p.1 ≤
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encUnary) p).length
      simpa [Turing.MultiTapeTM.encUnary_apply] using
        Turing.MultiTapeTM.length_le_encProd_left Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) p
    have hQ : p.2.1 ≤ (encIn p).length := by
      change p.2.1 ≤
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encUnary) p).length
      have hInner : p.2.1 ≤
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encUnary p.2).length := by
        simpa [Turing.MultiTapeTM.encUnary_apply] using
          Turing.MultiTapeTM.length_le_encProd_left Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encUnary p.2
      exact hInner.trans (Turing.MultiTapeTM.length_le_encProd_right
        Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) p)
    have hMul : p.1 * p.2.1 ≤ (encIn p).length * (encIn p).length :=
      Nat.mul_le_mul hEll hQ
    nlinarith
  · intro p prev
    let b := greedyBlock p.1 p.2.1 prev
    have hb : (encBlock b).length ≤ p.1 * (2 * p.2.1 + 1) := by
      have hb₀ : (encBlock b).length ≤ b.length * (2 * p.2.1 + 1) := by
        apply Turing.MultiTapeTM.length_encList_le Turing.MultiTapeTM.encUnary b
          (b := p.2.1)
        intro c hc
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, hci⟩
        have hget : b[i] ≤ p.2.1 := by
          have h := getD_greedyBlock_le p.1 p.2.1 prev i
          rw [List.getD_eq_getElem b 0 hi] at h
          simpa [b] using h
        calc
          (Turing.MultiTapeTM.encUnary c).length = c := by
            simp [Turing.MultiTapeTM.encUnary_apply]
          _ = b[i] := hci.symm
          _ ≤ p.2.1 := hget
      rw [length_greedyBlock] at hb₀
      exact hb₀
    have hb' : (encBlock b).length ≤ p.1 * (2 * p.2.1 + 4) := by
      exact hb.trans (Nat.mul_le_mul_left _ (by omega))
    have hsingle : (encPrev [b]).length ≤ 2 * (p.1 * (2 * p.2.1 + 4) + 1) + 1 := by
      have hle := Turing.MultiTapeTM.length_encList_le encBlock [b]
          (b := (encBlock b).length) (by
        intro c hc
        simp only [List.mem_singleton] at hc
        subst c
        exact le_rfl)
      have hle' : (encPrev [b]).length ≤ 2 * ((encBlock b).length + 1) + 1 := by
        simp [encPrev]
      nlinarith
    rw [Turing.MultiTapeTM.encList_append, List.length_append]
    exact Nat.add_le_add_left hsingle _

/-- The greedy columns `(ℓ, q, m) ↦ greedyCols ℓ q m` are computable in polynomial time, with all
three parameters in unary. -/
theorem computableInPolyTime_greedyCols :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => greedyCols p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)) := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
  let encBlock := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary
  let encPrev := Turing.MultiTapeTM.encList encBlock
  have hAgree := computableInPolyTime_agreeCount
  have hWeight := computableInPolyTime_rowWeight_of_agreeCount hAgree
  have hBest := computableInPolyTime_bestCol_of_rowWeight hWeight
  have hBlock := computableInPolyTime_greedyBlock_of_bestCol hBest
  have hExtend := computableInPolyTime_greedyCols_extend_of_greedyBlock hBlock
  have hTail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => p.2) encIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hCount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => p.2.2) encIn Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary).comp hTail
  have hRange : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => List.range p.2.2) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.range).comp hCount
  have hInit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × ℕ × ℕ => ([] : List (List ℕ))) encIn encPrev :=
    Turing.MultiTapeTM.ComputableInPolyTime.const []
  have hFold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (hinit := hInit) (hcompute := ⟨hRange, hExtend.1, inferInstance, inferInstance⟩)
    (growth := fun p => 2 * (p.1 * (2 * p.2.1 + 4) + 1) + 1)
    ⟨hExtend.2.1, fun p state i _ => hExtend.2.2 p state⟩
  simpa [greedyCols, encIn, encBlock, encPrev] using hFold

end Cslib.Kolmogorov.NW
