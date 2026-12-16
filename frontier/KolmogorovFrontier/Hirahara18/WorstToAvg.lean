/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import KolmogorovFrontier.Hirahara18.Distributions
public import KolmogorovFrontier.Hirahara18.Parameters
public import KolmogorovFrontier.Hirahara18.HitGenerator
-- Needs the exposed bodies of NWParams.seedLen and NWParams.advInv.
import all KolmogorovFrontier.NWDecoder.WeakDesign
-- Needs the exposed bodies of padWord, distKTAt, distKT, randDist, and hDelta.
import all KolmogorovFrontier.Hirahara18.Distributions
-- Needs the body of testAux.
import all KolmogorovFrontier.Hirahara18.HitGenerator
-- Needs the exposed bodies of NWParams.idxWidth and the reconstruction core.
import all KolmogorovFrontier.NWDecoder.ReconstructionTM
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Foundations.Data.BitString.Block
import KolmogorovFrontier.RandomStringsOracle.Classes.CoinBlocks

/-!
# Worst-case approximation of `K^t` from average-case easiness of `MINKT[r]`

From a dense random test (obtained from an errorless heuristic for `(MINKT[r], D^KT)`), a
one-sided-error randomized algorithm for `GapMINKT` with the additive gap
`σ(n, s) = s + C (lg n (√s + 1) + lg² n)` is built: it guesses a reconstruction of the
Nisan–Wigderson generator on the code of `x` and accepts iff the decoder reproduces `x`. It never
accepts a no-instance and accepts every yes-instance with probability at least one half, so the
problem is in `PromiseRP`. Derandomizing it with the generator on a `K^t`-random string found by
the test gives an algorithm of the opposite kind, so the problem is in
`PromiseRP ∩ PromiseCoRP`. The same method gives a deterministic algorithm for the multiplicative
gap `s · 2^{⌊log n⌋/k + 1}`. Conversely, a deterministic algorithm for the additive gap gives an
errorless heuristic for `(MINKT[r], D^KT)` with failure probability `1/(6m)`.

## Main definitions

* `Cslib.Kolmogorov.Hirahara18.SqrtSetup`, `Cslib.Kolmogorov.Hirahara18.SqrtSetup.rpVerifier`,
  `Cslib.Kolmogorov.Hirahara18.SqrtSetup.coVerifier`: the data of the reduction and the two
  one-sided verifiers.
* `Cslib.Kolmogorov.Hirahara18.MulSetup`, `Cslib.Kolmogorov.Hirahara18.MulSetup.mulDecider`: the
  deterministic decider for the multiplicative gap.

## Main results

* `Cslib.Kolmogorov.Hirahara18.gapMINKT_sqrt_mem_PromiseZPP_of_AvgDeltaP`,
  `Cslib.Kolmogorov.Hirahara18.gapMINKT_sqrt_mem_PromiseZPP_of_DistNP_subset_AvgP`.
* `Cslib.Kolmogorov.Hirahara18.gapMINKT_sqrt_mem_PromiseP_of_PromiseBPP_subset_PromiseP`.
* `Cslib.Kolmogorov.Hirahara18.gapMINKT_mul_mem_PromiseP_of_AvgDeltaP`,
  `Cslib.Kolmogorov.Hirahara18.gapMINKT_mul_mem_PromiseP_of_DistNP_subset_AvgP`.
* `Cslib.Kolmogorov.Hirahara18.avgDeltaP_minkt_of_gapMINKT`.

## References

* S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*, ECCC TR18-138,
  revision 1, Theorems 4.11, 4.21, 4.24, Lemma 4.20 and Corollaries 4.22, 4.23.
-/

public section

namespace Cslib.Kolmogorov.Hirahara18

open Cslib.Kolmogorov.NW

/-! ### The one-sided verifier for the additive gap -/

/-- The test `T` seen as a test with an auxiliary word: `gT T (τ, (a, y)) = T (τ, y)`. -/
def gT (T : ℕ × List Bool → Bool) (v : ℕ × (List Bool × List Bool)) : Bool := T (v.1, v.2.2)

/-- The exponent `size t + blk n + lg n + 3` of the clock of a generator output. -/
def kExp (n t : ℕ) : ℕ := Nat.size t + blk n + lg n + 3

/-- The data of the reduction for the additive gap: a program and clock polynomial running the
test `T`, the constants of the compressibility of generator outputs and of the description lemma,
a length threshold `n₁` beyond which the parameters fit and `r` and the density of `T` hold, and a
coin threshold `M₀`. -/
structure SqrtSetup (r : ℕ → ℕ) (c : ℕ) (T : ℕ × List Bool → Bool) where
  /-- The program running the test. -/
  pD : List Bool
  /-- The clock polynomial of the test program. -/
  e : Polynomial ℕ
  /-- The test program computes `T` within the clock `e`. -/
  hpD : ∀ (T' : ℕ) (a w : List Bool) (τ : ℕ), e.eval (T' + a.length + w.length) ≤ τ →
    evalDetTest pD (testAux T' a) τ w = T (T', w)
  /-- The clock polynomial of the compressibility of generator outputs. -/
  q₁ : Polynomial ℕ
  /-- The additive constant of the compressibility of generator outputs. -/
  cD : ℕ
  /-- Generator outputs are compressible. -/
  hq₁ : ∀ (P : NWParams) (x z d₀ : List Bool) (t k : ℕ),
    Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor d₀ t = some x → t ≤ 2 ^ k →
    P.msgLen ≤ 2 ^ k → P.q ≤ 2 ^ k → P.m ≤ 2 ^ k → 2 ^ P.blockLen ≤ 2 ^ k →
    z.length = P.seedLen →
    Cslib.Kolmogorov.timeBoundedAt (q₁.eval (2 ^ k + (nwOutDesc P z d₀).length)) (nwOut P x z) ≤
      (((Cslib.Kolmogorov.sdNat k).length + (nwOutDesc P z d₀).length + cD : ℕ) : ℕ∞)
  /-- The clock polynomial of the description lemma. -/
  pTN : Polynomial ℕ
  /-- The additive constant of the description lemma. -/
  cN : ℕ
  /-- The description lemma for the clock polynomial `e`. -/
  hN : ∀ (pD' : List Bool) (P : NWParams) (j : ℕ) (a : List Bool) (pos : ℕ) (wire : List Bool)
    (idx : ℕ),
    Cslib.Kolmogorov.timeBoundedAt
      (pTN.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv + pD'.length +
        a.length + wire.length))
      (nwCoreFn P (e.eval (2 * 2 ^ j)) true pD' (testAux (2 ^ j) a)
        (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx)) ≤
      (((hProgram pD' P j a pos wire idx).length + cN : ℕ) : ℕ∞)
  /-- The length threshold. -/
  n₁ : ℕ
  /-- The coin threshold. -/
  M₀ : ℕ
  /-- Beyond `n₁` the output length is at most `2 n`, and every larger length satisfies the lower
  bound on `r` and the density of `T`. -/
  hn₁ : 2 ^ 20 ≤ n₁ ∧ Cslib.Kolmogorov.copyOverhead ≤ n₁ ∧
    ∀ n s, n₁ ≤ n → s ≤ n + Cslib.Kolmogorov.copyOverhead →
      (sqrtParams (marginConst c (30 + cD)) n s).m ≤ 2 * n ∧
      ∀ m', (sqrtParams (marginConst c (30 + cD)) n s).m ≤ m' →
        m' - c * (Nat.sqrt m' * Nat.log 2 m') ≤ r m' ∧
        ∀ τ, (1 : ℝ) / 3 ≤
          ((Finset.univ.filter fun y : Fin m' → Bool => T (τ, List.ofFn y) = true).dens : ℝ)

namespace SqrtSetup

variable {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool} (S : SqrtSetup r c T)

/-- The margin constant `marginConst c (30 + cD)` of the setup. -/
def KA : ℕ := marginConst c (30 + S.cD)

/-- The generator parameters at length `n` and size `s`. -/
def params (n s : ℕ) : NWParams := sqrtParams S.KA n s

/-- The exponent `j` of the test clock: `2^j` exceeds the clock of every generator output. -/
def jExp (n s t : ℕ) : ℕ :=
  Nat.size (S.q₁.eval (2 ^ kExp n t + (S.params n s).m + 8 * lg n + 12) + (S.params n s).m)

/-- The main case of the verifier: in one of `18 m` rounds of coins, read a seed, a bit and a
padding, and for some position and list index the decoder core reproduces `x` from the wire
computed from `x`. -/
def mainAccepts (i : Cslib.Kolmogorov.MINKT.Instance) (coins : List Bool) : Bool :=
  let P := S.params i.string.length i.size
  let j := S.jExp i.string.length i.size i.time
  let R := P.seedLen + 1 + P.m
  (List.range (18 * P.m)).any fun ρ =>
    let b := (coins.drop (ρ * R)).take R
    (List.range P.m).any fun pos =>
      (List.range (4 * P.advInv ^ 3)).any fun idx =>
        nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
          (bitsFixed (Nat.size P.m) pos ++
            wireList P i.string pos (b.take P.seedLen) (b.getD P.seedLen false)
              (b.drop (P.seedLen + 1)) ++
            bitsFixed P.idxWidth idx) == i.string

/-- The one-sided verifier: accept if `n + c₀ ≤ s`; decide exactly by search if `2^n ≤ t` or
`n < n₁`; otherwise run the main case on the coins. -/
noncomputable def rpVerifier (ic : Cslib.Kolmogorov.MINKT.Instance × List Bool) : Bool :=
  if ic.1.string.length + Cslib.Kolmogorov.copyOverhead ≤ ic.1.size then true
  else if 2 ^ ic.1.string.length ≤ ic.1.time ∨ ic.1.string.length < S.n₁ then
    minktSearch ic.1 (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (ic.1.time + 1))
  else S.mainAccepts ic.1 ic.2

/-- The coin length `7020 N³ + N + M₀` of the verifier at input length `N`. -/
noncomputable def rpCoinLen : Polynomial ℕ :=
  7020 * Polynomial.X ^ 3 + Polynomial.X + Polynomial.C S.M₀

/-- The setup parameters used to compute `rpVerifier` are polynomial-time computable; this includes
the generator parameters, seed length, round counts, and trial width. -/
private theorem computableInPolyTime_rpVerifier_parameters :
    ParamsPolyTime
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        (fun ic => S.params ic.1.string.length ic.1.size)
        (fun ic => 2 ^ blk ic.1.string.length) ∧
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => (S.params ic.1.string.length ic.1.size).seedLen)
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => 18 * (S.params ic.1.string.length ic.1.size).m)
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => (S.params ic.1.string.length ic.1.size).m)
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => 4 * (S.params ic.1.string.length ic.1.size).advInv ^ 3)
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  (
  have hn : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by fun_prop
  have hs : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.size)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by fun_prop
  have hlg : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => lg ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    change ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        Nat.log 2 ic.1.string.length + 1) _ _
    exact (unary_log_two.comp hn).unary_add' (const 1)
  have hblk : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => blk ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    change ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        10 * lg ic.1.string.length + 54) _ _
    exact ((const 10).unary_mul' hlg).unary_add' (const 54)
  have hsq : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => Nat.sqrt ic.1.size)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := unary_sqrt.comp hs
  have hq : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        Nat.sqrt ic.1.size + blk ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := hsq.unary_add' hblk
  have hm : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        (S.params ic.1.string.length ic.1.size).m)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    change ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        ic.1.size + (Nat.sqrt ic.1.size + blk ic.1.string.length + 1) *
          blk ic.1.string.length + S.KA * lg ic.1.string.length *
          (Nat.sqrt ic.1.size + 1 + lg ic.1.string.length)) _ _
    exact (hs.unary_add' ((hq.unary_add' (const 1)).unary_mul' hblk)).unary_add'
      (((const S.KA).unary_mul' hlg).unary_mul' ((hsq.unary_add' (const 1)).unary_add' hlg))
  have hseed : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        (S.params ic.1.string.length ic.1.size).seedLen)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    simpa only [NWParams.seedLen.eq_1, SqrtSetup.params, SqrtSetup.KA, sqrtParams] using
      ((hq.unary_add' (const 1)).unary_mul' hblk)
  have hadv : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        4 * (S.params ic.1.string.length ic.1.size).advInv ^ 3)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    have hadvEq : (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        4 * (S.params ic.1.string.length ic.1.size).advInv ^ 3) =
        fun ic => 4 * ((S.params ic.1.string.length ic.1.size).m * 6) ^ 3 := by
      funext ic
      rw [NWParams.advInv.eq_1 (S.params ic.1.string.length ic.1.size)]
      rfl
    rw [hadvEq]
    exact (const 4).unary_mul' ((unary_pow 3).comp (hm.unary_mul' (const 6)))
  have hbudget : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => 2 ^ blk ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    have hbound : ComputableInPolyTime
        (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
          2 ^ 54 * (2 * ic.1.string.length + 2) ^ 10)
        (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary :=
      (const (2 ^ 54)).unary_mul'
        ((unary_pow 10).comp (((const 2).unary_mul' hn).unary_add' (const 2)))
    exact binary_to_unary_bounded (binary_two_pow.comp hblk) hbound
      fun ic => two_pow_blk_le _
  exact ⟨⟨hn, hq, hblk, hm, const 6, hbudget, fun ic => le_rfl⟩, hseed,
    (const 18).unary_mul' hm, hm, hadv⟩)

/-- The test exponent, its power of two, and the decoder clock used by `rpVerifier` are
polynomial-time computable in unary. -/
private theorem computableInPolyTime_rpVerifier_exponents :
    Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => S.jExp ic.1.string.length ic.1.size ic.1.time)
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time)
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary ∧
      Turing.MultiTapeTM.ComputableInPolyTime
        (fun ic => S.e.eval (2 * 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time))
        (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  (
  obtain ⟨hP, _, _, hm, _⟩ := computableInPolyTime_rpVerifier_parameters S
  have hn : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by fun_prop
  have ht : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.time)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by fun_prop
  have hlg : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => lg ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    change ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        Nat.log 2 ic.1.string.length + 1) _ _
    exact (unary_log_two.comp hn).unary_add' (const 1)
  have hblk := hP.blockLen
  have hpowsize : ∀ {f : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ},
      ComputableInPolyTime f (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary →
      ComputableInPolyTime (fun ic => 2 ^ Nat.size (f ic))
        (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    intro f hf
    have hsize : ComputableInPolyTime (fun ic => Nat.size (f ic))
        (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary :=
      binary_size.comp (unary_to_binary.comp hf)
    exact binary_to_unary_bounded (binary_two_pow.comp hsize)
      (((const 2).unary_mul' hf).unary_add' (const 1)) (fun ic => by
        by_cases hp : f ic = 0
        · simp [hp]
        · exact (Turing.MultiTapeTM.two_pow_size_le_two_mul (Nat.pos_of_ne_zero hp)).trans
            (Nat.le_add_right _ _))
  have hpowlg : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => 2 ^ lg ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hlg)
      (((const 2).unary_mul' hn).unary_add' (const 2)) (fun ic => by
        by_cases hM : ic.1.string.length = 0
        · simp [hM, lg]
        · have hlog : 2 ^ Nat.log 2 ic.1.string.length ≤ ic.1.string.length :=
            Nat.pow_log_le_self 2 hM
          rw [lg, Nat.pow_succ]
          omega)
  have hpowblk : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => 2 ^ blk ic.1.string.length)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := hP.budget
  have hpowk : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ kExp ic.1.string.length ic.1.time)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := by
    have h := (((hpowsize ht).unary_mul' hpowblk).unary_mul' hpowlg).unary_mul' (const 8)
    have heq : (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ kExp ic.1.string.length ic.1.time) =
        fun ic => 2 ^ Nat.size ic.1.time * 2 ^ blk ic.1.string.length *
          2 ^ lg ic.1.string.length * 8 := by
      funext ic
      simp only [kExp, pow_add]
      norm_num
    rw [heq]
    exact h
  have harg : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        S.q₁.eval
            (2 ^ kExp ic.1.string.length ic.1.time +
              (S.params ic.1.string.length ic.1.size).m +
              8 * lg ic.1.string.length + 12) +
          (S.params ic.1.string.length ic.1.size).m)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary :=
    ((unary_eval S.q₁).comp
      (((hpowk.unary_add' hm).unary_add' ((const 8).unary_mul' hlg)).unary_add'
        (const 12))).unary_add' hm
  have hJ : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        S.jExp ic.1.string.length ic.1.size ic.1.time)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary :=
    binary_size.comp (unary_to_binary.comp harg)
  have hTwoJ : ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time)
      (encProd Cslib.Kolmogorov.MINKT.enc encBits) encUnary := hpowsize harg
  exact ⟨hJ, hTwoJ, (unary_eval S.e).comp ((const 2).unary_mul' hTwoJ)⟩)

/-- A verifier trial's wire, decoder result, and acceptance bit are polynomial-time computable. -/
private theorem computableInPolyTime_rpVerifier_trial
    (hP : ParamsPolyTime
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      (fun ic => S.params ic.1.string.length ic.1.size)
      (fun ic => 2 ^ blk ic.1.string.length))
    (hSeed : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => (S.params ic.1.string.length ic.1.size).seedLen)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary)
    (hTwoJ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary)
    (hClock : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => S.e.eval (2 * 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun arg =>
        let ic := arg.1.1.1
        let ρ := arg.1.1.2
        let pos := arg.1.2
        let idx := arg.2
        let P := S.params ic.1.string.length ic.1.size
        let R := P.seedLen + 1 + P.m
        let b := (ic.2.drop (ρ * R)).take R
        nwCoreFn P (S.e.eval (2 * 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time)) true
          S.pD (testAux (2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time) [])
          (bitsFixed (Nat.size P.m) pos ++
            wireList P ic.1.string pos (b.take P.seedLen) (b.getD P.seedLen false)
              (b.drop (P.seedLen + 1)) ++ bitsFixed P.idxWidth idx) == ic.1.string)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc
              Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  (
  let in₀ : (Cslib.Kolmogorov.MINKT.Instance × List Bool) ↪ List Bool :=
    encProd Cslib.Kolmogorov.MINKT.enc encBits
  let E1 := encProd in₀ encUnary
  let E2 := encProd E1 encUnary
  let E3 := encProd E2 encUnary
  have hic : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => a.1.1.1)
      E3 in₀ := (fst in₀ encUnary).comp ((fst E1 encUnary).comp (fst E2 encUnary))
  have hρ : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => a.1.1.2)
      E3 encUnary := (snd in₀ encUnary).comp ((fst E1 encUnary).comp (fst E2 encUnary))
  have hpos : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => a.1.2)
      E3 encUnary := (snd E1 encUnary).comp (fst E2 encUnary)
  have hidx : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => a.2)
      E3 encUnary := snd E2 encUnary
  have hP' := hP.comp hic
  have hSeed' := hSeed.comp hic
  have hTwoJ' := hTwoJ.comp hic
  have hClock' := hClock.comp hic
  have hx : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
        a.1.1.1.1.string) E3 encBits :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string.comp
      ((fst Cslib.Kolmogorov.MINKT.enc encBits).comp hic)
  have hcoins : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => a.1.1.1.2)
      E3 encBits := (snd Cslib.Kolmogorov.MINKT.enc encBits).comp hic
  have hm := hP'.m
  have hR := (hSeed'.unary_add' (const 1)).unary_add' hm
  have hb := bitsTakeWithInput (bitsDropWithInput hcoins (hρ.unary_mul' hR)) hR
  have hseedW := bitsTakeWithInput hb hSeed'
  have hbit := bitsGetDWithInput hb hSeed' false
  have hpad := bitsDropWithInput hb (hSeed'.unary_add' (const 1))
  have hwire := computableInPolyTime_wireList hP' hx hpos hseedW hbit hpad
  have hposBits : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
        bitsFixed (Nat.size (S.params a.1.1.1.1.string.length a.1.1.1.1.size).m) a.1.2)
      E3 encBits :=
    bitsLow (binary_size.comp (unary_to_binary.comp hm)) (unary_to_binary.comp hpos)
  have hadv : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
        4 * (S.params a.1.1.1.1.string.length a.1.1.1.1.size).advInv ^ 3)
      E3 encUnary := by
    have hadvEq : (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
        4 * (S.params a.1.1.1.1.string.length a.1.1.1.1.size).advInv ^ 3) =
        fun a => 4 * ((S.params a.1.1.1.1.string.length a.1.1.1.1.size).m * 6) ^ 3 := by
      funext a
      rw [NWParams.advInv.eq_1 (S.params a.1.1.1.1.string.length a.1.1.1.1.size)]
      rfl
    rw [hadvEq]
    exact (const 4).unary_mul' ((unary_pow 3).comp (hm.unary_mul' (const 6)))
  have hidxBits : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
        bitsFixed (S.params a.1.1.1.1.string.length a.1.1.1.1.size).idxWidth a.2)
      E3 encBits :=
    by
      have hwidth (a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ) :
          (S.params a.1.1.1.1.string.length a.1.1.1.1.size).idxWidth = Nat.size (4 *
            (S.params a.1.1.1.1.string.length a.1.1.1.1.size).advInv ^ 3) :=
        NWParams.idxWidth.eq_1 _
      have hfixed (w n : ℕ) : bitsFixed w n = Cslib.BitString.lowBits w n := by rfl
      simpa only [hwidth, Function.comp_apply, hfixed] using
        (bitsLow (binary_size.comp (unary_to_binary.comp hadv))
          (unary_to_binary.comp hidx))
  have hbody := bitsAppend (bitsAppend hposBits hwire) hidxBits
  have haux : ComputableInPolyTime
      (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
        testAux (2 ^ S.jExp a.1.1.1.1.string.length a.1.1.1.1.size a.1.1.1.1.time) [])
      E3 encBits := by
    have h : ComputableInPolyTime
        (fun a : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ =>
          (List.replicate (2 ^ S.jExp a.1.1.1.1.string.length a.1.1.1.1.size
            a.1.1.1.1.time) true, ([] : List Bool)))
        E3 (encProd encBits encBits) :=
      ((bitsReplicate true).comp hTwoJ').prod (const [])
    exact h.of_enc_eq fun a => by
      simp only [testAux, encProd_apply, encBits_apply]
  have htuple := hP'.msgLen.prod (hP'.q.prod (hP'.blockLen.prod (hm.prod
    (hP'.epsInv.prod (hClock'.prod hP'.budget)))))
  have hTrue : ComputableInPolyTime
      (fun _ : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => true)
      E3 encBool := const true
  have hProg : ComputableInPolyTime
      (fun _ : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ => S.pD)
      E3 encBits := const S.pD
  have hcoreIn := htuple.prod (hTrue.prod (hProg.prod (haux.prod hbody)))
  have hcore := computableInPolyTime_nwCore.comp hcoreIn
  have hfinal := hcore.beq hx
  refine hfinal.of_enc_eq fun a => ?_
  refine congrArg (⇑encBool) ?_
  simp only [Function.comp_apply, nwCore, CoreIn.params]
  have hblock : 2 ^ (S.params a.1.1.1.1.string.length a.1.1.1.1.size).blockLen ≤
      2 ^ blk a.1.1.1.1.string.length := le_rfl
  rw [ite_eq_left hblock])

/-- The nested trial loops over coin rounds, positions, and list indices in `rpVerifier` are
polynomial-time computable. -/
private theorem computableInPolyTime_rpVerifier_loops
    (hRounds : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => 18 * (S.params ic.1.string.length ic.1.size).m)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary)
    (hPositions : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => (S.params ic.1.string.length ic.1.size).m)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary)
    (hIndices : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => 4 * (S.params ic.1.string.length ic.1.size).advInv ^ 3)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary)
    (hTrial : Turing.MultiTapeTM.ComputableInPolyTime
      (fun arg =>
        let ic := arg.1.1.1
        let ρ := arg.1.1.2
        let pos := arg.1.2
        let idx := arg.2
        let P := S.params ic.1.string.length ic.1.size
        let R := P.seedLen + 1 + P.m
        let b := (ic.2.drop (ρ * R)).take R
        nwCoreFn P (S.e.eval (2 * 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time)) true
          S.pD (testAux (2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time) [])
          (bitsFixed (Nat.size P.m) pos ++
            wireList P ic.1.string pos (b.take P.seedLen) (b.getD P.seedLen false)
              (b.drop (P.seedLen + 1)) ++ bitsFixed P.idxWidth idx) == ic.1.string)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc
              Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun ic => S.mainAccepts ic.1 ic.2)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  let input := Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc
    Turing.MultiTapeTM.encBits
  let trial : (((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ) × ℕ → Bool :=
    fun arg =>
      let ic := arg.1.1.1
      let ρ := arg.1.1.2
      let pos := arg.1.2
      let idx := arg.2
      let P := S.params ic.1.string.length ic.1.size
      let R := P.seedLen + 1 + P.m
      let b := (ic.2.drop (ρ * R)).take R
      nwCoreFn P (S.e.eval (2 * 2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time)) true
        S.pD (testAux (2 ^ S.jExp ic.1.string.length ic.1.size ic.1.time) [])
        (bitsFixed (Nat.size P.m) pos ++
          wireList P ic.1.string pos (b.take P.seedLen) (b.getD P.seedLen false)
            (b.drop (P.seedLen + 1)) ++ bitsFixed P.idxWidth idx) == ic.1.string
  have hTrial' : Turing.MultiTapeTM.ComputableInPolyTime trial
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by simpa only [trial] using hTrial
  have hIdxProj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ => p.1.1)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary) input :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary)
  have hIdxCount := hIndices.comp hIdxProj
  have hIdxList := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hIdxCount
  let idxAny : ((Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ) × ℕ → Bool :=
    fun p =>
      (List.range (4 * (S.params p.1.1.1.string.length p.1.1.1.size).advInv ^ 3)).any
        (fun idx => trial (p, idx))
  have hIdxAny : Turing.MultiTapeTM.ComputableInPolyTime idxAny
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool := by
    simpa only [idxAny, Function.comp_apply] using
      Turing.MultiTapeTM.ComputableInPolyTime.anyWithInput
      (test := fun p idx => trial (p, idx)) hIdxList hTrial'
  have hPosProj : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ => p.1)
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary) input :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst input Turing.MultiTapeTM.encUnary
  have hPosCount := hPositions.comp hPosProj
  have hPosList := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hPosCount
  let posAny : (Cslib.Kolmogorov.MINKT.Instance × List Bool) × ℕ → Bool :=
    fun p =>
      (List.range (S.params p.1.1.string.length p.1.1.size).m).any
        (fun pos => idxAny (p, pos))
  have hPosAny : Turing.MultiTapeTM.ComputableInPolyTime posAny
      (Turing.MultiTapeTM.encProd input Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBool := by
    simpa only [posAny, Function.comp_apply] using
      Turing.MultiTapeTM.ComputableInPolyTime.anyWithInput
      (test := fun p pos => idxAny (p, pos)) hPosList hIdxAny
  have hRoundList := Turing.MultiTapeTM.ComputableInPolyTime.unary_range' hRounds
  let roundAny : Cslib.Kolmogorov.MINKT.Instance × List Bool → Bool :=
    fun ic =>
      (List.range (18 * (S.params ic.1.string.length ic.1.size).m)).any
        (fun ρ => posAny (ic, ρ))
  have hRoundAny : Turing.MultiTapeTM.ComputableInPolyTime roundAny input
      Turing.MultiTapeTM.encBool := by
    simpa only [roundAny, Function.comp_apply] using
      Turing.MultiTapeTM.ComputableInPolyTime.anyWithInput
      (test := fun ic ρ => posAny (ic, ρ)) hRoundList hPosAny
  exact hRoundAny.of_enc_eq fun ic => by
    rfl

/-- The trivial accepting guard of `rpVerifier` is polynomial-time computable.
acceptance guard. -/
private theorem computableInPolyTime_rpVerifier_trivialGuard :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => decide
        (ic.1.string.length + Cslib.Kolmogorov.copyOverhead ≤ ic.1.size))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by fun_prop

/-- The exact-search guard of `rpVerifier` is polynomial-time computable.
guard. -/
private theorem computableInPolyTime_rpVerifier_searchGuard :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => decide
        (2 ^ ic.1.string.length ≤ ic.1.time ∨ ic.1.string.length < S.n₁))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  let input := Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc
    Turing.MultiTapeTM.encBits
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.string.length)
      input Turing.MultiTapeTM.encUnary := by fun_prop
  have ht : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.time)
      input Turing.MultiTapeTM.encUnary := by fun_prop
  have htSize := Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp ht)
  have hLarge : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        decide (2 ^ ic.1.string.length ≤ ic.1.time)) input Turing.MultiTapeTM.encBool := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp
      (hn.prod htSize)).of_enc_eq fun ic => by
        simp only [Function.comp_apply, Nat.lt_size]
  have hn₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => ic.1.string.length)
      input Turing.MultiTapeTM.encUnary := hn
  have hthreshold : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic : Cslib.Kolmogorov.MINKT.Instance × List Bool => S.n₁)
      input Turing.MultiTapeTM.encUnary := by fun_prop
  have hSmall := Turing.MultiTapeTM.ComputableInPolyTime.unary_lt.comp
    (hn₁.prod hthreshold)
  exact Turing.MultiTapeTM.ComputableInPolyTime.decide_or hLarge hSmall

/-- The exhaustive search branch of `rpVerifier` is polynomial-time computable.
search branch using its unary candidate bound. -/
private theorem computableInPolyTime_rpVerifier_search :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => minktSearch ic.1
        (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (ic.1.time + 1)))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  apply computableInPolyTime_minktSearch
  · exact Turing.MultiTapeTM.ComputableInPolyTime.fst
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits
  · have hTime := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_time.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.fst
          Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const
        (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1)))
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hTime
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1))

/-- The guards and main branch combine to give polynomial-time computability of `rpVerifier`. -/
private theorem computableInPolyTime_rpVerifier_branches
    (hTrivial : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => decide
        (ic.1.string.length + Cslib.Kolmogorov.copyOverhead ≤ ic.1.size))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool)
    (hSearchGuard : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => decide
        (2 ^ ic.1.string.length ≤ ic.1.time ∨ ic.1.string.length < S.n₁))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool)
    (hSearch : Turing.MultiTapeTM.ComputableInPolyTime
      (fun ic => minktSearch ic.1
        (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (ic.1.time + 1)))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool)
    (hMain : Turing.MultiTapeTM.ComputableInPolyTime (fun ic => S.mainAccepts ic.1 ic.2)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime S.rpVerifier
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun ic => if ic.1.string.length + Cslib.Kolmogorov.copyOverhead ≤ ic.1.size then true
      else if 2 ^ ic.1.string.length ≤ ic.1.time ∨ ic.1.string.length < S.n₁ then
        minktSearch ic.1
          (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (ic.1.time + 1))
      else S.mainAccepts ic.1 ic.2)
    (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBool
  exact Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hTrivial
    (Turing.MultiTapeTM.ComputableInPolyTime.const true)
    (Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hSearchGuard hSearch hMain)

/-- The verifier is polynomial-time. -/
theorem computableInPolyTime_rpVerifier :
    Turing.MultiTapeTM.ComputableInPolyTime S.rpVerifier
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  obtain ⟨hP, hSeed, hRounds, hPositions, hIndices⟩ :=
    computableInPolyTime_rpVerifier_parameters S
  obtain ⟨_hJ, hTwoJ, hClock⟩ := computableInPolyTime_rpVerifier_exponents S
  have hTrial := computableInPolyTime_rpVerifier_trial S hP hSeed hTwoJ hClock
  have hMain := computableInPolyTime_rpVerifier_loops S
    hRounds hPositions hIndices hTrial
  exact computableInPolyTime_rpVerifier_branches S
    computableInPolyTime_rpVerifier_trivialGuard
    (computableInPolyTime_rpVerifier_searchGuard S)
    (computableInPolyTime_rpVerifier_search S) hMain

/-- For `m ≥ 21`, the exponential `2 ^ (m - 1)` dominates `11 * m + 57`. -/
private theorem log_dominates_for_short_description
    {m : ℕ} (hm : 21 ≤ m) : 11 * m + 57 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      calc
        11 * (m + 1) + 57 ≤ 2 * (11 * m + 57) := by omega
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ m := by
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ]
          exact Nat.mul_comm _ _

private theorem short_description_bound
    (n s t pos E : ℕ) (wire : List Bool) (idx : ℕ)
    (hn : 2 ^ 20 ≤ n)
    (hm : (S.params n s).m ≤ 2 * n)
    (ht : t < 2 ^ n)
    (hwire : wire.length ≤ (S.params n s).bitsPot)
    (hE : 105 + (3 * (Nat.size
      (3 * S.q₁.natDegree + Nat.size (S.q₁.eval 1) + 6) + 1) + 1) +
        2 * Nat.size S.pD.length + S.pD.length + S.cN ≤ E) :
    (hProgram S.pD (S.params n s) (S.jExp n s t) [] pos wire idx).length + S.cN ≤
      (S.params n s).bitsPot + E * lg n := by
  let P := S.params n s
  let L := lg n
  let d := S.q₁.natDegree
  let a := Nat.size (S.q₁.eval 1)
  let cJ := 3 * d + a + 6
  let eJ := 3 * (Nat.size cJ + 1) + 1
  have hn0 : n ≠ 0 := by omega
  have hL : 21 ≤ L := by
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
    dsimp [L, lg]
    omega
  have hLpos : 1 ≤ L := by omega
  have hsizeN : Nat.size n = L := by
    rw [Nat.size_eq_log_two_add_one hn0]
    rfl
  have hLleN : L ≤ n := by
    calc
      L = Nat.size n := hsizeN.symm
      _ ≤ n := Nat.size_le_self n
  have hpowN : n < 2 ^ L := by
    simpa [L, lg] using Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hloglinear : 11 * L + 57 ≤ n := by
    have hdom := log_dominates_for_short_description hL
    have hpow := Nat.pow_log_le_self 2 hn0
    have hexp : L - 1 = Nat.log 2 n := by simp [L, lg]
    have hpow' : 2 ^ (L - 1) ≤ n := by simpa [hexp] using hpow
    exact hdom.trans hpow'
  have hblk : blk n = 10 * L + 54 := by simp [blk, L, lg]
  have hblkLe : blk n ≤ n := by rw [hblk]; omega
  have hsizeT : Nat.size t ≤ n := Nat.size_le.2 ht
  have hk : kExp n t ≤ 2 * n := by
    calc
      kExp n t ≤ n + (11 * L + 57) := by
        dsimp [kExp]
        rw [hblk]
        omega
      _ ≤ n + n := Nat.add_le_add_left hloglinear n
      _ = 2 * n := by ring
  have hpowL : 2 * n < 2 ^ (L + 1) := by
    calc
      2 * n < 2 * 2 ^ L := Nat.mul_lt_mul_of_pos_left hpowN (by norm_num)
      _ = 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
  have hsizeLe {x : ℕ} (hx : x ≤ 2 * n) : Nat.size x ≤ L + 1 :=
    Nat.size_le.2 (hx.trans_lt hpowL)
  have hPq : P.q ≤ P.m := by
    have hblockPos : 1 ≤ P.blockLen := by
      change 1 ≤ blk n
      simp [blk, lg]
    calc
      P.q ≤ P.q + 1 := Nat.le_succ _
      _ ≤ (P.q + 1) * P.blockLen := Nat.le_mul_of_pos_right _ hblockPos
      _ ≤ P.m := by
        dsimp [P, SqrtSetup.params, params, sqrtParams]
        omega
  have hsizeM : Nat.size P.m ≤ L + 1 := hsizeLe hm
  have hsizeQ : Nat.size P.q ≤ L + 1 := hsizeLe (hPq.trans hm)
  have hsizeBlk : Nat.size P.blockLen ≤ L + 1 := by
    apply hsizeLe
    change blk n ≤ 2 * n
    omega
  have hsizeMsg : Nat.size P.msgLen ≤ L + 1 := by
    change Nat.size n ≤ L + 1
    rw [hsizeN]
    omega
  have hPmsg : P.msgLen = n := rfl
  have hPeps : P.epsInv = 6 := rfl
  have hsizePow : Nat.size (2 ^ kExp n t) ≤ kExp n t + 1 := by
    apply Nat.size_le.2
    rw [Nat.pow_succ]
    nlinarith [show 0 < 2 ^ kExp n t by positivity]
  have hsmallArg : 8 * L + 12 ≤ 2 * n := by omega
  have hsizeSmall : Nat.size (8 * L + 12) ≤ L + 1 := hsizeLe hsmallArg
  have hsizeFirst : Nat.size (2 ^ kExp n t + P.m) ≤ kExp n t + 2 := by
    calc
      Nat.size (2 ^ kExp n t + P.m) ≤
          max (Nat.size (2 ^ kExp n t)) (Nat.size P.m) + 1 :=
        Nat.size_add_le_max _ _
      _ ≤ max (kExp n t + 1) (L + 1) + 1 := by
        exact Nat.add_le_add_right (max_le_max hsizePow hsizeM) 1
      _ ≤ kExp n t + 2 := by
        have hkL : L + 1 ≤ kExp n t + 1 := by
          dsimp [kExp]
          omega
        rw [max_eq_left hkL]
  let x := 2 ^ kExp n t + P.m + (8 * L + 12)
  have hsizeX : Nat.size x ≤ 2 * n + 3 := by
    calc
      Nat.size x ≤ max (Nat.size (2 ^ kExp n t + P.m)) (Nat.size (8 * L + 12)) + 1 := by
        dsimp [x]
        exact Nat.size_add_le_max _ _
      _ ≤ max (kExp n t + 2) (L + 1) + 1 := by
        exact Nat.add_le_add_right (max_le_max hsizeFirst hsizeSmall) 1
      _ ≤ kExp n t + 3 := by
        have hkL : L + 1 ≤ kExp n t + 2 := by
          dsimp [kExp]
          omega
        rw [max_eq_left hkL]
      _ ≤ 2 * n + 3 := Nat.add_le_add_right hk 3
  have hsizeXsucc : Nat.size (x + 1) ≤ 2 * n + 4 := by
    calc
      Nat.size (x + 1) ≤ max (Nat.size x) (Nat.size 1) + 1 := Nat.size_add_le_max _ _
      _ ≤ max (2 * n + 3) 1 + 1 := by
        exact Nat.add_le_add_right (max_le_max hsizeX (by decide)) 1
      _ ≤ 2 * n + 4 := by omega
  have hpoly : S.q₁.eval x ≤ S.q₁.eval 1 * (x + 1) ^ d := by
    have heval1 : S.q₁.eval 1 =
        ∑ i ∈ Finset.range (d + 1), S.q₁.coeff i := by
      simpa [d] using (Polynomial.eval_eq_sum_range (p := S.q₁) 1)
    calc
      S.q₁.eval x =
          ∑ i ∈ Finset.range (d + 1), S.q₁.coeff i * x ^ i :=
        by simpa [d] using (Polynomial.eval_eq_sum_range (p := S.q₁) x)
      _ ≤ ∑ i ∈ Finset.range (d + 1), S.q₁.coeff i * (x + 1) ^ d := by
        apply Finset.sum_le_sum
        intro i hi
        apply Nat.mul_le_mul_left
        have hi' : i ≤ d := by
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hbase : 1 ≤ x + 1 := by
          change Nat.succ 0 ≤ Nat.succ x
          exact Nat.succ_le_succ (Nat.zero_le x)
        exact (Nat.pow_le_pow_left (Nat.le_add_right x 1) i).trans
          (Nat.pow_le_pow_right hbase hi')
      _ = (∑ i ∈ Finset.range (d + 1), S.q₁.coeff i) * (x + 1) ^ d := by
        rw [Finset.sum_mul]
      _ = S.q₁.eval 1 * (x + 1) ^ d := by rw [heval1]
  have hsizeEval : Nat.size (S.q₁.eval x) ≤ a + d * (2 * n + 4) + 1 := by
    calc
      Nat.size (S.q₁.eval x) ≤ Nat.size (S.q₁.eval 1 * (x + 1) ^ d) :=
        Nat.size_le_size hpoly
      _ ≤ Nat.size (S.q₁.eval 1) + Nat.size ((x + 1) ^ d) :=
        Nat.size_mul_le _ _
      _ ≤ a + (d * Nat.size (x + 1) + 1) := by
        exact Nat.add_le_add_left (Nat.size_pow_le (x + 1) d) a
      _ ≤ a + d * (2 * n + 4) + 1 := by
        have hmul := Nat.mul_le_mul_left d hsizeXsucc
        omega
  have hsizeSum : Nat.size (S.q₁.eval x + P.m) ≤
      a + d * (2 * n + 4) + L + 4 := by
    calc
      Nat.size (S.q₁.eval x + P.m) ≤
          Nat.size (S.q₁.eval x) + Nat.size P.m + 1 := Nat.size_add_le _ _
      _ ≤ a + d * (2 * n + 4) + 1 + (L + 1) + 1 := by omega
      _ ≤ a + d * (2 * n + 4) + L + 4 := by omega
  have h4d : 4 * d ≤ d * n := by
    calc
      4 * d = d * 4 := by omega
      _ ≤ d * n := Nat.mul_le_mul_left d (by omega)
  have hjbound : S.jExp n s t ≤ (3 * d + 1) * n + a + 4 := by
    dsimp [SqrtSetup.jExp]
    calc
      Nat.size (S.q₁.eval (2 ^ kExp n t + P.m + 8 * L + 12) + P.m) ≤
          a + d * (2 * n + 4) + L + 4 := by
        simpa [x, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsizeSum
      _ ≤ (3 * d + 1) * n + a + 4 := by
        have hcore : 2 * (d * n) + 4 * d + L ≤ 2 * (d * n) + d * n + n := by
          omega
        calc
          a + d * (2 * n + 4) + L + 4 = a + 4 +
              (2 * (d * n) + 4 * d + L) := by ring
          _ ≤ a + 4 + (2 * (d * n) + d * n + n) := Nat.add_le_add_left hcore _
          _ = (3 * d + 1) * n + a + 4 := by ring
  have hcoeff : (3 * d + 1) * n + a + 4 ≤ (3 * d + a + 5) * n := by
    have hconst : a + 4 ≤ (a + 4) * n := by
      calc
        a + 4 = (a + 4) * 1 := by ring
        _ ≤ (a + 4) * n := Nat.mul_le_mul_left (a + 4) (by omega)
    calc
      (3 * d + 1) * n + a + 4 = (3 * d) * n + n + (a + 4) := by ring
      _ ≤ (3 * d) * n + n + (a + 4) * n := Nat.add_le_add_left hconst _
      _ = (3 * d + a + 5) * n := by ring
  have hjProd : S.jExp n s t ≤ cJ * n := by
    calc
      S.jExp n s t ≤ (3 * d + 1) * n + a + 4 := hjbound
      _ ≤ (3 * d + a + 5) * n := hcoeff
      _ ≤ cJ * n := Nat.mul_le_mul_right n (by omega)
  have hsizeJ : Nat.size (S.jExp n s t) ≤ Nat.size cJ + L := by
    calc
      Nat.size (S.jExp n s t) ≤ Nat.size (cJ * n) := Nat.size_le_size hjProd
      _ ≤ Nat.size cJ + Nat.size n := Nat.size_mul_le _ _
      _ = Nat.size cJ + L := by rw [hsizeN]
  have hsd : (Cslib.Kolmogorov.sdNat (S.jExp n s t)).length ≤ 3 * L + eJ := by
    rw [Cslib.Kolmogorov.length_sdNat]
    have hsizeSize : Nat.size (Nat.size (S.jExp n s t)) ≤
        Nat.size (S.jExp n s t) := Nat.size_le_self _
    omega
  have hsize6 : Nat.size 6 = 3 := by decide
  have hidx : P.idxWidth ≤ 3 * Nat.size P.m + 12 := by
    rw [NWParams.idxWidth.eq_1, NWParams.advInv.eq_1]
    have hpow : (P.m * P.epsInv) ^ 3 <
        2 ^ (3 * Nat.size (P.m * P.epsInv)) := by
      calc
        (P.m * P.epsInv) ^ 3 < (2 ^ Nat.size (P.m * P.epsInv)) ^ 3 :=
          Nat.pow_lt_pow_left (Nat.lt_size_self (P.m * P.epsInv)) (by decide)
        _ = 2 ^ (Nat.size (P.m * P.epsInv) * 3) := by rw [Nat.pow_mul]
        _ = 2 ^ (3 * Nat.size (P.m * P.epsInv)) := by rw [Nat.mul_comm]
    have hbound : 4 * (P.m * P.epsInv) ^ 3 <
        2 ^ (3 * Nat.size (P.m * P.epsInv) + 3) := by
      calc
        4 * (P.m * P.epsInv) ^ 3 <
            4 * 2 ^ (3 * Nat.size (P.m * P.epsInv)) :=
          Nat.mul_lt_mul_of_pos_left hpow (by decide)
        _ ≤ 8 * 2 ^ (3 * Nat.size (P.m * P.epsInv)) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (3 * Nat.size (P.m * P.epsInv) + 3) := by
          rw [Nat.pow_add]
          norm_num
          ring
    have hsize : Nat.size (4 * (P.m * P.epsInv) ^ 3) ≤
        3 * Nat.size (P.m * P.epsInv) + 3 := Nat.size_le.mpr hbound
    calc
      Nat.size (4 * (P.m * P.epsInv) ^ 3) ≤
          3 * Nat.size (P.m * P.epsInv) + 3 := hsize
      _ ≤ 3 * (Nat.size P.m + Nat.size P.epsInv) + 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.size_mul_le P.m P.epsInv)) 3
      _ = 3 * Nat.size P.m + 3 * Nat.size P.epsInv + 3 := by ring
      _ = 3 * Nat.size P.m + 12 := by simp [hPeps, hsize6]
  have hlength :
      (hProgram S.pD P (S.jExp n s t) [] pos wire idx).length + S.cN ≤
        wire.length + (15 * L + 46 + eJ + 2 * Nat.size S.pD.length +
          S.pD.length + S.cN) := by
    rw [length_hProgram]
    simp only [List.length_nil, hPeps]
    omega
  have hE' : 105 + eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN ≤ E := by
    simpa [eJ, cJ, d, a] using hE
  have hoverhead : 15 * L + 46 + eJ + 2 * Nat.size S.pD.length +
      S.pD.length + S.cN ≤ E * L := by
    have hbase : 15 * L + 46 ≤ 105 * L := by omega
    have hrest : eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN ≤
        (eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN) * L := by
      calc
        _ = (eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hLpos
    calc
      _ = (15 * L + 46) + (eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN) := by omega
      _ ≤ 105 * L + (eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN) * L :=
        Nat.add_le_add hbase hrest
      _ = (105 + eJ + 2 * Nat.size S.pD.length + S.pD.length + S.cN) * L := by ring
      _ ≤ E * L := Nat.mul_le_mul_right L hE'
  calc
    (hProgram S.pD P (S.jExp n s t) [] pos wire idx).length + S.cN ≤
        wire.length + (15 * L + 46 + eJ + 2 * Nat.size S.pD.length +
          S.pD.length + S.cN) := hlength
    _ ≤ wire.length + E * L := Nat.add_le_add_left hoverhead _
    _ ≤ (S.params n s).bitsPot + E * lg n := by
      simpa [L] using Nat.add_le_add_right hwire (E * lg n)

/-- For every polynomial `p` and natural number `x`, `p.eval x` is bounded by
`p.eval 1 * (x + 1) ^ p.natDegree`. -/
private lemma clock_polynomial_eval_le
    (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ p.eval 1 * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range' (p := p) (n := p.natDegree + 1) (by omega) x]
  calc
    (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i) ≤
        ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * (x + 1) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      calc
        x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (by omega) i
        _ ≤ (x + 1) ^ p.natDegree := by
          apply Nat.pow_le_pow_right (by omega)
          have hi' := Finset.mem_range.mp hi
          omega
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) *
          (x + 1) ^ p.natDegree := by rw [Finset.sum_mul]
    _ = p.eval 1 * (x + 1) ^ p.natDegree := by
      have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) = p.eval 1 := by
        symm
        rw [Polynomial.eval_eq_sum_range' (p := p) (n := p.natDegree + 1) (by omega) 1]
        simp
      rw [hsum]

private theorem clock_input_bound :
    ∃ Q : Polynomial ℕ, ∀ n s t, 2 ^ 20 ≤ n →
      (S.params n s).m ≤ 2 * n → t < 2 ^ n →
      2 ^ S.jExp n s t + (S.params n s).m + (S.params n s).q +
        2 ^ (S.params n s).blockLen + (S.params n s).msgLen +
        (S.params n s).epsInv + S.pD.length +
        (S.params n s).m * 2 ^ (S.params n s).blockLen ≤ Q.eval (n + t) := by
  let X : Polynomial ℕ := Polynomial.X
  let blockPoly : Polynomial ℕ :=
    Polynomial.C (2 ^ 54) * (Polynomial.C 2 * X + Polynomial.C 2) ^ 10
  let kPoly : Polynomial ℕ :=
    Polynomial.C (8 * 2 ^ 54) * (Polynomial.C 2 * X + Polynomial.C 1) *
      (Polynomial.C 2 * X + Polynomial.C 2) ^ 11
  let argPoly : Polynomial ℕ := kPoly + Polynomial.C 10 * X + Polynomial.C 20
  let uPoly : Polynomial ℕ := argPoly + Polynomial.C 1
  let qPoly : Polynomial ℕ := Polynomial.C (S.q₁.eval 1) * uPoly ^ S.q₁.natDegree
  let Q : Polynomial ℕ := Polynomial.C 2 * qPoly + Polynomial.C 9 * X +
    Polynomial.C (7 + S.pD.length) + blockPoly + Polynomial.C 2 * X * blockPoly
  refine ⟨Q, ?_⟩
  intro n s t hn hm ht
  let x := n + t
  let P := S.params n s
  have hnx : n ≤ x := by dsimp [x]; omega
  have htx : t ≤ x := by dsimp [x]; omega
  have hlg : lg n ≤ x + 1 := by
    dsimp [lg]
    calc
      Nat.log 2 n + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.log_le_self 2 n) 1
      _ ≤ x + 1 := Nat.add_le_add_right hnx 1
  have hm' : P.m ≤ 2 * x := by
    have hmn : P.m ≤ 2 * n := by simpa [P] using hm
    dsimp [x]
    omega
  have hblkpos : 1 ≤ blk n := by simp [blk, lg]
  have hq_m : P.q ≤ P.m := by
    change Nat.sqrt s + blk n ≤
      s + (Nat.sqrt s + blk n + 1) * blk n +
        S.KA * lg n * (Nat.sqrt s + 1 + lg n)
    have hmul : Nat.sqrt s + blk n + 1 ≤
        (Nat.sqrt s + blk n + 1) * blk n :=
      Nat.le_mul_of_pos_right _ hblkpos
    omega
  have hq : P.q ≤ 2 * x := hq_m.trans hm'
  have hpowblk : 2 ^ P.blockLen ≤ blockPoly.eval x := by
    have hnpoly : 2 * n + 2 ≤ 2 * x + 2 := by omega
    have h := (two_pow_blk_le n).trans
      (Nat.mul_le_mul_left (2 ^ 54) (Nat.pow_le_pow_left hnpoly 10))
    have heval : blockPoly.eval x = 2 ^ 54 * (2 * x + 2) ^ 10 := by
      simp [blockPoly, X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X]
    change 2 ^ blk n ≤ blockPoly.eval x
    rw [heval]
    exact h
  have hpowlg : 2 ^ lg n ≤ 2 * n + 2 := by
    have hn0 : n ≠ 0 := by omega
    have h := Nat.pow_log_le_self 2 hn0
    dsimp [lg]
    rw [pow_succ]
    omega
  have hpowt : 2 ^ Nat.size t ≤ 2 * t + 1 := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · exact (Turing.MultiTapeTM.two_pow_size_le_two_mul (Nat.pos_of_ne_zero ht0)).trans
        (by omega)
  have hkexpEq : 2 ^ kExp n t =
      2 ^ Nat.size t * 2 ^ blk n * 2 ^ lg n * 8 := by
    simp only [kExp, pow_add]
    norm_num
  have hkexp : 2 ^ kExp n t ≤ kPoly.eval x := by
    calc
      2 ^ kExp n t = 2 ^ Nat.size t * 2 ^ blk n * 2 ^ lg n * 8 := hkexpEq
      _ ≤ (2 * t + 1) * (2 ^ 54 * (2 * n + 2) ^ 10) *
          (2 * n + 2) * 8 := by
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul hpowt (two_pow_blk_le n)) hpowlg
        exact Nat.mul_le_mul_right 8 hprod
      _ ≤ (2 * x + 1) * (2 ^ 54 * (2 * x + 2) ^ 10) *
          (2 * x + 2) * 8 := by
        gcongr
      _ = kPoly.eval x := by
        simp [kPoly, X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X]
        ring
  have harg : 2 ^ kExp n t + P.m + 8 * lg n + 12 ≤ argPoly.eval x := by
    calc
      2 ^ kExp n t + P.m + 8 * lg n + 12 ≤
          kPoly.eval x + 2 * x + 8 * (x + 1) + 12 := by omega
      _ ≤ kPoly.eval x + 10 * x + 20 := by omega
      _ = argPoly.eval x := by
        simp [argPoly, kPoly, X, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X]
  have hu : (2 ^ kExp n t + P.m + 8 * lg n + 12) + 1 ≤ uPoly.eval x := by
    have := Nat.add_le_add_right harg 1
    simpa [uPoly, Polynomial.eval_add, Polynomial.eval_C] using this
  have hqEval := clock_polynomial_eval_le S.q₁
    (2 ^ kExp n t + P.m + 8 * lg n + 12)
  have hqPoly : S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) ≤ qPoly.eval x := by
    calc
      _ ≤ S.q₁.eval 1 *
          ((2 ^ kExp n t + P.m + 8 * lg n + 12) + 1) ^ S.q₁.natDegree := hqEval
      _ ≤ S.q₁.eval 1 * (uPoly.eval x) ^ S.q₁.natDegree := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu S.q₁.natDegree)
      _ = qPoly.eval x := by
        simp [qPoly, uPoly, Polynomial.eval_mul, Polynomial.eval_pow]
  have hmpos : 0 < P.m := by
    change 0 < s + (Nat.sqrt s + blk n + 1) * blk n +
      S.KA * lg n * (Nat.sqrt s + 1 + lg n)
    positivity
  have hpos : 0 < S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) + P.m := by
    omega
  have hsize := Turing.MultiTapeTM.two_pow_size_le_two_mul hpos
  have hj' : 2 ^ S.jExp n s t ≤
      2 * (S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) + P.m) + 1 := by
    change 2 ^ Nat.size
      (S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) + P.m) ≤ _
    calc
      _ ≤ 2 * (S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) + P.m) := hsize
      _ ≤ 2 * (S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) + P.m) + 1 := by omega
  have hj : 2 ^ S.jExp n s t ≤ 2 * qPoly.eval x + 4 * x + 1 := by
    calc
      _ ≤ 2 * (S.q₁.eval (2 ^ kExp n t + P.m + 8 * lg n + 12) + P.m) + 1 := hj'
      _ ≤ 2 * (qPoly.eval x + 2 * x) + 1 := by omega
      _ = 2 * qPoly.eval x + 4 * x + 1 := by omega
  have hmul : P.m * 2 ^ P.blockLen ≤ (2 * x) * blockPoly.eval x :=
    Nat.mul_le_mul hm' hpowblk
  have hmulQ : P.m * 2 ^ P.blockLen ≤ blockPoly.eval x * x * 2 := by
    calc
      _ ≤ (2 * x) * blockPoly.eval x := hmul
      _ = blockPoly.eval x * x * 2 := by ring
  have hmsg : P.msgLen ≤ x := by
    change n ≤ x
    exact hnx
  have heps : P.epsInv = 6 := rfl
  have hmParams : (S.params n s).m ≤ 2 * x := by simpa [P] using hm'
  have hqParams : (S.params n s).q ≤ 2 * x := by simpa [P] using hq
  have hblockParams : 2 ^ (S.params n s).blockLen ≤ blockPoly.eval x := by
    simpa [P] using hpowblk
  have hmsgParams : (S.params n s).msgLen ≤ x := by simpa [P] using hmsg
  have hepsParams : (S.params n s).epsInv ≤ 6 := by
    have h : P.epsInv ≤ 6 := by rw [heps]
    simpa [P] using h
  have hprodParams : (S.params n s).m * 2 ^ (S.params n s).blockLen ≤
      blockPoly.eval x * x * 2 := by simpa [P] using hmulQ
  have hQeval : Q.eval x =
      2 * qPoly.eval x + 9 * x + (7 + S.pD.length) +
        blockPoly.eval x + 2 * x * blockPoly.eval x := by
    simp [Q, X, Polynomial.eval_add, Polynomial.eval_mul]
  rw [hQeval]
  calc
    _ ≤ (2 * qPoly.eval x + 4 * x + 1) + 2 * x + 2 * x +
        blockPoly.eval x + x + 6 + S.pD.length + blockPoly.eval x * x * 2 := by
      gcongr
    _ = 2 * qPoly.eval x + 9 * x + (7 + S.pD.length) +
        blockPoly.eval x + 2 * x * blockPoly.eval x := by ring

/-- Acceptance in the main branch yields a witness for the verifier's test: a position, list index,
and reconstruction program that prints the instance string. -/
private theorem main_acceptance_witness
    (i : Cslib.Kolmogorov.MINKT.Instance) (coins : List Bool)
    (hmain : S.mainAccepts i coins = true) :
    let P := S.params i.string.length i.size
    let j := S.jExp i.string.length i.size i.time
    ∃ ρ < 18 * P.m, ∃ pos < P.m, ∃ idx < 4 * P.advInv ^ 3,
      let b := (coins.drop (ρ * (P.seedLen + 1 + P.m))).take (P.seedLen + 1 + P.m)
      nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
        (bitsFixed (Nat.size P.m) pos ++
          wireList P i.string pos (b.take P.seedLen) (b.getD P.seedLen false)
            (b.drop (P.seedLen + 1)) ++ bitsFixed P.idxWidth idx) = i.string := by
  classical
  let P := S.params i.string.length i.size
  let j := S.jExp i.string.length i.size i.time
  dsimp [mainAccepts] at hmain
  obtain ⟨ρ, hρ, hposAny⟩ := List.any_eq_true.mp hmain
  have hρ' : ρ < 18 * P.m := List.mem_range.mp hρ
  obtain ⟨pos, hpos, hidxAny⟩ := List.any_eq_true.mp hposAny
  have hpos' : pos < P.m := List.mem_range.mp hpos
  obtain ⟨idx, hidx, hcoreB⟩ := List.any_eq_true.mp hidxAny
  have hidx' : idx < 4 * P.advInv ^ 3 := List.mem_range.mp hidx
  let b := (coins.drop (ρ * (P.seedLen + 1 + P.m))).take (P.seedLen + 1 + P.m)
  have hcore : nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
      (bitsFixed (Nat.size P.m) pos ++ wireList P i.string pos (b.take P.seedLen)
        (b.getD P.seedLen false) (b.drop (P.seedLen + 1)) ++ bitsFixed P.idxWidth idx) =
      i.string := by
    change (nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
        (bitsFixed (Nat.size P.m) pos ++ wireList P i.string pos
          (((coins.drop (ρ * (P.seedLen + 1 + P.m))).take (P.seedLen + 1 + P.m)).take P.seedLen)
          (((coins.drop (ρ * (P.seedLen + 1 + P.m))).take (P.seedLen + 1 + P.m)).getD
            P.seedLen false)
          (((coins.drop (ρ * (P.seedLen + 1 + P.m))).take (P.seedLen + 1 + P.m)).drop
            (P.seedLen + 1)) ++ bitsFixed P.idxWidth idx) == i.string) = true at hcoreB
    simpa only [beq_iff_eq] using hcoreB
  exact ⟨ρ, hρ', pos, hpos', idx, hidx', hcore⟩

/-- The saved compression bound transfers to the core description used for soundness.
bound for the decoder core to the string it reconstructs. -/
private theorem core_description_bound
    (P : NWParams) (j pos idx : ℕ) (wire x : List Bool)
    (hcore : nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
      (bitsFixed (Nat.size P.m) pos ++ wire ++ bitsFixed P.idxWidth idx) = x) :
    timeBoundedAt
        (S.pTN.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
          S.pD.length + wire.length)) x ≤
      ((hProgram S.pD P j [] pos wire idx).length + S.cN : ℕ∞) := by
  rw [← hcore]
  exact S.hN S.pD P j [] pos wire idx

-- This bound nests polynomial clock estimates and exceeds the default heartbeat budget.
set_option maxHeartbeats 200000 in
-- The soundness estimate composes polynomial clocks with description-length bounds.
/-- For suitable `C` and `p` (with `p x ≥ x + 1`), the verifier rejects every no-instance of
`GapMINKT (sqrtGap C) (t + p (n + t))`, for every coin word. -/
theorem exists_rpVerifier_sound :
    ∃ (C : ℕ) (p : Polynomial ℕ), (∀ x : ℕ, x + 1 ≤ p.eval x) ∧
      ∀ (i : Cslib.Kolmogorov.MINKT.Instance) (coins : List Bool),
        i ∈ (Cslib.Kolmogorov.GapMINKT (sqrtGap C)
          (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
          (fun _ _ => Nat.le_add_right _ _)).no →
        S.rpVerifier (i, coins) = false := by
  obtain ⟨Q, hQ⟩ := S.clock_input_bound
  let E := 105 + (3 * (Nat.size
    (3 * S.q₁.natDegree + Nat.size (S.q₁.eval 1) + 6) + 1) + 1) +
      2 * Nat.size S.pD.length + S.pD.length + S.cN
  let C := 129 * (4097 + S.KA) + E
  let p := Polynomial.X + Polynomial.C 1 + S.pTN.comp Q
  have hp : ∀ x : ℕ, x + 1 ≤ p.eval x := by
    intro x
    simp [p, Polynomial.eval_add, Polynomial.eval_X]
  refine ⟨C, p, hp, ?_⟩
  intro i coins hi
  have hno : (sqrtGap C i.string.length i.size : ℕ∞) <
      timeBoundedAt (i.time + p.eval (i.string.length + i.time)) i.string := by
    have hi' : i ∈ Cslib.Kolmogorov.GapMINKT.noSet (sqrtGap C)
        (fun n t => t + p.eval (n + t)) := by
      simpa only [Cslib.Kolmogorov.GapMINKT.no_eq] using hi
    exact Cslib.Kolmogorov.GapMINKT.mem_noSet_iff.mp hi'
  cases hresult : S.rpVerifier (i, coins) with
  | false => rfl
  | true =>
    exfalso
    let n := i.string.length
    let s := i.size
    let t := i.time
    by_cases hsize : n + Cslib.Kolmogorov.copyOverhead ≤ s
    · have htime : n + 1 ≤ t + p.eval (n + t) := by
        have hdom := hp (n + t)
        omega
      have hK := Cslib.Kolmogorov.timeBoundedAt_le_length_add htime
      have hle : timeBoundedAt (t + p.eval (n + t)) i.string ≤
          (sqrtGap C n s : ℕ∞) := by
        calc
          timeBoundedAt (t + p.eval (n + t)) i.string ≤
              (n + Cslib.Kolmogorov.copyOverhead : ℕ) := hK
          _ ≤ (s : ℕ∞) := Nat.cast_le.mpr hsize
          _ ≤ (sqrtGap C n s : ℕ∞) := Nat.cast_le.mpr (le_sqrtGap C n s)
      exact (not_lt_of_ge hle hno)
    · by_cases hearly : 2 ^ n ≤ t ∨ n < S.n₁
      · have hsmall : s + 1 ≤ n + Cslib.Kolmogorov.copyOverhead := by omega
        have hbudget : 2 ^ (s + 1) ≤
            2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (t + 1) := by
          rcases hearly with ht | hn₁
          · have hpow : 2 ^ (s + 1) ≤ 2 ^ (n + Cslib.Kolmogorov.copyOverhead) := by
              gcongr
            calc
              2 ^ (s + 1) ≤ 2 ^ (n + Cslib.Kolmogorov.copyOverhead) := hpow
              _ = 2 ^ Cslib.Kolmogorov.copyOverhead * 2 ^ n := by
                rw [Nat.pow_add]
                ring
              _ ≤ 2 ^ Cslib.Kolmogorov.copyOverhead * (t + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (t + 1) := by
                gcongr
                omega
          · have hexp : s + 1 ≤ Cslib.Kolmogorov.copyOverhead + S.n₁ + 1 := by omega
            calc
              2 ^ (s + 1) ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) := by gcongr
              _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (t + 1) :=
                Nat.le_mul_of_pos_right _ (by omega)
        have hsearch : minktSearch i
            (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (t + 1)) = true := by
          simpa [rpVerifier, hsize, hearly, n, s, t] using hresult
        have hmem : i ∈ Cslib.Kolmogorov.MINKT :=
          (minktSearch_eq_true_iff hbudget).mp hsearch
        have hK : timeBoundedAt (t + p.eval (n + t)) i.string ≤ (s : ℕ∞) := by
          calc
            timeBoundedAt (t + p.eval (n + t)) i.string ≤ timeBoundedAt t i.string :=
              timeBoundedAt_anti (Nat.le_add_right _ _)
            _ ≤ (s : ℕ∞) := Cslib.Kolmogorov.MINKT.mem_iff.mp hmem
        exact (not_lt_of_ge (hK.trans (Nat.cast_le.mpr (le_sqrtGap C n s))) hno)
      · have hlarge : 2 ^ 20 ≤ n := by
          have hn₁ : S.n₁ ≤ n := by omega
          exact S.hn₁.1.trans hn₁
        have ht : t < 2 ^ n := by omega
        have hsmaller : s < n + Cslib.Kolmogorov.copyOverhead := by omega
        have hm : (S.params n s).m ≤ 2 * n :=
          (S.hn₁.2.2 n s (by omega) (by omega)).1
        have hmpos : 0 < (S.params n s).m := by
          have hblk : 0 < blk n := by
            simp [blk, lg]
          dsimp [SqrtSetup.params, params, sqrtParams]
          positivity
        have hP : (S.params n s).Valid := by
          apply valid_of_le (P := S.params n s) (n := n) (by omega) rfl rfl
          · omega
          · omega
          · simp [SqrtSetup.params, params, sqrtParams]
          · simp [SqrtSetup.params, params, sqrtParams]
        rcases hP.bounds with ⟨_, _, _, _, _, _, _, _, _, _, _, hbitsPot⟩
        have hmain : S.mainAccepts i coins = true := by
          simpa [rpVerifier, hsize, hearly, n, s, t] using hresult
        obtain ⟨ρ, hρ, pos, hpos, idx, hidx, hcore⟩ :=
          S.main_acceptance_witness i coins hmain
        let P := S.params n s
        let j := S.jExp n s t
        let R := P.seedLen + 1 + P.m
        let b := (coins.drop (ρ * R)).take R
        let wire := wireList P i.string pos (b.take P.seedLen) (b.getD P.seedLen false)
          (b.drop (P.seedLen + 1))
        have hwire : wire.length = wireLen P pos := by
          dsimp [wire, b, R, P]
          exact length_wireList (S.params n s) i.string hpos _ _ _
        have hwirePot : wire.length ≤ P.bitsPot := by
          rw [hwire, wireLen_eq P hP ⟨pos, hpos⟩]
          exact reconstructionBits_weakDesign_le P hP ⟨pos, hpos⟩
        have hwireExp : wire.length ≤ P.m * 2 ^ P.blockLen := by
          exact hwirePot.trans hbitsPot
        have hshort := S.short_description_bound n s t pos E wire idx
          hlarge hm ht hwirePot (by rfl)
        have hdesc : (hProgram S.pD P j [] pos wire idx).length + S.cN ≤
            sqrtGap C n s := by
          calc
            (hProgram S.pD P j [] pos wire idx).length + S.cN ≤
                P.bitsPot + E * lg n := hshort
            _ = (sqrtParams S.KA n s).bitsPot + E * lg n := rfl
            _ ≤ sqrtGap C n s := by
              simpa [C] using sqrtParams_length S.KA E n s
        have hsum' : 2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
              S.pD.length + P.m * 2 ^ P.blockLen ≤ Q.eval (n + t) := by
          simpa [P, j] using hQ n s t hlarge hm ht
        have hsum : 2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
              S.pD.length + wire.length ≤ Q.eval (n + t) := by
          calc
            _ ≤ 2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
                S.pD.length + P.m * 2 ^ P.blockLen := by omega
            _ ≤ Q.eval (n + t) := hsum'
        have hclock : S.pTN.eval
              (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
                S.pD.length + wire.length) ≤ p.eval (n + t) := by
          have hmono := eval_mono_nat S.pTN hsum
          have hpoly : S.pTN.eval (Q.eval (n + t)) ≤ p.eval (n + t) := by
            simp [p]
          exact hmono.trans hpoly
        have hcompression : timeBoundedAt
              (S.pTN.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
                S.pD.length + wire.length)) i.string ≤
            ((hProgram S.pD P j [] pos wire idx).length + S.cN : ℕ∞) := by
          exact S.core_description_bound P j pos idx wire i.string hcore
        have hfinal : timeBoundedAt (t + p.eval (n + t)) i.string ≤
            (sqrtGap C n s : ℕ∞) := by
          calc
            timeBoundedAt (t + p.eval (n + t)) i.string ≤
                timeBoundedAt
                  (S.pTN.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv +
                    S.pD.length + wire.length)) i.string :=
              timeBoundedAt_anti (by omega)
            _ ≤ ((hProgram S.pD P j [] pos wire idx).length + S.cN : ℕ∞) := hcompression
            _ ≤ (sqrtGap C n s : ℕ∞) := Nat.cast_le.mpr hdesc
        exact (not_lt_of_ge hfinal hno)

end SqrtSetup

private theorem generator_clock_exponent_dominates {m : ℕ}
    (hm : 21 ≤ m) : 11 * m + 57 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      calc
        11 * (m + 1) + 57 ≤ 2 * (11 * m + 57) := by omega
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ m := by
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ]
          exact Nat.mul_comm _ _

/-- In the main case, every output of the
Nisan–Wigderson generator on the string `x` of a yes-instance is rejected by the dense test at the
clock `2 ^ j` (`j = S.jExp n s t`): it has `K^{2^j}`-complexity below the threshold `r m`
(`S.hq₁`, `sqrtParams_avoid`, `S.hn₁`, `hT.random`). -/
private theorem SqrtSetup.generator_avoids_test
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T)
    (i : Cslib.Kolmogorov.MINKT.Instance) (hi : i ∈ Cslib.Kolmogorov.MINKT)
    (hn : S.n₁ ≤ i.string.length)
    (hs : i.size < i.string.length + Cslib.Kolmogorov.copyOverhead)
    (ht : i.time < 2 ^ i.string.length) :
    ∀ z : Fin (S.params i.string.length i.size).seedLen → Bool,
      T (2 ^ S.jExp i.string.length i.size i.time,
        nwOut (S.params i.string.length i.size) i.string (List.ofFn z)) = false := by
  classical
  intro z
  obtain ⟨d₀, hd₀, hrun⟩ :=
    Cslib.Kolmogorov.MINKT.mem_iff_exists_universalTMRunFor.mp hi
  let n := i.string.length
  let s := i.size
  let P := S.params n s
  let L := lg n
  let kk := kExp n i.time
  let j := S.jExp n s i.time
  have hn20 : 2 ^ 20 ≤ n := by
    dsimp [n]
    exact S.hn₁.1.trans hn
  have hcopy : Cslib.Kolmogorov.copyOverhead ≤ n := by
    exact S.hn₁.2.1.trans hn
  have hsle : s ≤ n + Cslib.Kolmogorov.copyOverhead := by
    dsimp [s, n] at hs ⊢
    omega
  have hs2n : s ≤ 2 * n := by omega
  have hmP : P.m ≤ 2 * n := by
    exact (S.hn₁.2.2 n s hn hsle).1
  have hlarge := S.hn₁.2.2 n s hn hsle
  have hLpos : 1 ≤ L := by simp [L, lg]
  have hL20 : 21 ≤ L := by
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn20
    dsimp [L, lg]
    omega
  have hlogN : n < 2 ^ L := by
    simpa [L, lg] using (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
  have hpowL : 2 ^ (L - 1) ≤ n := by
    simpa [L, lg] using (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hlinear : 11 * L + 57 ≤ n :=
    (generator_clock_exponent_dominates hL20).trans hpowL
  have hblk : blk n = 10 * L + 54 := by simp [blk, L, lg]
  have hblkN : blk n ≤ n := by rw [hblk]; omega
  have hsqrt : Nat.sqrt s ≤ n := by
    calc
      Nat.sqrt s ≤ Nat.sqrt (2 * n) := Nat.sqrt_le_sqrt hs2n
      _ ≤ Nat.sqrt (n * n) := Nat.sqrt_le_sqrt (by nlinarith)
      _ = n := Nat.sqrt_eq n
  have hq : P.q ≤ 2 * n := by
    dsimp [P, SqrtSetup.params, SqrtSetup.KA, sqrtParams]
    omega
  have hblP : P.blockLen ≤ 2 * n := by
    dsimp [P, SqrtSetup.params, SqrtSetup.KA, sqrtParams]
    omega
  have hmsg : P.msgLen ≤ 2 * n := by
    dsimp [P, SqrtSetup.params, SqrtSetup.KA, sqrtParams]
    omega
  have h2n : 2 * n < 2 ^ (L + 1) := by
    calc
      2 * n < 2 * 2 ^ L := Nat.mul_lt_mul_of_pos_left hlogN (by norm_num)
      _ = 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  have hsize_le : ∀ a : ℕ, a ≤ 2 * n → Nat.size a ≤ L + 1 := by
    intro a ha
    exact Nat.size_le.2 (ha.trans_lt h2n)
  have hseedle : s + P.seedLen ≤ P.m := by
    rw [NWParams.seedLen.eq_1]
    dsimp [P, SqrtSetup.params, SqrtSetup.KA, sqrtParams]
    omega
  have hdesc : (nwOutDesc P (List.ofFn z) d₀).length ≤ s + P.seedLen + 8 * L + 12 := by
    rw [length_nwOutDesc]
    have hz : (List.ofFn z).length = P.seedLen := by simp [P, n, s]
    have hmSize : Nat.size P.m ≤ L + 1 := hsize_le P.m hmP
    have hqSize : Nat.size P.q ≤ L + 1 := hsize_le P.q hq
    have hblSize : Nat.size P.blockLen ≤ L + 1 := hsize_le P.blockLen hblP
    have hmsgSize : Nat.size P.msgLen ≤ L + 1 := hsize_le P.msgLen hmsg
    rw [hz]
    have hd₀' : d₀.length ≤ s := by simpa [s] using hd₀
    omega
  have hkkbound : kk ≤ 2 * n := by
    have hsizeTime : Nat.size i.time ≤ n := Nat.size_le.2 (by simpa [n] using ht)
    have hkk' : kk ≤ n + (11 * L + 57) := by
      dsimp [kk, kExp]
      rw [hblk]
      omega
    omega
  have hsdlen : (Cslib.Kolmogorov.sdNat kk).length ≤ 3 * L + 4 := by
    rw [Cslib.Kolmogorov.length_sdNat]
    have hsizekk : Nat.size kk ≤ L + 1 := Nat.size_le.2 (hkkbound.trans_lt h2n)
    have hsizeSize : Nat.size (Nat.size kk) ≤ Nat.size kk := Nat.size_le_self _
    omega
  have hdescClock : (nwOutDesc P (List.ofFn z) d₀).length ≤ P.m + 8 * L + 12 := by
    omega
  have hclock : S.q₁.eval (2 ^ kk + (nwOutDesc P (List.ofFn z) d₀).length) ≤ 2 ^ j := by
    have harg : 2 ^ kk + (nwOutDesc P (List.ofFn z) d₀).length ≤
        2 ^ kk + P.m + 8 * L + 12 := by omega
    have hmono := eval_mono_nat S.q₁ harg
    have hsize := Nat.lt_size_self (S.q₁.eval (2 ^ kk + P.m + 8 * L + 12) + P.m)
    have hstrict : S.q₁.eval (2 ^ kk + P.m + 8 * L + 12) + P.m < 2 ^ j := by
      simpa [j, SqrtSetup.jExp, P, n, s, L, kk, kExp] using hsize
    exact hmono.trans (by omega)
  have htime : i.time ≤ 2 ^ kk := by
    have hsizeTime : Nat.size i.time ≤ kk := by dsimp [kk, kExp]; omega
    exact (Nat.lt_size_self i.time).le.trans
      (Nat.pow_le_pow_right (by norm_num) hsizeTime)
  have hLkk : L + 3 ≤ kk := by dsimp [kk, kExp]; omega
  have hparams : i.time ≤ 2 ^ kk ∧ P.msgLen ≤ 2 ^ kk ∧ P.q ≤ 2 ^ kk ∧
      P.m ≤ 2 ^ kk ∧ 2 ^ P.blockLen ≤ 2 ^ kk := by
    have hpowL : 2 ^ (L + 2) ≤ 2 ^ kk :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpowL' : 2 ^ (L + 1) ≤ 2 ^ (L + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmsg' : P.msgLen ≤ 2 ^ kk := by
      change n ≤ 2 ^ kk
      exact hlogN.le.trans
        ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpowL)
    have hq' : P.q ≤ 2 ^ kk := by
      exact hq.trans (h2n.le.trans (hpowL'.trans hpowL))
    have hm' : P.m ≤ 2 ^ kk := by
      exact hmP.trans (h2n.le.trans (hpowL'.trans hpowL))
    have hbl' : 2 ^ P.blockLen ≤ 2 ^ kk := by
      exact Nat.pow_le_pow_right (by norm_num) (by
        dsimp [P, SqrtSetup.params, sqrtParams]
        dsimp [kk, kExp]
        omega)
    exact ⟨htime, hmsg', hq', hm', hbl'⟩
  have hzlen : (List.ofFn z).length = P.seedLen := by simp [P, n, s]
  have hqbound := S.hq₁ P i.string (List.ofFn z) d₀ i.time kk hrun
    hparams.1 hparams.2.1 hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 hzlen
  have hbound : Cslib.Kolmogorov.timeBoundedAt (2 ^ j)
      (nwOut P i.string (List.ofFn z)) ≤
        (((Cslib.Kolmogorov.sdNat kk).length +
          (nwOutDesc P (List.ofFn z) d₀).length + S.cD : ℕ) : ℕ∞) := by
    exact (Cslib.Kolmogorov.timeBoundedAt_anti hclock).trans hqbound
  have hmargin : 11 * L + 16 + S.cD ≤ (30 + S.cD) * L := by
    have hconst : 11 * L + 16 ≤ 30 * L := by omega
    have hcD : S.cD ≤ S.cD * L := Nat.le_mul_of_pos_right _ hLpos
    calc
      11 * L + 16 + S.cD ≤ 30 * L + S.cD * L := Nat.add_le_add hconst hcD
      _ = (30 + S.cD) * L := by ring
  have hcost : (Cslib.Kolmogorov.sdNat kk).length +
      (nwOutDesc P (List.ofFn z) d₀).length + S.cD ≤
        s + P.seedLen + (30 + S.cD) * L := by
    calc
      _ ≤ (3 * L + 4) + (s + P.seedLen + 8 * L + 12) + S.cD :=
        Nat.add_le_add_right (Nat.add_le_add hsdlen hdesc) S.cD
      _ = s + P.seedLen + (11 * L + 16 + S.cD) := by omega
      _ ≤ s + P.seedLen + (30 + S.cD) * L := Nat.add_le_add_left hmargin _
  have hbound' : Cslib.Kolmogorov.timeBoundedAt (2 ^ j)
      (nwOut P i.string (List.ofFn z)) ≤
        ((s + P.seedLen + (30 + S.cD) * L : ℕ) : ℕ∞) :=
    hbound.trans (by exact_mod_cast hcost)
  have havoid : s + P.seedLen + (30 + S.cD) * L <
      P.m - c * (Nat.sqrt P.m * Nat.log 2 P.m) := by
    simpa [P, SqrtSetup.params, SqrtSetup.KA, n, s, L] using
      (sqrtParams_avoid c (30 + S.cD) (n := n) (s := s)
        (by omega : 1 ≤ n) hmP)
  have hthreshold : P.m - c * (Nat.sqrt P.m * Nat.log 2 P.m) ≤ r P.m :=
    (hlarge.2 P.m le_rfl).1
  have hsmall : Cslib.Kolmogorov.timeBoundedAt (2 ^ j)
      (nwOut P i.string (List.ofFn z)) < (r P.m : ℕ∞) := by
    calc
      _ ≤ ((s + P.seedLen + (30 + S.cD) * L : ℕ) : ℕ∞) := hbound'
      _ < ((P.m - c * (Nat.sqrt P.m * Nat.log 2 P.m) : ℕ) : ℕ∞) := by
        exact_mod_cast havoid
      _ ≤ (r P.m : ℕ∞) := by exact_mod_cast hthreshold
  cases hval : T (2 ^ j, nwOut P i.string (List.ofFn z)) with
  | false => rfl
  | true =>
      have hrandom := hT.random (2 ^ j) (nwOut P i.string (List.ofFn z)) hval
      have hrandom' : (r P.m : ℕ∞) ≤
          Cslib.Kolmogorov.timeBoundedAt (2 ^ j) (nwOut P i.string (List.ofFn z)) := by
        simpa [nwOut] using hrandom
      exact (not_le_of_gt hsmall hrandom').elim

/-- Avoidance of the test by the generator at the selected clock
`2 ^ j`, then the core's test `y ↦ !T (2^j, y)` has advantage `≥ 1/3` (`S.hpD`, the density in
`S.hn₁`, `toReal_realExperiment_sub_toReal_idealExperiment_not`), so at least a `1/(6m)` fraction of
the trials is good (`div_two_mul_le_dens_goodTrials`, `advInv = 6 m`), and for each good trial
`nwCoreFn_spec` and `wireList_eq_trialWire` give an index at which the decoder core returns `x`. -/
private theorem SqrtSetup.good_trials_exist
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (_hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T)
    (i : Cslib.Kolmogorov.MINKT.Instance)
    (hn : S.n₁ ≤ i.string.length)
    (hs : i.size < i.string.length + Cslib.Kolmogorov.copyOverhead)
    (_ht : i.time < 2 ^ i.string.length)
    (havoid : ∀ z : Fin (S.params i.string.length i.size).seedLen → Bool,
      T (2 ^ S.jExp i.string.length i.size i.time,
        nwOut (S.params i.string.length i.size) i.string (List.ofFn z)) = false) :
    let P := S.params i.string.length i.size
    let j := S.jExp i.string.length i.size i.time
    ∃ G : Finset (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m),
      Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) ≤ 6 * P.m * G.card ∧
      ∀ t ∈ G, ∃ idx < 4 * P.advInv ^ 3,
        nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
          (bitsFixed (Nat.size P.m) t.pos ++
            wireList P i.string t.pos (List.ofFn t.seed) t.bit (List.ofFn t.pad) ++
            bitsFixed P.idxWidth idx) = i.string := by
  classical
  let P := S.params i.string.length i.size
  let j := S.jExp i.string.length i.size i.time
  change ∃ G : Finset (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m),
      Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) ≤ 6 * P.m * G.card ∧
      ∀ t ∈ G, ∃ idx < 4 * P.advInv ^ 3,
        nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
          (bitsFixed (Nat.size P.m) t.pos ++
            wireList P i.string t.pos (List.ofFn t.seed) t.bit (List.ofFn t.pad) ++
            bitsFixed P.idxWidth idx) = i.string
  have hparams := S.hn₁.2.2 i.string.length i.size hn (by omega)
  have hmle : P.m ≤ 2 * i.string.length := by
    simpa [P, SqrtSetup.params, SqrtSetup.KA] using hparams.1
  have hmpos : 0 < P.m := by
    have hblk : 0 < blk i.string.length := by
      unfold blk
      omega
    change 0 < i.size + (Nat.sqrt i.size + blk i.string.length + 1) * blk i.string.length +
      S.KA * lg i.string.length * (Nat.sqrt i.size + 1 + lg i.string.length)
    positivity
  have hP : P.Valid := by
    apply valid_of_le (P := P) (n := i.string.length)
    · omega
    · simp [P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams]
    · simp [P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams]
    · omega
    · omega
    · simp [P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams]
    · simp [P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams]
  have hmPow : P.m ≤ 2 ^ j := by
    dsimp [j, SqrtSetup.jExp]
    have hsize := Nat.lt_size_self
      (S.q₁.eval (2 ^ kExp i.string.length i.time +
        (S.params i.string.length i.size).m + 8 * lg i.string.length + 12) +
        (S.params i.string.length i.size).m)
    have hPmeq : P.m = (S.params i.string.length i.size).m := rfl
    rw [hPmeq]
    omega
  have hx : i.string.length = P.msgLen := by
    simp [P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams]
  let D := weakDesign P hP
  let f := codeFn P i.string
  let gen := Cslib.Crypto.PRG.NisanWigderson.generator D f
  let origTest : (Fin P.m → Bool) → Bool := fun y => T (2 ^ j, List.ofFn y)
  let test : (Fin P.m → Bool) → Bool := fun y =>
    evalDetTest S.pD (testAux (2 ^ j) []) (S.e.eval (2 * 2 ^ j)) (List.ofFn y) != true
  have hcompute (y : Fin P.m → Bool) :
      evalDetTest S.pD (testAux (2 ^ j) []) (S.e.eval (2 * 2 ^ j)) (List.ofFn y) =
        T (2 ^ j, List.ofFn y) := by
    apply S.hpD
    apply eval_mono_nat
    simp
    omega
  have htest : test = fun y => !origTest y := by
    funext y
    simp [test, origTest, hcompute y]
  have havoidGen (z : Fin P.seedLen → Bool) : origTest (gen z) = false := by
    dsimp [origTest, gen]
    rw [← Cslib.Kolmogorov.NW.nwOut_eq_generator P hP i.string hx z]
    exact havoid z
  have hdense : (1 / 3 : ℝ) ≤
      ((Finset.univ.filter fun y : Fin P.m → Bool => origTest y = true).dens : ℝ) := by
    have hd := ((S.hn₁.2.2 i.string.length i.size hn (by omega)).2 P.m
      (by simp [P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams])).2 (2 ^ j)
    simpa [origTest] using hd
  have hadvEq :=
    Cslib.Crypto.PRG.Generator.toReal_realExperiment_sub_toReal_idealExperiment_not gen
      havoidGen
  have htestPMF : (fun y => PMF.pure (test y)) =
      (fun y => PMF.pure (!origTest y)) := by
    funext y
    simp [htest]
  rw [← htestPMF] at hadvEq
  have hadv : (1 / 3 : ℝ) ≤
      (gen.realExperiment (fun y => PMF.pure (test y)) true).toReal -
        (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal := by
    calc
      (1 / 3 : ℝ) ≤
          ((Finset.univ.filter fun y : Fin P.m → Bool => origTest y = true).dens : ℝ) := hdense
      _ = (gen.realExperiment (fun y => PMF.pure (test y)) true).toReal -
          (Cslib.Crypto.PRG.Generator.idealExperiment (fun y => PMF.pure (test y)) true).toReal :=
        hadvEq.symm
  let G := Cslib.Crypto.PRG.NisanWigderson.goodTrials D f test
    (1 / 2 + (1 / 3 : ℝ) / (2 * (P.m : ℝ)))
  have hgoodDensity := Cslib.Crypto.PRG.NisanWigderson.div_two_mul_le_dens_goodTrials
    D f test hmpos (ε := (1 / 3 : ℝ)) (by norm_num) hadv
  have hcoeff : (1 / 3 : ℝ) / (2 * (P.m : ℝ)) = 1 / (6 * (P.m : ℝ)) := by
    field_simp
    ring
  have hGdens : (1 / (6 * (P.m : ℝ))) ≤ (G.dens : ℝ) := by
    rw [← hcoeff]
    simpa [G] using hgoodDensity
  let : NeZero P.m := ⟨hmpos.ne'⟩
  have hGcard : Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) ≤
      6 * P.m * G.card := by
    rw [Finset.nnratCast_dens] at hGdens
    have hcardPos : (0 : ℝ) <
        (Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) : ℝ) := by
      positivity
    have hmR : (0 : ℝ) < 6 * (P.m : ℝ) := by positivity
    have hscaled : (Fintype.card
        (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) : ℝ) /
          (6 * (P.m : ℝ)) ≤ (G.card : ℝ) := by
      have h := (le_div_iff₀ hcardPos).1 hGdens
      calc
        _ = (1 / (6 * (P.m : ℝ))) *
            (Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) : ℝ) := by ring
        _ ≤ (G.card : ℝ) := h
    have hscaled' := (div_le_iff₀ hmR).1 hscaled
    exact_mod_cast (by nlinarith [hscaled'] :
      (Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial P.seedLen P.m) : ℝ) ≤
        6 * (P.m : ℝ) * (G.card : ℝ))
  have hadvInv : (P.advInv : ℝ) = 6 * (P.m : ℝ) := by
    have hnat : P.advInv = 6 * P.m := by
      simp only [NWParams.advInv.eq_1, P, SqrtSetup.params, SqrtSetup.KA, params, sqrtParams]
      omega
    exact_mod_cast hnat
  have hthreshold : 1 / (P.advInv : ℝ) = (1 / 3 : ℝ) / (2 * (P.m : ℝ)) := by
    rw [hadvInv]
    exact hcoeff.symm
  refine ⟨G, hGcard, ?_⟩
  intro t ht
  have hmem : t ∈ Cslib.Crypto.PRG.NisanWigderson.goodTrials D f test
      (1 / 2 + (1 / 3 : ℝ) / (2 * (P.m : ℝ))) := by
    simpa [G] using ht
  have hgood :=
    (Cslib.Crypto.PRG.NisanWigderson.mem_goodTrials D f test).mp hmem
  have hcoreAgree : (1 / 2 + 1 / (P.advInv : ℝ)) ≤
      (Cslib.Crypto.PRG.NisanWigderson.trialAgreement D f test t : ℝ) := by
    rw [hthreshold]
    exact hgood
  obtain ⟨idx, hidx, hdecode⟩ := Cslib.Kolmogorov.NW.nwCoreFn_spec hP hx
    (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) []) t hcoreAgree
  refine ⟨idx, hidx, ?_⟩
  rw [wireList_eq_trialWire P hP i.string t]
  exact hdecode

/-- A set `G` of trials of density at least
`1 / L` (and `0 < m`) gives a set of coin blocks `b` of length `ℓ + 1 + m` (seed, bit, padding) of
density at least `1 / L`, such that each block in it reads as a trial in `G` (`Trial.equivProd`,
`#G ≤ m · #{blocks}`). -/
private theorem good_trials_give_many_blocks {ℓ m : ℕ} (hm : 0 < m) (N L : ℕ)
    (F : ℕ → List Bool → Bool → List Bool → ℕ → Prop)
    (G : Finset (Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m))
    (hG : Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) ≤ L * G.card)
    (hF : ∀ t ∈ G, ∃ idx < N, F t.pos (List.ofFn t.seed) t.bit (List.ofFn t.pad) idx) :
    ∃ Gb : List Bool → Bool,
      2 ^ (ℓ + 1 + m) ≤ L * (Finset.univ.filter fun β : Fin (ℓ + 1 + m) → Bool =>
        Gb (List.ofFn β) = true).card ∧
      ∀ b : List Bool, b.length = ℓ + 1 + m → Gb b = true →
        ∃ pos < m, ∃ idx < N, F pos (b.take ℓ) (b.getD ℓ false) (b.drop (ℓ + 1)) idx := by
  classical
  let Gb : List Bool → Bool := fun b =>
    decide (∃ pos < m, ∃ idx < N, F pos (b.take ℓ) (b.getD ℓ false) (b.drop (ℓ + 1)) idx)
  let B : Finset (Fin (ℓ + 1 + m) → Bool) :=
    Finset.univ.filter fun β => Gb (List.ofFn β) = true
  let block : Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m → Fin (ℓ + 1 + m) → Bool :=
    fun t => Fin.append (Fin.append t.seed (fun _ : Fin 1 => t.bit)) t.pad
  have hblock (t : Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) :
      List.ofFn (block t) = List.ofFn t.seed ++ [t.bit] ++ List.ofFn t.pad := by
    dsimp [block]
    rw [List.ofFn_fin_append, List.ofFn_fin_append]
    simp
  have htake (t : Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) :
      (List.ofFn (block t)).take ℓ = List.ofFn t.seed := by
    rw [hblock, List.append_assoc, List.take_left' (by simp)]
  have hbit (t : Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) :
      (List.ofFn (block t)).getD ℓ false = t.bit := by
    rw [hblock, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp [List.length_ofFn])]
    simp
  have hdrop (t : Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) :
      (List.ofFn (block t)).drop (ℓ + 1) = List.ofFn t.pad := by
    rw [hblock, List.drop_append_of_le_length (by simp [List.length_ofFn])]
    simp [List.length_ofFn]
  let enc : Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m →
      Fin m × (Fin (ℓ + 1 + m) → Bool) := fun t => (t.pos, block t)
  have henc_inj : Function.Injective enc := by
    intro t u h
    change (t.pos, block t) = (u.pos, block u) at h
    have hpos : t.pos = u.pos := congrArg Prod.fst h
    have hblock' : block t = block u := congrArg Prod.snd h
    have hparts : (Fin.append t.seed (fun _ : Fin 1 => t.bit), t.pad) =
        (Fin.append u.seed (fun _ : Fin 1 => u.bit), u.pad) := by
      exact (Fin.appendEquiv (α := Bool) (ℓ + 1) m).injective hblock'
    have hpad : t.pad = u.pad := congrArg Prod.snd hparts
    have hparts' : (t.seed, fun _ : Fin 1 => t.bit) =
        (u.seed, fun _ : Fin 1 => u.bit) := by
      exact (Fin.appendEquiv (α := Bool) ℓ 1).injective (congrArg Prod.fst hparts)
    have hseed : t.seed = u.seed := congrArg Prod.fst hparts'
    have hbit' : (fun _ : Fin 1 => t.bit) = (fun _ : Fin 1 => u.bit) :=
      congrArg Prod.snd hparts'
    have hbit : t.bit = u.bit := by
      have h := congrArg (fun f : Fin 1 → Bool => f 0) hbit'
      simpa using h
    cases t with
    | mk pos seed bit pad =>
      cases u with
      | mk pos' seed' bit' pad' =>
        simp_all
  have hsubset : G.image enc ⊆ (Finset.univ : Finset (Fin m)) ×ˢ B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_univ _
    · apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_univ _
      · change Gb (List.ofFn (block t)) = true
        rcases hF t ht with ⟨idx, hidx, hF'⟩
        simp only [Gb, decide_eq_true_eq]
        refine ⟨t.pos.val, t.pos.isLt, idx, hidx, ?_⟩
        rw [htake, hbit, hdrop]
        exact hF'
  have hGcard : G.card ≤ m * B.card := by
    calc
      G.card = (G.image enc).card := (Finset.card_image_of_injective G henc_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin m)) ×ˢ B).card := Finset.card_le_card hsubset
      _ = m * B.card := by simp
  have htrialcard : Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) =
      m * 2 ^ (ℓ + 1 + m) := by
    calc
      _ = Fintype.card (Fin m × (Fin ℓ → Bool) × Bool × (Fin m → Bool)) :=
        Fintype.card_congr Cslib.Crypto.PRG.NisanWigderson.Trial.equivProd
      _ = m * 2 ^ ℓ * 2 * 2 ^ m := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        ring
      _ = m * 2 ^ (ℓ + 1 + m) := by
        rw [Nat.pow_add, pow_succ]
        ring
  have hmul : m * 2 ^ (ℓ + 1 + m) ≤ m * (L * B.card) := by
    calc
      m * 2 ^ (ℓ + 1 + m) =
          Fintype.card (Cslib.Crypto.PRG.NisanWigderson.Trial ℓ m) := htrialcard.symm
      _ ≤ L * G.card := hG
      _ ≤ L * (m * B.card) := Nat.mul_le_mul_left L hGcard
      _ = m * (L * B.card) := by ring
  refine ⟨Gb, ?_, ?_⟩
  · change 2 ^ (ℓ + 1 + m) ≤ L * B.card
    exact Nat.le_of_mul_le_mul_left hmul hm
  · intro b _ hGb
    simpa only [Gb, decide_eq_true_eq] using hGb

/-- In the main case, if a block `b` of a round
(of `18 m` rounds of `R = seedLen + 1 + m` coins) satisfies `Gb`, and every `Gb`-block yields a
position and an index at which the decoder core returns `x`, the verifier accepts (unfold
`rpVerifier`, `mainAccepts`). -/
private theorem SqrtSetup.good_block_round_accepts
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool} (S : SqrtSetup r c T)
    (i : Cslib.Kolmogorov.MINKT.Instance)
    (hn : S.n₁ ≤ i.string.length)
    (hs : i.size < i.string.length + Cslib.Kolmogorov.copyOverhead)
    (ht : i.time < 2 ^ i.string.length) (Gb : List Bool → Bool)
    (hGb : let P := S.params i.string.length i.size
      let j := S.jExp i.string.length i.size i.time
      ∀ b : List Bool, b.length = P.seedLen + 1 + P.m → Gb b = true →
        ∃ pos < P.m, ∃ idx < 4 * P.advInv ^ 3,
          nwCoreFn P (S.e.eval (2 * 2 ^ j)) true S.pD (testAux (2 ^ j) [])
            (bitsFixed (Nat.size P.m) pos ++
              wireList P i.string pos (b.take P.seedLen) (b.getD P.seedLen false)
                (b.drop (P.seedLen + 1)) ++
              bitsFixed P.idxWidth idx) = i.string) :
    let P := S.params i.string.length i.size
    let R := P.seedLen + 1 + P.m
    let k := 18 * P.m * R
    ∀ e : Fin k → Bool,
      (∃ ρ < 18 * P.m, Gb (((List.ofFn e).drop (ρ * R)).take R) = true) →
        S.rpVerifier (i, List.ofFn e) = true := by
  intro P R k e ⟨ρ, hρ, hG⟩
  have hlen : (((List.ofFn e).drop (ρ * R)).take R).length = R := by
    have : ρ * R + R ≤ 18 * P.m * R := by
      have := Nat.mul_le_mul_right R (show ρ + 1 ≤ 18 * P.m by omega)
      nlinarith
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  obtain ⟨pos, hpos, idx, hidx, hcore⟩ := hGb _ hlen hG
  have ha : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size) := by omega
  have hb : ¬ (2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁) := by omega
  unfold SqrtSetup.rpVerifier
  rw [ite_eq_right ha, ite_eq_right hb]
  unfold SqrtSetup.mainAccepts
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨ρ, hρ, pos, hpos, idx, hidx, ?_⟩
  simpa [P, R] using hcore

/-- Independent repetitions turn a good-block
density of `1 / (6m)` into at least a `7 / 8` fraction of accepting coin prefixes
(`Cslib.Complexity.card_filter_exists_block_ge` with `L = 6m`, `r = 18 m`). -/
private theorem SqrtSetup.good_rounds_are_numerous
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (i : Cslib.Kolmogorov.MINKT.Instance)
    (Gb : List Bool → Bool) :
    let P := S.params i.string.length i.size
    let R := P.seedLen + 1 + P.m
    let k := 18 * P.m * R
    2 ^ R ≤ 6 * P.m * (Finset.univ.filter fun b : Fin R → Bool => Gb (List.ofFn b) = true).card →
      (∀ e : Fin k → Bool,
        (∃ ρ < 18 * P.m, Gb (((List.ofFn e).drop (ρ * R)).take R) = true) →
          S.rpVerifier (i, List.ofFn e) = true) →
      7 * 2 ^ k ≤ 8 * Cslib.Complexity.acceptCount S.rpVerifier i k := by
  classical
  intro P R k hG haccept
  have h := Cslib.Complexity.card_filter_exists_block_ge (m := R) (L := 6 * P.m) (r := 18 * P.m)
    (G := fun b => Gb b = true) (by convert hG) (by omega)
  refine le_trans h ?_
  refine Nat.mul_le_mul_left 8 ?_
  unfold Cslib.Complexity.acceptCount
  refine Finset.card_le_card ?_
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact haccept e he

/-- Since the verifier reads only its first
`k` coins in the main case, a lower bound for accepting `k`-bit prefixes lifts to the full coin
length (`Cslib.BitString.mul_two_pow_le_mul_card_filter_take`). -/
private theorem SqrtSetup.coin_padding_preserves_probability
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (i : Cslib.Kolmogorov.MINKT.Instance)
    (ell k : ℕ) (hk : k ≤ ell)
    (hprefix : ∀ e : Fin ell → Bool,
      S.rpVerifier (i, List.ofFn e) =
        S.rpVerifier (i, List.ofFn (fun j : Fin k => e (Fin.castLE hk j))))
    (hcount : 7 * 2 ^ k ≤ 8 * Cslib.Complexity.acceptCount S.rpVerifier i k) :
    2 ^ ell ≤ 2 * Cslib.Complexity.acceptCount S.rpVerifier i ell := by
  classical
  have htake : ∀ e : Fin ell → Bool,
      List.ofFn (fun j : Fin k => e (Fin.castLE hk j)) = (List.ofFn e).take k := by
    intro e
    apply List.ext_getElem
    · simp [hk]
    · intro n h1 h2
      simp
  have h := Cslib.BitString.mul_two_pow_le_mul_card_filter_take hk
    (fun w : List Bool => S.rpVerifier (i, w) = true) (c := 7) (d := 8) hcount
  have hset : (Finset.univ.filter fun r : Fin ell → Bool =>
        S.rpVerifier (i, (List.ofFn r).take k) = true) =
      Finset.univ.filter fun w : Fin ell → Bool => S.rpVerifier (i, List.ofFn w) = true := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hprefix e, htake e]
  rw [hset] at h
  unfold Cslib.Complexity.acceptCount
  omega

/-- The trivial and exhaustive-search branches
accept every coin word on a yes-instance (`minktSearch_eq_true_iff`, with the budget
`2^(copyOverhead + n₁ + 1) * (t + 1) ≥ 2^(s+1)`). -/
private theorem SqrtSetup.trivial_cases_accept
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (i : Cslib.Kolmogorov.MINKT.Instance)
    (hi : i ∈ Cslib.Kolmogorov.MINKT)
    (hcase : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size ∨
      2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁) :
    let ell := S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length
    2 ^ ell ≤ 2 * Cslib.Complexity.acceptCount S.rpVerifier i ell := by
  intro ell
  have hall : ∀ coins : List Bool, S.rpVerifier (i, coins) = true := by
    intro coins
    unfold SqrtSetup.rpVerifier
    by_cases ha : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size
    · simp [ha]
    · rw [ite_eq_right ha]
      have hb : 2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ := by tauto
      rw [ite_eq_left hb]
      refine (minktSearch_eq_true_iff ?_).mpr hi
      have hsz : i.size + 1 ≤ i.string.length + Cslib.Kolmogorov.copyOverhead := by omega
      rcases hb with hb | hb
      · calc 2 ^ (i.size + 1) ≤ 2 ^ (i.string.length + Cslib.Kolmogorov.copyOverhead) :=
              Nat.pow_le_pow_right (by norm_num) hsz
          _ = 2 ^ i.string.length * 2 ^ Cslib.Kolmogorov.copyOverhead := pow_add _ _ _
          _ ≤ i.time * 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) :=
              Nat.mul_le_mul hb (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      · calc 2 ^ (i.size + 1) ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) :=
              Nat.mul_le_mul_left _ (by omega)
  have hcount : Cslib.Complexity.acceptCount S.rpVerifier i ell = 2 ^ ell := by
    unfold Cslib.Complexity.acceptCount
    rw [Finset.filter_true_of_mem (fun w _ => hall _)]
    simp
  rw [hcount]
  omega

/-- In the main case, the verifier's coin
length `7020 N³ + N + M₀` covers all `18 m` trial blocks (`18 m R ≤ 7020 N³`), and its answer
depends only on that prefix. -/
private theorem SqrtSetup.main_case_coin_prefix
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (i : Cslib.Kolmogorov.MINKT.Instance)
    (hn : S.n₁ ≤ i.string.length)
    (hs : i.size < i.string.length + Cslib.Kolmogorov.copyOverhead)
    (ht : i.time < 2 ^ i.string.length) :
    let ell := S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length
    let P := S.params i.string.length i.size
    let k := 18 * P.m * (P.seedLen + 1 + P.m)
    ∃ hk : k ≤ ell, ∀ e : Fin ell → Bool,
      S.rpVerifier (i, List.ofFn e) =
        S.rpVerifier (i, List.ofFn (fun j : Fin k => e (Fin.castLE hk j))) := by
  classical
  intro ell P k
  let n := i.string.length
  let s := i.size
  let N := (Cslib.Kolmogorov.MINKT.enc i).length
  have hnlarge : 2 ^ 20 ≤ n := (S.hn₁).1.trans hn
  have hnpos : 0 < n := by omega
  have hN : n ≤ N := Cslib.Kolmogorov.MINKT.length_string_le_length_enc i
  have hNpos : 1 ≤ N := by omega
  have hc : Cslib.Kolmogorov.copyOverhead ≤ n := (S.hn₁).2.1.trans hn
  have hsle : s ≤ 2 * n := by omega
  have hsquare : s < n ^ 2 := by
    have hn' : 2 < n := by omega
    have hlt : 2 * n < n * n := Nat.mul_lt_mul_of_pos_right hn' hnpos
    have hs' : s < n * n := lt_of_le_of_lt hsle hlt
    simpa [pow_two] using hs'
  have hsqrt : Nat.sqrt s < n := (Nat.sqrt_lt').2 hsquare
  have hlogLower : 20 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) hnlarge
  have hlogPowAux : ∀ t : ℕ, 64 * (20 + t + 1) ≤ 2 ^ (20 + t) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
        calc
          64 * (20 + (t + 1) + 1) ≤ 2 * (64 * (20 + t + 1)) := by nlinarith
          _ ≤ 2 * 2 ^ (20 + t) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (20 + t + 1) := by simp [pow_succ, Nat.mul_comm]
          _ = 2 ^ (20 + (t + 1)) := by congr 1
  have hlogPow := hlogPowAux (Nat.log 2 n - 20)
  have hlogArg : 20 + (Nat.log 2 n - 20) = Nat.log 2 n := by omega
  rw [hlogArg] at hlogPow
  have hpowlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlog64 : 64 * (Nat.log 2 n + 1) ≤ n := hlogPow.trans hpowlog
  have hblk : blk n ≤ n := by
    unfold blk lg
    omega
  have hlg : lg n ≤ n := by
    unfold lg
    have := Nat.log_lt_self 2 (by omega : n ≠ 0)
    omega
  have hblk64 : blk n ≤ 64 * n := by
    unfold blk
    calc
      10 * lg n + 54 ≤ 64 * lg n := by
        have hlgpos : 1 ≤ lg n := by unfold lg; omega
        omega
      _ ≤ 64 * n := Nat.mul_le_mul_left 64 hlg
  have hq : P.q ≤ 2 * n := by
    change Nat.sqrt s + blk n ≤ 2 * n
    omega
  have hq1 : P.q + 1 ≤ 3 * n := by omega
  have hseed : P.seedLen ≤ 192 * N ^ 2 := by
    have hseedFormula : P.seedLen = (Nat.sqrt s + blk n + 1) * blk n := by
      rw [NWParams.seedLen.eq_1]
      rfl
    rw [hseedFormula]
    calc
      (Nat.sqrt s + blk n + 1) * blk n ≤ (3 * n) * (64 * n) :=
        Nat.mul_le_mul hq1 hblk64
      _ = 192 * n ^ 2 := by ring
      _ ≤ 192 * N ^ 2 := Nat.mul_le_mul_left 192 (Nat.pow_le_pow_left hN 2)
  have hsBound : s ≤ n + Cslib.Kolmogorov.copyOverhead := by omega
  have hm : P.m ≤ 2 * n := by
    simpa [P, SqrtSetup.params, SqrtSetup.KA] using
      ((S.hn₁).2.2 n s hn hsBound).1
  have hR : P.seedLen + 1 + P.m ≤ 192 * N ^ 2 + 3 * N := by
    have hmN : P.m ≤ 2 * N := hm.trans (Nat.mul_le_mul_left 2 hN)
    omega
  have hRoundBound : k ≤ 7020 * N ^ 3 := by
    calc
      k = 18 * P.m * (P.seedLen + 1 + P.m) := rfl
      _ ≤ 36 * n * (192 * N ^ 2 + 3 * N) := by
        have h18m : 18 * P.m ≤ 36 * n := by calc
          18 * P.m ≤ 18 * (2 * n) := Nat.mul_le_mul_left 18 hm
          _ = 36 * n := by ring
        exact Nat.mul_le_mul h18m hR
      _ ≤ 36 * N * (192 * N ^ 2 + 3 * N) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hN)
      _ ≤ 7020 * N ^ 3 := by
        have hNpow : N ^ 2 ≤ N ^ 3 := by
          have h := Nat.mul_le_mul_left (N ^ 2) hNpos
          simpa [pow_succ, Nat.mul_comm] using h
        nlinarith [hNpow]
  have hEval : ell = 7020 * N ^ 3 + N + S.M₀ := by
    simp [ell, SqrtSetup.rpCoinLen, N]
  have hk : k ≤ ell := by rw [hEval]; omega
  refine ⟨hk, ?_⟩
  intro e
  let xs := List.ofFn e
  let ys := List.ofFn (fun j : Fin k => e (Fin.castLE hk j))
  have htake : ys = xs.take k := by
    apply List.ext_getElem
    · simp [xs, ys, hk]
    · intro j h₁ h₂
      simp [xs, ys]
  let R := P.seedLen + 1 + P.m
  have hblock (ρ : ℕ) (hρ : ρ < 18 * P.m) :
      (xs.drop (ρ * R)).take R = (ys.drop (ρ * R)).take R := by
    rw [htake]
    have hend : ρ * R + R ≤ k := by
      calc
        ρ * R + R = (ρ + 1) * R := by simp [Nat.add_mul]
        _ ≤ (18 * P.m) * R := Nat.mul_le_mul_right R (by omega)
        _ = k := by simp [R, k]
    have hsub : R ≤ k - ρ * R := by omega
    rw [List.drop_take, List.take_take, Nat.min_eq_left hsub]
  have hmain : S.mainAccepts i xs = S.mainAccepts i ys := by
    dsimp [SqrtSetup.mainAccepts, xs, ys, R, P]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨ρ, hρ, pos, hpos, idx, hidx, hcore⟩
      refine ⟨ρ, hρ, pos, hpos, idx, hidx, ?_⟩
      rw [← hblock ρ (by simpa [P] using List.mem_range.mp hρ)]
      exact hcore
    · rintro ⟨ρ, hρ, pos, hpos, idx, hidx, hcore⟩
      refine ⟨ρ, hρ, pos, hpos, idx, hidx, ?_⟩
      rw [hblock ρ (by simpa [P] using List.mem_range.mp hρ)]
      exact hcore
  have hfirst : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size) := by omega
  have hsecond : ¬ (2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁) := by
    simp only [not_or]
    constructor <;> omega
  unfold SqrtSetup.rpVerifier
  dsimp only
  simp only [ite_eq_right hfirst, ite_eq_right hsecond]
  exact hmain

/-- In the main case the output length `m` of the parameters is positive. -/
private theorem SqrtSetup.rpVerifier_yes_m_pos
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool} (S : SqrtSetup r c T) (n s : ℕ) :
    0 < (S.params n s).m := by
  have h : blk n ≤ (S.params n s).m := by
    change blk n ≤ s + (Nat.sqrt s + blk n + 1) * blk n + S.KA * lg n * (Nat.sqrt s + 1 + lg n)
    nlinarith [Nat.zero_le s, Nat.zero_le (S.KA * lg n * (Nat.sqrt s + 1 + lg n)),
      Nat.zero_le (Nat.sqrt s)]
  have : 54 ≤ blk n := by unfold blk; omega
  omega

/-- The verifier accepts every yes-instance of `MINKT` with probability at least one half over
coin words of length `rpCoinLen (|enc i|)`. -/
theorem SqrtSetup.rpVerifier_yes {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T)
    (i : Cslib.Kolmogorov.MINKT.Instance) (hi : i ∈ Cslib.Kolmogorov.MINKT) :
    2 ^ S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length ≤
      2 * Cslib.Complexity.acceptCount S.rpVerifier i
        (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length) := by
  classical
  by_cases htriv : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size ∨
      2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁
  · exact S.trivial_cases_accept i hi htriv
  · have hn : S.n₁ ≤ i.string.length := by omega
    have hs : i.size < i.string.length + Cslib.Kolmogorov.copyOverhead := by omega
    have ht : i.time < 2 ^ i.string.length := by omega
    have havoid := S.generator_avoids_test hT i hi hn hs ht
    obtain ⟨G, hG, hF⟩ := S.good_trials_exist hT i hn hs ht havoid
    have hm := S.rpVerifier_yes_m_pos i.string.length i.size
    obtain ⟨Gb, hGb, hbl⟩ := good_trials_give_many_blocks hm
      (4 * (S.params i.string.length i.size).advInv ^ 3) (6 * (S.params i.string.length i.size).m)
      (fun pos seed bit pad idx =>
        nwCoreFn (S.params i.string.length i.size)
          (S.e.eval (2 * 2 ^ S.jExp i.string.length i.size i.time)) true S.pD
          (testAux (2 ^ S.jExp i.string.length i.size i.time) [])
          (bitsFixed (Nat.size (S.params i.string.length i.size).m) pos ++
            wireList (S.params i.string.length i.size) i.string pos seed bit pad ++
            bitsFixed (S.params i.string.length i.size).idxWidth idx) = i.string) G hG hF
    have haccept := S.good_block_round_accepts i hn hs ht Gb hbl
    have hshort := S.good_rounds_are_numerous i Gb hGb haccept
    obtain ⟨hk, hprefix⟩ := S.main_case_coin_prefix i hn hs ht
    exact S.coin_padding_preserves_probability i _ _ hk hprefix hshort

/-- From the lower bound `m − c √m log m ≤ r m` and a dense random test, a setup with any given
coin threshold exists. -/
theorem exists_sqrtSetup {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hr : ∀ᶠ m in Filter.atTop, m - c * (Nat.sqrt m * Nat.log 2 m) ≤ r m)
    (hT : DenseRandomTest r (1 / 3) T) (M₀ : ℕ) :
    ∃ S : SqrtSetup r c T, S.M₀ = M₀ := by
  have hg : Turing.MultiTapeTM.ComputableInPolyTime (gT T)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool := by
    have hinput : Turing.MultiTapeTM.ComputableInPolyTime
        (fun v : ℕ × (List Bool × List Bool) => (v.1, v.2.2))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).prod
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun v : ℕ × (List Bool × List Bool) => T (v.1, v.2.2)) _ _
    exact hT.polyTime.comp hinput
  obtain ⟨pD, e, hpD⟩ := exists_testProgram hg
  obtain ⟨q₁, cD, hq₁⟩ := exists_timeBoundedAt_nwOut_le
  obtain ⟨pTN, cN, hN⟩ := exists_timeBoundedAt_nwCoreFn_le e
  obtain ⟨mᵣ, hr'⟩ := Filter.eventually_atTop.1 hr
  obtain ⟨m_d, hdense⟩ := Filter.eventually_atTop.1 hT.dense
  let KA := marginConst c (30 + cD)
  obtain ⟨n₁', hn₁'⟩ := exists_sqrtParams_m_le KA Cslib.Kolmogorov.copyOverhead
  let n₁ := max (max (2 ^ 20) Cslib.Kolmogorov.copyOverhead)
    (max n₁' (2 ^ (mᵣ + m_d)))
  have hn₁ : 2 ^ 20 ≤ n₁ ∧ Cslib.Kolmogorov.copyOverhead ≤ n₁ ∧
      ∀ n s, n₁ ≤ n → s ≤ n + Cslib.Kolmogorov.copyOverhead →
        (sqrtParams KA n s).m ≤ 2 * n ∧
        ∀ m', (sqrtParams KA n s).m ≤ m' →
          m' - c * (Nat.sqrt m' * Nat.log 2 m') ≤ r m' ∧
          ∀ τ, (1 : ℝ) / 3 ≤
            ((Finset.univ.filter fun y : Fin m' → Bool => T (τ, List.ofFn y) = true).dens : ℝ) := by
    constructor
    · dsimp [n₁]
      exact le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    constructor
    · dsimp [n₁]
      exact le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    intro n s hn hs
    have hn' : n₁' ≤ n := by
      dsimp [n₁] at hn ⊢
      exact (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hn)
    have hm := hn₁' n s hn' hs
    refine ⟨hm, ?_⟩
    intro m' hm'
    have hpow : 2 ^ (mᵣ + m_d) ≤ n := by
      dsimp [n₁] at hn
      exact (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hn)
    have hlog : mᵣ + m_d ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
    have hKA : 1 ≤ KA := by
      dsimp [KA, marginConst]
      omega
    have hL : lg n ≤ (sqrtParams KA n s).m := by
      change lg n ≤ s + (Nat.sqrt s + blk n + 1) * blk n +
        KA * lg n * (Nat.sqrt s + 1 + lg n)
      have hfactor : 0 < Nat.sqrt s + 1 + lg n := by
        have : 1 ≤ lg n := by simp [lg]
        omega
      have hmul : KA * lg n ≤ KA * lg n * (Nat.sqrt s + 1 + lg n) :=
        Nat.le_mul_of_pos_right _ hfactor
      have hKA' : lg n ≤ KA * lg n := by
        calc
          lg n = 1 * lg n := by simp
          _ ≤ KA * lg n := Nat.mul_le_mul_right _ hKA
      omega
    have hlarge : mᵣ + m_d < lg n := by
      change mᵣ + m_d < Nat.log 2 n + 1
      omega
    have hlarge' : mᵣ ≤ m' ∧ m_d ≤ m' := by omega
    exact ⟨hr' m' hlarge'.1,
      fun τ => hdense m' hlarge'.2 τ⟩
  exact ⟨⟨pD, e, hpD, q₁, cD, hq₁, pTN, cN, hN, n₁, M₀, hn₁⟩, rfl⟩

/-- If the verifier of a setup rejects every no-instance, the gap problem is in `PromiseRP`. -/
theorem SqrtSetup.mem_PromiseRP {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T) {C : ℕ} {p : Polynomial ℕ}
    (hsound : ∀ (i : Cslib.Kolmogorov.MINKT.Instance) (coins : List Bool),
      i ∈ (Cslib.Kolmogorov.GapMINKT (sqrtGap C)
        (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
        (fun _ _ => Nat.le_add_right _ _)).no → S.rpVerifier (i, coins) = false) :
    Cslib.Kolmogorov.GapMINKT (sqrtGap C)
        (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
        (fun _ _ => Nat.le_add_right _ _) ∈
      Cslib.Complexity.PromiseRP Cslib.Kolmogorov.MINKT.enc := by
  rw [Cslib.Complexity.mem_PromiseRP_iff]
  refine ⟨S.rpCoinLen, S.rpVerifier, S.computableInPolyTime_rpVerifier, ?_⟩
  intro i
  constructor
  · intro hi
    exact S.rpVerifier_yes hT i (by simpa using hi)
  · intro hi coins
    exact hsound i (List.ofFn coins) hi

/-! ### The opposite one-sided verifier -/

/-- The inverse of `MINKT.enc`: read the framed string, the framed unary time and the unary
size. -/
def parseInst (a : List Bool) : Cslib.Kolmogorov.MINKT.Instance :=
  ⟨Cslib.Encoding.undelimit a, (Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited a)).length,
    (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited a)).length⟩

/-- `parseInst` inverts `MINKT.enc`. -/
theorem parseInst_enc (i : Cslib.Kolmogorov.MINKT.Instance) :
    parseInst (Cslib.Kolmogorov.MINKT.enc i) = i := by
  obtain ⟨x, t, s⟩ := i
  simp [parseInst, Cslib.Kolmogorov.MINKT.enc_apply, Turing.MultiTapeTM.encProd_apply,
    Turing.MultiTapeTM.encUnary_apply, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append]

namespace SqrtSetup

variable {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool} (S : SqrtSetup r c T)

/-- The verifier seen as a test: the instance coded by `a`, with coins `y`. -/
noncomputable def gW (v : ℕ × (List Bool × List Bool)) : Bool :=
  S.rpVerifier (parseInst v.2.1, v.2.2)

/-- Some seed of the derandomization generator on `w` gives coins that the verifier accepts. -/
noncomputable def hit (i : Cslib.Kolmogorov.MINKT.Instance) (w : List Bool) : Bool :=
  let M := S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length
  (allWords (prgParams M).seedLen).any fun z => S.rpVerifier (i, nwOut (prgParams M) w z)

/-- The opposite one-sided verifier: outside the trivial cases, read two words of `M⁴` coins; for
the first one that passes `T` at the clock `t₀`, accept iff some seed of the generator on it makes
the verifier accept; if neither passes `T`, accept. -/
noncomputable def coVerifier (pTA : Polynomial ℕ)
    (ic : Cslib.Kolmogorov.MINKT.Instance × List Bool) : Bool :=
  let i := ic.1
  let N := (Cslib.Kolmogorov.MINKT.enc i).length
  let M := S.rpCoinLen.eval N
  let k' := M ^ 4
  let t₀ := pTA.eval (2 ^ Nat.size (M + N) + M + 31 + 2 ^ (prgParams M).blockLen + k' + 2)
  let w₁ := ic.2.take k'
  let w₂ := (ic.2.drop k').take k'
  if i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size ∨
      2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ then S.rpVerifier (i, [])
  else if T (t₀, w₁) then S.hit i w₁
  else if T (t₀, w₂) then S.hit i w₂
  else true

/-- The coin length `2 (rpCoinLen N)⁴` of the opposite verifier. -/
noncomputable def coCoinLen : Polynomial ℕ := 2 * S.rpCoinLen ^ 4

/-- The value of the coin length of the opposite verifier. -/
theorem coCoinLen_eval (N : ℕ) : S.coCoinLen.eval N = 2 * (S.rpCoinLen.eval N) ^ 4 := by
  simp [coCoinLen]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private lemma computableInPolyTime_coVerifier_parameter_bounds (M : ℕ) :
    2 ^ (prgParams M).blockLen ≤ 2 ^ 18 * (2 * M + 2) ^ 16 ∧
      2 ^ (prgParams M).seedLen ≤ 2 ^ 576 * (2 * M + 2) ^ 512 := by
  have hblock : 2 ^ (prgParams M).blockLen ≤ 2 ^ 18 * (2 * M + 2) ^ 16 := by
    by_cases hM : M = 0
    · subst M
      norm_num [prgParams, lg]
    · have hlog : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 hM
      have hlg : 2 ^ lg M ≤ 2 * M + 2 := by
        rw [lg, Nat.pow_succ]
        calc
          2 ^ Nat.log 2 M * 2 ≤ M * 2 := Nat.mul_le_mul_right 2 hlog
          _ ≤ 2 * M + 2 := by omega
      change 2 ^ (16 * (Nat.log 2 M + 1) + 18) ≤ _
      have hpow : 2 ^ (16 * (Nat.log 2 M + 1) + 18) =
          2 ^ 18 * (2 ^ (Nat.log 2 M + 1)) ^ 16 := by
        rw [show 16 * (Nat.log 2 M + 1) + 18 =
          18 + (Nat.log 2 M + 1) * 16 by omega, pow_add, pow_mul]
      rw [hpow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlg 16)
  constructor
  · exact hblock
  · have hseed : (prgParams M).seedLen = (prgParams M).blockLen * 32 := by
      simp only [NWParams.seedLen.eq_1, prgParams]
      rw [Nat.mul_comm]
    rw [hseed, pow_mul]
    calc
      (2 ^ (prgParams M).blockLen) ^ 32 ≤
          (2 ^ 18 * (2 * M + 2) ^ 16) ^ 32 :=
        Nat.pow_le_pow_left hblock 32
      _ = (2 ^ 18) ^ 32 * ((2 * M + 2) ^ 16) ^ 32 := by rw [Nat.mul_pow]
      _ = 2 ^ 576 * (2 * M + 2) ^ 512 := by
        rw [← pow_mul, ← pow_mul]

-- This composition expands nested encodings and polynomial running-time bounds.
set_option maxHeartbeats 200000 in
-- Polynomial-time composition expands the nested encodings in this estimate.
private lemma computableInPolyTime_coVerifier_hitOnComputedWord
    (coinWord : Cslib.Kolmogorov.MINKT.Instance × List Bool → List Bool)
    (hcoinWord : Turing.MultiTapeTM.ComputableInPolyTime coinWord
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => S.hit p.1 (coinWord p))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  let input : (Cslib.Kolmogorov.MINKT.Instance × List Bool) ↪ List Bool :=
    encProd Cslib.Kolmogorov.MINKT.enc encBits
  let M : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ :=
    fun p => S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc p.1).length
  have hN : ComputableInPolyTime (fun p => (Cslib.Kolmogorov.MINKT.enc p.1).length)
      input encUnary := (encoding_length Cslib.Kolmogorov.MINKT.enc).comp
        (fst Cslib.Kolmogorov.MINKT.enc encBits)
  have hM : ComputableInPolyTime M input encUnary := (unary_eval S.rpCoinLen).comp hN
  have hlog : ComputableInPolyTime (fun p => Nat.log 2 (M p)) input encUnary :=
    (unary_log_two).comp hM
  have hblock : ComputableInPolyTime (fun p => (prgParams (M p)).blockLen)
      input encUnary := by
    change ComputableInPolyTime (fun p => 16 * (Nat.log 2 (M p) + 1) + 18) input encUnary
    exact ((const 16).unary_mul' (hlog.unary_add' (const 1))).unary_add' (const 18)
  have hseed : ComputableInPolyTime (fun p => (prgParams (M p)).seedLen) input encUnary := by
    simpa only [NWParams.seedLen.eq_1, prgParams] using
      ((const 32).unary_mul' hblock)
  have htwice : ComputableInPolyTime (fun p => 2 * M p + 2) input encUnary :=
    ((const 2).unary_mul' hM).unary_add' (const 2)
  have hbudget : ComputableInPolyTime
      (fun p => 2 ^ 576 * (2 * M p + 2) ^ 512) input encUnary :=
    by
      convert (const (2 ^ 576)).unary_mul'
        ((unary_pow 16).comp ((unary_pow 32).comp htwice)) using 1
      funext p
      simp only [Function.comp_apply]
      rw [← pow_mul]
  have hbudget_le : ∀ p, 2 ^ (prgParams (M p)).seedLen ≤
      2 ^ 576 * (2 * M p + 2) ^ 512 := by
    intro p
    exact (computableInPolyTime_coVerifier_parameter_bounds (M p)).2
  have hwords := Cslib.Kolmogorov.NW.computableInPolyTime_allWords hseed hbudget hbudget_le
  have hblockBound : ComputableInPolyTime
      (fun p => 2 ^ 18 * (2 * M p + 2) ^ 16) input encUnary :=
    (const (2 ^ 18)).unary_mul' ((unary_pow 16).comp htwice)
  have hblockPow : ComputableInPolyTime
      (fun p => 2 ^ (prgParams (M p)).blockLen) input encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hblock) hblockBound fun p =>
      (computableInPolyTime_coVerifier_parameter_bounds (M p)).1
  have hparams : ComputableInPolyTime
      (fun p => (M p ^ 4, (31, ((prgParams (M p)).blockLen,
        (M p, 2 ^ (prgParams (M p)).blockLen))))) input
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) := by
    exact (unary_pow 4).comp hM |>.prod
      ((const 31).prod (hblock.prod (hM.prod hblockPow)))
  let tripleInput := encProd input encBits
  have hcall : ComputableInPolyTime
      (fun p : (Cslib.Kolmogorov.MINKT.Instance × List Bool) × List Bool =>
        ((M p.1 ^ 4, (31, ((prgParams (M p.1)).blockLen,
          (M p.1, 2 ^ (prgParams (M p.1)).blockLen)))), (coinWord p.1, p.2)))
      tripleInput Cslib.Kolmogorov.NW.encNWCall := by
    dsimp [Cslib.Kolmogorov.NW.encNWCall]
    exact (hparams.comp (fst input encBits)).prod
      ((hcoinWord.comp (fst input encBits)).prod (snd input encBits))
  have hraw := Cslib.Kolmogorov.NW.computableInPolyTime_nwOut.comp hcall
  have hgen : ComputableInPolyTime
      (fun p : (Cslib.Kolmogorov.MINKT.Instance × List Bool) × List Bool =>
        nwOut (prgParams (M p.1)) (coinWord p.1) p.2) tripleInput encBits := by
    refine hraw.of_enc_eq fun p => ?_
    rcases p with ⟨⟨i, coins⟩, z⟩
    simp only [Function.comp_apply]
    simp only [ite_eq_left le_rfl]
    rw [← nwOut_congr_epsInv (prgParams (M (i, coins))) 1 (coinWord (i, coins)) z]
    simp only [prgParams]
  have hcheck : ComputableInPolyTime
      (fun p : (Cslib.Kolmogorov.MINKT.Instance × List Bool) × List Bool =>
        S.rpVerifier (p.1.1, nwOut (prgParams (M p.1)) (coinWord p.1) p.2))
      tripleInput encBool := by
    have hi := (fst Cslib.Kolmogorov.MINKT.enc encBits).comp (fst input encBits)
    exact S.computableInPolyTime_rpVerifier.comp (hi.prod hgen)
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun p => (allWords (prgParams (M p)).seedLen).any fun z =>
      S.rpVerifier (p.1, nwOut (prgParams (M p)) (coinWord p) z)) input encBool
  exact anyWithInput hwords hcheck

/-- The opposite verifier is polynomial-time. -/
theorem computableInPolyTime_coVerifier (hT : DenseRandomTest r (1 / 3) T)
    (pTA : Polynomial ℕ) :
    Turing.MultiTapeTM.ComputableInPolyTime (S.coVerifier pTA)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  let input : (Cslib.Kolmogorov.MINKT.Instance × List Bool) ↪ List Bool :=
    Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits
  let N : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ :=
    fun p => (Cslib.Kolmogorov.MINKT.enc p.1).length
  let M : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ :=
    fun p => S.rpCoinLen.eval (N p)
  let k' : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ := fun p => M p ^ 4
  let blockLen : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ :=
    fun p => (prgParams (M p)).blockLen
  let blockPow : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ :=
    fun p => 2 ^ blockLen p
  let t₀ : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ := fun p =>
    pTA.eval (2 ^ Nat.size (M p + N p) + M p + 31 + blockPow p + k' p + 2)
  let w₁ : Cslib.Kolmogorov.MINKT.Instance × List Bool → List Bool :=
    fun p => p.2.take (k' p)
  let w₂ : Cslib.Kolmogorov.MINKT.Instance × List Bool → List Bool :=
    fun p => (p.2.drop (k' p)).take (k' p)
  have hinst : Turing.MultiTapeTM.ComputableInPolyTime Prod.fst input
      Cslib.Kolmogorov.MINKT.enc := Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hcoins : Turing.MultiTapeTM.ComputableInPolyTime Prod.snd input
      Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hN : Turing.MultiTapeTM.ComputableInPolyTime N input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length Cslib.Kolmogorov.MINKT.enc).comp hinst
  have hM : Turing.MultiTapeTM.ComputableInPolyTime M input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval S.rpCoinLen).comp hN
  have hk : Turing.MultiTapeTM.ComputableInPolyTime k' input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 4).comp hM
  have hblockLen : Turing.MultiTapeTM.ComputableInPolyTime blockLen input
      Turing.MultiTapeTM.encUnary := by
    have hlog := Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two.comp hM
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => 16 * (Nat.log 2 (M p) + 1) + 18) input Turing.MultiTapeTM.encUnary
    exact ((Turing.MultiTapeTM.ComputableInPolyTime.const 16).unary_mul'
      (hlog.unary_add' (Turing.MultiTapeTM.ComputableInPolyTime.const 1))).unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 18)
  have htwice : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => 2 * M p + 2) input Turing.MultiTapeTM.encUnary :=
    ((Turing.MultiTapeTM.ComputableInPolyTime.const 2).unary_mul' hM).unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hblockBound : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => 2 ^ 18 * (2 * M p + 2) ^ 16) input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.const (2 ^ 18)).unary_mul'
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 16).comp htwice)
  have hblockPow : Turing.MultiTapeTM.ComputableInPolyTime blockPow input
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hblockLen) hblockBound
      (fun p => (computableInPolyTime_coVerifier_parameter_bounds (M p)).1)
  have hsum : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => M p + N p) input Turing.MultiTapeTM.encUnary := hM.unary_add' hN
  have hsize : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => Nat.size (M p + N p)) input Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_size.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hsum)
  have hsizePowBound : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => 2 * (M p + N p) + 1) input Turing.MultiTapeTM.encUnary :=
    ((Turing.MultiTapeTM.ComputableInPolyTime.const 2).unary_mul' hsum).unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hsizePow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => 2 ^ Nat.size (M p + N p)) input Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hsize) hsizePowBound
      (fun p => by
        by_cases hp : M p + N p = 0
        · simp [hp]
        · exact (Turing.MultiTapeTM.two_pow_size_le_two_mul (Nat.pos_of_ne_zero hp)).trans
            (Nat.le_add_right _ _))
  have htArg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => 2 ^ Nat.size (M p + N p) + M p + 31 + blockPow p + k' p + 2)
      input Turing.MultiTapeTM.encUnary :=
    ((((hsizePow.unary_add' hM).unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 31)).unary_add' hblockPow).unary_add'
      hk).unary_add' (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have ht₀ : Turing.MultiTapeTM.ComputableInPolyTime t₀ input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval pTA).comp htArg
  have hw₁ : Turing.MultiTapeTM.ComputableInPolyTime w₁ input Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hcoins hk
  have hw₂ : Turing.MultiTapeTM.ComputableInPolyTime w₂ input Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hcoins hk) hk
  have hT₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => T (t₀ p, w₁ p)) input Turing.MultiTapeTM.encBool :=
    hT.polyTime.comp (ht₀.prod hw₁)
  have hT₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => T (t₀ p, w₂ p)) input Turing.MultiTapeTM.encBool :=
    hT.polyTime.comp (ht₀.prod hw₂)
  have hhit₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => (fun q : Cslib.Kolmogorov.MINKT.Instance × List Bool => S.hit q.1 q.2)
        (p.1, w₁ p)) input Turing.MultiTapeTM.encBool :=
    S.computableInPolyTime_coVerifier_hitOnComputedWord w₁ hw₁
  have hhit₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => (fun q : Cslib.Kolmogorov.MINKT.Instance × List Bool => S.hit q.1 q.2)
        (p.1, w₂ p)) input Turing.MultiTapeTM.encBool :=
    S.computableInPolyTime_coVerifier_hitOnComputedWord w₂ hw₂
  have hbody : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => if T (t₀ p, w₁ p) then
          (fun q : Cslib.Kolmogorov.MINKT.Instance × List Bool => S.hit q.1 q.2)
            (p.1, w₁ p)
        else if T (t₀ p, w₂ p) then
          (fun q : Cslib.Kolmogorov.MINKT.Instance × List Bool => S.hit q.1 q.2)
            (p.1, w₂ p) else true)
      input Turing.MultiTapeTM.encBool :=
    hT₁.ite' hhit₁ (hT₂.ite' hhit₂ (Turing.MultiTapeTM.ComputableInPolyTime.const true))
  have hstring : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => p.1.string) input Turing.MultiTapeTM.encBits :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string.comp hinst
  have htime : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => p.1.time) input Turing.MultiTapeTM.encUnary :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_time.comp hinst
  have hsizeInst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => p.1.size) input Turing.MultiTapeTM.encUnary :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_size.comp hinst
  have hstrLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => p.1.string.length) input Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.length_bits).comp hstring
  have hfirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => decide (p.1.string.length + Cslib.Kolmogorov.copyOverhead ≤ p.1.size))
      input Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_le'
      (hstrLen.unary_add' (Turing.MultiTapeTM.ComputableInPolyTime.const
        Cslib.Kolmogorov.copyOverhead)) hsizeInst
  have hsecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => decide (2 ^ p.1.string.length ≤ p.1.time)) input Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_le'
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hstrLen)
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp htime)
  have hthird : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => decide (p.1.string.length < S.n₁)) input Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hstrLen
      (Turing.MultiTapeTM.ComputableInPolyTime.const S.n₁)
  have hcond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => decide (p.1.string.length + Cslib.Kolmogorov.copyOverhead ≤ p.1.size ∨
        2 ^ p.1.string.length ≤ p.1.time ∨ p.1.string.length < S.n₁))
      input Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.decide_or hfirst
      (Turing.MultiTapeTM.ComputableInPolyTime.decide_or hsecond hthird)
  have htriv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p => S.rpVerifier (p.1, [])) input Turing.MultiTapeTM.encBool :=
    S.computableInPolyTime_rpVerifier.comp
      (hinst.prod (Turing.MultiTapeTM.ComputableInPolyTime.const ([] : List Bool)))
  have hresult := hcond.ite_decide htriv hbody
  exact hresult

/-- The verifier seen as a test is polynomial-time. -/
theorem computableInPolyTime_gW :
    Turing.MultiTapeTM.ComputableInPolyTime S.gW
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool := by
  have hParse : Turing.MultiTapeTM.ComputableInPolyTime parseInst Turing.MultiTapeTM.encBits
      Cslib.Kolmogorov.MINKT.enc := by
    have hArgs : Turing.MultiTapeTM.ComputableInPolyTime
        (fun a : List Bool =>
          (Cslib.Encoding.undelimit a,
            ((Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited a)).length,
              (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited a)).length)))
        Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encUnary)) := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.undelimit.prod
        ((Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
          (Turing.MultiTapeTM.ComputableInPolyTime.undelimit.comp
            Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited)).prod
          (Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
            (Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited.comp
              Turing.MultiTapeTM.ComputableInPolyTime.dropDelimited)))
    exact Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_mk.comp hArgs
  have hInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun v : ℕ × (List Bool × List Bool) => (parseInst v.2.1, v.2.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits) := by
    exact ((hParse.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).prod
      (Turing.MultiTapeTM.ComputableInPolyTime.snd
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
  exact (S.computableInPolyTime_rpVerifier.comp hInput).of_enc_eq (fun _ => rfl)

end SqrtSetup

/-- If the hit search fails, every generator output
on the word is rejected by the verifier. -/
private theorem no_hit_implies_test_avoidance
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (i : Cslib.Kolmogorov.MINKT.Instance) (w : List Bool)
    (M j : ℕ) (hM : M = S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)
    (hj : j = Nat.size (M + (Cslib.Kolmogorov.MINKT.enc i).length))
    (hP : (prgParams M).Valid) (hw : w.length = M ^ 4) (hfalse : S.hit i w = false) :
    ∀ z : Fin (prgParams M).seedLen → Bool,
      S.gW (2 ^ j, (Cslib.Kolmogorov.MINKT.enc i,
        List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
          (weakDesign (prgParams M) hP) (codeFn (prgParams M) w) z))) = false := by
  subst M
  subst j
  have hhitfalse : (allWords
      (prgParams (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)).seedLen).any
        (fun z => S.rpVerifier (i, nwOut (prgParams
          (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)) w z)) = false := by
    simpa only [SqrtSetup.hit] using hfalse
  have hno : ∀ z ∈ allWords
      (prgParams (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)).seedLen,
      S.rpVerifier (i, nwOut (prgParams (S.rpCoinLen.eval
        (Cslib.Kolmogorov.MINKT.enc i).length)) w z) = false := by
    intro z hz
    exact Bool.eq_false_of_not_eq_true ((List.any_eq_false.mp hhitfalse) z hz)
  intro z
  have hz : List.ofFn z ∈ allWords
      (prgParams (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)).seedLen :=
    mem_allWords.mpr List.length_ofFn
  have hreject := hno (List.ofFn z) hz
  have hlen : w.length = (prgParams
      (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)).msgLen := by
    simpa only [prgParams] using hw
  have hgen := nwOut_eq_generator
    (prgParams (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)) hP w hlen z
  simpa only [SqrtSetup.gW, parseInst_enc, hgen] using hreject

/-- The yes-instance acceptance bound supplies
the density required by the avoidance compression theorem. -/
private theorem hit_event_has_positive_density
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (i : Cslib.Kolmogorov.MINKT.Instance) (M j : ℕ)
    (hyes : 2 ^ M ≤ 2 * Cslib.Complexity.acceptCount S.rpVerifier i M) :
    (1 : ℝ) / (prgParams M).epsInv ≤
      ((Finset.univ.filter fun y : Fin (prgParams M).m → Bool =>
        S.gW (2 ^ j, (Cslib.Kolmogorov.MINKT.enc i, List.ofFn y)) = true).dens : ℝ) := by
  have hfilter :
      (Finset.univ.filter fun y : Fin M → Bool =>
        S.gW (2 ^ j, (Cslib.Kolmogorov.MINKT.enc i, List.ofFn y)) = true) =
      (Finset.univ.filter fun y : Fin M → Bool =>
        S.rpVerifier (i, List.ofFn y) = true) := by
    apply Finset.filter_congr
    intro y hy
    simp only [SqrtSetup.gW, parseInst_enc]
  have hdens :
      ((Finset.univ.filter fun y : Fin M → Bool =>
        S.gW (2 ^ j, (Cslib.Kolmogorov.MINKT.enc i, List.ofFn y)) = true).dens : ℝ) =
        (Cslib.Complexity.acceptCount S.rpVerifier i M : ℝ) / (2 : ℝ) ^ M := by
    rw [hfilter, Finset.nnratCast_dens]
    simp only [Cslib.Complexity.acceptCount, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hyesR : (2 : ℝ) ^ M ≤ 2 * (Cslib.Complexity.acceptCount S.rpVerifier i M : ℝ) := by
    exact_mod_cast hyes
  have hratio : (1 : ℝ) / 2 ≤
      (Cslib.Complexity.acceptCount S.rpVerifier i M : ℝ) / (2 : ℝ) ^ M := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    norm_num
    nlinarith
  have hfinal := hratio.trans_eq hdens.symm
  norm_num [prgParams] at hfinal ⊢
  exact hfinal

/-- This bound simplifies the explicit compression estimate to the
polynomial expression used by the threshold hypothesis. -/
private theorem compressed_word_length_bound
    {pTA : Polynomial ℕ} {cA M N : ℕ} {x : List Bool}
    (hM : 1 ≤ M) (hNM : N ≤ M)
    (hcomp : Cslib.Kolmogorov.timeBoundedAt
      (pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
        2 ^ (prgParams M).blockLen + M ^ 4 + 2)) x ≤
      ((((prgParams M).bitsPot + 6 * (Nat.size M + Nat.size 31 +
        Nat.size (prgParams M).blockLen + Nat.size (prgParams M).msgLen +
        Nat.size (prgParams M).epsInv) +
        (Cslib.Kolmogorov.sdNat (Nat.size (M + N))).length + 2 * N + cA) : ℕ) : ℕ∞)) :
    Cslib.Kolmogorov.timeBoundedAt
      (pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
        2 ^ (prgParams M).blockLen + M ^ 4 + 2)) x ≤
      ((4 * M ^ 2 + 2 * M + (115 + cA) * lg M : ℕ) : ℕ∞) := by
  let L := lg M
  have hLpos : 1 ≤ L := by simp [L, lg]
  have hMsize : Nat.size M ≤ L := by
    exact (Nat.size_le_log_two_add_one M)
  have hMne : M ≠ 0 := by omega
  have hLleM : L ≤ M := by
    dsimp [L, lg]
    rw [← Nat.size_eq_log_two_add_one hMne]
    exact Nat.size_le_self M
  have hMlt : M < 2 ^ L := by
    dsimp [L, lg]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two M
  have h31 : Nat.size 31 = 5 := by decide
  have h2size : Nat.size 2 = 2 := by decide
  have hblock : Nat.size (prgParams M).blockLen ≤ L + 5 := by
    have hpow : 2 ≤ 2 ^ L := by
      cases hL : L with
      | zero => omega
      | succ k =>
        have hk : 1 ≤ 2 ^ k := by simpa using Nat.one_le_pow' k 1
        simp only [pow_succ]
        omega
    have h18 : 18 ≤ 16 * 2 ^ L := by nlinarith
    have h16 : 16 * M < 16 * 2 ^ L :=
      (Nat.mul_lt_mul_left (by norm_num : 0 < 16)).2 hMlt
    have hbound : 16 * L + 18 < 2 ^ (L + 5) := by
      have hsum : 16 * L + 18 < 32 * 2 ^ L := by
        calc
          16 * L + 18 ≤ 16 * M + 18 := by omega
          _ < 16 * 2 ^ L + 16 * 2 ^ L := by omega
          _ = 32 * 2 ^ L := by ring
      calc
        16 * L + 18 < 32 * 2 ^ L := hsum
        _ = 2 ^ (L + 5) := by rw [Nat.pow_add]; norm_num; ring
    change Nat.size (16 * lg M + 18) ≤ L + 5
    simpa [prgParams] using (Nat.size_le.mpr hbound)
  have hM4 : Nat.size (M ^ 4) ≤ 4 * L := by
    have hpow : M ^ 4 < 2 ^ (4 * L) := by
      calc
        M ^ 4 < (2 ^ L) ^ 4 := Nat.pow_lt_pow_left hMlt (by omega)
        _ = 2 ^ (4 * L) := by rw [← Nat.pow_mul]; congr 1; omega
    exact Nat.size_le.mpr hpow
  have hj : Nat.size (M + N) ≤ L + 1 := by
    have h2M : 2 * M < 2 ^ (L + 1) := by
      calc
        2 * M < 2 * 2 ^ L := (Nat.mul_lt_mul_left (by norm_num : 0 < 2)).2 hMlt
        _ = 2 ^ (L + 1) := by rw [Nat.pow_succ]; ring
    apply Nat.size_le.mpr
    exact lt_of_le_of_lt (by omega : M + N ≤ 2 * M) h2M
  have hsd : (Cslib.Kolmogorov.sdNat (Nat.size (M + N))).length ≤ 3 * L + 4 := by
    rw [length_sdNat]
    have h1 := Nat.size_le_self (Nat.size (M + N))
    have h2 := Nat.size_le_self ((Nat.size (M + N)).size)
    omega
  have hbits := bitsPot_prgParams_le M
  have hcost :
      (prgParams M).bitsPot +
        6 * (Nat.size M + Nat.size 31 + Nat.size (prgParams M).blockLen +
          Nat.size (prgParams M).msgLen + Nat.size (prgParams M).epsInv) +
        (Cslib.Kolmogorov.sdNat (Nat.size (M + N))).length + 2 * N + cA ≤
        4 * M ^ 2 + 2 * M + (115 + cA) * L := by
    have hsum : Nat.size M + Nat.size 31 + Nat.size (prgParams M).blockLen +
        Nat.size (prgParams M).msgLen + Nat.size (prgParams M).epsInv ≤ 6 * L + 12 := by
      have hblock' : Nat.size (16 * lg M + 18) ≤ L + 5 := by
        simpa [prgParams] using hblock
      simp only [prgParams, h31, h2size]
      omega
    have hsmall : cA ≤ cA * L := by
      simpa using Nat.mul_le_mul_left cA hLpos
    have hlinear : 39 * L + 76 ≤ 115 * L := by omega
    have hcost' :
        (prgParams M).bitsPot +
          6 * (Nat.size M + Nat.size 31 + Nat.size (prgParams M).blockLen +
            Nat.size (prgParams M).msgLen + Nat.size (prgParams M).epsInv) +
          (Cslib.Kolmogorov.sdNat (Nat.size (M + N))).length + 2 * N + cA ≤
          4 * M ^ 2 + 2 * M + 39 * L + 76 + cA := by omega
    rw [Nat.add_mul]
    omega
  exact hcomp.trans (Nat.cast_le.mpr hcost)

/-- A compressed word passing `T` contradicts the
randomness condition of `T`. -/
private theorem avoided_test_compression_contradiction
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T)
    {pTA : Polynomial ℕ} {cA M N : ℕ} (hM₀ : ∀ M, S.M₀ ≤ M →
      4 * M ^ 2 + 2 * M + (115 + cA) * lg M <
          M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ∧
        M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ≤ r (M ^ 4))
    (hM₀M : S.M₀ ≤ M) (w : List Bool)
    (hw : w.length = M ^ 4)
    (hTw : T (pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
      2 ^ (prgParams M).blockLen + M ^ 4 + 2), w) = true)
    (hcomp : Cslib.Kolmogorov.timeBoundedAt
      (pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
        2 ^ (prgParams M).blockLen + M ^ 4 + 2)) w ≤
      ((4 * M ^ 2 + 2 * M + (115 + cA) * lg M : ℕ) : ℕ∞)) : False := by
  have hthreshold := hM₀ M hM₀M
  have hlt : 4 * M ^ 2 + 2 * M + (115 + cA) * lg M < r (M ^ 4) :=
    hthreshold.1.trans_le hthreshold.2
  have hcomp' := lt_of_le_of_lt hcomp (Nat.cast_lt.mpr hlt)
  have hrandom := hT.random _ w hTw
  rw [hw] at hrandom
  exact (not_lt_of_ge hrandom) hcomp'

/-- A random word gives a hitting seed: given the compression from avoidance for the test `gW`
and the two coin thresholds, for every yes-instance and every word `w` of length `M⁴` that passes
`T` at the clock `t₀`, some seed of the generator on `w` makes the verifier accept. -/
theorem SqrtSetup.hit_of_yes {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T) {pTA : Polynomial ℕ} {cA : ℕ}
    (hA : ∀ (P : NWParams) (hP : P.Valid) (x a : List Bool) (j : ℕ),
      x.length = P.msgLen → P.m + a.length ≤ 2 ^ j →
      (1 : ℝ) / P.epsInv ≤
        ((Finset.univ.filter fun y : Fin P.m → Bool =>
          S.gW (2 ^ j, (a, List.ofFn y)) = true).dens : ℝ) →
      (∀ z : Fin P.seedLen → Bool,
        S.gW (2 ^ j, (a, List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
          (weakDesign P hP) (codeFn P x) z))) = false) →
      Cslib.Kolmogorov.timeBoundedAt
        (pTA.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv)) x ≤
        ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
            Nat.size P.msgLen + Nat.size P.epsInv) +
          (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + cA : ℕ) : ℕ∞))
    (hM₀ : ∀ M, S.M₀ ≤ M →
      4 * M ^ 2 + 2 * M + (115 + cA) * lg M <
          M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ∧
        M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ≤ r (M ^ 4))
    (i : Cslib.Kolmogorov.MINKT.Instance) (hi : i ∈ Cslib.Kolmogorov.MINKT) (w : List Bool)
    (hw : w.length = (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length) ^ 4)
    (hTw : T (pTA.eval (2 ^ Nat.size (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length +
        (Cslib.Kolmogorov.MINKT.enc i).length) +
      S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length + 31 +
      2 ^ (prgParams (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)).blockLen +
      (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length) ^ 4 + 2), w) = true) :
    S.hit i w = true := by
    classical
    let N := (Cslib.Kolmogorov.MINKT.enc i).length
    let M := S.rpCoinLen.eval N
    let P := prgParams M
    let j := Nat.size (M + N)
    have hN : 1 ≤ N := by
      dsimp [N]
      obtain ⟨x, t, s⟩ := i
      simp [Cslib.Encoding.length_delimit]
      omega
    have hEval : S.rpCoinLen.eval N = 7020 * N ^ 3 + N + S.M₀ := by
      simp [SqrtSetup.rpCoinLen]
    have hM_eq : M = S.rpCoinLen.eval N := rfl
    have hNM : N ≤ M := by
      change N ≤ S.rpCoinLen.eval N
      rw [hEval]
      omega
    have hM₀M : S.M₀ ≤ M := by
      change S.M₀ ≤ S.rpCoinLen.eval N
      rw [hEval]
      omega
    have hMpos : 1 ≤ M := hN.trans hNM
    have hP : P.Valid := by
      dsimp [P]
      exact prgParams_valid hMpos
    have hfit : P.m + N ≤ 2 ^ j := by
      dsimp [P, j, prgParams]
      exact (Nat.lt_size_self (M + N)).le
    have hyes : 2 ^ M ≤ 2 * Cslib.Complexity.acceptCount S.rpVerifier i M := by
      have hyes0 := SqrtSetup.rpVerifier_yes hT S i hi
      change 2 ^ (S.rpCoinLen.eval N) ≤ _ at hyes0
      simpa only [M] using hyes0
    have hdens := hit_event_has_positive_density S i M j hyes
    by_cases hhit : S.hit i w = true
    · exact hhit
    · have hfalse : S.hit i w = false := by
        cases hv : S.hit i w <;> simp_all
      have havoid := no_hit_implies_test_avoidance S i w M j hM_eq rfl hP hw hfalse
      have hfit' : P.m + (Cslib.Kolmogorov.MINKT.enc i).length ≤ 2 ^ j := by
        change P.m + N ≤ 2 ^ j
        exact hfit
      have hraw := hA P hP w (Cslib.Kolmogorov.MINKT.enc i) j hw hfit' hdens havoid
      have hcomp : Cslib.Kolmogorov.timeBoundedAt
          (pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
            2 ^ (prgParams M).blockLen + M ^ 4 + 2)) w ≤
      ((4 * M ^ 2 + 2 * M + (115 + cA) * lg M : ℕ) : ℕ∞) := by
        apply compressed_word_length_bound hMpos hNM
        simpa only [P, j, prgParams] using hraw
      have hTw' : T (pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
          2 ^ (prgParams M).blockLen + M ^ 4 + 2), w) = true := by
        exact hTw
      exact False.elim (avoided_test_compression_contradiction hT S hM₀ hM₀M w hw hTw' hcomp)

/-! ### Theorem 4.21 -/

/-! The proof of the complementary one-sided verifier is split into the setup, yes-instance, and
no-instance counting steps below. -/

/-- A setup for the additive-gap reduction follows from
`gapMINKT_sqrt_mem_PromiseZPP_of_denseRandomTest`: choose a setup, a compression clock, and
thresholds which support the hitting lemma and the density estimate on lengths `M ^ 4`. -/
private theorem additive_gap_setup
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hr : ∀ᶠ m in Filter.atTop, m - c * (Nat.sqrt m * Nat.log 2 m) ≤ r m)
    (hT : DenseRandomTest r (1 / 3) T) :
    ∃ (S : SqrtSetup r c T) (pTA : Polynomial ℕ) (cA : ℕ),
      (∀ (P : NWParams) (hP : P.Valid) (x a : List Bool) (j : ℕ),
        x.length = P.msgLen → P.m + a.length ≤ 2 ^ j →
        (1 : ℝ) / P.epsInv ≤
          ((Finset.univ.filter fun y : Fin P.m → Bool =>
            S.gW (2 ^ j, (a, List.ofFn y)) = true).dens : ℝ) →
        (∀ z : Fin P.seedLen → Bool,
          S.gW (2 ^ j, (a, List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
            (weakDesign P hP) (codeFn P x) z))) = false) →
        Cslib.Kolmogorov.timeBoundedAt
          (pTA.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv)) x ≤
          ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
              Nat.size P.msgLen + Nat.size P.epsInv) +
            (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + cA : ℕ) : ℕ∞)) ∧
      (∀ M, S.M₀ ≤ M →
        4 * M ^ 2 + 2 * M + (115 + cA) * lg M <
            M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ∧
          M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ≤ r (M ^ 4)) ∧
      (∀ M, S.M₀ ≤ M → ∀ τ,
        (1 : ℝ) / 3 ≤
          ((Finset.univ.filter fun y : Fin (M ^ 4) → Bool =>
            T (τ, List.ofFn y) = true).dens : ℝ)) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_sqrtSetup hr hT 0
  obtain ⟨pTA, cA, hA₀⟩ :=
    exists_timeBoundedAt_le_of_avoid S₀.computableInPolyTime_gW
  obtain ⟨M_r, h_r⟩ := Filter.eventually_atTop.1 hr
  obtain ⟨M_d, h_d⟩ := Filter.eventually_atTop.1 hT.dense
  obtain ⟨M_A, h_A⟩ := exists_prg_threshold c (115 + cA)
  let M₀ := max M_A (max M_r M_d)
  let S : SqrtSetup r c T := { S₀ with M₀ := M₀ }
  have hsame : S.gW = S₀.gW := rfl
  have hMpos : ∀ M, M₀ ≤ M → 1 ≤ M := by
    intro M hM
    have hMA : M_A ≤ M := (Nat.le_max_left _ _).trans hM
    by_contra hnot
    have hMzero : M = 0 := by omega
    subst M
    have hbad := h_A 0 (by omega)
    simp [lg] at hbad
  have hMleM4 : ∀ M, M₀ ≤ M → M ≤ M ^ 4 := by
    intro M hM
    have hpos := hMpos M hM
    have hpow : 1 ≤ M ^ 3 := by
      simpa using Nat.pow_le_pow_left hpos 3
    calc
      M = M * 1 := by omega
      _ ≤ M * M ^ 3 := Nat.mul_le_mul_left M hpow
      _ = M ^ 4 := by rw [pow_succ]; ring
  refine ⟨S, pTA, cA, ?_, ?_, ?_⟩
  · intro P hP x a j hx hfit hdens havoid
    simpa only [hsame] using hA₀ P hP x a j hx hfit
      (by simpa only [hsame] using hdens)
      (by intro z; simpa only [hsame] using havoid z)
  · intro M hM
    have hMA : M_A ≤ M := (Nat.le_max_left _ _).trans hM
    have hML : M_r ≤ M :=
      (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hM)
    have hMD : M_d ≤ M :=
      (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hM)
    have hM4 : M ≤ M ^ 4 := hMleM4 M hM
    have hM4A : M_A ≤ M ^ 4 := hMA.trans hM4
    have hM4r : M_r ≤ M ^ 4 := hML.trans hM4
    exact ⟨h_A M hMA, h_r (M ^ 4) hM4r⟩
  · intro M hM τ
    have hMD : M_d ≤ M :=
      (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hM)
    exact h_d (M ^ 4) ((hMD).trans (hMleM4 M hM)) τ

/-- The opposite verifier accepts every yes-instance because
`gapMINKT_sqrt_mem_PromiseZPP_of_denseRandomTest`: every coin assignment makes the complementary
verifier accept a yes-instance. -/
private theorem coVerifier_accepts_yes_instances
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hT : DenseRandomTest r (1 / 3) T) (S : SqrtSetup r c T)
    {pTA : Polynomial ℕ} {cA : ℕ}
    (hA : ∀ (P : NWParams) (hP : P.Valid) (x a : List Bool) (j : ℕ),
      x.length = P.msgLen → P.m + a.length ≤ 2 ^ j →
      (1 : ℝ) / P.epsInv ≤
        ((Finset.univ.filter fun y : Fin P.m → Bool =>
          S.gW (2 ^ j, (a, List.ofFn y)) = true).dens : ℝ) →
      (∀ z : Fin P.seedLen → Bool,
        S.gW (2 ^ j, (a, List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
          (weakDesign P hP) (codeFn P x) z))) = false) →
      Cslib.Kolmogorov.timeBoundedAt
        (pTA.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv)) x ≤
        ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
            Nat.size P.msgLen + Nat.size P.epsInv) +
          (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + cA : ℕ) : ℕ∞))
    (hM₀ : ∀ M, S.M₀ ≤ M →
      4 * M ^ 2 + 2 * M + (115 + cA) * lg M <
          M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ∧
        M ^ 4 - c * (Nat.sqrt (M ^ 4) * Nat.log 2 (M ^ 4)) ≤ r (M ^ 4))
    (C : ℕ) (p : Polynomial ℕ) (i : Cslib.Kolmogorov.MINKT.Instance)
    (hi : i ∈ (Cslib.Kolmogorov.GapMINKT (sqrtGap C)
      (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
      (fun _ _ => Nat.le_add_right _ _)).yes)
    (coins : Fin (S.coCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length) → Bool) :
    S.coVerifier pTA (i, List.ofFn coins) = true := by
  classical
  have hiM : i ∈ Cslib.Kolmogorov.MINKT := by
    simpa [Cslib.Kolmogorov.GapMINKT, Cslib.Kolmogorov.GapMINKT.yesSet] using hi
  let N := (Cslib.Kolmogorov.MINKT.enc i).length
  let M := S.rpCoinLen.eval N
  let k' := M ^ 4
  let w := List.ofFn coins
  let τ := pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
    2 ^ (prgParams M).blockLen + k' + 2)
  let w₁ := w.take k'
  let w₂ := (w.drop k').take k'
  have hcoinLen : S.coCoinLen.eval N = 2 * k' := by
    calc
      S.coCoinLen.eval N = 2 * (S.rpCoinLen.eval N) ^ 4 := S.coCoinLen_eval N
      _ = 2 * k' := by rfl
  have hlen : w.length = 2 * k' := by
    change List.length (List.ofFn coins) = 2 * k'
    simp only [List.length_ofFn]
    simpa only [N] using hcoinLen
  have hw₁ : w₁.length = k' := by
    simp [w₁, List.length_take, hlen]
    omega
  have hw₂ : w₂.length = k' := by
    simp [w₂, List.length_take, List.length_drop, hlen]
    omega
  by_cases ha : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size
  · simp [SqrtSetup.coVerifier, ha, SqrtSetup.rpVerifier]
  · have hs : i.size + 1 ≤ i.string.length + Cslib.Kolmogorov.copyOverhead := by
      omega
    by_cases hb : 2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁
    · have hbudget : 2 ^ (i.size + 1) ≤
          2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) := by
        rcases hb with ht | hn
        · calc
            2 ^ (i.size + 1) ≤ 2 ^ (i.string.length + Cslib.Kolmogorov.copyOverhead) :=
              Nat.pow_le_pow_right (by norm_num) hs
            _ = 2 ^ i.string.length * 2 ^ Cslib.Kolmogorov.copyOverhead := pow_add _ _ _
            _ ≤ i.time * 2 ^ Cslib.Kolmogorov.copyOverhead :=
              Nat.mul_le_mul_right _ ht
            _ = 2 ^ Cslib.Kolmogorov.copyOverhead * i.time := Nat.mul_comm _ _
            _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) :=
              Nat.mul_le_mul
                (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_succ _)
        · calc
            2 ^ (i.size + 1) ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * 1 := by rw [Nat.mul_one]
            _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) :=
              Nat.mul_le_mul_left _ (by omega)
      have hsearch : S.rpVerifier (i, []) = true := by
        simp only [SqrtSetup.rpVerifier, ite_eq_right ha, ite_eq_left hb]
        exact (minktSearch_eq_true_iff hbudget).2 hiM
      simp [SqrtSetup.coVerifier, ha, hb, hsearch]
    · have hcase : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size ∨
          2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁) := by
        tauto
      unfold SqrtSetup.coVerifier
      rw [ite_eq_right hcase]
      by_cases hT₁ : T (τ, w₁) = true
      · rw [ite_eq_left hT₁]
        apply SqrtSetup.hit_of_yes hT S hA hM₀ i hiM w₁ hw₁
        simpa [N, M, k', w, w₁, τ, prgParams] using hT₁
      · have hT₁' : T (τ, w₁) = false := Bool.eq_false_of_not_eq_true hT₁
        by_cases hT₂ : T (τ, w₂) = true
        · rw [ite_eq_right hT₁, ite_eq_left hT₂]
          apply SqrtSetup.hit_of_yes hT S hA hM₀ i hiM w₂ hw₂
          simpa [N, M, k', w, w₂, τ, prgParams] using hT₂
        · rw [ite_eq_right hT₁, ite_eq_right hT₂]

/-- The opposite verifier rejects every no-instance because
`gapMINKT_sqrt_mem_PromiseZPP_of_denseRandomTest`: on a no-instance, the verifier rejects at
least half of its coin words, using the density bound on each of its two independent blocks. -/
private theorem coVerifier_rejects_no_instances
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (S : SqrtSetup r c T) (pTA : Polynomial ℕ) {C : ℕ} {p : Polynomial ℕ}
    (hsound : ∀ (i : Cslib.Kolmogorov.MINKT.Instance) (coins : List Bool),
      i ∈ (Cslib.Kolmogorov.GapMINKT (sqrtGap C)
        (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
        (fun _ _ => Nat.le_add_right _ _)).no → S.rpVerifier (i, coins) = false)
    (hdense : ∀ M, S.M₀ ≤ M → ∀ τ,
      (1 : ℝ) / 3 ≤
        ((Finset.univ.filter fun y : Fin (M ^ 4) → Bool =>
          T (τ, List.ofFn y) = true).dens : ℝ))
    (i : Cslib.Kolmogorov.MINKT.Instance)
    (hi : i ∈ (Cslib.Kolmogorov.GapMINKT (sqrtGap C)
      (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
      (fun _ _ => Nat.le_add_right _ _)).no) :
    2 ^ S.coCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length ≤
      2 * (Finset.univ.filter fun coins :
        Fin (S.coCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length) → Bool =>
        S.coVerifier pTA (i, List.ofFn coins) = false).card := by
  classical
  let N := (Cslib.Kolmogorov.MINKT.enc i).length
  let M := S.rpCoinLen.eval N
  let k := M ^ 4
  have hcoinLen : S.coCoinLen.eval N = 2 * k := by
    rw [S.coCoinLen_eval]
  by_cases htriv : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size ∨
      2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁
  · have hrp : S.rpVerifier (i, []) = false := hsound i [] hi
    have hcard : (Finset.univ.filter fun coins :
        Fin (S.coCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length) → Bool =>
          S.coVerifier pTA (i, List.ofFn coins) = false).card =
          2 ^ S.coCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length := by
      simp only [SqrtSetup.coVerifier, htriv, hrp, ite_true, Finset.filter_true]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard]
    omega
  · have hM₀ : S.M₀ ≤ M := by
      dsimp [M, SqrtSetup.rpCoinLen]
      simp
    have hhit (w : List Bool) : S.hit i w = false := by
      unfold SqrtSetup.hit
      apply List.any_eq_false.mpr
      intro z hz
      simpa [N] using hsound i
        (nwOut (prgParams (S.rpCoinLen.eval (Cslib.Kolmogorov.MINKT.enc i).length)) w z) hi
    let τ := pTA.eval (2 ^ Nat.size (M + N) + M + 31 +
      2 ^ (prgParams M).blockLen + k + 2)
    let good : Finset (Fin k → Bool) := Finset.univ.filter fun y =>
      T (τ, List.ofFn y) = true
    let bad : Finset (Fin k → Bool) := Finset.univ.filter fun y =>
      T (τ, List.ofFn y) = false
    let e : (Fin (S.coCoinLen.eval N) → Bool) ≃ (Fin (2 * k) → Bool) :=
      Equiv.arrowCongr (finCongr hcoinLen) (Equiv.refl Bool)
    let accept : Finset (Fin (S.coCoinLen.eval N) → Bool) := Finset.univ.filter fun coins =>
      S.coVerifier pTA (i, List.ofFn coins) = true
    let reject : Finset (Fin (S.coCoinLen.eval N) → Bool) := Finset.univ.filter fun coins =>
      S.coVerifier pTA (i, List.ofFn coins) = false
    let accept₂ : Finset (Fin (2 * k) → Bool) := Finset.univ.filter fun coins =>
      S.coVerifier pTA (i, List.ofFn coins) = true
    let reject₂ : Finset (Fin (2 * k) → Bool) := Finset.univ.filter fun coins =>
      S.coVerifier pTA (i, List.ofFn coins) = false
    have hdens : (1 : ℝ) / 3 ≤ (good.dens : ℝ) := by
      simpa [good, τ, N, M, k] using hdense M hM₀ τ
    have hdens' : (1 : ℝ) / 3 ≤ (good.card : ℝ) / (2 : ℝ) ^ k := by
      simpa [Finset.nnratCast_dens, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] using hdens
    have hgood : 2 ^ k ≤ 3 * good.card := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hdens'
      have h' : (2 : ℝ) ^ k ≤ 3 * (good.card : ℝ) := by nlinarith
      exact_mod_cast h'
    have hpartition : good.card + bad.card = 2 ^ k := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → Bool)))
        (p := fun y => T (τ, List.ofFn y) = true)
      simpa [good, bad] using h
    have hbad : 3 * bad.card ≤ 2 * 2 ^ k := by omega
    have hblock0 (coins : Fin (2 * k) → Bool) :
        (List.ofFn coins).take k =
          List.ofFn (Cslib.BitString.block coins (0 : Fin 2)) := by
      simpa [Cslib.BitString.listBlock] using
        (Cslib.BitString.listBlock_ofFn coins (0 : Fin 2))
    have hblock1 (coins : Fin (2 * k) → Bool) :
        ((List.ofFn coins).drop k).take k =
          List.ofFn (Cslib.BitString.block coins (1 : Fin 2)) := by
      simpa [Cslib.BitString.listBlock] using
        (Cslib.BitString.listBlock_ofFn coins (1 : Fin 2))
    have hblock1' (coins : Fin (2 * k) → Bool) :
        (List.ofFn coins).drop k =
          List.ofFn (Cslib.BitString.block coins (1 : Fin 2)) := by
      have htake : ((List.ofFn coins).drop k).take k = (List.ofFn coins).drop k := by
        apply (List.take_eq_self_iff _).2
        simp only [List.length_drop, List.length_ofFn]
        omega
      rw [hblock1 coins] at htake
      exact htake.symm
    have hdrop (coins : Fin (2 * k) → Bool) :
        List.take k (List.drop k (List.ofFn coins)) =
          List.drop k (List.ofFn coins) := by
      apply (List.take_eq_self_iff _).2
      simp only [List.length_drop, List.length_ofFn]
      omega
    have haccept_iff (coins : Fin (2 * k) → Bool) :
        S.coVerifier pTA (i, List.ofFn coins) = true ↔
          T (τ, List.ofFn (Cslib.BitString.block coins (0 : Fin 2))) = false ∧
            T (τ, List.ofFn (Cslib.BitString.block coins (1 : Fin 2))) = false := by
      have htmp : S.coVerifier pTA (i, List.ofFn coins) = true ↔
          T (τ, (List.ofFn coins).take k) = false ∧
            T (τ, (List.ofFn coins).drop k) = false := by
        have hbase : S.coVerifier pTA (i, List.ofFn coins) = true ↔
            T (τ, (List.ofFn coins).take k) = false ∧
              T (τ, ((List.ofFn coins).drop k).take k) = false := by
          dsimp [SqrtSetup.coVerifier, N, M, k, τ]
          simp only [ite_eq_right htriv]
          cases h1 : T (τ, (List.ofFn coins).take k) <;>
            cases h2 : T (τ, ((List.ofFn coins).drop k).take k) <;>
              simp [hhit]
        simpa only [hdrop coins] using hbase
      simpa only [hblock0 coins, hblock1' coins] using htmp
    have haccept_card : accept₂.card = bad.card * bad.card := by
      have hset : accept₂ = Finset.univ.filter fun coins : Fin (2 * k) → Bool =>
          ∀ j : Fin 2, T (τ, List.ofFn (Cslib.BitString.block coins j)) = false := by
        ext coins
        simp only [accept₂, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [haccept_iff]
        constructor
        · rintro ⟨h0, h1⟩ j
          fin_cases j
          · simpa using h0
          · simpa using h1
        · intro h
          exact ⟨h 0, h 1⟩
      rw [hset]
      rw [Cslib.BitString.card_filter_forall_block 2 k
        (fun y : Fin k → Bool => T (τ, List.ofFn y) = false)]
      change (Finset.univ.filter fun y : Fin k → Bool =>
        T (τ, List.ofFn y) = false).card ^ 2 =
          (Finset.univ.filter fun y : Fin k → Bool =>
            T (τ, List.ofFn y) = false).card *
              (Finset.univ.filter fun y : Fin k → Bool =>
                T (τ, List.ofFn y) = false).card
      exact pow_two _
    have htotal₂ : accept₂.card + reject₂.card = 2 ^ (2 * k) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * k) → Bool)))
        (p := fun coins => S.coVerifier pTA (i, List.ofFn coins) = true)
      simpa [accept₂, reject₂, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] using h
    have hquad : 2 * (bad.card * bad.card) ≤ (2 ^ k) * (2 ^ k) := by
      have hmul := Nat.mul_le_mul hbad hbad
      nlinarith
    have hpow : (2 ^ k) * (2 ^ k) = 2 ^ (2 * k) := by
      calc
        (2 ^ k) * (2 ^ k) = (2 ^ k) ^ 2 := by rw [pow_two]
        _ = 2 ^ (k * 2) := by rw [← pow_mul]
        _ = 2 ^ (2 * k) := by congr 1; omega
    have hhalf₂ : 2 * accept₂.card ≤ 2 ^ (2 * k) := by
      calc
        2 * accept₂.card = 2 * (bad.card * bad.card) := by rw [haccept_card]
        _ ≤ (2 ^ k) * (2 ^ k) := hquad
        _ = 2 ^ (2 * k) := hpow
    have hlist (coins : Fin (S.coCoinLen.eval N) → Bool) :
        List.ofFn (e coins) = List.ofFn coins := by
      simpa [e, Equiv.arrowCongr, Function.comp_def, finCongr_symm_apply] using
        (List.ofFn_congr hcoinLen coins).symm
    have haccept_eq : accept.card = accept₂.card := by
      apply Finset.card_equiv e
      intro coins
      have hword := hlist coins
      simp only [accept, accept₂, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hword]
    have hreject_eq : reject.card = reject₂.card := by
      apply Finset.card_equiv e
      intro coins
      have hword := hlist coins
      simp only [reject, reject₂, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hword]
    have htotal : accept.card + reject.card = 2 ^ S.coCoinLen.eval N := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (S.coCoinLen.eval N) → Bool)))
        (p := fun coins => S.coVerifier pTA (i, List.ofFn coins) = true)
      simpa [accept, reject, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] using h
    have hhalf : 2 * accept.card ≤ 2 ^ S.coCoinLen.eval N := by
      rw [haccept_eq, hcoinLen]
      exact hhalf₂
    have hresult : 2 ^ S.coCoinLen.eval N ≤ 2 * reject.card := by omega
    simpa [reject, N] using hresult
/-- From the lower bound `m − c √m log m ≤ r m` and a dense random test, the additive gap problem
is in `PromiseRP ∩ PromiseCoRP` for suitable `C` and `p`. -/
theorem gapMINKT_sqrt_mem_PromiseZPP_of_denseRandomTest
    {r : ℕ → ℕ} {c : ℕ} {T : ℕ × List Bool → Bool}
    (hr : ∀ᶠ m in Filter.atTop, m - c * (Nat.sqrt m * Nat.log 2 m) ≤ r m)
    (hT : DenseRandomTest r (1 / 3) T) :
    ∃ (C : ℕ) (p : Polynomial ℕ),
      Cslib.Kolmogorov.GapMINKT (sqrtGap C)
          (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
          (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseRP Cslib.Kolmogorov.MINKT.enc ∩
          Cslib.Complexity.PromiseCoRP Cslib.Kolmogorov.MINKT.enc := by
  classical
  obtain ⟨S, pTA, cA, hA, hM₀, hDense⟩ :=
    additive_gap_setup hr hT
  obtain ⟨C, p, hp, hsound⟩ := S.exists_rpVerifier_sound
  have hRP : Cslib.Kolmogorov.GapMINKT (sqrtGap C)
      (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
      (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseRP Cslib.Kolmogorov.MINKT.enc :=
    S.mem_PromiseRP hT hsound
  have hCo : Cslib.Kolmogorov.GapMINKT (sqrtGap C)
      (fun n t => t + p.eval (n + t)) (le_sqrtGap C)
      (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseCoRP Cslib.Kolmogorov.MINKT.enc := by
    apply (Cslib.Complexity.mem_PromiseCoRP_iff).2
    refine ⟨S.coCoinLen, S.coVerifier pTA,
      S.computableInPolyTime_coVerifier hT pTA, ?_, ?_⟩
    · intro i hi coins
      exact coVerifier_accepts_yes_instances
        hT S hA hM₀ C p i hi coins
    · intro i hi
      exact coVerifier_rejects_no_instances
        S pTA hsound hDense i hi
  exact ⟨C, p, ⟨hRP, hCo⟩⟩

/-- If `n − c √n log n ≤ r n < n` for large `n` and `(MINKT[r], D^KT)` has an errorless algorithm
with failure probability `1/(6m)`, then `GapMINKT` with the additive gap
`s + C (lg n (√s + 1) + lg² n)` and time slack `p` is in `PromiseRP ∩ PromiseCoRP`. -/
theorem gapMINKT_sqrt_mem_PromiseZPP_of_AvgDeltaP
    {r : ℕ → ℕ} {c : ℕ}
    (hr : ∀ᶠ n in Filter.atTop, n - c * (Nat.sqrt n * Nat.log 2 n) ≤ r n ∧ r n < n)
    (havg : randDist r ∈ Cslib.Complexity.AvgDeltaP hDelta) :
    ∃ (C : ℕ) (p : Polynomial ℕ),
      Cslib.Kolmogorov.GapMINKT
        (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) + (Nat.log 2 n + 1) ^ 2))
        (fun n t => t + p.eval (n + t))
        (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseRP Cslib.Kolmogorov.MINKT.enc ∩
          Cslib.Complexity.PromiseCoRP Cslib.Kolmogorov.MINKT.enc := by
  obtain ⟨T, hT⟩ := exists_denseRandomTest (hr.mono fun _ h => h.2) havg
  exact gapMINKT_sqrt_mem_PromiseZPP_of_denseRandomTest (hr.mono fun _ h => h.1) hT

/-- If `DistNP ⊆ AvgP`, then `GapMINKT` with the additive gap `s + C (lg n (√s + 1) + lg² n)` is
in `PromiseRP ∩ PromiseCoRP`. -/
theorem gapMINKT_sqrt_mem_PromiseZPP_of_DistNP_subset_AvgP
    (hAvg : Cslib.Complexity.DistNP ⊆ Cslib.Complexity.AvgP) :
    ∃ (C : ℕ) (p : Polynomial ℕ),
      Cslib.Kolmogorov.GapMINKT
        (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) + (Nat.log 2 n + 1) ^ 2))
        (fun n t => t + p.eval (n + t))
        (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseRP Cslib.Kolmogorov.MINKT.enc ∩
          Cslib.Complexity.PromiseCoRP Cslib.Kolmogorov.MINKT.enc := by
  refine gapMINKT_sqrt_mem_PromiseZPP_of_AvgDeltaP (c := 1)
    (Filter.eventually_atTop.2 ⟨2, fun n hn => ⟨?_, by omega⟩⟩)
    (randDist_mem_AvgDeltaP_of_DistNP_subset_AvgP hAvg computableInPolyTime_sub_one
      (fun n => Nat.sub_le n 1))
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have h2 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have : 1 ≤ Nat.sqrt n * Nat.log 2 n := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- If `DistNP ⊆ AvgP` and `PromiseBPP ⊆ PromiseP`, then `GapMINKT` with the additive gap is in
`PromiseP`. -/
theorem gapMINKT_sqrt_mem_PromiseP_of_PromiseBPP_subset_PromiseP
    (hAvg : Cslib.Complexity.DistNP ⊆ Cslib.Complexity.AvgP)
    (hderand : Cslib.Complexity.PromiseBPP Cslib.Kolmogorov.MINKT.enc ⊆
      Cslib.Complexity.PromiseP Cslib.Kolmogorov.MINKT.enc) :
    ∃ (C : ℕ) (p : Polynomial ℕ),
      Cslib.Kolmogorov.GapMINKT
        (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) + (Nat.log 2 n + 1) ^ 2))
        (fun n t => t + p.eval (n + t))
        (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseP Cslib.Kolmogorov.MINKT.enc := by
  obtain ⟨C, p, h⟩ := gapMINKT_sqrt_mem_PromiseZPP_of_DistNP_subset_AvgP hAvg
  exact ⟨C, p, hderand (Cslib.Complexity.PromiseRP_subset_PromiseBPP h.1)⟩

end Cslib.Kolmogorov.Hirahara18

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.HardnessEncoding in
/-- If a language in `E` has circuit complexity at least `2^{γ n}` at all large lengths, then
`PromiseBPP ⊆ PromiseP`. -/
theorem PromiseBPP_subset_PromiseP_of_eventually_two_pow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E Turing.MultiTapeTM.encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ (γ * n) ≤
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (L.slice n)))
    {α : Type} (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseP enc :=
  PromiseBPP_subset_PromiseP_of_isAverageCaseHard
    (HardnessEncoding.encodedLanguage_mem_E hL (blockFactor γ))
    (c := hardnessDivisor γ) (by unfold hardnessDivisor; positivity)
    (by simpa only [slice_encodedLanguage] using
      eventually_isAverageCaseHard_encodedSlice hγ hard)
    enc

end Cslib.Complexity

namespace Cslib.Kolmogorov.Hirahara18

open Cslib.Kolmogorov.NW

/-! ### Theorem 4.24 -/

/-- The data of the decider for the multiplicative gap: the constants of the compressibility of
generator outputs, the compression from avoidance for the test `gT T`, and a length threshold
`n₁` beyond which `T` is dense at every length `≥ lg n₁`. -/
structure MulSetup (T : ℕ × List Bool → Bool) (k : ℕ) where
  /-- The clock polynomial of the compressibility of generator outputs. -/
  q₁ : Polynomial ℕ
  /-- The additive constant of the compressibility of generator outputs. -/
  cD : ℕ
  /-- Generator outputs are compressible. -/
  hq₁ : ∀ (P : NWParams) (x z d₀ : List Bool) (t k' : ℕ),
    Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor d₀ t = some x → t ≤ 2 ^ k' →
    P.msgLen ≤ 2 ^ k' → P.q ≤ 2 ^ k' → P.m ≤ 2 ^ k' → 2 ^ P.blockLen ≤ 2 ^ k' →
    z.length = P.seedLen →
    Cslib.Kolmogorov.timeBoundedAt (q₁.eval (2 ^ k' + (nwOutDesc P z d₀).length)) (nwOut P x z) ≤
      (((Cslib.Kolmogorov.sdNat k').length + (nwOutDesc P z d₀).length + cD : ℕ) : ℕ∞)
  /-- The clock polynomial of the compression from avoidance. -/
  pTA : Polynomial ℕ
  /-- The additive constant of the compression from avoidance. -/
  cA : ℕ
  /-- The compression from avoidance for the test `gT T`. -/
  hA : ∀ (P : NWParams) (hP : P.Valid) (x a : List Bool) (j : ℕ),
    x.length = P.msgLen → P.m + a.length ≤ 2 ^ j →
    (1 : ℝ) / P.epsInv ≤
      ((Finset.univ.filter fun y : Fin P.m → Bool =>
        gT T (2 ^ j, (a, List.ofFn y)) = true).dens : ℝ) →
    (∀ z : Fin P.seedLen → Bool,
      gT T (2 ^ j, (a, List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
        (weakDesign P hP) (codeFn P x) z))) = false) →
    Cslib.Kolmogorov.timeBoundedAt
      (pTA.eval (2 ^ j + P.m + P.q + 2 ^ P.blockLen + P.msgLen + P.epsInv)) x ≤
      ((P.bitsPot + 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
          Nat.size P.msgLen + Nat.size P.epsInv) +
        (Cslib.Kolmogorov.sdNat j).length + 2 * a.length + cA : ℕ) : ℕ∞)
  /-- The length threshold. -/
  n₁ : ℕ
  /-- The threshold is large, and `T` is `1/3`-dense at every length `≥ lg n₁`. -/
  hn₁ : 2 ^ (6 * k + 7) ≤ n₁ ∧ 2 ^ 20 ≤ n₁ ∧ Cslib.Kolmogorov.copyOverhead ≤ n₁ ∧
    ∀ m', lg n₁ ≤ m' → ∀ τ, (1 : ℝ) / 3 ≤
      ((Finset.univ.filter fun y : Fin m' → Bool => T (τ, List.ofFn y) = true).dens : ℝ)

namespace MulSetup

variable {T : ℕ × List Bool → Bool} {k : ℕ} (S : MulSetup T k)

/-- The constant `e_j` of the bound `|sdNat jM| ≤ 3 lg n + e_j`. -/
def ej : ℕ := 3 * (Nat.size (3 * S.q₁.natDegree + Nat.size (S.q₁.eval 1) + 6) + 1) + 1

/-- The size threshold `C₀ = 2560 k + 140 + cD + cA + e_j` (in units of `lg n`). -/
def C₀ : ℕ := 2560 * k + 140 + S.cD + S.cA + S.ej

/-- The exponent of the test clock in the main case. -/
def jM (n s t : ℕ) : ℕ :=
  Nat.size (S.q₁.eval (2 ^ kExp n t + 4 * s + 8 * lg n + 20) + 4 * s)

/-- The deterministic decider: accept if `n + c₀ ≤ s`; decide exactly by search if `2^n ≤ t`,
`n < n₁` or `s < C₀ lg n`; otherwise accept iff `T` rejects every output of the generator on `x`
with parameters `mulParams k n s`. -/
noncomputable def mulDecider (i : Cslib.Kolmogorov.MINKT.Instance) : Bool :=
  let n := i.string.length
  if n + Cslib.Kolmogorov.copyOverhead ≤ i.size then true
  else if 2 ^ n ≤ i.time ∨ n < S.n₁ ∨ i.size < S.C₀ * lg n then
    minktSearch i (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
      (2 * n + 2) ^ S.C₀)
  else (allWords (mulParams k n i.size).seedLen).all fun z =>
    !T (2 ^ S.jM n i.size i.time, nwOut (mulParams k n i.size) i.string z)

/-- The test performed on one seed in the main case of `mulDecider`. -/
private def computableInPolyTime_mulDecider_mainTest
    (i : Cslib.Kolmogorov.MINKT.Instance) (z : List Bool) : Bool :=
  !T (2 ^ S.jM i.string.length i.size i.time,
    nwOut (mulParams k i.string.length i.size) i.string z)

/-- The list of all seed words for `mulDecider` is polynomial-time computable. The exponent
`max (40 * k) 1` covers the degenerate case `k = 0`. -/
private theorem computableInPolyTime_mulDecider_seedEnumeration :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        allWords (mulParams k i.string.length i.size).seedLen)
      Cslib.Kolmogorov.MINKT.enc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) := by
  let Q := max (40 * k) 1
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => i.string.length)
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string
  have hsize : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => i.size)
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encUnary :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_size
  have hseedLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => (mulParams k i.string.length i.size).seedLen)
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encUnary := by
    have hblk : Turing.MultiTapeTM.ComputableInPolyTime
        (fun i : Cslib.Kolmogorov.MINKT.Instance => blk i.string.length)
        Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encUnary := by
      unfold blk lg
      have hlg := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
        ((_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two).comp hlen)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
      exact _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
        (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
          (Turing.MultiTapeTM.ComputableInPolyTime.const 10) hlg)
        (Turing.MultiTapeTM.ComputableInPolyTime.const 54)
    have hformula (n s : ℕ) : (mulParams k n s).seedLen = Q * blk n := by
      by_cases hk : k = 0
      · simp [Q, hk, mulParams, NWParams.seedLen.eq_1]
      · have hkpos : 0 < 40 * k := by omega
        have hkone : 1 ≤ 40 * k := by omega
        rw [NWParams.seedLen.eq_1, mulParams]
        dsimp only [Q]
        rw [max_eq_left hkone, Nat.sub_add_cancel hkone]
    simpa only [hformula] using
      (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
        (Turing.MultiTapeTM.ComputableInPolyTime.const Q) hblk)
  have hbudget : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        (2 ^ 54 * (2 * i.string.length + 2) ^ 10) ^ Q)
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encUnary := by
    have hlinear := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hlen)
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow Q).comp
      (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
        (Turing.MultiTapeTM.ComputableInPolyTime.const (2 ^ 54))
        ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 10).comp hlinear))
  apply computableInPolyTime_allWords hseedLen hbudget
  intro i
  rw [show (mulParams k i.string.length i.size).seedLen = Q * blk i.string.length from by
    by_cases hk : k = 0
    · simp [Q, hk, mulParams, NWParams.seedLen.eq_1]
    · have hkpos : 0 < 40 * k := by omega
      have hkone : 1 ≤ 40 * k := by omega
      rw [NWParams.seedLen.eq_1, mulParams]
      dsimp only [Q]
      rw [max_eq_left hkone, Nat.sub_add_cancel hkone]]
  calc
    2 ^ (Q * blk i.string.length) = 2 ^ (blk i.string.length * Q) := by rw [Nat.mul_comm]
    _ = (2 ^ blk i.string.length) ^ Q := by rw [Nat.pow_mul]
    _ ≤ (2 ^ 54 * (2 * i.string.length + 2) ^ 10) ^ Q := by
      gcongr
      exact two_pow_blk_le i.string.length

/-- The Nisan–Wigderson generator output for one seed in the main case of `mulDecider` is
polynomial-time computable. -/
private theorem computableInPolyTime_mulDecider_generatorOutput :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        nwOut (mulParams k p.1.string.length p.1.size) p.1.string p.2)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  let input := encProd Cslib.Kolmogorov.MINKT.enc encBits
  have hfst : ComputableInPolyTime (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1)
      input Cslib.Kolmogorov.MINKT.enc := fst Cslib.Kolmogorov.MINKT.enc encBits
  have hn : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1.string.length)
      input encUnary :=
    length_bits.comp (Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string.comp hfst)
  have hs : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1.size) input encUnary :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_size.comp hfst
  have hstr : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1.string)
      input encBits := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string.comp hfst
  have hblk : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => blk p.1.string.length)
      input encUnary := by
    change ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        10 * (Nat.log 2 p.1.string.length + 1) + 54) input encUnary
    exact ((const 10).unary_mul' ((unary_log_two.comp hn).unary_add' (const 1))).unary_add'
      (const 54)
  have hlinear : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => 2 * p.1.string.length + 2)
      input encUnary := ((const 2).unary_mul' hn).unary_add' (const 2)
  have hB : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ 54 * (2 * p.1.string.length + 2) ^ 10) input encUnary :=
    (const (2 ^ 54)).unary_mul' ((unary_pow 10).comp hlinear)
  have h4s : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => 4 * p.1.size) input encUnary :=
    (const 4).unary_mul' hs
  have hparams : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        (p.1.string.length, (40 * k - 1, (blk p.1.string.length, (4 * p.1.size,
          2 ^ 54 * (2 * p.1.string.length + 2) ^ 10))))) input
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) := by
    exact hn.prod ((const (40 * k - 1)).prod (hblk.prod (h4s.prod hB)))
  have hcall : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        ((p.1.string.length, (40 * k - 1, (blk p.1.string.length,
          (4 * p.1.size, 2 ^ 54 * (2 * p.1.string.length + 2) ^ 10)))),
          (p.1.string, p.2))) input Cslib.Kolmogorov.NW.encNWCall := by
    dsimp [Cslib.Kolmogorov.NW.encNWCall]
    exact hparams.prod (hstr.prod (snd Cslib.Kolmogorov.MINKT.enc encBits))
  have hraw := Cslib.Kolmogorov.NW.computableInPolyTime_nwOut.comp hcall
  have hgen : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        nwOut (mulParams k p.1.string.length p.1.size) p.1.string p.2) input encBits := by
    refine hraw.of_enc_eq fun p => ?_
    rcases p with ⟨i, z⟩
    simp only [Function.comp_apply]
    have hguard : 2 ^ blk i.string.length ≤ 2 ^ 54 * (2 * i.string.length + 2) ^ 10 :=
      two_pow_blk_le i.string.length
    simp only [ite_eq_left hguard]
    rw [← nwOut_congr_epsInv (mulParams k i.string.length i.size) 1 i.string z]
    rfl
  exact hgen

/-- The test on a supplied string at the main-case clock of `mulDecider` is polynomial-time
computable. -/
private theorem computableInPolyTime_mulDecider_testAtClock
    (hT : DenseRandomTest (fun n => n / 2) (1 / 3) T) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        !T (2 ^ S.jM p.1.string.length p.1.size p.1.time, p.2))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
  let input := encProd Cslib.Kolmogorov.MINKT.enc encBits
  have hi : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1)
      input Cslib.Kolmogorov.MINKT.enc := fst _ _
  have hn : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1.string.length)
      input encUnary :=
    (length_bits.comp Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string).comp hi
  have hs : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1.size)
      input encUnary := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_size.comp hi
  have ht : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => p.1.time)
      input encUnary := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_time.comp hi
  have hlg : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => lg p.1.string.length)
      input encUnary := by
    change ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        Nat.log 2 p.1.string.length + 1) input encUnary
    exact (unary_log_two.comp hn).unary_add' (const 1)
  have hblk : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool => blk p.1.string.length)
      input encUnary := by
    change ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        10 * lg p.1.string.length + 54) input encUnary
    exact (const 10).unary_mul' hlg |>.unary_add' (const 54)
  have hpowsize {f : Cslib.Kolmogorov.MINKT.Instance × List Bool → ℕ}
      (hf : ComputableInPolyTime f input encUnary) :
      ComputableInPolyTime (fun p => 2 ^ Nat.size (f p)) input encUnary := by
    have hsize : ComputableInPolyTime (fun p => Nat.size (f p)) input encUnary :=
      binary_size.comp (unary_to_binary.comp hf)
    exact binary_to_unary_bounded (binary_two_pow.comp hsize)
      (((const 2).unary_mul' hf).unary_add' (const 1)) (fun p => by
        by_cases hp : f p = 0
        · simp [hp]
        · exact (Turing.MultiTapeTM.two_pow_size_le_two_mul
            (Nat.pos_of_ne_zero hp)).trans (Nat.le_add_right _ _))
  have hlgBound : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 * p.1.string.length + 2) input encUnary :=
    ((const 2).unary_mul' hn).unary_add' (const 2)
  have hpowlg : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ lg p.1.string.length) input encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hlg) hlgBound (fun p => by
      by_cases hn0 : p.1.string.length = 0
      · simp [hn0, lg]
      · have hlog : 2 ^ Nat.log 2 p.1.string.length ≤ p.1.string.length :=
          Nat.pow_log_le_self 2 hn0
        rw [lg, Nat.pow_succ]
        omega)
  have hblkBound : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ 54 * (2 * p.1.string.length + 2) ^ 10) input encUnary :=
    (const (2 ^ 54)).unary_mul'
      ((unary_pow 10).comp hlgBound)
  have hpowblk : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ blk p.1.string.length) input encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hblk) hblkBound
      (fun p => by
        have hlog : 2 ^ lg p.1.string.length ≤ 2 * p.1.string.length + 2 := by
          unfold lg
          rw [pow_succ]
          by_cases hn0 : p.1.string.length = 0
          · simp [hn0]
          · have h := Nat.pow_log_le_self 2 hn0
            omega
        calc
          2 ^ blk p.1.string.length = 2 ^ (10 * lg p.1.string.length + 54) := rfl
          _ = 2 ^ (10 * lg p.1.string.length) * 2 ^ 54 := by rw [pow_add]
          _ = 2 ^ 54 * (2 ^ lg p.1.string.length) ^ 10 := by
            rw [show 10 * lg p.1.string.length = lg p.1.string.length * 10 by omega,
              ← pow_mul]
            ring
          _ ≤ 2 ^ 54 * (2 * p.1.string.length + 2) ^ 10 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 10))
  have hpowk : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ kExp p.1.string.length p.1.time) input encUnary := by
    have heq :
        (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
          2 ^ kExp p.1.string.length p.1.time) =
        fun p => 2 ^ Nat.size p.1.time * 2 ^ blk p.1.string.length *
          2 ^ lg p.1.string.length * 8 := by
      funext p
      simp only [kExp, pow_add]
      norm_num
    rw [heq]
    exact (((hpowsize ht).unary_mul' hpowblk).unary_mul' hpowlg).unary_mul'
      (const 8)
  have harg : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ kExp p.1.string.length p.1.time + 4 * p.1.size +
          8 * lg p.1.string.length + 20) input encUnary :=
    ((hpowk.unary_add' ((const 4).unary_mul' hs)).unary_add'
      ((const 8).unary_mul' hlg)).unary_add' (const 20)
  have hclockInput : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        S.q₁.eval (2 ^ kExp p.1.string.length p.1.time + 4 * p.1.size +
          8 * lg p.1.string.length + 20) + 4 * p.1.size)
      input encUnary :=
    ((unary_eval S.q₁).comp harg).unary_add' ((const 4).unary_mul' hs)
  have hpowj : ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        2 ^ S.jM p.1.string.length p.1.size p.1.time) input encUnary := by
    simpa only [MulSetup.jM] using hpowsize hclockInput
  exact bool_not.comp (hT.polyTime.comp
    (hpowj.prod (snd Cslib.Kolmogorov.MINKT.enc encBits)))

/-- The main-case test composition in `mulDecider` is polynomial-time computable by composing the
generator output with the test at its main-case clock. -/
private theorem computableInPolyTime_mulDecider_testComposition
    (hgen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        nwOut (mulParams k p.1.string.length p.1.size) p.1.string p.2)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        !T (2 ^ S.jM p.1.string.length p.1.size p.1.time, p.2))
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        computableInPolyTime_mulDecider_mainTest S p.1 p.2)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
      !T (2 ^ S.jM p.1.string.length p.1.size p.1.time,
        nwOut (mulParams k p.1.string.length p.1.size) p.1.string p.2))
    (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBool
  exact htest.comp ((Turing.MultiTapeTM.ComputableInPolyTime.fst
    Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits).prod hgen)

/-- The exact-search branch of `mulDecider` is polynomial-time computable when its search budget is
supplied in unary. -/
private theorem computableInPolyTime_mulDecider_searchBranch :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        minktSearch i (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
          (2 * i.string.length + 2) ^ S.C₀))
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBool := by
  have hn := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string
  have ht := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_time
  have hlinear := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
    (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hn)
    (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
  have hpow := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow S.C₀).comp hlinear
  have htime := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' ht
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hN := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
    (Turing.MultiTapeTM.ComputableInPolyTime.const
      (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1))) htime
  have hN₂ := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hN hpow
  exact computableInPolyTime_minktSearch Turing.MultiTapeTM.ComputableInPolyTime.id' hN₂

/-- The main loop of `mulDecider`, which evaluates the test over the polynomially enumerable seed
list, is polynomial-time computable. -/
private theorem computableInPolyTime_mulDecider_mainLoop
    (hseeds : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        allWords (mulParams k i.string.length i.size).seedLen)
      Cslib.Kolmogorov.MINKT.enc
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
    (htest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Kolmogorov.MINKT.Instance × List Bool =>
        computableInPolyTime_mulDecider_mainTest S p.1 p.2)
      (Turing.MultiTapeTM.encProd Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        (allWords (mulParams k i.string.length i.size).seedLen).all fun z =>
          computableInPolyTime_mulDecider_mainTest S i z)
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBool := by
  exact Turing.MultiTapeTM.ComputableInPolyTime.allWithInput
    (list := fun i : Cslib.Kolmogorov.MINKT.Instance =>
      allWords (mulParams k i.string.length i.size).seedLen)
    (test := computableInPolyTime_mulDecider_mainTest S) hseeds htest

/-- The decider is polynomial-time. -/
theorem computableInPolyTime_mulDecider (hT : DenseRandomTest (fun n => n / 2) (1 / 3) T) :
    Turing.MultiTapeTM.ComputableInPolyTime S.mulDecider
      Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBool := by
  let enc := Cslib.Kolmogorov.MINKT.enc
  have hn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => i.string.length) enc
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_string
  have ht := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_time
  have hs := Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_size
  have hfirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        decide (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size)) enc
      Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_le'
      (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hn
        (Turing.MultiTapeTM.ComputableInPolyTime.const Cslib.Kolmogorov.copyOverhead)) hs
  have htimeLt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => decide (i.time < 2 ^ i.string.length)) enc
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt_two_pow' hn ht
  have htimeGe : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => decide (2 ^ i.string.length ≤ i.time)) enc
      Turing.MultiTapeTM.encBool := by
    convert Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp htimeLt using 1
    funext i
    by_cases h : i.time < 2 ^ i.string.length
    · simp [h]
    · have hge : 2 ^ i.string.length ≤ i.time := by omega
      simp [h, hge]
  have hn₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => decide (i.string.length < S.n₁)) enc
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hn
      (Turing.MultiTapeTM.ComputableInPolyTime.const S.n₁)
  have hlog := (_root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two).comp hn
  have hlg := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlog
    (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hthreshold := _root_.Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
    (Turing.MultiTapeTM.ComputableInPolyTime.const S.C₀) hlg
  have hsizeLt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance => decide (i.size < S.C₀ * lg i.string.length)) enc
      Turing.MultiTapeTM.encBool := by
    convert Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hs hthreshold using 1
    funext i
    rfl
  have hcaseB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun i : Cslib.Kolmogorov.MINKT.Instance =>
        decide (2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
          i.size < S.C₀ * lg i.string.length)) enc Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.decide_or htimeGe
      (Turing.MultiTapeTM.ComputableInPolyTime.decide_or hn₁ hsizeLt)
  have hseeds := computableInPolyTime_mulDecider_seedEnumeration (k := k)
  have hgen := computableInPolyTime_mulDecider_generatorOutput (k := k)
  have htest := computableInPolyTime_mulDecider_testAtClock (S := S) hT
  have hbody := computableInPolyTime_mulDecider_testComposition (S := S) hgen htest
  have hmain := computableInPolyTime_mulDecider_mainLoop (S := S) hseeds hbody
  have hsearch := computableInPolyTime_mulDecider_searchBranch (S := S)
  have hrest := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hcaseB hsearch hmain
  have hresult := Turing.MultiTapeTM.ComputableInPolyTime.ite_decide hfirst
    (Turing.MultiTapeTM.ComputableInPolyTime.const true) hrest
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun i : Cslib.Kolmogorov.MINKT.Instance =>
      if i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size then true
      else if 2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
          i.size < S.C₀ * lg i.string.length then
        minktSearch i (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
          (2 * i.string.length + 2) ^ S.C₀)
      else (allWords (mulParams k i.string.length i.size).seedLen).all fun z =>
        !T (2 ^ S.jM i.string.length i.size i.time,
          nwOut (mulParams k i.string.length i.size) i.string z))
    Cslib.Kolmogorov.MINKT.enc Turing.MultiTapeTM.encBool
  exact hresult

/-- In a nontrivial case where the decider
uses exhaustive search, its budget is large enough for that search to recognize every
yes-instance. -/
private theorem mulDecider_search_accepts_yes (i : Cslib.Kolmogorov.MINKT.Instance)
    (hi : i ∈ Cslib.Kolmogorov.MINKT)
    (htrivial : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size))
    (hsearch : 2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
      i.size < S.C₀ * lg i.string.length) :
    S.mulDecider i = true := by
  simp only [mulDecider, ite_eq_right htrivial, ite_eq_left hsearch]
  apply (minktSearch_eq_true_iff ?_).2 hi
  let n := i.string.length
  let c₀ := Cslib.Kolmogorov.copyOverhead
  let C₀ := S.C₀
  have hs : i.size + 1 ≤ n + c₀ := by
    dsimp [n, c₀] at htrivial ⊢
    omega
  rcases hsearch with ht | hn | hsize
  · have he : i.size + 1 ≤ c₀ + S.n₁ + 1 + n := by omega
    have ht' : 2 ^ n ≤ i.time := by simpa [n] using ht
    calc
      2 ^ (i.size + 1) ≤ 2 ^ (c₀ + S.n₁ + 1 + n) :=
        Nat.pow_le_pow_right (by omega) he
      _ = 2 ^ (c₀ + S.n₁ + 1) * 2 ^ n := by rw [Nat.pow_add]
      _ ≤ 2 ^ (c₀ + S.n₁ + 1) * (i.time + 1) := by
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ (c₀ + S.n₁ + 1) * (i.time + 1) * (2 * n + 2) ^ C₀ := by
        exact Nat.le_mul_of_pos_right _ (by positivity)
  · have he : i.size + 1 ≤ c₀ + S.n₁ + 1 := by
      dsimp [n, c₀] at hs hn ⊢
      omega
    calc
      2 ^ (i.size + 1) ≤ 2 ^ (c₀ + S.n₁ + 1) := Nat.pow_le_pow_right (by omega) he
      _ ≤ 2 ^ (c₀ + S.n₁ + 1) * (i.time + 1) := by
        exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 ^ (c₀ + S.n₁ + 1) * (i.time + 1) * (2 * n + 2) ^ C₀ := by
        exact Nat.le_mul_of_pos_right _ (by positivity)
  · have he : i.size + 1 ≤ C₀ * lg n := by
      dsimp [n, C₀] at hsize ⊢
      omega
    have hlog : 2 ^ lg n ≤ 2 * n + 2 := by
      by_cases hn0 : n = 0
      · simp [lg, hn0]
      · have hp := Nat.pow_log_le_self 2 hn0
        dsimp [lg]
        rw [Nat.pow_succ]
        omega
    have hpow : 2 ^ (C₀ * lg n) ≤ (2 * n + 2) ^ C₀ := by
      rw [Nat.mul_comm C₀ (lg n)]
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left hlog C₀
    calc
      2 ^ (i.size + 1) ≤ 2 ^ (C₀ * lg n) := Nat.pow_le_pow_right (by omega) he
      _ ≤ (2 * n + 2) ^ C₀ := hpow
      _ ≤ 2 ^ (c₀ + S.n₁ + 1) * (i.time + 1) * (2 * n + 2) ^ C₀ := by
        exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Beyond the length threshold `21`, `2 ^ (m - 1)` dominates `11 * m + 57`. -/
private theorem mulDecider_clock_exponent_dominates {m : ℕ} (hm : 21 ≤ m) :
    11 * m + 57 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      calc
        11 * (m + 1) + 57 ≤ 2 * (11 * m + 57) := by omega
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ m := by
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ]
          exact Nat.mul_comm _ _

/-- In the main case, the generator outputs are compressible at the clock used by `mulDecider`,
with description length below twice the size parameter. -/
private theorem mulDecider_generator_output_compresses
    (hk : 0 < k)
    (i : Cslib.Kolmogorov.MINKT.Instance) (hi : i ∈ Cslib.Kolmogorov.MINKT)
    (htrivial : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size))
    (hsearch : ¬ (2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
      i.size < S.C₀ * lg i.string.length)) :
    ∀ z ∈ allWords (mulParams k i.string.length i.size).seedLen,
      Cslib.Kolmogorov.timeBoundedAt (2 ^ S.jM i.string.length i.size i.time)
        (nwOut (mulParams k i.string.length i.size) i.string z) < 2 * i.size := by
  push Not at htrivial hsearch
  rcases S.hn₁ with ⟨hn₁pow, hn₁20, hn₁copy, hdense⟩
  obtain ⟨d₀, hd₀, hrun⟩ := Cslib.Kolmogorov.MINKT.mem_iff_exists_universalTMRunFor.mp hi
  intro z hz
  let n := i.string.length
  let s := i.size
  let P := mulParams k n s
  let L := lg n
  let kk := kExp n i.time
  let j := S.jM n s i.time
  have hn₁n : S.n₁ ≤ n := by simpa [n] using hsearch.2.1
  have hn20 : 2 ^ 20 ≤ n := hn₁20.trans hn₁n
  have hnk : 2 ^ (6 * k + 7) ≤ n := hn₁pow.trans hn₁n
  have hn0 : 1 ≤ n := by
    dsimp [n]
    have : 0 < 2 ^ 20 := by positivity
    omega
  have hLlog : 6 * k + 8 ≤ L := by
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hnk
    dsimp [L, lg]
    omega
  have hL20 : 21 ≤ L := by
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn20
    dsimp [L, lg]
    omega
  have hLpos : 1 ≤ L := by omega
  have hsupper : s < n + Cslib.Kolmogorov.copyOverhead := by simpa [s, n] using htrivial
  have hncopy : Cslib.Kolmogorov.copyOverhead ≤ n := hn₁copy.trans hn₁n
  have hsle : s ≤ 2 * n := by dsimp [s, n] at *; omega
  have hspos : 1 ≤ s := by
    have hC : 1 ≤ S.C₀ := by
      dsimp [C₀]
      omega
    have hsize : S.C₀ * lg n ≤ s := by simpa [s, n] using hsearch.2.2
    have : 1 ≤ lg n := by unfold lg; omega
    nlinarith
  have htimeLt : i.time < 2 ^ n := by simpa [n] using hsearch.1
  have hsizeTime : Nat.size i.time ≤ n := Nat.size_le.2 htimeLt
  have hlogN : n < 2 ^ L := by
    simpa [L, lg] using (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have hpowL : 2 ^ (L - 1) ≤ n := by
    have hp := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hsub : L - 1 = Nat.log 2 n := by simp [L, lg]
    simpa [hsub] using hp
  have hLlinear : 11 * L + 57 ≤ n :=
    (mulDecider_clock_exponent_dominates hL20).trans hpowL
  have hblk : blk n = 10 * L + 54 := by simp [blk, L, lg]
  have hblklt : blk n < 2 ^ L := by
    rw [hblk]
    have : 10 * L + 54 < 11 * L + 57 := by omega
    calc
      10 * L + 54 < 11 * L + 57 := this
      _ ≤ 2 ^ (L - 1) := mulDecider_clock_exponent_dominates hL20
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h40klt : 40 * k < 2 ^ L := by
    have hklt : k < 2 ^ k := Nat.lt_two_pow_self
    have hkp : 40 * k < 64 * 2 ^ k := by nlinarith
    calc
      40 * k < 64 * 2 ^ k := hkp
      _ = 2 ^ (k + 6) := by rw [Nat.pow_add]; norm_num; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqsize : Nat.size P.q ≤ L := by
    apply Nat.size_le.2
    dsimp [P, mulParams]
    omega
  have hblsize : Nat.size P.blockLen ≤ L := by
    apply Nat.size_le.2
    change blk n < 2 ^ L
    exact hblklt
  have hmsize : Nat.size P.m ≤ L + 3 := by
    apply Nat.size_le.2
    have h4s : 4 * s < 8 * n := by omega
    have h8n : 8 * n < 2 ^ (L + 3) := by
      calc
        8 * n < 8 * 2 ^ L := Nat.mul_lt_mul_of_pos_left hlogN (by norm_num)
        _ = 2 ^ (L + 3) := by rw [Nat.pow_add]; norm_num; ring
    dsimp [P, mulParams]
    exact h4s.trans h8n
  have hsizeN : Nat.size n = L := by
    rw [Nat.size_eq_log_two_add_one (by omega : n ≠ 0)]
    rfl
  have hseed : P.seedLen = 40 * k * blk n := by
    simp only [P, mulParams, NWParams.seedLen.eq_1,
      Nat.sub_add_cancel (by omega : 1 ≤ 40 * k)]
  have hC0 : 2560 * k ≤ S.C₀ := by dsimp [C₀]; omega
  have hsizeLower : S.C₀ * L ≤ s := by simpa [s, L, n] using hsearch.2.2
  have hseedle : P.seedLen ≤ s := by
    have hseedL : P.seedLen ≤ 2560 * k * L := by
      rw [hseed, hblk]
      nlinarith [hLpos]
    exact hseedL.trans ((Nat.mul_le_mul_right L hC0).trans hsizeLower)
  have hzlen : z.length = P.seedLen := by
    exact (mem_allWords.mp hz).trans (by rfl)
  have hdesc : (nwOutDesc P z d₀).length ≤ s + P.seedLen + 8 * L + 10 := by
    rw [length_nwOutDesc, hzlen]
    have hmsgsize : P.msgLen.size = L := by change n.size = L; exact hsizeN
    have hsum : P.msgLen.size + P.q.size + P.blockLen.size + P.m.size ≤ 4 * L + 3 := by
      omega
    omega
  have hdescClock : (nwOutDesc P z d₀).length ≤ 4 * s + 8 * L + 20 := by
    have h := hdesc
    omega
  have hkkbound : kk ≤ 2 * n := by
    have : kk ≤ n + (11 * L + 57) := by
      dsimp [kk, kExp, hblk]
      omega
    dsimp [kk, n] at this ⊢
    omega
  have hsdlen : (Cslib.Kolmogorov.sdNat kk).length ≤ 3 * L + 4 := by
    rw [Cslib.Kolmogorov.length_sdNat]
    have hsizekk : Nat.size kk ≤ L + 1 := by
      have h2n : 2 * n < 2 ^ (L + 1) := by
        calc
          2 * n < 2 * 2 ^ L := Nat.mul_lt_mul_of_pos_left hlogN (by norm_num)
          _ = 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
      apply Nat.size_le.2
      exact hkkbound.trans_lt h2n
    have hsizeSize : Nat.size (Nat.size kk) ≤ Nat.size kk := Nat.size_le_self _
    omega
  have hqtime : S.q₁.eval (2 ^ kk + (nwOutDesc P z d₀).length) ≤ 2 ^ j := by
    have harg : 2 ^ kk + (nwOutDesc P z d₀).length ≤ 2 ^ kk + 4 * s + 8 * L + 20 := by
      calc
        2 ^ kk + (nwOutDesc P z d₀).length ≤ 2 ^ kk + (4 * s + 8 * L + 20) :=
          Nat.add_le_add_left hdescClock _
        _ = 2 ^ kk + 4 * s + 8 * L + 20 := by omega
    have hmono := eval_mono_nat S.q₁ harg
    have hstrict : S.q₁.eval (2 ^ kk + 4 * s + 8 * L + 20) < 2 ^ j := by
      have hsize := Nat.lt_size_self
        (S.q₁.eval (2 ^ kk + 4 * s + 8 * L + 20) + 4 * s)
      have hsize' : S.q₁.eval (2 ^ kk + 4 * s + 8 * L + 20) + 4 * s < 2 ^ j := by
        simpa [j, MulSetup.jM, L, lg] using hsize
      exact lt_of_le_of_lt (Nat.le_add_right _ _) hsize'
    exact hmono.trans hstrict.le
  have hparams :
      i.time ≤ 2 ^ kk ∧ P.msgLen ≤ 2 ^ kk ∧ P.q ≤ 2 ^ kk ∧ P.m ≤ 2 ^ kk ∧
        2 ^ P.blockLen ≤ 2 ^ kk := by
    have hkkge : Nat.size i.time ≤ kk := by dsimp [kk, kExp]; omega
    have htime : i.time ≤ 2 ^ kk :=
      (Nat.lt_size_self i.time).le.trans (Nat.pow_le_pow_right (by norm_num) hkkge)
    have hLkk : L + 3 ≤ kk := by dsimp [kk, kExp]; omega
    have hmsg : P.msgLen ≤ 2 ^ kk := by
      have hpowL : 2 ^ L ≤ 2 ^ (L + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (L + 3) ≤ 2 ^ kk := Nat.pow_le_pow_right (by norm_num) hLkk
      dsimp [P, mulParams]
      exact hlogN.le.trans (hpowL.trans hpow)
    have hq : P.q ≤ 2 ^ kk := by
      have : 40 * k ≤ 2 ^ kk := h40klt.le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      dsimp [P, mulParams]
      omega
    have hm : P.m ≤ 2 ^ kk := by
      have : 4 * s ≤ 8 * n := by omega
      have hnPow : 8 * n < 2 ^ (L + 3) := by
        calc
          8 * n < 8 * 2 ^ L := Nat.mul_lt_mul_of_pos_left hlogN (by norm_num)
          _ = 2 ^ (L + 3) := by rw [Nat.pow_add]; norm_num; ring
      have : 4 * s ≤ 2 ^ kk := this.trans
        ((hnPow.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      dsimp [P, mulParams]
      exact this
    have hbl : 2 ^ P.blockLen ≤ 2 ^ kk :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [P, mulParams, kk, kExp]; omega)
    exact ⟨htime, hmsg, hq, hm, hbl⟩
  have hqbound := S.hq₁ P i.string z d₀ i.time kk hrun hparams.1 hparams.2.1
    hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 hzlen
  have hbound : Cslib.Kolmogorov.timeBoundedAt (2 ^ j) (nwOut P i.string z) ≤
      (((Cslib.Kolmogorov.sdNat kk).length + (nwOutDesc P z d₀).length + S.cD : ℕ) : ℕ∞) := by
    exact (Cslib.Kolmogorov.timeBoundedAt_anti hqtime).trans hqbound
  have hsmallNat : (Cslib.Kolmogorov.sdNat kk).length + (nwOutDesc P z d₀).length + S.cD <
      2 * s := by
    have hCsmall : 2560 * k + 35 + S.cD < S.C₀ := by
      dsimp [C₀]
      omega
    have hmargin : 11 * L + 14 + S.cD ≤ (35 + S.cD) * L := by
      have hconst : 11 * L + 14 ≤ 35 * L := by omega
      have hcD : S.cD ≤ S.cD * L := Nat.le_mul_of_pos_right _ hLpos
      calc
        11 * L + 14 + S.cD ≤ 35 * L + S.cD * L := Nat.add_le_add hconst hcD
        _ = (35 + S.cD) * L := by ring
    have hseedL : P.seedLen ≤ 2560 * k * L := by
      rw [hseed, hblk]
      have hkL : k ≤ k * L := Nat.le_mul_of_pos_right _ hLpos
      have h2160 : 2160 * k ≤ 2160 * k * L := by
        calc
          2160 * k ≤ 2160 * (k * L) := Nat.mul_le_mul_left 2160 hkL
          _ = 2160 * k * L := by ring
      calc
        40 * k * (10 * L + 54) = 400 * k * L + 2160 * k := by ring
        _ ≤ 400 * k * L + 2160 * k * L := Nat.add_le_add_left h2160 _
        _ = 2560 * k * L := by ring
    have htail : P.seedLen + (35 + S.cD) * L < s := by
      calc
        P.seedLen + (35 + S.cD) * L ≤ (2560 * k + 35 + S.cD) * L := by
          calc
            P.seedLen + (35 + S.cD) * L ≤ 2560 * k * L + (35 + S.cD) * L :=
              Nat.add_le_add_right hseedL _
            _ = (2560 * k + 35 + S.cD) * L := by
              simp only [Nat.add_mul]
              omega
        _ < S.C₀ * L := Nat.mul_lt_mul_of_pos_right hCsmall hLpos
        _ ≤ s := hsizeLower
    have htotal : (Cslib.Kolmogorov.sdNat kk).length + (nwOutDesc P z d₀).length + S.cD ≤
        s + P.seedLen + (35 + S.cD) * L := by
      calc
        _ ≤ (3 * L + 4) + (s + P.seedLen + 8 * L + 10) + S.cD := by
          exact Nat.add_le_add_right (Nat.add_le_add hsdlen hdesc) _
        _ = s + P.seedLen + (11 * L + 14 + S.cD) := by ring
        _ ≤ s + P.seedLen + (35 + S.cD) * L := Nat.add_le_add_left hmargin _
    have htotalLt : s + (P.seedLen + (35 + S.cD) * L) < 2 * s := by
      calc
        s + (P.seedLen + (35 + S.cD) * L) < s + s := Nat.add_lt_add_left htail s
        _ = 2 * s := by omega
    have htotalLt' : s + P.seedLen + (35 + S.cD) * L < 2 * s := by
      simpa [Nat.add_assoc] using htotalLt
    exact htotal.trans_lt htotalLt'
  have hbound' : Cslib.Kolmogorov.timeBoundedAt (2 ^ j) (nwOut P i.string z) <
      (2 * s : ℕ∞) := by
    exact hbound.trans_lt (by exact_mod_cast hsmallNat)
  simpa [j, s, n, P] using hbound'

/-- The decider accepts every yes-instance of `MINKT`. -/
theorem mulDecider_yes (hT : DenseRandomTest (fun n => n / 2) (1 / 3) T) (hk : 0 < k)
    (i : Cslib.Kolmogorov.MINKT.Instance) (hi : i ∈ Cslib.Kolmogorov.MINKT) :
    S.mulDecider i = true := by
  by_cases htrivial : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size
  · simp [mulDecider, htrivial]
  by_cases hsearch : 2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
      i.size < S.C₀ * lg i.string.length
  · exact S.mulDecider_search_accepts_yes i hi htrivial hsearch
  · simp only [mulDecider, ite_eq_right htrivial, ite_eq_right hsearch]
    rw [List.all_eq_true]
    intro z hz
    have hsmall := S.mulDecider_generator_output_compresses hk i hi
      htrivial hsearch z hz
    cases hval : T (2 ^ S.jM i.string.length i.size i.time,
        nwOut (mulParams k i.string.length i.size) i.string z) with
    | false => rfl
    | true =>
        have hlarge := hT.random _ _ hval
        have hlen : (nwOut (mulParams k i.string.length i.size) i.string z).length =
            4 * i.size := by simp [nwOut, mulParams]
        have hdiv : (4 * i.size) / 2 = 2 * i.size := by omega
        have hlarge' : (2 * i.size : ℕ∞) ≤
            Cslib.Kolmogorov.timeBoundedAt (2 ^ S.jM i.string.length i.size i.time)
              (nwOut (mulParams k i.string.length i.size) i.string z) := by
          simpa [hlen, hdiv] using hlarge
        exact (not_le_of_gt hsmall hlarge').elim

/-- This polynomial dominates the input clock of the avoidance compression in the main branch. -/
private theorem mulDecider_clock_polynomial_bound (hk : 0 < k) :
    ∃ p : Polynomial ℕ, (∀ x : ℕ, x + 1 ≤ p.eval x) ∧
      ∀ n s t, S.n₁ ≤ n → ¬ (n + Cslib.Kolmogorov.copyOverhead ≤ s) →
        S.C₀ * lg n ≤ s →
        S.pTA.eval
          (2 ^ S.jM n s t + 4 * s + (40 * k - 1) + 2 ^ blk n + n + 3) ≤ p.eval (n + t) := by
  let Q : Polynomial ℕ :=
    Polynomial.C (8 * 2 ^ 54) * (2 * Polynomial.X + 1) * (2 * Polynomial.X + 2) ^ 10 *
        (2 * Polynomial.X + 2) +
      16 * Polynomial.X + 28
  let R : Polynomial ℕ :=
    2 * (S.q₁.comp Q) + Polynomial.C (2 ^ 54) * (2 * Polynomial.X + 2) ^ 10 +
      25 * Polynomial.X + Polynomial.C (40 * k + 4)
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C 1 + S.pTA.comp R
  refine ⟨p, ?_, ?_⟩
  · intro x
    simp [p, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  · intro n s t hn hsize hlarge
    let x := n + t
    have hcopy : Cslib.Kolmogorov.copyOverhead ≤ n := S.hn₁.2.2.1.trans hn
    have hs : s ≤ 2 * n := by omega
    have hn0 : n ≠ 0 := by
      have hpow : 0 < 2 ^ (6 * k + 7) := Nat.pow_pos (by norm_num)
      have hn' : 2 ^ (6 * k + 7) ≤ n := S.hn₁.1.trans hn
      omega
    have hlg : lg n ≤ n := by
      have heq : lg n = n.size := by
        simp [lg, Nat.size_eq_log_two_add_one hn0]
      rw [heq]
      exact Nat.size_le_self n
    have hpowLog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
    have hpowLg : 2 ^ lg n ≤ 2 * n + 2 := by
      dsimp [lg]
      rw [pow_succ]
      omega
    have hpowBlk : 2 ^ blk n ≤ 2 ^ 54 * (2 * n + 2) ^ 10 := by
      calc
        2 ^ blk n = 2 ^ (10 * lg n + 54) := by rfl
        _ = 2 ^ (10 * lg n) * 2 ^ 54 := by rw [pow_add]
        _ = 2 ^ 54 * (2 ^ lg n) ^ 10 := by
          rw [show 10 * lg n = lg n * 10 by omega, ← pow_mul]
          ring
        _ ≤ 2 ^ 54 * (2 * n + 2) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpowLg 10)
    have htwoPowSize : ∀ a : ℕ, 2 ^ Nat.size a ≤ 2 * a + 1 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · have hs : 0 < a.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero ha)
        have hlo : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.mp (by omega)
        calc
          2 ^ a.size = 2 ^ (a.size - 1) * 2 := by
            rw [← pow_succ]
            congr 1
            omega
          _ ≤ a * 2 + 1 := by omega
          _ = 2 * a + 1 := by omega
    have hpowSize : 2 ^ Nat.size t ≤ 2 * t + 1 := htwoPowSize t
    have hpowKExp :
        2 ^ kExp n t = 2 ^ Nat.size t * 2 ^ blk n * 2 ^ lg n * 8 := by
      simp [kExp, pow_add]
    have hpowInput :
        2 ^ kExp n t ≤ 8 * (2 * t + 1) * 2 ^ 54 * (2 * n + 2) ^ 10 * (2 * n + 2) := by
      rw [hpowKExp]
      calc
        _ ≤ (2 * t + 1) * (2 ^ 54 * (2 * n + 2) ^ 10) *
            (2 * n + 2) * 8 := by
          gcongr
        _ = 8 * (2 * t + 1) * 2 ^ 54 * (2 * n + 2) ^ 10 * (2 * n + 2) := by ring
    have hpowInputX :
        2 ^ kExp n t ≤ (8 * 2 ^ 54) * (2 * x + 1) * (2 * x + 2) ^ 10 * (2 * x + 2) := by
      calc
        _ ≤ 8 * (2 * t + 1) * 2 ^ 54 * (2 * n + 2) ^ 10 * (2 * n + 2) := hpowInput
        _ ≤ 8 * (2 * x + 1) * 2 ^ 54 * (2 * x + 2) ^ 10 * (2 * x + 2) := by
          gcongr <;> dsimp [x] <;> omega
        _ = (8 * 2 ^ 54) * (2 * x + 1) * (2 * x + 2) ^ 10 * (2 * x + 2) := by ring
    have htail : 4 * s + 8 * lg n + 20 ≤ 16 * x + 28 := by
      have h4s : 4 * s ≤ 8 * n := by omega
      have h8lg : 8 * lg n ≤ 8 * n := Nat.mul_le_mul_left 8 hlg
      dsimp [x]
      omega
    have hQeval : Q.eval x =
        (8 * 2 ^ 54) * (2 * x + 1) * (2 * x + 2) ^ 10 * (2 * x + 2) + (16 * x + 28) := by
      simp [Q, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]; ring
    have hQarg :
        2 ^ kExp n t + 4 * s + 8 * lg n + 20 ≤ Q.eval x := by
      calc
        _ ≤ (8 * 2 ^ 54) * (2 * x + 1) * (2 * x + 2) ^ 10 * (2 * x + 2) +
            (16 * x + 28) := by omega
        _ = Q.eval x := by rw [← hQeval]
    have hqEval := eval_mono_nat S.q₁ hQarg
    have hj : 2 ^ S.jM n s t ≤
        2 * (S.q₁.eval (Q.eval x) + 4 * s) + 1 := by
      have h₀ : 2 ^ S.jM n s t ≤
          2 * (S.q₁.eval (2 ^ kExp n t + 4 * s + 8 * lg n + 20) + 4 * s) + 1 := by
        simpa [jM] using htwoPowSize
          (S.q₁.eval (2 ^ kExp n t + 4 * s + 8 * lg n + 20) + 4 * s)
      exact h₀.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hqEval (4 * s))) 1)
    have hpowBlkX : 2 ^ blk n ≤ 2 ^ 54 * (2 * x + 2) ^ 10 := by
      calc
        _ ≤ 2 ^ 54 * (2 * n + 2) ^ 10 := hpowBlk
        _ ≤ 2 ^ 54 * (2 * x + 2) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [x]; omega) _)
    have hReval : R.eval x =
        2 * S.q₁.eval (Q.eval x) + 2 ^ 54 * (2 * x + 2) ^ 10 +
          25 * x + (40 * k + 4) := by
      simp [R, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hclockArg :
        2 ^ S.jM n s t + 4 * s + (40 * k - 1) + 2 ^ blk n + n + 3 ≤ R.eval x := by
      rw [hReval]
      omega
    have hclock := eval_mono_nat S.pTA hclockArg
    change S.pTA.eval
      (2 ^ S.jM n s t + 4 * s + (40 * k - 1) + 2 ^ blk n + n + 3) ≤
        (Polynomial.X + Polynomial.C 1 + S.pTA.comp R).eval x
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp]
    omega

/-- The trivial large-size accepting branch is impossible on a no-instance when the clock polynomial
dominates `x + 1`. -/
private theorem mulDecider_large_size_accepts
    {p : Polynomial ℕ} (hp : ∀ x : ℕ, x + 1 ≤ p.eval x)
    (i : Cslib.Kolmogorov.MINKT.Instance)
    (hi : i ∈ (Cslib.Kolmogorov.GapMINKT
      (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
      (fun n t => t + p.eval (n + t))
      (fun _ s => Nat.le_mul_of_pos_right s (Nat.two_pow_pos _))
      (fun _ _ => Nat.le_add_right _ _)).no)
    (hsize : i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size) : False := by
  have hno :
      (i.size * 2 ^ (Nat.log 2 i.string.length / k + 1) : ℕ∞) <
        Cslib.Kolmogorov.timeBoundedAt
          (i.time + p.eval (i.string.length + i.time)) i.string := by
    have hmem : i ∈ Cslib.Kolmogorov.GapMINKT.noSet
        (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
        (fun n t => t + p.eval (n + t)) := by
      simpa only [Cslib.Kolmogorov.GapMINKT.no_eq] using hi
    exact Cslib.Kolmogorov.GapMINKT.mem_noSet_iff.mp hmem
  have hclock : i.string.length + 1 ≤ i.time + p.eval (i.string.length + i.time) := by
    have := hp (i.string.length + i.time)
    omega
  have hupper :
      Cslib.Kolmogorov.timeBoundedAt
        (i.time + p.eval (i.string.length + i.time)) i.string ≤ (i.size : ℕ∞) := by
    exact (Cslib.Kolmogorov.timeBoundedAt_le_length_add hclock).trans
      (Nat.cast_le.mpr hsize)
  have hgap :
      (i.size : ℕ∞) ≤ (i.size * 2 ^ (Nat.log 2 i.string.length / k + 1) : ℕ∞) := by
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact (not_lt_of_ge (hupper.trans hgap)) hno

/-- Once exhaustive search has at least `2^(size+1)` candidates, it rejects any instance outside
`MINKT`. -/
private theorem mulDecider_exact_search_bound
    (i : Cslib.Kolmogorov.MINKT.Instance) (N : ℕ)
    (hN : 2 ^ (i.size + 1) ≤ N) (hnot : i ∉ Cslib.Kolmogorov.MINKT) :
    Cslib.Kolmogorov.Hirahara18.minktSearch i N = false := by
  cases hsearch : Cslib.Kolmogorov.Hirahara18.minktSearch i N with
  | false => rfl
  | true =>
    exact False.elim (hnot ((Cslib.Kolmogorov.Hirahara18.minktSearch_eq_true_iff hN).mp hsearch))

/-- The small-parameter branches give the exhaustive search enough candidates to decide `MINKT`
exactly. -/
private theorem mulDecider_search_budget_bound
    (i : Cslib.Kolmogorov.MINKT.Instance)
    (hsize : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size))
    (hsmall : 2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
      i.size < S.C₀ * lg i.string.length) :
    2 ^ (i.size + 1) ≤
      2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
        (2 * i.string.length + 2) ^ S.C₀ := by
  have hsize' : i.size < i.string.length + Cslib.Kolmogorov.copyOverhead := by
    omega
  have htime : 1 ≤ i.time + 1 := by omega
  have hpoly : 1 ≤ (2 * i.string.length + 2) ^ S.C₀ :=
    Nat.one_le_pow _ _ (by omega)
  have hfixed : 1 ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) :=
    Nat.one_le_pow _ _ (by norm_num)
  rcases hsmall with htimeCase | hnCase | hsCase
  · have hexp : i.size + 1 ≤
        (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) + i.string.length := by omega
    calc
      2 ^ (i.size + 1) ≤
          2 ^ ((Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) + i.string.length) :=
        Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * 2 ^ i.string.length := by
        rw [pow_add]
      _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
          (2 * i.string.length + 2) ^ S.C₀ := by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left
            (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1)) hpoly
  · have hexp : i.size + 1 ≤ Cslib.Kolmogorov.copyOverhead + S.n₁ + 1 := by omega
    calc
      2 ^ (i.size + 1) ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) :=
        Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left
          (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1)) htime
      _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
          (2 * i.string.length + 2) ^ S.C₀ := by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left
            (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1)) hpoly
  · have hexp : i.size + 1 ≤ S.C₀ * lg i.string.length := by omega
    have h2lg : 2 ^ lg i.string.length ≤ 2 * i.string.length + 2 := by
      by_cases hzero : i.string.length = 0
      · simp [lg, hzero]
      · have hlog : 2 ^ Nat.log 2 i.string.length ≤ i.string.length :=
          Nat.pow_log_le_self 2 hzero
        dsimp [lg]
        rw [pow_succ]
        calc
          2 ^ Nat.log 2 i.string.length * 2 ≤ i.string.length * 2 :=
            Nat.mul_le_mul_right 2 hlog
          _ ≤ 2 * i.string.length + 2 := by omega
    have hpow : 2 ^ (S.C₀ * lg i.string.length) ≤
        (2 * i.string.length + 2) ^ S.C₀ := by
      calc
        2 ^ (S.C₀ * lg i.string.length) =
            2 ^ (lg i.string.length * S.C₀) := by rw [Nat.mul_comm]
        _ = (2 ^ lg i.string.length) ^ S.C₀ := by rw [← pow_mul]
        _ ≤ (2 * i.string.length + 2) ^ S.C₀ :=
          Nat.pow_le_pow_left h2lg _
    calc
      2 ^ (i.size + 1) ≤ 2 ^ (S.C₀ * lg i.string.length) :=
        Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ (2 * i.string.length + 2) ^ S.C₀ := hpow
      _ ≤ (i.time + 1) * (2 * i.string.length + 2) ^ S.C₀ := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right
          ((2 * i.string.length + 2) ^ S.C₀) htime
      _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
          (2 * i.string.length + 2) ^ S.C₀ := by
        calc
          (i.time + 1) * (2 * i.string.length + 2) ^ S.C₀ =
              1 * ((i.time + 1) * (2 * i.string.length + 2) ^ S.C₀) := by simp
          _ ≤ 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) *
              ((i.time + 1) * (2 * i.string.length + 2) ^ S.C₀) :=
            Nat.mul_le_mul_right _ hfixed
          _ = 2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (i.time + 1) *
              (2 * i.string.length + 2) ^ S.C₀ := by rw [Nat.mul_assoc]

/-- Acceptance in the main branch means every generator output is rejected by `T`. -/
private theorem mulDecider_avoidance_bound
    (i : Cslib.Kolmogorov.MINKT.Instance)
    (hP : (mulParams k i.string.length i.size).Valid)
    (hsize : ¬ (i.string.length + Cslib.Kolmogorov.copyOverhead ≤ i.size))
    (hsmall : ¬ (2 ^ i.string.length ≤ i.time ∨ i.string.length < S.n₁ ∨
      i.size < S.C₀ * lg i.string.length))
    (haccept : S.mulDecider i = true) :
    ∀ z : Fin (mulParams k i.string.length i.size).seedLen → Bool,
      gT T (2 ^ S.jM i.string.length i.size i.time,
        ([], List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
          (weakDesign (mulParams k i.string.length i.size) hP)
          (codeFn (mulParams k i.string.length i.size) i.string) z))) = false := by
  intro z
  have hall :
      ((allWords (mulParams k i.string.length i.size).seedLen).all fun w =>
        !T (2 ^ S.jM i.string.length i.size i.time,
          nwOut (mulParams k i.string.length i.size) i.string w)) = true := by
    simpa [mulDecider, hsize, hsmall] using haccept
  have hz : List.ofFn z ∈ allWords (mulParams k i.string.length i.size).seedLen := by
    exact Cslib.Kolmogorov.NW.mem_allWords.2 List.length_ofFn
  have hz' := (List.all_eq_true.mp hall) (List.ofFn z) hz
  have hfalse :
      T (2 ^ S.jM i.string.length i.size i.time,
        nwOut (mulParams k i.string.length i.size) i.string (List.ofFn z)) = false := by
    cases hTz : T (2 ^ S.jM i.string.length i.size i.time,
      nwOut (mulParams k i.string.length i.size) i.string (List.ofFn z)) <;> simp_all
  have hout := Cslib.Kolmogorov.NW.nwOut_eq_generator
    (mulParams k i.string.length i.size) hP i.string rfl z
  have hout' : nwOut (mulParams k i.string.length i.size) i.string (List.ofFn z) =
      List.ofFn (Cslib.Crypto.PRG.NisanWigderson.generator
        (weakDesign (mulParams k i.string.length i.size) hP)
        (codeFn (mulParams k i.string.length i.size) i.string) z) := by
    exact hout
  have htestEq := congrArg
    (fun w => T (2 ^ S.jM i.string.length i.size i.time, w)) hout'
  rw [htestEq] at hfalse
  simpa [gT] using hfalse

private theorem mulDecider_main_cost_exponent_dominates {m : ℕ} (hm : 21 ≤ m) :
    11 * m + 57 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      calc
        11 * (m + 1) + 57 ≤ 2 * (11 * m + 57) := by omega
        _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ m := by
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ]
          exact Nat.mul_comm _ _

private theorem mulDecider_main_cost_eval_bound
    (p : Polynomial ℕ) {x : ℕ} (hx : 1 ≤ x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i) ≤
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by omega : 0 < x)
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * x ^ p.natDegree := by
      rw [Finset.sum_mul]
    _ = p.eval 1 * x ^ p.natDegree := by
      have hsum : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) = p.eval 1 := by
        symm
        rw [Polynomial.eval_eq_sum_range]
        simp
      rw [hsum]

/-- The description-length and potential terms in the avoidance compression are bounded by the
potential threshold plus `s`. -/
private theorem mulDecider_main_cost_bound (hk : 0 < k)
    (n s t : ℕ) (hn : S.n₁ ≤ n) (hs : s < n + Cslib.Kolmogorov.copyOverhead)
    (hlarge : S.C₀ * lg n ≤ s) (ht : t < 2 ^ n) :
    (mulParams k n s).bitsPot +
      6 * (Nat.size (mulParams k n s).m + Nat.size (mulParams k n s).q +
        Nat.size (mulParams k n s).blockLen + Nat.size (mulParams k n s).msgLen +
        Nat.size (mulParams k n s).epsInv) +
      (Cslib.Kolmogorov.sdNat (S.jM n s t)).length + S.cA ≤
        s * 2 ^ (Nat.log 2 n / k) + s := by
  let L := lg n
  have hnPow : 2 ^ (6 * k + 7) ≤ n := S.hn₁.1.trans hn
  have hn20 : 2 ^ 20 ≤ n := S.hn₁.2.1.trans hn
  have hnCopy : Cslib.Kolmogorov.copyOverhead ≤ n := S.hn₁.2.2.1.trans hn
  have hn0 : 1 ≤ n := by
    have hpos : 0 < 2 ^ 20 := by norm_num
    omega
  have hL : 6 * k + 8 ≤ L := by
    have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hnPow
    dsimp [L, lg]
    omega
  have hL21 : 21 ≤ L := by
    have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn20
    dsimp [L, lg]
    omega
  have hLpos : 1 ≤ L := by omega
  have hlogN : n < 2 ^ L := by
    simpa [L, lg] using (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have hpowL : 2 ^ (L - 1) ≤ n := by
    have hp := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hsub : L - 1 = Nat.log 2 n := by simp [L, lg]
    rw [hsub]
    exact hp
  have hLexp : 11 * L + 57 ≤ 2 ^ (L - 1) :=
    mulDecider_main_cost_exponent_dominates hL21
  have hLlinear : 11 * L + 57 ≤ n := hLexp.trans hpowL
  have hsizeT : Nat.size t ≤ n := Nat.size_le.2 ht
  have hblk : blk n = 10 * L + 54 := by simp [blk, L]
  have hkk : kExp n t ≤ 2 * n := by
    have htmp : kExp n t ≤ n + (11 * L + 57) := by
      rw [kExp, hblk]
      dsimp [L] at *
      omega
    omega
  have hs2n : s < 2 * n := by omega
  have h4s : 4 * s < 8 * n := by omega
  have hkkLower : L + 3 ≤ kExp n t := by
    dsimp [kExp, blk, L, lg]
    omega
  have h8n : 8 * n < 2 ^ (L + 3) := by
    calc
      8 * n < 8 * 2 ^ L := (Nat.mul_lt_mul_left (by norm_num : 0 < 8)).2 hlogN
      _ = 2 ^ (L + 3) := by rw [Nat.pow_add]; norm_num; ring
  have h4sPow : 4 * s < 2 ^ (kExp n t) := by
    exact Nat.lt_trans h4s (h8n.trans_le
      (Nat.pow_le_pow_right (by norm_num) hkkLower))
  have hLterm : 8 * L + 20 < 2 ^ (kExp n t) := by
    have hlin : 8 * L + 20 < 11 * L + 57 := by omega
    have hpow : 2 ^ (L - 1) ≤ 2 ^ (kExp n t) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.lt_of_lt_of_le hlin (hLexp.trans hpow)
  let X := 2 ^ kExp n t + 4 * s + 8 * L + 20
  have hX : X < 2 ^ (kExp n t + 2) := by
    have hsum : 4 * s + (8 * L + 20) < 2 * 2 ^ kExp n t := by omega
    calc
      X = 2 ^ kExp n t + (4 * s + (8 * L + 20)) := by dsimp [X]; omega
      _ < 2 ^ kExp n t + 2 * 2 ^ kExp n t := Nat.add_lt_add_left hsum _
      _ = 3 * 2 ^ kExp n t := by omega
      _ < 4 * 2 ^ kExp n t := by omega
      _ = 2 ^ (kExp n t + 2) := by rw [Nat.pow_add]; norm_num; ring
  have hXsize : Nat.size X ≤ kExp n t + 2 := Nat.size_le.2 hX
  have hXpos : 1 ≤ X := by dsimp [X]; omega
  have hqEval := mulDecider_main_cost_eval_bound S.q₁ hXpos
  have hqSize : Nat.size (S.q₁.eval X) ≤ Nat.size (S.q₁.eval 1) +
      S.q₁.natDegree * (2 * n + 2) + 1 := by
    calc
      Nat.size (S.q₁.eval X) ≤ Nat.size (S.q₁.eval 1 * X ^ S.q₁.natDegree) :=
        Nat.size_le_size hqEval
      _ ≤ Nat.size (S.q₁.eval 1) + Nat.size (X ^ S.q₁.natDegree) := Nat.size_mul_le _ _
      _ ≤ Nat.size (S.q₁.eval 1) + S.q₁.natDegree * Nat.size X + 1 :=
        Nat.add_le_add_left (Nat.size_pow_le _ _) _
      _ ≤ Nat.size (S.q₁.eval 1) + S.q₁.natDegree * (kExp n t + 2) + 1 := by
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left S.q₁.natDegree hXsize) _) _
      _ ≤ Nat.size (S.q₁.eval 1) + S.q₁.natDegree * (2 * n + 2) + 1 := by
        have hnX : kExp n t + 2 ≤ 2 * n + 2 := by omega
        have := Nat.mul_le_mul_left S.q₁.natDegree hnX
        omega
  have h4ssize : Nat.size (4 * s) ≤ L + 3 := Nat.size_le.2 (Nat.lt_trans h4s h8n)
  have hjsize : S.jM n s t ≤ Nat.size (S.q₁.eval 1) +
      S.q₁.natDegree * (2 * n + 2) + L + 6 := by
    rw [jM]
    change Nat.size (S.q₁.eval X + 4 * s) ≤ _
    calc
      Nat.size (S.q₁.eval X + 4 * s) ≤ Nat.size (S.q₁.eval X) + Nat.size (4 * s) + 1 :=
        Nat.size_add_le _ _
      _ ≤ Nat.size (S.q₁.eval 1) + S.q₁.natDegree * (2 * n + 2) + L + 6 := by omega
  let B := 3 * S.q₁.natDegree + Nat.size (S.q₁.eval 1) + 6
  have hdeg : S.q₁.natDegree * (2 * n + 2) ≤ 3 * S.q₁.natDegree * n := by
    have hn' : 2 * n + 2 ≤ 3 * n := by omega
    calc
      S.q₁.natDegree * (2 * n + 2) ≤ S.q₁.natDegree * (3 * n) :=
        Nat.mul_le_mul_left S.q₁.natDegree hn'
      _ = 3 * S.q₁.natDegree * n := by ring
  have hEvalSize : Nat.size (S.q₁.eval 1) ≤ Nat.size (S.q₁.eval 1) * n :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hLtermLe : L + 6 ≤ 6 * n := by omega
  have hjB : S.jM n s t ≤ B * n := by
    calc
      S.jM n s t ≤ Nat.size (S.q₁.eval 1) + S.q₁.natDegree * (2 * n + 2) + L + 6 := hjsize
      _ ≤ Nat.size (S.q₁.eval 1) + 3 * S.q₁.natDegree * n + 6 * n := by omega
      _ ≤ Nat.size (S.q₁.eval 1) * n + 3 * S.q₁.natDegree * n + 6 * n := by omega
      _ = B * n := by dsimp [B]; ring
  have hsizeN : Nat.size n = L := by
    rw [Nat.size_eq_log_two_add_one (by omega : n ≠ 0)]
    rfl
  have hsizeJ : Nat.size (S.jM n s t) ≤ Nat.size B + L := by
    calc
      Nat.size (S.jM n s t) ≤ Nat.size (B * n) := Nat.size_le_size hjB
      _ ≤ Nat.size B + Nat.size n := Nat.size_mul_le _ _
      _ = Nat.size B + L := by rw [hsizeN]
  have hsd : (Cslib.Kolmogorov.sdNat (S.jM n s t)).length ≤ 3 * L + S.ej := by
    rw [Cslib.Kolmogorov.length_sdNat]
    dsimp [ej]
    have hself := Nat.size_le_self (Nat.size (S.jM n s t))
    dsimp [B] at hsizeJ
    omega
  have hk1 : 1 ≤ k := by omega
  have hlogBound : 6 * k + 7 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) hnPow
  have hbits : (mulParams k n s).bitsPot ≤ s * 2 ^ (Nat.log 2 n / k) :=
    bitsPot_mulParams_le hk1 hlogBound
  let P := mulParams k n s
  have hblkLt : blk n < 2 ^ L := by
    calc
      blk n = 10 * L + 54 := hblk
      _ < 11 * L + 57 := by omega
      _ ≤ 2 ^ (L - 1) := mulDecider_main_cost_exponent_dominates hL21
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h40kLt : 40 * k < 2 ^ L := by
    have hkLt : k < 2 ^ k := Nat.lt_two_pow_self
    have hkp : 40 * k < 64 * 2 ^ k := by
      calc
        40 * k ≤ 64 * k := by omega
        _ < 64 * 2 ^ k := (Nat.mul_lt_mul_left (by norm_num : 0 < 64)).2 hkLt
    calc
      40 * k < 64 * 2 ^ k := hkp
      _ = 2 ^ (k + 6) := by rw [Nat.pow_add]; norm_num; ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsizeM : Nat.size P.m ≤ L + 3 := by
    apply Nat.size_le.2
    have h8n' : 8 * n < 2 ^ (L + 3) := h8n
    dsimp [P, mulParams]
    exact Nat.lt_trans h4s h8n'
  have hsizeQ : Nat.size P.q ≤ L := by
    apply Nat.size_le.2
    dsimp [P, mulParams]
    exact lt_of_le_of_lt (by omega) h40kLt
  have hsizeBlk : Nat.size P.blockLen ≤ L := by
    apply Nat.size_le.2
    change blk n < 2 ^ L
    exact hblkLt
  have hsizeMsg : Nat.size P.msgLen = L := by
    change Nat.size n = L
    exact hsizeN
  have hsizeEps : Nat.size P.epsInv = 2 := by
    norm_num [P, mulParams]
    decide
  have hsum : Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
      Nat.size P.msgLen + Nat.size P.epsInv ≤ 4 * L + 5 := by omega
  have hmain : 6 * (Nat.size P.m + Nat.size P.q + Nat.size P.blockLen +
      Nat.size P.msgLen + Nat.size P.epsInv) +
      (Cslib.Kolmogorov.sdNat (S.jM n s t)).length + S.cA ≤ S.C₀ * L := by
    have hej : S.ej ≤ S.ej * L := Nat.le_mul_of_pos_right _ hLpos
    have hcA : S.cA ≤ S.cA * L := Nat.le_mul_of_pos_right _ hLpos
    have hbase : 27 * L + 30 ≤ 140 * L := by omega
    have hsmall : 27 * L + 30 + S.ej + S.cA ≤
        (140 + S.ej + S.cA) * L := by
      calc
        27 * L + 30 + S.ej + S.cA ≤ 140 * L + S.ej + S.cA := by omega
        _ ≤ 140 * L + S.ej * L + S.cA * L := by omega
        _ = (140 + S.ej + S.cA) * L := by ring
    have hC : 140 + S.ej + S.cA ≤ S.C₀ := by dsimp [C₀]; omega
    calc
      _ ≤ 27 * L + 30 + S.ej + S.cA := by omega
      _ ≤ (140 + S.ej + S.cA) * L := hsmall
      _ ≤ S.C₀ * L := Nat.mul_le_mul_right L hC
  have hmainS := hmain.trans hlarge
  have := Nat.add_le_add hbits hmainS
  simpa [P, L, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this

/-- For a suitable `p` (with `p x ≥ x + 1`), the decider rejects every no-instance of `GapMINKT`
with the multiplicative gap `s · 2^{⌊log₂ n⌋/k + 1}` and time slack `t + p (n + t)`. -/
theorem exists_mulDecider_sound (hk : 0 < k) :
    ∃ p : Polynomial ℕ, (∀ x : ℕ, x + 1 ≤ p.eval x) ∧
      ∀ i : Cslib.Kolmogorov.MINKT.Instance,
        i ∈ (Cslib.Kolmogorov.GapMINKT (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
          (fun n t => t + p.eval (n + t))
          (fun _ s => Nat.le_mul_of_pos_right s (Nat.two_pow_pos _))
          (fun _ _ => Nat.le_add_right _ _)).no →
        S.mulDecider i = false := by
  obtain ⟨p, hp, hclock⟩ := mulDecider_clock_polynomial_bound (S := S) hk
  refine ⟨p, hp, ?_⟩
  intro i hi
  let n := i.string.length
  let s := i.size
  let t := i.time
  by_cases hsize : n + Cslib.Kolmogorov.copyOverhead ≤ s
  · exact False.elim (mulDecider_large_size_accepts (k := k) hp i hi hsize)
  · by_cases hsmall : 2 ^ n ≤ t ∨ n < S.n₁ ∨ s < S.C₀ * lg n
    · have hσ : ∀ n s, s ≤ s * 2 ^ (Nat.log 2 n / k + 1) := by
        intro n s
        exact Nat.le_mul_of_pos_right s (Nat.two_pow_pos _)
      have hτ : ∀ n t, t ≤ t + p.eval (n + t) := by
        intro n t
        exact Nat.le_add_right _ _
      have hdis := Cslib.Kolmogorov.GapMINKT.disjoint_yesSet_noSet hσ hτ
      have hnoSet : i ∈ Cslib.Kolmogorov.GapMINKT.noSet
          (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
          (fun n t => t + p.eval (n + t)) := by
        simpa only [Cslib.Kolmogorov.GapMINKT.no_eq] using hi
      have hnotM : i ∉ Cslib.Kolmogorov.MINKT := by
        intro hiM
        exact (Set.disjoint_left.mp hdis) hiM hnoSet
      have hbudget := mulDecider_search_budget_bound (S := S) i hsize hsmall
      have hsearch := mulDecider_exact_search_bound i _ hbudget hnotM
      change (if n + Cslib.Kolmogorov.copyOverhead ≤ s then true else
        if 2 ^ n ≤ t ∨ n < S.n₁ ∨ s < S.C₀ * lg n then
          Cslib.Kolmogorov.Hirahara18.minktSearch i
            (2 ^ (Cslib.Kolmogorov.copyOverhead + S.n₁ + 1) * (t + 1) *
              (2 * n + 2) ^ S.C₀)
        else (allWords (mulParams k n s).seedLen).all fun z =>
          !T (2 ^ S.jM n s t, nwOut (mulParams k n s) i.string z)) = false
      simp only [ite_eq_right hsize, ite_eq_left hsmall]
      exact hsearch
    · have hn₁ : S.n₁ ≤ n := by
        have hnot : ¬ n < S.n₁ := by
          intro h
          exact hsmall (Or.inr (Or.inl h))
        omega
      have hlarge : S.C₀ * lg n ≤ s := by
        have hnot : ¬ s < S.C₀ * lg n := by
          intro h
          exact hsmall (Or.inr (Or.inr h))
        omega
      have htime : t < 2 ^ n := by
        have hnot : ¬ 2 ^ n ≤ t := by
          intro h
          exact hsmall (Or.inl h)
        omega
      have hs : s < n + Cslib.Kolmogorov.copyOverhead := by omega
      have hcopy : Cslib.Kolmogorov.copyOverhead ≤ n :=
        S.hn₁.2.2.1.trans hn₁
      have hC₀ : 1 ≤ S.C₀ := by
        dsimp [C₀, ej]
        omega
      have hLg : 1 ≤ lg n := by
        dsimp [lg]
        omega
      have hLgLeSize : lg n ≤ s := by
        have hmul := Nat.mul_le_mul_right (lg n) hC₀
        simpa using hmul.trans hlarge
      have hsPos : 1 ≤ s := by omega
      have hnPos : 1 ≤ n := by
        have hpow : 0 < 2 ^ (6 * k + 7) := Nat.pow_pos (by norm_num)
        omega
      have h4s : 4 * s ≤ 8 * n := by omega
      have hP : (mulParams k n s).Valid := by
        apply Cslib.Kolmogorov.Hirahara18.valid_of_le (P := mulParams k n s) (n := n) hnPos
        · rfl
        · rfl
        · simp [mulParams]
          omega
        · simpa [mulParams] using h4s
        · norm_num [mulParams]
        · norm_num [mulParams]
      have hlogn : 6 * k + 7 ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by norm_num) (S.hn₁.1.trans hn₁)
      have hcost := mulDecider_main_cost_bound (S := S) hk n s t
        hn₁ hs hlarge htime
      have hclockMain :
          S.pTA.eval
            (2 ^ S.jM n s t + (mulParams k n s).m + (mulParams k n s).q +
              2 ^ (mulParams k n s).blockLen + (mulParams k n s).msgLen +
              (mulParams k n s).epsInv) ≤ p.eval (n + t) := by
        simpa [mulParams] using hclock n s t hn₁ hsize hlarge
      have hlogMono : lg S.n₁ ≤ lg n := by
        dsimp [lg]
        exact Nat.add_le_add_right (Nat.log_mono_right (b := 2) hn₁) 1
      have hlenDensity : lg S.n₁ ≤ 4 * s := by
        calc
          lg S.n₁ ≤ lg n := hlogMono
          _ ≤ s := hLgLeSize
          _ ≤ 4 * s := by omega
      have hdensity :
          (1 : ℝ) / 3 ≤
            ((Finset.univ.filter fun y : Fin (mulParams k n s).m → Bool =>
              T (2 ^ S.jM n s t, List.ofFn y) = true).dens : ℝ) := by
        have h := S.hn₁.2.2.2 (4 * s) hlenDensity (2 ^ S.jM n s t)
        exact h
      have hj' : 4 * s ≤ 2 ^ S.jM n s t := by
        unfold jM
        exact (Nat.le_add_left _ _).trans (Nat.le_of_lt (Nat.lt_size_self _))
      have hj : (mulParams k n s).m + ([] : List Bool).length ≤ 2 ^ S.jM n s t := by
        simpa [mulParams] using hj'
      by_cases haccept : S.mulDecider i = true
      · have hav := mulDecider_avoidance_bound (S := S) i hP hsize hsmall haccept
        have hraw := S.hA (mulParams k n s) hP i.string [] (S.jM n s t) rfl hj hdensity hav
        have hrawBound :
            Cslib.Kolmogorov.timeBoundedAt
                (S.pTA.eval
                  (2 ^ S.jM n s t + (mulParams k n s).m + (mulParams k n s).q +
                    2 ^ (mulParams k n s).blockLen + (mulParams k n s).msgLen +
                    (mulParams k n s).epsInv)) i.string ≤
              (s * 2 ^ (Nat.log 2 n / k) + s : ℕ∞) := by
          calc
            _ ≤ ((mulParams k n s).bitsPot +
                6 * (Nat.size (mulParams k n s).m + Nat.size (mulParams k n s).q +
                  Nat.size (mulParams k n s).blockLen + Nat.size (mulParams k n s).msgLen +
                  Nat.size (mulParams k n s).epsInv) +
                (Cslib.Kolmogorov.sdNat (S.jM n s t)).length +
                2 * (([] : List Bool).length) + S.cA : ℕ∞) := by
              exact hraw
            _ ≤ (s * 2 ^ (Nat.log 2 n / k) + s : ℕ∞) := by
              exact Nat.cast_le.mpr <| by
                simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using hcost
        have hclockAt :
            Cslib.Kolmogorov.timeBoundedAt (p.eval (n + t)) i.string ≤
              (s * 2 ^ (Nat.log 2 n / k) + s : ℕ∞) := by
          exact (Cslib.Kolmogorov.timeBoundedAt_anti hclockMain).trans hrawBound
        have hmul : s * 2 ^ (Nat.log 2 n / k) + s ≤
            s * 2 ^ (Nat.log 2 n / k + 1) := by
          have hpow : 1 ≤ 2 ^ (Nat.log 2 n / k) := Nat.one_le_pow _ _ (by norm_num)
          calc
            s * 2 ^ (Nat.log 2 n / k) + s = s * (2 ^ (Nat.log 2 n / k) + 1) := by ring
            _ ≤ s * (2 ^ (Nat.log 2 n / k + 1)) := by
              apply Nat.mul_le_mul_left
              rw [pow_succ]
              omega
        have hbound :
            Cslib.Kolmogorov.timeBoundedAt (t + p.eval (n + t)) i.string ≤
              (s * 2 ^ (Nat.log 2 n / k + 1) : ℕ∞) := by
          calc
            _ ≤ Cslib.Kolmogorov.timeBoundedAt (p.eval (n + t)) i.string :=
              Cslib.Kolmogorov.timeBoundedAt_anti (Nat.le_add_left _ _)
            _ ≤ (s * 2 ^ (Nat.log 2 n / k) + s : ℕ∞) := hclockAt
            _ ≤ _ := Nat.cast_le.mpr hmul
        have hnoSet' : i ∈ Cslib.Kolmogorov.GapMINKT.noSet
            (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
            (fun n t => t + p.eval (n + t)) := by
          simpa only [Cslib.Kolmogorov.GapMINKT.no_eq] using hi
        have hno := Cslib.Kolmogorov.GapMINKT.mem_noSet_iff.mp hnoSet'
        exact False.elim ((not_lt_of_ge hbound) hno)
      · cases hval : S.mulDecider i with
        | false => rfl
        | true => exact False.elim (haccept hval)

end MulSetup

/-- If `(MINKT[n/2], D^KT)` has an errorless algorithm with failure probability `1/(6m)`, then for
every `k > 0` `GapMINKT` with the multiplicative gap `s · 2^{⌊log₂ n⌋/k + 1}` is in `PromiseP`. -/
theorem gapMINKT_mul_mem_PromiseP_of_AvgDeltaP
    (havg : randDist (fun n => n / 2) ∈ Cslib.Complexity.AvgDeltaP hDelta)
    (k : ℕ) (hk : 0 < k) :
    ∃ p : Polynomial ℕ,
      Cslib.Kolmogorov.GapMINKT
        (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
        (fun n t => t + p.eval (n + t))
        (fun _ s => Nat.le_mul_of_pos_right s (Nat.two_pow_pos _))
        (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseP Cslib.Kolmogorov.MINKT.enc := by
  have hr : ∀ᶠ n in Filter.atTop, n / 2 < n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact Nat.div_lt_self hn (by omega)
  obtain ⟨T, hT⟩ := exists_denseRandomTest hr havg
  have hg : Turing.MultiTapeTM.ComputableInPolyTime (gT T)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBool := by
    have hinput : Turing.MultiTapeTM.ComputableInPolyTime
        (fun v : ℕ × (List Bool × List Bool) => (v.1, v.2.2))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
      exact (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).prod
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun v : ℕ × (List Bool × List Bool) => T (v.1, v.2.2)) _ _
    exact hT.polyTime.comp hinput
  obtain ⟨q₁, cD, hq₁⟩ := exists_timeBoundedAt_nwOut_le
  obtain ⟨pTA, cA, hA⟩ := exists_timeBoundedAt_le_of_avoid hg
  obtain ⟨m_d, hdense⟩ := Filter.eventually_atTop.1 hT.dense
  let n₁ := max (max (2 ^ (6 * k + 7)) (2 ^ 20))
    (max Cslib.Kolmogorov.copyOverhead (2 ^ m_d))
  have hn₁ : 2 ^ (6 * k + 7) ≤ n₁ ∧ 2 ^ 20 ≤ n₁ ∧
      Cslib.Kolmogorov.copyOverhead ≤ n₁ ∧
      ∀ m', lg n₁ ≤ m' → ∀ τ,
        (1 : ℝ) / 3 ≤
          ((Finset.univ.filter fun y : Fin m' → Bool =>
            T (τ, List.ofFn y) = true).dens : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [n₁]
      exact le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    · dsimp [n₁]
      exact le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · dsimp [n₁]
      exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · intro m' hm' τ
      have hpow : 2 ^ m_d ≤ n₁ := by
        dsimp [n₁]
        exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hlog : m_d ≤ Nat.log 2 n₁ :=
        Nat.le_log_of_pow_le (by norm_num) hpow
      have hmd : m_d ≤ lg n₁ := by
        dsimp [lg]
        omega
      exact hdense m' (le_trans hmd hm') τ
  let S : MulSetup T k :=
    { q₁ := q₁
      cD := cD
      hq₁ := hq₁
      pTA := pTA
      cA := cA
      hA := hA
      n₁ := n₁
      hn₁ := hn₁ }
  obtain ⟨p, hp, hsound⟩ := S.exists_mulDecider_sound hk
  refine ⟨p, ?_⟩
  rw [Cslib.Complexity.mem_PromiseP_iff]
  refine ⟨S.mulDecider, S.computableInPolyTime_mulDecider hT, ?_⟩
  constructor
  · intro i hi
    apply S.mulDecider_yes hT hk i
    simpa only [Cslib.Kolmogorov.GapMINKT.yes_eq] using hi
  · intro i hi
    apply hsound i
    simpa only [Cslib.Kolmogorov.GapMINKT.no_eq] using hi

/-- If `DistNP ⊆ AvgP`, then for every `k > 0` `GapMINKT` with the multiplicative gap
`s · 2^{⌊log₂ n⌋/k + 1}` is in `PromiseP`. -/
theorem gapMINKT_mul_mem_PromiseP_of_DistNP_subset_AvgP
    (hAvg : Cslib.Complexity.DistNP ⊆ Cslib.Complexity.AvgP) (k : ℕ) (hk : 0 < k) :
    ∃ p : Polynomial ℕ,
      Cslib.Kolmogorov.GapMINKT
        (fun n s => s * 2 ^ (Nat.log 2 n / k + 1))
        (fun n t => t + p.eval (n + t))
        (fun _ s => Nat.le_mul_of_pos_right s (Nat.two_pow_pos _))
        (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseP Cslib.Kolmogorov.MINKT.enc :=
  gapMINKT_mul_mem_PromiseP_of_AvgDeltaP (randDist_mem_AvgDeltaP_of_DistNP_subset_AvgP
    hAvg computableInPolyTime_div_two (fun n => Nat.div_le_self n 2)) k hk

/-! ### The converse -/

/-- The algorithm used in the converse from a decider for the additive gap. -/
private def avgDeltaP_minkt_of_gapMINKT_algorithm (C n₀ : ℕ)
    (f : Cslib.Kolmogorov.MINKT.Instance → Bool) : List Bool → Option Bool := fun w =>
  let t := w.idxOf false
  let x := w.drop (t + 1)
  let r n := n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))
  if false ∉ w ∨ x = [] then none
  else if x.length ≤ n₀ then
    some (decide (1 ≤ r x.length) &&
      minktSearch ⟨x, t, r x.length - 1⟩ (2 ^ (n₀ + 1)))
  else if f ⟨x, t, r x.length⟩ then none else some false

/-- For all lengths beyond the
explicit threshold, the number of short descriptions allowed by the additive gap is small enough
to give the required per-slice failure bound. -/
private theorem large_length_failure_count_bound (C : ℕ) :
    ∀ n, max (2 ^ 20) ((24 * (C + 1)) ^ 4) < n →
      6 * n * (n + 1) *
          2 ^ (sqrtGap C n
            (n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))) + 1) ≤ 2 ^ n := by
  intro n hn
  have hn1 : 2 ^ 20 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : (24 * (C + 1)) ^ 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hLr : Nat.log 2 n + 1 ≤ Nat.sqrt (Nat.sqrt n) := lg_le_sqrt_sqrt hn1.le
  have hPn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hs2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hr2 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le _
  have hr3 : Nat.sqrt n < (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) :=
    Nat.lt_succ_sqrt _
  have hbig : 24 * (C + 1) ≤ Nat.sqrt (Nat.sqrt n) := by
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    exact le_of_eq_of_le (by ring) hn2.le
  have hsrR : Nat.sqrt (n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))) ≤
      Nat.sqrt n := Nat.sqrt_le_sqrt (Nat.sub_le _ _)
  simp only [sqrtGap]
  generalize hR : n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1)) = R at hsrR ⊢
  generalize Nat.sqrt R = sR at hsrR ⊢
  generalize hL : Nat.log 2 n + 1 = L at *
  generalize hs : Nat.sqrt n = s at *
  generalize hr4 : Nat.sqrt s = r4 at *
  have hr4pos : 1 ≤ r4 := by omega
  have hr4s : r4 ≤ s := (Nat.le_mul_self r4).trans hr2
  have hsp1 : s + 1 ≤ 4 * (r4 * r4) := by nlinarith
  have hQ : 3 * (C + 1) * (L * (s + 1)) ≤ n := by
    calc 3 * (C + 1) * (L * (s + 1)) ≤ 3 * (C + 1) * (r4 * (4 * (r4 * r4))) := by
          gcongr
        _ = 12 * (C + 1) * (r4 * r4 * r4) := by ring
        _ ≤ r4 * (r4 * r4 * r4) := Nat.mul_le_mul_right _ (by omega)
        _ = (r4 * r4) * (r4 * r4) := by ring
        _ ≤ s * s := Nat.mul_le_mul hr2 hr2
        _ ≤ n := hs2
  have hrQ : R + 3 * (C + 1) * (L * (s + 1)) = n := by omega
  have hLs : L ≤ s + 1 := by omega
  have hLL : L * L ≤ L * (s + 1) := Nat.mul_le_mul_left _ hLs
  have hLsr : L * (sR + 1) ≤ L * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  have hσle : R + C * (L * (sR + 1) + L ^ 2) + 6 * L ≤ n := by
    have h1 : C * (L * (sR + 1) + L ^ 2) ≤ C * (2 * (L * (s + 1))) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : 6 * L ≤ 3 * (L * (s + 1)) := by
      have : 2 ≤ s + 1 := by omega
      nlinarith
    have e1 : C * (2 * (L * (s + 1))) = 2 * (C * (L * (s + 1))) := by ring
    have e2 : 3 * (C + 1) * (L * (s + 1)) =
        3 * (C * (L * (s + 1))) + 3 * (L * (s + 1)) := by ring
    rw [e1] at h1
    rw [e2] at hrQ
    generalize C * (L * (sR + 1) + L ^ 2) = X at *
    generalize C * (L * (s + 1)) = CT at *
    generalize L * (s + 1) = T at *
    omega
  have hP4 : 16 ≤ (2 ^ L) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)) 4
  have h12 : 12 * n * (n + 1) ≤ 2 ^ (6 * L) := by
    have : 2 ^ (6 * L) = (2 ^ L) ^ 6 := by rw [mul_comm, pow_mul]
    rw [this]
    have hP6 : (2 ^ L) ^ 6 = (2 ^ L) ^ 4 * (2 ^ L * 2 ^ L) := by ring
    rw [hP6]
    have hn' : n + 1 ≤ 2 ^ L := hPn
    calc 12 * n * (n + 1) ≤ 16 * (2 ^ L * 2 ^ L) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ hP4
  calc 6 * n * (n + 1) * 2 ^ (R + C * (L * (sR + 1) + L ^ 2) + 1)
      = (12 * n * (n + 1)) * 2 ^ (R + C * (L * (sR + 1) + L ^ 2)) := by ring
    _ ≤ 2 ^ (6 * L) * 2 ^ (R + C * (L * (sR + 1) + L ^ 2)) := Nat.mul_le_mul_right _ h12
    _ = 2 ^ (6 * L + (R + C * (L * (sR + 1) + L ^ 2))) := (pow_add _ _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The parsed, finite-search
algorithm and the call to the supplied promise decider have a polynomial-time certificate. -/
private theorem gap_algorithm_polynomial_time
    (C n₀ : ℕ) (f : Cslib.Kolmogorov.MINKT.Instance → Bool)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Cslib.Kolmogorov.MINKT.enc
      Turing.MultiTapeTM.encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f)
      Turing.MultiTapeTM.encBits (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBool) := by
  classical
  open Turing.MultiTapeTM in
  open Turing.MultiTapeTM.ComputableInPolyTime in
  (
  let T : List Bool → ℕ := fun w => w.idxOf false
  let X : List Bool → List Bool := fun w => w.drop (T w + 1)
  let R : List Bool → ℕ := fun w => (X w).length -
    3 * (C + 1) * ((Nat.log 2 (X w).length + 1) * (Nat.sqrt (X w).length + 1))
  have hT : ComputableInPolyTime T encBits encUnary :=
    idxOfWithInput (bitsToList.comp id') (const false)
  have hX : ComputableInPolyTime X encBits encBits :=
    bitsDropWithInput id' (unary_succ.comp hT)
  have hN : ComputableInPolyTime (fun w => (X w).length) encBits encUnary :=
    length_bits.comp hX
  have hR : ComputableInPolyTime R encBits encUnary :=
    unary_sub' hN (unary_mul' (const (3 * (C + 1)))
      (unary_mul' (unary_succ.comp (unary_log_two.comp hN))
        (unary_succ.comp (unary_sqrt.comp hN))))
  have hinst : ComputableInPolyTime (fun w => (⟨X w, T w, R w⟩ : Cslib.Kolmogorov.MINKT.Instance))
      encBits Cslib.Kolmogorov.MINKT.enc :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_mk.comp (hX.prod (hT.prod hR))
  have hinst1 : ComputableInPolyTime
      (fun w => (⟨X w, T w, R w - 1⟩ : Cslib.Kolmogorov.MINKT.Instance))
      encBits Cslib.Kolmogorov.MINKT.enc :=
    Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_mk.comp
      (hX.prod (hT.prod (unary_sub' hR (const 1))))
  have hsearch : ComputableInPolyTime
      (fun w => minktSearch ⟨X w, T w, R w - 1⟩ (2 ^ (n₀ + 1))) encBits encBool :=
    computableInPolyTime_minktSearch (N := fun _ => 2 ^ (n₀ + 1)) hinst1
      (const (2 ^ (n₀ + 1)))
  have hdec : ComputableInPolyTime (fun w => decide (1 ≤ R w)) encBits encBool :=
    unary_le' (const 1) hR
  have hsmall : ComputableInPolyTime
      (fun w => some (decide (1 ≤ R w) && minktSearch ⟨X w, T w, R w - 1⟩ (2 ^ (n₀ + 1))))
      encBits (encOption encBool) :=
    (optionSome encBool).comp (bool_and' hdec hsearch)
  have hcall : ComputableInPolyTime (fun w => f ⟨X w, T w, R w⟩) encBits encBool :=
    hf.comp hinst
  have hlarge : ComputableInPolyTime
      (fun w => if f ⟨X w, T w, R w⟩ then (none : Option Bool) else some false)
      encBits (encOption encBool) :=
    ite hcall (const none) (const (some false))
  have hc1 : ComputableInPolyTime (fun w => decide ((X w).length ≤ n₀)) encBits encBool :=
    unary_le' hN (const n₀)
  have hmid := ite hc1 hsmall hlarge
  have hc0 : ComputableInPolyTime (fun w => decide ((X w).length ≤ 0)) encBits encBool :=
    unary_le' hN (const 0)
  have hall := ite hc0 (const (none : Option Bool)) hmid
  convert hall using 1
  funext w
  by_cases hx : X w = []
  · have hx' : (w.drop (w.idxOf false + 1)) = [] := hx
    simp [avgDeltaP_minkt_of_gapMINKT_algorithm, hx', X, T]
  · have hfw : false ∈ w := by
      by_contra hn
      apply hx
      change w.drop (w.idxOf false + 1) = []
      rw [List.idxOf_eq_length hn]
      exact List.drop_eq_nil_of_le (by omega)
    have hx' : (w.drop (w.idxOf false + 1)) ≠ [] := hx
    have hlen : ¬ (X w).length ≤ 0 := fun h => hx (List.length_eq_zero_iff.mp (by omega))
    have hd : decide ((X w).length ≤ 0) = false := decide_eq_false hlen
    have hc : ¬(false ∉ w ∨ w.drop (w.idxOf false + 1) = []) := by simp [hfw, hx']
    simp only [avgDeltaP_minkt_of_gapMINKT_algorithm, hd, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right hc]
    simp only [decide_eq_true_eq]
    rfl)

/-- On every support word, every
answer supplied by the algorithm agrees with membership in `MINKT[r]`. -/
private theorem gap_algorithm_correct_on_support
    {C : ℕ} {p : Polynomial ℕ} (f : Cslib.Kolmogorov.MINKT.Instance → Bool)
    (hf : (Cslib.Kolmogorov.GapMINKT
        (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) +
          (Nat.log 2 n + 1) ^ 2))
        (fun n t => t + p.eval (n + t))
        (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _)).SolvedBy f)
    (n₀ : ℕ) :
    ∀ N w b, w ∈ (distKT.dist N).support →
      avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f w = some b →
        (b = true ↔ w ∈ randLang
          (fun n => n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1)))) := by
  intro N w b hw hA
  by_cases hN : 2 ≤ N
  · rcases exists_padWord_of_mem_support_distKT hN hw with ⟨t, x, hx, rfl⟩
    have hfalse : false ∈ padWord t x := by simp [padWord]
    have hidx := idxOf_false_padWord t x
    have hdrop := drop_padWord t x
    by_cases hsmall : x.length ≤ n₀
    · let rn := x.length - 3 * (C + 1) *
        ((Nat.log 2 x.length + 1) * (Nat.sqrt x.length + 1))
      by_cases hrnPos : 1 ≤ rn
      · have hrnle : rn ≤ n₀ := by
          dsimp [rn]
          exact (Nat.sub_le _ _).trans hsmall
        have hbudget : 2 ^ ((rn - 1) + 1) ≤ 2 ^ (n₀ + 1) := by
          apply Nat.pow_le_pow_right (by norm_num)
          omega
        have hsearch : minktSearch ⟨x, t, rn - 1⟩ (2 ^ (n₀ + 1)) = true ↔
            Cslib.Kolmogorov.timeBoundedAt t x ≤ ((rn - 1 : ℕ) : ℕ∞) := by
          rw [minktSearch_eq_true_iff hbudget, Cslib.Kolmogorov.MINKT.mk_mem_iff]
        have hsubCast : ((rn - 1 : ℕ) : ℕ∞) = (rn : ℕ∞) - 1 := by
          exact ENat.natCast_sub rn 1
        have hlt : Cslib.Kolmogorov.timeBoundedAt t x < (rn : ℕ∞) ↔
            Cslib.Kolmogorov.timeBoundedAt t x ≤ ((rn - 1 : ℕ) : ℕ∞) := by
          constructor
          · intro h
            exact (ENat.le_sub_one_of_lt h).trans_eq hsubCast.symm
          · intro h
            exact h.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.sub_lt hrnPos (by omega)))
        have hbool : (decide (1 ≤ rn) &&
            minktSearch ⟨x, t, rn - 1⟩ (2 ^ (n₀ + 1))) = true ↔
            Cslib.Kolmogorov.timeBoundedAt t x < (rn : ℕ∞) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hsearch, hlt]
          simp [hrnPos]
        have hval : b = (decide (1 ≤ rn) &&
            minktSearch ⟨x, t, rn - 1⟩ (2 ^ (n₀ + 1))) := by
          have hA' : some (decide (1 ≤ rn) &&
              minktSearch ⟨x, t, rn - 1⟩ (2 ^ (n₀ + 1))) = some b := by
            simpa [avgDeltaP_minkt_of_gapMINKT_algorithm, hfalse, hx, hidx, hdrop,
              hsmall, rn] using hA
          exact (Option.some.inj hA').symm
        rw [padWord_mem_randLang_iff, hval]
        exact hbool
      · have hrn0 : rn = 0 := by omega
        have hval : b = false := by
          have hA' : some (decide (1 ≤ rn) &&
              minktSearch ⟨x, t, rn - 1⟩ (2 ^ (n₀ + 1))) = some b := by
            simpa [avgDeltaP_minkt_of_gapMINKT_algorithm, hfalse, hx, hidx, hdrop,
              hsmall, rn] using hA
          have := Option.some.inj hA'
          simpa [hrn0] using this.symm
        rw [padWord_mem_randLang_iff]
        have hnot : ¬ Cslib.Kolmogorov.timeBoundedAt t x < (rn : ℕ∞) := by
          simp [rn, hrn0]
        constructor
        · intro hb
          simp [hval] at hb
        · intro h
          exact (hnot h).elim
    · let rn := x.length - 3 * (C + 1) *
        ((Nat.log 2 x.length + 1) * (Nat.sqrt x.length + 1))
      have hA' : (if f ⟨x, t, rn⟩ then none else some false) = some b := by
        simpa [avgDeltaP_minkt_of_gapMINKT_algorithm, hfalse, hx, hidx, hdrop,
          hsmall, rn] using hA
      cases hfv : f ⟨x, t, rn⟩ with
      | true => simp [hfv] at hA'
      | false =>
        have hb : b = false := by
          have := Option.some.inj (by simpa [hfv] using hA')
          simpa using this.symm
        have hnot : ¬ Cslib.Kolmogorov.timeBoundedAt t x < (rn : ℕ∞) := by
          intro hlt
          have hmem : (⟨x, t, rn⟩ : Cslib.Kolmogorov.MINKT.Instance) ∈
              Cslib.Kolmogorov.MINKT :=
            Cslib.Kolmogorov.MINKT.mk_mem_iff.mpr hlt.le
          have hyes : (⟨x, t, rn⟩ : Cslib.Kolmogorov.MINKT.Instance) ∈
              (Cslib.Kolmogorov.GapMINKT
                (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) +
                  (Nat.log 2 n + 1) ^ 2))
                (fun n t => t + p.eval (n + t))
                (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _)).yes := by
            simpa using hmem
          have htrue := hf.1 ⟨x, t, rn⟩ hyes
          rw [hfv] at htrue
          cases htrue
        rw [padWord_mem_randLang_iff]
        constructor
        · intro hbtrue
          simp [hb] at hbtrue
        · exact fun h => (hnot h).elim
  · have hw' : w ∈ (distKTAt N).support := hw
    rw [distKTAt, ite_eq_right hN, PMF.support_pure] at hw'
    have hw'' : w = List.replicate N true := hw'
    subst w
    have hfalse : false ∉ List.replicate N true := by simp
    simp [avgDeltaP_minkt_of_gapMINKT_algorithm, hfalse] at hA

/-- On a fixed positive payload
length above the threshold, the number of words on which the algorithm abstains has the stated
uniform probability bound. -/
private theorem large_slice_failure_bound
    {C : ℕ} {p : Polynomial ℕ} (f : Cslib.Kolmogorov.MINKT.Instance → Bool)
    (hf : (Cslib.Kolmogorov.GapMINKT
        (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) +
          (Nat.log 2 n + 1) ^ 2))
        (fun n t => t + p.eval (n + t))
        (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _)).SolvedBy f)
    (n₀ n t : ℕ) (hn : n₀ < n)
    (hcount : 6 * n * (n + 1) *
      2 ^ (sqrtGap C n
        (n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))) + 1) ≤ 2 ^ n) :
    (Cslib.BitString.uniformList n).toOuterMeasure
        {x | avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t x) = none} ≤
      ((6 * n * (n + 1) : ℕ) : ENNReal)⁻¹ := by
  classical
  have hn1 : 1 ≤ n := by omega
  have key : ∀ x : List Bool, x.length = n →
      avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t x) = none →
        f ⟨x, t, n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))⟩ = true := by
    intro x hx hnone
    have hfalse : false ∈ padWord t x := by simp [padWord]
    have hx0 : x ≠ [] := by
      rintro rfl
      simp at hx
      omega
    have hnle : ¬ x.length ≤ n₀ := by omega
    simp only [avgDeltaP_minkt_of_gapMINKT_algorithm, hfalse, not_true_eq_false,
      idxOf_false_padWord, drop_padWord, hx0, or_self, ↓reduceIte, hnle, ite_eq_left_iff,
      Bool.not_eq_true, reduceCtorEq, imp_false, Bool.not_eq_false] at hnone
    rw [hx] at hnone
    exact hnone
  have hsub : (Finset.univ.filter fun u : Fin n → Bool =>
      avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t (List.ofFn u)) = none) ⊆
      (Finset.univ.filter fun u : Fin n → Bool =>
        Cslib.Kolmogorov.timeBoundedAt (t + p.eval (n + t)) (List.ofFn u) ≤
          ((sqrtGap C n (n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))) : ℕ) :
            ℕ∞)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hfu := key (List.ofFn u) (List.length_ofFn) hu
    by_contra hlt
    rw [not_le] at hlt
    have hno : (⟨List.ofFn u, t, n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))⟩ :
        Cslib.Kolmogorov.MINKT.Instance) ∈ (Cslib.Kolmogorov.GapMINKT
          (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) +
            (Nat.log 2 n + 1) ^ 2))
          (fun n t => t + p.eval (n + t))
          (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _)).no := by
      rw [Cslib.Kolmogorov.GapMINKT.no_eq]
      refine Cslib.Kolmogorov.GapMINKT.mem_noSet_iff.mpr ?_
      simpa only [List.length_ofFn, sqrtGap] using hlt
    have hfalse := hf.2 _ hno
    rw [hfalse] at hfu
    cases hfu
  have hcard : (Finset.univ.filter fun u : Fin n → Bool =>
      avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t (List.ofFn u)) = none).card <
      2 ^ (sqrtGap C n (n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))) + 1) :=
    lt_of_le_of_lt (Finset.card_le_card hsub)
      (Cslib.Kolmogorov.card_filter_timeBoundedAt_le_lt
        (enc := fun u : Fin n → Bool => List.ofFn u) (fun _ _ h => List.ofFn_injective h)
        (t + p.eval (n + t))
        (sqrtGap C n (n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1)))))
  have hmul : (Finset.univ.filter fun u : Fin n → Bool =>
      avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t (List.ofFn u)) = none).card *
      (6 * n * (n + 1)) ≤ 2 ^ n := by
    refine le_trans ?_ hcount
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hcard.le
  have h0 := uniformList_toOuterMeasure n
    (fun x => avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t x) = none)
  refine h0.le.trans ?_
  have hm0 : ((6 * n * (n + 1) : ℕ) : ENNReal) ≠ 0 := by
    have : 0 < 6 * n * (n + 1) := by positivity
    exact_mod_cast this.ne'
  rw [ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← div_eq_mul_inv]
  refine (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl (ENNReal.natCast_ne_top _))).2 ?_
  exact_mod_cast hmul

private lemma avgDeltaP_minkt_of_gapMINKT_tele (K : ℕ) :
    ∑ i ∈ Finset.range K, (((i + 1) * (i + 2) : ℕ) : ENNReal)⁻¹ +
      ((K + 1 : ℕ) : ENNReal)⁻¹ = 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have inv_eq : ∀ n : ℕ, 0 < n → ((n : ℕ) : ENNReal)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) :=
      fun n hn => by
        rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
    have key : (((K + 1) * (K + 2) : ℕ) : ENNReal)⁻¹ + ((K + 1 + 1 : ℕ) : ENNReal)⁻¹ =
        ((K + 1 : ℕ) : ENNReal)⁻¹ := by
      rw [inv_eq _ (by positivity), inv_eq _ (by positivity), inv_eq _ (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    rw [key]
    exact ih

/-- The average of the slice bounds over `D^KT` telescopes the reciprocals to give `hDelta`. -/
private theorem average_slice_failure_bound
    (C n₀ : ℕ) (f : Cslib.Kolmogorov.MINKT.Instance → Bool)
    (hslice : ∀ n t, n₀ < n →
      (Cslib.BitString.uniformList n).toOuterMeasure
          {x | avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord t x) = none} ≤
        ((6 * n * (n + 1) : ℕ) : ENNReal)⁻¹) :
    ∀ N, (distKT.dist N).toOuterMeasure
        {w | avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f w = none} ≤ hDelta N := by
  intro N
  by_cases hN : 2 ≤ N
  · rw [distKT_toOuterMeasure hN]
    have hterm : ∀ i : Fin (N - 2 + 1),
        (Cslib.BitString.uniformList (i + 1)).toOuterMeasure
          {x | avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord (N - 2 - i) x) = none} ≤
        (((6 : ℕ) : ENNReal))⁻¹ *
          ((((i : ℕ) + 1) * ((i : ℕ) + 2) : ℕ) : ENNReal)⁻¹ := by
      intro i
      have hb : (((6 : ℕ) : ENNReal))⁻¹ * ((((i : ℕ) + 1) * ((i : ℕ) + 2) : ℕ) : ENNReal)⁻¹ =
          ((6 * ((i : ℕ) + 1) * ((i : ℕ) + 1 + 1) : ℕ) : ENNReal)⁻¹ := by
        have h6 : (6 * ((i : ℕ) + 1) * ((i : ℕ) + 1 + 1) : ℕ) =
            6 * (((i : ℕ) + 1) * ((i : ℕ) + 2)) := by ring
        rw [h6, Nat.cast_mul 6 ((((i : ℕ) + 1) * ((i : ℕ) + 2) : ℕ)),
          ENNReal.mul_inv (by simp) (by simp)]
      rw [hb]
      by_cases hn : n₀ < (i : ℕ) + 1
      · exact hslice _ _ hn
      · have hzero : (Cslib.BitString.uniformList (i + 1)).toOuterMeasure
            {x | avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f (padWord (N - 2 - i) x) = none}
              = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          intro x hx hnone
          have hlen := Cslib.BitString.length_of_mem_support_uniformList hx
          simp only [Set.mem_ofPred_eq] at hnone
          have hfalse : false ∈ padWord (N - 2 - i) x := by simp [padWord]
          have hx0 : x ≠ [] := by
            rintro rfl
            simp at hlen
          have hle : x.length ≤ n₀ := by omega
          simp [avgDeltaP_minkt_of_gapMINKT_algorithm, hfalse, idxOf_false_padWord,
            drop_padWord, hx0, hle] at hnone
        rw [hzero]
        exact bot_le
    have hsum : ∑ i : Fin (N - 2 + 1),
        ((((i : ℕ) + 1) * ((i : ℕ) + 2) : ℕ) : ENNReal)⁻¹ ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i + 1) * (i + 2) : ℕ) : ENNReal)⁻¹)
        (N - 2 + 1)]
      exact le_self_add.trans (avgDeltaP_minkt_of_gapMINKT_tele (N - 2 + 1)).le
    calc _ ≤ ∑ i : Fin (N - 2 + 1), ((N - 1 : ℕ) : ENNReal)⁻¹ *
          ((((6 : ℕ) : ENNReal))⁻¹ *
            ((((i : ℕ) + 1) * ((i : ℕ) + 2) : ℕ) : ENNReal)⁻¹) :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hterm i
      _ = ((N - 1 : ℕ) : ENNReal)⁻¹ * (((6 : ℕ) : ENNReal)⁻¹ *
          ∑ i : Fin (N - 2 + 1), ((((i : ℕ) + 1) * ((i : ℕ) + 2) : ℕ) : ENNReal)⁻¹) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((N - 1 : ℕ) : ENNReal)⁻¹ * (((6 : ℕ) : ENNReal)⁻¹ * 1) := by gcongr
      _ = hDelta N := by
          rw [hDelta, mul_one, mul_comm, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  · have h1 : N - 1 = 0 ∨ N = 0 := by omega
    have : hDelta N = ⊤ := by
      have : N - 1 = 0 := by omega
      simp [hDelta, this]
    rw [this]
    exact le_top

/-- If `GapMINKT` with the additive gap `s + C (lg n (√s + 1) + lg² n)` is in `PromiseP`, then
`(MINKT[r], D^KT)` with `r n = n − 3 (C + 1) lg n (⌊√n⌋ + 1)` has an errorless algorithm with
failure probability `1/(6m)`. -/
theorem avgDeltaP_minkt_of_gapMINKT {C : ℕ} {p : Polynomial ℕ}
    (h : Cslib.Kolmogorov.GapMINKT
        (fun n s => s + C * ((Nat.log 2 n + 1) * (Nat.sqrt s + 1) + (Nat.log 2 n + 1) ^ 2))
        (fun n t => t + p.eval (n + t))
        (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_right _ _) ∈
        Cslib.Complexity.PromiseP Cslib.Kolmogorov.MINKT.enc) :
    randDist (fun n => n - 3 * (C + 1) * ((Nat.log 2 n + 1) * (Nat.sqrt n + 1))) ∈
      Cslib.Complexity.AvgDeltaP hDelta := by
  classical
  rw [Cslib.Complexity.mem_AvgDeltaP]
  obtain ⟨f, hf, hsolve⟩ := Cslib.Complexity.mem_PromiseP_iff.mp h
  let n₀ := max (2 ^ 20) ((24 * (C + 1)) ^ 4)
  let A := avgDeltaP_minkt_of_gapMINKT_algorithm C n₀ f
  refine ⟨A, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact gap_algorithm_polynomial_time C n₀ f hf
  · exact gap_algorithm_correct_on_support f hsolve n₀
  · apply average_slice_failure_bound C n₀ f
    intro n t hn
    exact large_slice_failure_bound f hsolve n₀ n t hn
      (large_length_failure_count_bound C n hn)

end Cslib.Kolmogorov.Hirahara18
