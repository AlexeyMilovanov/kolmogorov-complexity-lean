/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import CslibFrontier.Crypto.Game.Statistical
public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Computability.Probabilistic.LinearHash
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
-- Needs private base definitions and lemmas such as `coreSeedLen` and `stepAuxInverter`.
import all CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# A pad-dominant conditional entropy-preserving generator under a stretched schedule

The Liu–Pass conditional entropy-preserving pseudorandom generator built from a one-way function
`g` evaluates an extractor-hash block on a core seed of length `L(k)` and copies the rest of the
seed verbatim. Here the block index `k` attached to the seed length `n` is chosen by an arbitrary
schedule `σ` (`k` is the largest index at most `n` with `σ k ≤ n`, or zero if none fits). For
the polynomially stretched schedule `σ(k) = L(k) (k + 1)^D` the core occupies a vanishing,
polynomially small prefix of the seed, while the generator stays a
`(1 / n^δ, γ)`-conditional entropy-preserving generator with entropy loss `(2 d + 4) ⌊log₂ n⌋`.

The arithmetic parameters of the core block are restated as public functions `ro*`; they agree
definitionally with the corresponding internal parameters of the base construction.

## Main definitions

* `Cslib.Crypto.coreOut`: the core extractor-hash block on a core seed, with explicit log-length.
* `Cslib.Crypto.CoreArgs`, `Cslib.Crypto.eCoreArgs`: the input bundle of `coreOut` and its encoding.
* `Cslib.Crypto.rawGenS`, `Cslib.Crypto.fullGenS`: the generator under a schedule `σ`.

## Main results

* `Cslib.Crypto.computableInPolyTime_coreOut`, `Cslib.Crypto.computableInPolyTime_fullGenS`:
  polynomial-time computability.
* `Cslib.Crypto.length_coreOut`, `Cslib.Crypto.length_fullGenS`,
  `Cslib.Crypto.fullGenS_eq_rawGenS`: exact output lengths.
* `Cslib.Crypto.OneWay.condEPPRG_fullGenS`: every one-way function `g` with polynomially bounded
  image length yields the conditional entropy-preserving generator `fullGenS σ g …` for the
  stretched schedule `σ(k) = L(k) (k + 1)^D`, for every `D`.

## References

* Y. Liu and R. Pass, *On One-way Functions and Kolmogorov Complexity*, arXiv:2009.11514v1
  (ECCC TR20-052, revision 2), Theorem 3.1, Section 5 and Appendix A.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Probability.PMF BitString Filter Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Core parameters and the core extractor-hash block -/

/-- Width `⌊log₂ k⌋ + 1` of the regularity-index prefix of a core seed for block index `k`. -/
def roRegWidth (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- Maximal extra hash-output length `2 d ⌊log₂ k⌋ + γ_core ⌊log₂ k⌋ + ⌊log₂ k⌋ + 1`. -/
def roMMax (d γ_core k : ℕ) : ℕ :=
  2 * (d * Nat.log 2 k) + γ_core * Nat.log 2 k + Nat.log 2 k + 1

/-- Number `k + roMMax d γ_core k` of rows of the second hash matrix. -/
def roH2Rows (d γ_core k : ℕ) : ℕ := k + roMMax d γ_core k

/-- Total length of a core seed for block index `k`: regularity index, input `x` of length `k`,
first hash matrix of `k · imgLen k` bits and second hash matrix of `roH2Rows d γ_core k · k`
bits. -/
def roCoreSeedLen (imgLen : ℕ → ℕ) (d γ_core k : ℕ) : ℕ :=
  roRegWidth k + k + k * imgLen k + roH2Rows d γ_core k * k

/-- Extra hash-output length `2 d ⌊log₂ k⌋ + ⌊log₂ k⌋ + 1 + γ ℓ`, where `ℓ` plays the role
of `⌊log₂ n⌋` for the full seed length `n`. -/
def roMActualLog (d γ k ℓ : ℕ) : ℕ :=
  2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 + γ * ℓ

/-- Output length `min (r - d ⌊log₂ k⌋) (k - 2 d ⌊log₂ k⌋)` of the hash applied to the input `x`,
for regularity index `r`. -/
def roL2Val (d k r : ℕ) : ℕ := min (r - d * Nat.log 2 k) (k - 2 * (d * Nat.log 2 k))

/-- Output length `(k - 2 d ⌊log₂ k⌋) - roL2Val d k r` of the hash applied to the image `g x`. -/
def roL1Val (d k r : ℕ) : ℕ := (k - 2 * (d * Nat.log 2 k)) - roL2Val d k r

/-- The core extractor-hash block: the core seed `zc` is sliced into a regularity index `r`, an
input `x` of length `k` and two hash matrices `h1`, `h2`; the output is
`h1 ++ h1(g x) ++ h2 ++ h2(x)`, the two hashes having output lengths `roL1Val d k r` and
`roL2Val d k r + roMActualLog d γ k ℓ`. -/
def coreOut (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ k ℓ : ℕ)
    (zc : List Bool) : List Bool :=
  let w := roRegWidth k
  let r := Cslib.BitString.boundedBinaryValue k (zc.take w)
  let l1 := roL1Val d k r
  let l2 := roL2Val d k r
  let x := (zc.drop w).take k
  let h1 := (zc.drop (w + k)).take (k * imgLen k)
  let h2 := (zc.drop (w + k + k * imgLen k)).take (roH2Rows d γ_core k * k)
  h1 ++ Cslib.BitString.LinearHash.wordHash l1 h1 (g x) ++
    h2 ++ Cslib.BitString.LinearHash.wordHash (l2 + roMActualLog d γ k ℓ) h2 x

/-- The core seed is longer than the block index: `k + 1 ≤ roCoreSeedLen imgLen d γ_core k`. -/
theorem roCoreSeedLen_ge_succ (imgLen : ℕ → ℕ) (d γ_core k : ℕ) :
    k + 1 ≤ roCoreSeedLen imgLen d γ_core k := by
  unfold roCoreSeedLen roRegWidth; omega

/-- The two hash output lengths add up to `k - 2 d ⌊log₂ k⌋`. -/
theorem roL1Val_add_roL2Val (d k r : ℕ) :
    roL1Val d k r + roL2Val d k r = k - 2 * (d * Nat.log 2 k) := by
  unfold roL1Val roL2Val; omega

/-- On a core seed of sufficient length, the core block has length
`roCoreSeedLen imgLen d γ_core k + γ ℓ`. -/
theorem length_coreOut (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ k ℓ : ℕ)
    (zc : List Bool) (hk : 2 * (d * Nat.log 2 k) ≤ k)
    (hzc : roCoreSeedLen imgLen d γ_core k ≤ zc.length) :
    (coreOut g imgLen d γ_core γ k ℓ zc).length = roCoreSeedLen imgLen d γ_core k + γ * ℓ := by
  have := roL1Val_add_roL2Val d k
    (Cslib.BitString.boundedBinaryValue k (zc.take (roRegWidth k)))
  simp only [coreOut, roCoreSeedLen, roRegWidth, roMActualLog, List.length_append,
    List.length_drop, List.length_take, Cslib.BitString.LinearHash.length_wordHash] at hzc this ⊢
  unfold roH2Rows at *
  omega

/-! ### Polynomial-time computability of the core block -/

/-- Input bundle for evaluating the core extractor-hash block `coreOut` with unary numeric
parameters `(d, γ_core, γ, k, ℓ)` and bitstring core seed `zc`. -/
structure CoreArgs where
  /-- The hash-gap parameter `d`. -/
  d : ℕ
  /-- The stretch parameter `γ_core` bounding the second hash matrix. -/
  γ_core : ℕ
  /-- The stretch parameter `γ`. -/
  γ : ℕ
  /-- The block index `k`. -/
  k : ℕ
  /-- The log-length `ℓ` of the full seed. -/
  ℓ : ℕ
  /-- The core seed. -/
  zc : List Bool

/-- Encoding of `CoreArgs`: the five numeric fields in unary, the core seed as raw bits. -/
enc_structure eCoreArgs : CoreArgs where
  d : encUnary,
  γ_core : encUnary,
  γ : encUnary,
  k : encUnary,
  ℓ : encUnary,
  zc : encBits

/-- The core seed length `(d, γ_core, k) ↦ roCoreSeedLen imgLen d γ_core k` is computable in
polynomial time on unary inputs when `imgLen` is. -/
theorem computableInPolyTime_roCoreSeedLen {imgLen : ℕ → ℕ}
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => roCoreSeedLen imgLen p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  unfold roCoreSeedLen roRegWidth roH2Rows roMMax
  fun_prop

/-- The core block is computable in polynomial time from `eCoreArgs` when `g` and `imgLen` are. -/
@[local fun_prop]
private theorem computableInPolyTime_roRegWidth_args :
    ComputableInPolyTime (fun a : CoreArgs => roRegWidth a.k) eCoreArgs encUnary := by
  unfold roRegWidth
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_roMActualLog_args :
    ComputableInPolyTime (fun a : CoreArgs => roMActualLog a.d a.γ a.k a.ℓ)
      eCoreArgs encUnary := by
  unfold roMActualLog
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_roL1Val_args :
    ComputableInPolyTime (fun a : CoreArgs => roL1Val a.d a.k
      (Cslib.BitString.boundedBinaryValue a.k (a.zc.take (roRegWidth a.k))))
      eCoreArgs encUnary := by
  have hr : ComputableInPolyTime (fun a : CoreArgs =>
      Cslib.BitString.boundedBinaryValue a.k (a.zc.take (roRegWidth a.k)))
      eCoreArgs encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValueWithInput
      (by fun_prop) (by fun_prop)
  unfold roL1Val roL2Val roRegWidth
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_roL2Val_args :
    ComputableInPolyTime (fun a : CoreArgs => roL2Val a.d a.k
      (Cslib.BitString.boundedBinaryValue a.k (a.zc.take (roRegWidth a.k))))
      eCoreArgs encUnary := by
  have hr : ComputableInPolyTime (fun a : CoreArgs =>
      Cslib.BitString.boundedBinaryValue a.k (a.zc.take (roRegWidth a.k)))
      eCoreArgs encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValueWithInput
      (by fun_prop) (by fun_prop)
  unfold roL2Val roRegWidth
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_roH2Rows_args :
    ComputableInPolyTime (fun a : CoreArgs => roH2Rows a.d a.γ_core a.k)
      eCoreArgs encUnary := by
  unfold roH2Rows roMMax
  fun_prop

/-- The core extractor-hash block is computable in polynomial time when `g` and `imgLen` are. -/
theorem computableInPolyTime_coreOut {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ComputableInPolyTime
      (fun a : CoreArgs => coreOut g imgLen a.d a.γ_core a.γ a.k a.ℓ a.zc)
      eCoreArgs encBits := by
  polytime [coreOut]

/-! ### The generator under an arbitrary schedule -/

/-- The raw generator under schedule `σ`: for a seed `z` of length `n`, with block index
`k = GeneratorReindex.parameter σ n` and core length `L = roCoreSeedLen imgLen d γ_core k`, output
the pad `z.drop L` followed by the core block on `z.take L` with log-length `⌊log₂ n⌋`. -/
def rawGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let n := z.length
  let k := GeneratorReindex.parameter σ n
  let L := roCoreSeedLen imgLen d γ_core k
  z.drop L ++ coreOut g imgLen d γ_core γ k (Nat.log 2 n) (z.take L)

/-- The generator under schedule `σ`: `rawGenS` padded with zeros or truncated to the exact length
`n + γ ⌊log₂ n⌋`. -/
def fullGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let targetLen := z.length + γ * Nat.log 2 z.length
  (rawGenS σ g imgLen d γ_core γ z ++ List.replicate targetLen false).take targetLen

/-- `fullGenS` stretches a seed of length `n` to length `n + γ ⌊log₂ n⌋`. -/
theorem length_fullGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (z : List Bool) :
    (fullGenS σ g imgLen d γ_core γ z).length = z.length + γ * Nat.log 2 z.length := by
  simp [fullGenS]

/-- When the core seed fits into the seed and `2 d ⌊log₂ k⌋ ≤ k`, no padding or truncation
happens: `fullGenS` equals `rawGenS`. -/
theorem fullGenS_eq_rawGenS (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (z : List Bool)
    (hL : roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) ≤ z.length)
    (hk : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ z.length)) ≤
      GeneratorReindex.parameter σ z.length) :
    fullGenS σ g imgLen d γ_core γ z = rawGenS σ g imgLen d γ_core γ z := by
  refine List.take_left' ?_
  have := length_coreOut g imgLen d γ_core γ (GeneratorReindex.parameter σ z.length)
    (Nat.log 2 z.length) (z.take (roCoreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter σ z.length))) hk (by simp; omega)
  simp only [rawGenS, List.length_append, List.length_drop] at this ⊢
  omega

/-- `fullGenS σ g imgLen d γ_core γ` is computable in polynomial time when `σ`, `g` and `imgLen`
are. -/
theorem computableInPolyTime_fullGenS {σ : ℕ → ℕ} {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hσ_poly : ComputableInPolyTime σ encUnary encUnary)
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) (d γ_core γ : ℕ) :
    ComputableInPolyTime (fullGenS σ g imgLen d γ_core γ) encBits encBits := by
  have hk : ComputableInPolyTime
      (fun z : List Bool => GeneratorReindex.parameter σ z.length) encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter hσ_poly .length_bits
  have hpair : ComputableInPolyTime
      (fun z : List Bool => (d, (γ_core, GeneratorReindex.parameter σ z.length))) encBits
      (encProd encUnary (encProd encUnary encUnary)) :=
    (ComputableInPolyTime.const d).prod ((ComputableInPolyTime.const γ_core).prod hk)
  have hL : ComputableInPolyTime
      (fun z : List Bool => roCoreSeedLen imgLen d γ_core
        (GeneratorReindex.parameter σ z.length)) encBits encUnary :=
    (computableInPolyTime_roCoreSeedLen himgLen).comp hpair
  have hℓ : ComputableInPolyTime (fun z : List Bool => Nat.log 2 z.length) encBits encUnary :=
    ComputableInPolyTime.unary_log_two.comp .length_bits
  have hzc : ComputableInPolyTime
      (fun z : List Bool => z.take (roCoreSeedLen imgLen d γ_core
        (GeneratorReindex.parameter σ z.length))) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput .id' hL
  have hargs : ComputableInPolyTime
      (fun z : List Bool => CoreArgs.mk d γ_core γ (GeneratorReindex.parameter σ z.length)
        (Nat.log 2 z.length) (z.take (roCoreSeedLen imgLen d γ_core
          (GeneratorReindex.parameter σ z.length)))) encBits eCoreArgs := by
    exact eCoreArgs_mk_polyTime (ComputableInPolyTime.const d)
      (ComputableInPolyTime.const γ_core) (ComputableInPolyTime.const γ) hk hℓ hzc
  have hcore : ComputableInPolyTime
      (fun z : List Bool => coreOut g imgLen d γ_core γ (GeneratorReindex.parameter σ z.length)
        (Nat.log 2 z.length) (z.take (roCoreSeedLen imgLen d γ_core
          (GeneratorReindex.parameter σ z.length)))) encBits encBits :=
    (computableInPolyTime_coreOut hg himgLen).comp hargs
  have hraw : ComputableInPolyTime (rawGenS σ g imgLen d γ_core γ) encBits encBits := by
    change ComputableInPolyTime
      (fun z : List Bool => z.drop (roCoreSeedLen imgLen d γ_core
        (GeneratorReindex.parameter σ z.length)) ++
          coreOut g imgLen d γ_core γ (GeneratorReindex.parameter σ z.length)
            (Nat.log 2 z.length) (z.take (roCoreSeedLen imgLen d γ_core
              (GeneratorReindex.parameter σ z.length)))) encBits encBits
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsDropWithInput .id' hL) hcore
  have htarget : ComputableInPolyTime
      (fun z : List Bool => z.length + γ * Nat.log 2 z.length) encBits encUnary :=
    ComputableInPolyTime.unary_add' .length_bits
      (.unary_mul' (.const γ) (ComputableInPolyTime.unary_log_two.comp .length_bits))
  exact ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hraw
      ((ComputableInPolyTime.bitsReplicate false).comp htarget)) htarget

/-! ### Schedule bounds and the packed-seed identity -/

/-- For a schedule dominating the core seed length, with `k` the block index of `n`, `σ 0 ≤ n`
and `σ (k + 1) ≤ k ^ E`: the core seed fits (`L(k) ≤ n`), `n < σ (k + 1)`, `n ≤ k ^ E`, `k < n`
and `1 ≤ n`. -/
theorem schedule_parameter_bounds {σ : ℕ → ℕ} {imgLen : ℕ → ℕ} {d γ_core E n k : ℕ}
    (hL_le_σ : ∀ j, roCoreSeedLen imgLen d γ_core j ≤ σ j)
    (hk : k = GeneratorReindex.parameter σ n)
    (hn0 : σ 0 ≤ n) (hσ_pow : σ (k + 1) ≤ k ^ E) :
    roCoreSeedLen imgLen d γ_core k ≤ n ∧
      n < σ (k + 1) ∧
      n ≤ k ^ E ∧
      k < n ∧
      1 ≤ n := by
  subst k
  have hfits : roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤ n :=
    (hL_le_σ _).trans (GeneratorReindex.parameter_fits hn0)
  have hlt_next : n < σ (GeneratorReindex.parameter σ n + 1) :=
    GeneratorReindex.lt_length_succ_parameter
      (fun j => (roCoreSeedLen_ge_succ imgLen d γ_core j).trans (hL_le_σ j)) n
  have hk_lt_n : GeneratorReindex.parameter σ n < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      ((roCoreSeedLen_ge_succ imgLen d γ_core _).trans hfits)
  exact ⟨hfits, hlt_next, hlt_next.le.trans hσ_pow, hk_lt_n, by omega⟩

/-- On a packed seed `(x, h1, h2, pad)` with regularity index `r`, the generator outputs
`pad ++ h1 ++ h1(g x) ++ h2 ++ h2(x)` with the hash output lengths of the base construction. -/
private theorem fullGenS_packSeedWords (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core γ n r : ℕ)
    (hr : r ≤ GeneratorReindex.parameter σ n)
    (hfits : roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ n)) ≤
      GeneratorReindex.parameter σ n)
    (t : SeedTuple imgLen d γ_core (GeneratorReindex.parameter σ n) n) :
    let k := GeneratorReindex.parameter σ n
    fullGenS σ g imgLen d γ_core γ (packSeedWords r t) =
      List.ofFn t.2.2.2 ++ List.ofFn t.2.1 ++
        Cslib.BitString.LinearHash.wordHash (l1Val d k r) (List.ofFn t.2.1) (g (List.ofFn t.1)) ++
        List.ofFn t.2.2.1 ++
        Cslib.BitString.LinearHash.wordHash (l2Val d k r + mActual d γ k n)
          (List.ofFn t.2.2.1) (List.ofFn t.1) := by
  intro k
  have hu0 : (binaryWord (regWidth (GeneratorReindex.parameter σ n)) r).length =
      regWidth (GeneratorReindex.parameter σ n) :=
    length_binaryWord (lt_two_pow_regWidth hr)
  have hlen : (packSeedWords r t).length = n := length_packSeedWords hr hfits t
  let corePrefix := binaryWord (regWidth (GeneratorReindex.parameter σ n)) r ++
    (List.ofFn t.1 ++ (List.ofFn t.2.1 ++ List.ofFn t.2.2.1))
  have hpack : packSeedWords r t = corePrefix ++ List.ofFn t.2.2.2 := by
    simp only [packSeedWords, corePrefix, List.append_assoc]
  have hprefixLen : corePrefix.length =
      roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) := by
    dsimp only [corePrefix]
    simp only [List.length_append, List.length_ofFn, hu0]
    unfold roCoreSeedLen roRegWidth roH2Rows roMMax regWidth h2Rows mMax
    omega
  have hprefix : (packSeedWords r t).take
      (roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n)) = corePrefix := by
    rw [hpack, ← hprefixLen]
    exact List.take_left' rfl
  have hdrop0 : corePrefix.drop (roRegWidth (GeneratorReindex.parameter σ n)) =
      List.ofFn t.1 ++ (List.ofFn t.2.1 ++ List.ofFn t.2.2.1) := by
    change (binaryWord (regWidth (GeneratorReindex.parameter σ n)) r ++
      (List.ofFn t.1 ++ (List.ofFn t.2.1 ++ List.ofFn t.2.2.1))).drop
      (regWidth (GeneratorReindex.parameter σ n)) = _
    rw [List.drop_left' hu0]
  have hdrop1 : corePrefix.drop (roRegWidth (GeneratorReindex.parameter σ n) +
      GeneratorReindex.parameter σ n) =
      List.ofFn t.2.1 ++ List.ofFn t.2.2.1 := by
    rw [← List.drop_drop, hdrop0, List.drop_left' List.length_ofFn]
  have hdrop2 : corePrefix.drop (roRegWidth (GeneratorReindex.parameter σ n) +
      GeneratorReindex.parameter σ n + GeneratorReindex.parameter σ n *
        imgLen (GeneratorReindex.parameter σ n)) = List.ofFn t.2.2.1 := by
    rw [← List.drop_drop, hdrop1, List.drop_left' List.length_ofFn]
  have htake2 : (List.ofFn t.2.2.1).take
      (roH2Rows d γ_core (GeneratorReindex.parameter σ n) *
        GeneratorReindex.parameter σ n) = List.ofFn t.2.2.1 :=
    List.take_of_length_le (by simp only [List.length_ofFn]; rfl)
  have hdrop3 : (packSeedWords r t).drop
      (roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n)) =
      List.ofFn t.2.2.2 := by
    rw [hpack, ← hprefixLen, List.drop_left' rfl]
  rw [fullGenS_eq_rawGenS σ g imgLen d γ_core γ (packSeedWords r t)
    (by rwa [hlen]) (by rwa [hlen])]
  unfold rawGenS
  dsimp only
  rw [hlen, hdrop3, hprefix]
  dsimp only [coreOut]
  have htake0 : corePrefix.take (roRegWidth (GeneratorReindex.parameter σ n)) =
      binaryWord (regWidth (GeneratorReindex.parameter σ n)) r := by
    change (binaryWord (regWidth (GeneratorReindex.parameter σ n)) r ++
      (List.ofFn t.1 ++ (List.ofFn t.2.1 ++ List.ofFn t.2.2.1))).take
      (regWidth (GeneratorReindex.parameter σ n)) = _
    rw [List.take_left' hu0]
  rw [htake0,
    Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_binaryWord, Nat.min_eq_right hr,
    hdrop0, hdrop1, hdrop2, htake2,
    List.take_left' (List.length_ofFn (f := t.1)),
    List.take_left' (List.length_ofFn (f := t.2.1))]
  simp only [List.append_assoc, roL1Val, roL2Val, l1Val, l2Val,
    roMActualLog, mActual, k]

/-! ### Conditioning events and conditional entropy -/

/-- The conditioning event for seed length `n`: the packed seeds whose input `x` lies in the
bucket `S k` and whose regularity index is `r k`, for the block index `k` of `n` under `σ` (all
seeds when the core seed does not fit). -/
@[no_expose] noncomputable def condSeedSetS (σ : ℕ → ℕ) (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (Cslib.BitString k)) (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    Finset (Cslib.BitString n) := by
  classical
  let k := GeneratorReindex.parameter σ n
  exact if hfits : coreSeedLen imgLen d γ_core k ≤ n then
    (S k ×ˢ (Finset.univ : Finset (RestTuple imgLen d γ_core k n))).map
      (packSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits)
  else Finset.univ

/-- The conditioning events are nonempty when the buckets are. -/
theorem condSeedSetS_nonempty (σ : ℕ → ℕ) (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (Cslib.BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    (condSeedSetS σ imgLen d γ_core S r n).Nonempty := by
  unfold condSeedSetS
  dsimp only
  split_ifs
  · exact Finset.map_nonempty.mpr ((hS _).product Finset.univ_nonempty)
  · exact Finset.univ_nonempty

/-- A uniform sample of the conditioning event is a packed seed of a uniform bucket element `x`
and independent uniform `h1`, `h2` and pad. -/
private theorem uniformOfFinset_condSeedSetS_map_ofFn (σ : ℕ → ℕ) (imgLen : ℕ → ℕ)
    (d γ_core : ℕ) (S : ∀ k, Finset (Cslib.BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    {S' : Finset (Cslib.BitString k)} (hS' : S'.Nonempty) (hS_eq : S k = S') :
    (PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
      (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn =
      (PMF.uniformOfFinset S' hS').bind fun x =>
        (PMF.uniformOfFintype (Cslib.BitString (k * imgLen k))).bind fun h1 =>
          (PMF.uniformOfFintype (Cslib.BitString (h2Rows d γ_core k * k))).bind fun h2 =>
            (PMF.uniformOfFintype (Cslib.BitString (n - coreSeedLen imgLen d γ_core k))).map
              fun pad => packSeedWords (r k).val (x, h1, h2, pad) := by
  classical
  subst hS_eq hk
  let k0 := GeneratorReindex.parameter σ n
  have hpmf : PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
      (condSeedSetS_nonempty σ imgLen d γ_core S hS r n) =
      (PMF.uniformOfFinset (S k0 ×ˢ (Finset.univ : Finset (RestTuple imgLen d γ_core k0 n)))
        ((hS k0).product Finset.univ_nonempty)).map
          (packSeedEmb (Nat.le_of_lt_succ (r k0).isLt) hfits) := by
    rw [PMF.map_uniformOfFinset_of_injOn _ _
      (Function.Injective.injOn (packSeedEmb _ _).injective)]
    congr 1
    unfold condSeedSetS
    rw [← Finset.map_eq_image]
    exact dite_eq_left hfits
  rw [hpmf, PMF.map_comp, uniformOfFinset_product_univ (hs := hS k0)]
  simp only [pmf_norm, RestTuple, ← PMF.uniformOfFintype_prod, ofFn_packSeedEmb]
  rfl

/-- If the leftover-hash distribution of the core is `1 / m²`-close to uniform, where
`m = lhlPrefixLen d k n`, then the conditional output of `fullGenS` has entropy at least
`m - 2`. -/
private theorem entropy_fullGenS_condSeedSetS_ge (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core γ : ℕ) (S : ∀ k, Finset (Cslib.BitString k))
    (hS : ∀ k, (S k).Nonempty) (r : ∀ k, Fin (k + 1)) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hg_len : ∀ x : Cslib.BitString k, (g (List.ofFn x)).length = imgLen k)
    (hS_eq : S k = regularityBucket (finiteFn g imgLen k) (r k))
    (hdist : dist
      (coreLHLDist (finiteFn g imgLen k) (r k) (hS_eq ▸ hS k)
        (l1Val_le d k (r k).val) (l2Val_le_h2Rows d γ_core k (r k).val))
      (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
        (h2Rows d γ_core k)) ≤ 1 / (lhlPrefixLen d k n : ℝ) ^ 2) :
    ((lhlPrefixLen d k n : ℝ) - 2) ≤
      PMF.entropy ((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
        (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map fun x =>
          Cslib.BitString.ofList (n + γ * Nat.log 2 n)
            (fullGenS σ g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk
  set k := GeneratorReindex.parameter σ n
  let f (x : Cslib.BitString k) : Cslib.BitString (imgLen k) :=
    finiteFn g imgLen k x
  have hS_reg : (regularityBucket f (r k)).Nonempty := hS_eq ▸ hS k
  let m_lhl := lhlPrefixLen d k n
  let padLen := n - coreSeedLen imgLen d γ_core k
  let m1 := l1Val d k (r k).val
  let m2 := l2Val d k (r k).val
  let c2 := h2Rows d γ_core k
  let D_lhl := ((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
    (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn).map fun z =>
      Cslib.BitString.ofList m_lhl ((fullGenS σ g imgLen d γ_core γ z).take m_lhl)
  let packLHL
      (c : (Cslib.BitString (k * imgLen k) × Cslib.BitString m1) ×
        (Cslib.BitString (c2 * k) × Cslib.BitString m2)) :=
    (PMF.uniformOfFintype (Cslib.BitString padLen)).map fun pad =>
      Cslib.BitString.ofList m_lhl (List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
        List.ofFn c.2.1 ++ List.ofFn c.2.2)
  have hlen := lhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
  have hreal_lhl : D_lhl = (coreLHLDist f (r k) hS_reg (l1Val_le d k (r k).val)
      (l2Val_le_h2Rows d γ_core k (r k).val)).bind packLHL := by
    dsimp only [D_lhl, coreLHLDist, packLHL]
    rw [uniformOfFinset_condSeedSetS_map_ofFn σ imgLen d γ_core S hS r rfl hfits hS_reg hS_eq]
    simp only [pmf_norm]
    congr 1
    funext x
    congr 1
    funext h1
    congr 1
    funext h2
    congr 1
    funext pad
    congr 1
    rw [fullGenS_packSeedWords σ g imgLen d γ_core γ n (r k).val
      (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad)]
    set u := List.ofFn pad ++ List.ofFn h1 ++
      Cslib.BitString.LinearHash.wordHash m1 (List.ofFn h1) (g (List.ofFn x)) ++ List.ofFn h2
    have hu : m_lhl = u.length + m2 := by
      simp only [u, List.length_append, List.length_ofFn,
        Cslib.BitString.LinearHash.length_wordHash]
      exact hlen.symm
    rw [hu, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, wordHash_take (Nat.le_add_right m2 _),
      wordHash_ofFn_prefix (l2Val_le_h2Rows d γ_core k (r k).val)]
    dsimp only [u]
    rw [show g (List.ofFn x) = List.ofFn (f x) from (ofFn_ofList (hg_len x)).symm,
      wordHash_ofFn_prefix (l1Val_le d k (r k).val)]
    rfl
  have hunif_lhl : (unifCoreDist k (imgLen k) m1 m2 c2).bind packLHL =
      PMF.uniformOfFintype (Cslib.BitString m_lhl) := by
    have h : (unifCoreDist k (imgLen k) m1 m2 c2).bind packLHL =
        ((unifCoreDist k (imgLen k) m1 m2 c2).bind fun c =>
          (PMF.uniformOfFintype (Cslib.BitString padLen)).map fun pad =>
            List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
              List.ofFn c.2.1 ++ List.ofFn c.2.2).map (Cslib.BitString.ofList m_lhl) := by
      simp only [packLHL, pmf_norm]
    rw [h, unifCoreDist_bind_pad_append, hlen, Cslib.BitString.uniformList_ofList]
  have hent : ((m_lhl : ℝ) - 2) ≤ PMF.entropy D_lhl := by
    by_cases hm_lhl : 1 ≤ m_lhl
    · exact entropy_ge_of_dist_uniform_le hm_lhl D_lhl (by
        rw [hreal_lhl, ← hunif_lhl]
        exact (PMF.dist_bind_le _ _ packLHL).trans hdist)
    · have hmzero : m_lhl = 0 := by omega
      have hnonneg := PMF.entropy_nonneg D_lhl
      have hmcast : (m_lhl : ℝ) = 0 := by exact_mod_cast hmzero
      linarith
  refine hent.trans ?_
  have hmap : D_lhl = ((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
      (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map fun x =>
        Cslib.BitString.ofList (n + γ * Nat.log 2 n)
          (fullGenS σ g imgLen d γ_core γ (List.ofFn x))).map
          fun y => Cslib.BitString.ofList m_lhl (List.ofFn y) := by
    simp only [D_lhl, PMF.map_comp, Function.comp_def]
    congr 1
    funext x
    rw [ofFn_ofList (by simp only [length_fullGenS, List.length_ofFn]),
      Cslib.BitString.ofList_take]
  rw [hmap]
  exact PMF.entropy_map_le _ _

/-- Conditional entropy preservation: with `d = 2 (E (2δ + 4) + 4)`, dense regularity buckets and
the schedule bounds at the block index `k ≥ 8` of `n`, the output of `fullGenS` on a uniform
element of the conditioning event has Shannon entropy at least `n - (2 d + 4) ⌊log₂ n⌋`. -/
theorem fullGenS_condSeedSetS_entropy_ge {σ : ℕ → ℕ} {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ} (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core : ℕ) (hd : d = 2 * (E * (2 * δ + 4) + 4))
    (hL_le_σ : ∀ j, roCoreSeedLen imgLen d γ_core j ≤ σ j)
    (S : ∀ k, Finset (Cslib.BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (hS_eq : ∀ k, S k = regularityBucket
      (fun x : Cslib.BitString k => Cslib.BitString.ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (S k).card)
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter σ n)
    (hn0 : σ 0 ≤ n) (hlog_n1 : 1 ≤ Nat.log 2 n)
    (hk8 : 8 ≤ k) (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hσ_pow : σ (k + 1) ≤ k ^ E) :
    (n : ℝ) - ((2 * d + 4 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
        (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map fun x =>
          Cslib.BitString.ofList (n + γ * Nat.log 2 n)
            (fullGenS σ g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk_eq
  set k := GeneratorReindex.parameter σ n
  let f_k (x : Cslib.BitString k) : Cslib.BitString (imgLen k) :=
    finiteFn g imgLen k x
  have hS_reg : (regularityBucket f_k (r k)).Nonempty := hS_eq k ▸ hS k
  obtain ⟨hfits, -, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    schedule_parameter_bounds hL_le_σ rfl hn0 hσ_pow
  have hh2_pos : 1 ≤ roH2Rows d γ_core k * k := by
    apply Nat.mul_pos
    · unfold roH2Rows roMMax
      omega
    · omega
  have hsub_le_core : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 + 1 ≤
      roCoreSeedLen imgLen d γ_core k := by
    clear * - hk_2d hh2_pos
    unfold roCoreSeedLen roRegWidth
    omega
  have hfits_k : roCoreSeedLen imgLen d γ_core k ≤ n := by
    simpa only [k] using hfits
  have hsub_succ_le_n : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 + 1 ≤ n := by
    clear * - hsub_le_core hfits_k
    omega
  have hsub_le_n : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 ≤ n := by
    omega
  have hlhl_pos : 1 ≤ lhlPrefixLen d k n := by
    clear * - hsub_succ_le_n
    unfold lhlPrefixLen
    omega
  have hlhl_le_n : lhlPrefixLen d k n ≤ n := by
    exact Nat.sub_le _ _
  have hdist_core :
      dist (coreLHLDist (finiteFn g imgLen k) (r k) hS_reg
          (l1Val_le d k (r k).val) (l2Val_le_h2Rows d γ_core k (r k).val))
        (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
          (roH2Rows d γ_core k)) ≤ 1 / (lhlPrefixLen d k n : ℝ) ^ 2 :=
    (dist_coreLHLDist_unifCoreDist_le_of_gap (finiteFn g imgLen k) (r k) hS_reg
        (hS_eq k ▸ hdense k) hgap).trans <|
      (hd ▸ sqrt_lhl_err_le (δ := δ) hk8 hn_pos hn_le_pow).trans <|
        one_div_le_one_div_of_le (by positivity) <| by
          exact_mod_cast ((Nat.pow_le_pow_left hlhl_le_n 2).trans
            (Nat.pow_le_pow_right hn_pos (Nat.le_add_left 2 δ))).trans (by omega :
              n ^ (δ + 2) ≤ 4 * n ^ (δ + 2))
  have hent := entropy_fullGenS_condSeedSetS_ge σ g imgLen d γ_core γ S hS r rfl hfits hk_2d
    (fun x => by simp only [himgLen, List.length_ofFn]) (hS_eq k) hdist_core
  have hlog_kn_r : (Nat.log 2 k : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.log_mono_right hk_lt_n.le
  refine le_trans ?_ hent
  unfold lhlPrefixLen
  rw [Nat.cast_sub hsub_le_n]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlog_kn_r (Nat.cast_nonneg (α := ℝ) d),
    (by exact_mod_cast hlog_n1 : (1 : ℝ) ≤ Nat.log 2 n)]

/-! ### The inverter and the hybrid telescopes -/

/-- The uniform inverter for `g` under schedule `σ`: at block index `k`, sample dyadic indices
for the regularity index, seed-length offset and hybrid step using bounds `k + 1`, `σ (k + 1)`
and the corresponding hybrid length, then run the step inverter with these guesses. -/
@[no_expose] noncomputable def condInverterS (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (d γ_core γ c_eval d_eval deg : ℕ) : Inverter := fun k image => do
  let r_val ← Cslib.ProbComp.sampleDyadicIndex (k + 1)
  let n_offset ← Cslib.ProbComp.sampleDyadicIndex (σ (k + 1))
  let j ← Cslib.ProbComp.sampleDyadicIndex
    (mActual d γ k (coreSeedLen imgLen d γ_core k + n_offset))
  stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset j image

/-- `condInverterS` is a probabilistic polynomial-time inverter when `σ`, `g`, `imgLen` and the
distinguisher's evaluator are polynomial-time. -/
@[local fun_prop]
private theorem isPPT_condInverterS_coreSeedLen_computable {α : Type}
    {encode : α ↪ List Bool} {imgLen : ℕ → ℕ} (himgLen :
      ComputableInPolyTime imgLen encUnary encUnary) (d γ_core : ℕ) {k : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => coreSeedLen imgLen d γ_core (k a)) encode encUnary := by
  unfold coreSeedLen regWidth h2Rows mMax
  fun_prop

@[local fun_prop]
private theorem isPPT_condInverterS_mActual_computable {α : Type}
    {encode : α ↪ List Bool} (d γ : ℕ) {k n : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hn : ComputableInPolyTime n encode encUnary) :
    ComputableInPolyTime (fun a => mActual d γ (k a) (n a)) encode encUnary := by
  unfold mActual
  fun_prop

@[local fun_prop]
private theorem isPPT_condInverterS_stepAuxPPT {α : Type} {encode : α ↪ List Bool}
    {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (d γ_core γ c_eval d_eval deg : ℕ)
    {k r_val n_offset j : α → ℕ} {image : α → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encBool)
    (hk : ComputableInPolyTime k encode encUnary)
    (hr_val : ComputableInPolyTime r_val encode encUnary)
    (hn_offset : ComputableInPolyTime n_offset encode encUnary)
    (hj : ComputableInPolyTime j encode encUnary)
    (himage : ComputableInPolyTime image encode encBits) :
    IsPPTOn encode encBits (fun a => stepAuxInverter g imgLen evaluate d γ_core γ
      c_eval d_eval deg (k a) (r_val a) (n_offset a) (j a) (image a)) := by
  unfold stepAuxInverter innerGuessInverter wordStepPredictor wordChallenge spliceMatrixWord
    condCoinBudget l1Val l2Val h2Rows mMax
  fun_prop

private theorem isPPT_condInverterS {σ : ℕ → ℕ} {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hσ : ComputableInPolyTime σ encUnary encUnary)
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (hevaluate : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encBool)
    (d γ_core γ c_eval d_eval deg : ℕ) :
    Cslib.Probability.IsPPT encBits
      (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg) := by
  have hsucc : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.1 + 1) (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' (.fst encUnary encBits) (.const 1)
  have hσsucc : ComputableInPolyTime
      (fun p : ℕ × List Bool => σ (p.1 + 1)) (encProd encUnary encBits) encUnary :=
    hσ.comp hsucc
  unfold condInverterS
  fun_prop

/-- Fibre telescope: twice the `m`-step hybrid difference on the fibre of `x₀` is at most the
Goldreich–Levin and fibre errors plus `2^{m+1}` times the dyadic guessing loss times the success
probability of `condInverterS` on `g x₀`. -/
private theorem fiberHybridS_total_le (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ)
    {k : ℕ} (f : Cslib.BitString k → Cslib.BitString (imgLen k))
    (hf : ∀ x : Cslib.BitString k, g (List.ofFn x) = List.ofFn (f x))
    (x₀ : Cslib.BitString k)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg r_val n_offset : ℕ)
    (hr_le : r_val ≤ k + 1)
    (hn_off_le : n_offset ≤ σ (k + 1))
    (hm_le : l2Val d k r_val + mActual d γ k (coreSeedLen imgLen d γ_core k + n_offset) ≤
      h2Rows d γ_core k) :
    let n := coreSeedLen imgLen d γ_core k + n_offset
    let m := mActual d γ k n
    let coinLen := condCoinBudget c_eval d_eval γ n
    2 * ((fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen m
          hm_le true).toReal -
        (fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen 0
          (by omega) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        (if l2Val d k r_val = 0 then 0 else
          2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r_val) /
            Nat.card {x : Cslib.BitString k // f x = f x₀}))) +
      (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) * (dyadicSize (σ (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) *
        (((Cslib.ProbComp.eval (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg
          k (List.ofFn (f x₀)))).map (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
  intro n m coinLen
  let F (j : ℕ) : ℝ :=
    if hj : l2Val d k r_val + j ≤ h2Rows d γ_core k then
      (fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r_val n_offset m coinLen j hj true).toReal
    else 0
  let C : ℝ := fiberErr deg k (l2Val d k r_val)
    (Nat.card {x : BitString k // f x = f x₀})
  let stepInv (j : ℕ) : ℝ :=
    (((Cslib.ProbComp.eval (stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg
      k r_val n_offset j (List.ofFn (f x₀)))).map
        (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  have hsum_step : 2 * (F m - F 0) ≤
      (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j := by
    have hm_sum : (m : ℝ) * C + (2 : ℝ) ^ (m + 1) * ∑ j ∈ Finset.range m, stepInv j =
        ∑ j ∈ Finset.range m, (C + (2 : ℝ) ^ (m + 1) * stepInv j) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [← Finset.sum_range_sub, Finset.mul_sum, hm_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_lt' : j < mActual d γ k (coreSeedLen imgLen d γ_core k + n_offset) := hj_lt
    have hidx_lt : l2Val d k r_val + j < h2Rows d γ_core k := by omega
    rw [show F (j + 1) = _ from dite_eq_left (Nat.succ_le_of_lt hidx_lt),
      show F j = _ from dite_eq_left hidx_lt.le]
    have h1 := fiberHybrid_step_le g imgLen f hf x₀ evaluate pol d γ_core γ c_eval d_eval deg
      r_val n_offset j hj_lt' hidx_lt
    have hmul : (2 : ℝ) ^ (j + 2) * stepInv j ≤ (2 : ℝ) ^ (m + 1) * stepInv j :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by dsimp [m] at hj_lt; omega)) ENNReal.toReal_nonneg
    refine (h1.trans (add_le_add le_rfl hmul))
  let E (w : List Bool) := decide (g w = List.ofFn (f x₀))
  let runOff r_v n_off := do
    let j ← Cslib.ProbComp.sampleDyadicIndex
      (mActual d γ k (coreSeedLen imgLen d γ_core k + n_off))
    stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_v n_off j
      (List.ofFn (f x₀))
  have hdyadic := (sum_range_le_mul_sampleDyadicIndex m
    (stepAuxInverter g imgLen evaluate d γ_core γ c_eval d_eval deg k r_val n_offset ·
      (List.ofFn (f x₀))) E).trans <|
    mul_le_mul_of_nonneg_left
      ((single_le_mul_sampleDyadicIndex (σ (k + 1)) n_offset hn_off_le
        (runOff r_val) E).trans <|
        mul_le_mul_of_nonneg_left (single_le_mul_sampleDyadicIndex (k + 1) r_val hr_le
          (fun r_v => do
            let n_off ← Cslib.ProbComp.sampleDyadicIndex (σ (k + 1))
            runOff r_v n_off) E) (by positivity))
      (by positivity)
  rw [show F m = _ from dite_eq_left hm_le,
    show F 0 = _ from dite_eq_left (by omega)] at hsum_step
  have hmul_inv := mul_le_mul_of_nonneg_left hdyadic (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))
  dsimp only [C, stepInv, condInverterS, E, runOff, fiberErr] at hsum_step hmul_inv ⊢
  linarith

/-- Bucket telescope: for `L(k) ≤ n < σ (k + 1)` and a dense regularity bucket with gap
`r + d ⌊log₂ k⌋ ≤ k`, the `m`-step hybrid difference averaged over the bucket is bounded by the
Goldreich–Levin error, the hash error and the success probability of `condInverterS` times the
dyadic guessing loss. -/
private theorem bucketHybridS_total_le {σ : ℕ → ℕ} {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg k n : ℕ) (r : Fin (k + 1))
    (hS : (regularityBucket (finiteFn g imgLen k) r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) r).card)
    (hgap : r.val + d * Nat.log 2 k ≤ k)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n) (hlt_next : n < σ (k + 1))
    (hm_le : l2Val d k r.val + mActual d γ k n ≤ h2Rows d γ_core k) :
    (((PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) r) hS).bind fun x₀ =>
        fiberHybridAcceptDist (finiteFn g imgLen k) x₀ evaluate pol n d γ_core r.val
          (n - coreSeedLen imgLen d γ_core k) (mActual d γ k n)
          (condCoinBudget c_eval d_eval γ n) (mActual d γ k n) hm_le) true).toReal -
      (((PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) r) hS).bind fun x₀ =>
        fiberHybridAcceptDist (finiteFn g imgLen k) x₀ evaluate pol n d γ_core r.val
          (n - coreSeedLen imgLen d γ_core k) (mActual d γ k n)
          (condCoinBudget c_eval d_eval γ n) 0 (l2Val_le_h2Rows d γ_core k r.val)) true).toReal ≤
      (mActual d γ k n : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (mActual d γ k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (mActual d γ k n + 1) * (dyadicSize (mActual d γ k n) : ℝ) *
        (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
  classical
  let f := finiteFn g imgLen k
  have hf : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x) := by
    intro x
    exact (finiteFn_ofFn himgLen x).symm
  let n_offset := n - coreSeedLen imgLen d γ_core k
  have hn_eq : coreSeedLen imgLen d γ_core k + n_offset = n := by
    dsimp [n_offset]
    omega
  have hn_off_le : n_offset ≤ σ (k + 1) := by
    dsimp [n_offset]
    omega
  have hm_le' :
      l2Val d k r.val + mActual d γ k
        (coreSeedLen imgLen d γ_core k + n_offset) ≤ h2Rows d γ_core k := by
    simpa only [hn_eq] using hm_le
  let m := mActual d γ k n
  let coinLen := condCoinBudget c_eval d_eval γ n
  let side := PMF.uniformOfFinset (regularityBucket f r) hS
  let invX (x₀ : BitString k) : ℝ :=
    (((Cslib.ProbComp.eval
      (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg k
        (List.ofFn (f x₀)))).map
      (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  let W : ℝ := (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
    (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ)
  have htwice :
      2 * (((side.bind fun x₀ =>
          fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen m
            hm_le) true).toReal -
        ((side.bind fun x₀ =>
          fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen 0
            (l2Val_le_h2Rows d γ_core k r.val)) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) +
      W * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
    refine (two_mul_bind_sub_toReal_le side
      (fun x₀ => fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen m
        hm_le)
      (fun x₀ => fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen 0
        (l2Val_le_h2Rows d γ_core k r.val))
      ((m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)))) W invX
      fun x₀ ha => by
        have hx₀ : x₀ ∈ regularityBucket f r := by
          by_contra hnot
          exact ha (by simp only [side, PMF.uniformOfFinset_apply, hnot, ↓reduceIte])
        have htot₀ := fiberHybridS_total_le σ g imgLen f hf x₀ evaluate pol
          d γ_core γ c_eval d_eval deg r.val n_offset r.isLt.le hn_off_le hm_le'
        have htot : 2 * ((fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset
            m coinLen m hm_le true).toReal -
            (fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset
              m coinLen 0 (l2Val_le_h2Rows d γ_core k r.val) true).toReal) ≤
            (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
              (if l2Val d k r.val = 0 then 0 else
                2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r.val) /
                  Nat.card {x : BitString k // f x = f x₀}))) +
            (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
              (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) *
              (((Cslib.ProbComp.eval
                (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg
                  k (List.ofFn (f x₀)))).map
                (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
          simpa only [hn_eq] using htot₀
        have hfib_err :
            (if l2Val d k r.val = 0 then 0 else
              2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r.val) /
                Nat.card {x : BitString k // f x = f x₀})) ≤
            2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) :=
          sqrt_l2Val_fiber_le (by norm_num) hgap
            (by exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx₀).1)
        have hm_err := mul_le_mul_of_nonneg_left
          (add_le_add_left hfib_err (1 / (GoldreichLevin.precision deg k : ℝ)))
          (Nat.cast_nonneg (α := ℝ) m)
        dsimp only [W, invX, m, coinLen] at htot hm_err ⊢
        linarith).trans ?_
    have hbucket_le := sum_uniformOfFinset_le_mul_uniformOfFintype
      (regularityBucket f r) hS hdense invX (fun _ => ENNReal.toReal_nonneg)
    rw [← inversionGame_succProbability_eq g f hf
      (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg)] at hbucket_le
    have hmul_W := mul_le_mul_of_nonneg_left hbucket_le
      (by positivity : 0 ≤ W)
    dsimp only [W, side] at hmul_W ⊢
    linarith
  have hscale :
      2 * ((m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
        (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
        (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
          (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) *
          (k + 1 : ℝ) *
          (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
            (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
              c_eval d_eval deg) k)) : ℝ)) =
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) +
        W * (k + 1 : ℝ) *
          (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
            (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
              c_eval d_eval deg) k)) : ℝ) := by
    dsimp only [W]
    have hp : (GoldreichLevin.precision deg k : ℝ) ≠ 0 := by
      exact_mod_cast (GoldreichLevin.precision_pos deg k).ne'
    field_simp [hp]
  have htwice' := htwice
  dsimp only [side, f, m, coinLen] at htwice'
  linarith [htwice', hscale]

/-! ### Distinguishing advantage -/

private theorem dist_condSeedSetS_uniform_le_bind_fiberHybridAcceptDist_top_eq_S
    (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (S : ∀ k, Finset (Cslib.BitString k))
    (hS : ∀ k, (S k).Nonempty) (r : ∀ k, Fin (k + 1))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    {n k coinLen : ℕ} (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hf : ∀ x : Cslib.BitString k,
      g (List.ofFn x) = List.ofFn (finiteFn g imgLen k x))
    (hS_eq : S k = regularityBucket (finiteFn g imgLen k) (r k))
    (hm_le : l2Val d k (r k).val + mActual d γ k n ≤ h2Rows d γ_core k) :
    let f (x : Cslib.BitString k) : Cslib.BitString (imgLen k) :=
      finiteFn g imgLen k x
    ((PMF.uniformOfFinset (regularityBucket f (r k)) (hS_eq ▸ hS k)).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val
        (n - coreSeedLen imgLen d γ_core k) (mActual d γ k n) coinLen
        (mActual d γ k n) hm_le) =
    ((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
      (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn).bind fun seed =>
        (Cslib.BitString.uniformList coinLen).map fun coins =>
          evaluate (n, fullGenS σ g imgLen d γ_core γ seed) coins ^^ pol := by
  subst hk
  set k := GeneratorReindex.parameter σ n
  intro f
  rw [bind_fiberHybridAcceptDist_eq,
    uniformOfFinset_condSeedSetS_map_ofFn σ imgLen d γ_core S hS r rfl hfits
      (hS_eq ▸ hS k) hS_eq]
  rw [Nat.sub_self, Cslib.BitString.uniformList_zero]
  simp only [pmf_norm, Cslib.BitString.uniformList]
  congr 1
  funext x
  pmf_swap with h1 h2 pad coins
  rw [List.append_nil,
    fullGenS_packSeedWords σ g imgLen d γ_core γ n (r k).val
      (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad),
    hf x, wordHash_ofFn_prefix hm_le h2 x]
  rfl

private theorem dist_condSeedSetS_uniform_le_bucketHybrid_le_of_hf
    {σ : ℕ → ℕ} {g : List Bool → List Bool} {imgLen : ℕ → ℕ} {k n : ℕ}
    (hf : ∀ x : Cslib.BitString k,
      g (List.ofFn x) = List.ofFn (finiteFn g imgLen k x))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (pol : Bool)
    (d γ_core γ c_eval d_eval deg : ℕ) (r : Fin (k + 1))
    (hS : (regularityBucket (finiteFn g imgLen k) r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) r).card)
    (hgap : r.val + d * Nat.log 2 k ≤ k)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n) (hlt_next : n < σ (k + 1))
    (hm_le : l2Val d k r.val + mActual d γ k n ≤ h2Rows d γ_core k) :
    (((PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) r) hS).bind fun x₀ =>
        fiberHybridAcceptDist (finiteFn g imgLen k) x₀ evaluate pol n d γ_core r.val
          (n - coreSeedLen imgLen d γ_core k) (mActual d γ k n)
          (condCoinBudget c_eval d_eval γ n) (mActual d γ k n) hm_le) true).toReal -
      (((PMF.uniformOfFinset (regularityBucket (finiteFn g imgLen k) r) hS).bind fun x₀ =>
        fiberHybridAcceptDist (finiteFn g imgLen k) x₀ evaluate pol n d γ_core r.val
          (n - coreSeedLen imgLen d γ_core k) (mActual d γ k n)
          (condCoinBudget c_eval d_eval γ n) 0 (l2Val_le_h2Rows d γ_core k r.val)) true).toReal ≤
      (mActual d γ k n : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (mActual d γ k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (mActual d γ k n + 1) *
        (dyadicSize (mActual d γ k n) : ℝ) * (dyadicSize (σ (k + 1)) : ℝ) *
        (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
  classical
  let f := finiteFn g imgLen k
  have hf' : ∀ x : BitString k, g (List.ofFn x) = List.ofFn (f x) := by
    intro x
    simpa only [f] using hf x
  let n_offset := n - coreSeedLen imgLen d γ_core k
  have hn_eq : coreSeedLen imgLen d γ_core k + n_offset = n := by
    dsimp [n_offset]
    omega
  have hn_off_le : n_offset ≤ σ (k + 1) := by
    dsimp [n_offset]
    omega
  have hm_le' :
      l2Val d k r.val + mActual d γ k
        (coreSeedLen imgLen d γ_core k + n_offset) ≤ h2Rows d γ_core k := by
    simpa only [hn_eq] using hm_le
  let m := mActual d γ k n
  let coinLen := condCoinBudget c_eval d_eval γ n
  let side := PMF.uniformOfFinset (regularityBucket f r) hS
  let invX (x₀ : BitString k) : ℝ :=
    (((Cslib.ProbComp.eval
      (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg k
        (List.ofFn (f x₀)))).map
      (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal
  let W : ℝ := (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
    (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ)
  have htwice :
      2 * (((side.bind fun x₀ =>
          fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen m
            hm_le) true).toReal -
        ((side.bind fun x₀ =>
          fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen 0
            (l2Val_le_h2Rows d γ_core k r.val)) true).toReal) ≤
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) +
      W * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
    refine (two_mul_bind_sub_toReal_le side
      (fun x₀ => fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen m
        hm_le)
      (fun x₀ => fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset m coinLen 0
        (l2Val_le_h2Rows d γ_core k r.val))
      ((m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)))) W invX
      fun x₀ ha => by
        have hx₀ : x₀ ∈ regularityBucket f r := by
          by_contra hnot
          exact ha (by simp only [side, PMF.uniformOfFinset_apply, hnot, ↓reduceIte])
        have htot₀ := fiberHybridS_total_le σ g imgLen f hf' x₀ evaluate pol
          d γ_core γ c_eval d_eval deg r.val n_offset r.isLt.le hn_off_le hm_le'
        have htot : 2 * ((fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset
            m coinLen m hm_le true).toReal -
            (fiberHybridAcceptDist f x₀ evaluate pol n d γ_core r.val n_offset
              m coinLen 0 (l2Val_le_h2Rows d γ_core k r.val) true).toReal) ≤
            (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
              (if l2Val d k r.val = 0 then 0 else
                2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r.val) /
                  Nat.card {x : BitString k // f x = f x₀}))) +
            (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
              (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) *
              (((Cslib.ProbComp.eval
                (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg
                  k (List.ofFn (f x₀)))).map
                (fun w => decide (g w = List.ofFn (f x₀)))) true).toReal := by
          simpa only [hn_eq] using htot₀
        have hfib_err :
            (if l2Val d k r.val = 0 then 0 else
              2 * Real.sqrt ((2 : ℝ) ^ (l2Val d k r.val) /
                Nat.card {x : BitString k // f x = f x₀})) ≤
            2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) :=
          sqrt_l2Val_fiber_le (by norm_num) hgap
            (by exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx₀).1)
        have hm_err := mul_le_mul_of_nonneg_left
          (add_le_add_left hfib_err (1 / (GoldreichLevin.precision deg k : ℝ)))
          (Nat.cast_nonneg (α := ℝ) m)
        dsimp only [W, invX, m, coinLen] at htot hm_err ⊢
        linarith).trans ?_
    have hbucket_le := sum_uniformOfFinset_le_mul_uniformOfFintype
      (regularityBucket f r) hS hdense invX (fun _ => ENNReal.toReal_nonneg)
    rw [← inversionGame_succProbability_eq g f hf'
      (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg)] at hbucket_le
    have hmul_W := mul_le_mul_of_nonneg_left hbucket_le
      (by positivity : 0 ≤ W)
    dsimp only [W, side] at hmul_W ⊢
    linarith
  have hscale :
      2 * ((m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
        (m : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
        (1 / 2) * (2 : ℝ) ^ (m + 1) * (dyadicSize m : ℝ) *
          (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) *
          (k + 1 : ℝ) *
          (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
            (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
              c_eval d_eval deg) k)) : ℝ)) =
      (m : ℝ) * (1 / (GoldreichLevin.precision deg k : ℝ) +
        2 * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k))) +
      W * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
    dsimp only [W]
    have hp : (GoldreichLevin.precision deg k : ℝ) ≠ 0 := by
      exact_mod_cast (GoldreichLevin.precision_pos deg k).ne'
    field_simp [hp]
  have htwice' := htwice
  dsimp only [side, f, m, coinLen] at htwice'
  linarith [htwice', hscale]

/-- Pointwise advantage bound: the advantage of a distinguisher with evaluator `evaluate` between
`fullGenS` on the conditioning event and the uniform distribution is at most the leftover-hash
error, the Goldreich–Levin error, the hash error and the inversion term of `condInverterS`. -/
private theorem dist_condSeedSetS_uniform_le (σ : ℕ → ℕ) (g : List Bool → List Bool)
    (imgLen : ℕ → ℕ) (d γ_core γ c_eval d_eval deg : ℕ)
    (S : ∀ k, Finset (Cslib.BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encProd encUnary encBits a).length + 1) ^ d_eval ≤ length →
      Cslib.ProbComp.eval (adversary a.1 a.2) =
        (Cslib.BitString.uniformList length).map (evaluate a))
    {n k : ℕ} (hk : k = GeneratorReindex.parameter σ n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n) (hlt_next : n < σ (k + 1))
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k) (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hm_le : l2Val d k (r k).val + mActual d γ k n ≤ h2Rows d γ_core k)
    (hf : ∀ x : Cslib.BitString k, g (List.ofFn x) = List.ofFn (finiteFn g imgLen k x))
    (hS_eq : S k = regularityBucket (finiteFn g imgLen k) (r k))
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket (finiteFn g imgLen k) (r k)).card) :
    (Cslib.Crypto.Game.advantage
      ((((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
        (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn).map
          (fullGenS σ g imgLen d γ_core γ)).bind fun y => Cslib.ProbComp.eval (adversary n y))
      ((Cslib.BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => Cslib.ProbComp.eval (adversary n y)) : ℝ) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (mActual d γ k n : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) +
      (mActual d γ k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) +
      (1 / 2) * (2 : ℝ) ^ (mActual d γ k n + 1) * (dyadicSize (mActual d γ k n) : ℝ) *
        (dyadicSize (σ (k + 1)) : ℝ) * (dyadicSize (k + 1) : ℝ) * (k + 1 : ℝ) *
        (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
          (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ
            c_eval d_eval deg) k)) : ℝ) := by
  subst hk
  set k := GeneratorReindex.parameter σ n
  let f (x : BitString k) : BitString (imgLen k) := finiteFn g imgLen k x
  have hS_reg : (regularityBucket f (r k)).Nonempty := hS_eq ▸ hS k
  let n_offset := n - coreSeedLen imgLen d γ_core k
  let coinLen := condCoinBudget c_eval d_eval γ n
  let P₁ : PMF Bool :=
    ((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
      (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn).bind fun seed =>
        (Cslib.BitString.uniformList coinLen).map
          (evaluate (n, fullGenS σ g imgLen d γ_core γ seed))
  let P₂ : PMF Bool :=
    (Cslib.BitString.uniformList (n + γ * Nat.log 2 n)).bind fun y =>
      (Cslib.BitString.uniformList coinLen).map (evaluate (n, y))
  have hreal :
      ((((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
        (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn).map
          (fullGenS σ g imgLen d γ_core γ)).bind fun y =>
            Cslib.ProbComp.eval (adversary n y)) = P₁ := by
    simp only [P₁, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun x => hlaw _ coinLen
      (length_encProd_le_condCoinBudget c_eval d_eval γ n
        ((length_fullGenS σ g imgLen d γ_core γ (List.ofFn x)).trans
          (by rw [List.length_ofFn]))))
  have hideal :
      ((Cslib.BitString.uniformList (n + γ * Nat.log 2 n)).bind fun y =>
        Cslib.ProbComp.eval (adversary n y)) = P₂ := by
    simp only [P₂, Cslib.BitString.uniformList, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun y => hlaw _ coinLen
      (length_encProd_le_condCoinBudget c_eval d_eval γ n List.length_ofFn))
  rw [hreal, hideal, Cslib.Crypto.Game.advantage_eq_nnDist, coe_nnDist]
  refine dist_bool_le_of_xor_sub_le P₁ P₂ _ fun pol => ?_
  have hP₁ : P₁.map (· ^^ pol) =
      (PMF.uniformOfFinset (regularityBucket f (r k)) hS_reg).bind fun x₀ =>
        fiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val n_offset
          (mActual d γ k n) coinLen (mActual d γ k n) hm_le := by
    rw [dist_condSeedSetS_uniform_le_bind_fiberHybridAcceptDist_top_eq_S
      σ g imgLen d γ_core γ S hS r evaluate pol rfl hfits hk_2d hf hS_eq hm_le]
    simp only [P₁, pmf_norm]
  have hL : n_offset + k * imgLen k + l1Val d k (r k).val +
      h2Rows d γ_core k * k + l2Val d k (r k).val + mActual d γ k n =
        n + γ * Nat.log 2 n := by
    have h1 := lhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
    have hcs : coreSeedLen imgLen d γ_core k =
        (Nat.log 2 k + 1) + k + k * imgLen k + h2Rows d γ_core k * k := rfl
    have h3 := lhlPrefixLen_add_mActual (γ := γ) (d := d) (k := k) (n := n) (by omega)
    dsimp only [n_offset] at h1 h3 ⊢
    omega
  have hP₂ : P₂.map (· ^^ pol) =
      (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
        (h2Rows d γ_core k)).bind
          (evalCore evaluate pol n n_offset (mActual d γ k n) coinLen) := by
    rw [unifCoreDist_bind_evalCore_eq _ _ _ _ _ _ _ _ _ _ _ _ hL]
    simp only [P₂, pmf_norm]
  have hlen0 : l2Val d k (r k).val + 0 ≤ h2Rows d γ_core k :=
    (Nat.add_zero _).le.trans (l2Val_le_h2Rows d γ_core k (r k).val)
  let P₀ : PMF Bool :=
    (PMF.uniformOfFinset (regularityBucket f (r k)) hS_reg).bind fun x₀ =>
      fiberHybridAcceptDist f x₀ evaluate pol n d γ_core (r k).val n_offset
        (mActual d γ k n) coinLen 0 hlen0
  have hdist_core : (P₀ true).toReal - ((P₂.map (· ^^ pol)) true).toReal ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
    refine ((le_abs_self _).trans_eq (dist_bool P₀ _).symm).trans ?_
    rw [show P₀ =
      (coreLHLDist f (r k) hS_reg (l1Val_le d k (r k).val)
        (l2Val_le_h2Rows d γ_core k (r k).val)).bind
          (evalCore evaluate pol n n_offset (mActual d γ k n) coinLen)
      from bind_fiberHybridAcceptDist_zero_eq f (r k) hS_reg evaluate pol n d γ_core
        n_offset (mActual d γ k n) coinLen hlen0, hP₂]
    exact (PMF.dist_bind_le _ _ _).trans
      (dist_coreLHLDist_unifCoreDist_le_of_gap f (r k) hS_reg hdense hgap)
  have hbucket := dist_condSeedSetS_uniform_le_bucketHybrid_le_of_hf
    (σ := σ) (g := g) (imgLen := imgLen) (k := k) (n := n) hf evaluate pol
    d γ_core γ c_eval d_eval deg (r k) hS_reg hdense hgap hfits hlt_next hm_le
  rw [hP₁]
  linarith [hdist_core, hbucket]

/-- Asymptotic advantage bound: with `d = 2 (E (2δ + 4) + 4)`, `γ_core = 2 γ E`, the schedule
bounds at the block index `k` of `n`, and the inversion probability of `condInverterS` at most
`(k + 1)^{-D_inv}`, the distinguishing advantage against `fullGenS` on the conditioning event is at
most `1 / n^δ`. -/
theorem fullGenS_condSeedSetS_advantage_le {σ : ℕ → ℕ} {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ} (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core c_eval d_eval : ℕ)
    (hd : d = 2 * (E * (2 * δ + 4) + 4)) (hγ_core : γ_core = γ * (2 * E))
    (hL_le_σ : ∀ j, roCoreSeedLen imgLen d γ_core j ≤ σ j)
    (S : ∀ k, Finset (Cslib.BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1))
    (hS_eq : ∀ k, S k = regularityBucket
      (fun x : Cslib.BitString k => Cslib.BitString.ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (S k).card)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (adversary : Distinguisher)
    (hlaw : ∀ (a : ℕ × List Bool) length,
      c_eval * ((encProd encUnary encBits a).length + 1) ^ d_eval ≤ length →
      Cslib.ProbComp.eval (adversary a.1 a.2) =
        (Cslib.BitString.uniformList length).map (evaluate a))
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter σ n)
    (hn0 : σ 0 ≤ n) (hk_min : 2 * d + γ_core + γ + 8 ≤ k)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k) (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hσ_pow : σ (k + 1) ≤ k ^ E)
    (hinv_le : (Cslib.Crypto.Game.succProbability (Cslib.ProbComp.eval
      (inversionGame g (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval
        (E * (δ + 2) + 2)) k)) : ℝ) ≤
      1 / ((k + 1 : ℝ) ^ ((2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ))) :
    (Cslib.Crypto.Game.advantage
      ((((PMF.uniformOfFinset (condSeedSetS σ imgLen d γ_core S r n)
        (condSeedSetS_nonempty σ imgLen d γ_core S hS r n)).map List.ofFn).map
          (fullGenS σ g imgLen d γ_core γ)).bind fun y => Cslib.ProbComp.eval (adversary n y))
      ((Cslib.BitString.uniformList (n + γ * Nat.log 2 n)).bind
        fun y => Cslib.ProbComp.eval (adversary n y)) : ℝ) ≤ 1 / (n : ℝ) ^ δ := by
  subst hk_eq
  set k := GeneratorReindex.parameter σ n
  have hfits : roCoreSeedLen imgLen d γ_core k ≤ n := by
    exact (hL_le_σ k).trans (GeneratorReindex.parameter_fits hn0)
  have hlt_next : n < σ (k + 1) :=
    GeneratorReindex.lt_length_succ_parameter
      (fun j => (roCoreSeedLen_ge_succ imgLen d γ_core j).trans (hL_le_σ j)) n
  have hn_le_pow : n ≤ k ^ E := hlt_next.le.trans hσ_pow
  have hk_lt_n : k < n := by
    have h := roCoreSeedLen_ge_succ imgLen d γ_core k
    omega
  have hn_pos : 1 ≤ n := by omega
  have hlog_le := log_le_two_mul_log_of_le_pow (by omega : 2 ≤ k) hn_le_pow
  have hm_le_mMax : mActual d γ k n ≤ mMax d γ_core k := mActual_le_mMax (by
    rw [hγ_core, Nat.mul_assoc]
    exact Nat.mul_le_mul_left γ hlog_le)
  have hm_le : l2Val d k (r k).val + mActual d γ k n ≤ h2Rows d γ_core k := by
    have := l2Val_le d k (r k).val
    unfold h2Rows
    omega
  have hm_le_n2 : mActual d γ k n ≤ n ^ 2 := by
    have hcs : coreSeedLen imgLen d γ_core k =
        (Nat.log 2 k + 1) + k + k * imgLen k + h2Rows d γ_core k * k := rfl
    change coreSeedLen imgLen d γ_core k ≤ n at hfits
    have hγ_log := Nat.mul_le_mul_left γ (Nat.log_le_self 2 n)
    unfold mActual
    calc _ ≤ (γ + 1) * n := by
          rw [show (γ + 1) * n = γ * n + n by ring]
          omega
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      _ = n ^ 2 := (sq n).symm
  have hdist := dist_condSeedSetS_uniform_le σ g imgLen d γ_core γ c_eval d_eval
    (E * (δ + 2) + 2) S hS r evaluate adversary hlaw rfl hfits hlt_next hk_2d hgap hm_le
    (fun x => (finiteFn_ofFn himgLen x).symm) (hS_eq k)
    (by rw [← hS_eq k]; exact hdense k)
  have hlhl_err : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
    rw [hd]
    exact sqrt_lhl_err_le (δ := δ) (by omega) hn_pos hn_le_pow
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hterm1 : Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := hlhl_err.trans <| one_div_le_one_div_of_le (by positivity) <|
    mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_le_pow_right hn_pos (Nat.le_add_right δ 2)) (by norm_num)
  have hterm2 := gl_err_le (δ := δ) (by omega) hn_pos hn_le_pow hm_le_n2
  have hterm3 : (mActual d γ k n : ℝ) * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ δ) := by
    have hs := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by linarith : (1 : ℝ) ≤ 2 * (k + 1 : ℝ)) (by positivity))).trans hlhl_err
    have hm_r : (mActual d γ k n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm_le_n2
    refine (mul_le_mul hm_r hs (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add (n : ℝ) δ 2]
    field_simp
  have hterm4 := inv_term_le (by omega) hn_pos hn_le_pow hσ_pow hm_le_mMax hinv_le
  dsimp only [k] at hdist hterm1 hterm2 hterm3 hterm4
  linarith only [hdist, hterm1, hterm2, hterm3, hterm4,
    show 4 * (1 / (4 * (n : ℝ) ^ δ)) = 1 / (n : ℝ) ^ δ by ring]

/-! ### The generator theorem -/

/-- **Pad-dominant conditional entropy-preserving generator.** If `g` is a one-way function with
output length `imgLen |x|`, `imgLen` polynomial-time and bounded by `c_i (k + 1)^{d_i}`, then for
all `δ γ D`, with `E = d_i + D + 5`, `γ_core = 2 γ E`, `d = 2 (E (2δ + 4) + 4)` and the schedule
`σ(k) = roCoreSeedLen imgLen d γ_core k · (k + 1)^D`, the generator `fullGenS σ g imgLen d γ_core γ`
is a `(1 / n^δ, γ)`-conditional entropy-preserving generator with entropy loss `2 d + 4`. -/
theorem OneWay.condEPPRG_fullGenS {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : OneWay g) (himgLen : ∀ x, (g x).length = imgLen x.length)
    (himgLen_poly : ComputableInPolyTime imgLen encUnary encUnary)
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i) (δ γ D : ℕ) :
    let E := d_i + D + 5
    let γ_core := γ * (2 * E)
    let d := 2 * (E * (2 * δ + 4) + 4)
    CondEPPRG (fullGenS (fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D)
      g imgLen d γ_core γ) (fun n => 1 / (n : ℝ) ^ δ) γ (2 * d + 4) := by
  let E := d_i + D + 5
  let γ_core := γ * (2 * E)
  let d := 2 * (E * (2 * δ + 4) + 4)
  let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
  have hL_le_σ : ∀ k, roCoreSeedLen imgLen d γ_core k ≤ σ k := by
    intro k
    exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos k) D)
  have hσ_poly : ComputableInPolyTime σ encUnary encUnary := by
    change ComputableInPolyTime
      (fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D) encUnary encUnary
    have h1 : ComputableInPolyTime (fun k : ℕ => (d, (γ_core, k))) encUnary
        (encProd encUnary (encProd encUnary encUnary)) :=
      (ComputableInPolyTime.const d).prod ((ComputableInPolyTime.const γ_core).prod .id')
    have h3 : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary :=
      .unary_add' .id' (.const 1)
    exact .unary_mul'
      ((computableInPolyTime_roCoreSeedLen himgLen_poly).comp h1)
      ((ComputableInPolyTime.unary_pow D).comp h3)
  have hσ_pow : ∀ᶠ k : ℕ in atTop, σ (k + 1) ≤ k ^ E := by
    filter_upwards [eventually_ge_atTop
        (max 8 (c_i * 2 ^ d_i + 2 * d + γ_core + 4)),
      eventually_ge_atTop (2 ^ D + 2)] with k hk1 hk2
    have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk1
    have hkM : c_i * 2 ^ d_i + 2 * d + γ_core + 4 ≤ k :=
      le_trans (le_max_right _ _) hk1
    have hlog : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
    have himg_k1 : imgLen (k + 1) ≤ k ^ (d_i + 1) := calc
      imgLen (k + 1) ≤ c_i * (k + 2) ^ d_i := himg_le (k + 1)
      _ ≤ c_i * (2 * k) ^ d_i := by gcongr; omega
      _ = c_i * 2 ^ d_i * k ^ d_i := by rw [mul_pow]; ring
      _ ≤ k * k ^ d_i := by gcongr; omega
      _ = k ^ (d_i + 1) := (pow_succ' k d_i).symm
    have hh2 : roH2Rows d γ_core (k + 1) ≤ 2 * k ^ 2 := by
      have hd := Nat.mul_le_mul_left d hlog
      have hγ := Nat.mul_le_mul_left γ_core hlog
      have hlin : roH2Rows d γ_core (k + 1) ≤ (2 * d + γ_core + 3) * (k + 1) := by
        rw [show (2 * d + γ_core + 3) * (k + 1) =
          2 * (d * (k + 1)) + γ_core * (k + 1) + 3 * (k + 1) by ring]
        unfold roH2Rows roMMax
        omega
      calc roH2Rows d γ_core (k + 1) ≤ (2 * d + γ_core + 3) * (k + 1) := hlin
        _ ≤ k * (2 * k) := by gcongr <;> omega
        _ = 2 * k ^ 2 := by ring
    have hpow2 : k ^ (d_i + 2) ≤ k ^ (d_i + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : k ^ 3 ≤ k ^ (d_i + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk8
    have hpow_sq : k ^ 2 ≤ k ^ (d_i + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcore : roCoreSeedLen imgLen d γ_core (k + 1) ≤ k ^ (d_i + 4) := calc
      roCoreSeedLen imgLen d γ_core (k + 1) ≤
          2 * k ^ (d_i + 3) + (2 * k) * k ^ (d_i + 1) + (2 * k ^ 2) * (2 * k) := by
        unfold roCoreSeedLen roRegWidth
        gcongr <;> omega
      _ = 2 * k ^ (d_i + 3) + 2 * k ^ (d_i + 2) + 4 * k ^ 3 := by
        rw [show 2 * k * k ^ (d_i + 1) = 2 * k ^ (d_i + 2) by
          rw [pow_succ']; ring]
        ring
      _ ≤ k * k ^ (d_i + 3) :=
        (by omega : _ ≤ 8 * k ^ (d_i + 3)).trans (Nat.mul_le_mul_right _ hk8)
      _ = k ^ (d_i + 4) := (pow_succ' k (d_i + 3)).symm
    have hstretch : (k + 2) ^ D ≤ k ^ (D + 1) := calc
      (k + 2) ^ D ≤ (2 * k) ^ D := Nat.pow_le_pow_left (by omega) D
      _ = 2 ^ D * k ^ D := by rw [mul_pow]
      _ ≤ k * k ^ D := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ (D + 1) := (pow_succ' k D).symm
    calc σ (k + 1) = roCoreSeedLen imgLen d γ_core (k + 1) * (k + 2) ^ D := rfl
      _ ≤ k ^ (d_i + 4) * k ^ (D + 1) := Nat.mul_le_mul hcore hstretch
      _ = k ^ ((d_i + 4) + (D + 1)) := by rw [← pow_add]
      _ = k ^ E := by congr 1; dsimp [E]; omega
  have hbucket (k : ℕ) := exists_regularity_bucket (finiteFn g imgLen k)
  let r (k : ℕ) : Fin (k + 1) := (hbucket k).choose
  let S (k : ℕ) : Finset (Cslib.BitString k) := regularityBucket (finiteFn g imgLen k) (r k)
  have hS (k : ℕ) : (S k).Nonempty := (hbucket k).choose_spec.1
  have hdense (k : ℕ) : 2 ^ k ≤ (k + 1) * (S k).card := (hbucket k).choose_spec.2.1
  have hparam_tendsto := GeneratorReindex.parameter_tendsto σ
  have hev_k_base : ∀ᶠ k : ℕ in atTop,
      (2 * d + γ_core + γ + 8 ≤ k) ∧
      (2 * (d * Nat.log 2 k) ≤ k) ∧
      ((r k).val + d * Nat.log 2 k ≤ k) ∧
      (σ (k + 1) ≤ k ^ E) := by
    filter_upwards [eventually_ge_atTop (2 * d + γ_core + γ + 8),
      Nat.eventually_add_mul_log_le 0 (2 * d) Nat.one_lt_two,
      eventually_regularity_gap hg himgLen r hdense d, hσ_pow] with k hk1 hk2 hk3 hk4
    exact ⟨hk1, by rw [← Nat.mul_assoc]; omega, hk3, hk4⟩
  refine ⟨computableInPolyTime_fullGenS hσ_poly hg.polyTime himgLen_poly d γ_core γ,
    length_fullGenS σ g imgLen d γ_core γ,
    condSeedSetS σ imgLen d γ_core S r,
    condSeedSetS_nonempty σ imgLen d γ_core S hS r, ?_, ?_⟩
  · intro adversary hadv
    obtain ⟨c_eval, d_eval, evaluate, hevaluate, -, hlaw⟩ :=
      hadv.exists_total_seeded_evaluator
    let deg := E * (δ + 2) + 2
    let D_inv := (2 * d + γ_core + 2) + 3 + (E + 1) + 2 + 2 + E * δ
    have hinv_ppt : Cslib.Probability.IsPPT encBits
        (condInverterS σ g imgLen evaluate d γ_core γ c_eval d_eval deg) :=
      isPPT_condInverterS hσ_poly hg.polyTime himgLen_poly hevaluate d γ_core γ
        c_eval d_eval deg
    have hinv_neg :=
      (hg.inversion_negligible _ hinv_ppt).eventually_le_inv_polynomial
        (p := fun k => (k + 1) ^ D_inv) (by fun_prop) (fun k => by positivity)
    filter_upwards [eventually_ge_atTop (σ 0),
      hparam_tendsto.eventually (hev_k_base.and hinv_neg)] with
      n hn0 ⟨⟨hk_min, hk_2d, hgap, hσ_pow'⟩, hinv_le⟩
    exact fullGenS_condSeedSetS_advantage_le himgLen E δ γ d γ_core c_eval d_eval rfl rfl
      hL_le_σ S hS r (fun _ => rfl) hdense evaluate adversary hlaw rfl hn0 hk_min hk_2d hgap
      hσ_pow' (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hinv_le)
  · filter_upwards [eventually_ge_atTop (σ 0), Nat.eventually_le_log 1 Nat.one_lt_two,
      hparam_tendsto.eventually hev_k_base] with
      n hn0 hlog_n1 ⟨hk_min, hk_2d, hgap, hσ_pow'⟩
    exact fullGenS_condSeedSetS_entropy_ge himgLen E δ γ d γ_core rfl hL_le_σ S hS r
      (fun _ => rfl) hdense rfl hn0 hlog_n1 (by omega) hk_2d hgap hσ_pow'

end Cslib.Crypto
