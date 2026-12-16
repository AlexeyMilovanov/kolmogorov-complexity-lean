/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
-- Needs the bodies of `fiberLo` and `fiberHi` for computation bounds below.
import all KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.KeyAgreementConverse.Replay
import KolmogorovFrontier.InteractiveKC.Promise
public import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.Shared.TimeBoundedLifts
import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.Rows
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# The shadow protocol of a key-agreement protocol

From a fixed-length polynomial-time key-agreement protocol `P` the hardness proof builds, for each
length `n`, a *shadow protocol* whose transcript has length `n`: first both parties publish a hash
seed, a padded hash of their coins at a guessed length, and (Alice) the Goldreich–Levin masks; then
padding; then a run of `P`; both parties output the inner products of the key of `P` with the masks,
padded to length `n`. This file defines the padding and interleaving of the blocks, the parameters
of the shadow protocol and the two shadow parties, as step functions on explicit states.

## Main definitions

* `Cslib.Kolmogorov.wpad`, `Cslib.Kolmogorov.unwpad`, `Cslib.Kolmogorov.interleave`: hash-digest
  padding and transcript interleaving.
* `Cslib.Kolmogorov.ShadowParams`, `Cslib.Kolmogorov.shadowParams`: the parameters of the shadow
  protocol.
* `Cslib.Kolmogorov.sampleRescaleFiber`: a uniform element of a fiber of the rescaled length.
* `Cslib.Kolmogorov.ShadowState`: the state of a shadow party.
* `Cslib.Kolmogorov.shadowAliceInit`, `Cslib.Kolmogorov.shadowAliceStep`,
  `Cslib.Kolmogorov.shadowBobInit`, `Cslib.Kolmogorov.shadowBobStep`: the shadow parties.

## Main results

* `Cslib.Kolmogorov.computableInPolyTime_wpad`, `Cslib.Kolmogorov.computableInPolyTime_interleave`:
  padding and interleaving are polynomial-time computable.
* `Cslib.Kolmogorov.computableInPolyTime_shadowParams`: the shadow parameters of a polynomial-time
  protocol are polynomial-time computable.
* `Cslib.Kolmogorov.shadowParams_length_eq`: for a large enough root exponent, eventually the shadow
  transcript has length exactly `n`.
* `Cslib.Kolmogorov.isPPTOn_sampleRescaleFiber`, `Cslib.Kolmogorov.le_eval_sampleRescaleFiber`: the
  fiber sampler is probabilistic polynomial-time, and on `κ = 2 ^ j` each element of the `j`-th
  fiber has probability at least `1 / (2 ^ (m + 1) κ ^ m)`.
* `Cslib.Kolmogorov.computableInO_shadowAlice_never_stuck`: an activation of the shadow Alice
  never returns the action `stuck`.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Theorem 5.1 and
  Lemma 5.3.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Theorem 1.4.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-! ### Padding and interleaving -/

/-- Appends `true :: 0^(s - |w|)` to `w`, giving length `s + 1` when `|w| ≤ s`. -/
def wpad (s : ℕ) (w : List Bool) : List Bool :=
  w ++ true :: List.replicate (s - w.length) false

/-- Removes the final padding marker and its trailing zeroes from a padded word. -/
def unwpad (u : List Bool) : List Bool :=
  ((u.reverse.dropWhile (!·)).tail).reverse

/-- Interleaves two lists bit by bit, `a₀ b₀ a₁ b₁ …`, up to the shorter length. -/
def interleave : List Bool → List Bool → List Bool
  | a :: as, b :: bs => a :: b :: interleave as bs
  | _, _ => []

/-- A padded digest of length at most `s` has length `s + 1`. -/
theorem length_wpad {s : ℕ} {w : List Bool} (hw : w.length ≤ s) :
    (wpad s w).length = s + 1 := by
  simp [wpad]
  omega

/-- Unpadding inverts the digest padding. -/
private theorem unwpad_wpad_dropWhile_false_replicate_append (m : ℕ) (l : List Bool) :
    (List.replicate m false ++ true :: l).dropWhile (!·) = true :: l := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, List.dropWhile,
        Bool.not_false, ih]

/-- Unpadding a word produced by `wpad` recovers the original word. -/
theorem unwpad_wpad (s : ℕ) (w : List Bool) : unwpad (wpad s w) = w := by
  simp only [unwpad, wpad, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.singleton_append]
  rw [unwpad_wpad_dropWhile_false_replicate_append]
  simp only [List.tail, List.reverse_reverse]

/-- Interleaving two lists of equal length doubles the length. -/
theorem length_interleave {a b : List Bool} (h : a.length = b.length) :
    (interleave a b).length = 2 * a.length := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at h
  | cons _ as ih =>
      cases b with
      | nil => simp at h
      | cons _ bs =>
          simp only [interleave, List.length_cons]
          have h' : as.length = bs.length := by
            simp only [List.length_cons] at h
            omega
          rw [ih h']
          omega

/-- The even-position bits of an interleaving are the first list. -/
theorem evenBits_interleave {a b : List Bool} (h : a.length = b.length) :
    evenBits (interleave a b) = a := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons b bs => simp at h
  | cons a as ih =>
      cases b with
      | nil => simp at h
      | cons b bs =>
          have h' : as.length = bs.length := by simpa using h
          simp [interleave, evenBits, ih h']

/-- The odd-position bits of an interleaving are the second list. -/
theorem oddBits_interleave {a b : List Bool} (h : a.length = b.length) :
    oddBits (interleave a b) = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at h
  | cons _ as ih =>
      cases b with
      | nil => simp at h
      | cons _ bs =>
          have h' : as.length = bs.length := by simpa using h
          simp [interleave, oddBits, ih h']

/-- Digest padding is polynomial-time computable from the unary length and the digest. -/
@[fun_prop]
theorem computableInPolyTime_wpad :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => wpad p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  have hsize : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hword : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.length)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hword
  have hzeros : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (p.1 - p.2.length) false)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp (hsize.prod hlen))
  have hmarker : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : ℕ × List Bool => [true])
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.const [true]
  have hresult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2 ++ ([true] ++ List.replicate (p.1 - p.2.length) false))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hword
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hmarker hzeros)
  refine Turing.MultiTapeTM.ComputableInPolyTime.of_enc_eq hresult ?_
  intro p
  rfl

/-- Interleaving is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_interleave :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × List Bool => interleave p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  have hconv : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1, p.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool)
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool)) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsToList.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)).prod
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsToList.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _))
  have hzip : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.zip p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool
        Turing.MultiTapeTM.encBool)) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.zip Turing.MultiTapeTM.encBool
      Turing.MultiTapeTM.encBool).comp hconv
  have hinner : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (Bool × Bool) => p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool) :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hfirst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (Bool × Bool) => p.2.1)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool))
      Turing.MultiTapeTM.encBool :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBool
      Turing.MultiTapeTM.encBool).comp hinner
  have hsecond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (Bool × Bool) => p.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool))
      Turing.MultiTapeTM.encBool :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBool
      Turing.MultiTapeTM.encBool).comp hinner
  have hnil : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : (List Bool × List Bool) × (Bool × Bool) => ([] : List Bool))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const []
  have hpair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (Bool × Bool) => [p.2.1, p.2.2])
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool))
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.listToBits.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.cons' hfirst
        (Turing.MultiTapeTM.ComputableInPolyTime.cons' hsecond hnil))
  have hwords : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (p.1.zip p.2).map fun q => [q.1, q.2])
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput hzip hpair
  have hflat := Turing.MultiTapeTM.ComputableInPolyTime.bitsFlatten hwords
  refine Turing.MultiTapeTM.ComputableInPolyTime.of_enc_eq hflat ?_
  intro p
  simp only [Turing.MultiTapeTM.encBits_apply]
  rcases p with ⟨a, b⟩
  change interleave a b = ((a.zip b).map fun q => [q.1, q.2]).flatten
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs => simp [interleave, ih]

/-! ### Parameters -/

/-- The parameters of the shadow protocol at one length: the security parameter `κ`, the coin,
message and key lengths of the inner protocol, the number `ℓ` of Goldreich–Levin bits, the
dyadic ranges `RA`, `RB` of the guessed hash lengths, the block lengths, the number of padding
pairs, the parity bit, and the number `N₀` of uniform bits in a shadow transcript. -/
structure ShadowParams where
  κ : ℕ
  sA : ℕ
  sB : ℕ
  msgL : ℕ
  keyL : ℕ
  ℓ : ℕ
  RA : ℕ
  RB : ℕ
  lenA : ℕ
  lenB : ℕ
  M : ℕ
  padBit : ℕ
  padPairs : ℕ
  N₀ : ℕ

/-- The parameters of the shadow protocol of `P` at length `n`, with root exponent `m` and
threshold constant `C_N`: `κ = rescale m n`, `ℓ = (C_N + 3) |n|₂`, `RA = dyadicSize sA`,
`RB = dyadicSize sB`, blocks `lenA = sA² + sA + 1 + ℓ keyL` and `lenB = sB² + sB + 1` padded to
`M = max lenA lenB`, and padding to length `n` when the blocks and messages fit. -/
def shadowParams (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) : ShadowParams :=
  let κ := rescale m n
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let lenA := sA * sA + (sA + 1) + ℓ * keyL
  let lenB := sB * sB + (sB + 1)
  let M := max lenA lenB
  let padBit := (n - msgL) % 2
  { κ := κ, sA := sA, sB := sB, msgL := msgL, keyL := keyL, ℓ := ℓ,
    RA := Cslib.Probability.dyadicSize sA, RB := Cslib.Probability.dyadicSize sB,
    lenA := lenA, lenB := lenB, M := M, padBit := padBit,
    padPairs := (n - msgL - padBit) / 2 - M,
    N₀ := sA + sB + sA * sA + sB * sB + ℓ * keyL }

/-- For a polynomial-time protocol, every field of the shadow parameters is polynomial-time
computable in unary. -/
theorem computableInPolyTime_shadowParams {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly)
    (m C_N : ℕ) (_hm : 1 ≤ m) {f : ShadowParams → ℕ}
    (hf : f ∈ [ShadowParams.κ, ShadowParams.sA, ShadowParams.sB, ShadowParams.msgL,
      ShadowParams.keyL, ShadowParams.ℓ, ShadowParams.RA, ShadowParams.RB, ShadowParams.lenA,
      ShadowParams.lenB, ShadowParams.M, ShadowParams.padBit, ShadowParams.padPairs,
      ShadowParams.N₀]) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun n => f (shadowParams P m C_N n))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun n => rescale m n)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact computableInPolyTime_rescale m _hm
  have hsA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.coinsA (rescale m n)) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary := hP.2.1.comp hκ
  have hsB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.coinsB (rescale m n)) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary := hP.2.2.comp hκ
  have hmsgL : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.msgLen (rescale m n)) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_msgLen hP).comp hκ
  have hkeyL : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.keyLen (rescale m n)) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_keyLen hP).comp hκ
  have hnsize : Turing.MultiTapeTM.ComputableInPolyTime (fun n : ℕ => n.size)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.binary_size).comp
      Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary
  have hℓ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => (C_N + 3) * n.size) Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hRA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => Cslib.Probability.dyadicSize (P.coinsA (rescale m n)))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_dyadicSize.comp hsA
  have hRB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => Cslib.Probability.dyadicSize (P.coinsB (rescale m n)))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_dyadicSize.comp hsB
  have hlenA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.coinsA (rescale m n) * P.coinsA (rescale m n) +
        (P.coinsA (rescale m n) + 1) +
        ((C_N + 3) * n.size) * P.keyLen (rescale m n))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hlenB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.coinsB (rescale m n) * P.coinsB (rescale m n) +
        (P.coinsB (rescale m n) + 1))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hM : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => max
        (P.coinsA (rescale m n) * P.coinsA (rescale m n) +
          (P.coinsA (rescale m n) + 1) +
          ((C_N + 3) * n.size) * P.keyLen (rescale m n))
        (P.coinsB (rescale m n) * P.coinsB (rescale m n) +
          (P.coinsB (rescale m n) + 1)))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  have hpadBit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => (n - P.msgLen (rescale m n)) % 2)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mod.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp
          (Turing.MultiTapeTM.ComputableInPolyTime.id'.prod hmsgL)).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.const 2))
  have hpadHalf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => (n - P.msgLen (rescale m n) - (n - P.msgLen (rescale m n)) % 2) / 2)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 2).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp
            (Turing.MultiTapeTM.ComputableInPolyTime.id'.prod hmsgL)).prod hpadBit))
  have hpadPairs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => (n - P.msgLen (rescale m n) - (n - P.msgLen (rescale m n)) % 2) / 2 -
        max
          (P.coinsA (rescale m n) * P.coinsA (rescale m n) +
            (P.coinsA (rescale m n) + 1) +
            ((C_N + 3) * n.size) * P.keyLen (rescale m n))
          (P.coinsB (rescale m n) * P.coinsB (rescale m n) +
            (P.coinsB (rescale m n) + 1)))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp (hpadHalf.prod hM)
  have hN₀ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun n => P.coinsA (rescale m n) + P.coinsB (rescale m n) +
        P.coinsA (rescale m n) * P.coinsA (rescale m n) +
        P.coinsB (rescale m n) * P.coinsB (rescale m n) +
        ((C_N + 3) * n.size) * P.keyLen (rescale m n))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    fun_prop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst f
    simpa [shadowParams] using hκ
  · subst f
    simpa [shadowParams] using hsA
  · subst f
    simpa [shadowParams] using hsB
  · subst f
    simpa [shadowParams] using hmsgL
  · subst f
    simpa [shadowParams] using hkeyL
  · subst f
    simpa [shadowParams] using hℓ
  · subst f
    simpa [shadowParams] using hRA
  · subst f
    simpa [shadowParams] using hRB
  · subst f
    simpa [shadowParams] using hlenA
  · subst f
    simpa [shadowParams] using hlenB
  · subst f
    simpa [shadowParams] using hM
  · subst f
    simpa [shadowParams] using hpadBit
  · subst f
    simpa [shadowParams] using hpadPairs
  · subst f
    simpa [shadowParams] using hN₀

private lemma pow_two_ge_succ_sq_of_six_le (k : ℕ) (hk : 6 ≤ k) :
    (k + 1) ^ 2 ≤ 2 ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have haux : ∀ t : ℕ, (6 + t + 1) ^ 2 ≤ 2 ^ (6 + t) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
        calc
          (6 + (t + 1) + 1) ^ 2 ≤ 2 * (6 + t + 1) ^ 2 := by
            let x := 6 + t + 1
            have hx3 : 3 ≤ x := by dsimp [x]; omega
            calc
              (6 + (t + 1) + 1) ^ 2 = (x + 1) ^ 2 := by dsimp [x]; congr 2
              _ = x * x + 2 * x + 1 := by ring
              _ ≤ x * x + x * x := by
                have hm : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx3
                nlinarith
              _ = 2 * x ^ 2 := by ring
              _ = 2 * (6 + t + 1) ^ 2 := by rfl
          _ ≤ 2 * 2 ^ (6 + t) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (6 + (t + 1)) := by
            have heq : 6 + (t + 1) = (6 + t) + 1 := by omega
            rw [heq, pow_succ]
            exact Nat.mul_comm _ _
  simpa [Nat.add_assoc] using haux t

private lemma eventually_mul_log_add_one_le_self (A : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, A * (Nat.log 2 n + 1) ≤ n := by
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, max 6 A ≤ Nat.log 2 n :=
    (Nat.tendsto_log_atTop (b := 2) (by decide)).eventually_ge_atTop (max 6 A)
  filter_upwards [hlog] with n hn
  have hn0 : n ≠ 0 := by
    intro hz
    subst n
    simp at hn
  calc
    A * (Nat.log 2 n + 1) ≤ (Nat.log 2 n + 1) ^ 2 := by
      have hA : A ≤ Nat.log 2 n + 1 := by
        exact le_trans (le_trans (le_max_right 6 A) hn) (Nat.le_succ _)
      calc
        A * (Nat.log 2 n + 1) ≤ (Nat.log 2 n + 1) * (Nat.log 2 n + 1) := Nat.mul_le_mul hA le_rfl
        _ = (Nat.log 2 n + 1) ^ 2 := by rw [pow_two]
    _ ≤ 2 ^ Nat.log 2 n := pow_two_ge_succ_sq_of_six_le _ (le_trans (le_max_left 6 A) hn)
    _ ≤ n := Nat.pow_log_le_self 2 hn0

private lemma rescale_power_bounds {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (rescale m n) ^ m ≤ n ∧ n < (2 * rescale m n) ^ m := by
  exact rescale_pow_le hm hn

private lemma rescale_eq_pow_logQuotient {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rescale m n = 2 ^ (Nat.log 2 n / m) := by
  have hmem := (mem_rescaleFiber_iff hm).mpr ⟨hn, rfl⟩
  exact rescale_of_mem_fiber hm hmem.1 hmem.2

private lemma eventually_mul_rescale_pow_le_self {m e c : ℕ}
    (hm : 0 < m) (he : e < m) :
    ∀ᶠ n : ℕ in Filter.atTop, c * (rescale m n) ^ e ≤ n := by
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, m * c ≤ Nat.log 2 n :=
    (Nat.tendsto_log_atTop (b := 2) (by decide)).eventually_ge_atTop (m * c)
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    (Filter.eventually_atTop.2 ⟨1, fun _ hn => hn⟩)
  filter_upwards [hlog, hn] with n hlog hn
  have hm₁ : 1 ≤ m := by omega
  let k := rescale m n
  have hkpos : 0 < k := by
    dsimp [k]
    rw [rescale_eq_pow_logQuotient hm₁ hn]
    exact Nat.pow_pos (by decide)
  have hkc : c ≤ k := by
    dsimp [k]
    rw [rescale_eq_pow_logQuotient hm₁ hn]
    have hdiv : c ≤ Nat.log 2 n / m :=
      (Nat.le_div_iff_mul_le hm).2 (by simpa [Nat.mul_comm] using hlog)
    calc
      c ≤ 2 ^ c := (Nat.lt_pow_self (n := c) (a := 2) (by decide)).le
      _ ≤ 2 ^ (Nat.log 2 n / m) := Nat.pow_le_pow_right (by decide) hdiv
  have hroot := (rescale_power_bounds hm₁ hn).1
  change k ^ m ≤ n at hroot
  calc
    c * k ^ e ≤ k * k ^ e := Nat.mul_le_mul_right _ hkc
    _ = k ^ e * k := by ac_rfl
    _ = k ^ (e + 1) := by rw [pow_succ]
    _ ≤ k ^ m := Nat.pow_le_pow_right hkpos (by omega)
    _ ≤ n := hroot

/-- The binary size of `n` is bounded by `m` times its rescaled length. -/
lemma shadowParams_length_eq_sizeBound {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) : n.size ≤ m * rescale m n := by
  let j := Nat.log 2 n / m
  have hκ : rescale m n = 2 ^ j := rescale_eq_pow_logQuotient hm hn
  have hbase : 2 * 2 ^ j = 2 ^ (j + 1) := by
    rw [pow_succ]
    exact Nat.mul_comm _ _
  have hupperPow : (2 * 2 ^ j) ^ m = 2 ^ (m * (j + 1)) := by
    calc
      (2 * 2 ^ j) ^ m = (2 ^ (j + 1)) ^ m := congrArg (fun x : ℕ => x ^ m) hbase
      _ = 2 ^ ((j + 1) * m) := by rw [← pow_mul]
      _ = 2 ^ (m * (j + 1)) := congrArg (fun x : ℕ => 2 ^ x) (Nat.mul_comm _ _)
  have htop : n < 2 ^ (m * (j + 1)) := by
    have h := (rescale_power_bounds hm hn).2
    rw [hκ] at h
    change n < (2 * 2 ^ j) ^ m at h
    rw [hupperPow] at h
    exact h
  have hlog : Nat.log 2 n < m * (j + 1) := Nat.log_lt_of_lt_pow (by omega) htop
  have hjκ : j < rescale m n := by
    rw [hκ]
    have hlogpow := Nat.log_pow (by decide : 1 < 2) j
    have hlt := Nat.log_lt_self 2 (show 2 ^ j ≠ 0 by positivity)
    simpa [hlogpow] using hlt
  calc
    n.size ≤ Nat.log 2 n + 1 := Nat.size_le_log_two_add_one n
    _ ≤ m * (j + 1) := by omega
    _ ≤ m * rescale m n := Nat.mul_le_mul_left m (by omega)


private lemma eventually_shadow_params_small {P : Cslib.Crypto.MachineProtocol}
    {D C m C_N : ℕ} (hm : 2 * D + 1 ≤ m)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D + C) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      2 * sp.M + sp.msgL + sp.padBit ≤ n ∧ sp.ℓ ≤ n := by
  have hmpos : 1 ≤ m := by omega
  by_cases hD : D = 0
  · subst D
    let q := C + 1
    let base := q * q + (q + 1)
    let b := 2 * base + q + 1
    let a := b + 2 * (C_N + 3) * q
    have hlog := eventually_mul_log_add_one_le_self a
    filter_upwards [hlog] with n hlog
    let sp := shadowParams P m C_N n
    have hfields : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ q := by
      have hraw : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ 1 + C := by
        simpa [sp, shadowParams] using hbnd (rescale m n)
      omega
    have hq : sp.sA ≤ q := by omega
    have hqB : sp.sB ≤ q := by omega
    have hqMsg : sp.msgL ≤ q := by omega
    have hqKey : sp.keyL ≤ q := by omega
    have hbaseA : sp.lenA ≤ base + sp.ℓ * q := by
      change sp.sA * sp.sA + (sp.sA + 1) + sp.ℓ * sp.keyL ≤ base + sp.ℓ * q
      calc
        sp.sA * sp.sA + (sp.sA + 1) + sp.ℓ * sp.keyL
            ≤ q * q + (q + 1) + sp.ℓ * q := by
              apply Nat.add_le_add
              · exact Nat.add_le_add (Nat.mul_le_mul hq hq) (Nat.add_le_add hq le_rfl)
              · exact Nat.mul_le_mul_left sp.ℓ hqKey
        _ = base + sp.ℓ * q := by simp [base]
    have hbaseB : sp.lenB ≤ base := by
      change sp.sB * sp.sB + (sp.sB + 1) ≤ base
      calc
        sp.sB * sp.sB + (sp.sB + 1) ≤ q * q + (q + 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul hqB hqB) (Nat.add_le_add hqB le_rfl)
        _ = base := by simp [base]
    have hM : sp.M ≤ base + sp.ℓ * q := by
      change max sp.lenA sp.lenB ≤ base + sp.ℓ * q
      exact max_le hbaseA (hbaseB.trans (Nat.le_add_right _ _))
    have hpbit : sp.padBit ≤ 1 := by
      change (n - sp.msgL) % 2 ≤ 1
      exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hbound0 : 2 * sp.M + sp.msgL + sp.padBit ≤ b + 2 * sp.ℓ * q := by
      calc
        2 * sp.M + sp.msgL + sp.padBit ≤ 2 * (base + sp.ℓ * q) + q + 1 := by
          apply Nat.add_le_add
          · exact Nat.add_le_add (Nat.mul_le_mul_left 2 hM) hqMsg
          · exact hpbit
        _ = b + 2 * sp.ℓ * q := by dsimp [b, base]; ring
    have hsize : sp.ℓ = (C_N + 3) * n.size := by rfl
    have hsizeBound : n.size ≤ Nat.log 2 n + 1 := Nat.size_le_log_two_add_one n
    have hloglin : b + 2 * sp.ℓ * q ≤ a * (Nat.log 2 n + 1) := by
      rw [hsize]
      have hterm : (2 * (C_N + 3) * q) * n.size ≤
          (2 * (C_N + 3) * q) * (Nat.log 2 n + 1) :=
        Nat.mul_le_mul_left _ hsizeBound
      have hone : b ≤ b * (Nat.log 2 n + 1) := by
        have hpos : 1 ≤ Nat.log 2 n + 1 := by omega
        simpa using Nat.mul_le_mul_left b hpos
      calc
        b + 2 * ((C_N + 3) * n.size) * q
            ≤ b * (Nat.log 2 n + 1) +
              (2 * (C_N + 3) * q) * (Nat.log 2 n + 1) := by
                apply Nat.add_le_add hone
                simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hterm
        _ = a * (Nat.log 2 n + 1) := by dsimp [a, b]; ring
    have hmain : 2 * sp.M + sp.msgL + sp.padBit ≤ n :=
      (hbound0.trans hloglin).trans hlog
    have hell : sp.ℓ ≤ n := by
      have hcoeff : C_N + 3 ≤ a := by
        have hqpos : 1 ≤ q := by dsimp [q]; omega
        have hterm : C_N + 3 ≤ (C_N + 3) * q := by
          have := Nat.mul_le_mul_left (C_N + 3) hqpos
          simpa using this
        calc
          C_N + 3 ≤ (C_N + 3) * q := hterm
          _ ≤ 2 * ((C_N + 3) * q) := by omega
          _ ≤ 2 * (C_N + 3) * q + b := by
            rw [Nat.mul_assoc]
            exact Nat.le_add_right _ _
          _ = a := by dsimp [a]; ring
      have hcoeffpow : (C_N + 3) * (Nat.log 2 n + 1) ≤ a * (Nat.log 2 n + 1) :=
        Nat.mul_le_mul_right _ hcoeff
      calc
        sp.ℓ = (C_N + 3) * n.size := hsize
        _ ≤ (C_N + 3) * (Nat.log 2 n + 1) := Nat.mul_le_mul_left _ hsizeBound
        _ ≤ a * (Nat.log 2 n + 1) := hcoeffpow
        _ ≤ n := hlog
    exact ⟨hmain, hell⟩
  · have hDpos : 1 ≤ D := by omega
    let c := C + 1
    let a := (C_N + 3) * m
    let K := c * c + c + 1 + a * c
    let B := 2 * K + c + 1
    have hscale : ∀ᶠ n : ℕ in Filter.atTop,
        B * (rescale m n) ^ (2 * D) ≤ n :=
      eventually_mul_rescale_pow_le_self (by omega) (by omega)
    have hscaleℓ : ∀ᶠ n : ℕ in Filter.atTop,
        a * (rescale m n) ^ 1 ≤ n :=
      eventually_mul_rescale_pow_le_self (by omega) (by omega)
    have hsize : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ n.size ≤ m * rescale m n := by
      filter_upwards [Filter.eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
      exact ⟨hn, shadowParams_length_eq_sizeBound hmpos hn⟩
    filter_upwards [hscale, hscaleℓ, hsize] with n hs hsℓ ⟨hn, hsz⟩
    let sp := shadowParams P m C_N n
    let k := rescale m n
    have hfields : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ k ^ D + C := by
      simpa [sp, shadowParams, k] using hbnd k
    have hqA : sp.sA ≤ k ^ D + C := by omega
    have hqB : sp.sB ≤ k ^ D + C := by omega
    have hqMsg : sp.msgL ≤ k ^ D + C := by omega
    have hqKey : sp.keyL ≤ k ^ D + C := by omega
    have hkpos : 1 ≤ k := by
      dsimp [k]
      rw [rescale_eq_pow_logQuotient hmpos hn]
      exact Nat.one_le_pow _ _ (by decide)
    have hpowDpos : 1 ≤ k ^ D := Nat.one_le_pow D k (by omega)
    have hC : C ≤ C * k ^ D := by
      have := Nat.mul_le_mul_left C hpowDpos
      simpa using this
    have hq : k ^ D + C ≤ c * k ^ D := by
      calc
        k ^ D + C ≤ k ^ D + C * k ^ D := Nat.add_le_add_left hC _
        _ = c * k ^ D := by dsimp [c]; ring
    have hpD : k ^ D ≤ k ^ (2 * D) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hqbig : k ^ D + C ≤ c * k ^ (2 * D) :=
      hq.trans (Nat.mul_le_mul_left c hpD)
    have hpowid : k ^ D * k ^ D = k ^ (2 * D) := by
      rw [← pow_add]
      congr 1
      omega
    have hqsq : (k ^ D + C) * (k ^ D + C) ≤ c * c * k ^ (2 * D) := by
      calc
        (k ^ D + C) * (k ^ D + C) ≤ (c * k ^ D) * (c * k ^ D) := Nat.mul_le_mul hq hq
        _ = c * c * (k ^ D * k ^ D) := by ring
        _ = c * c * k ^ (2 * D) := by rw [hpowid]
    have hEll : sp.ℓ ≤ a * k := by
      change (C_N + 3) * n.size ≤ a * k
      calc
        (C_N + 3) * n.size ≤ (C_N + 3) * (m * k) := Nat.mul_le_mul_left _ hsz
        _ = a * k := by dsimp [a]; ring
    have hκpow : k * k ^ D = k ^ (D + 1) := by
      rw [pow_succ]
      exact Nat.mul_comm _ _
    have hEllQ : sp.ℓ * (k ^ D + C) ≤ a * c * k ^ (2 * D) := by
      calc
        sp.ℓ * (k ^ D + C) ≤ (a * k) * (c * k ^ D) :=
          Nat.mul_le_mul hEll hq
        _ = a * c * (k * k ^ D) := by ring
        _ = a * c * k ^ (D + 1) := by rw [hκpow]
        _ ≤ a * c * k ^ (2 * D) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hone : 1 ≤ k ^ (2 * D) := Nat.one_le_pow (2 * D) k (by omega)
    have hterms : (k ^ D + C) * (k ^ D + C) + (k ^ D + C + 1) +
        sp.ℓ * (k ^ D + C) ≤ K * k ^ (2 * D) := by
      calc
        _ ≤ c * c * k ^ (2 * D) + (c * k ^ (2 * D) + k ^ (2 * D)) +
            a * c * k ^ (2 * D) := by
              apply Nat.add_le_add
              · exact Nat.add_le_add hqsq (Nat.add_le_add hqbig hone)
              · exact hEllQ
        _ = K * k ^ (2 * D) := by dsimp [K]; ring
    have hlenA : sp.lenA ≤ K * k ^ (2 * D) := by
      change sp.sA * sp.sA + (sp.sA + 1) + sp.ℓ * sp.keyL ≤ K * k ^ (2 * D)
      calc
        _ ≤ (k ^ D + C) * (k ^ D + C) + (k ^ D + C + 1) +
            sp.ℓ * (k ^ D + C) := by
              apply Nat.add_le_add
              · exact Nat.add_le_add (Nat.mul_le_mul hqA hqA)
                  (Nat.add_le_add hqA le_rfl)
              · exact Nat.mul_le_mul_left sp.ℓ hqKey
        _ ≤ K * k ^ (2 * D) := hterms
    have hlenB : sp.lenB ≤ K * k ^ (2 * D) := by
      change sp.sB * sp.sB + (sp.sB + 1) ≤ K * k ^ (2 * D)
      calc
        _ ≤ (k ^ D + C) * (k ^ D + C) + (k ^ D + C + 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul hqB hqB) (Nat.add_le_add hqB le_rfl)
        _ ≤ (k ^ D + C) * (k ^ D + C) + (k ^ D + C + 1) +
            sp.ℓ * (k ^ D + C) := Nat.le_add_right _ _
        _ ≤ K * k ^ (2 * D) := hterms
    have hM : sp.M ≤ K * k ^ (2 * D) := by
      change max sp.lenA sp.lenB ≤ K * k ^ (2 * D)
      exact max_le hlenA hlenB
    have hpad : sp.padBit ≤ 1 := by
      change (n - sp.msgL) % 2 ≤ 1
      exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hsmall : 2 * sp.M + sp.msgL + sp.padBit ≤
        2 * (K * k ^ (2 * D)) + c * k ^ (2 * D) + k ^ (2 * D) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add (Nat.mul_le_mul_left 2 hM) (hqMsg.trans hqbig)
      · exact hpad.trans hone
    have hmain : 2 * sp.M + sp.msgL + sp.padBit ≤ n := by
      calc
        _ ≤ 2 * (K * k ^ (2 * D)) + c * k ^ (2 * D) + k ^ (2 * D) := hsmall
        _ = B * k ^ (2 * D) := by dsimp [B]; ring
        _ ≤ n := by simpa [k] using hs
    have hℓscale : a * k ≤ n := by
      have h := hsℓ
      simpa [k] using h
    have hell : sp.ℓ ≤ n := by
      have hℓ' : sp.ℓ ≤ a * k := hEll
      calc sp.ℓ ≤ a * k := hℓ'
           _ ≤ n := by simpa [pow_one] using hℓscale
    exact ⟨hmain, hell⟩


private lemma shadow_length_arithmetic {n M msg p : ℕ}
    (hp : p = (n - msg) % 2) (hlarge : 2 * M + msg + p ≤ n) :
    2 * M + 2 * ((n - msg - p) / 2 - M) + msg + p = n := by
  let x := n - msg
  have hx : msg ≤ n := by omega
  have hple : p ≤ x := by
    rw [hp]
    dsimp [x]
    exact Nat.mod_le _ _
  have hdiv : p + 2 * (x / 2) = x := by
    simpa [hp, x, Nat.mul_comm] using Nat.mod_add_div x 2
  have hsub : x - p = 2 * (x / 2) := by omega
  have hhalf : (x - p) / 2 = x / 2 := by rw [hsub]; simp
  have hM : M ≤ x / 2 := by omega
  rw [hhalf]
  omega

/-- If the lengths of the inner protocol are bounded by `κ ^ D₃ + C₃` and `m > 2 D₃`, then
eventually the shadow transcript has length exactly `n` and `ℓ ≤ n`. -/
theorem shadowParams_length_eq {P : Cslib.Crypto.MachineProtocol} (_hP : P.IsPoly)
    {D₃ C₃ m C_N : ℕ} (hm : 2 * D₃ + 1 ≤ m)
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + C₃) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n ∧ sp.ℓ ≤ n := by
  have hsmall := eventually_shadow_params_small
    (P := P) (D := D₃) (C := C₃) (m := m) (C_N := C_N) hm hbnd
  filter_upwards [hsmall] with n hn
  let sp := shadowParams P m C_N n
  have hn' : 2 * sp.M + sp.msgL + sp.padBit ≤ n ∧ sp.ℓ ≤ n := by
    simpa [sp] using hn
  have hpad : sp.padBit = (n - sp.msgL) % 2 := by rfl
  have hpadPairs : sp.padPairs = (n - sp.msgL - sp.padBit) / 2 - sp.M := by rfl
  constructor
  · rw [hpadPairs]
    exact shadow_length_arithmetic hpad hn'.1
  · exact hn'.2

/-- A uniform element of the `⌊log₂ κ⌋`-th fiber of `rescale m` (or the next element after the
fiber, with the remaining probability). -/
noncomputable def sampleRescaleFiber (m κ : ℕ) : Cslib.ProbComp ℕ :=
  (fiberLo m (Nat.log 2 κ) + ·) <$>
    Cslib.ProbComp.sampleBoundedIndex (fiberHi m (Nat.log 2 κ) - fiberLo m (Nat.log 2 κ))

/-- The fiber sampler is probabilistic polynomial-time in unary. -/
@[program_certificate]
theorem isPPTOn_sampleRescaleFiber (m : ℕ) (_hm : 1 ≤ m) :
    Cslib.Probability.IsPPTOn Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
      (sampleRescaleFiber m) := by
  have hlog : Turing.MultiTapeTM.ComputableInPolyTime (Nat.log 2)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two
  have hlogSucc : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => Nat.log 2 κ + 1)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hlog.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hexpLo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => m * Nat.log 2 κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const m).prod hlog)
  have hexpHi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => m * (Nat.log 2 κ + 1))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const m).prod hlogSucc)
  have hpowLo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => 2 ^ (m * Nat.log 2 κ))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hexpLo
  have hpowHi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => 2 ^ (m * (Nat.log 2 κ + 1)))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow.comp hexpHi
  have hsucc : Turing.MultiTapeTM.ComputableInPolyTime (fun κ : ℕ => κ + 1)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.id'.prod
        (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hbound : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => 2 ^ m * (κ + 1) ^ m)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    have hpow := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow m).comp hsucc
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const (2 ^ m)).prod hpow)
  have hpowFactor (j : ℕ) : 2 ^ (m * (j + 1)) = 2 ^ m * (2 ^ j) ^ m := by
    calc
      2 ^ (m * (j + 1)) = 2 ^ (m * j) * 2 ^ m := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_one]
      _ = (2 ^ j) ^ m * 2 ^ m := by
        rw [Nat.mul_comm m j, Nat.pow_mul]
      _ = 2 ^ m * (2 ^ j) ^ m := Nat.mul_comm _ _
  have hhiBound (κ : ℕ) :
      2 ^ (m * (Nat.log 2 κ + 1)) ≤ 2 ^ m * (κ + 1) ^ m := by
    by_cases hκ : κ = 0
    · subst κ
      simp
    · have hlogBound : 2 ^ Nat.log 2 κ ≤ κ := Nat.pow_log_le_self 2 hκ
      have hbase : 2 ^ Nat.log 2 κ ≤ κ + 1 := by omega
      calc
        2 ^ (m * (Nat.log 2 κ + 1)) = 2 ^ m * (2 ^ Nat.log 2 κ) ^ m :=
          hpowFactor (Nat.log 2 κ)
        _ ≤ 2 ^ m * (κ + 1) ^ m :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase m)
  have hfiberHi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => fiberHi m (Nat.log 2 κ))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    simpa only [fiberHi] using
      (Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
        hpowHi hbound hhiBound)
  have hfiberLo : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => fiberLo m (Nat.log 2 κ))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    apply (Turing.MultiTapeTM.ComputableInPolyTime.binary_to_unary_bounded
      hpowLo hbound ?_)
    · intro κ
      apply le_trans ?_ (hhiBound κ)
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.mul_le_mul_left m (Nat.le_succ _)
  have hwidth : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ : ℕ => fiberHi m (Nat.log 2 κ) - fiberLo m (Nat.log 2 κ))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_sub.comp
      (hfiberHi.prod hfiberLo)
  have hsample : Cslib.Probability.IsPPTOn Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary (fun κ => Cslib.ProbComp.sampleBoundedIndex
        (fiberHi m (Nat.log 2 κ) - fiberLo m (Nat.log 2 κ))) :=
    Cslib.Probability.isPPTOn_sampleBoundedIndex hwidth
  have hfiberLoPair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ => fiberLo m (Nat.log 2 p.1))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary :=
    hfiberLo.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hadd : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ => fiberLo m (Nat.log 2 p.1) + p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hfiberLoPair.prod (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _))
  change Cslib.Probability.IsPPTOn Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
    (fun κ => (fiberLo m (Nat.log 2 κ) + ·) <$>
      Cslib.ProbComp.sampleBoundedIndex
        (fiberHi m (Nat.log 2 κ) - fiberLo m (Nat.log 2 κ)))
  exact hsample.map_with hadd

/-- On `κ = 2 ^ j`, each element of the `j`-th fiber has probability at least
`1 / (2 ^ (m + 1) κ ^ m)`. -/
theorem le_eval_sampleRescaleFiber {m j n : ℕ} (hm : 1 ≤ m)
    (hlo : fiberLo m j ≤ n) (hhi : n < fiberHi m j) :
    (1 : ℝ) / ((2 : ℝ) ^ (m + 1) * ((2 ^ j : ℕ) : ℝ) ^ m) ≤
      (Cslib.ProbComp.eval (sampleRescaleFiber m (2 ^ j)) n).toReal := by
  let lo := fiberLo m j
  let hi := fiberHi m j
  let b := hi - lo
  have hlog : Nat.log 2 (2 ^ j) = j := by
    rw [Nat.log_pow Nat.one_lt_two]
  have hoff : n - lo < b := by
    dsimp [b, hi, lo]
    omega
  have heval : Cslib.ProbComp.eval (sampleRescaleFiber m (2 ^ j)) n =
      Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex b) (n - lo) := by
    rw [sampleRescaleFiber, hlog, Cslib.ProbComp.eval_map]
    change ((Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex b)).map (lo + ·)) n = _
    have hinj : Function.Injective (lo + · : ℕ → ℕ) := by
      intro x y h
      exact Nat.add_left_cancel h
    have hn : n = lo + (n - lo) := by omega
    calc
      _ = ((Cslib.ProbComp.eval (Cslib.ProbComp.sampleBoundedIndex b)).map (lo + ·))
          (lo + (n - lo)) := congrArg _ hn
      _ = _ := Cslib.Probability.PMF.map_apply_of_injective _ hinj (n - lo)
  have hmass : (Cslib.ProbComp.eval (sampleRescaleFiber m (2 ^ j)) n).toReal =
      (1 : ℝ) / (Cslib.Probability.dyadicSize b : ℝ) := by
    rw [heval, Cslib.ProbComp.eval_sampleBoundedIndex_lt b (n - lo) hoff]
    simp
  have hmpos : 0 < m := by omega
  have hexp : m * j < m * (j + 1) := by
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self j) hmpos
  have hlohi : lo < hi := by
    dsimp [lo, hi, fiberLo, fiberHi]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
  have hlopos : 0 < lo := by
    dsimp [lo, fiberLo]
    positivity
  have hbhi : b < hi := by
    dsimp [b]
    omega
  have hdyadic : Cslib.Probability.dyadicSize b ≤ 2 * hi := by
    calc
      Cslib.Probability.dyadicSize b ≤ 2 * (b + 1) := Cslib.Probability.dyadicSize_le b
      _ ≤ 2 * hi := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hbhi)
  have hfactor : hi = 2 ^ m * (2 ^ j) ^ m := by
    dsimp [hi, fiberHi]
    calc
      2 ^ (m * (j + 1)) = 2 ^ (m * j + m) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ (m * j) * 2 ^ m := by rw [Nat.pow_add]
      _ = (2 ^ j) ^ m * 2 ^ m := by rw [Nat.mul_comm m j, ← Nat.pow_mul]
      _ = 2 ^ m * (2 ^ j) ^ m := Nat.mul_comm _ _
  have hdenom : (2 * hi : ℕ) = 2 ^ (m + 1) * (2 ^ j) ^ m := by
    rw [hfactor, Nat.pow_succ]
    ring
  have hsize : (Cslib.Probability.dyadicSize b : ℝ) ≤
      (2 : ℝ) ^ (m + 1) * ((2 ^ j : ℕ) : ℝ) ^ m := by
    calc
      (Cslib.Probability.dyadicSize b : ℝ) ≤ (2 * hi : ℕ) := by exact_mod_cast hdyadic
      _ = (2 : ℝ) ^ (m + 1) * ((2 ^ j : ℕ) : ℝ) ^ m := by exact_mod_cast hdenom
  have hdyadicpos : (0 : ℝ) < (Cslib.Probability.dyadicSize b : ℝ) := by
    exact_mod_cast Cslib.Probability.dyadicSize_pos b
  rw [hmass]
  exact one_div_le_one_div_of_le hdyadicpos hsize

/-! ### The shadow parties -/

/-- The state of a shadow party: the length `n`, the security parameter `κ`, its own phase-0
block, the recorded masks (Bob), the phase and its counter, the state of the inner party of the
key-agreement protocol, and its stored key. -/
structure ShadowState where
  nBin : ℕ
  κ : ℕ
  ownBlock : List Bool
  masksBuf : List Bool
  phase : ℕ
  ctr : ℕ
  innerPs : PartyState
  innerOut : Option (List Bool)

/-- The encoding of a shadow state: `n` and the counter in binary, `κ` and the phase in unary,
the blocks as words, the inner party state, and the optional stored key. -/
enc_structure encShadowState : ShadowState where
  nBin : Cslib.Encoding.encNat, κ : encUnary, ownBlock : encBits, masksBuf : encBits,
  phase : encUnary, ctr : Cslib.Encoding.encNat, innerPs : ePartyState,
  innerOut : (encSilentOption encBits)

/-- The initial state of the shadow Alice on input
`sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ a ++ masksFlat`: it stores `n`,
`κ = rescale m n`, and the block `h ++ wpad sA (wordHash α h a) ++ masksFlat` (with
`|h| = sA²`, `|a| = sA`, and `α` capped at `sA`). -/
def shadowAliceInit (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (wA : List Bool) : ShadowState :=
  let dm := decodeSelfDelimiting wA
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let m := dm.1.foldr Nat.bit 0
  let n := dn.1.foldr Nat.bit 0
  let α := dα.1.foldr Nat.bit 0
  let rest := dα.2
  let κ := rescale m n
  let sA := P.coinsA κ
  let h := rest.take (sA ^ 2)
  let a := (rest.drop (sA ^ 2)).take sA
  let masksFlat := rest.drop (sA ^ 2 + sA)
  { nBin := n, κ := κ,
    ownBlock := h ++ wpad sA (Cslib.BitString.LinearHash.wordHash (min α sA) h a) ++ masksFlat,
    masksBuf := [], phase := 0, ctr := 0,
    innerPs := (P.alice.toPartyStep ((sdNat κ ++ a).map Turing.MultiTapeTM.Universal.eBit)
      (κ ^ D_P + C_P)).init,
    innerOut := none }

/-- One activation of the shadow Alice on her input `w`. Phase `0`: send the next bit of her
block (`M` bits). Phase `1`: send `0` (`padPairs` bits). Phase `2`: run her inner party of `P`
(at budget `κ ^ D_P + C_P`, on `sdNat κ ++ a`), forwarding the received bits of `P`; when the
`msgL` bits of `P` are complete, the party whose activation ends the run of `P` computes its key
and, if `padBit = 1`, first sends one more `0`; the other party runs its inner party on empty
events until it halts. Both halt with `glBits key masks ++ 0^(n - ℓ + d)`. -/
def shadowAliceStep (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) : ShadowState × PartyAct :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dα := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let d := dd.1.foldr Nat.bit 0
  let rest := dα.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let a := (rest.drop (sA ^ 2)).take sA
  let masksFlat := rest.drop (sA ^ 2 + sA)
  let T := κ ^ D_P + C_P
  let PA := P.alice.toPartyStep ((sdNat κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
  let finish : List Bool → PartyAct := fun k =>
    .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL masksFlat) ++
      List.replicate (n - ℓ + d) false)
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  if s₂.phase = 0 then
    ({ s₂ with ctr := s₂.ctr + 1 }, .send (s₂.ownBlock.getD s₂.ctr false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, .send false)
  else if s₂.phase = 2 then
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 1) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let evIn := if counted then ev else none
    if ctr < msgL ∧ ctr % 2 = 0 then
      let r := PA.step s₂.innerPs evIn
      match r.2 with
      | .send b => ({ s₂ with ctr := ctr + 1, innerPs := r.1 }, .send b)
      | .halt k => ({ s₂ with ctr := ctr, innerPs := r.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := r.1 }, .halt [])
    else if ctr = msgL ∧ msgL % 2 = 0 then
      let k := (PA.replay s₂.innerPs (evIn :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []
      if padBit = 1 then ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, .send false)
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (PA.replay s₂.innerPs (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? |>.getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- The initial state of the shadow Bob on input
`sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ b`: it stores `n`,
`κ = rescale m n`, and the block `g ++ wpad sB (wordHash β g b)` (with `|g| = sB²`, `|b| = sB`,
and `β` capped at `sB`). -/
def shadowBobInit (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (wB : List Bool) : ShadowState :=
  let dm := decodeSelfDelimiting wB
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let m := dm.1.foldr Nat.bit 0
  let n := dn.1.foldr Nat.bit 0
  let β := dβ.1.foldr Nat.bit 0
  let rest := dβ.2
  let κ := rescale m n
  let sB := P.coinsB κ
  let g := rest.take (sB ^ 2)
  let b := (rest.drop (sB ^ 2)).take sB
  { nBin := n, κ := κ,
    ownBlock := g ++ wpad sB (Cslib.BitString.LinearHash.wordHash (min β sB) g b),
    masksBuf := [], phase := 0, ctr := 0,
    innerPs := (P.bob.toPartyStep ((sdNat κ ++ b).map Turing.MultiTapeTM.Universal.eBit)
      (κ ^ D_P + C_P)).init,
    innerOut := none }

/-- One activation of the shadow Bob on his input `w`: as `shadowAliceStep`, with the roles of
the parties exchanged; in phase `0` he also records the bits of Alice's block at the positions of
the masks, `[sA² + sA + 1, sA² + sA + 1 + ℓ keyL)`, and uses them as his masks. -/
def shadowBobStep (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ)
    (inp : List Bool × (ShadowState × Option Bool)) : ShadowState × PartyAct :=
  let w := inp.1
  let s := inp.2.1
  let ev := inp.2.2
  let dm := decodeSelfDelimiting w
  let dc := decodeSelfDelimiting dm.2
  let dd := decodeSelfDelimiting dc.2
  let dn := decodeSelfDelimiting dd.2
  let dβ := decodeSelfDelimiting dn.2
  let C_N := dc.1.foldr Nat.bit 0
  let d := dd.1.foldr Nat.bit 0
  let rest := dβ.2
  let n := s.nBin
  let κ := s.κ
  let sA := P.coinsA κ
  let sB := P.coinsB κ
  let msgL := P.msgLen κ
  let keyL := P.keyLen κ
  let ℓ := (C_N + 3) * n.size
  let M := max (sA * sA + (sA + 1) + ℓ * keyL) (sB * sB + (sB + 1))
  let padBit := (n - msgL) % 2
  let padPairs := (n - msgL - padBit) / 2 - M
  let b := (rest.drop (sB ^ 2)).take sB
  let T := κ ^ D_P + C_P
  let PB := P.bob.toPartyStep ((sdNat κ ++ b).map Turing.MultiTapeTM.Universal.eBit) T
  let finish : List Bool → PartyAct := fun k =>
    .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows ℓ keyL s.masksBuf) ++
      List.replicate (n - ℓ + d) false)
  let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then { s₁ with phase := 2, ctr := 0 } else s₁
  if s₂.phase = 0 then
    let j := s₂.ctr
    let lo := sA * sA + (sA + 1)
    let buf := if lo ≤ j ∧ j < lo + ℓ * keyL then s₂.masksBuf ++ [ev.getD false]
      else s₂.masksBuf
    ({ s₂ with ctr := j + 1, masksBuf := buf }, .send (s₂.ownBlock.getD j false))
  else if s₂.phase = 1 then
    ({ s₂ with ctr := s₂.ctr + 1 }, .send false)
  else if s₂.phase = 2 then
    let counted := decide (s₂.ctr < msgL ∧ s₂.ctr % 2 = 0) && ev.isSome
    let ctr := if counted then s₂.ctr + 1 else s₂.ctr
    let evIn := if counted then ev else none
    if ctr < msgL ∧ ctr % 2 = 1 then
      let r := PB.step s₂.innerPs evIn
      match r.2 with
      | .send b' => ({ s₂ with ctr := ctr + 1, innerPs := r.1 }, .send b')
      | .halt k => ({ s₂ with ctr := ctr, innerPs := r.1 }, finish k)
      | .stuck => ({ s₂ with ctr := ctr, innerPs := r.1 }, .halt [])
    else if ctr = msgL ∧ msgL % 2 = 1 then
      let k := (PB.replay s₂.innerPs (evIn :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []
      if padBit = 1 then ({ s₂ with phase := 3, ctr := ctr, innerOut := some k }, .send false)
      else ({ s₂ with ctr := ctr }, finish k)
    else
      let k := (PB.replay s₂.innerPs (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? |>.getD []
      ({ s₂ with ctr := ctr }, finish k)
  else
    (s₂, finish (s₂.innerOut.getD []))

/-- Every activation of the shadow Alice returns a `send` or `halt` action; an inner `stuck`
action is converted to `halt []`. -/
theorem computableInO_shadowAlice_never_stuck
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ w s ev, (shadowAliceStep P D_P C_P (w, (s, ev))).2 ≠ .stuck := by
  have snd_ite {α β : Type} {p : Prop} [Decidable p] (x y : α × β) :
      (if p then x else y).2 = if p then x.2 else y.2 := by
    by_cases hp : p <;> simp [hp]
  have snd_match {α β : Type} (a : PartyAct) (fSend : Bool → α × β)
      (fHalt : List Bool → α × β) (fStuck : α × β) :
      (match a with
      | PartyAct.send b => fSend b
      | PartyAct.halt k => fHalt k
      | PartyAct.stuck => fStuck).2 =
        (match a with
        | PartyAct.send b => (fSend b).2
        | PartyAct.halt k => (fHalt k).2
        | PartyAct.stuck => fStuck.2) := by
    cases a <;> rfl
  have ne_stuck_ite {p : Prop} [Decidable p] {a b : PartyAct} :
      (if p then a else b) ≠ .stuck ↔ (p → a ≠ .stuck) ∧ (¬p → b ≠ .stuck) := by
    by_cases hp : p <;> simp [hp]
  have inner_ne_stuck (a : PartyAct) (finish : List Bool → PartyAct)
      (hf : ∀ k, finish k ≠ PartyAct.stuck) :
      (match a with
      | PartyAct.send b => PartyAct.send b
      | PartyAct.halt k => finish k
      | PartyAct.stuck => PartyAct.halt []) ≠ PartyAct.stuck := by
    cases a with
    | send => simp
    | halt k => exact hf k
    | stuck => simp
  intro w s ev
  simp (config := { maxSteps := 100000 })
    [shadowAliceStep, snd_ite, snd_match, ne_stuck_ite, inner_ne_stuck]

end Cslib.Kolmogorov
