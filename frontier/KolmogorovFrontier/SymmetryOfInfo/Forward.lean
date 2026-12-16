/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.MINKT
public import CslibFrontier.Computability.Complexity.Classes.P.Complement
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Classes.TFNP.SearchToDecision
public import CslibFrontier.Probability.BitString.AffineHash.Word
public import KolmogorovFrontier.Shared.TimeBoundedLifts
-- Needs the body of `Cslib.Kolmogorov.UniformPolySoI` for its existential introduction.
import all KolmogorovFrontier.Shared.TimeBoundedLifts
public import KolmogorovFrontier.Shared.IoPromise
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Probability.PairwiseIndependentHash.Covering
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Time-bounded symmetry of information under `SAT ∈ P`

If `SAT` is decidable in polynomial time, then time-bounded Kolmogorov complexity satisfies the
hard direction of symmetry of information with polynomial time overhead and logarithmic error:
`K^{q(t)}(x) + K^{q(t)}(y | x) ≤ K^t(⟨x, y⟩) + c ⌊log₂ t⌋ + c` whenever `|x| + |y| ≤ t`.

The proof is a deterministic version of Sipser's coding argument.

* Under `SAT ∈ P`, polynomially bounded quantifiers over a polynomial-time matrix stay in `P`.
* Word-level affine hashes indexed by a list of packed seeds; for a small slice of a family in
  `P`, a seed list isolating every member exists and can be found in polynomial time, and so can
  the member with a given hash value. This gives *language compression*: every member of a slice
  with at most `2^s` elements has a description of `s + O(log s)` bits from which one fixed
  polynomial-time decoder recovers it.
* A deterministic covering test, decidable in polynomial time under `SAT ∈ P`, separates the
  words `u` whose slice `{v | K^t(⟨u, v⟩) ≤ k}` is large from those whose slice is small, up to a
  factor `2 (m + 1)`.
* Describing `y` given `x` by compression inside the slice of `x`, and `x` by compression inside
  the set of words with a heavy slice, gives the two halves of the inequality.

## Main definitions

* `Cslib.Kolmogorov.SoI.Params`: the parameter record of the counting argument.
* `Cslib.Kolmogorov.SoI.pairKSet`, `Cslib.Kolmogorov.SoI.pairSet`, `Cslib.Kolmogorov.SoI.slice`:
  pairs of bounded time-bounded complexity.
* `Cslib.Kolmogorov.SoI.hashAt`: the indexed word-level affine hash.
* `Cslib.Kolmogorov.SoI.IsolatesAll`: isolating seed lists.
* `Cslib.Kolmogorov.SoI.parseCapped`: reading a capped self-delimiting number.
* `Cslib.Kolmogorov.SoI.heavyTest`, `Cslib.Kolmogorov.SoI.heavySet`: the covering test.

## Main results

* `Cslib.Complexity.mem_P_exists_of_SAT_mem_P`, `Cslib.Complexity.mem_P_forall_of_SAT_mem_P`:
  bounded quantifiers stay in `P` under `SAT ∈ P`.
* `Cslib.Kolmogorov.exists_compression_of_SAT_mem_P`: language compression under `SAT ∈ P`.
* `Cslib.Kolmogorov.uniformPolySoI_of_SAT_mem_P`, `Cslib.Kolmogorov.polySoI_of_SAT_mem_P`:
  `SAT ∈ P` implies polynomial-time symmetry of information.

## References

* L. Longpré, O. Watanabe, *On symmetry of information and polynomial time invertibility*,
  Inf. Comput. 121(1):14–22, 1995.
* T. Lee, A. Romashchenko, *Resource bounded symmetry of information revisited*,
  Theoret. Comput. Sci., 2005.
* S. Hirahara, *Symmetry of information from meta-complexity*, CCC 2022.
-/

@[expose] public section

namespace Cslib.Complexity

/-- Under `SAT ∈ P`, a polynomially bounded existential quantifier over a matrix in `P` gives a
set in `P`: `{a | ∃ b, |encW b| ≤ ℓ a ∧ (a, b) ∈ B}` is in `P` when `B` is in `P`, the witness
encoding has a decoder and the bound `ℓ` is polynomial-time computable in unary. -/
theorem mem_P_exists_of_SAT_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF)
    {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}
    (D : Turing.MultiTapeTM.Decoder encW) {B : Set (α × β)}
    (hB : B ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encProd enc encW)) {ℓ : α → ℕ}
    (hℓ : Turing.MultiTapeTM.ComputableInPolyTime ℓ enc Turing.MultiTapeTM.encUnary) :
    {a | ∃ b, (encW b).length ≤ ℓ a ∧ (a, b) ∈ B} ∈ Cslib.Complexity.P enc := by
  classical
  obtain ⟨fB, hfB, hB⟩ := Cslib.Complexity.mem_P.mp hB
  let check : α × β → Bool := fun x =>
    decide ((encW x.2).length ≤ ℓ x.1) && fB x
  let R : α → β → Prop := fun a b => (encW b).length ≤ ℓ a ∧ (a, b) ∈ B
  have hlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : α × β => (encW x.2).length)
      (Turing.MultiTapeTM.encProd enc encW) Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length encW).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd enc encW)
  have hbound : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : α × β => decide ((encW x.2).length ≤ ℓ x.1))
      (Turing.MultiTapeTM.encProd enc encW) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_le.comp
      (hlen.prod (hℓ.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst enc encW)))
  have hcheck : Turing.MultiTapeTM.ComputableInPolyTime check
      (Turing.MultiTapeTM.encProd enc encW) Turing.MultiTapeTM.encBool := by
    dsimp [check]
    exact Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hbound.prod hfB)
  have hR : ∀ a b, check (a, b) = true ↔ R a b := by
    intro a b
    simp [check, R, hB]
  obtain ⟨p, hp⟩ := hℓ.exists_polynomial_eval_length_le Polynomial.X
  have hp' : ∀ a, ℓ a ≤ p.eval (enc a).length := by
    intro a
    simpa only [Polynomial.eval_X,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using hp a
  have hpw : ∀ a b, R a b →
      ∃ b', R a b' ∧ (encW b').length ≤ p.eval (enc a).length := by
    intro a b hb
    exact ⟨b, hb, hb.1.trans (hp' a)⟩
  have hNP : {a | ∃ b, R a b} ∈ Cslib.Complexity.NP enc :=
    Cslib.Complexity.mem_NP_of_witness D hcheck hR hpw
  have hPNP : Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
    (Cslib.Complexity.SAT_mem_P_iff.mp h) enc
  rw [hPNP]
  exact hNP

/-- Under `SAT ∈ P`, a polynomially bounded universal quantifier over a matrix in `P` gives a set
in `P`: `{a | ∀ b, |encW b| ≤ ℓ a → (a, b) ∈ B}` is in `P` when `B` is in `P`, the witness
encoding has a decoder and the bound `ℓ` is polynomial-time computable in unary. -/
theorem mem_P_forall_of_SAT_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF)
    {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}
    (D : Turing.MultiTapeTM.Decoder encW) {B : Set (α × β)}
    (hB : B ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encProd enc encW)) {ℓ : α → ℕ}
    (hℓ : Turing.MultiTapeTM.ComputableInPolyTime ℓ enc Turing.MultiTapeTM.encUnary) :
    {a | ∀ b, (encW b).length ≤ ℓ a → (a, b) ∈ B} ∈ Cslib.Complexity.P enc := by
  have hBad :
      {a | ∃ b, (encW b).length ≤ ℓ a ∧ (a, b) ∈ Bᶜ} ∈ Cslib.Complexity.P enc := by
    exact Cslib.Complexity.mem_P_exists_of_SAT_mem_P h D
      (Cslib.Complexity.compl_mem_P hB) hℓ
  have hCompl := Cslib.Complexity.compl_mem_P hBad
  have hEq :
      {a | ∀ b, (encW b).length ≤ ℓ a → (a, b) ∈ B} =
        ({a | ∃ b, (encW b).length ≤ ℓ a ∧ (a, b) ∈ Bᶜ} : Set α)ᶜ := by
    ext a
    simp [Set.mem_compl_iff, not_exists, not_and, not_not]
  rw [hEq]
  exact hCompl

end Cslib.Complexity

namespace Cslib.Kolmogorov.SoI

/-- The parameters of the counting argument: the two string lengths `nx`, `ny`, the clock `t`,
the complexity bound `k` and the level `m`. -/
structure Params where
  /-- The length of the first string. -/
  nx : ℕ
  /-- The length of the second string. -/
  ny : ℕ
  /-- The clock. -/
  t : ℕ
  /-- The complexity bound. -/
  k : ℕ
  /-- The level of the covering test. -/
  m : ℕ

/-- The parameter record as a tuple `(nx, ny, t, k, m)`. -/
def Params.toTuple (P : Params) : ℕ × ℕ × ℕ × ℕ × ℕ := (P.nx, P.ny, P.t, P.k, P.m)

/-- The encoding of a parameter record: the five numbers in unary, paired. -/
def Params.enc : Params ↪ List Bool :=
  (⟨Params.toTuple, fun P Q h => by
      cases P; cases Q; simp only [Params.toTuple, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h; subst h1 h2 h3 h4 h5; rfl⟩ :
      Params ↪ ℕ × ℕ × ℕ × ℕ × ℕ).trans
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))))

/-- The projection `nx` is polynomial-time computable, with unary output. -/
theorem Params.computableInPolyTime_nx :
    Turing.MultiTapeTM.ComputableInPolyTime Params.nx Params.enc Turing.MultiTapeTM.encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
    (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := Params.toTuple) fun _ => rfl)

/-- The projection `ny` is polynomial-time computable, with unary output. -/
theorem Params.computableInPolyTime_ny :
    Turing.MultiTapeTM.ComputableInPolyTime Params.ny Params.enc Turing.MultiTapeTM.encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
    ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := Params.toTuple) fun _ => rfl))

/-- The projection `t` is polynomial-time computable, with unary output. -/
theorem Params.computableInPolyTime_t :
    Turing.MultiTapeTM.ComputableInPolyTime Params.t Params.enc Turing.MultiTapeTM.encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
    ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := Params.toTuple) fun _ => rfl)))

/-- The projection `k` is polynomial-time computable, with unary output. -/
theorem Params.computableInPolyTime_k :
    Turing.MultiTapeTM.ComputableInPolyTime Params.k Params.enc Turing.MultiTapeTM.encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
    ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := Params.toTuple) fun _ => rfl))))

/-- The projection `m` is polynomial-time computable, with unary output. -/
theorem Params.computableInPolyTime_m :
    Turing.MultiTapeTM.ComputableInPolyTime Params.m Params.enc Turing.MultiTapeTM.encUnary :=
  (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
    ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.of_eq (f := Params.toTuple) fun _ => rfl))))

/-- Building a parameter record from a tuple of five unary numbers is polynomial-time. -/
theorem Params.computableInPolyTime_mk :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => Params.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))))
      Params.enc :=
  Turing.MultiTapeTM.ComputableInPolyTime.of_eq fun _ => rfl

/-- The encoding of a parameter record is at least as long as the sum of its fields. -/
theorem Params.le_length_enc (P : Params) :
    P.nx + P.ny + P.t + P.k + P.m ≤ (Params.enc P).length := by
  cases P with
  | mk nx ny t k m =>
    change nx + ny + t + k + m ≤
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)))
        (nx, (ny, (t, (k, m))))).length
    simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encUnary_apply,
      List.length_replicate]
    omega

/-- The set of `((t, k), (u, v))` with `K^t(⟨u, v⟩) ≤ k`. -/
def pairKSet : Set ((ℕ × ℕ) × (List Bool × List Bool)) :=
  {q | Cslib.Kolmogorov.timeBoundedAt q.1.1
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits q.2) ≤
    (q.1.2 : ℕ∞)}

/-- The encoding of instances `((t, k), (u, v))` of `pairKSet`: `t, k` in unary, `u, v` as
words. -/
abbrev encPairK : (ℕ × ℕ) × (List Bool × List Bool) ↪ List Bool :=
  Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)

/-- Under `SAT ∈ P`, the pair-complexity predicate `K^t(⟨u, v⟩) ≤ k` is decidable in polynomial
time (with `t, k` in unary). -/
theorem pairKSet_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    pairKSet ∈ Cslib.Complexity.P encPairK := by
  let g : (ℕ × ℕ) × (List Bool × List Bool) → Cslib.Kolmogorov.MINKT.Instance :=
    fun q => ⟨Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits q.2, q.1.1, q.1.2⟩
  have hpair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits q.2)
      encPairK Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).of_enc_eq fun q => rfl
  have hparams : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => (q.1.1, q.1.2))
      encPairK (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary) :=
    ((Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)).prod
    ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))
  have hg : Turing.MultiTapeTM.ComputableInPolyTime g encPairK
      Cslib.Kolmogorov.MINKT.enc := by
    dsimp [g]
    exact Cslib.Kolmogorov.MINKT.Instance.computableInPolyTime_mk.comp
      (hpair.prod hparams)
  have hPNP := (Cslib.Complexity.SAT_mem_P_iff.mp h) Cslib.Kolmogorov.MINKT.enc
  have hMINKT : Cslib.Kolmogorov.MINKT ∈
      Cslib.Complexity.P Cslib.Kolmogorov.MINKT.enc := by
    rw [hPNP]
    exact Cslib.Kolmogorov.MINKT.mem_NP
  exact Cslib.Complexity.PolyTimeReducible.mem_P
    ⟨g, hg, fun q => by
      change Cslib.Kolmogorov.timeBoundedAt q.1.1
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits q.2) ≤ (q.1.2 : ℕ∞) ↔
        Cslib.Kolmogorov.timeBoundedAt q.1.1
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            Turing.MultiTapeTM.encBits q.2) ≤ q.1.2
      rfl⟩ hMINKT

/-- The word `H` read as a list of packed affine seeds for hashes `{0,1}^len → {0,1}^k`, each of
`k * len + k` bits; `hashAt k len H i v` applies the `i`-th seed to the word `v`. -/
def hashAt (k len : ℕ) (H : List Bool) (i : ℕ) (v : List Bool) : List Bool :=
  Cslib.BitString.LinearHash.wordAffineHash k (Cslib.BitString.listRow (k * len + k) i H) v

/-- The indexed hash has exactly `k` output bits. -/
@[simp] theorem length_hashAt (k len : ℕ) (H : List Bool) (i : ℕ) (v : List Bool) :
    (hashAt k len H i v).length = k :=
  Cslib.BitString.LinearHash.length_wordAffineHash _ _ _

/-- On an `len`-bit string the indexed hash is the affine hash with the unpacked `i`-th seed. -/
theorem hashAt_ofFn (k len : ℕ) (H : List Bool) (i : ℕ) (v : Cslib.BitString len) :
    hashAt k len H i (List.ofFn v) =
      List.ofFn (Cslib.BitString.LinearHash.affineHash
        (Cslib.BitString.LinearHash.unpackAffineSeed k len
          (Cslib.BitString.listRow (k * len + k) i H)) v) :=
  Cslib.BitString.LinearHash.wordAffineHash_eq_ofFn _ v

/-- Every family of `p` affine seeds is packed by a word of length `p * (k * len + k)` whose
indexed hashes are the given affine hashes. -/
theorem exists_hashWord {k len p : ℕ}
    (seeds : Fin p → (Fin k → Cslib.BitString len) × Cslib.BitString k) :
    ∃ H : List Bool, H.length = p * (k * len + k) ∧
      ∀ (i : Fin p) (v : Cslib.BitString len),
        hashAt k len H i (List.ofFn v) =
          List.ofFn (Cslib.BitString.LinearHash.affineHash (seeds i) v) := by
  let rows : Fin p → List Bool := fun i => Cslib.BitString.LinearHash.packAffineSeed (seeds i)
  let H : List Bool := (List.ofFn rows).flatten
  refine ⟨H, ?_, ?_⟩
  · simp [H, rows, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Cslib.BitString.LinearHash.length_packAffineSeed]
  · intro i v
    have hrow : Cslib.BitString.listRow (k * len + k) i.val H = rows i := by
      dsimp [H]
      exact Cslib.BitString.listRow_flatten_ofFn rows
        (by intro j; simp [rows, Cslib.BitString.LinearHash.length_packAffineSeed]) i
    rw [hashAt_ofFn, hrow, Cslib.BitString.LinearHash.unpackAffineSeed_packAffineSeed]

/-- The indexed hash is polynomial-time computable when its arguments are (numbers in unary,
words as bits). -/
theorem computableInPolyTime_hashAt {γ : Type} {input : γ ↪ List Bool}
    {k len i : γ → ℕ} {H v : γ → List Bool}
    (hk : Turing.MultiTapeTM.ComputableInPolyTime k input Turing.MultiTapeTM.encUnary)
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len input Turing.MultiTapeTM.encUnary)
    (hi : Turing.MultiTapeTM.ComputableInPolyTime i input Turing.MultiTapeTM.encUnary)
    (hH : Turing.MultiTapeTM.ComputableInPolyTime H input Turing.MultiTapeTM.encBits)
    (hv : Turing.MultiTapeTM.ComputableInPolyTime v input Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun a => hashAt (k a) (len a) (H a) (i a) (v a))
      input Turing.MultiTapeTM.encBits := by
  have hwidth : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => k a * len a + k a) input Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hk.prod hlen)).prod hk)
  have hseed : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a => Cslib.BitString.listRow (k a * len a + k a) (i a) (H a))
      input Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsRowWithInput hwidth hi hH
  exact Cslib.BitString.LinearHash.computableInPolyTime_wordAffineHash hk hseed hv

open Classical in
/-- The words of length `n` satisfying `Q` are as many as the `n`-bit strings `w` with
`Q (List.ofFn w)`. -/
theorem ncard_setOf_length_eq (n : ℕ) (Q : List Bool → Prop) :
    {v : List Bool | v.length = n ∧ Q v}.ncard =
      (Finset.univ.filter fun w : Cslib.BitString n => Q (List.ofFn w)).card := by
  classical
  let F : Finset (Cslib.BitString n) :=
    Finset.univ.filter fun w => Q (List.ofFn w)
  have hset : {v : List Bool | v.length = n ∧ Q v} =
      List.ofFn '' (F : Set (Cslib.BitString n)) := by
    ext v
    constructor
    · rintro ⟨hlen, hQ⟩
      refine ⟨Cslib.BitString.ofList n v, ?_, ?_⟩
      · change Cslib.BitString.ofList n v ∈ F
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Cslib.BitString.ofFn_ofList hlen]
        exact hQ
      · exact Cslib.BitString.ofFn_ofList hlen
    · rintro ⟨w, hw, rfl⟩
      refine ⟨List.length_ofFn, ?_⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
  rw [hset, Set.ncard_image_of_injective _ List.ofFn_injective, Set.ncard_coe_finset]

/-- A set of words of a fixed length is finite. -/
theorem finite_setOf_length_eq (n : ℕ) (Q : List Bool → Prop) :
    {v : List Bool | v.length = n ∧ Q v}.Finite := by
  exact (List.finite_length_eq Bool n).subset fun _ hv => hv.1

/-- The word `H` isolates the slice `{v | |v| = len a ∧ (a, v) ∈ S}` at level `s`: it carries
`s + 1` packed seeds for hashes into `s + 1` bits, and every member `v` of the slice is separated
from every other member by the hash of one index `i ≤ s`. -/
def IsolatesAll {α : Type} (S : Set (α × List Bool)) (len : α → ℕ) (a : α) (s : ℕ)
    (H : List Bool) : Prop :=
  H.length = (s + 1) * ((s + 1) * len a + (s + 1)) ∧
  ∀ v : List Bool, v.length = len a → (a, v) ∈ S →
    ∃ i ≤ s, ∀ v' : List Bool, v'.length = len a → (a, v') ∈ S → v' ≠ v →
      hashAt (s + 1) (len a) H i v' ≠ hashAt (s + 1) (len a) H i v

/-- A slice with at most `2^s` members has an isolating seed list at level `s`. -/
theorem exists_isolatesAll {α : Type} {S : Set (α × List Bool)} {len : α → ℕ} {a : α} {s : ℕ}
    (hS : {v : List Bool | v.length = len a ∧ (a, v) ∈ S}.ncard ≤ 2 ^ s) :
    ∃ H, IsolatesAll S len a s H := by
  classical
  let n : ℕ := len a
  let F : Finset (Cslib.BitString n) :=
    Finset.univ.filter fun w => (a, List.ofFn w) ∈ S
  have hcount : {v : List Bool | v.length = len a ∧ (a, v) ∈ S}.ncard = F.card := by
    simpa [F, n] using
      (ncard_setOf_length_eq (len a) (fun v : List Bool => (a, v) ∈ S))
  have hF : F.card ≤ 2 ^ s := by
    rw [← hcount]
    exact hS
  obtain ⟨seeds, hseeds⟩ :=
    Cslib.Probability.exists_isolating_seeds (n := n) (s := s) F hF
  obtain ⟨H, hHlen, hHhash⟩ :=
    exists_hashWord (k := s + 1) (len := n) (p := s + 1) seeds
  refine ⟨H, ?_, ?_⟩
  · simpa [n] using hHlen
  · intro v hvlen hvS
    let w : Cslib.BitString n := Cslib.BitString.ofList n v
    have hw : List.ofFn w = v := Cslib.BitString.ofFn_ofList (by simpa [n] using hvlen)
    have hwF : w ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw]
      exact hvS
    obtain ⟨j, hj⟩ := hseeds w hwF
    refine ⟨j.val, by omega, ?_⟩
    intro v' hv'len hv'S hv'ne
    let w' : Cslib.BitString n := Cslib.BitString.ofList n v'
    have hw' : List.ofFn w' = v' := Cslib.BitString.ofFn_ofList (by simpa [n] using hv'len)
    have hw'F : w' ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw']
      exact hv'S
    have hww' : w' ≠ w := by
      intro heq
      apply hv'ne
      calc
        v' = List.ofFn w' := hw'.symm
        _ = List.ofFn w := congrArg List.ofFn heq
        _ = v := hw
    have hneq :
        List.ofFn (Cslib.BitString.LinearHash.affineHash (seeds j) w') ≠
          List.ofFn (Cslib.BitString.LinearHash.affineHash (seeds j) w) := by
      intro heq
      exact (hj w' hw'F hww') (List.ofFn_injective heq)
    calc
      hashAt (s + 1) n H j.val v' =
          hashAt (s + 1) n H j (List.ofFn w') := by rw [← hw']
      _ = List.ofFn (Cslib.BitString.LinearHash.affineHash (seeds j) w') := hHhash j w'
      _ ≠ List.ofFn (Cslib.BitString.LinearHash.affineHash (seeds j) w) := hneq
      _ = hashAt (s + 1) n H j (List.ofFn w) := (hHhash j w).symm
      _ = hashAt (s + 1) n H j.val v := by rw [← hw]

private abbrev isolatesAll_mem_P_E₀ (α : Type) := ((α × ℕ) × List Bool)
private abbrev isolatesAll_mem_P_E₁ (α : Type) := isolatesAll_mem_P_E₀ α × List Bool
private abbrev isolatesAll_mem_P_E₂ (α : Type) := isolatesAll_mem_P_E₁ α × ℕ

/-- Under `SAT ∈ P`, isolation is decidable in polynomial time, for a family `S` in `P` and a
polynomial-time slice length `len` (with the level `s` in unary). -/
theorem isolatesAll_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF)
    {α : Type} {enc : α ↪ List Bool} {S : Set (α × List Bool)}
    (hS : S ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits))
    {len : α → ℕ}
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc Turing.MultiTapeTM.encUnary) :
    {q : (α × ℕ) × List Bool | IsolatesAll S len q.1.1 q.1.2 q.2} ∈
      Cslib.Complexity.P
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
          Turing.MultiTapeTM.encBits) := by
  classical
  let enc₀ : isolatesAll_mem_P_E₀ α ↪ List Bool :=
    Turing.MultiTapeTM.encProd
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits
  let enc₁ : isolatesAll_mem_P_E₁ α ↪ List Bool :=
    Turing.MultiTapeTM.encProd enc₀ Turing.MultiTapeTM.encBits
  let enc₂ : isolatesAll_mem_P_E₂ α ↪ List Bool :=
    Turing.MultiTapeTM.encProd enc₁ Turing.MultiTapeTM.encUnary
  let enc₃ : (isolatesAll_mem_P_E₂ α × List Bool) ↪ List Bool :=
    Turing.MultiTapeTM.encProd enc₂ Turing.MultiTapeTM.encBits
  obtain ⟨fS, hfS, hSf⟩ := Cslib.Complexity.mem_P.mp hS
  let B₃ : Set (isolatesAll_mem_P_E₂ α × List Bool) := {z | ¬ (
    len z.1.1.1.1.1 = z.2.length ∧ (z.1.1.1.1.1, z.2) ∈ S ∧
      z.2 ≠ z.1.1.2 ∧
      hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1) z.1.1.1.2 z.1.2 z.2 =
        hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1) z.1.1.1.2 z.1.2 z.1.1.2)}
  let check₃ : isolatesAll_mem_P_E₂ α × List Bool → Bool := fun z =>
    !(decide (len z.1.1.1.1.1 = z.2.length) &&
      (fS (z.1.1.1.1.1, z.2) &&
        (!(decide (z.2 = z.1.1.2)) &&
          decide (hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1)
            z.1.1.1.2 z.1.2 z.2 =
              hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1)
                z.1.1.1.2 z.1.2 z.1.1.2))))
  have hAarg₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => z.1.1.1.1.1) enc₃ enc := by fun_prop
  have hSarg₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => (z.1.1.1.1.1, z.2)) enc₃
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits) := by fun_prop
  have hS₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => fS (z.1.1.1.1.1, z.2)) enc₃
      Turing.MultiTapeTM.encBool := hfS.comp hSarg₃
  have hLen₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => len z.1.1.1.1.1) enc₃
      Turing.MultiTapeTM.encUnary := hlen.comp hAarg₃
  have hV'₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => z.2) enc₃
      Turing.MultiTapeTM.encBits := by fun_prop
  have hV₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => z.1.1.2) enc₃
      Turing.MultiTapeTM.encBits := by fun_prop
  have hVLen₃ := (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
    Turing.MultiTapeTM.encBits).comp hV'₃
  have hLenEq₃ := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hLen₃ hVLen₃
  have hVeq₃ := hV'₃.decide_eq' hV₃
  have hHashK₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => z.1.1.1.1.2 + 1) enc₃
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hHashLen₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => len z.1.1.1.1.1) enc₃
      Turing.MultiTapeTM.encUnary := hlen.comp hAarg₃
  have hHashI₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => z.1.2) enc₃
      Turing.MultiTapeTM.encUnary := by fun_prop
  have hHashH₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₂ α × List Bool => z.1.1.1.2) enc₃
      Turing.MultiTapeTM.encBits := by fun_prop
  have hHashV'₃ := computableInPolyTime_hashAt hHashK₃ hHashLen₃ hHashI₃ hHashH₃ hV'₃
  have hHashV₃ := computableInPolyTime_hashAt hHashK₃ hHashLen₃ hHashI₃ hHashH₃ hV₃
  have hHashEq₃ := hHashV'₃.decide_eq' hHashV₃
  have hNotVeq₃ := Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hVeq₃
  have hNotEqAndHash₃ := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hNotVeq₃.prod hHashEq₃)
  have hSAndRest₃ := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hS₃.prod hNotEqAndHash₃)
  have hGuard₃ := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hLenEq₃.prod hSAndRest₃)
  have hcheck₃ := Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hGuard₃
  have hB₃ : B₃ ∈ Cslib.Complexity.P enc₃ := by
    refine Cslib.Complexity.mem_P.mpr ⟨check₃, ?_, ?_⟩
    · convert hcheck₃ using 1
      funext z
      rfl
    · intro z
      change ¬ (len z.1.1.1.1.1 = z.2.length ∧
        (z.1.1.1.1.1, z.2) ∈ S ∧ z.2 ≠ z.1.1.2 ∧
          hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1)
            z.1.1.1.2 z.1.2 z.2 =
              hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1)
                z.1.1.1.2 z.1.2 z.1.1.2) ↔ check₃ z = true
      by_cases hl : len z.1.1.1.1.1 = z.2.length <;>
        by_cases hf : fS (z.1.1.1.1.1, z.2) = true <;>
        by_cases hv : z.2 = z.1.1.2 <;>
        by_cases hh : hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1)
          z.1.1.1.2 z.1.2 z.2 =
            hashAt (z.1.1.1.1.2 + 1) (len z.1.1.1.1.1)
              z.1.1.1.2 z.1.2 z.1.1.2 <;>
        simp [hSf, check₃, hl, hf, hv, hh, decide_false, decide_true]
  let A₃ : Set (isolatesAll_mem_P_E₂ α) := {y | ∀ v' : List Bool,
    v'.length ≤ len y.1.1.1.1 → (y, v') ∈ B₃}
  have hLenArg₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun y : isolatesAll_mem_P_E₂ α => y.1.1.1.1) enc₂ enc := by fun_prop
  have hLen₂ := hlen.comp hLenArg₂
  have hA₃ : A₃ ∈ Cslib.Complexity.P enc₂ := by
    exact Cslib.Complexity.mem_P_forall_of_SAT_mem_P h
      Turing.MultiTapeTM.Decoder.bits hB₃ hLen₂
  have hA₃_spec (y : isolatesAll_mem_P_E₂ α) : y ∈ A₃ ↔
      ∀ v' : List Bool, v'.length = len y.1.1.1.1 →
        (y.1.1.1.1, v') ∈ S → v' ≠ y.1.2 →
        hashAt (y.1.1.1.2 + 1) (len y.1.1.1.1)
          y.1.1.2 y.2 v' ≠
        hashAt (y.1.1.1.2 + 1) (len y.1.1.1.1)
          y.1.1.2 y.2 y.1.2 := by
    constructor
    · intro hall v' hvlen hvS hvne heq
      have hbad := hall v' (by omega)
      apply hbad
      exact ⟨hvlen.symm, hvS, hvne, heq⟩
    · intro hall v' hvle
      change ¬ _
      intro hbad
      rcases hbad with ⟨hvlen, hvS, hvne, heq⟩
      exact (hall v' hvlen.symm hvS hvne) heq
  let A₂ : Set (isolatesAll_mem_P_E₁ α) := {z | ∃ i : ℕ,
    (Turing.MultiTapeTM.encUnary i).length ≤ z.1.1.2 ∧ (z, i) ∈ A₃}
  have hBoundI : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₁ α => z.1.1.2) enc₁ Turing.MultiTapeTM.encUnary := by fun_prop
  have hA₂ : A₂ ∈ Cslib.Complexity.P enc₁ := by
    exact Cslib.Complexity.mem_P_exists_of_SAT_mem_P h
      Turing.MultiTapeTM.Decoder.unary hA₃ hBoundI
  have hA₂_spec (z : isolatesAll_mem_P_E₁ α) : z ∈ A₂ ↔
      ∃ i ≤ z.1.1.2, (z, i) ∈ A₃ := by
    simp [A₂, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  obtain ⟨fA₂, hfA₂, hA₂dec⟩ := Cslib.Complexity.mem_P.mp hA₂
  let B₁ : Set (isolatesAll_mem_P_E₁ α) := {z | (len z.1.1.1 = z.2.length ∧
      (z.1.1.1, z.2) ∈ S) → z ∈ A₂}
  let check₁ : isolatesAll_mem_P_E₁ α → Bool := fun z =>
    !(decide (len z.1.1.1 = z.2.length) &&
      (fS (z.1.1.1, z.2) && !(fA₂ z)))
  have hAarg₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₁ α => z.1.1.1) enc₁ enc := by fun_prop
  have hSarg₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₁ α => (z.1.1.1, z.2)) enc₁
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits) := by fun_prop
  have hS₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₁ α => fS (z.1.1.1, z.2)) enc₁ Turing.MultiTapeTM.encBool :=
    hfS.comp hSarg₁
  have hLenA₁ := hlen.comp hAarg₁
  have hV₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₁ α => z.2) enc₁ Turing.MultiTapeTM.encBits := by fun_prop
  have hVLen₁ := (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
    Turing.MultiTapeTM.encBits).comp hV₁
  have hLenEq₁ := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hLenA₁ hVLen₁
  have hA₂at₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : isolatesAll_mem_P_E₁ α => fA₂ z) enc₁ Turing.MultiTapeTM.encBool := hfA₂
  have hnotA₂₁ := Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hA₂at₁
  have hBad₁ := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hS₁.prod hnotA₂₁)
  have hGuard₁ := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hLenEq₁.prod hBad₁)
  have hcheck₁ := Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hGuard₁
  have hB₁ : B₁ ∈ Cslib.Complexity.P enc₁ := by
    refine Cslib.Complexity.mem_P.mpr ⟨check₁, ?_, ?_⟩
    · convert hcheck₁ using 1
      funext z
      rfl
    · intro z
      change (len z.1.1.1 = z.2.length ∧ (z.1.1.1, z.2) ∈ S → z ∈ A₂) ↔
        check₁ z = true
      by_cases hl : len z.1.1.1 = z.2.length <;>
        by_cases hf : fS (z.1.1.1, z.2) = true <;>
        by_cases ha : fA₂ z = true <;>
        simp [hSf, hA₂dec, check₁, hl, hf, ha, decide_false, decide_true]
  have hB₁_spec (z : isolatesAll_mem_P_E₁ α) : z ∈ B₁ ↔
      (len z.1.1.1 = z.2.length ∧ (z.1.1.1, z.2) ∈ S) → z ∈ A₂ := by
    rfl
  let A₁ : Set (isolatesAll_mem_P_E₀ α) := {x | ∀ v : List Bool,
    v.length ≤ len x.1.1 → (x, v) ∈ B₁}
  have hLenArg₀ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : isolatesAll_mem_P_E₀ α => x.1.1) enc₀ enc := by fun_prop
  have hLen₀ := hlen.comp hLenArg₀
  have hA₁ : A₁ ∈ Cslib.Complexity.P enc₀ := by
    exact Cslib.Complexity.mem_P_forall_of_SAT_mem_P h
      Turing.MultiTapeTM.Decoder.bits hB₁ hLen₀
  have hA₁_spec (x : isolatesAll_mem_P_E₀ α) : x ∈ A₁ ↔
      ∀ v : List Bool, v.length = len x.1.1 → (x.1.1, v) ∈ S →
        ∃ i ≤ x.1.2, ∀ v' : List Bool, v'.length = len x.1.1 →
          (x.1.1, v') ∈ S → v' ≠ v →
            hashAt (x.1.2 + 1) (len x.1.1) x.2 i v' ≠
              hashAt (x.1.2 + 1) (len x.1.1) x.2 i v := by
    constructor
    · intro hall v hvlen hvS
      have hB := hall v (by omega)
      have hA₂mem : (x, v) ∈ A₂ :=
        (hB₁_spec (x, v)).1 hB ⟨hvlen.symm, hvS⟩
      obtain ⟨i, hi, hiA₃⟩ := (hA₂_spec (x, v)).1 hA₂mem
      refine ⟨i, hi, ?_⟩
      intro v' hv'len hv'S hv'ne
      exact (hA₃_spec ((x, v), i)).1 hiA₃ v' hv'len hv'S hv'ne
    · intro hgood v hvle
      apply (hB₁_spec (x, v)).2
      intro hguard
      rcases hguard with ⟨hvlen, hvS⟩
      obtain ⟨i, hi, hforall⟩ := hgood v hvlen.symm hvS
      have hiA₃ : ((x, v), i) ∈ A₃ :=
        (hA₃_spec ((x, v), i)).2 hforall
      exact (hA₂_spec (x, v)).2 ⟨i, hi, hiA₃⟩
  obtain ⟨fA₁, hfA₁, hA₁dec⟩ := Cslib.Complexity.mem_P.mp hA₁
  let A₀ : Set (isolatesAll_mem_P_E₀ α) := {x | x.2.length = (x.1.2 + 1) *
      ((x.1.2 + 1) * len x.1.1 + (x.1.2 + 1)) ∧ x ∈ A₁}
  have hSlen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : isolatesAll_mem_P_E₀ α => x.1.2 + 1) enc₀ Turing.MultiTapeTM.encUnary := by fun_prop
  have hLena : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : isolatesAll_mem_P_E₀ α => len x.1.1) enc₀ Turing.MultiTapeTM.encUnary :=
    hlen.comp hLenArg₀
  have hInner := Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
    ((Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hSlen.prod hLena)).prod hSlen)
  have hTotal := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hSlen.prod hInner)
  have hH : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : isolatesAll_mem_P_E₀ α => x.2) enc₀ Turing.MultiTapeTM.encBits := by fun_prop
  have hHlen := (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
    Turing.MultiTapeTM.encBits).comp hH
  have hEqLen := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hHlen hTotal
  have hcheck₀ := Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
    (hEqLen.prod hfA₁)
  have hA₀ : A₀ ∈ Cslib.Complexity.P enc₀ := by
    refine Cslib.Complexity.mem_P.mpr
      ⟨fun x => decide (x.2.length = (x.1.2 + 1) *
        ((x.1.2 + 1) * len x.1.1 + (x.1.2 + 1))) && fA₁ x, ?_, ?_⟩
    · convert hcheck₀ using 1
      funext x
      rfl
    · intro x
      simp [A₀, hA₁dec]
  have hset :
      {q : isolatesAll_mem_P_E₀ α | IsolatesAll S len q.1.1 q.1.2 q.2} = A₀ := by
    ext q
    simp only [A₀, Set.mem_ofPred_eq]
    rw [IsolatesAll]
    constructor
    · rintro ⟨hHlen, hrest⟩
      exact ⟨hHlen, (hA₁_spec q).2 hrest⟩
    · rintro ⟨hHlen, hA₁mem⟩
      exact ⟨hHlen, (hA₁_spec q).1 hA₁mem⟩
  rw [hset]
  exact hA₀

/-- Under `SAT ∈ P` there is a polynomial-time search that returns an isolating seed list for the
slice of `a` at level `s` whenever the slice has at most `2^s` members. -/
theorem exists_isolatingSearch
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF)
    {α : Type} {enc : α ↪ List Bool} {S : Set (α × List Bool)}
    (hS : S ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits))
    {len : α → ℕ}
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc Turing.MultiTapeTM.encUnary) :
    ∃ gH : α × ℕ → Option (List Bool),
      Turing.MultiTapeTM.ComputableInPolyTime gH
        (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits) ∧
      ∀ (a : α) (s : ℕ), {v : List Bool | v.length = len a ∧ (a, v) ∈ S}.ncard ≤ 2 ^ s →
        ∃ H, gH (a, s) = some H ∧ IsolatesAll S len a s H := by
  classical
  let encA := Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary
  let R : (α × ℕ) → List Bool → Prop := fun x H => IsolatesAll S len x.1 x.2 H
  have hR : R ∈ Cslib.Complexity.FNP encA := by
    rw [Cslib.Complexity.mem_FNP]
    constructor
    · obtain ⟨p, hp⟩ := hlen.exists_polynomial_eval_length_le Polynomial.X
      let q : Polynomial ℕ :=
        (Polynomial.X + 1) * ((Polynomial.X + 1) * p + (Polynomial.X + 1))
      refine ⟨q, ?_⟩
      intro x H hx
      rcases x with ⟨a, s⟩
      change IsolatesAll S len a s H at hx
      have hA : (enc a).length ≤ (encA (a, s)).length :=
        Turing.MultiTapeTM.length_le_encProd_left enc Turing.MultiTapeTM.encUnary (a, s)
      have hsBound : s ≤ (encA (a, s)).length := by
        simpa only [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using
          Turing.MultiTapeTM.length_le_encProd_right enc Turing.MultiTapeTM.encUnary (a, s)
      have hlenA : len a ≤ p.eval (encA (a, s)).length := by
        have hlen0 : len a ≤ p.eval (enc a).length := by
          simpa only [Polynomial.eval_X, Turing.MultiTapeTM.encUnary_apply,
            List.length_replicate] using hp a
        exact hlen0.trans (Polynomial.monotone_eval p hA)
      have hs : s + 1 ≤ (encA (a, s)).length + 1 := by omega
      have hinner : (s + 1) * len a + (s + 1) ≤
          ((encA (a, s)).length + 1) * p.eval (encA (a, s)).length +
            ((encA (a, s)).length + 1) := by
        exact Nat.add_le_add (Nat.mul_le_mul hs hlenA) hs
      calc
        H.length = (s + 1) * ((s + 1) * len a + (s + 1)) := hx.1
        _ ≤ ((encA (a, s)).length + 1) *
            (((encA (a, s)).length + 1) * p.eval (encA (a, s)).length +
              ((encA (a, s)).length + 1)) := Nat.mul_le_mul hs hinner
        _ = q.eval (encA (a, s)).length := by
          simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    · obtain ⟨f, hf, hdec⟩ := Cslib.Complexity.mem_P.mp
        (Cslib.Kolmogorov.SoI.isolatesAll_mem_P h hS hlen)
      refine ⟨f, hf, ?_⟩
      intro x H
      exact hdec (x, H)
  have hNP : Cslib.Complexity.NP (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits) ⊆
      Cslib.Complexity.P (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits) := by
    intro A hA
    exact ((Cslib.Complexity.SAT_mem_P_iff.mp h
      (Turing.MultiTapeTM.encProd encA Turing.MultiTapeTM.encBits)).symm ▸ hA)
  have hFPS : R ∈ Cslib.Complexity.FPSearch encA :=
    Cslib.Complexity.FNP_subset_FPSearch_of_NP_subset_P hNP hR
  obtain ⟨_, gH, hgH, hsolves⟩ := Cslib.Complexity.mem_FPSearch.mp hFPS
  refine ⟨gH, hgH, ?_⟩
  intro a s hs
  obtain ⟨H, hH⟩ := Cslib.Kolmogorov.SoI.exists_isolatesAll hs
  have hdom : (a, s) ∈ Cslib.Complexity.searchDomain R := ⟨H, hH⟩
  have hsome : (gH (a, s)).isSome := hsolves.isSome_iff.mpr hdom
  cases hg : gH (a, s) with
  | none => simp [hg] at hsome
  | some H =>
      have hrel : R (a, s) H := hsolves.rel (a := (a, s)) (w := H) hg
      change IsolatesAll S len a s H at hrel
      exact ⟨H, rfl, hrel⟩

/-- Under `SAT ∈ P` there is a polynomial-time search which, on `((a, s), (H, (i, z)))`, returns
only members `v` of the slice of `a` with `hashAt (s + 1) (len a) H i v = z`, and returns one
whenever one exists. -/
private theorem exists_memberSearch_relation_mem_FNP
    {α : Type} {enc : α ↪ List Bool} {S : Set (α × List Bool)}
    (hS : S ∈ Cslib.Complexity.P
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits))
    {len : α → ℕ}
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc Turing.MultiTapeTM.encUnary) :
    (fun (b : (α × ℕ) × (List Bool × (ℕ × List Bool))) (v : List Bool) =>
      v.length = len b.1.1 ∧ (b.1.1, v) ∈ S ∧
        hashAt (b.1.2 + 1) (len b.1.1) b.2.1 b.2.2.1 v = b.2.2.2) ∈
      Cslib.Complexity.FNP
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encBits))) := by
  classical
  let encB := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits))
  let encInput := Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits
  let R : ((α × ℕ) × (List Bool × (ℕ × List Bool))) → List Bool → Prop := fun b v =>
    v.length = len b.1.1 ∧ (b.1.1, v) ∈ S ∧
      hashAt (b.1.2 + 1) (len b.1.1) b.2.1 b.2.2.1 v = b.2.2.2
  change R ∈ Cslib.Complexity.FNP encB
  obtain ⟨p, hp⟩ := hlen.exists_polynomial_eval_length_le Polynomial.X
  have hp' (a : α) : len a ≤ p.eval (enc a).length := by
    simpa only [Polynomial.eval_X, Turing.MultiTapeTM.encUnary_apply,
      List.length_replicate] using hp a
  have hbound : ∃ q : Polynomial ℕ, ∀ b v, R b v →
      v.length ≤ q.eval (encB b).length := by
    refine ⟨p, ?_⟩
    intro b v hv
    rw [hv.1]
    have hsize : (enc b.1.1).length ≤ (encB b).length := by
      calc
        (enc b.1.1).length ≤
            (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary b.1).length :=
          Turing.MultiTapeTM.length_le_encProd_left enc Turing.MultiTapeTM.encUnary b.1
        _ ≤ (encB b).length :=
          Turing.MultiTapeTM.length_le_encProd_left
            (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) b
    exact (hp' b.1.1).trans (p.monotone_eval hsize)
  obtain ⟨fS, hfS, hSf⟩ := Cslib.Complexity.mem_P.mp hS
  let V : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool → Bool := fun x =>
    (decide (x.2.length = len x.1.1.1) && fS (x.1.1.1, x.2)) &&
      decide (hashAt (x.1.1.2 + 1) (len x.1.1.1) x.1.2.1 x.1.2.2.1 x.2 = x.1.2.2.2)
  have hLenArg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool => x.1.1.1)
      encInput enc := by fun_prop
  have hCand : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool => x.2)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hCandLen := (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
    Turing.MultiTapeTM.encBits).comp hCand
  have hLen : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool =>
        len x.1.1.1) encInput Turing.MultiTapeTM.encUnary := hlen.comp hLenArg
  have hLenEq := hCandLen.decide_eq' hLen
  have hSInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool =>
        (x.1.1.1, x.2)) encInput (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits) := by
    fun_prop
  have hSDec := hfS.comp hSInput
  have hk : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool => x.1.1.2 + 1)
      encInput Turing.MultiTapeTM.encUnary := by fun_prop
  have hH : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool => x.1.2.1)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hi : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool => x.1.2.2.1)
      encInput Turing.MultiTapeTM.encUnary := by fun_prop
  have hz : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ((α × ℕ) × (List Bool × (ℕ × List Bool))) × List Bool => x.1.2.2.2)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hHash := computableInPolyTime_hashAt hk hLen hi hH hCand
  have hHashEq := hHash.decide_eq' hz
  have hV : Turing.MultiTapeTM.ComputableInPolyTime V encInput Turing.MultiTapeTM.encBool := by
    dsimp [V]
    exact Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
        (hLenEq.prod hSDec)).prod hHashEq)
  have hVspec : ∀ b v, R b v ↔ V (b, v) = true := by
    intro b v
    simp [R, V, hSf, and_assoc]
  rw [Cslib.Complexity.mem_FNP]
  exact ⟨hbound, V, hV, hVspec⟩

/-- Under `SAT ∈ P`, members satisfying the length and hash constraints can be found
by a polynomial-time search procedure. -/
theorem exists_memberSearch
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF)
    {α : Type} {enc : α ↪ List Bool} {S : Set (α × List Bool)}
    (hS : S ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits))
    {len : α → ℕ}
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc Turing.MultiTapeTM.encUnary) :
    ∃ gF : (α × ℕ) × (List Bool × (ℕ × List Bool)) → Option (List Bool),
      Turing.MultiTapeTM.ComputableInPolyTime gF
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)))
        (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits) ∧
      (∀ b v, gF b = some v → v.length = len b.1.1 ∧ (b.1.1, v) ∈ S ∧
          hashAt (b.1.2 + 1) (len b.1.1) b.2.1 b.2.2.1 v = b.2.2.2) ∧
      (∀ b v, v.length = len b.1.1 → (b.1.1, v) ∈ S →
          hashAt (b.1.2 + 1) (len b.1.1) b.2.1 b.2.2.1 v = b.2.2.2 → ∃ v', gF b = some v') := by
  classical
  let encB := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits))
  let R : ((α × ℕ) × (List Bool × (ℕ × List Bool))) → List Bool → Prop := fun b v =>
    v.length = len b.1.1 ∧ (b.1.1, v) ∈ S ∧
      hashAt (b.1.2 + 1) (len b.1.1) b.2.1 b.2.2.1 v = b.2.2.2
  have hR : R ∈ Cslib.Complexity.FNP encB :=
    exists_memberSearch_relation_mem_FNP hS hlen
  have hP : Cslib.Complexity.NP (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits) ⊆
      Cslib.Complexity.P (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits) := by
    have heq := (Cslib.Complexity.SAT_mem_P_iff.mp h)
      (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits)
    rw [← heq]
  have hSearch : R ∈ Cslib.Complexity.FPSearch encB :=
    Cslib.Complexity.FNP_subset_FPSearch_of_NP_subset_P hP hR
  obtain ⟨_, gF, hgF, hSolve⟩ := Cslib.Complexity.mem_FPSearch.mp hSearch
  refine ⟨gF, hgF, ?_, ?_⟩
  · intro b v hv
    exact (hSolve.rel hv)
  · intro b v hvlen hvS hvhash
    have hsome : (gF b).isSome :=
      (hSolve.isSome_iff).2 ⟨v, hvlen, hvS, hvhash⟩
    exact Option.isSome_iff_exists.mp hsome

/-- Read a self-delimiting number from the front of `w`, cap it at `B`, and return it together
with the rest of `w`. -/
def parseCapped (B : ℕ) (w : List Bool) : ℕ × List Bool :=
  (min B (Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting w).1),
    (Cslib.Kolmogorov.decodeSelfDelimiting w).2)

/-- On `sdNat n ++ r` with `n ≤ B`, the capped parser returns `(n, r)`. -/
theorem parseCapped_sdNat_append {B n : ℕ} (hn : n ≤ B) (r : List Bool) :
    parseCapped B (Cslib.Kolmogorov.sdNat n ++ r) = (n, r) := by
  simp [parseCapped, Cslib.Kolmogorov.sdNat,
    Cslib.Kolmogorov.decodeSelfDelimiting_selfDelimitingCode_append,
    Turing.MultiTapeTM.ofBits_bits, hn]

/-- The capped parser is polynomial-time, with the cap and the result in unary. -/
theorem computableInPolyTime_parseCapped :
    Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => parseCapped p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
  let encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
  let hdec := Cslib.Kolmogorov.computableInPolyTime_decodeSelfDelimiting.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits)
  have hnum : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting p.2).1)
      encIn Turing.MultiTapeTM.encNat := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits).comp hdec)
  have hcap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => min p.1
        (Turing.MultiTapeTM.ofBits (Cslib.Kolmogorov.decodeSelfDelimiting p.2).1))
      encIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary'
      (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encBits) hnum
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => (Cslib.Kolmogorov.decodeSelfDelimiting p.2).2)
      encIn Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp hdec
  simpa only [parseCapped] using hcap.prod hrest

/-- The self-delimiting code of `n` has length at most `3 size n + 1`. -/
theorem length_sdNat_le (n : ℕ) : (Cslib.Kolmogorov.sdNat n).length ≤ 3 * Nat.size n + 1 := by
  rw [Cslib.Kolmogorov.length_sdNat]
  have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n.size))
  omega

/-- The length of the self-delimiting code is monotone in the number. -/
theorem length_sdNat_mono {a b : ℕ} (hab : a ≤ b) :
    (Cslib.Kolmogorov.sdNat a).length ≤ (Cslib.Kolmogorov.sdNat b).length := by
  rw [Cslib.Kolmogorov.length_sdNat, Cslib.Kolmogorov.length_sdNat]
  have h1 := Nat.size_le_size hab
  have h2 := Nat.size_le_size h1
  omega

/-- The self-delimiting code of `n` has length at most `3 n + 1`. -/
theorem length_sdNat_le_three_mul (n : ℕ) : (Cslib.Kolmogorov.sdNat n).length ≤ 3 * n + 1 := by
  have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have := length_sdNat_le n
  omega

/-- For `t ≥ 1` and `n ≤ 4 t + 4`, `size n ≤ ⌊log₂ t⌋ + 4`. -/
theorem size_le_log_add_four {n t : ℕ} (ht : 1 ≤ t) (hn : n ≤ 4 * t + 4) :
    Nat.size n ≤ Nat.log 2 t + 4 := by
  rw [Nat.size_le]
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) t
  rw [pow_succ] at this
  calc n ≤ 4 * t + 4 := hn
    _ < 2 ^ (Nat.log 2 t + 4) := by rw [pow_add]; omega

/-- `2 ^ size n ≤ 2 n + 1`. -/
theorem two_pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 0 < n.size := Nat.size_pos.mpr hn
    have h2 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
    have : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

end Cslib.Kolmogorov.SoI

namespace Cslib.Kolmogorov

/-- Language compression under `SAT ∈ P`: for a family `S` in `P` with polynomial-time slice
length `len`, one polynomial-time decoder `D` recovers, given `a`, every member `v` of a slice of
at most `2^s` members from some description `w` of length at most `s + 2 |sdNat s| + 1`. -/
theorem exists_compression_of_SAT_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF)
    {α : Type} {enc : α ↪ List Bool} {S : Set (α × List Bool)}
    (hS : S ∈ Cslib.Complexity.P (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits))
    {len : α → ℕ}
    (hlen : Turing.MultiTapeTM.ComputableInPolyTime len enc Turing.MultiTapeTM.encUnary) :
    ∃ D : α × List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime D
        (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits ∧
      ∀ (a : α) (s : ℕ) (v : List Bool), v.length = len a → (a, v) ∈ S →
        {v' : List Bool | v'.length = len a ∧ (a, v') ∈ S}.ncard ≤ 2 ^ s →
        ∃ w : List Bool, w.length ≤ s + 2 * (Cslib.Kolmogorov.sdNat s).length + 1 ∧
          D (a, w) = v := by
  classical
  obtain ⟨gH, hgH, hgHspec⟩ :=
    Cslib.Kolmogorov.SoI.exists_isolatingSearch h hS hlen
  obtain ⟨gF, hgF, hgFspec, hgFtotal⟩ :=
    Cslib.Kolmogorov.SoI.exists_memberSearch h hS hlen
  let encInput := Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits
  let p1 : α × List Bool → ℕ × List Bool := fun x =>
    Cslib.Kolmogorov.SoI.parseCapped x.2.length x.2
  let p2 : α × List Bool → ℕ × List Bool := fun x =>
    Cslib.Kolmogorov.SoI.parseCapped (p1 x).1 (p1 x).2
  let H : α × List Bool → List Bool := fun x => (gH (x.1, (p1 x).1)).getD []
  let D : α × List Bool → List Bool := fun x =>
    (gF ((x.1, (p1 x).1), (H x, ((p2 x).1, (p2 x).2)))).getD []
  have hp1 : Turing.MultiTapeTM.ComputableInPolyTime p1 encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    dsimp [p1, encInput]
    exact Cslib.Kolmogorov.SoI.computableInPolyTime_parseCapped.comp
      (((Turing.MultiTapeTM.ComputableInPolyTime.encoding_length
        Turing.MultiTapeTM.encBits).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.snd enc Turing.MultiTapeTM.encBits)).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.snd enc Turing.MultiTapeTM.encBits))
  have hp2 : Turing.MultiTapeTM.ComputableInPolyTime p2 encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    dsimp [p2]
    exact Cslib.Kolmogorov.SoI.computableInPolyTime_parseCapped.comp hp1
  have hAS : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : α × List Bool => (x.1, (p1 x).1)) encInput
      (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst enc Turing.MultiTapeTM.encBits).prod
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encBits).comp hp1)
  have hH : Turing.MultiTapeTM.ComputableInPolyTime H encInput Turing.MultiTapeTM.encBits := by
    dsimp [H]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.optionGetD Turing.MultiTapeTM.encBits).comp
      ((hgH.comp hAS).prod (Turing.MultiTapeTM.ComputableInPolyTime.const []))
  have hSearchInput : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : α × List Bool =>
        ((x.1, (p1 x).1), (H x, ((p2 x).1, (p2 x).2)))) encInput
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits))) :=
    hAS.prod (hH.prod hp2)
  refine ⟨D, ?_, ?_⟩
  · dsimp [D]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.optionGetD
      Turing.MultiTapeTM.encBits).comp
      ((hgF.comp hSearchInput).prod
        (Turing.MultiTapeTM.ComputableInPolyTime.const []))
  · intro a s v hvlen hvS hcard
    obtain ⟨H₀, hgH₀, hIso⟩ := hgHspec a s hcard
    obtain ⟨i, hi, hseparates⟩ := hIso.2 v hvlen hvS
    let z := Cslib.Kolmogorov.SoI.hashAt (s + 1) (len a) H₀ i v
    let w := Cslib.Kolmogorov.sdNat s ++ Cslib.Kolmogorov.sdNat i ++ z
    have hlenz : z.length = s + 1 := by
      simp [z, Cslib.Kolmogorov.SoI.length_hashAt]
    have hlenw : w.length = (Cslib.Kolmogorov.sdNat s).length +
        (Cslib.Kolmogorov.sdNat i).length + (s + 1) := by
      simp [w, List.length_append, hlenz]
      omega
    have hbound : w.length ≤ s + 2 * (Cslib.Kolmogorov.sdNat s).length + 1 := by
      rw [hlenw]
      have hsd := Cslib.Kolmogorov.SoI.length_sdNat_mono hi
      omega
    have hsle : s ≤ w.length := by rw [hlenw]; omega
    have hp1w : p1 (a, w) = (s, Cslib.Kolmogorov.sdNat i ++ z) := by
      dsimp [p1]
      have hw : w = Cslib.Kolmogorov.sdNat s ++
          (Cslib.Kolmogorov.sdNat i ++ z) := by
        simp [w, List.append_assoc]
      rw [hw]
      have hsle' : s ≤
          (Cslib.Kolmogorov.sdNat s ++ (Cslib.Kolmogorov.sdNat i ++ z)).length := by
        rw [← hw]
        exact hsle
      exact Cslib.Kolmogorov.SoI.parseCapped_sdNat_append hsle' _
    have hp2w : p2 (a, w) = (i, z) := by
      dsimp [p2]
      rw [hp1w]
      exact Cslib.Kolmogorov.SoI.parseCapped_sdNat_append hi z
    have hHw : H (a, w) = H₀ := by
      dsimp [H]
      rw [hp1w, hgH₀]
      rfl
    obtain ⟨v', hgFv'⟩ := hgFtotal
      ((a, s), (H₀, (i, z))) v hvlen hvS (by rfl)
    have hrel := hgFspec ((a, s), (H₀, (i, z))) v' hgFv'
    have hv'eq : v' = v := by
      by_contra hne
      exact (hseparates v' hrel.1 hrel.2.1 hne) (hrel.2.2.trans (by rfl))
    refine ⟨w, hbound, ?_⟩
    change (gF ((a, (p1 (a, w)).1),
      (H (a, w), ((p2 (a, w)).1, (p2 (a, w)).2)))).getD [] = v
    rw [hp1w, hHw, hp2w, hgFv']
    simpa using hv'eq

end Cslib.Kolmogorov

namespace Cslib.Kolmogorov.SoI

/-- The pairs `(u, v)` with `|u| = nx`, `|v| = ny` and `K^t(⟨u, v⟩) ≤ k`. -/
def pairSet (nx ny t k : ℕ) : Set (List Bool × List Bool) :=
  {p | p.1.length = nx ∧ p.2.length = ny ∧
    Cslib.Kolmogorov.timeBoundedAt t
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits p) ≤
      (k : ℕ∞)}

/-- The slice of `u`: the words `v` with `|v| = ny` and `K^t(⟨u, v⟩) ≤ k`. -/
def slice (ny t k : ℕ) (u : List Bool) : Set (List Bool) :=
  {v | v.length = ny ∧
    Cslib.Kolmogorov.timeBoundedAt t
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (u, v)) ≤
      (k : ℕ∞)}

/-- The pair set is finite. -/
theorem finite_pairSet (nx ny t k : ℕ) : (pairSet nx ny t k).Finite := by
  classical
  have hsub : pairSet nx ny t k ⊆
      {p : List Bool × List Bool | Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits p) ≤
        (k : ℕ∞)} := by
    intro p hp
    exact hp.2.2
  have hbound :
      {p : List Bool × List Bool | Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits p) ≤
        (k : ℕ∞)}.encard < 2 ^ (k + 1) :=
    Cslib.Kolmogorov.encard_setOf_timeBoundedAt_le_lt
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).injective
      t k
  apply Set.encard_lt_top_iff.mp
  exact lt_trans (lt_of_le_of_lt (Set.encard_mono hsub) hbound) (ENat.natCast_lt_top _)

/-- Every slice is finite. -/
theorem finite_slice (ny t k : ℕ) (u : List Bool) : (slice ny t k u).Finite := by
  apply (List.finite_length_eq Bool ny).subset
  intro v hv
  exact hv.1

/-- The pair set has fewer than `2^{k+1}` members. -/
theorem ncard_pairSet_lt (nx ny t k : ℕ) : (pairSet nx ny t k).ncard < 2 ^ (k + 1) := by
  classical
  have hsub : pairSet nx ny t k ⊆
      {p : List Bool × List Bool | Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits p) ≤
        (k : ℕ∞)} := by
    intro p hp
    exact hp.2.2
  have hbound :
      {p : List Bool × List Bool | Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits p) ≤
        (k : ℕ∞)}.encard < 2 ^ (k + 1) :=
    Cslib.Kolmogorov.encard_setOf_timeBoundedAt_le_lt
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits).injective
      t k
  have hencard : (pairSet nx ny t k).encard < 2 ^ (k + 1) :=
    (Set.encard_le_encard hsub).trans_lt hbound
  have hfinite : (pairSet nx ny t k).Finite := finite_pairSet nx ny t k
  rw [← hfinite.cast_ncard_eq] at hencard
  exact_mod_cast hencard

/-- The slices of distinct words of length `nx` together have at most as many members as the pair
set. -/
theorem sum_ncard_slice_le (nx ny t k : ℕ) (B : Finset (List Bool))
    (hB : ∀ u ∈ B, u.length = nx) :
    ∑ u ∈ B, (slice ny t k u).ncard ≤ (pairSet nx ny t k).ncard := by
  classical
  let hpairFinite : (pairSet nx ny t k).Finite := finite_pairSet nx ny t k
  let pairFin := hpairFinite.toFinset
  let chosenPairs := pairFin.filter fun p => p.1 ∈ B
  have hmaps : (chosenPairs : Set (List Bool × List Bool)).MapsTo Prod.fst B := by
    intro p hp
    change p ∈ chosenPairs at hp
    exact (Finset.mem_filter.mp hp).2
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := chosenPairs) (t := B) (f := Prod.fst) hmaps
  have hfiber (u : List Bool) (hu : u ∈ B) :
      (slice ny t k u).ncard ≤ (chosenPairs.filter fun p => p.1 = u).card := by
    rw [Set.ncard_eq_toFinset_card (slice ny t k u) (finite_slice ny t k u)]
    refine Finset.card_le_card_of_injOn (fun v => (u, v)) ?_ ?_
    · intro v hv
      have hv' : v ∈ slice ny t k u :=
        (finite_slice ny t k u).mem_toFinset.mp hv
      change v.length = ny ∧
        Cslib.Kolmogorov.timeBoundedAt t
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (u, v)) ≤ (k : ℕ∞) at hv'
      have hmem : (u, v) ∈ pairSet nx ny t k := ⟨hB u hu, hv'.1, hv'.2⟩
      have hpair : (u, v) ∈ pairFin := hpairFinite.mem_toFinset.mpr hmem
      have hchosen : (u, v) ∈ chosenPairs :=
        Finset.mem_filter.mpr ⟨hpair, hu⟩
      exact Finset.mem_filter.mpr ⟨hchosen, rfl⟩
    · intro v hv w hw hEq
      exact congrArg Prod.snd hEq
  calc
    ∑ u ∈ B, (slice ny t k u).ncard ≤
        ∑ u ∈ B, (chosenPairs.filter fun p => p.1 = u).card :=
      Finset.sum_le_sum fun u hu => hfiber u hu
    _ = chosenPairs.card := hcard.symm
    _ ≤ pairFin.card := Finset.card_filter_le _ _
    _ = (pairSet nx ny t k).ncard :=
      (Set.ncard_eq_toFinset_card (pairSet nx ny t k) hpairFinite).symm

/-- The covering test at level `m`: there are `m` seeds of affine hashes from `ny`-bit words to
`(m - 1)`-bit words such that every `(m - 1)`-bit word is the hash, under one of the seeds, of a
member of the slice of `u`. At `m = 0`, the index `0` uses the empty seed, and the test says that
the slice is nonempty. -/
def heavyTest (ny t k m : ℕ) (u : List Bool) : Prop :=
  ∃ H : List Bool, H.length = m * ((m - 1) * ny + (m - 1)) ∧
    ∀ z : List Bool, z.length = m - 1 →
      ∃ i ≤ m - 1, ∃ v : List Bool, v.length = ny ∧
        Cslib.Kolmogorov.timeBoundedAt t
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
            (u, v)) ≤
          (k : ℕ∞) ∧
        hashAt (m - 1) ny H i v = z

/-- The pairs `(P, u)` passing the covering test with the parameters of `P`. -/
def heavySet : Set (Params × List Bool) :=
  {q | heavyTest q.1.ny q.1.t q.1.k q.1.m q.2}

/-- Under `SAT ∈ P`, the covering test is decidable in polynomial time. -/
theorem heavySet_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    heavySet ∈
      Cslib.Complexity.P (Turing.MultiTapeTM.encProd Params.enc Turing.MultiTapeTM.encBits) := by
  classical
  let α₀ : Type := Params × List Bool
  let α₁ : Type := α₀ × List Bool
  let α₂ : Type := α₁ × List Bool
  let α₃ : Type := α₂ × ℕ
  let α₄ : Type := α₃ × List Bool
  let eb := Turing.MultiTapeTM.encBits
  let eu := Turing.MultiTapeTM.encUnary
  let e₀ : α₀ ↪ List Bool := Turing.MultiTapeTM.encProd Params.enc eb
  let e₁ : α₁ ↪ List Bool := Turing.MultiTapeTM.encProd e₀ eb
  let e₂ : α₂ ↪ List Bool := Turing.MultiTapeTM.encProd e₁ eb
  let e₃ : α₃ ↪ List Bool := Turing.MultiTapeTM.encProd e₂ eu
  let e₄ : α₄ ↪ List Bool := Turing.MultiTapeTM.encProd e₃ eb
  have hα₀₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α₁ => a.1) e₁ e₀ :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst e₀ eb
  have hα₁₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α₂ => a.1) e₂ e₁ :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst e₁ eb
  have hα₂₃ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α₃ => a.1) e₃ e₂ :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst e₂ eu
  have hα₃₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α₄ => a.1) e₄ e₃ :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst e₃ eb
  have hα₀₂ := hα₀₁.comp hα₁₂
  have hα₀₃ := hα₀₂.comp hα₂₃
  have hα₀₄ := hα₀₃.comp hα₃₄
  have hα₁₃ := hα₁₂.comp hα₂₃
  have hα₁₄ := hα₁₃.comp hα₃₄
  have hα₂₄ := hα₂₃.comp hα₃₄
  have hParams₀ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a : α₀ => a.1) e₀ Params.enc :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst Params.enc eb
  have hParams₁ := hParams₀.comp hα₀₁
  have hParams₂ := hParams₀.comp hα₀₂
  have hParams₃ := hParams₀.comp hα₀₃
  have hParams₄ := hParams₀.comp hα₀₄
  have hny₀ := Params.computableInPolyTime_ny.comp hParams₀
  have hm₀ := Params.computableInPolyTime_m.comp hParams₀
  have hm₁ := Params.computableInPolyTime_m.comp hParams₁
  have hm₂ := Params.computableInPolyTime_m.comp hParams₂
  have hny₃ := Params.computableInPolyTime_ny.comp hParams₃
  have hny₄ := Params.computableInPolyTime_ny.comp hParams₄
  have ht₄ := Params.computableInPolyTime_t.comp hParams₄
  have hk₄ := Params.computableInPolyTime_k.comp hParams₄
  have hm₄ := Params.computableInPolyTime_m.comp hParams₄
  have hmMinus₀ := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
    hm₀ (.const 1)
  have hmMinus₁ := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
    hm₁ (.const 1)
  have hmMinus₂ := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
    hm₂ (.const 1)
  have hmMinus₄ := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub'
    hm₄ (.const 1)
  have hInnerMul₀ := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
    (hmMinus₀.prod hny₀)
  have hInnerAdd₀ := Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
    (hInnerMul₀.prod hmMinus₀)
  have hLengthH₀ := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
    (hm₀.prod hInnerAdd₀)
  have hH₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₄ => q.1.1.1.2) e₄ eb := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd e₀ eb).comp hα₁₄
  have hz₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₄ => q.1.1.2) e₄ eb :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd e₁ eb).comp hα₂₄
  have hi₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₄ => q.1.2) e₄ eu :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd e₂ eu).comp hα₃₄
  have hu₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₄ => q.1.1.1.1.2) e₄ eb :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Params.enc eb).comp hα₀₄
  have hv₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₄ => q.2) e₄ eb :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd e₃ eb
  have hlenV₄ := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hv₄
  have hlenEq₄ := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hlenV₄ hny₄
  have hhash₄ := Cslib.Kolmogorov.SoI.computableInPolyTime_hashAt
    hmMinus₄ hny₄ hi₄ hH₄ hv₄
  have hhashEq₄ := Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hhash₄ hz₄
  have hpairIn : pairKSet ∈ Cslib.Complexity.P encPairK := pairKSet_mem_P h
  obtain ⟨fPair, hfPair, hPairSpec⟩ := Cslib.Complexity.mem_P.mp hpairIn
  let toPairK (q : α₄) : (ℕ × ℕ) × (List Bool × List Bool) :=
    ((q.1.1.1.1.1.t, q.1.1.1.1.1.k), (q.1.1.1.1.2, q.2))
  have htoPairK : Turing.MultiTapeTM.ComputableInPolyTime toPairK e₄ encPairK := by
    simpa only [toPairK, encPairK, Function.comp_apply] using
      (ht₄.prod hk₄).prod (hu₄.prod hv₄)
  let pairCheck (q : α₄) : Bool := fPair (toPairK q)
  have hpairCheck := hfPair.comp htoPairK
  have hPairSpec' (q : α₄) : toPairK q ∈ pairKSet ↔ pairCheck q = true := by
    simpa only [pairCheck] using hPairSpec (toPairK q)
  let check₄ (q : α₄) : Bool :=
    decide (q.2.length = q.1.1.1.1.1.ny) &&
      (pairCheck q && decide (Cslib.Kolmogorov.SoI.hashAt (q.1.1.1.1.1.m - 1)
        q.1.1.1.1.1.ny q.1.1.1.2 q.1.2 q.2 = q.1.1.2))
  have hsuffix₄ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₄ => pairCheck q &&
        decide (Cslib.Kolmogorov.SoI.hashAt (q.1.1.1.1.1.m - 1)
          q.1.1.1.1.1.ny q.1.1.1.2 q.1.2 q.2 = q.1.1.2)) e₄
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hpairCheck.prod hhashEq₄)
  have hcheck₄ : Turing.MultiTapeTM.ComputableInPolyTime check₄ e₄
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hlenEq₄.prod hsuffix₄)
  let B₄ : Set (α₃ × List Bool) := {q |
    q.2.length = q.1.1.1.1.1.ny ∧
      ((q.1.1.1.1.1.t, q.1.1.1.1.1.k), (q.1.1.1.1.2, q.2)) ∈ pairKSet ∧
      Cslib.Kolmogorov.SoI.hashAt (q.1.1.1.1.1.m - 1) q.1.1.1.1.1.ny
        q.1.1.1.2 q.1.2 q.2 = q.1.1.2}
  have hB₄ : B₄ ∈ Cslib.Complexity.P e₄ := by
    apply Cslib.Complexity.mem_P.mpr
    refine ⟨check₄, hcheck₄, ?_⟩
    intro q
    change (q.2.length = q.1.1.1.1.1.ny ∧
      (toPairK q ∈ pairKSet ∧
        Cslib.Kolmogorov.SoI.hashAt (q.1.1.1.1.1.m - 1)
          q.1.1.1.1.1.ny q.1.1.1.2 q.1.2 q.2 = q.1.1.2)) ↔ check₄ q = true
    constructor
    · rintro ⟨hLen, ⟨hPair, hHash⟩⟩
      simpa [check₄, hLen, hHash] using (hPairSpec' q).1 hPair
    · intro hc
      change decide (q.2.length = q.1.1.1.1.1.ny) &&
        (pairCheck q && decide (Cslib.Kolmogorov.SoI.hashAt
          (q.1.1.1.1.1.m - 1) q.1.1.1.1.1.ny q.1.1.1.2 q.1.2 q.2 = q.1.1.2)) = true at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hLen, hPair, hHash⟩
      exact ⟨hLen, ⟨(hPairSpec' q).2 hPair, hHash⟩⟩
  let A₄ : Set α₃ := {q | ∃ v, v.length ≤ q.1.1.1.1.ny ∧ (q, v) ∈ B₄}
  have hA₄ : A₄ ∈ Cslib.Complexity.P e₃ := by
    simpa [A₄, eb, Turing.MultiTapeTM.encBits_apply] using
      Cslib.Complexity.mem_P_exists_of_SAT_mem_P h
        Turing.MultiTapeTM.Decoder.bits hB₄
        (ℓ := fun q : α₃ => q.1.1.1.1.ny) hny₃
  let A₃ : Set α₂ := {q | ∃ i, i ≤ q.1.1.1.m - 1 ∧ (q, i) ∈ A₄}
  have hA₃ : A₃ ∈ Cslib.Complexity.P e₂ := by
    simpa [A₃, eu, Turing.MultiTapeTM.encUnary_apply, List.length_replicate] using
      Cslib.Complexity.mem_P_exists_of_SAT_mem_P h
        Turing.MultiTapeTM.Decoder.unary hA₄
        (ℓ := fun q : α₂ => q.1.1.1.m - 1) hmMinus₂
  obtain ⟨f₃, hf₃, hA₃Spec⟩ := Cslib.Complexity.mem_P.mp hA₃
  have hlenZ₂ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₂ => q.2.length) e₂ eu :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd e₁ eb)
  have hguard₂ := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq hlenZ₂ hmMinus₂
  let guard₂ (q : α₂) : Bool := decide (q.2.length = q.1.1.1.m - 1)
  let check₂ (q : α₂) : Bool := (!guard₂ q) || f₃ q
  have hcheck₂ : Turing.MultiTapeTM.ComputableInPolyTime check₂ e₂
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_or.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.bool_not.comp hguard₂).prod hf₃)
  let B₂ : Set α₂ := {q | q.2.length = q.1.1.1.m - 1 → q ∈ A₃}
  have hB₂Spec (q : α₂) : q ∈ B₂ ↔ check₂ q = true := by
    by_cases hEq : q.2.length = q.1.1.1.m - 1
    · simp [B₂, check₂, guard₂, hEq, hA₃Spec]
    · simp [B₂, check₂, guard₂, hEq]
  have hB₂ : B₂ ∈ Cslib.Complexity.P e₂ := by
    exact Cslib.Complexity.mem_P.mpr ⟨check₂, hcheck₂, hB₂Spec⟩
  let A₂ : Set α₁ := {w | ∀ z, z.length ≤ w.1.1.m - 1 → (w, z) ∈ B₂}
  have hA₂ : A₂ ∈ Cslib.Complexity.P e₁ := by
    simpa [A₂, eb, Turing.MultiTapeTM.encBits_apply] using
      Cslib.Complexity.mem_P_forall_of_SAT_mem_P h
        Turing.MultiTapeTM.Decoder.bits hB₂
        (ℓ := fun w : α₁ => w.1.1.m - 1) hmMinus₁
  obtain ⟨f₂, hf₂, hA₂Spec⟩ := Cslib.Complexity.mem_P.mp hA₂
  have hlenH₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : α₁ => q.2.length) e₁ eu :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd e₀ eb)
  have hLengthH₁ := hLengthH₀.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.fst e₀ eb)
  have hlenEqH₁ := Turing.MultiTapeTM.ComputableInPolyTime.unary_decide_eq
    hlenH₁ hLengthH₁
  let check₁ (q : α₁) : Bool :=
    decide (q.2.length = q.1.1.m * ((q.1.1.m - 1) * q.1.1.ny + (q.1.1.m - 1))) && f₂ q
  have hcheck₁ : Turing.MultiTapeTM.ComputableInPolyTime check₁ e₁
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp (hlenEqH₁.prod hf₂)
  let B₁ : Set α₁ := {q |
    q.2.length = q.1.1.m * ((q.1.1.m - 1) * q.1.1.ny + (q.1.1.m - 1)) ∧ q ∈ A₂}
  have hB₁Spec (q : α₁) : q ∈ B₁ ↔ check₁ q = true := by
    simp [B₁, check₁, hA₂Spec]
  have hB₁ : B₁ ∈ Cslib.Complexity.P e₁ := by
    exact Cslib.Complexity.mem_P.mpr ⟨check₁, hcheck₁, hB₁Spec⟩
  let A₁ : Set α₀ := {x | ∃ H, H.length ≤
    x.1.m * ((x.1.m - 1) * x.1.ny + (x.1.m - 1)) ∧ (x, H) ∈ B₁}
  have hA₁ : A₁ ∈ Cslib.Complexity.P e₀ := by
    simpa [A₁, eb, Turing.MultiTapeTM.encBits_apply] using
      Cslib.Complexity.mem_P_exists_of_SAT_mem_P h
        Turing.MultiTapeTM.Decoder.bits hB₁
        (ℓ := fun x : α₀ => x.1.m * ((x.1.m - 1) * x.1.ny + (x.1.m - 1)))
        hLengthH₀
  have hA₁_eq : A₁ = heavySet := by
    ext x
    constructor
    · intro hx
      change ∃ H, H.length ≤
        x.1.m * ((x.1.m - 1) * x.1.ny + (x.1.m - 1)) ∧ (x, H) ∈ B₁ at hx
      obtain ⟨H, _, hB₁mem⟩ := hx
      change H.length =
        x.1.m * ((x.1.m - 1) * x.1.ny + (x.1.m - 1)) ∧ (x, H) ∈ A₂ at hB₁mem
      change heavyTest x.1.ny x.1.t x.1.k x.1.m x.2
      refine ⟨H, hB₁mem.1, ?_⟩
      have hA₂mem : (x, H) ∈ A₂ := hB₁mem.2
      change ∀ z, z.length ≤ x.1.m - 1 → ((x, H), z) ∈ B₂ at hA₂mem
      intro z hz
      have hzle : z.length ≤ x.1.m - 1 := by omega
      have hB₂mem := hA₂mem z hzle
      change z.length = x.1.m - 1 → ((x, H), z) ∈ A₃ at hB₂mem
      have hA₃mem := hB₂mem hz
      change ∃ i, i ≤ x.1.m - 1 ∧ (((x, H), z), i) ∈ A₄ at hA₃mem
      obtain ⟨i, hi, hA₄mem⟩ := hA₃mem
      change ∃ v, v.length ≤ x.1.ny ∧ ((((x, H), z), i), v) ∈ B₄ at hA₄mem
      obtain ⟨v, _, hB₄mem⟩ := hA₄mem
      change v.length = x.1.ny ∧
        ((x.1.t, x.1.k), (x.2, v)) ∈ pairKSet ∧
        Cslib.Kolmogorov.SoI.hashAt (x.1.m - 1) x.1.ny H i v = z at hB₄mem
      exact ⟨i, hi, v, hB₄mem.1, hB₄mem.2.1, hB₄mem.2.2⟩
    · intro hx
      change heavyTest x.1.ny x.1.t x.1.k x.1.m x.2 at hx
      obtain ⟨H, hHlen, hAll⟩ := hx
      change ∃ H, H.length ≤
        x.1.m * ((x.1.m - 1) * x.1.ny + (x.1.m - 1)) ∧ (x, H) ∈ B₁
      refine ⟨H, ?_, ?_⟩
      · rw [hHlen]
      · change H.length =
          x.1.m * ((x.1.m - 1) * x.1.ny + (x.1.m - 1)) ∧ (x, H) ∈ A₂
        refine ⟨hHlen, ?_⟩
        change ∀ z, z.length ≤ x.1.m - 1 → ((x, H), z) ∈ B₂
        intro z hzle
        change z.length = x.1.m - 1 → ((x, H), z) ∈ A₃
        intro hz
        obtain ⟨i, hi, v, hv, hpk, hhash⟩ := hAll z hz
        change ∃ i, i ≤ x.1.m - 1 ∧ (((x, H), z), i) ∈ A₄
        refine ⟨i, hi, ?_⟩
        change ∃ v, v.length ≤ x.1.ny ∧ ((((x, H), z), i), v) ∈ B₄
        refine ⟨v, Nat.le_of_eq hv, ?_⟩
        change v.length = x.1.ny ∧
          ((x.1.t, x.1.k), (x.2, v)) ∈ pairKSet ∧
          Cslib.Kolmogorov.SoI.hashAt (x.1.m - 1) x.1.ny H i v = z
        exact ⟨hv, hpk, hhash⟩
  rw [← hA₁_eq]
  exact hA₁

/-- Completeness of the covering test: a slice with at least `2^m` members passes the test at
level `m`. -/
theorem heavyTest_of_le {ny t k m : ℕ} {u : List Bool}
    (hm : 2 ^ m ≤ (slice ny t k u).ncard) : heavyTest ny t k m u := by
  classical
  by_cases hm0 : m = 0
  · subst m
    have hne : (slice ny t k u).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by
        intro hzero
        simp [hzero] at hm)
    obtain ⟨v, hv⟩ := hne
    change v.length = ny ∧
      Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (u, v)) ≤ (k : ℕ∞) at hv
    refine ⟨[], by simp, ?_⟩
    intro z hz
    have hz0 : z = [] := List.eq_nil_of_length_eq_zero (by simpa using hz)
    subst z
    refine ⟨0, by omega, v, hv.1, hv.2, ?_⟩
    have hlen : (hashAt 0 ny [] 0 v).length = 0 := by
      simp
    exact List.eq_nil_of_length_eq_zero hlen
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    let S : Finset (Cslib.BitString ny) :=
      Finset.univ.filter fun w => List.ofFn w ∈ slice ny t k u
    have hcard : (slice ny t k u).ncard = S.card := by
      simpa [S, slice] using
        (ncard_setOf_length_eq ny (fun v : List Bool => v ∈ slice ny t k u))
    have hYcard : Fintype.card (Cslib.BitString (m - 1)) = 2 ^ (m - 1) :=
      Cslib.BitString.card
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      calc
        2 * 2 ^ (m - 1) = 2 ^ (m - 1) * 2 := by omega
        _ = 2 ^ ((m - 1) + 1) := by rw [pow_succ]
        _ = 2 ^ m := by congr 1; omega
    have hS : 2 * Fintype.card (Cslib.BitString (m - 1)) ≤ S.card := by
      rw [hYcard, hpow, ← hcard]
      exact hm
    have hp : Fintype.card (Cslib.BitString (m - 1)) < 2 ^ m := by
      rw [hYcard]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    let hash : ((Fin (m - 1) → Cslib.BitString ny) × Cslib.BitString (m - 1)) →
        Cslib.BitString ny → Cslib.BitString (m - 1) :=
      Cslib.BitString.LinearHash.affineHash
    have hhash : Cslib.Probability.IsPairwiseIndependentHash hash := by
      exact Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash (m - 1) ny
    obtain ⟨seeds, hcover⟩ :=
      Cslib.Probability.IsPairwiseIndependentHash.exists_covers_of_card hhash hS hp
    obtain ⟨H, hHlen, hHhash⟩ := exists_hashWord (k := m - 1) (len := ny) (p := m) seeds
    refine ⟨H, hHlen, ?_⟩
    intro z hz
    let y : Cslib.BitString (m - 1) := Cslib.BitString.ofList (m - 1) z
    have hy : List.ofFn y = z :=
      Cslib.BitString.ofFn_ofList (by simpa using hz)
    obtain ⟨i, hi⟩ := hcover y
    obtain ⟨w, hwS, hwy⟩ := Finset.mem_image.mp hi
    have hwSlice : List.ofFn w ∈ slice ny t k u := (Finset.mem_filter.mp hwS).2
    change (List.ofFn w).length = ny ∧
      Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (u, List.ofFn w)) ≤ (k : ℕ∞) at hwSlice
    have hhashAt : hashAt (m - 1) ny H i.val (List.ofFn w) = z := by
      calc
        hashAt (m - 1) ny H i.val (List.ofFn w) =
            List.ofFn (Cslib.BitString.LinearHash.affineHash (seeds i) w) := hHhash i w
        _ = List.ofFn y := congrArg List.ofFn hwy
        _ = z := hy
    refine ⟨i.val, by omega, List.ofFn w, hwSlice.1, hwSlice.2, hhashAt⟩

/-- Soundness of the covering test: if the test at level `m` passes for `u`, then the slice of `u`
has at least `2^m / (2 (m + 1))` members. -/
theorem le_of_heavyTest {ny t k m : ℕ} {u : List Bool}
    (h : heavyTest ny t k m u) : 2 ^ m ≤ 2 * (m + 1) * (slice ny t k u).ncard := by
  classical
  by_cases hm : m = 0
  · subst m
    rcases h with ⟨H, hH, hcover⟩
    obtain ⟨i, hi, v, hvlen, hvK, hhash⟩ := hcover [] (by simp)
    have hv : v ∈ slice ny t k u := ⟨hvlen, hvK⟩
    have hpos : 0 < (slice ny t k u).ncard :=
      (Set.ncard_pos (finite_slice ny t k u)).2 ⟨v, hv⟩
    simp only [pow_zero, zero_add, Nat.reduceMul]
    omega
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rcases h with ⟨H, hH, hcover⟩
    let S : Finset (Cslib.BitString ny) :=
      Finset.univ.filter fun w => List.ofFn w ∈ slice ny t k u
    let Q : List Bool → Prop := fun v =>
      Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          Turing.MultiTapeTM.encBits (u, v)) ≤ (k : ℕ∞)
    let seeds : Fin m → (Fin (m - 1) → Cslib.BitString ny) × Cslib.BitString (m - 1) :=
      fun i => Cslib.BitString.LinearHash.unpackAffineSeed (m - 1) ny
        (Cslib.BitString.listRow ((m - 1) * ny + (m - 1)) i.val H)
    have hcovered : Cslib.Probability.Covers
        (Cslib.BitString.LinearHash.affineHash (k := m - 1) (n := ny)) S seeds := by
      intro y
      obtain ⟨i, hi, v, hvlen, hvK, hhash⟩ := hcover (List.ofFn y) (by simp)
      have hi' : i < m := by omega
      let i' : Fin m := ⟨i, hi'⟩
      let w : Cslib.BitString ny := Cslib.BitString.ofList ny v
      have hw : List.ofFn w = v := Cslib.BitString.ofFn_ofList hvlen
      have hwmem : w ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hw]
        exact ⟨hvlen, hvK⟩
      have hhash' : hashAt (m - 1) ny H i (List.ofFn w) = List.ofFn y := by
        simpa [hw] using hhash
      have hbits : Cslib.BitString.LinearHash.affineHash (seeds i') w = y := by
        apply List.ofFn_injective
        simpa only [hashAt_ofFn, seeds, i', Fin.val_mk] using hhash'
      exact ⟨i', Finset.mem_image.mpr ⟨w, hwmem, hbits⟩⟩
    have hS_card : S.card = (slice ny t k u).ncard := by
      change S.card = {v : List Bool | v.length = ny ∧ Q v}.ncard
      rw [ncard_setOf_length_eq ny Q]
      simp [S, Q, slice]
    have hcard : 2 ^ (m - 1) ≤ m * S.card := by
      calc
        2 ^ (m - 1) = Fintype.card (Cslib.BitString (m - 1)) :=
          (Cslib.BitString.card (n := m - 1)).symm
        _ ≤ m * S.card := hcovered.card_le_mul
    have hsliceCard : 2 ^ (m - 1) ≤ m * (slice ny t k u).ncard := by
      simpa [hS_card] using hcard
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      calc
        2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (m - 1) := by rw [pow_succ']
    calc
      2 ^ m = 2 * 2 ^ (m - 1) := hpow
      _ ≤ 2 * (m * (slice ny t k u).ncard) := Nat.mul_le_mul_left 2 hsliceCard
      _ ≤ 2 * ((m + 1) * (slice ny t k u).ncard) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ m))
      _ = 2 * (m + 1) * (slice ny t k u).ncard := by rw [Nat.mul_assoc]

/-- Fewer than `(m + 1) 2^{k+2} / 2^m` words of length `nx` pass the covering test at level
`m`. -/
theorem ncard_heavy_mul_lt (nx ny t k m : ℕ) :
    {u : List Bool | u.length = nx ∧ heavyTest ny t k m u}.ncard * 2 ^ m <
      (m + 1) * 2 ^ (k + 2) := by
  classical
  let S : Set (List Bool) := {u | u.length = nx ∧ heavyTest ny t k m u}
  have hSfin : S.Finite := finite_setOf_length_eq nx fun u => heavyTest ny t k m u
  let B : Finset (List Bool) := hSfin.toFinset
  have hcard : S.ncard = B.card := Set.ncard_eq_toFinset_card S hSfin
  have hBlen : ∀ u ∈ B, u.length = nx := by
    intro u hu
    have huS : u ∈ S := by simpa [B] using hu
    exact huS.1
  have hsum : (∑ u ∈ B, 2 ^ m) ≤
      ∑ u ∈ B, 2 * (m + 1) * (slice ny t k u).ncard := by
    apply Finset.sum_le_sum
    intro u hu
    have huS : u ∈ S := by simpa [B] using hu
    exact le_of_heavyTest huS.2
  have hsum_const : (∑ u ∈ B, 2 ^ m) = B.card * 2 ^ m :=
    Finset.sum_const_nat fun _ _ => rfl
  have hsum_slices :
      (∑ u ∈ B, (slice ny t k u).ncard) ≤ (pairSet nx ny t k).ncard :=
    sum_ncard_slice_le nx ny t k B hBlen
  have hscaled :
      2 * (m + 1) * (∑ u ∈ B, (slice ny t k u).ncard) ≤
        2 * (m + 1) * (pairSet nx ny t k).ncard :=
    Nat.mul_le_mul_left _ hsum_slices
  have hstrict :
      2 * (m + 1) * (pairSet nx ny t k).ncard < 2 * (m + 1) * 2 ^ (k + 1) :=
    Nat.mul_lt_mul_of_pos_left (ncard_pairSet_lt nx ny t k) (by positivity)
  change S.ncard * 2 ^ m < (m + 1) * 2 ^ (k + 2)
  calc
    S.ncard * 2 ^ m = B.card * 2 ^ m := by rw [hcard]
    _ = ∑ u ∈ B, 2 ^ m := hsum_const.symm
    _ ≤ ∑ u ∈ B, 2 * (m + 1) * (slice ny t k u).ncard := hsum
    _ = 2 * (m + 1) * ∑ u ∈ B, (slice ny t k u).ncard := by rw [Finset.mul_sum]
    _ ≤ 2 * (m + 1) * (pairSet nx ny t k).ncard := hscaled
    _ < 2 * (m + 1) * 2 ^ (k + 1) := hstrict
    _ = (m + 1) * 2 ^ (k + 2) := by rw [pow_succ]; ring

/-- The pair-complexity predicate forms a polynomial-time family over `(x, Params)`, and its
`ny` parameter is polynomial-time computable. -/
private theorem pairKSet_family_mem_P_and_ny_polytime
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    {z : (List Bool × Params) × List Bool |
        ((z.1.2.t, z.1.2.k), (z.1.1, z.2)) ∈ pairKSet} ∈
      Cslib.Complexity.P
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
          Turing.MultiTapeTM.encBits) ∧
    Turing.MultiTapeTM.ComputableInPolyTime (fun a : List Bool × Params => a.2.ny)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
      Turing.MultiTapeTM.encUnary := by
  constructor
  · let f : (List Bool × Params) × List Bool → ((ℕ × ℕ) × (List Bool × List Bool)) :=
      fun z => ((z.1.2.t, z.1.2.k), (z.1.1, z.2))
    have hf : Turing.MultiTapeTM.ComputableInPolyTime f
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
          Turing.MultiTapeTM.encBits) encPairK := by
      have hP : Turing.MultiTapeTM.ComputableInPolyTime
          (fun z : (List Bool × Params) × List Bool => z.1.2)
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
            Turing.MultiTapeTM.encBits) Params.enc :=
        (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
      have hparams : Turing.MultiTapeTM.ComputableInPolyTime
          (fun z : (List Bool × Params) × List Bool => (z.1.2.t, z.1.2.k))
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
            Turing.MultiTapeTM.encBits)
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :=
        (Params.computableInPolyTime_t.comp hP).prod
          (Params.computableInPolyTime_k.comp hP)
      have hu : Turing.MultiTapeTM.ComputableInPolyTime
          (fun z : (List Bool × Params) × List Bool => z.1.1)
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
            Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits :=
        (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
          (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
      have hv : Turing.MultiTapeTM.ComputableInPolyTime
          (fun z : (List Bool × Params) × List Bool => z.2)
          (Turing.MultiTapeTM.encProd
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
            Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits :=
        Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
      exact (hparams.prod (hu.prod hv))
    have hred : Cslib.Complexity.PolyTimeReducible
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
          Turing.MultiTapeTM.encBits)
        encPairK
        {z : (List Bool × Params) × List Bool |
          ((z.1.2.t, z.1.2.k), (z.1.1, z.2)) ∈ pairKSet}
        pairKSet := by
      exact ⟨f, hf, fun _ => Iff.rfl⟩
    exact hred.mem_P (pairKSet_mem_P h)
  · exact Params.computableInPolyTime_ny.comp
      (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits Params.enc)

/-- Parsing two self-delimiting headers and applying a polynomial-time family decoder is
polynomial-time. -/
private theorem condTimeBoundedAt_snd_decoder_polytime
    {D : (List Bool × Params) × List Bool → List Bool}
    (hD : Turing.MultiTapeTM.ComputableInPolyTime D
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
        Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool =>
        let p₁ := parseCapped z.1.1 z.1.2
        let p₂ := parseCapped (2 * z.1.1) p₁.2
        D ((z.2, Params.mk 0 p₁.1 z.1.1 p₂.1 0), p₂.2))
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  let E := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits
  let p₁ : (ℕ × List Bool) × List Bool → ℕ × List Bool := fun z =>
    parseCapped z.1.1 z.1.2
  have hp₁ : Turing.MultiTapeTM.ComputableInPolyTime p₁ E
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_parseCapped.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hT : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => z.1.1) E Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hmul : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => 2 * z.1.1) E Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const 2).prod hT)
  let p₂ : (ℕ × List Bool) × List Bool → ℕ × List Bool := fun z =>
    parseCapped (2 * z.1.1) (p₁ z).2
  have hp₂ : Turing.MultiTapeTM.ComputableInPolyTime p₂ E
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) :=
    computableInPolyTime_parseCapped.comp
      (hmul.prod ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hp₁))
  have hTuple : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool =>
        (0, (p₁ z).1, z.1.1, (p₂ z).1, 0)) E
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
              Turing.MultiTapeTM.encUnary)))) := by
    have hp₁num := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hp₁
    have hzero : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : (ℕ × List Bool) × List Bool => 0) E Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const 0
    have hp₂zero := ((Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hp₂).prod
      hzero
    have htail := hp₁num.prod (hT.prod hp₂zero)
    exact hzero.prod htail
  have hparams : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => Params.mk 0 (p₁ z).1 z.1.1 (p₂ z).1 0)
      E Params.enc := by
    convert Params.computableInPolyTime_mk.comp hTuple using 1
    funext z
    rfl
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => z.2) E Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hrest : Turing.MultiTapeTM.ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => (p₂ z).2) E Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hp₂
  change Turing.MultiTapeTM.ComputableInPolyTime
    (fun z : (ℕ × List Bool) × List Bool =>
      D ((z.2, Params.mk 0 (parseCapped z.1.1 z.1.2).1 z.1.1
        (parseCapped (2 * z.1.1) (parseCapped z.1.1 z.1.2).2).1 0),
        (parseCapped (2 * z.1.1) (parseCapped z.1.1 z.1.2).2).2)) E
    Turing.MultiTapeTM.encBits
  exact hD.comp ((hx.prod hparams).prod hrest)

/-- Under `SAT ∈ P`, describing `y` given `x`: if `|x| + |y| ≤ t`, `k ≤ 2t`, `r ≤ k`,
`K^t(⟨x, y⟩) ≤ k` and the slice of `x` has at most `2^{r+1}` members, then `K^{q(t)}(y | x)` is at
most `r + 1 + 2 |sdNat (r + 1)| + 1 + |sdNat |y|| + |sdNat k| + 2 size t + c`. -/
theorem exists_condTimeBoundedAt_snd_le
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t k r : ℕ),
      x.length + y.length ≤ t → k ≤ 2 * t → r ≤ k →
      Cslib.Kolmogorov.timeBoundedAt t
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, y)) ≤
        (k : ℕ∞) →
      (slice y.length t k x).ncard ≤ 2 ^ (r + 1) →
      Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤
        ((r + 1 + 2 * (Cslib.Kolmogorov.sdNat (r + 1)).length + 1 +
          (Cslib.Kolmogorov.sdNat y.length).length + (Cslib.Kolmogorov.sdNat k).length +
          2 * Nat.size t + c : ℕ) : ℕ∞) := by
  classical
  let S_y : Set ((List Bool × Params) × List Bool) :=
    {z | ((z.1.2.t, z.1.2.k), (z.1.1, z.2)) ∈ pairKSet}
  obtain ⟨hS, hlen⟩ :=
    pairKSet_family_mem_P_and_ny_polytime h
  have hS' : S_y ∈ Cslib.Complexity.P
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Params.enc)
        Turing.MultiTapeTM.encBits) := by
    exact hS
  obtain ⟨D, hD, hcompress⟩ :=
    Cslib.Kolmogorov.exists_compression_of_SAT_mem_P h hS' hlen
  let G : (ℕ × List Bool) × List Bool → List Bool := fun z =>
    let p₁ := parseCapped z.1.1 z.1.2
    let p₂ := parseCapped (2 * z.1.1) p₁.2
    D ((z.2, Params.mk 0 p₁.1 z.1.1 p₂.1 0), p₂.2)
  have hG := condTimeBoundedAt_snd_decoder_polytime hD
  obtain ⟨q₀, c₀, htime⟩ :=
    Cslib.Kolmogorov.exists_condTimeBoundedAt_le_of_unaryParam hG
  refine ⟨q₀.comp (25 * Polynomial.X + 12), c₀ + 1, ?_⟩
  intro x y t k r hxy hkt hr hk hsmall
  let a : List Bool × Params := (x, Params.mk 0 y.length t k 0)
  have hsliceEq :
      {v : List Bool | v.length = a.2.ny ∧ (a, v) ∈ S_y} = slice y.length t k x := by
    ext v
    simp [S_y, a, slice, pairKSet]
  have hya : (a, y) ∈ S_y := by
    change ((a.2.t, a.2.k), (a.1, y)) ∈ pairKSet
    simpa [a, pairKSet] using hk
  have hsize : {v : List Bool | v.length = a.2.ny ∧ (a, v) ∈ S_y}.ncard ≤ 2 ^ (r + 1) := by
    rw [hsliceEq]
    exact hsmall
  obtain ⟨w₁, hw₁, hdecode⟩ := hcompress a (r + 1) y (by simp [a]) hya hsize
  let w := Cslib.Kolmogorov.sdNat y.length ++
    (Cslib.Kolmogorov.sdNat k ++ w₁)
  have hGw : G ((t, w), x) = y := by
    dsimp [G]
    rw [parseCapped_sdNat_append (by omega : y.length ≤ t)
      (Cslib.Kolmogorov.sdNat k ++ w₁)]
    rw [parseCapped_sdNat_append (by omega : k ≤ 2 * t) w₁]
    simpa [a] using hdecode
  have hylen : y.length ≤ t := by omega
  have hxlen : x.length ≤ t := by omega
  have hrplus : r + 1 ≤ 2 * t + 1 := by omega
  have hwY : (Cslib.Kolmogorov.sdNat y.length).length ≤ 3 * t + 1 := by
    calc
      _ ≤ 3 * y.length + 1 := length_sdNat_le_three_mul _
      _ ≤ 3 * t + 1 := by omega
  have hwK : (Cslib.Kolmogorov.sdNat k).length ≤ 6 * t + 1 := by
    calc
      _ ≤ 3 * k + 1 := length_sdNat_le_three_mul _
      _ ≤ 6 * t + 1 := by omega
  have hwR : (Cslib.Kolmogorov.sdNat (r + 1)).length ≤ 6 * t + 4 := by
    calc
      _ ≤ 3 * (r + 1) + 1 := length_sdNat_le_three_mul _
      _ ≤ 6 * t + 4 := by omega
  have hwlen : w.length ≤ 23 * t + 12 := by
    dsimp [w]
    simp only [List.length_append]
    omega
  have harg : t + w.length + x.length ≤ 25 * t + 12 := by omega
  have hclock : q₀.eval (t + w.length + x.length) ≤
      (q₀.comp (25 * Polynomial.X + 12)).eval t := by
    calc
      q₀.eval (t + w.length + x.length) ≤ q₀.eval (25 * t + 12) :=
        q₀.monotone_eval harg
      _ = (q₀.comp (25 * Polynomial.X + 12)).eval t := by
        rw [Polynomial.eval_comp]
        simp
  have htime' :
      Cslib.Kolmogorov.condTimeBoundedAt (q₀.eval (t + w.length + x.length))
        (G ((t, w), x)) x ≤
      ((2 * Nat.size t + 1 + w.length + c₀ : ℕ) : ℕ∞) := htime t w x
  rw [hGw] at htime'
  have hlength : 2 * Nat.size t + 1 + w.length + c₀ ≤
      r + 1 + 2 * (Cslib.Kolmogorov.sdNat (r + 1)).length + 1 +
        (Cslib.Kolmogorov.sdNat y.length).length +
        (Cslib.Kolmogorov.sdNat k).length + 2 * Nat.size t + (c₀ + 1) := by
    dsimp [w]
    simp only [List.length_append]
    omega
  exact (Cslib.Kolmogorov.condTimeBoundedAt_anti hclock).trans
    (htime'.trans (by exact_mod_cast hlength))

private def exists_timeBoundedAt_fst_le_decoder
    (D : Params × List Bool → List Bool) (p : ℕ × List Bool) : List Bool :=
  let p₁ := parseCapped p.1 p.2
  let p₂ := parseCapped p.1 p₁.2
  let p₃ := parseCapped (2 * p.1) p₂.2
  let p₄ := parseCapped (2 * p.1) p₃.2
  D (⟨p₁.1, p₂.1, p.1, p₃.1, p₄.1⟩, p₄.2)

/-- The decoder that reads four numeric headers is polynomial-time and recovers the intended
parameter record on valid self-delimiting descriptions. -/
private theorem timeBoundedAt_fst_decoder_polytime
    {D : Params × List Bool → List Bool}
    (hD : Turing.MultiTapeTM.ComputableInPolyTime D
      (Turing.MultiTapeTM.encProd Params.enc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime (exists_timeBoundedAt_fst_le_decoder D)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits ∧
    (∀ (T nx ny k r : ℕ) (w₁ : List Bool), nx ≤ T → ny ≤ T → k ≤ 2 * T → r ≤ 2 * T →
      exists_timeBoundedAt_fst_le_decoder D
        (T, Cslib.Kolmogorov.sdNat nx ++ Cslib.Kolmogorov.sdNat ny ++
          Cslib.Kolmogorov.sdNat k ++ Cslib.Kolmogorov.sdNat r ++ w₁) =
        D (⟨nx, ny, T, k, r⟩, w₁)) := by
  constructor
  · let hInput := Turing.MultiTapeTM.ComputableInPolyTime.id'
      (encIn := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    let hP₁ := computableInPolyTime_parseCapped.comp hInput
    let hP₁tail := (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hP₁
    let hP₂ := computableInPolyTime_parseCapped.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).prod hP₁tail)
    let hT : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ℕ × List Bool => p.1)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
    let hTwoT : Turing.MultiTapeTM.ComputableInPolyTime
        (fun p : ℕ × List Bool => 2 * p.1)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary :=
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp (hT.prod hT)).of_enc_eq
        (fun _ => by simp [two_mul])
    let hP₃ := computableInPolyTime_parseCapped.comp
      (hTwoT.prod ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hP₂))
    let hP₄ := computableInPolyTime_parseCapped.comp
      (hTwoT.prod ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hP₃))
    let ha := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hP₁
    let hb := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hP₂
    let ht := hT
    let hk := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hP₃
    let hr := (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hP₄
    let hTuple := ha.prod (hb.prod (ht.prod (hk.prod hr)))
    let hParams := Params.computableInPolyTime_mk.comp hTuple
    exact hD.comp (hParams.prod ((Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hP₄))
  · intro T nx ny k r w₁ hnx hny hk hr
    simp [exists_timeBoundedAt_fst_le_decoder, parseCapped_sdNat_append,
      List.append_assoc, hnx, hny, hk, hr]

/-- The number of length-`|x|` words passing the level-`r` heavy test is at most
`2^(k + 2 - r + size (r + 1))`. -/
private theorem heavyTest_card_le_pow
    {x y : List Bool} {t k r : ℕ}
    (_hk : k ≤ 2 * t) (hr : r ≤ k)
    (_hm : 2 ^ r ≤ (slice y.length t k x).ncard) :
    {u : List Bool | u.length = x.length ∧ heavyTest y.length t k r u}.ncard ≤
      2 ^ (k + 2 - r + Nat.size (r + 1)) := by
  let s₂ := k + 2 - r + Nat.size (r + 1)
  have hHeavy := ncard_heavy_mul_lt x.length y.length t k r
  have hSize : r + 1 < 2 ^ Nat.size (r + 1) := Nat.lt_size_self (r + 1)
  have hProd : (r + 1) * 2 ^ (k + 2) < 2 ^ s₂ * 2 ^ r := by
    calc
      (r + 1) * 2 ^ (k + 2) < 2 ^ Nat.size (r + 1) * 2 ^ (k + 2) :=
        Nat.mul_lt_mul_of_pos_right hSize (by positivity)
      _ = 2 ^ s₂ * 2 ^ r := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        dsimp [s₂]
        omega
  have hmul :
      {u : List Bool | u.length = x.length ∧ heavyTest y.length t k r u}.ncard * 2 ^ r <
        2 ^ s₂ * 2 ^ r := lt_trans hHeavy hProd
  have hlt := (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ r)).mp hmul
  have hlt' :
      {u : List Bool | u.length = x.length ∧ heavyTest y.length t k r u}.ncard <
        2 ^ (k + 2 - r + Nat.size (r + 1)) := by
    simpa [s₂] using hlt
  exact Nat.le_of_lt hlt'

/-- Compression describes `x` among the words whose slice passes the covering test, using the
cardinality bound for that family. -/
private theorem exists_heavyTest_compression
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    ∃ D : Params × List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime D
        (Turing.MultiTapeTM.encProd Params.enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBits ∧
      ∀ (x y : List Bool) (t k r : ℕ), k ≤ 2 * t → r ≤ k →
        2 ^ r ≤ (slice y.length t k x).ncard →
        ∃ w₁ : List Bool,
          w₁.length ≤ k + 2 - r + Nat.size (r + 1) +
            2 * (Cslib.Kolmogorov.sdNat (k + 2 - r + Nat.size (r + 1))).length + 1 ∧
          D (⟨x.length, y.length, t, k, r⟩, w₁) = x := by
  obtain ⟨D, hD, hcomp⟩ := Cslib.Kolmogorov.exists_compression_of_SAT_mem_P h
    (heavySet_mem_P h) Params.computableInPolyTime_nx
  refine ⟨D, hD, ?_⟩
  intro x y t k r hk hr hm
  let P : Params := ⟨x.length, y.length, t, k, r⟩
  have hcard := heavyTest_card_le_pow hk hr hm
  have hmem : (P, x) ∈ heavySet := by
    change heavyTest y.length t k r x
    exact heavyTest_of_le hm
  obtain ⟨w₁, hw₁, hdecode⟩ := hcomp P (k + 2 - r + Nat.size (r + 1)) x rfl hmem hcard
  exact ⟨w₁, hw₁, by simpa [P] using hdecode⟩

/-- Under `SAT ∈ P`, describing `x`: if `|x| + |y| ≤ t`, `k ≤ 2t`, `r ≤ k` and the slice of `x`
has at least `2^r` members, then with `s₂ := k + 2 - r + size (r + 1)`, `K^{q(t)}(x)` is at most
`s₂ + 2 |sdNat s₂| + 1 + |sdNat |x|| + |sdNat |y|| + |sdNat k| + |sdNat r| + 2 size t + c`. -/
theorem exists_timeBoundedAt_fst_le
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t k r : ℕ),
      x.length + y.length ≤ t → k ≤ 2 * t → r ≤ k →
      2 ^ r ≤ (slice y.length t k x).ncard →
      Cslib.Kolmogorov.timeBoundedAt (q.eval t) x ≤
        ((k + 2 - r + Nat.size (r + 1) +
          2 * (Cslib.Kolmogorov.sdNat (k + 2 - r + Nat.size (r + 1))).length + 1 +
          (Cslib.Kolmogorov.sdNat x.length).length + (Cslib.Kolmogorov.sdNat y.length).length +
          (Cslib.Kolmogorov.sdNat k).length + (Cslib.Kolmogorov.sdNat r).length +
          2 * Nat.size t + c : ℕ) : ℕ∞) := by
  obtain ⟨D, hD, hcompress⟩ := exists_heavyTest_compression h
  obtain ⟨hG, hGspec⟩ := timeBoundedAt_fst_decoder_polytime hD
  obtain ⟨q₀, c₀, hrun⟩ := Cslib.Kolmogorov.exists_timeBoundedAt_le_of_unaryParam hG
  let q := q₀.comp (Polynomial.C 47 * Polynomial.X + Polynomial.C 28)
  let c := c₀ + 1
  refine ⟨q, c, ?_⟩
  intro x y t k r hxy hk hr hm
  obtain ⟨w₁, hw₁, hdecode⟩ := hcompress x y t k r hk hr hm
  let w := Cslib.Kolmogorov.sdNat x.length ++ Cslib.Kolmogorov.sdNat y.length ++
    Cslib.Kolmogorov.sdNat k ++ Cslib.Kolmogorov.sdNat r ++ w₁
  have hxT : x.length ≤ t := by omega
  have hyT : y.length ≤ t := by omega
  have hrT : r ≤ 2 * t := le_trans hr hk
  have hGdecode : exists_timeBoundedAt_fst_le_decoder D (t, w) = x := by
    change exists_timeBoundedAt_fst_le_decoder D
      (t, Cslib.Kolmogorov.sdNat x.length ++ Cslib.Kolmogorov.sdNat y.length ++
        Cslib.Kolmogorov.sdNat k ++ Cslib.Kolmogorov.sdNat r ++ w₁) = x
    rw [hGspec t x.length y.length k r w₁ hxT hyT hk hrT]
    exact hdecode
  have hs₂ : k + 2 - r + Nat.size (r + 1) ≤ 4 * t + 3 := by
    have hsize : Nat.size (r + 1) ≤ r + 1 :=
      Nat.size_le.mpr (Nat.lt_two_pow_self (n := r + 1))
    omega
  have hlenX : (Cslib.Kolmogorov.sdNat x.length).length ≤ 3 * t + 1 := by
    calc
      _ ≤ 3 * x.length + 1 := Cslib.Kolmogorov.SoI.length_sdNat_le_three_mul _
      _ ≤ 3 * t + 1 := by omega
  have hlenY : (Cslib.Kolmogorov.sdNat y.length).length ≤ 3 * t + 1 := by
    calc
      _ ≤ 3 * y.length + 1 := Cslib.Kolmogorov.SoI.length_sdNat_le_three_mul _
      _ ≤ 3 * t + 1 := by omega
  have hlenK : (Cslib.Kolmogorov.sdNat k).length ≤ 6 * t + 1 := by
    calc
      _ ≤ 3 * k + 1 := Cslib.Kolmogorov.SoI.length_sdNat_le_three_mul _
      _ ≤ 6 * t + 1 := by omega
  have hlenR : (Cslib.Kolmogorov.sdNat r).length ≤ 6 * t + 1 := by
    calc
      _ ≤ 3 * r + 1 := Cslib.Kolmogorov.SoI.length_sdNat_le_three_mul _
      _ ≤ 6 * t + 1 := by omega
  have hlenS₂ :
      (Cslib.Kolmogorov.sdNat (k + 2 - r + Nat.size (r + 1))).length ≤ 12 * t + 10 := by
    calc
      _ ≤ 3 * (k + 2 - r + Nat.size (r + 1)) + 1 :=
        Cslib.Kolmogorov.SoI.length_sdNat_le_three_mul _
      _ ≤ 12 * t + 10 := by omega
  have hw₁' : w₁.length ≤ k + 2 - r + Nat.size (r + 1) +
      2 * (Cslib.Kolmogorov.sdNat (k + 2 - r + Nat.size (r + 1))).length + 1 := hw₁
  have hwlen : w.length ≤ 46 * t + 28 := by
    dsimp [w]
    simp only [List.length_append]
    omega
  have harg : t + w.length ≤ 47 * t + 28 := by omega
  have heval : (Polynomial.C 47 * Polynomial.X + Polynomial.C 28).eval t = 47 * t + 28 := by
    simp
  have hclock : q₀.eval (t + w.length) ≤ q.eval t := by
    change q₀.eval (t + w.length) ≤
      Polynomial.eval t (q₀.comp (Polynomial.C 47 * Polynomial.X + Polynomial.C 28))
    rw [Polynomial.eval_comp, heval]
    apply Polynomial.monotone_eval
    exact harg
  have hrun' : Cslib.Kolmogorov.timeBoundedAt (q₀.eval (t + w.length)) x ≤
      ((2 * Nat.size t + 1 + w.length + c₀ : ℕ) : ℕ∞) := by
    have hr := hrun t w
    rw [hGdecode] at hr
    exact hr
  have hfinal := (Cslib.Kolmogorov.timeBoundedAt_anti hclock).trans hrun'
  have hlenFinal : 2 * Nat.size t + 1 + w.length + c₀ ≤
      (k + 2 - r + Nat.size (r + 1) +
        2 * (Cslib.Kolmogorov.sdNat (k + 2 - r + Nat.size (r + 1))).length + 1 +
        (Cslib.Kolmogorov.sdNat x.length).length +
        (Cslib.Kolmogorov.sdNat y.length).length +
        (Cslib.Kolmogorov.sdNat k).length + (Cslib.Kolmogorov.sdNat r).length +
        2 * Nat.size t + c : ℕ) := by
    dsimp [w, c]
    simp only [List.length_append]
    omega
  exact hfinal.trans (by exact_mod_cast hlenFinal)

end Cslib.Kolmogorov.SoI

namespace Cslib.Kolmogorov

/-- If `SAT` is decidable in polynomial time, then uniform polynomial-time symmetry of information
holds: `K^{q(t)}(x) + K^{q(t)}(y | x) ≤ K^t(⟨x, y⟩) + c ⌊log₂ t⌋ + c` whenever `|x| + |y| ≤ t`. -/
theorem uniformPolySoI_of_SAT_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    Cslib.Kolmogorov.UniformPolySoI := by
  obtain ⟨q_y, c_y, hy⟩ := SoI.exists_condTimeBoundedAt_snd_le h
  obtain ⟨q_x, c_x, hx⟩ := SoI.exists_timeBoundedAt_fst_le h
  obtain ⟨q_c, c_c, hq_c_ge, hq_c_mono, hq_c_bound, _⟩ :=
    Cslib.Kolmogorov.exists_condTimeBoundedAt_le_length_add
  let c₀ := Cslib.Kolmogorov.copyOverhead + c_c
  let q := q_y + q_x + q_c.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) +
    Polynomial.X + Polynomial.C 1
  let c := 2 * c₀ + c_x + c_y + 155
  refine ⟨q, c, ?_⟩
  intro x y t hxy
  let pair := Cslib.Kolmogorov.timeBoundedAt t
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (x, y))
  change Cslib.Kolmogorov.timeBoundedAt (q.eval t) x +
      Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤
    pair + ((c * Nat.log 2 t + c : ℕ) : ℕ∞)
  have hqEval : q.eval t = q_y.eval t + q_x.eval t + q_c.eval (3 * t + 1) + t + 1 := by
    dsimp [q]
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hqY : q_y.eval t ≤ q.eval t := by rw [hqEval]; omega
  have hqX : q_x.eval t ≤ q.eval t := by rw [hqEval]; omega
  have hqC : q_c.eval (3 * t + 1) ≤ q.eval t := by rw [hqEval]; omega
  have hxClock : x.length + 1 ≤ q.eval t := by rw [hqEval]; omega
  have harg : 2 * y.length + 1 + x.length ≤ 3 * t + 1 := by omega
  have hcClock : q_c.eval (2 * y.length + 1 + x.length) ≤ q.eval t := by
    exact (hq_c_mono harg).trans hqC
  have hcopy : Cslib.Kolmogorov.timeBoundedAt (q.eval t) x ≤
      (x.length + Cslib.Kolmogorov.copyOverhead : ℕ∞) :=
    Cslib.Kolmogorov.timeBoundedAt_le_length_add hxClock
  have hcond : Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤
      (y.length + c_c : ℕ∞) :=
    (Cslib.Kolmogorov.condTimeBoundedAt_anti hcClock).trans (hq_c_bound y x le_rfl)
  have htrivial : Cslib.Kolmogorov.timeBoundedAt (q.eval t) x +
      Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤
      (x.length + y.length + c₀ : ℕ∞) := by
    calc
      _ ≤ (x.length + Cslib.Kolmogorov.copyOverhead : ℕ∞) + (y.length + c_c : ℕ∞) :=
        add_le_add hcopy hcond
      _ = (x.length + y.length + c₀ : ℕ∞) := by
        simp [c₀, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  by_cases htop : pair = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hkEq : pair = (k : ℕ∞) := hk.symm
    have hpairFinite : pair ≠ ⊤ := by rw [hkEq]; exact ENat.natCast_ne_top k
    by_cases hlarge : x.length + y.length + c₀ ≤ k
    · have hL : Cslib.Kolmogorov.timeBoundedAt (q.eval t) x +
          Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤ (k : ℕ∞) :=
        htrivial.trans (by exact_mod_cast hlarge)
      calc
        _ ≤ (k : ℕ∞) := hL
        _ ≤ pair + ((c * Nat.log 2 t + c : ℕ) : ℕ∞) := by
          rw [hkEq]
          exact le_add_of_nonneg_right (by positivity)
    · by_cases hsmall : t < c₀
      · have hL : Cslib.Kolmogorov.timeBoundedAt (q.eval t) x +
            Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤ (2 * c₀ : ℕ∞) := by
          have hNat : x.length + y.length + c₀ ≤ 2 * c₀ := by omega
          exact htrivial.trans (by exact_mod_cast hNat)
        have hc₀ : 2 * c₀ ≤ c := by dsimp [c]; omega
        have hc₀' : (2 * c₀ : ℕ∞) ≤ (c : ℕ∞) := by exact_mod_cast hc₀
        have hce : (c : ℕ∞) ≤ (c * Nat.log 2 t + c : ℕ∞) := by
          exact_mod_cast (show c ≤ c * Nat.log 2 t + c by omega)
        have herr : (c * Nat.log 2 t + c : ℕ∞) ≤
            pair + ((c * Nat.log 2 t + c : ℕ) : ℕ∞) := by
          exact le_add_of_nonneg_left (show (0 : ℕ∞) ≤ pair from bot_le)
        exact hL.trans (hc₀'.trans (hce.trans herr))
      · have hc₀t : c₀ ≤ t := Nat.le_of_not_gt hsmall
        have hkBound : k ≤ 2 * t := by omega
        have htpos : 1 ≤ t := by
          by_contra ht
          have ht0 : t = 0 := by omega
          have htop0 : pair = ⊤ := by
            dsimp [pair]
            rw [ht0, Cslib.Kolmogorov.timeBoundedAt_zero]
          exact hpairFinite htop0
        have hySlice : y ∈ SoI.slice y.length t k x := by
          change y.length = y.length ∧
            Cslib.Kolmogorov.timeBoundedAt t
              (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
                (x, y)) ≤ (k : ℕ∞)
          constructor
          · rfl
          · exact le_of_eq hkEq
        let A := SoI.slice y.length t k x
        have hApos : 0 < A.ncard :=
          (Set.ncard_pos (SoI.finite_slice y.length t k x)).mpr ⟨y, hySlice⟩
        let r := Nat.log 2 A.ncard
        have hrpow : 2 ^ r ≤ A.ncard := Nat.pow_log_le_self 2 (by omega)
        have hpowr : A.ncard < 2 ^ (r + 1) :=
          Nat.lt_pow_succ_log_self Nat.one_lt_two A.ncard
        have hsliceLt : A.ncard < 2 ^ (k + 1) := by
          have hsum := SoI.sum_ncard_slice_le x.length y.length t k {x} (by
            intro u hu
            simp only [Finset.mem_singleton] at hu
            subst u
            rfl)
          have hlt := hsum.trans_lt (SoI.ncard_pairSet_lt x.length y.length t k)
          simpa [A] using hlt
        have hrle : r ≤ k := by
          by_contra hnot
          have hk1r : k + 1 ≤ r := by omega
          have hp : 2 ^ (k + 1) ≤ 2 ^ r :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk1r
          omega
        have hsmallSlice : A.ncard ≤ 2 ^ (r + 1) := hpowr.le
        have hpairLe : Cslib.Kolmogorov.timeBoundedAt t
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
              (x, y)) ≤ (k : ℕ∞) := by
          change pair ≤ (k : ℕ∞)
          exact le_of_eq hkEq
        have hcompX : Cslib.Kolmogorov.timeBoundedAt (q.eval t) x ≤
            ((k + 2 - r + Nat.size (r + 1) +
              2 * (Cslib.Kolmogorov.sdNat (k + 2 - r + Nat.size (r + 1))).length + 1 +
              (Cslib.Kolmogorov.sdNat x.length).length +
              (Cslib.Kolmogorov.sdNat y.length).length +
              (Cslib.Kolmogorov.sdNat k).length + (Cslib.Kolmogorov.sdNat r).length +
              2 * Nat.size t + c_x : ℕ) : ℕ∞) := by
          exact (Cslib.Kolmogorov.timeBoundedAt_anti hqX).trans
            (hx x y t k r hxy hkBound hrle hrpow)
        have hcompY : Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤
            ((r + 1 + 2 * (Cslib.Kolmogorov.sdNat (r + 1)).length + 1 +
              (Cslib.Kolmogorov.sdNat y.length).length + (Cslib.Kolmogorov.sdNat k).length +
              2 * Nat.size t + c_y : ℕ) : ℕ∞) := by
          exact (Cslib.Kolmogorov.condTimeBoundedAt_anti hqY).trans
            (hy x y t k r hxy hkBound hrle hpairLe hsmallSlice)
        let s₂ := k + 2 - r + Nat.size (r + 1)
        have hs₂ : s₂ ≤ 4 * t + 3 := by
          have hsize : Nat.size (r + 1) ≤ r + 1 :=
            Nat.size_le.mpr (Nat.lt_two_pow_self (n := r + 1))
          dsimp [s₂]
          omega
        have hxlen : x.length ≤ 4 * t + 4 := by omega
        have hylen : y.length ≤ 4 * t + 4 := by omega
        have hklen : k ≤ 4 * t + 4 := by omega
        have hrlen : r ≤ 4 * t + 4 := by omega
        have hr1len : r + 1 ≤ 4 * t + 4 := by omega
        have hcode (n : ℕ) (hn : n ≤ 4 * t + 4) :
            (Cslib.Kolmogorov.sdNat n).length ≤ 3 * Nat.log 2 t + 13 := by
          calc
            _ ≤ 3 * Nat.size n + 1 := SoI.length_sdNat_le n
            _ ≤ 3 * (Nat.log 2 t + 4) + 1 := by
              exact Nat.add_le_add_right (Nat.mul_le_mul_left 3
                (SoI.size_le_log_add_four htpos hn)) 1
            _ = 3 * Nat.log 2 t + 13 := by omega
        have hsizer : Nat.size (r + 1) ≤ Nat.log 2 t + 4 :=
          SoI.size_le_log_add_four htpos hr1len
        have hsizet : Nat.size t ≤ Nat.log 2 t + 4 :=
          SoI.size_le_log_add_four htpos (by omega)
        have hcodes₂ := hcode s₂ (by omega)
        have hcodex := hcode x.length hxlen
        have hcodey := hcode y.length hylen
        have hcodek := hcode k hklen
        have hcoder := hcode r hrlen
        have hcoder1 := hcode (r + 1) hr1len
        have hbase : s₂ + (r + 1) = k + 3 + Nat.size (r + 1) := by
          dsimp [s₂]
          omega
        have hsumNat :
            (s₂ +
              2 * (Cslib.Kolmogorov.sdNat s₂).length + 1 +
              (Cslib.Kolmogorov.sdNat x.length).length +
              (Cslib.Kolmogorov.sdNat y.length).length +
              (Cslib.Kolmogorov.sdNat k).length + (Cslib.Kolmogorov.sdNat r).length +
              2 * Nat.size t + c_x) +
            (r + 1 + 2 * (Cslib.Kolmogorov.sdNat (r + 1)).length + 1 +
              (Cslib.Kolmogorov.sdNat y.length).length + (Cslib.Kolmogorov.sdNat k).length +
              2 * Nat.size t + c_y) ≤
              k + 35 * Nat.log 2 t + 155 + c_x + c_y := by
          omega
        have hc35 : 35 ≤ c := by dsimp [c]; omega
        have hcRest : 155 + c_x + c_y ≤ c := by dsimp [c]; omega
        have hcost :
            (s₂ +
              2 * (Cslib.Kolmogorov.sdNat s₂).length + 1 +
              (Cslib.Kolmogorov.sdNat x.length).length +
              (Cslib.Kolmogorov.sdNat y.length).length +
              (Cslib.Kolmogorov.sdNat k).length + (Cslib.Kolmogorov.sdNat r).length +
              2 * Nat.size t + c_x) +
            (r + 1 + 2 * (Cslib.Kolmogorov.sdNat (r + 1)).length + 1 +
              (Cslib.Kolmogorov.sdNat y.length).length + (Cslib.Kolmogorov.sdNat k).length +
              2 * Nat.size t + c_y) ≤ k + c * Nat.log 2 t + c := by
          have hcoef : 35 * Nat.log 2 t ≤ c * Nat.log 2 t :=
            Nat.mul_le_mul_right _ hc35
          have hlog : 0 ≤ Nat.log 2 t := Nat.zero_le _
          omega
        have hfinal : Cslib.Kolmogorov.timeBoundedAt (q.eval t) x +
            Cslib.Kolmogorov.condTimeBoundedAt (q.eval t) y x ≤
              ((k + c * Nat.log 2 t + c : ℕ) : ℕ∞) := by
          calc
            _ ≤
                ((k + 2 - r + Nat.size (r + 1) +
                  2 * (Cslib.Kolmogorov.sdNat s₂).length + 1 +
                  (Cslib.Kolmogorov.sdNat x.length).length +
                  (Cslib.Kolmogorov.sdNat y.length).length +
                  (Cslib.Kolmogorov.sdNat k).length + (Cslib.Kolmogorov.sdNat r).length +
                  2 * Nat.size t + c_x : ℕ) : ℕ∞) +
                ((r + 1 + 2 * (Cslib.Kolmogorov.sdNat (r + 1)).length + 1 +
                  (Cslib.Kolmogorov.sdNat y.length).length +
                  (Cslib.Kolmogorov.sdNat k).length + 2 * Nat.size t + c_y : ℕ) : ℕ∞) :=
              add_le_add hcompX hcompY
            _ ≤ ((k + c * Nat.log 2 t + c : ℕ) : ℕ∞) := by
              exact_mod_cast hcost
        rw [hkEq]
        simpa [Nat.cast_add, add_assoc] using hfinal

/-- If `SAT` is decidable in polynomial time, then polynomial-time symmetry of information
holds. -/
theorem polySoI_of_SAT_mem_P
    (h : Cslib.Complexity.SAT ∈ Cslib.Complexity.P Cslib.Complexity.encCNF) :
    Cslib.Kolmogorov.PolySoI :=
  Cslib.Kolmogorov.polySoI_of_uniformPolySoI (Cslib.Kolmogorov.uniformPolySoI_of_SAT_mem_P h)

end Cslib.Kolmogorov
