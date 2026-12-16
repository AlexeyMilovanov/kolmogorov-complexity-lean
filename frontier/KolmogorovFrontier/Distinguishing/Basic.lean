/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.Partrec
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
public import KolmogorovFrontier.Shared.DistinguishingMeasures
-- Needs the bodies of DistinguishesWith, NDistinguishesAt, cdLenWith, cdLen, cndLenAt and nKAt.
import all KolmogorovFrontier.Shared.DistinguishingMeasures
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound

/-!
# Basic properties of distinguishing complexity

Uniqueness and counting for time-bounded distinguishing complexity `CD^t(x | y)` relative to an
arbitrary clocked evaluator, the matching lower bound on the members of a slice of a set,
counting for the nondeterministic measures `CND^t` and `nK^t`, and the comparisons of `CD^t` with
`CND^t`, with time-bounded Kolmogorov complexity `K^T` and with plain Kolmogorov complexity.
Polynomial-time deciders with a data word give upper bounds on `CD^t`: the trivial bound
`CD^t(x | y) ≤ |x| + O(1)` and the bound `CD^t(0^n) = O(1)`.

Distinguishing complexity uses the same-length convention: the candidates are the words of the
length of `x`, and every candidate run must halt within the budget `t`. Under this convention
`C(x) ≤ CD^t(x) + O(1)` fails (the words `0^n` have bounded `CD^t`), and the correct comparison is
`C(x) ≤ CD^t(x) + 3 size |x| + O(1)`.

## Main results

* `Cslib.Kolmogorov.DistinguishesWith.unique`: a program distinguishes at most one candidate.
* `Cslib.Kolmogorov.encard_lt_two_pow_of_exists_code`: objects with unique codes shorter than `k`
  number fewer than `2 ^ k`.
* `Cslib.Kolmogorov.encard_setOf_cdLenWith_lt`, `Cslib.Kolmogorov.encard_setOf_cndLenAt_lt`,
  `Cslib.Kolmogorov.encard_setOf_nKAt_lt`: counting.
* `Cslib.Kolmogorov.exists_log_ncard_le_cdLenWith`: some member `x` of a slice `A^{=n}` has
  `log ‖A^{=n}‖ ≤ CD^t(x | y)`.
* `Cslib.Kolmogorov.cndLenAt_le_cdLen_add_one`: `CND^t ≤ CD^T + 1` for `t ≥ T |x|`.
* `Cslib.Kolmogorov.exists_condUniversalTMRunFor_eq_of_computableInPolyTime`,
  `Cslib.Kolmogorov.cdLenAt_le_of_decider`: polynomial-time deciders with data.
* `Cslib.Kolmogorov.exists_cdLenAt_le_condTimeBounded`: `CD^t ≤ K^T + O(1)`.
* `Cslib.Kolmogorov.exists_ecomplexity_universal_le_cdLenAt`: `C ≤ CD^t + 3 size |x| + O(1)`.

## References

* H. Buhrman, L. Fortnow, S. Laplante, *Resource-bounded Kolmogorov complexity revisited*,
  SIAM J. Comput. 31(3), 2002.
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Kolmogorov

/-- A program distinguishes at most one member of the candidate set: if `p` distinguishes both
`x` and `x'` on `C` and `x ∈ C`, then `x = x'`. -/
theorem DistinguishesWith.unique {run : List Bool → List Bool → ℕ → Option (List Bool)}
    {C : Set (List Bool)} {t : ℕ} {p x x' y : List Bool}
    (h : DistinguishesWith run C t p x y) (h' : DistinguishesWith run C t p x' y)
    (hx : x ∈ C) : x = x' := by
  obtain ⟨o, ho, hox⟩ := h x hx
  obtain ⟨o', ho', hox'⟩ := h' x hx
  rw [ho, Option.some_inj] at ho'
  exact hox'.mp (ho' ▸ hox.mpr rfl)

/-- Distinguishing is antitone in the candidate set. -/
theorem DistinguishesWith.mono_set {run : List Bool → List Bool → ℕ → Option (List Bool)}
    {C C' : Set (List Bool)} {t : ℕ} {p x y : List Bool} (hCC' : C' ⊆ C)
    (h : DistinguishesWith run C t p x y) : DistinguishesWith run C' t p x y :=
  fun z hz => h z (hCC' hz)

/-- A program distinguishing `x` among the words of its length bounds `cdLenWith` by its
length. -/
theorem cdLenWith_le_length {run : List Bool → List Bool → ℕ → Option (List Bool)}
    {t : ℕ} {p x y : List Bool}
    (h : DistinguishesWith run {z | z.length = x.length} t p x y) :
    cdLenWith run t x y ≤ (p.length : ℕ∞) := by
  unfold cdLenWith
  exact iInf₂_le p h

/-- `cdLenWith run t x y < k` iff some program shorter than `k` distinguishes `x` among the words
of its length. -/
theorem cdLenWith_lt_natCast_iff {run : List Bool → List Bool → ℕ → Option (List Bool)}
    {t : ℕ} {x y : List Bool} {k : ℕ} :
    cdLenWith run t x y < (k : ℕ∞) ↔
      ∃ p : List Bool, p.length < k ∧ DistinguishesWith run {z | z.length = x.length} t p x y := by
  unfold cdLenWith
  simp only [iInf_lt_iff, exists_prop, Nat.cast_lt]
  exact ⟨fun ⟨p, h, hl⟩ => ⟨p, hl, h⟩, fun ⟨p, hl, h⟩ => ⟨p, h, hl⟩⟩

/-- `cdLenWith run t x y ≤ k` iff some program of length at most `k` distinguishes `x` among the
words of its length. -/
theorem cdLenWith_le_natCast_iff {run : List Bool → List Bool → ℕ → Option (List Bool)}
    {t : ℕ} {x y : List Bool} {k : ℕ} :
    cdLenWith run t x y ≤ (k : ℕ∞) ↔
      ∃ p : List Bool, p.length ≤ k ∧ DistinguishesWith run {z | z.length = x.length} t p x y := by
  rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top k), ← Nat.cast_one, ← Nat.cast_add,
    cdLenWith_lt_natCast_iff]
  simp only [Nat.lt_add_one_iff]

/-- If every object of `X` has a code shorter than `k` and a code determines its object inside
`X`, then `X` has fewer than `2 ^ k` elements. -/
theorem encard_lt_two_pow_of_exists_code {α : Type*} {X : Set α} {k : ℕ}
    (R : List Bool → α → Prop)
    (hcode : ∀ x ∈ X, ∃ p : List Bool, p.length < k ∧ R p x)
    (huniq : ∀ (p : List Bool) (x x' : α), x ∈ X → x' ∈ X → R p x → R p x' → x = x') :
    X.encard < 2 ^ k := by
  classical
  choose! π hπlen hπR using hcode
  have hinj : Set.InjOn π X := fun x hx x' hx' h =>
    huniq (π x) x x' hx hx' (hπR x hx) (h ▸ hπR x' hx')
  have hsub : π '' X ⊆ {p : List Bool | p.length < k} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hπlen x hx
  have hP := Cslib.BitString.encard_setOf_length_lt_add_one k
  have hne : {p : List Bool | p.length < k}.encard ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hP
    exact (ENat.top_ne_natCast (2 ^ k)) (by rw [hP]; push_cast; rfl)
  calc X.encard = (π '' X).encard := hinj.encard_image.symm
    _ ≤ {p : List Bool | p.length < k}.encard := Set.encard_mono hsub
    _ < {p : List Bool | p.length < k}.encard + 1 := ENat.lt_add_one_iff hne |>.mpr le_rfl
    _ = 2 ^ k := hP

/-- Fewer than `2 ^ k` words of length `n` have distinguishing complexity below `k`, for every
clocked evaluator `run`, budget `t` and condition `y`. -/
theorem encard_setOf_cdLenWith_lt (run : List Bool → List Bool → ℕ → Option (List Bool))
    (t n k : ℕ) (y : List Bool) :
    {x : List Bool | x.length = n ∧ cdLenWith run t x y < (k : ℕ∞)}.encard < 2 ^ k := by
  refine encard_lt_two_pow_of_exists_code
    (fun p x => DistinguishesWith run {z | z.length = n} t p x y) ?_ ?_
  · rintro x ⟨rfl, hx⟩
    exact cdLenWith_lt_natCast_iff.mp hx
  · rintro p x x' ⟨hxn, -⟩ - h h'
    exact h.unique h' hxn

/-- Fewer than `2 ^ k` words of length `n` have `CD^t(x | y) < k`. -/
theorem encard_setOf_cdLenAt_lt (t n k : ℕ) (y : List Bool) :
    {x : List Bool | x.length = n ∧ cdLenAt t x y < (k : ℕ∞)}.encard < 2 ^ k :=
  encard_setOf_cdLenWith_lt _ t n k y

/-- For every oracle `A`, fewer than `2 ^ k` words of length `n` have `CD^{t,A}(x | y) < k`. -/
theorem encard_setOf_cdLenOracleAt_lt (A : Set (List Bool)) (t n k : ℕ) (y : List Bool) :
    {x : List Bool | x.length = n ∧ cdLenOracleAt A t x y < (k : ℕ∞)}.encard < 2 ^ k :=
  encard_setOf_cdLenWith_lt _ t n k y

/-- If `A` has a member of length `n`, then some member `x` of length `n` has distinguishing
complexity at least `log ‖A^{=n}‖`, for every clocked evaluator `run`. -/
theorem exists_log_ncard_le_cdLenWith (run : List Bool → List Bool → ℕ → Option (List Bool))
    (A : Set (List Bool)) (n t : ℕ) (y : List Bool) (hA : ∃ x ∈ A, x.length = n) :
    ∃ x ∈ A, x.length = n ∧
      ((Nat.log 2 {z | z ∈ A ∧ z.length = n}.ncard : ℕ) : ℕ∞) ≤ cdLenWith run t x y := by
  by_contra hcon
  push Not at hcon
  set S := {z | z ∈ A ∧ z.length = n}
  have hfin : S.Finite := (List.finite_length_eq Bool n).subset fun z hz => hz.2
  have hd : S.ncard ≠ 0 := by
    obtain ⟨x, hx, hxn⟩ := hA
    exact (Set.ncard_pos hfin).mpr ⟨x, hx, hxn⟩ |>.ne'
  have hsub : S ⊆ {x : List Bool | x.length = n ∧
      cdLenWith run t x y < ((Nat.log 2 S.ncard : ℕ) : ℕ∞)} :=
    fun x hx => ⟨hx.2, hcon x hx.1 hx.2⟩
  have h1 := (Set.encard_mono hsub).trans_lt (encard_setOf_cdLenWith_lt run t n _ y)
  rw [← hfin.cast_ncard_eq] at h1
  have h2 : 2 ^ Nat.log 2 S.ncard ≤ S.ncard := Nat.pow_log_le_self 2 hd
  have h3 : ((2 ^ Nat.log 2 S.ncard : ℕ) : ℕ∞) ≤ (S.ncard : ℕ∞) := by exact_mod_cast h2
  push_cast at h3
  exact absurd (h3.trans_lt h1) (lt_irrefl _)

/-- If `A` has a member of length `n`, then some member `x` of length `n` has
`log ‖A^{=n}‖ ≤ CD^t(x | y)`. -/
theorem exists_log_ncard_le_cdLenAt (A : Set (List Bool)) (n t : ℕ) (y : List Bool)
    (hA : ∃ x ∈ A, x.length = n) :
    ∃ x ∈ A, x.length = n ∧
      ((Nat.log 2 {z | z ∈ A ∧ z.length = n}.ncard : ℕ) : ℕ∞) ≤ cdLenAt t x y :=
  exists_log_ncard_le_cdLenWith _ A n t y hA

/-- A program nondeterministically distinguishes at most one member of the candidate set. -/
theorem NDistinguishesAt.unique {C : Set (List Bool)} {t : ℕ} {p x x' y : List Bool}
    (h : NDistinguishesAt C t p x y) (h' : NDistinguishesAt C t p x' y) (hx : x ∈ C) :
    x = x' :=
  (h' x hx).2.mp ((h x hx).2.mpr rfl)

/-- Fewer than `2 ^ k` words of length `n` have `CND^t(x | y) < k`. -/
theorem encard_setOf_cndLenAt_lt (t n k : ℕ) (y : List Bool) :
    {x : List Bool | x.length = n ∧ cndLenAt t x y < (k : ℕ∞)}.encard < 2 ^ k := by
  refine encard_lt_two_pow_of_exists_code
    (fun p x => NDistinguishesAt {z | z.length = n} t p x y) ?_ ?_
  · rintro x ⟨rfl, hx⟩
    simp only [cndLenAt, iInf_lt_iff, exists_prop, Nat.cast_lt] at hx
    rcases hx with ⟨p, hp, hlen⟩
    exact ⟨p, hlen, hp⟩
  · rintro p x x' ⟨hxn, -⟩ - h h'
    exact h.unique h' hxn

/-- Fewer than `2 ^ k` words, of any lengths, have `nK^t(x | y) < k`. -/
theorem encard_setOf_nKAt_lt (t k : ℕ) (y : List Bool) :
    {x : List Bool | nKAt t x y < (k : ℕ∞)}.encard < 2 ^ k := by
  refine encard_lt_two_pow_of_exists_code (fun p x => NProducesAt t p x y) ?_ ?_
  · intro x hx
    simp only [nKAt, iInf_lt_iff, exists_prop, Nat.cast_lt] at hx
    obtain ⟨p, hp, hlen⟩ := hx
    exact ⟨p, hlen, hp⟩
  · intro p x x' hx hx' hp hp'
    exact NProducesAt.unique hp hp'

/-- `CND^t(x | y) ≤ CD^T(x | y) + 1` for every schedule `T` and every `t ≥ T |x|`. -/
theorem cndLenAt_le_cdLen_add_one {T : ℕ → ℕ} {x y : List Bool} {t : ℕ}
    (ht : T x.length ≤ t) :
    cndLenAt t x y ≤ cdLen T x y + 1 :=
  (cndLenAt_antitone x y ht).trans (by
    simpa [cdLen] using cndLenAt_le_cdLenAt_add_one (T x.length) x y)

/-- For every function `F` of a data word and a condition that is computable in polynomial time,
there are a header `hdr` and a polynomial `pF` with monotone evaluation and `n + 1 ≤ pF n` such
that the conditional program `hdr ++ w` given `c` outputs `F (w, c)` within every budget
`t ≥ pF |⟨w, c⟩|`. -/
theorem exists_condUniversalTMRunFor_eq_of_computableInPolyTime
    {F : List Bool × List Bool → List Bool}
    (hF : ComputableInPolyTime F (encProd encBits encBits) encBits) :
    ∃ (hdr : List Bool) (pF : Polynomial ℕ),
      (∀ n, n + 1 ≤ pF.eval n) ∧ Monotone pF.eval ∧
      ∀ (w c : List Bool) (t : ℕ), pF.eval (encProd encBits encBits (w, c)).length ≤ t →
        DescriptionMethod.condUniversalTMRunFor (hdr ++ w) c t = some (F (w, c)) := by
  obtain ⟨tF, sF, htF, _, k, State, hfin, tm, htm⟩ := hF
  obtain ⟨pF, hpF⟩ := Cslib.PolynomiallyBounded.exists_polynomial_le htF
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr := Cslib.Encoding.delimit
    (Turing.MultiTapeTM.Universal.eDesc
      (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm))
  refine ⟨hdr, pF, fun n => (hpF n).1, pF.monotone_eval, fun w c t hbudget => ?_⟩
  have hcomp := htm (w, c)
  have hprog : DescriptionMethod.condUniversalTMProgram (hdr ++ w) c =
      hdr ++ encProd encBits encBits (w, c) := by
    simp [DescriptionMethod.condUniversalTMProgram, hdr]
  have hrun (s : ℕ) :
      DescriptionMethod.condUniversalTMRunFor (hdr ++ w) c s =
        ((DescriptionMethod.ofMultiTapeTM tm).run (encProd encBits encBits (w, c))).runFor s := by
    rw [DescriptionMethod.condUniversalTMRunFor, hprog]
    change DescriptionMethod.universalTMRunFor
      (Cslib.Encoding.delimit
        (Turing.MultiTapeTM.Universal.eDesc
          (Turing.MultiTapeTM.Universal.desc eS Turing.MultiTapeTM.Universal.eBit tm)) ++
        encProd encBits encBits (w, c)) s = _
    rw [DescriptionMethod.universalTMRunFor_delimit_eDesc_append]
    rfl
  have htime : tF (encProd encBits encBits (w, c)).length ≤ t :=
    (hpF _).2.trans hbudget
  have hmem : F (w, c) ∈
      DescriptionMethod.condUniversalTMRunFor (hdr ++ w) c
        (tF (encProd encBits encBits (w, c)).length) := by
    rw [hrun]
    exact DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr ⟨hcomp.2.1, hcomp.1⟩
  have hmem' := DescriptionMethod.condUniversalTMRunFor_mono (hdr ++ w) c htime hmem
  exact Option.mem_def.symm.mp hmem'

/-- A polynomial-time decider with data `w` bounds distinguishing complexity: if the program
`hdr ++ w` outputs `F (w, c)` within budget `pF |⟨w, c⟩|`, every candidate `z` of the length of
`x` fits into the budget `t`, and `F (w, ⟨z, y⟩) = [true]` exactly for `z = x`, then
`CD^t(x | y) ≤ |w| + |hdr|`. -/
theorem cdLenAt_le_of_decider {F : List Bool × List Bool → List Bool} {hdr : List Bool}
    {pF : Polynomial ℕ}
    (hrun : ∀ (w c : List Bool) (t : ℕ), pF.eval (encProd encBits encBits (w, c)).length ≤ t →
      DescriptionMethod.condUniversalTMRunFor (hdr ++ w) c t = some (F (w, c)))
    {w x y : List Bool} {t : ℕ}
    (htime : ∀ z : List Bool, z.length = x.length →
      pF.eval (encProd encBits encBits (w, encProd encBits encBits (z, y))).length ≤ t)
    (hdec : ∀ z : List Bool, z.length = x.length →
      (F (w, encProd encBits encBits (z, y)) = [true] ↔ z = x)) :
    cdLenAt t x y ≤ ((w.length + hdr.length : ℕ) : ℕ∞) := by
  calc
    cdLenAt t x y ≤ ((hdr ++ w).length : ℕ∞) := by
      apply cdLenWith_le_length
      intro z hz
      refine ⟨F (w, encProd encBits encBits (z, y)), ?_, hdec z hz⟩
      exact hrun w (encProd encBits encBits (z, y)) t (htime z hz)
    _ = ((w.length + hdr.length : ℕ) : ℕ∞) := by
      simp [List.length_append, Nat.add_comm]

/-- The trivial bound: `CD^t(x | y) ≤ |x| + c` for all budgets `t ≥ q(|x| + |y|)`. -/
theorem exists_cdLenAt_le_length :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t : ℕ),
      q.eval (x.length + y.length) ≤ t → cdLenAt t x y ≤ ((x.length + c : ℕ) : ℕ∞) := by
  let F : List Bool × List Bool → List Bool := fun a => [decide (undelimit a.2 = a.1)]
  have hF : ComputableInPolyTime F (encProd encBits encBits) encBits := by
    exact (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b : Bool => [b])).comp
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encBits encBits))
        (ComputableInPolyTime.fst encBits encBits))
  obtain ⟨hdr, pF, -, hmono, hrun⟩ :=
    exists_condUniversalTMRunFor_eq_of_computableInPolyTime hF
  let q := pF.comp (4 * Polynomial.X + 2)
  refine ⟨q, hdr.length, ?_⟩
  intro x y t ht
  apply cdLenAt_le_of_decider (F := F) (hdr := hdr) (pF := pF) hrun
  · intro z hz
    have hlen :
        (encProd encBits encBits (x, encProd encBits encBits (z, y))).length ≤
          4 * (x.length + y.length) + 2 := by
      simp only [length_encProd, encBits_apply]
      omega
    calc
      pF.eval (encProd encBits encBits (x, encProd encBits encBits (z, y))).length
          ≤ pF.eval (4 * (x.length + y.length) + 2) := hmono hlen
      _ = q.eval (x.length + y.length) := by
        simp [q, Polynomial.eval_comp]
      _ ≤ t := ht
  · intro z hz
    simp [F, encProd_apply, encBits_apply, undelimit_delimit_append]

/-- The words `0^n` have bounded distinguishing complexity: `CD^t(0^n) ≤ c` for all budgets
`t ≥ q(n)`. -/
theorem exists_cdLenAt_replicate_false_le :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ n t : ℕ, q.eval n ≤ t →
      cdLenAt t (List.replicate n false) [] ≤ (c : ℕ∞) := by
  let F : List Bool × List Bool → List Bool := fun wc =>
    [decide (Cslib.BitString.binaryValue (Cslib.Encoding.undelimit wc.2) = 0)]
  have hF : ComputableInPolyTime F (encProd encBits encBits) encBits := by
    change ComputableInPolyTime
      (fun wc : List Bool × List Bool =>
        [decide (Cslib.BitString.binaryValue (Cslib.Encoding.undelimit wc.2) = 0)])
      (encProd encBits encBits) encBits
    exact (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b : Bool => [b])).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.bitsBinaryValue.comp
          (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encBits encBits)))
        (ComputableInPolyTime.const 0))
  obtain ⟨hdr, pF, _, _, hrun⟩ :=
    exists_condUniversalTMRunFor_eq_of_computableInPolyTime hF
  refine ⟨pF.comp (2 * Polynomial.X + 2), hdr.length, ?_⟩
  intro n t hbudget
  have htime : ∀ z : List Bool, z.length = (List.replicate n false).length →
      pF.eval (encProd encBits encBits ([], encProd encBits encBits (z, []))).length ≤ t := by
    intro z hz
    have hzlen : z.length = n := by simpa using hz
    have hlen :
        (encProd encBits encBits ([], encProd encBits encBits (z, []))).length = 2 * n + 2 := by
      simp only [length_encProd, encBits_apply, List.length_nil]
      omega
    rw [hlen]
    have hpoly : (2 * Polynomial.X + 2).eval n = 2 * n + 2 := by simp
    simpa only [Polynomial.eval_comp, hpoly] using hbudget
  have hdec : ∀ z : List Bool, z.length = (List.replicate n false).length →
      (F ([], encProd encBits encBits (z, [])) = [true] ↔ z = List.replicate n false) := by
    intro z hz
    have hzero : Cslib.BitString.binaryValue (List.replicate n false) = 0 := by
      rw [← Cslib.BitString.binaryWord_zero n]
      exact Cslib.BitString.binaryValue_binaryWord n 0
    have hlen : z.length = (List.replicate n false).length := by simpa using hz
    have hvalue : Cslib.BitString.binaryValue z = 0 ↔ z = List.replicate n false := by
      constructor
      · intro hvalue
        apply Cslib.BitString.binaryValue_injective_of_length_eq hlen
        rw [hvalue, hzero]
      · intro heq
        rw [heq, hzero]
    simp [F, hvalue]
  have hcd := cdLenAt_le_of_decider (w := []) (x := List.replicate n false) (y := [])
    (t := t) hrun htime hdec
  simpa using hcd

/-- Distinguishing complexity is at most time-bounded conditional Kolmogorov complexity plus a
constant: for a time bound `T` computable in polynomial time in unary,
`CD^t(x | y) ≤ K^T(x | y) + c` for all budgets `t ≥ q(|x| + |y|)`. -/
theorem exists_cdLenAt_le_condTimeBounded {T : ℕ → ℕ}
    (hT : ComputableInPolyTime T encUnary encUnary) :
    ∃ (q : Polynomial ℕ) (c : ℕ), ∀ (x y : List Bool) (t : ℕ),
      q.eval (x.length + y.length) ≤ t → cdLenAt t x y ≤ condTimeBounded T x y + c := by
  let F : List Bool × List Bool → List Bool := fun a =>
    [decide (DescriptionMethod.condUniversalTMRunFor a.1 (dropDelimited a.2)
      (T (undelimit a.2).length) = some (undelimit a.2))]
  have hF : ComputableInPolyTime F (encProd encBits encBits) encBits := by
    have hsnd := ComputableInPolyTime.snd encBits encBits
    have hu : ComputableInPolyTime (fun a : List Bool × List Bool => undelimit a.2)
        (encProd encBits encBits) encBits := ComputableInPolyTime.undelimit.comp hsnd
    have hd : ComputableInPolyTime (fun a : List Bool × List Bool => dropDelimited a.2)
        (encProd encBits encBits) encBits := ComputableInPolyTime.dropDelimited.comp hsnd
    have hTl : ComputableInPolyTime (fun a : List Bool × List Bool => T (undelimit a.2).length)
        (encProd encBits encBits) encUnary :=
      hT.comp (ComputableInPolyTime.length_bits_comp hu)
    have htriple : ComputableInPolyTime
        (fun a : List Bool × List Bool => (a.1, (dropDelimited a.2, T (undelimit a.2).length)))
        (encProd encBits encBits) (encProd encBits (encProd encBits encUnary)) :=
      (ComputableInPolyTime.fst encBits encBits).prod (hd.prod hTl)
    have hrun : ComputableInPolyTime
        (fun a : List Bool × List Bool =>
          DescriptionMethod.condUniversalTMRunFor a.1 (dropDelimited a.2)
            (T (undelimit a.2).length))
        (encProd encBits encBits) (encOption encBits) := by
      have h := DescriptionMethod.computableInPolyTime_condUniversalTMRunFor.comp htriple
      exact h
    have hsome : ComputableInPolyTime (fun a : List Bool × List Bool => some (undelimit a.2))
        (encProd encBits encBits) (encOption encBits) :=
      (ComputableInPolyTime.optionSome encBits).comp hu
    exact (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      (fun b : Bool => [b])).comp (ComputableInPolyTime.decide_eq' hrun hsome)
  obtain ⟨hdr, pF, hsize, hmono, hrun⟩ :=
    exists_condUniversalTMRunFor_eq_of_computableInPolyTime hF
  obtain ⟨q₀, c₀, hlength⟩ := exists_cdLenAt_le_length
  let r : Polynomial ℕ := 4 * Polynomial.X + Polynomial.C (2 * c₀ + 2)
  have heval (m : ℕ) :
      (pF.comp r + q₀).eval m = pF.eval (4 * m + 2 * c₀ + 2) + q₀.eval m := by
    rw [Polynomial.eval_add, Polynomial.eval_comp]
    congr 1
    simp [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Nat.add_assoc]
  refine ⟨pF.comp r + q₀, hdr.length, ?_⟩
  intro x y t ht
  have hqEval := heval (x.length + y.length)
  have hqParts : pF.eval (4 * (x.length + y.length) + 2 * c₀ + 2) +
      q₀.eval (x.length + y.length) ≤ t := by
    rw [← hqEval]
    exact ht
  have htime₀ : q₀.eval (x.length + y.length) ≤ t := by omega
  by_cases htop : condTimeBounded T x y = ⊤
  · change condTimeBoundedAt (T x.length) x y = ⊤ at htop
    change cdLenAt t x y ≤ condTimeBoundedAt (T x.length) x y + (hdr.length : ℕ∞)
    rw [htop]
    simp
  · let k : ℕ := (condTimeBounded T x y).toNat
    have hk : (k : ℕ∞) = condTimeBounded T x y := by
      exact natCast_condTimeBoundedNat htop
    have hK : condTimeBounded T x y ≤ (k : ℕ∞) := by rw [← hk]
    obtain ⟨p, hplen, hmem⟩ := condTimeBounded_le_natCast_iff.mp hK
    have hrunp : DescriptionMethod.condUniversalTMRunFor p y (T x.length) = some x := by
      have hm : x ∈ DescriptionMethod.condUniversalTMRunFor p y (T x.length) := by
        simpa only [DescriptionMethod.condUniversalTM_runFor] using hmem
      exact Option.mem_def.symm.mp hm
    by_cases hlarge : x.length + c₀ < p.length
    · have hsmallK : x.length + c₀ ≤ k := by omega
      calc
        cdLenAt t x y ≤ ((x.length + c₀ : ℕ) : ℕ∞) := hlength x y t htime₀
        _ ≤ (k : ℕ∞) := by exact_mod_cast hsmallK
        _ ≤ (k : ℕ∞) + (hdr.length : ℕ∞) := le_self_add
        _ = condTimeBounded T x y + hdr.length := by rw [← hk]
    · have hpsize : p.length ≤ x.length + c₀ := Nat.le_of_not_gt hlarge
      have hbudget : pF.eval (4 * (x.length + y.length) + 2 * c₀ + 2) ≤ t := by
        omega
      have htime : ∀ z : List Bool, z.length = x.length →
          pF.eval (encProd encBits encBits (p, encProd encBits encBits (z, y))).length ≤ t := by
        intro z hz
        have henc : (encProd encBits encBits (p, encProd encBits encBits (z, y))).length ≤
            4 * (x.length + y.length) + 2 * c₀ + 2 := by
          simp only [length_encProd, encBits_apply]
          rw [hz]
          omega
        exact (hmono henc).trans hbudget
      have hdec : ∀ z : List Bool, z.length = x.length →
          (F (p, encProd encBits encBits (z, y)) = [true] ↔ z = x) := by
        intro z hz
        simp [F, encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append,
          hz, hrunp, eq_comm]
      have hcd := cdLenAt_le_of_decider hrun htime hdec
      calc
        cdLenAt t x y ≤ ((p.length + hdr.length : ℕ) : ℕ∞) := hcd
        _ = (p.length : ℕ∞) + (hdr.length : ℕ∞) := by simp [Nat.cast_add]
        _ ≤ (k : ℕ∞) + (hdr.length : ℕ∞) := by
          have hple : (p.length : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hplen
          simpa [add_comm] using add_le_add_right hple (hdr.length : ℕ∞)
        _ = condTimeBounded T x y + hdr.length := by rw [← hk]

/-- Plain Kolmogorov complexity is bounded by distinguishing complexity plus a length header:
for every computable `dec`, `C(dec x) ≤ CD^t(x) + 3 size |x| + c`. -/
theorem exists_ecomplexity_universal_le_cdLenAt {dec : List Bool → ℕ} (hdec : Computable dec) :
    ∃ c : ℕ, ∀ (t : ℕ) (x : List Bool),
      DescriptionMethod.universal.ecomplexity (dec x) ≤
        cdLenAt t x [] + ((3 * Nat.size x.length + c : ℕ) : ℕ∞) := by
  obtain ⟨d, hd, hdspec⟩ := exists_primrec_decodeSdNat
  let decodeK : ℕ → Option (List Bool) := fun k => Encodable.decode (Nat.unpair k).1
  have hdecodeK : Computable decodeK := by
    dsimp [decodeK]
    exact Primrec.decode.to_comp.comp (Primrec.fst.comp Primrec.unpair).to_comp
  let accepts : (ℕ × List Bool) → (ℕ × List Bool) → Bool := fun np kz =>
    decide (kz.2.length = np.1) &&
      decide (DescriptionMethod.condUniversalTMRunFor np.2
        (encProd encBits encBits (kz.2, [])) (Nat.unpair kz.1).2 = some [true])
  have heval3 : Computable fun a : List Bool × List Bool × ℕ =>
      DescriptionMethod.condUniversalTMRunFor a.1
        (encProd encBits encBits (a.2.1, [])) a.2.2 := by
    have hprog : Computable₂ DescriptionMethod.condUniversalTMProgram :=
      DescriptionMethod.computableInPolyTime_condUniversalTMProgram.isComputable.computable
        (computable_encProd Computable.id Computable.id) Computable.id (fun _ => rfl)
    have hzy : Computable fun a : List Bool × List Bool × ℕ =>
        encProd encBits encBits (a.2.1, []) :=
      (computable_encProd Computable.id Computable.id).comp
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.const []))
    exact DescriptionMethod.computable_universalTMRunFor.comp
      (hprog.comp Computable.fst hzy) (Computable.snd.comp Computable.snd)
  have hrun : Computable fun a : (ℕ × List Bool) × (ℕ × List Bool) =>
      DescriptionMethod.condUniversalTMRunFor a.1.2
        (encProd encBits encBits (a.2.2, [])) (Nat.unpair a.2.1).2 := by
    have hinput : Computable fun a : (ℕ × List Bool) × (ℕ × List Bool) =>
        (a.1.2, (a.2.2, (Nat.unpair a.2.1).2)) := by
      exact Computable.pair (Computable.snd.comp Computable.fst) <|
        Computable.pair (Computable.snd.comp Computable.snd) <|
          Computable.snd.comp
            (Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.snd))
    have hresult := heval3.comp hinput
    exact hresult.of_eq fun a => rfl
  have hlenTest : Computable fun a : (ℕ × List Bool) × (ℕ × List Bool) =>
      decide (a.2.2.length = a.1.1) :=
    (Primrec.eq.decide.to_comp).comp
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.fst)
  have hrunTest : Computable fun a : (ℕ × List Bool) × (ℕ × List Bool) =>
      decide (DescriptionMethod.condUniversalTMRunFor a.1.2
        (encProd encBits encBits (a.2.2, [])) (Nat.unpair a.2.1).2 =
          (some [true] : Option (List Bool))) :=
    (Primrec.eq.decide.to_comp).comp hrun (Computable.const (some [true]))
  have haccepts : Computable₂ accepts := by
    change Computable (fun a : (ℕ × List Bool) × (ℕ × List Bool) =>
      accepts a.1 a.2)
    exact Primrec.and.to_comp.comp hlenTest hrunTest
  let G : List Bool → ℕ → Bool := fun q k =>
    ((d q).bind fun np => (decodeK k).map fun z => accepts np (k, z)).getD false
  have hG : Computable₂ G := by
    have hfirst : Computable fun a : List Bool × ℕ => d a.1 :=
      hd.to_comp.comp Computable.fst
    have hbranch : Computable₂ fun (a : List Bool × ℕ) (np : ℕ × List Bool) =>
        (decodeK a.2).map (fun z => accepts np (a.2, z)) := by
      have hdecodeLift : Computable fun b : (List Bool × ℕ) × (ℕ × List Bool) =>
          decodeK b.1.2 := hdecodeK.comp (Computable.snd.comp Computable.fst)
      have hacceptsLift : Computable₂ fun
          (b : (List Bool × ℕ) × (ℕ × List Bool)) (z : List Bool) =>
            accepts b.2 (b.1.2, z) := by
        have huncurried : Computable fun b :
            ((List Bool × ℕ) × (ℕ × List Bool)) × List Bool =>
              accepts b.1.2 (b.1.1.2, b.2) :=
          haccepts.comp (Computable.snd.comp Computable.fst)
            (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
              Computable.snd)
        exact huncurried
      exact Computable.option_map hdecodeLift hacceptsLift
    have hbound : Computable fun a : List Bool × ℕ =>
        (d a.1).bind fun np => (decodeK a.2).map fun z => accepts np (a.2, z) :=
      Computable.option_bind hfirst hbranch
    have huncurried := Computable.option_getD hbound (Computable.const false)
    change Computable (fun a : List Bool × ℕ => G a.1 a.2)
    exact huncurried
  let f : List Bool →. ℕ := fun q =>
    (Nat.rfind fun k => Part.some (G q k)).bind fun k =>
      Part.ofOption ((decodeK k).map dec)
  have hf : Partrec f := by
    change Partrec (fun q => (Nat.rfind fun k => Part.some (G q k)).bind
      fun k => Part.ofOption ((decodeK k).map dec))
    have hdec₂ : Computable₂ fun (_ : List Bool × ℕ) (z : List Bool) => dec z := by
      change Computable fun a : (List Bool × ℕ) × List Bool => dec a.2
      exact hdec.comp Computable.snd
    have hpost : Computable fun a : List Bool × ℕ => (decodeK a.2).map dec :=
      Computable.option_map (hdecodeK.comp Computable.snd) hdec₂
    have hpostPart : Partrec fun a : List Bool × ℕ =>
        Part.ofOption ((decodeK a.2).map dec) := Computable.ofOption hpost
    exact Partrec.bind (Partrec.rfind hG.partrec₂) hpostPart.to₂
  obtain ⟨c₀, hc₀⟩ :=
    DescriptionMethod.exists_ecomplexity_universal_le_of_partrec hf
  refine ⟨c₀ + 1, ?_⟩
  intro t x
  by_cases htop : cdLenAt t x [] = ⊤
  · simp [htop]
  · let k := (cdLenAt t x []).toNat
    have hcd : (k : ℕ∞) = cdLenAt t x [] := by
      exact ENat.natCast_toNat htop
    have hcdle : cdLenAt t x [] ≤ (k : ℕ∞) := by
      rw [← hcd]
    obtain ⟨p, hpLen, hpDist⟩ :=
      (cdLenWith_le_natCast_iff (run := DescriptionMethod.condUniversalTMRunFor)
        (t := t) (x := x) (y := []) (k := k)).mp (by simpa [cdLenAt] using hcdle)
    let n := x.length
    let q := sdNat n ++ p
    have hparser : d q = some (n, p) := (hdspec q n p).2 rfl
    obtain ⟨o, hrunSelf, hiffSelf⟩ := hpDist x rfl
    have hoSelf : o = [true] := hiffSelf.mpr rfl
    let k₀ := Nat.pair (Encodable.encode x) t
    have hrunSelfTrue : DescriptionMethod.condUniversalTMRunFor p
        (encProd encBits encBits (x, [])) t = some [true] := by
      rw [hrunSelf, hoSelf]
    have hrunSelfTrue' : DescriptionMethod.condUniversalTMRunFor p (delimit x) t =
        some [true] := by
      simpa using hrunSelfTrue
    have hG₀ : G q k₀ = true := by
      simp [G, q, k₀, n, hparser, decodeK, accepts, Nat.unpair_pair,
        encProd_apply, hrunSelfTrue']
    have hdom : (Nat.rfind (fun j => Part.some (G q j))).Dom := by
      apply Nat.rfind_dom.mpr
      refine ⟨k₀, ?_, ?_⟩
      · exact Part.mem_some_iff.mpr hG₀.symm
      · intro j hj
        trivial
    let j := (Nat.rfind (fun j => Part.some (G q j))).get hdom
    have hj : j ∈ Nat.rfind (fun j => Part.some (G q j)) := Part.get_mem hdom
    have hGj : G q j = true := (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
    have hdecodeGood : ∃ z, decodeK j = some z ∧ z.length = n ∧
        DescriptionMethod.condUniversalTMRunFor p
          (encProd encBits encBits (z, [])) (Nat.unpair j).2 = some [true] := by
      have h := hGj
      simp only [G, hparser] at h
      cases hdecode : decodeK j with
      | none => simp [hdecode] at h
      | some z =>
        have h' : z.length = n ∧
            DescriptionMethod.condUniversalTMRunFor p
              (encProd encBits encBits (z, [])) (Nat.unpair j).2 = some [true] := by
          simpa [hdecode, accepts, Bool.and_eq_true, decide_eq_true_eq, encProd_apply] using h
        exact ⟨z, rfl, h'.1, h'.2⟩
    obtain ⟨z, hdecodeZ, hzLen, hrunZ⟩ := hdecodeGood
    obtain ⟨o', hrunDist, hiff⟩ := hpDist z hzLen
    let m := max (Nat.unpair j).2 t
    have hrunZSrc : [true] ∈ DescriptionMethod.condUniversalTMRunFor p
        (encProd encBits encBits (z, [])) (Nat.unpair j).2 := by
      rw [hrunZ]
      simp
    have hrunDistSrc : o' ∈ DescriptionMethod.condUniversalTMRunFor p
        (encProd encBits encBits (z, [])) t := by
      rw [hrunDist]
      simp
    have hrunZ' : [true] ∈ DescriptionMethod.condUniversalTMRunFor p
        (encProd encBits encBits (z, [])) m :=
      DescriptionMethod.condUniversalTMRunFor_mono p _ (Nat.le_max_left _ _) hrunZSrc
    have hrunDist' : o' ∈ DescriptionMethod.condUniversalTMRunFor p
        (encProd encBits encBits (z, [])) m :=
      DescriptionMethod.condUniversalTMRunFor_mono p _ (Nat.le_max_right _ _) hrunDistSrc
    have ho' : o' = [true] := by
      have h₁ := Option.mem_def.mp hrunZ'
      have h₂ := Option.mem_def.mp hrunDist'
      exact (Option.some.inj (h₁.symm.trans h₂)).symm
    have hz : z = x := hiff.mp ho'
    have hmem : dec x ∈ f q := by
      change dec x ∈ (Nat.rfind (fun j => Part.some (G q j))).bind
        (fun j => Part.ofOption ((decodeK j).map dec))
      apply Part.mem_bind_iff.mpr
      refine ⟨j, hj, ?_⟩
      apply Part.mem_ofOption.mpr
      rw [hdecodeZ]
      simp [hz]
    have hsizeSize : (Nat.size n).size ≤ Nat.size n :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have hqLen : q.length ≤ p.length + (3 * Nat.size n + 1) := by
      simp only [q, List.length_append]
      rw [length_sdNat]
      omega
    have htotal : q.length + c₀ ≤ k + (3 * Nat.size n + (c₀ + 1)) := by
      omega
    have htotalCast : ((q.length + c₀ : ℕ) : ℕ∞) ≤
        ((k + (3 * Nat.size n + (c₀ + 1)) : ℕ) : ℕ∞) := by
      exact_mod_cast htotal
    calc
      DescriptionMethod.universal.ecomplexity (dec x) ≤
          ((q.length + c₀ : ℕ) : ℕ∞) := by
        simpa [Nat.cast_add] using hc₀ q (dec x) hmem
      _ ≤ ((k + (3 * Nat.size n + (c₀ + 1)) : ℕ) : ℕ∞) := htotalCast
      _ = cdLenAt t x [] + ((3 * Nat.size x.length + (c₀ + 1) : ℕ) : ℕ∞) := by
        simp [Nat.cast_add, n, ← hcd]

end Cslib.Kolmogorov
