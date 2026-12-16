/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.MartinLof
public import CslibFrontier.Computability.Kolmogorov.PrefixFree
public import CslibFrontier.Computability.Kolmogorov.SelfDelimiting
import CslibFrontier.Foundations.Data.BitString.WordsOfLength

/-!
# Random strings for prefix-free Kolmogorov complexity

The set `randomStrings U` of binary strings `x` with `K_U(x) ≥ |x|`, for an optimal prefix-free
description method `U` on binary strings (`IsOptimalPrefix`).

## Main definitions

* `Cslib.Kolmogorov.IsOptimalPrefix`: `U` is prefix-free, partial recursive, and minorizes every
  prefix-free partial recursive decoder.
* `Cslib.Kolmogorov.randomStrings`: the strings with `|x| ≤ K_U(x)`.

## Main results

* `Cslib.Kolmogorov.isOptimalPrefix_universalPrefixBits`: the hypotheses are satisfiable.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_ecomplexity_le_length_add`:
  `K_U(x) ≤ |x| + 2 size |x| + O(1)`.
* `Cslib.Kolmogorov.DescriptionMethod.IsPrefixFree.encard_setOf_ecomplexity_le`: at most `2 ^ m`
  objects have complexity at most `m` (Kraft).
* `Cslib.Kolmogorov.two_pow_le_two_mul_ncard_randomStrings`: at least half of the strings of every
  length are random.
* `Cslib.Kolmogorov.IsOptimalPrefix.rePred_ecomplexity_le`: the upper graph of `K_U` is
  recursively enumerable.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open DescriptionMethod

/-- `U` is an optimal prefix-free description method on binary strings: its halting set is
prefix-free, it is the graph of a partial recursive function, and it minorizes every prefix-free
partial recursive decoder up to an additive constant. -/
structure IsOptimalPrefix (U : DescriptionMethod (List Bool)) : Prop where
  /-- The halting set of `U` is prefix-free. -/
  prefixFree : U.IsPrefixFree
  /-- `U` minorizes every prefix-free partial recursive decoder. -/
  minorizes : U.MinorizesPrefixPartrec
  /-- `U` is the graph of a partial recursive function. -/
  partrec : ∃ eval : List Bool →. List Bool, Partrec eval ∧ ∀ p w, U.Produces p w ↔ w ∈ eval p

/-- The `K_U`-random strings: the binary strings whose complexity is at least their length. -/
def randomStrings (U : DescriptionMethod (List Bool)) : Set (List Bool) :=
  {x | (x.length : ℕ∞) ≤ U.ecomplexity x}

variable {U : DescriptionMethod (List Bool)}

/-- A string is `K_U`-random exactly when its length is at most its complexity. -/
theorem mem_randomStrings {x : List Bool} :
    x ∈ randomStrings U ↔ (x.length : ℕ∞) ≤ U.ecomplexity x :=
  Iff.rfl

/-- A string is not `K_U`-random exactly when its complexity is less than its length. -/
theorem notMem_randomStrings {x : List Bool} :
    x ∉ randomStrings U ↔ U.ecomplexity x < x.length := by
  rw [mem_randomStrings, not_le]

/-- The universal prefix-free description method of the library is optimal, so the
hypothesis `IsOptimalPrefix U` of the main theorems is satisfiable. -/
theorem isOptimalPrefix_universalPrefixBits :
    IsOptimalPrefix DescriptionMethod.universalPrefixBits :=
  ⟨isPrefixFree_universalPrefixBits, minorizesPrefixPartrec_universalPrefixBits,
    isPartrec_universalPrefixBits⟩

/-- Every binary string has a description. -/
theorem IsOptimalPrefix.ecomplexity_ne_top (hU : IsOptimalPrefix U) (x : List Bool) :
    U.ecomplexity x ≠ ⊤ := by
  obtain ⟨evalBits, hevalBits, hprodBits⟩ := DescriptionMethod.isPartrec_universalPrefixBits
  obtain ⟨c, hc⟩ := hU.minorizes.exists_ecomplexity_le_of_partrec_eval
    DescriptionMethod.isPrefixFree_universalPrefixBits hevalBits hprodBits
  exact ne_top_of_le_ne_top
    (by simp [DescriptionMethod.ecomplexity_universalPrefixBits_ne_top x]) (hc x)

/-- The natural-number complexity is the complexity: every string has a description. -/
theorem IsOptimalPrefix.natCast_complexity (hU : IsOptimalPrefix U) (x : List Bool) :
    (U.complexity x : ℕ∞) = U.ecomplexity x := by
  exact DescriptionMethod.natCast_complexity (hU.ecomplexity_ne_top x)

/-- `K_U(x) ≤ |x| + 2 size |x| + O(1)`. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_length_add (hU : IsOptimalPrefix U) :
    ∃ c : ℕ, ∀ x : List Bool,
      U.ecomplexity x ≤ ((x.length + 2 * x.length.size + c : ℕ) : ℕ∞) := by
  obtain ⟨eval, heval, hprod⟩ := DescriptionMethod.isPartrec_universalPrefixBits
  obtain ⟨c₁, hc₁⟩ := hU.minorizes.exists_ecomplexity_le_of_partrec_eval
    DescriptionMethod.isPrefixFree_universalPrefixBits heval hprod
  obtain ⟨c₂, hc₂⟩ := DescriptionMethod.exists_ecomplexity_universalPrefixBits_le_selfDelimiting
  refine ⟨c₁ + c₂ + 1, fun x => ?_⟩
  calc U.ecomplexity x
      ≤ DescriptionMethod.universalPrefixBits.ecomplexity x + c₁ := hc₁ x
    _ ≤ ((x.length + 2 * x.length.size + 1 + c₂ : ℕ) : ℕ∞) + c₁ :=
      add_le_add_left (hc₂ x) c₁
    _ = ((x.length + 2 * x.length.size + (c₁ + c₂ + 1) : ℕ) : ℕ∞) := by
      push_cast
      ring

/-- Kraft count. For a prefix-free description method at most `2 ^ m` objects have
complexity at most `m`. -/
theorem DescriptionMethod.IsPrefixFree.encard_setOf_ecomplexity_le {α : Type*}
    {M : DescriptionMethod α} (hM : M.IsPrefixFree) (m : ℕ) :
    {x : α | M.ecomplexity x ≤ m}.encard ≤ 2 ^ m := by
  classical
  let program (x : α) : List Bool :=
    if hx : M.ecomplexity x ≤ m then
      Classical.choose (DescriptionMethod.exists_length_eq_ecomplexity
        (M := M) (x := x) (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hx))
    else []
  have hprogram (x : α) (hx : M.ecomplexity x ≤ m) :
      M.Produces (program x) x ∧ ((program x).length : ℕ∞) = M.ecomplexity x := by
    dsimp [program]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (DescriptionMethod.exists_length_eq_ecomplexity
      (M := M) (x := x) (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hx))
  let code (x : α) : List Bool :=
    program x ++ List.replicate (m - (program x).length) false
  have hprogram_length (x : α) (hx : M.ecomplexity x ≤ m) :
      (program x).length ≤ m := by
    have hlen := (hprogram x hx).2.trans_le hx
    exact_mod_cast hlen
  have hcode_length (x : α) (hx : M.ecomplexity x ≤ m) : (code x).length = m := by
    dsimp [code]
    rw [List.length_append, List.length_replicate]
    have hlen := hprogram_length x hx
    omega
  have hcode_inj : Set.InjOn code {x : α | M.ecomplexity x ≤ m} := by
    intro x hx y hy hxy
    have hpx := (hprogram x hx).1
    have hpy := (hprogram y hy).1
    have hpxc : program x <+: code x := by
      dsimp [code]
      exact List.prefix_append _ _
    have hpyc : program y <+: code x := by
      rw [hxy]
      dsimp [code]
      exact List.prefix_append _ _
    have hpeq : program x = program y := by
      rcases List.prefix_or_prefix_of_prefix hpxc hpyc with hpq | hqp
      · exact hM (program x) ⟨x, hpx⟩ (program y) ⟨y, hpy⟩ hpq
      · exact (hM (program y) ⟨y, hpy⟩ (program x) ⟨x, hpx⟩ hqp).symm
    exact hpx.unique (hpeq ▸ hpy)
  have hcard := Set.encard_le_encard_of_injOn
    (f := code) (s := {x : α | M.ecomplexity x ≤ m})
    (t := {p : List Bool | p.length = m})
    (fun x hx => hcode_length x hx) hcode_inj
  rw [_root_.Cslib.BitString.encard_setOf_length_eq] at hcard
  exact hcard

/-- Density of random strings. For a prefix-free description method at least half of the binary
strings of every length are random. -/
theorem two_pow_le_two_mul_ncard_randomStrings (hU : U.IsPrefixFree) (n : ℕ) :
    2 ^ n ≤ 2 * {x : List Bool | x.length = n ∧ x ∈ randomStrings U}.ncard := by
  classical
  by_cases hn : n = 0
  · subst n
    have hset : {x : List Bool | x.length = 0 ∧ x ∈ randomStrings U} = {[]} := by
      ext x
      constructor
      · rintro ⟨hx, _⟩
        exact List.eq_nil_of_length_eq_zero hx
      · rintro rfl
        simp [randomStrings]
    rw [hset]
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let all : Set (List Bool) := {x | x.length = Nat.succ m}
    let good : Set (List Bool) :=
      {x | x.length = Nat.succ m ∧ x ∈ randomStrings U}
    let bad : Set (List Bool) :=
      {x | x.length = Nat.succ m ∧ x ∉ randomStrings U}
    let compressed : Set (List Bool) := {x | U.ecomplexity x ≤ m}
    have hallfin : all.Finite :=
      Set.finite_of_encard_eq_coe (by
        exact_mod_cast (BitString.encard_setOf_length_eq (Nat.succ m)))
    have hallcard : all.ncard = 2 ^ Nat.succ m := ENat.natCast_inj.mp <| by
      rw [hallfin.cast_ncard_eq, BitString.encard_setOf_length_eq,
        Nat.cast_pow, Nat.cast_ofNat]
    have hgood_set : all ∩ randomStrings U = good := by
      ext x
      simp [all, good]
    have hbad_set : all \ randomStrings U = bad := by
      ext x
      simp [all, bad]
    have hsplit : good.ncard + bad.ncard = all.ncard := by
      calc
        _ = (all ∩ randomStrings U).ncard + (all \ randomStrings U).ncard := by
          rw [hgood_set, hbad_set]
        _ = all.ncard := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ hallfin
    have hbad_subset : bad ⊆ compressed := by
      intro x hx
      have hlenCast : (x.length : ℕ∞) = (Nat.succ m : ℕ∞) := by
        exact_mod_cast hx.1
      have hlt : U.ecomplexity x < (Nat.succ m : ℕ∞) := by
        rw [← hlenCast]
        exact notMem_randomStrings.mp hx.2
      obtain ⟨p, hpLength, hpProduces⟩ :=
        DescriptionMethod.ecomplexity_lt_natCast_iff.mp hlt
      have hpLength' : p.length ≤ m := by omega
      exact (U.ecomplexity_le_length hpProduces).trans (by exact_mod_cast hpLength')
    have hkraft : compressed.encard ≤ 2 ^ m :=
      DescriptionMethod.IsPrefixFree.encard_setOf_ecomplexity_le (M := U) hU m
    have hcompressedFiniteAndCard :=
      Set.encard_le_coe_iff_finite_ncard_le.mp hkraft
    have hcompressedFinite : compressed.Finite := hcompressedFiniteAndCard.1
    have hbadcard : bad.ncard ≤ 2 ^ m := by
      calc
        bad.ncard ≤ compressed.ncard := Set.ncard_le_ncard hbad_subset hcompressedFinite
        _ ≤ 2 ^ m := hcompressedFiniteAndCard.2
    have hsum : good.ncard + bad.ncard = 2 ^ m * 2 := by
      rw [hsplit, hallcard, Nat.pow_succ]
    have hgoodcard : 2 ^ m ≤ good.ncard := by omega
    calc
      2 ^ Nat.succ m = 2 ^ m * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ m := Nat.mul_comm _ _
      _ ≤ 2 * good.ncard := Nat.mul_le_mul_left 2 hgoodcard

/-- If the graph of `U` is the graph of a partial recursive function, the
strict upper graph of `K_U` is recursively enumerable. -/
theorem rePred_ecomplexity_lt_of_partrec {e : List Bool →. List Bool} (he : Partrec e)
    (hgraph : ∀ p x, U.Produces p x ↔ x ∈ e p) :
    REPred fun z : List Bool × ℕ => U.ecomplexity z.1 < z.2 := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp he
  have hrun (p : List Bool) :
      Nat.Partrec.Code.eval c (Encodable.encode p) = (e p).map Encodable.encode := by
    rw [hc]
    simp
  have hspec (p x : List Bool) :
      x ∈ e p ↔ ∃ t, Nat.Partrec.Code.evaln t c (Encodable.encode p) =
        some (Encodable.encode x) := by
    constructor
    · intro hx
      have hx' : Encodable.encode x ∈ Nat.Partrec.Code.eval c (Encodable.encode p) := by
        rw [hrun]
        exact (Part.mem_map_iff Encodable.encode).mpr ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hx'
      exact ⟨t, by simpa only [Option.mem_def] using ht⟩
    · rintro ⟨t, ht⟩
      have ht' : Encodable.encode x ∈ Nat.Partrec.Code.evaln t c (Encodable.encode p) := by
        simpa only [Option.mem_def] using ht
      have hx' : Encodable.encode x ∈ Nat.Partrec.Code.eval c (Encodable.encode p) :=
        Nat.Partrec.Code.evaln_sound ht'
      rw [hrun] at hx'
      obtain ⟨y, hy, hxy⟩ := (Part.mem_map_iff Encodable.encode).mp hx'
      have : y = x := Encodable.encode_injective hxy
      simpa [this] using hy
  have hlen : ComputablePred fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      q.2.1.length < q.1.2 :=
    ComputablePred.nat_lt
      (Computable.list_length.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.fst)
  have hEval : Primrec fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      Nat.Partrec.Code.evaln q.2.2 c (Encodable.encode q.2.1) := by
    exact Nat.Partrec.Code.primrec_evaln.comp <|
      (Primrec.pair (Primrec.pair
        (Primrec.snd.comp Primrec.snd) (Primrec.const c))
        (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
  have hSome : Primrec fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      some (Encodable.encode q.1.1) :=
    Primrec.option_some.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
  have hEq : ComputablePred fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      Nat.Partrec.Code.evaln q.2.2 c (Encodable.encode q.2.1) =
        some (Encodable.encode q.1.1) := by
    exact (PrimrecRel.comp Primrec.eq hEval hSome).computablePred
  have hpred : ComputablePred (Function.uncurry fun (z : List Bool × ℕ)
      (w : List Bool × ℕ) => w.1.length < z.2 ∧
        Nat.Partrec.Code.evaln w.2 c (Encodable.encode w.1) = some (Encodable.encode z.1)) := by
    change ComputablePred (fun q : (List Bool × ℕ) × (List Bool × ℕ) =>
      q.2.1.length < q.1.2 ∧ Nat.Partrec.Code.evaln q.2.2 c
        (Encodable.encode q.2.1) = some (Encodable.encode q.1.1))
    exact Cslib.ForMathlib.ComputablePred.and hlen hEq
  have hex : REPred fun z : List Bool × ℕ => ∃ w : List Bool × ℕ,
      w.1.length < z.2 ∧ Nat.Partrec.Code.evaln w.2 c (Encodable.encode w.1) =
        some (Encodable.encode z.1) :=
    Cslib.ForMathlib.ComputablePred.rePred_exists hpred
  exact hex.of_eq fun z => by
    rw [DescriptionMethod.ecomplexity_lt_natCast_iff]
    constructor
    · rintro ⟨⟨p, t⟩, hlen, ht⟩
      exact ⟨p, hlen, (hgraph p z.1).mpr ((hspec p z.1).2 ⟨t, ht⟩)⟩
    · rintro ⟨p, hlen, hp⟩
      have hx : z.1 ∈ e p := (hgraph p z.1).mp hp
      obtain ⟨t, ht⟩ := (hspec p z.1).mp hx
      exact ⟨(p, t), hlen, ht⟩

/-- The upper graph of `K_U` is recursively enumerable. -/
theorem IsOptimalPrefix.rePred_ecomplexity_le (hU : IsOptimalPrefix U) :
    REPred fun p : List Bool × ℕ => U.ecomplexity p.1 ≤ p.2 := by
  obtain ⟨e, he, hgraph⟩ := hU.partrec
  have hcomp : Computable (fun p : List Bool × ℕ => (p.1, p.2 + 1)) :=
    Computable.fst.pair ((Primrec.succ.to_comp).comp Computable.snd)
  exact (rePred_ecomplexity_lt_of_partrec he hgraph).comp hcomp |>.of_eq fun p => by
    change U.ecomplexity p.1 < (p.2 + 1 : ℕ) ↔ U.ecomplexity p.1 ≤ p.2
    simpa only [Nat.cast_succ] using
      (ENat.lt_add_one_iff (ENat.natCast_ne_top p.2))

/-- The complement of the set of random strings is recursively enumerable. -/
theorem IsOptimalPrefix.rePred_notMem_randomStrings (hU : IsOptimalPrefix U) :
    REPred fun x : List Bool => x ∉ randomStrings U := by
  obtain ⟨eval, heval, hgraph⟩ := hU.partrec
  have hstrict := rePred_ecomplexity_lt_of_partrec (U := U) heval hgraph
  have hbound : Computable (fun x : List Bool => (x, x.length)) :=
    Computable.pair Computable.id Computable.list_length
  exact (hstrict.comp hbound).of_eq fun x => (notMem_randomStrings (U := U) (x := x)).symm

end Cslib.Kolmogorov
