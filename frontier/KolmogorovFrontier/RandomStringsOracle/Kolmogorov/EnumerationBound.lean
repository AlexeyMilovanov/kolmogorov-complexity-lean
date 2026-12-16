/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.RandomStrings
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Complexity bounds by enumeration

If the members of a uniformly recursively enumerable family of sets `W a` are few, at most
`2 ^ t a`, then every member of `W a` is described by a description of the index `a` followed by
`t a` bits (the position of the member in an enumeration of `W a`).

## Main results

* `Cslib.Kolmogorov.IsOptimalPrefix.exists_ecomplexity_le_of_rePred`: the general bound, for
  indices given by a prefix-free partial recursive code.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_ecomplexity_le_sum_sdNat`: indices that are tuples of
  numbers.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_ecomplexity_le_ecomplexity_add_sum_sdNat`: indices
  that consist of a string and a tuple of numbers.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_ecomplexity_map_le`: a computable map increases the
  complexity by at most a constant.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open DescriptionMethod

variable {U : DescriptionMethod (List Bool)}

/-- The self-delimiting code of a number: the self-delimiting code of its binary representation. -/
def sdNat (n : ℕ) : List Bool :=
  selfDelimitingCode n.bits

/-- The self-delimiting code of `n` has length `n.size + 2 * n.size.size + 1`, where `size` is
the length of the binary representation. -/
theorem length_sdNat (n : ℕ) : (sdNat n).length = n.size + 2 * n.size.size + 1 := by
  simp only [sdNat, length_selfDelimitingCode, Nat.size_eq_bits_len]
  omega

/-! ### Primitive recursive arithmetic -/

/-- The binary size of a natural number is a primitive recursive function. -/
theorem _root_.Nat.primrec_size : Primrec Nat.size := by
  let step : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.1 = 0 then p else (p.1 / 2, p.2 + 1)
  have hzero : PrimrecPred (fun p : ℕ × ℕ => p.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have hstep : Primrec step := by
    exact Primrec.ite hzero Primrec.id <| Primrec.pair
      (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  let run : ℕ → ℕ × ℕ := fun n => step^[n] (n, 0)
  have hrun : Primrec run := by
    exact Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const 0))
      (Primrec₂.mk (hstep.comp Primrec.snd))
  have hinv (n k : ℕ) :
      (step^[k] (n, 0)).2 + (step^[k] (n, 0)).1.size = n.size := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases hstate : step^[k] (n, 0) with
      | mk m c =>
        simp only [hstate] at ih ⊢
        dsimp only [step]
        by_cases hm : m = 0
        · simpa [hm] using ih
        · simp only [ite_eq_right hm]
          have hdiv := Nat.size_div_two_add_one hm
          omega
  have hcount (n k : ℕ) (hn : (step^[k] (n, 0)).1 ≠ 0) :
      (step^[k] (n, 0)).2 = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hn ⊢
      cases hstate : step^[k] (n, 0) with
      | mk m c =>
        simp only [hstate] at hn ⊢
        dsimp only [step] at hn ⊢
        by_cases hm : m = 0
        · simp [hm] at hn
        · simp only [ite_eq_right hm] at hn ⊢
          have hprev : (step^[k] (n, 0)).1 ≠ 0 := by simpa [hstate] using hm
          have hck : (step^[k] (n, 0)).2 = k := ih hprev
          simpa [hstate] using congrArg Nat.succ hck
  have hrun_zero (n : ℕ) : (run n).1 = 0 := by
    by_contra hn
    have hcn : (run n).2 = n := hcount n n hn
    have hi := hinv n n
    have hpos : 0 < (run n).1.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    change (step^[n] (n, 0)).2 = n at hcn
    change 0 < (step^[n] (n, 0)).1.size at hpos
    rw [hcn] at hi
    have hsize : n.size ≤ n := _root_.Nat.size_le_self n
    omega
  exact (Primrec.snd.comp hrun).of_eq fun n => by
    have hi := hinv n n
    have hz : (run n).1.size = 0 := by rw [hrun_zero]; simp
    simpa [run, hz] using hi

/-- The ceiling of the binary logarithm, `Nat.clog 2`, is primitive recursive. -/
theorem _root_.Nat.primrec_clog_two : Primrec (Nat.clog 2) := by
  apply Primrec.of_eq (Nat.primrec_size.comp Primrec.pred)
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.pred_succ]
    apply Nat.le_antisymm
    · apply Nat.size_le.mpr
      have hpow := Nat.le_pow_clog Nat.one_lt_two (n + 1)
      change n < 2 ^ Nat.clog 2 (n + 1)
      omega
    · apply Nat.clog_le_of_le_pow
      have hsize := Nat.lt_size_self n
      omega

/-! ### Decoders -/

/-- Splitting a word at its unique prefix in the domain of a prefix-free partial recursive
function: the value on the prefix and the rest of the word. -/
private def exists_partrec_prefixSplit_candidates {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) (q : List Bool) (k n : ℕ) : List (ι × List Bool) :=
  (((Nat.Partrec.Code.evaln k c (Encodable.encode (q.take n))).bind fun z =>
    (Encodable.decode (α := ι) z).map fun a => (a, q.drop n)).toList)

private theorem exists_partrec_prefixSplit_candidates_primrec {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) :
    Primrec fun a : List Bool × (ℕ × ℕ) =>
      exists_partrec_prefixSplit_candidates (ι := ι) c a.1 a.2.1 a.2.2 := by
  have htake : Primrec fun a : List Bool × (ℕ × ℕ) => a.1.take a.2.2 :=
    Primrec.list_take.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hEval : Primrec fun a : List Bool × (ℕ × ℕ) =>
      Nat.Partrec.Code.evaln a.2.1 c (Encodable.encode (a.1.take a.2.2)) := by
    exact Nat.Partrec.Code.primrec_evaln.comp <| Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const c))
      (Primrec.encode_iff.mpr htake)
  have hDecode : Primrec fun b : (List Bool × (ℕ × ℕ)) × ℕ =>
      Encodable.decode (α := ι) b.2 :=
    Primrec.decode.comp Primrec.snd
  have hMake : Primrec₂ fun b : (List Bool × (ℕ × ℕ)) × ℕ =>
      fun v : ι => (v, b.1.1.drop b.1.2.2) := by
    refine Primrec₂.mk ?_
    exact Primrec.pair Primrec.snd <| Primrec.list_drop.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hMap : Primrec₂ fun a : List Bool × (ℕ × ℕ) => fun z : ℕ =>
      (Encodable.decode (α := ι) z).map fun v => (v, a.1.drop a.2.2) := by
    refine Primrec₂.mk ?_
    exact Primrec.option_map hDecode hMake
  have hOne : Primrec fun a : List Bool × (ℕ × ℕ) =>
      ((Nat.Partrec.Code.evaln a.2.1 c (Encodable.encode (a.1.take a.2.2))).bind
        fun z => (Encodable.decode (α := ι) z).map fun v => (v, a.1.drop a.2.2)).toList := by
    exact Primrec.optionToList.comp (Primrec.option_bind hEval hMap)
  exact hOne

private def exists_partrec_prefixSplit_stage {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) (q : List Bool) (k : ℕ) : Option (ι × List Bool) :=
  ((List.range (q.length + 1)).flatMap (exists_partrec_prefixSplit_candidates (ι := ι) c q k)).head?

private theorem exists_partrec_prefixSplit_candidate_spec {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) (q : List Bool) (k n : ℕ) (a : ι) (r : List Bool) :
    (a, r) ∈ exists_partrec_prefixSplit_candidates c q k n ↔
      ∃ z, z ∈ Nat.Partrec.Code.evaln k c (Encodable.encode (q.take n)) ∧
        Encodable.decode z = some a ∧ r = q.drop n := by
  constructor
  · intro h
    change (a, r) ∈ (((Nat.Partrec.Code.evaln k c (Encodable.encode (q.take n))).bind
      fun z => (Encodable.decode z).map fun a => (a, q.drop n)).toList) at h
    rw [Option.mem_toList] at h
    change (Nat.Partrec.Code.evaln k c (Encodable.encode (q.take n))).bind
      (fun z => (Encodable.decode z).map fun a => (a, q.drop n)) = some (a, r) at h
    have heq :
        (Nat.Partrec.Code.evaln k c (Encodable.encode (q.take n))).bind
          (fun z => (Encodable.decode z).map fun a => (a, q.drop n)) = some (a, r) := h
    obtain ⟨z, hz, hmap⟩ := Option.bind_eq_some_iff.mp heq
    obtain ⟨a', hdecode, hpair⟩ := Option.map_eq_some_iff.mp hmap
    cases hpair
    exact ⟨z, hz, hdecode, rfl⟩
  · rintro ⟨z, hz, hdecode, rfl⟩
    change (a, q.drop n) ∈ (((Nat.Partrec.Code.evaln k c (Encodable.encode (q.take n))).bind
      fun z => (Encodable.decode z).map fun a => (a, q.drop n)).toList)
    rw [Option.mem_toList]
    exact Option.bind_eq_some_iff.mpr ⟨z, Option.mem_def.mpr hz, by simp [hdecode]⟩

private theorem exists_partrec_prefixSplit_candidate_sound {ι : Type} [Primcodable ι]
    {d : List Bool →. ι} {c : Nat.Partrec.Code}
    (hc : c.eval = fun n => Part.bind (Encodable.decode (α := List Bool) n)
      fun p => (d p).map Encodable.encode)
    {q : List Bool} {k n : ℕ} {a : ι} {r : List Bool}
    (h : (a, r) ∈ exists_partrec_prefixSplit_candidates c q k n) :
    a ∈ d (q.take n) ∧ r = q.drop n := by
  obtain ⟨z, hz, hdecode, hr⟩ := (exists_partrec_prefixSplit_candidate_spec c q k n a r).mp h
  have hz' : z ∈ (d (q.take n)).map Encodable.encode := by
    have hs := Nat.Partrec.Code.evaln_sound hz
    simpa [hc] using hs
  obtain ⟨a', ha', hzEq⟩ := (Part.mem_map_iff Encodable.encode).mp hz'
  have haa' : a' = a := by
    have h := hdecode
    rw [← hzEq, Encodable.encodek] at h
    exact Option.some.inj h
  exact ⟨haa' ▸ ha', hr⟩

private theorem exists_partrec_prefixSplit_candidate_complete {ι : Type} [Primcodable ι]
    {d : List Bool →. ι} {c : Nat.Partrec.Code}
    (hc : c.eval = fun n => Part.bind (Encodable.decode (α := List Bool) n)
      fun p => (d p).map Encodable.encode)
    {q p : List Bool} {a : ι} {r : List Bool}
    (ha : a ∈ d p) (hpq : p ++ r = q) :
    ∃ k, (a, r) ∈ exists_partrec_prefixSplit_candidates c q k p.length := by
  have hprefix : p <+: q := ⟨r, hpq⟩
  have htake : p = q.take p.length := List.prefix_iff_eq_take.mp hprefix
  have hdrop : q.drop p.length = r := by
    rw [← hpq]
    simp
  have hval : Encodable.encode a ∈ c.eval (Encodable.encode p) := by
    rw [hc]
    change Encodable.encode a ∈
      (Encodable.decode (α := List Bool) (Encodable.encode p) : Part (List Bool)).bind
        (fun p => (d p).map Encodable.encode)
    rw [Encodable.encodek, Part.coe_some, Part.bind_some]
    exact (Part.mem_map_iff Encodable.encode).mpr ⟨a, ha, rfl⟩
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hval
  refine ⟨k, (exists_partrec_prefixSplit_candidate_spec c q k p.length a r).mpr ?_⟩
  refine ⟨Encodable.encode a, ?_, Encodable.encodek a, ?_⟩
  · rw [← htake]
    exact hk
  · exact hdrop.symm

private theorem exists_partrec_prefixSplit_candidates_unique {ι : Type} [Primcodable ι]
    {d : List Bool →. ι} {c : Nat.Partrec.Code}
    (hc : c.eval = fun n => Part.bind (Encodable.decode (α := List Bool) n)
      fun p => (d p).map Encodable.encode)
    (hpf : InformationTheory.IsPrefixFree {p | (d p).Dom})
    {q : List Bool} {k l : ℕ} {x y : ι × List Bool}
    (hx : x ∈ List.flatMap (exists_partrec_prefixSplit_candidates c q k)
      (List.range (q.length + 1)))
    (hy : y ∈ List.flatMap (exists_partrec_prefixSplit_candidates c q l)
      (List.range (q.length + 1))) : x = y := by
  obtain ⟨n, hn, hxn⟩ := List.mem_flatMap.mp hx
  obtain ⟨m, hm, hym⟩ := List.mem_flatMap.mp hy
  have hnle : n ≤ q.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
  have hmle : m ≤ q.length := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
  obtain ⟨a, r⟩ := x
  obtain ⟨b, s⟩ := y
  obtain ⟨ha, hra⟩ := exists_partrec_prefixSplit_candidate_sound hc hxn
  obtain ⟨hb, hrb⟩ := exists_partrec_prefixSplit_candidate_sound hc hym
  have hpEq : q.take n = q.take m := by
    rcases List.prefix_or_prefix_of_prefix (List.take_prefix n q) (List.take_prefix m q) with h | h
    · exact hpf _ (Part.dom_iff_mem.mpr ⟨a, ha⟩) _ (Part.dom_iff_mem.mpr ⟨b, hb⟩) h
    · exact (hpf _ (Part.dom_iff_mem.mpr ⟨b, hb⟩) _ (Part.dom_iff_mem.mpr ⟨a, ha⟩) h).symm
  have hlenN : (q.take n).length = n := by simp [List.length_take, Nat.min_eq_left hnle]
  have hlenM : (q.take m).length = m := by simp [List.length_take, Nat.min_eq_left hmle]
  have hnm : n = m := by rw [← hlenN, hpEq, hlenM]
  have hab : a = b := by
    apply Part.mem_unique ha
    simpa [hnm] using hb
  have hrs : r = s := by
    calc
      r = q.drop n := hra
      _ = q.drop m := by rw [hnm]
      _ = s := hrb.symm
  exact Prod.ext hab hrs

private theorem exists_partrec_prefixSplit_head_mem_iff {α : Type*}
    {xs : List α} {x : α}
    (huniq : ∀ ⦃y z⦄, y ∈ xs → z ∈ xs → y = z) :
    x ∈ xs.head? ↔ x ∈ xs := by
  constructor
  · intro hx
    rw [List.eq_cons_of_mem_head? hx]
    simp
  · intro hx
    cases xs with
    | nil => simp at hx
    | cons y ys =>
      have hy : y ∈ y :: ys := by simp
      have hxy : x = y := huniq hx hy
      simp [hxy]

private theorem exists_partrec_prefixSplit_stage_primrec {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) :
    Primrec fun a : List Bool × ℕ => exists_partrec_prefixSplit_stage (ι := ι) c a.1 a.2 := by
  have hRange : Primrec fun a : List Bool × ℕ => List.range (a.1.length + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))
  have hLists : Primrec fun a : List Bool × ℕ =>
      List.flatMap (exists_partrec_prefixSplit_candidates (ι := ι) c a.1 a.2)
        (List.range (a.1.length + 1)) :=
    Primrec.list_flatMap hRange <| (exists_partrec_prefixSplit_candidates_primrec (ι := ι) c).comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)) |>.to₂
  exact Primrec.list_head?.comp hLists

/-- If `d` is partial recursive with a prefix-free domain, there is a partial recursive function
that splits a word `q` as `p ++ r`, with `p` in the domain of `d`, and returns the value `d p`
together with the rest `r`. -/
theorem exists_partrec_prefixSplit {ι : Type} [Primcodable ι] {d : List Bool →. ι}
    (hd : Partrec d) (hpf : InformationTheory.IsPrefixFree {p | (d p).Dom}) :
    ∃ split : List Bool →. ι × List Bool, Partrec split ∧
      ∀ (q : List Bool) (a : ι) (r : List Bool),
        (a, r) ∈ split q ↔ ∃ p, a ∈ d p ∧ p ++ r = q := by
  change Nat.Partrec (fun n => Part.bind (Encodable.decode (α := List Bool) n)
    fun p => (d p).map Encodable.encode) at hd
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hd
  have hstage : Computable₂ fun q k => exists_partrec_prefixSplit_stage (ι := ι) c q k :=
    (exists_partrec_prefixSplit_stage_primrec (ι := ι) c).to₂.to_comp
  let split : List Bool →. ι × List Bool := fun q =>
    Nat.rfindOpt fun k => exists_partrec_prefixSplit_stage (ι := ι) c q k
  refine ⟨split, ?_, ?_⟩
  · dsimp [split]
    exact Partrec.rfindOpt hstage
  · intro q a r
    change (a, r) ∈ Nat.rfindOpt
      (fun k => exists_partrec_prefixSplit_stage (ι := ι) c q k) ↔ _
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec h
      have hCandidates : (a, r) ∈
          List.flatMap (exists_partrec_prefixSplit_candidates c q k) (List.range (q.length + 1)) :=
        (exists_partrec_prefixSplit_head_mem_iff (fun {x y} hx hy =>
          exists_partrec_prefixSplit_candidates_unique hc hpf hx hy)).mp hk
      obtain ⟨n, hn, hCandidate⟩ := List.mem_flatMap.mp hCandidates
      obtain ⟨ha, hr⟩ := exists_partrec_prefixSplit_candidate_sound hc hCandidate
      refine ⟨q.take n, ha, ?_⟩
      rw [hr]
      exact List.take_append_drop n q
    · rintro ⟨p, ha, hpq⟩
      obtain ⟨k, hCandidate⟩ := exists_partrec_prefixSplit_candidate_complete hc ha hpq
      have hpref : p <+: q := ⟨r, hpq⟩
      have hn : p.length ∈ List.range (q.length + 1) := by
        apply List.mem_range.mpr
        have hlen := hpref.length_le
        omega
      have hCandidates : (a, r) ∈
          List.flatMap (exists_partrec_prefixSplit_candidates c q k) (List.range (q.length + 1)) :=
        List.mem_flatMap.mpr ⟨p.length, hn, hCandidate⟩
      have hStage : (a, r) ∈ exists_partrec_prefixSplit_stage (ι := ι) c q k :=
        (exists_partrec_prefixSplit_head_mem_iff (fun {x y} hx hy =>
          exists_partrec_prefixSplit_candidates_unique hc hpf hx hy)).mpr hCandidates
      have hdom :
          (Nat.rfindOpt fun m => exists_partrec_prefixSplit_stage (ι := ι) c q m).Dom :=
        Nat.rfindOpt_dom.mpr ⟨k, (a, r), hStage⟩
      obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨m, hm⟩ := Nat.rfindOpt_spec hb
      have hOther : b ∈ List.flatMap (exists_partrec_prefixSplit_candidates c q m)
          (List.range (q.length + 1)) :=
        (exists_partrec_prefixSplit_head_mem_iff (fun {x y} hx hy =>
          exists_partrec_prefixSplit_candidates_unique hc hpf hx hy)).mp hm
      have hEq := exists_partrec_prefixSplit_candidates_unique hc hpf hCandidates hOther
      exact hEq ▸ hb

private def exists_partrec_rankEnumeration_cand {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) (a : ι) (n : ℕ) : Option (List Bool) :=
  (Encodable.decode (α := List Bool × ℕ) n).bind fun xt =>
    (Nat.Partrec.Code.evaln xt.2 c (Encodable.encode (a, xt.1))).map fun _ => xt.1

private theorem exists_partrec_rankEnumeration_primrec_cand {ι : Type} [Primcodable ι]
    (c : Nat.Partrec.Code) :
    Primrec (fun p : ι × ℕ => exists_partrec_rankEnumeration_cand c p.1 p.2) := by
  have hev : Primrec (fun p : ι × (List Bool × ℕ) =>
      Nat.Partrec.Code.evaln p.2.2 c (Encodable.encode (p.1, p.2.1))) :=
    Nat.Partrec.Code.primrec_evaln.comp <| Primrec.pair
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const c))
      (Primrec.encode.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
  have hmap : Primrec (fun p : ι × (List Bool × ℕ) =>
      (Nat.Partrec.Code.evaln p.2.2 c (Encodable.encode (p.1, p.2.1))).map fun _ => p.2.1) :=
    Primrec.option_map hev <| Primrec₂.mk <|
      (show Primrec (fun p : (ι × (List Bool × ℕ)) × ℕ => p.1.2.1) from
        Primrec.fst.comp <| Primrec.snd.comp <| Primrec.fst.comp Primrec.id)
  have hcont : Primrec₂ fun (p : ι × ℕ) (xt : List Bool × ℕ) =>
      (Nat.Partrec.Code.evaln xt.2 c (Encodable.encode (p.1, xt.1))).map fun _ => xt.1 :=
    Primrec₂.mk <| hmap.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd) hcont

private theorem exists_partrec_rankEnumeration_nth_injective {f : ℕ → Option (List Bool)}
    {i j : ℕ} {x : List Bool} (hi : x ∈ Nat.nthDistinctValue f i)
    (hj : x ∈ Nat.nthDistinctValue f j) : i = j := by
  obtain ⟨m, hm⟩ := Nat.mem_nthDistinctValue_iff.mp hi
  obtain ⟨n, hn⟩ := Nat.mem_nthDistinctValue_iff.mp hj
  let k := max m n
  have hm' : (Nat.distinctValues f k)[i]? = some x := by
    have hprefix := Nat.distinctValues_prefix f (Nat.le_max_left m n)
    dsimp only [k]
    rw [List.prefix_append_drop hprefix,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]
    exact hm
  have hn' : (Nat.distinctValues f k)[j]? = some x := by
    have hprefix := Nat.distinctValues_prefix f (Nat.le_max_right m n)
    dsimp only [k]
    rw [List.prefix_append_drop hprefix,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1]
    exact hn
  obtain ⟨hmi, hmi_eq⟩ := List.getElem?_eq_some_iff.mp hm'
  obtain ⟨hnj, hnj_eq⟩ := List.getElem?_eq_some_iff.mp hn'
  have hval : (Nat.distinctValues f k)[i] = (Nat.distinctValues f k)[j] := by
    rw [hmi_eq, hnj_eq]
  exact (List.Nodup.getElem_inj_iff (Nat.nodup_distinctValues f k)
    (hi := hmi) (hj := hnj)).mp hval

/-- A uniformly recursively enumerable family of finite sets has a uniform enumeration without
repetitions: every member of `W a` appears exactly once, at a position below the number of
members. -/
theorem exists_partrec_rankEnumeration {ι : Type} [Primcodable ι] {W : ι → Set (List Bool)}
    (hW : REPred fun z : ι × List Bool => z.2 ∈ W z.1) (hfin : ∀ a, (W a).Finite) :
    ∃ e : ι × ℕ →. List Bool, Partrec e ∧
      (∀ a j x, x ∈ e (a, j) → x ∈ W a) ∧
      (∀ a i j x, x ∈ e (a, i) → x ∈ e (a, j) → i = j) ∧
      ∀ a x, x ∈ W a → ∃ j, j < (W a).ncard ∧ x ∈ e (a, j) := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hW
  let cand (a : ι) (n : ℕ) := exists_partrec_rankEnumeration_cand c a n
  have hcand : Primrec (fun p : ι × ℕ => cand p.1 p.2) :=
    exists_partrec_rankEnumeration_primrec_cand c
  let e (p : ι × ℕ) := Nat.nthDistinctValue (cand p.1) p.2
  have he : Partrec e := by
    change Partrec₂ (fun a j => Nat.nthDistinctValue (cand a) j)
    exact Partrec.nthDistinctValue (Primrec₂.mk hcand)
  have hrange (a : ι) : {x : List Bool | ∃ n, cand a n = some x} = W a := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      simp only [exists_partrec_rankEnumeration_cand, cand, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hn
      obtain ⟨⟨y, t⟩, hdec, z, hz, hxy⟩ := hn
      cases hxy
      have hdom : (c.eval (Encodable.encode (a, y))).Dom :=
        Part.dom_iff_mem.mpr ⟨z, Nat.Partrec.Code.evaln_sound hz⟩
      exact (hc (a, y)).2 hdom
    · intro hx
      have hdom : (c.eval (Encodable.encode (a, x))).Dom := (hc (a, x)).1 hx
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hz
      have ht' : Nat.Partrec.Code.evaln t c (Encodable.encode (a, x)) = some z :=
        Option.mem_def.mp ht
      have ht'' : Nat.Partrec.Code.evaln t c
          (Nat.pair (Encodable.encode a) (Encodable.encode x)) = some z := by
        simpa only [Encodable.encode_prod_val] using ht'
      refine ⟨Encodable.encode (x, t), ?_⟩
      simp only [cand, exists_partrec_rankEnumeration_cand, Encodable.encodek,
        Option.bind_some, Option.map_eq_some_iff]
      exact ⟨z, ht'', trivial⟩
  have hrange_finite (a : ι) : {x : List Bool | ∃ n, cand a n = some x}.Finite := by
    rw [hrange]
    exact hfin a
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro a j x hx
    change x ∈ Nat.nthDistinctValue (cand a) j at hx
    obtain ⟨n, hn⟩ := Nat.exists_eq_some_of_mem_nthDistinctValue hx
    have hy : x ∈ W a := by
      simp only [exists_partrec_rankEnumeration_cand, cand, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hn
      obtain ⟨⟨y, t⟩, hdec, z, hz, hxy⟩ := hn
      cases hxy
      exact (hc (a, y)).2 (Part.dom_iff_mem.mpr ⟨z, Nat.Partrec.Code.evaln_sound hz⟩)
    exact hy
  · intro a i j x hxi hxj
    change x ∈ Nat.nthDistinctValue (cand a) i at hxi
    change x ∈ Nat.nthDistinctValue (cand a) j at hxj
    exact exists_partrec_rankEnumeration_nth_injective hxi hxj
  · intro a x hx
    have hdom : (c.eval (Encodable.encode (a, x))).Dom := (hc (a, x)).1 hx
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hz
    have ht' : Nat.Partrec.Code.evaln t c (Encodable.encode (a, x)) = some z :=
      Option.mem_def.mp ht
    have ht'' : Nat.Partrec.Code.evaln t c
        (Nat.pair (Encodable.encode a) (Encodable.encode x)) = some z := by
      simpa only [Encodable.encode_prod_val] using ht'
    have hseen : cand a (Encodable.encode (x, t)) = some x := by
      simp only [cand, exists_partrec_rankEnumeration_cand, Encodable.encodek,
        Option.bind_some, Option.map_eq_some_iff]
      exact ⟨z, ht'', trivial⟩
    obtain ⟨j, hj, hjx⟩ := Nat.exists_mem_nthDistinctValue_of_finite
      (hrange_finite a) hseen
    refine ⟨j, ?_, ?_⟩
    · simpa only [hrange] using hj
    · change x ∈ Nat.nthDistinctValue (cand a) j at hjx
      exact hjx

/-- A prefix-free code of indices followed by exactly `t a` bits, read as a position in an
enumeration `e`, is a prefix-free partial recursive decoder. The position is the number whose
binary digits, least significant first and padded with zeros, are the `t a` bits. -/
theorem exists_partrec_fixedWidthDecoder {ι : Type} [Primcodable ι] {d : List Bool →. ι}
    (hd : Partrec d) (hpf : InformationTheory.IsPrefixFree {p | (d p).Dom})
    {t : ι → ℕ} (ht : Computable t) {e : ι × ℕ →. List Bool} (he : Partrec e) :
    ∃ D : List Bool →. List Bool, Partrec D ∧
      InformationTheory.IsPrefixFree {q | (D q).Dom} ∧
      ∀ (q x : List Bool), x ∈ D q ↔
        ∃ (p : List Bool) (a : ι) (b : List Bool), q = p ++ b ∧ a ∈ d p ∧ b.length = t a ∧
          x ∈ e (a, b.foldr Nat.bit 0) := by
  classical
  obtain ⟨split, hsplit, hsplit_spec⟩ := exists_partrec_prefixSplit hd hpf
  have hlen : Computable fun z : ι × List Bool => decide (z.2.length = t z.1) := by
    have h₁ : Computable (fun z : ι × List Bool => z.2.length) :=
      Computable.list_length.comp Computable.snd
    have h₂ : Computable (fun z : ι × List Bool => t z.1) :=
      ht.comp Computable.fst
    have hle₁ : ComputablePred fun z : ι × List Bool => z.2.length ≤ t z.1 :=
      ComputablePred.nat_le h₁ h₂
    have hle₂ : ComputablePred fun z : ι × List Bool => t z.1 ≤ z.2.length :=
      ComputablePred.nat_le h₂ h₁
    have heq : ComputablePred fun z : ι × List Bool => z.2.length = t z.1 :=
      (Cslib.ForMathlib.ComputablePred.and hle₁ hle₂).of_eq fun _ => by omega
    exact heq.decide
  have hindex : Computable fun z : ι × List Bool => (z.1, z.2.foldr Nat.bit 0) :=
    Computable.pair Computable.fst
      (Primrec.list_foldr_nat_bit.to_comp.comp Computable.snd)
  have hEval : Partrec fun z : ι × List Bool => e (z.1, z.2.foldr Nat.bit 0) :=
    he.comp hindex
  let tail : ι × List Bool →. List Bool := fun z =>
    cond (decide (z.2.length = t z.1)) (e (z.1, z.2.foldr Nat.bit 0)) Part.none
  have hTail : Partrec tail :=
    Partrec.cond hlen hEval Partrec.none
  let D : List Bool →. List Bool := fun q =>
    (split q).bind tail
  have hTail₂ : Partrec₂ (fun (_ : List Bool) (z : ι × List Bool) => tail z) :=
    (Partrec.comp hTail Computable.snd).to₂
  have hD : Partrec D := by
    exact Partrec.bind hsplit hTail₂
  have hspec (q x : List Bool) : x ∈ D q ↔
      ∃ (p : List Bool) (a : ι) (b : List Bool), q = p ++ b ∧ a ∈ d p ∧
        b.length = t a ∧ x ∈ e (a, b.foldr Nat.bit 0) := by
    simp only [D, tail, Part.mem_bind_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hsplit_mem, hx⟩
      obtain ⟨p, ha, hpq⟩ := (hsplit_spec q a b).mp hsplit_mem
      by_cases hlen' : b.length = t a
      · have hdec : decide (b.length = t a) = true := by simp [hlen']
        have hx' : x ∈ e (a, b.foldr Nat.bit 0) := by
          simpa only [hdec, Bool.cond_true] using hx
        exact ⟨p, a, b, hpq.symm, ha, hlen', hx'⟩
      · have hdec : decide (b.length = t a) = false := by simp [hlen']
        simp only [hdec, Bool.cond_false, Part.notMem_none] at hx
    · rintro ⟨p, a, b, hpq, ha, hlen', hx⟩
      refine ⟨(a, b), (hsplit_spec q a b).2 ⟨p, ha, hpq.symm⟩, ?_⟩
      simpa [hlen'] using hx
  have hdom (q : List Bool) : (D q).Dom ↔
      ∃ (p : List Bool) (a : ι) (b : List Bool), q = p ++ b ∧ a ∈ d p ∧
        b.length = t a ∧ ∃ x, x ∈ e (a, b.foldr Nat.bit 0) := by
    rw [Part.dom_iff_mem]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨p, a, b, hpq, ha, hlen', hx⟩ := hspec q x |>.mp hx
      exact ⟨p, a, b, hpq, ha, hlen', x, hx⟩
    · rintro ⟨p, a, b, hpq, ha, hlen', x, hx⟩
      exact ⟨x, (hspec q x).2 ⟨p, a, b, hpq, ha, hlen', hx⟩⟩
  refine ⟨D, hD, ?_, hspec⟩
  intro q₁ hq₁ q₂ hq₂ hprefix
  obtain ⟨p₁, a₁, b₁, hq₁', ha₁, hlen₁, _⟩ := (hdom q₁).mp hq₁
  obtain ⟨p₂, a₂, b₂, hq₂', ha₂, hlen₂, _⟩ := (hdom q₂).mp hq₂
  have hp₁dom : (d p₁).Dom := Part.dom_iff_mem.mpr ⟨a₁, ha₁⟩
  have hp₂dom : (d p₂).Dom := Part.dom_iff_mem.mpr ⟨a₂, ha₂⟩
  have hpref : p₁ ++ b₁ <+: p₂ ++ b₂ := by
    simpa only [hq₁', hq₂'] using hprefix
  obtain ⟨hpeq, hbprefix⟩ :=
    Cslib.BitString.prefix_append_of_isPrefixFree hpf hp₁dom hp₂dom hpref
  have hae : a₁ = a₂ := Part.mem_unique ha₁ (hpeq ▸ ha₂)
  have hbe : b₁ = b₂ := hbprefix.eq_of_length (by rw [hlen₁, hlen₂, hae])
  calc
    q₁ = p₁ ++ b₁ := hq₁'
    _ = p₂ ++ b₂ := by rw [hpeq, hbe]
    _ = q₂ := hq₂'.symm

/-- A little-endian bit list of minimal length is the canonical `Nat.bits` representation of
its value. -/
private theorem exists_primrec_decodeSdNat_bits_of_length_eq_size {b : List Bool}
    (h : b.length = (b.foldr Nat.bit 0).size) :
    b = (b.foldr Nat.bit 0).bits := by
  induction b with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => cases a <;> simp at h ⊢
    | cons b t' =>
      set m := (b :: t').foldr Nat.bit 0
      have hpos : m ≠ 0 := fun hm => by cases a <;> simp [m, hm] at h
      have hbits := Nat.bits_append_bit m a fun hm => absurd hm hpos
      have hsize : (Nat.bit a m).size = m.size + 1 := by
        simpa only [← Nat.size_eq_bits_len, List.length_cons] using congrArg List.length hbits
      rw [List.foldr_cons, hbits, ← ih (Nat.succ.inj (h.trans hsize))]

/-- The self-delimiting code of a number can be removed from the front of a word by a primitive
recursive function. -/
theorem exists_primrec_decodeSdNat :
    ∃ d : List Bool → Option (ℕ × List Bool), Primrec d ∧
      ∀ (q : List Bool) (n : ℕ) (r : List Bool), d q = some (n, r) ↔ q = sdNat n ++ r := by
  let d : List Bool → Option (ℕ × List Bool) := fun q =>
    (decodeSelfDelimiting? q).bind fun bp =>
      if bp.1.length = (bp.1.foldr Nat.bit 0).size then
        some (bp.1.foldr Nat.bit 0, bp.2)
      else
        none
  have hsome : Primrec fun bp : List Bool × List Bool =>
      some (bp.1.foldr Nat.bit 0, bp.2) :=
    Primrec.option_some.comp <|
      Primrec.pair (Primrec.list_foldr_nat_bit.comp Primrec.fst) Primrec.snd
  have hf : Primrec fun bp : List Bool × List Bool =>
      if bp.1.length = (bp.1.foldr Nat.bit 0).size then
        some (bp.1.foldr Nat.bit 0, bp.2)
      else none :=
    Primrec.ite (primrecPred_length_eq_size_foldr_bit.comp Primrec.fst) hsome
      (Primrec.const Option.none)
  have hd : Primrec d := by
    dsimp only [d]
    exact (Primrec.option_bind primrec_decodeSelfDelimiting? (hf.comp Primrec.snd).to₂).of_eq
      fun q => by
        cases decodeSelfDelimiting? q <;> rfl
  refine ⟨d, hd, ?_⟩
  intro q n r
  constructor
  · intro h
    cases hdecode : decodeSelfDelimiting? q with
    | none => simp [d, hdecode] at h
    | some bp =>
      obtain ⟨b, s⟩ := bp
      simp only [d, hdecode] at h
      simp only [Option.bind_some] at h
      by_cases hcanonical : b.length = (b.foldr Nat.bit 0).size
      · simp only [ite_eq_left hcanonical,Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hn, hr⟩
        subst n
        subst r
        have hbits := exists_primrec_decodeSdNat_bits_of_length_eq_size hcanonical
        have hq := decodeSelfDelimiting?_eq_some_iff.mp hdecode
        calc
          q = selfDelimitingCode b ++ s := hq.symm
          _ = selfDelimitingCode (b.foldr Nat.bit 0).bits ++ s :=
            congrArg (fun z => selfDelimitingCode z ++ s) hbits
          _ = sdNat (b.foldr Nat.bit 0) ++ s := rfl
      · simp [hcanonical] at h
  · intro hq
    have hdecode : decodeSelfDelimiting? q = some (n.bits, r) :=
      decodeSelfDelimiting?_eq_some_iff.mpr (by simpa [sdNat] using hq.symm)
    have hcanonical : n.bits.length = (n.bits.foldr Nat.bit 0).size := by
      rw [Nat.foldr_bit_bits]
      exact Nat.size_eq_bits_len n
    simp [d, hdecode, hcanonical]

/-- The code of a tuple of numbers: the concatenation of their self-delimiting codes. -/
def tupleCode {r : ℕ} (v : Fin r → ℕ) : List Bool :=
  (List.ofFn fun i => sdNat (v i)).flatten

/-- The length of the code of a tuple is the sum of the lengths of the codes of its entries. -/
theorem length_tupleCode {r : ℕ} (v : Fin r → ℕ) :
    (tupleCode v).length = ∑ i, (sdNat (v i)).length := by
  simp [tupleCode, List.length_flatten, List.sum_ofFn]

/-- The strict parser of tuple codes: the tuple and the rest of the word. Each number must be
written in canonical binary (no leading zero digit). -/
def decodeTupleCode? : (r : ℕ) → List Bool → Option ((Fin r → ℕ) × List Bool)
  | 0, q => some (Fin.elim0, q)
  | r + 1, q =>
    match decodeSelfDelimiting? q with
    | none => none
    | some (b, q') =>
      if b.length = (b.foldr Nat.bit 0).size then
        (decodeTupleCode? r q').map fun vr => (Fin.cons (b.foldr Nat.bit 0) vr.1, vr.2)
      else none

private theorem decodeTupleCode?_eq_some_iff_canonicalBits {l : List Bool}
    (h : l.length = (l.foldr Nat.bit 0).size) : l = (l.foldr Nat.bit 0).bits := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => cases a <;> simp at h ⊢
    | cons b t' =>
      set m := (b :: t').foldr Nat.bit 0
      have hpos : m ≠ 0 := fun hm => by cases a <;> simp [m, hm] at h
      have hbits := Nat.bits_append_bit m a fun hm => absurd hm hpos
      have hsize : (Nat.bit a m).size = m.size + 1 := by
        simpa only [← Nat.size_eq_bits_len, List.length_cons] using congrArg List.length hbits
      rw [List.foldr_cons, hbits, ← ih (Nat.succ.inj (h.trans hsize))]

private theorem decodeTupleCode?_eq_some_iff_tupleCode_cons {r : ℕ} (n : ℕ)
    (v : Fin r → ℕ) :
    tupleCode (Fin.cons n v) = sdNat n ++ tupleCode v := by
  simp [tupleCode, List.flatten_cons]

/-- The parser of tuple codes returns `(v, rest)` on `q` exactly when `q` is the code of `v`
followed by `rest`. -/
theorem decodeTupleCode?_eq_some_iff {r : ℕ} {q : List Bool} {v : Fin r → ℕ}
    {rest : List Bool} : decodeTupleCode? r q = some (v, rest) ↔ tupleCode v ++ rest = q := by
  induction r generalizing q rest with
  | zero =>
    constructor
    · intro h
      have hp : (Fin.elim0, q) = (v, rest) := Option.some.inj h
      have hq : q = rest := congrArg Prod.snd hp
      rw [hq]
      simp [tupleCode]
    · intro h
      have hv : v = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      have hq : rest = q := by simpa [tupleCode] using h
      rw [hv, hq]
      simp [decodeTupleCode?]
  | succ r ih =>
    constructor
    · intro h
      simp only [decodeTupleCode?] at h
      cases hd : decodeSelfDelimiting? q with
      | none => simp [hd] at h
      | some bp =>
        rcases bp with ⟨b, q'⟩
        simp only [hd] at h
        by_cases hb : b.length = (b.foldr Nat.bit 0).size
        · simp only [ite_eq_left hb] at h
          cases hc : decodeTupleCode? r q' with
          | none => simp [hc] at h
          | some ws =>
            rcases ws with ⟨w, s⟩
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hv, hs⟩
            have hrec : tupleCode w ++ s = q' := ih.mp hc
            have hcan := decodeTupleCode?_eq_some_iff_canonicalBits hb
            calc
              tupleCode v ++ rest = (sdNat (b.foldr Nat.bit 0) ++ tupleCode w) ++ s := by
                rw [← hv, hs, decodeTupleCode?_eq_some_iff_tupleCode_cons]
              _ = sdNat (b.foldr Nat.bit 0) ++ (tupleCode w ++ s) := List.append_assoc ..
              _ = sdNat (b.foldr Nat.bit 0) ++ q' := by rw [hrec]
              _ = selfDelimitingCode b ++ q' := by
                congr 1
                dsimp [sdNat]
                rw [← hcan]
              _ = q := decodeSelfDelimiting?_eq_some_iff.mp hd
        · simp only [ite_eq_right hb] at h
          cases h
    · intro h
      let n := v 0
      let w : Fin r → ℕ := fun i => v i.succ
      have hv : v = Fin.cons n w := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      rw [hv, decodeTupleCode?_eq_some_iff_tupleCode_cons, List.append_assoc] at h
      have hfirst : decodeSelfDelimiting? q = some (n.bits, tupleCode w ++ rest) := by
        apply decodeSelfDelimiting?_eq_some_iff.mpr
        exact h
      have hlen : n.bits.length = n.size := Nat.size_eq_bits_len n
      simp only [decodeTupleCode?, hfirst, Nat.foldr_bit_bits, ite_eq_left hlen,
        ih.mpr rfl, Option.map_some]
      simp [hv]

private theorem primrec_decodeTupleCode?_finCons (r : ℕ) :
    Primrec₂ (fun n : ℕ => fun f : Fin r → ℕ =>
      (Fin.cons (α := fun _ : Fin (r + 1) => ℕ) n f : Fin (r + 1) → ℕ)) := by
  let _ : Primcodable (Fin r → ℕ) := Primcodable.finArrow
  let _ : Primcodable (Fin (r + 1) → ℕ) := Primcodable.finArrow
  have hVecIn : Primrec (fun f : Fin r → ℕ => (Equiv.vectorEquivFin ℕ r).symm f) := by
    exact (Primrec.encode_iff.mp (Primrec.encode.of_eq fun f =>
      (Encodable.encode_ofEquiv (Equiv.vectorEquivFin ℕ r).symm f).symm))
  have hVecCons : Primrec₂ (fun n : ℕ => fun f : Fin r → ℕ =>
      List.Vector.cons n ((Equiv.vectorEquivFin ℕ r).symm f)) := by
    apply Primrec₂.mk
    exact Primrec.vector_cons.comp Primrec.fst (hVecIn.comp Primrec.snd)
  have hEnc : Primrec₂ (fun n : ℕ => fun f : Fin r → ℕ =>
      Encodable.encode (List.Vector.cons n ((Equiv.vectorEquivFin ℕ r).symm f))) :=
    Primrec.comp₂ Primrec.encode hVecCons
  apply Primrec₂.encode_iff.mp
  exact hEnc.of_eq fun n f => by
    rw [Encodable.encode_ofEquiv (Equiv.vectorEquivFin ℕ (r + 1)).symm
      (Fin.cons (α := fun _ : Fin (r + 1) => ℕ) n f : Fin (r + 1) → ℕ)]
    congr 1

/-- The parser of codes of `r`-tuples of numbers is primitive recursive. -/
theorem primrec_decodeTupleCode? (r : ℕ) : Primrec (decodeTupleCode? r) := by
  induction r with
  | zero =>
    exact Primrec.option_some.comp
      (Primrec.pair (Primrec.const (Fin.elim0 : Fin 0 → ℕ)) Primrec.id)
  | succ r ih =>
    let _ : Primcodable (Fin r → ℕ) := Primcodable.finArrow
    let _ : Primcodable (Fin (r + 1) → ℕ) := Primcodable.finArrow
    have hnum : Primrec fun z : List Bool × (List Bool × List Bool) =>
        z.2.1.foldr Nat.bit 0 :=
      Primrec.list_foldr_nat_bit.comp (Primrec.fst.comp Primrec.snd)
    have hvalid : PrimrecPred fun z : List Bool × (List Bool × List Bool) =>
        z.2.1.length = (z.2.1.foldr Nat.bit 0).size :=
      primrecPred_length_eq_size_foldr_bit.comp (Primrec.fst.comp Primrec.snd)
    have hrec : Primrec fun z : List Bool × (List Bool × List Bool) =>
        decodeTupleCode? r z.2.2 :=
      ih.comp (Primrec.snd.comp Primrec.snd)
    have hmap : Primrec₂ (fun z : List Bool × (List Bool × List Bool) =>
        fun v : (Fin r → ℕ) × List Bool =>
          (Fin.cons (α := fun _ : Fin (r + 1) => ℕ) (z.2.1.foldr Nat.bit 0) v.1, v.2)) := by
      apply Primrec₂.mk
      exact Primrec.pair
        (Primrec₂.comp (primrec_decodeTupleCode?_finCons r)
          (hnum.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    have hfiltered : Primrec fun z : List Bool × (List Bool × List Bool) =>
        if z.2.1.length = (z.2.1.foldr Nat.bit 0).size then
          (decodeTupleCode? r z.2.2).map fun v =>
            (Fin.cons (α := fun _ : Fin (r + 1) => ℕ) (z.2.1.foldr Nat.bit 0) v.1, v.2)
        else none :=
      Primrec.ite hvalid (Primrec.option_map hrec hmap) (Primrec.const none)
    exact (Primrec.option_bind primrec_decodeSelfDelimiting? (Primrec₂.mk hfiltered)).of_eq
      fun q => by
        simp only [decodeTupleCode?]
        cases decodeSelfDelimiting? q <;> rfl

/-- The codes of the tuples of a fixed arity are the domain of a prefix-free partial recursive
decoder. -/
theorem exists_partrec_tupleDecoder (r : ℕ) :
    ∃ d : List Bool →. (Fin r → ℕ), Partrec d ∧
      InformationTheory.IsPrefixFree {p | (d p).Dom} ∧
      ∀ (p : List Bool) (v : Fin r → ℕ), v ∈ d p ↔ p = tupleCode v := by
  let f : List Bool → Option (Fin r → ℕ) := fun q =>
    (decodeTupleCode? r q).bind fun bp => if bp.2 = [] then some bp.1 else none
  have hf : Primrec f :=
    Primrec.option_bind (primrec_decodeTupleCode? r) <| Primrec₂.mk <|
      Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const Option.none)
  let d : List Bool →. (Fin r → ℕ) := fun q => (f q : Part (Fin r → ℕ))
  have hd : Partrec d := by
    change Partrec (fun q => (f q : Part (Fin r → ℕ)))
    exact Computable.ofOption hf.to_comp
  have hspec : ∀ p v, v ∈ d p ↔ p = tupleCode v := by
    intro p v
    constructor
    · intro hv
      obtain ⟨⟨w, rest⟩, hdecode, hfilter⟩ :=
        Option.bind_eq_some_iff.mp (Part.mem_ofOption.mp hv)
      by_cases hrest : rest = []
      · have hwv : w = v := by simpa [hrest] using hfilter
        have hcode := (decodeTupleCode?_eq_some_iff (r := r)).mp hdecode
        subst rest
        subst v
        simpa using hcode.symm
      · simp [hrest] at hfilter
    · intro hp
      subst p
      apply Part.mem_ofOption.mpr
      have hdecode : decodeTupleCode? r (tupleCode v) = some (v, []) :=
        (decodeTupleCode?_eq_some_iff (r := r)).mpr (by simp)
      simp [f, hdecode]
  have hrange : InformationTheory.IsPrefixFree (Set.range (fun v : Fin r → ℕ => tupleCode v)) := by
    intro p hp q hq hpq
    rcases hp with ⟨v, rfl⟩
    rcases hq with ⟨w, rfl⟩
    rcases hpq with ⟨s, hs⟩
    have hleft : decodeTupleCode? r (tupleCode v ++ s) = some (v, s) :=
      (decodeTupleCode?_eq_some_iff (r := r)).mpr rfl
    have hright : decodeTupleCode? r (tupleCode w) = some (w, []) :=
      (decodeTupleCode?_eq_some_iff (r := r)).mpr (by simp)
    rw [hs] at hleft
    have hpair : (v, s) = (w, []) := Option.some.inj (hleft.symm.trans hright)
    exact congrArg tupleCode (congrArg Prod.fst hpair)
  have hpf : InformationTheory.IsPrefixFree {p | (d p).Dom} :=
    hrange.anti fun p hp => by
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hp
      exact ⟨v, (hspec p v).mp hv |>.symm⟩
  exact ⟨d, hd, hpf, hspec⟩

/-- The code of a tuple followed by a program of a prefix-free partial recursive function: again
a prefix-free partial recursive decoder. (The tuple comes first: its code is removed by a total
parser, and no search for the end of the program is needed.) -/
theorem exists_partrec_evalTupleDecoder {e : List Bool →. List Bool} (he : Partrec e)
    (hpf : InformationTheory.IsPrefixFree {p | (e p).Dom}) (r : ℕ) :
    ∃ d : List Bool →. List Bool × (Fin r → ℕ), Partrec d ∧
      InformationTheory.IsPrefixFree {q | (d q).Dom} ∧
      ∀ (q w : List Bool) (v : Fin r → ℕ),
        (w, v) ∈ d q ↔ ∃ p, w ∈ e p ∧ q = tupleCode v ++ p := by
  obtain ⟨tupleDecoder, htupleDecoder, htuplePF, htupleSpec⟩ :=
    exists_partrec_tupleDecoder r
  obtain ⟨split, hsplit, hsplitSpec⟩ := exists_partrec_prefixSplit htupleDecoder htuplePF
  let d : List Bool →. List Bool × (Fin r → ℕ) := fun q =>
    (split q).bind fun vp => (e vp.2).map fun w => (w, vp.1)
  have hshuffle : Computable fun z : ((Fin r → ℕ) × List Bool) × List Bool =>
      (z.2, z.1.1) :=
    Computable.pair Computable.snd (Computable.fst.comp Computable.fst)
  have htail : Partrec fun vp : (Fin r → ℕ) × List Bool =>
      (e vp.2).map fun w => (w, vp.1) := by
    apply Partrec.map (Partrec.comp he Computable.snd)
    exact hshuffle.to₂
  have hd : Partrec d := by
    dsimp [d]
    exact Partrec.bind hsplit (Partrec.comp htail Computable.snd).to₂
  have hspec : ∀ (q w : List Bool) (v : Fin r → ℕ),
      (w, v) ∈ d q ↔ ∃ p, w ∈ e p ∧ q = tupleCode v ++ p := by
    intro q w v
    constructor
    · intro hw
      simp only [d, Part.mem_bind_iff, Part.mem_map_iff] at hw
      obtain ⟨vp, hvp, w', hw', hEq⟩ := hw
      cases hEq
      obtain ⟨z, hz, hzq⟩ := (hsplitSpec q vp.1 vp.2).mp hvp
      have hcode : z = tupleCode vp.1 := (htupleSpec z vp.1).mp hz
      subst z
      exact ⟨vp.2, hw', hzq.symm⟩
    · rintro ⟨p, hp, hq⟩
      apply Part.mem_bind_iff.mpr
      refine ⟨(v, p), ?_, ?_⟩
      · apply (hsplitSpec q v p).2
        refine ⟨tupleCode v, ?_, hq.symm⟩
        exact (htupleSpec (tupleCode v) v).2 rfl
      · exact (Part.mem_map_iff (fun w => (w, v))).mpr ⟨w, hp, rfl⟩
  refine ⟨d, hd, ?_, hspec⟩
  intro q₁ hq₁ q₂ hq₂ hpref
  obtain ⟨⟨w₁, v₁⟩, hw₁⟩ := Part.dom_iff_mem.mp hq₁
  obtain ⟨⟨w₂, v₂⟩, hw₂⟩ := Part.dom_iff_mem.mp hq₂
  obtain ⟨p₁, hp₁, hqForm₁⟩ := (hspec q₁ w₁ v₁).mp hw₁
  obtain ⟨p₂, hp₂, hqForm₂⟩ := (hspec q₂ w₂ v₂).mp hw₂
  rcases hpref with ⟨s, hs⟩
  let c₁ := tupleCode v₁
  let c₂ := tupleCode v₂
  have hC₁ : c₁ <+: q₂ := by
    rw [← hs, hqForm₁]
    exact ⟨p₁ ++ s, by simp [c₁, List.append_assoc]⟩
  have hC₂ : c₂ <+: q₂ := by
    rw [hqForm₂]
    exact ⟨p₂, rfl⟩
  have hcodes : c₁ = c₂ := by
    by_cases hlen : c₁.length ≤ c₂.length
    · have hprefix : c₁ <+: c₂ := by
        rw [List.prefix_iff_eq_take] at hC₁ hC₂ ⊢
        rw [hC₂, List.take_take, Nat.min_eq_left hlen]
        exact hC₁
      exact htuplePF c₁ (Part.dom_iff_mem.mpr ⟨v₁, (htupleSpec c₁ v₁).2 rfl⟩)
        c₂ (Part.dom_iff_mem.mpr ⟨v₂, (htupleSpec c₂ v₂).2 rfl⟩) hprefix
    · have hlen' : c₂.length ≤ c₁.length := Nat.le_of_not_ge hlen
      have hprefix : c₂ <+: c₁ := by
        rw [List.prefix_iff_eq_take] at hC₁ hC₂ ⊢
        rw [hC₁, List.take_take, Nat.min_eq_left hlen']
        exact hC₂
      exact (htuplePF c₂ (Part.dom_iff_mem.mpr ⟨v₂, (htupleSpec c₂ v₂).2 rfl⟩)
        c₁ (Part.dom_iff_mem.mpr ⟨v₁, (htupleSpec c₁ v₁).2 rfl⟩) hprefix).symm
  have htails : p₁ ++ s = p₂ := by
    apply List.append_right_injective c₁
    calc
      c₁ ++ (p₁ ++ s) = (c₁ ++ p₁) ++ s := by simp [List.append_assoc]
      _ = q₁ ++ s := by rw [hqForm₁]
      _ = q₂ := hs
      _ = c₂ ++ p₂ := hqForm₂
      _ = c₁ ++ p₂ := by rw [hcodes]
  have hprefPrograms : p₁ <+: p₂ := ⟨s, htails⟩
  have hprograms : p₁ = p₂ := hpf p₁ (Part.dom_iff_mem.mpr ⟨w₁, hp₁⟩)
    p₂ (Part.dom_iff_mem.mpr ⟨w₂, hp₂⟩) hprefPrograms
  calc
    q₁ = c₁ ++ p₁ := hqForm₁
    _ = c₂ ++ p₂ := by rw [hcodes, hprograms]
    _ = q₂ := hqForm₂.symm

/-! ### Bounds -/

/-- Node 1.6 (bound by enumeration). Let `W a` be a uniformly recursively enumerable family of
sets of strings with at most `2 ^ t a` members, `t` computable, and let `d` be a partial recursive
function with prefix-free domain (a prefix-free code of indices). Then every member of `W a` has
complexity at most `|p| + t a + O(1)` for every code `p` of `a`. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_of_rePred (hU : IsOptimalPrefix U)
    {ι : Type} [Primcodable ι] {W : ι → Set (List Bool)}
    (hW : REPred fun p : ι × List Bool => p.2 ∈ W p.1)
    {t : ι → ℕ} (ht : Computable t) (hcard : ∀ a, (W a).encard ≤ 2 ^ t a)
    {d : List Bool →. ι} (hd : Partrec d)
    (hpf : InformationTheory.IsPrefixFree {p | (d p).Dom}) :
    ∃ c : ℕ, ∀ (p : List Bool) (a : ι) (x : List Bool), a ∈ d p → x ∈ W a →
      U.ecomplexity x ≤ ((p.length + t a + c : ℕ) : ℕ∞) := by
  have hcard' : ∀ a, (W a).Finite ∧ (W a).ncard ≤ 2 ^ t a := by
    intro a
    exact Set.encard_le_coe_iff_finite_ncard_le.mp (hcard a)
  obtain ⟨e, he, _, _, he_complete⟩ :=
    exists_partrec_rankEnumeration hW (fun a => (hcard' a).1)
  obtain ⟨D, hD, hD_pf, hD_spec⟩ := exists_partrec_fixedWidthDecoder hd hpf ht he
  obtain ⟨c, hc⟩ := hU.minorizes D hD hD_pf
  refine ⟨c, fun p a x ha hx => ?_⟩
  obtain ⟨j, hj, hj_mem⟩ := he_complete a x hx
  have hj_pow : j < 2 ^ t a := Nat.lt_of_lt_of_le hj (hcard' a).2
  have hj_bits : j.bits.length ≤ t a := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 hj_pow
  let b := j.bits ++ List.replicate (t a - j.bits.length) false
  have hb_len : b.length = t a := by
    dsimp [b]
    simp only [List.length_append, List.length_replicate]
    omega
  have hb_val : b.foldr Nat.bit 0 = j := by
    dsimp [b]
    rw [Nat.foldr_bit_append_replicate_false, Nat.foldr_bit_bits]
  have hxD : x ∈ D (p ++ b) := by
    apply (hD_spec (p ++ b) x).2
    refine ⟨p, a, b, rfl, ha, hb_len, ?_⟩
    simpa only [hb_val] using hj_mem
  calc
    U.ecomplexity x ≤ (p ++ b).length + c := hc (p ++ b) x hxD
    _ = ((p.length + t a + c : ℕ) : ℕ∞) := by
      simp only [List.length_append, Nat.cast_add]
      rw [hb_len]

/-- Node 1.7(a). The bound by enumeration for indices that are tuples of numbers, coded by the
concatenation of their self-delimiting codes. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_sum_sdNat (hU : IsOptimalPrefix U) {r : ℕ}
    {W : (Fin r → ℕ) → Set (List Bool)}
    (hW : REPred fun p : (Fin r → ℕ) × List Bool => p.2 ∈ W p.1)
    {t : (Fin r → ℕ) → ℕ} (ht : Computable t) (hcard : ∀ v, (W v).encard ≤ 2 ^ t v) :
    ∃ c : ℕ, ∀ (v : Fin r → ℕ) (x : List Bool), x ∈ W v →
      U.ecomplexity x ≤ ((∑ i, (sdNat (v i)).length + t v + c : ℕ) : ℕ∞) := by
  obtain ⟨d, hd, hpf, hdecode⟩ := exists_partrec_tupleDecoder r
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_le_of_rePred hW ht hcard hd hpf
  refine ⟨c, fun v x hx => ?_⟩
  have hv : v ∈ d (tupleCode v) := (hdecode (tupleCode v) v).2 rfl
  calc
    U.ecomplexity x ≤ ((tupleCode v).length + t v + c : ℕ) := hc _ _ _ hv hx
    _ = ((∑ i, (sdNat (v i)).length + t v + c : ℕ) : ℕ∞) := by
      rw [length_tupleCode]

/-- Node 1.7(b). The bound by enumeration for indices that consist of a string `w` and a tuple of
numbers, coded by the self-delimiting codes followed by a shortest description of `w`. -/
theorem IsOptimalPrefix.exists_ecomplexity_le_ecomplexity_add_sum_sdNat
    (hU : IsOptimalPrefix U) {r : ℕ} {W : List Bool × (Fin r → ℕ) → Set (List Bool)}
    (hW : REPred fun p : (List Bool × (Fin r → ℕ)) × List Bool => p.2 ∈ W p.1)
    {t : List Bool × (Fin r → ℕ) → ℕ} (ht : Computable t)
    (hcard : ∀ a, (W a).encard ≤ 2 ^ t a) :
    ∃ c : ℕ, ∀ (w : List Bool) (v : Fin r → ℕ) (x : List Bool), x ∈ W (w, v) →
      U.ecomplexity x ≤
        U.ecomplexity w + ((∑ i, (sdNat (v i)).length + t (w, v) + c : ℕ) : ℕ∞) := by
  obtain ⟨eval, heval, hgraph⟩ := hU.partrec
  have heval_pf : InformationTheory.IsPrefixFree {p | (eval p).Dom} := by
    intro p₁ hp₁ p₂ hp₂ hprefix
    apply hU.prefixFree p₁ _ p₂ _ hprefix
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hp₁
      exact ⟨y, (hgraph p₁ y).2 hy⟩
    · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hp₂
      exact ⟨y, (hgraph p₂ y).2 hy⟩
  obtain ⟨d, hd, hdpf, hdecode⟩ := exists_partrec_evalTupleDecoder heval heval_pf r
  obtain ⟨c, hc⟩ := hU.exists_ecomplexity_le_of_rePred hW ht hcard hd hdpf
  refine ⟨c, fun w v x hx => ?_⟩
  obtain ⟨p, hp, hplen⟩ := DescriptionMethod.exists_length_eq_ecomplexity
    (hU.ecomplexity_ne_top w)
  have hidx : (w, v) ∈ d (tupleCode v ++ p) := by
    rw [hdecode]
    exact ⟨p, (hgraph p w).mp hp, rfl⟩
  have hbound := hc (tupleCode v ++ p) (w, v) x hidx hx
  calc
    U.ecomplexity x ≤
        (((tupleCode v ++ p).length + t (w, v) + c : ℕ) : ℕ∞) := hbound
    _ = U.ecomplexity w +
        ((∑ i, (sdNat (v i)).length + t (w, v) + c : ℕ) : ℕ∞) := by
      rw [List.length_append, length_tupleCode, ← hplen]
      exact_mod_cast (by omega :
        (∑ i, (sdNat (v i)).length) + p.length + t (w, v) + c =
          p.length + ((∑ i, (sdNat (v i)).length) + t (w, v) + c))

/-- Node 1.9. A computable map increases the complexity by at most a constant. -/
theorem IsOptimalPrefix.exists_ecomplexity_map_le (hU : IsOptimalPrefix U)
    {φ : List Bool → List Bool} (hφ : Computable φ) :
    ∃ c : ℕ, ∀ x : List Bool, U.ecomplexity (φ x) ≤ U.ecomplexity x + c := by
  obtain ⟨eval, heval, hprod⟩ := hU.partrec
  let evalφ : List Bool →. List Bool := fun p => (eval p).map φ
  have hevalφ : Partrec evalφ := heval.map (hφ.comp Computable.snd).to₂
  have hpf : InformationTheory.IsPrefixFree {p | (evalφ p).Dom} :=
    hU.prefixFree.anti fun p hp => by
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hp
      obtain ⟨x, hx, -⟩ := (Part.mem_map_iff φ).mp hy
      exact ⟨x, (hprod p x).mpr hx⟩
  obtain ⟨c, hc⟩ := hU.minorizes evalφ hevalφ hpf
  refine ⟨c, fun x => ?_⟩
  by_cases hx : U.ecomplexity x = ⊤
  · simp [hx]
  · obtain ⟨p, hp, hlen⟩ := exists_length_eq_ecomplexity hx
    simpa only [hlen] using
      hc p (φ x) ((Part.mem_map_iff φ).mpr ⟨x, (hprod p x).mp hp, rfl⟩)

end Cslib.Kolmogorov
