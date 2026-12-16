/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.TruthTable
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import KolmogorovFrontier.RandomStringsOracle.Classes.BPPWithOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier

/-!
# Nonadaptive oracle procedures and randomized truth-table reductions

A nonadaptive procedure computes all its oracle queries from the input, without access to the
answers, and then applies a combiner to the input and to the word of answers; both stages are
polynomial time. This is the shape of the library's `PolyTimeTruthTableReducible`, with an
arbitrary output type.

## Main definitions

* `Cslib.Complexity.NonadaptiveProc`, `Cslib.Complexity.NonadaptiveProc.run`.
* `Cslib.Complexity.BPPTruthTable`: the problems decided with bounded error by nonadaptive
  procedures with oracle `A` reading polynomially long random strings.

## Main results

* `Cslib.Complexity.NonadaptiveProc.computableInPolyTimeWithOracle_run`: a nonadaptive procedure
  is polynomial time relative to its oracle.
* `Cslib.Complexity.NonadaptiveProc.exists_comp`: a nonadaptive procedure whose oracle is itself
  decided by a nonadaptive procedure is a nonadaptive procedure.
* `Cslib.Complexity.BPPTruthTable_subset_BPPWithOracle`,
  `Cslib.Complexity.PolyTimeReducible.mem_BPPTruthTable`,
  `Cslib.Complexity.PolyTimeTruthTableReducible.mem_BPPTruthTable`.
-/

@[expose] public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α β I J O : Type}

/-- A nonadaptive oracle procedure with inputs `I` and outputs `O`: the number of queries, the
queries themselves and the combiner of the answers, all computable in polynomial time. The
queries are computed without access to the answers. -/
structure NonadaptiveProc (encI : I ↪ List Bool) (encO : O ↪ List Bool) where
  /-- The number of queries on an input. -/
  count : I → ℕ
  /-- The query with a given index. -/
  query : I × ℕ → List Bool
  /-- The combiner: the output computed from the input and the word of answers. -/
  combine : I × List Bool → O
  /-- The number of queries is computable in polynomial time, in unary. -/
  count_polyTime : ComputableInPolyTime count encI encUnary
  /-- The queries are computable in polynomial time. -/
  query_polyTime : ComputableInPolyTime query (encProd encI encUnary) encBits
  /-- The combiner is computable in polynomial time. -/
  combine_polyTime : ComputableInPolyTime combine (encProd encI encBits) encO

namespace NonadaptiveProc

variable {encI : I ↪ List Bool} {encJ : J ↪ List Bool} {encO : O ↪ List Bool}

/-- The output of a nonadaptive procedure on the input `i` with oracle `B`: the combiner applied
to the answers of `B` to the queries. -/
noncomputable def run (P : NonadaptiveProc encI encO) (B : Set (List Bool)) (i : I) : O :=
  P.combine (i, truthTableAnswers (P.query ⁻¹' B) P.count i)

/-- The output depends only on the answers to the queries asked. -/
theorem run_congr (P : NonadaptiveProc encI encO) {B B' : Set (List Bool)} {i : I}
    (h : ∀ j < P.count i, P.query (i, j) ∈ B ↔ P.query (i, j) ∈ B') :
    P.run B i = P.run B' i := by
  classical
  unfold run
  congr 1
  simp only [Prod.mk.injEq]
  constructor
  · trivial
  apply List.ext_getElem
  · simp only [length_truthTableAnswers]
  · intro j hj₁ hj₂
    simp only [truthTableAnswers, List.getElem_ofFn, Set.mem_preimage]
    change decide (P.query (i, j) ∈ B) = decide (P.query (i, j) ∈ B')
    exact Bool.decide_congr (h j (by simpa only [length_truthTableAnswers] using hj₁))

/-- Node 2.5 (first half). A nonadaptive procedure is polynomial time relative to its oracle. -/
theorem computableInPolyTimeWithOracle_run (P : NonadaptiveProc encI encO)
    (B : Set (List Bool)) : ComputableInPolyTimeWithOracle B (P.run B) encI encO := by
  have hanswers :=
    (computableInPolyTimeWithOracle_truthTableAnswers
      (B := B) P.count_polyTime P.query_polyTime)
  have hbits : encBits '' B = B := Set.image_id B
  rw [hbits] at hanswers
  exact hanswers.map_with (g := fun i ans => P.combine (i, ans)) P.combine_polyTime

section Constructors

variable {O' : Type} {encO' : O' ↪ List Bool}

/-- The pullback of a nonadaptive procedure along a map `f` computable in polynomial time: the
procedure run on `f i`. -/
def preprocess (P : NonadaptiveProc encJ encO) {f : I → J}
    (hf : ComputableInPolyTime f encI encJ) : NonadaptiveProc encI encO where
  count i := P.count (f i)
  query p := P.query (f p.1, p.2)
  combine p := P.combine (f p.1, p.2)
  count_polyTime := P.count_polyTime.comp hf
  query_polyTime := P.query_polyTime.comp
    ((hf.comp (.fst encI encUnary)).prod (.snd encI encUnary))
  combine_polyTime := P.combine_polyTime.comp
    ((hf.comp (.fst encI encBits)).prod (.snd encI encBits))

/-- The pullback runs as the original procedure on the image of the input. -/
@[simp]
theorem run_preprocess (P : NonadaptiveProc encJ encO) {f : I → J}
    (hf : ComputableInPolyTime f encI encJ) (B : Set (List Bool)) (i : I) :
    (P.preprocess hf).run B i = P.run B (f i) := by
  rfl

/-- Postcomposition with a polynomial-time map of the input and the output: `f (i, P.run B i)` is
the run of a nonadaptive procedure. -/
theorem exists_map_with (P : NonadaptiveProc encI encO)
    {f : I × O → O'} (hf : ComputableInPolyTime f (encProd encI encO) encO') :
    ∃ Q : NonadaptiveProc encI encO',
      ∀ B i, Q.run B i = f (i, P.run B i) := by
  refine ⟨{
    count := P.count
    query := P.query
    combine := fun p => f (p.1, P.combine p)
    count_polyTime := P.count_polyTime
    query_polyTime := P.query_polyTime
    combine_polyTime :=
      hf.comp ((ComputableInPolyTime.fst encI encBits).prod P.combine_polyTime)
  }, ?_⟩
  intro B i
  rfl

/-- Flatten the indexed query blocks of a list of inputs in item order. -/
private def exists_map_queryBlocks (P : NonadaptiveProc encJ encO) (items : List J) :
    List (List Bool) :=
  items.flatMap fun j =>
    (List.range (P.count j)).map fun n => P.query (j, n)

/-- Combine consecutive query-answer blocks using the prefix sum of the preceding query counts. -/
private def exists_map_combineList (P : NonadaptiveProc encJ encO) (items : List J)
    (answers : List Bool) : List O :=
  (items.zipIdx).map fun (j, t) =>
    P.combine (j, (answers.drop ((items.take t).map P.count |>.sum)).take (P.count j))

/-- Computing and flattening all per-item query blocks takes polynomial time. -/
private theorem exists_map_queryBlocks_polyTime (P : NonadaptiveProc encJ encO) :
    ComputableInPolyTime (exists_map_queryBlocks P) (encList encJ) (encList encBits) := by
  have hrange : ComputableInPolyTime (fun j : J => List.range (P.count j)) encJ
      (encList encUnary) := ComputableInPolyTime.range.comp P.count_polyTime
  have hblock : ComputableInPolyTime
      (fun j : J => (List.range (P.count j)).map fun n => P.query (j, n)) encJ
      (encList encBits) := by
    exact ComputableInPolyTime.mapWith P.query_polyTime ComputableInPolyTime.id' hrange
  have hblock' : ComputableInPolyTime
      (fun p : List J × J => (List.range (P.count p.2)).map fun n => P.query (p.2, n))
      (encProd (encList encJ) encJ) (encList encBits) :=
    hblock.comp (ComputableInPolyTime.snd (encList encJ) encJ)
  change ComputableInPolyTime
    (fun xs : List J => xs.flatMap fun j =>
      (List.range (P.count j)).map fun n => P.query (j, n))
    (encList encJ) (encList encBits)
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hblock'

/-- The block-slicing combiner is polynomial-time. -/
private theorem exists_map_combineList_polyTime (P : NonadaptiveProc encJ encO) :
    ComputableInPolyTime (fun p : List J × List Bool => exists_map_combineList P p.1 p.2)
      (encProd (encList encJ) encBits) (encList encO) := by
  let encInput := encProd (encList encJ) encBits
  let encBody := encProd encInput (encProd encJ encUnary)
  have htake : ComputableInPolyTime
      (fun p : (List J × List Bool) × (J × ℕ) => p.1.1.take p.2.2)
      encBody (encList encJ) := by
    fun_prop
  have hcounts : ComputableInPolyTime
      (fun p : (List J × List Bool) × (J × ℕ) => (p.1.1.take p.2.2).map P.count)
      encBody (encList encUnary) :=
    (ComputableInPolyTime.map P.count_polyTime).comp htake
  have hoffset : ComputableInPolyTime
      (fun p : (List J × List Bool) × (J × ℕ) =>
        ((p.1.1.take p.2.2).map P.count).sum) encBody encUnary :=
    ComputableInPolyTime.unary_sum.comp hcounts
  have hanswers : ComputableInPolyTime
      (fun p : (List J × List Bool) × (J × ℕ) => p.1.2) encBody encBits := by
    fun_prop
  have hdrop := ComputableInPolyTime.bitsDropWithInput hanswers hoffset
  have hitem : ComputableInPolyTime
      (fun p : (List J × List Bool) × (J × ℕ) => p.2.1) encBody encJ := by
    fun_prop
  have hcountItem := P.count_polyTime.comp hitem
  have hsegment := ComputableInPolyTime.bitsTakeWithInput hdrop hcountItem
  have hargs : ComputableInPolyTime
      (fun p : (List J × List Bool) × (J × ℕ) =>
        (p.2.1, (p.1.2.drop (((p.1.1.take p.2.2).map P.count).sum)).take (P.count p.2.1)))
      encBody (encProd encJ encBits) := hitem.prod hsegment
  have hbody := P.combine_polyTime.comp hargs
  have hitems : ComputableInPolyTime (fun p : List J × List Bool => p.1)
      encInput (encList encJ) := ComputableInPolyTime.fst (encList encJ) encBits
  have hzip : ComputableInPolyTime (fun p : List J × List Bool => p.1.zipIdx)
      encInput (encList (encProd encJ encUnary)) :=
    (ComputableInPolyTime.zipIdx encJ).comp hitems
  simpa only [exists_map_combineList, Function.comp_def] using
    (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hzip)

/-- Slicing a flattened answer word recovers one per-item answer block. -/
private theorem drop_take_queryBlocks_eq_truthTableAnswers (P : NonadaptiveProc encJ encO)
    (B : Set (List Bool)) [DecidablePred (· ∈ B)] (items : List J) {t : ℕ}
    (ht : t < items.length) :
    (((exists_map_queryBlocks P items).map fun q => decide (q ∈ B)).drop
      ((items.take t).map P.count |>.sum)).take (P.count (items[t]'ht)) =
      truthTableAnswers (P.query ⁻¹' B) P.count (items[t]'ht) := by
  classical
  let blocks := items.map fun j =>
    (List.range (P.count j)).map fun n => decide (P.query (j, n) ∈ B)
  have hflat : (exists_map_queryBlocks P items).map (fun q => decide (q ∈ B)) =
      blocks.flatten := by
    simp only [exists_map_queryBlocks, List.map_flatMap, List.map_map,
      Function.comp_def, id_eq, blocks, List.flatten_eq_flatMap, List.flatMap_map]
  have hlengths : blocks.map List.length = items.map P.count := by
    simp [blocks]
  have hoffset : ((blocks.map List.length).take t).sum =
      ((items.take t).map P.count).sum := by
    rw [hlengths, List.map_take]
  have hdrop : ((exists_map_queryBlocks P items).map (fun q => decide (q ∈ B))).drop
      (((items.take t).map P.count).sum) = (blocks.drop t).flatten := by
    rw [hflat, ← hoffset]
    exact List.drop_sum_flatten blocks t
  have hslice := congrArg (fun xs => xs.take (P.count (items[t]'ht))) hdrop
  have htBlocks : t < blocks.length := by simpa [blocks] using ht
  have hblockLength : (blocks[t]'htBlocks).length =
      P.count (items[t]'ht) := by
    simp [blocks]
  rw [List.drop_eq_getElem_cons (l := blocks) htBlocks, List.flatten_cons] at hslice
  rw [List.take_append, hblockLength] at hslice
  simp only [Nat.sub_self, List.take_zero, List.append_nil] at hslice
  have hblock : blocks[t]'htBlocks =
      truthTableAnswers (P.query ⁻¹' B) P.count (items[t]'ht) := by
    rw [truthTableAnswers_eq_map_range]
    simp [blocks]
  have htake : (truthTableAnswers (P.query ⁻¹' B) P.count (items[t]'ht)).take
      (P.count (items[t]'ht)) = truthTableAnswers (P.query ⁻¹' B) P.count (items[t]'ht) := by
    apply (List.take_eq_self_iff _).2
    simp [length_truthTableAnswers]
  rw [hblock] at hslice
  rw [htake] at hslice
  exact hslice

/-- Each output entry uses its recovered answer block, so the batched combiner agrees with the
per-item runs. -/
private theorem exists_map_combineList_eq_map_run (P : NonadaptiveProc encJ encO)
    (B : Set (List Bool)) [DecidablePred (· ∈ B)] (items : List J) :
    exists_map_combineList P items
      ((exists_map_queryBlocks P items).map fun q => decide (q ∈ B)) =
      items.map (fun j => P.run B j) := by
  classical
  apply List.ext_getElem (by simp [exists_map_combineList])
  intro t htLeft htRight
  have ht : t < items.length := by simpa [exists_map_combineList] using htLeft
  have htZip : t < items.zipIdx.length := by simpa only [List.length_zipIdx] using ht
  unfold exists_map_combineList at htLeft ⊢
  simp only [List.getElem_map, List.getElem_zipIdx]
  simp only [Nat.zero_add]
  rw [NonadaptiveProc.run]
  rw [drop_take_queryBlocks_eq_truthTableAnswers P B items ht]


/-- Batching: running a nonadaptive procedure on every entry of a list of inputs computed in
polynomial time is a single nonadaptive procedure returning the list of the outputs. -/
theorem exists_map (P : NonadaptiveProc encJ encO)
    {items : I → List J}
    (hi : ComputableInPolyTime items encI (encList encJ)) :
    ∃ Q : NonadaptiveProc encI (encList encO),
      ∀ B i, Q.run B i = (items i).map (P.run B) := by
  classical
  let queries := fun i => exists_map_queryBlocks P (items i)
  let Q : NonadaptiveProc encI (encList encO) := {
    count := fun i => (queries i).length
    query := fun p => (queries p.1).getD p.2 []
    combine := fun p => exists_map_combineList P (items p.1) p.2
    count_polyTime := by
      dsimp [queries]
      exact (ComputableInPolyTime.length_list encBits).comp
        ((exists_map_queryBlocks_polyTime P).comp hi)
    query_polyTime := by
      dsimp [queries]
      exact ComputableInPolyTime.listGetDWithInput
        ((exists_map_queryBlocks_polyTime P).comp hi |>.comp
          (ComputableInPolyTime.fst encI encUnary))
        (ComputableInPolyTime.snd encI encUnary) []
    combine_polyTime := by
      exact (exists_map_combineList_polyTime P).comp
        ((hi.comp (ComputableInPolyTime.fst encI encBits)).prod
          (ComputableInPolyTime.snd encI encBits))
  }
  refine ⟨Q, ?_⟩
  intro B i
  change exists_map_combineList P (items i)
    (truthTableAnswers (Q.query ⁻¹' B) Q.count i) = (items i).map (P.run B)
  have hanswers : truthTableAnswers (Q.query ⁻¹' B) Q.count i =
      (queries i).map fun q => decide (q ∈ B) := by
    rw [truthTableAnswers_eq_map_range]
    apply List.ext_getElem (by simp [Q, queries])
    intro n hn hlen
    simp only [List.getElem_map, List.getElem_range]
    have hq : n < (queries i).length := by simpa only [List.length_map] using hlen
    change decide ((queries i).getD n [] ∈ B) = decide ((queries i)[n]'hq ∈ B)
    rw [List.getD_eq_getElem (queries i) [] hq]
  rw [hanswers]
  exact exists_map_combineList_eq_map_run P B (items i)

/-- Running a Boolean nonadaptive procedure on the pairs `(i, j)`, `j` along a list computed in
polynomial time from `i`, is a single nonadaptive procedure returning the word of the outputs. -/
theorem exists_map_list_bool {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {list : I → List J} (hlist : ComputableInPolyTime list encI (encList encJ))
    (P : NonadaptiveProc (encProd encI encJ) encBool) :
    ∃ P' : NonadaptiveProc encI encBits,
      ∀ (B : Set (List Bool)) (i : I), P'.run B i = (list i).map fun j => P.run B (i, j) := by
  let items : I → List (I × J) := fun i => (list i).map fun j => (i, j)
  have hitems : ComputableInPolyTime items encI (encList (encProd encI encJ)) := by
    dsimp [items]
    exact ComputableInPolyTime.mapWithInput hlist ComputableInPolyTime.id'
  obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map (P := P) (items := items) hitems
  let P' : NonadaptiveProc encI encBits := {
    count := Q.count
    query := Q.query
    combine := Q.combine
    count_polyTime := Q.count_polyTime
    query_polyTime := Q.query_polyTime
    combine_polyTime := ComputableInPolyTime.listToBits.comp Q.combine_polyTime
  }
  refine ⟨P', ?_⟩
  intro B i
  change Q.run B i = (list i).map fun j => P.run B (i, j)
  simpa only [items, List.map_map, Function.comp_def] using hQ B i

end Constructors

/-- Node 2.3.1 (composition). Let `P₁` be a nonadaptive procedure, `P₂` a nonadaptive procedure
with Boolean output and `g` a polynomial-time map from words to inputs of `P₂`. There is one
nonadaptive procedure `P` such that, whenever an oracle `B₁` is decided by `P₂` with oracle `B`
through `g`, the run of `P` with oracle `B` is the run of `P₁` with oracle `B₁`. -/
theorem exists_comp (P₁ : NonadaptiveProc encI encO) (P₂ : NonadaptiveProc encJ encBool)
    {g : List Bool → J} (hg : ComputableInPolyTime g encBits encJ) :
    ∃ P : NonadaptiveProc encI encO, ∀ B B₁ : Set (List Bool),
      (∀ y, y ∈ B₁ ↔ P₂.run B (g y) = true) → ∀ i, P.run B i = P₁.run B₁ i := by
  classical
  let q : I × ℕ → J := fun p => g (P₁.query p)
  have hq : ComputableInPolyTime q (encProd encI encUnary) encJ :=
    hg.comp P₁.query_polyTime
  obtain ⟨M, hM, hMpoly⟩ :=
    exists_polyTime_truthTableComp_bound P₁.count_polyTime hq P₂.count_polyTime
  let Q : I × ℕ → List Bool := truthTableCompQuery q P₂.query M
  let R : I → ℕ := fun i => P₁.count i * M i
  let c : I × List Bool → O := fun p => P₁.combine (p.1,
    (List.range (P₁.count p.1)).map fun j =>
      P₂.combine (q (p.1, j), (p.2.drop (j * M p.1)).take (P₂.count (q (p.1, j)))))
  have hmap : ComputableInPolyTime (fun p : I × List Bool =>
      (List.range (P₁.count p.1)).map fun j =>
        P₂.combine (q (p.1, j), (p.2.drop (j * M p.1)).take (P₂.count (q (p.1, j)))))
      (encProd encI encBits) (encList encBool) := by
    apply ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (P₁.count_polyTime.comp (ComputableInPolyTime.fst encI encBits)))
    let inputEnc := encProd (encProd encI encBits) encUnary
    have hinput : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.1)
        inputEnc (encProd encI encBits) := ComputableInPolyTime.fst _ _
    have hi : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.1.1)
        inputEnc encI := (ComputableInPolyTime.fst encI encBits).comp hinput
    have hbits : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.1.2)
        inputEnc encBits := (ComputableInPolyTime.snd encI encBits).comp hinput
    have hindex : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.2)
        inputEnc encUnary := ComputableInPolyTime.snd _ _
    have hpair : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => (p.1.1, p.2))
        inputEnc (encProd encI encUnary) := hi.prod hindex
    have hquery : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => q (p.1.1, p.2))
        inputEnc encJ := hq.comp hpair
    have hstart : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.2 * M p.1.1)
        inputEnc encUnary := ComputableInPolyTime.unary_mul.comp
          (hindex.prod (hMpoly.comp hi))
    have hcount : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => P₂.count (q (p.1.1, p.2)))
        inputEnc encUnary := P₂.count_polyTime.comp hquery
    have hdrop := ComputableInPolyTime.bitsDropWithInput hbits hstart
    have hslice := ComputableInPolyTime.bitsTakeWithInput hdrop hcount
    exact P₂.combine_polyTime.comp (hquery.prod hslice)
  have hcombine : ComputableInPolyTime c (encProd encI encBits) encO :=
    P₁.combine_polyTime.comp ((ComputableInPolyTime.fst encI encBits).prod
      (ComputableInPolyTime.listToBits.comp hmap))
  let P : NonadaptiveProc encI encO :=
    { count := R
      query := Q
      combine := c
      count_polyTime := ComputableInPolyTime.unary_mul' P₁.count_polyTime hMpoly
      query_polyTime := by
        exact computableInPolyTime_truthTableCompQuery hq P₂.query_polyTime hMpoly
      combine_polyTime := hcombine }
  refine ⟨P, ?_⟩
  intro B B₁ hB i
  have hblock (j : ℕ) (hj : j < P₁.count i) :
      ((truthTableAnswers (Q ⁻¹' B) R i).drop (j * M i)).take (P₂.count (q (i, j))) =
        truthTableAnswers (P₂.query ⁻¹' B) P₂.count (q (i, j)) := by
    apply truthTableAnswers_drop_take
    · calc
        j * M i + P₂.count (q (i, j)) ≤ j * M i + M i := Nat.add_le_add_left (hM i j hj) _
        _ = (j + 1) * M i := by rw [Nat.succ_mul]
        _ ≤ P₁.count i * M i := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    · intro k hk
      exact truthTableCompQuery_mul_add q P₂.query M i j (lt_of_lt_of_le hk (hM i j hj))
  have houter :
      truthTableAnswers (P₁.query ⁻¹' B₁) P₁.count i =
        (List.range (P₁.count i)).map fun j => P₂.run B (g (P₁.query (i, j))) := by
    rw [truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun j hj => ?_
    simp only [Set.mem_preimage]
    cases hr : P₂.run B (g (P₁.query (i, j))) <;>
      simp [hB (P₁.query (i, j)), hr]
  have hcombined :
      (List.range (P₁.count i)).map (fun j =>
        P₂.combine (q (i, j),
          ((truthTableAnswers (Q ⁻¹' B) R i).drop (j * M i)).take
            (P₂.count (q (i, j))))) =
        (List.range (P₁.count i)).map fun j => P₂.run B (g (P₁.query (i, j))) := by
    refine List.map_congr_left fun j hj => ?_
    rw [hblock j (List.mem_range.mp hj)]
    rfl
  change P₁.combine (i, (List.range (P₁.count i)).map (fun j =>
      P₂.combine (q (i, j),
        ((truthTableAnswers (Q ⁻¹' B) R i).drop (j * M i)).take
          (P₂.count (q (i, j)))))) =
    P₁.combine (i, truthTableAnswers (P₁.query ⁻¹' B₁) P₁.count i)
  exact congrArg (fun answers => P₁.combine (i, answers)) (hcombined.trans houter.symm)

end NonadaptiveProc

/-- The problems decided with bounded error by nonadaptive polynomial-time procedures with oracle
`A` reading polynomially long random strings: randomized polynomial-time truth-table
reducibility to `A`. -/
def BPPTruthTable (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (P : NonadaptiveProc (encProd enc encBits) encBool),
    DecidesWithBoundedError enc p (P.run A) L}

variable {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}

/-- Unfolding membership in `BPPTruthTable`: a bounded-error decision by the run of a nonadaptive
procedure with oracle `A`. -/
theorem mem_BPPTruthTable :
    L ∈ BPPTruthTable A enc ↔
      ∃ (p : Polynomial ℕ) (P : NonadaptiveProc (encProd enc encBits) encBool),
        DecidesWithBoundedError enc p (P.run A) L :=
  Iff.rfl

/-- Node 2.3.2. A randomized truth-table reduction is a randomized Turing reduction. -/
theorem BPPTruthTable_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPPTruthTable A enc ⊆ BPPWithOracle A enc := by
  intro L hL
  obtain ⟨p, P, hdec⟩ := hL
  exact mem_BPPWithOracle.mpr
    ⟨p, P.run A, P.computableInPolyTimeWithOracle_run A, hdec⟩

/-- Node 2.3.2 (error reduction; repetition keeps nonadaptivity). -/
theorem mem_BPPTruthTable_iff_forall_decidesWithErrorExponent :
    L ∈ BPPTruthTable A enc ↔ ∀ q : Polynomial ℕ, ∃ (p : Polynomial ℕ)
      (P : NonadaptiveProc (encProd enc encBits) encBool),
      DecidesWithErrorExponent enc q p (P.run A) L := by
  classical
  constructor
  · intro h q
    obtain ⟨p, P, hdec⟩ := h
    let r : Polynomial ℕ := 6 * q
    let trials : (α × List Bool) → ℕ := fun x => 2 * r.eval (enc x.1).length
    let width : (α × List Bool) → ℕ := fun x => p.eval (enc x.1).length
    let items : (α × List Bool) → List (α × List Bool) := fun x =>
      (Cslib.BitString.listRows (trials x) (width x) x.2).map fun row => (x.1, row)
    have hlen : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encProd enc encBits) encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits)
    have htrials : ComputableInPolyTime trials (encProd enc encBits) encUnary := by
      dsimp [trials]
      exact ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod
          ((ComputableInPolyTime.unary_eval r).comp hlen))
    have hwidth : ComputableInPolyTime width (encProd enc encBits) encUnary := by
      dsimp [width]
      exact (ComputableInPolyTime.unary_eval p).comp hlen
    have hrows : ComputableInPolyTime
        (fun x : α × List Bool => Cslib.BitString.listRows (trials x) (width x) x.2)
        (encProd enc encBits) (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput htrials hwidth (ComputableInPolyTime.snd enc encBits)
    have hitems : ComputableInPolyTime items (encProd enc encBits)
        (encList (encProd enc encBits)) := by
      dsimp [items]
      exact ComputableInPolyTime.mapWithInput hrows (by fun_prop)
    obtain ⟨Q, hQ⟩ := NonadaptiveProc.exists_map (P := P) (items := items) hitems
    let majority : (α × List Bool) × List Bool → Bool := fun x =>
      decide (r.eval (enc x.1.1).length < x.2.countP id)
    have hmajority : ComputableInPolyTime majority
        (encProd (encProd enc encBits) (encList encBool)) encBool := by
      dsimp [majority]
      fun_prop
    obtain ⟨R, hR⟩ := Q.exists_map_with hmajority
    have hrun (x : α × List Bool) :
        R.run A x = repeatMajority enc r p (P.run A) x := by
      rw [hR A x, hQ A x]
      simp [majority, items, trials, width, repeatMajority, repeatVotes, List.map_map,
        Function.comp_def]
    have hstrong : DecidesWithErrorExponent enc q (12 * q * p)
        (repeatMajority enc r p (P.run A)) L := by
      simpa only [DecidesWithErrorExponent, r] using hdec.repeatMajority q
    refine ⟨12 * q * p, R, ?_⟩
    change (PromiseProblem.ofSet L).SolvesWithErrorExponent enc q (12 * q * p) (R.run A)
    change (PromiseProblem.ofSet L).SolvesWithErrorExponent enc q (12 * q * p)
      (repeatMajority enc r p (P.run A)) at hstrong
    intro a
    constructor
    · intro ha
      exact ((hstrong a).1 ha).congr fun z => (hrun (a, List.ofFn z)).symm
    · intro ha
      exact ((hstrong a).2 ha).congr fun z => (hrun (a, List.ofFn z)).symm
  · intro h
    obtain ⟨p, P, hdec⟩ := h 2
    refine ⟨p, P, ?_⟩
    change (PromiseProblem.ofSet L).SolvesWithBoundedError enc p (P.run A)
    have hstrong : (PromiseProblem.ofSet L).SolvesWithErrorExponent enc 2 p (P.run A) := hdec
    exact hstrong.solvesWithBoundedError (fun _ => by norm_num)

open Classical in
/-- Node 2.3.2 with 2.2 (coin-length normalization). A nonadaptive procedure with oracle `A` that
answers correctly on at least two thirds of the random strings of length `m a`, where the number
of coins `m a` is any function of the instance computable in polynomial time (in unary), decides
a problem of `BPPTruthTable A`. -/
theorem mem_BPPTruthTable_of_coinCount (P : NonadaptiveProc (encProd enc encBits) encBool)
    {m : α → ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hdec : ∀ a, 2 * 2 ^ m a ≤
      3 * (Finset.univ.filter fun r : Fin (m a) → Bool =>
        P.run A (a, List.ofFn r) = decide (a ∈ L)).card) :
    L ∈ BPPTruthTable A enc := by
  classical
  obtain ⟨p, hp⟩ := hm.polyBounded.exists_polynomial
  let f : α × List Bool → α × List Bool :=
    fun x => (x.1, x.2.take (m x.1))
  have hf : ComputableInPolyTime f (encProd enc encBits) (encProd enc encBits) := by
    exact (ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits)
        (hm.comp (ComputableInPolyTime.fst enc encBits)))
  let Q : NonadaptiveProc (encProd enc encBits) encBool := P.preprocess hf
  have hQ (a : α) (r : List Bool) :
      Q.run A (a, r) = P.run A (a, r.take (m a)) := by
    simp [Q, f]
  have hdec' : DecidesWithBoundedError enc p (Q.run A) L := by
    rw [DecidesWithBoundedError, PromiseProblem.SolvesWithBoundedError]
    intro a
    change (a ∈ L → BoundedErrorAt enc p (Q.run A) a true) ∧
      (a ∈ Lᶜ → BoundedErrorAt enc p (Q.run A) a false)
    have hcount := BitString.mul_two_pow_le_mul_card_filter_take (hp a)
      (fun w => P.run A (a, w) = decide (a ∈ L)) (hdec a)
    have hQcount :
        2 * 2 ^ p.eval (enc a).length ≤
          3 * (Finset.univ.filter fun r : Fin (p.eval (enc a).length) → Bool =>
            Q.run A (a, List.ofFn r) = decide (a ∈ L)).card := by
      simpa only [hQ] using hcount
    constructor
    · intro ha
      simpa [BoundedErrorAt, ha] using hQcount
    · intro ha
      have hnot : a ∉ L := by simpa using ha
      simpa [BoundedErrorAt, hnot] using hQcount
  exact mem_BPPTruthTable.mpr ⟨p, Q, hdec'⟩

/-- Node 2.3.2. `BPPTruthTable A` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_BPPTruthTable {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {M : Set β} (h : PolyTimeReducible encA encB L M)
    (hM : M ∈ BPPTruthTable A encB) : L ∈ BPPTruthTable A encA := by
  classical
  obtain ⟨f, hf, hLM⟩ := h
  obtain ⟨p, P, hdec⟩ := hM
  let m : α → ℕ := fun a => p.eval (encB (f a)).length
  have hm : ComputableInPolyTime m encA encUnary :=
    (ComputableInPolyTime.unary_eval p).comp
      ((ComputableInPolyTime.encoding_length encB).comp hf)
  have hprep : ComputableInPolyTime (fun x : α × List Bool => (f x.1, x.2))
      (encProd encA encBits) (encProd encB encBits) :=
    (hf.comp (.fst encA encBits)).prod (.snd encA encBits)
  let Q : NonadaptiveProc (encProd encA encBits) encBool := P.preprocess hprep
  have hcount : ∀ a, 2 * 2 ^ m a ≤
      3 * (Finset.univ.filter fun r : Fin (m a) → Bool =>
        Q.run A (a, List.ofFn r) = decide (a ∈ L)).card := by
    intro a
    by_cases ha : a ∈ L
    · have hbound := (hdec (f a)).1 ((hLM a).1 ha)
      simpa only [BoundedErrorAt, m, Q, NonadaptiveProc.run_preprocess, ha, decide_true]
        using hbound
    · have hnot : f a ∉ M := fun hm => ha ((hLM a).2 hm)
      have hbound := (hdec (f a)).2 hnot
      simpa only [BoundedErrorAt, m, Q, NonadaptiveProc.run_preprocess, ha, decide_false]
        using hbound
  exact mem_BPPTruthTable_of_coinCount Q hm hcount

/-- Node 2.3.2. A problem that is polynomial-time truth-table reducible to `A` is in
`BPPTruthTable A`. -/
theorem PolyTimeTruthTableReducible.mem_BPPTruthTable {encA : α ↪ List Bool} {L : Set α}
    (h : PolyTimeTruthTableReducible encA encBits L A) : L ∈ BPPTruthTable A encA := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hL⟩ := h
  let P : NonadaptiveProc (encProd encA encBits) encBool := {
    count := fun p => r p.1
    query := fun p => q (p.1.1, p.2)
    combine := fun p => d (p.1.1, p.2)
    count_polyTime := hr.comp (.fst encA encBits)
    query_polyTime := hq.comp
      (((ComputableInPolyTime.fst encA encBits).comp
        (ComputableInPolyTime.fst (encProd encA encBits) encUnary)).prod
        (ComputableInPolyTime.snd (encProd encA encBits) encUnary))
    combine_polyTime := hd.comp
      (((ComputableInPolyTime.fst encA encBits).comp
        (ComputableInPolyTime.fst (encProd encA encBits) encBits)).prod
        (ComputableInPolyTime.snd (encProd encA encBits) encBits))
  }
  have hrun (a : α) (coins : List Bool) :
      P.run A (a, coins) = d (a, truthTableAnswers (q ⁻¹' A) r a) := by
    simp [NonadaptiveProc.run, P, truthTableAnswers]
  have hcorrect (a : α) : P.run A (a, []) = decide (a ∈ L) := by
    rw [hrun]
    cases hdval : d (a, truthTableAnswers (q ⁻¹' A) r a) <;> simp [hdval, hL a]
  refine ⟨0, P, ?_⟩
  rw [DecidesWithBoundedError, PromiseProblem.SolvesWithBoundedError]
  intro a
  change (a ∈ L → BoundedErrorAt encA 0 (P.run A) a true) ∧
    (a ∈ Lᶜ → BoundedErrorAt encA 0 (P.run A) a false)
  constructor
  · intro ha
    simp [BoundedErrorAt, hcorrect a, ha]
  · intro ha
    have hnot : a ∉ L := ha
    simp [BoundedErrorAt, hcorrect a, hnot]

end Cslib.Complexity
