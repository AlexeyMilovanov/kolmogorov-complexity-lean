/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Kolmogorov.Incompressibility
public import KolmogorovFrontier.RandomStringsOracle.Derandomization.Increase
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# A random string of every length, in polynomial time relative to the random strings

Starting from the empty string, append `false` and move along masks of the small-bias set to a
random string of the next length; a bounded number of moves suffices, so polynomially many oracle
queries find it. This replaces Lemma 42 of Allender, Buhrman, Koucký, van Melkebeek and
Ronneburger, *Power from random strings*, for prefix-free complexity and the exact threshold.

## Main definitions

* `Cslib.Kolmogorov.expandMasks`: one round of translations by the masks.

## Main results

* `Cslib.Kolmogorov.IsOptimalPrefix.exists_mem_iterate_expandMasks_mem_randomStrings`: one step.
* `Cslib.Kolmogorov.IsOptimalPrefix.exists_longRandom`: the theorem.
-/

@[expose] public section

namespace Cslib.Kolmogorov

open DescriptionMethod BitString Cslib.Complexity Turing.MultiTapeTM

variable {U : DescriptionMethod (List Bool)}

/-- One round: the strings of `L` together with all their translates by the masks
`poweringMasks m (m ^ 3)`. -/
def expandMasks (m : ℕ) (L : List (List Bool)) : List (List Bool) :=
  L ++ L.flatMap fun x => (poweringMasks m (m ^ 3)).map (List.zipWith Bool.xor x)

/-- The size of the list after `c` rounds. -/
theorem length_iterate_expandMasks_le (m c : ℕ) (L : List (List Bool)) :
    ((expandMasks m)^[c] L).length ≤ ((poweringMasks m (m ^ 3)).length + 1) ^ c * L.length := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Function.iterate_succ_apply']
      calc
        (expandMasks m ((expandMasks m)^[c] L)).length =
            ((poweringMasks m (m ^ 3)).length + 1) *
              ((expandMasks m)^[c] L).length := by
          simp [expandMasks, List.length_append, List.length_flatMap, List.length_map,
            Nat.add_mul, Nat.add_comm, Nat.mul_comm]
        _ ≤ ((poweringMasks m (m ^ 3)).length + 1) *
              (((poweringMasks m (m ^ 3)).length + 1) ^ c * L.length) :=
          Nat.mul_le_mul_left _ ih
        _ = ((poweringMasks m (m ^ 3)).length + 1) ^ c.succ * L.length := by
          simp only [pow_succ]
          ac_rfl

/-- If translating by masks increases the effective complexity of every non-random string of
length `m ≥ m₀`, then for a string `x` of length `m`, after `c` rounds of translations some
string of length `m` is either random or has complexity at least `U.complexity x + c`. -/
private theorem exists_mem_iterate_expandMasks_or_complexity_le
    (hU : IsOptimalPrefix U) {m₀ : ℕ}
    (hIncrease : ∀ m ≥ m₀, ∀ x : List Bool, x.length = m → U.ecomplexity x < m →
      ∃ a ∈ poweringMasks m (m ^ 3),
        U.ecomplexity x < U.ecomplexity (List.zipWith Bool.xor x a))
    {m c : ℕ} (hm : m₀ ≤ m) (x : List Bool) (hx : x.length = m) :
    ∃ y ∈ (expandMasks m)^[c] [x],
      y.length = m ∧
        (y ∈ randomStrings U ∨ U.complexity x + c ≤ U.complexity y) := by
  induction c with
  | zero =>
      refine ⟨x, by simp, hx, Or.inr (by simp)⟩
  | succ c ih =>
      obtain ⟨y, hy, hylen, hycase⟩ := ih
      rcases hycase with hyr | hycomplex
      · refine ⟨y, ?_, hylen, Or.inl hyr⟩
        rw [Function.iterate_succ_apply']
        simp [expandMasks, hy]
      · by_cases hyr : y ∈ randomStrings U
        · refine ⟨y, ?_, hylen, Or.inl hyr⟩
          rw [Function.iterate_succ_apply']
          simp [expandMasks, hy]
        · have hyE : U.ecomplexity y < m := by
            have h := (notMem_randomStrings.mp hyr)
            simpa [hylen] using h
          obtain ⟨a, ha, hinc⟩ := hIncrease m hm y hylen hyE
          let z := List.zipWith Bool.xor y a
          have hmasklen : a.length = m := (poweringMasks_size m (m ^ 3)).2.2 a ha
          have hzlen : z.length = m := by
            simp [z, List.length_zipWith, hylen, hmasklen]
          have hzmem : z ∈ expandMasks m ((expandMasks m)^[c] [x]) := by
            unfold expandMasks
            apply List.mem_append.mpr
            right
            apply List.mem_flatMap.mpr ⟨y, hy, ?_⟩
            exact List.mem_map.mpr ⟨a, ha, rfl⟩
          have hincCast : (U.complexity y : ℕ∞) < (U.complexity z : ℕ∞) := by
            simpa only [hU.natCast_complexity y, hU.natCast_complexity z] using hinc
          have hincNat : U.complexity y < U.complexity z := by
            exact_mod_cast hincCast
          refine ⟨z, ?_, hzlen, Or.inr ?_⟩
          · rw [Function.iterate_succ_apply']
            exact hzmem
          · omega

/-- There are constants `c` and `m₀` such that for every random string `u` of length `n` with
`m₀ ≤ n + 1`, some string obtained from `u ++ [false]` by `c` rounds of translations is random.
All these strings have length `n + 1`. -/
theorem IsOptimalPrefix.exists_mem_iterate_expandMasks_mem_randomStrings
    (hU : IsOptimalPrefix U) :
    ∃ c m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n + 1 → ∀ u ∈ randomStrings U, u.length = n →
      ∃ y ∈ (expandMasks (n + 1))^[c] [u ++ [false]],
        y.length = n + 1 ∧ y ∈ randomStrings U := by
  obtain ⟨c₁, hc₁⟩ := hU.exists_ecomplexity_le_append_false
  obtain ⟨m₀, hIncrease⟩ := hU.exists_mask_ecomplexity_lt
  refine ⟨c₁ + 1, m₀, fun n hn u hu hlen => ?_⟩
  have huE : (n : ℕ∞) ≤ U.ecomplexity u := by
    simpa [hlen] using (mem_randomStrings.mp hu)
  have huCast : n ≤ U.complexity u := by
    have h := huE
    rw [← hU.natCast_complexity u] at h
    exact_mod_cast h
  have happendCast : U.complexity u ≤ U.complexity (u ++ [false]) + c₁ := by
    have h := hc₁ u
    rw [← hU.natCast_complexity u, ← hU.natCast_complexity (u ++ [false])] at h
    exact_mod_cast h
  have hstart : n - c₁ ≤ U.complexity (u ++ [false]) := by omega
  have hstartlen : (u ++ [false]).length = n + 1 := by simp [hlen]
  obtain ⟨y, hy, hylen, hycase⟩ :=
    exists_mem_iterate_expandMasks_or_complexity_le hU hIncrease hn
      (u ++ [false]) hstartlen
  refine ⟨y, hy, hylen, ?_⟩
  rcases hycase with hyr | hycomplex
  · exact hyr
  · have hybound : n + 1 ≤ U.complexity y := by omega
    rw [mem_randomStrings, hylen, ← hU.natCast_complexity y]
    exact_mod_cast hybound

/-- Every string obtained by rounds of translations from a list of strings of length `m` has
length `m`. -/
theorem length_of_mem_iterate_expandMasks {m c : ℕ} {L : List (List Bool)}
    (hL : ∀ x ∈ L, x.length = m) {y : List Bool}
    (hy : y ∈ (expandMasks m)^[c] L) : y.length = m := by
  induction c generalizing L y with
  | zero =>
      simpa using hL y hy
  | succ c ih =>
      rw [Function.iterate_succ_apply'] at hy
      simp only [expandMasks, List.mem_append, List.mem_flatMap, List.mem_map] at hy
      rcases hy with hy | ⟨x, hx, a, ha, hxy⟩
      · exact ih hL hy
      · have hxlen := ih hL hx
        have halen := (poweringMasks_size m (m ^ 3)).2.2 a ha
        rw [← hxy]
        simp [List.length_zipWith, hxlen, halen]

set_option maxHeartbeats 1600000 in
-- The composition traverses a nested encoded table and needs deeper reduction than the default.
private theorem computableInPolyTime_iterate_expandMasks_oneRound :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => expandMasks p.1 p.2)
      (encProd encUnary (encList encBits)) (encList encBits) := by
  let encInput := encProd encUnary (encList encBits)
  have hfst : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.1)
      encInput encUnary := by
    fun_prop
  have hpow : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.1 ^ 3)
      encInput encUnary := (ComputableInPolyTime.unary_pow 3).comp hfst
  have hparams : ComputableInPolyTime (fun p : ℕ × List (List Bool) => (p.1, p.1 ^ 3))
      encInput (encProd encUnary encUnary) := hfst.prod hpow
  have hmasks : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => poweringMasks p.1 (p.1 ^ 3))
      encInput (encList encBits) := by
    exact ComputableInPolyTime.comp
      (f := fun p : ℕ × ℕ => poweringMasks p.1 p.2)
      (g := fun p : ℕ × List (List Bool) => (p.1, p.1 ^ 3))
      (encIn := encInput) (encMid := encProd encUnary encUnary) (encOut := encList encBits)
      BitString.poweringMasks_polyTime hparams
  have hlist : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2)
      encInput (encList encBits) := by
    fun_prop
  have hsource : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool => poweringMasks q.1.1 (q.1.1 ^ 3))
      (encProd encInput encBits) (encList encBits) := by
    exact ComputableInPolyTime.comp
      (f := fun p : ℕ × List (List Bool) => poweringMasks p.1 (p.1 ^ 3))
      (g := fun q : (ℕ × List (List Bool)) × List Bool => q.1)
      (encIn := encProd encInput encBits) (encMid := encInput) (encOut := encList encBits)
      hmasks (ComputableInPolyTime.fst encInput encBits)
  have hzipArgs : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × List Bool) × List Bool => (q.1.2, q.2))
      (encProd (encProd encInput encBits) encBits) (encProd encBits encBits) := by
    fun_prop
  have hzip : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × List Bool) × List Bool =>
        q.1.2.zipWith Bool.xor q.2)
      (encProd (encProd encInput encBits) encBits) encBits := by
    exact (ComputableInPolyTime.bitsZipWith Bool.xor).comp hzipArgs
  have htranslated : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool =>
        (poweringMasks q.1.1 (q.1.1 ^ 3)).map (fun a => q.2.zipWith Bool.xor a))
      (encProd encInput encBits) (encList encBits) := by
    exact ComputableInPolyTime.mapWithInput hsource hzip
  have htranslations : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) =>
        p.2.flatMap fun x => (poweringMasks p.1 (p.1 ^ 3)).map (fun a => x.zipWith Bool.xor a))
      encInput (encList encBits) := by
    exact ComputableInPolyTime.flatMapWithInput hlist htranslated
  have hjoined := (ComputableInPolyTime.listAppend encBits).comp (hlist.prod htranslations)
  simpa [expandMasks, Function.comp_def, encInput] using hjoined

/-- For a fixed number `c` of rounds, the list after `c` rounds is computable in polynomial time
from `m` in unary and the initial list. -/
theorem computableInPolyTime_iterate_expandMasks (c : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => (expandMasks p.1)^[c] p.2)
      (encProd encUnary (encList encBits)) (encList encBits) := by
  induction c with
  | zero =>
      simpa using (ComputableInPolyTime.snd encUnary (encList encBits))
  | succ c ih =>
      have hiterate :
          (fun p : ℕ × List (List Bool) => (expandMasks p.1)^[c.succ] p.2) =
            fun p => expandMasks p.1 ((expandMasks p.1)^[c] p.2) := by
        funext p
        rw [Function.iterate_succ_apply']
      rw [hiterate]
      exact computableInPolyTime_iterate_expandMasks_oneRound.comp
        ((ComputableInPolyTime.fst encUnary (encList encBits)).prod ih)

/-- One step of the search, in polynomial time relative to `A`: from `u`, a string of length
`|u| + 1` that lies in `A` whenever some string obtained from `u ++ [false]` by `c` rounds of
translations lies in `A`. -/
private def exists_polyTime_maskSuccessor_pick
    (p : List Bool × (List (List Bool) × List Bool)) : List Bool :=
  (((p.2.1.zip p.2.2).find? fun q => q.2).map Prod.fst).getD (p.1 ++ [false])

private theorem exists_polyTime_maskSuccessor_pick_length
    (u : List Bool) (cs : List (List Bool)) (answers : List Bool) (m : ℕ)
    (hcs : ∀ x ∈ cs, x.length = m)
    (hfallback : (u ++ [false]).length = m) :
    (exists_polyTime_maskSuccessor_pick (u, (cs, answers))).length = m := by
  cases hfind : (cs.zip answers).find? (fun q => q.2) with
  | none =>
      simp [exists_polyTime_maskSuccessor_pick, hfind, hfallback]
  | some q =>
      have hq : q ∈ cs.zip answers := List.mem_of_find?_eq_some hfind
      have hqcs : q.1 ∈ cs := (List.of_mem_zip hq).1
      simp [exists_polyTime_maskSuccessor_pick, hfind, hcs q.1 hqcs]

open Classical in
private theorem exists_polyTime_maskSuccessor_pick_mem
    (A : Set (List Bool)) (u : List Bool) (cs : List (List Bool)) (answers : List Bool)
    (hanswers : answers = cs.map fun y => decide (y ∈ A))
    (haccepted : ∃ y ∈ cs, y ∈ A) :
    exists_polyTime_maskSuccessor_pick (u, (cs, answers)) ∈ A := by
  classical
  induction cs generalizing answers u with
  | nil =>
      rcases haccepted with ⟨y, hy, _⟩
      simp at hy
  | cons x xs ih =>
      cases answers with
      | nil =>
          simp [List.map_cons] at hanswers
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hanswers
          by_cases hx : x ∈ A
          · have hb : b = true := by simpa [hx] using hanswers.1
            simp only [exists_polyTime_maskSuccessor_pick, List.zip_cons_cons,
              List.find?_cons, hb, Option.map_some, Option.getD_some]
            exact hx
          · have hb : b = false := by simpa [hx] using hanswers.1
            rcases haccepted with ⟨y, hy, hyA⟩
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact (hx hyA).elim
            · have hrec := ih (answers := bs) (u := u) hanswers.2 ⟨y, hy, hyA⟩
              simpa [exists_polyTime_maskSuccessor_pick, List.zip_cons_cons, hb] using hrec

/-- For every oracle set `A` and number of rounds `c` there is a function computable in
polynomial time with oracle `A` that maps a string `u` to a string `f u` of length `u.length + 1`,
and `f u ∈ A` whenever some string obtained from `u ++ [false]` by `c` rounds of translations
lies in `A`. -/
theorem exists_polyTime_maskSuccessor (A : Set (List Bool)) (c : ℕ) :
    ∃ f : List Bool → List Bool,
      ComputableInPolyTimeWithOracle A f encBits encBits ∧
      ∀ u, (f u).length = u.length + 1 ∧
        ((∃ y ∈ (expandMasks (u.length + 1))^[c] [u ++ [false]], y ∈ A) →
          f u ∈ A) := by
  classical
  let candidates : List Bool → List (List Bool) := fun u =>
    (expandMasks (u.length + 1))^[c] [u ++ [false]]
  let answers : List Bool → List Bool := fun u =>
    (candidates u).map fun y => decide (y ∈ A)
  let f : List Bool → List Bool := fun u =>
    exists_polyTime_maskSuccessor_pick (u, (candidates u, answers u))
  have hargs : ComputableInPolyTime
      (fun u : List Bool => (u.length + 1, [u ++ [false]])) encBits
      (encProd encUnary (encList encBits)) := by
    fun_prop
  have hcandidates : ComputableInPolyTime candidates encBits (encList encBits) := by
    convert (computableInPolyTime_iterate_expandMasks c).comp hargs using 1
    funext u
    rfl
  have hanswers : ComputableInPolyTimeWithOracle A answers encBits encBits := by
    simpa only [answers] using
      (Cslib.Complexity.computableInPolyTimeWithOracle_map_mem A).preprocess hcandidates
  have hpair : ComputableInPolyTimeWithOracle A
      (fun u => (candidates u, answers u)) encBits (encProd (encList encBits) encBits) :=
    hcandidates.computableInPolyTimeWithOracle A |>.prod hanswers
  have hpick : ComputableInPolyTime
      exists_polyTime_maskSuccessor_pick
      (encProd encBits (encProd (encList encBits) encBits)) encBits := by
    unfold exists_polyTime_maskSuccessor_pick
    let input : (List Bool × (List (List Bool) × List Bool)) ↪ List Bool :=
      encProd encBits (encProd (encList encBits) encBits)
    have hzip : ComputableInPolyTime
        (fun p : List Bool × (List (List Bool) × List Bool) => p.2.1.zip p.2.2)
        input (encList (encProd encBits encBool)) := by
      fun_prop
    have hfind : ComputableInPolyTime
        (fun p : List Bool × (List (List Bool) × List Bool) =>
          (p.2.1.zip p.2.2).find? fun q => q.2)
        input (encSilentOption (encProd encBits encBool)) := by
      apply ComputableInPolyTime.findWithInput hzip
      fun_prop
    have hmap : ComputableInPolyTime
        (fun p : List Bool × (List (List Bool) × List Bool) =>
          ((p.2.1.zip p.2.2).find? fun q => q.2).map Prod.fst)
        input (encSilentOption encBits) := by
      apply hfind.optionMapWithInput
      fun_prop
    have hfallback : ComputableInPolyTime
        (fun p : List Bool × (List (List Bool) × List Bool) => p.1 ++ [false])
        input encBits := by
      fun_prop
    exact hmap.optionGetDWithInput hfallback
  refine ⟨f, ?_, ?_⟩
  · simpa only [f] using hpair.map_with (g := fun u p =>
      exists_polyTime_maskSuccessor_pick (u, p)) hpick
  · intro u
    have hstart : (u ++ [false]).length = u.length + 1 := by simp
    have hcandidateLength : ∀ y ∈ candidates u, y.length = u.length + 1 := by
      intro y hy
      apply length_of_mem_iterate_expandMasks (m := u.length + 1)
        (L := [u ++ [false]])
      · intro x hx
        simp only [List.mem_singleton] at hx
        simp [hx]
      · simpa only [candidates] using hy
    constructor
    · unfold f
      exact exists_polyTime_maskSuccessor_pick_length u (candidates u) (answers u)
        (u.length + 1) hcandidateLength hstart
    · intro hsome
      have hanswerSpec : answers u = (candidates u).map fun y => decide (y ∈ A) := rfl
      exact exists_polyTime_maskSuccessor_pick_mem A u (candidates u) (answers u)
        hanswerSpec (by simpa only [candidates] using hsome)

end Cslib.Kolmogorov

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Iterating `n` times, from a fixed start, a step that is polynomial time relative to `A` and
lengthens its argument by one is polynomial time relative to `A` in `n` written in unary. -/
theorem ComputableInPolyTimeWithOracle.lengthIterate {A : Set (List Bool)}
    {step : List Bool → List Bool}
    (hstep : ComputableInPolyTimeWithOracle A step encBits encBits)
    (hlen : ∀ u, (step u).length = u.length + 1) (u₀ : List Bool) :
    ComputableInPolyTimeWithOracle A (fun n : ℕ => step^[n] u₀) encUnary encBits := by
  obtain ⟨program, hprogram, hrealizes⟩ := hstep
  let resize (u v : List Bool) :=
    v.take (u.length + 1) ++ List.replicate (u.length + 1 - v.length) false
  have hresize_length (u v : List Bool) : (resize u v).length = u.length + 1 := by
    simp only [resize, List.length_append, List.length_take, List.length_replicate]
    omega
  have hresize_eq (u v : List Bool) (hv : v.length = u.length + 1) : resize u v = v := by
    simp [resize, hv]
  have hresize : ComputableInPolyTime
      (fun p : List Bool × List Bool => resize p.1 p.2)
      (encProd encBits encBits) encBits := by
    let takeCount : List Bool × List Bool → ℕ := fun p => p.1.length + 1
    have htakeCount : ComputableInPolyTime takeCount (encProd encBits encBits) encUnary := by
      fun_prop
    have hleft : ComputableInPolyTime (fun p : List Bool × List Bool =>
        p.2.take (takeCount p)) (encProd encBits encBits) encBits := by
      exact ComputableInPolyTime.bitsTake.comp
        ((ComputableInPolyTime.snd encBits encBits).prod htakeCount)
    let padCount : List Bool × List Bool → ℕ := fun p => p.1.length + 1 - p.2.length
    have hpadCount : ComputableInPolyTime padCount (encProd encBits encBits) encUnary := by
      fun_prop
    have hright : ComputableInPolyTime (fun p : List Bool × List Bool =>
        List.replicate (padCount p) false) (encProd encBits encBits) encBits :=
      ComputableInPolyTime.bitsReplicate false |>.comp hpadCount
    change ComputableInPolyTime (fun p : List Bool × List Bool =>
      p.2.take (p.1.length + 1) ++ List.replicate (p.1.length + 1 - p.2.length) false)
      (encProd encBits encBits) encBits
    exact ComputableInPolyTime.bitsAppend hleft hright
  let guardedStep : List Bool → WordQueryComp Unit (List Bool) :=
    fun u => (resize u) <$> program u
  let probStep : List Bool → Probability.FunctionOracleComp Unit (List Bool) := fun u =>
    OracleComp.interpret ProbOracleComp.query (guardedStep u)
  have hprobStep : Probability.IsOraclePPTOn encBits encBits probStep := by
    simpa only [probStep, guardedStep, OracleComp.interpret_map] using
      (hprogram.map_with hresize).isOraclePPTOn
  let invariant : ℕ → ℕ → List Bool → Prop := fun _ i s => s.length = u₀.length + i
  have hcount : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := by
    fun_prop
  have hinitial : ComputableInPolyTime (fun _ : ℕ => u₀) encUnary encBits := by
    fun_prop
  have hbase : ∀ n, invariant n 0 u₀ := by
    intro n
    simp [invariant]
  have hpreserve : ∀ n i state, i < n → invariant n i state →
      ∀ next ∈ OracleComp.support (probStep state), invariant n (i + 1) next := by
    intro n i state hi hinv next hnext
    dsimp only [probStep, guardedStep] at hnext
    rw [OracleComp.interpret_map] at hnext
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    change (resize state v).length = u₀.length + (i + 1)
    rw [hresize_length, hinv]
    omega
  have hsize : PolyBounded (fun n : ℕ => (encUnary n).length)
      (fun n => u₀.length + n + 1) := by
    refine PolyBounded.of_forall_le (u₀.length + 1) 1 (fun n => ?_)
    simp only [encUnary_apply, List.length_replicate]
    nlinarith
  have hbound : ∀ n i state, i ≤ n → invariant n i state →
      (encBits state).length ≤ u₀.length + n + 1 := by
    intro n i state hi hinv
    change state.length ≤ u₀.length + n + 1
    omega
  have hloop := (Probability.IsOraclePPTOn.iterate_spec hcount hinitial hprobStep
    invariant hbase hpreserve hsize hbound).1
  have hdetStep : ∀ u,
      OracleComp.interpret (m := Id) (languageOracle A) (guardedStep u) = step u := by
    intro u
    dsimp [guardedStep]
    rw [OracleComp.interpret_map, hrealizes u]
    exact hresize_eq u (step u) (hlen u)
  have hprogram_eq : ∀ n,
      OracleComp.interpret ProbOracleComp.query (OracleComp.iterate n guardedStep u₀) =
        OracleComp.iterate n probStep u₀ := by
    intro n
    simp only [OracleComp.interpret_iterate, probStep]
  refine ⟨fun n => OracleComp.iterate n guardedStep u₀, ?_, ?_⟩
  · have hcongr := Probability.IsOraclePPTOn.congr hloop
      (fun n State oracle s =>
        congrArg (fun p => ProbOracleComp.runWith oracle p s) (hprogram_eq n).symm)
    exact hcongr.isOraclePolyTimeOn
  · intro n
    rw [OracleComp.interpret_id_iterate (languageOracle A) n guardedStep u₀]
    change (fun u => OracleComp.interpret (m := Id) (languageOracle A)
      (guardedStep u))^[n] u₀ = step^[n] u₀
    exact congrArg (fun f : List Bool → List Bool => f^[n] u₀) (funext hdetStep)

end Cslib.Complexity

namespace Cslib.Kolmogorov

open DescriptionMethod BitString Cslib.Complexity Turing.MultiTapeTM

variable {U : DescriptionMethod (List Bool)}

/-- One step of the search for random strings: a deterministic polynomial-time word-query program
that, with oracle the random strings, extends every random string `u` with `m₀ ≤ |u| + 1` to a
random string of length `|u| + 1`. -/
theorem IsOptimalPrefix.exists_longRandom_step (hU : IsOptimalPrefix U) :
    ∃ (m₀ : ℕ) (step : List Bool → WordQueryComp Unit (List Bool)),
      Cslib.Probability.IsOraclePPTOn encBits encBits
        (fun u => OracleComp.interpret ProbOracleComp.query (step u)) ∧
      ∀ u ∈ randomStrings U, m₀ ≤ u.length + 1 →
        let y := OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (step u)
        y.length = u.length + 1 ∧ y ∈ randomStrings U := by
  obtain ⟨c, m₀, hgood⟩ := exists_mem_iterate_expandMasks_mem_randomStrings hU
  obtain ⟨f, hf, hfspec⟩ := exists_polyTime_maskSuccessor (randomStrings U) c
  obtain ⟨program, hprogram, hrealizes⟩ := hf
  refine ⟨m₀, program, hprogram.isOraclePPTOn, ?_⟩
  intro u hu hm
  obtain ⟨y, hy, _, hyRandom⟩ := hgood u.length hm u hu rfl
  have hcand : ∃ y ∈ (expandMasks (u.length + 1))^[c] [u ++ [false]],
      y ∈ randomStrings U := ⟨y, hy, hyRandom⟩
  have hspec := hfspec u
  change (OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (program u)).length =
      u.length + 1 ∧
    OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (program u) ∈
      randomStrings U
  rw [hrealizes u]
  exact ⟨hspec.1, hspec.2 hcand⟩

/-- Node 9.2.6. A random string of every length is computable in polynomial time relative to the
random strings, from the length written in unary. -/
theorem IsOptimalPrefix.exists_longRandom (hU : IsOptimalPrefix U) :
    ∃ z : ℕ → List Bool, (∀ n, (z n).length = n ∧ z n ∈ randomStrings U) ∧
      ComputableInPolyTimeWithOracle (randomStrings U) z encUnary encBits := by
  classical
  obtain ⟨m₀, rawStep, hrawPPT, hrawOK⟩ := IsOptimalPrefix.exists_longRandom_step hU
  let M := max m₀ 1
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  have hm₀M : m₀ ≤ M := Nat.le_max_left _ _
  let table : Fin M → List Bool := fun i =>
    Classical.choose (DescriptionMethod.exists_length_eq_le_ecomplexity U i.val)
  have htable (i : Fin M) : (table i).length = i.val ∧ table i ∈ randomStrings U := by
    obtain ⟨hl, hc⟩ := Classical.choose_spec
      (DescriptionMethod.exists_length_eq_le_ecomplexity U i.val)
    refine ⟨hl, ?_⟩
    change ((table i).length : ℕ∞) ≤ U.ecomplexity (table i)
    rw [hl]
    exact hc
  let base : List Bool := Classical.choose
    (DescriptionMethod.exists_length_eq_le_ecomplexity U M)
  have hbase : base.length = M ∧ base ∈ randomStrings U := by
    obtain ⟨hl, hc⟩ := Classical.choose_spec
      (DescriptionMethod.exists_length_eq_le_ecomplexity U M)
    refine ⟨hl, ?_⟩
    change (base.length : ℕ∞) ≤ U.ecomplexity base
    rw [hl]
    exact hc
  let idx : ℕ → Fin M := fun n => ⟨n % M, Nat.mod_lt n hMpos⟩
  have hidxVal (n : ℕ) (hn : n < M) : (idx n).val = n := by
    simp only [idx]
    exact Nat.mod_eq_of_lt hn
  have hidxComp : ComputableInPolyTime idx encUnary (encFinEnum (Fin M)) := by
    exact ComputableInPolyTime.unary_finMod hMpos (encFinEnum (Fin M))
  have htableComp : ComputableInPolyTime table (encFinEnum (Fin M)) encBits :=
    ComputableInPolyTime.of_finite table
  let initial : ℕ → List Bool := fun n =>
    if decide (n < M) then table (idx n) else base
  have hcond : ComputableInPolyTime (fun n => decide (n < M)) encUnary encBool := by
    fun_prop
  have hsmallComp : ComputableInPolyTime (fun n => table (idx n)) encUnary encBits :=
    htableComp.comp hidxComp
  have hinitialComp : ComputableInPolyTime initial encUnary encBits := by
    exact hcond.ite hsmallComp (ComputableInPolyTime.const base)
  let count : ℕ → ℕ := fun n => n - M
  have hcountComp : ComputableInPolyTime count encUnary encUnary := by
    fun_prop
  let resize (u v : List Bool) :=
    v.take (u.length + 1) ++ List.replicate (u.length + 1 - v.length) false
  have hresize_length (u v : List Bool) : (resize u v).length = u.length + 1 := by
    simp only [resize, List.length_append, List.length_take, List.length_replicate]
    omega
  have hresize_eq (u v : List Bool) (hv : v.length = u.length + 1) : resize u v = v := by
    simp [resize, hv]
  have hresize : ComputableInPolyTime (fun p : List Bool × List Bool => resize p.1 p.2)
      (encProd encBits encBits) encBits := by
    let takeCount : List Bool × List Bool → ℕ := fun p => p.1.length + 1
    have htakeCount : ComputableInPolyTime takeCount (encProd encBits encBits) encUnary := by
      fun_prop
    have hleft : ComputableInPolyTime (fun p : List Bool × List Bool =>
        p.2.take (takeCount p)) (encProd encBits encBits) encBits := by
      exact ComputableInPolyTime.bitsTake.comp
        ((ComputableInPolyTime.snd encBits encBits).prod htakeCount)
    let padCount : List Bool × List Bool → ℕ := fun p => p.1.length + 1 - p.2.length
    have hpadCount : ComputableInPolyTime padCount (encProd encBits encBits) encUnary := by
      fun_prop
    have hright : ComputableInPolyTime (fun p : List Bool × List Bool =>
        List.replicate (padCount p) false) (encProd encBits encBits) encBits :=
      ComputableInPolyTime.bitsReplicate false |>.comp hpadCount
    change ComputableInPolyTime (fun p : List Bool × List Bool =>
      p.2.take (p.1.length + 1) ++ List.replicate (p.1.length + 1 - p.2.length) false)
      (encProd encBits encBits) encBits
    exact ComputableInPolyTime.bitsAppend hleft hright
  let stepProg : List Bool → WordQueryComp Unit (List Bool) :=
    fun u => resize u <$> rawStep u
  let stepProb : List Bool → Probability.FunctionOracleComp Unit (List Bool) :=
    fun u => OracleComp.interpret ProbOracleComp.query (stepProg u)
  have hstepPPT : Probability.IsOraclePPTOn encBits encBits stepProb := by
    simpa only [stepProb, stepProg, OracleComp.interpret_map] using
      hrawPPT.map_with hresize
  let stepFun : List Bool → List Bool := fun u =>
    OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (stepProg u)
  have hstepLen (u : List Bool) : (stepFun u).length = u.length + 1 := by
    simp only [stepFun, stepProg, OracleComp.interpret_map]
    exact hresize_length u
      (OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (rawStep u))
  have hstepCorrect (u : List Bool) (hu : u ∈ randomStrings U)
      (hlarge : m₀ ≤ u.length + 1) :
      (stepFun u).length = u.length + 1 ∧ stepFun u ∈ randomStrings U := by
    have hraw :
        (OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (rawStep u)).length =
            u.length + 1 ∧
          OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (rawStep u) ∈
            randomStrings U := by
      simpa only using hrawOK u hu hlarge
    constructor
    · exact hstepLen u
    · have heq : stepFun u = resize u
          (OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (rawStep u)) := by
        simp only [OracleComp.interpret_map, stepFun, stepProg]
        rfl
      rw [heq, hresize_eq u _ hraw.1]
      exact hraw.2
  have hinitialLength (n : ℕ) : (initial n).length = min n M := by
    by_cases hn : n < M
    · have htab := htable (idx n)
      simp only [initial, decide_eq_true_eq, ite_eq_left hn]
      rw [htab.1, hidxVal n hn]
      exact (Nat.min_eq_left (Nat.le_of_lt hn)).symm
    · have hnM : M ≤ n := Nat.le_of_not_gt hn
      simp only [initial, decide_eq_true_eq, ite_eq_right hn]
      rw [hbase.1, Nat.min_eq_right hnM]
  let invariant : ℕ → ℕ → List Bool → Prop := fun n i state =>
    state.length = min n M + i
  have hbaseInvariant : ∀ n, invariant n 0 (initial n) := by
    intro n
    simp only [invariant, Nat.add_zero]
    exact hinitialLength n
  have hpreserve : ∀ n i state, i < count n → invariant n i state →
      ∀ next ∈ OracleComp.support (stepProb state), invariant n (i + 1) next := by
    intro n i state hi hinv next hnext
    dsimp only [stepProb, stepProg] at hnext
    rw [OracleComp.interpret_map] at hnext
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    change (resize state v).length = min n M + (i + 1)
    rw [hresize_length, hinv]
    omega
  have hsize : PolyBounded (fun n => (encUnary n).length) (fun n => M + n + 1) := by
    refine PolyBounded.of_forall_le (M + 1) 1 (fun n => ?_)
    simp only [encUnary_apply, List.length_replicate]
    nlinarith
  have hbound : ∀ n i state, i ≤ count n → invariant n i state →
      (encBits state).length ≤ M + n + 1 := by
    intro n i state hi hinv
    change state.length ≤ M + n + 1
    change i ≤ n - M at hi
    simp only [invariant] at hinv
    omega
  have hloop := (Probability.IsOraclePPTOn.iterate_spec hcountComp hinitialComp hstepPPT
    invariant hbaseInvariant hpreserve hsize hbound).1
  let prog : ℕ → WordQueryComp Unit (List Bool) := fun n =>
    OracleComp.iterate (count n) stepProg (initial n)
  let z : ℕ → List Bool := fun n => (stepFun)^[count n] (initial n)
  have hzcalc (n : ℕ) :
      OracleComp.interpret (m := Id) (languageOracle (randomStrings U)) (prog n) = z n := by
    simp only [prog, OracleComp.interpret_id_iterate, stepFun, z]
    rfl
  have hzprop : ∀ n, (z n).length = n ∧ z n ∈ randomStrings U := by
    have hiter : ∀ t, ((stepFun)^[t] base).length = M + t ∧
        (stepFun)^[t] base ∈ randomStrings U := by
      intro t
      induction t with
      | zero => simp [hbase.1, hbase.2]
      | succ t ih =>
        have hlarge : m₀ ≤ ((stepFun)^[t] base).length + 1 := by
          rw [ih.1]
          omega
        have hnext := hstepCorrect ((stepFun)^[t] base) ih.2 hlarge
        rw [Function.iterate_succ_apply']
        constructor
        · rw [hnext.1]
          omega
        · exact hnext.2
    intro n
    by_cases hn : n < M
    · have hcountzero : count n = 0 := by
        dsimp [count]
        exact Nat.sub_eq_zero_of_le (Nat.le_of_lt hn)
      have hz : z n = table (idx n) := by
        simp [z, initial, hn, hcountzero]
      rw [hz]
      have ht := htable (idx n)
      rw [hidxVal n hn] at ht
      exact ht
    · have hnM : M ≤ n := Nat.le_of_not_gt hn
      have hz : z n = (stepFun)^[n - M] base := by
        simp [z, initial, count, hn]
      rw [hz]
      have ht := hiter (n - M)
      constructor
      · rw [ht.1]
        omega
      · exact ht.2
  have hPPT : Probability.IsOraclePPTOn encUnary encBits
      (fun n => OracleComp.interpret ProbOracleComp.query (prog n)) := by
    simpa only [prog, OracleComp.interpret_iterate, stepProb] using hloop
  refine ⟨z, hzprop, ?_⟩
  exact ⟨prog, hPPT.isOraclePolyTimeOn, hzcalc⟩

end Cslib.Kolmogorov
