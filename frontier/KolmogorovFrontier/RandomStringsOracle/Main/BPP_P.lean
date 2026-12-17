/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
public import KolmogorovFrontier.RandomStringsOracle.Derandomization.Fooling
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import Mathlib.Tactic.FunProp

/-!
# `BPP^{R_K} = P^{R_K}`

Relative to the set of random strings of prefix-free Kolmogorov complexity, bounded-error
randomized polynomial time equals deterministic polynomial time (Allender, Buhrman, Koucký, van
Melkebeek and Ronneburger, *Power from random strings*; here for prefix-free complexity with the
exact threshold `|x| ≤ K(x)`).

## Main results

* `Cslib.Complexity.BPPWithOracle_randomStrings_eq_PWithOracle`.
-/

public section

namespace Cslib.Crypto.PRG.NisanWigderson

open Turing.MultiTapeTM

/-- The list generator whose predicate, block size, masks and seed all depend on the input is
computable in polynomial time when the predicate is polynomial time jointly in the input and its
argument and the other three are polynomial time in the input. -/
theorem computableInPolyTime_listGenerator_with {α : Type}
    {enc : α ↪ List Bool} {g : α → List Bool → Bool}
    {block : α → ℕ} {masks : α → List (List Bool)} {seed : α → List Bool}
    (hg : ComputableInPolyTime (fun p : α × List Bool => g p.1 p.2)
      (encProd enc encBits) encBool)
    (hblock : ComputableInPolyTime block enc encUnary)
    (hmasks : ComputableInPolyTime masks enc (encList encBits))
    (hseed : ComputableInPolyTime seed enc encBits) :
    ComputableInPolyTime
      (fun a => listGenerator (g a) (block a) (masks a) (seed a)) enc encBits := by
  have hfst : ComputableInPolyTime (fun p : α × List Bool => p.1)
      (encProd enc encBits) enc := ComputableInPolyTime.fst enc encBits
  have hblock' : ComputableInPolyTime (fun p : α × List Bool => block p.1)
      (encProd enc encBits) encUnary := hblock.comp hfst
  have harg : ComputableInPolyTime
      (fun p : α × List Bool => (restrictMask p.2 (seed p.1)).take (block p.1))
      (encProd enc encBits) encBits := by
    have hrestrict : ComputableInPolyTime
        (fun p : α × List Bool => restrictMask p.2 (seed p.1))
        (encProd enc encBits) encBits := by
      unfold restrictMask
      fun_prop
    exact ComputableInPolyTime.bitsTakeWithInput hrestrict hblock'
  have heval : ComputableInPolyTime
      (fun p : α × List Bool => g p.1 ((restrictMask p.2 (seed p.1)).take (block p.1)))
      (encProd enc encBits) encBool := hg.comp (hfst.prod harg)
  simpa only [listGenerator] using
    (ComputableInPolyTime.mapToBitsWithInput hmasks heval)

end Cslib.Crypto.PRG.NisanWigderson

namespace Cslib.Complexity

open Cslib.BitString Cslib.Crypto.PRG.NisanWigderson Cslib.Probability Finset

open Turing.MultiTapeTM

section Helpers

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-- `Cslib.Complexity.computableInPolyTime_seedDecider` relative to an oracle: the majority vote
of a verifier over all seeds of a generator, when the verifier and the generator are polynomial
time relative to `A` and the number of seeds is polynomial. -/
theorem computableInPolyTimeWithOracle_seedDecider
    {V : α × List Bool → Bool} {gen : α → List Bool → List Bool} {seed : α → ℕ}
    (hV : ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool)
    (hgen : ComputableInPolyTimeWithOracle A
      (fun p : α × List Bool => gen p.1 p.2) (encProd enc encBits) encBits)
    (hseed : ComputableInPolyTime seed enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length) (fun x => 2 ^ seed x)) :
    ComputableInPolyTimeWithOracle A (seedDecider V gen seed) enc encBool := by
  have hV' : ComputableInPolyTimeWithOracle A
      (fun p : (α × List Bool) × List Bool => V (p.1.1, p.2))
      (encProd (encProd enc encBits) encBits) encBool :=
    hV.preprocess (by fun_prop)
  have hVote : ComputableInPolyTimeWithOracle A
      (fun p : α × List Bool => V (p.1, gen p.1 p.2)) (encProd enc encBits) encBool :=
    hV'.comp_with hgen
  have hVotes : ComputableInPolyTimeWithOracle A
      (fun x => (BitString.enumList (seed x)).map fun z => V (x, gen x z)) enc encBits :=
    ComputableInPolyTimeWithOracle.map_list_bool (A := A) (encA := enc) (encB := encBits)
      ([] : List Bool) (Turing.MultiTapeTM.ComputableInPolyTime.bitsEnumList_of_polyBounded
        hseed hbudget) hVote
  unfold seedDecider
  exact hVotes.map Turing.MultiTapeTM.ComputableInPolyTime.bitsStrictMajority

/-- Lookup in a truth table listed along `BitString.enum`: the entry whose number is written in
binary, least significant bit first, by the word `y`; `false` out of range. -/
def enumTableLookup (table y : List Bool) : Bool :=
  table.getD (BitString.boundedBinaryValue table.length y.reverse) false

/-- Looking up a bit string in the table of a Boolean function along `BitString.enum` gives the
value of the function there. -/
theorem enumTableLookup_map_enum {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    enumTableLookup ((BitString.enum n).map f) (List.ofFn x) = f x := by
  rw [enumTableLookup, BitString.enum_eq_ofFn, List.map_ofFn]
  have hidx : BitString.boundedBinaryValue
      (List.ofFn (f ∘ (BitString.equivFin n).symm)).length
      (List.ofFn x).reverse < 2 ^ n := by
    simp only [List.length_ofFn, BitString.boundedBinaryValue_eq,
      BitString.binaryValue_reverse_ofFn]
    rw [Nat.min_eq_right (BitString.equivFin n x).isLt.le]
    exact (BitString.equivFin n x).isLt
  rw [List.getD_ofFn_of_lt _ hidx false]
  apply congrArg f
  apply (BitString.equivFin n).injective
  simp only [Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [List.length_ofFn, BitString.boundedBinaryValue_eq,
    BitString.binaryValue_reverse_ofFn]
  rw [Nat.min_eq_right (BitString.equivFin n x).isLt.le]

open Cslib.Crypto.PRG.NisanWigderson in
/-- The list generator whose predicate is a lookup in a truth table, with the table, block size,
masks and seed computed in polynomial time from the input, is computable in polynomial time. -/
theorem computableInPolyTime_listGenerator_enumTable {γ : Type} {encIn : γ ↪ List Bool}
    {tab : γ → List Bool} {block : γ → ℕ} {masks : γ → List (List Bool)} {seed : γ → List Bool}
    (htab : ComputableInPolyTime tab encIn encBits)
    (hblock : ComputableInPolyTime block encIn encUnary)
    (hmasks : ComputableInPolyTime masks encIn (encList encBits))
    (hseed : ComputableInPolyTime seed encIn encBits) :
    ComputableInPolyTime
      (fun x => listGenerator (enumTableLookup (tab x)) (block x) (masks x) (seed x))
      encIn encBits := by
  have htable : ComputableInPolyTime (fun p : γ × List Bool => tab p.1)
      (encProd encIn encBits) encBits :=
    htab.comp (ComputableInPolyTime.fst encIn encBits)
  have hlength : ComputableInPolyTime (fun p : γ × List Bool => (tab p.1).length)
      (encProd encIn encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp htable
  have hword : ComputableInPolyTime (fun p : γ × List Bool => p.2.reverse)
      (encProd encIn encBits) encBits :=
    ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.snd encIn encBits)
  have hindex : ComputableInPolyTime
      (fun p : γ × List Bool => BitString.boundedBinaryValue (tab p.1).length p.2.reverse)
      (encProd encIn encBits) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hlength hword
  have hlookup : ComputableInPolyTime
      (fun p : γ × List Bool => enumTableLookup (tab p.1) p.2)
      (encProd encIn encBits) encBool := by
    simpa [enumTableLookup] using
      (ComputableInPolyTime.bitsGetDWithInput htable hindex false)
  exact Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_listGenerator_with
    (g := fun x y => enumTableLookup (tab x) y) hlookup hblock hmasks hseed

/-- A procedure that is polynomial time relative to `A` and decides `L` correctly on all instances
of length at least `n₀` shows that `L` is in `P` relative to `A`. -/
theorem mem_PWithOracle_of_eventually_correct {L : Set α} {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle A f enc encBool) (n₀ : ℕ)
    (hcorrect : ∀ a, n₀ ≤ (enc a).length → (a ∈ L ↔ f a = true)) :
    L ∈ PWithOracle A enc := by
  classical
  let shortWords : List (List Bool) :=
    (List.range n₀).flatMap Cslib.BitString.enumList
  let shortYes : List (List Bool) :=
    shortWords.filter fun w => decide (∃ a, enc a = w ∧ a ∈ L)
  let short : α → Bool := fun a => decide ((enc a).length < n₀)
  let patch : α → Bool := fun a => shortYes.any fun w => decide (w = enc a)
  let g : α → Bool := fun a => if short a then patch a else f a
  have hpatch : ∀ a, (enc a).length < n₀ → (patch a = true ↔ a ∈ L) := by
    intro a ha
    change (shortYes.any (fun w => decide (w = enc a)) = true ↔ a ∈ L)
    rw [List.any_eq_true]
    constructor
    · rintro ⟨w, hw, heq⟩
      have heq' : w = enc a := of_decide_eq_true heq
      have hw' : w ∈ shortWords.filter
          (fun w => decide (∃ b, enc b = w ∧ b ∈ L)) := by
        simpa only [shortYes] using hw
      obtain ⟨_, hp⟩ := List.mem_filter.mp hw'
      obtain ⟨b, hb, hbl⟩ := of_decide_eq_true hp
      have hb' : enc b = enc a := hb.trans heq'
      have hba : b = a := enc.injective hb'
      simpa only [hba] using hbl
    · intro haL
      refine ⟨enc a, ?_, decide_eq_true_iff.mpr rfl⟩
      change enc a ∈ shortWords.filter
        (fun w => decide (∃ b, enc b = w ∧ b ∈ L))
      rw [List.mem_filter]
      refine ⟨?_, decide_eq_true_iff.mpr ⟨a, rfl, haL⟩⟩
      apply List.mem_flatMap.mpr
      refine ⟨(enc a).length, List.mem_range.mpr ha, ?_⟩
      exact Cslib.BitString.mem_enumList.mpr rfl
  have hshort : ComputableInPolyTime short enc encBool := by
    dsimp [short]
    exact ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.encoding_length enc).prod (ComputableInPolyTime.const n₀))
  have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits := by
    exact ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl
  have hencPair : ComputableInPolyTime
      (fun p : α × List Bool => enc p.1) (encProd enc encBits) encBits := by
    exact ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
  have htest : ComputableInPolyTime
      (fun p : α × List Bool => decide (p.2 = enc p.1))
      (encProd enc encBits) encBool := by
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd enc encBits) hencPair
  have hpatchComp : ComputableInPolyTime patch enc encBool := by
    dsimp [patch]
    exact ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.const shortYes) htest
  have hselect : ComputableInPolyTime
      (fun q : (Bool × Bool) × Bool => if q.1.1 then q.1.2 else q.2)
      (encProd (encProd encBool encBool) encBool) encBool := by
    fun_prop
  have hfinal : ComputableInPolyTimeWithOracle A g enc encBool := by
    have hparts :=
      (hshort.computableInPolyTimeWithOracle A).prod
        (hpatchComp.computableInPolyTimeWithOracle A) |>.prod hf
    have hselectOracle := hselect.computableInPolyTimeWithOracle A
    simpa only [g, short, patch, Function.comp_def] using hselectOracle.comp hparts
  refine ⟨g, hfinal, ?_⟩
  intro a
  by_cases ha : (enc a).length < n₀
  · have hp := hpatch a ha
    change a ∈ L ↔ (if short a then patch a else f a) = true
    have hs : short a = true := by
      change decide ((enc a).length < n₀) = true
      exact decide_eq_true_iff.mpr ha
    rw [ite_eq_left hs]
    exact hp.symm
  · have hn : n₀ ≤ (enc a).length := Nat.le_of_not_gt ha
    change a ∈ L ↔ (if short a then patch a else f a) = true
    have hs : short a ≠ true := by
      change decide ((enc a).length < n₀) ≠ true
      intro h
      exact ha (decide_eq_true_iff.mp h)
    rw [ite_eq_right hs]
    exact hcorrect a hn

end Helpers

open Cslib.Kolmogorov

variable {U : DescriptionMethod (List Bool)} {α : Type}

/-- The seed length is polynomial-time computable, and the table-driven Nisan--Wigderson
generator is polynomial-time computable with the random-strings oracle, given a random string
`z n` of each length `n` computed with that oracle. -/
private theorem computable_nwSeed_and_tableGenerator
    {enc : α ↪ List Bool} {N κ M : α → ℕ} {z : ℕ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary)
    (hz : ComputableInPolyTimeWithOracle (randomStrings U) z encUnary encBits)
    (hseedBudget : PolyBounded (fun a => (enc a).length)
      (fun a => 2 ^ nwSeed (N a) (κ a))) :
    ComputableInPolyTime (fun a => nwSeed (N a) (κ a)) enc encUnary ∧
      ComputableInPolyTimeWithOracle (randomStrings U)
      (fun q : α × List Bool =>
        listGenerator
          (enumTableLookup ((BitString.enum (nwBlock (N q.1) (κ q.1))).map
            (sbCode (N q.1) (κ q.1) (z (N q.1)))))
          (nwBlock (N q.1) (κ q.1))
          ((nwMasks (N q.1) (κ q.1)).take (M q.1)) q.2)
      (encProd enc encBits) encBits := by
  have hdegree : ComputableInPolyTime (fun q : ℕ × ℕ => smallBiasDegree q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
    unfold smallBiasDegree
    fun_prop
  have hdegree' : ComputableInPolyTime (fun a => smallBiasDegree (N a) (κ a)) enc encUnary :=
    hdegree.comp (hN.prod hκ)
  have hblock : ComputableInPolyTime (fun a => nwBlock (N a) (κ a)) enc encUnary := by
    unfold nwBlock
    fun_prop
  have hseed : ComputableInPolyTime (fun a => nwSeed (N a) (κ a)) enc encUnary := by
    unfold nwSeed nwArity
    fun_prop
  have harity : ComputableInPolyTime (fun a => nwArity (N a) (κ a)) enc encUnary := by
    unfold nwArity
    fun_prop
  have hoverlap : ComputableInPolyTime (fun a => nwArity (N a) (κ a) - 1)
      enc encUnary := by
    unfold nwArity
    fun_prop
  have hNOracle := hN.computableInPolyTimeWithOracle (randomStrings U)
  have hκOracle := hκ.computableInPolyTimeWithOracle (randomStrings U)
  have hparams := ComputableInPolyTimeWithOracle.prod hNOracle hκOracle
  have hzN := ComputableInPolyTimeWithOracle.comp hz hNOracle
  have htableParams := ComputableInPolyTimeWithOracle.prod hparams hzN
  have htable := ComputableInPolyTimeWithOracle.comp
    (computableInPolyTime_table_sbCode.computableInPolyTimeWithOracle (randomStrings U))
    htableParams
  have hmasks : ComputableInPolyTime
      (fun a => (nwMasks (N a) (κ a)).take (M a)) enc (encList encBits) := by
    have h := Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_greedyMasks
      hseed hblock hoverlap hseedBudget
    simpa only [nwMasks] using Turing.MultiTapeTM.ComputableInPolyTime.listTakeWithInput h hM
  let encPair := encProd enc encBits
  have htabPair := ComputableInPolyTimeWithOracle.preprocess htable
    (Turing.MultiTapeTM.ComputableInPolyTime.fst enc encBits)
  have htabPost : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => q.2)
      (encProd encPair encBits) encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd encPair encBits
  have hfstA : ComputableInPolyTime (fun q : (α × List Bool) × List Bool => q.1.1)
      (encProd encPair encBits) enc :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst enc encBits).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encPair encBits)
  have hblockPost : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => nwBlock (N q.1.1) (κ q.1.1))
      (encProd encPair encBits) encUnary := by
    exact hblock.comp hfstA
  have hmasksPost : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool =>
        (nwMasks (N q.1.1) (κ q.1.1)).take (M q.1.1))
      (encProd encPair encBits) (encList encBits) := by
    exact hmasks.comp hfstA
  have hseedPost : ComputableInPolyTime
      (fun q : (α × List Bool) × List Bool => q.1.2)
      (encProd encPair encBits) encBits := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.snd enc encBits).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.fst encPair encBits)
  have hpost := computableInPolyTime_listGenerator_enumTable htabPost hblockPost
    hmasksPost hseedPost
  refine ⟨hseed, ?_⟩
  exact ComputableInPolyTimeWithOracle.comp_with
    (hpost.computableInPolyTimeWithOracle (randomStrings U)) htabPair

/-- The Nisan--Wigderson generator fools the normalized verifier on all sufficiently long inputs,
so its seed majority decides membership in `L` there. -/
private theorem exists_mem_iff_seedDecider_eq_true
    (hU : IsOptimalPrefix U) {enc : α ↪ List Bool} {L : Set α} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} {program : α × List Bool → WordQueryComp Unit Bool}
    {z : ℕ → List Bool} {gen : α → List Bool → List Bool}
    (hprogram : IsOraclePPTOn (encProd enc encBits) encBool
      (fun x => OracleComp.interpret ProbOracleComp.query (program x)))
    (hV : ∀ x, OracleComp.interpret (m := Id) (languageOracle (randomStrings U))
      (program x) = V x)
    (hdec : DecidesWithBoundedError enc p V L)
    (hp : ∀ n, 1 ≤ p.eval n)
    (hq : ∀ (a : α) (r : BitString (p.eval (enc a).length)),
      ∀ q ∈ OracleComp.queriesWith (languageOracle (randomStrings U))
        (program (a, List.ofFn r)), q.2.length ≤ p.eval (enc a).length)
    (hz : ∀ n, (z n).length = n ∧ z n ∈ randomStrings U)
    (hmaskBound : ∀ a,
      p.eval (enc a).length ≤
        (nwMasks (drN (enc a).length (p.eval (enc a).length))
          (drKappa (p.eval (enc a).length))).length)
    (hGen : ∀ a
      (s : BitString (nwSeed (drN (enc a).length (p.eval (enc a).length))
        (drKappa (p.eval (enc a).length)))),
      gen a (List.ofFn s) = List.ofFn (generator
        (nwDesign (drN (enc a).length (p.eval (enc a).length))
          (drKappa (p.eval (enc a).length)) (p.eval (enc a).length) (hmaskBound a))
        (sbCode (drN (enc a).length (p.eval (enc a).length))
          (drKappa (p.eval (enc a).length)) (z (drN (enc a).length (p.eval (enc a).length)))) s)) :
    ∃ n₀, ∀ a, n₀ ≤ (enc a).length →
      (a ∈ L ↔ seedDecider V gen
        (fun a => nwSeed (drN (enc a).length (p.eval (enc a).length))
          (drKappa (p.eval (enc a).length))) a = true) := by
  obtain ⟨n₀, hfool⟩ := IsOptimalPrefix.exists_forall_abs_sub_lt hU hprogram hV hq hp hz
  refine ⟨n₀, fun a hn₀ => ?_⟩
  have hf := hfool a (enc a).length (p.eval (enc a).length) rfl rfl hn₀ (hmaskBound a)
  have hgap :
      |(#{s : BitString (nwSeed (drN (enc a).length (p.eval (enc a).length))
          (drKappa (p.eval (enc a).length))) | V (a, gen a (List.ofFn s)) = true} : ℝ) /
          2 ^ nwSeed (drN (enc a).length (p.eval (enc a).length))
            (drKappa (p.eval (enc a).length)) -
        acceptCount V a (p.eval (enc a).length) / 2 ^ p.eval (enc a).length| < 1 / 6 := by
    have hfilter :
        (Finset.univ.filter fun s : BitString
          (nwSeed (drN (enc a).length (p.eval (enc a).length))
            (drKappa (p.eval (enc a).length))) =>
          V (a, gen a (List.ofFn s)) = true) =
        (Finset.univ.filter fun s : BitString
          (nwSeed (drN (enc a).length (p.eval (enc a).length))
            (drKappa (p.eval (enc a).length))) =>
          V (a, List.ofFn (generator
            (nwDesign (drN (enc a).length (p.eval (enc a).length))
              (drKappa (p.eval (enc a).length)) (p.eval (enc a).length) (hmaskBound a))
            (sbCode (drN (enc a).length (p.eval (enc a).length))
              (drKappa (p.eval (enc a).length))
              (z (drN (enc a).length (p.eval (enc a).length)))) s)) = true) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hGen a s]
    have hf' :
        |(#{s : BitString (nwSeed (drN (enc a).length (p.eval (enc a).length))
            (drKappa (p.eval (enc a).length))) | V (a, gen a (List.ofFn s)) = true} : ℝ) /
            2 ^ nwSeed (drN (enc a).length (p.eval (enc a).length))
              (drKappa (p.eval (enc a).length)) -
          acceptCount V a (p.eval (enc a).length) /
            2 ^ p.eval (enc a).length| < 1 / 10 := by
      simpa only [hfilter, acceptCount] using hf
    exact lt_trans hf' (by norm_num)
  have hyes : a ∈ L → 2 * 2 ^ p.eval (enc a).length ≤
      3 * acceptCount V a (p.eval (enc a).length) := by
    intro ha
    have h := hdec a
    change (a ∈ L → BoundedErrorAt enc p V a true) ∧
      (a ∉ L → BoundedErrorAt enc p V a false) at h
    simpa [BoundedErrorAt, acceptCount] using h.1 ha
  have hno : a ∉ L → 3 * acceptCount V a (p.eval (enc a).length) ≤
      2 ^ p.eval (enc a).length := by
    intro ha
    have h := hdec a
    change (a ∈ L → BoundedErrorAt enc p V a true) ∧
      (a ∉ L → BoundedErrorAt enc p V a false) at h
    exact (boundedErrorAt_false_iff).mp (h.2 ha)
  exact (seedDecider_eq_true_iff hyes hno gen
    (fun a => nwSeed (drN (enc a).length (p.eval (enc a).length))
      (drKappa (p.eval (enc a).length))) hgap).symm

/-- Node 9.4.5. Relative to the random strings, `BPP` lies inside `P`. -/
theorem BPPWithOracle_randomStrings_subset_PWithOracle (hU : IsOptimalPrefix U)
    (enc : α ↪ List Bool) :
    BPPWithOracle (randomStrings U) enc ⊆ PWithOracle (randomStrings U) enc := by
  intro L hL
  obtain ⟨p, V, program, hprogram, hV, hdec, hp, hq⟩ :=
    exists_normalForm_of_mem_BPPWithOracle hL
  obtain ⟨z, hz, hzcomp⟩ := IsOptimalPrefix.exists_longRandom hU
  let M : α → ℕ := fun a => p.eval (enc a).length
  let N : α → ℕ := fun a => drN (enc a).length (M a)
  let κ : α → ℕ := fun a => drKappa (M a)
  let seed : α → ℕ := fun a => nwSeed (N a) (κ a)
  let gen : α → List Bool → List Bool := fun a r =>
    listGenerator
      (enumTableLookup ((BitString.enum (nwBlock (N a) (κ a))).map
        (sbCode (N a) (κ a) (z (N a)))))
      (nwBlock (N a) (κ a)) ((nwMasks (N a) (κ a)).take (M a)) r
  have hN : ComputableInPolyTime N enc encUnary := by
    dsimp [N]
    unfold drN
    fun_prop
  have hκ : ComputableInPolyTime κ enc encUnary := by
    dsimp [κ]
    unfold drKappa
    fun_prop
  have hM : ComputableInPolyTime M enc encUnary := by
    dsimp [M]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.unary_eval p).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length enc)
  obtain ⟨q, hqSeed⟩ := exists_two_pow_nwSeed_le
  have hMbound : PolyBounded (fun a => (enc a).length) M := by
    simpa only [encUnary_apply, List.length_replicate] using hM.polyBounded_length
  have hNκ : PolyBounded (fun a => (enc a).length) (fun a => N a * κ a) := by
    dsimp [N, κ, drN, drKappa]
    growth_poly [hMbound]
  have hseedBudget : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ seed a) := by
    have hqBound : PolyBounded (fun a => (enc a).length) (fun a => q.eval (N a * κ a)) :=
      PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval q) hNκ
    exact hqBound.mono fun a => by
      dsimp [seed]
      exact hqSeed (N a) (κ a)
  obtain ⟨hseed, hgen⟩ := computable_nwSeed_and_tableGenerator
    hN hκ hM hzcomp hseedBudget
  have hmaskBound : ∀ a, M a ≤ (nwMasks (N a) (κ a)).length := by
    intro a
    have hpower : (M a) ^ 4 ≤ N a * κ a := by
      dsimp [N, κ, M, drN, drKappa]
      have hbase : M a ≤ (enc a).length + M a + 2 := by omega
      have hpow : (M a) ^ 4 ≤ ((enc a).length + M a + 2) ^ 4 :=
        Nat.pow_le_pow_left hbase 4
      have hfactor : 1 ≤ 50 * (M a) ^ 2 := by nlinarith [hp ((enc a).length)]
      calc
        (M a) ^ 4 ≤ ((enc a).length + M a + 2) ^ 4 := hpow
        _ ≤ ((enc a).length + M a + 2) ^ 4 * (50 * (M a) ^ 2) := by
          calc
            ((enc a).length + M a + 2) ^ 4 =
                ((enc a).length + M a + 2) ^ 4 * 1 := by simp
            _ ≤ ((enc a).length + M a + 2) ^ 4 * (50 * (M a) ^ 2) :=
              Nat.mul_le_mul_left _ hfactor
    exact le_length_nwMasks hpower
  have hgenSem : ∀ a (s : BitString (nwSeed (N a) (κ a))),
      gen a (List.ofFn s) =
        List.ofFn (generator (nwDesign (N a) (κ a) (M a) (hmaskBound a))
          (sbCode (N a) (κ a) (z (N a))) s) := by
    intro a s
    dsimp [gen, nwMasks]
    rw [listGenerator_take_greedyMasks (hmaskBound a)]
    apply congrArg List.ofFn
    apply congrArg (fun f : BitString (nwBlock (N a) (κ a)) → Bool =>
      generator (Design.greedy (nwSeed (N a) (κ a)) (nwBlock (N a) (κ a))
        (nwArity (N a) (κ a) - 1) (M a) (hmaskBound a)) f s)
    funext x
    exact enumTableLookup_map_enum (sbCode (N a) (κ a) (z (N a))) x
  have heventual := exists_mem_iff_seedDecider_eq_true
    hU hprogram hV hdec hp hq hz
    (by intro a; simpa only [N, κ, M] using hmaskBound a)
    (by intro a s; simpa only [N, κ, M] using hgenSem a s)
  have hdecider : ComputableInPolyTimeWithOracle (randomStrings U)
      (seedDecider V gen seed) enc encBool :=
    computableInPolyTimeWithOracle_seedDecider
      ⟨program, hprogram.isOraclePolyTimeOn, hV⟩ hgen hseed hseedBudget
  exact mem_PWithOracle_of_eventually_correct hdecider heventual.choose heventual.choose_spec

/-- **A3, first part.** For every optimal prefix-free description method `U`:
`BPP^{R_K} = P^{R_K}`. -/
theorem BPPWithOracle_randomStrings_eq_PWithOracle (hU : IsOptimalPrefix U)
    (enc : α ↪ List Bool) :
    BPPWithOracle (randomStrings U) enc = PWithOracle (randomStrings U) enc :=
  Set.Subset.antisymm (BPPWithOracle_randomStrings_subset_PWithOracle hU enc)
    (PWithOracle_subset_BPPWithOracle _ enc)

end Cslib.Complexity
