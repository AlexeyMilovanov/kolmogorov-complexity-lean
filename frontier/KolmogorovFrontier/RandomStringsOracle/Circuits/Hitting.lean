/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CountingBound
public import CslibFrontier.Computability.Circuit.Counting
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import KolmogorovFrontier.RandomStringsOracle.Circuits.TruthTable
public import CslibFrontier.Foundations.Data.BitString.Primrec
public import Mathlib.Computability.Partrec
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.List.Enum
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

/-!
# A computable hitting sequence for small circuits

The Boolean functions on `n` bits computed by circuits with at most `s` gates can be listed by a
computable function, and they are few. Hence there is a computable short sequence of `n`-bit
strings that meets the accepting set of every function of circuit complexity at most `2 ^ (n / 3)`
which accepts at least half of its inputs.

## Main results

* `Cslib.Circuits.Boolean.exists_computable_smallFunctions`: a computable list of the truth tables
  of all functions of small circuit complexity.
* `Cslib.Circuits.Boolean.exists_hitting_list`: a family of `N` large subsets of a finite type is
  hit by `log₂ N + 1` points.
* `Cslib.Circuits.Boolean.exists_computable_hitting`: the computable hitting sequence.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-! ### Small circuits as data -/

/-- The number of an operation of the Boolean basis. -/
def opIndex : Op → ℕ
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

/-- Codes of circuits with operations replaced by their numbers. -/
abbrev NatCircuitCode := List (ℕ × List ℕ) × List ℕ

/-- The code of a circuit, with operations replaced by their numbers. -/
def natCircuitCode {n m : ℕ} (c : Circuit signature n m) : NatCircuitCode :=
  (c.code.1.map fun g => (opIndex g.1, g.2), c.code.2)

/-- The argument lists of length at most two with entries below `N`. -/
private def boundedArgLists (N : ℕ) : List (List ℕ) :=
  [[]] ++ (List.range N).map (fun w => [w]) ++
    (List.range N).flatMap (fun w => (List.range N).map (fun v => [w, v]))

/-- The numeric gates: an operation number below five and an argument list from
`boundedArgLists N`. -/
private def boundedRawGates (N : ℕ) : List (ℕ × List ℕ) :=
  (List.range 5).flatMap fun op =>
    (boundedArgLists N).map (fun args => (op, args))

/-- The lists of at most `k` gates taken from `Γ`. -/
private def gateListsUpTo (Γ : List (ℕ × List ℕ)) (k : ℕ) : List (List (ℕ × List ℕ)) :=
  Nat.rec [[]] (fun _ gates =>
    gates ++ gates.flatMap (fun prior => Γ.map (fun gate => gate :: prior))) k

/-- The numeric circuit descriptions with at most `s` gates from `boundedRawGates (n + s)` and one
output wire below `n + s`. -/
private def rawCircuitCodes (n s : ℕ) : List NatCircuitCode :=
  (gateListsUpTo (boundedRawGates (n + s)) s).flatMap
      (fun gates => (List.range (n + s)).map (fun w => (gates, [w])))

private theorem primrec_boundedArgLists : Primrec boundedArgLists := by
  have hRange : Primrec (List.range : ℕ → List ℕ) := Primrec.list_range
  have hSingleton : Primrec₂ (fun (_N : ℕ) (w : ℕ) => [w]) := by
    apply Primrec₂.mk
    exact Primrec.list_cons.comp Primrec.snd (Primrec.const [])
  have hSingletons : Primrec fun N => (List.range N).map (fun w => [w]) :=
    Primrec.list_map hRange hSingleton
  have hPairs : Primrec₂ (fun N w => (List.range N).map (fun v => [w, v])) := by
    apply Primrec₂.mk
    refine Primrec.list_map (hRange.comp Primrec.fst) ?_
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  have hPairLists : Primrec fun N => (List.range N).flatMap
      (fun w => (List.range N).map (fun v => [w, v])) :=
    Primrec.list_flatMap hRange hPairs
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const ([[]] : List (List ℕ))) hSingletons) hPairLists

private theorem primrec₂_gateListsUpTo : Primrec₂ gateListsUpTo := by
  have hMap : Primrec₂
      (fun z : List (ℕ × List ℕ) × (ℕ × List (List (ℕ × List ℕ))) =>
        fun gates => z.1.map (fun gate => gate :: gates)) := by
    apply Primrec₂.mk
    refine Primrec.list_map (Primrec.fst.comp Primrec.fst) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hFlat : Primrec fun z : List (ℕ × List ℕ) ×
      (ℕ × List (List (ℕ × List ℕ))) =>
        z.2.2.flatMap (fun gates => z.1.map (fun gate => gate :: gates)) :=
    Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hMap
  have hStep : Primrec₂ fun Γ : List (ℕ × List ℕ) =>
      fun p : ℕ × List (List (ℕ × List ℕ)) => p.2 ++
        p.2.flatMap (fun gates => Γ.map (fun gate => gate :: gates)) := by
    apply Primrec₂.mk
    exact Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) hFlat
  exact Primrec.nat_rec (Primrec.const ([[]] : List (List (ℕ × List ℕ)))) hStep

private theorem primrec_rawCircuitCodes :
    Primrec (fun p : ℕ × ℕ => rawCircuitCodes p.1 p.2) := by
  have hBound : Primrec fun p : ℕ × ℕ => p.1 + p.2 :=
    Primrec.nat_add.comp Primrec.fst Primrec.snd
  have hRawGates : Primrec boundedRawGates := by
    have hArgs := primrec_boundedArgLists
    have hMap : Primrec fun p : ℕ × ℕ =>
        (boundedArgLists p.1).map (fun args => (p.2, args)) := by
      refine Primrec.list_map (hArgs.comp Primrec.fst) ?_
      exact Primrec₂.mk <| Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hOps : Primrec fun (_N : ℕ) => List.range 5 := Primrec.const _
    exact Primrec.list_flatMap hOps hMap
  have hGateLists := primrec₂_gateListsUpTo
  have hGateListsAt : Primrec fun p : ℕ × ℕ =>
      gateListsUpTo (boundedRawGates (p.1 + p.2)) p.2 := by
    exact hGateLists.comp (hRawGates.comp hBound) Primrec.snd
  have hOutputMap : Primrec₂ fun p : ℕ × ℕ => fun gates : List (ℕ × List ℕ) =>
      (List.range (p.1 + p.2)).map (fun w => (gates, [w])) := by
    apply Primrec₂.mk
    refine Primrec.list_map (Primrec.list_range.comp (hBound.comp Primrec.fst)) ?_
    exact Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  exact Primrec.list_flatMap hGateListsAt hOutputMap

private theorem mem_boundedArgLists_iff (N : ℕ) (args : List ℕ) :
    args ∈ boundedArgLists N ↔ args.length ≤ 2 ∧ ∀ w ∈ args, w < N := by
  cases args with
  | nil => simp [boundedArgLists]
  | cons w tail =>
    cases tail with
    | nil =>
      simp [boundedArgLists, List.mem_range]
    | cons v tail =>
      cases tail with
      | nil =>
        simp [boundedArgLists, List.mem_range]
      | cons x tail =>
        simp [boundedArgLists]

private theorem mem_boundedRawGates_iff (N : ℕ) (gate : ℕ × List ℕ) :
    gate ∈ boundedRawGates N ↔ gate.1 < 5 ∧ gate.2 ∈ boundedArgLists N := by
  cases gate with
  | mk op args =>
    simp only [boundedRawGates, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨op', hop, args', hargs, heq⟩
      cases heq
      exact ⟨hop, hargs⟩
    · rintro ⟨hop, hargs⟩
      exact ⟨op, hop, args, hargs, rfl⟩

private theorem length_le_and_subset_of_mem_gateListsUpTo (Γ : List (ℕ × List ℕ)) :
    ∀ k gates, gates ∈ gateListsUpTo Γ k →
      gates.length ≤ k ∧ ∀ gate ∈ gates, gate ∈ Γ := by
  intro k
  induction k with
  | zero =>
    intro gates h
    simp only [gateListsUpTo, Nat.rec_zero, List.mem_cons, List.not_mem_nil, or_false] at h
    subst gates
    simp
  | succ k ih =>
    intro gates h
    simp only [gateListsUpTo, List.mem_append] at h
    rcases h with h | h
    · exact ⟨(ih gates h).1.trans (Nat.le_succ k),
        fun gate hg => (ih gates h).2 gate hg⟩
    · rcases List.mem_flatMap.mp h with ⟨prior, hprior, hmap⟩
      rcases List.mem_map.mp hmap with ⟨gate, hgate, rfl⟩
      have hpriorLen := (ih prior hprior).1
      refine ⟨by simpa only [List.length_cons] using Nat.succ_le_succ hpriorLen, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hgate
      · exact (ih prior hprior).2 x hx

private theorem mem_gateListsUpTo_of_length_le (Γ : List (ℕ × List ℕ)) :
    ∀ k gates, gates.length ≤ k → (∀ gate ∈ gates, gate ∈ Γ) → gates ∈ gateListsUpTo Γ k := by
  intro k
  induction k with
  | zero =>
    intro gates hlen _
    have hgates : gates = [] := by simpa using hlen
    subst gates
    simp [gateListsUpTo]
  | succ k ih =>
    intro gates hlen hΓ
    cases gates with
    | nil =>
      rw [gateListsUpTo]
      apply List.mem_append.mpr
      left
      exact ih [] (by simp) (by intro g hg; simp at hg)
    | cons gate gates =>
      have htail : gates.length ≤ k := by simp at hlen; omega
      have hmem := ih gates htail (fun g hg => hΓ g (by simp [hg]))
      rw [gateListsUpTo]
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨gates, hmem, ?_⟩
      apply List.mem_map.mpr
      exact ⟨gate, hΓ gate (by simp), rfl⟩

private theorem length_le_two_and_forall_lt_of_mem_code
    {n s : ℕ} (c : Circuit signature n 1) (hs : c.size ≤ s)
    {gate : Op × List ℕ} (hgate : gate ∈ c.code.1) :
    gate.2.length ≤ 2 ∧ ∀ w ∈ gate.2, w < n + s := by
  have hValid : Program.IsCodeFrom signature n 0 c.code.1 := by
    have hSome : (Circuit.ofCode n 1 c.code).isSome := by
      rw [Circuit.ofCode_code]
      rfl
    exact (Circuit.isSome_ofCode_iff.mp hSome).1
  rcases List.mem_iff_getElem.mp hgate with ⟨i, hi, rfl⟩
  have hLine := Program.IsCodeFrom.getElem hValid i hi
  have hiSize : i < c.size := by
    rw [← Circuit.length_code_fst]
    exact hi
  refine ⟨?_, ?_⟩
  · rw [hLine.1]
    cases (c.code.1[i]'hi).1 <;> simp
  · intro w hw
    have hwlt := hLine.2 w hw
    omega

/-- A computable list of numeric circuit descriptions for `n` inputs, each with at most `s` gates,
one output, operation numbers below five, at most two arguments per gate and wires below `n + s`,
which contains the codes of all one-output circuits on `n` inputs with at most `s` gates. -/
private theorem exists_computable_cover_boundedCircuitCodes :
    ∃ U : ℕ × ℕ → List NatCircuitCode, Computable U ∧
      (∀ (n s : ℕ) (q : NatCircuitCode), q ∈ U (n, s) →
        q.1.length ≤ s ∧ q.2.length = 1 ∧
          (∀ g ∈ q.1, g.1 < 5 ∧ g.2.length ≤ 2 ∧ ∀ w ∈ g.2, w < n + s) ∧
          ∀ w ∈ q.2, w < n + s) ∧
      (∀ (n s : ℕ) (c : Circuit signature n 1), c.size ≤ s →
        natCircuitCode c ∈ U (n, s)) := by
  refine ⟨fun p => rawCircuitCodes p.1 p.2, ?_, ?_, ?_⟩
  · exact primrec_rawCircuitCodes.to_comp
  · intro n s q hq
    rcases List.mem_flatMap.mp hq with ⟨gates, hGates, hOutput⟩
    rcases List.mem_map.mp hOutput with ⟨w, hw, rfl⟩
    have hshape := length_le_and_subset_of_mem_gateListsUpTo
      (boundedRawGates (n + s)) s gates hGates
    have hwlt : w < n + s := List.mem_range.mp hw
    refine ⟨hshape.1, by simp, ?_, ?_⟩
    · intro gate hgate
      have hΓ := hshape.2 gate hgate
      have hraw := (mem_boundedRawGates_iff (n + s) gate).mp hΓ
      have hargs := (mem_boundedArgLists_iff (n + s) gate.2).mp hraw.2
      exact ⟨hraw.1, hargs.1, hargs.2⟩
    · intro output houtput
      simp only [List.mem_singleton] at houtput
      subst output
      exact hwlt
  · intro n s c hs
    have hOut : c.code.2 = [(c.outputs 0).toNat] := by
      simp [Circuit.code]
    have hWire : (c.outputs 0).toNat < n + s := by
      have := (c.outputs 0).toNat_lt
      omega
    have hgates : ∀ gate ∈ (c.code.1.map fun g => (opIndex g.1, g.2)),
        gate ∈ boundedRawGates (n + s) := by
      have hop (op : Op) : opIndex op < 5 := by
        cases op with
        | const b => cases b <;> simp [opIndex]
        | not => simp [opIndex]
        | and => simp [opIndex]
        | or => simp [opIndex]
      intro gate hgate
      rcases List.mem_map.mp hgate with ⟨source, hsource, rfl⟩
      have hshape := length_le_two_and_forall_lt_of_mem_code c hs hsource
      apply (mem_boundedRawGates_iff _ _).mpr
      refine ⟨hop _, ?_⟩
      apply (mem_boundedArgLists_iff _ _).mpr
      exact ⟨hshape.1, hshape.2⟩
    have hGateLists :=
      mem_gateListsUpTo_of_length_le (boundedRawGates (n + s)) s
        (c.code.1.map fun g => (opIndex g.1, g.2))
        (by rw [List.length_map, Circuit.length_code_fst]; exact hs) hgates
    apply List.mem_flatMap.mpr
    refine ⟨c.code.1.map (fun g => (opIndex g.1, g.2)), hGateLists, ?_⟩
    apply List.mem_map.mpr
    refine ⟨(c.outputs 0).toNat, List.mem_range.mpr hWire, ?_⟩
    simp [natCircuitCode, hOut]

/-- The arity of the operation with number `o` (see `opIndex`); numbers from five on get arity `0`,
which does not matter since the syntax check rejects them. -/
private def arityOfOpIndex (o : ℕ) : ℕ :=
  if o < 2 then 0 else if o = 2 then 1 else if o < 5 then 2 else 0

/-- The syntax check of a numeric circuit description `q` for `n` inputs and at most `s` gates:
at most `s` gates and one output, operation numbers below five with matching arities, arguments
of gate `i` below `n + i`, and an output wire below `n` plus the number of gates. -/
private def boundedCircuitCodeCheck
    (z : (ℕ × ℕ) × NatCircuitCode) : Bool :=
  let n := z.1.1
  let s := z.1.2
  let q := z.2
  (decide (q.1.length ≤ s) && decide (q.2.length = 1)) &&
    ((q.1.zipIdx).all (fun g =>
      decide (g.1.1 < 5) &&
      decide (g.1.2.length = arityOfOpIndex g.1.1) &&
      g.1.2.all (fun w => decide (w < n + g.2))) &&
    q.2.all (fun w => decide (w < n + q.1.length)))

/-- The syntax check of numeric circuit descriptions is primitive recursive. -/
private theorem
    exists_computable_boundedCircuitCodes_step2_filterDecodedCodes_step1_primitiveRecursiveCheck :
    Primrec boundedCircuitCodeCheck := by
  let Input := (ℕ × ℕ) × NatCircuitCode
  let Gate := ℕ × List ℕ
  have hArity : Primrec arityOfOpIndex := by
    unfold arityOfOpIndex
    have hLt2 : PrimrecPred (fun o : ℕ => o < 2) :=
      Primrec.nat_lt.comp Primrec.id (Primrec.const 2)
    have hEq2 : PrimrecPred (fun o : ℕ => o = 2) :=
      Primrec.eq.comp Primrec.id (Primrec.const 2)
    have hLt5 : PrimrecPred (fun o : ℕ => o < 5) :=
      Primrec.nat_lt.comp Primrec.id (Primrec.const 5)
    exact Primrec.ite hLt2 (Primrec.const 0) <|
      Primrec.ite hEq2 (Primrec.const 1) <|
        Primrec.ite hLt5 (Primrec.const 2) (Primrec.const 0)
  have hZipIdx : Primrec (fun l : List Gate => l.zipIdx) := by
    have hStep : Primrec₂ (fun (_ : List Gate) (p : List (Gate × ℕ) × Gate) =>
        p.1 ++ [(p.2, p.1.length)]) := by
      apply Primrec₂.mk
      exact Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) <|
        Primrec.list_cons.comp
          (Primrec.pair (Primrec.snd.comp Primrec.snd)
            (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.const [])
    have hFold : Primrec (fun l : List Gate =>
        l.foldl (fun acc gate => acc ++ [(gate, acc.length)])
          ([] : List (Gate × ℕ))) :=
      Primrec.list_foldl Primrec.id (Primrec.const []) hStep
    have hSpec : ∀ (l : List Gate) (acc : List (Gate × ℕ)),
        l.foldl (fun state gate => state ++ [(gate, state.length)]) acc =
          acc ++ l.zipIdx acc.length := by
      intro l
      induction l with
      | nil =>
        intro acc
        simp
      | cons gate l ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        simp [List.zipIdx_cons, List.append_assoc]
    exact hFold.of_eq fun l => by simpa using hSpec l []
  have hN : Primrec (fun z : Input => z.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.id)
  have hS : Primrec (fun z : Input => z.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.id)
  have hGates : Primrec (fun z : Input => z.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.id)
  have hOutputs : Primrec (fun z : Input => z.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.id)
  have hGateCount : Primrec (fun z : Input => decide (z.2.1.length ≤ z.1.2)) :=
    Primrec.nat_le.decide.comp (Primrec.list_length.comp hGates) hS
  have hOutputCount : Primrec (fun z : Input => decide (z.2.2.length = 1)) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp hOutputs) (Primrec.const 1)
  have hHeader : Primrec (fun z : Input =>
      decide (z.2.1.length ≤ z.1.2) && decide (z.2.2.length = 1)) :=
    Primrec.and.comp hGateCount hOutputCount
  let GateIndex := Gate × ℕ
  let GateCheckInput := Input × GateIndex
  have hTag : Primrec (fun p : GateCheckInput => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.id))
  have hArgs : Primrec (fun p : GateCheckInput => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.id))
  have hIndex : Primrec (fun p : GateCheckInput => p.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.id)
  have hTagValid : Primrec (fun p : GateCheckInput => decide (p.2.1.1 < 5)) :=
    Primrec.nat_lt.decide.comp hTag (Primrec.const 5)
  have hArityValid : Primrec (fun p : GateCheckInput =>
      decide (p.2.1.2.length = arityOfOpIndex p.2.1.1)) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp hArgs) (hArity.comp hTag)
  have hWireBound : Primrec (fun p : GateCheckInput => p.1.1.1 + p.2.2) :=
    Primrec.nat_add.comp (hN.comp (Primrec.fst.comp Primrec.id)) hIndex
  have hWireTest : Primrec₂ (fun p : GateCheckInput => fun w : ℕ =>
      decide (w < p.1.1.1 + p.2.2)) := by
    apply Primrec₂.mk
    exact Primrec.nat_lt.decide.comp Primrec.snd (hWireBound.comp Primrec.fst)
  have hWireTests : Primrec (fun p : GateCheckInput =>
      p.2.1.2.all (fun w => decide (w < p.1.1.1 + p.2.2))) :=
    Primrec.list_all hArgs hWireTest
  have hGateTest : Primrec₂ (fun z : Input => fun g : GateIndex =>
      decide (g.1.1 < 5) &&
        decide (g.1.2.length = arityOfOpIndex g.1.1) &&
        g.1.2.all (fun w => decide (w < z.1.1 + g.2))) := by
    apply Primrec₂.mk
    exact Primrec.and.comp (Primrec.and.comp hTagValid hArityValid) hWireTests
  have hIndexedGates : Primrec (fun z : Input => z.2.1.zipIdx) :=
    hZipIdx.comp hGates
  have hGatesValid : Primrec (fun z : Input =>
      (z.2.1.zipIdx).all (fun g =>
        decide (g.1.1 < 5) &&
          decide (g.1.2.length = arityOfOpIndex g.1.1) &&
          g.1.2.all (fun w => decide (w < z.1.1 + g.2)))) :=
    Primrec.list_all hIndexedGates hGateTest
  have hOutputBound : Primrec (fun z : Input => z.1.1 + z.2.1.length) :=
    Primrec.nat_add.comp hN (Primrec.list_length.comp hGates)
  have hOutputTest : Primrec₂ (fun z : Input => fun w : ℕ =>
      decide (w < z.1.1 + z.2.1.length)) := by
    apply Primrec₂.mk
    exact Primrec.nat_lt.decide.comp Primrec.snd (hOutputBound.comp Primrec.fst)
  have hOutputsValid : Primrec (fun z : Input =>
      z.2.2.all (fun w => decide (w < z.1.1 + z.2.1.length))) :=
    Primrec.list_all hOutputs hOutputTest
  exact (Primrec.and.comp hHeader (Primrec.and.comp hGatesValid hOutputsValid)).of_eq
    fun z => by
      simp [boundedCircuitCodeCheck,
        Bool.and_assoc]

/-- A numeric description that passes the syntax check is the code of a one-output circuit on `n`
inputs with at most `s` gates. -/
private theorem
    exists_computable_boundedCircuitCodes_step2_filterDecodedCodes_step2_checkProducesCircuit
    (n s : ℕ) (q : NatCircuitCode)
    (hcheck : boundedCircuitCodeCheck
      ((n, s), q) = true) :
    ∃ c : Circuit signature n 1, c.size ≤ s ∧ natCircuitCode c = q := by
  let decodeOp : ℕ → Op := fun o =>
    if o = 0 then .const false else if o = 1 then .const true else
      if o = 2 then .not else if o = 3 then .and else .or
  have hdecode : ∀ o, o < 5 →
      opIndex (decodeOp o) = o ∧
        signature.Arity (decodeOp o) = arityOfOpIndex o := by
    intro o ho
    have ho' : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 := by omega
    rcases ho' with rfl | rfl | rfl | rfl | rfl <;>
      simp [decodeOp, opIndex, arityOfOpIndex]
  have hcheck' := hcheck
  simp only [boundedCircuitCodeCheck,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck'
  rcases hcheck' with ⟨⟨hsize, houtputsLength⟩, ⟨hgateLines, houtputs⟩⟩
  let gates : List (signature.Op × List ℕ) := q.1.map fun g => (decodeOp g.1, g.2)
  have hgateLine : ∀ i (hi : i < q.1.length),
      ((q.1[i]'hi).1 < 5 ∧
        (q.1[i]'hi).2.length = arityOfOpIndex (q.1[i]'hi).1) ∧
        ∀ w ∈ (q.1[i]'hi).2, w < n + i := by
    exact List.forall_mem_zipIdx'.1 hgateLines
  have hprogram : Program.IsCodeFrom signature n 0 gates := by
    apply Program.isCodeFrom_of_getElem
    intro i hi
    have hi' : i < q.1.length := by simpa [gates] using hi
    have hline := hgateLine i hi'
    simp only [gates, List.getElem_map]
    constructor
    · calc
        (q.1[i]'hi').2.length = arityOfOpIndex (q.1[i]'hi').1 := hline.1.2
        _ = signature.Arity (decodeOp (q.1[i]'hi').1) := (hdecode _ hline.1.1).2.symm
    · exact hline.2
  have hdecoded : (Circuit.ofCode n 1 (gates, q.2)).isSome := by
    apply Circuit.isSome_ofCode_iff.mpr
    refine ⟨hprogram, houtputsLength, ?_⟩
    simpa [gates] using houtputs
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hdecoded
  have hcode : c.code = (gates, q.2) := Circuit.code_of_ofCode_eq_some hc
  have hcsize : c.size ≤ s := by
    rw [← Circuit.length_code_fst c, hcode]
    simpa [gates] using hsize
  have htagRoundTrip : ∀ g ∈ q.1, opIndex (decodeOp g.1) = g.1 := by
    intro g hg
    rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
    exact (hdecode _ (hgateLine i hi).1.1).1
  have hmap : q.1.map (fun g => (opIndex (decodeOp g.1), g.2)) = q.1 := by
    calc
      q.1.map (fun g => (opIndex (decodeOp g.1), g.2)) = q.1.map id := by
        apply List.map_congr_left
        intro g hg
        exact Prod.ext (htagRoundTrip g hg) rfl
      _ = q.1 := List.map_id _
  have hnatCode : natCircuitCode c = q := by
    rw [natCircuitCode, hcode]
    simp only [gates, List.map_map, Function.comp_def]
    exact congrArg (fun gs => (gs, q.2)) hmap
  exact ⟨c, hcsize, hnatCode⟩

/-- The code of every one-output circuit on `n` inputs with at most `s` gates passes the syntax
check. -/
private theorem
    exists_computable_boundedCircuitCodes_step2_filterDecodedCodes_step3_circuitPassesCheck
    (n s : ℕ) (q : NatCircuitCode)
    (hc : ∃ c : Circuit signature n 1, c.size ≤ s ∧ natCircuitCode c = q) :
    boundedCircuitCodeCheck
      ((n, s), q) = true := by
  obtain ⟨c, hsize, rfl⟩ := hc
  have hprog : Program.IsCodeFrom signature n 0 c.program.code := by
    apply Program.isSome_ofCode_iff.mp
    rw [Program.ofCode_code]
    rfl
  have hshape :
      ∀ i (hi : i < c.program.code.length),
        (opIndex (c.program.code[i].1) < 5 ∧
          c.program.code[i].2.length = arityOfOpIndex (opIndex (c.program.code[i].1))) ∧
          ∀ w ∈ c.program.code[i].2, w < n + i := by
    intro i hi
    have hline := hprog.getElem i hi
    have htagarith (o : Op) :
        opIndex o < 5 ∧ arityOfOpIndex (opIndex o) = signature.Arity o := by
      cases o with
      | const b => cases b <;> decide
      | not => decide
      | and => decide
      | or => decide
    have htag : opIndex (c.program.code[i].1) < 5 := by
      exact (htagarith c.program.code[i].1).1
    have harity :
        arityOfOpIndex (opIndex (c.program.code[i].1)) = signature.Arity (c.program.code[i].1) := by
      exact (htagarith c.program.code[i].1).2
    exact ⟨⟨htag, by rw [harity]; exact hline.1⟩, by
      intro w hw
      simpa using hline.2 w hw⟩
  have hzip :
      ∀ g ∈ (List.map (fun g => (opIndex g.1, g.2)) c.program.code).zipIdx,
        (g.1.1 < 5 ∧ g.1.2.length = arityOfOpIndex g.1.1) ∧
          ∀ w ∈ g.1.2, w < n + g.2 := by
    exact List.forall_mem_zipIdx'.2 (by
      intro i hi
      have hi' : i < c.program.code.length := by simpa using hi
      simpa using hshape i hi')
  have hout : ∀ w ∈ c.code.2, w < n + c.code.1.length := by
    intro w hw
    have hw' : w = (c.outputs ⟨0, by omega⟩).toNat := by
      simpa [Circuit.code] using hw
    rw [hw']
    have hwire := (c.outputs ⟨0, by omega⟩).toNat_lt
    change (c.outputs ⟨0, by omega⟩).toNat < n + c.program.code.length
    rw [Program.length_code]
    exact hwire
  simp only [boundedCircuitCodeCheck,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, natCircuitCode, Circuit.code]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hlen : c.program.code.length ≤ s := by
      rw [Program.length_code]
      exact hsize
    have hlenMap : (List.map (fun g => (opIndex g.1, g.2)) c.program.code).length ≤ s := by
      simpa only [List.length_map] using hlen
    exact decide_eq_true hlenMap
  · simp
  · intro g hg
    exact hzip g hg
  · intro w hw
    have hw' : w ∈ c.code.2 := by simpa [Circuit.code] using hw
    have hbound := hout w hw'
    simpa [Circuit.code, Program.length_code] using hbound

/-- Filtering a list of numeric descriptions by the syntax check is primitive recursive and keeps
exactly the codes of the one-output circuits on `n` inputs with at most `s` gates. -/
private theorem exists_primrec_filter_boundedCircuitCodes :
    ∃ F : (ℕ × ℕ) × List NatCircuitCode → List NatCircuitCode, Primrec F ∧
      ∀ (n s : ℕ) (L : List NatCircuitCode) (q : NatCircuitCode),
        q ∈ F ((n, s), L) ↔
          q ∈ L ∧ ∃ c : Circuit signature n 1, c.size ≤ s ∧ natCircuitCode c = q := by
  classical
  let isAccepted (z : (ℕ × ℕ) × NatCircuitCode) : Prop :=
    boundedCircuitCodeCheck z = true
  have hcheck : PrimrecPred isAccepted := by
    have hprim :=
      exists_computable_boundedCircuitCodes_step2_filterDecodedCodes_step1_primitiveRecursiveCheck
    exact hprim.primrecPred
  have hrel : PrimrecRel (fun q p => isAccepted (p, q)) := by
    apply (PrimrecPred.comp hcheck (Primrec.pair Primrec.snd Primrec.fst)).primrecRel
  let F : (ℕ × ℕ) × List NatCircuitCode → List NatCircuitCode :=
    fun z => z.2.filter (fun q => isAccepted (z.1, q))
  have hF : Primrec F := by
    change Primrec (fun z : (ℕ × ℕ) × List NatCircuitCode =>
      z.2.filter (fun q => isAccepted (z.1, q)))
    exact (hrel.listFilter).comp Primrec.snd Primrec.fst
  refine ⟨F, hF, ?_⟩
  intro n s L q
  change q ∈ (L.filter (fun x => isAccepted ((n, s), x))) ↔ _
  rw [List.mem_filter]
  constructor
  · rintro ⟨hqL, hqcheck⟩
    refine ⟨hqL, ?_⟩
    exact exists_computable_boundedCircuitCodes_step2_filterDecodedCodes_step2_checkProducesCircuit
      n s q hqcheck
  · rintro ⟨hqL, hc⟩
    refine ⟨hqL, ?_⟩
    exact exists_computable_boundedCircuitCodes_step2_filterDecodedCodes_step3_circuitPassesCheck
      n s q hc

/-- The codes of the one-output circuits on `n` inputs with at most `s` gates form a computable
list. -/
theorem exists_computable_boundedCircuitCodes :
    ∃ C : ℕ × ℕ → List NatCircuitCode, Computable C ∧
      ∀ (n s : ℕ) (q : NatCircuitCode), q ∈ C (n, s) ↔
        ∃ c : Circuit signature n 1, c.size ≤ s ∧ natCircuitCode c = q := by
  obtain ⟨U, hUcomp, _hUshape, hUcover⟩ := exists_computable_cover_boundedCircuitCodes
  obtain ⟨F, hFprim, hFmem⟩ := exists_primrec_filter_boundedCircuitCodes
  refine ⟨fun z => F (z, U z), ?_, ?_⟩
  · exact hFprim.to_comp.comp (Computable.pair Computable.id hUcomp)
  · intro n s q
    change q ∈ F ((n, s), U (n, s)) ↔ _
    rw [hFmem]
    constructor
    · rintro ⟨_, c, hsize, hcode⟩
      exact ⟨c, hsize, hcode⟩
    · rintro ⟨c, hsize, hcode⟩
      subst q
      exact ⟨hUcover n s c hsize, c, hsize, rfl⟩

private def exists_computable_codeTruthTables_evalArg
    (p : List Bool × (ℕ × List ℕ)) (i : ℕ) : Bool :=
  Option.casesOn p.2.2[i]? false (fun w => p.1.getD w false)

private def exists_computable_codeTruthTables_evalGate
    (p : List Bool × (ℕ × List ℕ)) : Bool :=
  bif p.2.1 == 0 then false else
  bif p.2.1 == 1 then true else
  bif p.2.1 == 2 then !(exists_computable_codeTruthTables_evalArg p 0) else
  bif p.2.1 == 3 then exists_computable_codeTruthTables_evalArg p 0 &&
    exists_computable_codeTruthTables_evalArg p 1 else
  bif p.2.1 == 4 then exists_computable_codeTruthTables_evalArg p 0 ||
    exists_computable_codeTruthTables_evalArg p 1 else false

private theorem exists_computable_codeTruthTables_evalArg_primrec (i : ℕ) :
    Primrec (fun p : List Bool × (ℕ × List ℕ) =>
      exists_computable_codeTruthTables_evalArg p i) := by
  have hidx : Primrec (fun p : List Bool × (ℕ × List ℕ) => p.2.2[i]?) := by
    exact (Primrec.list_getElem?).comp (Primrec.snd.comp Primrec.snd) (Primrec.const i)
  have hget : Primrec₂ (fun p : List Bool × (ℕ × List ℕ) =>
      fun w : ℕ => p.1.getD w false) := by
    exact (Primrec.list_getD false).comp₂
      (Primrec.comp₂ Primrec.fst Primrec₂.left) Primrec₂.right
  exact Primrec.option_casesOn hidx (Primrec.const false) hget

private theorem exists_computable_codeTruthTables_evalGate_primrec :
    Primrec exists_computable_codeTruthTables_evalGate := by
  let v0 : List Bool × (ℕ × List ℕ) → Bool := fun p =>
    exists_computable_codeTruthTables_evalArg p 0
  let v1 : List Bool × (ℕ × List ℕ) → Bool := fun p =>
    exists_computable_codeTruthTables_evalArg p 1
  let tag : List Bool × (ℕ × List ℕ) → ℕ := fun p => p.2.1
  have hv0 : Primrec v0 := by
    dsimp [v0]
    exact exists_computable_codeTruthTables_evalArg_primrec 0
  have hv1 : Primrec v1 := by
    dsimp [v1]
    exact exists_computable_codeTruthTables_evalArg_primrec 1
  have htag : Primrec tag := by dsimp [tag]; exact Primrec.fst.comp Primrec.snd
  have h0 : Primrec (fun p : List Bool × (ℕ × List ℕ) => p.2.1 == 0) :=
    Primrec.beq.comp htag (Primrec.const 0)
  have h1 : Primrec (fun p : List Bool × (ℕ × List ℕ) => p.2.1 == 1) :=
    Primrec.beq.comp htag (Primrec.const 1)
  have h2 : Primrec (fun p : List Bool × (ℕ × List ℕ) => p.2.1 == 2) :=
    Primrec.beq.comp htag (Primrec.const 2)
  have h3 : Primrec (fun p : List Bool × (ℕ × List ℕ) => p.2.1 == 3) :=
    Primrec.beq.comp htag (Primrec.const 3)
  have h4 : Primrec (fun p : List Bool × (ℕ × List ℕ) => p.2.1 == 4) :=
    Primrec.beq.comp htag (Primrec.const 4)
  unfold exists_computable_codeTruthTables_evalGate
  exact Primrec.cond h0 (Primrec.const false) <|
    Primrec.cond h1 (Primrec.const true) <|
      Primrec.cond h2 (Primrec.not.comp hv0) <|
        Primrec.cond h3 (Primrec.and.comp hv0 hv1) <|
          Primrec.cond h4 (Primrec.or.comp hv0 hv1) (Primrec.const false)

private def exists_computable_codeTruthTables_eval
    (p : List Bool × List (ℕ × List ℕ)) : List Bool :=
  p.2.foldl (fun values gate =>
    values ++ [exists_computable_codeTruthTables_evalGate (values, gate)]) p.1

private theorem exists_computable_codeTruthTables_eval_primrec :
    Primrec exists_computable_codeTruthTables_eval := by
  unfold exists_computable_codeTruthTables_eval
  have hstep : Primrec fun q : (List Bool × List (ℕ × List ℕ)) ×
      (List Bool × (ℕ × List ℕ)) =>
      q.2.1 ++ [exists_computable_codeTruthTables_evalGate q.2] := by
    have hv : Primrec fun q : (List Bool × List (ℕ × List ℕ)) ×
        (List Bool × (ℕ × List ℕ)) => exists_computable_codeTruthTables_evalGate q.2 :=
      exists_computable_codeTruthTables_evalGate_primrec.comp Primrec.snd
    have hs : Primrec fun q : (List Bool × List (ℕ × List ℕ)) ×
        (List Bool × (ℕ × List ℕ)) =>
        [exists_computable_codeTruthTables_evalGate q.2] :=
      Primrec.list_cons.comp hv (Primrec.const [])
    exact Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.id)) hs
  exact (Primrec.list_foldl (f := fun p : List Bool × List (ℕ × List ℕ) => p.2)
      (g := fun p => p.1) (h := fun _ s =>
        s.1 ++ [exists_computable_codeTruthTables_evalGate s])
      Primrec.snd Primrec.fst hstep.to₂)

private def exists_computable_codeTruthTables_raw
    (p : ℕ × NatCircuitCode) : List Bool :=
  (BitString.enumList p.1).map fun x =>
    (exists_computable_codeTruthTables_eval (x, p.2.1)).getD (p.2.2.getD 0 0) false

private theorem exists_computable_codeTruthTables_raw_primrec :
    Primrec exists_computable_codeTruthTables_raw := by
  unfold exists_computable_codeTruthTables_raw
  apply Primrec.list_map
  · exact BitString.primrec_enumList.comp Primrec.fst
  · have hgate : Primrec (fun q : (ℕ × NatCircuitCode) × List Bool => q.1.2.1) := by
      exact Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.id))
    have hpair : Primrec₂ (fun p : ℕ × NatCircuitCode =>
        fun x : List Bool => (x, p.2.1)) := by
      have hp : Primrec fun q : (ℕ × NatCircuitCode) × List Bool => (q.2, q.1.2.1) :=
        Primrec.pair (Primrec.snd.comp Primrec.id) hgate
      exact hp.to₂
    have heval : Primrec₂ (fun p : ℕ × NatCircuitCode => fun x : List Bool =>
        exists_computable_codeTruthTables_eval (x, p.2.1)) :=
      Primrec.comp₂ exists_computable_codeTruthTables_eval_primrec hpair
    have hout : Primrec (fun p : ℕ × NatCircuitCode => p.2.2.getD 0 0) := by
      exact (Primrec.list_getD 0).comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.id)) (Primrec.const 0)
    have hout' : Primrec₂ (fun p : ℕ × NatCircuitCode =>
        fun (_ : List Bool) => p.2.2.getD 0 0) := by
      have hp : Primrec fun q : (ℕ × NatCircuitCode) × List Bool => q.1.2.2.getD 0 0 :=
        hout.comp (Primrec.fst.comp Primrec.id)
      exact hp.to₂
    exact (Primrec.list_getD false).comp heval hout'

private theorem exists_computable_codeTruthTables_evalGate_correct
    (values : List Bool) (op : Op) (args : List ℕ) :
    exists_computable_codeTruthTables_evalGate (values, (opIndex op, args)) =
      interpretation op (fun a => args[a.val]?.elim false (values.getD · false)) := by
  cases op with
  | const b => cases b <;>
      simp [exists_computable_codeTruthTables_evalGate,
        exists_computable_codeTruthTables_evalArg, opIndex, interpretation]
  | not =>
      cases h0 : args[0]? <;>
        simp [exists_computable_codeTruthTables_evalGate,
          exists_computable_codeTruthTables_evalArg, opIndex, interpretation, h0]
  | and =>
      cases h0 : args[0]? <;> cases h1 : args[1]? <;>
        simp [exists_computable_codeTruthTables_evalGate,
          exists_computable_codeTruthTables_evalArg, opIndex, interpretation, h0, h1]
  | or =>
      cases h0 : args[0]? <;> cases h1 : args[1]? <;>
        simp [exists_computable_codeTruthTables_evalGate,
          exists_computable_codeTruthTables_evalArg, opIndex, interpretation, h0, h1]

private theorem exists_computable_codeTruthTables_eval_correct
    (input : List Bool) (gates : List (Op × List ℕ)) :
    exists_computable_codeTruthTables_eval
        (input, gates.map fun g => (opIndex g.1, g.2)) =
      evalCode interpretation false input gates := by
  induction gates generalizing input with
  | nil => rfl
  | cons g gates ih =>
      simp only [exists_computable_codeTruthTables_eval, List.map_cons,
        List.foldl_cons, evalCode, List.foldl_cons, evalCodeStep]
      rw [exists_computable_codeTruthTables_evalGate_correct]
      simpa only [exists_computable_codeTruthTables_eval, evalCode, evalCodeStep] using
        (ih (input := input ++ [interpretation g.1
          (fun a => g.2[a.val]?.elim false (input.getD · false))]))

private theorem exists_computable_codeTruthTables_raw_correct
    (n : ℕ) (c : Circuit signature n 1) :
    exists_computable_codeTruthTables_raw (n, natCircuitCode c) =
      truthTable fun x => c.eval interpretation x 0 := by
  rw [exists_computable_codeTruthTables_raw, natCircuitCode,
    BitString.enumList_eq_map_ofFn, List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_def]
  change (exists_computable_codeTruthTables_eval
      (List.ofFn x, c.code.1.map fun g => (opIndex g.1, g.2))).getD
      (c.code.2.getD 0 0) false = c.eval interpretation x 0
  rw [exists_computable_codeTruthTables_eval_correct]
  have hidx : c.code.2.getD 0 0 = (c.outputs (0 : Fin 1)).toNat := by
    simp [Circuit.code]
  rw [hidx]
  exact (Circuit.eval_eq_evalOutput c x 0).symm

/-- The truth table of the function computed by a one-output circuit is a computable function of
the number of inputs and of the code. -/
theorem exists_computable_codeTruthTables :
    ∃ T : ℕ × NatCircuitCode → List Bool, Computable T ∧
      ∀ (n : ℕ) (c : Circuit signature n 1),
        T (n, natCircuitCode c) = truthTable fun x => c.eval interpretation x 0 := by
  refine ⟨exists_computable_codeTruthTables_raw,
    exists_computable_codeTruthTables_raw_primrec.to_comp, ?_⟩
  exact exists_computable_codeTruthTables_raw_correct

private theorem exists_computable_smallFunctions_eraseDups_primrec :
    Primrec (fun xs : List (List Bool) => xs.eraseDups) := by
  have hAny : Primrec (fun p : List (List Bool) × List Bool =>
      p.1.any (fun x => p.2 == x)) := by
    refine Primrec.list_any Primrec.fst ?_
    apply Primrec₂.mk
    show Primrec (fun q : ((List (List Bool) × List Bool) × List Bool) => q.1.2 == q.2)
    have hEq : Primrec₂ (fun a b : List Bool => a == b) :=
      (Primrec.eq.decide (α := List Bool)).of_eq fun a b => by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, beq_iff_eq]
    have hfst : Primrec
        (fun q : ((List (List Bool) × List Bool) × List Bool) => q.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hsnd : Primrec
        (fun q : ((List (List Bool) × List Bool) × List Bool) => q.2) :=
      Primrec.snd
    exact hEq.comp hfst hsnd
  have hHas : Primrec (fun p : List (List Bool) ×
      (List (List Bool) × List Bool) => p.2.1.any (fun x => p.2.2 == x)) := by
    exact hAny.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hKeep : Primrec (fun p : List (List Bool) ×
      (List (List Bool) × List Bool) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hAppend : Primrec (fun p : List (List Bool) ×
      (List (List Bool) × List Bool) => p.2.1 ++ [p.2.2]) := by
    exact Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
  have hCond := Primrec.cond hHas hKeep hAppend
  have hStep : Primrec₂ (fun (_xs : List (List Bool))
      (p : List (List Bool) × List Bool) =>
        if p.1.any (fun x => p.2 == x) then p.1 else p.1 ++ [p.2]) := by
    refine hCond.to₂.of_eq ?_
    intro _xs p
    cases p.1.any (fun x => p.2 == x) <;> rfl
  have hFold : Primrec (fun xs : List (List Bool) =>
      xs.foldl (fun kept a => if kept.any (fun b => a == b) then kept else kept ++ [a]) []) :=
    Primrec.list_foldl Primrec.id (Primrec.const []) hStep
  exact hFold.of_eq fun xs => by
    simp only [List.eraseDups, List.eraseDupsBy_eq_foldl]

/-- A computable list without repetitions of the truth tables of the one-output circuits on `n`
inputs with at most `s` gates. -/
private theorem exists_computable_nodup_truthTables :
    ∃ S : ℕ × ℕ → List (List Bool), Computable S ∧
      (∀ (n s : ℕ) (t : List Bool), t ∈ S (n, s) ↔
        ∃ c : Circuit signature n 1, c.size ≤ s ∧
          t = truthTable fun x => c.eval interpretation x 0) ∧
      ∀ n s : ℕ, (S (n, s)).Nodup := by
  obtain ⟨C, hCcomp, hCspec⟩ := exists_computable_boundedCircuitCodes
  let M : ℕ × ℕ → List (List Bool) := fun z =>
    (C z).map fun q => exists_computable_codeTruthTables_raw (z.1, q)
  let S : ℕ × ℕ → List (List Bool) := fun z => (M z).eraseDups
  have hMap : Primrec (fun p : ℕ × List NatCircuitCode =>
      p.2.map fun q => exists_computable_codeTruthTables_raw (p.1, q)) := by
    refine Primrec.list_map Primrec.snd ?_
    apply Primrec₂.mk
    exact exists_computable_codeTruthTables_raw_primrec.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hInput : Computable (fun z : ℕ × ℕ => (z.1, C z)) :=
    Computable.pair Computable.fst hCcomp
  have hMcomp : Computable M := by
    exact hMap.to_comp.comp hInput
  have hScomp : Computable S := by
    exact exists_computable_smallFunctions_eraseDups_primrec.to_comp.comp hMcomp
  refine ⟨S, hScomp, ?_, ?_⟩
  · intro n s t
    change t ∈ (M (n, s)).eraseDups ↔ _
    rw [List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨q, hq, hqt⟩
      obtain ⟨c, hsize, hcode⟩ := (hCspec n s q).1 hq
      refine ⟨c, hsize, ?_⟩
      calc
        t = exists_computable_codeTruthTables_raw (n, q) := hqt.symm
        _ = exists_computable_codeTruthTables_raw (n, natCircuitCode c) := by rw [hcode]
        _ = truthTable (fun x => c.eval interpretation x 0) :=
          exists_computable_codeTruthTables_raw_correct n c
    · rintro ⟨c, hsize, htable⟩
      refine ⟨natCircuitCode c, (hCspec n s (natCircuitCode c)).2 ⟨c, hsize, rfl⟩, ?_⟩
      exact (exists_computable_codeTruthTables_raw_correct n c).trans htable.symm
  · intro n s
    exact List.nodup_eraseDups

/-- There is a computable function listing, for all `n` and `s`, the truth tables of all `n`-input
Boolean functions of circuit complexity at most `s`; the list has at most
`2 ^ computableFunctionsLogBound n s` entries. -/
theorem exists_computable_smallFunctions :
    ∃ S : ℕ × ℕ → List (List Bool), Computable S ∧
      (∀ (n s : ℕ) (f : BooleanFunction n),
        complexity interpretation (single f) ≤ s → truthTable f ∈ S (n, s)) ∧
      ∀ n s : ℕ, (S (n, s)).length ≤ 2 ^ computableFunctionsLogBound n s := by
  obtain ⟨S, hScomp, hSspec, hSnodup⟩ := exists_computable_nodup_truthTables
  refine ⟨S, hScomp, ?_, ?_⟩
  · intro n s f hf
    have hmem : f ∈ computableFunctions n s :=
      (Circuits.mem_computableFunctions_iff_complexity_le
        (I := interpretation) (n := n) (s := s)).2 hf
    obtain ⟨c, hc, hsize⟩ := (mem_computableFunctions (n := n) (s := s)).1 hmem
    have heval : (fun x => c.eval interpretation x 0) = f := by
      funext x
      have hx := congrFun (hc x) 0
      simpa [single] using hx
    exact (hSspec n s (truthTable f)).2
      ⟨c, hsize, congrArg truthTable heval.symm⟩
  · intro n s
    classical
    let P : Set (BooleanFunction n) :=
      {f | complexity interpretation (single f) ≤ s}
    have hfinite : P.Finite := Set.toFinite _
    let F : Finset (BooleanFunction n) :=
      Finset.univ.filter fun f => f ∈ P
    have hsub : (S (n, s)).toFinset ⊆ F.image truthTable := by
      intro t ht
      obtain ⟨c, hsize, htable⟩ := (hSspec n s t).1 (List.mem_toFinset.mp ht)
      let f : BooleanFunction n := fun x => c.eval interpretation x 0
      have hf : complexity interpretation (single f) ≤ s := by
        apply (complexity_le_of_computes c ?_).trans hsize
        intro x
        funext i
        fin_cases i
        rfl
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩,
        htable.symm⟩
    have hset : P = computableFunctions n s := by
      ext f
      exact (Circuits.mem_computableFunctions_iff_complexity_le
        (I := interpretation) (n := n) (s := s)).symm
    have hfilter : F = hfinite.toFinset := by
      ext f
      simp [F, P]
    calc
      (S (n, s)).length = (S (n, s)).toFinset.card :=
        (List.toFinset_card_of_nodup (hSnodup n s)).symm
      _ ≤ (F.image truthTable).card := Finset.card_le_card hsub
      _ ≤ F.card := Finset.card_image_le
      _ = hfinite.toFinset.card := congrArg Finset.card hfilter
      _ = P.ncard := (Set.ncard_eq_toFinset_card P hfinite).symm
      _ = (computableFunctions n s).ncard := congrArg Set.ncard hset
      _ ≤ 2 ^ computableFunctionsLogBound n s := card_computableFunctions_le_two_pow n s

/-- If every member of a family of subsets of a nonempty finite type contains at least half of the
points, then some point lies outside at most half of the members. -/
theorem exists_half_hitting_point {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (F : Finset (Finset X)) (hF : ∀ A ∈ F, Fintype.card X ≤ 2 * A.card) :
    ∃ x : X, 2 * (F.filter fun A => x ∉ A).card ≤ F.card := by
  classical
  let d : X → ℕ := fun x => (F.filter fun A => x ∈ A).card
  have hdouble : ∑ A ∈ F, A.card = ∑ x ∈ (Finset.univ : Finset X), d x := by
    simpa [d, Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := F) (t := (Finset.univ : Finset X)) (fun A x => x ∈ A))
  have hlow : F.card * Fintype.card X ≤ 2 * ∑ A ∈ F, A.card := by
    calc
      F.card * Fintype.card X = ∑ A ∈ F, Fintype.card X := by simp
      _ ≤ ∑ A ∈ F, 2 * A.card := by
        exact Finset.sum_le_sum fun A hA => hF A hA
      _ = 2 * ∑ A ∈ F, A.card := by rw [Finset.mul_sum]
  by_contra h
  have hbad (x : X) : ¬ 2 * (F.filter fun A => x ∉ A).card ≤ F.card := by
    intro hx
    exact h ⟨x, hx⟩
  have hsmall (x : X) : 2 * d x < F.card := by
    have hsplit : d x + (F.filter fun A => x ∉ A).card = F.card := by
      dsimp [d]
      exact Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    have hxbad := hbad x
    omega
  have hsumlt : ∑ x ∈ (Finset.univ : Finset X), 2 * d x < Fintype.card X * F.card := by
    calc
      ∑ x ∈ (Finset.univ : Finset X), 2 * d x < ∑ _x ∈ (Finset.univ : Finset X), F.card := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact Finset.univ_nonempty
        · intro x hx
          exact hsmall x
      _ = Fintype.card X * F.card := by simp [Nat.mul_comm]
  have hlow' : F.card * Fintype.card X ≤ 2 * ∑ x ∈ (Finset.univ : Finset X), d x := by
    calc
      F.card * Fintype.card X ≤ 2 * ∑ A ∈ F, A.card := hlow
      _ = 2 * ∑ x ∈ (Finset.univ : Finset X), d x := by rw [hdouble]
  have hsum' : 2 * ∑ x ∈ (Finset.univ : Finset X), d x =
      ∑ x ∈ (Finset.univ : Finset X), 2 * d x := by
    rw [Finset.mul_sum]
  rw [hsum'] at hlow'
  have hsumlt' : ∑ x ∈ (Finset.univ : Finset X), 2 * d x < F.card * Fintype.card X := by
    simpa [Nat.mul_comm] using hsumlt
  omega

/-- A family of subsets of a nonempty finite type, each containing at least half of the points, is
hit by a list of at most `log₂ N + 1` points, where `N` is the number of members. -/
theorem exists_hitting_list {X : Type*} [Fintype X] [Nonempty X]
    (F : Finset (Finset X)) (hF : ∀ A ∈ F, Fintype.card X ≤ 2 * A.card) :
    ∃ H : List X, H.length ≤ Nat.log 2 F.card + 1 ∧ ∀ A ∈ F, ∃ x ∈ H, x ∈ A := by
  classical
  suffices ∀ n : ℕ, ∀ F : Finset (Finset X), F.card = n →
      (∀ A ∈ F, Fintype.card X ≤ 2 * A.card) →
      ∃ H : List X, H.length ≤ Nat.log 2 F.card + 1 ∧ ∀ A ∈ F, ∃ x ∈ H, x ∈ A by
    exact this F.card F rfl hF
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hFn hF
    by_cases hn0 : n = 0
    · have hF0 : F = ∅ := Finset.card_eq_zero.mp (hFn ▸ hn0)
      subst F
      refine ⟨[], ?_, ?_⟩
      · simp
      · intro A hA
        simp at hA
    · by_cases hn1 : n = 1
      · obtain ⟨x, hx⟩ := exists_half_hitting_point F hF
        refine ⟨[x], ?_, ?_⟩
        · simp [hFn, hn1]
        · intro A hA
          by_contra hxA
          have hmem : A ∈ F.filter (fun B => x ∉ B) :=
            Finset.mem_filter.mpr ⟨hA, by simpa using hxA⟩
          have hpos : 1 ≤ (F.filter (fun B => x ∉ B)).card := Finset.card_pos.mpr ⟨A, hmem⟩
          omega
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨x, hx⟩ := exists_half_hitting_point F hF
        let G := F.filter (fun A => x ∉ A)
        have hhalf : 2 * G.card ≤ n := by simpa [G, hFn] using hx
        have hGlt : G.card < n := by omega
        obtain ⟨H, hHlen, hHhit⟩ := ih G.card hGlt G rfl
          (fun A hA => hF A (Finset.mem_filter.mp hA).1)
        have hPow : 2 ^ (Nat.log 2 G.card + 1) ≤ n := by
          by_cases hG0 : G.card = 0
          · simp [hG0]
            omega
          · rw [Nat.pow_succ]
            calc
              2 ^ Nat.log 2 G.card * 2 ≤ G.card * 2 :=
                Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hG0)
              _ ≤ n := by omega
        have hlog : Nat.log 2 G.card + 1 ≤ Nat.log 2 n :=
          Nat.le_log_of_pow_le Nat.one_lt_two hPow
        refine ⟨x :: H, ?_, ?_⟩
        · simp only [List.length_cons]
          calc
            H.length + 1 ≤ (Nat.log 2 G.card + 1) + 1 := Nat.add_le_add_right hHlen 1
            _ ≤ Nat.log 2 n + 1 := Nat.add_le_add_right hlog 1
            _ = Nat.log 2 F.card + 1 := by rw [← hFn]
        · intro A hA
          by_cases hxA : x ∈ A
          · exact ⟨x, by simp, hxA⟩
          · obtain ⟨y, hyH, hyA⟩ := hHhit A (Finset.mem_filter.mpr ⟨hA, hxA⟩)
            exact ⟨y, by simp [hyH], hyA⟩

private lemma computableFunctionsLogBound_hitting_le_clog (n : ℕ) :
    Nat.clog 2 (n + 2 ^ (n / 3) + 1) ≤ n + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  have hn : n + 1 ≤ 2 ^ n := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hdiv : n / 3 ≤ n := by omega
  have hpow : 2 ^ (n / 3) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hdiv
  calc
    n + 2 ^ (n / 3) + 1 = (n + 1) + 2 ^ (n / 3) := by omega
    _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hn hpow
    _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-! ### Hitting a list of truth tables -/

/-- For `s = 2 ^ (n / 3)`, the number `computableFunctionsLogBound n s + 1` is at most
`2 ^ (n / 3) * (6 * n + 12)`. -/
theorem computableFunctionsLogBound_hitting_le (n : ℕ) :
    computableFunctionsLogBound n (2 ^ (n / 3)) + 1 ≤ 2 ^ (n / 3) * (6 * n + 12) := by
  rw [computableFunctionsLogBound]
  let s := 2 ^ (n / 3)
  change (s + 1) * (2 * Nat.clog 2 (n + s + 1) + 3) + 1 ≤ s * (6 * n + 12)
  have hs : 1 ≤ s := by
    dsimp [s]
    exact Nat.one_le_pow _ _ (by decide : 1 ≤ 2)
  have hclog : Nat.clog 2 (n + s + 1) ≤ n + 1 := by
    exact computableFunctionsLogBound_hitting_le_clog n
  have hinner : 2 * Nat.clog 2 (n + s + 1) + 3 ≤ 2 * n + 5 := by omega
  have hsecond : 2 * n + 6 ≤ s * (4 * n + 7) := by
    calc
      2 * n + 6 ≤ 4 * n + 7 := by omega
      _ = 1 * (4 * n + 7) := by ring
      _ ≤ s * (4 * n + 7) := Nat.mul_le_mul_right _ hs
  calc
    (s + 1) * (2 * Nat.clog 2 (n + s + 1) + 3) + 1
        ≤ (s + 1) * (2 * n + 5) + 1 := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_left (s + 1) hinner) 1
    _ ≤ s * (6 * n + 12) := by
          calc
            (s + 1) * (2 * n + 5) + 1 = s * (2 * n + 5) + (2 * n + 6) := by ring
            _ ≤ s * (2 * n + 5) + s * (4 * n + 7) := Nat.add_le_add_left hsecond _
            _ = s * (6 * n + 12) := by ring

/-- The entry of the table `T` at the word `w`, along the enumeration `BitString.enumList n`
(`false` outside the table). -/
def tableValue (n : ℕ) (T w : List Bool) : Bool :=
  (T[(BitString.enumList n).idxOf w]?).getD false

/-- Every word of `H` has length `n`, and every table of `Ts` that has length `2 ^ n` and at least
half of its entries `true` has the entry `true` at some word of `H`. -/
def hitsTables (n : ℕ) (Ts H : List (List Bool)) : Bool :=
  H.all (fun w => decide (w.length = n)) &&
    Ts.all fun T =>
      if T.length = 2 ^ n ∧ 2 ^ n ≤ 2 * T.countP id then H.any fun w => tableValue n T w
      else true

private theorem computable_hitsTables_tableValue_primrec :
    Primrec fun z : ℕ × List Bool × List Bool => tableValue z.1 z.2.1 z.2.2 := by
  have hEnum : Primrec fun z : ℕ × List Bool × List Bool => BitString.enumList z.1 :=
    BitString.primrec_enumList.comp Primrec.fst
  have hIdx0 : Primrec fun z : ℕ × List Bool × List Bool =>
      @List.idxOf (List Bool) (instBEqOfDecidableEq : BEq (List Bool)) z.2.2
        (BitString.enumList z.1) :=
    Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.snd) hEnum
  have hBEq : (inferInstance : BEq (List Bool)) =
      (instBEqOfDecidableEq : BEq (List Bool)) := by
    ext x y
    simp
  have hIdx : Primrec fun z : ℕ × List Bool × List Bool =>
      (BitString.enumList z.1).idxOf z.2.2 := by
    change Primrec (fun z : ℕ × List Bool × List Bool =>
      @List.idxOf (List Bool) (inferInstance : BEq (List Bool)) z.2.2
        (BitString.enumList z.1))
    rw [hBEq]
    exact hIdx0
  have hGet : Primrec fun z : ℕ × List Bool × List Bool =>
      z.2.1[(BitString.enumList z.1).idxOf z.2.2]? :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) hIdx
  have hValue := Primrec.option_getD.comp hGet (Primrec.const false)
  simpa only [tableValue] using hValue

private theorem computable_hitsTables_countP :
    Primrec fun T : List Bool => T.countP id := by
  have hPred : PrimrecPred (fun b : Bool => b = true) := by
    apply Primrec.primrecPred
    change Primrec (fun b : Bool => decide (b = true))
    simpa using (Primrec.dom_bool fun b : Bool => b)
  have hFilter : Primrec (List.filter (fun b : Bool => b = true) : List Bool → List Bool) :=
    Primrec.listFilter hPred
  exact (Primrec.list_length.comp hFilter).of_eq fun T => by
    rw [List.countP_eq_length_filter]
    congr 1

/-- The test `hitsTables n Ts H` is a computable function of `n`, `Ts` and `H`. -/
theorem computable_hitsTables :
    Computable fun z : ℕ × List (List Bool) × List (List Bool) =>
      let (n, Ts, H) := z
      hitsTables n Ts H := by
  let α : Type := ℕ × List (List Bool) × List (List Bool)
  have hPow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hPow2 : Primrec fun q : α × List Bool => 2 ^ q.1.1 :=
    hPow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)
  have hLength : Primrec fun q : α × List Bool => q.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hCount : Primrec fun q : α × List Bool => q.2.countP id :=
    computable_hitsTables_countP.comp Primrec.snd
  have hEqLength : Primrec fun q : α × List Bool => decide (q.2.length = 2 ^ q.1.1) :=
    Primrec.eq.decide.comp hLength hPow2
  have hTwiceCount : Primrec fun q : α × List Bool => 2 * q.2.countP id :=
    Primrec.nat_mul.comp (Primrec.const 2) hCount
  have hDense : Primrec fun q : α × List Bool => decide (2 ^ q.1.1 ≤ 2 * q.2.countP id) :=
    Primrec.nat_le.decide.comp hPow2 hTwiceCount
  have hGood : PrimrecPred fun q : α × List Bool =>
      q.2.length = 2 ^ q.1.1 ∧ 2 ^ q.1.1 ≤ 2 * q.2.countP id := by
    apply Primrec.primrecPred
    exact (Primrec.and.comp hEqLength hDense).of_eq fun _ => by simp
  have hH : Primrec fun q : α × List Bool => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hValueArgs : Primrec fun r : (α × List Bool) × List Bool =>
      (r.1.1.1, (r.1.2, r.2)) :=
    Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hHitPoint : Primrec₂ fun q : α × List Bool =>
      fun w : List Bool => tableValue q.1.1 q.2 w := by
    exact Primrec₂.mk <| computable_hitsTables_tableValue_primrec.comp hValueArgs
  have hAny : Primrec fun q : α × List Bool =>
      (q.1.2.2).any (fun w => tableValue q.1.1 q.2 w) :=
    Primrec.list_any hH hHitPoint
  have hTable : Primrec fun q : α × List Bool =>
      if q.2.length = 2 ^ q.1.1 ∧ 2 ^ q.1.1 ≤ 2 * q.2.countP id then
        (q.1.2.2).any (fun w => tableValue q.1.1 q.2 w)
      else true :=
    Primrec.ite hGood hAny (Primrec.const true)
  have hTablePred : Primrec₂ fun z : α => fun T : List Bool =>
      if T.length = 2 ^ z.1 ∧ 2 ^ z.1 ≤ 2 * T.countP id then
        z.2.2.any (fun w => tableValue z.1 T w)
      else true := by
    exact Primrec₂.mk hTable
  have hTables : Primrec fun z : α => z.2.1.all fun T =>
      if T.length = 2 ^ z.1 ∧ 2 ^ z.1 ≤ 2 * T.countP id then
        z.2.2.any (fun w => tableValue z.1 T w)
      else true :=
    Primrec.list_all (Primrec.fst.comp Primrec.snd) hTablePred
  have hWordPred : Primrec₂ fun z : α => fun w : List Bool => decide (w.length = z.1) := by
    exact Primrec₂.mk <| Primrec.eq.decide.comp
      (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hWords : Primrec fun z : α => z.2.2.all fun w => decide (w.length = z.1) :=
    Primrec.list_all (Primrec.snd.comp Primrec.snd) hWordPred
  have hResult : Primrec fun z : α =>
      (z.2.2.all fun w => decide (w.length = z.1)) &&
        (z.2.1.all fun T =>
          if T.length = 2 ^ z.1 ∧ 2 ^ z.1 ≤ 2 * T.countP id then
            z.2.2.any (fun w => tableValue z.1 T w)
          else true) :=
    Primrec.and.comp hWords hTables
  exact hResult.to_comp.of_eq fun z => by
    rfl

/-- The entry of the truth table of `f` at the word `List.ofFn x` is `f x`. -/
theorem tableValue_truthTable {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    tableValue n (truthTable f) (List.ofFn x) = f x := by
  unfold tableValue truthTable
  rw [BitString.enumList_eq_map_ofFn]
  rw [List.idxOf_map_of_injective List.ofFn_injective]
  simp

/-- Every list of tables is hit by a short list of words. -/
theorem exists_hitsTables (n : ℕ) (Ts : List (List Bool)) :
    ∃ H : List (List Bool), H.length ≤ Nat.log 2 Ts.length + 1 ∧ hitsTables n Ts H = true := by
  classical
  let good : List Bool → Prop := fun T =>
    T.length = 2 ^ n ∧ 2 ^ n ≤ 2 * T.countP id
  let accepting : List Bool → Finset (BitString n) := fun T =>
    Finset.univ.filter fun x => tableValue n T (List.ofFn x) = true
  let F : Finset (Finset (BitString n)) :=
    (Ts.filter fun T => decide (good T)).toFinset.image accepting
  let _ : Nonempty (BitString n) := ⟨fun _ => false⟩
  have hmap (T : List Bool) (hTlen : T.length = 2 ^ n) :
      (BitString.enumList n).map (tableValue n T) = T := by
    apply List.ext_getElem (by simp [BitString.length_enumList, hTlen])
    intro i hiEnum hiT
    have hiEnum' : i < (BitString.enumList n).length := by simpa using hiEnum
    have hidx : (BitString.enumList n).idxOf ((BitString.enumList n)[i]) = i := by
      simpa using (List.get_idxOf (BitString.nodup_enumList n)
        (⟨i, hiEnum'⟩ : Fin (BitString.enumList n).length))
    simp only [List.getElem_map, tableValue, hidx]
    rw [List.getElem?_eq_getElem hiT]
    rfl
  have hcount (T : List Bool) (hTlen : T.length = 2 ^ n) :
      (accepting T).card = T.countP id := by
    calc
      (accepting T).card = (BitString.enumList n).countP (tableValue n T) := by
        simpa [accepting] using (BitString.countP_enumList n (tableValue n T)).symm
      _ = ((BitString.enumList n).map (tableValue n T)).countP id := by
        rw [List.countP_map]
        rfl
      _ = T.countP id := by rw [hmap T hTlen]
  have hF : ∀ A ∈ F, Fintype.card (BitString n) ≤ 2 * A.card := by
    intro A hA
    change A ∈ (Ts.filter (fun T => decide (good T))).toFinset.image accepting at hA
    rcases Finset.mem_image.mp hA with ⟨T, hT, hTA⟩
    subst A
    rcases List.mem_filter.mp (List.mem_toFinset.mp hT) with ⟨_, hTdec⟩
    have hTgood : good T := of_decide_eq_true hTdec
    rw [BitString.card]
    calc
      2 ^ n ≤ 2 * T.countP id := hTgood.2
      _ = 2 * (accepting T).card := by rw [← hcount T hTgood.1]
  have hFcard : F.card ≤ Ts.length := by
    calc
      F.card = ((Ts.filter (fun T => decide (good T))).toFinset.image accepting).card := rfl
      _ ≤ (Ts.filter (fun T => decide (good T))).toFinset.card := Finset.card_image_le
      _ ≤ (Ts.filter (fun T => decide (good T))).length := List.toFinset_card_le _
      _ ≤ Ts.length := List.length_filter_le _ _
  obtain ⟨H₀, hH₀len, hH₀hit⟩ := exists_hitting_list (X := BitString n) F hF
  have hHlen : H₀.length ≤ Nat.log 2 Ts.length + 1 :=
    hH₀len.trans (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hFcard) 1)
  refine ⟨H₀.map List.ofFn, ?_, ?_⟩
  · simpa using hHlen
  · rw [hitsTables, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · intro w hw
      rcases List.mem_map.mp hw with ⟨x, _, rfl⟩
      simp
    · intro T hT
      by_cases hTgood : good T
      · change (if good T then (H₀.map List.ofFn).any (fun w => tableValue n T w)
          else true) = true
        rw [ite_eq_left hTgood]
        have hTfilt : T ∈ Ts.filter (fun T => decide (good T)) := by
          simp only [List.mem_filter]
          exact ⟨hT, by simp [hTgood]⟩
        have hA : accepting T ∈ F := by
          change accepting T ∈ (Ts.filter (fun T => decide (good T))).toFinset.image accepting
          exact Finset.mem_image.mpr ⟨T, List.mem_toFinset.mpr hTfilt, rfl⟩
        obtain ⟨x, hxH, hxA⟩ := hH₀hit (accepting T) hA
        have hxval : tableValue n T (List.ofFn x) = true :=
          (Finset.mem_filter.mp hxA).2
        apply List.any_eq_true.mpr
        exact ⟨List.ofFn x, List.mem_map.mpr ⟨x, hxH, rfl⟩, hxval⟩
      · change (if good T then (H₀.map List.ofFn).any (fun w => tableValue n T w)
          else true) = true
        rw [ite_eq_right hTgood]

/-- A total Boolean test that can always be passed is passed by a computable choice, found by
search. -/
theorem exists_computable_of_computable_test {α β : Type} [Primcodable α] [Primcodable β]
    {test : α × β → Bool} (htest : Computable test) (hex : ∀ a, ∃ b, test (a, b) = true) :
    ∃ f : α → β, Computable f ∧ ∀ a, test (a, f a) = true := by
  let search : α → ℕ → Option β := fun a n =>
    (Encodable.decode n).bind fun b => if test (a, b) then some b else none
  have hsearch : Computable₂ search := by
    exact (Computable.bind_decode_iff
      (f := fun a b => if test (a, b) then some b else none)).2 <|
        Computable₂.mk <| (Computable.cond htest
          (Computable.option_some.comp Computable.snd) (Computable.const none)).of_eq fun p => by
            cases test p <;> rfl
  have hpartial : Partrec fun a : α => Nat.rfindOpt (search a) :=
    Partrec.rfindOpt hsearch
  have hfound (a : α) : ∃ n b, b ∈ search a n := by
    obtain ⟨b, hb⟩ := hex a
    exact ⟨Encodable.encode b, b, by simp [search, hb]⟩
  have hdom (a : α) : (Nat.rfindOpt (search a)).Dom :=
    Nat.rfindOpt_dom.mpr (hfound a)
  let f : α → β := fun a => (Nat.rfindOpt (search a)).get (hdom a)
  refine ⟨f, hpartial.of_eq_tot (fun a => Part.get_mem (hdom a)), ?_⟩
  intro a
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom a))
  change f a ∈ (Encodable.decode n).bind (fun b => if test (a, b) then some b else none) at hn
  have hn' : (Encodable.decode n).bind (fun b => if test (a, b) then some b else none) =
      some (f a) := Option.mem_def.mp hn
  rcases Option.bind_eq_some_iff.mp hn' with ⟨b, _, hcond⟩
  by_cases hb : test (a, b) = true
  · rw [ite_eq_left hb] at hcond
    injection hcond with hbf
    rw [← hbf]
    exact hb
  · simp [hb] at hcond

/-- A computable hitting sequence for a computable sequence of short lists of tables, found by
search. -/
theorem exists_computable_tableHitting {S : ℕ × ℕ → List (List Bool)} (hS : Computable S)
    (hlen : ∀ n s : ℕ, (S (n, s)).length ≤ 2 ^ computableFunctionsLogBound n s) :
    ∃ hit : ℕ → List (List Bool), Computable hit ∧
      (∀ n : ℕ, (hit n).length ≤ 2 ^ (n / 3) * (6 * n + 12)) ∧
      ∀ n : ℕ, hitsTables n (S (n, 2 ^ (n / 3))) (hit n) = true := by
  let bound : ℕ → ℕ := fun n => 2 ^ (n / 3) * (6 * n + 12)
  let test : ℕ × List (List Bool) → Bool := fun p =>
    decide (p.2.length ≤ bound p.1) &&
      hitsTables p.1 (S (p.1, 2 ^ (p.1 / 3))) p.2
  have hdiv : Computable (fun n : ℕ => n / 3) := by
    exact (Primrec.nat_div.to_comp.comp Computable.id (Computable.const 3))
  have hpow : Computable (fun n : ℕ => 2 ^ (n / 3)) := by
    exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.const 2) hdiv
  have hlinear : Computable (fun n : ℕ => 6 * n + 12) := by
    exact (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 6) Computable.id)
      (Computable.const 12))
  have hbound : Computable bound := by
    exact (Primrec.nat_mul.to_comp.comp hpow hlinear).of_eq fun _ => rfl
  have hsmall : Computable (fun p : ℕ × List (List Bool) =>
      decide (p.2.length ≤ bound p.1)) := by
    exact (Primrec.nat_le.decide.to_comp.comp
      (Primrec.list_length.to_comp.comp Computable.snd)
      (hbound.comp Computable.fst)).of_eq fun _ => rfl
  have hindex : Computable (fun n : ℕ => (n, 2 ^ (n / 3))) := by
    exact Computable.id.pair hpow
  have htables : Computable (fun n : ℕ => S (n, 2 ^ (n / 3))) := hS.comp hindex
  have htestHit : Computable (fun p : ℕ × List (List Bool) =>
      hitsTables p.1 (S (p.1, 2 ^ (p.1 / 3))) p.2) := by
    have harg : Computable (fun p : ℕ × List (List Bool) =>
        (p.1, (S (p.1, 2 ^ (p.1 / 3)), p.2))) := by
      exact Computable.fst.pair (htables.comp Computable.fst |>.pair Computable.snd)
    exact computable_hitsTables.comp harg
  have htest : Computable test := by
    dsimp [test]
    exact Primrec.and.to_comp.comp hsmall htestHit
  have hex : ∀ n : ℕ, ∃ H : List (List Bool), test (n, H) = true := by
    intro n
    let s := 2 ^ (n / 3)
    let Ts := S (n, s)
    obtain ⟨H, hHlen, hHhit⟩ := exists_hitsTables n Ts
    refine ⟨H, ?_⟩
    simp only [test, Bool.and_eq_true]
    constructor
    · apply decide_eq_true
      have hTs : Ts.length ≤ 2 ^ computableFunctionsLogBound n s := by
        exact hlen n s
      have hlog : Nat.log 2 Ts.length ≤ computableFunctionsLogBound n s := by
        calc
          Nat.log 2 Ts.length ≤ Nat.log 2 (2 ^ computableFunctionsLogBound n s) :=
            Nat.log_mono_right hTs
          _ = computableFunctionsLogBound n s :=
            Nat.log_pow (by decide : 1 < 2) (computableFunctionsLogBound n s)
      calc
        H.length ≤ Nat.log 2 Ts.length + 1 := hHlen
        _ ≤ computableFunctionsLogBound n s + 1 := Nat.add_le_add_right hlog 1
        _ ≤ bound n := by
          simpa [bound, s] using computableFunctionsLogBound_hitting_le n
    · simpa [Ts, s] using hHhit
  obtain ⟨hit, hhit, htestHit⟩ := exists_computable_of_computable_test htest hex
  refine ⟨hit, hhit, ?_, ?_⟩
  · intro n
    have h := htestHit n
    change (decide ((hit n).length ≤ bound n) &&
      hitsTables n (S (n, 2 ^ (n / 3))) (hit n)) = true at h
    have h' : decide ((hit n).length ≤ bound n) = true ∧
        hitsTables n (S (n, 2 ^ (n / 3))) (hit n) = true := by
      simpa only [Bool.and_eq_true] using h
    exact of_decide_eq_true h'.1
  · intro n
    have h := htestHit n
    change (decide ((hit n).length ≤ bound n) &&
      hitsTables n (S (n, 2 ^ (n / 3))) (hit n)) = true at h
    have h' : decide ((hit n).length ≤ bound n) = true ∧
        hitsTables n (S (n, 2 ^ (n / 3))) (hit n) = true := by
      simpa only [Bool.and_eq_true] using h
    exact h'.2

/-- There is a computable function `hit` such that `hit n` is a list of at most
`2 ^ (n / 3) * (6 * n + 12)` strings which meets the accepting set of every `n`-input Boolean
function of circuit complexity at most `2 ^ (n / 3)` that accepts at least half of its inputs. -/
theorem exists_computable_hitting :
    ∃ hit : ℕ → List (List Bool), Computable hit ∧
      (∀ n : ℕ, (hit n).length ≤ 2 ^ (n / 3) * (6 * n + 12)) ∧
      ∀ (n : ℕ) (f : BooleanFunction n),
        complexity interpretation (single f) ≤ 2 ^ (n / 3) →
        2 ^ n ≤ 2 * (Finset.univ.filter fun x : BitString n => f x = true).card →
        ∃ x : BitString n, List.ofFn x ∈ hit n ∧ f x = true := by
  obtain ⟨S, hS, hSmem, hSlen⟩ := exists_computable_smallFunctions
  obtain ⟨hit, hhit, hhitlen, hhitTables⟩ :=
    exists_computable_tableHitting hS hSlen
  refine ⟨hit, hhit, hhitlen, ?_⟩
  intro n f hcomplex hlarge
  have hHit := hhitTables n
  have hHit' := hHit
  simp only [hitsTables, Bool.and_eq_true, List.all_eq_true] at hHit'
  rcases hHit' with ⟨hWords, hTables⟩
  have hTableMem : truthTable f ∈ S (n, 2 ^ (n / 3)) :=
    hSmem n (2 ^ (n / 3)) f hcomplex
  have hTableDense :
      (truthTable f).length = 2 ^ n ∧
        2 ^ n ≤ 2 * (truthTable f).countP id := by
    constructor
    · exact length_truthTable f
    · simpa only [countP_truthTable] using hlarge
  have hAny : (hit n).any (fun w => tableValue n (truthTable f) w) = true := by
    have h := hTables (truthTable f) hTableMem
    rw [ite_eq_left hTableDense] at h
    exact h
  obtain ⟨w, hwmem, hwval⟩ := List.any_eq_true.mp hAny
  have hwlen : w.length = n := of_decide_eq_true (hWords w hwmem)
  cases hwlen
  refine ⟨w.get, ?_, ?_⟩
  · simpa only [List.ofFn_get] using hwmem
  · have hval := tableValue_truthTable f w.get
    have hEq : tableValue w.length (truthTable f) w =
        tableValue w.length (truthTable f) (List.ofFn w.get) :=
      congrArg (tableValue w.length (truthTable f)) (List.ofFn_get w).symm
    calc
      f w.get = tableValue w.length (truthTable f) (List.ofFn w.get) := hval.symm
      _ = tableValue w.length (truthTable f) w := hEq.symm
      _ = true := hwval

end Cslib.Circuits.Boolean
