/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham.Algebra
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Interface
public import KolmogorovFrontier.HiraharaNanashima.Cobham.Pairing

/-!
# The pairing projections, reversal and unary length in Cobham's algebra

The statements follow the library Complexitylib, where these facts about `FP` were proved by
Turing machines; here they are proved inside Cobham's algebra.

## Main results

- `Cobham.fstBlock_mem_FP`, `Cobham.sndBlock_mem_FP` — the projections `pairFst` and `pairSnd`
- `reverse_mem_FP` — reversal of a string
- `unaryLength_mem_FP` — the unary form `1^|x|` of the length
- `Cobham.cons_mem_FP` — prepending a fixed bit
-/


public section

namespace HiraharaNanashima

namespace Complexity

/-- Reversal of a bit string is in `FP`: a limited recursion on notation that appends the
peeled bit to the recursive value, bounded by the argument. -/
theorem reverse_mem_FP : (fun x : List Bool => x.reverse) ∈ FP := by
  have hrec : ∀ (x : List Bool) (v : Fin 0 → List Bool),
      recNotation (fun _ : Fin 0 → List Bool => ([] : List Bool))
        (fun w : Fin 2 → List Bool => w 1 ++ [false])
        (fun w : Fin 2 → List Bool => w 1 ++ [true]) x v = x.reverse := by
    intro x v
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> simp [ih]
  have hstep : ∀ b : Bool, Cobham fun w : Fin 2 → List Bool => w 1 ++ [b] := fun b =>
    Cobham.appendFn (.proj 1) (Cobham.const [b])
  change Cobham fun v : Fin 1 → List Bool => (v 0).reverse
  refine (Cobham.boundedRec .empty (hstep false) (hstep true) (.proj 0) ?_).of_eq fun v => ?_
  · intro x v
    rw [hrec, Fin.cons_zero]
    simp
  · rw [hrec]

/-- The unary form `1^|x|` of the length of a string is in `FP`: a limited recursion on
notation that prepends a `true` for each peeled bit. -/
theorem unaryLength_mem_FP :
    (fun x : List Bool => List.replicate x.length true) ∈ FP := by
  have hrec : ∀ (x : List Bool) (v : Fin 0 → List Bool),
      recNotation (fun _ : Fin 0 → List Bool => ([] : List Bool))
        (fun w : Fin 2 → List Bool => true :: w 1)
        (fun w : Fin 2 → List Bool => true :: w 1) x v
        = List.replicate x.length true := by
    intro x v
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> simp [ih, List.replicate_succ]
  have hstep : Cobham fun w : Fin 2 → List Bool => true :: w 1 :=
    (Cobham.comp (.bit true) fun _ : Fin 1 => .proj 1).of_eq fun v => rfl
  change Cobham fun v : Fin 1 → List Bool => List.replicate (v 0).length true
  refine (Cobham.boundedRec .empty hstep hstep (.proj 0) ?_).of_eq fun v => ?_
  · intro x v
    rw [hrec, Fin.cons_zero]
    simp
  · rw [hrec]

namespace Cobham

/-- Prepending a fixed bit is in `FP`. -/
theorem cons_mem_FP (b : Bool) : (fun x : List Bool => b :: x) ∈ FP := Cobham.bit b

/-! ### The first projection

`pairFst` is computed by iterating a scanning step on the state `true :: acc`, where `acc` is the
part of the first component read so far; the step looks at the next two bits of the argument,
which it finds by dropping a ruler of length `2 * |acc|`.  The flag `false` records that the
scan has stopped. -/

/-- One step of the scan for `pairFst`, on the state and the argument. -/
private def fstScanStep (st z : List Bool) : List Bool :=
  caseBit₀ st
    (caseBit₀ (matchPrefix [false, false] (z.drop (st.tail ++ st.tail).length))
      (true :: (st.tail ++ [false]))
      (caseBit₀ (matchPrefix [true, true] (z.drop (st.tail ++ st.tail).length))
        (true :: (st.tail ++ [true]))
        (false :: st.tail)))
    st

private theorem caseBit₀_matchPrefix (c x a b : List Bool) :
    caseBit₀ (matchPrefix c x) a b = if c <+: x then a else b := by
  by_cases h : c <+: x
  · rw [(matchPrefix_eq_true_iff c x).mpr h]
    simp [h]
  · rcases matchPrefix_flag c x with h' | h'
    · exact absurd ((matchPrefix_eq_true_iff c x).mp h') h
    · rw [h']
      simp [h]

private theorem fstScanStep_mem :
    Cobham fun w : Fin 2 → List Bool => fstScanStep (w 0) (w 1) := by
  have hacc : Cobham fun w : Fin 2 → List Bool => (w 0).tail := tailFn (.proj 0)
  have hrest : Cobham fun w : Fin 2 → List Bool =>
      (w 1).drop ((w 0).tail ++ (w 0).tail).length :=
    dropFn (appendFn hacc hacc) (.proj 1)
  have hcons : ∀ b : Bool, Cobham fun w : Fin 2 → List Bool => true :: ((w 0).tail ++ [b]) :=
    fun b => (Cobham.comp (.bit true) fun _ : Fin 1 =>
      appendFn hacc (Cobham.const [b])).of_eq fun v => rfl
  have hstop : Cobham fun w : Fin 2 → List Bool => false :: (w 0).tail :=
    (Cobham.comp (.bit false) fun _ : Fin 1 => hacc).of_eq fun v => rfl
  exact (iteFn (.proj 0)
    (iteFn (matchPrefixFn hrest [false, false]) (hcons false)
      (iteFn (matchPrefixFn hrest [true, true]) (hcons true) hstop))
    (.proj 0)).of_eq fun v => rfl

private theorem pairFst_length_le (z : List Bool) : (pairFst z).length ≤ z.length := by
  induction z using pairFst.induct with
  | case1 z ih => simp [pairFst]; omega
  | case2 z ih => simp [pairFst]; omega
  | case3 z h1 h2 => simp [pairFst]

private theorem pairFst_eq_cons {z t : List Bool} {b : Bool} (h : pairFst z = b :: t) :
    ∃ r, z = b :: b :: r ∧ pairFst r = t := by
  match z, b, h with
  | false :: false :: r, false, h => exact ⟨r, rfl, by simpa [pairFst] using h⟩
  | true :: true :: r, true, h => exact ⟨r, rfl, by simpa [pairFst] using h⟩
  | [], _, h => simp [pairFst] at h
  | [_], _, h => simp [pairFst] at h
  | false :: true :: r, _, h => simp [pairFst] at h
  | true :: false :: r, _, h => simp [pairFst] at h
  | false :: false :: r, true, h => simp [pairFst] at h
  | true :: true :: r, false, h => simp [pairFst] at h

private theorem pairFst_drop (k : ℕ) :
    ∀ z : List Bool, k ≤ (pairFst z).length → pairFst (z.drop (2 * k)) = (pairFst z).drop k := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
      intro z hk
      obtain ⟨b, t, hbt⟩ := List.exists_cons_of_length_pos (show 0 < (pairFst z).length by omega)
      obtain ⟨r, hr, hrt⟩ := pairFst_eq_cons hbt
      have hk' : k ≤ (pairFst r).length := by
        rw [hrt]; rw [hbt] at hk; simpa using hk
      subst hr
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.drop_succ_cons, List.drop_succ_cons,
        ih r hk', hbt, hrt]
      rfl

private theorem fstScanStep_run (acc z : List Bool) :
    fstScanStep (true :: acc) z =
      if [false, false] <+: z.drop (acc ++ acc).length then true :: (acc ++ [false])
      else if [true, true] <+: z.drop (acc ++ acc).length then true :: (acc ++ [true])
      else false :: acc := by
  simp only [fstScanStep, caseBit₀_cons, Bool.cond_true, caseBit₀_matchPrefix, List.tail_cons]

private theorem fstScanStep_stop (acc z : List Bool) :
    fstScanStep (false :: acc) z = false :: acc := by
  simp only [fstScanStep, caseBit₀_cons, Bool.cond_false]

private theorem fstScan_iterate (z : List Bool) (k : ℕ) :
    (fun s => fstScanStep s z)^[k] [true] =
      decide (k ≤ (pairFst z).length) :: (pairFst z).take k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hlen : ((pairFst z).take k ++ (pairFst z).take k).length
          = 2 * min k (pairFst z).length := by
        simp; omega
      by_cases hk : k < (pairFst z).length
      · have hk1 : k ≤ (pairFst z).length := hk.le
        have hdrop := pairFst_drop k z hk1
        rw [List.drop_eq_getElem_cons hk] at hdrop
        obtain ⟨r, hr, -⟩ := pairFst_eq_cons hdrop
        rw [decide_eq_true hk1, fstScanStep_run, hlen, min_eq_left hk1, hr,
          decide_eq_true (by omega : k + 1 ≤ (pairFst z).length),
          List.take_succ_eq_append_getElem hk]
        cases (pairFst z)[k] <;> simp
      · by_cases hk2 : k = (pairFst z).length
        · have hdrop := pairFst_drop k z hk2.le
          rw [hk2, List.drop_length] at hdrop
          have hnff : ¬ [false, false] <+: z.drop (2 * k) := by
            rintro ⟨s, hs⟩
            rw [hk2] at hs
            rw [← hs] at hdrop
            simp [pairFst] at hdrop
          have hntt : ¬ [true, true] <+: z.drop (2 * k) := by
            rintro ⟨s, hs⟩
            rw [hk2] at hs
            rw [← hs] at hdrop
            simp [pairFst] at hdrop
          rw [decide_eq_true hk2.le, fstScanStep_run, hlen, min_eq_left hk2.le]
          simp only [hnff, hntt, ↓reduceIte]
          rw [decide_eq_false (by omega),
            List.take_of_length_le (by omega : (pairFst z).length ≤ k),
            List.take_of_length_le (by omega : (pairFst z).length ≤ k + 1)]
        · rw [decide_eq_false (by omega), fstScanStep_stop, decide_eq_false (by omega),
            List.take_of_length_le (by omega : (pairFst z).length ≤ k),
            List.take_of_length_le (by omega : (pairFst z).length ≤ k + 1)]

private theorem fstScan_length_le (z : List Bool) (k : ℕ) :
    ((fun s => fstScanStep s z)^[k] [true]).length ≤ (true :: z).length := by
  rw [fstScan_iterate]
  have := pairFst_length_le z
  simp only [List.length_cons, List.length_take]
  omega

/-- The first projection `pairFst` of a pair is in `FP`: the scan of the doubled bits is a
bounded iteration of a step that tests the next two bits against constants. -/
theorem fstBlock_mem_FP : pairFst ∈ FP := by
  have hiter := iterFn (n := 1) (e := fun _ : Fin 1 → List Bool => [true])
    (f := fun w : Fin 2 → List Bool => fstScanStep (w 0) (w 1))
    (j := fun w : Fin 2 → List Bool => true :: w 1)
    (Cobham.const _) fstScanStep_mem
    ((Cobham.comp (.bit true) fun _ : Fin 1 => .proj 1).of_eq fun v => rfl)
    (fun (c : List Bool) (v : Fin 1 → List Bool) => fstScan_length_le (v 0) c.length)
  have hall := comp₂ (n := 1) hiter (.proj 0) (.proj 0)
  change Cobham fun v : Fin 1 → List Bool => pairFst (v 0)
  refine (tailFn hall).of_eq fun v => ?_
  change ((fun s => fstScanStep s (v 0))^[(v 0).length] [true]).tail = pairFst (v 0)
  rw [fstScan_iterate, List.tail_cons, List.take_of_length_le (pairFst_length_le _)]

/-! ### The second projection -/

private theorem pairSnd_eq_scan : ∀ z : List Bool, pairSnd z =
    if [false, true] <+: z.drop (2 * (pairFst z).length) then
      (z.drop (2 * (pairFst z).length)).drop 2 else []
  | [] => by simp [pairSnd, unpair?, pairFst]
  | [b] => by cases b <;> simp [pairSnd, unpair?, pairFst]
  | false :: true :: y => by simp [pairSnd, unpair?, pairFst]
  | true :: false :: y => by simp [pairSnd, unpair?, pairFst]
  | false :: false :: z => by
      have hs : pairSnd (false :: false :: z) = pairSnd z := by
        rcases hu : unpair? z with _ | ⟨p, q⟩ <;> simp [pairSnd, unpair?, hu]
      have e : 2 * (pairFst (false :: false :: z)).length = 2 * (pairFst z).length + 1 + 1 := by
        simp only [pairFst, List.length_cons]
        omega
      rw [hs, pairSnd_eq_scan z, e, List.drop_succ_cons, List.drop_succ_cons]
  | true :: true :: z => by
      have hs : pairSnd (true :: true :: z) = pairSnd z := by
        rcases hu : unpair? z with _ | ⟨p, q⟩ <;> simp [pairSnd, unpair?, hu]
      have e : 2 * (pairFst (true :: true :: z)).length = 2 * (pairFst z).length + 1 + 1 := by
        simp only [pairFst, List.length_cons]
        omega
      rw [hs, pairSnd_eq_scan z, e, List.drop_succ_cons, List.drop_succ_cons]

/-- The second projection `pairSnd` of a pair is in `FP`: drop the doubled first component and
the separator, if the separator is there. -/
theorem sndBlock_mem_FP : pairSnd ∈ FP := by
  have hx : Cobham fun v : Fin 1 → List Bool => pairFst (v 0) := fstBlock_mem_FP
  have hrest : Cobham fun v : Fin 1 → List Bool =>
      (v 0).drop (pairFst (v 0) ++ pairFst (v 0)).length :=
    dropFn (appendFn hx hx) (.proj 0)
  have hsel : Cobham fun v : Fin 1 → List Bool =>
      caseBit₀ (matchPrefix [false, true] ((v 0).drop (pairFst (v 0) ++ pairFst (v 0)).length))
        (((v 0).drop (pairFst (v 0) ++ pairFst (v 0)).length).drop [false, false].length) [] :=
    iteFn (matchPrefixFn hrest [false, true]) (dropFn (Cobham.const [false, false]) hrest)
      (Cobham.const [])
  change Cobham fun v : Fin 1 → List Bool => pairSnd (v 0)
  refine hsel.of_eq fun v => ?_
  have hlen : (pairFst (v 0) ++ pairFst (v 0)).length = 2 * (pairFst (v 0)).length := by
    simp only [List.length_append]
    omega
  rw [pairSnd_eq_scan, hlen, caseBit₀_matchPrefix]
  rfl

end Cobham

end Complexity

end HiraharaNanashima
