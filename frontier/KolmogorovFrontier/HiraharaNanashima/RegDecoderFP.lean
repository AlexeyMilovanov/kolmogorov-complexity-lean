/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.MachinePlan

/-!
# Two polynomial-time facts for the decoder machine

* the binary representation of `|x| + 1` (copied from the gamma-length construction);
* the number `S` of samples per decoding round, in unary, from unary `n`, unary `a` and a
  pad of length at least `2^a` (the grid-ruler construction with `S` in place of `M`).
-/

public section

namespace HiraharaNanashima

/-- The binary representation of `|x| + 1` is computable in Cobham's class. -/
theorem cobham_len_succ_bits :
    Complexity.Cobham (fun v : Fin 1 → Word => ((v 0).length + 1).bits) := by
  let inc : Word → Word := fun x => Complexity.recNotation
    (fun _ : Fin 0 → Word => [true])
    (fun v : Fin 2 → Word => true :: v 0)
    (fun v : Fin 2 → Word => false :: v 1) x Fin.elim0
  have inc_nil : inc [] = [true] := rfl
  have inc_zero (x : Word) : inc (false :: x) = true :: x := rfl
  have inc_one (x : Word) : inc (true :: x) = false :: inc x := rfl
  have inc_length (x : Word) : (inc x).length ≤ x.length + 1 := by
    induction x with
    | nil => simp [inc_nil]
    | cons b x ih =>
      cases b <;> simp [inc_zero, inc_one]
      omega
  have hcons {n : ℕ} (b : Bool) (i : Fin n) :
      Complexity.Cobham (fun v : Fin n → Word => b :: v i) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj i)).of_eq
      (fun _ => rfl)
  have hinc : inc ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0)
      (Complexity.Cobham.const [true]) (hcons true 0) (hcons false 1)
      (hcons true 0) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact inc_length x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  have inc_bits (n : ℕ) : inc n.bits = (n + 1).bits := by
    induction n using Nat.binaryRec' with
    | zero => simp [inc_nil]
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      cases b
      · simp [inc_zero, Nat.bit]
      · rw [inc_one, ih,
          show Nat.bit true n + 1 = 2 * (n + 1) by simp [Nat.bit]; omega,
          Nat.bit0_bits (n + 1) (Nat.succ_ne_zero n)]
  let count : Word → Word := fun x => Complexity.recNotation
    (fun _ : Fin 0 → Word => [true])
    (fun v : Fin 2 → Word => inc (v 1))
    (fun v : Fin 2 → Word => inc (v 1)) x Fin.elim0
  have count_nil : count [] = [true] := rfl
  have count_cons (b : Bool) (x : Word) : count (b :: x) = inc (count x) := by
    cases b <;> rfl
  have count_length (x : Word) : (count x).length ≤ x.length + 1 := by
    induction x with
    | nil => simp [count_nil]
    | cons b x ih =>
      rw [count_cons]
      have := inc_length (count x)
      simp only [List.length_cons]
      omega
  have count_bits (x : Word) : count x = (x.length + 1).bits := by
    induction x with
    | nil => simp [count_nil]
    | cons b x ih => rw [count_cons, ih, inc_bits, List.length_cons]
  have hcount : count ∈ Complexity.CobhamFP := by
    have hstep : Complexity.Cobham (fun v : Fin 2 → Word => inc (v 1)) :=
      (Complexity.Cobham.comp hinc (fun _ : Fin 1 => .proj 1)).of_eq
        (fun _ => rfl)
    refine (Complexity.Cobham.boundedRec (n := 0)
      (Complexity.Cobham.const [true]) hstep hstep (hcons true 0) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact count_length x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  exact hcount.of_eq (fun v => count_bits (v 0))

/-- The unary string of length `S` (samples per decoding round), guarded by the size conditions
on the inputs, is computable in Cobham's class. -/
theorem cobham_sample_ruler (hgamma : (fun w : Word => gamma w.length) ∈ Complexity.FP) :
    Complexity.Cobham (fun v : Fin 3 → Word =>
      if 0 < (v 0).length ∧ 2 ≤ (v 1).length ∧
          (v 1).length ≤ Nat.log2 (v 2).length then
        true :: List.replicate (codingParams (v 0).length (v 1).length).S false
      else []) := by
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hiteLen {k : ℕ} {a b x y : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b)
      (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (b v).length ≤ (a v).length then x v else y v) := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.lenLeFlag_mem ha hb)
      hx hy).of_eq ?_
    intro v
    rcases Complexity.Cobham.lenLeFlag_flag (a v) (b v) with h | h
    · simp [h, (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mp h,
        Complexity.caseBit₀]
    · have hn : ¬ (b v).length ≤ (a v).length := by
        intro hn
        have := (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mpr hn
        simp [h] at this
      simp [h, hn, Complexity.caseBit₀]
  let step : (Fin 3 → Word) → Word := fun v => (v 1 ++ v 1).take (v 2).length
  let power : Word → Word → Word := fun x cap => Complexity.recNotation
    (fun v : Fin 1 → Word => [false].take (v 0).length) step step x (fun _ => cap)
  have power_nil (cap : Word) : power [] cap = [false].take cap.length := rfl
  have power_cons (b : Bool) (x cap : Word) :
      power (b :: x) cap = (power x cap ++ power x cap).take cap.length := by
    cases b <;> rfl
  have power_eq (x cap : Word) :
      power x cap = List.replicate (min (2^x.length) cap.length) false := by
    induction x with
    | nil =>
      rw [power_nil]
      change (List.replicate 1 false).take cap.length =
        List.replicate (min (2^0) cap.length) false
      rw [List.take_replicate]
      congr 1
      simp only [pow_zero]
      omega
    | cons b x ih =>
      rw [power_cons, ih, ← List.replicate_add, List.take_replicate]
      congr 1
      simp only [List.length_cons, pow_succ]
      omega
  have hstep : Complexity.Cobham step :=
    Complexity.Cobham.takeFn (.proj 2) (Complexity.Cobham.appendFn (.proj 1) (.proj 1))
  have hpower : Complexity.Cobham (fun v : Fin 2 → Word => power (v 0) (v 1)) := by
    refine (Complexity.Cobham.boundedRec
      (Complexity.Cobham.takeFn (.proj 0) (Complexity.Cobham.const [false]))
      hstep hstep (.proj 1) ?_).of_eq ?_
    · intro x v
      have hv : v = (fun _ : Fin 1 => v 0) := by
        funext i
        rw [Subsingleton.elim i 0]
      rw [hv]
      change (power x (v 0)).length ≤ (v 0).length
      simp only [power_eq, List.length_replicate]
      exact Nat.min_le_right _ _
    · intro v
      have ht : Fin.tail v = (fun _ : Fin 1 => v 1) := by
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      simp only [ht]
      rfl
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    happly (Complexity.Cobham.bit b) hf
  have hrun : (fun w : Word => w.takeWhile id) ∈ Complexity.CobhamFP := by
    have heq (x : Word) (v : Fin 0 → Word) :
        Complexity.recNotation (fun _ : Fin 0 → Word => [])
          (fun _ : Fin 2 → Word => [])
          (fun v : Fin 2 → Word => true :: v 1) x v = x.takeWhile id := by
      induction x with
      | nil => rfl
      | cons b x ih => cases b <;> simp [Complexity.recNotation, ih]
    refine (Complexity.Cobham.boundedRec .empty .empty (hcons true (.proj 1))
      (.proj 0) ?_).of_eq ?_
    · intro x v
      rw [heq, Fin.cons_zero]
      exact (List.takeWhile_sublist id).length_le
    · intro v
      rw [heq]
  have run_gamma (n : ℕ) : (gamma n).takeWhile id =
      List.replicate (Nat.log2 (n+1)) true := by
    have hp (l : ℕ) (r : Word) :
        (List.replicate l true ++ false :: r).takeWhile id = List.replicate l true := by
      induction l with
      | zero => simp
      | succ l ih => simp [List.replicate_succ, ih]
    simp [gamma, List.append_assoc]
  let exponent : Word → Word := fun w => true :: (gamma w.tail.tail.length).takeWhile id
  let next : Word → Word := fun w =>
    if w.length ≤ 1 then [false] else power (exponent w) (w ++ w)
  have he : exponent ∈ Complexity.CobhamFP :=
    hcons true (happly hrun (happly
      (Complexity.FP_subset_CobhamFP hgamma)
      (Complexity.Cobham.tailFn (Complexity.Cobham.tailFn (.proj 0)))))
  have hnext : next ∈ Complexity.CobhamFP :=
    hiteLen (Complexity.Cobham.const [false]) (.proj 0)
      (Complexity.Cobham.const [false])
      ((Complexity.Cobham.comp₂ hpower he
        (Complexity.Cobham.appendFn (.proj 0) (.proj 0))).of_eq (fun _ => rfl))
  have next_eq (w : Word) : next w = List.replicate (nextPower w.length) false := by
    by_cases hn : w.length ≤ 1
    · simp [next, hn, nextPower]
    · have hs : w.tail.tail.length + 1 = w.length - 1 := by
        simp only [List.length_tail]
        omega
      have hel : (exponent w).length = Nat.log2 (w.length - 1) + 1 := by
        simp only [exponent, List.length_cons, run_gamma, List.length_replicate, hs]
      have hcap : 2^(Nat.log2 (w.length - 1) + 1) ≤ w.length + w.length := by
        have := Nat.log2_self_le (by omega : w.length - 1 ≠ 0)
        rw [pow_succ]
        omega
      simp [next, hn, power_eq, hel, Nat.min_eq_left hcap, nextPower]
  let p : (Fin 3 → Word) → Word := fun v => power (v 1) (false :: v 2)
  have hp : Complexity.Cobham p :=
    (Complexity.Cobham.comp₂ hpower (.proj 1) (hcons false (.proj 2))).of_eq
      (fun _ => rfl)
  let fourN : (Fin 3 → Word) → Word := fun v => (v 0 ++ v 0) ++ (v 0 ++ v 0)
  let fourP : (Fin 3 → Word) → Word := fun v => (p v ++ p v) ++ (p v ++ p v)
  have hfourN : Complexity.Cobham fourN :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn (.proj 0) (.proj 0))
      (Complexity.Cobham.appendFn (.proj 0) (.proj 0))
  have hfourP : Complexity.Cobham fourP :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn hp hp)
      (Complexity.Cobham.appendFn hp hp)
  let select : Word → Word → Word := fun x y => if x.length ≤ y.length then y else x
  have hmax {k : ℕ} {x y : (Fin k → Word) → Word}
      (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => select (x v) (y v)) := hiteLen hy hx hy hx
  have select_length (x y : Word) : (select x y).length = max x.length y.length := by
    dsimp [select]
    split
    · rename_i h
      exact (max_eq_right h).symm
    · rename_i h
      exact (max_eq_left (Nat.le_of_not_ge h)).symm
  let r : (Fin 3 → Word) → Word := fun v =>
    next (select (List.replicate 16 false) (select (fourN v) (fourP v)))
  have hr : Complexity.Cobham r :=
    happly hnext (hmax (Complexity.Cobham.const (List.replicate 16 false))
      (hmax hfourN hfourP))
  let ell : (Fin 3 → Word) → Word := fun v => next (v 0)
  have hell : Complexity.Cobham ell := happly hnext (.proj 0)
  -- K = 32·ell·R³ and S = K³, as unary words
  let kw : (Fin 3 → Word) → Word := fun v =>
    Complexity.smash (Complexity.smash (Complexity.smash
      (Complexity.smash (ell v) (List.replicate 32 true)) (r v)) (r v)) (r v)
  have hkw : Complexity.Cobham kw :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash
      (Complexity.Cobham.comp₂ Complexity.Cobham.smash
        (Complexity.Cobham.comp₂ Complexity.Cobham.smash
          (Complexity.Cobham.comp₂ Complexity.Cobham.smash hell
            (Complexity.Cobham.const (List.replicate 32 true))) hr) hr) hr
  let sgrid : (Fin 3 → Word) → Word := fun v =>
    List.replicate (Complexity.smash (Complexity.smash (kw v) (kw v)) (kw v)).length false
  have hsgrid : Complexity.Cobham sgrid :=
    (Complexity.Cobham.zeroBlockFn
      (Complexity.Cobham.comp₂ Complexity.Cobham.smash
        (Complexity.Cobham.comp₂ Complexity.Cobham.smash hkw hkw) hkw)).of_eq
      (fun _ => by simp [sgrid])
  have hresult := hiteLen (.proj 0) (Complexity.Cobham.const [false])
    (hiteLen (.proj 1) (Complexity.Cobham.const [false, false])
      (hiteLen (.proj 2) hp (hcons true hsgrid) .empty) .empty) .empty
  refine hresult.of_eq ?_
  intro v
  have plen : (p v).length = min (2^(v 1).length) ((v 2).length + 1) := by
    simp [p, power_eq]
  have hcheck : (p v).length ≤ (v 2).length ↔ 2^(v 1).length ≤ (v 2).length := by
    rw [plen]
    omega
  have hlog : (2 ≤ (v 1).length ∧ 2^(v 1).length ≤ (v 2).length) ↔
      (2 ≤ (v 1).length ∧ (v 1).length ≤ Nat.log2 (v 2).length) := by
    by_cases hz : (v 2).length = 0
    · have hpos : 0 < 2^(v 1).length := Nat.pow_pos (by decide)
      simp only [hz, Nat.log2_zero]
      omega
    · rw [Nat.le_log2 hz]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hcheck,
    show (1 ≤ (v 0).length) ↔ 0 < (v 0).length by omega, ← ite_and, hlog]
  by_cases h : 0 < (v 0).length ∧ 2 ≤ (v 1).length ∧
      (v 1).length ≤ Nat.log2 (v 2).length
  · have hpow : 2^(v 1).length ≤ (v 2).length := (hlog.mpr h.2).2
    have peq : (p v).length = 2^(v 1).length := by
      rw [plen, Nat.min_eq_left (by omega)]
    have geq : sgrid v =
        List.replicate (codingParams (v 0).length (v 1).length).S false := by
      have hn4 : (fourN v).length = 4*(v 0).length := by
        change ((v 0 ++ v 0) ++ (v 0 ++ v 0)).length = _
        simp only [List.length_append]; ring
      have hp4 : (fourP v).length = 4*2^(v 1).length := by
        change ((p v ++ p v) ++ (p v ++ p v)).length = _
        simp only [List.length_append, peq]; ring
      have hrlen : (r v).length =
          nextPower (max 16 (max (4 * (v 0).length) (4 * 2 ^ (v 1).length))) := by
        change (next (select (List.replicate 16 false) (select (fourN v) (fourP v)))).length = _
        rw [next_eq, List.length_replicate, select_length, select_length, hn4, hp4,
          List.length_replicate]
      have hell : (ell v).length = nextPower (v 0).length := by
        change (next (v 0)).length = _
        rw [next_eq, List.length_replicate]
      have hlenS : (Complexity.smash (Complexity.smash (kw v) (kw v)) (kw v)).length =
          (codingParams (v 0).length (v 1).length).S := by
        simp only [kw, Complexity.smash_length, List.length_replicate, hrlen, hell, codingParams]
        ring
      simp only [sgrid, hlenS]
    simp [h, geq]
  · simp [h]

end HiraharaNanashima
