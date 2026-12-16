/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegDecoderBase
public import Mathlib.Data.Nat.Size

/-!
# Facts used by the decoder machine

Stream machines: runs agree when coins agree on the prefix that can be read; tapes and
output grow by at most one cell per step. Binary words: `wordValue (Nat.bits k) = k`.
Parsing: gamma codes, framed words and constructed codes.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Stream machines -/

/-- A frozen step reads only the coin at the current coin cursor: two coin streams that agree
there give the same step. -/
theorem stepFrozen_coins_eq (M : StreamMachine) (prog : ℕ → Option Bool) (adv : Word)
    (c₁ c₂ : ℕ → Bool) (c : StreamCfg) (h : c₁ c.coinCursor = c₂ c.coinCursor) :
    stepFrozen M ⟨prog, adv, c₁⟩ c = stepFrozen M ⟨prog, adv, c₂⟩ c := by
  unfold stepFrozen
  split
  · rfl
  · cases M.table[c.state]?.getD .halt <;> simp [h]

/-- A frozen step advances the coin cursor by at most one. -/
theorem stepFrozen_coinCursor_le (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) :
    (stepFrozen M s c).coinCursor ≤ c.coinCursor + 1 := by
  unfold stepFrozen
  split
  · simp
  · cases M.table[c.state]?.getD .halt <;> simp

/-- After `t` steps the coin cursor has advanced by at most `t`. -/
theorem streamRun_coinCursor_le (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (t : ℕ) :
    (streamRun M s t c).coinCursor ≤ c.coinCursor + t := by
  induction t with
  | zero => simp [streamRun]
  | succ t ih =>
    change (stepFrozen M s (streamRun M s t c)).coinCursor ≤ _
    have := stepFrozen_coinCursor_le M s (streamRun M s t c)
    omega

/-- Runs of `t` steps agree when the coin streams agree on the positions below
`c.coinCursor + t`, the only ones that can be read. -/
theorem streamRun_coins_agree (M : StreamMachine) (prog : ℕ → Option Bool) (adv : Word)
    (c₁ c₂ : ℕ → Bool) (c : StreamCfg) (t : ℕ) (h : ∀ i < c.coinCursor + t, c₁ i = c₂ i) :
    streamRun M ⟨prog, adv, c₁⟩ t c = streamRun M ⟨prog, adv, c₂⟩ t c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change stepFrozen M _ (streamRun M _ t c) =stepFrozen M _ (streamRun M _ t c)
    rw [ih (fun i hi => h i (by omega))]
    apply stepFrozen_coins_eq
    have := streamRun_coinCursor_le M ⟨prog, adv, c₂⟩ c t
    exact h _ (by omega)

/-- A frozen step lengthens the output by at most one symbol. -/
theorem stepFrozen_output_le (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) :
    (stepFrozen M s c).output.length ≤ c.output.length + 1 := by
  unfold stepFrozen
  split
  · simp
  · cases M.table[c.state]?.getD .halt <;> simp

/-- After `t` steps the output is at most `t` symbols longer. -/
theorem streamRun_output_le (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (t : ℕ) :
    (streamRun M s t c).output.length ≤ c.output.length + t := by
  induction t with
  | zero => simp [streamRun]
  | succ t ih =>
    change (stepFrozen M s (streamRun M s t c)).output.length ≤ _
    have := stepFrozen_output_le M s (streamRun M s t c)
    omega

/-- Total size of a tape zipper. -/
def tsize (p : Word × Word) : ℕ := p.1.length + p.2.length

/-- Replacing the zipper at position `t` by one at most one cell larger than the old one
raises the size of every zipper in the list by at most one. -/
theorem tsize_set (l : List (Word × Word)) (t i : ℕ) (q : Word × Word)
    (hq : tsize q ≤ tsize (l[t]?.getD ([], [])) + 1) :
    tsize ((l.set t q).getD i ([], [])) ≤ tsize (l.getD i ([], [])) + 1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : t = i
  · subst h
    by_cases ht : t < l.length
    · simp only [↓reduceIte, ht, Option.getD_some]
      exact hq
    · simp [ht]
  · simp [h]

/-- A frozen step enlarges each work tape by at most one cell. -/
theorem stepFrozen_tsize (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (i : ℕ) :
    tsize ((stepFrozen M s c).work.getD i ([], [])) ≤ tsize (c.work.getD i ([], [])) + 1 := by
  unfold stepFrozen
  split
  · simp
  · cases M.table[c.state]?.getD .halt with
    | writeWork t b j =>
      simp only
      apply tsize_set
      simp only [tsize, List.length_cons, List.length_drop]
      omega
    | left t j =>
      simp only
      apply tsize_set
      simp only [tsize, List.length_cons, List.length_drop]
      omega
    | right t j =>
      simp only
      apply tsize_set
      simp only [tsize, List.length_cons, List.length_drop]
      omega
    | _ => simp

/-- After `t` steps each work tape has grown by at most `t` cells. -/
theorem streamRun_tsize (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (t i : ℕ) :
    tsize ((streamRun M s t c).work.getD i ([], [])) ≤ tsize (c.work.getD i ([], [])) + t := by
  induction t with
  | zero => simp [streamRun]
  | succ t ih =>
    change tsize ((stepFrozen M s (streamRun M s t c)).work.getD i ([], [])) ≤ _
    have := stepFrozen_tsize M s (streamRun M s t c) i
    omega

/-- In the initial configuration every work tape is empty. -/
theorem initialCfg_tsize (M : StreamMachine) (mode : Bool) (i : ℕ) :
    tsize ((initialCfg M mode).work.getD i ([], [])) = 0 := by
  simp only [initialCfg, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-! ## Binary words -/

/-- The value of a word with first bit `b` is `b` (as `0` or `1`) plus twice the value of the
rest. -/
theorem wordValue_cons (b : Bool) (w : Word) :
    wordValue (b :: w) = (if b then 1 else 0) + 2 * wordValue w := rfl

/-- The value of the little-endian bit list of `k` is `k`. -/
theorem wordValue_bits (k : ℕ) : wordValue k.bits = k := by
  induction k using Nat.binaryRec with
  | zero => simp [wordValue]
  | bit b n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      cases b
      · simp [wordValue]
      · rw [Nat.bits_append_bit 0 true (fun _ => rfl)]
        simp [wordValue, Nat.bit_val]
    · rw [Nat.bits_append_bit n b (fun h => absurd h (by omega)), wordValue_cons, ih,
        Nat.bit_val]
      cases b <;> simp; omega

/-- The binary expansion of `k` has at most `k` digits. -/
theorem bits_length_le_self (k : ℕ) : k.bits.length ≤ k := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- The length of the binary expansion is monotone. -/
theorem bits_length_mono {x y : ℕ} (h : x ≤ y) : x.bits.length ≤ y.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

/-- The binary expansion of `0` is empty. -/
theorem bits_zero : (0 : ℕ).bits = [] := by simp

/-- The binary expansion of `1` is the single digit `true`. -/
theorem bits_one : (1 : ℕ).bits = [true] := by simp

/-! ## Folds over ranges -/

/-- A left fold over `range (m + 1)` is a left fold over `range m` followed by the step at
index `m`. -/
theorem foldl_range_succ {α : Type} (f : α → ℕ → α) (init : α) (m : ℕ) :
    (List.range (m + 1)).foldl f init = f ((List.range m).foldl f init) m := by
  rw [List.range_succ, List.foldl_append]
  rfl

/-! ## Parsing -/

/-- Parsing the gamma code of `j` followed by any remainder returns `j` and the remainder. -/
theorem gamma_roundtrip' (j : ℕ) (rest : Word) :
    parseGamma (gamma j ++ rest) = some (j, rest) := by
  have hvalue (k v : ℕ) : bigValue (fixedBits k v) = v % 2^k := by
    induction k generalizing v with
    | zero => simp [fixedBits, bigValue, Nat.mod_one]
    | succ k ih =>
      have hprefix : (List.range k).map (fun i => v.testBit (k+1-1-i)) =
          fixedBits k (v/2) := by
        unfold fixedBits
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        rw [show k+1-1-i = (k-1-i)+1 by omega, Nat.testBit_add_one]
      have hbits : fixedBits (k+1) v = fixedBits k (v/2) ++ [v.testBit 0] := by
        simp only [fixedBits, List.range_succ, List.map_append, List.map_singleton]
        rw [hprefix]
        simp only [Nat.add_sub_cancel, Nat.sub_self]
        rfl
      have hbit : (if v.testBit 0 then 1 else 0 : ℕ) = v%2 := by
        rw [Nat.testBit_zero]
        have := Nat.mod_lt v (by decide : 0 < 2)
        split <;> simp_all
      rw [hbits]
      simp only [bigValue, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change 2 * bigValue (fixedBits k (v/2)) + _ = v % 2^(k+1)
      rw [ih, hbit, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mod_mul]
      omega
  have hprefix (n : ℕ) (tail : Word) :
      (List.replicate n true ++ false :: tail).takeWhile id = List.replicate n true := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]
  let l := Nat.log2 (j+1)
  have hlen : (fixedBits l (j+1)).length = l := by simp [fixedBits]
  have htake : (gamma j ++ rest).takeWhile id = List.replicate l true := by
    simpa only [gamma, l, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append]
      using hprefix l (fixedBits l (j+1) ++ rest)
  have hdrop : (gamma j ++ rest).drop (l+1) = fixedBits l (j+1) ++ rest := by
    simp [gamma, l, List.append_assoc, List.drop_append]
  have htakeBits : (fixedBits l (j+1) ++ rest).take l = fixedBits l (j+1) := by
    simpa only [hlen] using List.take_append_length (l₁ := fixedBits l (j+1)) (l₂ := rest)
  have hdropBits : (fixedBits l (j+1) ++ rest).drop l = rest := by
    simpa only [hlen] using List.drop_append_length (l₁ := fixedBits l (j+1)) (l₂ := rest)
  have hlo : 2^l ≤ j+1 := Nat.log2_self_le (by omega)
  have hhi : j+1 < 2^l * 2 := by
    simpa only [Nat.pow_succ] using (Nat.lt_log2_self (n := j+1))
  have hmod : (j+1) % 2^l = j+1-2^l := by
    rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
  have hnumber : 2^l + bigValue (fixedBits l (j+1)) - 1 = j := by
    rw [hvalue, hmod]
    omega
  have hcheck : l < (gamma j ++ rest).length ∧ l ≤ (fixedBits l (j+1) ++ rest).length := by
    simp only [gamma, fixedBits, List.length_append, List.length_replicate,
      List.length_singleton, List.length_map, List.length_range]
    change l < l + 1 + l + rest.length ∧ l ≤ l + rest.length
    omega
  unfold parseGamma
  simp only [htake, List.length_replicate, hdrop, hcheck, and_self, ite_true,
    htakeBits, hdropBits, hnumber]
  rfl

/-- The gamma code of `j` has length `2 ⌊log₂ (j + 1)⌋ + 1`. -/
theorem gamma_length' (j : ℕ) : (gamma j).length = 2 * Nat.log2 (j+1) + 1 := by
  simp [gamma, fixedBits]
  omega

/-- A word framed by the gamma code of its length is parsed back, leaving the remainder. -/
theorem parseWord_encodeWord (w rest : Word) :
    parseWord (gamma w.length ++ (w ++ rest)) = some (w, rest) := by
  simp [parseWord, gamma_roundtrip']

/-- A literal code (tag bit `false`, gamma code of the length `m`, then `m` bits) is parsed
into its fields. -/
theorem parseCode_lit (m : ℕ) (w : Word) (hw : w.length = m) :
    parseCode ([false] ++ gamma m ++ w) = some (false, m, 0, 0, 0, m, w) := by
  simp only [parseCode, List.cons_append,
      List.head?_cons, List.drop_succ_cons, List.drop_zero, Option.bind_eq_bind, Option.bind_some,
      List.nil_append, gamma_roundtrip']
  simp [hw]

/-- A literal code is parsed into its fields by the padded parser, whatever the pad bounds. -/
theorem parseCodeWithPads_lit (nB pB m : ℕ) (w : Word) (hw : w.length = m) :
    parseCodeWithPads nB pB ([false] ++ gamma m ++ w) = some (false, m, 0, 0, 0, m, w) := by
  simp only [parseCodeWithPads, List.cons_append,
      List.head?_cons, List.drop_succ_cons, List.drop_zero, Option.bind_eq_bind, Option.bind_some,
      List.nil_append, gamma_roundtrip']
  simp [hw]

/-- A constructed code (tag bit `true`, gamma codes of `m, n, a, s, k`, then a payload of
`k` bits) with admissible parameters is parsed into its fields. -/
theorem parseCode_tag (m n a s k : ℕ) (payload : Word) (h1 : m ≤ n) (h2 : 2 ≤ a)
    (h3 : s < (codingParams n a).M) (h4 : k ≤ m) (h5 : payload.length = k) :
    parseCode ([true] ++ gamma m ++ gamma n ++ gamma a ++ gamma s ++ gamma k ++ payload) =
      some (true, m, n, a, s, k, payload) := by
  simp only [parseCode, List.append_assoc, List.cons_append,
      List.head?_cons, List.drop_succ_cons, List.drop_zero, Option.bind_eq_bind, Option.bind_some,
      List.nil_append, gamma_roundtrip']
  simp [h1, h2, h3, h4, h5]

/-- A constructed code is parsed into its fields by the padded parser exactly when the
pad bounds `nB`, `pB` admit `n` and `a`; otherwise the result is `none`. -/
theorem parseCodeWithPads_tag (nB pB m n a s k : ℕ) (payload : Word) (h1 : m ≤ n)
    (h3 : s < (codingParams n a).M) (h4 : k ≤ m) (h5 : payload.length = k) :
    parseCodeWithPads nB pB
        ([true] ++ gamma m ++ gamma n ++ gamma a ++ gamma s ++ gamma k ++ payload) =
      if 0 < n ∧ n ≤ nB ∧ 2 ≤ a ∧ a ≤ Nat.log2 pB then some (true, m, n, a, s, k, payload)
      else none := by
  simp only [parseCodeWithPads, List.append_assoc, List.cons_append,
      List.head?_cons, List.drop_succ_cons, List.drop_zero, Option.bind_eq_bind, Option.bind_some,
      List.nil_append, gamma_roundtrip']
  by_cases h : 0 < n ∧ n ≤ nB ∧ 2 ≤ a ∧ a ≤ Nat.log2 pB
  · simp [h, h1, h3, h4, h5]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]

end RM
end HiraharaNanashima
