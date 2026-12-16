/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.MachinePlan
public import KolmogorovFrontier.HiraharaNanashima.Universal
public import KolmogorovFrontier.HiraharaNanashima.RegCoroutine
public import KolmogorovFrontier.HiraharaNanashima.RegDecoder
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderFP
public import CslibFrontier.Foundations.Data.Nat.BinarySize
public import Mathlib.Tactic.Push

/-!
# Assembly of the Hirahara–Nanashima construction

This file collects the lemmas of the Hirahara–Nanashima construction and proves
`hnEquivalence`, the existence of a machine realization that satisfies the equivalence
`HNEquivalenceTarget`. It contains: stream-machine configurations, their encoding and the
compiler goal; binary arithmetic and `FP`-computability of the decoder pieces; the
information-theoretic bounds (chain rule for cross entropy, Pinsker, smoothing); the
rejection sampler and its prediction guarantees; the arithmetic-coding scheme with its length
and success bounds; and the passage from prequential predictability to compression.
-/

@[expose] public section

namespace HiraharaNanashima
noncomputable section

/-- Decoding the encoding of a stream-machine configuration returns the configuration. -/
theorem decodeCfg_encodeCfg (c : StreamCfg) :
    decodeCfg (encodeCfg c) = some c := by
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
  have hprefix (n : ℕ) (rest : Word) :
      (List.replicate n true ++ false :: rest).takeWhile id = List.replicate n true := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, ih]
  have hgamma (j : ℕ) (rest : Word) :
      parseGamma (gamma j ++ rest) = some (j, rest) := by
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
  have hword (w rest : Word) : parseWord (encodeWord w ++ rest) = some (w, rest) := by
    simp [parseWord, encodeWord, List.append_assoc, hgamma]
  have hwork (ps : List (Word × Word)) (rest : Word) :
      parseWork ps.length ((ps.flatMap fun p => encodeWord p.1 ++ encodeWord p.2) ++ rest) =
        some (ps, rest) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp [parseWork, List.append_assoc, hword, ih]
  cases c
  simp [decodeCfg, encodeCfg, List.append_assoc, hgamma, hword, hwork]

/-- Running a stream machine for `t + 1` steps is one frozen step after running for `t`. -/
theorem streamRun_succ (M : StreamMachine) (s : StreamInputs) (t : ℕ) (c : StreamCfg) :
    streamRun M s (t+1) c = stepFrozen M s (streamRun M s t c) := by
  rfl

/-- After `t` steps a stream machine has output at most `t` bits. -/
theorem observed_length_le (M : StreamMachine) (s : StreamInputs) (t : ℕ) (mode : Bool) :
    (streamRun M s t (initialCfg M mode)).output.length ≤ t := by
  have hstep (c : StreamCfg) :
      (stepFrozen M s c).output.length ≤ c.output.length + 1 := by
    unfold stepFrozen
    split
    · simp
    · cases (M.table[c.state]?.getD .halt) <;> simp
  induction t with
  | zero => simp [streamRun, initialCfg]
  | succ t ih =>
    rw [streamRun_succ]
    exact (hstep _).trans (Nat.add_le_add_right ih 1)

/-- The first `t` steps of a stream machine depend only on the first `t + 1` symbols of
each input stream. -/
theorem run_eq_of_stream_prefix_eq (M : StreamMachine) (s s' : StreamInputs) (t : ℕ)
    (mode : Bool) (h : AgreeFirst (t + 1) s s') :
    streamRun M s t (initialCfg M mode) = streamRun M s' t (initialCfg M mode) := by
  have hstep (c : StreamCfg) :
      (stepFrozen M s c).programCursor ≤ c.programCursor + 1 ∧
      (stepFrozen M s c).coinCursor ≤ c.coinCursor + 1 := by
    unfold stepFrozen
    split
    · simp
    · cases (M.table[c.state]?.getD .halt) <;> simp
  have hcursor (n : ℕ) :
      (streamRun M s n (initialCfg M mode)).programCursor ≤ n ∧
      (streamRun M s n (initialCfg M mode)).coinCursor ≤ n := by
    induction n with
    | zero => simp [streamRun, initialCfg]
    | succ n ih =>
      rw [streamRun_succ]
      exact ⟨(hstep _).1.trans (Nat.add_le_add_right ih.1 1),
        (hstep _).2.trans (Nat.add_le_add_right ih.2 1)⟩
  have hlocal (c : StreamCfg) (hp : c.programCursor < t+1)
      (hc : c.coinCursor < t+1) : stepFrozen M s c = stepFrozen M s' c := by
    unfold stepFrozen
    split
    · rfl
    · cases (M.table[c.state]?.getD .halt) <;>
        simp [h.1, h.2.1 _ hp, h.2.2 _ hc]
  have heq : ∀ n, n ≤ t →
      streamRun M s n (initialCfg M mode) =
        streamRun M s' n (initialCfg M mode) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [streamRun_succ, streamRun_succ, ← ih (by omega)]
      apply hlocal
      · have := (hcursor n).1
        omega
      · have := (hcursor n).2
        omega
  exact heq t le_rfl

/-- The observed output masses `qMass U t w z` over all outputs `w` of the clock-`t`
machine sum to one. -/
theorem observedLaw_sum (U : MachineInterface) (t : ℕ) (z : Word) :
    ∑ w ∈ Finset.univ.image (U.qEval t z), qMass U t w z = 1 := by
  classical
  have hmem (r : Bits t) :
      U.qEval t z r ∈ (Finset.univ : Finset (Bits t)).image (U.qEval t z) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  unfold qMass coinProbability
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  calc
    _ = (∑ _ : Bits t, (1 : ℝ)) * (Fintype.card (Bits t) : ℝ)⁻¹ := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_eq_single (U.qEval t z r)]
      · simp
      · intro w _ hne
        simp [Ne.symm hne]
      · intro h
        exact False.elim (h (hmem r))
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The probability of an event depending only on the first `b` of `t` uniform coins is its
probability among `b` coins. -/
theorem uniform_prefix_probability (b t : ℕ) (h : b ≤ t) (event : Bits b → Prop) :
    coinProbability t (fun r => event (takeBits h r)) = coinProbability b event := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have htake (r : Bits b × Bits k) :
      takeBits h ((Fin.appendEquiv b k) r) = r.1 := by
    funext i
    exact Fin.append_left r.1 r.2 i
  unfold coinProbability
  rw [← (Fin.appendEquiv b k).sum_comp, Fintype.sum_prod_type]
  simp only [htake]
  rw [Fintype.card_congr (Fin.appendEquiv b k).symm, Fintype.card_prod,
    Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hc : (Fintype.card (Bits k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- The success probability of a stream machine with `t` pre-drawn coins equals the mass
of the same output when coins are drawn on demand. -/
theorem lazyCoins_law_eq (M : StreamMachine) (t : ℕ) (d z w : Word) :
    programSuccess (streamInterface M) t d z w =
      (onDemandMass M d z t (initialCfg M false) w : ℝ) := by
  classical
  -- Count successful seeds from the current cursor, allowing unused trailing bits.
  have hcount (n T : ℕ) (hbudget : n ≤ T) (c : StreamCfg) :
    (∑ r : Bits T, if
      (streamRun M ⟨fun i => d[i]?, z, fun i => seedStream r (i-c.coinCursor)⟩ n c).stopped ∧
      (streamRun M ⟨fun i => d[i]?, z, fun i => seedStream r (i-c.coinCursor)⟩ n c).output = w
      then (1 : ℝ) else 0) =
      (Fintype.card (Bits T) : ℝ) * (onDemandMass M d z n c w : ℝ) := by
    have hfront (s : StreamInputs) (k : ℕ) (a : StreamCfg) :
        streamRun M s (k+1) a = streamRun M s k (stepFrozen M s a) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change stepFrozen M s (streamRun M s (k+1) a) =
          stepFrozen M s (streamRun M s k (stepFrozen M s a))
        rw [ih]
    have hcursor (s : StreamInputs) (a : StreamCfg) :
        a.coinCursor ≤ (stepFrozen M s a).coinCursor := by
      unfold stepFrozen
      split
      · exact le_rfl
      · cases M.table[a.state]?.getD .halt <;> simp
    have hcongr (k : ℕ) (a : StreamCfg) (f g : ℕ → Bool)
        (h : ∀ i, a.coinCursor ≤ i → f i = g i) :
        streamRun M ⟨fun i => d[i]?, z, f⟩ k a =
          streamRun M ⟨fun i => d[i]?, z, g⟩ k a := by
      induction k generalizing a with
      | zero => rfl
      | succ k ih =>
        have heq : stepFrozen M ⟨fun i => d[i]?, z, f⟩ a =
            stepFrozen M ⟨fun i => d[i]?, z, g⟩ a := by
          unfold stepFrozen
          split
          · rfl
          · cases M.table[a.state]?.getD .halt <;> simp [h _ le_rfl]
        rw [hfront, hfront, heq]
        apply ih
        intro i hi
        exact h i ((hcursor ⟨fun i => d[i]?, z, g⟩ a).trans hi)
    have hstopped (s : StreamInputs) (k : ℕ) (a : StreamCfg)
        (h : a.stopped = true) : streamRun M s k a = a := by
      induction k with
      | zero => rfl
      | succ k ih => simp [streamRun, ih, stepFrozen, h]
    induction n generalizing T c with
    | zero =>
      by_cases h : c.stopped ∧ c.output = w <;> simp [streamRun, onDemandMass, h]
    | succ n ih =>
      by_cases hs : c.stopped = true
      · by_cases h : c.output = w <;> simp [hstopped _ _ c hs, onDemandMass, hs, h]
      · by_cases hcoin : ∃ q₀ q₁, M.table[c.state]?.getD .halt = .coin q₀ q₁
        · obtain ⟨q₀, q₁, hinst⟩ := hcoin
          cases T with
          | zero => omega
          | succ T =>
            have hn : n ≤ T := by omega
            have hshift (b : Bool) (r : Bits T) (i : ℕ) (hi : c.coinCursor+1 ≤ i) :
                seedStream (Fin.cons b r) (i-c.coinCursor) =
                  seedStream r (i-(c.coinCursor+1)) := by
              have heq : i-c.coinCursor = (i-(c.coinCursor+1))+1 := by omega
              rw [heq]
              simp only [seedStream]
              split_ifs with h₁ h₂ h₂
              · change Fin.cons (α := fun _ : Fin (T+1) => Bool) b r
                  (Fin.succ ⟨i-(c.coinCursor+1), h₂⟩) = _
                exact @Fin.cons_succ T (fun _ => Bool) b r ⟨i-(c.coinCursor+1), h₂⟩
              · omega
              · omega
              · rfl
            have hrun (b : Bool) (r : Bits T) :
                streamRun M
                  ⟨fun i => d[i]?, z, fun i => seedStream (Fin.cons b r) (i-c.coinCursor)⟩
                  (n+1) c =
                streamRun M
                  ⟨fun i => d[i]?, z, fun i => seedStream r (i-(c.coinCursor+1))⟩ n
                  {c with state := if b then q₁ else q₀, coinCursor := c.coinCursor+1} := by
              rw [hfront]
              simp only [stepFrozen, hs, Bool.false_eq_true, ↓reduceIte, hinst,
                Nat.sub_self, seedStream, Nat.zero_lt_succ]
              apply hcongr
              exact hshift b r
            rw [← (Fin.consEquiv (fun _ : Fin (T+1) => Bool)).sum_comp]
            rw [Fintype.sum_prod_type]
            simp only [Fin.consEquiv, Equiv.coe_fn_mk, hrun, Fintype.sum_bool,
              Bool.false_eq_true, ↓reduceIte]
            rw [ih T hn {c with state := q₁, coinCursor := c.coinCursor+1},
              ih T hn {c with state := q₀, coinCursor := c.coinCursor+1}]
            simp only [onDemandMass, hs, Bool.false_eq_true, ↓reduceIte, hinst, Rat.cast_div,
              Rat.cast_add, Rat.cast_ofNat, Bits, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
            ring
        · let a := stepFrozen M ⟨fun i => d[i]?, z, fun _ => false⟩ c
          have ha : a.coinCursor = c.coinCursor := by
            dsimp [a]
            unfold stepFrozen
            split
            · rfl
            · cases hinst : M.table[c.state]?.getD .halt <;> try rfl
              exact False.elim (hcoin ⟨_, _, hinst⟩)
          have hstep (r : Bits T) :
              stepFrozen M ⟨fun i => d[i]?, z, fun i => seedStream r (i-c.coinCursor)⟩ c = a := by
            dsimp [a]
            unfold stepFrozen
            split
            · rfl
            · cases hinst : M.table[c.state]?.getD .halt <;> try rfl
              exact False.elim (hcoin ⟨_, _, hinst⟩)
          have hmass : onDemandMass M d z (n+1) c w = onDemandMass M d z n a w := by
            simp only [onDemandMass, hs]
            cases hinst : M.table[c.state]?.getD .halt <;> try rfl
            exact False.elim (hcoin ⟨_, _, hinst⟩)
          simp_rw [hfront, hstep, ← ha]
          rw [hmass]
          exact ih T (by omega) a
  have h := hcount t t le_rfl (initialCfg M false)
  simp only [show (initialCfg M false).coinCursor = 0 from rfl, Nat.sub_zero] at h
  unfold programSuccess coinProbability
  have hevent (r : Bits t) :
      (streamInterface M).rEval t d z r = some w ↔
      (streamRun M ⟨fun i => d[i]?, z, seedStream r⟩ t (initialCfg M false)).stopped ∧
      (streamRun M ⟨fun i => d[i]?, z, seedStream r⟩ t (initialCfg M false)).output = w := by
    simp only [streamInterface]
    split <;> simp_all
  simp_rw [hevent]
  rw [h]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The success probability of a stream machine is monotone in the time bound. -/
theorem halted_success_mono (M : StreamMachine) (t T : ℕ) (d z w : Word) (ht : t ≤ T) :
    programSuccess (streamInterface M) t d z w ≤ programSuccess (streamInterface M) T d z w := by
  classical
  have hnonneg (n : ℕ) (c : StreamCfg) : 0 ≤ onDemandMass M d z n c w := by
    induction n generalizing c with
    | zero =>
      simp only [onDemandMass]
      split <;> norm_num
    | succ n ih =>
      by_cases hs : c.stopped = true
      · simp only [onDemandMass, hs, ↓reduceIte]
        split <;> norm_num
      · cases hinst : M.table[c.state]?.getD .halt <;>
          simp only [onDemandMass, hs, Bool.false_eq_true, ↓reduceIte, hinst] <;>
          try exact ih _
        exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
  have hsucc (n : ℕ) (c : StreamCfg) :
      onDemandMass M d z n c w ≤ onDemandMass M d z (n+1) c w := by
    induction n generalizing c with
    | zero =>
      by_cases hs : c.stopped = true
      · simp [onDemandMass, hs]
      · simpa only [onDemandMass, hs, Bool.false_eq_true, false_and, ↓reduceIte]
          using hnonneg 1 c
    | succ n ih =>
      by_cases hs : c.stopped = true
      · simp [onDemandMass, hs]
      · cases hinst : M.table[c.state]?.getD .halt <;>
          simp only [onDemandMass, hs, Bool.false_eq_true, ↓reduceIte, hinst] <;>
          try exact ih _
        exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
  rw [lazyCoins_law_eq, lazyCoins_law_eq]
  exact_mod_cast (monotone_nat_of_le_succ (fun n => hsucc n (initialCfg M false))) ht

/-- Step simulation: the machine `V` simulates one step of `M` under the encoding `F` in at
most `B * cfgSize c ^ 2` steps, and at least one step when `M` has not stopped. -/
def streamSimStepGoal (V M : StreamMachine) (F : FaithfulStreamEncoding V M) (B : ℕ) : Prop :=
    0 < B ∧ ∀ s c, F.valid c → ∃ steps : ℕ,
    (c.stopped = false → 0 < steps) ∧ steps ≤ B * (cfgSize c) ^ 2 ∧
    streamRun V (compiledInputs F.header s) steps (F.encode c) = F.encode (stepFrozen M s c)

/-- Time simulation: the machine `V` simulates `t` steps of `M` under the encoding `F` in at
most `B * (t + cfgSize c) ^ u` steps. -/
def streamSimTimeGoal (V M : StreamMachine) (F : FaithfulStreamEncoding V M) (B u : ℕ) : Prop :=
    0 < B ∧ 1 ≤ u ∧ ∀ s t c, F.valid c → ∃ steps : ℕ,
    steps ≤ B * (t + cfgSize c) ^ u ∧
    streamRun V (compiledInputs F.header s) steps (F.encode c) = F.encode (streamRun M s t c)

/-- Among `T` uniform coins, the words with a fixed prefix `p` of length at most `T` have
probability `2 ^ (-|p|)`. -/
theorem cylinder_mass (T : ℕ) (p : Word) (hfit : p.length ≤ T) :
    coinProbability T (HasWordPrefix p) = (2:ℝ)^(-(p.length:ℝ)) := by
  classical
  have htake (r : Bits T) :
      (List.ofFn r).take p.length = List.ofFn (takeBits hfit r) := by
    apply List.ext_getElem
    · simp [hfit]
    · intro i hi hi'
      simp [takeBits]
  have hevent (r : Bits T) :
      HasWordPrefix p r ↔ takeBits hfit r = p.get := by
    unfold HasWordPrefix
    rw [htake]
    constructor
    · intro hr
      apply List.ofFn_injective
      simpa only [List.ofFn_get] using hr
    · intro hr
      rw [hr, List.ofFn_get]
  calc
    coinProbability T (HasWordPrefix p) =
        coinProbability T (fun r => takeBits hfit r = p.get) := by
      congr 1
      funext r
      exact propext (hevent r)
    _ = coinProbability p.length (fun r => r = p.get) :=
      uniform_prefix_probability p.length T hfit (fun r => r = p.get)
    _ = (2:ℝ)^(-(p.length:ℝ)) := by
      unfold coinProbability
      rw [Finset.sum_eq_single p.get]
      · simp [Bits, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast]
      · intro r hr hne
        simp [hne]
      · simp

/-- Compilation: every stream machine `M` has a header such that `U` run on the header
followed by a program `d` reproduces the output of `M` on `d`, within polynomial time of
degree `u` and for every extension of the seed. -/
def streamCompilerGoal (U : MachineInterface) (u : ℕ) : Prop :=
    ∀ M : StreamMachine, ∃ header : Word, ∃ B : ℕ, 0 < B ∧
    ∀ t d z w T (r : Bits t) (R : Bits T),
      B * (t + d.length + z.length + 1) ^ u ≤ T → SeedExtends r R →
      (streamInterface M).rEval t d z r = some w →
      U.rEval T (header++d) z R = some w

/-- Literal execution: every word `w` of length at most `n` has a short program `p` whose
cylinder forces output `w`, and a short program `d` that outputs `w` for every seed, once
the time bound is at least `settings.literalTime n`. -/
def literalExecutionGoal (U : MachineInterface) (settings : HNRejectionSettings) : Prop :=
    ∀ n w, w.length ≤ n → ∃ p d : Word,
    p.length ≤ literalLength settings n ∧ d.length ≤ literalLength settings n ∧
    ∀ T, settings.literalTime n ≤ T → ∀ z,
      (∀ r : Bits T, HasWordPrefix p r → U.qEval T z r = w) ∧
      (∀ r : Bits T, U.rEval T d z r = some w)

/-- If all seeds with prefix `p` give output `w`, then `qMass U t w z` is at least
`2 ^ (-b)` and `2 ^ (-B)` for all `b ≥ |p|` and `B ≥ b`. -/
theorem literal_cylinder_lower (U : MachineInterface) (t : ℕ) (w z p : Word) (b B : ℕ)
    (hfit : p.length ≤ t) (hp : p.length ≤ b) (hb : b ≤ B)
    (hout : ∀ r : Bits t, HasWordPrefix p r → U.qEval t z r = w)
    (h_cylinder_mass : ∀ (T : ℕ) (p : Word) (_hfit : p.length ≤ T),
    coinProbability T (HasWordPrefix p) = (2:ℝ)^(-(p.length:ℝ))) :
    (2:ℝ)^(-(b:ℝ)) ≤ qMass U t w z ∧ (2:ℝ)^(-(B:ℝ)) ≤ qMass U t w z := by
  classical
  have hcyl : coinProbability t (HasWordPrefix p) ≤ qMass U t w z := by
    unfold qMass coinProbability
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro r hr
    by_cases hprefix : HasWordPrefix p r
    · simp [hprefix, hout r hprefix]
    · simp only [hprefix, ite_false]
      split <;> norm_num
  rw [h_cylinder_mass t p hfit] at hcyl
  have hsmall : (2 : ℝ)^(-(b : ℝ)) ≤ (2 : ℝ)^(-(p.length : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (neg_le_neg (Nat.cast_le.mpr hp))
  have hlarge : (2 : ℝ)^(-(B : ℝ)) ≤ (2 : ℝ)^(-(b : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (neg_le_neg (Nat.cast_le.mpr hb))
  exact ⟨hsmall.trans hcyl, hlarge.trans (hsmall.trans hcyl)⟩

/-- Under literal execution, each word of length at most `n` has output mass at least
`2 ^ (-literalLength settings n)` once the time bound reaches `settings.literalTime n`. -/
theorem literal_qMass_lower (U : MachineInterface) (settings : HNRejectionSettings)
    (hlit : literalExecutionGoal U settings)
    (hb : ∀ n, literalLength settings n ≤ settings.literalSlope * n + settings.literalOffset ∧
      literalLength settings n ≤ settings.literalTime n)
    (n t : ℕ) (w z : Word) (ht : settings.literalTime n ≤ t) (hw : w.length ≤ n) :
    (2:ℝ)^(-(literalLength settings n:ℝ)) ≤ qMass U t w z ∧
      (2:ℝ)^(-((settings.literalSlope * n + settings.literalOffset : ℕ) : ℝ)) ≤
        qMass U t w z := by
  obtain ⟨p, d, hp, hd, hout⟩ := hlit n w hw
  exact literal_cylinder_lower U t w z p (literalLength settings n)
    (settings.literalSlope * n + settings.literalOffset) (le_trans hp (le_trans (hb n).2 ht)) hp
    (hb n).1 ((hout t ht z).1) cylinder_mass

/-- For positive output mass, the `q`-budget `b` holds iff `-log₂ (qMass U t w z) ≤ b`. -/
theorem qBudget_iff_log_le (U : MachineInterface) (t : ℕ) (w z : Word) (b : ℝ)
    (hQ : 0 < qMass U t w z) :
    QBudget U t w z b ↔ -log2 (qMass U t w z) ≤ b := by
  unfold QBudget log2
  rw [Real.rpow_le_iff_le_log (by norm_num : (0 : ℝ) < 2) hQ,
    ← neg_div, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  constructor <;> intro h <;> linarith

/-- When some budget is attained, the `rK`-budget `k` holds iff `rkCost U t w z ≤ k`. -/
theorem rkBudget_iff_min_le (U : MachineInterface) (t : ℕ) (w z : Word) (k : ℕ)
    (hne : ∃ b, RKBudget U t w z b) :
    RKBudget U t w z k ↔ rkCost U t w z ≤ k := by
  classical
  unfold rkCost
  rw [dite_eq_left hne]
  constructor
  · intro h
    exact Nat.find_le h
  · intro h
    obtain ⟨d, hlen, hd⟩ := Nat.find_spec hne
    exact ⟨d, hlen.trans h, hd⟩

/-- An `rK`-budget of a stream machine at time `t` persists at every later time `T ≥ t`. -/
theorem rkBudget_time_mono (M : StreamMachine) (t T k : ℕ) (w z : Word) (ht : t ≤ T)
    (h : RKBudget (streamInterface M) t w z k) :
    RKBudget (streamInterface M) T w z k := by
  obtain ⟨d, hlen, hd⟩ := h
  exact ⟨d, hlen, le_trans hd (halted_success_mono M t T d z w ht)⟩

/-- Cobham's characterisation: the function class `CobhamFP` equals `FP`. -/
theorem cobham_fp :
    Complexity.CobhamFP = Complexity.FP := by
  exact Complexity.CobhamFP_eq_FP

/-- Parsing the Elias-γ-style code `gamma j` followed by any `rest` returns `j` and `rest`. -/
theorem gamma_roundtrip (j : ℕ) (rest : Word) :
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

/-- The length of `gamma j` is `E j`. -/
theorem gamma_length (j : ℕ) :
    (gamma j).length = E j := by
  simp [gamma, fixedBits, E]
  omega

/-- `binaryAdd` computes the sum of the numbers represented by its arguments. -/
theorem binary_add_correct (x y : Word) :
    wordValue (binaryAdd x y) = wordValue x+wordValue y := by
  have hvalue (k v : ℕ) :
      wordValue (fixedBits k v).reverse = v % 2^k := by
    induction k generalizing v with
    | zero => simp [fixedBits, wordValue, Nat.mod_one]
    | succ k ih =>
      have hp : (List.range k).map (fun i => v.testBit (k+1-1-i)) =
          fixedBits k (v/2) := by
        unfold fixedBits
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        rw [show k+1-1-i = (k-1-i)+1 by omega, Nat.testBit_add_one]
      have hb : fixedBits (k+1) v = fixedBits k (v/2) ++ [v.testBit 0] := by
        simp only [fixedBits, List.range_succ, List.map_append, List.map_singleton]
        rw [hp]
        simp only [Nat.add_sub_cancel, Nat.sub_self]
        rfl
      have hbit : (if v.testBit 0 then 1 else 0 : ℕ) = v%2 := by
        rw [Nat.testBit_zero]
        have := Nat.mod_lt v (by decide : 0 < 2)
        split <;> simp_all
      rw [hb, List.reverse_append]
      simp only [List.reverse_singleton, List.singleton_append, wordValue,
        List.foldr_cons]
      change (if v.testBit 0 then 1 else 0) +
        2 * wordValue (fixedBits k (v/2)).reverse = _
      rw [ih, hbit, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mod_mul]
  have hbound (w : Word) : wordValue w < 2^w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons b w ih =>
      change (if b then 1 else 0) + 2 * wordValue w < 2^(w.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hsum : wordValue x + wordValue y < 2^(x.length+y.length+1) := by
    have hx := hbound x
    have hy := hbound y
    have hxpow : 2^x.length ≤ 2^(x.length+y.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hypow : 2^y.length ≤ 2^(x.length+y.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ]
    omega
  unfold binaryAdd
  rw [hvalue, Nat.mod_eq_of_lt hsum]

/-- The fixed-width low-endian representation computes reduction modulo its width. -/
theorem close_helper_add_bits_value (k v : ℕ) :
    wordValue (fixedBits k v).reverse = v % 2^k := by
  induction k generalizing v with
  | zero => simp [fixedBits, wordValue, Nat.mod_one]
  | succ k ih =>
    have hp : (List.range k).map (fun i => v.testBit (k+1-1-i)) =
        fixedBits k (v/2) := by
      unfold fixedBits
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [show k+1-1-i = (k-1-i)+1 by omega, Nat.testBit_add_one]
    have hb : fixedBits (k+1) v = fixedBits k (v/2) ++ [v.testBit 0] := by
      simp only [fixedBits, List.range_succ, List.map_append, List.map_singleton]
      rw [hp]
      simp only [Nat.add_sub_cancel, Nat.sub_self]
      rfl
    have hbit : (if v.testBit 0 then 1 else 0 : ℕ) = v%2 := by
      rw [Nat.testBit_zero]
      have := Nat.mod_lt v (by decide : 0 < 2)
      split <;> simp_all
    rw [hb, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, wordValue,
      List.foldr_cons]
    change (if v.testBit 0 then 1 else 0) +
      2 * wordValue (fixedBits k (v/2)).reverse = _
    rw [ih, hbit, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mod_mul]

/-- Addition uses one carry bit and one output bit per position of a linear ruler. -/
theorem close_helper_add_Cobham :
    Complexity.Cobham (fun v : Fin 2 → Word => binaryAdd (v 0) (v 1)) := by
  let maj : Bool → Bool → Bool → Bool := fun c b d =>
    (c && b) || ((c && d) || (b && d))
  let sum : Bool → Bool → Bool → Bool := fun c b d => xor (xor c b) d
  let xorFlag : Word → Word → Word := fun x y =>
    Complexity.caseBit₀ x (Complexity.notBit y) y
  let majFlag : Word → Word → Word → Word := fun c b d =>
    Complexity.orBit (Complexity.andBit c b)
      (Complexity.orBit (Complexity.andBit c d) (Complexity.andBit b d))
  let step : (Fin 4 → Word) → Word := fun v =>
    let c := Complexity.bitAt [] (v 1)
    let b := Complexity.bitAt (v 0) (v 2)
    let d := Complexity.bitAt (v 0) (v 3)
    majFlag c b d ++ (v 1).tail ++ xorFlag (xorFlag c b) d
  let scan : Word → Word → Word → Word := fun r x y =>
    Complexity.recNotation (fun _ : Fin 2 → Word => [false]) step step r ![x,y]
  have hbit (r x : Word) :
      Complexity.bitAt r x = [(x.drop r.length).headD false] := by
    unfold Complexity.bitAt
    cases x.drop r.length with
    | nil => rfl
    | cons b t => cases b <;> rfl
  have hstep (r acc x y : Word) (c : Bool) :
      step (Fin.cons r (Fin.cons (c :: acc) ![x,y])) =
        maj c ((x.drop r.length).headD false) ((y.drop r.length).headD false) ::
          (acc ++ [sum c ((x.drop r.length).headD false) ((y.drop r.length).headD false)]) := by
    change majFlag (Complexity.bitAt [] (c :: acc))
      (Complexity.bitAt r x) (Complexity.bitAt r y) ++ acc ++
        xorFlag (xorFlag (Complexity.bitAt [] (c :: acc))
          (Complexity.bitAt r x)) (Complexity.bitAt r y) = _
    simp only [hbit, List.length_nil,
      List.drop_zero, List.headD_cons]
    generalize (x.drop r.length).headD false = b
    generalize (y.drop r.length).headD false = d
    cases c <;> cases b <;> cases d <;> rfl
  have htake (w : Word) (k : ℕ) :
      wordValue (w.take (k+1)) = wordValue (w.take k) +
        (if (w.drop k).headD false then 1 else 0) * 2^k := by
    induction k generalizing w with
    | zero => cases w <;> simp [wordValue]
    | succ k ih =>
      cases w with
      | nil => simp [wordValue]
      | cons b w =>
        simp only [List.take_succ_cons, List.drop_succ_cons, wordValue,
          List.foldr_cons, pow_succ] at *
        rw [ih]
        ring
  have happ (w : Word) (b : Bool) :
      wordValue (w ++ [b]) = wordValue w + (if b then 1 else 0) * 2^w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons c w ih =>
      simp only [List.cons_append, wordValue, List.foldr_cons,
        List.length_cons, pow_succ] at *
      rw [ih]
      ring
  have hscan (r x y : Word) : ∃ c acc,
      scan r x y = c :: acc ∧ acc.length = r.length ∧
      wordValue acc + (if c then 1 else 0) * 2^r.length =
        wordValue (x.take r.length) + wordValue (y.take r.length) := by
    induction r with
    | nil => exact ⟨false, [], rfl, rfl, by simp [wordValue]⟩
    | cons a r ih =>
      obtain ⟨c, acc, heq, hlen, hval⟩ := ih
      have heq' : scan (a :: r) x y =
          step (Fin.cons r (Fin.cons (scan r x y) ![x,y])) := by
        cases a <;> rfl
      rw [heq, hstep] at heq'
      refine ⟨maj c ((x.drop r.length).headD false) ((y.drop r.length).headD false),
        acc ++ [sum c ((x.drop r.length).headD false) ((y.drop r.length).headD false)],
        heq', by simp [hlen], ?_⟩
      rw [happ, hlen, List.length_cons, htake, htake, pow_succ]
      have hadd (c b d : Bool) :
          (if sum c b d then 1 else 0 : ℕ) + 2 * (if maj c b d then 1 else 0) =
            (if c then 1 else 0) + (if b then 1 else 0) + (if d then 1 else 0) := by
        cases c <;> cases b <;> cases d <;> rfl
      have := congrArg (fun n : ℕ => n * 2^r.length)
        (hadd c ((x.drop r.length).headD false) ((y.drop r.length).headD false))
      nlinarith
  have hxor {n : ℕ} {x y : (Fin n → Word) → Word}
      (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => xorFlag (x v) (y v)) :=
    Complexity.Cobham.iteFn hx (Complexity.Cobham.notFn hy) hy
  have hc : Complexity.Cobham (fun v : Fin 4 → Word => Complexity.bitAt [] (v 1)) :=
    Complexity.Cobham.headFlagFn (.proj 1)
  have hb : Complexity.Cobham (fun v : Fin 4 → Word => Complexity.bitAt (v 0) (v 2)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.bitAtFn (.proj 0) (.proj 2)).of_eq
      (fun _ => rfl)
  have hd : Complexity.Cobham (fun v : Fin 4 → Word => Complexity.bitAt (v 0) (v 3)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.bitAtFn (.proj 0) (.proj 3)).of_eq
      (fun _ => rfl)
  have hs : Complexity.Cobham step :=
    Complexity.Cobham.appendFn
      (Complexity.Cobham.appendFn
        (Complexity.Cobham.orFn (Complexity.Cobham.andFn hc hb)
          (Complexity.Cobham.orFn (Complexity.Cobham.andFn hc hd)
            (Complexity.Cobham.andFn hb hd)))
        (Complexity.Cobham.tailFn (.proj 1))) (hxor (hxor hc hb) hd)
  have hj : Complexity.Cobham (fun v : Fin 3 → Word => false :: v 0) :=
    (Complexity.Cobham.comp (.bit false) (fun _ : Fin 1 => .proj 0)).of_eq
      (fun _ => rfl)
  have hr : Complexity.Cobham (fun v : Fin 3 → Word =>
      Complexity.recNotation (fun _ : Fin 2 → Word => [false]) step step
        (v 0) (Fin.tail v)) := by
    refine Complexity.Cobham.boundedRec (Complexity.Cobham.const _) hs hs hj ?_
    intro r v
    have hv : ![v 0, v 1] = v := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨c, acc, heq, hlen, _⟩ := hscan r (v 0) (v 1)
    dsimp [scan] at heq
    rw [hv] at heq
    simp [heq, hlen]
  have hw : Complexity.Cobham (fun v : Fin 2 → Word => false :: (v 0 ++ v 1)) :=
    (Complexity.Cobham.comp (.bit false)
      (fun _ : Fin 1 => Complexity.Cobham.appendFn (.proj 0) (.proj 1))).of_eq
      (fun _ => rfl)
  have halg : Complexity.Cobham (fun v : Fin 2 → Word =>
      (scan (false :: (v 0 ++ v 1)) (v 0) (v 1)).tail) := by
    refine (Complexity.Cobham.tailFn
      (Complexity.Cobham.comp₃ hr hw (.proj 0) (.proj 1))).of_eq ?_
    intro v
    rfl
  have hbound (w : Word) : wordValue w < 2^w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons b w ih =>
      change (if b then 1 else 0) + 2 * wordValue w < 2^(w.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hinj (x y : Word) (hlen : x.length = y.length)
      (hval : wordValue x = wordValue y) : x = y := by
    induction x generalizing y with
    | nil => simpa using hlen.symm
    | cons b x ih =>
      cases y with
      | nil => simp at hlen
      | cons c y =>
        change (if b then 1 else 0) + 2 * wordValue x =
          (if c then 1 else 0) + 2 * wordValue y at hval
        have hb : b = c := by
          cases b <;> cases c <;>
            simp only [Bool.false_eq_true,
              ite_false, ite_true] at hval <;> first | rfl | omega
        subst c
        have ht : wordValue x = wordValue y := by
          omega
        exact congrArg (List.cons b) (ih y (by simpa using hlen) ht)
  refine halg.of_eq ?_
  intro v
  let x := v 0
  let y := v 1
  let r := false :: (x ++ y)
  obtain ⟨c, acc, heq, hlen, hval⟩ := hscan r x y
  have hx : x.length ≤ r.length := by simp [r]; omega
  have hy : y.length ≤ r.length := by simp [r]; omega
  rw [List.take_of_length_le hx, List.take_of_length_le hy] at hval
  have hsum : wordValue x + wordValue y < 2^r.length := by
    have hxb := hbound x
    have hyb := hbound y
    have hxpow : 2^x.length ≤ 2^(x.length+y.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hypow : 2^y.length ≤ 2^(x.length+y.length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [r, List.length_cons, List.length_append, pow_succ]
    omega
  have hcfalse : c = false := by
    cases c
    · rfl
    · simp only [ite_true, one_mul] at hval
      omega
  rw [hcfalse] at hval
  simp only [Bool.false_eq_true, ite_false, zero_mul, Nat.add_zero] at hval
  change (scan r x y).tail = binaryAdd x y
  rw [heq, List.tail_cons]
  apply hinj
  · simp [binaryAdd, fixedBits, hlen, r, Nat.add_assoc]
  · unfold binaryAdd
    rw [close_helper_add_bits_value, Nat.mod_eq_of_lt]
    · exact hval
    · simpa [r, Nat.add_assoc] using hsum

/-- A gamma-framed field is parsed with a saturating physical-length ruler. -/
theorem close_helper_add_parseWord_FP :
    (fun w : Word => match parseWord w with
      | none => []
      | some (x, rest) => true :: Complexity.pair x rest) ∈ Complexity.FP := by
  have hcons {n : ℕ} (b : Bool) (i : Fin n) :
      Complexity.Cobham (fun v : Fin n → Word => b :: v i) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj i)).of_eq
      (fun _ => rfl)
  have hcomp {f g : Word → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : g ∈ Complexity.CobhamFP) :
      (fun w => g (f w)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp hg (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  -- The unary run is obtained by a length-bounded recursion on notation.
  have hrun : (fun w : Word => w.takeWhile id) ∈ Complexity.CobhamFP := by
    have hrec (x : Word) (v : Fin 0 → Word) :
        Complexity.recNotation (fun _ : Fin 0 → Word => [])
          (fun _ : Fin 2 → Word => [])
          (fun v : Fin 2 → Word => true :: v 1) x v = x.takeWhile id := by
      induction x with
      | nil => rfl
      | cons b x ih => cases b <;> simp [Complexity.recNotation, ih]
    refine (Complexity.Cobham.boundedRec .empty .empty (hcons true 1)
      (.proj 0) ?_).of_eq ?_
    · intro x v
      rw [hrec, Fin.cons_zero]
      exact (List.takeWhile_sublist id).length_le
    · intro v
      rw [hrec]
  -- Decode the header in unary, saturating at the supplied physical ruler.
  -- The recurrence for the decoded number is n ↦ 2*n+1+bit.
  let step : Bool → (Fin 3 → Word) → Word := fun b v =>
    (v 1 ++ v 1 ++ (if b then [true, true] else [true])).take (v 2).length
  let counter : Word → Word → Word := fun x cap =>
    Complexity.recNotation (fun _ : Fin 1 → Word => [])
      (step false) (step true) x.reverse (fun _ => cap)
  have hstep (b : Bool) : Complexity.Cobham (step b) := by
    exact (Complexity.Cobham.takeFn (.proj 2)
      (Complexity.Cobham.appendFn
        (Complexity.Cobham.appendFn (.proj 1) (.proj 1))
        (Complexity.Cobham.const (if b then [true, true] else [true])))).of_eq
          (fun _ => rfl)
  have hbound (x : Word) (v : Fin 1 → Word) :
      (Complexity.recNotation (fun _ : Fin 1 → Word => [])
        (step false) (step true) x v).length ≤ (v 0).length := by
    cases x with
    | nil => simp
    | cons b x =>
      cases b <;>
        simp only [Complexity.recNotation_cons, Bool.cond_false, Bool.cond_true, step,
          List.length_take]
      all_goals
        change min (v 0).length _ ≤ (v 0).length
        exact Nat.min_le_left _ _
  have hcounter : Complexity.Cobham
      (fun v : Fin 2 → Word => counter (v 0) (v 1)) := by
    have hrec := Complexity.Cobham.boundedRec .empty (hstep false) (hstep true)
      (.proj 1) hbound
    have hreverse : Complexity.Cobham
        (fun v : Fin 2 → Word => (v 0).reverse) :=
      (Complexity.Cobham.comp
        (Complexity.FP_subset_CobhamFP Complexity.reverse_mem_FP)
        (fun _ : Fin 1 => .proj 0)).of_eq (fun _ => rfl)
    refine (Complexity.Cobham.comp₂ hrec hreverse (.proj 1)).of_eq ?_
    intro v
    have ht : Fin.tail ![(v 0).reverse, v 1] = (fun _ : Fin 1 => v 1) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    simp only [ht]
    rfl
  have hnumber (x cap : Word) :
      (counter x cap).length = min (2^x.length + bigValue x - 1) cap.length := by
    induction x using List.reverseRecOn with
    | nil => simp [counter, bigValue]
    | append_singleton x b ih =>
      have hp : 0 < 2^x.length := Nat.pow_pos (by decide)
      have hb : bigValue (x ++ [b]) = 2 * bigValue x + if b then 1 else 0 := by
        simp [bigValue, List.foldl_append]
      change (Complexity.recNotation _ _ _ (x ++ [b]).reverse
        (fun _ : Fin 1 => cap)).length = _
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        Complexity.recNotation_cons]
      cases b <;>
        simp only [Bool.cond_false, Bool.cond_true, step, Fin.cons_one,
          Fin.cons_zero, List.length_take, List.length_append,
          List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, ite_true]
      · change min cap.length
          ((counter x cap).length + (counter x cap).length + 1) = _
        rw [ih, hb]
        simp only [pow_succ, Bool.false_eq_true, ite_false]
        omega
      · change min cap.length
          ((counter x cap).length + (counter x cap).length + 2) = _
        rw [ih, hb]
        simp only [pow_succ, ite_true]
        omega
  let run : Word → Word := fun w => w.takeWhile id
  let after : Word → Word := fun w => w.drop ((run w).length + 1)
  let payload : Word → Word := fun w => (after w).take (run w).length
  let rest : Word → Word := fun w => (after w).drop (run w).length
  let ruler : Word → Word := fun w => counter (payload w) (true :: rest w)
  have hafter : after ∈ Complexity.CobhamFP := by
    exact (Complexity.Cobham.dropFn (hcomp hrun (Complexity.Cobham.bit true))
      (.proj 0)).of_eq (fun _ => rfl)
  have hpayload : payload ∈ Complexity.CobhamFP :=
    Complexity.Cobham.takeFn hrun hafter
  have hrest : rest ∈ Complexity.CobhamFP :=
    Complexity.Cobham.dropFn hrun hafter
  have hruler : ruler ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp₂ hcounter hpayload
      (hcomp hrest (Complexity.Cobham.bit true))).of_eq (fun _ => rfl)
  let valid : Word → Word := fun w => Complexity.andBit
    (Complexity.notBit (Complexity.notBit
      (Complexity.nonemptyFlag (w.drop (run w).length))))
    (Complexity.andBit (Complexity.Cobham.lenLeFlag (after w) (run w))
      (Complexity.Cobham.lenLeFlag (rest w) (ruler w)))
  let result : Word → Word := fun w => Complexity.caseBit₀ (valid w)
    (true :: Complexity.pair ((rest w).take (ruler w).length)
      ((rest w).drop (ruler w).length)) []
  have hvalid : valid ∈ Complexity.CobhamFP :=
    Complexity.Cobham.andFn
      (Complexity.Cobham.notFn (Complexity.Cobham.notFn
        (Complexity.Cobham.nonemptyFn (Complexity.Cobham.dropFn hrun (.proj 0)))))
      (Complexity.Cobham.andFn (Complexity.Cobham.lenLeFlag_mem hafter hrun)
        (Complexity.Cobham.lenLeFlag_mem hrest hruler))
  have hresult : result ∈ Complexity.FP := by
    apply Complexity.CobhamFP_subset_FP
    have hp : (fun w : Word =>
        Complexity.pair ((rest w).take (ruler w).length)
          ((rest w).drop (ruler w).length)) ∈ Complexity.CobhamFP :=
      (Complexity.Cobham.comp₂ Complexity.Cobham.pairing
        (Complexity.Cobham.takeFn hruler hrest)
        (Complexity.Cobham.dropFn hruler hrest)).of_eq (fun _ => rfl)
    exact Complexity.Cobham.iteFn hvalid
      (hcomp hp (Complexity.Cobham.bit true)) .empty
  convert hresult using 1
  funext w
  have hflags (s x y : Word) (hs : s = [true] ∨ s = [false]) :
      Complexity.caseBit₀ s x y = if s = [true] then x else y := by
    rcases hs with rfl | rfl <;> simp [Complexity.caseBit₀]
  have hne (x : Word) :
      Complexity.notBit (Complexity.notBit (Complexity.nonemptyFlag x)) = [true] ↔
        0 < x.length := by
    cases x <;> simp [Complexity.nonemptyFlag, Complexity.notBit, Complexity.caseBit₀]
  have hneflag (x : Word) :
      Complexity.notBit (Complexity.notBit (Complexity.nonemptyFlag x)) = [true] ∨
        Complexity.notBit (Complexity.notBit (Complexity.nonemptyFlag x)) = [false] := by
    cases x <;> simp [Complexity.nonemptyFlag, Complexity.notBit, Complexity.caseBit₀]
  have hv : valid w = [true] ∨ valid w = [false] := by
    dsimp [valid]
    rcases hneflag (w.drop (run w).length) with h | h <;>
      rcases Complexity.Cobham.lenLeFlag_flag (after w) (run w) with h' | h' <;>
      rcases Complexity.Cobham.lenLeFlag_flag (rest w) (ruler w) with h'' | h'' <;>
      simp [h, h', h'', Complexity.andBit, Complexity.caseBit₀]
  have hvtrue : valid w = [true] ↔
      (run w).length < w.length ∧ (run w).length ≤ (after w).length ∧
        (ruler w).length ≤ (rest w).length := by
    dsimp [valid]
    rw [Complexity.Cobham.andBit_eq_true_iff
      (hneflag _) (by
        rcases Complexity.Cobham.lenLeFlag_flag (after w) (run w) with h | h <;>
          rcases Complexity.Cobham.lenLeFlag_flag (rest w) (ruler w) with h' | h' <;>
          simp [h, h', Complexity.andBit, Complexity.caseBit₀]),
      Complexity.Cobham.andBit_eq_true_iff
        (Complexity.Cobham.lenLeFlag_flag _ _) (Complexity.Cobham.lenLeFlag_flag _ _),
      hne, Complexity.Cobham.lenLeFlag_eq_true_iff,
      Complexity.Cobham.lenLeFlag_eq_true_iff, List.length_drop]
    omega
  dsimp [result]
  rw [hflags _ _ _ hv]
  simp only [hvtrue]
  by_cases hheader : (run w).length < w.length ∧
      (run w).length ≤ (after w).length
  · have hparse : parseGamma w =
        some (2^(run w).length + bigValue (payload w) - 1, rest w) := by
      unfold parseGamma
      change (if (run w).length < w.length ∧ (run w).length ≤ (after w).length
        then some (2^(run w).length + bigValue (payload w) - 1, rest w)
        else none) = _
      rw [ite_eq_left hheader]
    have hlen : (payload w).length = (run w).length := by
      simp only [payload, List.length_take, Nat.min_eq_left hheader.2]
    have hr : (ruler w).length =
        min (2^(run w).length + bigValue (payload w) - 1) ((rest w).length + 1) := by
      simp only [ruler, hnumber, hlen, List.length_cons]
    have hcheck : (ruler w).length ≤ (rest w).length ↔
        2^(run w).length + bigValue (payload w) - 1 ≤ (rest w).length := by
      rw [hr]
      omega
    simp only [hcheck]
    by_cases hn : 2^(run w).length + bigValue (payload w) - 1 ≤ (rest w).length
    · have hexact : (ruler w).length =
          2^(run w).length + bigValue (payload w) - 1 := by
        rw [hr, Nat.min_eq_left (by omega)]
      simp [parseWord, hparse, hheader.1, hheader.2, hn, hexact]
    · simp [parseWord, hparse, hheader.1, hheader.2, hn]
  · have hvfalse : ¬ ((run w).length < w.length ∧
        (run w).length ≤ (after w).length ∧
        (ruler w).length ≤ (rest w).length) := by tauto
    rw [ite_eq_right hvfalse]
    have hparse : parseGamma w = none := by
      unfold parseGamma
      rw [ite_eq_right hheader]
    simp [parseWord, hparse]

/-- Framed binary addition is polynomial-time computable. -/
theorem binary_add_FP :
    binaryAddFramed ∈ Complexity.FP := by
  have hparse := close_helper_add_parseWord_FP
  let parsed : Word → Word := fun w => match parseWord w with
    | none => []
    | some (x, rest) => true :: Complexity.pair x rest
  have hp : parsed ∈ Complexity.CobhamFP := Complexity.FP_subset_CobhamFP hparse
  have ht : (fun w => (parsed w).tail) ∈ Complexity.CobhamFP :=
    Complexity.Cobham.tailFn hp
  have hx : (fun w => Complexity.pairFst (parsed w).tail) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP)
      (fun _ : Fin 1 => ht)).of_eq (fun _ => rfl)
  have hy : (fun w => Complexity.pairSnd (parsed w).tail) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP)
      (fun _ : Fin 1 => ht)).of_eq (fun _ => rfl)
  have hadd : (fun w => binaryAdd (Complexity.pairFst (parsed w).tail)
      (Complexity.pairSnd (parsed w).tail)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp₂ close_helper_add_Cobham hx hy).of_eq (fun _ => rfl)
  apply Complexity.CobhamFP_subset_FP
  refine (Complexity.Cobham.iteFn hp hadd .empty).of_eq ?_
  intro v
  cases h : parseWord (v 0) with
  | none => simp [parsed, binaryAddFramed, h, Complexity.caseBit₀]
  | some p =>
    rcases p with ⟨x, y⟩
    simp [parsed, binaryAddFramed, h, Complexity.caseBit₀]

/-- School multiplication by bounded shifted additions on paired operands. -/
theorem close_helper_mul_pair_FP :
    (fun z : Word => binaryMul (Complexity.pairFst z) (Complexity.pairSnd z)) ∈
      Complexity.FP := by
  have hbound (w : Word) : wordValue w < 2^w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons b w ih =>
      change (if b then 1 else 0) + 2 * wordValue w < 2^(w.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hprod (x y : Word) :
      wordValue x * wordValue y < 2^(x.length+y.length+1) := by
    have hx := hbound x
    have hy := hbound y
    have hp : 0 < 2^x.length := Nat.pow_pos (by decide)
    have hq : 0 < 2^y.length := Nat.pow_pos (by decide)
    rw [pow_succ, pow_add]
    nlinarith
  have hsplit (w : Word) (k : ℕ) :
      wordValue w = wordValue (w.take k) + 2^k * wordValue (w.drop k) := by
    induction k generalizing w with
    | zero => simp [wordValue]
    | succ k ih =>
      cases w with
      | nil => simp [wordValue]
      | cons b w =>
        simp only [List.take_succ_cons, List.drop_succ_cons, wordValue,
          List.foldr_cons, pow_succ]
        change (if b then 1 else 0) + 2 * wordValue w =
          (if b then 1 else 0) + 2 * wordValue (w.take k) +
            (2^k * 2) * wordValue (w.drop k)
        rw [ih]
        ring
  have htake (w : Word) (k : ℕ) :
      wordValue (w.take k) = wordValue w % 2^k := by
    have hlt : wordValue (w.take k) < 2^k :=
      (hbound _).trans_le (Nat.pow_le_pow_right (by decide)
        (by simp only [List.length_take]; exact Nat.min_le_left _ _))
    rw [hsplit w k, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hinj (x y : Word) (hlen : x.length = y.length)
      (hval : wordValue x = wordValue y) : x = y := by
    induction x generalizing y with
    | nil => simpa using hlen.symm
    | cons b x ih =>
      cases y with
      | nil => simp at hlen
      | cons c y =>
        change (if b then 1 else 0) + 2 * wordValue x =
          (if c then 1 else 0) + 2 * wordValue y at hval
        have hb : b = c := by
          cases b <;> cases c <;>
            simp only [Bool.false_eq_true, ite_false, ite_true] at hval <;>
              first | rfl | omega
        subst c
        exact congrArg (List.cons b) (ih y (by simpa using hlen) (by omega))
  -- The innermost row is zero; each bit adds x to the doubled partial product.
  let g : (Fin 1 → Word) → Word := fun v => List.replicate ((v 0).length+1) false
  let step : Bool → (Fin 3 → Word) → Word := fun b v =>
    (binaryAdd (if b then v 2 else []) (false :: v 1)).take
      ((v 2).length + (v 0).length + 2)
  let run : Word → Word → Word := fun x y =>
    Complexity.recNotation g (step false) (step true) y (fun _ => x)
  have hlen (x y : Word) : (run x y).length = x.length+y.length+1 := by
    induction y with
    | nil => simp [run, g]
    | cons b y ih =>
      change (Complexity.recNotation g (step false) (step true)
        (b :: y) (fun _ => x)).length = _
      rw [Complexity.recNotation_cons]
      cases b <;>
        simp only [Bool.cond_false, Bool.cond_true, step, Fin.cons_zero,
          Fin.cons_one, Bool.false_eq_true, ite_false, ite_true]
      all_goals
        change ((binaryAdd _ (false :: run x y)).take (x.length+y.length+2)).length = _
        simp only [List.length_take, binaryAdd, List.length_reverse, fixedBits,
          List.length_map, List.length_range, List.length_cons, List.length_nil, ih]
        omega
  have hzero (n : ℕ) : wordValue (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change 0 + 2 * wordValue (List.replicate n false) = 0
      rw [ih]
  have hval (x y : Word) : wordValue (run x y) = wordValue x * wordValue y := by
    induction y with
    | nil =>
      change wordValue (List.replicate (x.length+1) false) = wordValue x * 0
      rw [hzero, Nat.mul_zero]
    | cons b y ih =>
      have heq : run x (b :: y) =
          (binaryAdd (if b then x else []) (false :: run x y)).take
            (x.length+y.length+2) := by
        cases b <;> rfl
      rw [heq, htake, binary_add_correct]
      have hsum : wordValue (if b then x else []) + wordValue (false :: run x y) =
          wordValue x * wordValue (b :: y) := by
        change wordValue (if b then x else []) + (0 + 2 * wordValue (run x y)) =
          wordValue x * ((if b then 1 else 0) + 2 * wordValue y)
        rw [ih]
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
        · change 0 + (0 + 2 * (wordValue x * wordValue y)) =
            wordValue x * (0 + 2 * wordValue y)
          ring
        · ring
      rw [hsum, Nat.mod_eq_of_lt]
      simpa only [List.length_cons, Nat.add_assoc] using hprod x (b :: y)
  have hrun (x y : Word) : run x y = binaryMul x y := by
    apply hinj
    · simp [hlen, binaryMul, fixedBits]
    · rw [hval]
      unfold binaryMul
      rw [close_helper_add_bits_value, Nat.mod_eq_of_lt (hprod x y)]
  have hcons {n : ℕ} (b : Bool) {f : (Fin n → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hg : Complexity.Cobham g :=
    (Complexity.Cobham.zeroBlockFn (hcons false (.proj 0))).of_eq
      (fun _ => by simp [g])
  have hs (b : Bool) : Complexity.Cobham (step b) := by
    have hx : Complexity.Cobham (fun v : Fin 3 → Word => if b then v 2 else []) := by
      cases b
      · exact .empty
      · exact .proj 2
    exact (Complexity.Cobham.takeFn
      (hcons false (hcons false (Complexity.Cobham.appendFn (.proj 2) (.proj 0))))
      ((Complexity.Cobham.comp₂ close_helper_add_Cobham hx
        (hcons false (.proj 1))).of_eq (fun _ => rfl))).of_eq
          (fun _ => by simp [step])
  obtain ⟨G, hGFP, hG⟩ := Complexity.Cobham.exists_mem_FP_encodeVec hg
  obtain ⟨A, hAFP, hA⟩ := Complexity.Cobham.exists_mem_FP_encodeVec (hs false)
  obtain ⟨B, hBFP, hB⟩ := Complexity.Cobham.exists_mem_FP_encodeVec (hs true)
  let W : Word → Word := fun z => Complexity.Cobham.encodeVec
    (fun _ : Fin 1 => Complexity.pairFst z)
  let R : Word → Word := fun z => false :: (Complexity.pairFst z ++ Complexity.pairSnd z)
  let E : Word → Word := fun z => G (W z)
  let P : Word → Word := fun z => Complexity.pair (R z)
    (Complexity.pair (W z) (Complexity.pairSnd z))
  let init : Word → Word := fun z => Complexity.pair (P z)
    (Complexity.pair [] ((E z).take (R z).length))
  let width : Word → Word := fun z => Complexity.pair (P z)
    (Complexity.pair (Complexity.pairSnd z) (R z))
  have hf : Complexity.pairFst ∈ Complexity.FP := Complexity.Cobham.fstBlock_mem_FP
  have ht : Complexity.pairSnd ∈ Complexity.FP := Complexity.Cobham.sndBlock_mem_FP
  have hW : W ∈ Complexity.FP := by
    simpa [W, Complexity.Cobham.encodeVec_one] using
      Complexity.Cobham.pairFn_mem_FP Complexity.Cobham.const_nil_mem_FP hf
  have hR : R ∈ Complexity.FP :=
    Complexity.mem_FP_comp (Complexity.Cobham.appendFn_mem_FP hf ht)
      (Complexity.Cobham.cons_mem_FP false)
  have hE : E ∈ Complexity.FP := Complexity.mem_FP_comp hW hGFP
  have hP : P ∈ Complexity.FP := Complexity.Cobham.pairFn_mem_FP hR
    (Complexity.Cobham.pairFn_mem_FP hW ht)
  have hi : init ∈ Complexity.FP := Complexity.Cobham.pairFn_mem_FP hP
    (Complexity.Cobham.pairFn_mem_FP Complexity.Cobham.const_nil_mem_FP
      (Complexity.Cobham.takeLenFn_mem_FP hR hE))
  have hw : width ∈ Complexity.FP := Complexity.Cobham.pairFn_mem_FP hP
    (Complexity.Cobham.pairFn_mem_FP ht hR)
  have hfold (z t : Word) : Complexity.Cobham.recFold A B (E z) (W z) t =
      run (Complexity.pairFst z) t :=
    Complexity.Cobham.recFold_eq_recNotation hG hA hB _ _
  -- The packed loop has a fixed header, at most |y| processed bits, and a row
  -- of at most |x|+|y|+1 bits. This is the explicit state-width bound.
  have hb : ∀ z, ∀ j ≤ (Complexity.pairSnd z).length,
      ((Complexity.Cobham.loopStep A B)^[j] (init z)).length ≤ (width z).length := by
    intro z j hj
    change ((Complexity.Cobham.loopStep A B)^[j]
      (Complexity.pair (Complexity.pair (R z)
        (Complexity.pair (W z) (Complexity.pairSnd z)))
        (Complexity.pair [] ((E z).take (R z).length)))).length ≤ _
    rw [Complexity.Cobham.loopStep_iterate _ _ _ _ j hj]
    have hrow := Complexity.Cobham.recFoldClamp_length_le A B (R z).length
      (E z) (W z) ((Complexity.pairSnd z).drop ((Complexity.pairSnd z).length-j))
    have htail : ((Complexity.pairSnd z).drop
        ((Complexity.pairSnd z).length-j)).length ≤ (Complexity.pairSnd z).length := by simp
    simp only [width, P, Complexity.pair_length]
    omega
  have hit := Complexity.Cobham.iterate_mem_FP
    (Complexity.Cobham.loopStep_mem_FP hAFP hBFP) hi ht hw hb
  have hout := Complexity.mem_FP_comp hit (Complexity.mem_FP_comp ht ht)
  convert hout using 1
  funext z
  change binaryMul (Complexity.pairFst z) (Complexity.pairSnd z) =
    Complexity.pairSnd (Complexity.pairSnd
      ((Complexity.Cobham.loopStep A B)^[(Complexity.pairSnd z).length] (init z)))
  dsimp only [init, P]
  rw [Complexity.Cobham.loopStep_iterate _ _ _ _ _ le_rfl]
  simp only [Nat.sub_self, List.drop_zero, Complexity.pairSnd_pair]
  rw [Complexity.Cobham.recFoldClamp_eq_recFold]
  · rw [hfold, hrun]
  · intro t ht'
    rw [hfold, hlen]
    simp only [R, List.length_cons, List.length_append]
    omega

/-- Framed binary multiplication is polynomial-time computable. -/
theorem binary_mul_FP :
    binaryMulFramed ∈ Complexity.FP := by
  let parsed : Word → Word := fun w => match parseWord w with
    | none => []
    | some (x, rest) => true :: Complexity.pair x rest
  have hp : parsed ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP close_helper_add_parseWord_FP
  have hm : (fun w : Word => binaryMul (Complexity.pairFst (parsed w).tail)
      (Complexity.pairSnd (parsed w).tail)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp (Complexity.FP_subset_CobhamFP close_helper_mul_pair_FP)
      (fun _ : Fin 1 => Complexity.Cobham.tailFn hp)).of_eq (fun _ => rfl)
  apply Complexity.CobhamFP_subset_FP
  refine (Complexity.Cobham.iteFn hp hm .empty).of_eq ?_
  intro v
  cases h : parseWord (v 0) with
  | none => simp [parsed, binaryMulFramed, h, Complexity.caseBit₀]
  | some p =>
    rcases p with ⟨x, y⟩
    simp [parsed, binaryMulFramed, h, Complexity.caseBit₀]

/-- `binaryMul` computes the product of the numbers represented by its arguments. -/
theorem binary_mul_correct (x y : Word) :
    wordValue (binaryMul x y) = wordValue x*wordValue y := by
  have hbound (w : Word) : wordValue w < 2^w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons b w ih =>
      change (if b then 1 else 0) + 2 * wordValue w < 2^(w.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hprod : wordValue x * wordValue y < 2^(x.length+y.length+1) := by
    have hx := hbound x
    have hy := hbound y
    have hp : 0 < 2^x.length := Nat.pow_pos (by decide)
    have hq : 0 < 2^y.length := Nat.pow_pos (by decide)
    rw [pow_succ, pow_add]
    nlinarith
  unfold binaryMul
  rw [close_helper_add_bits_value, Nat.mod_eq_of_lt hprod]

/-- Dropping `s` leading bits divides the represented number by `2 ^ s`; the taken `s` bits
represent the remainder modulo `2 ^ s`. -/
theorem binary_shift_correct (x : Word) (s : ℕ) :
    wordValue (x.drop s) = wordValue x / 2^s ∧ wordValue (x.take s) = wordValue x % 2^s := by
  have hbound (w : Word) : wordValue w < 2^w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons b w ih =>
      change (if b then 1 else 0) + 2 * wordValue w < 2^(w.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hsplit (w : Word) (k : ℕ) :
      wordValue w = wordValue (w.take k) + 2^k * wordValue (w.drop k) := by
    induction k generalizing w with
    | zero => simp [wordValue]
    | succ k ih =>
      cases w with
      | nil => simp [wordValue]
      | cons b w =>
        simp only [List.take_succ_cons, List.drop_succ_cons, wordValue,
          List.foldr_cons, pow_succ]
        change (if b then 1 else 0) + 2 * wordValue w =
          (if b then 1 else 0) + 2 * wordValue (w.take k) +
            (2^k * 2) * wordValue (w.drop k)
        rw [ih]
        ring
  have hlt : wordValue (x.take s) < 2^s :=
    (hbound _).trans_le (Nat.pow_le_pow_right (by decide)
      (by simp only [List.length_take]; exact Nat.min_le_left _ _))
  rw [hsplit x s]
  constructor
  · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Framed binary shifting is polynomial-time computable. -/
theorem binary_shift_FP :
    binaryShiftFramed ∈ Complexity.FP := by
  let parsed : Word → Word := fun w => match parseWord w with
    | none => []
    | some (x, rest) => true :: Complexity.pair x rest
  have hp : parsed ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP close_helper_add_parseWord_FP
  have ht : (fun w => (parsed w).tail) ∈ Complexity.CobhamFP :=
    Complexity.Cobham.tailFn hp
  have hrest : (fun w => Complexity.pairSnd (parsed w).tail) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP)
      (fun _ : Fin 1 => ht)).of_eq (fun _ => rfl)
  apply Complexity.CobhamFP_subset_FP
  refine (Complexity.Cobham.iteFn hp hrest .empty).of_eq ?_
  intro v
  cases h : parseGamma (v 0) with
  | none => simp [parsed, parseWord, binaryShiftFramed, h, Complexity.caseBit₀]
  | some p =>
    rcases p with ⟨s, x⟩
    by_cases hs : s ≤ x.length
    · simp [parsed, parseWord, binaryShiftFramed, h, hs, Complexity.caseBit₀]
    · have hdrop : x.drop s = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [parsed, parseWord, binaryShiftFramed, h, hs, hdrop, Complexity.caseBit₀]

/-- Iterating a polynomial-time function `F` as many times as the length of `ruler z`, from
`init z`, is polynomial-time computable when the iterates stay within the length of
`width z`. -/
theorem boundedIteration_FP (F init ruler width : Word → Word) (hF : F ∈ Complexity.FP)
    (hinit : init ∈ Complexity.FP) (hruler : ruler ∈ Complexity.FP)
    (hwidth : width ∈ Complexity.FP)
    (hbound : ∀ z, ∀ j ≤ (ruler z).length, (F^[j] (init z)).length ≤ (width z).length) :
    (fun z => F^[(ruler z).length] (init z)) ∈ Complexity.FP := by
  exact Complexity.Cobham.iterate_mem_FP hF hinit hruler hwidth hbound

/-- The `observer` machine, run on the seed `R` of length `C * (t + |z| + 1) ^ e` with input
built from the first `t` seed bits `r`, outputs `U.qEval t z r`. -/
def boundedObserverGoal (U : MachineInterface) (observer : StreamMachine)
    (input : ℕ → Word → Word → Word) (C e : ℕ) : Prop :=
    0 < C ∧ 1 ≤ e ∧ ∀ t z (r : Bits t), ∀ R : Bits (C*(t+z.length+1)^e),
    (streamInterface observer).rEval (C*(t+z.length+1)^e) (input t z (List.ofFn r)) [] R =
      some (U.qEval t z r)

/-- A source transition changes at most one tape cell and one stream cursor.
The finite table supplies a fixed bound for all replacement state numbers. -/
lemma close_helper_stream_cfg_growth (M : StreamMachine) :
    ∃ K : ℕ, ∀ s c, cfgSize (stepFrozen M s c) ≤ cfgSize c + K := by
  have hmono {a b : ℕ} (h : a ≤ b) : E a ≤ E b := by
    have hl : Nat.log2 (a+1) ≤ Nat.log2 (b+1) := by
      apply (Nat.le_log2 (by omega)).mpr
      exact (Nat.log2_self_le (by omega)).trans (by omega)
    unfold E
    omega
  have hsucc (n : ℕ) : E (n+1) ≤ E n + 2 := by
    have hl : Nat.log2 (n+2) < Nat.log2 (n+1)+2 := by
      apply (Nat.log2_lt (by omega)).mpr
      have h := Nat.lt_log2_self (n := n+1)
      have hp : 0 < 2^(Nat.log2 (n+1)+1) := by positivity
      rw [show Nat.log2 (n+1)+2 = (Nat.log2 (n+1)+1)+1 by omega,
        Nat.pow_succ]
      omega
    unfold E
    rw [show n+1+1 = n+2 by omega]
    omega
  let field : Word × Word → Word := fun p => encodeWord p.1 ++ encodeWord p.2
  have hfield (p : Word × Word) :
      (field p).length = E p.1.length + p.1.length + E p.2.length + p.2.length := by
    simp [field, encodeWord, gamma_length, Nat.add_assoc]
  have hset (ps : List (Word × Word)) (i : ℕ) (p : Word × Word)
      (hp : (field p).length ≤ (field (ps[i]?.getD ([], []))).length + 3) :
      ((ps.set i p).flatMap field).length ≤ (ps.flatMap field).length + 3 := by
    induction ps generalizing i with
    | nil => simp
    | cons q ps ih =>
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.flatMap_cons,
          List.length_append, List.getElem?_cons_zero, Option.getD_some] at hp ⊢
        omega
      | succ i =>
        have ht := ih i (by simpa using hp)
        simpa only [List.set_cons_succ, List.flatMap_cons, List.length_append,
          Nat.add_assoc] using Nat.add_le_add_left ht (field q).length
  let weight : StreamInstruction → ℕ := fun i => match i with
    | .halt => 0
    | .jump j | .writeWork _ _ j | .left _ j | .right _ j | .emit _ j => E j
    | .program e z o | .advice e z o => E e + E z + E o
    | .coin z o | .readWork _ z o => E z + E o
  let K := (M.table.map weight).sum + 6
  refine ⟨K, ?_⟩
  intro s c
  have hw : weight (M.table[c.state]?.getD .halt) ≤ (M.table.map weight).sum := by
    cases h : M.table[c.state]? with
    | none => simp [weight]
    | some i =>
      simp only [Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_of_getElem? h, rfl⟩)
  have hsize (a : StreamCfg) : cfgSize a =
      E a.state + E a.programCursor + E a.adviceCursor + E a.coinCursor +
      E a.work.length + (a.work.flatMap field).length +
      E a.output.length + a.output.length + 2 := by
    simp [cfgSize, encodeCfg, List.length_append, gamma_length, encodeWord, field]
    omega
  have htape (i : ℕ) (p : Word × Word)
      (hp : (field p).length ≤ (field (c.work[i]?.getD ([], []))).length + 3) :=
    hset c.work i p hp
  have hwrite (i : ℕ) (b : Bool) :
      ((c.work.set i ((c.work[i]?.getD ([], [])).1,
        b :: (c.work[i]?.getD ([], [])).2.drop 1)).flatMap field).length ≤
        (c.work.flatMap field).length + 3 := by
    apply htape
    rw [hfield, hfield]
    simp only [List.length_cons, List.length_drop]
    have he := hmono (a := (c.work[i]?.getD ([], [])).2.length - 1 + 1)
      (b := (c.work[i]?.getD ([], [])).2.length + 1) (by omega)
    have hs := hsucc (c.work[i]?.getD ([], [])).2.length
    omega
  have hleft (i : ℕ) :
      ((c.work.set i ((c.work[i]?.getD ([], [])).1.drop 1,
        (c.work[i]?.getD ([], [])).1.headD false ::
          (c.work[i]?.getD ([], [])).2)).flatMap field).length ≤
        (c.work.flatMap field).length + 3 := by
    apply htape
    rw [hfield, hfield]
    simp only [List.length_cons, List.length_drop]
    have he := hmono (a := (c.work[i]?.getD ([], [])).1.length - 1)
      (b := (c.work[i]?.getD ([], [])).1.length) (by omega)
    have hs := hsucc (c.work[i]?.getD ([], [])).2.length
    omega
  have hright (i : ℕ) :
      ((c.work.set i ((c.work[i]?.getD ([], [])).2.headD false ::
        (c.work[i]?.getD ([], [])).1,
          (c.work[i]?.getD ([], [])).2.drop 1)).flatMap field).length ≤
        (c.work.flatMap field).length + 3 := by
    apply htape
    rw [hfield, hfield]
    simp only [List.length_cons, List.length_drop]
    have he := hmono (a := (c.work[i]?.getD ([], [])).2.length - 1)
      (b := (c.work[i]?.getD ([], [])).2.length) (by omega)
    have hs := hsucc (c.work[i]?.getD ([], [])).1.length
    omega
  unfold stepFrozen
  split
  · omega
  · cases hi : M.table[c.state]?.getD .halt with
    | halt => simp only [hsize]; omega
    | jump j => simp only [hsize]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | program e z o =>
      have hs := hsucc c.programCursor
      have hb : E (streamBranch (s.program c.programCursor) e z o) ≤ E e+E z+E o := by
        cases s.program c.programCursor with
        | none => simp [streamBranch]; omega
        | some b => cases b <;> simp [streamBranch]; omega
      simp only [hsize]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | advice e z o =>
      have hs := hsucc c.adviceCursor
      have hb : E (streamBranch s.advice[c.adviceCursor]? e z o) ≤ E e+E z+E o := by
        cases s.advice[c.adviceCursor]? with
        | none => simp [streamBranch]; omega
        | some b => cases b <;> simp [streamBranch]; omega
      simp only [hsize]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | coin z o =>
      have hs := hsucc c.coinCursor
      have hb : E (if s.coins c.coinCursor then o else z) ≤ E z+E o := by
        split <;> omega
      simp only [hsize]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | readWork i z o =>
      have hb : E (if (c.work[i]?.getD ([], [])).2.headD false then o else z) ≤ E z+E o := by
        split <;> omega
      simp only [hsize]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | writeWork i b j =>
      have ht := hwrite i b
      simp only [hsize, List.length_set]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | left i j =>
      have ht := hleft i
      simp only [hsize, List.length_set]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | right i j =>
      have ht := hright i
      simp only [hsize, List.length_set]; simp only [hi, weight] at hw; dsimp [K, weight]; omega
    | emit b j =>
      have hs := hsucc c.output.length
      simp only [hsize, List.length_append, List.length_singleton]
      simp only [hi, weight] at hw; dsimp [K, weight]; omega

/-- The remaining finite interpreter construction only certifies a single virtual
transition and fixed-header entry. Its accumulated runtime is derived below. -/
theorem close_helper_stream_local_interpreter :
    ∃ V : StreamMachine, ∀ M : StreamMachine,
      ∃ F : FaithfulStreamEncoding V M, ∃ A C : ℕ, 0 < A ∧ 0 < C ∧
        (∀ s c, F.valid c → ∃ steps : ℕ,
          (c.stopped = false → 0 < steps) ∧ steps ≤ A*(cfgSize c)^2 ∧
          streamRun V (compiledInputs F.header s) steps (F.encode c) =
            F.encode (stepFrozen M s c)) ∧
        (∀ s mode, ∃ steps : ℕ, steps ≤ C ∧
          streamRun V (compiledInputs F.header s) steps (initialCfg V mode) =
            F.encode (initialCfg M mode)) := by
  exact universal_stream_interpreter

/-- There is a stream machine `V` and a degree `u ≥ 1` such that `V` is a ready stream
interpreter, given that configurations and `gamma` codes round-trip. -/
theorem exists_stream_layout :
    ∃ V : StreamMachine, ∃ u : ℕ, 1 ≤ u ∧ StreamInterpreterReady V u := by
  obtain ⟨V, hV⟩ := close_helper_stream_local_interpreter
  refine ⟨V, 3, by omega, ?_⟩
  intro M
  obtain ⟨F, A, C, hA, hC, hstep, hinit⟩ := hV M
  obtain ⟨K, hK⟩ := close_helper_stream_cfg_growth M
  let D := K+1
  let B := A*D^2
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hAB : A ≤ B := by
    have hp : 1 ≤ D^2 := one_le_pow₀ hD
    dsimp [B]
    nlinarith
  have hadd (s : StreamInputs) (a b : ℕ) (c : StreamCfg) :
      streamRun V s (a+b) c = streamRun V s b (streamRun V s a c) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change stepFrozen V s (streamRun V s (a+b) c) =
        stepFrozen V s (streamRun V s b (streamRun V s a c))
      rw [ih]
  have hsize (s : StreamInputs) (t : ℕ) (c : StreamCfg) :
      cfgSize (streamRun M s t c) ≤ cfgSize c + K*t := by
    induction t with
    | zero => simp [streamRun]
    | succ t ih =>
      have hs := hK s (streamRun M s t c)
      rw [streamRun_succ]
      nlinarith
  have hvalid (s : StreamInputs) (t : ℕ) (c : StreamCfg) (hc : F.valid c) :
      F.valid (streamRun M s t c) := by
    induction t with
    | zero => exact hc
    | succ t ih => exact F.step_valid s _ ih
  have htrace (s : StreamInputs) (t : ℕ) (c : StreamCfg) (hc : F.valid c) :
      ∃ steps : ℕ, steps ≤ B*t*(t+cfgSize c)^2 ∧
        streamRun V (compiledInputs F.header s) steps (F.encode c) =
          F.encode (streamRun M s t c) := by
    induction t with
    | zero => exact ⟨0, by simp, rfl⟩
    | succ t ih =>
      have hv := hvalid s t c hc
      obtain ⟨a, ha, hea⟩ := ih
      obtain ⟨b, _, hb, heb⟩ := hstep s (streamRun M s t c) hv
      have hbase : cfgSize (streamRun M s t c) ≤ D*(t+cfgSize c) := by
        have hg := hsize s t c
        dsimp [D]
        nlinarith
      have hlocal : b ≤ B*(t+cfgSize c)^2 := by
        calc
          b ≤ A*(cfgSize (streamRun M s t c))^2 := hb
          _ ≤ A*(D*(t+cfgSize c))^2 := Nat.mul_le_mul_left A
            (Nat.pow_le_pow_left hbase 2)
          _ = B*(t+cfgSize c)^2 := by dsimp [B]; ring
      refine ⟨a+b, ?_, ?_⟩
      · calc
          a+b ≤ B*t*(t+cfgSize c)^2+B*(t+cfgSize c)^2 := Nat.add_le_add ha hlocal
          _ = B*(t+1)*(t+cfgSize c)^2 := by ring
          _ ≤ B*(t+1)*(t+1+cfgSize c)^2 := Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by omega) 2)
      · rw [hadd, hea, heb, streamRun_succ]
  refine ⟨F, B, C, by dsimp [B]; positivity, hC, ?_, ?_, ?_⟩
  · intro s c hc
    obtain ⟨steps, hp, hb, he⟩ := hstep s c hc
    exact ⟨steps, hp, hb.trans (Nat.mul_le_mul_right _ hAB), he⟩
  · intro s t c hc
    obtain ⟨steps, hs, he⟩ := htrace s t c hc
    refine ⟨steps, hs.trans ?_, he⟩
    calc
      B*t*(t+cfgSize c)^2 ≤ B*(t+cfgSize c)*(t+cfgSize c)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B (by omega))
      _ = B*(t+cfgSize c)^3 := by ring
  · intro s mode
    obtain ⟨steps, hs, he⟩ := hinit s mode
    have hp : 1 ≤ (cfgSize (initialCfg M mode))^3 :=
      one_le_pow₀ (by simp [cfgSize])
    exact ⟨steps, hs.trans (by nlinarith), he⟩

/-- A ready stream interpreter `V` simulates every stream machine `M` step by step and
time by time, and reaches the encoded initial configuration of `M` in polynomially many
steps. -/
theorem stream_simulation_init (V : StreamMachine) (u : ℕ) (hu : 1 ≤ u)
    (h : StreamInterpreterReady V u) :
    ∀ M, ∃ F : FaithfulStreamEncoding V M, ∃ B C : ℕ,
      streamSimStepGoal V M F B ∧ streamSimTimeGoal V M F B u ∧ 0 < C ∧
      ∀ s mode, ∃ steps : ℕ, steps ≤ C * (cfgSize (initialCfg M mode)) ^ u ∧
        streamRun V (compiledInputs F.header s) steps (initialCfg V mode) =
          F.encode (initialCfg M mode) := by
  intro M
  obtain ⟨F, B, C, hB, hC, hs, ht, hi⟩ := h M
  exact ⟨F, B, C, ⟨hB, hs⟩, ⟨hB, by omega, ht⟩, hC, hi⟩

/-- Faithful step and time simulation of every machine by `V`, together with the
prefix-locality of runs, yields the compiler goal for `V`. -/
theorem compiler_of_traces (V : StreamMachine) (u : ℕ) (hu : 1 ≤ u)
    (hinit : ∀ M, ∃ F : FaithfulStreamEncoding V M, ∃ B C : ℕ,
      streamSimStepGoal V M F B ∧ streamSimTimeGoal V M F B u ∧ 0 < C ∧
      ∀ s mode, ∃ steps : ℕ, steps ≤ C * (cfgSize (initialCfg M mode)) ^ u ∧
        streamRun V (compiledInputs F.header s) steps (initialCfg V mode) =
          F.encode (initialCfg M mode))
    (h_run_eq_of_stream_prefix_eq : ∀ (M : StreamMachine) (s s' : StreamInputs) (t : ℕ)
      (mode : Bool) (_h : AgreeFirst (t + 1) s s'),
    streamRun M s t (initialCfg M mode) = streamRun M s' t (initialCfg M mode)) :
    streamCompilerGoal (streamInterface V) u := by
  intro M
  obtain ⟨F, B, C, hstep, htime, hC, hentry⟩ := hinit M
  let k := cfgSize (initialCfg M false)
  let D := (B+C)*k^u
  have hk : 1 ≤ k := by simp [k, cfgSize]
  have hD : 0 < D := by
    exact Nat.mul_pos (by omega) (pow_pos (by omega) u)
  refine ⟨F.header, D, hD, ?_⟩
  intro t d z w T r R hT hext hr
  let N := t+d.length+z.length+1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have htT : t ≤ T := by
    have hpow : N ≤ N^u := Nat.le_pow (by omega)
    have hmul : N^u ≤ D*N^u := by nlinarith
    exact (show t ≤ N by dsimp [N]; omega).trans (hpow.trans (hmul.trans hT))
  let s : StreamInputs := ⟨fun i => d[i]?, z, seedStream r⟩
  let s' : StreamInputs := ⟨fun i => d[i]?, z, seedStream R⟩
  have hagree : AgreeFirst t s s' := by
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro i hi
    have hI : i < T := lt_of_lt_of_le hi htT
    change seedStream r i = seedStream R i
    simpa only [seedStream, dite_eq_left hi, dite_eq_left hI] using hext i hi hI
  have hcursor (n : ℕ) :
      (streamRun M s n (initialCfg M false)).coinCursor ≤ n := by
    have hlocal (c : StreamCfg) :
        (stepFrozen M s c).coinCursor ≤ c.coinCursor+1 := by
      unfold stepFrozen
      split
      · simp
      · cases (M.table[c.state]?.getD .halt) <;> simp
    induction n with
    | zero => simp [streamRun, initialCfg]
    | succ n ih =>
      rw [streamRun_succ]
      exact (hlocal _).trans (Nat.add_le_add_right ih 1)
  have heq : streamRun M s t (initialCfg M false) =
      streamRun M s' t (initialCfg M false) := by
    cases t with
    | zero => rfl
    | succ n =>
      have hpre := h_run_eq_of_stream_prefix_eq M s s' n false hagree
      have hcoin : s.coins (streamRun M s n (initialCfg M false)).coinCursor =
          s'.coins (streamRun M s n (initialCfg M false)).coinCursor :=
        hagree.2.2 _ (Nat.lt_succ_of_le (hcursor n))
      dsimp only [s, s'] at hcoin
      rw [streamRun_succ, streamRun_succ, ← hpre]
      unfold stepFrozen
      split
      · rfl
      · cases (M.table[(streamRun M s n (initialCfg M false)).state]?.getD .halt) <;>
          simp [s, s', hcoin]
  change (if (streamRun M s t (initialCfg M false)).stopped then
    some (streamRun M s t (initialCfg M false)).output else none) = some w at hr
  rw [heq] at hr
  have hsuccess : (streamRun M s' t (initialCfg M false)).stopped = true ∧
      (streamRun M s' t (initialCfg M false)).output = w := by
    split at hr
    · exact ⟨‹_ = true›, Option.some.inj hr⟩
    · cases hr
  have hvalid (n : ℕ) : F.valid (streamRun M s' n (initialCfg M false)) := by
    induction n with
    | zero => exact F.initial_valid false
    | succ n ih => exact F.step_valid s' _ ih
  obtain ⟨a, ha, hea⟩ := hentry s' false
  obtain ⟨b, hb, heb⟩ := htime.2.2 s' t (initialCfg M false) (F.initial_valid false)
  have hbase : t+k ≤ k*N := by
    have hkt : t ≤ k*t := by nlinarith
    have hsmall : t+1 ≤ N := by dsimp [N]; omega
    have hprod := Nat.mul_le_mul_left k hsmall
    nlinarith
  have hab : a+b ≤ T := by
    have hka : k^u ≤ (k*N)^u :=
      Nat.pow_le_pow_left (by nlinarith) u
    have hkb : (t+k)^u ≤ (k*N)^u := Nat.pow_le_pow_left hbase u
    have ha' : a ≤ C*(k*N)^u := ha.trans (Nat.mul_le_mul_left C hka)
    have hb' : b ≤ B*(k*N)^u := hb.trans (Nat.mul_le_mul_left B hkb)
    calc
      a+b ≤ C*(k*N)^u+B*(k*N)^u := Nat.add_le_add ha' hb'
      _ = D*N^u := by dsimp [D]; rw [mul_pow]; ring
      _ ≤ T := hT
  have hadd (x y : ℕ) (c : StreamCfg) :
      streamRun V (compiledInputs F.header s') (x+y) c =
        streamRun V (compiledInputs F.header s') y
          (streamRun V (compiledInputs F.header s') x c) := by
    induction y with
    | zero => rfl
    | succ y ih =>
      change stepFrozen V (compiledInputs F.header s')
        (streamRun V (compiledInputs F.header s') (x+y) c) =
          stepFrozen V (compiledInputs F.header s')
            (streamRun V (compiledInputs F.header s') y
              (streamRun V (compiledInputs F.header s') x c))
      rw [ih]
  have hboundary : streamRun V (compiledInputs F.header s') (a+b)
      (initialCfg V false) = F.encode (streamRun M s' t (initialCfg M false)) := by
    rw [hadd, hea, heb]
  have hhalt : (F.encode (streamRun M s' t (initialCfg M false))).stopped = true :=
    (F.halt_eq _ (hvalid t)).trans hsuccess.1
  have hfreeze (n : ℕ) : streamRun V (compiledInputs F.header s') n
      (F.encode (streamRun M s' t (initialCfg M false))) =
        F.encode (streamRun M s' t (initialCfg M false)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [streamRun, ih, stepFrozen, hhalt]
  have hfinal : streamRun V (compiledInputs F.header s') T (initialCfg V false) =
      F.encode (streamRun M s' t (initialCfg M false)) := by
    rw [← Nat.add_sub_of_le hab, hadd, hboundary]
    exact hfreeze _
  have hinputs : compiledInputs F.header s' =
      ⟨fun i => (F.header++d)[i]?, z, seedStream R⟩ := by
    change StreamInputs.mk (fun i => if i < F.header.length then F.header[i]?
      else d[i-F.header.length]?) z (seedStream R) = _
    congr 1
    funext i
    by_cases hi : i < F.header.length
    · simp [hi, List.getElem?_append_left hi]
    · simp [hi, List.getElem?_append_right (Nat.le_of_not_gt hi)]
  change (if (streamRun V ⟨fun i => (F.header++d)[i]?, z, seedStream R⟩ T
      (initialCfg V false)).stopped then
    some (streamRun V ⟨fun i => (F.header++d)[i]?, z, seedStream R⟩ T
      (initialCfg V false)).output else none) = some w
  rw [← hinputs, hfinal, hhalt, F.output_eq _ (hvalid t), hsuccess.2]
  rfl

/-- For the arithmetic state of a word `w` of length at most `n`, the interval stays inside
`[0, G ^ |w|]`, the numbers `lo` and `width` have bit length at most `|w| * log₂ G`, and the
payload has size at most `|w| * (log₂ G + 1) + 2`. -/
theorem codingRationals_bitLength (n a : ℕ)
    (q : Word → ℕ)
    (hq : ∀ v, 1 ≤ q v ∧ q v < (codingParams n a).G) (w : Word) :
    let st := arithmeticState (codingParams n a).G q w;
      st.lo + st.width ≤ (codingParams n a).G ^ w.length ∧
      Nat.log2 st.lo ≤ w.length * Nat.log2 (codingParams n a).G ∧
      Nat.log2 st.width ≤ w.length * Nat.log2 (codingParams n a).G ∧
      payloadSize (codingParams n a).G st ≤ w.length*(Nat.log2 (codingParams n a).G+1)+2 := by
  let G := (codingParams n a).G
  have hstate (v : Word) (b : Bool) :
      arithmeticState G q (v ++ [b]) =
        intervalStep G (q v) b (arithmeticState G q v) := by
    simp only [arithmeticState, List.length_append, List.length_singleton,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.take_append_of_le_length (Nat.le_refl v.length), List.take_length,
      List.getElem?_append_right (Nat.le_refl v.length)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    apply List.foldl_ext
    intro st i hi
    have hi' := List.mem_range.mp hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hi'),
      List.getElem?_append_left hi']
  have hinvariant (v : Word) :
      (arithmeticState G q v).depth = v.length ∧
      (arithmeticState G q v).lo + (arithmeticState G q v).width ≤
        G^(arithmeticState G q v).depth := by
    induction v using List.reverseRecOn with
    | nil => simp [arithmeticState]
    | append_singleton v b ih =>
        let st := arithmeticState G q v
        change st.depth = v.length ∧ st.lo + st.width ≤ G^st.depth at ih
        have hqle : q v ≤ G := (hq v).2.le
        have hbound : (st.lo + st.width) * G ≤ G^(st.depth + 1) := by
          simpa only [pow_succ] using Nat.mul_le_mul_right G ih.2
        have hsplit : st.lo * G + st.width * (G - q v) + st.width * q v =
            (st.lo + st.width) * G := by
          calc
            _ = st.lo * G + st.width * ((G - q v) + q v) := by ring
            _ = _ := by rw [Nat.sub_add_cancel hqle]; ring
        rw [hstate]
        change (intervalStep G (q v) b st).depth = (v ++ [b]).length ∧
          (intervalStep G (q v) b st).lo + (intervalStep G (q v) b st).width ≤
            G^(intervalStep G (q v) b st).depth
        cases b <;> simp only [intervalStep, Bool.false_eq_true, ite_false, ite_true,
          List.length_append, List.length_singleton]
        · refine ⟨by omega, ?_⟩
          calc
            st.lo * G + st.width * (G - q v) ≤ (st.lo + st.width) * G := by
              nlinarith [Nat.sub_le G (q v)]
            _ ≤ G^(st.depth + 1) := hbound
        · exact ⟨by omega, by rw [hsplit]; exact hbound⟩
  have hnext (x : ℕ) : ∃ e : ℕ, nextPower x = 2^e := by
    by_cases hx : x ≤ 1
    · exact ⟨0, by simp [nextPower, hx]⟩
    · exact ⟨Nat.log2 (x-1)+1, by simp [nextPower, hx]⟩
  obtain ⟨e, he⟩ := hnext (max 16 (max (4*n) (4*2^a)))
  have hG : G = 2^(2+e*2) := by
    change 4 * (nextPower (max 16 (max (4*n) (4*2^a)) ))^2 = _
    rw [he, ← pow_mul, pow_add]
    norm_num
  have hlog : Nat.log2 (G^w.length) = w.length*Nat.log2 G := by
    simp only [hG, ← pow_mul, Nat.log2_two_pow, Nat.mul_comm]
  have hden : G^w.length ≠ 0 := by
    rw [hG]
    exact pow_ne_zero _ (pow_ne_zero _ (by decide))
  have hbits (x : ℕ) (hx : x ≤ G^w.length) :
      Nat.log2 x ≤ w.length*Nat.log2 G := by
    rw [← hlog]
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact (Nat.le_log2 hden).mpr ((Nat.log2_self_le hx0).trans hx)
  have hpayload (st : ArithmeticState) :
      payloadSize G st ≤ st.depth*(Nat.log2 G+1)+2 := by
    unfold payloadSize
    cases hfind : (List.range (st.depth*(Nat.log2 G+1)+3)).find?
        (fun k => decide (2*G^st.depth ≤ st.width*2^k)) with
    | none => simp
    | some k =>
        have hk := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        simp only [Option.getD_some]
        omega
  let st := arithmeticState G q w
  obtain ⟨hd, hb⟩ := hinvariant w
  change st.depth = w.length at hd
  change st.lo + st.width ≤ G^st.depth at hb
  rw [hd] at hb
  change st.lo + st.width ≤ G^w.length ∧
    Nat.log2 st.lo ≤ w.length*Nat.log2 G ∧
    Nat.log2 st.width ≤ w.length*Nat.log2 G ∧
    payloadSize G st ≤ w.length*(Nat.log2 G+1)+2
  refine ⟨hb, hbits st.lo (by omega), hbits st.width (by omega), ?_⟩
  simpa only [hd] using hpayload st

/-- A single length-checked gamma frame, with an explicit success bit.
The empty output denotes failure; a successful empty field is still tagged.
The natural number in the header is checked against the remaining physical
input length by `parseWord` before a field is extracted. -/
theorem close_helper_parseWord_FP :
    (fun w : Word => match parseWord w with
      | none => []
      | some (x, rest) => true :: Complexity.pair x rest) ∈ Complexity.FP := by
  exact close_helper_add_parseWord_FP

/-- Encoding the physical length of a word as a gamma header takes polynomial
time in that word's length, including the zero-length word. -/
theorem close_helper_gammaLength_FP :
    (fun w : Word => gamma w.length) ∈ Complexity.FP := by
  -- Ripple carry, followed by one increment for each physical input bit.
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
    | cons b x ih => cases b <;> simp [inc_zero, inc_one]; omega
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
  -- Delete the leading high bit after reversal to obtain the gamma payload.
  have bits_length (n : ℕ) : (n + 1).bits.length = Nat.log2 (n + 1) + 1 := by
    rw [Nat.size_eq_bits_len, Nat.size_eq_log_two_add_one (Nat.succ_ne_zero n),
      Nat.log2_eq_log_two]
  have bits_get (n i : ℕ) (hi : i < n.bits.length) : n.bits[i] = n.testBit i := by
    induction n using Nat.binaryRec' generalizing i with
    | zero => simp at hi
    | bit b n hn ih =>
      simp only [Nat.bits_append_bit n b hn] at hi ⊢
      cases i with
      | zero => simp
      | succ i =>
        rw [List.getElem_cons_succ, Nat.testBit_bit_succ]
        exact ih i (by simpa using hi)
  have payload_eq (n : ℕ) : ((n + 1).bits.reverse).tail =
      fixedBits (Nat.log2 (n + 1)) (n + 1) := by
    apply List.ext_getElem
    · simp [fixedBits, bits_length]
    · intro i hi hj
      simp only [List.getElem_tail, List.getElem_reverse, fixedBits,
        List.getElem_map, List.getElem_range]
      rw [bits_get]
      congr 1
      rw [bits_length]
      omega
  have hcomp {f g : Word → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : g ∈ Complexity.CobhamFP) :
      (fun w => g (f w)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp hg (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  let payload : Word → Word := fun w => (count w).reverse.tail
  have hpayload : payload ∈ Complexity.CobhamFP :=
    Complexity.Cobham.tailFn (hcomp hcount
      (Complexity.FP_subset_CobhamFP Complexity.reverse_mem_FP))
  have hprefix : (fun w => List.replicate (payload w).length true)
      ∈ Complexity.CobhamFP :=
    hcomp hpayload (Complexity.FP_subset_CobhamFP Complexity.unaryLength_mem_FP)
  apply Complexity.CobhamFP_subset_FP
  refine (Complexity.Cobham.appendFn
    (Complexity.Cobham.appendFn hprefix (Complexity.Cobham.const [false]))
    hpayload).of_eq ?_
  intro v
  have hp : payload (v 0) = fixedBits (Nat.log2 ((v 0).length + 1))
      ((v 0).length + 1) := by
    dsimp [payload]
    rw [count_bits, payload_eq]
  simp only [hp, fixedBits, List.length_map, List.length_range, gamma]

/-- The parser of padded decoder inputs is polynomial-time computable. -/
theorem decoder_parser_FP :
    paddedParser ∈ Complexity.FP := by
  let scan : Word → Word := fun w => match parseWord w with
    | none => []
    | some (x, rest) => true :: Complexity.pair x rest
  let field : Word → Word := fun w => Complexity.pairFst (scan w).tail
  let rest : Word → Word := fun w => Complexity.pairSnd (scan w).tail
  let header : Word → Word := fun w => gamma w.length
  let finish : Word → Word := fun w => if w = [] then [true] else []
  -- Keep a success bit until all seven frames and the final end check succeed.
  let wrap : (Word → Word) → (Word → Word) → Word → Word := fun emit next w =>
    Complexity.caseBit₀ (scan w)
      (Complexity.caseBit₀ (next (rest w))
        (true :: (emit (field w) ++ (next (rest w)).tail)) []) []
  let assemble : List (Word → Word) → Word → Word :=
    fun emitters => emitters.foldr wrap finish
  have assemble_nil : assemble [] = finish := rfl
  have assemble_cons (emit : Word → Word) (emitters : List (Word → Word)) :
      assemble (emit :: emitters) = wrap emit (assemble emitters) := rfl
  have hcomp {f g : Word → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : g ∈ Complexity.CobhamFP) :
      (fun w => g (f w)) ∈ Complexity.CobhamFP := by
    exact (Complexity.Cobham.comp hg (fun _ : Fin 1 => hf)).of_eq fun _ => rfl
  have hscan : scan ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP close_helper_parseWord_FP
  have hfield : field ∈ Complexity.CobhamFP :=
    hcomp (Complexity.Cobham.tailFn hscan)
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP)
  have hrest : rest ∈ Complexity.CobhamFP :=
    hcomp (Complexity.Cobham.tailFn hscan)
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP)
  have hheader : header ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP close_helper_gammaLength_FP
  have hencode : encodeWord ∈ Complexity.CobhamFP :=
    Complexity.Cobham.appendFn hheader (Complexity.Cobham.proj 0)
  have hfinish : finish ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.iteFn
      (Complexity.Cobham.nonemptyFn (Complexity.Cobham.proj 0))
      (Complexity.Cobham.const []) (Complexity.Cobham.const [true])).of_eq ?_
    intro v
    cases v 0 <;> simp [finish, Complexity.caseBit₀]
  have hwrap (emit next : Word → Word)
      (he : emit ∈ Complexity.CobhamFP) (hn : next ∈ Complexity.CobhamFP) :
      wrap emit next ∈ Complexity.CobhamFP := by
    have hnext := hcomp hrest hn
    have hout : (fun w => emit (field w) ++ (next (rest w)).tail)
        ∈ Complexity.CobhamFP :=
      Complexity.Cobham.appendFn (hcomp hfield he) (Complexity.Cobham.tailFn hnext)
    have htag := hcomp hout (Complexity.Cobham.bit true)
    exact Complexity.Cobham.iteFn hscan
      (Complexity.Cobham.iteFn hnext htag (Complexity.Cobham.const []))
      (Complexity.Cobham.const [])
  have hassemble (emitters : List (Word → Word))
      (he : ∀ emit ∈ emitters, emit ∈ Complexity.CobhamFP) :
      assemble emitters ∈ Complexity.CobhamFP := by
    induction emitters with
    | nil => simpa only [assemble_nil] using hfinish
    | cons emit emitters ih =>
      rw [assemble_cons]
      exact hwrap emit (assemble emitters) (he emit (by simp))
        (ih (fun e he' => he e (by simp [he'])))
  let tag : Option Word → Word := fun o => match o with
    | none => []
    | some out => true :: out
  let parseAll : List (Word → Word) → Word → Option Word := fun emitters =>
    emitters.foldr (fun emit next w => do
      let (x, r) ← parseWord w
      let out ← next r
      return emit x ++ out) (fun w => if w = [] then some [] else none)
  have parseAll_nil (w : Word) :
      parseAll [] w = if w = [] then some [] else none := rfl
  have parseAll_cons (emit : Word → Word) (emitters : List (Word → Word)) (w : Word) :
      parseAll (emit :: emitters) w = (do
        let (x, r) ← parseWord w
        let out ← parseAll emitters r
        return emit x ++ out) := rfl
  have hcorrect (emitters : List (Word → Word)) (w : Word) :
      assemble emitters w = tag (parseAll emitters w) := by
    induction emitters generalizing w with
    | nil =>
      by_cases h : w = [] <;> simp [assemble_nil, finish, parseAll_nil, tag, h]
    | cons emit emitters ih =>
      cases hp : parseWord w with
      | none =>
        simp [assemble_cons, wrap, scan, hp, parseAll_cons, tag, Complexity.caseBit₀]
      | some p =>
        rcases p with ⟨x, r⟩
        cases hn : parseAll emitters r <;>
          simp [assemble_cons, wrap, field, rest, scan, hp, parseAll_cons, ih, hn,
            tag, Complexity.caseBit₀]
  let emitters : List (Word → Word) :=
    [encodeWord, encodeWord, encodeWord, encodeWord, header, header, header]
  have hresult : (fun w => (assemble emitters w).tail) ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP (Complexity.Cobham.tailFn
      (hassemble emitters (by
        intro emit he
        have he' : emit = encodeWord ∨ emit = header := by simpa [emitters] using he
        rcases he' with rfl | rfl <;> assumption)))
  convert hresult using 1
  funext w
  rw [hcorrect]
  rcases h₁ : parseWord w with _ | ⟨program, w₁⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons, h₁, tag]
  rcases h₂ : parseWord w₁ with _ | ⟨code, w₂⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons, h₁, h₂, tag]
  rcases h₃ : parseWord w₂ with _ | ⟨advice, w₃⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, tag]
  rcases h₄ : parseWord w₃ with _ | ⟨coins, w₄⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, tag]
  rcases h₅ : parseWord w₄ with _ | ⟨n, w₅⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, h₅, tag]
  rcases h₆ : parseWord w₅ with _ | ⟨power, w₆⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, h₅, h₆, tag]
  rcases h₇ : parseWord w₆ with _ | ⟨bound, w₇⟩
  · simp [paddedParser, paddedFields, emitters, parseAll_cons,
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, tag]
  by_cases hend : w₇ = [] <;>
    simp [paddedParser, paddedFields, emitters, parseAll_cons, parseAll_nil,
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, hend, tag, header, List.append_assoc]

/-- Parse the seven physical frames, retaining a success bit and normalizing only
the three resource pads. -/
theorem close_helper_decoder_fields_FP :
    (fun w : Word => match paddedFields w with
      | none => []
      | some (program, code, z, coins, n, power, bound) =>
        true :: Complexity.Cobham.encodeVec
          ![program,code,z,coins,List.replicate n false,
            List.replicate power false,List.replicate bound false]) ∈ Complexity.FP := by
  let scan : Word → Word := fun w => match parseWord w with
    | none => []
    | some (x, rest) => true :: Complexity.pair x rest
  let field : Word → Word := fun w => Complexity.pairFst (scan w).tail
  let rest : Word → Word := fun w => Complexity.pairSnd (scan w).tail
  let pad : Word → Word := fun w => List.replicate w.length false
  let finish : Word → Word := fun w => if w = [] then [true] else []
  let wrap : (Word → Word) → (Word → Word) → Word → Word := fun emit next w =>
    Complexity.caseBit₀ (scan w)
      (Complexity.caseBit₀ (next (rest w))
        (true :: Complexity.pair (next (rest w)).tail (emit (field w))) []) []
  let assemble : List (Word → Word) → Word → Word :=
    fun emitters => emitters.foldr wrap finish
  have assemble_nil : assemble [] = finish := rfl
  have assemble_cons (emit : Word → Word) (emitters : List (Word → Word)) :
      assemble (emit :: emitters) = wrap emit (assemble emitters) := rfl
  have hcomp {f g : Word → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : g ∈ Complexity.CobhamFP) :
      (fun w => g (f w)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp hg (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hscan : scan ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP close_helper_parseWord_FP
  have hfield : field ∈ Complexity.CobhamFP :=
    hcomp (Complexity.Cobham.tailFn hscan)
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP)
  have hrest : rest ∈ Complexity.CobhamFP :=
    hcomp (Complexity.Cobham.tailFn hscan)
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP)
  have hpad : pad ∈ Complexity.CobhamFP :=
    Complexity.Cobham.zeroBlockFn (Complexity.Cobham.proj 0)
  have hfinish : finish ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.iteFn
      (Complexity.Cobham.nonemptyFn (Complexity.Cobham.proj 0))
      (Complexity.Cobham.const []) (Complexity.Cobham.const [true])).of_eq ?_
    intro v
    cases v 0 <;> simp [finish, Complexity.caseBit₀]
  have hwrap (emit next : Word → Word)
      (he : emit ∈ Complexity.CobhamFP) (hn : next ∈ Complexity.CobhamFP) :
      wrap emit next ∈ Complexity.CobhamFP := by
    have hnext := hcomp hrest hn
    have hp : (fun w => Complexity.pair (next (rest w)).tail (emit (field w)))
        ∈ Complexity.CobhamFP :=
      (Complexity.Cobham.comp₂ Complexity.Cobham.pairing
        (Complexity.Cobham.tailFn hnext) (hcomp hfield he)).of_eq (fun _ => rfl)
    exact Complexity.Cobham.iteFn hscan
      (Complexity.Cobham.iteFn hnext (hcomp hp (Complexity.Cobham.bit true))
        (Complexity.Cobham.const [])) (Complexity.Cobham.const [])
  have hassemble (emitters : List (Word → Word))
      (he : ∀ emit ∈ emitters, emit ∈ Complexity.CobhamFP) :
      assemble emitters ∈ Complexity.CobhamFP := by
    induction emitters with
    | nil => simpa only [assemble_nil] using hfinish
    | cons emit emitters ih =>
      rw [assemble_cons]
      exact hwrap emit (assemble emitters) (he emit (by simp))
        (ih (fun e he' => he e (by simp [he'])))
  let tag : Option Word → Word := fun o => match o with
    | none => []
    | some out => true :: out
  let parseAll : List (Word → Word) → Word → Option Word := fun emitters =>
    emitters.foldr (fun emit next w => do
      let (x, r) ← parseWord w
      let out ← next r
      return Complexity.pair out (emit x)) (fun w => if w = [] then some [] else none)
  have parseAll_nil (w : Word) :
      parseAll [] w = if w = [] then some [] else none := rfl
  have parseAll_cons (emit : Word → Word) (emitters : List (Word → Word)) (w : Word) :
      parseAll (emit :: emitters) w = (do
        let (x, r) ← parseWord w
        let out ← parseAll emitters r
        return Complexity.pair out (emit x)) := rfl
  have hcorrect (emitters : List (Word → Word)) (w : Word) :
      assemble emitters w = tag (parseAll emitters w) := by
    induction emitters generalizing w with
    | nil =>
      by_cases h : w = [] <;> simp [assemble_nil, finish, parseAll_nil, tag, h]
    | cons emit emitters ih =>
      cases hp : parseWord w with
      | none =>
        simp [assemble_cons, wrap, scan, hp, parseAll_cons, tag, Complexity.caseBit₀]
      | some p =>
        rcases p with ⟨x, r⟩
        cases hn : parseAll emitters r <;>
          simp [assemble_cons, wrap, field, rest, scan, hp, parseAll_cons, ih, hn,
            tag, Complexity.caseBit₀]
  let emitters : List (Word → Word) := [id,id,id,id,pad,pad,pad]
  have hresult : assemble emitters ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP (hassemble emitters (by
      intro emit he
      have he' : emit = id ∨ emit = pad := by simpa [emitters] using he
      rcases he' with rfl | rfl
      · exact Complexity.Cobham.proj 0
      · exact hpad))
  convert hresult using 1
  funext w
  rw [hcorrect]
  rcases h₁ : parseWord w with _ | ⟨program, w₁⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, tag]
  rcases h₂ : parseWord w₁ with _ | ⟨code, w₂⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, h₂, tag]
  rcases h₃ : parseWord w₂ with _ | ⟨z, w₃⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, tag]
  rcases h₄ : parseWord w₃ with _ | ⟨coins, w₄⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, tag]
  rcases h₅ : parseWord w₄ with _ | ⟨n, w₅⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, h₅, tag]
  rcases h₆ : parseWord w₅ with _ | ⟨power, w₆⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, h₅, h₆, tag]
  rcases h₇ : parseWord w₆ with _ | ⟨bound, w₇⟩
  · simp [paddedFields, emitters, parseAll_cons, h₁, h₂, h₃, h₄, h₅, h₆, h₇, tag]
  by_cases hend : w₇ = [] <;>
    simp [paddedFields, emitters, parseAll_cons, parseAll_nil,
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, hend, tag, pad,
      Complexity.Cobham.encodeVec]

/-- Decode one gamma header under a physical unary cap. Oversized values are
rejected before any unbounded unary word is emitted. -/
theorem close_helper_decoder_gamma_capped_Cobham :
    Complexity.Cobham (fun v : Fin 2 → Word =>
      match parseGamma (v 0) with
      | none => []
      | some (n, rest) =>
        if n ≤ (v 1).length then
          true :: Complexity.pair (List.replicate n false) rest
        else []) := by
  have hcons {n : ℕ} (b : Bool) (i : Fin n) :
      Complexity.Cobham (fun v : Fin n → Word => b :: v i) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj i)).of_eq
      (fun _ => rfl)
  have hcomp {f g : Word → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : g ∈ Complexity.CobhamFP) :
      (fun w => g (f w)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp hg (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  -- The unary run is obtained by a length-bounded recursion on notation.
  have hrun : (fun w : Word => w.takeWhile id) ∈ Complexity.CobhamFP := by
    have hrec (x : Word) (v : Fin 0 → Word) :
        Complexity.recNotation (fun _ : Fin 0 → Word => [])
          (fun _ : Fin 2 → Word => [])
          (fun v : Fin 2 → Word => true :: v 1) x v = x.takeWhile id := by
      induction x with
      | nil => rfl
      | cons b x ih => cases b <;> simp [Complexity.recNotation, ih]
    refine (Complexity.Cobham.boundedRec .empty .empty (hcons true 1)
      (.proj 0) ?_).of_eq ?_
    · intro x v
      rw [hrec, Fin.cons_zero]
      exact (List.takeWhile_sublist id).length_le
    · intro v
      rw [hrec]
  -- Decode the header in unary, saturating at the supplied physical ruler.
  -- The recurrence for the decoded number is n ↦ 2*n+1+bit.
  let step : Bool → (Fin 3 → Word) → Word := fun b v =>
    (v 1 ++ v 1 ++ (if b then [true, true] else [true])).take (v 2).length
  let counter : Word → Word → Word := fun x cap =>
    Complexity.recNotation (fun _ : Fin 1 → Word => [])
      (step false) (step true) x.reverse (fun _ => cap)
  have hstep (b : Bool) : Complexity.Cobham (step b) := by
    exact (Complexity.Cobham.takeFn (.proj 2)
      (Complexity.Cobham.appendFn
        (Complexity.Cobham.appendFn (.proj 1) (.proj 1))
        (Complexity.Cobham.const (if b then [true, true] else [true])))).of_eq
          (fun _ => rfl)
  have hbound (x : Word) (v : Fin 1 → Word) :
      (Complexity.recNotation (fun _ : Fin 1 → Word => [])
        (step false) (step true) x v).length ≤ (v 0).length := by
    cases x with
    | nil => simp
    | cons b x =>
      cases b <;>
        simp only [Complexity.recNotation_cons, Bool.cond_false, Bool.cond_true, step,
          List.length_take]
      all_goals
        change min (v 0).length _ ≤ (v 0).length
        exact Nat.min_le_left _ _
  have hcounter : Complexity.Cobham
      (fun v : Fin 2 → Word => counter (v 0) (v 1)) := by
    have hrec := Complexity.Cobham.boundedRec .empty (hstep false) (hstep true)
      (.proj 1) hbound
    have hreverse : Complexity.Cobham
        (fun v : Fin 2 → Word => (v 0).reverse) :=
      (Complexity.Cobham.comp
        (Complexity.FP_subset_CobhamFP Complexity.reverse_mem_FP)
        (fun _ : Fin 1 => .proj 0)).of_eq (fun _ => rfl)
    refine (Complexity.Cobham.comp₂ hrec hreverse (.proj 1)).of_eq ?_
    intro v
    have ht : Fin.tail ![(v 0).reverse, v 1] = (fun _ : Fin 1 => v 1) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    simp only [ht]
    rfl
  have hnumber (x cap : Word) :
      (counter x cap).length = min (2^x.length + bigValue x - 1) cap.length := by
    induction x using List.reverseRecOn with
    | nil => simp [counter, bigValue]
    | append_singleton x b ih =>
      have hp : 0 < 2^x.length := Nat.pow_pos (by decide)
      have hb : bigValue (x ++ [b]) = 2 * bigValue x + if b then 1 else 0 := by
        simp [bigValue, List.foldl_append]
      change (Complexity.recNotation _ _ _ (x ++ [b]).reverse
        (fun _ : Fin 1 => cap)).length = _
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        Complexity.recNotation_cons]
      cases b <;>
        simp only [Bool.cond_false, Bool.cond_true, step, Fin.cons_one,
          Fin.cons_zero, List.length_take, List.length_append,
          List.length_cons, List.length_nil, Bool.false_eq_true, ite_false, ite_true]
      · change min cap.length
          ((counter x cap).length + (counter x cap).length + 1) = _
        rw [ih, hb]
        simp only [pow_succ, Bool.false_eq_true, ite_false]
        omega
      · change min cap.length
          ((counter x cap).length + (counter x cap).length + 2) = _
        rw [ih, hb]
        simp only [pow_succ, ite_true]
        omega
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
  let run : (Fin 2 → Word) → Word := fun v => (v 0).takeWhile id
  let after : (Fin 2 → Word) → Word := fun v => (v 0).drop ((run v).length + 1)
  let payload : (Fin 2 → Word) → Word := fun v => (after v).take (run v).length
  let rest : (Fin 2 → Word) → Word := fun v => (after v).drop (run v).length
  let ruler : (Fin 2 → Word) → Word := fun v => counter (payload v) (true :: v 1)
  have hrun₂ : Complexity.Cobham run := happly hrun (.proj 0)
  have hafter : Complexity.Cobham after :=
    (Complexity.Cobham.dropFn (happly (Complexity.Cobham.bit true) hrun₂)
      (.proj 0)).of_eq (fun _ => rfl)
  have hpayload : Complexity.Cobham payload := Complexity.Cobham.takeFn hrun₂ hafter
  have hrest : Complexity.Cobham rest := Complexity.Cobham.dropFn hrun₂ hafter
  have hruler : Complexity.Cobham ruler :=
    (Complexity.Cobham.comp₂ hcounter hpayload
      (happly (Complexity.Cobham.bit true) (.proj 1))).of_eq (fun _ => rfl)
  have hout : Complexity.Cobham (fun v : Fin 2 → Word =>
      true :: Complexity.pair (List.replicate (ruler v).length false) (rest v)) :=
    happly (Complexity.Cobham.bit true)
      ((Complexity.Cobham.comp₂ Complexity.Cobham.pairing
        (Complexity.Cobham.zeroBlockFn hruler) hrest).of_eq (fun _ => rfl))
  have hresult := hiteLen (.proj 0) (happly (Complexity.Cobham.bit true) hrun₂)
    (hiteLen hafter hrun₂ (hiteLen (.proj 1) hruler hout .empty) .empty) .empty
  refine hresult.of_eq ?_
  intro v
  simp only [List.length_cons, ← ite_and]
  by_cases hh : (run v).length < (v 0).length ∧
      (run v).length ≤ (after v).length
  · have hp : parseGamma (v 0) =
        some (2^(run v).length + bigValue (payload v) - 1, rest v) := by
      unfold parseGamma
      change (if (run v).length < (v 0).length ∧ (run v).length ≤ (after v).length
        then some (2^(run v).length + bigValue (payload v) - 1, rest v)
        else none) = _
      rw [ite_eq_left hh]
    have hl : (payload v).length = (run v).length := by
      simp only [payload, List.length_take, Nat.min_eq_left hh.2]
    have hr : (ruler v).length =
        min (2^(run v).length + bigValue (payload v) - 1) ((v 1).length + 1) := by
      simp only [ruler, hnumber, hl, List.length_cons]
    have hc : (ruler v).length ≤ (v 1).length ↔
        2^(run v).length + bigValue (payload v) - 1 ≤ (v 1).length := by
      rw [hr]
      omega
    rw [hp]
    by_cases hn : 2^(run v).length + bigValue (payload v) - 1 ≤ (v 1).length
    · have he : (ruler v).length = 2^(run v).length + bigValue (payload v) - 1 := by
        rw [hr, Nat.min_eq_left (by omega)]
      simp [hh, hn, he]
    · simp [hh, hc, hn]
  · have hp : parseGamma (v 0) = none := by
      unfold parseGamma
      change (if (run v).length < (v 0).length ∧ (run v).length ≤ (after v).length
        then some _ else none) = _
      rw [ite_eq_right hh]
    simp [hp]
    tauto

/-- A unary shift-grid ruler, constructed only when the exponent fits the
physical power pad. This statement involves no code parsing or machine run. -/
theorem close_helper_decoder_grid_ruler_Cobham :
    Complexity.Cobham (fun v : Fin 3 → Word =>
      if 0 < (v 0).length ∧ 2 ≤ (v 1).length ∧
          (v 1).length ≤ Nat.log2 (v 2).length then
        true :: List.replicate (codingParams (v 0).length (v 1).length).M false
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
    simp [gamma, List.append_assoc]
  let exponent : Word → Word := fun w => true :: (gamma w.tail.tail.length).takeWhile id
  let next : Word → Word := fun w =>
    if w.length ≤ 1 then [false] else power (exponent w) (w ++ w)
  have he : exponent ∈ Complexity.CobhamFP :=
    hcons true (happly hrun (happly
      (Complexity.FP_subset_CobhamFP close_helper_gammaLength_FP)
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
  let grid : (Fin 3 → Word) → Word := fun v =>
    List.replicate ((ell v ++ ell v).length * (r v).length) false
  have hgrid : Complexity.Cobham grid :=
    (Complexity.Cobham.zeroBlockFn
      (Complexity.Cobham.comp₂ Complexity.Cobham.smash
        (Complexity.Cobham.appendFn hell hell) hr)).of_eq (fun _ => by simp [grid])
  have hresult := hiteLen (.proj 0) (Complexity.Cobham.const [false])
    (hiteLen (.proj 1) (Complexity.Cobham.const [false, false])
      (hiteLen (.proj 2) hp (hcons true hgrid) .empty) .empty) .empty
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
    have geq : grid v =
        List.replicate (codingParams (v 0).length (v 1).length).M false := by
      have hn4 : (fourN v).length = 4*(v 0).length := by
        simp only [fourN, List.length_append]
        omega
      have hp4 : (fourP v).length = 4*2^(v 1).length := by
        simp only [fourP, List.length_append, peq]
        omega
      simp only [grid, ell, r, next_eq, select_length, hn4, hp4,
        List.length_append, List.length_replicate, codingParams]
      congr 1
      ring
    simp [h, geq]
  · simp [h]

/-- Compose a capped gamma parse with a continuation on its unary value and
unconsumed input. The two fresh fields precede the original arguments. -/
theorem close_helper_decoder_bind_gamma_Cobham {r : ℕ}
    (input cap : (Fin r → Word) → Word)
    (next : (Fin (r + 2) → Word) → Word)
    (hi : Complexity.Cobham input) (hc : Complexity.Cobham cap)
    (hn : Complexity.Cobham next) :
    Complexity.Cobham (fun v : Fin r → Word =>
      match parseGamma (input v) with
      | none => []
      | some (n, rest) =>
        if n ≤ (cap v).length then
          next (Fin.cons (List.replicate n false) (Fin.cons rest v))
        else []) := by
  let scan : (Fin r → Word) → Word := fun v =>
    match parseGamma (input v) with
    | none => []
    | some (n, rest) =>
      if n ≤ (cap v).length then
        true :: Complexity.pair (List.replicate n false) rest else []
  have hs : Complexity.Cobham scan :=
    (Complexity.Cobham.comp₂ close_helper_decoder_gamma_capped_Cobham hi hc).of_eq
      (fun _ => rfl)
  let field : (Fin r → Word) → Word := fun v => Complexity.pairFst (scan v).tail
  let rest : (Fin r → Word) → Word := fun v => Complexity.pairSnd (scan v).tail
  have hf : Complexity.Cobham field :=
    (Complexity.Cobham.comp
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP)
      (fun _ : Fin 1 => Complexity.Cobham.tailFn hs)).of_eq (fun _ => rfl)
  have hr : Complexity.Cobham rest :=
    (Complexity.Cobham.comp
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP)
      (fun _ : Fin 1 => Complexity.Cobham.tailFn hs)).of_eq (fun _ => rfl)
  let args : (Fin r → Word) → Fin (r+2) → Word := fun v =>
    Fin.cons (field v) (Fin.cons (rest v) v)
  have hargs (i : Fin (r+2)) : Complexity.Cobham (fun v => args v i) := by
    refine Fin.cases hf ?_ i
    intro j
    exact Fin.cases hr (fun j => Complexity.Cobham.proj j) j
  have hout : Complexity.Cobham (fun v => next (args v)) :=
    Complexity.Cobham.comp hn hargs
  refine (Complexity.Cobham.iteFn hs hout .empty).of_eq ?_
  intro v
  cases hp : parseGamma (input v) with
  | none => simp [scan, hp, Complexity.caseBit₀]
  | some p =>
    rcases p with ⟨n, c⟩
    by_cases h : n ≤ (cap v).length <;>
      simp [scan, hp, h, field, rest, args, Complexity.caseBit₀]

/-- Correctness of the finite capped-header assembly. This is an equality of
word functions; the complexity argument is supplied separately. -/
theorem close_helper_decoder_front_equation (v : Fin 3 → Word) :
  let grid {r : ℕ} (n a p : Fin r) (v : Fin r → Word) : Word :=
    if 0 < (v n).length ∧ 2 ≤ (v a).length ∧
        (v a).length ≤ Nat.log2 (v p).length then
      true :: List.replicate (codingParams (v n).length (v a).length).M false
    else []
  let finish : (Fin 13 → Word) → Word := fun v =>
    if (v 8).length ≤ (v 6).length then
      if (true :: v 2).length ≤ (grid 6 4 12 v).tail.length then
        if (v 1).length = (v 0).length then
          true :: Complexity.Cobham.encodeVec ![v 8,v 6,v 4,v 2,v 1]
        else []
      else []
    else []
  let stageK : (Fin 11 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (k, c) => if k ≤ (v 6).length then
        finish (Matrix.vecCons (List.replicate k false) (Matrix.vecCons c v)) else []
  let stageS : (Fin 9 → Word) → Word := fun v =>
    Complexity.caseBit₀ (grid 2 0 8 v)
      (match parseGamma (v 1) with
       | none => []
       | some (s, c) => if s ≤ (grid 2 0 8 v).tail.length then
           stageK (Matrix.vecCons (List.replicate s false) (Matrix.vecCons c v)) else []) []
  let stageA : (Fin 7 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (a, c) => if a ≤ (v 6).length then
        stageS (Matrix.vecCons (List.replicate a false) (Matrix.vecCons c v)) else []
  let stageN : (Fin 5 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (n, c) => if n ≤ (v 3).length then
        stageA (Matrix.vecCons (List.replicate n false) (Matrix.vecCons c v)) else []
  let compressed : (Fin 3 → Word) → Word := fun v =>
    match parseGamma (v 0).tail with
    | none => []
    | some (m, c) => if m ≤ (v 1).length then
        stageN (Matrix.vecCons (List.replicate m false) (Matrix.vecCons c v)) else []
  let literalFinish : (Fin 5 → Word) → Word := fun v =>
    if (v 1).length = (v 0).length then false :: v 1 else []
  let literal : (Fin 3 → Word) → Word := fun v =>
    match parseGamma (v 0).tail with
    | none => []
    | some (m, c) => if m ≤ (v 0).length then
        literalFinish (Matrix.vecCons (List.replicate m false) (Matrix.vecCons c v)) else []
  Complexity.caseBit₀ (v 0) (compressed v) (literal v) = (
  match parseCodeWithPads (v 1).length (v 2).length (v 0) with
  | none => []
  | some (tag, m, n, a, s, _k, payload) =>
    if tag && (n > (v 1).length || 2^a > (v 2).length) then []
    else if tag then
      true :: Complexity.Cobham.encodeVec
        ![List.replicate m false,List.replicate n false,
          List.replicate a false,List.replicate s false,payload]
    else false :: payload) := by
  intro grid finish stageK stageS stageA stageN compressed literalFinish literal
  have rest_le (w : Word) (j : ℕ) (c : Word) (h : parseGamma w = some (j, c)) :
      c.length ≤ w.length := by
    unfold parseGamma at h
    dsimp only at h
    split at h
    · have he := congrArg Prod.snd (Option.some.inj h)
      dsimp only at he
      rw [← he]
      simp only [List.length_drop]
      omega
    · simp at h
  cases hc : v 0 with
  | nil => simp [hc, parseCodeWithPads, literal, parseGamma, Complexity.caseBit₀]
  | cons tag code =>
    cases hm : parseGamma code with
    | none =>
      cases tag <;> simp [hc, hm, parseCodeWithPads, literal, compressed,
        Complexity.caseBit₀]
    | some p =>
      rcases p with ⟨m, c₁⟩
      cases tag with
      | false =>
        have hrest := rest_le code m c₁ hm
        by_cases hlen : c₁.length = m
        · have hcap : m ≤ code.length + 1 := by omega
          simp [hc, hm, hlen, hcap, parseCodeWithPads, literal, literalFinish,
            Complexity.caseBit₀]
        · simp [hc, hm, hlen, parseCodeWithPads, literal, literalFinish,
            Complexity.caseBit₀]
      | true =>
        cases hn : parseGamma c₁ with
        | none => simp [hc, hm, hn, parseCodeWithPads, compressed, stageN,
            Complexity.caseBit₀]
        | some p =>
          rcases p with ⟨n,c₂⟩
          cases ha : parseGamma c₂ with
          | none => simp [hc, hm, hn, ha, parseCodeWithPads, compressed, stageN,
              stageA, Complexity.caseBit₀]
          | some p =>
            rcases p with ⟨a,c₃⟩
            cases hs : parseGamma c₃ with
            | none =>
              simp only [Complexity.caseBit₀, Fin.isValue, List.length_tail, cond_eq_ite,
                Matrix.cons_val, Matrix.cons_val_zero, List.length_replicate,
                Matrix.cons_val_one, hc, List.tail_cons, hm, hn, ha, hs, ite_self,
                ↓reduceIte, parseCodeWithPads, List.head?_cons, List.drop_succ_cons,
                List.drop_zero, Bool.not_eq_eq_eq_not, Bool.not_true, Prod.mk.eta,
                Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
                Bool.true_eq_false, ite_eq_right_iff, compressed, stageN, stageA, stageS,
                grid]
              intro _ _ _
              split <;> rfl
            | some p =>
              rcases p with ⟨s,c₄⟩
              cases hk : parseGamma c₄ with
              | none =>
                simp only [Complexity.caseBit₀, Fin.isValue, List.length_tail,
                  Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, cond_eq_ite,
                  List.length_replicate, hc, List.tail_cons, hm, hn, ha, hs, hk, ite_self,
                  ↓reduceIte, parseCodeWithPads, List.head?_cons, List.drop_succ_cons,
                  List.drop_zero, Bool.not_eq_eq_eq_not, Bool.not_true, Prod.mk.eta,
                  Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
                  Bool.true_eq_false, ite_eq_right_iff, compressed, stageN, stageA, stageS,
                  grid, stageK]
                intro _ _ _
                split <;> rfl
              | some p =>
                rcases p with ⟨k,payload⟩
                by_cases hvalid : 0 < n ∧ n ≤ (v 1).length ∧ 2 ≤ a ∧
                    a ≤ Nat.log2 (v 2).length ∧ m ≤ n ∧
                    s < (codingParams n a).M ∧ k ≤ m ∧ payload.length = k
                · obtain ⟨hpos, hncap, ha₂, hap, hmn, hshift, hkm, hlen⟩ := hvalid
                  have hmcap : m ≤ (v 1).length := hmn.trans hncap
                  have hacap : a ≤ (v 2).length := hap.trans (Nat.log2_le_self _)
                  have hscap : s ≤ (codingParams n a).M := hshift.le
                  have hpnonzero : (v 2).length ≠ 0 := by
                    intro hz
                    simp [hz] at hap
                    omega
                  have hp : 2^a ≤ (v 2).length := (Nat.le_log2 hpnonzero).mp hap
                  simp [hc, hm, hn, ha, hs, hk, parseCodeWithPads, compressed,
                    stageN, stageA, stageS, stageK, finish, grid, hpos, hncap,
                    ha₂, hap, hmn, hshift, hkm, hlen, hmcap, hacap, hscap,
                    show ¬ n > (v 1).length by omega,
                    show ¬ 2^a > (v 2).length by omega, Complexity.caseBit₀]
                · by_cases hresource : 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 2).length
                  · have hguard : ¬ (m ≤ (v 1).length ∧ n ≤ (v 1).length ∧
                        a ≤ (v 2).length ∧ s ≤ (codingParams n a).M ∧
                        k ≤ m ∧ m ≤ n ∧ s < (codingParams n a).M ∧
                        payload.length = k) := by
                      intro ⟨_, hncap, _, _, hkm, hmn, hshift, hlen⟩
                      exact hvalid ⟨hresource.1, hncap, hresource.2.1,
                        hresource.2.2, hmn, hshift, hkm, hlen⟩
                    have hchecks : ¬ (n ≤ (v 1).length ∧ m ≤ n ∧
                        s < (codingParams n a).M ∧ k ≤ m ∧ payload.length = k) := by tauto
                    simp [hc, hm, hn, ha, hs, hk, parseCodeWithPads, compressed,
                      stageN, stageA, stageS, stageK, finish, grid,
                      hresource, hguard, hchecks, Complexity.caseBit₀,
                      ← ite_and, and_assoc]
                  · have hbad : ¬ (0 < n ∧ n ≤ (v 1).length ∧ 2 ≤ a ∧
                        a ≤ Nat.log2 (v 2).length) := by tauto
                    simp [hc, hm, hn, ha, hs, parseCodeWithPads, compressed,
                      stageN, stageA, stageS, grid, hbad,
                      hresource, Complexity.caseBit₀]

/-- The code-only front end with two physical pads. A successful compressed
parse emits just the four unary numerical headers and the payload; literal
codes retain their payload. Resource rejection precedes unary construction. -/
theorem close_helper_decoder_code_front_FP :
    Complexity.Cobham.FPn (fun v : Fin 3 → Word =>
      match parseCodeWithPads (v 1).length (v 2).length (v 0) with
      | none => []
      | some (tag, m, n, a, s, _k, payload) =>
        if tag && (n > (v 1).length || 2^a > (v 2).length) then []
        else if tag then
          true :: Complexity.Cobham.encodeVec
            ![List.replicate m false,List.replicate n false,
              List.replicate a false,List.replicate s false,payload]
        else false :: payload) := by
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
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    happly (Complexity.Cobham.bit b) hf
  have hiteEq {k : ℕ} {a b x y : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b)
      (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (a v).length = (b v).length then x v else y v) := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.lenEqFlag_mem ha hb)
      hx hy).of_eq ?_
    intro v
    rcases Complexity.Cobham.lenEqFlag_flag (a v) (b v) with h | h
    · simp [h, (Complexity.Cobham.lenEqFlag_eq_true_iff _ _).mp h,
        Complexity.caseBit₀]
    · have hn : ¬ (a v).length = (b v).length := by
        intro hn
        have := (Complexity.Cobham.lenEqFlag_eq_true_iff _ _).mpr hn
        simp [h] at this
      simp [h, hn, Complexity.caseBit₀]
  let grid {r : ℕ} (n a p : Fin r) (v : Fin r → Word) : Word :=
    if 0 < (v n).length ∧ 2 ≤ (v a).length ∧
        (v a).length ≤ Nat.log2 (v p).length then
      true :: List.replicate (codingParams (v n).length (v a).length).M false
    else []
  have hgrid {r : ℕ} (n a p : Fin r) : Complexity.Cobham (grid n a p) :=
    (Complexity.Cobham.comp₃ close_helper_decoder_grid_ruler_Cobham
      (.proj n) (.proj a) (.proj p)).of_eq (fun _ => rfl)
  let finish : (Fin 13 → Word) → Word := fun v =>
    if (v 8).length ≤ (v 6).length then
      if (true :: v 2).length ≤ (grid 6 4 12 v).tail.length then
        if (v 1).length = (v 0).length then
          true :: Complexity.Cobham.encodeVec ![v 8,v 6,v 4,v 2,v 1]
        else []
      else []
    else []
  have hemit : Complexity.Cobham (fun v : Fin 13 → Word =>
      true :: Complexity.Cobham.encodeVec ![v 8,v 6,v 4,v 2,v 1]) := by
    apply hcons true
    exact (Complexity.Cobham.comp Complexity.Cobham.encodeVec_mem
      (gs := ![(fun v => v 8),(fun v => v 6),(fun v => v 4),
        (fun v => v 2),(fun v => v 1)])
      (by intro i; fin_cases i <;> exact Complexity.Cobham.proj _)).of_eq (fun _ => rfl)
  have hfinish : Complexity.Cobham finish :=
    hiteLen (.proj 6) (.proj 8)
      (hiteLen (Complexity.Cobham.tailFn (hgrid 6 4 12)) (hcons true (.proj 2))
        (hiteEq (.proj 1) (.proj 0) hemit .empty) .empty) .empty
  let stageK : (Fin 11 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (k, c) => if k ≤ (v 6).length then
        finish (Matrix.vecCons (List.replicate k false) (Matrix.vecCons c v)) else []
  have hK : Complexity.Cobham stageK :=
    close_helper_decoder_bind_gamma_Cobham _ _ _ (.proj 1) (.proj 6) hfinish
  let stageS : (Fin 9 → Word) → Word := fun v =>
    Complexity.caseBit₀ (grid 2 0 8 v)
      (match parseGamma (v 1) with
       | none => []
       | some (s, c) => if s ≤ (grid 2 0 8 v).tail.length then
           stageK (Matrix.vecCons (List.replicate s false) (Matrix.vecCons c v)) else []) []
  have hS : Complexity.Cobham stageS :=
    Complexity.Cobham.iteFn (hgrid 2 0 8)
      (close_helper_decoder_bind_gamma_Cobham _ _ _ (.proj 1)
        (Complexity.Cobham.tailFn (hgrid 2 0 8)) hK) .empty
  let stageA : (Fin 7 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (a, c) => if a ≤ (v 6).length then
        stageS (Matrix.vecCons (List.replicate a false) (Matrix.vecCons c v)) else []
  have hA : Complexity.Cobham stageA :=
    close_helper_decoder_bind_gamma_Cobham _ _ _ (.proj 1) (.proj 6) hS
  let stageN : (Fin 5 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (n, c) => if n ≤ (v 3).length then
        stageA (Matrix.vecCons (List.replicate n false) (Matrix.vecCons c v)) else []
  have hN : Complexity.Cobham stageN :=
    close_helper_decoder_bind_gamma_Cobham _ _ _ (.proj 1) (.proj 3) hA
  let compressed : (Fin 3 → Word) → Word := fun v =>
    match parseGamma (v 0).tail with
    | none => []
    | some (m, c) => if m ≤ (v 1).length then
        stageN (Matrix.vecCons (List.replicate m false) (Matrix.vecCons c v)) else []
  have hcompressed : Complexity.Cobham compressed :=
    close_helper_decoder_bind_gamma_Cobham _ _ _
      (Complexity.Cobham.tailFn (.proj 0)) (.proj 1) hN
  let literalFinish : (Fin 5 → Word) → Word := fun v =>
    if (v 1).length = (v 0).length then false :: v 1 else []
  have hlitFinish : Complexity.Cobham literalFinish :=
    hiteEq (.proj 1) (.proj 0) (hcons false (.proj 1)) .empty
  let literal : (Fin 3 → Word) → Word := fun v =>
    match parseGamma (v 0).tail with
    | none => []
    | some (m, c) => if m ≤ (v 0).length then
        literalFinish (Matrix.vecCons (List.replicate m false) (Matrix.vecCons c v)) else []
  have hliteral : Complexity.Cobham literal :=
    close_helper_decoder_bind_gamma_Cobham _ _ _
      (Complexity.Cobham.tailFn (.proj 0)) (.proj 0) hlitFinish
  apply Complexity.Cobham.cobham_imp_FPn
  refine (Complexity.Cobham.iteFn (.proj 0) hcompressed hliteral).of_eq ?_
  intro v
  exact close_helper_decoder_front_equation v

/-- The resource front end retains literal payloads and converts validated compressed
headers into unary rulers. No machine evaluation or arithmetic decoding occurs here.
The power pad is retained, so subsequent stages can reject an excessive exponent
before constructing coding parameters. -/
theorem close_helper_decoder_validate_FP :
    (fun w : Word =>
      match paddedFields w with
      | none => []
      | some (program, code, z, coins, n, power, bound) =>
        match parseCodeWithPads n power code with
        | none => []
        | some (tag, m, n', a, s, _k, payload) =>
          if tag && (n' > n || 2^a > power) then []
          else if tag then
            true :: Complexity.Cobham.encodeVec
              ![program, z, coins, List.replicate m false, List.replicate n' false,
                List.replicate a false, List.replicate s false, payload,
                List.replicate power false, List.replicate bound false]
          else false :: payload) ∈ Complexity.FP := by
  classical
  let fields : Word → Word := fun w => match paddedFields w with
    | none => []
    | some (program, code, z, coins, n, power, bound) =>
      true :: Complexity.Cobham.encodeVec
        ![program,code,z,coins,List.replicate n false,
          List.replicate power false,List.replicate bound false]
  have hf : fields ∈ Complexity.FP := close_helper_decoder_fields_FP
  have ht : (fun w => (fields w).tail) ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP (Complexity.Cobham.tailFn
      (Complexity.FP_subset_CobhamFP hf))
  choose get₇ hg₇ hget₇ using (fun i : Fin 7 =>
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj i))
  choose get₅ hg₅ hget₅ using (fun i : Fin 5 =>
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj i))
  let f₇ : Fin 7 → Word → Word := fun i w => get₇ i (fields w).tail
  have h₇ (i : Fin 7) : f₇ i ∈ Complexity.FP := Complexity.mem_FP_comp ht (hg₇ i)
  obtain ⟨front, hfront, front_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec close_helper_decoder_code_front_FP
  let parsed : Word → Word := fun w =>
    front (Complexity.Cobham.encodeVec ![f₇ 1 w,f₇ 4 w,f₇ 5 w])
  have hp : parsed ∈ Complexity.FP := by
    apply Complexity.mem_FP_comp _ hfront
    exact Complexity.Cobham.assembleVec_mem_FP
      ![f₇ 1,f₇ 4,f₇ 5] (by intro i; fin_cases i <;> exact h₇ _)
  have hpt : (fun w => (parsed w).tail) ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP (Complexity.Cobham.tailFn
      (Complexity.FP_subset_CobhamFP hp))
  let f₅ : Fin 5 → Word → Word := fun i w => get₅ i (parsed w).tail
  have h₅ (i : Fin 5) : f₅ i ∈ Complexity.FP := Complexity.mem_FP_comp hpt (hg₅ i)
  let output : Word → Word := fun w => Complexity.Cobham.encodeVec
    ![f₇ 0 w,f₇ 2 w,f₇ 3 w,f₅ 0 w,f₅ 1 w,f₅ 2 w,f₅ 3 w,f₅ 4 w,f₇ 5 w,f₇ 6 w]
  have ho : output ∈ Complexity.FP := by
    exact Complexity.Cobham.assembleVec_mem_FP
      ![f₇ 0,f₇ 2,f₇ 3,f₅ 0,f₅ 1,f₅ 2,f₅ 3,f₅ 4,f₇ 5,f₇ 6]
      (by intro i; fin_cases i <;> first | exact h₇ _ | exact h₅ _)
  have htag : (fun w => true :: output w) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp (Complexity.Cobham.bit true)
      (fun _ : Fin 1 => Complexity.FP_subset_CobhamFP ho)).of_eq (fun _ => rfl)
  have hresult : (fun w => Complexity.caseBit₀ (fields w)
      (Complexity.caseBit₀ (parsed w) (true :: output w) (parsed w)) [])
      ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP (Complexity.Cobham.iteFn
      (Complexity.FP_subset_CobhamFP hf)
      (Complexity.Cobham.iteFn (Complexity.FP_subset_CobhamFP hp) htag
        (Complexity.FP_subset_CobhamFP hp)) .empty)
  convert hresult using 1
  funext w
  cases hw : paddedFields w with
  | none => simp [fields, hw, Complexity.caseBit₀]
  | some fs =>
    rcases fs with ⟨program,code,z,coins,n,power,bound⟩
    have hfield (i : Fin 7) : f₇ i w =
        (![program,code,z,coins,List.replicate n false,
          List.replicate power false,List.replicate bound false] : Fin 7 → Word) i := by
      simp only [f₇, fields, hw, List.tail_cons]
      exact hget₇ i _
    have hparse : parsed w =
        match parseCodeWithPads n power code with
        | none => []
        | some (tag, m, n', a, s, _k, payload) =>
          if tag && (n' > n || 2^a > power) then []
          else if tag then
            true :: Complexity.Cobham.encodeVec
              ![List.replicate m false,List.replicate n' false,
                List.replicate a false,List.replicate s false,payload]
          else false :: payload := by
      change front (Complexity.Cobham.encodeVec ![f₇ 1 w,f₇ 4 w,f₇ 5 w]) = _
      rw [front_eq]
      simp only [hfield, Matrix.cons_val, List.length_replicate]
    cases hc : parseCodeWithPads n power code with
    | none => simp [fields, hw, hparse, hc, Complexity.caseBit₀]
    | some cs =>
      rcases cs with ⟨tag,m,n',a,s,k,payload⟩
      by_cases hguard : (tag && (n' > n || 2^a > power)) = true
      · simp [fields, hw, hparse, hc, hguard, Complexity.caseBit₀]
      · cases tag
        · simp [fields, hw, hparse, hc, Complexity.caseBit₀]
        · have hparsed : parsed w = true :: Complexity.Cobham.encodeVec
              ![List.replicate m false,List.replicate n' false,
                List.replicate a false,List.replicate s false,payload] := by
            simp [hparse, hc, hguard]
          have hpart (i : Fin 5) : f₅ i w =
              (![List.replicate m false,List.replicate n' false,
                List.replicate a false,List.replicate s false,payload] : Fin 5 → Word) i := by
            simp only [f₅, hparsed, List.tail_cons]
            exact hget₅ i _
          simp [fields, hw, hc, hguard, hparsed, Complexity.caseBit₀,
            output, hfield, hpart]

/-- Resource checking and the binary interval base, without sampling or decoding.
The leading bit records whether the check passed; the failed case uses base two.
In the successful case the power pad bounds `2^a` before `codingParams` is used. -/
theorem close_helper_decoder_checked_base_FP :
    Complexity.Cobham.FPn (fun v : Fin 4 → Word =>
      if 0 < (v 1).length ∧ 2 ≤ (v 2).length ∧
          (v 2).length ≤ Nat.log2 (v 3).length ∧ (v 0).length ≤ (v 1).length then
        true :: (codingParams (v 1).length (v 2).length).G.bits
      else false :: (2 : ℕ).bits) := by
  -- Count physical input bits by a bounded ripple-carry recursion.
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
    | cons b x ih => cases b <;> simp [inc_zero, inc_one]; omega
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hinc : inc ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0)
      (Complexity.Cobham.const [true]) (hcons true (.proj 0))
      (hcons false (.proj 1)) (hcons true (.proj 0)) ?_).of_eq ?_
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
    (fun _ : Fin 0 → Word => [])
    (fun v : Fin 2 → Word => inc (v 1))
    (fun v : Fin 2 → Word => inc (v 1)) x Fin.elim0
  have count_nil : count [] = [] := rfl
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
  have count_bits (x : Word) : count x = x.length.bits := by
    induction x with
    | nil => simp [count_nil]
    | cons b x ih => rw [count_cons, ih, inc_bits, List.length_cons]
  have hcount : count ∈ Complexity.CobhamFP := by
    have hstep : Complexity.Cobham (fun v : Fin 2 → Word => inc (v 1)) :=
      (Complexity.Cobham.comp hinc (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
    refine (Complexity.Cobham.boundedRec (n := 0) .empty hstep hstep
      (hcons true (.proj 0)) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact count_length x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  -- Length selection gives a unary ruler for a maximum.
  have select_eq (a b x y : Word) :
      Complexity.caseBit₀ (Complexity.Cobham.lenLeFlag a b) x y =
        if b.length ≤ a.length then x else y := by
    rcases Complexity.Cobham.lenLeFlag_flag a b with h | h
    · have ht := (Complexity.Cobham.lenLeFlag_eq_true_iff a b).mp h
      simp [h, ht, Complexity.caseBit₀]
    · have ht : ¬ b.length ≤ a.length := by
        intro ht
        have := (Complexity.Cobham.lenLeFlag_eq_true_iff a b).mpr ht
        simp [h] at this
      simp [h, ht, Complexity.caseBit₀]
  have hiteLen {k : ℕ} {a b x y : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b)
      (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (b v).length ≤ (a v).length then x v else y v) :=
    (Complexity.Cobham.iteFn (Complexity.Cobham.lenLeFlag_mem ha hb) hx hy).of_eq
      (fun v => select_eq _ _ _ _)
  have hmax {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => if (a v).length ≤ (b v).length then b v else a v) :=
    hiteLen hb ha hb ha
  have max_length (a b : Word) :
      (if a.length ≤ b.length then b else a).length = max a.length b.length := by
    split
    · rename_i h
      exact (max_eq_right h).symm
    · rename_i h
      exact (max_eq_left (Nat.le_of_not_ge h)).symm
  have max4_length (w : Word) :
      (if 4 ≤ w.length then w else [false, false, false, false]).length =
        max 4 w.length := by
    simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using
      max_length [false, false, false, false] w
  -- The ceiling logarithm is the size of the predecessor, including zero.
  have pred_size (x : ℕ) : (x - 1).bits.length = Nat.clog 2 x := by
    by_cases hx : x = 0
    · subst x
      simp
    · apply eq_of_forall_ge_iff
      intro k
      rw [Nat.size_eq_bits_len, Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
      omega
  have next_eq (x : ℕ) : nextPower x = 2 ^ Nat.clog 2 x := by
    rw [← pred_size]
    by_cases hx : x ≤ 1
    · simp [nextPower, hx, show x - 1 = 0 by omega]
    · rw [nextPower, ite_eq_right hx, Nat.size_eq_bits_len,
        Nat.size_eq_log_two_add_one (by omega : x - 1 ≠ 0), Nat.log2_eq_log_two]
  have clog_max (x y : ℕ) :
      Nat.clog 2 (max x y) = max (Nat.clog 2 x) (Nat.clog 2 y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (Nat.clog_mono_right 2 h)]
    · rw [max_eq_left h, max_eq_left (Nat.clog_mono_right 2 h)]
  let fourN : (Fin 4 → Word) → Word := fun v => (v 1 ++ v 1) ++ (v 1 ++ v 1)
  let eN : (Fin 4 → Word) → Word := fun v => count (fourN v).tail
  let eA : (Fin 4 → Word) → Word := fun v => false :: false :: v 2
  let e : (Fin 4 → Word) → Word := fun v =>
    let mid := if (eN v).length ≤ (eA v).length then eA v else eN v
    if 4 ≤ mid.length then mid else [false, false, false, false]
  have hfourN : Complexity.Cobham fourN :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn (.proj 1) (.proj 1))
      (Complexity.Cobham.appendFn (.proj 1) (.proj 1))
  have heN : Complexity.Cobham eN := happly hcount (Complexity.Cobham.tailFn hfourN)
  have heA : Complexity.Cobham eA := hcons false (hcons false (.proj 2))
  have he : Complexity.Cobham e :=
    hmax (Complexity.Cobham.const [false, false, false, false]) (hmax heN heA)
  have e_length (v : Fin 4 → Word) :
      (e v).length = max 4 (max (Nat.clog 2 (4 * (v 1).length)) ((v 2).length + 2)) := by
    dsimp [e]
    rw [max4_length, max_length]
    simp only [eN, eA, count_bits, fourN, List.length_tail, List.length_append,
      List.length_cons, List.length_cons, pred_size]
    congr 2
    congr 1
    omega
  let base : (Fin 4 → Word) → Word := fun v =>
    (List.replicate (e v).length false ++ List.replicate (e v).length false) ++
      [false, false, true]
  have hbase : Complexity.Cobham base :=
    Complexity.Cobham.appendFn
      (Complexity.Cobham.appendFn (Complexity.Cobham.zeroBlockFn he)
        (Complexity.Cobham.zeroBlockFn he)) (Complexity.Cobham.const [false, false, true])
  have pow_bits (k : ℕ) : (2 ^ k).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_comm, Nat.bit0_bits _ (by positivity), ih]
      simp [List.replicate_succ]
  have base_eq (v : Fin 4 → Word) : base v =
      (codingParams (v 1).length (v 2).length).G.bits := by
    have hfour : 4 * 2 ^ (v 2).length = 2 ^ ((v 2).length + 2) := by
      rw [pow_add]
      ring
    have hR : (codingParams (v 1).length (v 2).length).R = 2 ^ (e v).length := by
      change nextPower (max 16 (max (4 * (v 1).length) (4 * 2 ^ (v 2).length))) = _
      rw [next_eq, clog_max, clog_max, hfour, Nat.clog_pow 2 _ (by decide), e_length]
      congr 2
    have hG : (codingParams (v 1).length (v 2).length).G = 2 ^ ((e v).length * 2 + 2) := by
      change 4 * (codingParams (v 1).length (v 2).length).R ^ 2 = _
      rw [hR, ← pow_mul, pow_add]
      ring
    rw [hG, pow_bits]
    dsimp [base]
    rw [show (e v).length * 2 + 2 = (e v).length + (e v).length + 2 by omega,
      List.replicate_add, List.replicate_add]
    simp only [List.append_assoc, List.replicate_succ, List.replicate_zero,
      List.cons_append, List.nil_append]
  have log_length (x : Word) : (count x).tail.length = Nat.log2 x.length := by
    rw [count_bits, List.length_tail]
    by_cases hx : x.length = 0
    · simp [hx]
    · rw [Nat.size_eq_bits_len, Nat.size_eq_log_two_add_one hx, Nat.log2_eq_log_two]
      omega
  have hlog : Complexity.Cobham (fun v : Fin 4 → Word => (count (v 3)).tail) :=
    Complexity.Cobham.tailFn (happly hcount (.proj 3))
  have hsuccess : Complexity.Cobham (fun v : Fin 4 → Word =>
      true :: (codingParams (v 1).length (v 2).length).G.bits) :=
    (hcons true hbase).of_eq (fun v => congrArg (List.cons true) (base_eq v))
  have hfail : Complexity.Cobham (fun _ : Fin 4 → Word => false :: (2 : ℕ).bits) :=
    Complexity.Cobham.const _
  have hout := hiteLen (.proj 1) (Complexity.Cobham.const [false])
    (hiteLen (.proj 2) (Complexity.Cobham.const [false, false])
      (hiteLen hlog (.proj 2) (hiteLen (.proj 1) (.proj 0) hsuccess hfail) hfail) hfail)
    hfail
  apply Complexity.Cobham.cobham_imp_FPn
  refine hout.of_eq ?_
  intro v
  simp only [log_length, List.length_cons, List.length_nil, Nat.reduceAdd,
    show (1 ≤ (v 1).length) ↔ 0 < (v 1).length by omega, ite_and]

/-- Doubling with a physical cap gives a bounded unary power. -/
theorem close_helper_decoder_capped_power_Cobham :
    Complexity.Cobham (fun v : Fin 2 → Word =>
      List.replicate (min (2^(v 0).length) (v 1).length) false) := by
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
  exact hpower.of_eq (fun v => power_eq (v 0) (v 1))

/-- The next power of a physical word length is a unary Cobham ruler. -/
theorem close_helper_decoder_next_power_Cobham :
    (fun w : Word => List.replicate (nextPower w.length) false) ∈
      Complexity.CobhamFP := by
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
  let power : Word → Word → Word := fun x cap =>
    List.replicate (min (2^x.length) cap.length) false
  have power_eq (x cap : Word) : power x cap =
      List.replicate (min (2^x.length) cap.length) false := rfl
  have hpower : Complexity.Cobham (fun v : Fin 2 → Word => power (v 0) (v 1)) :=
    close_helper_decoder_capped_power_Cobham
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
    simp [gamma, List.append_assoc]
  let exponent : Word → Word := fun w => true :: (gamma w.tail.tail.length).takeWhile id
  let next : Word → Word := fun w =>
    if w.length ≤ 1 then [false] else power (exponent w) (w ++ w)
  have he : exponent ∈ Complexity.CobhamFP :=
    hcons true (happly hrun (happly
      (Complexity.FP_subset_CobhamFP close_helper_gammaLength_FP)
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
  exact hnext.of_eq (fun v => next_eq (v 0))

/-- The fixed polynomial in the two unary coding rulers uses only smash. -/
theorem close_helper_decoder_sample_polynomial_Cobham :
    Complexity.Cobham (fun v : Fin 2 → Word =>
      List.replicate ((32 * (v 0).length * (v 1).length ^ 3) ^ 3) false) := by
  let kernel : (Fin 2 → Word) → Word := fun v =>
    Complexity.smash (Complexity.smash (List.replicate 32 false) (v 0))
      (Complexity.smash (v 1) (Complexity.smash (v 1) (v 1)))
  have hsquare : Complexity.Cobham (fun v : Fin 2 → Word =>
      Complexity.smash (v 1) (v 1)) :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash (.proj 1) (.proj 1)
  have hcube : Complexity.Cobham (fun v : Fin 2 → Word =>
      Complexity.smash (v 1) (Complexity.smash (v 1) (v 1))) :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash (.proj 1) hsquare
  have hscale : Complexity.Cobham (fun v : Fin 2 → Word =>
      Complexity.smash (List.replicate 32 false) (v 0)) :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash
      (Complexity.Cobham.const (List.replicate 32 false)) (.proj 0)
  have hk : Complexity.Cobham kernel :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash hscale hcube
  have hk2 : Complexity.Cobham (fun v => Complexity.smash (kernel v) (kernel v)) :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash hk hk
  refine (Complexity.Cobham.zeroBlockFn
    (Complexity.Cobham.comp₂ Complexity.Cobham.smash hk hk2)).of_eq ?_
  intro v
  change List.replicate
    (Complexity.smash (kernel v) (Complexity.smash (kernel v) (kernel v))).length
    false = _
  simp only [kernel, Complexity.smash_length, List.length_replicate]
  congr 1
  ring

/-- A unary sample ruler. Capped doubling checks the power pad before the
polynomial products defining the sample count are constructed. -/
theorem close_helper_decoder_sample_ruler_Cobham :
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
  let power : Word → Word → Word := fun x cap =>
    List.replicate (min (2^x.length) cap.length) false
  have power_eq (x cap : Word) : power x cap =
      List.replicate (min (2^x.length) cap.length) false := rfl
  have hpower : Complexity.Cobham (fun v : Fin 2 → Word => power (v 0) (v 1)) :=
    close_helper_decoder_capped_power_Cobham
  let next : Word → Word := fun w => List.replicate (nextPower w.length) false
  have hnext : next ∈ Complexity.CobhamFP := close_helper_decoder_next_power_Cobham
  have next_eq (w : Word) : next w = List.replicate (nextPower w.length) false := rfl
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    happly (Complexity.Cobham.bit b) hf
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
  let grid : (Fin 3 → Word) → Word := fun v =>
    List.replicate ((32 * (ell v).length * (r v).length ^ 3) ^ 3) false
  have hgrid : Complexity.Cobham grid :=
    Complexity.Cobham.comp₂ close_helper_decoder_sample_polynomial_Cobham hell hr
  have hresult := hiteLen (.proj 0) (Complexity.Cobham.const [false])
    (hiteLen (.proj 1) (Complexity.Cobham.const [false, false])
      (hiteLen (.proj 2) hp (hcons true hgrid) .empty) .empty) .empty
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
    have geq : grid v =
        List.replicate (codingParams (v 0).length (v 1).length).S false := by
      have hn4 : (fourN v).length = 4*(v 0).length := by
        simp only [fourN, List.length_append]
        omega
      have hp4 : (fourP v).length = 4*2^(v 1).length := by
        simp only [fourP, List.length_append, peq]
        omega
      simp only [grid, ell, r, next_eq, select_length, hn4, hp4,
        List.length_replicate, codingParams]
    simp [h, geq]
  · simp [h]

/-- Count a Boolean predicate over a unary range by limited recursion. The
predicate receives a canonical unary index and the unchanged parameters. -/
theorem close_helper_decoder_filter_count_Cobham {k : ℕ}
    (test : (Fin (k + 1) → Word) → Bool)
    (ruler : (Fin k → Word) → Word)
    (htest : Complexity.Cobham (fun v => [test v]))
    (hruler : Complexity.Cobham ruler) :
    Complexity.Cobham (fun v =>
      ((List.range (ruler v).length).filter fun j =>
        test (Fin.cons (List.replicate j false) v)).length.bits) := by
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
    | cons b x ih => cases b <;> simp [inc_zero, inc_one]; omega
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hinc : inc ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0)
      (Complexity.Cobham.const [true]) (hcons true (.proj 0))
      (hcons false (.proj 1)) (hcons true (.proj 0)) ?_).of_eq ?_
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
  let step : (Fin (k+2) → Word) → Word := fun w =>
    if test (Fin.cons (List.replicate (w 0).length false) (Fin.tail (Fin.tail w)))
      then inc (w 1) else w 1
  let run : Word → (Fin k → Word) → Word :=
    Complexity.recNotation (fun _ => []) step step
  have run_nil (v : Fin k → Word) : run [] v = [] := rfl
  have run_cons (b : Bool) (x : Word) (v : Fin k → Word) :
      run (b :: x) v =
        if test (Fin.cons (List.replicate x.length false) v)
          then inc (run x v) else run x v := by
    cases b <;> rfl
  have run_length (x : Word) (v : Fin k → Word) :
      (run x v).length ≤ x.length + 1 := by
    induction x with
    | nil => simp [run_nil]
    | cons b x ih =>
      rw [run_cons]
      split
      · have := inc_length (run x v)
        simp only [List.length_cons]
        omega
      · simpa only [List.length_cons] using ih.trans (by omega)
  have run_eq (x : Word) (v : Fin k → Word) : run x v =
      ((List.range x.length).filter fun j =>
        test (Fin.cons (List.replicate j false) v)).length.bits := by
    induction x with
    | nil => simp [run_nil]
    | cons b x ih =>
      rw [run_cons, ih]
      simp only [List.length_cons, List.range_succ, List.filter_append,
        List.length_append]
      split <;> simp_all
  have htestStep : Complexity.Cobham (fun w : Fin (k+2) → Word =>
      [test (Fin.cons (List.replicate (w 0).length false)
        (Fin.tail (Fin.tail w)))]) := by
    refine (Complexity.Cobham.comp (gs := fun i w => Fin.cases
      (List.replicate (w 0).length false) (fun j => w j.succ.succ) i)
      htest (fun i => Fin.cases (Complexity.Cobham.zeroBlockFn (.proj 0))
        (fun j => Complexity.Cobham.proj j.succ.succ) i)).of_eq ?_
    intro w
    rfl
  have hstep : Complexity.Cobham step :=
    (Complexity.Cobham.iteFn htestStep
      ((Complexity.Cobham.comp hinc (fun _ : Fin 1 => .proj 1)).of_eq
        (fun _ => rfl)) (.proj 1)).of_eq (fun w => by
          simp only [step, Complexity.caseBit₀]
          cases test (Fin.cons (List.replicate (w 0).length false)
            (Fin.tail (Fin.tail w))) <;> rfl)
  have hrun : Complexity.Cobham (fun w : Fin (k+1) → Word =>
      run (w 0) (Fin.tail w)) :=
    Complexity.Cobham.boundedRec .empty hstep hstep (hcons false (.proj 0))
      (fun x v => run_length x v)
  refine (Complexity.Cobham.comp (gs := fun i v =>
    Fin.cases (ruler v) (fun j => v j) i) hrun (fun i => Fin.cases hruler
      (fun j => Complexity.Cobham.proj j) i)).of_eq ?_
  intro v
  exact run_eq (ruler v) v

/-- A word-operation encoding of a single virtual transition, its observation,
and its width growth. This certificate contains no execution loop or smoothing. -/
theorem close_helper_decoder_cfg_step_FP (V : StreamMachine) :
    ∃ pack : StreamCfg → Word, ∃ F observe : Word → Word, ∃ K : ℕ,
      F ∈ Complexity.FP ∧ observe ∈ Complexity.FP ∧
      (∀ (program advice coins : Word) (c : StreamCfg),
        F (Complexity.pair (Complexity.pair program (Complexity.pair advice coins))
          (pack c)) =
        Complexity.pair (Complexity.pair program (Complexity.pair advice coins))
          (pack (stepFrozen V
            ⟨fun i => program[i]?, advice, fun i => coins[i]?.getD false⟩ c))) ∧
      (∀ c : StreamCfg, observe (pack c) =
        [if c.stopped then c.output.headD false else false]) ∧
      (∀ s c, (pack (stepFrozen V s c)).length ≤ (pack c).length + K) := by
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hpair {k : ℕ} {f g : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => Complexity.pair (f v) (g v)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.pairing hf hg).of_eq (fun _ => rfl)
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    happly (Complexity.Cobham.bit b) hf
  have hf := Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP
  have hs := Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP
  have fst_nil : Complexity.pairFst [] = [] := rfl
  have snd_nil : Complexity.pairSnd [] = [] := rfl
  have hempty {k : ℕ} {g x y : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if g v = [] then y v else x v) := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn hg) hx hy).of_eq ?_
    intro v
    cases h : g v with
    | nil => simp [Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
    | cons b bs => cases b <;>
        simp [Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
  have hhead {k : ℕ} {g x y : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (g v).headD false then x v else y v) := by
    refine (Complexity.Cobham.iteFn hg hx hy).of_eq ?_
    intro v
    cases h : g v with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hprepend {k : ℕ} {g x : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) :
      Complexity.Cobham (fun v => (g v).headD false :: x v) := by
    exact (hhead hg (hcons true hx) (hcons false hx)).of_eq (fun v => by
      cases h : (g v).headD false <;> rfl)
  let work : List (Word × Word) → Word := fun ps =>
    ps.foldr (fun p r => Complexity.pair (Complexity.pair p.1 p.2) r) []
  have work_nil : work [] = [] := rfl
  have work_cons (p : Word × Word) (ps : List (Word × Word)) :
      work (p :: ps) = Complexity.pair (Complexity.pair p.1 p.2) (work ps) := rfl
  let pick : ℕ → Word → Word := fun n =>
    Nat.rec Complexity.pairFst (fun _ prev w => prev (Complexity.pairSnd w)) n
  have pick_nil (n : ℕ) : pick n [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [pick, snd_nil] using ih
  have hpick (n : ℕ) {k : ℕ} {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => pick n (g v)) := by
    induction n generalizing g with
    | zero => exact happly hf hg
    | succ n ih => exact ih (happly hs hg)
  have pick_work (n : ℕ) (ps : List (Word × Word)) :
      (Complexity.pairFst (pick n (work ps)), Complexity.pairSnd (pick n (work ps))) =
        ps[n]?.getD ([],[]) := by
    induction n generalizing ps with
    | zero => cases ps <;> simp [pick, work_nil, work_cons, fst_nil, snd_nil]
    | succ n ih =>
      cases ps with
      | nil => simp [work_nil, pick_nil, fst_nil, snd_nil]
      | cons p ps => simpa only [pick, work_cons, Complexity.pairSnd_pair,
          List.getElem?_cons_succ] using ih ps
  let edit : ℕ → (Word → Word) → Word → Word := fun n =>
    Nat.rec (fun f w => if w = [] then [] else
      Complexity.pair (f (Complexity.pairFst w)) (Complexity.pairSnd w))
      (fun _ prev f w => if w = [] then [] else
        Complexity.pair (Complexity.pairFst w) (prev f (Complexity.pairSnd w))) n
  have hedit (n : ℕ) {f : Word → Word} (hh : f ∈ Complexity.CobhamFP)
      {k : ℕ} {g : (Fin k → Word) → Word} (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => edit n f (g v)) := by
    induction n generalizing g with
    | zero => exact hempty hg (hpair (happly hh (happly hf hg)) (happly hs hg)) .empty
    | succ n ih => exact hempty hg (hpair (happly hf hg) (ih (happly hs hg))) .empty
  have pair_ne_nil (x y : Word) : Complexity.pair x y ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [Complexity.pair_length, List.length_nil] at this
    omega
  have edit_work (n : ℕ) (f : Word → Word) (g : (Word × Word) → Word × Word)
      (he : ∀ p, f (Complexity.pair p.1 p.2) = Complexity.pair (g p).1 (g p).2)
      (ps : List (Word × Word)) :
      edit n f (work ps) = work (ps.set n (g (ps[n]?.getD ([],[])))) := by
    induction n generalizing ps with
    | zero => cases ps <;> simp [edit, work_nil, work_cons, pair_ne_nil, he]
    | succ n ih =>
      cases ps with
      | nil => simp [edit, work_nil]
      | cons p ps => simp [edit, work_cons, pair_ne_nil, ih]
  let assemble (q p a r w o stopped : Word) : Word := Complexity.pair q
    (Complexity.pair p (Complexity.pair a (Complexity.pair r
      (Complexity.pair w (Complexity.pair o stopped)))))
  let pack : StreamCfg → Word := fun c => assemble
    (List.replicate c.state false) (List.replicate c.programCursor false)
    (List.replicate c.adviceCursor false) (List.replicate c.coinCursor false)
    (work c.work) c.output [c.stopped]
  have hassemble {k : ℕ} {q p a r w o stopped : (Fin k → Word) → Word}
      (hq : Complexity.Cobham q) (hp : Complexity.Cobham p) (ha : Complexity.Cobham a)
      (hr : Complexity.Cobham r) (hw : Complexity.Cobham w) (ho : Complexity.Cobham o)
      (hst : Complexity.Cobham stopped) :
      Complexity.Cobham (fun v => assemble (q v) (p v) (a v) (r v) (w v) (o v) (stopped v)) :=
    hpair hq (hpair hp (hpair ha (hpair hr (hpair hw (hpair ho hst)))))
  let choose (e z o : ℕ) (r x : Word) : Word :=
    match x[r.length]? with
    | none => List.replicate e false
    | some false => List.replicate z false
    | some true => List.replicate o false
  have hchoose {k : ℕ} (e z o : ℕ) {r x : (Fin k → Word) → Word}
      (hr : Complexity.Cobham r) (hx : Complexity.Cobham x) :
      Complexity.Cobham (fun v => choose e z o (r v) (x v)) := by
    refine (hempty (Complexity.Cobham.dropFn hr hx)
      (hhead (Complexity.Cobham.dropFn hr hx)
        (Complexity.Cobham.const (List.replicate o false))
        (Complexity.Cobham.const (List.replicate z false)))
      (Complexity.Cobham.const (List.replicate e false))).of_eq ?_
    intro v
    simp only [choose, ← List.head?_drop]
    cases hd : (x v).drop (r v).length with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  let bitBranch (z o : ℕ) (w : Word) :=
    if w.headD false then List.replicate o false else List.replicate z false
  have hbranch {k : ℕ} (z o : ℕ) {w : (Fin k → Word) → Word}
      (hw : Complexity.Cobham w) : Complexity.Cobham (fun v => bitBranch z o (w v)) :=
    hhead hw (Complexity.Cobham.const _) (Complexity.Cobham.const _)
  let write (b : Bool) : Word → Word := fun w =>
    Complexity.pair (Complexity.pairFst w) (b :: (Complexity.pairSnd w).tail)
  let left : Word → Word := fun w => Complexity.pair (Complexity.pairFst w).tail
    ((Complexity.pairFst w).headD false :: Complexity.pairSnd w)
  let right : Word → Word := fun w => Complexity.pair
    ((Complexity.pairSnd w).headD false :: Complexity.pairFst w) (Complexity.pairSnd w).tail
  have hwrite (b : Bool) : write b ∈ Complexity.CobhamFP :=
    hpair hf (hcons b (Complexity.Cobham.tailFn hs))
  have hleft : left ∈ Complexity.CobhamFP :=
    hpair (Complexity.Cobham.tailFn hf) (hprepend hf hs)
  have hright : right ∈ Complexity.CobhamFP :=
    hpair (hprepend hs hf) (Complexity.Cobham.tailFn hs)
  have write_work (t : ℕ) (b : Bool) (ps : List (Word × Word)) :
      edit t (write b) (work ps) = work (ps.set t
        ((ps[t]?.getD ([],[])).1, b :: (ps[t]?.getD ([],[])).2.tail)) := by
    exact edit_work t (write b) (fun p => (p.1, b :: p.2.tail))
      (fun p => by simp [write]) ps
  have left_work (t : ℕ) (ps : List (Word × Word)) :
      edit t left (work ps) = work (ps.set t
        ((ps[t]?.getD ([],[])).1.tail,
          (ps[t]?.getD ([],[])).1.headD false :: (ps[t]?.getD ([],[])).2)) := by
    exact edit_work t left (fun p => (p.1.tail, p.1.headD false :: p.2))
      (fun p => by simp [left]) ps
  have right_work (t : ℕ) (ps : List (Word × Word)) :
      edit t right (work ps) = work (ps.set t
        ((ps[t]?.getD ([],[])).2.headD false :: (ps[t]?.getD ([],[])).1,
          (ps[t]?.getD ([],[])).2.tail)) := by
    exact edit_work t right (fun p => (p.2.headD false :: p.1, p.2.tail))
      (fun p => by simp [right]) ps
  have pick_right (t : ℕ) (ps : List (Word × Word)) :
      Complexity.pairSnd (pick t (work ps)) = (ps[t]?.getD ([],[])).2 :=
    congrArg Prod.snd (pick_work t ps)
  let applyInstruction : StreamInstruction → (Fin 10 → Word) → Word := fun inst v =>
    match inst with
    | .halt => assemble (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) [true]
    | .jump j => assemble (List.replicate j false) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    | .program e z o => assemble (choose e z o (v 1) (v 7))
        (false :: v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    | .advice e z o => assemble (choose e z o (v 2) (v 8))
        (v 1) (false :: v 2) (v 3) (v 4) (v 5) (v 6)
    | .coin z o => assemble (bitBranch z o ((v 9).drop (v 3).length))
        (v 1) (v 2) (false :: v 3) (v 4) (v 5) (v 6)
    | .readWork t z o => assemble (bitBranch z o (Complexity.pairSnd (pick t (v 4))))
        (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    | .writeWork t b j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (edit t (write b) (v 4)) (v 5) (v 6)
    | .left t j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (edit t left (v 4)) (v 5) (v 6)
    | .right t j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (edit t right (v 4)) (v 5) (v 6)
    | .emit b j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (v 4) (v 5 ++ [b]) (v 6)
  have hinst (inst : StreamInstruction) : Complexity.Cobham (applyInstruction inst) := by
    cases inst with
    | halt =>
      exact hassemble (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.const _)
    | jump j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | program e z o =>
      exact hassemble (hchoose e z o (.proj 1) (.proj 7))
        (hcons false (.proj 1)) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | advice e z o =>
      exact hassemble (hchoose e z o (.proj 2) (.proj 8))
        (.proj 1) (hcons false (.proj 2)) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | coin z o =>
      exact hassemble (hbranch z o (Complexity.Cobham.dropFn (.proj 3) (.proj 9)))
        (.proj 1) (.proj 2) (hcons false (.proj 3)) (.proj 4) (.proj 5) (.proj 6)
    | readWork t z o =>
      exact hassemble (hbranch z o (happly hs (hpick t (.proj 4))))
        (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | writeWork t b j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3)
        (hedit t (hwrite b) (.proj 4)) (.proj 5) (.proj 6)
    | left t j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3)
        (hedit t hleft (.proj 4)) (.proj 5) (.proj 6)
    | right t j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3)
        (hedit t hright (.proj 4)) (.proj 5) (.proj 6)
    | emit b j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3) (.proj 4)
        (Complexity.Cobham.appendFn (.proj 5) (.const _)) (.proj 6)
  let route : List StreamInstruction → Word → (Fin 10 → Word) → Word := fun tab =>
    tab.foldr (fun inst next q v => if q = [] then applyInstruction inst v
      else next q.tail v) (fun _ v => applyInstruction .halt v)
  have hroute (tab : List StreamInstruction) {q : (Fin 10 → Word) → Word}
      (hq : Complexity.Cobham q) : Complexity.Cobham (fun v => route tab (q v) v) := by
    induction tab generalizing q with
    | nil => exact hinst .halt
    | cons inst tab ih => exact hempty hq (ih (Complexity.Cobham.tailFn hq)) (hinst inst)
  have route_eq (tab : List StreamInstruction) (n : ℕ) (v : Fin 10 → Word) :
      route tab (List.replicate n false) v = applyInstruction (tab[n]?.getD .halt) v := by
    induction tab generalizing n with
    | nil => simp [route]
    | cons inst tab ih => cases n <;> simp [route, List.replicate_succ, ih]
  let peel : ℕ → Word → Word := fun n =>
    Nat.rec id (fun _ prev w => prev (Complexity.pairSnd w)) n
  have peel_zero (w : Word) : peel 0 w = w := rfl
  have peel_succ (n : ℕ) (w : Word) : peel (n+1) w = peel n (Complexity.pairSnd w) := rfl
  have hpeel (n : ℕ) {k : ℕ} {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => peel n (g v)) := by
    induction n generalizing g with
    | zero => exact hg
    | succ n ih => exact ih (happly hs hg)
  let fields : Fin 10 → Word → Word := ![
    (fun w => Complexity.pairFst (peel 0 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 1 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 2 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 3 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 4 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 5 (Complexity.pairSnd w))),
    (fun w => peel 6 (Complexity.pairSnd w)),
    (fun w => Complexity.pairFst (Complexity.pairFst w)),
    (fun w => Complexity.pairFst (Complexity.pairSnd (Complexity.pairFst w))),
    (fun w => Complexity.pairSnd (Complexity.pairSnd (Complexity.pairFst w)))]
  have hfields (i : Fin 10) : (fields i) ∈ Complexity.CobhamFP := by
    fin_cases i
    · exact (happly hf (hpeel 0 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 1 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 2 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 3 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 4 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 5 hs)).of_eq (fun _ => rfl)
    · exact (hpeel 6 hs).of_eq (fun _ => rfl)
    · exact (happly hf hf).of_eq (fun _ => rfl)
    · exact (happly hf (happly hs hf)).of_eq (fun _ => rfl)
    · exact (happly hs (happly hs hf)).of_eq (fun _ => rfl)
  let update : Word → Word := fun w =>
    if (fields 6 w).headD false then Complexity.pairSnd w
    else route V.table (fields 0 w) (fun i => fields i w)
  have hupdate : update ∈ Complexity.CobhamFP := by
    have hu := Complexity.Cobham.comp (hroute V.table (.proj 0)) hfields
    exact hhead (hfields 6) hs hu
  let F : Word → Word := fun w => Complexity.pair (Complexity.pairFst w) (update w)
  have hF : F ∈ Complexity.FP := Complexity.CobhamFP_subset_FP (hpair hf hupdate)
  have update_eq (program advice coins : Word) (c : StreamCfg) :
      update (Complexity.pair (Complexity.pair program (Complexity.pair advice coins)) (pack c)) =
        pack (stepFrozen V ⟨fun i => program[i]?, advice, fun i => coins[i]?.getD false⟩ c) := by
    let w := Complexity.pair (Complexity.pair program (Complexity.pair advice coins)) (pack c)
    let v : Fin 10 → Word := ![List.replicate c.state false,
      List.replicate c.programCursor false, List.replicate c.adviceCursor false,
      List.replicate c.coinCursor false, work c.work, c.output, [c.stopped],
      program, advice, coins]
    have hv : (fun i => fields i w) = v := by
      funext i
      fin_cases i <;> simp [fields, w, pack, assemble, peel_succ, peel_zero, v]
    have h0 : fields 0 w = List.replicate c.state false := congrFun hv 0
    have h6 : fields 6 w = [c.stopped] := congrFun hv 6
    change update w = _
    simp only [update, h6, List.headD_cons]
    by_cases hstop : c.stopped = true
    · simp only [hstop, ite_true, w, Complexity.pairSnd_pair, stepFrozen]
    · rw [ite_eq_right hstop, hv, h0, route_eq]
      unfold stepFrozen
      rw [ite_eq_right hstop]
      cases inst : V.table[c.state]?.getD .halt <;>
        simp only [applyInstruction, v, Matrix.cons_val, List.length_replicate, pack, assemble]
      all_goals first
        | (simp only [choose, streamBranch, List.length_replicate];
            split <;> simp_all [List.replicate_succ])
        | (simp only [bitBranch, List.headD_eq_head?_getD, List.head?_drop];
            split <;> simp [List.replicate_succ])
        | (rw [write_work]; simp [List.drop_one])
        | (rw [left_work]; simp [List.drop_one])
        | (rw [right_work]; simp [List.drop_one])
        | (rw [pick_right]; simp only [bitBranch]; split <;> simp)
  let observe : Word → Word := fun w => if (peel 6 w).headD false then
    [(Complexity.pairFst (peel 5 w)).headD false] else [false]
  have hobserve : observe ∈ Complexity.FP := by
    apply Complexity.CobhamFP_subset_FP
    have hbit : Complexity.Cobham (fun v : Fin 1 → Word =>
        [(Complexity.pairFst (peel 5 (v 0))).headD false]) :=
      (hhead (happly hf (hpeel 5 (.proj 0))) (.const [true]) (.const [false])).of_eq
        (fun v => by cases (Complexity.pairFst (peel 5 (v 0))).headD false <;> rfl)
    exact hhead (hpeel 6 (.proj 0)) hbit (.const [false])
  have observe_eq (c : StreamCfg) : observe (pack c) =
      [if c.stopped then c.output.headD false else false] := by
    simp only [observe, pack, assemble, peel_succ, peel_zero, Complexity.pairFst_pair,
      Complexity.pairSnd_pair, List.headD_cons]
    cases c.stopped <;> rfl
  let weight : StreamInstruction → ℕ := fun inst => match inst with
    | .halt => 0
    | .jump j | .writeWork _ _ j | .left _ j | .right _ j | .emit _ j => j
    | .program e z o | .advice e z o => e+z+o
    | .coin z o | .readWork _ z o => z+o
  let B := (V.table.map weight).sum
  let K := 2*B + 12
  have work_set (ps : List (Word × Word)) (t : ℕ) (p : Word × Word)
      (hp : 4*p.1.length + 2*p.2.length ≤
        4*(ps[t]?.getD ([],[])).1.length + 2*(ps[t]?.getD ([],[])).2.length + 4) :
      (work (ps.set t p)).length ≤ (work ps).length + 4 := by
    induction ps generalizing t with
    | nil => simp [work_nil]
    | cons q ps ih =>
      cases t with
      | zero =>
        simp only [List.set_cons_zero, work_cons, Complexity.pair_length,
          List.getElem?_cons_zero, Option.getD_some] at hp ⊢
        omega
      | succ t =>
        have ht := ih t (by simpa using hp)
        simp only [List.set_cons_succ, work_cons, Complexity.pair_length]
        omega
  have growth (s : StreamInputs) (c : StreamCfg) :
      (pack (stepFrozen V s c)).length ≤ (pack c).length + K := by
    have hw : weight (V.table[c.state]?.getD .halt) ≤ B := by
      cases h : V.table[c.state]? with
      | none => simp [weight]
      | some inst =>
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨inst, List.mem_of_getElem? h, rfl⟩)
    have hsize (c : StreamCfg) : (pack c).length =
        2*c.state + 2*c.programCursor + 2*c.adviceCursor + 2*c.coinCursor +
          2*(work c.work).length + 2*c.output.length + 13 := by
      simp [pack, assemble, Complexity.pair_length]
      omega
    have hwrite_size (t : ℕ) (b : Bool) := work_set c.work t
      ((c.work[t]?.getD ([],[])).1, b :: (c.work[t]?.getD ([],[])).2.drop 1)
      (by simp only [List.length_cons, List.length_drop]; omega)
    have hleft_size (t : ℕ) := work_set c.work t
      ((c.work[t]?.getD ([],[])).1.drop 1,
        (c.work[t]?.getD ([],[])).1.headD false :: (c.work[t]?.getD ([],[])).2)
      (by simp only [List.length_cons, List.length_drop]; omega)
    have hright_size (t : ℕ) := work_set c.work t
      ((c.work[t]?.getD ([],[])).2.headD false :: (c.work[t]?.getD ([],[])).1,
        (c.work[t]?.getD ([],[])).2.drop 1)
      (by simp only [List.length_cons, List.length_drop]; omega)
    unfold stepFrozen
    split
    · simp
    · cases hi : V.table[c.state]?.getD .halt <;>
        simp only [hi, weight] at hw
      all_goals simp only [hsize, List.length_append, List.length_singleton]
      all_goals change _ ≤ _ + (2*B + 12)
      all_goals first
        | omega
        | (unfold streamBranch; split <;> omega)
        | (split <;> omega)
        | (rename_i t b j; have := hwrite_size t b; omega)
        | (rename_i t j; have := hleft_size t; omega)
        | (rename_i t j; have := hright_size t; omega)
  refine ⟨pack, F, observe, K, hF, hobserve, ?_, observe_eq, growth⟩
  intro program advice coins c
  simp only [F, Complexity.pairFst_pair, update_eq]

private theorem cobham_of_exists_mem_FP_encodeVec {n : ℕ}
    {f : (Fin n → List Bool) → List Bool}
    (h : ∃ g, g ∈ Complexity.FP ∧ ∀ v, g (Complexity.Cobham.encodeVec v) = f v) :
    Complexity.Cobham f := by
  obtain ⟨g, hg, hgf⟩ := h
  have hg' : Complexity.Cobham (fun v : Fin 1 → List Bool => g (v 0)) := hg
  exact (Complexity.Cobham.comp hg' (gs := fun _ : Fin 1 => Complexity.Cobham.encodeVec (n := n))
    (fun _ => Complexity.Cobham.encodeVec_mem)).of_eq fun v => hgf v

/-- One finite smooth sample: the smoothing exponent and virtual execution
budget are physical word lengths, and every missing seed bit is false. -/
theorem close_helper_decoder_smooth_sample_FP (V : StreamMachine)
    (h_boundedIteration_FP : ∀ (F init ruler width : Word → Word)
      (_hF : F ∈ Complexity.FP) (_hinit : init ∈ Complexity.FP)
      (_hruler : ruler ∈ Complexity.FP) (_hwidth : width ∈ Complexity.FP)
      (_hbound : ∀ z, ∀ j ≤ (ruler z).length,
        (F^[j] (init z)).length ≤ (width z).length),
      (fun z => F^[(ruler z).length] (init z)) ∈ Complexity.FP) :
    Complexity.Cobham.FPn (fun v : Fin 5 → Word =>
      [numericSmooth V (v 0) (v 3).length (v 4).length (v 1)
        (fun i => (v 2)[i]?.getD false)]) := by
  obtain ⟨pack, F, observe, K, hF, hobserve, step_eq, observe_eq, hK⟩ :=
    close_helper_decoder_cfg_step_FP V
  obtain ⟨program, hp, program_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (0 : Fin 4))
  obtain ⟨advice, ha, advice_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (1 : Fin 4))
  obtain ⟨coins, hc, coins_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (2 : Fin 4))
  obtain ⟨ruler, hr, ruler_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (3 : Fin 4))
  let inputs : Word → StreamInputs := fun z =>
    ⟨fun i => (program z)[i]?, advice z, fun i => (coins z)[i]?.getD false⟩
  let params : Word → Word := fun z =>
    Complexity.pair (program z) (Complexity.pair (advice z) (coins z))
  let init : Word → Word := fun z =>
    Complexity.pair (params z) (pack (initialCfg V false))
  let width : Word → Word := fun z => Complexity.pair (params z)
    (List.replicate ((pack (initialCfg V false)).length) false ++
      List.replicate (K * (ruler z).length) false)
  have hparams : params ∈ Complexity.FP :=
    Complexity.Cobham.pairFn_mem_FP hp (Complexity.Cobham.pairFn_mem_FP ha hc)
  have hinit : init ∈ Complexity.FP :=
    Complexity.Cobham.pairFn_mem_FP hparams (Complexity.constFn_mem_FP _)
  have hwidth : width ∈ Complexity.FP := by
    apply Complexity.Cobham.pairFn_mem_FP hparams
    apply Complexity.Cobham.appendFn_mem_FP (Complexity.constFn_mem_FP _)
    simpa only [List.length_replicate] using
      Complexity.Cobham.mulLenFn_mem_FP
        (Complexity.Cobham.const_replicate_mem_FP K) hr
  have iterate_eq (z : Word) (j : ℕ) : F^[j] (init z) =
      Complexity.pair (params z)
        (pack (streamRun V (inputs z) j (initialCfg V false))) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      exact step_eq (program z) (advice z) (coins z) _
  have run_size (z : Word) (j : ℕ) :
      (pack (streamRun V (inputs z) j (initialCfg V false))).length ≤
        (pack (initialCfg V false)).length + K*j := by
    induction j with
    | zero => simp [streamRun]
    | succ j ih =>
      have hs := hK (inputs z) (streamRun V (inputs z) j (initialCfg V false))
      rw [streamRun_succ]
      calc
        _ ≤ (pack (streamRun V (inputs z) j (initialCfg V false))).length + K := hs
        _ ≤ (pack (initialCfg V false)).length + K*(j+1) := by
          simp only [Nat.mul_add, Nat.mul_one]
          omega
  have hbound : ∀ z, ∀ j ≤ (ruler z).length,
      (F^[j] (init z)).length ≤ (width z).length := by
    intro z j hj
    rw [iterate_eq]
    have hs := run_size z j
    have hm := Nat.mul_le_mul_left K hj
    simp only [width, Complexity.pair_length, List.length_append,
      List.length_replicate]
    omega
  have hrun := h_boundedIteration_FP F init ruler width hF hinit hr hwidth hbound
  have heval : Complexity.Cobham (fun v : Fin 4 → Word =>
      let c := streamRun V
        ⟨fun i => (v 0)[i]?, v 1, fun i => (v 2)[i]?.getD false⟩
        (v 3).length (initialCfg V false)
      [if c.stopped then c.output.headD false else false]) := by
    apply cobham_of_exists_mem_FP_encodeVec
    refine ⟨fun z => observe (Complexity.pairSnd (F^[(ruler z).length] (init z))),
      ?_, ?_⟩
    · exact Complexity.mem_FP_comp
        (Complexity.mem_FP_comp hrun Complexity.Cobham.sndBlock_mem_FP) hobserve
    intro v
    dsimp only
    rw [iterate_eq, Complexity.pairSnd_pair, observe_eq]
    simp only [inputs, program_eq, advice_eq, coins_eq, ruler_eq]
  have hzero (w : Word) (n : ℕ) :
      (List.range n).all (fun i => !(w[i]?.getD false)) = true ↔
        ∀ b ∈ w.take n, b = false := by
    constructor
    · intro h b hb
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hb
      have hin : i < n := lt_of_lt_of_le hi (List.length_take_le n w)
      have hz := List.all_eq_true.mp h i (List.mem_range.mpr hin)
      have hz' : w[i]?.getD false = false := by simpa using hz
      rw [← List.getElem?_take_of_lt hin, List.getElem?_eq_getElem hi,
        Option.getD_some, he] at hz'
      exact hz'
    · intro h
      apply List.all_eq_true.mpr
      intro i hi
      have hin := List.mem_range.mp hi
      rw [← List.getElem?_take_of_lt hin]
      by_cases hw : i < (w.take n).length
      · rw [List.getElem?_eq_getElem hw, Option.getD_some,
          h _ (List.getElem_mem hw)]
        rfl
      · rw [List.getElem?_eq_none (by omega)]
        rfl
  let short : (Fin 5 → Word) → Word := fun v => (v 3).tail
  have hshort : Complexity.Cobham short := Complexity.Cobham.tailFn (.proj 3)
  have htest : Complexity.Cobham (fun v : Fin 5 → Word =>
      Complexity.Cobham.allZeroFlag ((v 2).take (short v).length)) :=
    Complexity.Cobham.allZeroFlag_mem (Complexity.Cobham.takeFn hshort (.proj 2))
  have hbit : Complexity.Cobham (fun v : Fin 5 → Word =>
      [(v 2)[(v 3).length-1]?.getD false]) := by
    refine (Complexity.Cobham.comp₂ Complexity.Cobham.bitAtFn hshort (.proj 2)).of_eq ?_
    intro v
    change Complexity.bitAt (short v) (v 2) = _
    simp only [short, List.length_tail, Complexity.bitAt]
    rw [← List.head?_drop]
    cases (v 2).drop ((v 3).length-1) with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hshift : Complexity.Cobham (fun v : Fin 5 → Word =>
      ((v 2).drop (v 3).length).take (v 4).length) :=
    Complexity.Cobham.takeFn (.proj 4)
      (Complexity.Cobham.dropFn (.proj 3) (.proj 2))
  have htrial := Complexity.Cobham.comp heval
    (gs := ![(fun v : Fin 5 → Word => v 0), (fun v => v 1),
      (fun v => ((v 2).drop (v 3).length).take (v 4).length), (fun v => v 4)])
    (by intro i; fin_cases i
        · exact .proj 0
        · exact .proj 1
        · exact hshift
        · exact .proj 4)
  apply Complexity.Cobham.cobham_imp_FPn
  refine (Complexity.Cobham.iteFn htest hbit htrial).of_eq ?_
  intro v
  have hprefix :
      Complexity.Cobham.allZeroFlag ((v 2).take ((v 3).length-1)) = [true] ↔
        (List.range ((v 3).length-1)).all
          (fun i => !((v 2)[i]?.getD false)) = true := by
    rw [Complexity.Cobham.allZeroFlag_eq_true_iff, hzero]
  have hseed (i : ℕ) :
      seedStream (fun j : Fin (v 4).length =>
        (v 2)[(v 3).length+j.val]?.getD false) i =
        (((v 2).drop (v 3).length).take (v 4).length)[i]?.getD false := by
    by_cases hi : i < (v 4).length
    · simp [seedStream, hi, List.getElem?_drop]
    · have hn : (v 4).length ≤ i := by omega
      rw [List.getElem?_eq_none (by simpa using
        (List.length_take_le (v 4).length ((v 2).drop (v 3).length)).trans hn)]
      simp [seedStream, hi]
  have hstreams :
      (fun i => seedStream (fun j : Fin (v 4).length =>
        (v 2)[(v 3).length+j.val]?.getD false) i) =
      (fun i => (((v 2).drop (v 3).length).take (v 4).length)[i]?.getD false) :=
    funext hseed
  simp only [short, List.length_tail, Matrix.cons_val, numericSmooth,
    streamInterface, hstreams]
  rcases Complexity.Cobham.allZeroFlag_flag
      ((v 2).take ((v 3).length-1)) with ht | hf
  · simp [ht, hprefix.mp ht, Complexity.caseBit₀]
  · have hn : (List.range ((v 3).length-1)).all
        (fun i => !((v 2)[i]?.getD false)) ≠ true := by
      intro h
      have := hprefix.mpr h
      simp [hf] at this
    simp only [hf, hn, Complexity.caseBit₀, List.headD_eq_head?_getD]
    split <;> simp_all

/-- The empirical count before rounding. The power and execution bounds are
physical input words, and missing seed bits are false. There is no shift-grid
index or rational arithmetic in this obligation. -/
theorem close_helper_decoder_sample_count_FP (V : StreamMachine)
    (h_boundedIteration_FP : ∀ (F init ruler width : Word → Word)
      (_hF : F ∈ Complexity.FP) (_hinit : init ∈ Complexity.FP)
      (_hruler : ruler ∈ Complexity.FP) (_hwidth : width ∈ Complexity.FP)
      (_hbound : ∀ z, ∀ j ≤ (ruler z).length,
        (F^[j] (init z)).length ≤ (width z).length),
      (fun z => F^[(ruler z).length] (init z)) ∈ Complexity.FP) :
    Complexity.Cobham.FPn (fun v : Fin 8 → Word =>
      let n := (v 3).length
      let a := (v 4).length
      if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 5).length then
        let p := codingParams n a
        (((List.range p.S).filter fun j =>
          numericSmooth V (v 0) a (v 6).length (v 1 ++ v 7)
            (fun i => (v 2)[((v 7).length*p.S+j)*(a+(v 6).length)+i]?.getD
              false)).length).bits
      else (0 : ℕ).bits) := by
  let ruler : (Fin 8 → Word) → Word := fun v =>
    (if 0 < (v 3).length ∧ 2 ≤ (v 4).length ∧
        (v 4).length ≤ Nat.log2 (v 5).length then
      true :: List.replicate (codingParams (v 3).length (v 4).length).S false
    else []).tail
  have hruler : Complexity.Cobham ruler :=
    Complexity.Cobham.tailFn
      (Complexity.Cobham.comp₃ close_helper_decoder_sample_ruler_Cobham
        (.proj 3) (.proj 4) (.proj 5))
  let test : (Fin 9 → Word) → Bool := fun w =>
    numericSmooth V (w 1) (w 5).length (w 7).length (w 2 ++ w 8)
      (fun i => (w 3)[((w 8).length * (ruler (Fin.tail w)).length +
        (w 0).length) * ((w 5).length + (w 7).length) + i]?.getD false)
  have hr : Complexity.Cobham (fun w : Fin 9 → Word => ruler (Fin.tail w)) :=
    Complexity.Cobham.comp hruler (fun i => .proj i.succ)
  have hoffset : Complexity.Cobham (fun w : Fin 9 → Word =>
      Complexity.smash
        (Complexity.smash (w 8) (ruler (Fin.tail w)) ++ w 0) (w 5 ++ w 7)) :=
    Complexity.Cobham.comp₂ Complexity.Cobham.smash
      (Complexity.Cobham.appendFn
        (Complexity.Cobham.comp₂ Complexity.Cobham.smash (.proj 8) hr) (.proj 0))
      (Complexity.Cobham.appendFn (.proj 5) (.proj 7))
  have hseed := Complexity.Cobham.dropFn hoffset (Complexity.Cobham.proj 3)
  have htest : Complexity.Cobham (fun w => [test w]) := by
    refine (Complexity.Cobham.comp
      (Complexity.Cobham.FPn_imp_cobham
        (close_helper_decoder_smooth_sample_FP V h_boundedIteration_FP))
      (gs := fun i w => ![w 1, w 2 ++ w 8,
        (w 3).drop (Complexity.smash
          (Complexity.smash (w 8) (ruler (Fin.tail w)) ++ w 0)
          (w 5 ++ w 7)).length, w 5, w 7] i)
      (by
        intro i
        fin_cases i
        · exact .proj 1
        · exact Complexity.Cobham.appendFn (.proj 2) (.proj 8)
        · exact hseed
        · exact .proj 5
        · exact .proj 7)).of_eq ?_
    intro w
    change [numericSmooth V (w 1) (w 5).length (w 7).length (w 2 ++ w 8)
      (fun i => ((w 3).drop (Complexity.smash
        (Complexity.smash (w 8) (ruler (Fin.tail w)) ++ w 0)
        (w 5 ++ w 7)).length)[i]?.getD false)] = _
    simp only [test, List.getElem?_drop, Complexity.smash_length, List.length_append]
  apply Complexity.Cobham.cobham_imp_FPn
  refine (close_helper_decoder_filter_count_Cobham test ruler htest hruler).of_eq ?_
  intro v
  by_cases h : 0 < (v 3).length ∧ 2 ≤ (v 4).length ∧
      (v 4).length ≤ Nat.log2 (v 5).length
  · change ((List.range (ruler v).length).filter fun j =>
      numericSmooth V (v 0) (v 4).length (v 6).length (v 1 ++ v 7)
        (fun i => (v 2)[((v 7).length * (ruler v).length +
          (List.replicate j false).length) *
          ((v 4).length + (v 6).length) + i]?.getD false)).length.bits = _
    simp [ruler, h]
  · simp [ruler, h]


/-- Normalize a low-endian register by deleting its high zero bits. -/
theorem close_helper_decoder_round_normalize_Cobham {k : ℕ}
    {f : (Fin k → Word) → Word} (hf : Complexity.Cobham f) :
    Complexity.Cobham (fun v => (wordValue (f v)).bits) := by
  let norm : Word → Word := fun x => Complexity.recNotation
    (fun _ : Fin 0 → Word => [])
    (fun v : Fin 2 → Word => if v 1 = [] then [] else false :: v 1)
    (fun v : Fin 2 → Word => true :: v 1) x Fin.elim0
  have norm_nil : norm [] = [] := rfl
  have norm_false (x : Word) : norm (false :: x) =
      if norm x = [] then [] else false :: norm x := rfl
  have norm_true (x : Word) : norm (true :: x) = true :: norm x := rfl
  have hlen (x : Word) : (norm x).length ≤ x.length := by
    induction x with
    | nil => simp [norm_nil]
    | cons b x ih =>
      cases b
      · rw [norm_false]
        split <;> simp_all
      · simp [norm_true, ih]
  have heq (x : Word) : norm x = (wordValue x).bits := by
    induction x with
    | nil => simp [norm_nil, wordValue]
    | cons b x ih =>
      cases b
      · rw [norm_false, ih]
        simp only [wordValue, List.foldr_cons, Bool.false_eq_true, ite_false, Nat.zero_add]
        change (if (wordValue x).bits = [] then [] else false :: (wordValue x).bits) =
          (2 * wordValue x).bits
        by_cases hz : wordValue x = 0
        · simp [hz]
        · have hb : (wordValue x).bits ≠ [] := by
            intro h
            have hh := congrArg List.length h
            rw [Nat.size_eq_bits_len, List.length_nil, Nat.size_eq_zero] at hh
            exact hz hh
          simp [hb, Nat.bit0_bits _ hz]
      · rw [norm_true, ih]
        change true :: (wordValue x).bits = (1 + 2 * wordValue x).bits
        rw [Nat.add_comm, Nat.bit1_bits]
  have hcons (b : Bool) : Complexity.Cobham (fun v : Fin 2 → Word => b :: v 1) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
  have hs : Complexity.Cobham (fun v : Fin 2 → Word =>
      if v 1 = [] then [] else false :: v 1) := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn (.proj 1))
      (hcons false) .empty).of_eq ?_
    intro v
    cases v 1 <;> simp [Complexity.caseBit₀]
  have hn : norm ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0) .empty hs (hcons true)
      (.proj 0) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact hlen x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  exact (Complexity.Cobham.comp hn (fun _ : Fin 1 => hf)).of_eq (fun v => heq (f v))

/-- Complemented padded addition computes both saturated subtraction and comparison. -/
theorem close_helper_decoder_round_sub_le_Cobham :
    Complexity.Cobham (fun v : Fin 2 → Word =>
      Complexity.pair [decide (wordValue (v 1) ≤ wordValue (v 0))]
        (wordValue (v 0) - wordValue (v 1)).bits) := by
  have happ (x y : Word) :
      wordValue (x ++ y) = wordValue x + 2^x.length * wordValue y := by
    induction x with
    | nil => simp [wordValue]
    | cons b x ih =>
      simp only [List.cons_append, wordValue, List.foldr_cons, List.length_cons, pow_succ]
      change (if b then 1 else 0) + 2 * wordValue (x ++ y) =
        (if b then 1 else 0) + 2 * wordValue x + (2^x.length * 2) * wordValue y
      rw [ih]
      ring
  have hz (n : ℕ) : wordValue (List.replicate n false) = 0 := by
    induction n <;> simp_all [List.replicate_succ, wordValue]
  have hbound (x : Word) : wordValue x < 2^x.length := by
    induction x with
    | nil => simp [wordValue]
    | cons b x ih =>
      change (if b then 1 else 0) + 2 * wordValue x < 2^(x.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hnot (x : Word) :
      wordValue (x.map Bool.not) + wordValue x + 1 = 2^x.length := by
    induction x with
    | nil => simp [wordValue]
    | cons b x ih =>
      cases b <;> simp only [List.map_cons, Bool.not_false, Bool.not_true,
        wordValue, List.foldr_cons, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons, pow_succ] at * <;> omega
  have hmap : Complexity.Cobham (fun v : Fin 1 → Word => (v 0).map Bool.not) := by
    have hc (b : Bool) : Complexity.Cobham (fun v : Fin 2 → Word => b :: v 1) :=
      (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
    have hr (x : Word) (v : Fin 0 → Word) :
        Complexity.recNotation (fun _ : Fin 0 → Word => [])
          (fun v : Fin 2 → Word => true :: v 1)
          (fun v : Fin 2 → Word => false :: v 1) x v = x.map Bool.not := by
      induction x with
      | nil => rfl
      | cons b x ih => cases b <;> simp [Complexity.recNotation, ih]
    refine (Complexity.Cobham.boundedRec (n := 0) .empty (hc true) (hc false)
      (.proj 0) ?_).of_eq ?_
    · intro x v
      simp [hr]
    · intro v
      rw [hr]
  let r : (Fin 2 → Word) → Word := fun v => v 0 ++ v 1
  let y : (Fin 2 → Word) → Word := fun v => Complexity.padTo (r v) (v 1)
  let c : (Fin 2 → Word) → Word := fun v => (y v).map Bool.not
  let s : (Fin 2 → Word) → Word := fun v => binaryAdd (binaryAdd (v 0) (c v)) [true]
  let flag : (Fin 2 → Word) → Word := fun v =>
    Complexity.notBit (Complexity.Cobham.lenLeFlag (r v) (wordValue (s v)).bits)
  have hyval (v : Fin 2 → Word) : wordValue (y v) = wordValue (v 1) := by
    dsimp [y]
    rw [Complexity.padTo_eq_append _ _ (by simp [r]), happ, hz]
    omega
  have hcval (v : Fin 2 → Word) :
      wordValue (c v) + wordValue (v 1) + 1 = 2^(r v).length := by
    have h := hnot (y v)
    simpa only [c, hyval, y, Complexity.padTo_length] using h
  have hsval (v : Fin 2 → Word) :
      wordValue (s v) + wordValue (v 1) = wordValue (v 0) + 2^(r v).length := by
    dsimp [s]
    rw [binary_add_correct, binary_add_correct]
    have h := hcval v
    rw [show wordValue [true] = 1 by rfl]
    omega
  have hflag (v : Fin 2 → Word) :
      flag v = [decide (wordValue (v 1) ≤ wordValue (v 0))] := by
    have he : (wordValue (s v)).bits.length ≤ (r v).length ↔
        wordValue (v 0) < wordValue (v 1) := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      have h := hsval v
      omega
    dsimp [flag]
    rcases Complexity.Cobham.lenLeFlag_flag (r v) (wordValue (s v)).bits with h | h
    · have hh := he.mp ((Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mp h)
      simp [h, Complexity.notBit, show ¬ wordValue (v 1) ≤ wordValue (v 0) by omega]
    · have hh : ¬ (wordValue (s v)).bits.length ≤ (r v).length := by
        intro hh
        have ht := (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mpr hh
        simp [h] at ht
      have hh' : wordValue (v 1) ≤ wordValue (v 0) := by omega
      simp [h, Complexity.notBit, hh']
  have hlow (v : Fin 2 → Word) (h : wordValue (v 1) ≤ wordValue (v 0)) :
      wordValue ((s v).take (r v).length) = wordValue (v 0) - wordValue (v 1) := by
    rw [(binary_shift_correct (s v) (r v).length).2]
    have hs := hsval v
    have hx : wordValue (v 0) < 2^(r v).length :=
      (hbound _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [r]))
    have he : wordValue (s v) =
        (wordValue (v 0) - wordValue (v 1)) + 2^(r v).length := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hr : Complexity.Cobham r := Complexity.Cobham.appendFn (.proj 0) (.proj 1)
  have hy : Complexity.Cobham y := Complexity.Cobham.padFn hr (.proj 1)
  have hc : Complexity.Cobham c :=
    (Complexity.Cobham.comp hmap (fun _ : Fin 1 => hy)).of_eq (fun _ => rfl)
  have hs : Complexity.Cobham s :=
    (Complexity.Cobham.comp₂ close_helper_add_Cobham
      (Complexity.Cobham.comp₂ close_helper_add_Cobham (.proj 0) hc)
      (Complexity.Cobham.const [true])).of_eq (fun _ => rfl)
  have hf : Complexity.Cobham flag := Complexity.Cobham.notFn
    (Complexity.Cobham.lenLeFlag_mem hr (close_helper_decoder_round_normalize_Cobham hs))
  have hd := Complexity.Cobham.iteFn hf
    (close_helper_decoder_round_normalize_Cobham (Complexity.Cobham.takeFn hr hs)) .empty
  have hd' : Complexity.Cobham (fun v : Fin 2 → Word =>
      (wordValue (v 0) - wordValue (v 1)).bits) := by
    refine hd.of_eq ?_
    intro v
    rw [hflag]
    by_cases h : wordValue (v 1) ≤ wordValue (v 0)
    · simp [h, Complexity.caseBit₀, hlow v h]
    · have hz : wordValue (v 0) - wordValue (v 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h, Complexity.caseBit₀, hz]
  exact (Complexity.Cobham.comp₂ Complexity.Cobham.pairing hf hd').of_eq
    (fun v => by rw [hflag]; rfl)

/-- Saturated dyadic rounding with binary coefficient and count registers.
Both denominators are given by physical exponent rulers. This arithmetic leaf
contains no coding-parameter construction, resource check, or sampling. -/
theorem close_helper_decoder_dyadic_round_FP :
    Complexity.Cobham.FPn (fun v : Fin 5 → Word =>
      (max 1 (min (wordValue (v 0) - 1)
        ⌈(wordValue (v 0) : ℚ) *
          ((wordValue (v 1) : ℚ) / (2 ^ (v 2).length : ℚ) +
            ((v 3).length : ℚ) / (2 ^ (v 4).length : ℚ)) - 1/2⌉₊)).bits) := by
  -- Count physical input bits by a bounded ripple-carry recursion.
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
    | cons b x ih => cases b <;> simp [inc_zero, inc_one]; omega
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hinc : inc ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0)
      (Complexity.Cobham.const [true]) (hcons true (.proj 0))
      (hcons false (.proj 1)) (hcons true (.proj 0)) ?_).of_eq ?_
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
    (fun _ : Fin 0 → Word => [])
    (fun v : Fin 2 → Word => inc (v 1))
    (fun v : Fin 2 → Word => inc (v 1)) x Fin.elim0
  have count_nil : count [] = [] := rfl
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
  have count_bits (x : Word) : count x = x.length.bits := by
    induction x with
    | nil => simp [count_nil]
    | cons b x ih => rw [count_cons, ih, inc_bits, List.length_cons]
  have hcount : count ∈ Complexity.CobhamFP := by
    have hstep : Complexity.Cobham (fun v : Fin 2 → Word => inc (v 1)) :=
      (Complexity.Cobham.comp hinc (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
    refine (Complexity.Cobham.boundedRec (n := 0) .empty hstep hstep
      (hcons true (.proj 0)) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact count_length x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hbits (n : ℕ) : wordValue n.bits = n := by
    induction n using Nat.binaryRec' with
    | zero => simp [wordValue]
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      change (if b then 1 else 0) + 2 * wordValue n.bits = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit, Nat.add_comm]
  have hpair {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => Complexity.pair (a v) (b v)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.pairing ha hb).of_eq (fun _ => rfl)
  have hadd {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => (wordValue (a v) + wordValue (b v)).bits) :=
    (close_helper_decoder_round_normalize_Cobham
      (Complexity.Cobham.comp₂ close_helper_add_Cobham ha hb)).of_eq
        (fun v => by rw [binary_add_correct]; rfl)
  have hmul {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => (wordValue (a v) * wordValue (b v)).bits) := by
    have hm := happly (Complexity.FP_subset_CobhamFP close_helper_mul_pair_FP)
      (hpair ha hb)
    exact (close_helper_decoder_round_normalize_Cobham hm).of_eq
      (fun v => by simp only [Complexity.pairFst_pair, Complexity.pairSnd_pair,
        binary_mul_correct])
  have hfst := Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP
  have hsnd := Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP
  have hsub {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => (wordValue (a v) - wordValue (b v)).bits) :=
    (happly hsnd
      (Complexity.Cobham.comp₂ close_helper_decoder_round_sub_le_Cobham ha hb)).of_eq
        (fun v => by simp only [Complexity.pairSnd_pair]; rfl)
  have hle {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => [decide (wordValue (b v) ≤ wordValue (a v))]) :=
    (happly hfst
      (Complexity.Cobham.comp₂ close_helper_decoder_round_sub_le_Cobham ha hb)).of_eq
        (fun v => by simp only [Complexity.pairFst_pair]; rfl)
  have hshift (n : ℕ) (w : Word) :
      wordValue (List.replicate n false ++ w) = 2^n * wordValue w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append]
      change 0 + 2 * wordValue (List.replicate n false ++ w) = _
      rw [Nat.zero_add, ih, pow_succ]
      ring
  have hpow (n : ℕ) : wordValue (List.replicate n false ++ [true]) = 2^n := by
    rw [hshift]
    change 2^n * 1 = 2^n
    exact Nat.mul_one _
  -- Clear both dyadic denominators, then round by a single right shift.
  have ceil_eq (z e : ℕ) (he : 0 < e) :
      ⌈(z : ℚ) / e - 1/2⌉₊ = (2*z+e-1)/(2*e) := by
    apply eq_of_forall_ge_iff
    intro m
    rw [Nat.ceil_le, Nat.div_le_iff_le_mul (by omega : 0 < 2*e)]
    have hq : (z : ℚ) / e - 1/2 ≤ m ↔ 2*z ≤ (2*m+1)*e := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast he : (0 : ℚ) < e)]
      constructor
      · intro h
        have hh : (2 : ℚ)*z ≤ (2*(m : ℚ)+1)*e := by linarith
        exact_mod_cast hh
      · intro h
        have hh : (2 : ℚ)*z ≤ (2*(m : ℚ)+1)*e := by exact_mod_cast h
        linarith
    rw [hq]
    have hp : 2*z+e-1+1 = 2*z+e := by omega
    have hp' : m*(2*e)+2*e-1+1 = m*(2*e)+2*e := by omega
    constructor <;> intro h <;> nlinarith
  let ex : (Fin 5 → Word) → Word := fun v => v 2 ++ v 4
  have hex : Complexity.Cobham ex := Complexity.Cobham.appendFn (.proj 2) (.proj 4)
  let z : (Fin 5 → Word) → ℕ := fun v =>
    wordValue (v 0) * (wordValue (v 1) * 2^(v 4).length + (v 3).length * 2^(v 2).length)
  have hz : Complexity.Cobham (fun v => (z v).bits) := by
    have hc := Complexity.Cobham.appendFn (Complexity.Cobham.zeroBlockFn
      (Complexity.Cobham.proj (4 : Fin 5))) (Complexity.Cobham.proj 1)
    have hs := Complexity.Cobham.appendFn (Complexity.Cobham.zeroBlockFn
      (Complexity.Cobham.proj (2 : Fin 5))) (happly hcount (.proj 3))
    refine (hmul (Complexity.Cobham.proj (0 : Fin 5)) (hadd hc hs)).of_eq ?_
    intro v
    simp only [hbits, hshift, count_bits]
    dsimp [z]
    congr 1
    ring
  let ep : (Fin 5 → Word) → Word := fun v => List.replicate (ex v).length false ++ [true]
  have hep : Complexity.Cobham ep := Complexity.Cobham.appendFn
    (Complexity.Cobham.zeroBlockFn hex) (Complexity.Cobham.const [true])
  have ht : Complexity.Cobham (fun v => (2*z v + 2^(ex v).length).bits) := by
    refine (hadd (hcons false hz) hep).of_eq ?_
    intro v
    change (0 + 2*wordValue (z v).bits + wordValue (ep v)).bits = _
    rw [hbits]
    simp only [ep, hpow, Nat.zero_add]
  have hp : Complexity.Cobham (fun v => (2*z v + 2^(ex v).length - 1).bits) := by
    exact (hsub ht (Complexity.Cobham.const [true])).of_eq
      (fun v => by rw [hbits]; rfl)
  let r : (Fin 5 → Word) → ℕ := fun v =>
    (2*z v + 2^(ex v).length - 1) / 2^((ex v).length+1)
  have hr : Complexity.Cobham (fun v => (r v).bits) := by
    refine (close_helper_decoder_round_normalize_Cobham
      (Complexity.Cobham.dropFn (hcons false hex) hp)).of_eq ?_
    intro v
    rw [(binary_shift_correct _ _).1]
    simp only [List.length_cons, hbits]
    rfl
  have round_eq (v : Fin 5 → Word) :
      ⌈(wordValue (v 0) : ℚ) *
        ((wordValue (v 1) : ℚ) / (2 ^ (v 2).length : ℚ) +
          ((v 3).length : ℚ) / (2 ^ (v 4).length : ℚ)) - 1/2⌉₊ = r v := by
    have hzq : (wordValue (v 0) : ℚ) *
        ((wordValue (v 1) : ℚ) / (2 ^ (v 2).length : ℚ) +
          ((v 3).length : ℚ) / (2 ^ (v 4).length : ℚ)) =
        (z v : ℚ) / (2 ^ (ex v).length : ℚ) := by
      simp only [z, ex, List.length_append, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, pow_add]
      field_simp
    rw [hzq]
    have he : 0 < 2^(ex v).length := Nat.pow_pos (by decide)
    have hh := ceil_eq (z v) (2^(ex v).length) he
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
    rw [hh]
    dsimp [r]
    rw [pow_succ]
    congr 1
    omega
  let cap : (Fin 5 → Word) → ℕ := fun v => wordValue (v 0) - 1
  have hcap : Complexity.Cobham (fun v => (cap v).bits) :=
    (hsub (.proj 0) (Complexity.Cobham.const [true])).of_eq (fun _ => rfl)
  have hmin : Complexity.Cobham (fun v => (min (cap v) (r v)).bits) := by
    refine (Complexity.Cobham.iteFn (hle hr hcap) hcap hr).of_eq ?_
    intro v
    simp only [hbits]
    by_cases h : cap v ≤ r v
    · simp [h, Complexity.caseBit₀]
    · simp [h, Complexity.caseBit₀, min_eq_right (by omega : r v ≤ cap v)]
  apply Complexity.Cobham.cobham_imp_FPn
  refine (Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn hmin)
    hmin (Complexity.Cobham.const [true])).of_eq ?_
  intro v
  rw [round_eq]
  change Complexity.caseBit₀ (Complexity.nonemptyFlag (min (cap v) (r v)).bits)
    (min (cap v) (r v)).bits [true] = (max 1 (min (cap v) (r v))).bits
  generalize min (cap v) (r v) = x
  by_cases hx : x = 0
  · simp [hx, Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
  · have hb : x.bits ≠ [] := by
      intro h
      have hh := congrArg List.length h
      rw [Nat.size_eq_bits_len, List.length_nil, Nat.size_eq_zero] at hh
      exact hx hh
    cases h : x.bits with
    | nil => exact (hb h).elim
    | cons b bs =>
      simp [Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀, h,
        max_eq_right (by omega : 1 ≤ x)]

/-- Round a supplied binary count using the dyadic coding parameters. The
exponent is checked against a physical power pad before constructing parameters.
The count is arbitrary; there is no sampling or virtual machine in this
arithmetic obligation. -/
theorem close_helper_decoder_round_count_FP :
    Complexity.Cobham.FPn (fun v : Fin 5 → Word =>
      let n := (v 0).length
      let a := (v 1).length
      if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 2).length then
        (roundedCountExact (codingParams n a) (v 3).length
          (wordValue (v 4))).bits
      else (1 : ℕ).bits) := by
  -- Count physical input bits by a bounded ripple-carry recursion.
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
    | cons b x ih => cases b <;> simp [inc_zero, inc_one]; omega
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hinc : inc ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0)
      (Complexity.Cobham.const [true]) (hcons true (.proj 0))
      (hcons false (.proj 1)) (hcons true (.proj 0)) ?_).of_eq ?_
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
    (fun _ : Fin 0 → Word => [])
    (fun v : Fin 2 → Word => inc (v 1))
    (fun v : Fin 2 → Word => inc (v 1)) x Fin.elim0
  have count_nil : count [] = [] := rfl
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
  have count_bits (x : Word) : count x = x.length.bits := by
    induction x with
    | nil => simp [count_nil]
    | cons b x ih => rw [count_cons, ih, inc_bits, List.length_cons]
  have hcount : count ∈ Complexity.CobhamFP := by
    have hstep : Complexity.Cobham (fun v : Fin 2 → Word => inc (v 1)) :=
      (Complexity.Cobham.comp hinc (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
    refine (Complexity.Cobham.boundedRec (n := 0) .empty hstep hstep
      (hcons true (.proj 0)) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact count_length x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  -- Length selection gives a unary ruler for a maximum.
  have select_eq (a b x y : Word) :
      Complexity.caseBit₀ (Complexity.Cobham.lenLeFlag a b) x y =
        if b.length ≤ a.length then x else y := by
    rcases Complexity.Cobham.lenLeFlag_flag a b with h | h
    · have ht := (Complexity.Cobham.lenLeFlag_eq_true_iff a b).mp h
      simp [h, ht, Complexity.caseBit₀]
    · have ht : ¬ b.length ≤ a.length := by
        intro ht
        have := (Complexity.Cobham.lenLeFlag_eq_true_iff a b).mpr ht
        simp [h] at this
      simp [h, ht, Complexity.caseBit₀]
  have hiteLen {k : ℕ} {a b x y : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b)
      (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (b v).length ≤ (a v).length then x v else y v) :=
    (Complexity.Cobham.iteFn (Complexity.Cobham.lenLeFlag_mem ha hb) hx hy).of_eq
      (fun v => select_eq _ _ _ _)
  have hmax {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => if (a v).length ≤ (b v).length then b v else a v) :=
    hiteLen hb ha hb ha
  have max_length (a b : Word) :
      (if a.length ≤ b.length then b else a).length = max a.length b.length := by
    split
    · rename_i h
      exact (max_eq_right h).symm
    · rename_i h
      exact (max_eq_left (Nat.le_of_not_ge h)).symm
  have max4_length (w : Word) :
      (if 4 ≤ w.length then w else [false, false, false, false]).length =
        max 4 w.length := by
    simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using
      max_length [false, false, false, false] w
  -- The ceiling logarithm is the size of the predecessor, including zero.
  have pred_size (x : ℕ) : (x - 1).bits.length = Nat.clog 2 x := by
    by_cases hx : x = 0
    · subst x
      simp
    · apply eq_of_forall_ge_iff
      intro k
      rw [Nat.size_eq_bits_len, Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
      omega
  have next_eq (x : ℕ) : nextPower x = 2 ^ Nat.clog 2 x := by
    rw [← pred_size]
    by_cases hx : x ≤ 1
    · simp [nextPower, hx, show x - 1 = 0 by omega]
    · rw [nextPower, ite_eq_right hx, Nat.size_eq_bits_len,
        Nat.size_eq_log_two_add_one (by omega : x - 1 ≠ 0), Nat.log2_eq_log_two]
  have clog_max (x y : ℕ) :
      Nat.clog 2 (max x y) = max (Nat.clog 2 x) (Nat.clog 2 y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (Nat.clog_mono_right 2 h)]
    · rw [max_eq_left h, max_eq_left (Nat.clog_mono_right 2 h)]
  let fourN : (Fin 5 → Word) → Word := fun v => (v 0 ++ v 0) ++ (v 0 ++ v 0)
  let eN : (Fin 5 → Word) → Word := fun v => count (fourN v).tail
  let eA : (Fin 5 → Word) → Word := fun v => false :: false :: v 1
  let e : (Fin 5 → Word) → Word := fun v =>
    let mid := if (eN v).length ≤ (eA v).length then eA v else eN v
    if 4 ≤ mid.length then mid else [false, false, false, false]
  have hfourN : Complexity.Cobham fourN :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn (.proj 0) (.proj 0))
      (Complexity.Cobham.appendFn (.proj 0) (.proj 0))
  have heN : Complexity.Cobham eN := happly hcount (Complexity.Cobham.tailFn hfourN)
  have heA : Complexity.Cobham eA := hcons false (hcons false (.proj 1))
  have he : Complexity.Cobham e :=
    hmax (Complexity.Cobham.const [false, false, false, false]) (hmax heN heA)
  have e_length (v : Fin 5 → Word) :
      (e v).length = max 4 (max (Nat.clog 2 (4 * (v 0).length)) ((v 1).length + 2)) := by
    dsimp [e]
    rw [max4_length, max_length]
    simp only [eN, eA, count_bits, fourN, List.length_tail, List.length_append,
      List.length_cons, List.length_cons, pred_size]
    congr 2
    congr 1
    omega
  let base : (Fin 5 → Word) → Word := fun v =>
    (List.replicate (e v).length false ++ List.replicate (e v).length false) ++
      [false, false, true]
  have hbase : Complexity.Cobham base :=
    Complexity.Cobham.appendFn
      (Complexity.Cobham.appendFn (Complexity.Cobham.zeroBlockFn he)
        (Complexity.Cobham.zeroBlockFn he)) (Complexity.Cobham.const [false, false, true])
  have pow_bits (k : ℕ) : (2 ^ k).bits = List.replicate k false ++ [true] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_comm, Nat.bit0_bits _ (by positivity), ih]
      simp [List.replicate_succ]
  have base_eq (v : Fin 5 → Word) : base v =
      (codingParams (v 0).length (v 1).length).G.bits := by
    have hfour : 4 * 2 ^ (v 1).length = 2 ^ ((v 1).length + 2) := by
      rw [pow_add]
      ring
    have hR : (codingParams (v 0).length (v 1).length).R = 2 ^ (e v).length := by
      change nextPower (max 16 (max (4 * (v 0).length) (4 * 2 ^ (v 1).length))) = _
      rw [next_eq, clog_max, clog_max, hfour, Nat.clog_pow 2 _ (by decide), e_length]
      congr 2
    have hG : (codingParams (v 0).length (v 1).length).G = 2 ^ ((e v).length * 2 + 2) := by
      change 4 * (codingParams (v 0).length (v 1).length).R ^ 2 = _
      rw [hR, ← pow_mul, pow_add]
      ring
    rw [hG, pow_bits]
    dsimp [base]
    rw [show (e v).length * 2 + 2 = (e v).length + (e v).length + 2 by omega,
      List.replicate_add, List.replicate_add]
    simp only [List.append_assoc, List.replicate_succ, List.replicate_zero,
      List.cons_append, List.nil_append]
  let ell : (Fin 5 → Word) → Word := fun v => count (v 0).tail
  have hell : Complexity.Cobham ell :=
    happly hcount (Complexity.Cobham.tailFn (.proj 0))
  have ell_eq (v : Fin 5 → Word) :
      (codingParams (v 0).length (v 1).length).ell = 2 ^ (ell v).length := by
    change nextPower (v 0).length = _
    rw [next_eq]
    simp only [ell, count_bits, List.length_tail, pred_size]
  have r_eq (v : Fin 5 → Word) :
      (codingParams (v 0).length (v 1).length).R = 2 ^ (e v).length := by
    have hfour : 4 * 2 ^ (v 1).length = 2 ^ ((v 1).length + 2) := by
      rw [pow_add]
      ring
    change nextPower (max 16 (max (4 * (v 0).length) (4 * 2 ^ (v 1).length))) = _
    rw [next_eq, clog_max, clog_max, hfour, Nat.clog_pow 2 _ (by decide), e_length]
    congr 2
  let er : (Fin 5 → Word) → Word := fun v => (e v ++ e v) ++ e v
  have her : Complexity.Cobham er :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn he he) he
  let kexp : (Fin 5 → Word) → Word := fun v =>
    (ell v ++ er v) ++ [false, false, false, false, false]
  have hkexp : Complexity.Cobham kexp :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn hell her)
      (Complexity.Cobham.const [false, false, false, false, false])
  let sexp : (Fin 5 → Word) → Word := fun v => (kexp v ++ kexp v) ++ kexp v
  have hsexp : Complexity.Cobham sexp :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn hkexp hkexp) hkexp
  let dexp : (Fin 5 → Word) → Word := fun v =>
    (ell v ++ er v) ++ [false, false, false]
  have hdexp : Complexity.Cobham dexp :=
    Complexity.Cobham.appendFn (Complexity.Cobham.appendFn hell her)
      (Complexity.Cobham.const [false, false, false])
  have sexp_eq (v : Fin 5 → Word) :
      (codingParams (v 0).length (v 1).length).S = 2 ^ (sexp v).length := by
    change (32 * (codingParams (v 0).length (v 1).length).ell *
      (codingParams (v 0).length (v 1).length).R ^ 3) ^ 3 = _
    rw [ell_eq, r_eq]
    simp only [sexp, kexp, er, List.length_append, List.length_cons,
      List.length_nil, Nat.reduceAdd, pow_add]
    ring
  have dexp_eq (v : Fin 5 → Word) :
      8 * (codingParams (v 0).length (v 1).length).ell *
        (codingParams (v 0).length (v 1).length).R ^ 3 = 2 ^ (dexp v).length := by
    rw [ell_eq, r_eq]
    simp only [dexp, er, List.length_append, List.length_cons,
      List.length_nil, Nat.reduceAdd, pow_add]
    ring
  have hbits (n : ℕ) : wordValue n.bits = n := by
    induction n using Nat.binaryRec' with
    | zero => simp [wordValue]
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      change (if b then 1 else 0) + 2 * wordValue n.bits = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit, Nat.add_comm]
  have hround := Complexity.Cobham.comp
    (Complexity.Cobham.FPn_imp_cobham
      close_helper_decoder_dyadic_round_FP)
    (gs := ![base, (fun v : Fin 5 → Word => v 4), sexp,
      (fun v => v 3), dexp])
    (by
      intro i
      fin_cases i
      · exact hbase
      · exact Complexity.Cobham.proj 4
      · exact hsexp
      · exact Complexity.Cobham.proj 3
      · exact hdexp)
  have hround' : Complexity.Cobham (fun v : Fin 5 → Word =>
      (roundedCountExact (codingParams (v 0).length (v 1).length)
        (v 3).length (wordValue (v 4))).bits) := by
    refine hround.of_eq ?_
    intro v
    change (max 1 (min (wordValue (base v) - 1)
      ⌈(wordValue (base v) : ℚ) *
        ((wordValue (v 4) : ℚ) / (2 ^ (sexp v).length : ℚ) +
          ((v 3).length : ℚ) / (2 ^ (dexp v).length : ℚ)) - 1/2⌉₊)).bits = _
    rw [base_eq, hbits]
    have hden : (8 : ℚ) * (codingParams (v 0).length (v 1).length).ell *
        (codingParams (v 0).length (v 1).length).R ^ 3 = (2 : ℚ) ^ (dexp v).length := by
      exact_mod_cast dexp_eq v
    simp only [roundedCountExact, sexp_eq, Nat.cast_pow, Nat.cast_ofNat, hden]
  have log_length (x : Word) : (count x).tail.length = Nat.log2 x.length := by
    rw [count_bits, List.length_tail]
    by_cases hx : x.length = 0
    · simp [hx]
    · rw [Nat.size_eq_bits_len, Nat.size_eq_log_two_add_one hx, Nat.log2_eq_log_two]
      omega
  have hlog : Complexity.Cobham (fun v : Fin 5 → Word => (count (v 2)).tail) :=
    Complexity.Cobham.tailFn (happly hcount (.proj 2))
  have hout := hiteLen (.proj 0) (Complexity.Cobham.const [false])
    (hiteLen (.proj 1) (Complexity.Cobham.const [false, false])
      (hiteLen hlog (.proj 1) hround' (Complexity.Cobham.const (1 : ℕ).bits))
      (Complexity.Cobham.const (1 : ℕ).bits))
    (Complexity.Cobham.const (1 : ℕ).bits)
  apply Complexity.Cobham.cobham_imp_FPn
  refine hout.of_eq ?_
  intro v
  simp only [log_length, List.length_cons, List.length_nil, Nat.reduceAdd,
    show (1 ≤ (v 0).length) ↔ 0 < (v 0).length by omega, ite_and]

/-- One rounded sample index, with a physical power pad and a physical virtual
execution bound. This has no arithmetic interval state or decoding loop.
The prefix is an input field, and missing seed bits are read as false. -/
theorem close_helper_decoder_sample_index_FP (V : StreamMachine)
    (h_boundedIteration_FP : ∀ (F init ruler width : Word → Word)
      (_hF : F ∈ Complexity.FP) (_hinit : init ∈ Complexity.FP)
      (_hruler : ruler ∈ Complexity.FP) (_hwidth : width ∈ Complexity.FP)
      (_hbound : ∀ z, ∀ j ≤ (ruler z).length,
        (F^[j] (init z)).length ≤ (width z).length),
      (fun z => F^[(ruler z).length] (init z)) ∈ Complexity.FP) :
    Complexity.Cobham.FPn (fun v : Fin 9 → Word =>
      let n := (v 3).length
      let a := (v 4).length
      if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 6).length then
        let p := codingParams n a
        (roundedCountExact p (v 5).length
          ((List.range p.S).filter fun j =>
            numericSmooth V (v 0) a (v 7).length (v 1 ++ v 8)
              (fun i => (v 2)[((v 8).length*p.S+j)*(a+(v 7).length)+i]?.getD
                false)).length).bits
      else (1 : ℕ).bits) := by
  have hbits (n : ℕ) : wordValue n.bits = n := by
    induction n using Nat.binaryRec' with
    | zero => simp [wordValue]
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      change (if b then 1 else 0) + 2 * wordValue n.bits = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit, Nat.add_comm]
  let count : (Fin 9 → Word) → Word := fun v =>
    let n := (v 3).length
    let a := (v 4).length
    if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 6).length then
      let p := codingParams n a
      (((List.range p.S).filter fun j =>
        numericSmooth V (v 0) a (v 7).length (v 1 ++ v 8)
          (fun i => (v 2)[((v 8).length*p.S+j)*(a+(v 7).length)+i]?.getD
            false)).length).bits
    else (0 : ℕ).bits
  have hcount : Complexity.Cobham count := by
    have h := Complexity.Cobham.comp
      (Complexity.Cobham.FPn_imp_cobham
        (close_helper_decoder_sample_count_FP V h_boundedIteration_FP))
      (gs := ![(fun v : Fin 9 → Word => v 0), (fun v => v 1),
        (fun v => v 2), (fun v => v 3), (fun v => v 4),
        (fun v => v 6), (fun v => v 7), (fun v => v 8)])
      (by intro i; fin_cases i <;> exact Complexity.Cobham.proj _)
    exact h.of_eq (fun _ => rfl)
  have hround := Complexity.Cobham.comp
    (Complexity.Cobham.FPn_imp_cobham
      close_helper_decoder_round_count_FP)
    (gs := ![(fun v : Fin 9 → Word => v 3), (fun v => v 4),
      (fun v => v 6), (fun v => v 5), count])
    (by
      intro i
      fin_cases i
      · exact Complexity.Cobham.proj 3
      · exact Complexity.Cobham.proj 4
      · exact Complexity.Cobham.proj 6
      · exact Complexity.Cobham.proj 5
      · exact hcount)
  apply Complexity.Cobham.cobham_imp_FPn
  refine hround.of_eq ?_
  intro v
  change (if 0 < (v 3).length ∧ 2 ≤ (v 4).length ∧
      (v 4).length ≤ Nat.log2 (v 6).length then
    (roundedCountExact (codingParams (v 3).length (v 4).length)
      (v 5).length (wordValue (count v))).bits else (1 : ℕ).bits) = _
  by_cases hv : 0 < (v 3).length ∧ 2 ≤ (v 4).length ∧
      (v 4).length ≤ Nat.log2 (v 6).length
  · simp [count, hv, hbits]
  · simp only [hv, ite_false]

/-- Normalize a low-endian register by deleting its high zero bits. -/
theorem close_helper_decoder_normalize_Cobham {k : ℕ}
    {f : (Fin k → Word) → Word} (hf : Complexity.Cobham f) :
    Complexity.Cobham (fun v => (wordValue (f v)).bits) := by
  let norm : Word → Word := fun x => Complexity.recNotation
    (fun _ : Fin 0 → Word => [])
    (fun v : Fin 2 → Word => if v 1 = [] then [] else false :: v 1)
    (fun v : Fin 2 → Word => true :: v 1) x Fin.elim0
  have norm_nil : norm [] = [] := rfl
  have norm_false (x : Word) : norm (false :: x) =
      if norm x = [] then [] else false :: norm x := rfl
  have norm_true (x : Word) : norm (true :: x) = true :: norm x := rfl
  have hlen (x : Word) : (norm x).length ≤ x.length := by
    induction x with
    | nil => simp [norm_nil]
    | cons b x ih =>
      cases b
      · rw [norm_false]
        split <;> simp_all
      · simp [norm_true, ih]
  have heq (x : Word) : norm x = (wordValue x).bits := by
    induction x with
    | nil => simp [norm_nil, wordValue]
    | cons b x ih =>
      cases b
      · rw [norm_false, ih]
        simp only [wordValue, List.foldr_cons, Bool.false_eq_true, ite_false, Nat.zero_add]
        change (if (wordValue x).bits = [] then [] else false :: (wordValue x).bits) =
          (2 * wordValue x).bits
        by_cases hz : wordValue x = 0
        · simp [hz]
        · have hb : (wordValue x).bits ≠ [] := by
            intro h
            have hh := congrArg List.length h
            rw [Nat.size_eq_bits_len, List.length_nil, Nat.size_eq_zero] at hh
            exact hz hh
          simp [hb, Nat.bit0_bits _ hz]
      · rw [norm_true, ih]
        change true :: (wordValue x).bits = (1 + 2 * wordValue x).bits
        rw [Nat.add_comm, Nat.bit1_bits]
  have hcons (b : Bool) : Complexity.Cobham (fun v : Fin 2 → Word => b :: v 1) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
  have hs : Complexity.Cobham (fun v : Fin 2 → Word =>
      if v 1 = [] then [] else false :: v 1) := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn (.proj 1))
      (hcons false) .empty).of_eq ?_
    intro v
    cases v 1 <;> simp [Complexity.caseBit₀]
  have hn : norm ∈ Complexity.CobhamFP := by
    refine (Complexity.Cobham.boundedRec (n := 0) .empty hs (hcons true)
      (.proj 0) ?_).of_eq ?_
    · intro x v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact hlen x
    · intro v
      have hv : Fin.tail v = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      rfl
  exact (Complexity.Cobham.comp hn (fun _ : Fin 1 => hf)).of_eq (fun v => heq (f v))

/-- Complemented padded addition computes both saturated subtraction and comparison. -/
theorem close_helper_decoder_sub_le_Cobham :
    Complexity.Cobham (fun v : Fin 2 → Word =>
      Complexity.pair [decide (wordValue (v 1) ≤ wordValue (v 0))]
        (wordValue (v 0) - wordValue (v 1)).bits) := by
  have happ (x y : Word) :
      wordValue (x ++ y) = wordValue x + 2^x.length * wordValue y := by
    induction x with
    | nil => simp [wordValue]
    | cons b x ih =>
      simp only [List.cons_append, wordValue, List.foldr_cons, List.length_cons, pow_succ]
      change (if b then 1 else 0) + 2 * wordValue (x ++ y) =
        (if b then 1 else 0) + 2 * wordValue x + (2^x.length * 2) * wordValue y
      rw [ih]
      ring
  have hz (n : ℕ) : wordValue (List.replicate n false) = 0 := by
    induction n <;> simp_all [List.replicate_succ, wordValue]
  have hbound (x : Word) : wordValue x < 2^x.length := by
    induction x with
    | nil => simp [wordValue]
    | cons b x ih =>
      change (if b then 1 else 0) + 2 * wordValue x < 2^(x.length+1)
      rw [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hnot (x : Word) :
      wordValue (x.map Bool.not) + wordValue x + 1 = 2^x.length := by
    induction x with
    | nil => simp [wordValue]
    | cons b x ih =>
      cases b <;> simp only [List.map_cons, Bool.not_false, Bool.not_true,
        wordValue, List.foldr_cons, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons, pow_succ] at * <;> omega
  have hmap : Complexity.Cobham (fun v : Fin 1 → Word => (v 0).map Bool.not) := by
    have hc (b : Bool) : Complexity.Cobham (fun v : Fin 2 → Word => b :: v 1) :=
      (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => .proj 1)).of_eq (fun _ => rfl)
    have hr (x : Word) (v : Fin 0 → Word) :
        Complexity.recNotation (fun _ : Fin 0 → Word => [])
          (fun v : Fin 2 → Word => true :: v 1)
          (fun v : Fin 2 → Word => false :: v 1) x v = x.map Bool.not := by
      induction x with
      | nil => rfl
      | cons b x ih => cases b <;> simp [Complexity.recNotation, ih]
    refine (Complexity.Cobham.boundedRec (n := 0) .empty (hc true) (hc false)
      (.proj 0) ?_).of_eq ?_
    · intro x v
      simp [hr]
    · intro v
      rw [hr]
  let r : (Fin 2 → Word) → Word := fun v => v 0 ++ v 1
  let y : (Fin 2 → Word) → Word := fun v => Complexity.padTo (r v) (v 1)
  let c : (Fin 2 → Word) → Word := fun v => (y v).map Bool.not
  let s : (Fin 2 → Word) → Word := fun v => binaryAdd (binaryAdd (v 0) (c v)) [true]
  let flag : (Fin 2 → Word) → Word := fun v =>
    Complexity.notBit (Complexity.Cobham.lenLeFlag (r v) (wordValue (s v)).bits)
  have hyval (v : Fin 2 → Word) : wordValue (y v) = wordValue (v 1) := by
    dsimp [y]
    rw [Complexity.padTo_eq_append _ _ (by simp [r]), happ, hz]
    omega
  have hcval (v : Fin 2 → Word) :
      wordValue (c v) + wordValue (v 1) + 1 = 2^(r v).length := by
    have h := hnot (y v)
    simpa only [c, hyval, y, Complexity.padTo_length] using h
  have hsval (v : Fin 2 → Word) :
      wordValue (s v) + wordValue (v 1) = wordValue (v 0) + 2^(r v).length := by
    dsimp [s]
    rw [binary_add_correct, binary_add_correct]
    have h := hcval v
    rw [show wordValue [true] = 1 by rfl]
    omega
  have hflag (v : Fin 2 → Word) :
      flag v = [decide (wordValue (v 1) ≤ wordValue (v 0))] := by
    have he : (wordValue (s v)).bits.length ≤ (r v).length ↔
        wordValue (v 0) < wordValue (v 1) := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      have h := hsval v
      omega
    dsimp [flag]
    rcases Complexity.Cobham.lenLeFlag_flag (r v) (wordValue (s v)).bits with h | h
    · have hh := he.mp ((Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mp h)
      simp [h, Complexity.notBit, show ¬ wordValue (v 1) ≤ wordValue (v 0) by omega]
    · have hh : ¬ (wordValue (s v)).bits.length ≤ (r v).length := by
        intro hh
        have ht := (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mpr hh
        simp [h] at ht
      have hh' : wordValue (v 1) ≤ wordValue (v 0) := by omega
      simp [h, Complexity.notBit, hh']
  have hlow (v : Fin 2 → Word) (h : wordValue (v 1) ≤ wordValue (v 0)) :
      wordValue ((s v).take (r v).length) = wordValue (v 0) - wordValue (v 1) := by
    rw [(binary_shift_correct (s v) (r v).length).2]
    have hs := hsval v
    have hx : wordValue (v 0) < 2^(r v).length :=
      (hbound _).trans_le (Nat.pow_le_pow_right (by decide) (by simp [r]))
    have he : wordValue (s v) =
        (wordValue (v 0) - wordValue (v 1)) + 2^(r v).length := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hr : Complexity.Cobham r := Complexity.Cobham.appendFn (.proj 0) (.proj 1)
  have hy : Complexity.Cobham y := Complexity.Cobham.padFn hr (.proj 1)
  have hc : Complexity.Cobham c :=
    (Complexity.Cobham.comp hmap (fun _ : Fin 1 => hy)).of_eq (fun _ => rfl)
  have hs : Complexity.Cobham s :=
    (Complexity.Cobham.comp₂ close_helper_add_Cobham
      (Complexity.Cobham.comp₂ close_helper_add_Cobham (.proj 0) hc)
      (Complexity.Cobham.const [true])).of_eq (fun _ => rfl)
  have hf : Complexity.Cobham flag := Complexity.Cobham.notFn
    (Complexity.Cobham.lenLeFlag_mem hr (close_helper_decoder_normalize_Cobham hs))
  have hd := Complexity.Cobham.iteFn hf
    (close_helper_decoder_normalize_Cobham (Complexity.Cobham.takeFn hr hs)) .empty
  have hd' : Complexity.Cobham (fun v : Fin 2 → Word =>
      (wordValue (v 0) - wordValue (v 1)).bits) := by
    refine hd.of_eq ?_
    intro v
    rw [hflag]
    by_cases h : wordValue (v 1) ≤ wordValue (v 0)
    · simp [h, Complexity.caseBit₀, hlow v h]
    · have hz : wordValue (v 0) - wordValue (v 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h, Complexity.caseBit₀, hz]
  exact (Complexity.Cobham.comp₂ Complexity.Cobham.pairing hf hd').of_eq
    (fun v => by rw [hflag]; rfl)

/-- A single binary-register decoder update. The scale is supplied as a binary
register, so this statement contains no exponentiation by a variable numeric
exponent and no decoding iteration. -/
theorem close_helper_decoder_dyadic_step_FP :
    Complexity.Cobham.FPn (fun v : Fin 7 → Word =>
      let G := wordValue (v 0)
      let j := wordValue (v 1)
      let lo := wordValue (v 3)
      let width := wordValue (v 4)
      let scale := wordValue (v 5) * G
      let cut := lo * G + width * (G-j)
      let bit := decide (¬ (bigValue (v 2) * scale < cut * 2^(v 2).length))
      Complexity.pair (v 6 ++ [bit])
        (Complexity.pair (if bit then cut.bits else (lo * G).bits)
          (Complexity.pair (if bit then (width * j).bits else (width * (G-j)).bits)
            scale.bits))) := by
  have hbits (n : ℕ) : wordValue n.bits = n := by
    induction n using Nat.binaryRec' with
    | zero => simp [wordValue]
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      change (if b then 1 else 0) + 2 * wordValue n.bits = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit, Nat.add_comm]
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hpair {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => Complexity.pair (a v) (b v)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.pairing ha hb).of_eq (fun _ => rfl)
  have hadd {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => (wordValue (a v) + wordValue (b v)).bits) := by
    exact (close_helper_decoder_normalize_Cobham
      (Complexity.Cobham.comp₂ close_helper_add_Cobham ha hb)).of_eq
        (fun v => by rw [binary_add_correct]; rfl)
  have hmul {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => (wordValue (a v) * wordValue (b v)).bits) := by
    have hm := happly (Complexity.FP_subset_CobhamFP close_helper_mul_pair_FP)
      (hpair ha hb)
    exact (close_helper_decoder_normalize_Cobham hm).of_eq
      (fun v => by simp only [Complexity.pairFst_pair, Complexity.pairSnd_pair,
        binary_mul_correct])
  have hfst := Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP
  have hsnd := Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP
  have hsub {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => (wordValue (a v) - wordValue (b v)).bits) := by
    exact (happly hsnd
      (Complexity.Cobham.comp₂ close_helper_decoder_sub_le_Cobham ha hb)).of_eq
        (fun v => by simp only [Complexity.pairSnd_pair]; rfl)
  have hle {k : ℕ} {a b : (Fin k → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => [decide (wordValue (b v) ≤ wordValue (a v))]) := by
    exact (happly hfst
      (Complexity.Cobham.comp₂ close_helper_decoder_sub_le_Cobham ha hb)).of_eq
        (fun v => by simp only [Complexity.pairFst_pair]; rfl)
  have hrev : (fun w : Word => w.reverse) ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP Complexity.reverse_mem_FP
  have hbig (w : Word) : wordValue w.reverse = bigValue w := by
    simp only [wordValue, bigValue, List.foldr_reverse]
    congr 1
    funext n b
    exact Nat.add_comm _ _
  have hshift (n : ℕ) (w : Word) :
      wordValue (List.replicate n false ++ w) = 2^n * wordValue w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append]
      change 0 + 2 * wordValue (List.replicate n false ++ w) = _
      rw [Nat.zero_add, ih, pow_succ]
      ring
  let gap : (Fin 7 → Word) → Word := fun v =>
    (wordValue (v 0) - wordValue (v 1)).bits
  let low : (Fin 7 → Word) → Word := fun v =>
    (wordValue (v 3) * wordValue (v 0)).bits
  let leftWidth : (Fin 7 → Word) → Word := fun v =>
    (wordValue (v 4) * (wordValue (v 0) - wordValue (v 1))).bits
  let rightWidth : (Fin 7 → Word) → Word := fun v =>
    (wordValue (v 4) * wordValue (v 1)).bits
  let scale : (Fin 7 → Word) → Word := fun v =>
    (wordValue (v 5) * wordValue (v 0)).bits
  let cut : (Fin 7 → Word) → Word := fun v =>
    (wordValue (v 3) * wordValue (v 0) +
      wordValue (v 4) * (wordValue (v 0) - wordValue (v 1))).bits
  let bit : (Fin 7 → Word) → Bool := fun v =>
    decide (¬ (bigValue (v 2) * (wordValue (v 5) * wordValue (v 0)) <
      (wordValue (v 3) * wordValue (v 0) +
        wordValue (v 4) * (wordValue (v 0) - wordValue (v 1))) * 2^(v 2).length))
  have hgap : Complexity.Cobham gap := hsub (.proj 0) (.proj 1)
  have hlow : Complexity.Cobham low := hmul (.proj 3) (.proj 0)
  have hleft : Complexity.Cobham leftWidth :=
    (hmul (.proj 4) hgap).of_eq (fun v => by simp only [gap, hbits]; rfl)
  have hright : Complexity.Cobham rightWidth := hmul (.proj 4) (.proj 1)
  have hscale : Complexity.Cobham scale := hmul (.proj 5) (.proj 0)
  have hcut : Complexity.Cobham cut :=
    (hadd hlow hleft).of_eq (fun v => by simp only [low, leftWidth, hbits]; rfl)
  have hlhs := hmul (happly hrev (Complexity.Cobham.proj (2 : Fin 7))) hscale
  have hrhs := Complexity.Cobham.appendFn
    (Complexity.Cobham.zeroBlockFn (Complexity.Cobham.proj (2 : Fin 7))) hcut
  have hbit : Complexity.Cobham (fun v => [bit v]) := by
    refine (hle hlhs hrhs).of_eq ?_
    intro v
    simp only [hshift, hbits, hbig, scale, cut, bit, Nat.not_lt]
    rw [Nat.mul_comm (2^(v 2).length)]
  have hite {a b : (Fin 7 → Word) → Word}
      (ha : Complexity.Cobham a) (hb : Complexity.Cobham b) :
      Complexity.Cobham (fun v => if bit v then a v else b v) := by
    refine (Complexity.Cobham.iteFn hbit ha hb).of_eq ?_
    intro v
    cases bit v <;> rfl
  apply Complexity.Cobham.cobham_imp_FPn
  exact (hpair (Complexity.Cobham.appendFn (.proj 6) hbit)
    (hpair (hite hcut hlow) (hpair (hite hright hleft) hscale))).of_eq (fun _ => rfl)

/-- The interval decoding loop for an already polynomial-time binary base and
binary index function. The output ruler is physical; the interval width bound
applies only to prefixes within that ruler. There is no machine evaluation,
parameter construction, sample-count loop, or resource validation here. -/
theorem close_helper_decoder_bounded_arithmetic_FP {k : ℕ}
    (G : (Fin k → Word) → ℕ) (q : (Fin k → Word) → Word → ℕ)
    (ruler payload : (Fin k → Word) → Word)
    (hG_FP : Complexity.Cobham.FPn (fun v => (G v).bits))
    (hq_FP : Complexity.Cobham.FPn
      (fun v : Fin (k+1) → Word => (q (Fin.tail v) (v 0)).bits))
    (hruler_FP : Complexity.Cobham.FPn ruler)
    (hpayload_FP : Complexity.Cobham.FPn payload)
    (hq : ∀ v u, 1 ≤ q v u ∧ q v u < G v) :
    Complexity.Cobham.FPn (fun v => arithmeticDecode (G v) (q v)
      (ruler v).length (bigValue (payload v)) (2^(payload v).length)) := by
  have hbits (n : ℕ) : wordValue n.bits = n := by
    induction n using Nat.binaryRec' with
    | zero => simp [wordValue]
    | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      change (if b then 1 else 0) + 2 * wordValue n.bits = Nat.bit b n
      rw [ih]
      cases b <;> simp [Nat.bit, Nat.add_comm]
  let next : (Fin k → Word) → ArithmeticState × Word → ArithmeticState × Word :=
    fun v st =>
      let j := q v st.2
      let bit := decide (¬ (bigValue (payload v) * (G v)^(st.1.depth+1) <
        (st.1.lo * G v + st.1.width * (G v-j)) * 2^(payload v).length))
      (intervalStep (G v) j bit st.1, st.2 ++ [bit])
  let run : (Fin k → Word) → ℕ → ArithmeticState × Word := fun v n =>
    (List.range n).foldl (fun st _ => next v st) (⟨0,1,0⟩, [])
  have run_zero (v : Fin k → Word) : run v 0 = (⟨0,1,0⟩, []) := rfl
  have run_succ (v : Fin k → Word) (n : ℕ) : run v (n+1) = next v (run v n) := by
    simp [run, List.range_succ, List.foldl_append]
  have hinvariant (v : Fin k → Word) (n : ℕ) :
      (run v n).1.depth = n ∧ (run v n).2.length = n ∧
      (run v n).1.lo + (run v n).1.width ≤ (G v)^n := by
    induction n with
    | zero => simp [run_zero]
    | succ n ih =>
      let st := run v n
      let j := q v st.2
      have hj : j ≤ G v := (hq v st.2).2.le
      have hb : (st.1.lo + st.1.width) * G v ≤ (G v)^(n+1) := by
        simpa only [pow_succ] using Nat.mul_le_mul_right (G v) ih.2.2
      have hs : st.1.lo * G v + st.1.width * (G v-j) + st.1.width*j =
          (st.1.lo + st.1.width) * G v := by
        calc
          _ = st.1.lo * G v + st.1.width * ((G v-j)+j) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hj]; ring
      rw [run_succ]
      dsimp only [next]
      let b : Bool := decide (¬ (bigValue (payload v) * (G v)^(st.1.depth+1) <
        (st.1.lo * G v + st.1.width * (G v-j)) * 2^(payload v).length))
      change (intervalStep (G v) j b st.1).depth = n+1 ∧
        (st.2 ++ [b]).length = n+1 ∧
        (intervalStep (G v) j b st.1).lo +
          (intervalStep (G v) j b st.1).width ≤ (G v)^(n+1)
      cases b <;> simp only [intervalStep, Bool.false_eq_true, ite_false, ite_true,
        List.length_append, List.length_singleton]
      · refine ⟨by exact congrArg (fun d => d+1) ih.1,
          by exact congrArg (fun d => d+1) ih.2.1, ?_⟩
        apply le_trans _ hb
        nlinarith [Nat.sub_le (G v) j]
      · exact ⟨congrArg (fun d => d+1) ih.1,
          congrArg (fun d => d+1) ih.2.1, by rw [hs]; exact hb⟩
  let pack : (Fin k → Word) → ArithmeticState × Word → Word := fun v st =>
    Complexity.pair st.2 (Complexity.pair st.1.lo.bits
      (Complexity.pair st.1.width.bits ((G v)^st.1.depth).bits))
  have happly {n : ℕ} {f : Word → Word} {g : (Fin n → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hfst := Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP
  have hsnd := Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP
  have hparams {f : (Fin k → Word) → Word} (hf : Complexity.Cobham f) :
      Complexity.Cobham (fun v : Fin (k+2) → Word => f (Fin.tail (Fin.tail v))) :=
    (Complexity.Cobham.comp hf
      (fun i : Fin k => Complexity.Cobham.proj i.succ.succ)).of_eq (fun _ => rfl)
  let fields : Fin 7 → (Fin (k+2) → Word) → Word :=
    ![(fun v => (G (Fin.tail (Fin.tail v))).bits),
      (fun v => (q (Fin.tail (Fin.tail v)) (Complexity.pairFst (v 1))).bits),
      (fun v => payload (Fin.tail (Fin.tail v))),
      (fun v => Complexity.pairFst (Complexity.pairSnd (v 1))),
      (fun v => Complexity.pairFst (Complexity.pairSnd (Complexity.pairSnd (v 1)))),
      (fun v => Complexity.pairSnd (Complexity.pairSnd (Complexity.pairSnd (v 1)))),
      (fun v => Complexity.pairFst (v 1))]
  have hqstep : Complexity.Cobham (fields 1) := by
    have h := Complexity.Cobham.comp (Complexity.Cobham.FPn_imp_cobham hq_FP)
      (gs := Fin.cons (fun v : Fin (k+2) → Word => Complexity.pairFst (v 1))
        (fun i : Fin k => fun v => v i.succ.succ))
      (by intro i; refine Fin.cases ?_ (fun j => ?_) i
          · exact happly hfst (.proj 1)
          · exact .proj j.succ.succ)
    exact h.of_eq (fun _ => rfl)
  have hfields (i : Fin 7) : Complexity.Cobham (fields i) := by
    fin_cases i
    · exact hparams (Complexity.Cobham.FPn_imp_cobham hG_FP)
    · exact hqstep
    · exact hparams (Complexity.Cobham.FPn_imp_cobham hpayload_FP)
    · exact happly hfst (happly hsnd (.proj 1))
    · exact happly hfst (happly hsnd (happly hsnd (.proj 1)))
    · exact happly hsnd (happly hsnd (happly hsnd (.proj 1)))
    · exact happly hfst (.proj 1)
  obtain ⟨update, hupdate, update_eq⟩ := Complexity.Cobham.exists_mem_FP_encodeVec
    close_helper_decoder_dyadic_step_FP
  let step : (Fin (k+2) → Word) → Word := fun v =>
    update (Complexity.Cobham.encodeVec (fun i => fields i v))
  have hstep : Complexity.Cobham step := by
    have hu := Complexity.FP_subset_CobhamFP hupdate
    exact happly hu (Complexity.Cobham.comp Complexity.Cobham.encodeVec_mem hfields)
  let init : (Fin k → Word) → Word := fun _ =>
    Complexity.pair [] (Complexity.pair [] (Complexity.pair [true] [true]))
  have hinit : Complexity.Cobham init := Complexity.Cobham.const _
  have step_pack (v : Fin k → Word) (x : Word) (st : ArithmeticState × Word) :
      step (Fin.cons x (Fin.cons (pack v st) v)) = pack v (next v st) := by
    dsimp only [step]
    rw [update_eq]
    simp only [fields, Matrix.cons_val, Fin.cons_zero, Fin.cons_one,
      Fin.tail_cons, pack, Complexity.pairFst_pair, Complexity.pairSnd_pair, hbits]
    dsimp only [next, pack]
    rw [pow_succ]
    generalize hbit : decide (¬ (bigValue (payload v) * ((G v)^st.1.depth * G v) <
      (st.1.lo * G v + st.1.width * (G v-q v st.2)) * 2^(payload v).length)) = b
    cases b <;> simp [intervalStep, pow_succ]
  have hrec (x : Word) (v : Fin k → Word) :
      Complexity.recNotation init step step x v = pack v (run v x.length) := by
    induction x with
    | nil => simp [run_zero, init, pack]
    | cons b x ih =>
      simp only [Complexity.recNotation_cons, Bool.cond_self, ih, step_pack,
        List.length_cons, run_succ]
  have hsize (v : Fin k → Word) (n t : ℕ) (ht : t ≤ (G v)^n) :
      t.bits.length ≤ n * (G v).bits.length + 1 := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    have hg : G v ≤ 2^(G v).bits.length := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.lt_size_self _).le
    have hp := Nat.pow_le_pow_left hg n
    rw [← pow_mul] at hp
    have he : 0 < 2^((G v).bits.length*n) := by positivity
    rw [pow_succ, Nat.mul_comm n (G v).bits.length]
    omega
  let bound : (Fin (k+1) → Word) → Word := fun v =>
    Complexity.smash (true :: v 0)
      (List.replicate 12 true ++
        (G (Fin.tail v)).bits ++ (G (Fin.tail v)).bits ++
        (G (Fin.tail v)).bits ++ (G (Fin.tail v)).bits ++ (G (Fin.tail v)).bits)
  have hbase : Complexity.Cobham (fun v : Fin (k+1) → Word => (G (Fin.tail v)).bits) :=
    (Complexity.Cobham.comp (Complexity.Cobham.FPn_imp_cobham hG_FP)
      (fun i : Fin k => Complexity.Cobham.proj i.succ)).of_eq (fun _ => rfl)
  have hbound : Complexity.Cobham bound := by
    exact (Complexity.Cobham.comp₂ Complexity.Cobham.smash
      ((Complexity.Cobham.comp (.bit true) (fun _ : Fin 1 => .proj 0)).of_eq
        (fun _ => rfl))
      (Complexity.Cobham.appendFn
        (Complexity.Cobham.appendFn
          (Complexity.Cobham.appendFn
            (Complexity.Cobham.appendFn
              (Complexity.Cobham.appendFn (Complexity.Cobham.const _) hbase) hbase)
            hbase) hbase) hbase)).of_eq (fun _ => rfl)
  have hfit (x : Word) (v : Fin k → Word) :
      (Complexity.recNotation init step step x v).length ≤ (bound (Fin.cons x v)).length := by
    rw [hrec]
    obtain ⟨hd, hl, hb⟩ := hinvariant v x.length
    have hlo := hsize v x.length (run v x.length).1.lo (by omega)
    have hwi := hsize v x.length (run v x.length).1.width (by omega)
    have hsc := hsize v x.length ((G v)^x.length) le_rfl
    simp only [pack, Complexity.pair_length, hd, hl]
    simp only [bound, Fin.cons_zero, Fin.tail_cons, Complexity.smash_length,
      List.length_cons, List.length_append, List.length_replicate]
    nlinarith
  have hr := Complexity.Cobham.boundedRec hinit hstep hstep hbound hfit
  have hdecode : Complexity.Cobham (fun v : Fin k → Word =>
      Complexity.pairFst (pack v (run v (ruler v).length))) := by
    let args : Fin (k+1) → (Fin k → Word) → Word :=
      Fin.cons ruler (fun i v => v i)
    refine (happly hfst (Complexity.Cobham.comp hr
      (gs := args)
      (by intro i; refine Fin.cases ?_ (fun j => ?_) i
          · exact Complexity.Cobham.FPn_imp_cobham hruler_FP
          · exact .proj j))).of_eq ?_
    intro v
    have hv : (fun i => args i v) =
        Fin.cons (ruler v) v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [args, Fin.cons_zero]
      · simp only [args, Fin.cons_succ]
    rw [hv, Fin.cons_zero, Fin.tail_cons, hrec]
  have haux (v : Fin k → Word) (xs : List ℕ) (st : ArithmeticState) (w : Word) :
      (xs.foldl (fun st _ => next v st) (st,w)).2 =
        arithmeticDecodeAux (G v) (q v) (bigValue (payload v))
          (2^(payload v).length) xs.length st w := by
    induction xs generalizing st w with
    | nil => rfl
    | cons x xs ih =>
      simpa only [List.foldl_cons, List.length_cons, arithmeticDecodeAux, next] using
        ih (next v (st,w)).1 (next v (st,w)).2
  apply Complexity.Cobham.cobham_imp_FPn
  refine hdecode.of_eq ?_
  intro v
  simpa only [pack, Complexity.pairFst_pair, run, List.length_range, arithmeticDecode]
    using haux v (List.range (ruler v).length) ⟨0,1,0⟩ []

/-- The compressed numerical core on a fixed ten-field tuple. All loop resources
are physical word lengths; the exponent is checked against the power pad before
constructing parameters. This statement has neither code parsing nor a literal
branch. The seed is arbitrary, and the virtual machine table is fixed. -/
theorem close_helper_decoder_numeric_FP (V : StreamMachine)
    (h_boundedIteration_FP : ∀ (F init ruler width : Word → Word)
      (_hF : F ∈ Complexity.FP) (_hinit : init ∈ Complexity.FP)
      (_hruler : ruler ∈ Complexity.FP) (_hwidth : width ∈ Complexity.FP)
      (_hbound : ∀ z, ∀ j ≤ (ruler z).length,
        (F^[j] (init z)).length ≤ (width z).length),
      (fun z => F^[(ruler z).length] (init z)) ∈ Complexity.FP)
    (_hwidth : ∀ (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (q : Word → ℕ)
      (_hq : ∀ v, 1 ≤ q v ∧ q v < (codingParams n a).G)
      (w : Word) (_hw : w.length ≤ n),
      let st := arithmeticState (codingParams n a).G q w;
        st.lo + st.width ≤ (codingParams n a).G ^ w.length ∧
        Nat.log2 st.lo ≤ w.length * Nat.log2 (codingParams n a).G ∧
        Nat.log2 st.width ≤ w.length * Nat.log2 (codingParams n a).G ∧
        payloadSize (codingParams n a).G st ≤
          w.length * (Nat.log2 (codingParams n a).G + 1) + 2) :
    Complexity.Cobham.FPn (fun v : Fin 10 → Word =>
      let program := v 0
      let z := v 1
      let coins := v 2
      let m := (v 3).length
      let n := (v 4).length
      let a := (v 5).length
      let s := (v 6).length
      let payload := v 7
      let power := (v 8).length
      let bound := (v 9).length
      if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 power ∧ m ≤ n then
        let p := codingParams n a
        let q := fun u => roundedCountExact p s
          ((List.range p.S).filter fun j =>
            numericSmooth V program a bound (z++u)
              (fun i => coins[(u.length*p.S+j)*(a+bound)+i]?.getD false)).length
        arithmeticDecode p.G q m (bigValue payload) (2^payload.length)
      else []) := by
  let valid : (Fin 10 → Word) → Prop := fun v =>
    0 < (v 4).length ∧ 2 ≤ (v 5).length ∧
      (v 5).length ≤ Nat.log2 (v 8).length ∧ (v 3).length ≤ (v 4).length
  let base : (Fin 10 → Word) → ℕ := fun v =>
    if valid v then (codingParams (v 4).length (v 5).length).G else 2
  let index : (Fin 10 → Word) → Word → ℕ := fun v u =>
    let p := codingParams (v 4).length (v 5).length
    roundedCountExact p (v 6).length
      ((List.range p.S).filter fun j =>
        numericSmooth V (v 0) (v 5).length (v 9).length (v 1 ++ u)
          (fun i => (v 2)[(u.length*p.S+j)*((v 5).length+(v 9).length)+i]?.getD
            false)).length
  let q : (Fin 10 → Word) → Word → ℕ := fun v u =>
    if valid v then index v u else 1
  let ruler : (Fin 10 → Word) → Word := fun v => if valid v then v 3 else []
  let checked : (Fin 10 → Word) → Word := fun v =>
    if valid v then true :: (base v).bits else false :: (base v).bits
  have hchecked : Complexity.Cobham checked := by
    have h := Complexity.Cobham.comp
      (Complexity.Cobham.FPn_imp_cobham close_helper_decoder_checked_base_FP)
      (gs := ![(fun v : Fin 10 → Word => v 3), (fun v => v 4),
        (fun v => v 5), (fun v => v 8)])
      (by intro i; fin_cases i <;> exact Complexity.Cobham.proj _)
    refine h.of_eq ?_
    intro v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    change (if valid v then true :: _ else false :: _) = checked v
    by_cases hv : valid v <;> simp [checked, base, hv]
  have hbase : Complexity.Cobham.FPn (fun v => (base v).bits) := by
    apply Complexity.Cobham.cobham_imp_FPn
    refine (Complexity.Cobham.tailFn hchecked).of_eq ?_
    intro v
    by_cases hv : valid v <;> simp [checked, hv]
  have hruler : Complexity.Cobham.FPn ruler := by
    apply Complexity.Cobham.cobham_imp_FPn
    refine (Complexity.Cobham.iteFn hchecked (.proj 3) .empty).of_eq ?_
    intro v
    by_cases hv : valid v <;> simp [checked, ruler, hv, Complexity.caseBit₀]
  have hq : Complexity.Cobham.FPn
      (fun v : Fin 11 → Word => (q (Fin.tail v) (v 0)).bits) := by
    have hcheck : Complexity.Cobham (fun v : Fin 11 → Word => checked (Fin.tail v)) :=
      (Complexity.Cobham.comp hchecked
        (fun i : Fin 10 => Complexity.Cobham.proj i.succ)).of_eq (fun _ => rfl)
    have hsample := Complexity.Cobham.comp
      (Complexity.Cobham.FPn_imp_cobham
        (close_helper_decoder_sample_index_FP V h_boundedIteration_FP))
      (gs := ![(fun v : Fin 11 → Word => v 1), (fun v => v 2), (fun v => v 3),
        (fun v => v 5), (fun v => v 6), (fun v => v 7), (fun v => v 9),
        (fun v => v 10), (fun v => v 0)])
      (by intro i; fin_cases i <;> exact Complexity.Cobham.proj _)
    apply Complexity.Cobham.cobham_imp_FPn
    refine (Complexity.Cobham.iteFn hcheck hsample
      (Complexity.Cobham.const (1 : ℕ).bits)).of_eq ?_
    intro v
    by_cases hv : valid (Fin.tail v)
    · have hc : 0 < (v 5).length ∧ 2 ≤ (v 6).length ∧
          (v 6).length ≤ Nat.log2 (v 9).length := by
        change 0 < (v 5).length ∧ 2 ≤ (v 6).length ∧
          (v 6).length ≤ Nat.log2 (v 9).length ∧
          (v 4).length ≤ (v 5).length at hv
        exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
      simp [checked, q, index, hv, hc, Complexity.caseBit₀, Fin.tail]
    · simp [checked, q, hv, Complexity.caseBit₀]
  have hparams (n a : ℕ) : 2 ≤ (codingParams n a).G := by
    have hr : 1 ≤ nextPower (max 16 (max (4*n) (4*2^a))) := by
      unfold nextPower
      split
      · omega
      · exact Nat.one_le_pow _ _ (by decide)
    change 2 ≤ 4 * (nextPower (max 16 (max (4*n) (4*2^a))))^2
    nlinarith [Nat.pow_le_pow_left hr 2]
  have hindex (v : Fin 10 → Word) (u : Word) :
      1 ≤ index v u ∧ index v u < (codingParams (v 4).length (v 5).length).G := by
    have hg := hparams (v 4).length (v 5).length
    dsimp only [index, roundedCountExact]
    constructor
    · exact le_max_left _ _
    · apply max_lt
      · omega
      · exact (min_le_left _ _).trans_lt (by omega)
  have hqb : ∀ v u, 1 ≤ q v u ∧ q v u < base v := by
    intro v u
    by_cases hv : valid v
    · simpa [q, base, hv] using hindex v u
    · simp [q, base, hv]
  have hout := close_helper_decoder_bounded_arithmetic_FP base q ruler
    (fun v => v 7) hbase hq hruler (Complexity.Cobham.fpn_proj 7) hqb
  convert hout using 1
  funext v
  by_cases hv : valid v
  · simp [valid, base, q, index, ruler, hv]
  · simp [valid, base, q, ruler, hv, arithmeticDecode, arithmeticDecodeAux]

/-- Successful resource validation agrees with the ordinary code parser and
certifies the rulers required by the numerical core. -/
theorem close_helper_decoder_parseCodeWithPads_sound
    (nBound powerBound : ℕ) (code : Word) (tag : Bool) (m n a s k : ℕ)
    (payload : Word)
    (h : parseCodeWithPads nBound powerBound code = some (tag, m, n, a, s, k, payload)) :
    parseCode code = some (tag, m, n, a, s, k, payload) ∧
      (tag = true → 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 powerBound ∧
        m ≤ n ∧ payload.length = k) := by
  cases ht : code.head? with
  | none => simp [parseCodeWithPads, ht] at h
  | some tag' =>
    cases hm : parseGamma code.tail with
    | none => simp [parseCodeWithPads, ht, hm] at h
    | some mc =>
      rcases mc with ⟨m', c⟩
      cases tag'
      · by_cases hc : c.length = m'
        · simp only [parseCodeWithPads, ht, List.drop_one, hm, Bool.not_eq_eq_eq_not,
            Bool.not_true, Prod.mk.eta, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, Bool.false_eq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp [parseCode, ht, hm, hc]
        · simp [parseCodeWithPads, ht, hm, hc] at h
      · cases hn : parseGamma c with
        | none => simp [parseCodeWithPads, ht, hm, hn] at h
        | some nc =>
          rcases nc with ⟨n', c'⟩
          cases ha : parseGamma c' with
          | none => simp [parseCodeWithPads, ht, hm, hn, ha] at h
          | some ac =>
            rcases ac with ⟨a', c''⟩
            cases hs : parseGamma c'' with
            | none => simp [parseCodeWithPads, ht, hm, hn, ha, hs] at h
            | some sc =>
              rcases sc with ⟨s', c'''⟩
              cases hk : parseGamma c''' with
              | none => simp [parseCodeWithPads, ht, hm, hn, ha, hs, hk] at h
              | some kc =>
                rcases kc with ⟨k', payload'⟩
                by_cases hb : 0 < n' ∧ n' ≤ nBound ∧ 2 ≤ a' ∧
                    a' ≤ Nat.log2 powerBound
                · by_cases hc : m' ≤ n' ∧ s' < (codingParams n' a').M ∧
                      k' ≤ m' ∧ payload'.length = k'
                  · simp only [parseCodeWithPads, ht, List.drop_one, hm, Bool.not_eq_eq_eq_not,
                      Bool.not_true, Prod.mk.eta, Option.pure_def, Option.bind_eq_bind,
                      Option.bind_some, hn, ha, hb, true_and, hc, hs, and_self, ↓reduceIte, hk,
                      Bool.true_eq] at h
                    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    refine ⟨?_, fun _ => ⟨hb.1, hb.2.2.1, hb.2.2.2,
                      hc.1, hc.2.2.2⟩⟩
                    simp [parseCode, ht, hm, hn, ha, hs, hk,
                      hc.1, hb.2.2.1, hc.2.1, hc.2.2.1, hc.2.2.2]
                  · simp [parseCodeWithPads, ht, hm, hn, ha, hs, hk, hb, hc] at h
                · simp [parseCodeWithPads, ht, hm, hn, ha, hs, hb] at h

/-- The padded decoder driver of `V` is polynomial-time computable, given that the parser,
the binary arithmetic and bounded iteration are. -/
theorem decoder_padded_FP (V : StreamMachine)
    (h_boundedIteration_FP : ∀ (F init ruler width : Word → Word) (_hF : F ∈ Complexity.FP)
      (_hinit : init ∈ Complexity.FP) (_hruler : ruler ∈ Complexity.FP)
      (_hwidth : width ∈ Complexity.FP)
      (_hbound : ∀ z, ∀ j ≤ (ruler z).length, (F^[j] (init z)).length ≤ (width z).length),
    (fun z => F^[(ruler z).length] (init z)) ∈ Complexity.FP)
    (hwidth : ∀ (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (q : Word → ℕ) (_hq : ∀ v, 1 ≤ q v ∧ q v < (codingParams n a).G)
    (w : Word) (_hw : w.length ≤ n),
    let st := arithmeticState (codingParams n a).G q w;
      st.lo + st.width ≤ (codingParams n a).G ^ w.length ∧
      Nat.log2 st.lo ≤ w.length * Nat.log2 (codingParams n a).G ∧
      Nat.log2 st.width ≤ w.length * Nat.log2 (codingParams n a).G ∧
      payloadSize (codingParams n a).G st ≤ w.length * (Nat.log2 (codingParams n a).G + 1) + 2) :
    decoderPaddedDriver V ∈ Complexity.FP := by
  let validate : Word → Word := fun w =>
    match paddedFields w with
    | none => []
    | some (program, code, z, coins, n, power, bound) =>
      match parseCodeWithPads n power code with
      | none => []
      | some (tag, m, n', a, s, k, payload) =>
        if tag && (n' > n || 2^a > power) then []
        else if tag then
          true :: Complexity.Cobham.encodeVec
            ![program, z, coins, List.replicate m false, List.replicate n' false,
              List.replicate a false, List.replicate s false, payload,
              List.replicate power false, List.replicate bound false]
        else false :: payload
  have hv : validate ∈ Complexity.FP := close_helper_decoder_validate_FP
  obtain ⟨run, hr, hrun⟩ := Complexity.Cobham.exists_mem_FP_encodeVec
    (close_helper_decoder_numeric_FP V h_boundedIteration_FP hwidth)
  have htail : (fun w => (validate w).tail) ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP (Complexity.Cobham.tailFn
      (Complexity.FP_subset_CobhamFP hv))
  have hout := Complexity.Cobham.selectHeadFn_mem_FP hv
    (Complexity.mem_FP_comp htail hr) htail
  convert hout using 1
  funext w
  cases hf : paddedFields w with
  | none => simp [decoderPaddedDriver, validate, hf, Complexity.Cobham.selectHead]
  | some fields =>
    rcases fields with ⟨program,code,z,coins,n,power,bound⟩
    cases hp : parseCodeWithPads n power code with
    | none => simp [decoderPaddedDriver, validate, hf, hp, Complexity.Cobham.selectHead]
    | some parsed =>
      rcases parsed with ⟨tag,m,n',a,s,k,payload⟩
      obtain ⟨hcode, hresources⟩ := close_helper_decoder_parseCodeWithPads_sound
        n power code tag m n' a s k payload hp
      cases tag
      · simp [decoderPaddedDriver, validate, hf, hp, numericDecoder, hcode,
          Complexity.Cobham.selectHead]
      · by_cases hguard : n' > n ∨ 2^a > power
        · simp [decoderPaddedDriver, validate, hf, hp, hguard,
            Complexity.Cobham.selectHead]
        · have hvalid := hresources rfl
          simp only [decoderPaddedDriver, hf, hp, Bool.true_and, decide_eq_true_eq,
            Bool.or_eq_true, decide_eq_true_eq, hguard, ↓reduceIte, validate,
            Complexity.Cobham.selectHead, List.head?_cons, List.tail_cons,
            Function.comp_apply]
          rw [hrun]
          simp [numericDecoder, hcode, hvalid.1, hvalid.2.1, hvalid.2.2.1,
            hvalid.2.2.2.1, hvalid.2.2.2.2]

/-- The padded decoder driver of `V` satisfies its specification `decoderPaddedSpec`. -/
theorem decoder_padded_law (V : StreamMachine)
    (h_gamma_roundtrip : ∀ (j : ℕ) (rest : Word),
    parseGamma (gamma j ++ rest) = some (j, rest)) :
    decoderPaddedSpec V (decoderPaddedDriver V) := by
  classical
  -- A t-step run only reads coin positions strictly below t.
  have hcursor (d z : Word) (c : ℕ → Bool) (t : ℕ) :
      (streamRun V ⟨fun i => d[i]?, z, c⟩ t (initialCfg V false)).coinCursor ≤ t := by
    have hstep (cfg : StreamCfg) :
        (stepFrozen V ⟨fun i => d[i]?, z, c⟩ cfg).coinCursor ≤ cfg.coinCursor + 1 := by
      unfold stepFrozen
      split
      · simp
      · cases V.table[cfg.state]?.getD .halt <;> simp
    induction t with
    | zero => simp [streamRun, initialCfg]
    | succ t ih =>
      exact (hstep _).trans (Nat.add_le_add_right ih 1)
  have hrun (t : ℕ) (d z : Word) (c c' : ℕ → Bool)
      (hc : ∀ i < t, c i = c' i) :
      streamRun V ⟨fun i => d[i]?, z, c⟩ t (initialCfg V false) =
        streamRun V ⟨fun i => d[i]?, z, c'⟩ t (initialCfg V false) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have heq := ih (fun i hi => hc i (by omega))
      change stepFrozen V ⟨fun i => d[i]?, z, c⟩
        (streamRun V ⟨fun i => d[i]?, z, c⟩ t (initialCfg V false)) =
        stepFrozen V ⟨fun i => d[i]?, z, c'⟩
          (streamRun V ⟨fun i => d[i]?, z, c'⟩ t (initialCfg V false))
      rw [heq]
      have hb := hcursor d z c' t
      have hcoin := hc _ (show
        (streamRun V ⟨fun i => d[i]?, z, c'⟩ t (initialCfg V false)).coinCursor < t+1
        by omega)
      unfold stepFrozen
      split
      · rfl
      · cases V.table[(streamRun V ⟨fun i => d[i]?, z, c'⟩ t
          (initialCfg V false)).state]?.getD .halt <;> simp [hcoin]
  have hfreeze (inputs : StreamInputs) (t T : ℕ) (ht : t ≤ T)
      (hs : (streamRun V inputs t (initialCfg V false)).stopped = true) :
      streamRun V inputs T (initialCfg V false) =
        streamRun V inputs t (initialCfg V false) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => simp
    | succ k ih =>
      change stepFrozen V inputs (streamRun V inputs (t+k) (initialCfg V false)) = _
      rw [ih (Nat.le_add_right _ _)]
      simp [stepFrozen, hs]
  have heval (L : Predictor (streamInterface V)) (h : Word) (T : ℕ)
      (ht : L.clock h.length ≤ T) (coins : ℕ → Bool) :
      (streamInterface V).rEval T L.program h (fun i => coins i.val) =
        (streamInterface V).rEval (L.clock h.length) L.program h
          (fun i => coins i.val) := by
    let t := L.clock h.length
    let r : Bits t := fun i => coins i.val
    let R : Bits T := fun i => coins i.val
    obtain ⟨b, hb⟩ := L.total h r
    have hshort :
        streamRun V ⟨fun i => L.program[i]?, h, seedStream R⟩ t (initialCfg V false) =
          streamRun V ⟨fun i => L.program[i]?, h, seedStream r⟩ t (initialCfg V false) := by
      apply hrun
      intro i hi
      simp [seedStream, hi, lt_of_lt_of_le hi ht, r, R]
    have hs : (streamRun V ⟨fun i => L.program[i]?, h, seedStream r⟩ t
        (initialCfg V false)).stopped = true := by
      by_contra hs
      simp [streamInterface, hs, t] at hb
    have hlong :
        streamRun V ⟨fun i => L.program[i]?, h, seedStream R⟩ T (initialCfg V false) =
          streamRun V ⟨fun i => L.program[i]?, h, seedStream r⟩ t (initialCfg V false) :=
      (hfreeze _ t T ht (by rw [hshort]; exact hs)).trans hshort
    change (if (streamRun V ⟨fun i => L.program[i]?, h, seedStream R⟩ T
      (initialCfg V false)).stopped then some (streamRun V
        ⟨fun i => L.program[i]?, h, seedStream R⟩ T (initialCfg V false)).output else none) = _
    rw [hlong]
    rfl
  -- Arithmetic decoding queries only prefixes up to the declared output length.
  have hdecode (G n : ℕ) (q q' : Word → ℕ)
      (hq : ∀ v, v.length ≤ n → q v = q' v) (num den m : ℕ)
      (st : ArithmeticState) (w : Word) (hm : m+w.length ≤ n) :
      arithmeticDecodeAux G q num den m st w =
        arithmeticDecodeAux G q' num den m st w := by
    induction m generalizing st w with
    | zero => rfl
    | succ m ih =>
      have hw : w.length ≤ n := by omega
      simp only [arithmeticDecodeAux, hq w hw]
      apply ih
      simp only [List.length_append, List.length_singleton]
      omega
  intro L n a code z r hn ha hcode
  have hword (w rest : Word) : parseWord (encodeWord w ++ rest) = some (w, rest) := by
    simp [parseWord, encodeWord, List.append_assoc, h_gamma_roundtrip]
  have hfields : paddedFields
      (decoderPaddedInput L.program code z (List.ofFn r) n (2^a) (sampleClock L z n)) =
        some (L.program, code, z, List.ofFn r, n, 2^a, sampleClock L z n) := by
    simp [paddedFields, decoderPaddedInput, List.append_assoc, hword,
      show parseWord (encodeWord (List.replicate (sampleClock L z n) false)) =
        some (List.replicate (sampleClock L z n) false, []) by
          simpa using hword (List.replicate (sampleClock L z n) false) []]
  have hcoins : (fun i => (List.ofFn r)[i]?.getD false) = seedStream r := by
    funext i
    simp only [List.getElem?_ofFn, seedStream]
    split <;> rfl
  unfold decoderPaddedDriver
  rw [hfields]
  rcases hcode with ⟨m, payload, hm, hp, rfl⟩ |
    ⟨m, s, k, payload, hm, hs, hk, hp, rfl⟩
  · have hparse : parseCode ([false] ++ gamma m ++ payload) =
        some (false, m, 0, 0, 0, m, payload) := by
      simp [parseCode, h_gamma_roundtrip, hp]
    have hparsePads : parseCodeWithPads n (2^a) ([false] ++ gamma m ++ payload) =
        some (false, m, 0, 0, 0, m, payload) := by
      simp [parseCodeWithPads, h_gamma_roundtrip, hp]
    simp only [hparsePads]
    simp only [numericDecoder, decoderOutput, hparse]
    simp
  · have hparse : parseCode
        ([true] ++ gamma m ++ gamma n ++ gamma a ++ gamma s ++ gamma k ++ payload) =
          some (true, m, n, a, s, k, payload) := by
      simp [parseCode, List.append_assoc, h_gamma_roundtrip, hm, ha, hs, hk, hp]
    have hparsePads : parseCodeWithPads n (2^a)
        ([true] ++ gamma m ++ gamma n ++ gamma a ++ gamma s ++ gamma k ++ payload) =
          some (true, m, n, a, s, k, payload) := by
      simp [parseCodeWithPads, List.append_assoc, h_gamma_roundtrip,
        hn, ha, hm, hs, hk, hp, Nat.log2_two_pow]
    have hsmooth (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
        numericSmooth V L.program a (sampleClock L z n) (z++v) coins =
          sampleSmooth L a (z++v) coins := by
      have hclock : L.clock (z++v).length ≤ sampleClock L z n := by
        simp only [List.length_append]
        exact Finset.single_le_sum (fun i _ => Nat.zero_le (L.clock (z.length+i.val)))
          (Finset.mem_univ (⟨v.length, by omega⟩ : Fin (n+1)))
      unfold numericSmooth sampleSmooth
      rw [heval L (z++v) (sampleClock L z n) hclock (fun i => coins (a+i))]
    let q : Word → ℕ := fun v => roundedCountExact (codingParams n a) s
      ((List.range (codingParams n a).S).filter fun j =>
        numericSmooth V L.program a (sampleClock L z n) (z++v)
          (fun i => seedStream r ((v.length*(codingParams n a).S+j)*
            (a+sampleClock L z n)+i))).length
    have hq (v : Word) (hv : v.length ≤ n) :
        q v = estimateIndex L n a s z (z++v) (seedStream r) := by
      simp only [q, estimateIndex, estimatorCount, List.length_append,
        Nat.add_sub_cancel_left]
      congr 1
      apply congrArg List.length
      apply List.filter_congr
      intro j hj
      exact hsmooth v hv _
    have hout : arithmeticDecode (codingParams n a).G q m (bigValue payload) (2^k) =
        arithmeticDecode (codingParams n a).G
          (fun v => estimateIndex L n a s z (z++v) (seedStream r)) m
            (bigValue payload) (2^k) := by
      apply hdecode
      · exact hq
      · simpa using hm
    simp only [hparsePads, gt_iff_lt, lt_self_iff_false,
      decide_false, Bool.or_false, Bool.true_and, Bool.false_eq_true, ite_false]
    rw [hcoins]
    simp only [numericDecoder, decoderOutput, hparse]
    change (some (arithmeticDecode (codingParams n a).G q m (bigValue payload)
      (2^k))).getD [] = (some (arithmeticDecode (codingParams n a).G
        (fun v => estimateIndex L n a s z (z++v) (seedStream r)) m
          (bigValue payload) (2^k))).getD []
    rw [hout]

/-- The code `gamma j` has length at most `2 * j + 3`. -/
lemma close_helper_padding_gamma (j : ℕ) : (gamma j).length ≤ 2*j+3 := by
  rw [gamma_length]
  unfold E
  have := Nat.log2_le_self (j+1)
  omega

/-- The next power of two above a positive `x` is at most `2 * x`. -/
lemma close_helper_padding_nextPower (x : ℕ) (hx : 0 < x) : nextPower x ≤ 2*x := by
  by_cases hsmall : x ≤ 1
  · simp only [nextPower, ite_eq_left hsmall]
    omega
  · simp only [nextPower, ite_eq_right hsmall, pow_succ]
    have := Nat.log2_self_le (show x-1 ≠ 0 by omega)
    omega

/-- The coding parameters `M` and `S` are polynomially bounded in any `N` with
`n ≤ N` and `2 ^ a ≤ N`. -/
lemma close_helper_padding_params (n a N : ℕ) (hn : 0 < n) (hN : 1 ≤ N)
    (hnN : n ≤ N) (hpN : 2 ^ a ≤ N) :
    (codingParams n a).M ≤ 128*N^2 ∧
    (codingParams n a).S ≤ (32*2*32^3)^3*N^12 := by
  have hell : (codingParams n a).ell ≤ 2*N :=
    (close_helper_padding_nextPower n hn).trans (Nat.mul_le_mul_left 2 hnN)
  have hR : (codingParams n a).R ≤ 32*N := by
    let x := max 16 (max (4*n) (4*2^a))
    have hx : 0 < x := lt_of_lt_of_le (by decide : 0 < 16) (le_max_left _ _)
    have hxN : x ≤ 16*N := by
      dsimp only [x]
      refine max_le ?_ (max_le ?_ ?_) <;> omega
    exact (close_helper_padding_nextPower x hx).trans (by omega)
  constructor
  · change 2*(codingParams n a).ell*(codingParams n a).R ≤ _
    calc
      _ ≤ 2*(2*N)*(32*N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hell) hR
      _ = 128*N^2 := by ring
  · change (32*(codingParams n a).ell*(codingParams n a).R^3)^3 ≤ _
    calc
      _ ≤ (32*(2*N)*(32*N)^3)^3 :=
        Nat.pow_le_pow_left
          (Nat.mul_le_mul (Nat.mul_le_mul_left 32 hell) (Nat.pow_le_pow_left hR 3)) 3
      _ = (32*2*32^3)^3*N^12 := by ring

/-- A constructed code has length at most `1000 * N ^ 2` when its parameters are bounded
by `N`. -/
lemma close_helper_padding_code (n a N : ℕ) (code : Word) (hN : 1 ≤ N)
    (hnN : n ≤ N) (haN : a ≤ N) (hM : (codingParams n a).M ≤ 128 * N ^ 2)
    (hcode : ConstructedCode n a code) : code.length ≤ 1000*N^2 := by
  have hN2 : N ≤ N^2 := Nat.le_pow (by decide)
  have h1N2 : 1 ≤ N^2 := hN.trans hN2
  rcases hcode with ⟨m, w, hm, hw, rfl⟩ | ⟨m, s, k, payload, hm, hs, hk, hp, rfl⟩
  · simp only [List.length_append, List.length_singleton, hw]
    have := close_helper_padding_gamma m
    have := hm.trans hnN |>.trans hN2
    omega
  · simp only [List.length_append, List.length_singleton, hp]
    have hmN := hm.trans hnN |>.trans hN2
    have hnN2 := hnN.trans hN2
    have haN2 := haN.trans hN2
    have hkN := hk.trans hmN
    have hsN := hs.le.trans hM
    have := close_helper_padding_gamma m
    have := close_helper_padding_gamma n
    have := close_helper_padding_gamma a
    have := close_helper_padding_gamma s
    have := close_helper_padding_gamma k
    omega

/-- If the predictor clock is bounded by `c * (m + 1) ^ d`, the total sampling clock is at
most `c * N ^ (d + 1)` for `z.length + n + 1 ≤ N`. -/
lemma close_helper_padding_sample {U : MachineInterface} (L : Predictor U) (z : Word)
    (n N c d : ℕ) (hclock : ∀ m, L.clock m ≤ c * (m + 1) ^ d)
    (hN : z.length + n + 1 ≤ N) : sampleClock L z n ≤ c*N^(d+1) := by
  unfold sampleClock
  calc
    _ ≤ ∑ _ : Fin (n+1), c*N^d := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hclock (z.length+i.val)).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
    _ = (n+1)*(c*N^d) := by simp
    _ ≤ N*(c*N^d) := Nat.mul_le_mul_right _ (by omega)
    _ = c*N^(d+1) := by rw [pow_succ]; ring

/-- The padded decoder input has length at most three times the total length of its
components plus a constant. -/
lemma close_helper_padding_frame (program code advice coins : Word) (n power bound : ℕ) :
    (decoderPaddedInput program code advice coins n power bound).length ≤
      3*(program.length+code.length+advice.length+coins.length+n+power+bound)+21 := by
  have hencode (w : Word) : (encodeWord w).length ≤ 3*w.length+3 := by
    simp only [encodeWord, List.length_append]
    have := close_helper_padding_gamma w.length
    omega
  unfold decoderPaddedInput
  simp only [List.length_append]
  have h₁ := hencode program
  have h₂ := hencode code
  have h₃ := hencode advice
  have h₄ := hencode coins
  have h₅ := hencode (List.replicate n false)
  have h₆ := hencode (List.replicate power false)
  have h₇ := hencode (List.replicate bound false)
  simp only [List.length_replicate] at h₅ h₆ h₇
  omega

/-- For a polynomial-time predictor, the padded decoder input has length polynomial in
`|z| + n + 2 ^ a + 2`. -/
theorem decoder_numeric_padding (V : StreamMachine) (L : Predictor (streamInterface V))
    (hPPT : PolynomialClock L.clock) :
    ∃ C d : ℕ, 0 < C ∧ ∀ n a code z (r : Bits (codingCoinCount L n a z)),
      0 < n → 2 ≤ a → ConstructedCode n a code →
      (decoderPaddedInput L.program code z (List.ofFn r) n (2 ^ a)
        (sampleClock L z n)).length ≤ C * (z.length + n + 2 ^ a + 2) ^ d := by
  obtain ⟨c, d, hc, hclock⟩ := hPPT
  let K : ℕ := 32*2*32^3
  refine ⟨3*(L.program.length+1000+K^3*(c+1)+c+3)+21, d+14, by positivity, ?_⟩
  intro n a code z r hn ha hcode
  generalize hbase : z.length+n+2^a+2 = N
  have hpower : 0 < (2:ℕ)^a := pow_pos (by decide) _
  have hN : 1 ≤ N := by omega
  have hnN : n ≤ N := by omega
  have hzN : z.length ≤ N := by omega
  have hpN : 2^a ≤ N := by omega
  have haN : a ≤ N := (Nat.lt_two_pow_self.le).trans hpN
  obtain ⟨hM, hS⟩ := close_helper_padding_params n a N hn hN hnN hpN
  have hsample := close_helper_padding_sample L z n N c d hclock (by omega)
  have hNpow : N ≤ N^(d+1) := Nat.le_pow (by omega)
  have haclock : a+sampleClock L z n ≤ (c+1)*N^(d+1) := by
    calc
      _ ≤ N^(d+1)+c*N^(d+1) := Nat.add_le_add (haN.trans hNpow) hsample
      _ = (c+1)*N^(d+1) := by ring
  have hcoins : codingCoinCount L n a z ≤ K^3*(c+1)*N^(d+14) := by
    unfold codingCoinCount
    calc
      _ ≤ N*(K^3*N^12)*((c+1)*N^(d+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hnN hS) haclock
      _ = K^3*(c+1)*N^(d+14) := by
        simp only [pow_add, pow_one]
        ring
  have hcodeN := close_helper_padding_code n a N code hN hnN haN hM hcode
  let T := N^(d+14)
  have hNT : N ≤ T := Nat.le_pow (by omega)
  have h1T : 1 ≤ T := hN.trans hNT
  have h2T : N^2 ≤ T := Nat.pow_le_pow_right (by omega) (by omega)
  have hsampleT : sampleClock L z n ≤ c*T :=
    hsample.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega)))
  have hcodeT : code.length ≤ 1000*T :=
    hcodeN.trans (Nat.mul_le_mul_left 1000 h2T)
  have hprogramT : L.program.length ≤ L.program.length*T := by
    simpa using Nat.mul_le_mul_left L.program.length h1T
  have hlength :
      (decoderPaddedInput L.program code z (List.ofFn r) n (2^a) (sampleClock L z n)).length ≤
        3*(L.program.length+code.length+z.length+codingCoinCount L n a z+
          n+2^a+sampleClock L z n)+21 := by
    simpa only [List.length_ofFn] using
      close_helper_padding_frame L.program code z (List.ofFn r) n (2^a) (sampleClock L z n)
  change _ ≤ (3*(L.program.length+1000+K^3*(c+1)+c+3)+21)*T
  have hzT := hzN.trans hNT
  have hnT := hnN.trans hNT
  have hpT := hpN.trans hNT
  change codingCoinCount L n a z ≤ K^3*(c+1)*T at hcoins
  calc
    _ ≤ 3*(L.program.length+code.length+z.length+codingCoinCount L n a z+
        n+2^a+sampleClock L z n)+21 := hlength
    _ ≤ 3*(L.program.length*T+1000*T+T+K^3*(c+1)*T+T+T+c*T)+21*T := by
      gcongr
      simpa using Nat.mul_le_mul_left 21 h1T
    _ = (3*(L.program.length+1000+K^3*(c+1)+c+3)+21)*T := by ring

/-- A halted stream computation persists when its finite private seed is extended.
Only positions strictly below the original step budget can have been read. -/
lemma close_helper_decoder_seed_persistence (M : StreamMachine) (t T : ℕ)
    (d z : Word) (r : Bits t) (R : Bits T) (w : Word)
    (ht : t ≤ T) (hext : SeedExtends r R)
    (hr : (streamInterface M).rEval t d z r = some w) :
    (streamInterface M).rEval T d z R = some w := by
  let s : StreamInputs := ⟨fun i => d[i]?, z, seedStream r⟩
  let s' : StreamInputs := ⟨fun i => d[i]?, z, seedStream R⟩
  have hagree : AgreeFirst t s s' := by
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro i hi
    have hI : i < T := lt_of_lt_of_le hi ht
    change seedStream r i = seedStream R i
    simpa only [seedStream, dite_eq_left hi, dite_eq_left hI] using hext i hi hI
  have hcursor (n : ℕ) :
      (streamRun M s n (initialCfg M false)).coinCursor ≤ n := by
    have hstep (c : StreamCfg) :
        (stepFrozen M s c).coinCursor ≤ c.coinCursor + 1 := by
      unfold stepFrozen
      split
      · simp
      · cases (M.table[c.state]?.getD .halt) <;> simp
    induction n with
    | zero => simp [streamRun, initialCfg]
    | succ n ih =>
      rw [streamRun_succ]
      exact (hstep _).trans (Nat.add_le_add_right ih 1)
  have hlocal (c : StreamCfg) (hc : c.coinCursor < t) :
      stepFrozen M s c = stepFrozen M s' c := by
    have hcoin : seedStream r c.coinCursor = seedStream R c.coinCursor :=
      hagree.2.2 c.coinCursor hc
    unfold stepFrozen
    split
    · rfl
    · cases (M.table[c.state]?.getD .halt) <;> simp [s, s', hcoin]
  have heq : streamRun M s t (initialCfg M false) =
      streamRun M s' t (initialCfg M false) := by
    cases t with
    | zero => rfl
    | succ n =>
      have hpre := run_eq_of_stream_prefix_eq M s s' n false hagree
      rw [streamRun_succ, streamRun_succ, ← hpre]
      exact hlocal _ (Nat.lt_succ_of_le (hcursor n))
  change (if (streamRun M s t (initialCfg M false)).stopped then
    some (streamRun M s t (initialCfg M false)).output else none) = some w at hr
  have hsuccess : (streamRun M s t (initialCfg M false)).stopped = true ∧
      (streamRun M s t (initialCfg M false)).output = w := by
    split at hr
    · exact ⟨‹_ = true›, Option.some.inj hr⟩
    · cases hr
  have hfreeze (k : ℕ) : streamRun M s' (t+k) (initialCfg M false) =
      streamRun M s t (initialCfg M false) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using heq.symm
    | succ k ih =>
      rw [Nat.add_succ, streamRun_succ, ih]
      simp [stepFrozen, hsuccess.1]
  have hfinal : streamRun M s' T (initialCfg M false) =
      streamRun M s t (initialCfg M false) := by
    simpa only [Nat.add_sub_of_le ht] using hfreeze (T-t)
  change (if (streamRun M s' T (initialCfg M false)).stopped then
    some (streamRun M s' T (initialCfg M false)).output else none) = some w
  rw [hfinal, hsuccess.1, hsuccess.2]
  rfl

/-- On constructed codes the padding checks only certify resources; they do
not change the numerical decoder's output. -/
lemma close_helper_decoder_padded_numeric (V : StreamMachine)
    (program code z coins : Word) (n a b : ℕ)
    (hn : 0 < n) (ha : 2 ≤ a)
    (hcode : ConstructedCode n a code) :
    decoderPaddedDriver V (decoderPaddedInput program code z coins n (2^a) b) =
      (numericDecoder V program code z b (fun i => coins[i]?.getD false)).getD [] := by
  have hword (w rest : Word) : parseWord (encodeWord w ++ rest) = some (w, rest) := by
    simp [parseWord, encodeWord, List.append_assoc, gamma_roundtrip]
  have hfields : paddedFields
      (decoderPaddedInput program code z coins n (2^a) b) =
        some (program, code, z, coins, n, 2^a, b) := by
    simp [paddedFields, decoderPaddedInput, List.append_assoc, hword,
      show parseWord (encodeWord (List.replicate b false)) =
        some (List.replicate b false, []) by
          simpa using hword (List.replicate b false) []]
  unfold decoderPaddedDriver
  rw [hfields]
  rcases hcode with ⟨m, payload, hm, hp, rfl⟩ |
    ⟨m, s, k, payload, hm, hs, hk, hp, rfl⟩
  · have hparse : parseCodeWithPads n (2^a) ([false]++gamma m++payload) =
        some (false, m, 0, 0, 0, m, payload) := by
      simp [parseCodeWithPads, gamma_roundtrip, hp]
    simp only [hparse]
    simp
  · have hparse : parseCodeWithPads n (2^a)
        ([true]++gamma m++gamma n++gamma a++gamma s++gamma k++payload) =
          some (true, m, n, a, s, k, payload) := by
      simp [parseCodeWithPads, List.append_assoc, gamma_roundtrip,
        hn, ha, hm, hs, hk, hp, Nat.log2_two_pow]
    simp only [hparse]
    simp

/-- Compile a word-register coroutine whose deterministic operations are in FP.
The request flag is the only operation that advances the private coin cursor.
The bound includes the size of every intermediate register, since a polynomial
transition can increase register size. There is no decoder or virtual machine
in this change-of-model statement. -/
theorem close_helper_decoder_register_coroutine
    (init : Word → Word → Word) (next : Word → Bool → Word)
    (ask done : Word → Bool) (out : Word → Word)
    (hinit : Complexity.Cobham.FPn (fun v : Fin 2 → Word => init (v 0) (v 1)))
    (hnext : Complexity.Cobham.FPn
      (fun v : Fin 2 → Word => next (v 0) ((v 1).headD false)))
    (hask : (fun w => [ask w]) ∈ Complexity.FP)
    (hdone : (fun w => [done w]) ∈ Complexity.FP)
    (hout : out ∈ Complexity.FP) :
    ∃ worker : StreamMachine, ∃ A d : ℕ, 0 < A ∧ 1 ≤ d ∧
      ∀ (input z : Word) (coins : ℕ → Bool) (t W : ℕ),
        let tick : Word × ℕ → Word × ℕ := fun st =>
          if done st.1 then st else
            (next st.1 (if ask st.1 then coins st.2 else false),
              st.2 + if ask st.1 then 1 else 0)
        let run := fun j => tick^[j] (init input z, 0)
        done (run t).1 = true →
        (∀ j ≤ t, (run j).1.length ≤ W) →
        ∃ steps : ℕ, steps ≤ A*(t+W+input.length+z.length+1)^d ∧
          (streamRun worker ⟨fun i => input[i]?, z, coins⟩
            steps (initialCfg worker false)).stopped = true ∧
          (streamRun worker ⟨fun i => input[i]?, z, coins⟩
            steps (initialCfg worker false)).output = out (run t).1 := by
  exact RM.rm_register_coroutine init next ask done out hinit hnext hask hdone hout

/-- The literal branch alone: a gamma length followed by that many bits.
The linear bound includes parsing the length, and no private coin is read. -/
theorem close_helper_decoder_literal_linear :
    ∃ literal : StreamMachine, ∃ A : ℕ, 0 < A ∧
      ∀ (w : Word) (s : StreamInputs),
        (∀ i, i < (gamma w.length ++ w).length →
          s.program i = (gamma w.length ++ w)[i]?) →
        (streamRun literal s (A*(w.length+1))
          (initialCfg literal false)).stopped = true ∧
        (streamRun literal s (A*(w.length+1))
          (initialCfg literal false)).output = w := by
  have hloader :
      ∃ header : List StreamInstruction, ∃ K : ℕ,
        ∃ scratch : ℕ → List (Word × Word), ∃ C : ℕ,
        3 ≤ K ∧ 0 < C ∧ (∀ n, (scratch n).length + 3 = K) ∧
        ∀ (tail : List StreamInstruction) (k n : ℕ) (s : StreamInputs),
          (∀ i, i < (gamma n).length → s.program i = (gamma n)[i]?) →
          ∃ a : ℕ, a ≤ C * (n + 1) ∧
            streamRun ⟨header ++ tail, 0, 0, K + k⟩ s a
              (initialCfg ⟨header ++ tail, 0, 0, K + k⟩ true) =
            ⟨header.length, (gamma n).length, 0, 0,
              (([], []) :: ([], List.replicate n true) :: ([], []) :: scratch n) ++
                List.replicate k ([], []), [], false⟩
    := by
    -- Tapes 0 and 2 stay blank. Tape 3 counts the prefix; tapes 4 and 5
    -- supply the rulers for doubling tape 1 without leaving a blank cell on it.
    let header : List StreamInstruction :=
      [.program 3 3 1, .writeWork 3 true 2, .right 3 0,
        .writeWork 4 false 4, .right 4 5, .writeWork 5 false 6,
        .left 3 7, .readWork 3 35 8, .right 5 9,
        .left 4 10, .readWork 4 14 11, .left 1 12,
        .writeWork 5 true 13, .right 5 9, .right 4 15,
        .left 5 16, .readWork 5 25 17,
        .writeWork 1 true 18, .right 1 19,
        .writeWork 1 true 20, .right 1 21,
        .writeWork 4 true 22, .right 4 23,
        .writeWork 4 true 24, .right 4 15,
        .program 26 26 30,
        .writeWork 1 true 27, .right 1 28,
        .writeWork 4 true 29, .right 4 6,
        .writeWork 1 true 31, .right 1 32,
        .writeWork 4 true 33, .right 4 26,
        .jump 35, .left 4 36, .readWork 4 38 37, .left 1 35]
    -- Store the decoded value minus one, so each digit updates v to 2*v+1+b.
    -- The second component records the previous ruler left on tape 5.
    let digit : ℕ × ℕ → Bool → ℕ × ℕ :=
      fun v b => (2*v.1+1+(if b then 1 else 0), v.1)
    let result (n : ℕ) :=
      (fixedBits (Nat.log2 (n+1)) (n+1)).foldl digit (0, 0)
    let scratch (n : ℕ) : List (Word × Word) :=
      [([], false :: List.replicate (Nat.log2 (n+1)) true),
        ([], false :: List.replicate n true),
        ([], false :: List.replicate (result n).2 true)]
    have hfold (w : Word) (v m : ℕ) :
        (w.foldl digit (v,m)).1+1 =
          2^w.length*(v+1)+bigValue w := by
      have hbinary (w : Word) (r : ℕ) :
          w.foldl (fun r b => 2*r + if b then 1 else 0) r =
            2^w.length*r+bigValue w := by
        induction w generalizing r with
        | nil => simp [bigValue]
        | cons b w ih =>
          simp only [List.foldl_cons, bigValue, List.length_cons,
            Nat.mul_zero, Nat.zero_add]
          rw [ih, ih, pow_succ]
          ring
      induction w generalizing v m with
      | nil => simp [bigValue]
      | cons b w ih =>
        simp only [List.foldl_cons, digit, List.length_cons,
          bigValue, Nat.mul_zero, Nat.zero_add]
        rw [ih, hbinary, pow_succ]
        ring
    have hresult (n : ℕ) : (result n).1 = n := by
      let l := Nat.log2 (n+1)
      let bits := fixedBits l (n+1)
      have hprefix (a : ℕ) (rest : Word) :
          (List.replicate a true ++ false :: rest).takeWhile id =
            List.replicate a true := by
        induction a with
        | zero => simp
        | succ a ih => simp [List.replicate_succ, ih]
      have hlen : bits.length = l := by simp [bits, fixedBits]
      have ht : (gamma n).takeWhile id = List.replicate l true := by
        simp [gamma, l, List.append_assoc]
      have hd : (gamma n).drop (l+1) = bits := by
        simp [gamma, l, bits, List.drop_append]
      have hcheck : l < (gamma n).length := by
        simp [gamma, l, fixedBits]
      have htake : bits.take l = bits := by rw [← hlen, List.take_length]
      have hdrop : bits.drop l = [] := by rw [← hlen, List.drop_length]
      have hg := gamma_roundtrip n []
      simp only [List.append_nil, parseGamma, ht, List.length_replicate, hd,
        hcheck, hlen, le_refl, and_self, ↓reduceIte, htake, hdrop] at hg
      change some (2^l+bigValue bits-1, ([] : Word)) = some (n, []) at hg
      have hnumber : 2^l+bigValue bits-1 = n := by
        simpa only [Option.some.injEq, Prod.mk.injEq, and_true] using hg
      have hv := hfold bits 0 0
      have hp : 0 < 2^l := by positivity
      dsimp only [result]
      change (bits.foldl digit (0,0)).1 = n
      rw [hlen] at hv
      simp only [Nat.zero_add, Nat.mul_one] at hv
      omega
    refine ⟨header, 6, scratch, 46, by omega, by omega, ?_, ?_⟩
    · intro n
      simp [scratch]
    · intro tail k n s hp
      let M : StreamMachine := ⟨header ++ tail, 0, 0, 6+k⟩
      have hadd (a c : ℕ) (cfg : StreamCfg) :
          streamRun M s (a+c) cfg = streamRun M s c (streamRun M s a cfg) := by
        induction c with
        | zero => rfl
        | succ c ih => rw [Nat.add_succ, streamRun_succ, ih]; rfl
      have hlookup (q : ℕ) (hq : q < 38) :
          M.table[q]?.getD .halt = header[q]?.getD .halt := by
        change (header ++ tail)[q]?.getD .halt = header[q]?.getD .halt
        rw [List.getElem?_append_left (by simpa [header] using hq)]
      have hprefix (l r p : ℕ) (rest : List (Word × Word))
          (hprog : ∀ i, i < l+1 →
            s.program (p+i) = (List.replicate l true ++ [false])[i]?) :
          streamRun M s (3*l+1)
            ⟨0, p, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
              (List.replicate r true, []) :: rest, [], false⟩ =
            ⟨3, p+l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
              (List.replicate (l+r) true, []) :: rest, [], false⟩ := by
        induction l generalizing r p with
        | zero =>
          have h0 : s.program p = some false := by simpa using hprog 0 (by omega)
          simp [streamRun, stepFrozen, hlookup, header, h0, streamBranch]
        | succ l ih =>
          have h0 : s.program p = some true := by
            simpa [List.replicate_succ] using hprog 0 (by omega)
          have htail : ∀ i, i < l+1 →
              s.program (p+1+i) = (List.replicate l true ++ [false])[i]? := by
            intro i hi
            simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 i]
              using hprog (i+1) (by omega)
          have hcycle : streamRun M s 3
              ⟨0, p, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
                (List.replicate r true, []) :: rest, [], false⟩ =
              ⟨0, p+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
                (List.replicate (r+1) true, []) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header, h0, streamBranch,
              List.replicate_succ]
          rw [show 3*(l+1)+1 = 3+(3*l+1) by omega, hadd, hcycle,
            ih (r+1) (p+1) htail]
          simp [Nat.add_comm, Nat.add_left_comm]
      -- Rewind the accumulator while copying its ruler to tape 5.
      have hcollect (v m r p : ℕ) (hm : m ≤ v) (mark : Word)
          (rest : List (Word × Word)) :
          streamRun M s (5*v+2)
            ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              (List.replicate r true, mark) ::
              (List.replicate v true ++ [false], []) ::
              ([false], List.replicate m true) :: rest, [], false⟩ =
            ⟨14, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              (List.replicate r true, mark) ::
              ([], false :: List.replicate v true) ::
              (List.replicate v true ++ [false], []) :: rest, [], false⟩ := by
        have aux (v m : ℕ) (hm : m ≤ v) (left right temp : Word) :
            streamRun M s (5*v+2)
              ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true ++ left, right) ::
                ([],[]) :: (List.replicate r true, mark) ::
                (List.replicate v true ++ [false], right) ::
                (temp, List.replicate m true) :: rest, [], false⟩ =
              ⟨14, p, 0, 0, ([],[]) :: (left, List.replicate v true ++ right) ::
                ([],[]) :: (List.replicate r true, mark) ::
                ([], false :: (List.replicate v true ++ right)) ::
                (List.replicate v true ++ temp, []) :: rest, [], false⟩ := by
          induction v generalizing m left right temp with
          | zero =>
            have : m = 0 := by omega
            subst m
            simp [streamRun, stepFrozen, hlookup, header]
          | succ v ih =>
            have hcycle : streamRun M s 5
                ⟨9, p, 0, 0, ([],[]) ::
                  (List.replicate (v+1) true ++ left, right) ::
                  ([],[]) :: (List.replicate r true, mark) ::
                  (List.replicate (v+1) true ++ [false], right) ::
                  (temp, List.replicate m true) :: rest, [], false⟩ =
                ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true ++ left, true :: right) ::
                  ([],[]) :: (List.replicate r true, mark) ::
                  (List.replicate v true ++ [false], true :: right) ::
                  (true :: temp, List.replicate (m-1) true) :: rest, [], false⟩ := by
              cases m <;>
                simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            rw [show 5*(v+1)+2 = 5+(5*v+2) by omega, hadd, hcycle,
              ih (m-1) (by omega) left (true :: right) (true :: temp)]
            simp [List.replicate_succ', List.append_assoc]
        simpa using aux v m hm [] [] [false]
      -- Each tape-5 mark writes two accumulator cells and two tape-4 marks.
      have hdouble (v r p : ℕ) (mark : Word) (rest : List (Word × Word)) :
          streamRun M s (10*v+2)
            ⟨15, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              (List.replicate r true, mark) ::
              ([false], List.replicate v true) ::
              (List.replicate v true ++ [false], []) :: rest, [], false⟩ =
            ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true, []) :: ([],[]) ::
              (List.replicate r true, mark) ::
              (List.replicate (2*v) true ++ [false], []) ::
              ([], false :: List.replicate v true) :: rest, [], false⟩ := by
        have aux (v m : ℕ) (hm : m ≤ 2*v) (left right : Word) :
            streamRun M s (10*v+2)
              ⟨15, p, 0, 0, ([],[]) :: (left, List.replicate m true) :: ([],[]) ::
                (List.replicate r true, mark) ::
                (left ++ [false], List.replicate m true) ::
                (List.replicate v true ++ [false], right) :: rest, [], false⟩ =
              ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true ++ left, []) ::
                ([],[]) :: (List.replicate r true, mark) ::
                (List.replicate (2*v) true ++ left ++ [false], []) ::
                ([], false :: (List.replicate v true ++ right)) :: rest, [], false⟩ := by
          induction v generalizing m left right with
          | zero =>
            have : m = 0 := by omega
            subst m
            simp [streamRun, stepFrozen, hlookup, header]
          | succ v ih =>
            have hcycle : streamRun M s 10
                ⟨15, p, 0, 0, ([],[]) :: (left, List.replicate m true) :: ([],[]) ::
                  (List.replicate r true, mark) ::
                  (left ++ [false], List.replicate m true) ::
                  (List.replicate (v+1) true ++ [false], right) :: rest, [], false⟩ =
                ⟨15, p, 0, 0, ([],[]) ::
                  (true :: true :: left, List.replicate (m-2) true) :: ([],[]) ::
                  (List.replicate r true, mark) ::
                  (true :: true :: (left ++ [false]), List.replicate (m-2) true) ::
                  (List.replicate v true ++ [false], true :: right) :: rest, [], false⟩ := by
              cases m with
              | zero => simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
              | succ m => cases m <;>
                  simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            rw [show 10*(v+1)+2 = 10+(10*v+2) by omega, hadd, hcycle]
            simpa [List.replicate_succ', List.append_assoc,
              show 2*(v+1) = 2*v+2 by omega] using
              ih (m-2) (by omega) (true :: true :: left) (true :: right)
        simpa using aux v v (by omega) [] []
      -- Charge each cycle to the increase in v; these differences telescope.
      have hloop (bits : Word) (v m p : ℕ) (hm : m ≤ v) (mark : Word)
          (rest : List (Word × Word))
          (hprog : ∀ i, i < bits.length → s.program (p+i) = bits[i]?) :
          v ≤ (bits.foldl digit (v,m)).1 ∧
          ∃ a : ℕ, a ≤ 32*((bits.foldl digit (v,m)).1-v) ∧
            streamRun M s a
              ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate bits.length true, mark) ::
                (List.replicate v true ++ [false], []) ::
                ([], false :: List.replicate m true) :: rest, [], false⟩ =
              ⟨6, p+bits.length, 0, 0,
                ([],[]) :: (List.replicate (bits.foldl digit (v,m)).1 true, []) ::
                ([],[]) :: ([], List.replicate bits.length true ++ mark) ::
                (List.replicate (bits.foldl digit (v,m)).1 true ++ [false], []) ::
                ([], false :: List.replicate (bits.foldl digit (v,m)).2 true) :: rest,
                [], false⟩ := by
        induction bits generalizing v m p mark with
        | nil => simp [streamRun]
        | cons bit bits ih =>
          let v' := 2*v+1+(if bit then 1 else 0)
          have hp0 : s.program p = some bit := by simpa using hprog 0 (by simp)
          have htail : ∀ i, i < bits.length → s.program (p+1+i) = bits[i]? := by
            intro i hi
            simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ]
              using hprog (i+1) (by simp; omega)
          obtain ⟨hv, a, ha, hrun⟩ := ih v' v (p+1) (by dsimp [v']; omega)
            (true :: mark) htail
          have hstart : streamRun M s 3
              ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate (bit :: bits).length true, mark) ::
                (List.replicate v true ++ [false], []) ::
                ([], false :: List.replicate m true) :: rest, [], false⟩ =
              ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate v true ++ [false], []) ::
                ([false], List.replicate m true) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
          have hmiddle : streamRun M s 1
              ⟨14, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                ([], false :: List.replicate v true) ::
                (List.replicate v true ++ [false], []) :: rest, [], false⟩ =
              ⟨15, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                ([false], List.replicate v true) ::
                (List.replicate v true ++ [false], []) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header]
          have hbit : streamRun M s (5+4*(if bit then 1 else 0))
              ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate (2*v) true ++ [false], []) ::
                ([], false :: List.replicate v true) :: rest, [], false⟩ =
              ⟨6, p+1, 0, 0, ([],[]) :: (List.replicate v' true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate v' true ++ [false], []) ::
                ([], false :: List.replicate v true) :: rest, [], false⟩ := by
            cases bit <;>
              simp [streamRun, stepFrozen, hlookup, header, hp0, streamBranch,
                v', List.replicate_succ]
          have htotal : 3+(5*v+2)+1+(10*v+2)+(5+4*(if bit then 1 else 0)) =
              15*v+13+4*(if bit then 1 else 0) := by ring
          have hcycle : streamRun M s (15*v+13+4*(if bit then 1 else 0))
              ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate (bit :: bits).length true, mark) ::
                (List.replicate v true ++ [false], []) ::
                ([], false :: List.replicate m true) :: rest, [], false⟩ =
              ⟨6, p+1, 0, 0, ([],[]) :: (List.replicate v' true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate v' true ++ [false], []) ::
                ([], false :: List.replicate v true) :: rest, [], false⟩ := by
            rw [← htotal,
              hadd (3+(5*v+2)+1+(10*v+2)) (5+4*(if bit then 1 else 0)),
              hadd (3+(5*v+2)+1) (10*v+2), hadd (3+(5*v+2)) 1,
              hadd 3 (5*v+2), hstart,
              hcollect v m bits.length p hm (true :: mark) rest, hmiddle,
              hdouble v bits.length p (true :: mark) rest, hbit]
          have hdigit : digit (v,m) bit = (v',v) := rfl
          have hvnext : v' = 2*v+1+(if bit then 1 else 0) := rfl
          simp only [List.foldl_cons, hdigit]
          refine ⟨by omega,
            15*v+13+4*(if bit then 1 else 0)+a, ?_, ?_⟩
          · omega
          · rw [hadd, hcycle]
            simpa [List.foldl_cons, digit, v', List.replicate_succ',
              List.append_assoc, Nat.add_assoc, Nat.add_comm 1 bits.length] using hrun
      have hrewind (v r p : ℕ) (mark temp : Word) (rest : List (Word × Word)) :
          streamRun M s (3*v+2)
            ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              ([], mark) :: (List.replicate v true ++ [false], []) ::
              ([], temp) :: rest, [], false⟩ =
            ⟨38, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              ([], mark) :: ([], false :: List.replicate v true) ::
              ([], temp) :: rest, [], false⟩ := by
        have aux (v : ℕ) (right : Word) :
            streamRun M s (3*v+2)
              ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, right) :: ([],[]) ::
                ([], mark) :: (List.replicate v true ++ [false], right) ::
                ([], temp) :: rest, [], false⟩ =
              ⟨38, p, 0, 0, ([],[]) :: ([], List.replicate v true ++ right) :: ([],[]) ::
                ([], mark) :: ([], false :: (List.replicate v true ++ right)) ::
                ([], temp) :: rest, [], false⟩ := by
          induction v generalizing right with
          | zero => simp [streamRun, stepFrozen, hlookup, header]
          | succ v ih =>
            have hcycle : streamRun M s 3
                ⟨35, p, 0, 0, ([],[]) :: (List.replicate (v+1) true, right) :: ([],[]) ::
                  ([], mark) :: (List.replicate (v+1) true ++ [false], right) ::
                  ([], temp) :: rest, [], false⟩ =
                ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, true :: right) :: ([],[]) ::
                  ([], mark) :: (List.replicate v true ++ [false], true :: right) ::
                  ([], temp) :: rest, [], false⟩ := by
              simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            rw [show 3*(v+1)+2 = 3+(3*v+2) by omega, hadd, hcycle, ih]
            simp [List.replicate_succ', List.append_assoc]
        simpa using aux v []
      let l := Nat.log2 (n+1)
      let bits := fixedBits l (n+1)
      let rest : List (Word × Word) := List.replicate k ([],[])
      have hlen : bits.length = l := by simp [bits, fixedBits]
      have hg : gamma n = (List.replicate l true ++ [false]) ++ bits := rfl
      have hpref : ∀ i, i < l+1 →
          s.program i = (List.replicate l true ++ [false])[i]? := by
        intro i hi
        have hi' : i < (List.replicate l true ++ [false]).length := by simpa using hi
        simpa only [hg, List.getElem?_append_left hi'] using
          hp i (by rw [hg, List.length_append]; omega)
      have hbits : ∀ i, i < bits.length → s.program (l+1+i) = bits[i]? := by
        intro i hi
        have hpre : (List.replicate l true ++ [false]).length = l+1 := by simp
        have := hp (l+1+i) (by rw [hg, List.length_append, hpre]; omega)
        have hpos : (List.replicate l true ++ [false]).length ≤ l+1+i := by
          rw [hpre]
          exact Nat.le_add_right _ _
        rw [hg, List.getElem?_append_right hpos, hpre, Nat.add_sub_cancel_left] at this
        exact this
      have hi : initialCfg M true =
          ⟨0, 0, 0, 0, ([],[]) :: ([],[]) :: ([],[]) :: ([],[]) ::
            ([],[]) :: ([],[]) :: rest, [], false⟩ := by
        simp [initialCfg, M, rest, List.replicate_add, List.replicate_succ]
      have hp_run := hprefix l 0 0 (([],[]) :: ([],[]) :: rest) (by simpa using hpref)
      simp only [Nat.add_zero, Nat.zero_add, List.replicate_zero] at hp_run
      have hinit : streamRun M s 3
          ⟨3, l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
            (List.replicate l true, []) :: ([],[]) :: ([],[]) :: rest, [], false⟩ =
          ⟨6, l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
            (List.replicate l true, []) :: ([false], []) ::
            ([], [false]) :: rest, [], false⟩ := by
        simp [streamRun, stepFrozen, hlookup, header]
      obtain ⟨_, a, ha, hrun⟩ := hloop bits 0 0 (l+1) (by omega) [] rest hbits
      have hval : (bits.foldl digit (0,0)).1 = n := hresult n
      have hexit : streamRun M s 2
          ⟨6, l+1+bits.length, 0, 0, ([],[]) :: (List.replicate n true, []) ::
            ([],[]) :: ([], List.replicate bits.length true) ::
            (List.replicate n true ++ [false], []) ::
            ([], false :: List.replicate (result n).2 true) :: rest, [], false⟩ =
          ⟨35, l+1+bits.length, 0, 0, ([],[]) :: (List.replicate n true, []) ::
            ([],[]) :: ([], false :: List.replicate bits.length true) ::
            (List.replicate n true ++ [false], []) ::
            ([], false :: List.replicate (result n).2 true) :: rest, [], false⟩ := by
        simp [streamRun, stepFrozen, hlookup, header]
      refine ⟨(3*l+1)+3+a+2+(3*n+2), ?_, ?_⟩
      · have hl := Nat.log2_le_self (n+1)
        rw [hval] at ha
        dsimp only [l]
        omega
      · change streamRun M s _ (initialCfg M true) = _
        rw [hadd ((3*l+1)+3+a+2) (3*n+2), hadd ((3*l+1)+3+a) 2,
          hadd ((3*l+1)+3) a, hadd (3*l+1) 3, hi, hp_run, hinit]
        simp only [List.replicate_zero, List.nil_append, List.append_nil, hval, hlen] at hrun
        simp only [hlen] at hexit
        rw [hrun, hexit, hrewind n 0 _ _ _ rest]
        simp [header, scratch, result, rest, hg, hlen, l, bits, List.cons_append]
        omega
  obtain ⟨header, K, scratch, C, hK, hC, hscratch, hheader⟩ := hloader
  let b := header.length
  let body : List StreamInstruction :=
    [.readWork 1 (b+5) (b+1), .program (b+2) (b+2) (b+3),
      .emit false (b+4), .emit true (b+4), .right 1 b, .halt]
  let M : StreamMachine := ⟨header ++ body, 0, 0, K⟩
  refine ⟨M, C+6, by omega, ?_⟩
  intro w s hp
  let n := w.length
  have hw : w.length ≤ n := le_rfl
  let mode := false
  have hadd (a c : ℕ) (cfg : StreamCfg) :
      streamRun M s (a+c) cfg = streamRun M s c (streamRun M s a cfg) := by
    induction c with
    | zero => rfl
    | succ c ih => rw [Nat.add_succ, streamRun_succ, ih]; rfl
  have hlookup (j : ℕ) :
      M.table[b+j]?.getD .halt = body[j]?.getD .halt := by
    simp only [M, b, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have h0 := hlookup 0
  have h1 := hlookup 1
  have h2 := hlookup 2
  have h3 := hlookup 3
  have h4 := hlookup 4
  have h5 := hlookup 5
  simp only [body, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.add_zero] at h0 h1 h2 h3 h4 h5
  -- One marker cell permits exactly one program read and one output bit.
  have hcopy (todo out left : Word) (p : ℕ) (rest : List (Word × Word))
      (hprog : ∀ i, i < todo.length → s.program (p+i) = todo[i]?) :
      streamRun M s (4*todo.length+2)
        ⟨b, p, 0, 0, ([],[]) :: (left, List.replicate todo.length true) :: rest,
          out, false⟩ =
        ⟨b+5, p+todo.length, 0, 0,
          ([],[]) :: (List.replicate todo.length true ++ left, []) :: rest,
          out ++ todo, true⟩ := by
    induction todo generalizing out left p with
    | nil => simp [streamRun, stepFrozen, h0, h5]
    | cons bit todo ih =>
      have hp0 : s.program p = some bit := by
        simpa using hprog 0 (by simp)
      have htail : ∀ i, i < todo.length → s.program (p+1+i) = todo[i]? := by
        intro i hi
        simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ]
          using hprog (i+1) (by simp; omega)
      have hcycle : streamRun M s 4
          ⟨b, p, 0, 0, ([],[]) ::
            (left, List.replicate (bit :: todo).length true) :: rest, out, false⟩ =
          ⟨b, p+1, 0, 0, ([],[]) ::
            (true :: left, List.replicate todo.length true) :: rest,
            out ++ [bit], false⟩ := by
        cases bit <;>
          simp [streamRun, stepFrozen, h0, h1, h2, h3, h4,
            hp0, streamBranch, List.replicate_succ]
      rw [show 4*(bit :: todo).length+2 = 4+(4*todo.length+2) by simp; omega,
        hadd, hcycle, ih (out ++ [bit]) (true :: left) (p+1) htail]
      simp [List.replicate_succ', List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1 todo.length]
  have hh : ∀ i, i < (gamma w.length).length →
      s.program i = (gamma w.length)[i]? := by
    intro i hi
    have := hp i (by simp only [List.length_append]; omega)
    simpa only [List.getElem?_append_left hi] using this
  obtain ⟨a, ha, hea⟩ := hheader body 0 w.length s hh
  simp only [Nat.add_zero] at hea
  change streamRun M s a (initialCfg M true) = _ at hea
  have hd : ∀ i, i < w.length →
      s.program ((gamma w.length).length+i) = w[i]? := by
    intro i hi
    have := hp ((gamma w.length).length+i) (by
      simp only [List.length_append]; omega)
    simpa only [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] using this
  let rest : List (Word × Word) := ([],[]) :: scratch w.length
  have hmode : initialCfg M mode = initialCfg M true := by
    simp [initialCfg, M]
  have hfinish : streamRun M s (a+(4*w.length+2)) (initialCfg M mode) =
      ⟨b+5, (gamma w.length).length+w.length, 0, 0,
        ([],[]) :: (List.replicate w.length true, []) :: rest, w, true⟩ := by
    rw [hmode, hadd, hea]
    simpa only [List.replicate_zero, List.append_nil, List.nil_append,
      List.cons_append, rest, b] using
      hcopy w [] [] (gamma w.length).length rest hd
  have hbudget : a+(4*w.length+2) ≤ (C+6)*(n+1) := by
    have hCa := Nat.mul_le_mul_left C (show w.length+1 ≤ n+1 by omega)
    nlinarith
  have hfrozen (cfg : StreamCfg) (hc : cfg.stopped = true) (k : ℕ) :
      streamRun M s k cfg = cfg := by
    induction k with
    | zero => rfl
    | succ k ih => rw [streamRun_succ, ih]; simp [stepFrozen, hc]
  change (streamRun M s ((C+6)*(n+1)) (initialCfg M mode)).stopped = true ∧
    (streamRun M s ((C+6)*(n+1)) (initialCfg M mode)).output = w
  rw [show (C+6)*(n+1) = (a+(4*w.length+2)) +
    ((C+6)*(n+1)-(a+(4*w.length+2))) from (Nat.add_sub_of_le hbudget).symm,
    hadd, hfinish, hfrozen _ rfl]
  exact ⟨rfl, rfl⟩

/-- The operational part of the demand controller, without a probability
claim. The specified pure evaluator threads a single coin cursor through all
samples and resumes each embedded computation until its first halt. Only
the certificate and the step bound mention the rectangular budget. -/
theorem close_helper_decoder_demand_machine (V : StreamMachine) :
    ∃ eval : Word → Word → Word → (ℕ → Bool) → Word,
      (∀ program code z coins, eval program code z coins =
        match parseCode code with
        | none => []
        | some (tag, m, n, a, s, k, payload) =>
          if !tag then payload else
          let p := codingParams n a
          let sample : Word → ℕ → Bool × ℕ := fun v cursor =>
            if (List.range (a-1)).all (fun i => !(coins (cursor+i))) then
              (coins (cursor+(a-1)), cursor+a)
            else
              let inputs : StreamInputs :=
                ⟨fun i => program[i]?, z++v, fun i => coins (cursor+a+i)⟩
              letI : Decidable (∃ t : ℕ,
                (streamRun V inputs t (initialCfg V false)).stopped = true) :=
                Classical.propDecidable _
              if h : ∃ t : ℕ,
                  (streamRun V inputs t (initialCfg V false)).stopped = true then
                let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
                (cfg.output.headD false, cursor+a+cfg.coinCursor)
              else (false, cursor+a)
          ((List.range m).foldl
            (fun (st : ArithmeticState × Word × ℕ) _ =>
              let draws := (List.range p.S).foldl
                (fun (acc : ℕ × ℕ) _ =>
                  let draw := sample st.2.1 acc.2
                  (acc.1 + (if draw.1 then 1 else 0), draw.2))
                (0, st.2.2)
              let j := roundedCountExact p s draws.1
              let bit := decide (¬ (bigValue payload*p.G^(st.1.depth+1) <
                (st.1.lo*p.G+st.1.width*(p.G-j))*2^k))
              (intervalStep p.G j bit st.1, st.2.1++[bit], draws.2))
            (⟨0,1,0⟩, [], 0)).2.1) ∧
      ∃ decoder : StreamMachine, ∃ A k : ℕ, 0 < A ∧ 1 ≤ k ∧
        ∀ (program code z : Word) (n a b : ℕ),
          0 < n → 2 ≤ a → ConstructedCode n a code →
          (∀ v : Word, v.length ≤ n → ∀ r : Bits b,
            ∃ w, (streamInterface V).rEval b program (z++v) r = some w) →
          ∀ coins : ℕ → Bool, ∃ steps : ℕ,
            steps ≤ A*((decoderPaddedInput program code z
              (List.replicate (n*(codingParams n a).S*(a+b)) false)
              n (2^a) b).length+1)^k ∧
            (streamRun decoder
              ⟨fun i => (gamma program.length++program++code)[i]?, z, coins⟩
              steps (initialCfg decoder false)).stopped = true ∧
            (streamRun decoder
              ⟨fun i => (gamma program.length++program++code)[i]?, z, coins⟩
              steps (initialCfg decoder false)).output = eval program code z coins := by
  exact RM.rm_decoder_demand_machine V close_helper_parseWord_FP
    close_helper_decoder_code_front_FP close_helper_decoder_checked_base_FP
    (cobham_sample_ruler close_helper_gammaLength_FP) cobham_len_succ_bits
    close_helper_decoder_round_count_FP close_helper_decoder_dyadic_step_FP

/-- A bounded stream run depends only on the coins it actually consumes. -/
lemma close_helper_decoder_consumed_prefix (V : StreamMachine)
    (program advice : Word) (t : ℕ) (coins coins' : ℕ → Bool)
    (h : ∀ i < (streamRun V ⟨fun i => program[i]?, advice, coins⟩ t
        (initialCfg V false)).coinCursor, coins i = coins' i) :
    streamRun V ⟨fun i => program[i]?, advice, coins⟩ t (initialCfg V false) =
      streamRun V ⟨fun i => program[i]?, advice, coins'⟩ t (initialCfg V false) := by
  have hmono (c : StreamCfg) : c.coinCursor ≤
      (stepFrozen V ⟨fun i => program[i]?, advice, coins⟩ c).coinCursor := by
    unfold stepFrozen
    split
    · exact le_rfl
    · cases V.table[c.state]?.getD .halt <;> simp
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ i < (streamRun V ⟨fun i => program[i]?, advice, coins⟩ t
        (initialCfg V false)).coinCursor, coins i = coins' i := by
      intro i hi
      exact h i (lt_of_lt_of_le hi (hmono _))
    rw [streamRun_succ, streamRun_succ, ← ih hp]
    unfold stepFrozen
    split
    · rfl
    · rename_i hs
      cases hi : V.table[(streamRun V ⟨fun i => program[i]?, advice, coins⟩ t
          (initialCfg V false)).state]?.getD .halt <;> try rfl
      have hb := h (streamRun V ⟨fun i => program[i]?, advice, coins⟩ t
        (initialCfg V false)).coinCursor
      have hc : (streamRun V ⟨fun i => program[i]?, advice, coins⟩ t
          (initialCfg V false)).coinCursor <
          (streamRun V ⟨fun i => program[i]?, advice, coins⟩ (t+1)
            (initialCfg V false)).coinCursor := by
        simp [streamRun_succ, stepFrozen, hs, hi]
      simp only [hb hc]

/-- Counting a bounded prefix-stopping draw followed by a fresh finite tail. -/
lemma close_helper_stopping_tail_count {δ : Type}
    (B N : ℕ) (draw : (ℕ → Bool) → δ × ℕ)
    (hb : ∀ c, (draw c).2 ≤ B)
    (hp : ∀ c c', (∀ i < (draw c).2, c i = c' i) → draw c' = draw c)
    (event : δ → (ℕ → Bool) → Prop)
    (he : ∀ a c c', (∀ i < N, c i = c' i) → (event a c ↔ event a c')) :
    (by
      classical
      exact (∑ r : Bits (B+N), if event (draw (seedStream r)).1
          (fun i => seedStream r ((draw (seedStream r)).2+i)) then (1 : ℝ) else 0) =
        ∑ p : Bits B, ∑ q : Bits N,
          if event (draw (seedStream p)).1 (seedStream q) then (1 : ℝ) else 0) := by
  classical
  induction B generalizing draw with
  | zero =>
    rw [Nat.zero_add]
    have hc (c c' : ℕ → Bool) : draw c' = draw c :=
      hp c c' (by have := hb c; intro i hi; omega)
    have hd (c : ℕ → Bool) : (draw c).2 = 0 := Nat.eq_zero_of_le_zero (hb c)
    simp only [Nat.zero_add, hd]
    simp_rw [hc (seedStream (fun _ : Fin 0 => false))]
    simp
  | succ B ih =>
    by_cases hz : ∃ c, (draw c).2 = 0
    · obtain ⟨c, hc⟩ := hz
      have hd (c' : ℕ → Bool) : draw c' = draw c :=
        hp c c' (by intro i hi; rw [hc] at hi; omega)
      simp_rw [hd]
      simp only [hc, Nat.zero_add]
      have hcount (K : ℕ) :
          (∑ r : Bits (N+K), if event (draw c).1 (seedStream r) then (1 : ℝ) else 0) =
            (Fintype.card (Bits K) : ℝ) *
              ∑ q : Bits N, if event (draw c).1 (seedStream q) then (1 : ℝ) else 0 := by
        rw [← (Fin.appendEquiv N K).sum_comp, Fintype.sum_prod_type]
        have ha (p : Bits N) (q : Bits K) :
            event (draw c).1 (seedStream (Fin.append p q)) ↔
              event (draw c).1 (seedStream p) := by
          apply he
          intro i hi
          simp only [seedStream, dite_eq_left hi, dite_eq_left (show i < N+K by omega)]
          exact Fin.append_left p q ⟨i, hi⟩
        change (∑ p : Bits N, ∑ q : Bits K,
          if event (draw c).1 (seedStream (Fin.append p q)) then (1 : ℝ) else 0) = _
        simp_rw [ha]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hh := hcount (B+1)
      rw [show N+(B+1) = B+1+N by omega] at hh
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh
    · have hd (c : ℕ → Bool) : 0 < (draw c).2 := by
        have := not_exists.mp hz c
        omega
      let cons (b : Bool) (c : ℕ → Bool) : ℕ → Bool :=
        fun i => if i = 0 then b else c (i-1)
      have hs (k : ℕ) (b : Bool) (r : Bits k) :
          seedStream (Fin.cons b r) = cons b (seedStream r) := by
        funext i
        cases i with
        | zero => simp [seedStream, cons]
        | succ i =>
          simp only [seedStream, cons, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel, Nat.succ_lt_succ_iff]
          split
          · rename_i hi
            exact Fin.cons_succ (α := fun _ => Bool) b r ⟨i, hi⟩
          · rfl
      let tailDraw (b : Bool) (c : ℕ → Bool) : δ × ℕ :=
        ((draw (cons b c)).1, (draw (cons b c)).2-1)
      have htb (b : Bool) (c : ℕ → Bool) : (tailDraw b c).2 ≤ B := by
        have := hb (cons b c)
        dsimp [tailDraw]
        omega
      have htp (b : Bool) (c c' : ℕ → Bool)
          (h : ∀ i < (tailDraw b c).2, c i = c' i) :
          tailDraw b c' = tailDraw b c := by
        have hh : draw (cons b c') = draw (cons b c) := by
          apply hp
          intro i hi
          cases i with
          | zero => simp [cons]
          | succ i =>
            simpa only [cons, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
              using h i (by dsimp [tailDraw]; omega)
        simp only [tailDraw, hh]
      have hshift (b : Bool) (r : Bits (B+N)) :
          (fun i => cons b (seedStream r) ((draw (cons b (seedStream r))).2+i)) =
            (fun i => seedStream r ((tailDraw b (seedStream r)).2+i)) := by
        funext i
        have hpos := hd (cons b (seedStream r))
        change (if (draw (cons b (seedStream r))).2+i = 0 then b
          else seedStream r ((draw (cons b (seedStream r))).2+i-1)) = _
        rw [ite_eq_right (show (draw (cons b (seedStream r))).2+i ≠ 0 by omega)]
        congr 1
        change (draw (cons b (seedStream r))).2+i-1 =
          (draw (cons b (seedStream r))).2-1+i
        omega
      have splitSum (k : ℕ) (F : Bits (k+1) → ℝ) :
          (∑ r, F r) = ∑ b : Bool, ∑ q : Bits k, F (Fin.cons b q) := by
        rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
          Fintype.sum_prod_type]
        rfl
      rw [show B+1+N = (B+N)+1 by omega, splitSum, splitSum]
      simp only [hs]
      simp_rw [hshift]
      apply Finset.sum_congr rfl
      intro b _
      exact ih (tailDraw b) (htb b) (htp b)

/-- Sequential composition preserves equal laws of bounded stopping transitions. -/
lemma close_helper_stopping_transition_fold {β : Type}
    (f g : ℕ → β → (ℕ → Bool) → β × ℕ) (xs : List ℕ) (B T U : ℕ)
    (hf : ∀ j ∈ xs, ∀ st c, (f j st c).2 ≤ B)
    (hg : ∀ j ∈ xs, ∀ st c, (g j st c).2 ≤ B)
    (hfp : ∀ j ∈ xs, ∀ st c c',
      (∀ i < (f j st c).2, c i = c' i) → f j st c' = f j st c)
    (hgp : ∀ j ∈ xs, ∀ st c c',
      (∀ i < (g j st c).2, c i = c' i) → g j st c' = g j st c)
    (hl : ∀ j ∈ xs, ∀ st (Q : β → Prop),
      coinProbability B (fun r => Q (f j st (seedStream r)).1) =
        coinProbability B (fun r => Q (g j st (seedStream r)).1))
    (hT : xs.length * B ≤ T) (hU : xs.length * B ≤ U) (st : β) (P : β → Prop) :
    coinProbability T (fun r => P
      (xs.foldl (fun acc j =>
        let d := f j acc.1 (fun i => seedStream r (acc.2+i))
        (d.1, acc.2+d.2)) (st, 0)).1) =
    coinProbability U (fun r => P
      (xs.foldl (fun acc j =>
        let d := g j acc.1 (fun i => seedStream r (acc.2+i))
        (d.1, acc.2+d.2)) (st, 0)).1) := by
  classical
  let run (a : ℕ → β → (ℕ → Bool) → β × ℕ) (ys : List ℕ)
      (acc : β × ℕ) (c : ℕ → Bool) : β × ℕ :=
    ys.foldl (fun acc j =>
      let d := a j acc.1 (fun i => c (acc.2+i))
      (d.1, acc.2+d.2)) acc
  have shift (a : ℕ → β → (ℕ → Bool) → β × ℕ) (ys : List ℕ)
      (s : β) (k : ℕ) (c : ℕ → Bool) :
      run a ys (s, k) c =
        let z := run a ys (s, 0) (fun i => c (k+i))
        (z.1, k+z.2) := by
    exact List.foldl_hom (fun z : β × ℕ => (z.1, k+z.2))
      (l := ys) (init := (s, 0))
      (g₁ := fun acc j =>
        let d := a j acc.1 (fun i => c (k+(acc.2+i)))
        (d.1, acc.2+d.2))
      (g₂ := fun acc j =>
        let d := a j acc.1 (fun i => c (acc.2+i))
        (d.1, acc.2+d.2))
      (by intro acc j; simp only [Nat.add_assoc])
  have prefix_run (a : ℕ → β → (ℕ → Bool) → β × ℕ) (ys : List ℕ)
      (ha : ∀ j ∈ ys, ∀ s c, (a j s c).2 ≤ B)
      (hap : ∀ j ∈ ys, ∀ s c c',
        (∀ i < (a j s c).2, c i = c' i) → a j s c' = a j s c)
      (acc : β × ℕ) (c c' : ℕ → Bool)
      (h : ∀ i < acc.2+ys.length*B, c i = c' i) :
      run a ys acc c' = run a ys acc c := by
    induction ys generalizing acc with
    | nil => rfl
    | cons j ys ih =>
      have hb := ha j (by simp) acc.1 (fun i => c (acc.2+i))
      have hd : a j acc.1 (fun i => c' (acc.2+i)) =
          a j acc.1 (fun i => c (acc.2+i)) := by
        apply hap j (by simp)
        intro i hi
        apply h
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      change run a ys
        ((a j acc.1 (fun i => c' (acc.2+i))).1,
          acc.2+(a j acc.1 (fun i => c' (acc.2+i))).2) c' =
        run a ys
        ((a j acc.1 (fun i => c (acc.2+i))).1,
          acc.2+(a j acc.1 (fun i => c (acc.2+i))).2) c
      rw [hd]
      apply ih (fun j hj => ha j (by simp [hj]))
        (fun j hj => hap j (by simp [hj]))
      intro i hi
      apply h
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  change coinProbability T (fun r => P (run f xs (st, 0) (seedStream r)).1) =
    coinProbability U (fun r => P (run g xs (st, 0) (seedStream r)).1)
  induction xs generalizing st T U with
  | nil =>
    by_cases hP : P st <;> simp [run, coinProbability, hP]
  | cons j xs ih =>
    have hTf : xs.length*B ≤ T-B := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hT
      omega
    have hUf : xs.length*B ≤ U-B := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hU
      omega
    have decompose (a : ℕ → β → (ℕ → Bool) → β × ℕ) (V : ℕ)
        (ha : ∀ k ∈ j::xs, ∀ s c, (a k s c).2 ≤ B)
        (hap : ∀ k ∈ j::xs, ∀ s c c',
          (∀ i < (a k s c).2, c i = c' i) → a k s c' = a k s c)
        (hV : (j::xs).length*B ≤ V) :
        coinProbability V (fun r => P (run a (j::xs) (st, 0) (seedStream r)).1) =
          (∑ p : Bits B, coinProbability (V-B) (fun q =>
            P (run a xs ((a j st (seedStream p)).1, 0) (seedStream q)).1)) /
            (Fintype.card (Bits B) : ℝ) := by
      have hVB : B ≤ V := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hV
        omega
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hVB
      rw [Nat.add_sub_cancel_left]
      have hrest : xs.length*B ≤ N := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hV
        omega
      have hevent (s : β) (c c' : ℕ → Bool)
          (h : ∀ i < N, c i = c' i) :
          P (run a xs (s, 0) c).1 ↔ P (run a xs (s, 0) c').1 := by
        rw [prefix_run a xs (fun k hk => ha k (by simp [hk]))
          (fun k hk => hap k (by simp [hk])) (s, 0) c c'
          (fun i hi => h i (lt_of_lt_of_le (by simpa only [Nat.zero_add] using hi) hrest))]
      have hc := close_helper_stopping_tail_count B N (a j st)
        (ha j (by simp) st) (hap j (by simp) st)
        (fun s c => P (run a xs (s, 0) c).1) hevent
      have hr (r : Bits (B+N)) :
          (run a (j::xs) (st, 0) (seedStream r)).1 =
            (run a xs ((a j st (seedStream r)).1, 0)
              (fun i => seedStream r ((a j st (seedStream r)).2+i))).1 := by
        simpa only [run, List.foldl_cons, Nat.zero_add] using
          congrArg Prod.fst (shift a xs (a j st (seedStream r)).1
            (a j st (seedStream r)).2 (seedStream r))
      have hcard : (Fintype.card (Bits (B+N)) : ℝ) =
          (Fintype.card (Bits B) : ℝ) * (Fintype.card (Bits N) : ℝ) := by
        simp [Bits, pow_add]
      unfold coinProbability
      simp_rw [hr]
      rw [hc, hcard]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_rev]
      ring
    rw [decompose f T hf hfp hT, decompose g U hg hgp hU]
    congr 1
    calc
      _ = ∑ p : Bits B, coinProbability (U-B) (fun q =>
          P (run g xs ((f j st (seedStream p)).1, 0) (seedStream q)).1) := by
        apply Finset.sum_congr rfl
        intro p _
        exact ih (T-B) (U-B) (fun k hk => hf k (by simp [hk]))
          (fun k hk => hg k (by simp [hk]))
          (fun k hk => hfp k (by simp [hk]))
          (fun k hk => hgp k (by simp [hk]))
          (fun k hk => hl k (by simp [hk])) hTf hUf _
      _ = _ := by
        unfold coinProbability
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 1
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        have hh := hl j (by simp) st
          (fun s => P (run g xs (s, 0) (seedStream q)).1)
        unfold coinProbability at hh
        exact (div_left_inj₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hh

/-- A single loop of bounded stopping samples has the same state law as
independent fixed-size blocks. Each replacement sampler is local to its block
and has the same one-step law. -/
lemma close_helper_decoder_stopping_fold_law {β γ : Type}
    (sample : ℕ → β → (ℕ → Bool) → γ × ℕ)
    (padded : ℕ → β → (ℕ → Bool) → γ)
    (next : ℕ → β → γ → β) (initial : β) (m B T U : ℕ)
    (hbound : ∀ j < m, ∀ st coins, (sample j st coins).2 ≤ B)
    (hprefix : ∀ j < m, ∀ st coins coins',
      (∀ i < (sample j st coins).2, coins i = coins' i) →
      sample j st coins' = sample j st coins)
    (hpadded : ∀ j < m, ∀ st coins coins',
      (∀ i < B, coins i = coins' i) → padded j st coins' = padded j st coins)
    (hlaw : ∀ j < m, ∀ st (Q : γ → Prop),
      coinProbability B (fun r => Q (sample j st (seedStream r)).1) =
      coinProbability B (fun r => Q (padded j st (seedStream r))))
    (hT : m * B ≤ T) (hU : m * B ≤ U) (P : β → Prop) :
    coinProbability T (fun r => P
      (((List.range m).foldl
        (fun (acc : β × ℕ) j =>
          let draw := sample j acc.1 (fun i => seedStream r (acc.2+i))
          (next j acc.1 draw.1, acc.2+draw.2)) (initial, 0)).1)) =
    coinProbability U (fun r => P
      ((List.range m).foldl
        (fun st j => next j st (padded j st (fun i => seedStream r (j*B+i))))
        initial)) := by
  classical
  let f (j : ℕ) (st : β) (c : ℕ → Bool) : β × ℕ :=
    (next j st (sample j st c).1, (sample j st c).2)
  let g (j : ℕ) (st : β) (c : ℕ → Bool) : β × ℕ :=
    (next j st (padded j st c), B)
  have hfixed (n : ℕ) (c : ℕ → Bool) :
      (List.range n).foldl (fun (acc : β × ℕ) j =>
        let d := g j acc.1 (fun i => c (acc.2+i))
        (d.1, acc.2+d.2)) (initial, 0) =
      ((List.range n).foldl
        (fun st j => next j st (padded j st (fun i => c (j*B+i)))) initial, n*B) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      simp only [g, Nat.add_mul, Nat.one_mul]
  have h := close_helper_stopping_transition_fold f g (List.range m) B T U
    (by intro j hj st c; exact hbound j (List.mem_range.mp hj) st c)
    (by intro j hj st c; exact le_rfl)
    (by
      intro j hj st c c' hc
      have hd := hprefix j (List.mem_range.mp hj) st c c' hc
      simp only [f, hd])
    (by
      intro j hj st c c' hc
      have hd := hpadded j (List.mem_range.mp hj) st c c' hc
      simp only [g, hd])
    (by
      intro j hj st Q
      exact hlaw j (List.mem_range.mp hj) st (fun x => Q (next j st x)))
    (by simpa only [List.length_range] using hT)
    (by simpa only [List.length_range] using hU) initial P
  simpa only [f, hfixed] using h

/-- Fresh fair bits can be packed after bounded prefix-stopping Boolean
samples. The state update is deterministic and appends one output bit; the
sample sees only that output prefix. This is a finite sampling lemma, with
no machine, code parser, or arithmetic-decoding assumptions. -/
lemma close_helper_decoder_stopping_counts_law {α : Type}
    (sample : Word → (ℕ → Bool) → Bool × ℕ)
    (next : α → Word → ℕ → α × Word) (initial : α)
    (m S B T U : ℕ)
    (hnext : ∀ st v count, (next st v count).2.length = v.length + 1)
    (hbound : ∀ v, v.length < m → ∀ coins, (sample v coins).2 ≤ B)
    (hprefix : ∀ v, v.length < m → ∀ coins coins',
      (∀ i < (sample v coins).2, coins i = coins' i) →
      sample v coins' = sample v coins)
    (hT : m * S * B ≤ T) (hU : m * S * B ≤ U) (P : Word → Prop) :
    coinProbability T (fun r => P
      (((List.range m).foldl
        (fun (st : α × Word × ℕ) _ =>
          let draws := (List.range S).foldl
            (fun (acc : ℕ × ℕ) _ =>
              let draw := sample st.2.1 (fun i => seedStream r (acc.2+i))
              (acc.1 + (if draw.1 then 1 else 0), acc.2+draw.2))
            (0, st.2.2)
          let new := next st.1 st.2.1 draws.1
          (new.1, new.2, draws.2))
        (initial, [], 0)).2.1)) =
    coinProbability U (fun r => P
      (((List.range m).foldl
        (fun (st : α × Word) _ => next st.1 st.2
          ((List.range S).filter fun j =>
            (sample st.2 (fun i => seedStream r ((st.2.length*S+j)*B+i))).1).length)
        (initial, [])).2)) := by
  classical
  let batch (v : Word) (coins : ℕ → Bool) : ℕ × ℕ :=
    (List.range S).foldl (fun acc _ =>
      let draw := sample v (fun i => coins (acc.2+i))
      (acc.1 + (if draw.1 then 1 else 0), acc.2+draw.2)) (0, 0)
  let padded (v : Word) (coins : ℕ → Bool) : ℕ :=
    ((List.range S).filter fun j => (sample v (fun i => coins (j*B+i))).1).length
  have hbatch_bound (v : Word) (hv : v.length < m) (coins : ℕ → Bool) :
      (batch v coins).2 ≤ S*B := by
    have aux (xs : List ℕ) (acc : ℕ × ℕ) :
        (xs.foldl (fun acc _ =>
          let draw := sample v (fun i => coins (acc.2+i))
          (acc.1 + (if draw.1 then 1 else 0), acc.2+draw.2)) acc).2 ≤
        acc.2 + xs.length*B := by
      induction xs generalizing acc with
      | nil => simp
      | cons x xs ih =>
        have hb := hbound v hv (fun i => coins (acc.2+i))
        have hi := ih (acc.1 + (if (sample v (fun i => coins (acc.2+i))).1 then 1 else 0),
          acc.2+(sample v (fun i => coins (acc.2+i))).2)
        apply hi.trans
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    simpa only [batch, List.length_range, Nat.zero_add] using aux (List.range S) (0, 0)
  have hbatch_prefix (v : Word) (hv : v.length < m) (coins coins' : ℕ → Bool)
      (h : ∀ i < (batch v coins).2, coins i = coins' i) :
      batch v coins' = batch v coins := by
    let run (xs : List ℕ) (acc : ℕ × ℕ) (c : ℕ → Bool) :=
      xs.foldl (fun acc _ =>
        let draw := sample v (fun i => c (acc.2+i))
        (acc.1 + (if draw.1 then 1 else 0), acc.2+draw.2)) acc
    have mono (xs : List ℕ) (acc : ℕ × ℕ) (c : ℕ → Bool) :
        acc.2 ≤ (run xs acc c).2 := by
      induction xs generalizing acc with
      | nil => exact le_rfl
      | cons x xs ih =>
        exact (Nat.le_add_right acc.2 (sample v (fun i => c (acc.2+i))).2).trans
          (ih (acc.1 + (if (sample v (fun i => c (acc.2+i))).1 then 1 else 0),
            acc.2+(sample v (fun i => c (acc.2+i))).2))
    have aux (xs : List ℕ) (acc : ℕ × ℕ)
        (h : ∀ i < (run xs acc coins).2, coins i = coins' i) :
        run xs acc coins' = run xs acc coins := by
      induction xs generalizing acc with
      | nil => rfl
      | cons x xs ih =>
        let draw := sample v (fun i => coins (acc.2+i))
        let acc' : ℕ × ℕ := (acc.1 + (if draw.1 then 1 else 0), acc.2+draw.2)
        have hc : acc.2+draw.2 ≤ (run (x::xs) acc coins).2 := mono xs acc' coins
        have hd : sample v (fun i => coins' (acc.2+i)) = draw := by
          apply hprefix v hv
          intro i hi
          apply h
          change i < draw.2 at hi
          omega
        change run xs
          (acc.1 + (if (sample v (fun i => coins' (acc.2+i))).1 then 1 else 0),
            acc.2+(sample v (fun i => coins' (acc.2+i))).2) coins' = run xs acc' coins
        rw [hd]
        exact ih acc' h
    exact aux (List.range S) (0, 0) h
  have hpadded_prefix (v : Word) (hv : v.length < m) (coins coins' : ℕ → Bool)
      (h : ∀ i < S*B, coins i = coins' i) : padded v coins' = padded v coins := by
    unfold padded
    congr 1
    apply List.filter_congr
    intro j hj
    have hjS := List.mem_range.mp hj
    have hd : sample v (fun i => coins' (j*B+i)) =
        sample v (fun i => coins (j*B+i)) := by
      apply hprefix v hv
      intro i hi
      have hb := hbound v hv (fun i => coins (j*B+i))
      have hjB := Nat.mul_le_mul_right B (show j+1 ≤ S by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hjB
      exact h (j*B+i) (by omega)
    rw [hd]
  have hbatch_law (v : Word) (hv : v.length < m) (Q : ℕ → Prop) :
      coinProbability (S*B) (fun r => Q (batch v (seedStream r)).1) =
      coinProbability (S*B) (fun r => Q (padded v (seedStream r))) := by
    have hc (xs : List ℕ) (f : ℕ → Bool) (a : ℕ) :
        xs.foldl (fun acc j => acc + (if f j then 1 else 0)) a =
        a + (xs.filter f).length := by
      induction xs generalizing a with
      | nil => simp
      | cons x xs ih =>
        cases hx : f x <;> simp [List.foldl_cons, hx, ih]
        omega
    have hl := close_helper_decoder_stopping_fold_law
      (fun _ (_ : ℕ) coins => sample v coins)
      (fun _ (_ : ℕ) coins => (sample v coins).1)
      (fun _ acc b => acc + (if b then 1 else 0)) 0 S B (S*B) (S*B)
      (fun _ _ _ coins => hbound v hv coins)
      (fun _ _ _ coins coins' h => hprefix v hv coins coins' h)
      (fun _ _ _ coins coins' h => congrArg Prod.fst (hprefix v hv coins coins'
        (fun i hi => h i (lt_of_lt_of_le hi (hbound v hv coins)))))
      (fun _ _ _ _ => rfl) (by rfl) (by rfl) Q
    simpa only [batch, padded, hc, Nat.zero_add] using hl
  let draw (j : ℕ) (st : α × Word) (coins : ℕ → Bool) : ℕ × ℕ :=
    if st.2.length < m then batch st.2 coins else (0, 0)
  let pad (j : ℕ) (st : α × Word) (coins : ℕ → Bool) : ℕ :=
    if st.2.length < m then padded st.2 coins else 0
  have hl := close_helper_decoder_stopping_fold_law draw pad
    (fun _ st count => next st.1 st.2 count) (initial, []) m (S*B) T U
    (by
      intro j hj st coins
      dsimp only [draw]
      split
      · exact hbatch_bound st.2 ‹_› coins
      · exact Nat.zero_le _)
    (by
      intro j hj st coins coins' h
      dsimp only [draw] at h ⊢
      by_cases hv : st.2.length < m
      · simp only [hv, ite_true] at h ⊢
        exact hbatch_prefix st.2 hv coins coins' h
      · simp only [hv, ite_false])
    (by
      intro j hj st coins coins' h
      dsimp only [pad]
      split
      · exact hpadded_prefix st.2 ‹_› coins coins' h
      · rfl)
    (by
      intro j hj st Q
      dsimp only [draw, pad]
      by_cases hv : st.2.length < m
      · simp only [hv, ite_true]
        exact hbatch_law st.2 hv Q
      · simp only [hv, ite_false])
    (by simpa only [Nat.mul_assoc] using hT)
    (by simpa only [Nat.mul_assoc] using hU) (fun st => P st.2)
  have hshift (xs : List ℕ) (v : Word) (coins : ℕ → Bool) (c : ℕ) (acc : ℕ × ℕ) :
      xs.foldl (fun acc _ =>
        let d := sample v (fun i => coins (acc.2+i))
        (acc.1 + (if d.1 then 1 else 0), acc.2+d.2)) (acc.1, c+acc.2) =
      let result := xs.foldl (fun acc _ =>
        let d := sample v (fun i => coins (c+(acc.2+i)))
        (acc.1 + (if d.1 then 1 else 0), acc.2+d.2)) acc
      (result.1, c+result.2) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simpa only [List.foldl_cons, Nat.add_assoc] using ih
        (acc.1 + (if (sample v (fun i => coins (c+(acc.2+i)))).1 then 1 else 0),
          acc.2+(sample v (fun i => coins (c+(acc.2+i)))).2)
  let packedStep (coins : ℕ → Bool) (st : α × Word × ℕ) (_ : ℕ) :=
    let draws := (List.range S).foldl (fun acc _ =>
      let d := sample st.2.1 (fun i => coins (acc.2+i))
      (acc.1 + (if d.1 then 1 else 0), acc.2+d.2)) (0, st.2.2)
    let new := next st.1 st.2.1 draws.1
    (new.1, new.2, draws.2)
  let blockStep (coins : ℕ → Bool) (st : α × Word) (_ : ℕ) :=
    next st.1 st.2 ((List.range S).filter fun j =>
      (sample st.2 (fun i => coins ((st.2.length*S+j)*B+i))).1).length
  have hpacked_length (coins : ℕ → Bool) (k : ℕ) :
      (((List.range k).foldl (packedStep coins) (initial, [], 0)).2.1).length = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (hnext _ _ _).trans (congrArg (fun n => n+1) ih)
  have hblock_length (coins : ℕ → Bool) (k : ℕ) :
      (((List.range k).foldl (blockStep coins) (initial, [])).2).length = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (hnext _ _ _).trans (congrArg (fun n => n+1) ih)
  have hpacked (coins : ℕ → Bool) (k : ℕ) (hk : k ≤ m) :
      (List.range k).foldl (fun (acc : (α × Word) × ℕ) j =>
        let d := draw j acc.1 (fun i => coins (acc.2+i))
        (next acc.1.1 acc.1.2 d.1, acc.2+d.2)) ((initial, []), 0) =
      let st := (List.range k).foldl (packedStep coins) (initial, [], 0)
      ((st.1, st.2.1), st.2.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkm : k < m := by omega
      have hv := hpacked_length coins k
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      dsimp only [draw]
      rw [ite_eq_left (by simpa only [hv] using hkm)]
      have hs := hshift (List.range S)
        ((List.range k).foldl (packedStep coins) (initial, [], 0)).2.1 coins
        ((List.range k).foldl (packedStep coins) (initial, [], 0)).2.2 (0, 0)
      simp only [Nat.add_zero] at hs
      dsimp only [packedStep]
      rw [hs]
  have hblock (coins : ℕ → Bool) (k : ℕ) (hk : k ≤ m) :
      (List.range k).foldl (fun st j =>
        next st.1 st.2 (pad j st (fun i => coins (j*(S*B)+i)))) (initial, []) =
      (List.range k).foldl (blockStep coins) (initial, []) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkm : k < m := by omega
      have hv := hblock_length coins k
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      dsimp only [pad]
      rw [ite_eq_left (by simpa only [hv] using hkm)]
      let st := (List.range k).foldl (blockStep coins) (initial, [])
      have hvs : st.2.length = k := hv
      change next st.1 st.2 (padded st.2 (fun i => coins (k*(S*B)+i))) =
        next st.1 st.2 ((List.range S).filter fun j =>
          (sample st.2 (fun i => coins ((st.2.length*S+j)*B+i))).1).length
      simp only [padded, hvs, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  simpa only [hpacked _ m (le_refl m), hblock _ m (le_refl m),
    packedStep, blockStep] using hl

/-- The iterative state presentation agrees with recursive arithmetic
decoding. This identity is independent of the source of the estimates. -/
lemma close_helper_decoder_arithmetic_fold (G m num den : ℕ) (q : Word → ℕ) :
    ((List.range m).foldl
      (fun (st : ArithmeticState × Word) _ =>
        let j := q st.2
        let bit := decide (¬ (num*G^(st.1.depth+1) <
          (st.1.lo*G+st.1.width*(G-j))*den))
        (intervalStep G j bit st.1, st.2++[bit]))
      (⟨0,1,0⟩, [])).2 = arithmeticDecode G q m num den := by
  have haux (xs : List ℕ) (st : ArithmeticState) (v : Word) :
      (xs.foldl
        (fun (st : ArithmeticState × Word) _ =>
          let j := q st.2
          let bit := decide (¬ (num*G^(st.1.depth+1) <
            (st.1.lo*G+st.1.width*(G-j))*den))
          (intervalStep G j bit st.1, st.2++[bit])) (st,v)).2 =
        arithmeticDecodeAux G q num den xs.length st v := by
    induction xs generalizing st v with
    | nil => rfl
    | cons x xs ih =>
      simpa only [List.foldl_cons, List.length_cons, arithmeticDecodeAux] using ih _ _
  simpa only [List.length_range, arithmeticDecode] using haux (List.range m) ⟨0,1,0⟩ []

/-- A total bounded virtual call certifies the demand sample's consumption,
prefix stopping property, and agreement with its numerical counterpart. -/
lemma close_helper_decoder_sample_certificate (V : StreamMachine)
    (program z : Word) (n a b : ℕ) (ha : 2 ≤ a)
    (sample : Word → (ℕ → Bool) → Bool × ℕ)
    (hsample_def : ∀ v coins, sample v coins =
      if (List.range (a - 1)).all (fun i => !(coins i)) then (coins (a - 1), a)
      else
        let inputs : StreamInputs :=
          ⟨fun i => program[i]?, z++v, fun i => coins (a+i)⟩
        letI : Decidable (∃ t : ℕ,
          (streamRun V inputs t (initialCfg V false)).stopped = true) :=
          Classical.propDecidable _
        if h : ∃ t : ℕ,
            (streamRun V inputs t (initialCfg V false)).stopped = true then
          let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
          (cfg.output.headD false, a+cfg.coinCursor)
        else (false, a))
    (htotal : ∀ v : Word, v.length ≤ n → ∀ r : Bits b,
      ∃ w, (streamInterface V).rEval b program (z++v) r = some w) :
    ∀ v : Word, v.length ≤ n → ∀ coins : ℕ → Bool,
      (sample v coins).2 ≤ a+b ∧
      (∀ coins', (∀ i < (sample v coins).2, coins i = coins' i) →
        sample v coins' = sample v coins) ∧
      (sample v coins).1 = numericSmooth V program a b (z++v) coins := by
  classical
  have hcursor (advice : Word) (coins : ℕ → Bool) (t : ℕ) :
      (streamRun V ⟨fun i => program[i]?, advice, coins⟩ t
        (initialCfg V false)).coinCursor ≤ t := by
    have hstep (c : StreamCfg) :
        (stepFrozen V ⟨fun i => program[i]?, advice, coins⟩ c).coinCursor ≤
          c.coinCursor+1 := by
      unfold stepFrozen
      split
      · simp
      · cases V.table[c.state]?.getD .halt <;> simp
    induction t with
    | zero => simp [streamRun, initialCfg]
    | succ t ih => exact (hstep _).trans (Nat.add_le_add_right ih 1)
  have hhalt (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
      (streamRun V ⟨fun i => program[i]?, z++v, coins⟩ b
        (initialCfg V false)).stopped = true := by
    let r : Bits b := fun i => coins i.val
    obtain ⟨out, hout⟩ := htotal v hv r
    have heq := close_helper_decoder_consumed_prefix V program (z++v) b coins
      (seedStream r) (by
        intro i hi
        have hib := lt_of_lt_of_le hi (hcursor (z++v) coins b)
        simp [seedStream, hib, r])
    rw [heq]
    change (if (streamRun V ⟨fun i => program[i]?, z++v, seedStream r⟩ b
      (initialCfg V false)).stopped then some _ else none) = some out at hout
    split at hout
    · assumption
    · cases hout
  have hfreeze (inputs : StreamInputs) (t t' : ℕ) (ht : t ≤ t')
      (hs : (streamRun V inputs t (initialCfg V false)).stopped = true) :
      streamRun V inputs t' (initialCfg V false) =
        streamRun V inputs t (initialCfg V false) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.add_succ, streamRun_succ, ih (Nat.le_add_right _ _)]
      simp [stepFrozen, hs]
  have hsample (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
      sample v coins =
        if (List.range (a - 1)).all (fun i => !(coins i)) then (coins (a - 1), a)
        else
          let cfg := streamRun V
            ⟨fun i => program[i]?, z++v, fun i => coins (a+i)⟩ b
            (initialCfg V false)
          (cfg.output.headD false, a+cfg.coinCursor) := by
    by_cases hg : (List.range (a-1)).all (fun i => !(coins i)) = true
    · simp only [hsample_def, hg, ↓reduceIte]
    · let inputs : StreamInputs :=
        ⟨fun i => program[i]?, z++v, fun i => coins (a+i)⟩
      have hs : (streamRun V inputs b (initialCfg V false)).stopped = true :=
        hhalt v hv _
      have hex : ∃ t, (streamRun V inputs t (initialCfg V false)).stopped = true :=
        ⟨b, hs⟩
      have heq := hfreeze inputs (Nat.find hex) b (Nat.find_min' hex hs)
        (Nat.find_spec hex)
      simp only [hsample_def, hg]
      rw [dite_eq_left hex]
      exact congrArg (fun cfg : StreamCfg => (cfg.output.headD false, a+cfg.coinCursor))
        heq.symm
  have hbound (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
      (sample v coins).2 ≤ a+b := by
    rw [hsample v hv coins]
    split
    · simp
    · exact Nat.add_le_add_left (hcursor _ _ b) a
  have hprefix (v : Word) (hv : v.length ≤ n) (coins coins' : ℕ → Bool)
      (hag : ∀ i < (sample v coins).2, coins i = coins' i) :
      sample v coins' = sample v coins := by
    have hlow : a ≤ (sample v coins).2 := by
      rw [hsample v hv coins]
      split <;> simp
    have hgate : (List.range (a-1)).all (fun i => !(coins' i)) =
        (List.range (a-1)).all (fun i => !(coins i)) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have he (i : ℕ) (hi : i ∈ List.range (a-1)) : coins i = coins' i :=
        hag i (lt_of_lt_of_le (by have := List.mem_range.mp hi; omega) hlow)
      constructor <;> intro hg i hi <;> simpa only [he i hi] using hg i hi
    rw [hsample v hv coins', hsample v hv coins, hgate]
    split
    · have he := hag (a-1) (lt_of_lt_of_le (by omega) hlow)
      simp only [he]
    · rename_i hg
      have hsize : (sample v coins).2 = a+
          (streamRun V ⟨fun i => program[i]?, z++v, fun i => coins (a+i)⟩ b
            (initialCfg V false)).coinCursor := by
        simp only [hsample v hv coins, hg, Bool.false_eq_true, ↓reduceIte]
      have heq := close_helper_decoder_consumed_prefix V program (z++v) b
        (fun i => coins (a+i)) (fun i => coins' (a+i)) (by
          intro i hi
          apply hag
          rw [hsize]
          omega)
      rw [heq]
  have hbit (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
      (sample v coins).1 = numericSmooth V program a b (z++v) coins := by
    rw [hsample v hv coins]
    unfold numericSmooth
    split
    · rfl
    · have heq := close_helper_decoder_consumed_prefix V program (z++v) b
        (fun i => coins (a+i)) (seedStream (fun i : Fin b => coins (a+i.val))) (by
          intro i hi
          have hib := lt_of_lt_of_le hi (hcursor _ _ b)
          simp [seedStream, hib])
      simp only [streamInterface, ← heq, hhalt v hv, ↓reduceIte, Option.getD_some]
  intro v hv coins
  exact ⟨hbound v hv coins, hprefix v hv coins, hbit v hv coins⟩

/-- Finite fair-seed coupling for the pure demand evaluator. This contains no
machine construction or runtime bound: unused suffixes of each bounded
virtual call can be deleted, and the remaining fresh bits retain their law. -/
theorem close_helper_decoder_demand_law (V : StreamMachine)
    (eval : Word → Word → Word → (ℕ → Bool) → Word)
    (heval : ∀ program code z coins, eval program code z coins =
        match parseCode code with
        | none => []
        | some (tag, m, n, a, s, k, payload) =>
          if !tag then payload else
          let p := codingParams n a
          let sample : Word → ℕ → Bool × ℕ := fun v cursor =>
            if (List.range (a-1)).all (fun i => !(coins (cursor+i))) then
              (coins (cursor+(a-1)), cursor+a)
            else
              let inputs : StreamInputs :=
                ⟨fun i => program[i]?, z++v, fun i => coins (cursor+a+i)⟩
              letI : Decidable (∃ t : ℕ,
                (streamRun V inputs t (initialCfg V false)).stopped = true) :=
                Classical.propDecidable _
              if h : ∃ t : ℕ,
                  (streamRun V inputs t (initialCfg V false)).stopped = true then
                let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
                (cfg.output.headD false, cursor+a+cfg.coinCursor)
              else (false, cursor+a)
          ((List.range m).foldl
            (fun (st : ArithmeticState × Word × ℕ) _ =>
              let draws := (List.range p.S).foldl
                (fun (acc : ℕ × ℕ) _ =>
                  let draw := sample st.2.1 acc.2
                  (acc.1 + (if draw.1 then 1 else 0), draw.2))
                (0, st.2.2)
              let j := roundedCountExact p s draws.1
              let bit := decide (¬ (bigValue payload*p.G^(st.1.depth+1) <
                (st.1.lo*p.G+st.1.width*(p.G-j))*2^k))
              (intervalStep p.G j bit st.1, st.2.1++[bit], draws.2))
            (⟨0,1,0⟩, [], 0)).2.1)
    (program code z : Word) (n a b T : ℕ)
    (ha : 2 ≤ a)
    (hcode : ConstructedCode n a code)
    (htotal : ∀ v : Word, v.length ≤ n → ∀ r : Bits b,
      ∃ w, (streamInterface V).rEval b program (z++v) r = some w)
    (hfit : n*(codingParams n a).S*(a+b) ≤ T) (w : Word) :
    coinProbability T (fun r => eval program code z (seedStream r) = w) =
      coinProbability (n*(codingParams n a).S*(a+b)) (fun r =>
        (numericDecoder V program code z b (seedStream r)).getD [] = w) := by
  classical
  let sample : Word → (ℕ → Bool) → Bool × ℕ := fun v coins =>
    if (List.range (a-1)).all (fun i => !(coins i)) then
      (coins (a-1), a)
    else
      let inputs : StreamInputs :=
        ⟨fun i => program[i]?, z++v, fun i => coins (a+i)⟩
      if h : ∃ t : ℕ,
          (streamRun V inputs t (initialCfg V false)).stopped = true then
        let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
        (cfg.output.headD false, a+cfg.coinCursor)
      else (false, a)
  have hcertificate := close_helper_decoder_sample_certificate V program z n a b ha
    sample (by intro v coins; rfl) htotal
  have hbound (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
      (sample v coins).2 ≤ a+b := (hcertificate v hv coins).1
  have hprefix (v : Word) (hv : v.length ≤ n) (coins coins' : ℕ → Bool)
      (hag : ∀ i < (sample v coins).2, coins i = coins' i) :
      sample v coins' = sample v coins := (hcertificate v hv coins).2.1 coins' hag
  have hbit (v : Word) (hv : v.length ≤ n) (coins : ℕ → Bool) :
      (sample v coins).1 = numericSmooth V program a b (z++v) coins :=
    (hcertificate v hv coins).2.2
  rcases hcode with ⟨m, payload, hm, hp, rfl⟩ |
    ⟨m, s, k, payload, hm, hs, hk, hp, rfl⟩
  · have hparse : parseCode ([false]++gamma m++payload) =
        some (false, m, 0, 0, 0, m, payload) := by
      simp [parseCode, gamma_roundtrip, hp]
    simp only [heval, numericDecoder, hparse]
    simp only [Bool.not_false, ↓reduceIte]
    by_cases he : payload = w <;>
      simp [coinProbability, he]
  · have hparse : parseCode
        ([true]++gamma m++gamma n++gamma a++gamma s++gamma k++payload) =
          some (true, m, n, a, s, k, payload) := by
      simp [parseCode, List.append_assoc, gamma_roundtrip, hm, ha, hs, hk, hp]
    let p := codingParams n a
    let next : ArithmeticState → Word → ℕ → ArithmeticState × Word := fun st v count =>
      let j := roundedCountExact p s count
      let bit := decide (¬ (bigValue payload*p.G^(st.depth+1) <
        (st.lo*p.G+st.width*(p.G-j))*2^k))
      (intervalStep p.G j bit st, v++[bit])
    have hnext (st : ArithmeticState) (v : Word) (count : ℕ) :
        (next st v count).2.length = v.length+1 := by
      simp [next]
    have hmB : m*p.S*(a+b) ≤ n*p.S*(a+b) := by
      exact Nat.mul_le_mul_right (a+b) (Nat.mul_le_mul_right p.S hm)
    have hlaw := close_helper_decoder_stopping_counts_law sample next ⟨0,1,0⟩
      m p.S (a+b) T (n*p.S*(a+b)) hnext
      (fun v hv => hbound v (by omega))
      (fun v hv => hprefix v (by omega)) (hmB.trans hfit) hmB (fun v => v = w)
    have hshift (v : Word) (cursor : ℕ) (coins : ℕ → Bool) :
        (if (List.range (a-1)).all (fun i => !(coins (cursor+i))) then
          (coins (cursor+(a-1)), cursor+a)
        else
          let inputs : StreamInputs :=
            ⟨fun i => program[i]?, z++v, fun i => coins (cursor+a+i)⟩
          if h : ∃ t, (streamRun V inputs t (initialCfg V false)).stopped = true then
            let cfg := streamRun V inputs (Nat.find h) (initialCfg V false)
            (cfg.output.headD false, cursor+a+cfg.coinCursor)
          else (false, cursor+a)) =
        let draw := sample v (fun i => coins (cursor+i))
        (draw.1, cursor+draw.2) := by
      simp only [sample, Nat.add_assoc]
      split
      · rfl
      · split <;> rfl
    have hrect (coins : ℕ → Bool) :
        ((List.range m).foldl
          (fun (st : ArithmeticState × Word) _ => next st.1 st.2
            ((List.range p.S).filter fun j =>
              (sample st.2 (fun i => coins ((st.2.length*p.S+j)*(a+b)+i))).1).length)
          (⟨0,1,0⟩, [])).2 =
          (numericDecoder V program
            ([true]++gamma m++gamma n++gamma a++gamma s++gamma k++payload)
            z b coins).getD [] := by
      have haux (xs : List ℕ) (st : ArithmeticState) (v : Word)
          (hx : xs.length+v.length ≤ n) :
          xs.foldl
            (fun (st : ArithmeticState × Word) _ => next st.1 st.2
              ((List.range p.S).filter fun j =>
                (sample st.2 (fun i => coins ((st.2.length*p.S+j)*(a+b)+i))).1).length)
            (st,v) =
          xs.foldl
            (fun (st : ArithmeticState × Word) _ => next st.1 st.2
              ((List.range p.S).filter fun j =>
                numericSmooth V program a b (z++st.2)
                  (fun i => coins ((st.2.length*p.S+j)*(a+b)+i))).length)
            (st,v) := by
        induction xs generalizing st v with
        | nil => rfl
        | cons x xs ih =>
          have hv : v.length ≤ n := by simp only [List.length_cons] at hx; omega
          have hc : ((List.range p.S).filter fun j =>
                (sample v (fun i => coins ((v.length*p.S+j)*(a+b)+i))).1).length =
              ((List.range p.S).filter fun j => numericSmooth V program a b (z++v)
                (fun i => coins ((v.length*p.S+j)*(a+b)+i))).length := by
            congr 1
            apply List.filter_congr
            intro j hj
            exact hbit v hv _
          simp only [List.foldl_cons]
          rw [hc]
          apply ih
          simp only [List.length_append, List.length_singleton]
          simp only [List.length_cons] at hx
          omega
      rw [haux (List.range m) ⟨0,1,0⟩ [] (by simpa using hm)]
      simp only [numericDecoder, hparse]
      exact close_helper_decoder_arithmetic_fold p.G m (bigValue payload) (2^k)
        (fun v => roundedCountExact p s
          ((List.range p.S).filter fun j => numericSmooth V program a b (z++v)
            (fun i => coins ((v.length*p.S+j)*(a+b)+i))).length)
    simp only [heval, hparse, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hshift]
    change coinProbability T (fun r =>
      ((List.range m).foldl
        (fun (st : ArithmeticState × Word × ℕ) _ =>
          let draws := (List.range p.S).foldl
            (fun (acc : ℕ × ℕ) _ =>
              let draw := sample st.2.1 (fun i => seedStream r (acc.2+i))
              (acc.1+(if draw.1 then 1 else 0), acc.2+draw.2)) (0,st.2.2)
          let new := next st.1 st.2.1 draws.1
          (new.1,new.2,draws.2)) (⟨0,1,0⟩,[],0)).2.1 = w) = _
    simpa only [hrect] using hlaw

/-- The operational construction with an explicit numerical certificate: one
controller reads only the framed program and code, and invokes the virtual
program until halt. The bound is not part of its input. Its private law equals
the deterministic driver's law on rectangular finite coin blocks, including
unused bits after each halted call. No predictor clock or polynomial padding
certificate is involved in this construction statement. -/
theorem close_helper_decoder_unclocked_controller (V : StreamMachine) :
    ∃ decoder : StreamMachine, ∃ A k : ℕ, 0 < A ∧ 1 ≤ k ∧
      ∀ (program code z : Word) (n a b : ℕ),
        0 < n → 2 ≤ a → ConstructedCode n a code →
        (∀ v : Word, v.length ≤ n → ∀ r : Bits b,
          ∃ w, (streamInterface V).rEval b program (z++v) r = some w) →
        ∀ T : ℕ,
          A*((decoderPaddedInput program code z
            (List.replicate (n*(codingParams n a).S*(a+b)) false)
            n (2^a) b).length+1)^k ≤ T →
          (∀ r : Bits T, ∃ w, (streamInterface decoder).rEval T
            (gamma program.length++program++code) z r = some w) ∧
          ∀ w, programSuccess (streamInterface decoder) T
            (gamma program.length++program++code) z w =
            coinProbability (n*(codingParams n a).S*(a+b)) (fun r =>
              decoderPaddedDriver V
                (decoderPaddedInput program code z (List.ofFn r) n (2^a) b) = w) := by
  classical
  obtain ⟨eval, heval, decoder, A, k, hA, hk, hdecoder⟩ :=
    close_helper_decoder_demand_machine V
  refine ⟨decoder, A, k, hA, hk, ?_⟩
  intro program code z n a b hn ha hcode htotal T hT
  have hpower : 0 < (2 : ℕ)^a := pow_pos (by decide) _
  let B := n*(codingParams n a).S*(a+b)
  let P := (decoderPaddedInput program code z (List.replicate B false)
    n (2^a) b).length
  have hBP : B ≤ P := by
    dsimp [P, B]
    simp only [decoderPaddedInput, encodeWord, List.length_append,
      List.length_replicate]
    omega
  have hfit : B ≤ T := by
    calc
      B ≤ P+1 := by omega
      _ ≤ (P+1)^k := Nat.le_pow hk
      _ ≤ A*(P+1)^k := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right ((P+1)^k) (show 1 ≤ A by omega)
      _ ≤ T := hT
  have hfreeze (inputs : StreamInputs) (t : ℕ)
      (hs : (streamRun decoder inputs t (initialCfg decoder false)).stopped = true)
      (l : ℕ) :
      streamRun decoder inputs (t+l) (initialCfg decoder false) =
        streamRun decoder inputs t (initialCfg decoder false) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.add_succ, streamRun_succ, ih]
      simp [stepFrozen, hs]
  have hrun (r : Bits T) :
      (streamInterface decoder).rEval T
        (gamma program.length++program++code) z r =
          some (eval program code z (seedStream r)) := by
    obtain ⟨steps, hsteps, hstop, hout⟩ :=
      hdecoder program code z n a b hn ha hcode htotal (seedStream r)
    have hstepsT : steps ≤ T := hsteps.trans hT
    have hfinal :
        streamRun decoder
          ⟨fun i => (gamma program.length++program++code)[i]?, z, seedStream r⟩
          T (initialCfg decoder false) =
        streamRun decoder
          ⟨fun i => (gamma program.length++program++code)[i]?, z, seedStream r⟩
          steps (initialCfg decoder false) := by
      simpa only [Nat.add_sub_of_le hstepsT] using
        hfreeze _ steps hstop (T-steps)
    change (if (streamRun decoder
      ⟨fun i => (gamma program.length++program++code)[i]?, z, seedStream r⟩
      T (initialCfg decoder false)).stopped then
      some (streamRun decoder
        ⟨fun i => (gamma program.length++program++code)[i]?, z, seedStream r⟩
        T (initialCfg decoder false)).output else none) = _
    rw [hfinal, hstop, hout]
    rfl
  refine ⟨fun r => ⟨eval program code z (seedStream r), hrun r⟩, ?_⟩
  intro w
  unfold programSuccess
  simp_rw [hrun, Option.some.injEq]
  rw [close_helper_decoder_demand_law V eval heval program code z n a b T
    ha hcode htotal hfit w]
  congr 1
  funext r
  have hcoins : (fun i => (List.ofFn r)[i]?.getD false) = seedStream r := by
    funext i
    simp only [List.getElem?_ofFn, seedStream]
    split <;> rfl
  rw [close_helper_decoder_padded_numeric V program code z (List.ofFn r) n a b
    hn ha hcode, hcoins]

/-- There is a single stream-machine program for the arithmetic-coding decoder that works
for every polynomial-time predictor, with polynomial running time. -/
theorem generic_decoder_program (V : StreamMachine)
    (hlaw : decoderPaddedSpec V (decoderPaddedDriver V))
    (h_decoder_numeric_padding : ∀ (V : StreamMachine) (L : Predictor (streamInterface V))
      (_hPPT : PolynomialClock L.clock),
    ∃ C d : ℕ, 0 < C ∧ ∀ n a code z (r : Bits (codingCoinCount L n a z)),
      0 < n → 2 ≤ a → ConstructedCode n a code →
      (decoderPaddedInput L.program code z (List.ofFn r) n (2 ^ a)
        (sampleClock L z n)).length ≤ C * (z.length + n + 2 ^ a + 2) ^ d) :
    ∃ decoder : StreamMachine, ∀ L : Predictor (streamInterface V),
      PolynomialClock L.clock → ∃ D e, SourceDecoderRuntime V decoder L D e := by
  classical
  obtain ⟨decoder, A, k, hA, hk, hcontroller⟩ :=
    close_helper_decoder_unclocked_controller V
  refine ⟨decoder, ?_⟩
  intro L hPPT
  obtain ⟨C, d, hC, hpad⟩ := h_decoder_numeric_padding V L hPPT
  let D := A*(C+1)^k+C
  let e := d*k+d+1
  refine ⟨D, e, by dsimp [D]; positivity, by dsimp [e]; omega, ?_⟩
  intro n a code z hn ha hcode
  have hpower : 0 < (2:ℕ)^a := pow_pos (by decide) _
  let N := z.length+n+2^a+2
  let B := codingCoinCount L n a z
  let P := (decoderPaddedInput L.program code z (List.replicate B false)
    n (2^a) (sampleClock L z n)).length
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hP : P ≤ C*N^d := by
    simpa only [List.ofFn_const] using hpad n a code z (fun _ => false) hn ha hcode
  have hcoins : B ≤ P := by
    dsimp [P]
    simp only [decoderPaddedInput, encodeWord, List.length_append,
      List.length_replicate]
    omega
  have hde : d ≤ e := by dsimp [e]; omega
  have hdke : d*k ≤ e := by dsimp [e]; omega
  have h1pow : 1 ≤ N^d := one_le_pow₀ hN
  have hbase : P+1 ≤ (C+1)*N^d := by
    calc
      _ ≤ C*N^d+N^d := Nat.add_le_add hP h1pow
      _ = (C+1)*N^d := by ring
  have hruntime : A*(P+1)^k ≤ D*N^e := by
    calc
      _ ≤ A*((C+1)*N^d)^k :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left hbase k)
      _ = (A*(C+1)^k)*N^(d*k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ D*N^e := Nat.mul_le_mul (by dsimp [D]; omega)
        (Nat.pow_le_pow_right hN hdke)
  have hcoinbound : codingCoinCount L n a z ≤ D*N^e := by
    exact hcoins.trans (hP.trans (Nat.mul_le_mul (by dsimp [D]; omega)
      (Nat.pow_le_pow_right hN hde)))
  refine ⟨hcoinbound, ?_⟩
  intro T hT
  have htotal (v : Word) (hv : v.length ≤ n) (r : Bits (sampleClock L z n)) :
      ∃ w, (streamInterface V).rEval (sampleClock L z n) L.program (z++v) r = some w := by
    have ht : L.clock (z++v).length ≤ sampleClock L z n := by
      simp only [List.length_append]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (L.clock (z.length+i.val)))
        (Finset.mem_univ (⟨v.length, by omega⟩ : Fin (n+1)))
    obtain ⟨bit, hbit⟩ := L.total (z++v) (takeBits ht r)
    refine ⟨[bit], close_helper_decoder_seed_persistence V _ _ L.program (z++v)
      (takeBits ht r) r [bit] ht ?_ hbit⟩
    intro i hi hI
    rfl
  have hrun := hcontroller L.program code z n a (sampleClock L z n)
    hn ha hcode htotal T (hruntime.trans hT)
  refine ⟨hrun.1, ?_⟩
  intro w
  rw [hrun.2 w]
  change coinProbability B (fun r => decoderPaddedDriver V
      (decoderPaddedInput L.program code z (List.ofFn r) n (2^a) (sampleClock L z n)) = w) =
    coinProbability B (fun r => decoderOutput L code z (seedStream r) = some w)
  congr 1
  funext r
  rw [hlaw L n a code z r hn ha hcode]
  have hdefined : ∃ out, decoderOutput L code z (seedStream r) = some out := by
    rcases hcode with ⟨m, payload, hm, hp, rfl⟩ |
      ⟨m, s, q, payload, hm, hs, hq, hp, rfl⟩
    · have hparse : parseCode ([false]++gamma m++payload) =
          some (false, m, 0, 0, 0, m, payload) := by
        simp [parseCode, gamma_roundtrip, hp]
      unfold decoderOutput
      rw [hparse]
      simp
    · have hparse : parseCode
          ([true]++gamma m++gamma n++gamma a++gamma s++gamma q++payload) =
          some (true, m, n, a, s, q, payload) := by
        simp [parseCode, List.append_assoc, gamma_roundtrip, hm, ha, hs, hq, hp]
      unfold decoderOutput
      rw [hparse]
      simp
  obtain ⟨out, hout⟩ := hdefined
  simp [hout]

/-- Encode one transition with a total, false-padded program stream and recover
its entire output, including the output of configurations that have not halted.
The encoding grows by at most a machine-dependent constant at each step. -/
theorem close_helper_rejection_cfg_step_FP (V : StreamMachine) :
    ∃ pack : StreamCfg → Word, ∃ F observe : Word → Word, ∃ K : ℕ,
      F ∈ Complexity.FP ∧ observe ∈ Complexity.FP ∧
      (∀ (program advice coins : Word) (c : StreamCfg),
        F (Complexity.pair (Complexity.pair program (Complexity.pair advice coins))
          (pack c)) =
        Complexity.pair (Complexity.pair program (Complexity.pair advice coins))
          (pack (stepFrozen V
            ⟨fun i => some (program[i]?.getD false), advice, fun i => coins[i]?.getD false⟩ c))) ∧
      (∀ c : StreamCfg, observe (pack c) =
        c.output) ∧
      (∀ s c, (pack (stepFrozen V s c)).length ≤ (pack c).length + K) := by
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hpair {k : ℕ} {f g : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => Complexity.pair (f v) (g v)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.pairing hf hg).of_eq (fun _ => rfl)
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    happly (Complexity.Cobham.bit b) hf
  have hf := Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP
  have hs := Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP
  have fst_nil : Complexity.pairFst [] = [] := rfl
  have snd_nil : Complexity.pairSnd [] = [] := rfl
  have hempty {k : ℕ} {g x y : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if g v = [] then y v else x v) := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn hg) hx hy).of_eq ?_
    intro v
    cases h : g v with
    | nil => simp [Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
    | cons b bs => cases b <;>
        simp [Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
  have hhead {k : ℕ} {g x y : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (g v).headD false then x v else y v) := by
    refine (Complexity.Cobham.iteFn hg hx hy).of_eq ?_
    intro v
    cases h : g v with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hprepend {k : ℕ} {g x : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) :
      Complexity.Cobham (fun v => (g v).headD false :: x v) := by
    exact (hhead hg (hcons true hx) (hcons false hx)).of_eq (fun v => by
      cases h : (g v).headD false <;> rfl)
  let work : List (Word × Word) → Word := fun ps =>
    ps.foldr (fun p r => Complexity.pair (Complexity.pair p.1 p.2) r) []
  have work_nil : work [] = [] := rfl
  have work_cons (p : Word × Word) (ps : List (Word × Word)) :
      work (p :: ps) = Complexity.pair (Complexity.pair p.1 p.2) (work ps) := rfl
  let pick : ℕ → Word → Word := fun n =>
    Nat.rec Complexity.pairFst (fun _ prev w => prev (Complexity.pairSnd w)) n
  have pick_nil (n : ℕ) : pick n [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [pick, snd_nil] using ih
  have hpick (n : ℕ) {k : ℕ} {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => pick n (g v)) := by
    induction n generalizing g with
    | zero => exact happly hf hg
    | succ n ih => exact ih (happly hs hg)
  have pick_work (n : ℕ) (ps : List (Word × Word)) :
      (Complexity.pairFst (pick n (work ps)), Complexity.pairSnd (pick n (work ps))) =
        ps[n]?.getD ([],[]) := by
    induction n generalizing ps with
    | zero => cases ps <;> simp [pick, work_nil, work_cons, fst_nil, snd_nil]
    | succ n ih =>
      cases ps with
      | nil => simp [work_nil, pick_nil, fst_nil, snd_nil]
      | cons p ps => simpa only [pick, work_cons, Complexity.pairSnd_pair,
          List.getElem?_cons_succ] using ih ps
  let edit : ℕ → (Word → Word) → Word → Word := fun n =>
    Nat.rec (fun f w => if w = [] then [] else
      Complexity.pair (f (Complexity.pairFst w)) (Complexity.pairSnd w))
      (fun _ prev f w => if w = [] then [] else
        Complexity.pair (Complexity.pairFst w) (prev f (Complexity.pairSnd w))) n
  have hedit (n : ℕ) {f : Word → Word} (hh : f ∈ Complexity.CobhamFP)
      {k : ℕ} {g : (Fin k → Word) → Word} (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => edit n f (g v)) := by
    induction n generalizing g with
    | zero => exact hempty hg (hpair (happly hh (happly hf hg)) (happly hs hg)) .empty
    | succ n ih => exact hempty hg (hpair (happly hf hg) (ih (happly hs hg))) .empty
  have pair_ne_nil (x y : Word) : Complexity.pair x y ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [Complexity.pair_length, List.length_nil] at this
    omega
  have edit_work (n : ℕ) (f : Word → Word) (g : (Word × Word) → Word × Word)
      (he : ∀ p, f (Complexity.pair p.1 p.2) = Complexity.pair (g p).1 (g p).2)
      (ps : List (Word × Word)) :
      edit n f (work ps) = work (ps.set n (g (ps[n]?.getD ([],[])))) := by
    induction n generalizing ps with
    | zero => cases ps <;> simp [edit, work_nil, work_cons, pair_ne_nil, he]
    | succ n ih =>
      cases ps with
      | nil => simp [edit, work_nil]
      | cons p ps => simp [edit, work_cons, pair_ne_nil, ih]
  let assemble (q p a r w o stopped : Word) : Word := Complexity.pair q
    (Complexity.pair p (Complexity.pair a (Complexity.pair r
      (Complexity.pair w (Complexity.pair o stopped)))))
  let pack : StreamCfg → Word := fun c => assemble
    (List.replicate c.state false) (List.replicate c.programCursor false)
    (List.replicate c.adviceCursor false) (List.replicate c.coinCursor false)
    (work c.work) c.output [c.stopped]
  have hassemble {k : ℕ} {q p a r w o stopped : (Fin k → Word) → Word}
      (hq : Complexity.Cobham q) (hp : Complexity.Cobham p) (ha : Complexity.Cobham a)
      (hr : Complexity.Cobham r) (hw : Complexity.Cobham w) (ho : Complexity.Cobham o)
      (hst : Complexity.Cobham stopped) :
      Complexity.Cobham (fun v => assemble (q v) (p v) (a v) (r v) (w v) (o v) (stopped v)) :=
    hpair hq (hpair hp (hpair ha (hpair hr (hpair hw (hpair ho hst)))))
  let choose (e z o : ℕ) (r x : Word) : Word :=
    match x[r.length]? with
    | none => List.replicate e false
    | some false => List.replicate z false
    | some true => List.replicate o false
  have hchoose {k : ℕ} (e z o : ℕ) {r x : (Fin k → Word) → Word}
      (hr : Complexity.Cobham r) (hx : Complexity.Cobham x) :
      Complexity.Cobham (fun v => choose e z o (r v) (x v)) := by
    refine (hempty (Complexity.Cobham.dropFn hr hx)
      (hhead (Complexity.Cobham.dropFn hr hx)
        (Complexity.Cobham.const (List.replicate o false))
        (Complexity.Cobham.const (List.replicate z false)))
      (Complexity.Cobham.const (List.replicate e false))).of_eq ?_
    intro v
    simp only [choose, ← List.head?_drop]
    cases hd : (x v).drop (r v).length with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  let bitBranch (z o : ℕ) (w : Word) :=
    if w.headD false then List.replicate o false else List.replicate z false
  have hbranch {k : ℕ} (z o : ℕ) {w : (Fin k → Word) → Word}
      (hw : Complexity.Cobham w) : Complexity.Cobham (fun v => bitBranch z o (w v)) :=
    hhead hw (Complexity.Cobham.const _) (Complexity.Cobham.const _)
  let write (b : Bool) : Word → Word := fun w =>
    Complexity.pair (Complexity.pairFst w) (b :: (Complexity.pairSnd w).tail)
  let left : Word → Word := fun w => Complexity.pair (Complexity.pairFst w).tail
    ((Complexity.pairFst w).headD false :: Complexity.pairSnd w)
  let right : Word → Word := fun w => Complexity.pair
    ((Complexity.pairSnd w).headD false :: Complexity.pairFst w) (Complexity.pairSnd w).tail
  have hwrite (b : Bool) : write b ∈ Complexity.CobhamFP :=
    hpair hf (hcons b (Complexity.Cobham.tailFn hs))
  have hleft : left ∈ Complexity.CobhamFP :=
    hpair (Complexity.Cobham.tailFn hf) (hprepend hf hs)
  have hright : right ∈ Complexity.CobhamFP :=
    hpair (hprepend hs hf) (Complexity.Cobham.tailFn hs)
  have write_work (t : ℕ) (b : Bool) (ps : List (Word × Word)) :
      edit t (write b) (work ps) = work (ps.set t
        ((ps[t]?.getD ([],[])).1, b :: (ps[t]?.getD ([],[])).2.tail)) := by
    exact edit_work t (write b) (fun p => (p.1, b :: p.2.tail))
      (fun p => by simp [write]) ps
  have left_work (t : ℕ) (ps : List (Word × Word)) :
      edit t left (work ps) = work (ps.set t
        ((ps[t]?.getD ([],[])).1.tail,
          (ps[t]?.getD ([],[])).1.headD false :: (ps[t]?.getD ([],[])).2)) := by
    exact edit_work t left (fun p => (p.1.tail, p.1.headD false :: p.2))
      (fun p => by simp [left]) ps
  have right_work (t : ℕ) (ps : List (Word × Word)) :
      edit t right (work ps) = work (ps.set t
        ((ps[t]?.getD ([],[])).2.headD false :: (ps[t]?.getD ([],[])).1,
          (ps[t]?.getD ([],[])).2.tail)) := by
    exact edit_work t right (fun p => (p.2.headD false :: p.1, p.2.tail))
      (fun p => by simp [right]) ps
  have pick_right (t : ℕ) (ps : List (Word × Word)) :
      Complexity.pairSnd (pick t (work ps)) = (ps[t]?.getD ([],[])).2 :=
    congrArg Prod.snd (pick_work t ps)
  let applyInstruction : StreamInstruction → (Fin 10 → Word) → Word := fun inst v =>
    match inst with
    | .halt => assemble (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) [true]
    | .jump j => assemble (List.replicate j false) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    | .program e z o => assemble (bitBranch z o ((v 7).drop (v 1).length))
        (false :: v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    | .advice e z o => assemble (choose e z o (v 2) (v 8))
        (v 1) (false :: v 2) (v 3) (v 4) (v 5) (v 6)
    | .coin z o => assemble (bitBranch z o ((v 9).drop (v 3).length))
        (v 1) (v 2) (false :: v 3) (v 4) (v 5) (v 6)
    | .readWork t z o => assemble (bitBranch z o (Complexity.pairSnd (pick t (v 4))))
        (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    | .writeWork t b j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (edit t (write b) (v 4)) (v 5) (v 6)
    | .left t j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (edit t left (v 4)) (v 5) (v 6)
    | .right t j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (edit t right (v 4)) (v 5) (v 6)
    | .emit b j => assemble (List.replicate j false)
        (v 1) (v 2) (v 3) (v 4) (v 5 ++ [b]) (v 6)
  have hinst (inst : StreamInstruction) : Complexity.Cobham (applyInstruction inst) := by
    cases inst with
    | halt =>
      exact hassemble (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.const _)
    | jump j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | program e z o =>
      exact hassemble (hbranch z o (Complexity.Cobham.dropFn (.proj 1) (.proj 7)))
        (hcons false (.proj 1)) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | advice e z o =>
      exact hassemble (hchoose e z o (.proj 2) (.proj 8))
        (.proj 1) (hcons false (.proj 2)) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | coin z o =>
      exact hassemble (hbranch z o (Complexity.Cobham.dropFn (.proj 3) (.proj 9)))
        (.proj 1) (.proj 2) (hcons false (.proj 3)) (.proj 4) (.proj 5) (.proj 6)
    | readWork t z o =>
      exact hassemble (hbranch z o (happly hs (hpick t (.proj 4))))
        (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5) (.proj 6)
    | writeWork t b j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3)
        (hedit t (hwrite b) (.proj 4)) (.proj 5) (.proj 6)
    | left t j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3)
        (hedit t hleft (.proj 4)) (.proj 5) (.proj 6)
    | right t j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3)
        (hedit t hright (.proj 4)) (.proj 5) (.proj 6)
    | emit b j =>
      exact hassemble (.const _) (.proj 1) (.proj 2) (.proj 3) (.proj 4)
        (Complexity.Cobham.appendFn (.proj 5) (.const _)) (.proj 6)
  let route : List StreamInstruction → Word → (Fin 10 → Word) → Word := fun tab =>
    tab.foldr (fun inst next q v => if q = [] then applyInstruction inst v
      else next q.tail v) (fun _ v => applyInstruction .halt v)
  have hroute (tab : List StreamInstruction) {q : (Fin 10 → Word) → Word}
      (hq : Complexity.Cobham q) : Complexity.Cobham (fun v => route tab (q v) v) := by
    induction tab generalizing q with
    | nil => exact hinst .halt
    | cons inst tab ih => exact hempty hq (ih (Complexity.Cobham.tailFn hq)) (hinst inst)
  have route_eq (tab : List StreamInstruction) (n : ℕ) (v : Fin 10 → Word) :
      route tab (List.replicate n false) v = applyInstruction (tab[n]?.getD .halt) v := by
    induction tab generalizing n with
    | nil => simp [route]
    | cons inst tab ih => cases n <;> simp [route, List.replicate_succ, ih]
  let peel : ℕ → Word → Word := fun n =>
    Nat.rec id (fun _ prev w => prev (Complexity.pairSnd w)) n
  have peel_zero (w : Word) : peel 0 w = w := rfl
  have peel_succ (n : ℕ) (w : Word) : peel (n+1) w = peel n (Complexity.pairSnd w) := rfl
  have hpeel (n : ℕ) {k : ℕ} {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => peel n (g v)) := by
    induction n generalizing g with
    | zero => exact hg
    | succ n ih => exact ih (happly hs hg)
  let fields : Fin 10 → Word → Word := ![
    (fun w => Complexity.pairFst (peel 0 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 1 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 2 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 3 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 4 (Complexity.pairSnd w))),
    (fun w => Complexity.pairFst (peel 5 (Complexity.pairSnd w))),
    (fun w => peel 6 (Complexity.pairSnd w)),
    (fun w => Complexity.pairFst (Complexity.pairFst w)),
    (fun w => Complexity.pairFst (Complexity.pairSnd (Complexity.pairFst w))),
    (fun w => Complexity.pairSnd (Complexity.pairSnd (Complexity.pairFst w)))]
  have hfields (i : Fin 10) : (fields i) ∈ Complexity.CobhamFP := by
    fin_cases i
    · exact (happly hf (hpeel 0 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 1 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 2 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 3 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 4 hs)).of_eq (fun _ => rfl)
    · exact (happly hf (hpeel 5 hs)).of_eq (fun _ => rfl)
    · exact (hpeel 6 hs).of_eq (fun _ => rfl)
    · exact (happly hf hf).of_eq (fun _ => rfl)
    · exact (happly hf (happly hs hf)).of_eq (fun _ => rfl)
    · exact (happly hs (happly hs hf)).of_eq (fun _ => rfl)
  let update : Word → Word := fun w =>
    if (fields 6 w).headD false then Complexity.pairSnd w
    else route V.table (fields 0 w) (fun i => fields i w)
  have hupdate : update ∈ Complexity.CobhamFP := by
    have hu := Complexity.Cobham.comp (hroute V.table (.proj 0)) hfields
    exact hhead (hfields 6) hs hu
  let F : Word → Word := fun w => Complexity.pair (Complexity.pairFst w) (update w)
  have hF : F ∈ Complexity.FP := Complexity.CobhamFP_subset_FP (hpair hf hupdate)
  have update_eq (program advice coins : Word) (c : StreamCfg) :
      update (Complexity.pair (Complexity.pair program (Complexity.pair advice coins)) (pack c)) =
        pack (stepFrozen V ⟨fun i => some (program[i]?.getD false), advice,
          fun i => coins[i]?.getD false⟩ c) := by
    let w := Complexity.pair (Complexity.pair program (Complexity.pair advice coins)) (pack c)
    let v : Fin 10 → Word := ![List.replicate c.state false,
      List.replicate c.programCursor false, List.replicate c.adviceCursor false,
      List.replicate c.coinCursor false, work c.work, c.output, [c.stopped],
      program, advice, coins]
    have hv : (fun i => fields i w) = v := by
      funext i
      fin_cases i <;> simp [fields, w, pack, assemble, peel_succ, peel_zero, v]
    have h0 : fields 0 w = List.replicate c.state false := congrFun hv 0
    have h6 : fields 6 w = [c.stopped] := congrFun hv 6
    change update w = _
    simp only [update, h6, List.headD_cons]
    by_cases hstop : c.stopped = true
    · simp only [hstop, ite_true, w, Complexity.pairSnd_pair, stepFrozen]
    · rw [ite_eq_right hstop, hv, h0, route_eq]
      unfold stepFrozen
      rw [ite_eq_right hstop]
      cases inst : V.table[c.state]?.getD .halt <;>
        simp only [applyInstruction, v, Matrix.cons_val, List.length_replicate, pack, assemble]
      all_goals solve
        | (simp only [choose, bitBranch, streamBranch, List.length_replicate,
            List.headD_eq_head?_getD, List.head?_drop];
            split <;> simp_all [List.replicate_succ])
        | (rw [write_work]; simp [List.drop_one])
        | (rw [left_work]; simp [List.drop_one])
        | (rw [right_work]; simp [List.drop_one])
  let observe : Word → Word := fun w => Complexity.pairFst (peel 5 w)
  have hobserve : observe ∈ Complexity.FP :=
    Complexity.CobhamFP_subset_FP
      ((happly hf (hpeel 5 (.proj 0))).of_eq (fun _ => rfl))
  have observe_eq (c : StreamCfg) : observe (pack c) = c.output := by
    simp only [observe, pack, assemble, peel_succ, peel_zero,
      Complexity.pairFst_pair, Complexity.pairSnd_pair]
  let weight : StreamInstruction → ℕ := fun inst => match inst with
    | .halt => 0
    | .jump j | .writeWork _ _ j | .left _ j | .right _ j | .emit _ j => j
    | .program e z o | .advice e z o => e+z+o
    | .coin z o | .readWork _ z o => z+o
  let B := (V.table.map weight).sum
  let K := 2*B + 12
  have work_set (ps : List (Word × Word)) (t : ℕ) (p : Word × Word)
      (hp : 4*p.1.length + 2*p.2.length ≤
        4*(ps[t]?.getD ([],[])).1.length + 2*(ps[t]?.getD ([],[])).2.length + 4) :
      (work (ps.set t p)).length ≤ (work ps).length + 4 := by
    induction ps generalizing t with
    | nil => simp [work_nil]
    | cons q ps ih =>
      cases t with
      | zero =>
        simp only [List.set_cons_zero, work_cons, Complexity.pair_length,
          List.getElem?_cons_zero, Option.getD_some] at hp ⊢
        omega
      | succ t =>
        have ht := ih t (by simpa using hp)
        simp only [List.set_cons_succ, work_cons, Complexity.pair_length]
        omega
  have growth (s : StreamInputs) (c : StreamCfg) :
      (pack (stepFrozen V s c)).length ≤ (pack c).length + K := by
    have hw : weight (V.table[c.state]?.getD .halt) ≤ B := by
      cases h : V.table[c.state]? with
      | none => simp [weight]
      | some inst =>
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨inst, List.mem_of_getElem? h, rfl⟩)
    have hsize (c : StreamCfg) : (pack c).length =
        2*c.state + 2*c.programCursor + 2*c.adviceCursor + 2*c.coinCursor +
          2*(work c.work).length + 2*c.output.length + 13 := by
      simp [pack, assemble, Complexity.pair_length]
      omega
    have hwrite_size (t : ℕ) (b : Bool) := work_set c.work t
      ((c.work[t]?.getD ([],[])).1, b :: (c.work[t]?.getD ([],[])).2.drop 1)
      (by simp only [List.length_cons, List.length_drop]; omega)
    have hleft_size (t : ℕ) := work_set c.work t
      ((c.work[t]?.getD ([],[])).1.drop 1,
        (c.work[t]?.getD ([],[])).1.headD false :: (c.work[t]?.getD ([],[])).2)
      (by simp only [List.length_cons, List.length_drop]; omega)
    have hright_size (t : ℕ) := work_set c.work t
      ((c.work[t]?.getD ([],[])).2.headD false :: (c.work[t]?.getD ([],[])).1,
        (c.work[t]?.getD ([],[])).2.drop 1)
      (by simp only [List.length_cons, List.length_drop]; omega)
    unfold stepFrozen
    split
    · simp
    · cases hi : V.table[c.state]?.getD .halt <;>
        simp only [hi, weight] at hw
      all_goals simp only [hsize, List.length_append, List.length_singleton]
      all_goals change _ ≤ _ + (2*B + 12)
      all_goals first
        | omega
        | (unfold streamBranch; split <;> omega)
        | (split <;> omega)
        | (rename_i t b j; have := hwrite_size t b; omega)
        | (rename_i t j; have := hleft_size t; omega)
        | (rename_i t j; have := hright_size t; omega)
  refine ⟨pack, F, observe, K, hF, hobserve, ?_, observe_eq, growth⟩
  intro program advice coins c
  simp only [F, Complexity.pairFst_pair, update_eq]

/-- The pure finite evaluator uses the physical length of its first field as
its step budget. It observes the output even when the virtual machine has not
halted; missing bits of the finite virtual program are false. This obligation
has no frame parser or implementation by a source stream machine. -/
theorem close_helper_rejection_bounded_eval_FP (V : StreamMachine) :
    Complexity.Cobham.FPn (fun v : Fin 3 → Word =>
      (streamRun V
        ⟨fun i => some ((v 2)[i]?.getD false), v 1, fun _ => false⟩
        (v 0).length (initialCfg V true)).output) := by
  obtain ⟨pack, F, observe, K, hF, hobserve, step_eq, observe_eq, hK⟩ :=
    close_helper_rejection_cfg_step_FP V
  obtain ⟨ruler, hr, ruler_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (0 : Fin 3))
  obtain ⟨advice, ha, advice_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (1 : Fin 3))
  obtain ⟨program, hp, program_eq⟩ :=
    Complexity.Cobham.exists_mem_FP_encodeVec (Complexity.Cobham.fpn_proj (2 : Fin 3))
  let inputs : Word → StreamInputs := fun z =>
    ⟨fun i => some ((program z)[i]?.getD false), advice z, fun _ => false⟩
  let params : Word → Word := fun z =>
    Complexity.pair (program z) (Complexity.pair (advice z) [])
  let init : Word → Word := fun z =>
    Complexity.pair (params z) (pack (initialCfg V true))
  let width : Word → Word := fun z => Complexity.pair (params z)
    (List.replicate ((pack (initialCfg V true)).length) false ++
      List.replicate (K * (ruler z).length) false)
  have hparams : params ∈ Complexity.FP :=
    Complexity.Cobham.pairFn_mem_FP hp
      (Complexity.Cobham.pairFn_mem_FP ha (Complexity.constFn_mem_FP []))
  have hinit : init ∈ Complexity.FP :=
    Complexity.Cobham.pairFn_mem_FP hparams (Complexity.constFn_mem_FP _)
  have hwidth : width ∈ Complexity.FP := by
    apply Complexity.Cobham.pairFn_mem_FP hparams
    apply Complexity.Cobham.appendFn_mem_FP (Complexity.constFn_mem_FP _)
    simpa only [List.length_replicate] using
      Complexity.Cobham.mulLenFn_mem_FP
        (Complexity.Cobham.const_replicate_mem_FP K) hr
  have iterate_eq (z : Word) (j : ℕ) : F^[j] (init z) =
      Complexity.pair (params z)
        (pack (streamRun V (inputs z) j (initialCfg V true))) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simpa only [params, inputs, streamRun_succ, List.getElem?_nil,
        Option.getD_none] using
        step_eq (program z) (advice z) []
          (streamRun V (inputs z) j (initialCfg V true))
  have run_size (z : Word) (j : ℕ) :
      (pack (streamRun V (inputs z) j (initialCfg V true))).length ≤
        (pack (initialCfg V true)).length + K*j := by
    induction j with
    | zero => simp [streamRun]
    | succ j ih =>
      have hs := hK (inputs z) (streamRun V (inputs z) j (initialCfg V true))
      rw [streamRun_succ]
      calc
        _ ≤ (pack (streamRun V (inputs z) j (initialCfg V true))).length + K := hs
        _ ≤ (pack (initialCfg V true)).length + K*(j+1) := by
          simp only [Nat.mul_add, Nat.mul_one]
          omega
  have hbound : ∀ z, ∀ j ≤ (ruler z).length,
      (F^[j] (init z)).length ≤ (width z).length := by
    intro z j hj
    rw [iterate_eq]
    have hs := run_size z j
    have hm := Nat.mul_le_mul_left K hj
    simp only [width, Complexity.pair_length, List.length_append,
      List.length_replicate]
    omega
  have hrun := boundedIteration_FP F init ruler width hF hinit hr hwidth hbound
  apply cobham_of_exists_mem_FP_encodeVec
  refine ⟨fun z => observe (Complexity.pairSnd (F^[(ruler z).length] (init z))),
    ?_, ?_⟩
  · exact Complexity.mem_FP_comp
      (Complexity.mem_FP_comp hrun Complexity.Cobham.sndBlock_mem_FP) hobserve
  intro v
  dsimp only
  rw [iterate_eq, Complexity.pairSnd_pair, observe_eq]
  simp only [inputs, ruler_eq, advice_eq, program_eq]

/-- Implement an already certified deterministic polynomial-time word function
on the finite program stream. This is only the change of machine model: there
is no virtual evaluation, framing, or observer correctness obligation here.
The implementation ignores private coins and remains halted at larger budgets. -/
theorem close_helper_rejection_FP_implementation (f : Word → Word)
    (hf : f ∈ Complexity.FP) :
    ∃ M : StreamMachine, ∃ A d : ℕ, 0 < A ∧ 1 ≤ d ∧
      ∀ (w : Word) (T : ℕ), A*(w.length+1)^d ≤ T →
        ∀ R : Bits T, (streamInterface M).rEval T w [] R = some (f w) := by
  have hproj : Complexity.Cobham.FPn (fun v : Fin 2 → Word => v 0) :=
    Complexity.Cobham.cobham_imp_FPn (Complexity.Cobham.proj 0)
  obtain ⟨M, A, d, hA, hd, hrun⟩ :=
    close_helper_decoder_register_coroutine (fun w _ => w) (fun w _ => w)
      (fun _ => false) (fun _ => true) f hproj hproj
      (Complexity.constFn_mem_FP [false]) (Complexity.constFn_mem_FP [true])
      hf
  refine ⟨M, A*2^d, d, Nat.mul_pos hA (pow_pos (by decide) d), hd, ?_⟩
  intro w T hT R
  obtain ⟨steps, hsteps, hstop, hout⟩ :=
    hrun w [] (seedStream R) 0 w.length rfl (by
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact le_rfl)
  have hsteps' : steps ≤ A*(w.length+w.length+1)^d := by
    simpa only [Nat.zero_add, List.length_nil, Nat.add_zero] using hsteps
  have hstepsT : steps ≤ T := by
    calc
      steps ≤ A*(2*(w.length+1))^d :=
        hsteps'.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
          (by omega) d))
      _ = (A*2^d)*(w.length+1)^d := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ T := hT
  have hfreeze (k : ℕ) :
      streamRun M ⟨fun i => w[i]?, [], seedStream R⟩ (steps+k)
        (initialCfg M false) =
      streamRun M ⟨fun i => w[i]?, [], seedStream R⟩ steps
        (initialCfg M false) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, streamRun_succ, ih]
      simp [stepFrozen, hstop]
  have hfinal := hfreeze (T-steps)
  rw [Nat.add_sub_of_le hstepsT] at hfinal
  change (if (streamRun M ⟨fun i => w[i]?, [], seedStream R⟩ T
      (initialCfg M false)).stopped then
    some (streamRun M ⟨fun i => w[i]?, [], seedStream R⟩ T
      (initialCfg M false)).output else none) = some (f w)
  rw [hfinal, hstop, hout]
  rfl

/-- A single deterministic virtual trial observes exactly the requested number of
source steps. The unary step budget and advice are framed on the program stream;
the remaining program bits supply the virtual random program. -/
theorem close_helper_rejection_trial (V : StreamMachine) :
    ∃ trial : StreamMachine, ∃ C e : ℕ,
      boundedObserverGoal (streamInterface V) trial
        (fun t z r => encodeWord (List.replicate t false) ++ encodeWord z ++ r) C e := by
  let scan : Word → Word := fun w => match parseWord w with
    | none => []
    | some (x, rest) => true :: Complexity.pair x rest
  let field : Word → Word := fun w => Complexity.pairFst (scan w).tail
  let rest : Word → Word := fun w => Complexity.pairSnd (scan w).tail
  have hcomp {f g : Word → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : g ∈ Complexity.CobhamFP) :
      (fun w => g (f w)) ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp hg (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have hscan : scan ∈ Complexity.CobhamFP :=
    Complexity.FP_subset_CobhamFP close_helper_parseWord_FP
  have hfield : field ∈ Complexity.CobhamFP :=
    hcomp (Complexity.Cobham.tailFn hscan)
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP)
  have hrest : rest ∈ Complexity.CobhamFP :=
    hcomp (Complexity.Cobham.tailFn hscan)
      (Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP)
  let f : Word → Word := fun w =>
    (streamRun V
      ⟨fun i => some ((rest (rest w))[i]?.getD false), field (rest w),
        fun _ => false⟩ (field w).length (initialCfg V true)).output
  have hf : f ∈ Complexity.FP := by
    apply Complexity.CobhamFP_subset_FP
    exact (Complexity.Cobham.comp₃
      (Complexity.Cobham.FPn_imp_cobham
        (close_helper_rejection_bounded_eval_FP V))
      hfield (hcomp hrest hfield) (hcomp hrest hrest)).of_eq (fun _ => rfl)
  obtain ⟨trial, A, d, hA, hd, htrial⟩ :=
    close_helper_rejection_FP_implementation f hf
  refine ⟨trial, A*7^d, d, ?_⟩
  refine ⟨Nat.mul_pos hA (pow_pos (by decide) d), hd, ?_⟩
  intro t z r R
  let w := encodeWord (List.replicate t false) ++ encodeWord z ++ List.ofFn r
  have hencode (x : Word) : (encodeWord x).length ≤ 3*x.length+3 := by
    simp only [encodeWord, List.length_append]
    have := close_helper_padding_gamma x.length
    omega
  have hw : w.length+1 ≤ 7*(t+z.length+1) := by
    have ht := hencode (List.replicate t false)
    have hz := hencode z
    dsimp only [w]
    simp only [List.length_append, List.length_ofFn, List.length_replicate] at *
    omega
  have hbound : A*(w.length+1)^d ≤ (A*7^d)*(t+z.length+1)^d := by
    calc
      A*(w.length+1)^d ≤ A*(7*(t+z.length+1))^d :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left hw d)
      _ = (A*7^d)*(t+z.length+1)^d := by rw [mul_pow, Nat.mul_assoc]
  have hword (x xs : Word) : parseWord (encodeWord x ++ xs) = some (x, xs) := by
    simp [parseWord, encodeWord, List.append_assoc, gamma_roundtrip]
  have hfield_frame (x xs : Word) : field (encodeWord x ++ xs) = x := by
    simp [field, scan, hword]
  have hrest_frame (x xs : Word) : rest (encodeWord x ++ xs) = xs := by
    simp [rest, scan, hword]
  have hseed (i : ℕ) : (List.ofFn r)[i]?.getD false = seedStream r i := by
    by_cases hi : i < t
    · simp [hi, seedStream]
    · simp [hi, seedStream]
  have hfword : f w = (streamInterface V).qEval t z r := by
    dsimp only [f, w]
    rw [List.append_assoc, hfield_frame, hrest_frame, hfield_frame, hrest_frame]
    simp only [List.length_replicate]
    simp only [streamInterface]
    simp only [hseed]
  change (streamInterface trial).rEval _ w [] R = _
  rw [htrial w _ hbound R, hfword]

/-- A physical ruler for the complete blocks of a history, using a bounded
remainder counter. -/
theorem close_helper_rejection_block_ruler_Cobham :
    ∃ ruler : Word → Word → Word,
      Complexity.Cobham (fun v : Fin 2 → Word => ruler (v 0) (v 1)) ∧
      ∀ n h : Word, 0 < n.length →
        (ruler n h).length = h.length / n.length * n.length := by
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hcons {k : ℕ} (b : Bool) {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => b :: g v) :=
    happly (Complexity.Cobham.bit b) hg
  have hle {k : ℕ} {a b x y : (Fin k → Word) → Word}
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
  -- A bounded remainder counter gives the history's full-block length.
  let rstep : (Fin 3 → Word) → Word := fun v =>
    if (v 2).length ≤ (v 1).length+1 then [] else false :: v 1
  let rem : Word → Word → Word := fun x n =>
    Complexity.recNotation (fun _ : Fin 1 → Word => []) rstep rstep x (fun _ => n)
  have rem_nil (n : Word) : rem [] n = [] := rfl
  have rem_cons (b : Bool) (x n : Word) : rem (b :: x) n =
      if n.length ≤ (rem x n).length+1 then [] else false :: rem x n := by
    cases b <;> rfl
  have rem_bound (x n : Word) : (rem x n).length ≤ x.length := by
    induction x with
    | nil => simp [rem_nil]
    | cons b x ih =>
      rw [rem_cons]
      split <;> simp_all
  have rem_length (x n : Word) (hn : 0 < n.length) :
      (rem x n).length = x.length % n.length := by
    induction x with
    | nil => simp [rem_nil]
    | cons b x ih =>
      rw [rem_cons]
      have hr := Nat.mod_lt x.length hn
      have hm : (x.length+1) % n.length = (x.length % n.length+1) % n.length := by
        simp only [Nat.add_mod, Nat.mod_mod]
      simp only [ih, List.length_cons]
      rw [hm]
      by_cases hc : n.length ≤ x.length % n.length+1
      · have he : x.length % n.length+1 = n.length := by omega
        simp [he]
      · simp [hc, ih, Nat.mod_eq_of_lt (by omega : x.length % n.length+1 < n.length)]
  have hrstep : Complexity.Cobham rstep := by
    exact (hle (hcons false (.proj 1)) (.proj 2) .empty (hcons false (.proj 1))).of_eq
      (fun _ => rfl)
  have hrem : Complexity.Cobham (fun v : Fin 2 → Word => rem (v 0) (v 1)) := by
    refine (Complexity.Cobham.boundedRec .empty hrstep hrstep (.proj 0) ?_).of_eq ?_
    · intro x v
      have hv : v = (fun _ : Fin 1 => v 0) := by
        funext i
        rw [Subsingleton.elim i 0]
      rw [hv]
      exact rem_bound x (v 0)
    · intro v
      have hv : Fin.tail v = (fun _ : Fin 1 => v 1) := by
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      simp only [hv]
      rfl
  let ruler : Word → Word → Word := fun n h =>
    (List.replicate h.length false).drop (rem h n).length
  have hruler : Complexity.Cobham (fun v : Fin 2 → Word => ruler (v 0) (v 1)) := by
    exact (Complexity.Cobham.dropFn
      ((Complexity.Cobham.comp₂ hrem (.proj 1) (.proj 0)).of_eq (fun _ => rfl))
      (Complexity.Cobham.zeroBlockFn (.proj 1))).of_eq (fun _ => rfl)
  have ruler_length (n h : Word) (hn : 0 < n.length) :
      (ruler n h).length = h.length / n.length * n.length := by
    simp only [ruler, List.length_drop, List.length_replicate, rem_length h n hn]
    have he := Nat.div_add_mod h.length n.length
    rw [Nat.mul_comm] at he
    omega
  exact ⟨ruler, hruler, ruler_length⟩

/-- Compute a variable-exponent clock with saturation at a physical cap. -/
theorem close_helper_rejection_capped_clock_Cobham :
    ∃ clock : Word → Word → Word → Word,
      Complexity.Cobham (fun v : Fin 3 → Word => clock (v 0) (v 1) (v 2)) ∧
      ∀ c m cap : Word, clock c m cap =
        List.replicate (min (standardClock c.length m.length) (cap.length+1)) false := by
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hcons {k : ℕ} (b : Bool) {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => b :: g v) :=
    happly (Complexity.Cobham.bit b) hg
  have hle {k : ℕ} {a b x y : (Fin k → Word) → Word}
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
  -- Saturating multiplication keeps every intermediate power within the cap.
  have min_mul_cap (a b L : ℕ) : min (min a L * b) L = min (a*b) L := by
    by_cases hb : b = 0
    · simp [hb]
    have hb1 : 1 ≤ b := by omega
    by_cases ha : a ≤ L
    · rw [min_eq_left ha]
    · have hL : L ≤ L*b := by nlinarith
      have haL : L ≤ a*b := by nlinarith
      rw [min_eq_right (by omega : L ≤ a), min_eq_right hL, min_eq_right haL]
  let pstep : (Fin 4 → Word) → Word := fun v =>
    (List.replicate ((v 1).length*(v 2).length) false).take (v 3).length
  let power : Word → Word → Word → Word := fun x base cap =>
    Complexity.recNotation (fun v : Fin 2 → Word => [false].take (v 1).length)
      pstep pstep x ![base, cap]
  have power_nil (base cap : Word) : power [] base cap = [false].take cap.length := rfl
  have power_cons (b : Bool) (x base cap : Word) : power (b :: x) base cap =
      (List.replicate ((power x base cap).length*base.length) false).take cap.length := by
    cases b <;> rfl
  have power_eq (x base cap : Word) : power x base cap =
      List.replicate (min (base.length^x.length) cap.length) false := by
    induction x with
    | nil =>
      rw [power_nil]
      change (List.replicate 1 false).take cap.length = _
      rw [List.take_replicate, min_comm]
      rfl
    | cons b x ih =>
      rw [power_cons, ih]
      simp only [List.length_replicate, List.take_replicate, List.length_cons,
        pow_succ]
      congr 1
      exact (min_comm _ _).trans (min_mul_cap _ _ _)
  have hpstep : Complexity.Cobham pstep := by
    exact (Complexity.Cobham.takeFn (.proj 3)
      (Complexity.Cobham.zeroBlockFn
        ((Complexity.Cobham.comp₂ Complexity.Cobham.smash (.proj 1) (.proj 2)).of_eq
          (fun _ => rfl)))).of_eq (fun _ => by simp [pstep])
  have hpower : Complexity.Cobham
      (fun v : Fin 3 → Word => power (v 0) (v 1) (v 2)) := by
    refine (Complexity.Cobham.boundedRec
      (Complexity.Cobham.takeFn (.proj 1) (.const [false])) hpstep hpstep (.proj 2)
      ?_).of_eq ?_
    · intro x v
      have hv : v = ![v 0, v 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hv]
      change (power x (v 0) (v 1)).length ≤ (v 1).length
      simp only [power_eq, List.length_replicate]
      exact min_le_right _ _
    · intro v
      have hv : Fin.tail v = ![v 1, v 2] := by
        funext i
        fin_cases i <;> rfl
      simp only [hv]
      rfl
  let base : Word → Word := fun x =>
    if x.length ≤ 2 then [false, false] else List.replicate x.length false
  have hbase : base ∈ Complexity.CobhamFP :=
    hle (.const [false, false]) (.proj 0) (.const [false, false])
      (Complexity.Cobham.zeroBlockFn (.proj 0))
  have base_length (x : Word) : (base x).length = max 2 x.length := by
    simp only [base]
    split
    · rename_i hx
      simp [max_eq_left hx]
    · rename_i hx
      simp [max_eq_right (by omega : 2 ≤ x.length)]
  let clock : Word → Word → Word → Word := fun c m cap =>
    power (false :: c) (base m) (false :: cap)
  have hclock : Complexity.Cobham
      (fun v : Fin 3 → Word => clock (v 0) (v 1) (v 2)) :=
    (Complexity.Cobham.comp₃ hpower (hcons false (.proj 0))
      (happly hbase (.proj 1)) (hcons false (.proj 2))).of_eq (fun _ => rfl)
  have clock_eq (c m cap : Word) : clock c m cap =
      List.replicate (min (standardClock c.length m.length) (cap.length+1)) false := by
    have he : (max 2 m.length)^(c.length+1) = standardClock c.length m.length := by
      unfold standardClock
      by_cases hm : m.length ≤ 2
      · rw [max_eq_left hm, max_eq_left (Nat.pow_le_pow_left hm _)]
      · rw [max_eq_right (by omega : 2 ≤ m.length),
          max_eq_right (Nat.pow_le_pow_left (by omega : 2 ≤ m.length) _)]
    simp only [clock, power_eq, base_length, List.length_cons, he]
  exact ⟨clock, hclock, clock_eq⟩

/-- Apply a Cobham continuation to four capped unary gamma headers and the
original history and cap. -/
theorem close_helper_rejection_headers_Cobham
    (f : (Fin 6 → Word) → Word) (hf : Complexity.Cobham f) :
    ∃ prepare : Word → Word → Word → Word,
      Complexity.Cobham (fun v : Fin 3 → Word => prepare (v 0) (v 1) (v 2)) ∧
      ∀ (n c R cutoff : ℕ) (h cap : Word),
        prepare (gamma n ++ gamma c ++ gamma R ++ gamma cutoff) h cap =
          if max n (max c (max R cutoff)) ≤ cap.length then
            f ![List.replicate n false, List.replicate c false,
              List.replicate R false, List.replicate cutoff false, h, cap]
          else [] := by
  let finish : (Fin 11 → Word) → Word := fun v => f ![v 6, v 4, v 2, v 0, v 9, v 10]
  have hfinish : Complexity.Cobham finish := by
    apply Complexity.Cobham.comp hf
    intro i
    fin_cases i
    · exact (Complexity.Cobham.proj 6).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 4).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 2).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 0).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 9).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 10).of_eq (fun _ => rfl)
  let stageCutoff : (Fin 9 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (k, rest) => if k ≤ (v 8).length then
        finish (Fin.cons (List.replicate k false) (Fin.cons rest v)) else []
  have hcutoff : Complexity.Cobham stageCutoff :=
    close_helper_decoder_bind_gamma_Cobham (fun v => v 1) (fun v => v 8)
      finish (.proj 1) (.proj 8) hfinish
  let stageR : (Fin 7 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (k, rest) => if k ≤ (v 6).length then
        stageCutoff (Fin.cons (List.replicate k false) (Fin.cons rest v)) else []
  have hR : Complexity.Cobham stageR :=
    close_helper_decoder_bind_gamma_Cobham (fun v => v 1) (fun v => v 6)
      stageCutoff (.proj 1) (.proj 6) hcutoff
  let stageC : (Fin 5 → Word) → Word := fun v =>
    match parseGamma (v 1) with
    | none => []
    | some (k, rest) => if k ≤ (v 4).length then
        stageR (Fin.cons (List.replicate k false) (Fin.cons rest v)) else []
  have hC : Complexity.Cobham stageC :=
    close_helper_decoder_bind_gamma_Cobham (fun v => v 1) (fun v => v 4)
      stageR (.proj 1) (.proj 4) hR
  let stageN : (Fin 3 → Word) → Word := fun v =>
    match parseGamma (v 0) with
    | none => []
    | some (k, rest) => if k ≤ (v 2).length then
        stageC (Fin.cons (List.replicate k false) (Fin.cons rest v)) else []
  have hN : Complexity.Cobham stageN :=
    close_helper_decoder_bind_gamma_Cobham (fun v => v 0) (fun v => v 2)
      stageC (.proj 0) (.proj 2) hC
  have hv (v : Fin 3 → Word) : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨fun input h cap => stageN ![input, h, cap],
    hN.of_eq (fun v => congrArg stageN (hv v)), ?_⟩
  intro n c R cutoff h cap
  have hlast : parseGamma (gamma cutoff) = some (cutoff, []) := by
    simpa using gamma_roundtrip cutoff []
  simp [stageN, stageC, stageR, stageCutoff, finish,
    List.append_assoc, gamma_roundtrip, hlast, ← ite_and, max_le_iff]

/-- A capped, deterministic preparation operation. Its output is empty until
all four numeric headers and the clock fit in the supplied physical ruler.
This is a single polynomial-time operation, with no register iteration or coins. -/
theorem close_helper_rejection_capped_prepare_Cobham :
    ∃ prepare : Word → Word → Word → Word,
      Complexity.Cobham (fun v : Fin 3 → Word => prepare (v 0) (v 1) (v 2)) ∧
      ∀ n c R cutoff : ℕ, 0 < n → ∀ h cap : Word,
        let t := standardClock c (h.length / n * n)
        prepare (gamma n ++ gamma c ++ gamma R ++ gamma cutoff) h cap =
          if max n (max c (max R (max cutoff t))) ≤ cap.length then
            true :: Complexity.Cobham.encodeVec
              (![List.replicate t false, h.take (h.length / n * n),
                h.drop (h.length / n * n), List.replicate R false,
                List.replicate cutoff false] : Fin 5 → Word)
          else [] := by
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hcons {k : ℕ} (b : Bool) {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => b :: g v) :=
    happly (Complexity.Cobham.bit b) hg
  have hle {k : ℕ} {a b x y : (Fin k → Word) → Word}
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
  obtain ⟨ruler, hruler, ruler_length⟩ := close_helper_rejection_block_ruler_Cobham
  obtain ⟨clock, hclock, clock_eq⟩ := close_helper_rejection_capped_clock_Cobham
  -- Four capped parses feed a fixed-arity deterministic continuation.
  let full : (Fin 6 → Word) → Word := fun v => ruler (v 0) (v 4)
  let time : (Fin 6 → Word) → Word := fun v => clock (v 1) (full v) (v 5)
  have hfull : Complexity.Cobham full :=
    (Complexity.Cobham.comp₂ hruler (.proj 0) (.proj 4)).of_eq (fun _ => rfl)
  have htime : Complexity.Cobham time :=
    (Complexity.Cobham.comp₃ hclock (.proj 1) hfull (.proj 5)).of_eq (fun _ => rfl)
  let finish : (Fin 6 → Word) → Word := fun v =>
    if 0 < (v 0).length then
      if (time v).length ≤ (v 5).length then
        true :: Complexity.Cobham.encodeVec
          (![time v, (v 4).take (full v).length, (v 4).drop (full v).length,
            v 2, v 3] : Fin 5 → Word)
      else []
    else []
  have hframe : Complexity.Cobham (fun v : Fin 6 → Word => Complexity.Cobham.encodeVec
      (![time v, (v 4).take (full v).length, (v 4).drop (full v).length,
        v 2, v 3] : Fin 5 → Word)) := by
    apply Complexity.Cobham.comp Complexity.Cobham.encodeVec_mem
    intro i
    fin_cases i
    · exact htime.of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.takeFn hfull (.proj 4)).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.dropFn hfull (.proj 4)).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 2).of_eq (fun _ => rfl)
    · exact (Complexity.Cobham.proj 3).of_eq (fun _ => rfl)
  have hfinish : Complexity.Cobham finish := by
    exact (hle (.proj 0) (.const [false])
      (hle (.proj 5) htime (hcons true hframe) .empty) .empty).of_eq (fun v => by
        simp only [finish, List.length_cons, List.length_nil]
        simp only [show (1 ≤ (v 0).length) ↔ 0 < (v 0).length by omega])
  obtain ⟨prepare, hprepare, prepare_eq⟩ :=
    close_helper_rejection_headers_Cobham finish hfinish
  refine ⟨prepare, hprepare, ?_⟩
  intro n c R cutoff hn h cap
  dsimp only
  let t := standardClock c (h.length / n * n)
  have hr : (ruler (List.replicate n false) h).length = h.length / n * n := by
    simpa only [List.length_replicate] using
      ruler_length (List.replicate n false) h (by simpa using hn)
  have ht : clock (List.replicate c false) (ruler (List.replicate n false) h) cap =
      List.replicate (min t (cap.length+1)) false := by
    simpa only [List.length_replicate, hr] using
      clock_eq (List.replicate c false) (ruler (List.replicate n false) h) cap
  have hcheck : min t (cap.length+1) ≤ cap.length ↔ t ≤ cap.length := by omega
  change prepare (gamma n ++ gamma c ++ gamma R ++ gamma cutoff) h cap =
    if max n (max c (max R (max cutoff t))) ≤ cap.length then
      true :: Complexity.Cobham.encodeVec
        (![List.replicate t false, h.take (h.length / n * n),
          h.drop (h.length / n * n), List.replicate R false,
          List.replicate cutoff false] : Fin 5 → Word)
    else []
  rw [prepare_eq]
  by_cases hcap : max n (max c (max R cutoff)) ≤ cap.length
  · rw [ite_eq_left hcap]
    have hg : (max n (max c (max R (max cutoff t))) ≤ cap.length) ↔
        t ≤ cap.length := by
      simp only [max_le_iff] at hcap ⊢
      exact ⟨fun hh => hh.2.2.2.2,
        fun ht => ⟨hcap.1, hcap.2.1, hcap.2.2.1, hcap.2.2.2, ht⟩⟩
    simp only [finish, time, full]
    change (if 0 < (List.replicate n false).length then
      if (clock (List.replicate c false) (ruler (List.replicate n false) h) cap).length ≤
          cap.length then
        true :: Complexity.Cobham.encodeVec
          (![clock (List.replicate c false) (ruler (List.replicate n false) h) cap,
            h.take (ruler (List.replicate n false) h).length,
            h.drop (ruler (List.replicate n false) h).length,
            List.replicate R false, List.replicate cutoff false] : Fin 5 → Word)
      else [] else []) = _
    simp only [hn, ite_true, ht, hr, List.length_replicate, hcheck, hg]
    by_cases htc : t ≤ cap.length
    · simp [htc, min_eq_left (by omega : t ≤ cap.length+1)]
    · simp [htc]
  · have hg : ¬ max n (max c (max R (max cutoff t))) ≤ cap.length := by
      simp only [max_le_iff] at hcap ⊢
      intro hh
      exact hcap ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    simp only [hcap, hg, ite_false]

/-- Prepare the physical clock and history split, then collect a rectangular
array of consecutive private coins. This register certificate is independent
of any virtual machine, execution budget, or rejection test. The clock is
computed by finite register iteration, rather than by a single FP operation. -/
theorem close_helper_rejection_clock_coin_registers :
    ∃ (init : Word → Word → Word) (next : Word → Bool → Word)
      (ask done : Word → Bool) (out : Word → Word),
      Complexity.Cobham.FPn (fun v : Fin 2 → Word => init (v 0) (v 1)) ∧
      Complexity.Cobham.FPn
        (fun v : Fin 2 → Word => next (v 0) ((v 1).headD false)) ∧
      (fun w => [ask w]) ∈ Complexity.FP ∧
      (fun w => [done w]) ∈ Complexity.FP ∧ out ∈ Complexity.FP ∧
      ∃ B a : ℕ, 0 < B ∧ 1 ≤ a ∧
        ∀ n c R cutoff : ℕ, 0 < n → ∀ (h : Word) (coins : ℕ → Bool),
          let t := standardClock c (h.length / n * n)
          let input := gamma n ++ gamma c ++ gamma R ++ gamma cutoff
          let P := n+c+R+cutoff+h.length+1+(R+1)*(t+h.length+1)
          let tick : Word × ℕ → Word × ℕ := fun st =>
            if done st.1 then st else
              (next st.1 (if ask st.1 then coins st.2 else false),
                st.2 + if ask st.1 then 1 else 0)
          let run := fun j => tick^[j] (init input h, 0)
          ∃ ticks : ℕ, ticks ≤ B*P^a ∧
            (∀ j ≤ ticks, (run j).1.length ≤ B*P^a) ∧
            done (run ticks).1 = true ∧
            out (run ticks).1 = Complexity.Cobham.encodeVec
              (![List.replicate t false, h.take (h.length / n * n),
                h.drop (h.length / n * n), List.replicate R false,
                List.replicate cutoff false,
                List.ofFn (fun i : Fin (R*t) => coins i.val)] : Fin 6 → Word) := by
  obtain ⟨prepare, hprepare, prepare_eq⟩ :=
    close_helper_rejection_capped_prepare_Cobham
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hpair {k : ℕ} {f g : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => Complexity.pair (f v) (g v)) :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.pairing hf hg).of_eq (fun _ => rfl)
  have hhead {k : ℕ} {g x y : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) (hx : Complexity.Cobham x) (hy : Complexity.Cobham y) :
      Complexity.Cobham (fun v => if (g v).headD false then x v else y v) := by
    refine (Complexity.Cobham.iteFn hg hx hy).of_eq ?_
    intro v
    cases g v with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hle {k : ℕ} {a b x y : (Fin k → Word) → Word}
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
  have hf := Complexity.FP_subset_CobhamFP Complexity.Cobham.fstBlock_mem_FP
  have hs := Complexity.FP_subset_CobhamFP Complexity.Cobham.sndBlock_mem_FP
  let pack : Word → Word → Word → Word → Word := fun input h cap seed =>
    Complexity.pair input (Complexity.pair h (Complexity.pair cap seed))
  let inputOf : Word → Word := Complexity.pairFst
  let historyOf : Word → Word := fun w => Complexity.pairFst (Complexity.pairSnd w)
  let capOf : Word → Word := fun w =>
    Complexity.pairFst (Complexity.pairSnd (Complexity.pairSnd w))
  let seedOf : Word → Word := fun w =>
    Complexity.pairSnd (Complexity.pairSnd (Complexity.pairSnd w))
  have hinput : inputOf ∈ Complexity.CobhamFP := hf
  have hhistory : historyOf ∈ Complexity.CobhamFP :=
    (happly hf hs).of_eq (fun _ => rfl)
  have hcap : capOf ∈ Complexity.CobhamFP :=
    (happly hf (happly hs hs)).of_eq (fun _ => rfl)
  have hseed : seedOf ∈ Complexity.CobhamFP :=
    (happly hs (happly hs hs)).of_eq (fun _ => rfl)
  have pack_fields (x h cap seed : Word) :
      inputOf (pack x h cap seed) = x ∧ historyOf (pack x h cap seed) = h ∧
      capOf (pack x h cap seed) = cap ∧ seedOf (pack x h cap seed) = seed := by
    simp [inputOf, historyOf, capOf, seedOf, pack]
  let prepared : Word → Word := fun w => prepare (inputOf w) (historyOf w) (capOf w)
  have hprepared : prepared ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp₃ hprepare hinput hhistory hcap).of_eq (fun _ => rfl)
  let peel : ℕ → Word → Word := fun n =>
    Nat.rec id (fun _ prev w => prev (Complexity.pairFst w)) n
  have peel_zero (w : Word) : peel 0 w = w := rfl
  have peel_succ (n : ℕ) (w : Word) : peel (n+1) w = peel n (Complexity.pairFst w) := rfl
  have hpeel (n : ℕ) {k : ℕ} {g : (Fin k → Word) → Word}
      (hg : Complexity.Cobham g) : Complexity.Cobham (fun v => peel n (g v)) := by
    induction n generalizing g with
    | zero => exact hg
    | succ n ih => exact ih (happly hf hg)
  let field : ℕ → Word → Word := fun i w =>
    Complexity.pairSnd (peel i (prepared w).tail)
  have hfield (i : ℕ) : field i ∈ Complexity.CobhamFP :=
    (happly hs (hpeel i (Complexity.Cobham.tailFn hprepared))).of_eq (fun _ => rfl)
  let need : Word → Word := fun w => Complexity.smash (field 3 w) (field 0 w)
  have hneed : need ∈ Complexity.CobhamFP :=
    (Complexity.Cobham.comp₂ Complexity.Cobham.smash (hfield 3) (hfield 0)).of_eq
      (fun _ => rfl)
  let done : Word → Bool := fun w =>
    if (prepared w).headD false then decide ((need w).length ≤ (seedOf w).length)
    else false
  let ask : Word → Bool := fun w =>
    if (prepared w).headD false then !done w else false
  have hdone : (fun w => [done w]) ∈ Complexity.CobhamFP := by
    exact (hhead hprepared
      (hle hseed hneed (.const [true]) (.const [false])) (.const [false])).of_eq
      (fun v => by
        cases hp : (prepared (v 0)).headD false <;>
          by_cases hl : (need (v 0)).length ≤ (seedOf (v 0)).length <;>
          simp only [done, hp, hl, Bool.false_eq_true, ite_true, ite_false,
            decide_true, decide_false])
  have hask : (fun w => [ask w]) ∈ Complexity.CobhamFP := by
    exact (hhead hprepared (hhead hdone (.const [false]) (.const [true]))
      (.const [false])).of_eq (fun v => by
        cases hp : (prepared (v 0)).headD false <;>
          cases hd : done (v 0) <;>
          simp only [ask, hp, hd, List.headD_cons, Bool.false_eq_true,
            ite_true, ite_false, Bool.not_false, Bool.not_true])
  let init : Word → Word → Word := fun x h => pack x h [] []
  have hinit : Complexity.Cobham.FPn (fun v : Fin 2 → Word => init (v 0) (v 1)) :=
    Complexity.Cobham.cobham_imp_FPn
      (hpair (.proj 0) (hpair (.proj 1) (hpair (.const []) (.const []))))
  let next : Word → Bool → Word := fun w b =>
    if (prepared w).headD false then
      pack (inputOf w) (historyOf w) (capOf w) (seedOf w ++ [b])
    else pack (inputOf w) (historyOf w) (capOf w ++ [false]) (seedOf w)
  have hnext : Complexity.Cobham.FPn
      (fun v : Fin 2 → Word => next (v 0) ((v 1).headD false)) := by
    have hbit : Complexity.Cobham (fun v : Fin 2 → Word => [(v 1).headD false]) := by
      exact (hhead (.proj 1) (.const [true]) (.const [false])).of_eq (fun v => by
        cases (v 1).headD false <;> rfl)
    apply Complexity.Cobham.cobham_imp_FPn
    exact hhead (happly hprepared (.proj 0))
      (hpair (happly hinput (.proj 0)) (hpair (happly hhistory (.proj 0))
        (hpair (happly hcap (.proj 0))
          (Complexity.Cobham.appendFn (happly hseed (.proj 0)) hbit))))
      (hpair (happly hinput (.proj 0)) (hpair (happly hhistory (.proj 0))
        (hpair (Complexity.Cobham.appendFn (happly hcap (.proj 0)) (.const [false]))
          (happly hseed (.proj 0)))))
  let out : Word → Word := fun w => Complexity.Cobham.encodeVec
    (![field 0 w, field 1 w, field 2 w, field 3 w, field 4 w, seedOf w] : Fin 6 → Word)
  have hout : out ∈ Complexity.CobhamFP := by
    apply Complexity.Cobham.comp Complexity.Cobham.encodeVec_mem
    intro i
    fin_cases i
    all_goals first
      | exact (hfield 0).of_eq (fun _ => rfl)
      | exact (hfield 1).of_eq (fun _ => rfl)
      | exact (hfield 2).of_eq (fun _ => rfl)
      | exact (hfield 3).of_eq (fun _ => rfl)
      | exact (hfield 4).of_eq (fun _ => rfl)
      | exact hseed.of_eq (fun _ => rfl)
  refine ⟨init, next, ask, done, out, hinit, hnext,
    Complexity.CobhamFP_subset_FP hask, Complexity.CobhamFP_subset_FP hdone,
    Complexity.CobhamFP_subset_FP hout, 64, 1, by decide, by decide, ?_⟩
  intro n c R cutoff hn h coins
  dsimp only
  let t := standardClock c (h.length / n * n)
  let input := gamma n ++ gamma c ++ gamma R ++ gamma cutoff
  let P := n+c+R+cutoff+h.length+1+(R+1)*(t+h.length+1)
  let S := max n (max c (max R (max cutoff t)))
  let N := R*t
  let tick : Word × ℕ → Word × ℕ := fun st =>
    if done st.1 then st else
      (next st.1 (if ask st.1 then coins st.2 else false),
        st.2 + if ask st.1 then 1 else 0)
  let run : ℕ → Word × ℕ := fun j => tick^[j] (init input h, 0)
  have run_zero : run 0 = (pack input h [] [], 0) := rfl
  have run_succ (j : ℕ) : run (j+1) = tick (run j) :=
    Function.iterate_succ_apply' tick j _
  let fields : Fin 5 → Word := ![List.replicate t false,
    h.take (h.length / n * n), h.drop (h.length / n * n),
    List.replicate R false, List.replicate cutoff false]
  have prepared_pack (cap seed : Word) :
      prepared (pack input h cap seed) =
        if S ≤ cap.length then true :: Complexity.Cobham.encodeVec fields else [] := by
    simpa only [prepared, (pack_fields input h cap seed).1,
      (pack_fields input h cap seed).2.1, (pack_fields input h cap seed).2.2.1]
      using prepare_eq n c R cutoff hn h cap
  have prepared_before (j : ℕ) (hj : j < S) (seed : Word) :
      prepared (pack input h (List.replicate j false) seed) = [] := by
    rw [prepared_pack]
    simp [List.length_replicate, show ¬ S ≤ j by omega]
  have prepared_after (seed : Word) :
      prepared (pack input h (List.replicate S false) seed) =
        true :: Complexity.Cobham.encodeVec fields := by
    rw [prepared_pack]
    simp
  have fields_after (seed : Word) (i : Fin 5) :
      field i.val (pack input h (List.replicate S false) seed) = fields i := by
    fin_cases i <;> simp [field, prepared_after, peel_succ, peel_zero,
      fields, Complexity.Cobham.encodeVec, Fin.tail, Matrix.cons_val]
  have field0 (seed : Word) : field 0 (pack input h (List.replicate S false) seed) =
      List.replicate t false := fields_after seed 0
  have field1 (seed : Word) : field 1 (pack input h (List.replicate S false) seed) =
      h.take (h.length / n * n) := fields_after seed 1
  have field2 (seed : Word) : field 2 (pack input h (List.replicate S false) seed) =
      h.drop (h.length / n * n) := fields_after seed 2
  have field3 (seed : Word) : field 3 (pack input h (List.replicate S false) seed) =
      List.replicate R false := fields_after seed 3
  have field4 (seed : Word) : field 4 (pack input h (List.replicate S false) seed) =
      List.replicate cutoff false := fields_after seed 4
  have need_after (seed : Word) :
      (need (pack input h (List.replicate S false) seed)).length = N := by
    simp only [need, Complexity.smash_length, field3, field0, List.length_replicate]
    rfl
  have search (j : ℕ) (hj : j ≤ S) :
      run j = (pack input h (List.replicate j false) [], 0) := by
    induction j with
    | zero => exact run_zero
    | succ j ih =>
      rw [run_succ, ih (by omega)]
      have hp := prepared_before j (by omega) []
      have hd : done (pack input h (List.replicate j false) []) = false := by
        simp [done, hp]
      have ha : ask (pack input h (List.replicate j false) []) = false := by
        simp [ask, hp]
      simp only [tick, hd, Bool.false_eq_true, ite_false, ha,
        next, hp, List.headD_nil, (pack_fields input h (List.replicate j false) []).1,
        (pack_fields input h (List.replicate j false) []).2.1,
        (pack_fields input h (List.replicate j false) []).2.2.1,
        (pack_fields input h (List.replicate j false) []).2.2.2, Nat.add_zero]
      rw [List.replicate_add]
      rfl
  let seed : ℕ → Word := fun i => List.ofFn (fun j : Fin i => coins j.val)
  have seed_zero : seed 0 = [] := by simp [seed]
  have seed_succ (i : ℕ) : seed (i+1) = seed i ++ [coins i] := by
    simp only [seed, List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last]
  have seed_length (i : ℕ) : (seed i).length = i := List.length_ofFn
  have collect (i : ℕ) (hi : i ≤ N) :
      run (S+i) = (pack input h (List.replicate S false) (seed i), i) := by
    induction i with
    | zero => simpa [seed_zero] using search S le_rfl
    | succ i ih =>
      rw [Nat.add_succ, run_succ, ih (by omega)]
      have hd : done (pack input h (List.replicate S false) (seed i)) = false := by
        simp [done, prepared_after, need_after, (pack_fields input h
          (List.replicate S false) (seed i)).2.2.2, seed_length, show ¬ N ≤ i by omega]
      have ha : ask (pack input h (List.replicate S false) (seed i)) = true := by
        simp [ask, prepared_after, hd]
      simp only [tick, hd, Bool.false_eq_true, ite_false, ha, ite_true,
        next, prepared_after, List.headD_cons,
        (pack_fields input h (List.replicate S false) (seed i)).1,
        (pack_fields input h (List.replicate S false) (seed i)).2.1,
        (pack_fields input h (List.replicate S false) (seed i)).2.2.1,
        (pack_fields input h (List.replicate S false) (seed i)).2.2.2, seed_succ]
  have hP : n+c+R+cutoff+h.length+1 ≤ P := Nat.le_add_right _ _
  have hwork : t+h.length+1+R*t ≤ (R+1)*(t+h.length+1) := by
    nlinarith
  have hS : S ≤ P := by
    dsimp only [S]
    repeat rw [max_le_iff]
    omega
  have hN : N ≤ P := by dsimp only [N]; omega
  have hinput_length : input.length ≤ 2*(n+c+R+cutoff)+12 := by
    have hn := close_helper_padding_gamma n
    have hc := close_helper_padding_gamma c
    have hR := close_helper_padding_gamma R
    have hk := close_helper_padding_gamma cutoff
    simp only [input, List.length_append]
    omega
  have pack_length (cap seed : Word) :
      (pack input h cap seed).length =
        2*input.length+2*h.length+2*cap.length+seed.length+6 := by
    simp only [pack, Complexity.pair_length]
    omega
  refine ⟨S+N, ?_, ?_, ?_, ?_⟩
  · change S+N ≤ 64*P^1
    simp only [pow_one]
    omega
  · intro j hj
    change (run j).1.length ≤ 64*P^1
    rw [pow_one]
    by_cases hjS : j ≤ S
    · rw [search j hjS]
      simp only [pack_length, List.length_replicate, List.length_nil]
      omega
    · have hjN : j-S ≤ N := by omega
      have heq : j = S+(j-S) := by omega
      rw [heq, collect (j-S) hjN]
      simp only [pack_length, List.length_replicate, seed_length]
      omega
  · change done (run (S+N)).1 = true
    rw [collect N le_rfl]
    simp [done, prepared_after, need_after,
      (pack_fields input h (List.replicate S false) (seed N)).2.2.2, seed_length]
  · change out (run (S+N)).1 = _
    rw [collect N le_rfl]
    have hfields : (fun i : Fin 6 =>
        (![field 0 (pack input h (List.replicate S false) (seed N)),
          field 1 (pack input h (List.replicate S false) (seed N)),
          field 2 (pack input h (List.replicate S false) (seed N)),
          field 3 (pack input h (List.replicate S false) (seed N)),
          field 4 (pack input h (List.replicate S false) (seed N)),
          seedOf (pack input h (List.replicate S false) (seed N))] : Fin 6 → Word) i) =
        ![List.replicate t false, h.take (h.length / n * n),
          h.drop (h.length / n * n), List.replicate R false,
          List.replicate cutoff false, seed N] := by
      funext i
      fin_cases i <;> simp [field0, field1, field2, field3, field4,
        (pack_fields input h (List.replicate S false) (seed N)).2.2.2]
    exact congrArg Complexity.Cobham.encodeVec hfields

/-- Finite program evaluation at a physical step budget, retaining raw output
at the cutoff. Program reads are routed through the finite advice tape, so the
existing total-program evaluator preserves the end-of-input branch exactly. -/
theorem close_helper_rejection_finite_raw_eval_FP (V : StreamMachine) :
    Complexity.Cobham.FPn (fun v : Fin 2 → Word =>
      (streamRun V ⟨fun i => (v 0)[i]?, [], fun _ => false⟩
        (v 1).length (initialCfg V false)).output) := by
  let inst : StreamInstruction → StreamInstruction := fun i => match i with
    | .program e z o => .advice e z o
    | .advice e _ _ => .program e e e
    | i => i
  let M : StreamMachine := ⟨V.table.map inst, V.rStart, V.qStart, V.workTapes⟩
  let swap : StreamCfg → StreamCfg := fun c =>
    { c with programCursor := c.adviceCursor, adviceCursor := c.programCursor }
  have table (q : ℕ) : M.table[q]?.getD .halt = inst (V.table[q]?.getD .halt) := by
    simp only [M, List.getElem?_map]
    cases V.table[q]? <;> rfl
  have step (p : Word) (c : StreamCfg) :
      stepFrozen M ⟨fun _ => some false, p, fun _ => false⟩ (swap c) =
        swap (stepFrozen V ⟨fun i => p[i]?, [], fun _ => false⟩ c) := by
    by_cases hs : c.stopped = true
    · simp [stepFrozen, swap, hs]
    · simp only [stepFrozen, swap, hs]
      rw [table]
      cases V.table[c.state]?.getD .halt <;> rfl
  have run (p : Word) (t : ℕ) :
      streamRun M ⟨fun _ => some false, p, fun _ => false⟩ t (initialCfg M true) =
        swap (streamRun V ⟨fun i => p[i]?, [], fun _ => false⟩ t
          (initialCfg V false)) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [streamRun_succ, streamRun_succ, ih, step]
  have h := Complexity.Cobham.FPn_imp_cobham
    (close_helper_rejection_bounded_eval_FP M)
  apply Complexity.Cobham.cobham_imp_FPn
  refine (Complexity.Cobham.comp h
    (gs := ![(fun v : Fin 2 → Word => v 1), (fun v => v 0), (fun _ => [])])
    (by intro i; fin_cases i
        · exact .proj 1
        · exact .proj 0
        · exact .empty)).of_eq ?_
  intro v
  simpa only [Matrix.cons_val, List.getElem?_nil, Option.getD_none, swap] using
    congrArg StreamCfg.output (run (v 0) (v 1).length)

/-- Evaluate a finite rejection batch when all numeric inputs are physical
word lengths. The exponent and multiplier are fixed, so the virtual cutoff is
polynomial in the input size. This total deterministic function preserves
end-of-input and observes every trial at its exact cutoff, including runs
that have not halted. Missing bits of the finite coin array are false. -/
theorem close_helper_rejection_finite_batch_FP (trial : StreamMachine) (C e : ℕ) :
    Complexity.Cobham.FPn (fun v : Fin 6 → Word =>
      [if (v 0).length < (v 4).length then false else
        ((List.ofFn (fun j : Fin (v 3).length => hnAcceptedBit (v 2)
          (streamRun trial
            ⟨fun k => (encodeWord (v 0) ++ encodeWord (v 1) ++
              List.ofFn (fun i : Fin (v 0).length =>
                (v 5)[j.val*(v 0).length+i.val]?.getD false))[k]?,
              [], fun _ => false⟩
            (C*((v 0).length+(v 1).length+1)^e)
            (initialCfg trial false)).output)).filterMap id).headD false]) := by
  have hcons {k : ℕ} (b : Bool) {f : (Fin k → Word) → Word}
      (hf : Complexity.Cobham f) : Complexity.Cobham (fun v => b :: f v) :=
    (Complexity.Cobham.comp (.bit b) (fun _ : Fin 1 => hf)).of_eq (fun _ => rfl)
  have happly {k : ℕ} {f : Word → Word} {g : (Fin k → Word) → Word}
      (hf : f ∈ Complexity.CobhamFP) (hg : Complexity.Cobham g) :
      Complexity.Cobham (fun v => f (g v)) :=
    (Complexity.Cobham.comp hf (fun _ : Fin 1 => hg)).of_eq (fun _ => rfl)
  have hencode {k : ℕ} {f : (Fin k → Word) → Word} (hf : Complexity.Cobham f) :
      Complexity.Cobham (fun v => encodeWord (f v)) :=
    Complexity.Cobham.appendFn
      (happly (Complexity.FP_subset_CobhamFP close_helper_gammaLength_FP) hf) hf
  have hpower (d : ℕ) : Complexity.Cobham (fun v : Fin 1 → Word =>
      List.replicate ((v 0).length ^ d) false) := by
    induction d with
    | zero => exact (Complexity.Cobham.const [false]).of_eq (fun _ => by simp)
    | succ d ih =>
      exact (Complexity.Cobham.zeroBlockFn
        (Complexity.Cobham.comp₂ Complexity.Cobham.smash ih (.proj 0))).of_eq
          (fun _ => by simp [Nat.pow_succ])
  let clock : (Fin 7 → Word) → Word := fun v =>
    List.replicate (C*((v 1).length+(v 2).length+1)^e) false
  have hclock : Complexity.Cobham clock := by
    have hb := hcons false (Complexity.Cobham.appendFn
      (Complexity.Cobham.proj (1 : Fin 7)) (.proj 2))
    have hp := (Complexity.Cobham.comp (hpower e) (fun _ : Fin 1 => hb)).of_eq
      (fun _ => rfl)
    exact (Complexity.Cobham.zeroBlockFn (Complexity.Cobham.comp₂
      Complexity.Cobham.smash (Complexity.Cobham.const (List.replicate C false)) hp)).of_eq
        (fun _ => by simp [clock, Nat.add_comm])
  have pad_eq (r x : Word) (m : ℕ) : Complexity.padTo r (x.drop m) =
      List.ofFn (fun i : Fin r.length => x[m+i.val]?.getD false) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < r.length
    · simp only [Complexity.padTo, List.getElem?_take_of_lt hi,
        List.getElem?_ofFn, dite_eq_left hi]
      by_cases hx : i < (x.drop m).length
      · have hm : m+i < x.length := by simp only [List.length_drop] at hx; omega
        simp [List.getElem?_append_left hx, List.getElem?_drop,
          List.getElem?_eq_getElem hm]
      · have hm : x.length ≤ m+i := by simp only [List.length_drop] at hx; omega
        rw [List.getElem?_append_right (by omega),
          List.getElem?_replicate_of_lt (by omega), List.getElem?_eq_none hm]
        rfl
    · rw [List.getElem?_eq_none (by simpa using (show r.length ≤ i by omega)),
        List.getElem?_eq_none (by simpa using (show r.length ≤ i by omega))]
  let block : (Fin 7 → Word) → Word := fun v =>
    List.ofFn (fun i : Fin (v 1).length =>
      (v 6)[(v 0).length*(v 1).length+i.val]?.getD false)
  have hblock : Complexity.Cobham block := by
    refine (Complexity.Cobham.padFn (.proj 1)
      (Complexity.Cobham.dropFn
        (Complexity.Cobham.comp₂ Complexity.Cobham.smash (.proj 0) (.proj 1))
        (.proj 6))).of_eq ?_
    intro v
    simpa only [block, Complexity.smash_length, Matrix.cons_val] using pad_eq (v 1) (v 6)
      ((v 0).length*(v 1).length)
  let raw : (Fin 7 → Word) → Word := fun v =>
    (streamRun trial
      ⟨fun i => (encodeWord (v 1) ++ encodeWord (v 2) ++ block v)[i]?,
        [], fun _ => false⟩ (clock v).length (initialCfg trial false)).output
  have hraw : Complexity.Cobham raw :=
    (Complexity.Cobham.comp₂
      (Complexity.Cobham.FPn_imp_cobham (close_helper_rejection_finite_raw_eval_FP trial))
      (Complexity.Cobham.appendFn
        (Complexity.Cobham.appendFn (hencode (.proj 1)) (hencode (.proj 2))) hblock)
      hclock).of_eq (fun _ => rfl)
  let test : (Fin 7 → Word) → Option Bool := fun v => hnAcceptedBit (v 3) (raw v)
  have htest : Complexity.Cobham (fun v => (test v).toList) := by
    refine (Complexity.Cobham.iteFn
      (Complexity.Cobham.eqFlag_mem (Complexity.Cobham.takeFn (.proj 3) hraw) (.proj 3))
      (Complexity.Cobham.takeFn (Complexity.Cobham.const [false])
        (Complexity.Cobham.dropFn (.proj 3) hraw)) .empty).of_eq ?_
    intro v
    rcases Complexity.Cobham.eqFlag_flag ((raw v).take (v 3).length) (v 3) with ht | hf
    · have heq := (Complexity.Cobham.eqFlag_eq_true_iff _ _).mp ht
      rw [ht]
      simp [Complexity.caseBit₀, test, hnAcceptedBit, heq, List.take_one]
    · have heq : (raw v).take (v 3).length ≠ v 3 := by
        intro h
        have := (Complexity.Cobham.eqFlag_eq_true_iff _ _).mpr h
        rw [hf] at this
        contradiction
      simp [hf, Complexity.caseBit₀, test, hnAcceptedBit, heq]
  let step : (Fin 8 → Word) → Word := fun w =>
    if w 1 = [] then
      (test (Fin.cons (List.replicate (w 0).length false) (Fin.tail (Fin.tail w)))).toList
    else w 1
  let run : Word → (Fin 6 → Word) → Word :=
    Complexity.recNotation (fun _ => []) step step
  have run_nil (v : Fin 6 → Word) : run [] v = [] := rfl
  have run_cons (b : Bool) (x : Word) (v : Fin 6 → Word) :
      run (b :: x) v = if run x v = [] then
        (test (Fin.cons (List.replicate x.length false) v)).toList else run x v := by
    cases b <;> rfl
  have run_length (x : Word) (v : Fin 6 → Word) : (run x v).length ≤ 1 := by
    induction x with
    | nil => simp [run_nil]
    | cons b x ih => rw [run_cons]; split <;> first | exact Option.length_toList_le | exact ih
  have run_eq (x : Word) (v : Fin 6 → Word) : run x v =
      ((List.ofFn (fun j : Fin x.length =>
        test (Fin.cons (List.replicate j.val false) v))).filterMap id).head?.toList := by
    induction x with
    | nil => simp [run_nil]
    | cons b x ih =>
      rw [run_cons, ih]
      simp only [List.length_cons, List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.head?_append]
      cases hh : ((List.ofFn (fun j : Fin x.length =>
        test (Fin.cons (List.replicate j.val false) v))).filterMap id).head? <;>
        cases ht : test (Fin.cons (List.replicate x.length false) v) <;> simp
  have htestStep : Complexity.Cobham (fun w : Fin 8 → Word =>
      (test (Fin.cons (List.replicate (w 0).length false)
        (Fin.tail (Fin.tail w)))).toList) := by
    exact (Complexity.Cobham.comp htest
      (gs := fun i w => Fin.cases (List.replicate (w 0).length false)
        (fun j => w j.succ.succ) i)
      (fun i => Fin.cases (Complexity.Cobham.zeroBlockFn (.proj 0))
        (fun j => Complexity.Cobham.proj j.succ.succ) i)).of_eq (fun _ => rfl)
  have hstep : Complexity.Cobham step := by
    refine (Complexity.Cobham.iteFn (Complexity.Cobham.nonemptyFn (.proj 1))
      (.proj 1) htestStep).of_eq ?_
    intro w
    cases h : w 1 with
    | nil => simp [step, h, Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
    | cons b bs => cases b <;>
        simp [step, h, Complexity.nonemptyFlag, Complexity.caseBit, Complexity.caseBit₀]
  have hrun : Complexity.Cobham (fun w : Fin 7 → Word => run (w 0) (Fin.tail w)) :=
    Complexity.Cobham.boundedRec .empty hstep hstep (Complexity.Cobham.const [false])
      (fun x v => run_length x v)
  have hbatch : Complexity.Cobham (fun v : Fin 6 → Word => run (v 3) v) := by
    exact (Complexity.Cobham.comp hrun
      (gs := fun i v => Fin.cases (v 3) (fun j => v j) i)
      (fun i => Fin.cases (Complexity.Cobham.proj 3)
        (fun j => Complexity.Cobham.proj j) i)).of_eq (fun _ => rfl)
  apply Complexity.Cobham.cobham_imp_FPn
  refine (Complexity.Cobham.iteFn
    (Complexity.Cobham.lenLeFlag_mem (.proj 0) (.proj 4))
    (Complexity.Cobham.headFlagFn hbatch) (Complexity.Cobham.const [false])).of_eq ?_
  intro v
  have heq : Complexity.bitAt [] (run (v 3) v) =
      [((List.ofFn (fun j : Fin (v 3).length =>
        test (Fin.cons (List.replicate j.val false) v))).filterMap id).headD false] := by
    rw [run_eq]
    cases ((List.ofFn (fun j : Fin (v 3).length =>
      test (Fin.cons (List.replicate j.val false) v))).filterMap id) with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  rw [heq]
  have cons_two (w : Word) : (Fin.cons w v : Fin 7 → Word) 2 = v 1 := rfl
  have cons_three (w : Word) : (Fin.cons w v : Fin 7 → Word) 3 = v 2 := rfl
  have cons_six (w : Word) : (Fin.cons w v : Fin 7 → Word) 6 = v 5 := rfl
  rcases Complexity.Cobham.lenLeFlag_flag (v 0) (v 4) with ht | hf
  · have hle := (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mp ht
    simp [ht, Complexity.caseBit₀, Nat.not_lt.mpr hle, test, raw, block, clock,
      cons_two, cons_three, cons_six]
  · have hlt : (v 0).length < (v 4).length := by
      have hn : ¬ (v 4).length ≤ (v 0).length := by
        intro h
        have := (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mpr h
        rw [hf] at this
        contradiction
      omega
    simp [hf, Complexity.caseBit₀, hlt]

/-- A bounded rejection loop in polynomial word registers. The request flag
advances through consecutive coin blocks; deterministic transitions parse the
four headers, compute the clock, and observe the supplied trial at its exact
step budget. This certificate specifies only register operations and their
finite iteration, with no source transition table or stream-machine runtime. -/
theorem close_helper_rejection_register_loop (trial : StreamMachine) (C e : ℕ)
    (hC : 0 < C) (he : 1 ≤ e) :
    ∃ (init : Word → Word → Word) (next : Word → Bool → Word)
      (ask done : Word → Bool) (out : Word → Word),
      Complexity.Cobham.FPn (fun v : Fin 2 → Word => init (v 0) (v 1)) ∧
      Complexity.Cobham.FPn
        (fun v : Fin 2 → Word => next (v 0) ((v 1).headD false)) ∧
      (fun w => [ask w]) ∈ Complexity.FP ∧
      (fun w => [done w]) ∈ Complexity.FP ∧ out ∈ Complexity.FP ∧
      ∃ B a : ℕ, 0 < B ∧ 1 ≤ a ∧
        ∀ n c R cutoff : ℕ, 0 < n → ∀ (h : Word) (coins : ℕ → Bool),
          let t := standardClock c (h.length / n * n)
          let z := h.take (h.length / n * n)
          let input := gamma n ++ gamma c ++ gamma R ++ gamma cutoff
          let Q := n+c+R+cutoff+h.length+1+(R+1)*C*(t+h.length+1)^e
          let tick : Word × ℕ → Word × ℕ := fun st =>
            if done st.1 then st else
              (next st.1 (if ask st.1 then coins st.2 else false),
                st.2 + if ask st.1 then 1 else 0)
          let run := fun j => tick^[j] (init input h, 0)
          ∃ ticks : ℕ, ticks ≤ B*Q^a ∧
            (∀ j ≤ ticks, (run j).1.length ≤ B*Q^a) ∧
            done (run ticks).1 = true ∧
            out (run ticks).1 =
              [if t < cutoff then false else
                ((List.ofFn (fun j : Fin R => hnAcceptedBit
                  (h.drop (h.length / n * n))
                  (streamRun trial
                    ⟨fun k => (encodeWord (List.replicate t false) ++ encodeWord z ++
                      List.ofFn (fun i : Fin t => coins (j.val*t+i.val)))[k]?,
                      [], fun _ => false⟩
                    (C*(t+z.length+1)^e) (initialCfg trial false)).output)).filterMap id).headD
                  false] := by
  obtain ⟨init, next, ask, done, out, hinit, hnext, hask, hdone, hout,
    B, a, hB, ha, hcollect⟩ := close_helper_rejection_clock_coin_registers
  obtain ⟨batch, hbatch, batch_eq⟩ := Complexity.Cobham.exists_mem_FP_encodeVec
    (close_helper_rejection_finite_batch_FP trial C e)
  refine ⟨init, next, ask, done, fun w => batch (out w),
    hinit, hnext, hask, hdone, Complexity.mem_FP_comp hout hbatch,
    B, a, hB, ha, ?_⟩
  intro n c R cutoff hn h coins
  dsimp only
  let t := standardClock c (h.length / n * n)
  let z := h.take (h.length / n * n)
  let P := n+c+R+cutoff+h.length+1+(R+1)*(t+h.length+1)
  let Q := n+c+R+cutoff+h.length+1+(R+1)*C*(t+h.length+1)^e
  obtain ⟨ticks, hticks, hwidth, hstop, hframe⟩ :=
    hcollect n c R cutoff hn h coins
  have hPQ : P ≤ Q := by
    have hpow : t+h.length+1 ≤ (t+h.length+1)^e := Nat.le_pow he
    have hscale : (R+1)*(t+h.length+1)^e ≤
        (R+1)*C*(t+h.length+1)^e := by
      have hRC : R+1 ≤ (R+1)*C := by
        simpa using Nat.mul_le_mul_left (R+1) (show 1 ≤ C by omega)
      exact Nat.mul_le_mul_right _ hRC
    have hmono := Nat.mul_le_mul_left (R+1) hpow
    dsimp only [P, Q]
    omega
  have hbound : B*P^a ≤ B*Q^a :=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left hPQ a)
  refine ⟨ticks, hticks.trans hbound,
    fun j hj => (hwidth j hj).trans hbound, hstop, ?_⟩
  rw [hframe, batch_eq]
  simp only [Matrix.cons_val, List.length_replicate]
  have hcoins (j : Fin R) :
      List.ofFn (fun i : Fin t =>
        (List.ofFn (fun k : Fin (R*t) => coins k.val))[j.val*t+i.val]?.getD false) =
      List.ofFn (fun i : Fin t => coins (j.val*t+i.val)) := by
    congr 1
    funext i
    have hj := Nat.mul_le_mul_right t (Nat.succ_le_iff.mpr j.isLt)
    have hi := i.isLt
    have hindex : j.val*t+i.val < R*t := by
      simp only [Nat.succ_mul] at hj
      omega
    simp only [List.getElem?_ofFn, dite_eq_left hindex, Option.getD_some]
  dsimp only [t] at hcoins
  simp only [Fin.val_cast, hcoins]

/-- The source controller frames numeric parameters once, copies the history,
and repeats a supplied bounded virtual observer on consecutive disjoint blocks.
This operational statement contains no probabilities or rejection settings. -/
theorem close_helper_rejection_controller (trial : StreamMachine) (C e : ℕ)
    (hC : 0 < C) (he : 1 ≤ e) :
    ∃ observer : StreamMachine, ∃ D d : ℕ, 0 < D ∧ 1 ≤ d ∧
      ∀ n c R cutoff : ℕ, 0 < n → ∀ (h : Word) (coins : ℕ → Bool),
        let t := standardClock c (h.length / n * n)
        let z := h.take (h.length / n * n)
        let program := gamma n ++ gamma c ++ gamma R ++ gamma cutoff
        ∃ steps : ℕ,
          steps ≤ D * (n+c+R+cutoff+h.length+1+
            (R+1)*C*(t+h.length+1)^e)^d ∧
          let cfg := streamRun observer ⟨fun i => program[i]?, h, coins⟩ steps
            (initialCfg observer false)
          cfg.stopped = true ∧ cfg.output =
            [if t < cutoff then false else
              ((List.ofFn (fun j : Fin R => hnAcceptedBit
                (h.drop (h.length / n * n))
                (streamRun trial
                  ⟨fun k => (encodeWord (List.replicate t false) ++ encodeWord z ++
                    List.ofFn (fun i : Fin t => coins (j.val*t+i.val)))[k]?,
                    [], fun _ => false⟩
                  (C*(t+z.length+1)^e) (initialCfg trial false)).output)).filterMap id).headD
                false] := by
  obtain ⟨init, next, ask, done, out, hinit, hnext, hask, hdone, hout,
    B, a, hB, ha, hloop⟩ := close_helper_rejection_register_loop trial C e hC he
  obtain ⟨observer, A, d, hA, hd, hworker⟩ :=
    close_helper_decoder_register_coroutine init next ask done out
      hinit hnext hask hdone hout
  refine ⟨observer, A*(2*B+13)^d, a*d, by positivity,
    by simpa using Nat.mul_le_mul ha hd, ?_⟩
  intro n c R cutoff hn h coins
  dsimp only
  let t := standardClock c (h.length / n * n)
  let input := gamma n ++ gamma c ++ gamma R ++ gamma cutoff
  let Q := n+c+R+cutoff+h.length+1+(R+1)*C*(t+h.length+1)^e
  obtain ⟨ticks, hticks, hwidth, hdone', hout'⟩ :=
    hloop n c R cutoff hn h coins
  change ticks ≤ B*Q^a at hticks
  obtain ⟨steps, hsteps, hstop, houtput⟩ :=
    hworker input h coins ticks (B*Q^a) hdone' hwidth
  refine ⟨steps, ?_, hstop, houtput.trans hout'⟩
  have hQa : Q ≤ Q^a := Nat.le_pow ha
  have hinput : input.length+h.length+1 ≤ 13*Q := by
    have hn' := close_helper_padding_gamma n
    have hc' := close_helper_padding_gamma c
    have hR' := close_helper_padding_gamma R
    have hcutoff' := close_helper_padding_gamma cutoff
    dsimp only [input, Q]
    simp only [List.length_append]
    omega
  have hbase : ticks+B*Q^a+input.length+h.length+1 ≤ (2*B+13)*Q^a := by
    have hinput' := hinput.trans (Nat.mul_le_mul_left 13 hQa)
    have hsum : (2*B+13)*Q^a = B*Q^a+B*Q^a+13*Q^a := by ring
    rw [hsum]
    omega
  calc
    steps ≤ A*(ticks+B*Q^a+input.length+h.length+1)^d := hsteps
    _ ≤ A*((2*B+13)*Q^a)^d :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left hbase d)
    _ = (A*(2*B+13)^d)*Q^(a*d) := by
      rw [mul_pow, ← pow_mul]
      ring

/-- Package the controller's finite run bound as a polynomial clock, preserving
the exact source cutoff and the consecutive finite coin blocks. -/
theorem close_helper_rejection_repeat (V trial : StreamMachine) (C e : ℕ)
    (htrial : boundedObserverGoal (streamInterface V) trial
      (fun t z r => encodeWord (List.replicate t false) ++ encodeWord z ++ r) C e) :
    ∃ observer : StreamMachine, ∀ n c R cutoff : ℕ, 0 < n →
      ∃ program : Word, ∃ clock : ℕ → ℕ, PolynomialClock clock ∧
        ∃ hfit : ∀ m, R * standardClock c (m / n * n) ≤ clock m,
          ∀ h (r : Bits (clock h.length)),
            (streamInterface observer).rEval (clock h.length) program h r =
              some [if standardClock c (h.length / n * n) < cutoff then false else
                ((List.ofFn (fun j : Fin R =>
                  hnAcceptedBit (h.drop (h.length / n * n))
                    ((streamInterface V).qEval (standardClock c (h.length / n * n))
                      (h.take (h.length / n * n))
                      (fun i => takeBits (hfit h.length) r
                        (finProdFinEquiv (j, i)))))).filterMap id).headD false] := by
  obtain ⟨hC, he, htrial⟩ := htrial
  obtain ⟨observer, D, d, hD, hd, hcontroller⟩ :=
    close_helper_rejection_controller trial C e hC he
  refine ⟨observer, ?_⟩
  intro n c R cutoff hn
  let time : ℕ → ℕ := fun m => standardClock c (m / n * n)
  let resource : ℕ → ℕ := fun m =>
    n+c+R+cutoff+m+1+(R+1)*C*(time m+m+1)^e
  let clock : ℕ → ℕ := fun m => R*time m+D*(resource m)^d
  let b := 2^(c+1)+1
  let A := n+c+R+cutoff+2+(R+1)*C*(b+1)^e
  have htime (m : ℕ) : time m ≤ b*(m+1)^(c+1) := by
    have hstart : m / n * n ≤ m := Nat.div_mul_le_self m n
    have hstart' : m / n * n ≤ m+1 := hstart.trans (by omega)
    have hx : 1 ≤ (m+1)^(c+1) := Nat.one_le_pow _ _ (by omega)
    apply max_le
    · calc
        2^(c+1) ≤ 2^(c+1)*(m+1)^(c+1) := by
          simpa using Nat.mul_le_mul_left (2^(c+1)) hx
        _ ≤ b*(m+1)^(c+1) := Nat.mul_le_mul_right _ (by dsimp [b]; omega)
    · have hb : 1 ≤ b := Nat.le_add_left 1 (2^(c+1))
      exact (Nat.pow_le_pow_left hstart' (c+1)).trans
        (by simpa using Nat.mul_le_mul_right ((m+1)^(c+1)) hb)
  have hresource (m : ℕ) : resource m ≤ A*(m+1)^((c+1)*e) := by
    have hx : m+1 ≤ (m+1)^(c+1) := Nat.le_pow (by omega)
    have hxe : (m+1)^(c+1) ≤ (m+1)^((c+1)*e) :=
      Nat.pow_le_pow_right (by omega)
        (by simpa using Nat.mul_le_mul_left (c+1) he)
    have hbase : time m+m+1 ≤ (b+1)*(m+1)^(c+1) := by
      calc
        _ = time m+(m+1) := by omega
        _ ≤ b*(m+1)^(c+1)+(m+1)^(c+1) := Nat.add_le_add (htime m) hx
        _ = (b+1)*(m+1)^(c+1) := by ring
    have hconst : n+c+R+cutoff+1 ≤
        (n+c+R+cutoff+1)*(m+1)^((c+1)*e) := by
      simpa using Nat.mul_le_mul_left (n+c+R+cutoff+1)
        (Nat.one_le_pow ((c+1)*e) (m+1) (by omega))
    dsimp only [resource, A]
    calc
      _ ≤ (n+c+R+cutoff+1)*(m+1)^((c+1)*e) +
          (m+1)^((c+1)*e) +
          (R+1)*C*((b+1)*(m+1)^(c+1))^e := by
        have hm := (show m ≤ m+1 by omega).trans (hx.trans hxe)
        have hp := Nat.mul_le_mul_left ((R+1)*C) (Nat.pow_le_pow_left hbase e)
        omega
      _ = (n+c+R+cutoff+2+(R+1)*C*(b+1)^e)*(m+1)^((c+1)*e) := by
        rw [mul_pow, ← pow_mul]
        ring
  have hfit : ∀ m, R*standardClock c (m / n * n) ≤ clock m := by
    intro m
    exact Nat.le_add_right _ _
  refine ⟨gamma n ++ gamma c ++ gamma R ++ gamma cutoff, clock, ?_, hfit, ?_⟩
  · refine ⟨R*b+D*A^d+1, (c+1)*e*d, by positivity, ?_⟩
    intro m
    have hexp : c+1 ≤ (c+1)*e*d := by
      have h₁ : c+1 ≤ (c+1)*e := by
        simpa using Nat.mul_le_mul_left (c+1) he
      have h₂ : (c+1)*e ≤ (c+1)*e*d := by
        simpa using Nat.mul_le_mul_left ((c+1)*e) hd
      exact h₁.trans h₂
    have ht : R*time m ≤ R*b*(m+1)^((c+1)*e*d) := by
      calc
        _ ≤ R*(b*(m+1)^(c+1)) := Nat.mul_le_mul_left R (htime m)
        _ ≤ R*b*(m+1)^((c+1)*e*d) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
    have hr : D*(resource m)^d ≤ D*A^d*(m+1)^((c+1)*e*d) := by
      calc
        _ ≤ D*(A*(m+1)^((c+1)*e))^d :=
          Nat.mul_le_mul_left D (Nat.pow_le_pow_left (hresource m) d)
        _ = _ := by rw [mul_pow, ← pow_mul]; ring
    calc
      clock m ≤ (R*b+D*A^d)*(m+1)^((c+1)*e*d) := by
        dsimp only [clock]
        calc
          _ ≤ R*b*(m+1)^((c+1)*e*d)+D*A^d*(m+1)^((c+1)*e*d) :=
            Nat.add_le_add ht hr
          _ = _ := by ring
      _ ≤ (R*b+D*A^d+1)*(m+1)^((c+1)*e*d) :=
        Nat.mul_le_mul_right _ (by omega)
  · intro h r
    obtain ⟨steps, hsteps, hhalt, hout⟩ :=
      hcontroller n c R cutoff hn h (seedStream r)
    have hsteps' : steps ≤ clock h.length :=
      hsteps.trans (Nat.le_add_left _ _)
    have hfreeze : streamRun observer
        ⟨fun i => (gamma n ++ gamma c ++ gamma R ++ gamma cutoff)[i]?, h, seedStream r⟩
        (clock h.length) (initialCfg observer false) =
      streamRun observer
        ⟨fun i => (gamma n ++ gamma c ++ gamma R ++ gamma cutoff)[i]?, h, seedStream r⟩
        steps (initialCfg observer false) := by
      have hfreezeAux (k : ℕ) : streamRun observer
          ⟨fun i => (gamma n ++ gamma c ++ gamma R ++ gamma cutoff)[i]?, h, seedStream r⟩
          (steps+k) (initialCfg observer false) =
        streamRun observer
          ⟨fun i => (gamma n ++ gamma c ++ gamma R ++ gamma cutoff)[i]?, h, seedStream r⟩
          steps (initialCfg observer false) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.add_succ, streamRun_succ, ih]
          simp only [stepFrozen, hhalt, ↓reduceIte]
      simpa only [Nat.add_sub_of_le hsteps'] using
        hfreezeAux (clock h.length-steps)
    have hblock (j : Fin R) :
        (fun i : Fin (time h.length) => seedStream r (j.val*time h.length+i.val)) =
          (fun i => takeBits (hfit h.length) r (finProdFinEquiv (j, i))) := by
      funext i
      have hi := (finProdFinEquiv (j, i)).isLt
      have hidx : (finProdFinEquiv (j, i)).val = j.val*time h.length+i.val := by
        simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
      have hi' : j.val*time h.length+i.val < clock h.length :=
        lt_of_lt_of_le (by simpa only [hidx] using hi) (hfit h.length)
      simp [seedStream, hi', takeBits, hidx]
    have htrialOutput (j : Fin R) :
        (streamRun trial
          ⟨fun k => (encodeWord (List.replicate (time h.length) false) ++
            encodeWord (h.take (h.length / n * n)) ++
            List.ofFn (fun i : Fin (time h.length) =>
              seedStream r (j.val*time h.length+i.val)))[k]?, [], fun _ => false⟩
          (C*(time h.length+(h.take (h.length / n * n)).length+1)^e)
          (initialCfg trial false)).output =
        (streamInterface V).qEval (time h.length) (h.take (h.length / n * n))
          (fun i => takeBits (hfit h.length) r (finProdFinEquiv (j, i))) := by
      have ht := htrial (time h.length) (h.take (h.length / n * n))
        (fun i => seedStream r (j.val*time h.length+i.val)) (fun _ => false)
      have hzero (T : ℕ) : seedStream (fun _ : Fin T => false) = fun _ => false := by
        funext i
        simp [seedStream]
      simp only [streamInterface, hzero] at ht
      split at ht
      · simpa only [Option.some.injEq, hblock j, streamInterface] using ht
      · cases ht
    change (if (streamRun observer _ (clock h.length) (initialCfg observer false)).stopped
      then some (streamRun observer _ (clock h.length) (initialCfg observer false)).output
      else none) = _
    rw [hfreeze, hhalt, hout]
    dsimp only [time] at htrialOutput
    simp only [↓reduceIte, htrialOutput]

/-- A prefix of a uniform tape, split into rectangular blocks, has exactly the
uniform product distribution. Unused trailing bits cancel from the probability. -/
theorem close_helper_rejection_blocks (R t T : ℕ) (hfit : R * t ≤ T)
    (event : (Fin R → Bits t) → Prop) [DecidablePred event] :
    coinProbability T (fun r => event (fun j i =>
      takeBits hfit r (finProdFinEquiv (j, i)))) =
      (∑ coins : Fin R → Bits t, if event coins then (1 : ℝ) else 0) /
        (Fintype.card (Fin R → Bits t) : ℝ) := by
  classical
  rw [uniform_prefix_probability (R*t) T hfit
    (fun r => event (fun j i => r (finProdFinEquiv (j, i))))]
  let e : (Fin R → Bits t) ≃ Bits (R*t) :=
    (Equiv.curry (Fin R) (Fin t) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  have he (coins : Fin R → Bits t) :
      (fun j i => e coins (finProdFinEquiv (j, i))) = coins := by
    funext j i
    simp [e, Equiv.arrowCongr, Equiv.curry]
  unfold coinProbability
  rw [← e.sum_comp, Fintype.card_congr e.symm]
  simp only [he]

/-- There is a stream-machine observer that realises the rejection-sampling source for `V`
(`SourceRejectionReady V observer`). -/
theorem generic_rejection_program (V : StreamMachine) :
    ∃ observer : StreamMachine, SourceRejectionReady V observer := by
  classical
  obtain ⟨trial, C, e, htrial⟩ := close_helper_rejection_trial V
  obtain ⟨observer, hcontroller⟩ := close_helper_rejection_repeat V trial C e htrial
  refine ⟨observer, ?_⟩
  intro s n c k hn
  obtain ⟨program, clock, hclock, hfit, hrun⟩ :=
    hcontroller n c (hnRepetitionCount s n k) (s.literalTime n) hn
  have heval (h : Word) (r : Bits (clock h.length)) :
      (streamInterface observer).rEval (clock h.length) program h r =
        some [hnRejectionOutput (streamInterface V) s n c k h
          (fun j i => takeBits (hfit h.length) r (finProdFinEquiv (j, i)))] := by
    simpa only [hnRejectionOutput, Nat.ne_of_gt hn, false_or] using hrun h r
  refine ⟨program, clock, hclock, ?_, ?_⟩
  · intro h r
    exact ⟨_, heval h r⟩
  · intro h
    unfold programSuccess
    simp only [heval, Option.some.injEq, List.cons.injEq, and_true]
    exact close_helper_rejection_blocks (hnRepetitionCount s n k)
      (standardClock c (h.length / n * n)) (clock h.length) (hfit h.length)
      (fun coins => hnRejectionOutput (streamInterface V) s n c k h coins = true)

/-- The framed literal routine stops after the specified word, without inspecting
the suffix, advice or private coins. Both source entry modes use this routine. -/
theorem close_helper_client_literal_source :
    ∃ M : StreamMachine, ∃ clock : ℕ → ℕ,
      ∀ n (w : Word), w.length ≤ n → ∀ (s : StreamInputs) (mode : Bool),
        (∀ i, i < (gamma w.length ++ w).length →
          s.program i = (gamma w.length ++ w)[i]?) →
        (streamRun M s (clock n) (initialCfg M mode)).stopped = true ∧
        (streamRun M s (clock n) (initialCfg M mode)).output = w := by
  have hloader :
      ∃ header : List StreamInstruction, ∃ K : ℕ,
        ∃ scratch : ℕ → List (Word × Word), ∃ C : ℕ,
        3 ≤ K ∧ 0 < C ∧ (∀ n, (scratch n).length + 3 = K) ∧
        ∀ (tail : List StreamInstruction) (k n : ℕ) (s : StreamInputs),
          (∀ i, i < (gamma n).length → s.program i = (gamma n)[i]?) →
          ∃ a : ℕ, a ≤ C * (n + 1) ∧
            streamRun ⟨header ++ tail, 0, 0, K + k⟩ s a
              (initialCfg ⟨header ++ tail, 0, 0, K + k⟩ true) =
            ⟨header.length, (gamma n).length, 0, 0,
              (([], []) :: ([], List.replicate n true) :: ([], []) :: scratch n) ++
                List.replicate k ([], []), [], false⟩
    := by
    -- Tapes 0 and 2 stay blank. Tape 3 counts the prefix; tapes 4 and 5
    -- supply the rulers for doubling tape 1 without leaving a blank cell on it.
    let header : List StreamInstruction :=
      [.program 3 3 1, .writeWork 3 true 2, .right 3 0,
        .writeWork 4 false 4, .right 4 5, .writeWork 5 false 6,
        .left 3 7, .readWork 3 35 8, .right 5 9,
        .left 4 10, .readWork 4 14 11, .left 1 12,
        .writeWork 5 true 13, .right 5 9, .right 4 15,
        .left 5 16, .readWork 5 25 17,
        .writeWork 1 true 18, .right 1 19,
        .writeWork 1 true 20, .right 1 21,
        .writeWork 4 true 22, .right 4 23,
        .writeWork 4 true 24, .right 4 15,
        .program 26 26 30,
        .writeWork 1 true 27, .right 1 28,
        .writeWork 4 true 29, .right 4 6,
        .writeWork 1 true 31, .right 1 32,
        .writeWork 4 true 33, .right 4 26,
        .jump 35, .left 4 36, .readWork 4 38 37, .left 1 35]
    -- Store the decoded value minus one, so each digit updates v to 2*v+1+b.
    -- The second component records the previous ruler left on tape 5.
    let digit : ℕ × ℕ → Bool → ℕ × ℕ :=
      fun v b => (2*v.1+1+(if b then 1 else 0), v.1)
    let result (n : ℕ) :=
      (fixedBits (Nat.log2 (n+1)) (n+1)).foldl digit (0, 0)
    let scratch (n : ℕ) : List (Word × Word) :=
      [([], false :: List.replicate (Nat.log2 (n+1)) true),
        ([], false :: List.replicate n true),
        ([], false :: List.replicate (result n).2 true)]
    have hfold (w : Word) (v m : ℕ) :
        (w.foldl digit (v,m)).1+1 =
          2^w.length*(v+1)+bigValue w := by
      have hbinary (w : Word) (r : ℕ) :
          w.foldl (fun r b => 2*r + if b then 1 else 0) r =
            2^w.length*r+bigValue w := by
        induction w generalizing r with
        | nil => simp [bigValue]
        | cons b w ih =>
          simp only [List.foldl_cons, bigValue, List.length_cons,
            Nat.mul_zero, Nat.zero_add]
          rw [ih, ih, pow_succ]
          ring
      induction w generalizing v m with
      | nil => simp [bigValue]
      | cons b w ih =>
        simp only [List.foldl_cons, digit, List.length_cons,
          bigValue, Nat.mul_zero, Nat.zero_add]
        rw [ih, hbinary, pow_succ]
        ring
    have hresult (n : ℕ) : (result n).1 = n := by
      let l := Nat.log2 (n+1)
      let bits := fixedBits l (n+1)
      have hprefix (a : ℕ) (rest : Word) :
          (List.replicate a true ++ false :: rest).takeWhile id =
            List.replicate a true := by
        induction a with
        | zero => simp
        | succ a ih => simp [List.replicate_succ, ih]
      have hlen : bits.length = l := by simp [bits, fixedBits]
      have ht : (gamma n).takeWhile id = List.replicate l true := by
        simp [gamma, l, List.append_assoc]
      have hd : (gamma n).drop (l+1) = bits := by
        simp [gamma, l, bits, List.drop_append]
      have hcheck : l < (gamma n).length := by
        simp [gamma, l, fixedBits]
      have htake : bits.take l = bits := by rw [← hlen, List.take_length]
      have hdrop : bits.drop l = [] := by rw [← hlen, List.drop_length]
      have hg := gamma_roundtrip n []
      simp only [List.append_nil, parseGamma, ht, List.length_replicate, hd,
        hcheck, hlen, le_refl, and_self, ↓reduceIte, htake, hdrop] at hg
      change some (2^l+bigValue bits-1, ([] : Word)) = some (n, []) at hg
      have hnumber : 2^l+bigValue bits-1 = n := by
        simpa only [Option.some.injEq, Prod.mk.injEq, and_true] using hg
      have hv := hfold bits 0 0
      have hp : 0 < 2^l := by positivity
      dsimp only [result]
      change (bits.foldl digit (0,0)).1 = n
      rw [hlen] at hv
      simp only [Nat.zero_add, Nat.mul_one] at hv
      omega
    refine ⟨header, 6, scratch, 46, by omega, by omega, ?_, ?_⟩
    · intro n
      simp [scratch]
    · intro tail k n s hp
      let M : StreamMachine := ⟨header ++ tail, 0, 0, 6+k⟩
      have hadd (a c : ℕ) (cfg : StreamCfg) :
          streamRun M s (a+c) cfg = streamRun M s c (streamRun M s a cfg) := by
        induction c with
        | zero => rfl
        | succ c ih => rw [Nat.add_succ, streamRun_succ, ih]; rfl
      have hlookup (q : ℕ) (hq : q < 38) :
          M.table[q]?.getD .halt = header[q]?.getD .halt := by
        change (header ++ tail)[q]?.getD .halt = header[q]?.getD .halt
        rw [List.getElem?_append_left (by simpa [header] using hq)]
      have hprefix (l r p : ℕ) (rest : List (Word × Word))
          (hprog : ∀ i, i < l+1 →
            s.program (p+i) = (List.replicate l true ++ [false])[i]?) :
          streamRun M s (3*l+1)
            ⟨0, p, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
              (List.replicate r true, []) :: rest, [], false⟩ =
            ⟨3, p+l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
              (List.replicate (l+r) true, []) :: rest, [], false⟩ := by
        induction l generalizing r p with
        | zero =>
          have h0 : s.program p = some false := by simpa using hprog 0 (by omega)
          simp [streamRun, stepFrozen, hlookup, header, h0, streamBranch]
        | succ l ih =>
          have h0 : s.program p = some true := by
            simpa [List.replicate_succ] using hprog 0 (by omega)
          have htail : ∀ i, i < l+1 →
              s.program (p+1+i) = (List.replicate l true ++ [false])[i]? := by
            intro i hi
            simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 i]
              using hprog (i+1) (by omega)
          have hcycle : streamRun M s 3
              ⟨0, p, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
                (List.replicate r true, []) :: rest, [], false⟩ =
              ⟨0, p+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
                (List.replicate (r+1) true, []) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header, h0, streamBranch,
              List.replicate_succ]
          rw [show 3*(l+1)+1 = 3+(3*l+1) by omega, hadd, hcycle,
            ih (r+1) (p+1) htail]
          simp [Nat.add_comm, Nat.add_left_comm]
      -- Rewind the accumulator while copying its ruler to tape 5.
      have hcollect (v m r p : ℕ) (hm : m ≤ v) (mark : Word)
          (rest : List (Word × Word)) :
          streamRun M s (5*v+2)
            ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              (List.replicate r true, mark) ::
              (List.replicate v true ++ [false], []) ::
              ([false], List.replicate m true) :: rest, [], false⟩ =
            ⟨14, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              (List.replicate r true, mark) ::
              ([], false :: List.replicate v true) ::
              (List.replicate v true ++ [false], []) :: rest, [], false⟩ := by
        have aux (v m : ℕ) (hm : m ≤ v) (left right temp : Word) :
            streamRun M s (5*v+2)
              ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true ++ left, right) ::
                ([],[]) :: (List.replicate r true, mark) ::
                (List.replicate v true ++ [false], right) ::
                (temp, List.replicate m true) :: rest, [], false⟩ =
              ⟨14, p, 0, 0, ([],[]) :: (left, List.replicate v true ++ right) ::
                ([],[]) :: (List.replicate r true, mark) ::
                ([], false :: (List.replicate v true ++ right)) ::
                (List.replicate v true ++ temp, []) :: rest, [], false⟩ := by
          induction v generalizing m left right temp with
          | zero =>
            have : m = 0 := by omega
            subst m
            simp [streamRun, stepFrozen, hlookup, header]
          | succ v ih =>
            have hcycle : streamRun M s 5
                ⟨9, p, 0, 0, ([],[]) ::
                  (List.replicate (v+1) true ++ left, right) ::
                  ([],[]) :: (List.replicate r true, mark) ::
                  (List.replicate (v+1) true ++ [false], right) ::
                  (temp, List.replicate m true) :: rest, [], false⟩ =
                ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true ++ left, true :: right) ::
                  ([],[]) :: (List.replicate r true, mark) ::
                  (List.replicate v true ++ [false], true :: right) ::
                  (true :: temp, List.replicate (m-1) true) :: rest, [], false⟩ := by
              cases m <;>
                simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            rw [show 5*(v+1)+2 = 5+(5*v+2) by omega, hadd, hcycle,
              ih (m-1) (by omega) left (true :: right) (true :: temp)]
            simp [List.replicate_succ', List.append_assoc]
        simpa using aux v m hm [] [] [false]
      -- Each tape-5 mark writes two accumulator cells and two tape-4 marks.
      have hdouble (v r p : ℕ) (mark : Word) (rest : List (Word × Word)) :
          streamRun M s (10*v+2)
            ⟨15, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              (List.replicate r true, mark) ::
              ([false], List.replicate v true) ::
              (List.replicate v true ++ [false], []) :: rest, [], false⟩ =
            ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true, []) :: ([],[]) ::
              (List.replicate r true, mark) ::
              (List.replicate (2*v) true ++ [false], []) ::
              ([], false :: List.replicate v true) :: rest, [], false⟩ := by
        have aux (v m : ℕ) (hm : m ≤ 2*v) (left right : Word) :
            streamRun M s (10*v+2)
              ⟨15, p, 0, 0, ([],[]) :: (left, List.replicate m true) :: ([],[]) ::
                (List.replicate r true, mark) ::
                (left ++ [false], List.replicate m true) ::
                (List.replicate v true ++ [false], right) :: rest, [], false⟩ =
              ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true ++ left, []) ::
                ([],[]) :: (List.replicate r true, mark) ::
                (List.replicate (2*v) true ++ left ++ [false], []) ::
                ([], false :: (List.replicate v true ++ right)) :: rest, [], false⟩ := by
          induction v generalizing m left right with
          | zero =>
            have : m = 0 := by omega
            subst m
            simp [streamRun, stepFrozen, hlookup, header]
          | succ v ih =>
            have hcycle : streamRun M s 10
                ⟨15, p, 0, 0, ([],[]) :: (left, List.replicate m true) :: ([],[]) ::
                  (List.replicate r true, mark) ::
                  (left ++ [false], List.replicate m true) ::
                  (List.replicate (v+1) true ++ [false], right) :: rest, [], false⟩ =
                ⟨15, p, 0, 0, ([],[]) ::
                  (true :: true :: left, List.replicate (m-2) true) :: ([],[]) ::
                  (List.replicate r true, mark) ::
                  (true :: true :: (left ++ [false]), List.replicate (m-2) true) ::
                  (List.replicate v true ++ [false], true :: right) :: rest, [], false⟩ := by
              cases m with
              | zero => simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
              | succ m => cases m <;>
                  simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            rw [show 10*(v+1)+2 = 10+(10*v+2) by omega, hadd, hcycle]
            simpa [List.replicate_succ', List.append_assoc,
              show 2*(v+1) = 2*v+2 by omega] using
              ih (m-2) (by omega) (true :: true :: left) (true :: right)
        simpa using aux v v (by omega) [] []
      -- Charge each cycle to the increase in v; these differences telescope.
      have hloop (bits : Word) (v m p : ℕ) (hm : m ≤ v) (mark : Word)
          (rest : List (Word × Word))
          (hprog : ∀ i, i < bits.length → s.program (p+i) = bits[i]?) :
          v ≤ (bits.foldl digit (v,m)).1 ∧
          ∃ a : ℕ, a ≤ 32*((bits.foldl digit (v,m)).1-v) ∧
            streamRun M s a
              ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate bits.length true, mark) ::
                (List.replicate v true ++ [false], []) ::
                ([], false :: List.replicate m true) :: rest, [], false⟩ =
              ⟨6, p+bits.length, 0, 0,
                ([],[]) :: (List.replicate (bits.foldl digit (v,m)).1 true, []) ::
                ([],[]) :: ([], List.replicate bits.length true ++ mark) ::
                (List.replicate (bits.foldl digit (v,m)).1 true ++ [false], []) ::
                ([], false :: List.replicate (bits.foldl digit (v,m)).2 true) :: rest,
                [], false⟩ := by
        induction bits generalizing v m p mark with
        | nil => simp [streamRun]
        | cons bit bits ih =>
          let v' := 2*v+1+(if bit then 1 else 0)
          have hp0 : s.program p = some bit := by simpa using hprog 0 (by simp)
          have htail : ∀ i, i < bits.length → s.program (p+1+i) = bits[i]? := by
            intro i hi
            simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ]
              using hprog (i+1) (by simp; omega)
          obtain ⟨hv, a, ha, hrun⟩ := ih v' v (p+1) (by dsimp [v']; omega)
            (true :: mark) htail
          have hstart : streamRun M s 3
              ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate (bit :: bits).length true, mark) ::
                (List.replicate v true ++ [false], []) ::
                ([], false :: List.replicate m true) :: rest, [], false⟩ =
              ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate v true ++ [false], []) ::
                ([false], List.replicate m true) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
          have hmiddle : streamRun M s 1
              ⟨14, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                ([], false :: List.replicate v true) ::
                (List.replicate v true ++ [false], []) :: rest, [], false⟩ =
              ⟨15, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                ([false], List.replicate v true) ::
                (List.replicate v true ++ [false], []) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header]
          have hbit : streamRun M s (5+4*(if bit then 1 else 0))
              ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate (2*v) true ++ [false], []) ::
                ([], false :: List.replicate v true) :: rest, [], false⟩ =
              ⟨6, p+1, 0, 0, ([],[]) :: (List.replicate v' true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate v' true ++ [false], []) ::
                ([], false :: List.replicate v true) :: rest, [], false⟩ := by
            cases bit <;>
              simp [streamRun, stepFrozen, hlookup, header, hp0, streamBranch,
                v', List.replicate_succ]
          have htotal : 3+(5*v+2)+1+(10*v+2)+(5+4*(if bit then 1 else 0)) =
              15*v+13+4*(if bit then 1 else 0) := by ring
          have hcycle : streamRun M s (15*v+13+4*(if bit then 1 else 0))
              ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
                (List.replicate (bit :: bits).length true, mark) ::
                (List.replicate v true ++ [false], []) ::
                ([], false :: List.replicate m true) :: rest, [], false⟩ =
              ⟨6, p+1, 0, 0, ([],[]) :: (List.replicate v' true, []) :: ([],[]) ::
                (List.replicate bits.length true, true :: mark) ::
                (List.replicate v' true ++ [false], []) ::
                ([], false :: List.replicate v true) :: rest, [], false⟩ := by
            rw [← htotal,
              hadd (3+(5*v+2)+1+(10*v+2)) (5+4*(if bit then 1 else 0)),
              hadd (3+(5*v+2)+1) (10*v+2), hadd (3+(5*v+2)) 1,
              hadd 3 (5*v+2), hstart,
              hcollect v m bits.length p hm (true :: mark) rest, hmiddle,
              hdouble v bits.length p (true :: mark) rest, hbit]
          have hdigit : digit (v,m) bit = (v',v) := rfl
          have hvnext : v' = 2*v+1+(if bit then 1 else 0) := rfl
          simp only [List.foldl_cons, hdigit]
          refine ⟨by omega,
            15*v+13+4*(if bit then 1 else 0)+a, ?_, ?_⟩
          · omega
          · rw [hadd, hcycle]
            simpa [List.foldl_cons, digit, v', List.replicate_succ',
              List.append_assoc, Nat.add_assoc, Nat.add_comm 1 bits.length] using hrun
      have hrewind (v r p : ℕ) (mark temp : Word) (rest : List (Word × Word)) :
          streamRun M s (3*v+2)
            ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              ([], mark) :: (List.replicate v true ++ [false], []) ::
              ([], temp) :: rest, [], false⟩ =
            ⟨38, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              ([], mark) :: ([], false :: List.replicate v true) ::
              ([], temp) :: rest, [], false⟩ := by
        have aux (v : ℕ) (right : Word) :
            streamRun M s (3*v+2)
              ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, right) :: ([],[]) ::
                ([], mark) :: (List.replicate v true ++ [false], right) ::
                ([], temp) :: rest, [], false⟩ =
              ⟨38, p, 0, 0, ([],[]) :: ([], List.replicate v true ++ right) :: ([],[]) ::
                ([], mark) :: ([], false :: (List.replicate v true ++ right)) ::
                ([], temp) :: rest, [], false⟩ := by
          induction v generalizing right with
          | zero => simp [streamRun, stepFrozen, hlookup, header]
          | succ v ih =>
            have hcycle : streamRun M s 3
                ⟨35, p, 0, 0, ([],[]) :: (List.replicate (v+1) true, right) :: ([],[]) ::
                  ([], mark) :: (List.replicate (v+1) true ++ [false], right) ::
                  ([], temp) :: rest, [], false⟩ =
                ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, true :: right) :: ([],[]) ::
                  ([], mark) :: (List.replicate v true ++ [false], true :: right) ::
                  ([], temp) :: rest, [], false⟩ := by
              simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            rw [show 3*(v+1)+2 = 3+(3*v+2) by omega, hadd, hcycle, ih]
            simp [List.replicate_succ', List.append_assoc]
        simpa using aux v []
      let l := Nat.log2 (n+1)
      let bits := fixedBits l (n+1)
      let rest : List (Word × Word) := List.replicate k ([],[])
      have hlen : bits.length = l := by simp [bits, fixedBits]
      have hg : gamma n = (List.replicate l true ++ [false]) ++ bits := rfl
      have hpref : ∀ i, i < l+1 →
          s.program i = (List.replicate l true ++ [false])[i]? := by
        intro i hi
        have hi' : i < (List.replicate l true ++ [false]).length := by simpa using hi
        simpa only [hg, List.getElem?_append_left hi'] using
          hp i (by rw [hg, List.length_append]; omega)
      have hbits : ∀ i, i < bits.length → s.program (l+1+i) = bits[i]? := by
        intro i hi
        have hpre : (List.replicate l true ++ [false]).length = l+1 := by simp
        have := hp (l+1+i) (by rw [hg, List.length_append, hpre]; omega)
        have hpos : (List.replicate l true ++ [false]).length ≤ l+1+i := by
          rw [hpre]
          exact Nat.le_add_right _ _
        rw [hg, List.getElem?_append_right hpos, hpre, Nat.add_sub_cancel_left] at this
        exact this
      have hi : initialCfg M true =
          ⟨0, 0, 0, 0, ([],[]) :: ([],[]) :: ([],[]) :: ([],[]) ::
            ([],[]) :: ([],[]) :: rest, [], false⟩ := by
        simp [initialCfg, M, rest, List.replicate_add, List.replicate_succ]
      have hp_run := hprefix l 0 0 (([],[]) :: ([],[]) :: rest) (by simpa using hpref)
      simp only [Nat.add_zero, Nat.zero_add, List.replicate_zero] at hp_run
      have hinit : streamRun M s 3
          ⟨3, l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
            (List.replicate l true, []) :: ([],[]) :: ([],[]) :: rest, [], false⟩ =
          ⟨6, l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
            (List.replicate l true, []) :: ([false], []) ::
            ([], [false]) :: rest, [], false⟩ := by
        simp [streamRun, stepFrozen, hlookup, header]
      obtain ⟨_, a, ha, hrun⟩ := hloop bits 0 0 (l+1) (by omega) [] rest hbits
      have hval : (bits.foldl digit (0,0)).1 = n := hresult n
      have hexit : streamRun M s 2
          ⟨6, l+1+bits.length, 0, 0, ([],[]) :: (List.replicate n true, []) ::
            ([],[]) :: ([], List.replicate bits.length true) ::
            (List.replicate n true ++ [false], []) ::
            ([], false :: List.replicate (result n).2 true) :: rest, [], false⟩ =
          ⟨35, l+1+bits.length, 0, 0, ([],[]) :: (List.replicate n true, []) ::
            ([],[]) :: ([], false :: List.replicate bits.length true) ::
            (List.replicate n true ++ [false], []) ::
            ([], false :: List.replicate (result n).2 true) :: rest, [], false⟩ := by
        simp [streamRun, stepFrozen, hlookup, header]
      refine ⟨(3*l+1)+3+a+2+(3*n+2), ?_, ?_⟩
      · have hl := Nat.log2_le_self (n+1)
        rw [hval] at ha
        dsimp only [l]
        omega
      · change streamRun M s _ (initialCfg M true) = _
        rw [hadd ((3*l+1)+3+a+2) (3*n+2), hadd ((3*l+1)+3+a) 2,
          hadd ((3*l+1)+3) a, hadd (3*l+1) 3, hi, hp_run, hinit]
        simp only [List.replicate_zero, List.nil_append, List.append_nil, hval, hlen] at hrun
        simp only [hlen] at hexit
        rw [hrun, hexit, hrewind n 0 _ _ _ rest]
        simp [header, scratch, result, rest, hg, hlen, l, bits, List.cons_append]
        omega
  obtain ⟨header, K, scratch, C, hK, hC, hscratch, hheader⟩ := hloader
  let b := header.length
  let body : List StreamInstruction :=
    [.readWork 1 (b+5) (b+1), .program (b+2) (b+2) (b+3),
      .emit false (b+4), .emit true (b+4), .right 1 b, .halt]
  let M : StreamMachine := ⟨header ++ body, 0, 0, K⟩
  refine ⟨M, (fun n => (C+6)*(n+1)), ?_⟩
  intro n w hw s mode hp
  have hadd (a c : ℕ) (cfg : StreamCfg) :
      streamRun M s (a+c) cfg = streamRun M s c (streamRun M s a cfg) := by
    induction c with
    | zero => rfl
    | succ c ih => rw [Nat.add_succ, streamRun_succ, ih]; rfl
  have hlookup (j : ℕ) :
      M.table[b+j]?.getD .halt = body[j]?.getD .halt := by
    simp only [M, b, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have h0 := hlookup 0
  have h1 := hlookup 1
  have h2 := hlookup 2
  have h3 := hlookup 3
  have h4 := hlookup 4
  have h5 := hlookup 5
  simp only [body, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.add_zero] at h0 h1 h2 h3 h4 h5
  -- One marker cell permits exactly one program read and one output bit.
  have hcopy (todo out left : Word) (p : ℕ) (rest : List (Word × Word))
      (hprog : ∀ i, i < todo.length → s.program (p+i) = todo[i]?) :
      streamRun M s (4*todo.length+2)
        ⟨b, p, 0, 0, ([],[]) :: (left, List.replicate todo.length true) :: rest,
          out, false⟩ =
        ⟨b+5, p+todo.length, 0, 0,
          ([],[]) :: (List.replicate todo.length true ++ left, []) :: rest,
          out ++ todo, true⟩ := by
    induction todo generalizing out left p with
    | nil => simp [streamRun, stepFrozen, h0, h5]
    | cons bit todo ih =>
      have hp0 : s.program p = some bit := by
        simpa using hprog 0 (by simp)
      have htail : ∀ i, i < todo.length → s.program (p+1+i) = todo[i]? := by
        intro i hi
        simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ]
          using hprog (i+1) (by simp; omega)
      have hcycle : streamRun M s 4
          ⟨b, p, 0, 0, ([],[]) ::
            (left, List.replicate (bit :: todo).length true) :: rest, out, false⟩ =
          ⟨b, p+1, 0, 0, ([],[]) ::
            (true :: left, List.replicate todo.length true) :: rest,
            out ++ [bit], false⟩ := by
        cases bit <;>
          simp [streamRun, stepFrozen, h0, h1, h2, h3, h4,
            hp0, streamBranch, List.replicate_succ]
      rw [show 4*(bit :: todo).length+2 = 4+(4*todo.length+2) by simp; omega,
        hadd, hcycle, ih (out ++ [bit]) (true :: left) (p+1) htail]
      simp [List.replicate_succ', List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1 todo.length]
  have hh : ∀ i, i < (gamma w.length).length →
      s.program i = (gamma w.length)[i]? := by
    intro i hi
    have := hp i (by simp only [List.length_append]; omega)
    simpa only [List.getElem?_append_left hi] using this
  obtain ⟨a, ha, hea⟩ := hheader body 0 w.length s hh
  simp only [Nat.add_zero] at hea
  change streamRun M s a (initialCfg M true) = _ at hea
  have hd : ∀ i, i < w.length →
      s.program ((gamma w.length).length+i) = w[i]? := by
    intro i hi
    have := hp ((gamma w.length).length+i) (by
      simp only [List.length_append]; omega)
    simpa only [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] using this
  let rest : List (Word × Word) := ([],[]) :: scratch w.length
  have hmode : initialCfg M mode = initialCfg M true := by
    simp [initialCfg, M]
  have hfinish : streamRun M s (a+(4*w.length+2)) (initialCfg M mode) =
      ⟨b+5, (gamma w.length).length+w.length, 0, 0,
        ([],[]) :: (List.replicate w.length true, []) :: rest, w, true⟩ := by
    rw [hmode, hadd, hea]
    simpa only [List.replicate_zero, List.append_nil, List.nil_append,
      List.cons_append, rest, b] using
      hcopy w [] [] (gamma w.length).length rest hd
  have hbudget : a+(4*w.length+2) ≤ (C+6)*(n+1) := by
    have hCa := Nat.mul_le_mul_left C (show w.length+1 ≤ n+1 by omega)
    nlinarith
  have hfrozen (cfg : StreamCfg) (hc : cfg.stopped = true) (k : ℕ) :
      streamRun M s k cfg = cfg := by
    induction k with
    | zero => rfl
    | succ k ih => rw [streamRun_succ, ih]; simp [stepFrozen, hc]
  change (streamRun M s ((C+6)*(n+1)) (initialCfg M mode)).stopped = true ∧
    (streamRun M s ((C+6)*(n+1)) (initialCfg M mode)).output = w
  rw [show (C+6)*(n+1) = (a+(4*w.length+2)) +
    ((C+6)*(n+1)-(a+(4*w.length+2))) from (Nat.add_sub_of_le hbudget).symm,
    hadd, hfinish, hfrozen _ rfl]
  exact ⟨rfl, rfl⟩

/-- Decode only a gamma header to a unary ruler. The payload is not read, and
the first and third tapes are reserved, blank tapes for the continuation. -/
theorem close_helper_client_gamma_unary_loader :
    ∃ header : List StreamInstruction, ∃ K : ℕ,
      ∃ scratch : ℕ → List (Word × Word), ∃ C : ℕ,
      3 ≤ K ∧ 0 < C ∧ (∀ n, (scratch n).length + 3 = K) ∧
      ∀ (tail : List StreamInstruction) (k n : ℕ) (s : StreamInputs),
        (∀ i, i < (gamma n).length → s.program i = (gamma n)[i]?) →
        ∃ a : ℕ, a ≤ C * (n + 1) ∧
          streamRun ⟨header ++ tail, 0, 0, K + k⟩ s a
            (initialCfg ⟨header ++ tail, 0, 0, K + k⟩ true) =
          ⟨header.length, (gamma n).length, 0, 0,
            (([], []) :: ([], List.replicate n true) :: ([], []) :: scratch n) ++
              List.replicate k ([], []), [], false⟩ := by
  -- Tapes 0 and 2 stay blank. Tape 3 counts the prefix; tapes 4 and 5
  -- supply the rulers for doubling tape 1 without leaving a blank cell on it.
  let header : List StreamInstruction :=
    [.program 3 3 1, .writeWork 3 true 2, .right 3 0,
      .writeWork 4 false 4, .right 4 5, .writeWork 5 false 6,
      .left 3 7, .readWork 3 35 8, .right 5 9,
      .left 4 10, .readWork 4 14 11, .left 1 12,
      .writeWork 5 true 13, .right 5 9, .right 4 15,
      .left 5 16, .readWork 5 25 17,
      .writeWork 1 true 18, .right 1 19,
      .writeWork 1 true 20, .right 1 21,
      .writeWork 4 true 22, .right 4 23,
      .writeWork 4 true 24, .right 4 15,
      .program 26 26 30,
      .writeWork 1 true 27, .right 1 28,
      .writeWork 4 true 29, .right 4 6,
      .writeWork 1 true 31, .right 1 32,
      .writeWork 4 true 33, .right 4 26,
      .jump 35, .left 4 36, .readWork 4 38 37, .left 1 35]
  -- Store the decoded value minus one, so each digit updates v to 2*v+1+b.
  -- The second component records the previous ruler left on tape 5.
  let digit : ℕ × ℕ → Bool → ℕ × ℕ :=
    fun v b => (2*v.1+1+(if b then 1 else 0), v.1)
  let result (n : ℕ) :=
    (fixedBits (Nat.log2 (n+1)) (n+1)).foldl digit (0, 0)
  let scratch (n : ℕ) : List (Word × Word) :=
    [([], false :: List.replicate (Nat.log2 (n+1)) true),
      ([], false :: List.replicate n true),
      ([], false :: List.replicate (result n).2 true)]
  have hfold (w : Word) (v m : ℕ) :
      (w.foldl digit (v,m)).1+1 =
        2^w.length*(v+1)+bigValue w := by
    have hbinary (w : Word) (r : ℕ) :
        w.foldl (fun r b => 2*r + if b then 1 else 0) r =
          2^w.length*r+bigValue w := by
      induction w generalizing r with
      | nil => simp [bigValue]
      | cons b w ih =>
        simp only [List.foldl_cons, bigValue, List.length_cons,
          Nat.mul_zero, Nat.zero_add]
        rw [ih, ih, pow_succ]
        ring
    induction w generalizing v m with
    | nil => simp [bigValue]
    | cons b w ih =>
      simp only [List.foldl_cons, digit, List.length_cons,
        bigValue, Nat.mul_zero, Nat.zero_add]
      rw [ih, hbinary, pow_succ]
      ring
  have hresult (n : ℕ) : (result n).1 = n := by
    let l := Nat.log2 (n+1)
    let bits := fixedBits l (n+1)
    have hprefix (a : ℕ) (rest : Word) :
        (List.replicate a true ++ false :: rest).takeWhile id =
          List.replicate a true := by
      induction a with
      | zero => simp
      | succ a ih => simp [List.replicate_succ, ih]
    have hlen : bits.length = l := by simp [bits, fixedBits]
    have ht : (gamma n).takeWhile id = List.replicate l true := by
      simp [gamma, l, List.append_assoc]
    have hd : (gamma n).drop (l+1) = bits := by
      simp [gamma, l, bits, List.drop_append]
    have hcheck : l < (gamma n).length := by
      simp [gamma, l, fixedBits]
    have htake : bits.take l = bits := by rw [← hlen, List.take_length]
    have hdrop : bits.drop l = [] := by rw [← hlen, List.drop_length]
    have hg := gamma_roundtrip n []
    simp only [List.append_nil, parseGamma, ht, List.length_replicate, hd,
      hcheck, hlen, le_refl, and_self, ↓reduceIte, htake, hdrop] at hg
    change some (2^l+bigValue bits-1, ([] : Word)) = some (n, []) at hg
    have hnumber : 2^l+bigValue bits-1 = n := by
      simpa only [Option.some.injEq, Prod.mk.injEq, and_true] using hg
    have hv := hfold bits 0 0
    have hp : 0 < 2^l := by positivity
    dsimp only [result]
    change (bits.foldl digit (0,0)).1 = n
    rw [hlen] at hv
    simp only [Nat.zero_add, Nat.mul_one] at hv
    omega
  refine ⟨header, 6, scratch, 46, by omega, by omega, ?_, ?_⟩
  · intro n
    simp [scratch]
  · intro tail k n s hp
    let M : StreamMachine := ⟨header ++ tail, 0, 0, 6+k⟩
    have hadd (a c : ℕ) (cfg : StreamCfg) :
        streamRun M s (a+c) cfg = streamRun M s c (streamRun M s a cfg) := by
      induction c with
      | zero => rfl
      | succ c ih => rw [Nat.add_succ, streamRun_succ, ih]; rfl
    have hlookup (q : ℕ) (hq : q < 38) :
        M.table[q]?.getD .halt = header[q]?.getD .halt := by
      change (header ++ tail)[q]?.getD .halt = header[q]?.getD .halt
      rw [List.getElem?_append_left (by simpa [header] using hq)]
    have hprefix (l r p : ℕ) (rest : List (Word × Word))
        (hprog : ∀ i, i < l+1 →
          s.program (p+i) = (List.replicate l true ++ [false])[i]?) :
        streamRun M s (3*l+1)
          ⟨0, p, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
            (List.replicate r true, []) :: rest, [], false⟩ =
          ⟨3, p+l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
            (List.replicate (l+r) true, []) :: rest, [], false⟩ := by
      induction l generalizing r p with
      | zero =>
        have h0 : s.program p = some false := by simpa using hprog 0 (by omega)
        simp [streamRun, stepFrozen, hlookup, header, h0, streamBranch]
      | succ l ih =>
        have h0 : s.program p = some true := by
          simpa [List.replicate_succ] using hprog 0 (by omega)
        have htail : ∀ i, i < l+1 →
            s.program (p+1+i) = (List.replicate l true ++ [false])[i]? := by
          intro i hi
          simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 i]
            using hprog (i+1) (by omega)
        have hcycle : streamRun M s 3
            ⟨0, p, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
              (List.replicate r true, []) :: rest, [], false⟩ =
            ⟨0, p+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
              (List.replicate (r+1) true, []) :: rest, [], false⟩ := by
          simp [streamRun, stepFrozen, hlookup, header, h0, streamBranch,
            List.replicate_succ]
        rw [show 3*(l+1)+1 = 3+(3*l+1) by omega, hadd, hcycle,
          ih (r+1) (p+1) htail]
        simp [Nat.add_comm, Nat.add_left_comm]
    -- Rewind the accumulator while copying its ruler to tape 5.
    have hcollect (v m r p : ℕ) (hm : m ≤ v) (mark : Word)
        (rest : List (Word × Word)) :
        streamRun M s (5*v+2)
          ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
            (List.replicate r true, mark) ::
            (List.replicate v true ++ [false], []) ::
            ([false], List.replicate m true) :: rest, [], false⟩ =
          ⟨14, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
            (List.replicate r true, mark) ::
            ([], false :: List.replicate v true) ::
            (List.replicate v true ++ [false], []) :: rest, [], false⟩ := by
      have aux (v m : ℕ) (hm : m ≤ v) (left right temp : Word) :
          streamRun M s (5*v+2)
            ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true ++ left, right) ::
              ([],[]) :: (List.replicate r true, mark) ::
              (List.replicate v true ++ [false], right) ::
              (temp, List.replicate m true) :: rest, [], false⟩ =
            ⟨14, p, 0, 0, ([],[]) :: (left, List.replicate v true ++ right) ::
              ([],[]) :: (List.replicate r true, mark) ::
              ([], false :: (List.replicate v true ++ right)) ::
              (List.replicate v true ++ temp, []) :: rest, [], false⟩ := by
        induction v generalizing m left right temp with
        | zero =>
          have : m = 0 := by omega
          subst m
          simp [streamRun, stepFrozen, hlookup, header]
        | succ v ih =>
          have hcycle : streamRun M s 5
              ⟨9, p, 0, 0, ([],[]) ::
                (List.replicate (v+1) true ++ left, right) ::
                ([],[]) :: (List.replicate r true, mark) ::
                (List.replicate (v+1) true ++ [false], right) ::
                (temp, List.replicate m true) :: rest, [], false⟩ =
              ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true ++ left, true :: right) ::
                ([],[]) :: (List.replicate r true, mark) ::
                (List.replicate v true ++ [false], true :: right) ::
                (true :: temp, List.replicate (m-1) true) :: rest, [], false⟩ := by
            cases m <;>
              simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
          rw [show 5*(v+1)+2 = 5+(5*v+2) by omega, hadd, hcycle,
            ih (m-1) (by omega) left (true :: right) (true :: temp)]
          simp [List.replicate_succ', List.append_assoc]
      simpa using aux v m hm [] [] [false]
    -- Each tape-5 mark writes two accumulator cells and two tape-4 marks.
    have hdouble (v r p : ℕ) (mark : Word) (rest : List (Word × Word)) :
        streamRun M s (10*v+2)
          ⟨15, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
            (List.replicate r true, mark) ::
            ([false], List.replicate v true) ::
            (List.replicate v true ++ [false], []) :: rest, [], false⟩ =
          ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true, []) :: ([],[]) ::
            (List.replicate r true, mark) ::
            (List.replicate (2*v) true ++ [false], []) ::
            ([], false :: List.replicate v true) :: rest, [], false⟩ := by
      have aux (v m : ℕ) (hm : m ≤ 2*v) (left right : Word) :
          streamRun M s (10*v+2)
            ⟨15, p, 0, 0, ([],[]) :: (left, List.replicate m true) :: ([],[]) ::
              (List.replicate r true, mark) ::
              (left ++ [false], List.replicate m true) ::
              (List.replicate v true ++ [false], right) :: rest, [], false⟩ =
            ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true ++ left, []) ::
              ([],[]) :: (List.replicate r true, mark) ::
              (List.replicate (2*v) true ++ left ++ [false], []) ::
              ([], false :: (List.replicate v true ++ right)) :: rest, [], false⟩ := by
        induction v generalizing m left right with
        | zero =>
          have : m = 0 := by omega
          subst m
          simp [streamRun, stepFrozen, hlookup, header]
        | succ v ih =>
          have hcycle : streamRun M s 10
              ⟨15, p, 0, 0, ([],[]) :: (left, List.replicate m true) :: ([],[]) ::
                (List.replicate r true, mark) ::
                (left ++ [false], List.replicate m true) ::
                (List.replicate (v+1) true ++ [false], right) :: rest, [], false⟩ =
              ⟨15, p, 0, 0, ([],[]) ::
                (true :: true :: left, List.replicate (m-2) true) :: ([],[]) ::
                (List.replicate r true, mark) ::
                (true :: true :: (left ++ [false]), List.replicate (m-2) true) ::
                (List.replicate v true ++ [false], true :: right) :: rest, [], false⟩ := by
            cases m with
            | zero => simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
            | succ m => cases m <;>
                simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
          rw [show 10*(v+1)+2 = 10+(10*v+2) by omega, hadd, hcycle]
          simpa [List.replicate_succ', List.append_assoc,
            show 2*(v+1) = 2*v+2 by omega] using
            ih (m-2) (by omega) (true :: true :: left) (true :: right)
      simpa using aux v v (by omega) [] []
    -- Charge each cycle to the increase in v; these differences telescope.
    have hloop (bits : Word) (v m p : ℕ) (hm : m ≤ v) (mark : Word)
        (rest : List (Word × Word))
        (hprog : ∀ i, i < bits.length → s.program (p+i) = bits[i]?) :
        v ≤ (bits.foldl digit (v,m)).1 ∧
        ∃ a : ℕ, a ≤ 32*((bits.foldl digit (v,m)).1-v) ∧
          streamRun M s a
            ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              (List.replicate bits.length true, mark) ::
              (List.replicate v true ++ [false], []) ::
              ([], false :: List.replicate m true) :: rest, [], false⟩ =
            ⟨6, p+bits.length, 0, 0,
              ([],[]) :: (List.replicate (bits.foldl digit (v,m)).1 true, []) ::
              ([],[]) :: ([], List.replicate bits.length true ++ mark) ::
              (List.replicate (bits.foldl digit (v,m)).1 true ++ [false], []) ::
              ([], false :: List.replicate (bits.foldl digit (v,m)).2 true) :: rest,
              [], false⟩ := by
      induction bits generalizing v m p mark with
      | nil => simp [streamRun]
      | cons bit bits ih =>
        let v' := 2*v+1+(if bit then 1 else 0)
        have hp0 : s.program p = some bit := by simpa using hprog 0 (by simp)
        have htail : ∀ i, i < bits.length → s.program (p+1+i) = bits[i]? := by
          intro i hi
          simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ]
            using hprog (i+1) (by simp; omega)
        obtain ⟨hv, a, ha, hrun⟩ := ih v' v (p+1) (by dsimp [v']; omega)
          (true :: mark) htail
        have hstart : streamRun M s 3
            ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              (List.replicate (bit :: bits).length true, mark) ::
              (List.replicate v true ++ [false], []) ::
              ([], false :: List.replicate m true) :: rest, [], false⟩ =
            ⟨9, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              (List.replicate bits.length true, true :: mark) ::
              (List.replicate v true ++ [false], []) ::
              ([false], List.replicate m true) :: rest, [], false⟩ := by
          simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
        have hmiddle : streamRun M s 1
            ⟨14, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              (List.replicate bits.length true, true :: mark) ::
              ([], false :: List.replicate v true) ::
              (List.replicate v true ++ [false], []) :: rest, [], false⟩ =
            ⟨15, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
              (List.replicate bits.length true, true :: mark) ::
              ([false], List.replicate v true) ::
              (List.replicate v true ++ [false], []) :: rest, [], false⟩ := by
          simp [streamRun, stepFrozen, hlookup, header]
        have hbit : streamRun M s (5+4*(if bit then 1 else 0))
            ⟨25, p, 0, 0, ([],[]) :: (List.replicate (2*v) true, []) :: ([],[]) ::
              (List.replicate bits.length true, true :: mark) ::
              (List.replicate (2*v) true ++ [false], []) ::
              ([], false :: List.replicate v true) :: rest, [], false⟩ =
            ⟨6, p+1, 0, 0, ([],[]) :: (List.replicate v' true, []) :: ([],[]) ::
              (List.replicate bits.length true, true :: mark) ::
              (List.replicate v' true ++ [false], []) ::
              ([], false :: List.replicate v true) :: rest, [], false⟩ := by
          cases bit <;>
            simp [streamRun, stepFrozen, hlookup, header, hp0, streamBranch,
              v', List.replicate_succ]
        have htotal : 3+(5*v+2)+1+(10*v+2)+(5+4*(if bit then 1 else 0)) =
            15*v+13+4*(if bit then 1 else 0) := by ring
        have hcycle : streamRun M s (15*v+13+4*(if bit then 1 else 0))
            ⟨6, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
              (List.replicate (bit :: bits).length true, mark) ::
              (List.replicate v true ++ [false], []) ::
              ([], false :: List.replicate m true) :: rest, [], false⟩ =
            ⟨6, p+1, 0, 0, ([],[]) :: (List.replicate v' true, []) :: ([],[]) ::
              (List.replicate bits.length true, true :: mark) ::
              (List.replicate v' true ++ [false], []) ::
              ([], false :: List.replicate v true) :: rest, [], false⟩ := by
          rw [← htotal,
            hadd (3+(5*v+2)+1+(10*v+2)) (5+4*(if bit then 1 else 0)),
            hadd (3+(5*v+2)+1) (10*v+2), hadd (3+(5*v+2)) 1,
            hadd 3 (5*v+2), hstart,
            hcollect v m bits.length p hm (true :: mark) rest, hmiddle,
            hdouble v bits.length p (true :: mark) rest, hbit]
        have hdigit : digit (v,m) bit = (v',v) := rfl
        have hvnext : v' = 2*v+1+(if bit then 1 else 0) := rfl
        simp only [List.foldl_cons, hdigit]
        refine ⟨by omega,
          15*v+13+4*(if bit then 1 else 0)+a, ?_, ?_⟩
        · omega
        · rw [hadd, hcycle]
          simpa [List.foldl_cons, digit, v', List.replicate_succ',
            List.append_assoc, Nat.add_assoc, Nat.add_comm 1 bits.length] using hrun
    have hrewind (v r p : ℕ) (mark temp : Word) (rest : List (Word × Word)) :
        streamRun M s (3*v+2)
          ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, []) :: ([],[]) ::
            ([], mark) :: (List.replicate v true ++ [false], []) ::
            ([], temp) :: rest, [], false⟩ =
          ⟨38, p, 0, 0, ([],[]) :: ([], List.replicate v true) :: ([],[]) ::
            ([], mark) :: ([], false :: List.replicate v true) ::
            ([], temp) :: rest, [], false⟩ := by
      have aux (v : ℕ) (right : Word) :
          streamRun M s (3*v+2)
            ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, right) :: ([],[]) ::
              ([], mark) :: (List.replicate v true ++ [false], right) ::
              ([], temp) :: rest, [], false⟩ =
            ⟨38, p, 0, 0, ([],[]) :: ([], List.replicate v true ++ right) :: ([],[]) ::
              ([], mark) :: ([], false :: (List.replicate v true ++ right)) ::
              ([], temp) :: rest, [], false⟩ := by
        induction v generalizing right with
        | zero => simp [streamRun, stepFrozen, hlookup, header]
        | succ v ih =>
          have hcycle : streamRun M s 3
              ⟨35, p, 0, 0, ([],[]) :: (List.replicate (v+1) true, right) :: ([],[]) ::
                ([], mark) :: (List.replicate (v+1) true ++ [false], right) ::
                ([], temp) :: rest, [], false⟩ =
              ⟨35, p, 0, 0, ([],[]) :: (List.replicate v true, true :: right) :: ([],[]) ::
                ([], mark) :: (List.replicate v true ++ [false], true :: right) ::
                ([], temp) :: rest, [], false⟩ := by
            simp [streamRun, stepFrozen, hlookup, header, List.replicate_succ]
          rw [show 3*(v+1)+2 = 3+(3*v+2) by omega, hadd, hcycle, ih]
          simp [List.replicate_succ', List.append_assoc]
      simpa using aux v []
    let l := Nat.log2 (n+1)
    let bits := fixedBits l (n+1)
    let rest : List (Word × Word) := List.replicate k ([],[])
    have hlen : bits.length = l := by simp [bits, fixedBits]
    have hg : gamma n = (List.replicate l true ++ [false]) ++ bits := rfl
    have hpref : ∀ i, i < l+1 →
        s.program i = (List.replicate l true ++ [false])[i]? := by
      intro i hi
      have hi' : i < (List.replicate l true ++ [false]).length := by simpa using hi
      simpa only [hg, List.getElem?_append_left hi'] using
        hp i (by rw [hg, List.length_append]; omega)
    have hbits : ∀ i, i < bits.length → s.program (l+1+i) = bits[i]? := by
      intro i hi
      have hpre : (List.replicate l true ++ [false]).length = l+1 := by simp
      have := hp (l+1+i) (by rw [hg, List.length_append, hpre]; omega)
      have hpos : (List.replicate l true ++ [false]).length ≤ l+1+i := by
        rw [hpre]
        exact Nat.le_add_right _ _
      rw [hg, List.getElem?_append_right hpos, hpre, Nat.add_sub_cancel_left] at this
      exact this
    have hi : initialCfg M true =
        ⟨0, 0, 0, 0, ([],[]) :: ([],[]) :: ([],[]) :: ([],[]) ::
          ([],[]) :: ([],[]) :: rest, [], false⟩ := by
      simp [initialCfg, M, rest, List.replicate_add, List.replicate_succ]
    have hp_run := hprefix l 0 0 (([],[]) :: ([],[]) :: rest) (by simpa using hpref)
    simp only [Nat.add_zero, Nat.zero_add, List.replicate_zero] at hp_run
    have hinit : streamRun M s 3
        ⟨3, l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
          (List.replicate l true, []) :: ([],[]) :: ([],[]) :: rest, [], false⟩ =
        ⟨6, l+1, 0, 0, ([],[]) :: ([],[]) :: ([],[]) ::
          (List.replicate l true, []) :: ([false], []) ::
          ([], [false]) :: rest, [], false⟩ := by
      simp [streamRun, stepFrozen, hlookup, header]
    obtain ⟨_, a, ha, hrun⟩ := hloop bits 0 0 (l+1) (by omega) [] rest hbits
    have hval : (bits.foldl digit (0,0)).1 = n := hresult n
    have hexit : streamRun M s 2
        ⟨6, l+1+bits.length, 0, 0, ([],[]) :: (List.replicate n true, []) ::
          ([],[]) :: ([], List.replicate bits.length true) ::
          (List.replicate n true ++ [false], []) ::
          ([], false :: List.replicate (result n).2 true) :: rest, [], false⟩ =
        ⟨35, l+1+bits.length, 0, 0, ([],[]) :: (List.replicate n true, []) ::
          ([],[]) :: ([], false :: List.replicate bits.length true) ::
          (List.replicate n true ++ [false], []) ::
          ([], false :: List.replicate (result n).2 true) :: rest, [], false⟩ := by
      simp [streamRun, stepFrozen, hlookup, header]
    refine ⟨(3*l+1)+3+a+2+(3*n+2), ?_, ?_⟩
    · have hl := Nat.log2_le_self (n+1)
      rw [hval] at ha
      dsimp only [l]
      omega
    · change streamRun M s _ (initialCfg M true) = _
      rw [hadd ((3*l+1)+3+a+2) (3*n+2), hadd ((3*l+1)+3+a) 2,
        hadd ((3*l+1)+3) a, hadd (3*l+1) 3, hi, hp_run, hinit]
      simp only [List.replicate_zero, List.nil_append, List.append_nil, hval, hlen] at hrun
      simp only [hlen] at hexit
      rw [hrun, hexit, hrewind n 0 _ _ _ rest]
      simp [header, scratch, result, rest, hg, hlen, l, bits, List.cons_append]
      omega

/-- A gamma-frame loader, with a continuation appended to its control table.
The first two tapes hold the word and its unary end marker. Scratch tapes are
left in a word-dependent state; the continuation's tapes are untouched. -/
theorem close_helper_client_frame_loader :
    ∃ loader : List StreamInstruction, ∃ K : ℕ,
      ∃ scratch : Word → List (Word × Word), ∃ C : ℕ,
      2 ≤ K ∧ 0 < C ∧ (∀ d, (scratch d).length + 2 = K) ∧
      ∀ (tail : List StreamInstruction) (k : ℕ) (d : Word) (s : StreamInputs),
        (∀ i, i < (gamma d.length ++ d).length →
          s.program i = (gamma d.length ++ d)[i]?) →
        ∃ a : ℕ, a ≤ C * (d.length + 1) ∧
          streamRun ⟨loader ++ tail, 0, 0, K + k⟩ s a
            (initialCfg ⟨loader ++ tail, 0, 0, K + k⟩ true) =
          ⟨loader.length, (gamma d.length ++ d).length, 0, 0,
            (([], d) :: ([], List.replicate d.length true) :: scratch d) ++
              List.replicate k ([], []), [], false⟩ := by
  obtain ⟨header, K, scratch, C, hK, hC, hscratch, hheader⟩ :=
    close_helper_client_gamma_unary_loader
  let b := header.length
  let body : List StreamInstruction :=
    [.readWork 1 (b+9) (b+1), .program (b+2) (b+2) (b+4),
      .writeWork 0 false (b+3), .right 0 (b+6),
      .writeWork 0 true (b+5), .right 0 (b+6),
      .writeWork 2 true (b+7), .right 2 (b+8), .right 1 b,
      .left 2 (b+10), .readWork 2 (b+13) (b+11),
      .left 0 (b+12), .left 1 (b+9)]
  refine ⟨header ++ body, K,
    (fun d => ([], false :: List.replicate d.length true) :: scratch d.length),
    C+14, by omega, by omega, ?_, ?_⟩
  · intro d
    simp only [List.length_cons]
    have := hscratch d.length
    omega
  · intro tail k d s hp
    let M : StreamMachine := ⟨(header ++ body) ++ tail, 0, 0, K+k⟩
    have hadd (a c : ℕ) (cfg : StreamCfg) :
        streamRun M s (a+c) cfg = streamRun M s c (streamRun M s a cfg) := by
      induction c with
      | zero => rfl
      | succ c ih =>
        rw [Nat.add_succ, streamRun_succ, ih]
        rfl
    have hlookup (j : ℕ) (hj : j < body.length) :
        M.table[b+j]?.getD .halt = body[j]?.getD .halt := by
      simp only [M, List.append_assoc, b,
        List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hj]
    have h0 := hlookup 0 (by simp [body])
    have h1 := hlookup 1 (by simp [body])
    have h2 := hlookup 2 (by simp [body])
    have h3 := hlookup 3 (by simp [body])
    have h4 := hlookup 4 (by simp [body])
    have h5 := hlookup 5 (by simp [body])
    have h6 := hlookup 6 (by simp [body])
    have h7 := hlookup 7 (by simp [body])
    have h8 := hlookup 8 (by simp [body])
    have h9 := hlookup 9 (by simp [body])
    have h10 := hlookup 10 (by simp [body])
    have h11 := hlookup 11 (by simp [body])
    have h12 := hlookup 12 (by simp [body])
    simp only [body, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have hcopy (todo left : Word) (n p : ℕ) (rest : List (Word × Word))
        (hprog : ∀ i, i < todo.length → s.program (p+i) = todo[i]?) :
        streamRun M s (7*todo.length)
          ⟨b, p, 0, 0, (left, []) ::
            (List.replicate n true, List.replicate todo.length true) ::
            (List.replicate n true, []) :: rest, [], false⟩ =
          ⟨b, p+todo.length, 0, 0, (todo.reverse ++ left, []) ::
            (List.replicate (todo.length+n) true, []) ::
            (List.replicate (todo.length+n) true, []) :: rest, [], false⟩ := by
      induction todo generalizing left n p with
      | nil => simp [streamRun]
      | cons bit todo ih =>
        have hp0 : s.program p = some bit := by
          simpa using hprog 0 (by simp)
        have htail : ∀ i, i < todo.length → s.program (p+1+i) = todo[i]? := by
          intro i hi
          simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem?_cons_succ]
            using hprog (i+1) (by simp; omega)
        have hcycle : streamRun M s 7
            ⟨b, p, 0, 0, (left, []) ::
              (List.replicate n true, List.replicate (bit :: todo).length true) ::
              (List.replicate n true, []) :: rest, [], false⟩ =
            ⟨b, p+1, 0, 0, (bit :: left, []) ::
              (List.replicate (n+1) true, List.replicate todo.length true) ::
              (List.replicate (n+1) true, []) :: rest, [], false⟩ := by
          cases bit <;>
            simp [streamRun, stepFrozen, h0, h1, h2, h3, h4, h5, h6, h7, h8,
              hp0, streamBranch, List.replicate_succ]
        rw [show 7*(bit :: todo).length = 7+7*todo.length by simp; omega,
          hadd, hcycle, ih (bit :: left) (n+1) (p+1) htail]
        simp [List.reverse_cons, List.append_assoc,
          Nat.add_comm, Nat.add_left_comm]
    have hrewind (left right mark : Word) (p : ℕ) (rest : List (Word × Word)) :
        streamRun M s (4*left.length+2)
          ⟨b+9, p, 0, 0, (left, right) ::
            (List.replicate left.length true, mark) ::
            (List.replicate left.length true, mark) :: rest, [], false⟩ =
          ⟨b+13, p, 0, 0, ([], left.reverse ++ right) ::
            ([], List.replicate left.length true ++ mark) ::
            ([], false :: (List.replicate left.length true ++ mark)) :: rest,
            [], false⟩ := by
      induction left generalizing right mark with
      | nil => simp [streamRun, stepFrozen, h9, h10]
      | cons bit left ih =>
        have hcycle : streamRun M s 4
            ⟨b+9, p, 0, 0, (bit :: left, right) ::
              (List.replicate (bit :: left).length true, mark) ::
              (List.replicate (bit :: left).length true, mark) :: rest, [], false⟩ =
            ⟨b+9, p, 0, 0, (left, bit :: right) ::
              (List.replicate left.length true, true :: mark) ::
              (List.replicate left.length true, true :: mark) :: rest, [], false⟩ := by
          simp [streamRun, stepFrozen, h9, h10, h11, h12, List.replicate_succ]
        rw [show 4*(bit :: left).length+2 = 4+(4*left.length+2) by simp; omega,
          hadd, hcycle, ih (bit :: right) (true :: mark)]
        simp [List.reverse_cons, List.append_assoc, List.replicate_succ']
    have hh : ∀ i, i < (gamma d.length).length →
        s.program i = (gamma d.length)[i]? := by
      intro i hi
      have := hp i (by simp only [List.length_append]; omega)
      simpa only [List.getElem?_append_left hi] using this
    obtain ⟨a, ha, hea⟩ := hheader (body ++ tail) k d.length s hh
    rw [← List.append_assoc] at hea
    change streamRun M s a (initialCfg M true) = _ at hea
    have hd : ∀ i, i < d.length →
        s.program ((gamma d.length).length+i) = d[i]? := by
      intro i hi
      have := hp ((gamma d.length).length+i) (by
        simp only [List.length_append]; omega)
      simpa only [List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] using this
    let rest := scratch d.length ++ List.replicate k ([], [])
    have hc := hcopy d [] 0 (gamma d.length).length rest hd
    have hr := hrewind d.reverse [] [] ((gamma d.length).length+d.length) rest
    have hexit : streamRun M s 1
        ⟨b, (gamma d.length).length+d.length, 0, 0,
          (d.reverse, []) :: (List.replicate d.length true, []) ::
            (List.replicate d.length true, []) :: rest, [], false⟩ =
        ⟨b+9, (gamma d.length).length+d.length, 0, 0,
          (d.reverse, []) :: (List.replicate d.length true, []) ::
            (List.replicate d.length true, []) :: rest, [], false⟩ := by
      simp [streamRun, stepFrozen, h0]
    refine ⟨a+(7*d.length+1+(4*d.length+2)), ?_, ?_⟩
    · nlinarith
    · change streamRun M s _ (initialCfg M true) = _
      rw [hadd a _, hea, hadd (7*d.length+1) (4*d.length+2), hadd (7*d.length) 1]
      simp only [List.cons_append] at *
      simp only [List.replicate_zero, Nat.add_zero, List.append_nil] at hc
      rw [hc, hexit]
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil,
        List.length_append, body, List.length_cons, List.length_nil, rest, b,
        List.cons_append] using hr

/-- The local finite-control construction for a fixed machine. Initialization
loads only the framed description. Each virtual transition then takes a bounded
number of physical transitions; its coin is read from the program tail, while
its program instruction reads the buffered description. The encoding need only
represent configurations with the fixed source work-tape count. -/
theorem close_helper_client_guess_local (V : StreamMachine) :
    ∃ M : StreamMachine, ∃ encode : Word → StreamCfg → StreamCfg,
      ∃ B C : ℕ, 0 < B ∧ 0 < C ∧
      (∀ d c, (encode d c).output = c.output ∧
        (encode d c).stopped = c.stopped) ∧
      (∀ (d : Word) (s : StreamInputs),
        (∀ i, i < (gamma d.length ++ d).length →
          s.program i = (gamma d.length ++ d)[i]?) →
        ∃ a : ℕ, a ≤ C*(d.length+1) ∧
          streamRun M s a (initialCfg M true) = encode d (initialCfg V false)) ∧
      (∀ (d : Word) (s : StreamInputs) (c : StreamCfg),
        c.work.length = V.workTapes →
        ∃ b : ℕ, b ≤ B ∧
          streamRun M s b (encode d c) =
            encode d (stepFrozen V
              ⟨fun i => d[i]?, s.advice,
                fun i => (s.program ((gamma d.length ++ d).length+i)).getD false⟩ c)) := by
  obtain ⟨loader, K, scratch, C, hK, hC, hscratch, hload⟩ :=
    close_helper_client_frame_loader
  let base := loader.length + 1
  let address : ℕ → ℕ := fun q => base + 8 * min q V.table.length
  let micro : ℕ → StreamInstruction → ℕ → StreamInstruction := fun q i k =>
    match i, k with
    | .program e z o, 0 => .readWork 1 (address e) (base + 8*q + 1)
    | .program e z o, 1 => .readWork 0 (base + 8*q + 2) (base + 8*q + 4)
    | .program e z o, 2 => .right 0 (base + 8*q + 3)
    | .program e z o, 3 => .right 1 (address z)
    | .program e z o, 4 => .right 0 (base + 8*q + 5)
    | .program e z o, 5 => .right 1 (address o)
    | .halt, 0 => .halt
    | .jump j, 0 => .jump (address j)
    | .advice e z o, 0 => .advice (address e) (address z) (address o)
    | .coin z o, 0 => .program (address z) (address z) (address o)
    | .readWork t z o, 0 => .readWork (K+t) (address z) (address o)
    | .writeWork t b j, 0 => .writeWork (K+t) b (address j)
    | .left t j, 0 => .left (K+t) (address j)
    | .right t j, 0 => .right (K+t) (address j)
    | .emit b j, 0 => .emit b (address j)
    | _, _ => .halt
  let body : List StreamInstruction := List.ofFn
    (fun j : Fin (8*V.table.length+1) =>
      micro (j.val / 8) (V.table[j.val / 8]?.getD .halt) (j.val % 8))
  let M : StreamMachine :=
    ⟨loader ++ (.jump (address V.rStart) :: body), 0, 0, K+V.workTapes⟩
  let buffer : Word → ℕ → List (Word × Word) := fun d p =>
    ((d.take p).reverse, d.drop p) ::
      (List.replicate (min p d.length) true,
        List.replicate (d.length-p) true) :: scratch d
  let encode : Word → StreamCfg → StreamCfg := fun d c =>
    ⟨address c.state, (gamma d.length ++ d).length + c.coinCursor,
      c.adviceCursor, 0, buffer d c.programCursor ++ c.work,
      c.output, c.stopped⟩
  have hbuffer (d : Word) (p : ℕ) : (buffer d p).length = K := by
    simp only [buffer, List.length_cons]
    have := hscratch d
    omega
  have hlookup (q k : ℕ) (hk : k < 8)
      (hq : 8*q+k < 8*V.table.length+1) :
      M.table[base+8*q+k]?.getD .halt =
        micro q (V.table[q]?.getD .halt) k := by
    have hpre : loader.length ≤ base+8*q+k := by dsimp [base]; omega
    have hpos : base+8*q+k-loader.length = (8*q+k)+1 := by
      dsimp [base]; omega
    have hdiv : (8*q+k)/8 = q := by omega
    have hmod : (8*q+k)%8 = k := by omega
    simp only [M, List.getElem?_append_right hpre, hpos,
      List.getElem?_cons_succ, body, List.getElem?_ofFn, hq, ↓reduceDIte,
      hdiv, hmod, Option.getD_some]
  have hsource (q : ℕ) :
      V.table[min q V.table.length]?.getD .halt = V.table[q]?.getD .halt := by
    by_cases hq : q < V.table.length
    · rw [Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega)]
      simp [List.getElem?_eq_none (by omega : V.table.length ≤ q)]
  have hentry (q : ℕ) : M.table[address q]?.getD .halt =
      micro (min q V.table.length) (V.table[q]?.getD .halt) 0 := by
    simpa only [address, Nat.add_zero, hsource] using
      hlookup (min q V.table.length) 0 (by omega)
        (by have := Nat.min_le_right q V.table.length; omega)
  have hread (d : Word) (p t : ℕ) (work : List (Word × Word)) :
      (buffer d p ++ work)[K+t]? = work[t]? := by
    rw [List.getElem?_append_right (by rw [hbuffer]; omega), hbuffer,
      Nat.add_sub_cancel_left]
  have hset (d : Word) (p t : ℕ) (work : List (Word × Word)) (x : Word × Word) :
      (buffer d p ++ work).set (K+t) x = buffer d p ++ work.set t x := by
    rw [List.set_append_right _ _ (by rw [hbuffer]; omega), hbuffer,
      Nat.add_sub_cancel_left]
  have hbranch (x : Option Bool) (e z o : ℕ) :
      streamBranch x (address e) (address z) (address o) =
        address (streamBranch x e z o) := by
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  refine ⟨M, encode, 4, C+1, by omega, by omega, ?_, ?_, ?_⟩
  · intro d c
    exact ⟨rfl, rfl⟩
  · intro d s hp
    obtain ⟨a, ha, hea⟩ := hload (.jump (address V.rStart) :: body)
      V.workTapes d s hp
    change streamRun M s a (initialCfg M true) = _ at hea
    refine ⟨a+1, by nlinarith, ?_⟩
    rw [streamRun_succ, hea]
    have hnext : M.table[loader.length]? = some (.jump (address V.rStart)) := by
      simp [M]
    simp [stepFrozen, hnext, encode, initialCfg, buffer]
  · intro d s c hc
    by_cases hstop : c.stopped = true
    · refine ⟨0, by omega, ?_⟩
      simp [streamRun, stepFrozen, hstop]
    have hstop' : c.stopped = false := by cases h : c.stopped <;> simp_all
    cases hi : V.table[c.state]?.getD .halt with
    | halt =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro]
    | jump j =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro]
    | advice e z o =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro, hbranch]
    | coin z o =>
      refine ⟨1, by omega, ?_⟩
      have hb (x : Option Bool) :
          streamBranch x (address z) (address z) (address o) =
          address (if x.getD false then o else z) := by
        cases x with
        | none => rfl
        | some b => cases b <;> rfl
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro, hb,
        Nat.add_assoc]
    | readWork t z o =>
      refine ⟨1, by omega, ?_⟩
      simp only [streamRun, stepFrozen, List.length_append, hstop', Bool.false_eq_true,
        ↓reduceIte, hentry, hi, hread, List.headD_eq_head?_getD, StreamCfg.mk.injEq,
        and_self, and_true, encode, micro]
      split <;> rfl
    | writeWork t b j =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro, hread, hset]
    | left t j =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro, hread, hset]
    | right t j =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro, hread, hset]
    | emit b j =>
      refine ⟨1, by omega, ?_⟩
      simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro]
    | program e z o =>
      by_cases hp : c.programCursor < d.length
      · have hq : c.state < V.table.length := by
          by_contra hq
          have hn : V.table[c.state]? = none := List.getElem?_eq_none (by omega)
          simp [hn] at hi
        have hmin : min c.state V.table.length = c.state := Nat.min_eq_left (by omega)
        have hcode (k : ℕ) (hk : k < 8) :
            M.table[base+8*c.state+k]?.getD .halt = micro c.state (.program e z o) k := by
          simpa only [hi] using hlookup c.state k hk (by omega)
        have h1 := hcode 1 (by omega)
        have h2 := hcode 2 (by omega)
        have h3 := hcode 3 (by omega)
        have h4 := hcode 4 (by omega)
        have h5 := hcode 5 (by omega)
        let bit := d[c.programCursor]
        have hbit : d[c.programCursor]? = some bit := List.getElem?_eq_getElem hp
        have hdrop : d.drop c.programCursor = bit :: d.drop (c.programCursor+1) := by
          rw [List.drop_eq_getElem?_toList_append, hbit]
          rfl
        have hmark : List.replicate (d.length-c.programCursor) true =
            true :: List.replicate (d.length-(c.programCursor+1)) true := by
          rw [show d.length-c.programCursor = (d.length-(c.programCursor+1))+1 by omega]
          rfl
        have hminp : min c.programCursor d.length = c.programCursor :=
          Nat.min_eq_left (by omega)
        have hminp' : min (c.programCursor+1) d.length = c.programCursor+1 :=
          Nat.min_eq_left (by omega)
        refine ⟨4, by omega, ?_⟩
        cases hb : bit <;>
          simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro,
            hmin, h1, h2, h3, h4, h5, buffer, hdrop, hmark, hbit, hb,
            hminp, hminp', List.take_add_one, List.reverse_append,
            List.replicate_succ, streamBranch]
      · have hp' : d.length ≤ c.programCursor := by omega
        have hn : d[c.programCursor]? = none := List.getElem?_eq_none hp'
        have hbuf : buffer d (c.programCursor+1) = buffer d c.programCursor := by
          simp [buffer, List.take_of_length_le hp',
            List.take_of_length_le (show d.length ≤ c.programCursor+1 by omega),
            List.drop_eq_nil_iff.mpr hp',
            List.drop_eq_nil_iff.mpr (show d.length ≤ c.programCursor+1 by omega),
            Nat.min_eq_right hp', Nat.min_eq_right (show d.length ≤ c.programCursor+1 by omega),
            Nat.sub_eq_zero_of_le hp',
            Nat.sub_eq_zero_of_le (show d.length ≤ c.programCursor+1 by omega)]
        have hmark :
            (((buffer d c.programCursor ++ c.work)[1]?.getD ([], [])).2.head?).getD false =
              false := by
          simp [buffer, Nat.sub_eq_zero_of_le hp']
        refine ⟨1, by omega, ?_⟩
        simp [streamRun, stepFrozen, encode, hstop', hentry, hi, micro,
          hmark, hn, streamBranch, hbuf]

/-- A fixed source wrapper buffers the framed description and runs its machine.
Virtual coin instructions read the remaining program stream. The virtual time
is only a bound; it is not supplied to the wrapper as executable input. -/
theorem close_helper_client_guess_source (V : StreamMachine) :
    ∃ M : StreamMachine, ∃ A : ℕ, 0 < A ∧
      ∀ t (d z w : Word) (r : Bits t) (s : StreamInputs),
        (∀ i, i < (gamma d.length ++ d ++ List.ofFn r).length →
          s.program i = (gamma d.length ++ d ++ List.ofFn r)[i]?) →
        s.advice = z → (streamInterface V).rEval t d z r = some w →
        (streamRun M s (A*(t+d.length+z.length+1))
          (initialCfg M true)).stopped = true ∧
        (streamRun M s (A*(t+d.length+z.length+1))
          (initialCfg M true)).output = w := by
  obtain ⟨M, encode, B, C, hB, hC, hobs, hinit, hstep⟩ :=
    close_helper_client_guess_local V
  refine ⟨M, B+C, by omega, ?_⟩
  intro t d z w r s hp hz hr
  let frame := gamma d.length ++ d
  let coins : ℕ → Bool := fun i => (s.program (frame.length+i)).getD false
  let inputs : StreamInputs := ⟨fun i => d[i]?, z, coins⟩
  have hframe : ∀ i, i < frame.length → s.program i = frame[i]? := by
    intro i hi
    have h := hp i (by
      change i < (frame ++ List.ofFn r).length
      simp only [List.length_append]
      omega)
    change s.program i = (frame ++ List.ofFn r)[i]? at h
    simpa only [List.getElem?_append_left hi] using h
  have hcoins (i : ℕ) (hi : i < t) : coins i = seedStream r i := by
    have h := hp (frame.length+i) (by
      change frame.length+i < (frame ++ List.ofFn r).length
      simp only [List.length_append, List.length_ofFn]
      omega)
    change s.program (frame.length+i) =
      (frame ++ List.ofFn r)[frame.length+i]? at h
    simp only [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at h
    dsimp only [coins]
    rw [h]
    simp [seedStream, hi]
  have hcursor (n : ℕ) :
      (streamRun V ⟨fun i => d[i]?, z, seedStream r⟩ n
        (initialCfg V false)).coinCursor ≤ n := by
    have hgrowth (c : StreamCfg) :
        (stepFrozen V ⟨fun i => d[i]?, z, seedStream r⟩ c).coinCursor ≤
          c.coinCursor+1 := by
      unfold stepFrozen
      split
      · simp
      · cases V.table[c.state]?.getD .halt <;> simp
    induction n with
    | zero => simp [streamRun, initialCfg]
    | succ n ih =>
      rw [streamRun_succ]
      exact (hgrowth _).trans (Nat.add_le_add_right ih 1)
  have heq : streamRun V ⟨fun i => d[i]?, z, seedStream r⟩ t
      (initialCfg V false) = streamRun V inputs t (initialCfg V false) := by
    apply close_helper_decoder_consumed_prefix V d z t (seedStream r) coins
    intro i hi
    exact (hcoins i (hi.trans_le (hcursor t))).symm
  have hsuccess :
      (streamRun V inputs t (initialCfg V false)).stopped = true ∧
      (streamRun V inputs t (initialCfg V false)).output = w := by
    change (if (streamRun V ⟨fun i => d[i]?, z, seedStream r⟩ t
      (initialCfg V false)).stopped then some _ else none) = some w at hr
    rw [heq] at hr
    split at hr
    · exact ⟨by assumption, Option.some.inj hr⟩
    · cases hr
  have hwork (n : ℕ) :
      (streamRun V inputs n (initialCfg V false)).work.length = V.workTapes := by
    have hgrowth (c : StreamCfg) :
        (stepFrozen V inputs c).work.length = c.work.length := by
      unfold stepFrozen
      split
      · rfl
      · cases V.table[c.state]?.getD .halt <;> simp
    induction n with
    | zero => simp [streamRun, initialCfg]
    | succ n ih => rw [streamRun_succ, hgrowth, ih]
  have hadd (a b : ℕ) (c : StreamCfg) :
      streamRun M s (a+b) c = streamRun M s b (streamRun M s a c) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change stepFrozen M s (streamRun M s (a+b) c) = _
      rw [ih]
      rfl
  have htrace (n : ℕ) : ∃ steps : ℕ, steps ≤ B*n ∧
      streamRun M s steps (encode d (initialCfg V false)) =
        encode d (streamRun V inputs n (initialCfg V false)) := by
    induction n with
    | zero => exact ⟨0, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨a, ha, hea⟩ := ih
      obtain ⟨b, hb, heb⟩ := hstep d s
        (streamRun V inputs n (initialCfg V false)) (hwork n)
      have hinputs :
          (⟨fun i => d[i]?, s.advice,
            fun i => (s.program ((gamma d.length ++ d).length+i)).getD false⟩ :
              StreamInputs) = inputs := by
        dsimp only [inputs, coins, frame]
        rw [hz]
      rw [hinputs] at heb
      refine ⟨a+b, ?_, ?_⟩
      · simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add ha hb
      · rw [hadd, hea, heb, streamRun_succ]
  obtain ⟨a, ha, hea⟩ := hinit d s hframe
  obtain ⟨b, hb, heb⟩ := htrace t
  have hbound : a+b ≤ (B+C)*(t+d.length+z.length+1) := by
    calc
      a+b ≤ C*(d.length+1)+B*t := Nat.add_le_add ha hb
      _ ≤ (B+C)*(t+d.length+z.length+1) := by nlinarith
  have hboundary : streamRun M s (a+b) (initialCfg M true) =
      encode d (streamRun V inputs t (initialCfg V false)) := by
    rw [hadd, hea, heb]
  have hhalt : (encode d (streamRun V inputs t (initialCfg V false))).stopped = true :=
    (hobs _ _).2.trans hsuccess.1
  have hfreeze (k : ℕ) : streamRun M s k
      (encode d (streamRun V inputs t (initialCfg V false))) =
        encode d (streamRun V inputs t (initialCfg V false)) := by
    induction k with
    | zero => rfl
    | succ k ih => simp [streamRun, ih, stepFrozen, hhalt]
  have hfinal : streamRun M s ((B+C)*(t+d.length+z.length+1))
      (initialCfg M true) = encode d (streamRun V inputs t (initialCfg V false)) := by
    rw [← Nat.add_sub_of_le hbound, hadd, hboundary]
    exact hfreeze _
  rw [hfinal]
  exact ⟨hhalt, (hobs _ _).1.trans hsuccess.2⟩

/-- Initialized faithful traces compile a halted source in either entry mode.
The bound depends on source time and fixed initial configurations only. -/
theorem close_helper_client_halted_trace (V M : StreamMachine) (u : ℕ)
    (hready : StreamInterpreterReady V u) :
    ∃ header : Word, ∃ D : ℕ, 0 < D ∧
      ∀ (s : StreamInputs) (t T : ℕ) (mode : Bool), D*(t+1)^u ≤ T →
        (streamRun M s t (initialCfg M mode)).stopped = true →
        (streamRun V (compiledInputs header s) T (initialCfg V mode)).stopped = true ∧
        (streamRun V (compiledInputs header s) T (initialCfg V mode)).output =
          (streamRun M s t (initialCfg M mode)).output := by
  obtain ⟨F, B, C, hB, hC, _, htime, hinit⟩ := hready M
  let k := max (cfgSize (initialCfg M false)) (cfgSize (initialCfg M true))
  let D := (B+C)*k^u
  have hk : 1 ≤ k := by
    have h := le_max_left (cfgSize (initialCfg M false))
      (cfgSize (initialCfg M true))
    have hpos : 1 ≤ cfgSize (initialCfg M false) := by simp [cfgSize]
    exact hpos.trans h
  have hkm (mode : Bool) : cfgSize (initialCfg M mode) ≤ k := by
    cases mode
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨F.header, D, Nat.mul_pos (by omega) (pow_pos (by omega) _), ?_⟩
  intro s t T mode hT hstop
  obtain ⟨a, ha, hea⟩ := hinit s mode
  obtain ⟨b, hb, heb⟩ := htime s t (initialCfg M mode) (F.initial_valid mode)
  have hbase : t+cfgSize (initialCfg M mode) ≤ k*(t+1) := by
    have := hkm mode
    nlinarith
  have ha' : a ≤ C*(k*(t+1))^u := ha.trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by nlinarith [hkm mode]) u))
  have hb' : b ≤ B*(k*(t+1))^u := hb.trans
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hbase u))
  have hab : a+b ≤ T := by
    calc
      a+b ≤ C*(k*(t+1))^u+B*(k*(t+1))^u := Nat.add_le_add ha' hb'
      _ = D*(t+1)^u := by dsimp [D]; rw [mul_pow]; ring
      _ ≤ T := hT
  have hadd (x y : ℕ) (c : StreamCfg) :
      streamRun V (compiledInputs F.header s) (x+y) c =
        streamRun V (compiledInputs F.header s) y
          (streamRun V (compiledInputs F.header s) x c) := by
    induction y with
    | zero => rfl
    | succ y ih =>
      change stepFrozen V (compiledInputs F.header s)
        (streamRun V (compiledInputs F.header s) (x+y) c) = _
      rw [ih]
      rfl
  have hvalid (n : ℕ) : F.valid (streamRun M s n (initialCfg M mode)) := by
    induction n with
    | zero => exact F.initial_valid mode
    | succ n ih => exact F.step_valid s _ ih
  have hboundary : streamRun V (compiledInputs F.header s) (a+b)
      (initialCfg V mode) = F.encode (streamRun M s t (initialCfg M mode)) := by
    rw [hadd, hea, heb]
  have hhalt : (F.encode (streamRun M s t (initialCfg M mode))).stopped = true :=
    (F.halt_eq _ (hvalid t)).trans hstop
  have hfreeze (j : ℕ) : streamRun V (compiledInputs F.header s) j
      (F.encode (streamRun M s t (initialCfg M mode))) =
      F.encode (streamRun M s t (initialCfg M mode)) := by
    induction j with
    | zero => rfl
    | succ j ih => simp [streamRun, ih, stepFrozen, hhalt]
  have hfinal : streamRun V (compiledInputs F.header s) T (initialCfg V mode) =
      F.encode (streamRun M s t (initialCfg M mode)) := by
    rw [← Nat.add_sub_of_le hab, hadd, hboundary]
    exact hfreeze _
  rw [hfinal]
  exact ⟨hhalt, F.output_eq _ (hvalid t)⟩

/-- A finite random-program prefix supplies the compiler header and the source
payload. Shifting the program stream consumes no private randomness. -/
theorem close_helper_client_prefix (header payload z : Word) (T : ℕ) (R : Bits T)
    (hp : HasWordPrefix (header ++ payload) R) :
    compiledInputs header
        ⟨fun i => some (seedStream R (header.length+i)), z, fun _ => false⟩ =
      ⟨fun i => some (seedStream R i), z, fun _ => false⟩ ∧
    ∀ i, i < payload.length →
      some (seedStream R (header.length+i)) = payload[i]? := by
  have hfit : (header ++ payload).length ≤ T := by
    have hlen := congrArg List.length hp
    simp only [List.length_take, List.length_ofFn] at hlen
    omega
  have hpoint (i : ℕ) (hi : i < (header ++ payload).length) :
      some (seedStream R i) = (header ++ payload)[i]? := by
    have hI : i < T := hi.trans_le hfit
    have hget := congrArg (fun w : Word => w[i]?) hp
    rw [List.getElem?_take_of_lt hi] at hget
    simpa only [List.getElem?_ofFn, dite_eq_left hI, seedStream] using hget
  constructor
  · unfold compiledInputs
    congr 1
    funext i
    by_cases hi : i < header.length
    · simp only [hi, ↓reduceIte]
      simpa only [List.getElem?_append_left hi] using
        (hpoint i (by simp only [List.length_append]; omega)).symm
    · simp [hi, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
  · intro i hi
    have h := hpoint (header.length+i) (by simp only [List.length_append]; omega)
    simpa only [List.getElem?_append_right (by omega : header.length ≤ header.length+i),
      Nat.add_sub_cancel_left] using h

/-- A ready stream interpreter with a compiler yields rejection settings of simulation
degree `u` with literal execution, the wrapper law, and a correct decoder header. -/
theorem settings_for_clients (V decoder : StreamMachine) (u : ℕ)
    (hready : StreamInterpreterReady V u)
    (hcompiler : streamCompilerGoal (streamInterface V) u) :
    ∃ s : HNRejectionSettings, s.simulationDegree = u ∧
      (∀ n, literalLength s n ≤ s.literalSlope * n + s.literalOffset ∧
        literalLength s n ≤ s.literalTime n) ∧
      0 < s.wrapperCoefficient ∧ literalExecutionGoal (streamInterface V) s ∧
      (∀ t T d z w (r : Bits t) (R : Bits T), wrapperTime s t d z ≤ T →
        HasWordPrefix (s.wrapperHeader++gamma d.length++d++List.ofFn r) R →
        (streamInterface V).rEval t d z r = some w → (streamInterface V).qEval T z R = w) ∧
      DecoderHeaderCorrect V decoder s := by
  obtain ⟨literal, clock, hliteral⟩ := close_helper_client_literal_source
  obtain ⟨lh, LD, hLD, hLtrace⟩ := close_helper_client_halted_trace V literal u hready
  obtain ⟨guess, A, hA, hguess⟩ := close_helper_client_guess_source V
  obtain ⟨gh, GD, hGD, hGtrace⟩ := close_helper_client_halted_trace V guess u hready
  obtain ⟨dh, DB, hDB, hdecoder⟩ := hcompiler decoder
  let C := GD*(A+1)^u
  let s : HNRejectionSettings :=
    { literalSlope := 3
      literalOffset := lh.length+1
      literalTime := fun n => max (lh.length+n+E n) (LD*(clock n+1)^u)
      literalHeader := lh.length
      decoderHeader := dh
      wrapperHeader := gh
      simulationDegree := u
      wrapperCoefficient := C }
  refine ⟨s, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hlog : Nat.log2 (n+1) ≤ n := by
      have h := Nat.log_lt_self 2 (Nat.succ_ne_zero n)
      rw [← Nat.log2_eq_log_two] at h
      exact Nat.le_of_lt_succ h
    constructor
    · dsimp [s, literalLength, E]
      omega
    · exact le_max_left _ _
  · exact Nat.mul_pos hGD (pow_pos (by omega) _)
  · intro n w hw
    let payload := gamma w.length ++ w
    let p := lh ++ payload
    have hp : p.length ≤ literalLength s n := by
      have hlog : Nat.log2 (w.length+1) ≤ Nat.log2 (n+1) := by
        apply (Nat.le_log2 (Nat.succ_ne_zero _)).2
        exact (Nat.log2_self_le (Nat.succ_ne_zero _)).trans (by omega)
      simp only [p, payload, List.length_append, gamma_length, literalLength]
      dsimp [s]
      unfold E
      omega
    refine ⟨p, p, hp, hp, ?_⟩
    intro T hT z
    have hclock : LD*(clock n+1)^u ≤ T := (le_max_right _ _).trans hT
    constructor
    · intro R hprefix
      let inputs : StreamInputs :=
        ⟨fun i => some (seedStream R (lh.length+i)), z, fun _ => false⟩
      obtain ⟨hlink, hframe⟩ := close_helper_client_prefix lh payload z T R hprefix
      obtain ⟨hstop, hout⟩ := hliteral n w hw inputs true hframe
      have hcompiled := hLtrace inputs (clock n) T true hclock hstop
      change (streamRun V _ T (initialCfg V true)).output = w
      rw [← hlink]
      exact hcompiled.2.trans hout
    · intro R
      let inputs : StreamInputs := ⟨fun i => payload[i]?, z, seedStream R⟩
      obtain ⟨hstop, hout⟩ := hliteral n w hw inputs false (fun _ _ => rfl)
      have hcompiled := hLtrace inputs (clock n) T false hclock hstop
      have hlink : compiledInputs lh inputs =
          ⟨fun i => p[i]?, z, seedStream R⟩ := by
        unfold compiledInputs
        dsimp [inputs, p]
        congr 1
        funext i
        by_cases hi : i < lh.length
        · simp [hi, List.getElem?_append_left hi]
        · simp [hi, List.getElem?_append_right (Nat.le_of_not_gt hi)]
      change (if (streamRun V _ T (initialCfg V false)).stopped then
        some (streamRun V _ T (initialCfg V false)).output else none) = some w
      rw [← hlink, hcompiled.1, hcompiled.2, hout]
      rfl
  · intro t T d z w r R hT hp hr
    let N := t+d.length+z.length+1
    let payload := gamma d.length ++ d ++ List.ofFn r
    let inputs : StreamInputs :=
      ⟨fun i => some (seedStream R (gh.length+i)), z, fun _ => false⟩
    have hprefix : HasWordPrefix (gh ++ payload) R := by
      simpa only [s, payload, List.append_assoc] using hp
    obtain ⟨hlink, hframe⟩ := close_helper_client_prefix gh payload z T R hprefix
    obtain ⟨hstop, hout⟩ := hguess t d z w r inputs hframe rfl hr
    have hN : 1 ≤ N := by dsimp [N]; omega
    have hbase : A*N+1 ≤ (A+1)*N := by nlinarith
    have hclock : GD*(A*N+1)^u ≤ T := by
      calc
        GD*(A*N+1)^u ≤ GD*((A+1)*N)^u :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase u)
        _ = C*N^u := by dsimp [C]; rw [mul_pow]; ring
        _ ≤ wrapperTime s t d z := le_max_left _ _
        _ ≤ T := hT
    have hcompiled := hGtrace inputs (A*N) T true hclock hstop
    change (streamRun V _ T (initialCfg V true)).output = w
    rw [← hlink]
    exact hcompiled.2.trans hout
  · exact ⟨DB, hDB, hdecoder⟩

/-- If a stream machine outputs `w` on the seed `r`, it outputs `w` on every extension `R`
of `r` with a longer time bound. -/
theorem seed_extension_persistence (M : StreamMachine) (t T : ℕ) (d z : Word) (r : Bits t)
    (R : Bits T) (w : Word) (ht : t ≤ T) (hext : SeedExtends r R)
    (hr : (streamInterface M).rEval t d z r = some w)
    (h_run_eq_of_stream_prefix_eq : ∀ (M : StreamMachine) (s s' : StreamInputs) (t : ℕ)
      (mode : Bool) (_h : AgreeFirst (t + 1) s s'),
    streamRun M s t (initialCfg M mode) = streamRun M s' t (initialCfg M mode)) :
    (streamInterface M).rEval T d z R = some w := by
  let s : StreamInputs := ⟨fun i => d[i]?, z, seedStream r⟩
  let s' : StreamInputs := ⟨fun i => d[i]?, z, seedStream R⟩
  have hagree : AgreeFirst t s s' := by
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro i hi
    have hI : i < T := lt_of_lt_of_le hi ht
    change seedStream r i = seedStream R i
    simpa only [seedStream, dite_eq_left hi, dite_eq_left hI] using hext i hi hI
  have hcursor (n : ℕ) :
      (streamRun M s n (initialCfg M false)).coinCursor ≤ n := by
    have hstep (c : StreamCfg) :
        (stepFrozen M s c).coinCursor ≤ c.coinCursor + 1 := by
      unfold stepFrozen
      split
      · simp
      · cases (M.table[c.state]?.getD .halt) <;> simp
    induction n with
    | zero => simp [streamRun, initialCfg]
    | succ n ih =>
      rw [streamRun_succ]
      exact (hstep _).trans (Nat.add_le_add_right ih 1)
  have hlocal (c : StreamCfg) (hc : c.coinCursor < t) :
      stepFrozen M s c = stepFrozen M s' c := by
    have hcoin : seedStream r c.coinCursor = seedStream R c.coinCursor :=
      hagree.2.2 c.coinCursor hc
    unfold stepFrozen
    split
    · rfl
    · cases (M.table[c.state]?.getD .halt) <;> simp [s, s', hcoin]
  have heq : streamRun M s t (initialCfg M false) =
      streamRun M s' t (initialCfg M false) := by
    cases t with
    | zero => rfl
    | succ n =>
      have hpre := h_run_eq_of_stream_prefix_eq M s s' n false hagree
      rw [streamRun_succ, streamRun_succ, ← hpre]
      exact hlocal _ (Nat.lt_succ_of_le (hcursor n))
  change (if (streamRun M s t (initialCfg M false)).stopped then
    some (streamRun M s t (initialCfg M false)).output else none) = some w at hr
  have hsuccess : (streamRun M s t (initialCfg M false)).stopped = true ∧
      (streamRun M s t (initialCfg M false)).output = w := by
    split at hr
    · exact ⟨‹_ = true›, Option.some.inj hr⟩
    · cases hr
  have hfreeze (k : ℕ) : streamRun M s' (t+k) (initialCfg M false) =
      streamRun M s t (initialCfg M false) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using heq.symm
    | succ k ih =>
      rw [Nat.add_succ, streamRun_succ, ih]
      simp [stepFrozen, hsuccess.1]
  have hfinal : streamRun M s' T (initialCfg M false) =
      streamRun M s t (initialCfg M false) := by
    simpa only [Nat.add_sub_of_le ht] using hfreeze (T-t)
  change (if (streamRun M s' T (initialCfg M false)).stopped then
    some (streamRun M s' T (initialCfg M false)).output else none) = some w
  rw [hfinal, hsuccess.1, hsuccess.2]
  rfl

/-- Compiling the generic decoder: a source-level polynomial runtime for `decoder` gives a
`DecoderRuntime` for the settings `s`, for every polynomial-time predictor. -/
theorem compile_uniform_decoder (V decoder : StreamMachine) (s : HNRejectionSettings)
    (hdegree : 1 ≤ s.simulationDegree) (hheader : DecoderHeaderCorrect V decoder s)
    (hsource : ∀ L : Predictor (streamInterface V), PolynomialClock L.clock →
      ∃ D e, SourceDecoderRuntime V decoder L D e)
    (h_uniform_prefix_probability : ∀ (b t : ℕ) (h : b ≤ t) (event : Bits b → Prop),
    coinProbability t (fun r => event (takeBits h r)) = coinProbability b event) :
    ∀ L : Predictor (streamInterface V), PolynomialClock L.clock →
      ∃ D e, DecoderRuntime s L D e := by
  obtain ⟨B, hB, hcompile⟩ := hheader
  intro L hPPT
  obtain ⟨D, e, hD, he, hsourceRun⟩ := hsource L hPPT
  let K := D + (gamma L.program.length).length + L.program.length + 1002
  refine ⟨B*K^s.simulationDegree, (e+2)*s.simulationDegree,
    by dsimp [K]; positivity,
    by simpa only [one_mul] using Nat.mul_le_mul (show 1 ≤ e+2 by omega) hdegree, ?_⟩
  intro n a code z hn ha hcode
  let N := z.length+n+2^a+2
  let t := D*N^e
  let payload := gamma L.program.length++L.program++code
  have hpower : 0 < (2 : ℕ)^a := pow_pos (by decide) _
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hnN : n ≤ N := by dsimp [N]; omega
  have hzN : z.length ≤ N := by dsimp [N]; omega
  have hpN : 2^a ≤ N := by dsimp [N]; omega
  have haN : a ≤ N := Nat.lt_two_pow_self.le.trans hpN
  have hM := (close_helper_padding_params n a N hn hN hnN hpN).1
  have hcodeN := close_helper_padding_code n a N code hN hnN haN hM hcode
  have hNpow : N ≤ N^(e+2) := Nat.le_pow (by omega)
  have h1pow : 1 ≤ N^(e+2) := hN.trans hNpow
  have htbound : t ≤ D*N^(e+2) :=
    Nat.mul_le_mul_left D (Nat.pow_le_pow_right hN (by omega))
  have hcodebound : code.length ≤ 1000*N^(e+2) :=
    hcodeN.trans (Nat.mul_le_mul_left 1000
      (Nat.pow_le_pow_right hN (by omega)))
  have hgammabound : (gamma L.program.length).length ≤
      (gamma L.program.length).length*N^(e+2) := by
    simpa only [mul_one] using
      Nat.mul_le_mul_left (gamma L.program.length).length h1pow
  have hprogrambound : L.program.length ≤ L.program.length*N^(e+2) := by
    simpa only [mul_one] using Nat.mul_le_mul_left L.program.length h1pow
  have hbase : t+payload.length+z.length+1 ≤ K*N^(e+2) := by
    dsimp only [payload]
    simp only [List.length_append]
    calc
      _ ≤ D*N^(e+2)+(gamma L.program.length).length*N^(e+2)+
          L.program.length*N^(e+2)+1000*N^(e+2)+N^(e+2)+N^(e+2) := by
        exact Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add htbound
              (Nat.add_le_add (Nat.add_le_add hgammabound hprogrambound) hcodebound))
            (hzN.trans hNpow)) h1pow |>.trans (by omega)
      _ = K*N^(e+2) := by dsimp [K]; ring
  have hsimulation : B*(t+payload.length+z.length+1)^s.simulationDegree ≤
      (B*K^s.simulationDegree)*N^((e+2)*s.simulationDegree) := by
    calc
      _ ≤ B*(K*N^(e+2))^s.simulationDegree :=
        Nat.mul_le_mul_left B (Nat.pow_le_pow_left hbase s.simulationDegree)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have hfit : t ≤ (B*K^s.simulationDegree)*N^((e+2)*s.simulationDegree) := by
    calc
      t ≤ t+payload.length+z.length+1 := by omega
      _ ≤ (t+payload.length+z.length+1)^s.simulationDegree := Nat.le_pow hdegree
      _ ≤ B*(t+payload.length+z.length+1)^s.simulationDegree := by
        simpa only [one_mul] using Nat.mul_le_mul_right
          ((t+payload.length+z.length+1)^s.simulationDegree) (show 1 ≤ B by omega)
      _ ≤ _ := hsimulation
  obtain ⟨hcoins, hrun⟩ := hsourceRun n a code z hn ha hcode
  refine ⟨hcoins.trans hfit, ?_⟩
  intro T hT
  have htT : t ≤ T := hfit.trans hT
  obtain ⟨htotal, hlaw⟩ := hrun t (le_refl _)
  have heval (R : Bits T) :
      (streamInterface V).rEval T (compiledDecoder s L code) z R =
        (streamInterface decoder).rEval t payload z (takeBits htT R) := by
    obtain ⟨w, hw⟩ := htotal (takeBits htT R)
    rw [hw]
    have hext : SeedExtends (takeBits htT R) R := by
      intro i hi hI
      rfl
    simpa only [compiledDecoder, payload, List.append_assoc] using
      hcompile t payload z w T (takeBits htT R) R (hsimulation.trans hT) hext hw
  constructor
  · intro R
    obtain ⟨w, hw⟩ := htotal (takeBits htT R)
    exact ⟨w, (heval R).trans hw⟩
  · intro w
    unfold programSuccess
    simp_rw [heval]
    rw [h_uniform_prefix_probability t T htT
      (fun r => (streamInterface decoder).rEval t payload z r = some w)]
    exact hlaw w

/-- Compiling the rejection observer: for all `n, c, k` there is a polynomial-time
predictor on `U` whose one-probability is that of the rejection sampler. -/
theorem compile_rejection (V observer : StreamMachine) (s : HNRejectionSettings)
    (hcompiler : streamCompilerGoal (streamInterface V) s.simulationDegree)
    (hsource : SourceRejectionReady V observer) (hdegree : 1 ≤ s.simulationDegree)
    (h_uniform_prefix_probability : ∀ (b t : ℕ) (h : b ≤ t) (event : Bits b → Prop),
    coinProbability t (fun r => event (takeBits h r)) = coinProbability b event) :
    ∀ n c k, 0 < n → ∃ L : Predictor (streamInterface V), PolynomialClock L.clock ∧
      ∀ h, L.oneProbability h = hnRejectionOneProbability (streamInterface V) s n c k h := by
  classical
  intro n c k hn
  obtain ⟨program, clock, hclock, htotal, hlaw⟩ := hsource s n c k hn
  obtain ⟨header, B, hB, hcompile⟩ := hcompiler observer
  let compiledClock (m : ℕ) := B*(clock m+program.length+m+1)^s.simulationDegree
  have hfit (m : ℕ) : clock m ≤ compiledClock m := by
    have hbase : clock m ≤ clock m+program.length+m+1 := by omega
    have hpow : clock m+program.length+m+1 ≤
        (clock m+program.length+m+1)^s.simulationDegree := Nat.le_pow (by omega)
    have hmul : (clock m+program.length+m+1)^s.simulationDegree ≤
        B*(clock m+program.length+m+1)^s.simulationDegree := by
      simpa using Nat.mul_le_mul_right
        ((clock m+program.length+m+1)^s.simulationDegree) (show 1 ≤ B by omega)
    exact hbase.trans (hpow.trans hmul)
  have heval (h : Word) (R : Bits (compiledClock h.length)) :
      (streamInterface V).rEval (compiledClock h.length) (header++program) h R =
        (streamInterface observer).rEval (clock h.length) program h
          (takeBits (hfit h.length) R) := by
    obtain ⟨bit, hbit⟩ := htotal h (takeBits (hfit h.length) R)
    have hext : SeedExtends (takeBits (hfit h.length) R) R := by
      intro i hi hI
      rfl
    rw [hbit]
    exact hcompile (clock h.length) program h [bit] (compiledClock h.length)
      (takeBits (hfit h.length) R) R (le_refl _) hext hbit
  let L : Predictor (streamInterface V) :=
    { program := header++program
      clock := compiledClock
      total := by
        intro h R
        obtain ⟨bit, hbit⟩ := htotal h (takeBits (hfit h.length) R)
        exact ⟨bit, (heval h R).trans hbit⟩ }
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨C, d, hC, hbound⟩ := hclock
    refine ⟨B*(C+program.length+1)^s.simulationDegree,
      (d+1)*s.simulationDegree, by positivity, ?_⟩
    intro m
    have hm : m+1 ≤ (m+1)^(d+1) := Nat.le_pow (by omega)
    have hlen : program.length ≤ program.length*(m+1)^(d+1) := by
      simpa using Nat.mul_le_mul_left program.length
        (Nat.one_le_pow (d+1) (m+1) (by omega))
    have ht : clock m ≤ C*(m+1)^(d+1) :=
      (hbound m).trans (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hbase : clock m+program.length+m+1 ≤
        (C+program.length+1)*(m+1)^(d+1) := by
      calc
        _ = clock m+program.length+(m+1) := by omega
        _ ≤ C*(m+1)^(d+1)+program.length*(m+1)^(d+1)+(m+1)^(d+1) :=
          Nat.add_le_add (Nat.add_le_add ht hlen) hm
        _ = (C+program.length+1)*(m+1)^(d+1) := by ring
    change compiledClock m ≤ _
    calc
      _ ≤ B*((C+program.length+1)*(m+1)^(d+1))^s.simulationDegree :=
        Nat.mul_le_mul_left B (Nat.pow_le_pow_left hbase s.simulationDegree)
      _ = B*(C+program.length+1)^s.simulationDegree*
          (m+1)^((d+1)*s.simulationDegree) := by rw [mul_pow, ← pow_mul]; ring
  · intro h
    change coinProbability (compiledClock h.length)
      (fun R => (streamInterface V).rEval (compiledClock h.length)
        (header++program) h R = some [true]) = _
    simp only [heval]
    rw [h_uniform_prefix_probability (clock h.length) (compiledClock h.length)
      (hfit h.length) (fun r =>
        (streamInterface observer).rEval (clock h.length) program h r = some [true])]
    exact hlaw h

/-- There is a machine interface `U` with settings that realise the Hirahara–Nanashima
machine requirements (`HNMachineRealization`). -/
theorem exists_realization :
    ∃ U settings, HNMachineRealization U settings := by
  obtain ⟨V,u,hu,hready⟩ := exists_stream_layout
  have hinit := stream_simulation_init V u hu hready
  have hc := compiler_of_traces V u hu hinit run_eq_of_stream_prefix_eq
  have hlaw := decoder_padded_law V gamma_roundtrip
  obtain ⟨decoder,hdecoder⟩ := generic_decoder_program V hlaw decoder_numeric_padding
  obtain ⟨observer,hobserver⟩ := generic_rejection_program V
  obtain ⟨s,hs,hbounds,hcoeff,hlit,hguess,hheader⟩ := settings_for_clients V decoder u hready hc
  have hdegree : 1 ≤ s.simulationDegree := by omega
  have hdec := compile_uniform_decoder V decoder s hdegree hheader hdecoder
    uniform_prefix_probability
  have hreject := compile_rejection V observer s (by simpa [streamCompilerGoal,hs] using hc)
    hobserver hdegree uniform_prefix_probability
  refine ⟨streamInterface V,s,?_⟩
  constructor
  · exact ⟨V,rfl⟩
  · exact hbounds
  · exact ⟨by omega,hcoeff⟩
  · intro t T d z r R w ht hext hr
    exact seed_extension_persistence V t T d z r R w ht hext hr run_eq_of_stream_prefix_eq
  · exact hlit
  · simpa [streamCompilerGoal,hs] using hc
  · exact hguess
  · exact hreject
  · exact hdec
  · intro t w z k hk
    have hne : ∃ b, RKBudget (streamInterface V) t w z b := ⟨k,hk⟩
    have hmin := (rkBudget_iff_min_le (streamInterface V) t w z k hne).mp hk
    exact ⟨(rkBudget_iff_min_le (streamInterface V) t w z _ hne).mpr (le_refl _),hmin⟩

/-- The conditional probability `nextOne μ z` of a one after the prefix `z` lies in `[0, 1]`. -/
theorem nextOne_mem_Icc {N : ℕ} (μ : FiniteLaw N) (z : Word) :
    nextOne μ z ∈ Set.Icc 0 1 := by
  classical
  have hnonneg (w : Word) : 0 ≤ prefixMass μ w := by
    unfold prefixMass
    apply Finset.sum_nonneg
    intro x hx
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  have hle : prefixMass μ (z ++ [true]) ≤ prefixMass μ z := by
    unfold prefixMass
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : (List.ofFn x).take (z ++ [true]).length = z ++ [true]
    · have hp : (List.ofFn x).take z.length = z := by
        have ht := congrArg (List.take z.length) h
        simpa only [List.take_take, List.length_append, List.length_singleton,
          Nat.min_eq_left (Nat.le_add_right z.length 1), List.take_left] using ht
      simp only [h, hp, ite_true, le_refl]
    · simp only [h, ite_false]
      split_ifs
      · exact μ.nonneg x
      · exact le_rfl
  exact ⟨div_nonneg (hnonneg (z ++ [true])) (hnonneg z),
    div_le_one_of_le₀ hle (hnonneg z)⟩

/-- An expectation restricted to a prefix of mass zero vanishes. -/
theorem nullPrefix_expectation_zero {N : ℕ} (μ : FiniteLaw N) (z : Word)
    (hz : prefixMass μ z = 0) (f : Bits N → ℝ) :
    expectation μ (fun x => if (List.ofFn x).take z.length = z then f x else 0) = 0 := by
  classical
  have hnonneg (x : Bits N) :
      0 ≤ if (List.ofFn x).take z.length = z then μ.mass x else 0 := by
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun x _ => hnonneg x)).mp hz
  unfold expectation
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hp : (List.ofFn x).take z.length = z
  · have hm : μ.mass x = 0 := by
      simpa only [hp, ite_true] using hzero x hx
    simp only [hp, ite_true, hm, zero_mul]
  · simp only [hp, ite_false, mul_zero]

/-- Concatenating the blocks of length `n` of a string `x` gives back `x`. -/
theorem concat_blocks {N : ℕ} (n : ℕ) (hn : 0 < n) (x : Bits N) :
    (List.ofFn (fun j : Fin (blockCount N n) => blockWord x n j.val)).flatten = List.ofFn x := by
  have hconcat (k : ℕ) :
      (List.ofFn (fun j : Fin k => blockWord x n j.val)).flatten =
        (List.ofFn x).take (k * n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ_last, List.flatten_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      rw [ih, blockWord, Nat.succ_mul, List.take_add]
  have hdiv : blockCount N n * n + (N + n - 1) % n = N + n - 1 := by
    simpa only [blockCount, Nat.mul_comm] using Nat.div_add_mod (N + n - 1) n
  have hmod := Nat.mod_lt (N + n - 1) hn
  have hcover : N ≤ blockCount N n * n := by omega
  rw [hconcat]
  exact List.take_of_length_le (by simpa only [List.length_ofFn] using hcover)

/-- The block lengths `min n (N - j * n)` of the division of `N` bits into blocks of size
`n` add up to `N`. -/
theorem blockLengths_sum (N n : ℕ) (hn : 0 < n) :
    ∑ j : Fin (blockCount N n), min n (N-j.val*n) = N := by
  have hsum (k : ℕ) :
      ∑ j ∈ Finset.range k, min n (N - j * n) = N - (N - k * n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul]
      omega
  have hdiv : blockCount N n * n + (N + n - 1) % n = N + n - 1 := by
    simpa only [blockCount, Nat.mul_comm] using Nat.div_add_mod (N + n - 1) n
  have hmod := Nat.mod_lt (N + n - 1) hn
  have hcover : N ≤ blockCount N n * n := by omega
  rw [Fin.sum_univ_eq_sum_range (fun j => min n (N - j * n)), hsum,
    Nat.sub_eq_zero_of_le hcover, Nat.sub_zero]

/-- Bit positions `i < N` correspond bijectively to pairs (block `i / n`, offset `i % n`). -/
theorem bit_block_bijection (N n : ℕ) (hn : 0 < n) :
    ∃ e : Fin N ≃ (j : Fin (blockCount N n)) × Fin (min n (N-j.val*n)),
      (∀ i, (e i).1.val = i.val/n ∧ (e i).2.val = i.val%n) ∧
      (∀ p, (e.symm p).val = p.1.val*n+p.2.val) := by
  let f : Fin N → (j : Fin (blockCount N n)) × Fin (min n (N-j.val*n)) :=
    fun i => ⟨⟨i.val / n, by
      unfold blockCount
      apply (Nat.lt_div_iff_mul_lt hn).2
      have hi := i.isLt
      have hmul := Nat.div_mul_le_self i.val n
      omega⟩, ⟨i.val % n, by
        change i.val % n < min n (N - i.val / n * n)
        apply lt_min (Nat.mod_lt i.val hn)
        have hi := i.isLt
        have hdiv : i.val / n * n + i.val % n = i.val := by
          simpa only [Nat.mul_comm] using Nat.div_add_mod i.val n
        omega⟩⟩
  let g : ((j : Fin (blockCount N n)) × Fin (min n (N-j.val*n))) → Fin N :=
    fun p => ⟨p.1.val * n + p.2.val, by
      have hp := lt_of_lt_of_le p.2.isLt (min_le_right n (N-p.1.val*n))
      omega⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }, ?_, ?_⟩
  · intro i
    apply Fin.ext
    change i.val / n * n + i.val % n = i.val
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val n
  · intro p
    have hk : p.2.val < n := lt_of_lt_of_le p.2.isLt (min_le_left n _)
    have hq : (p.1.val * n + p.2.val) / n = p.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk,
        Nat.zero_add]
    have hr : (p.1.val * n + p.2.val) % n = p.2.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    apply Sigma.ext
    · apply Fin.ext
      exact hq
    · exact (Fin.heq_ext_iff (by
        change min n (N - ((p.1.val * n + p.2.val) / n) * n) =
          min n (N - p.1.val * n)
        rw [hq])).2 hr
  · intro i
    exact ⟨rfl, rfl⟩
  · intro p
    rfl

/-- A valid kernel defines a probability distribution on `N`-bit strings: the product of its
conditional probabilities sums to one. -/
theorem kernelProduct_sum_one (N : ℕ) (K : Kernel) :
    ∑ x : Bits N, wordProbability K [] (List.ofFn x) = 1 := by
  classical
  have hprod (n : ℕ) (x : Bits n) :
      wordProbability K [] (List.ofFn x) =
        ∏ i : Fin n, bitProb (K ((List.ofFn x).take i.val)) (x i) := by
    unfold wordProbability
    refine Fintype.prod_equiv (finCongr (List.length_ofFn (f := x))) _ _ ?_
    intro i
    simp [List.get_eq_getElem, Fin.cast]
  have hstep (n : ℕ) (x : Bits n) (b : Bool) :
      wordProbability K [] (List.ofFn (Fin.snoc x b)) =
        wordProbability K [] (List.ofFn x) * bitProb (K (List.ofFn x)) b := by
    have hw : List.ofFn (Fin.snoc x b) = List.ofFn x ++ [b] := by
      rw [List.ofFn_succ_last]
      simp
    have ht (i : Fin n) :
        (List.ofFn x ++ [b]).take i.val = (List.ofFn x).take i.val :=
      List.take_append_of_le_length (by
        simp only [List.length_ofFn]
        exact Nat.le_of_lt i.isLt)
    rw [hprod, hprod, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last,
      hw, ht]
    simp
  induction N with
  | zero => simp [wordProbability]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp
      (fun x => wordProbability K [] (List.ofFn x))]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ x : Bits n, ∑ b : Bool,
      wordProbability K [] (List.ofFn (Fin.snoc x b))) = 1
    simp only [hstep, Fintype.sum_bool, bitProb,
      Bool.false_eq_true, ite_false, ite_true]
    have hbranch (x : Bits n) :
        wordProbability K [] (List.ofFn x) * K (List.ofFn x) +
          wordProbability K [] (List.ofFn x) * (1 - K (List.ofFn x)) =
        wordProbability K [] (List.ofFn x) := by ring
    simpa only [hbranch] using ih

/-- The entropy identity for a single split, including zero-mass children. -/
theorem close_helper_entropy_split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * (-(b/(a+b))*log2 (b/(a+b)) -
      (1-b/(a+b))*log2 (1-b/(a+b))) =
      (a+b)*log2 (a+b) - a*log2 a - b*log2 b := by
  by_cases ht : a+b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, log2]
  have hq : 1-b/(a+b) = a/(a+b) := by
    field_simp
    ring
  have hlog (v : ℝ) :
      v*log2 (v/(a+b)) = v*log2 v - v*log2 (a+b) := by
    by_cases hv : v = 0
    · simp [hv]
    · rw [log2, Real.log_div hv ht]
      unfold log2
      ring
  rw [hq]
  calc
    (a+b) * (-(b/(a+b))*log2 (b/(a+b)) -
        (a/(a+b))*log2 (a/(a+b))) =
        -(b*log2 (b/(a+b))) - a*log2 (a/(a+b)) := by
      field_simp
    _ = (a+b)*log2 (a+b) - a*log2 a - b*log2 b := by
      rw [hlog b, hlog a]
      ring

/-- Conditional entropy is the decrease in the expected log prefix mass. -/
theorem close_helper_entropy_step {N : ℕ} (μ : FiniteLaw N)
    (i : ℕ) (hi : i < N) :
    expectation μ (fun x =>
      -nextOne μ ((List.ofFn x).take i)*log2 (nextOne μ ((List.ofFn x).take i)) -
      (1-nextOne μ ((List.ofFn x).take i))*log2 (1-nextOne μ ((List.ofFn x).take i))) =
    expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take i))) -
      expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take (i+1)))) := by
  classical
  have htake (x : Bits N) :
      (List.ofFn x).take (i+1) = (List.ofFn x).take i ++ [x ⟨i, hi⟩] := by
    have hindex : i < (List.ofFn x).length := by simpa using hi
    exact (List.take_concat_get' (List.ofFn x) i hindex).symm.trans
      (congrArg (fun b : Bool => (List.ofFn x).take i ++ [b])
        (List.getElem_ofFn (f := x) hindex))
  have hbranch (z : Word) (hz : z.length = i) (x : Bits N) (b : Bool) :
      (List.ofFn x).take (i+1) = z ++ [b] ↔
        (List.ofFn x).take i = z ∧ x ⟨i, hi⟩ = b := by
    constructor
    · intro h
      have hleft : (z ++ [b]).take i = z := by
        rw [← hz, List.take_left]
      have hp : (List.ofFn x).take i = z := by
        simpa only [List.take_take,
          Nat.min_eq_left (Nat.le_add_right i 1), hleft]
          using congrArg (List.take i) h
      rw [htake, hp] at h
      exact ⟨hp, by simpa using List.append_cancel_left h⟩
    · rintro ⟨hp, hb⟩
      rw [htake, hp, hb]
  have hnonneg (z : Word) : 0 ≤ prefixMass μ z := by
    unfold prefixMass
    apply Finset.sum_nonneg
    intro x hx
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  have hsplit (z : Word) (hz : z.length = i) :
      prefixMass μ z = prefixMass μ (z ++ [false]) +
        prefixMass μ (z ++ [true]) := by
    unfold prefixMass
    simp only [hz, List.length_append, List.length_singleton]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hbranch z hz x false, hbranch z hz x true]
    by_cases hp : (List.ofFn x).take i = z <;>
      cases x ⟨i, hi⟩ <;> simp [hp]
  have hmass (z : Word) (hz : z.length = i) :
      (∑ x ∈ Finset.univ with (List.ofFn x).take i = z, μ.mass x) =
        prefixMass μ z := by
    simp only [Finset.sum_filter, prefixMass, hz]
  have hconst (z : Word) (hz : z.length = i) (c : ℝ) :
      (∑ x ∈ Finset.univ with (List.ofFn x).take i = z, μ.mass x * c) =
        prefixMass μ z * c := by
    rw [← Finset.sum_mul, hmass z hz]
  have hchild (z : Word) (hz : z.length = i) :
      (∑ x ∈ Finset.univ with (List.ofFn x).take i = z,
        μ.mass x * log2 (prefixMass μ ((List.ofFn x).take (i+1)))) =
      prefixMass μ (z ++ [false]) * log2 (prefixMass μ (z ++ [false])) +
        prefixMass μ (z ++ [true]) * log2 (prefixMass μ (z ++ [true])) := by
    rw [Finset.sum_filter]
    calc
      (∑ x, if (List.ofFn x).take i = z then
          μ.mass x * log2 (prefixMass μ ((List.ofFn x).take (i+1))) else 0) =
        ∑ x, ((if (List.ofFn x).take (i+1) = z ++ [false] then μ.mass x else 0) *
            log2 (prefixMass μ (z ++ [false])) +
          (if (List.ofFn x).take (i+1) = z ++ [true] then μ.mass x else 0) *
            log2 (prefixMass μ (z ++ [true]))) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [hbranch z hz x false, hbranch z hz x true]
        by_cases hp : (List.ofFn x).take i = z
        · rw [htake, hp]
          cases x ⟨i, hi⟩ <;> simp
        · simp [hp]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [prefixMass, List.length_append, List.length_singleton, hz]
  let S : Finset Word := Finset.univ.image (fun x : Bits N => (List.ofFn x).take i)
  have hmem (x : Bits N) (hx : x ∈ Finset.univ) : (List.ofFn x).take i ∈ S :=
    Finset.mem_image_of_mem _ hx
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_fiberwise_of_maps_to hmem,
    ← Finset.sum_fiberwise_of_maps_to hmem]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hzlen : ((List.ofFn x).take i).length = i := by
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hi)]
  let z := (List.ofFn x).take i
  have hparent :
      (∑ y ∈ Finset.univ with (List.ofFn y).take i = z,
        μ.mass y * log2 (prefixMass μ ((List.ofFn y).take i))) =
        prefixMass μ z * log2 (prefixMass μ z) := by
    calc
      _ = ∑ y ∈ Finset.univ with (List.ofFn y).take i = z,
          μ.mass y * log2 (prefixMass μ z) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2]
      _ = _ := hconst z hzlen _
  calc
    _ = prefixMass μ z * (-nextOne μ z * log2 (nextOne μ z) -
          (1-nextOne μ z)*log2 (1-nextOne μ z)) := by
      calc
        _ = ∑ y ∈ Finset.univ with (List.ofFn y).take i = z,
            μ.mass y * (-nextOne μ z * log2 (nextOne μ z) -
              (1-nextOne μ z)*log2 (1-nextOne μ z)) := by
          apply Finset.sum_congr rfl
          intro y hy
          dsimp only
          rw [(Finset.mem_filter.mp hy).2]
        _ = _ := hconst z hzlen _
    _ = prefixMass μ z * log2 (prefixMass μ z) -
        (prefixMass μ (z ++ [false]) * log2 (prefixMass μ (z ++ [false])) +
          prefixMass μ (z ++ [true]) * log2 (prefixMass μ (z ++ [true]))) := by
      unfold nextOne
      rw [hsplit z hzlen]
      have h := close_helper_entropy_split _ _
        (hnonneg (z ++ [false])) (hnonneg (z ++ [true]))
      linarith
    _ = _ := by
      rw [Finset.sum_sub_distrib, hparent, hchild z hzlen]

/-- Chain rule: the sum of the expected binary entropies of the conditional bit
distributions is the entropy of `μ`. -/
theorem conditionalEntropy_sum_eq {N : ℕ} (μ : FiniteLaw N) :
    (∑ i : Fin N, expectation μ (fun x =>
      -nextOne μ ((List.ofFn x).take i.val)*log2 (nextOne μ ((List.ofFn x).take i.val)) -
      (1 - nextOne μ ((List.ofFn x).take i.val)) *
        log2 (1 - nextOne μ ((List.ofFn x).take i.val)))) = entropyBits μ := by
  classical
  have htakefull (x : Bits N) : (List.ofFn x).take N = List.ofFn x :=
    List.take_of_length_le (by simp only [List.length_ofFn, le_refl])
  have hfull (x : Bits N) : prefixMass μ (List.ofFn x) = μ.mass x := by
    unfold prefixMass
    simp [List.length_ofFn, htakefull, List.ofFn_inj]
  have hempty : prefixMass μ [] = 1 := by
    simpa only [prefixMass, List.length_nil, List.take_zero, ite_true] using μ.sum_mass
  calc
    _ = ∑ i : Fin N,
        (expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take i.val))) -
          expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take (i.val+1))))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact close_helper_entropy_step μ i.val i.isLt
    _ = expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take 0))) -
        expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take N))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take k))) -
          expectation μ (fun x => log2 (prefixMass μ ((List.ofFn x).take (k+1)))))]
      exact Finset.sum_range_sub' _ N
    _ = entropyBits μ := by
      simp only [List.take_zero, hempty, log2, Real.log_one, zero_div,
        expectation, mul_zero, Finset.sum_const_zero, zero_sub,
        htakefull, hfull, entropyBits]

/-- Express the path product using the original bit indices. -/
theorem close_helper_wordProbability_product {N : ℕ} (K : Kernel) (x : Bits N) :
    wordProbability K [] (List.ofFn x) =
      ∏ i : Fin N, bitProb (K ((List.ofFn x).take i.val)) (x i) := by
  unfold wordProbability
  refine Fintype.prod_equiv (finCongr (List.length_ofFn (f := x))) _ _ ?_
  intro i
  simp [List.get_eq_getElem, Fin.cast]

/-- The binary loss identity allows endpoints whenever the source avoids them. -/
theorem close_helper_binary_loss (p q : ℝ)
    (hpq : p = 0 ∨ q ≠ 0) (hpq' : 1 - p = 0 ∨ 1 - q ≠ 0) :
    (-p*log2 p - (1-p)*log2 (1-p)) + binaryKLBits p q =
      -p*log2 q - (1-p)*log2 (1-q) := by
  have hlog (a b : ℝ) (h : a = 0 ∨ b ≠ 0) :
      a*log2 (a/b) = a*log2 a - a*log2 b := by
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := h.resolve_left ha
      unfold log2
      rw [Real.log_div ha hb]
      ring
  unfold binaryKLBits
  rw [hlog p q hpq, hlog (1-p) (1-q) hpq']
  ring

/-- Group the loss at one position by the source's prefix fibers. -/
theorem close_helper_crossEntropy_step {N : ℕ} (μ : FiniteLaw N) (K : Kernel)
    (hdom : SupportDominates μ K) (i : Fin N) :
    expectation μ (fun x => -log2 (bitProb (K ((List.ofFn x).take i.val)) (x i))) =
      expectation μ (fun x =>
        -nextOne μ ((List.ofFn x).take i.val)*log2 (nextOne μ ((List.ofFn x).take i.val)) -
        (1-nextOne μ ((List.ofFn x).take i.val))*log2 (1-nextOne μ ((List.ofFn x).take i.val))) +
      expectation μ (fun x => binaryKLBits
        (nextOne μ ((List.ofFn x).take i.val)) (K ((List.ofFn x).take i.val))) := by
  classical
  have htake (x : Bits N) :
      (List.ofFn x).take (i.val+1) = (List.ofFn x).take i.val ++ [x i] := by
    have hindex : i.val < (List.ofFn x).length := by simp
    exact (List.take_concat_get' (List.ofFn x) i.val hindex).symm.trans
      (congrArg (fun b : Bool => (List.ofFn x).take i.val ++ [b])
        (List.getElem_ofFn (f := x) hindex))
  have hbranch (z : Word) (hz : z.length = i.val) (x : Bits N) (b : Bool) :
      (List.ofFn x).take (i.val+1) = z ++ [b] ↔
        (List.ofFn x).take i.val = z ∧ x i = b := by
    constructor
    · intro h
      have hleft : (z ++ [b]).take i.val = z := by
        rw [← hz, List.take_left]
      have hp : (List.ofFn x).take i.val = z := by
        simpa only [List.take_take,
          Nat.min_eq_left (Nat.le_add_right i.val 1), hleft]
          using congrArg (List.take i.val) h
      rw [htake, hp] at h
      exact ⟨hp, by simpa using List.append_cancel_left h⟩
    · rintro ⟨hp, hb⟩
      rw [htake, hp, hb]
  have hnonneg (z : Word) : 0 ≤ prefixMass μ z := by
    unfold prefixMass
    apply Finset.sum_nonneg
    intro x hx
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  have hsplit (z : Word) (hz : z.length = i.val) :
      prefixMass μ z = prefixMass μ (z ++ [false]) +
        prefixMass μ (z ++ [true]) := by
    unfold prefixMass
    simp only [hz, List.length_append, List.length_singleton]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hbranch z hz x false, hbranch z hz x true]
    by_cases hp : (List.ofFn x).take i.val = z <;>
      cases x i <;> simp [hp]
  have hsupport (z : Word) (hz : z.length = i.val) (b : Bool)
      (hm : prefixMass μ (z ++ [b]) ≠ 0) : bitProb (K z) b ≠ 0 := by
    intro hq
    apply hm
    unfold prefixMass
    apply Finset.sum_eq_zero
    intro x hx
    split_ifs with hp
    · have hp' : (List.ofFn x).take i.val = z ∧ x i = b := by
        apply (hbranch z hz x b).mp
        simpa only [List.length_append, List.length_singleton, hz] using hp
      by_cases hm' : μ.mass x = 0
      · exact hm'
      · have hprod := ne_of_gt (hdom x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hm')))
        rw [close_helper_wordProbability_product] at hprod
        have hf := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
        rw [hp'.1, hp'.2, hq] at hf
        exact (hf rfl).elim
    · rfl
  have hconst (z : Word) (hz : z.length = i.val) (c : ℝ) :
      (∑ x ∈ Finset.univ with (List.ofFn x).take i.val = z, μ.mass x * c) =
        prefixMass μ z * c := by
    rw [← Finset.sum_mul]
    simp only [Finset.sum_filter, prefixMass, hz]
  have hloss (z : Word) (hz : z.length = i.val) :
      (∑ x ∈ Finset.univ with (List.ofFn x).take i.val = z,
        μ.mass x * -log2 (bitProb (K ((List.ofFn x).take i.val)) (x i))) =
      -prefixMass μ (z ++ [false])*log2 (1-K z) -
        prefixMass μ (z ++ [true])*log2 (K z) := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ x, ((if (List.ofFn x).take (i.val+1) = z ++ [false] then μ.mass x else 0) *
          -log2 (1-K z) +
        (if (List.ofFn x).take (i.val+1) = z ++ [true] then μ.mass x else 0) *
          -log2 (K z)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [hbranch z hz x false, hbranch z hz x true]
        by_cases hp : (List.ofFn x).take i.val = z
        · rw [hp]
          cases x i <;> simp [bitProb]
        · simp [hp]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        simp only [prefixMass, List.length_append, List.length_singleton, hz]
        ring
  let S : Finset Word := Finset.univ.image (fun x : Bits N => (List.ofFn x).take i.val)
  have hmem (x : Bits N) (hx : x ∈ Finset.univ) : (List.ofFn x).take i.val ∈ S :=
    Finset.mem_image_of_mem _ hx
  unfold expectation
  rw [← Finset.sum_add_distrib]
  rw [← Finset.sum_fiberwise_of_maps_to hmem,
    ← Finset.sum_fiberwise_of_maps_to hmem]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hzlen : ((List.ofFn x).take i.val).length = i.val := by
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  let z := (List.ofFn x).take i.val
  rw [hloss z hzlen]
  have hright :
      (∑ y ∈ Finset.univ with (List.ofFn y).take i.val = z,
        (μ.mass y * (-nextOne μ ((List.ofFn y).take i.val) *
          log2 (nextOne μ ((List.ofFn y).take i.val)) -
          (1-nextOne μ ((List.ofFn y).take i.val))*
            log2 (1-nextOne μ ((List.ofFn y).take i.val))) +
        μ.mass y * binaryKLBits (nextOne μ ((List.ofFn y).take i.val))
          (K ((List.ofFn y).take i.val)))) =
      prefixMass μ z * ((-nextOne μ z*log2 (nextOne μ z) -
        (1-nextOne μ z)*log2 (1-nextOne μ z)) + binaryKLBits (nextOne μ z) (K z)) := by
    calc
      _ = ∑ y ∈ Finset.univ with (List.ofFn y).take i.val = z,
          μ.mass y * ((-nextOne μ z*log2 (nextOne μ z) -
            (1-nextOne μ z)*log2 (1-nextOne μ z)) + binaryKLBits (nextOne μ z) (K z)) := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2]
        ring
      _ = _ := hconst z hzlen _
  rw [hright]
  by_cases ht : prefixMass μ z = 0
  · have ha : prefixMass μ (z ++ [false]) = 0 := by
      have := hsplit z hzlen
      linarith [hnonneg (z ++ [false]), hnonneg (z ++ [true])]
    have hb : prefixMass μ (z ++ [true]) = 0 := by
      have := hsplit z hzlen
      linarith [hnonneg (z ++ [false]), hnonneg (z ++ [true])]
    simp [ht, ha, hb]
  · have hp : 1-nextOne μ z = prefixMass μ (z ++ [false]) / prefixMass μ z := by
      unfold nextOne
      apply (eq_div_iff ht).mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ ht, hsplit z hzlen]
      ring
    have hq : nextOne μ z = 0 ∨ K z ≠ 0 := by
      by_cases hb : prefixMass μ (z ++ [true]) = 0
      · left
        simp [nextOne, hb]
      · right
        simpa [bitProb] using hsupport z hzlen true hb
    have hq' : 1-nextOne μ z = 0 ∨ 1-K z ≠ 0 := by
      by_cases ha : prefixMass μ (z ++ [false]) = 0
      · left
        rw [hp, ha, zero_div]
      · right
        simpa [bitProb] using hsupport z hzlen false ha
    rw [close_helper_binary_loss _ _ hq hq', hp]
    unfold nextOne
    field_simp
    ring

/-- The cross entropy of `μ` against a kernel is the sum of the expected conditional
entropies plus `N` times the average Kullback–Leibler divergence. -/
theorem crossEntropy_bit_losses {N : ℕ} (μ : FiniteLaw N) (K : Kernel)
    (hdom : SupportDominates μ K) :
    crossEntropy μ K =
      (∑ i : Fin N, expectation μ (fun x =>
        -nextOne μ ((List.ofFn x).take i.val)*log2 (nextOne μ ((List.ofFn x).take i.val)) -
        (1 - nextOne μ ((List.ofFn x).take i.val)) *
        log2 (1 - nextOne μ ((List.ofFn x).take i.val)))) + N*avgKL μ K := by
  classical
  have hpath (x : Bits N) :
      μ.mass x * -log2 (wordProbability K [] (List.ofFn x)) =
        ∑ i : Fin N, μ.mass x *
          -log2 (bitProb (K ((List.ofFn x).take i.val)) (x i)) := by
    by_cases hm : μ.mass x = 0
    · simp [hm]
    · have hprod := ne_of_gt (hdom x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hm)))
      rw [close_helper_wordProbability_product] at hprod ⊢
      have hf := Finset.prod_ne_zero_iff.mp hprod
      unfold log2
      rw [Real.log_prod hf]
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  have havg : (N : ℝ)*avgKL μ K =
      ∑ i : Fin N, expectation μ (fun x => binaryKLBits
        (nextOne μ ((List.ofFn x).take i.val)) (K ((List.ofFn x).take i.val))) := by
    by_cases hN : N = 0
    · subst N
      simp [avgKL]
    · unfold avgKL
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)
  rw [havg]
  calc
    crossEntropy μ K = ∑ i : Fin N,
        expectation μ (fun x => -log2 (bitProb (K ((List.ofFn x).take i.val)) (x i))) := by
      unfold crossEntropy expectation
      simp_rw [hpath]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [close_helper_crossEntropy_step μ K hdom]
      rw [Finset.sum_add_distrib]

/-- Cross entropy equals entropy plus `N` times the average Kullback–Leibler divergence. -/
theorem crossEntropy_chain {N : ℕ} (μ : FiniteLaw N) (K : Kernel)
    (hdom : SupportDominates μ K) :
    crossEntropy μ K = entropyBits μ + N*avgKL μ K := by
  have hbits := crossEntropy_bit_losses μ K hdom
  rw [conditionalEntropy_sum_eq μ] at hbits
  exact hbits

/-- A supporting-line bound for a single natural-log KL term, including zero mass. -/
lemma close_helper_pinsker_term (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  rcases ha.eq_or_lt with hzero | hpos
  · rw [← hzero]
    simp only [Real.log_zero, zero_mul, zero_sub]
    linarith
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hb hpos)) hpos.le
  rw [Real.log_div hb.ne' hpos.ne'] at h
  have hcancel : a * (b / a - 1) = b - a := by
    field_simp
  rw [hcancel] at h
  nlinarith

/-- The change in binary log odds dominates four times the change in probability. -/
lemma close_helper_pinsker_log_odds (x y : ℝ)
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    4 * (x-y)^2 ≤
      (x-y) * (Real.log x - Real.log (1-x) - Real.log y + Real.log (1-y)) := by
  have hratio (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
      2 * (a-b) / (a+b) ≤ Real.log a - Real.log b := by
    have ha : 0 < a := hb.trans_le hba
    have ht : 0 ≤ a / b - 1 := by
      rw [sub_nonneg, le_div_iff₀ hb]
      simpa using hba
    have h := Real.le_log_one_add_of_nonneg ht
    have harg : 1 + (a / b - 1) = a / b := by ring
    rw [harg, Real.log_div ha.ne' hb.ne'] at h
    have heq : 2 * (a / b - 1) / (a / b - 1 + 2) =
        2 * (a-b) / (a+b) := by
      apply (div_eq_div_iff (show a / b - 1 + 2 ≠ 0 by linarith)
        (add_pos ha hb).ne').mpr
      field_simp [hb.ne']
      ring
    rwa [heq] at h
  have hordered (a b : ℝ) (ha : a ∈ Set.Ioo 0 1)
      (hb : b ∈ Set.Ioo 0 1) (hba : b ≤ a) :
      4 * (a-b)^2 ≤
        (a-b) * (Real.log a - Real.log (1-a) - Real.log b + Real.log (1-b)) := by
    have hfirst := hratio a b hb.1 hba
    have hsecond := hratio (1-b) (1-a) (by linarith [ha.2]) (by linarith)
    have hs : 0 < a+b := by linarith [ha.1, hb.1]
    have ht : 0 < 2-a-b := by linarith [ha.2, hb.2]
    have hprod : 0 < (a+b) * (2-a-b) := mul_pos hs ht
    have hprod_le : (a+b) * (2-a-b) ≤ 1 := by
      nlinarith [sq_nonneg (a+b-1)]
    have heq : 2 * (a-b) / (a+b) + 2 * ((1-b)-(1-a)) / ((1-b)+(1-a)) =
        4 * (a-b) / ((a+b)*(2-a-b)) := by
      have hden : (1-b)+(1-a) = 2-a-b := by ring
      rw [hden]
      field_simp [hs.ne', ht.ne']
      ring
    have hlower : 4 * (a-b) ≤ 4 * (a-b) / ((a+b)*(2-a-b)) := by
      apply (le_div_iff₀ hprod).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hprod_le)]
    have hlog : 4 * (a-b) ≤
        Real.log a - Real.log (1-a) - Real.log b + Real.log (1-b) := by
      linarith [heq]
    have h := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hba)
    nlinarith
  by_cases hxy : y ≤ x
  · exact hordered x y hx hy hxy
  · have h := hordered y x hy hx (le_of_not_ge hxy)
    nlinarith

/-- Pinsker's inequality for Bernoulli distributions: `2 (p - q)² ≤ ln 2 · KL(p ‖ q)`
with the divergence measured in bits. -/
theorem binary_pinsker (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hdom : BernSupport p q) :
    2*(p-q)^2 ≤ Real.log 2*binaryKLBits p q := by
  by_cases hqzero : q = 0
  · have hpzero : p = 0 := by
      by_contra h
      have := hdom.1 (lt_of_le_of_ne hp.1 (Ne.symm h))
      simp [hqzero] at this
    simp [hpzero, hqzero, binaryKLBits, log2]
  by_cases hqone : q = 1
  · have hpone : p = 1 := by
      by_contra h
      have := hdom.2 (lt_of_le_of_ne hp.2 h)
      simp [hqone] at this
    simp [hpone, hqone, binaryKLBits, log2]
  have hqi : q ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hq.1 (Ne.symm hqzero), lt_of_le_of_ne hq.2 hqone⟩
  let D (a b : ℝ) := a * (Real.log a - Real.log b) +
    (1-a) * (Real.log (1-a) - Real.log (1-b))
  have hnonneg (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Ioo 0 1) :
      0 ≤ D a b := by
    dsimp [D]
    linarith [close_helper_pinsker_term a b ha.1 hb.1,
      close_helper_pinsker_term (1-a) (1-b) (sub_nonneg.mpr ha.2)
        (sub_pos.mpr hb.2)]
  -- Midpoint splitting improves any quadratic coefficient c to 1 + c/2.
  have hbound (n : ℕ) : ∀ (a b : ℝ), a ∈ Set.Icc 0 1 → b ∈ Set.Ioo 0 1 →
      (2 - 2 * (1/2 : ℝ)^n) * (a-b)^2 ≤ D a b := by
    induction n with
    | zero =>
      intro a b ha hb
      simpa using hnonneg a b ha hb
    | succ n ih =>
      intro a b ha hb
      let r := (a+b)/2
      have hr : r ∈ Set.Ioo 0 1 := by
        dsimp [r]
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have hleft := ih a r ha hr
      have hright := ih r b ⟨hr.1.le, hr.2.le⟩ hb
      have hodds := close_helper_pinsker_log_odds r b hr hb
      have hsplit : D a b = D a r + D r b +
          (a-r) * (Real.log r - Real.log (1-r) - Real.log b + Real.log (1-b)) := by
        dsimp [D]
        ring
      have hmid : a-r = r-b := by dsimp [r]; ring
      rw [hmid] at hsplit
      rw [hsplit, pow_succ]
      dsimp [r] at hleft hright hodds ⊢
      nlinarith
  have hlimit : Filter.Tendsto
      (fun n : ℕ => (2 - 2 * (1/2 : ℝ)^n) * (p-q)^2)
      Filter.atTop (nhds (2 * (p-q)^2)) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    convert (tendsto_const_nhds.sub (ht.const_mul 2)).mul_const ((p-q)^2) using 1
    simp
  have hnatural : 2 * (p-q)^2 ≤ D p q :=
    le_of_tendsto' hlimit (fun n => hbound n p q hp hqi)
  have hlog (a b : ℝ) (hb : b ≠ 0) :
      a * Real.log (a/b) = a * (Real.log a - Real.log b) := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.log_div ha hb]
  have hconvert : Real.log 2 * binaryKLBits p q = D p q := by
    have htwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    unfold binaryKLBits log2
    calc
      _ = p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q)) := by
        field_simp
      _ = D p q := by
        rw [hlog p q hqzero, hlog (1-p) (1-q) (sub_ne_zero.mpr (Ne.symm hqone))]
  rw [hconvert]
  exact hnatural

/-- Positive source prefixes inherit Bernoulli support from path domination. -/
lemma close_helper_bernoulli_support {N : ℕ} (μ : FiniteLaw N) (K : Kernel)
    (hK : ValidKernel K) (hdom : SupportDominates μ K) (i : Fin N)
    (z : Word) (hz : z.length = i.val) (hm : 0 < prefixMass μ z) :
    BernSupport (nextOne μ z) (K z) := by
  classical
  have htake (x : Bits N) :
      (List.ofFn x).take (i.val+1) = (List.ofFn x).take i.val ++ [x i] := by
    have hindex : i.val < (List.ofFn x).length := by simp
    exact (List.take_concat_get' (List.ofFn x) i.val hindex).symm.trans
      (congrArg (fun b : Bool => (List.ofFn x).take i.val ++ [b])
        (List.getElem_ofFn (f := x) hindex))
  have hbranch (x : Bits N) (b : Bool) :
      (List.ofFn x).take (i.val+1) = z ++ [b] ↔
        (List.ofFn x).take i.val = z ∧ x i = b := by
    constructor
    · intro h
      have hleft : (z ++ [b]).take i.val = z := by
        rw [← hz, List.take_left]
      have hp : (List.ofFn x).take i.val = z := by
        simpa only [List.take_take,
          Nat.min_eq_left (Nat.le_add_right i.val 1), hleft]
          using congrArg (List.take i.val) h
      rw [htake, hp] at h
      exact ⟨hp, by simpa using List.append_cancel_left h⟩
    · rintro ⟨hp, hb⟩
      rw [htake, hp, hb]
  have hsplit : prefixMass μ z = prefixMass μ (z ++ [false]) +
      prefixMass μ (z ++ [true]) := by
    unfold prefixMass
    simp only [hz, List.length_append, List.length_singleton]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hbranch x false, hbranch x true]
    by_cases hp : (List.ofFn x).take i.val = z <;>
      cases x i <;> simp [hp]
  have hsupport (b : Bool) (hb : prefixMass μ (z ++ [b]) ≠ 0) :
      bitProb (K z) b ≠ 0 := by
    intro hq
    apply hb
    unfold prefixMass
    apply Finset.sum_eq_zero
    intro x hx
    split_ifs with hp
    · have hp' : (List.ofFn x).take i.val = z ∧ x i = b := by
        apply (hbranch x b).mp
        simpa only [List.length_append, List.length_singleton, hz] using hp
      by_cases hm' : μ.mass x = 0
      · exact hm'
      · have hprod := ne_of_gt (hdom x
          (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hm')))
        rw [close_helper_wordProbability_product] at hprod
        have hf := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
        rw [hp'.1, hp'.2, hq] at hf
        exact (hf rfl).elim
    · rfl
  constructor
  · intro hp
    have ht : prefixMass μ (z ++ [true]) ≠ 0 := by
      intro ht
      simp [nextOne, ht] at hp
    have hq : K z ≠ 0 := by simpa [bitProb] using hsupport true ht
    exact lt_of_le_of_ne (hK z).1 (Ne.symm hq)
  · intro hp
    have hf : prefixMass μ (z ++ [false]) ≠ 0 := by
      intro hf
      have ht : prefixMass μ (z ++ [true]) = prefixMass μ z := by
        linarith [hsplit]
      have hone : nextOne μ z = 1 := by
        rw [nextOne, ht, div_self hm.ne']
      linarith
    have hq : 1 - K z ≠ 0 := by simpa [bitProb] using hsupport false hf
    have hq' : K z ≠ 1 := by intro h; exact hq (sub_eq_zero.mpr h.symm)
    exact lt_of_le_of_ne (hK z).2 hq'

/-- Markov–Pinsker bound: if the average divergence of `μ` from `b` is at most `a` and `l`
is `ρ`-close to `b` off the startup, the probability that `l` is off by more than `τ + ρ`
is at most `ln 2 · a / (2 τ²)` plus the startup mass. -/
theorem pinsker_markov {N : ℕ} (μ : FiniteLaw N) (hN : 0 < N) (l b : Kernel)
    (hb : ValidKernel b) (hdom : SupportDominates μ b) (s : HNRejectionSettings) (n c : ℕ)
    (a τ ρ : ℝ) (hτ : 0 < τ) (hav : avgKL μ b ≤ a)
    (hclose : OffStartupClose s n c l b ρ)
    (h_binary_pinsker : ∀ (p q : ℝ) (_hp : p ∈ Set.Icc 0 1) (_hq : q ∈ Set.Icc 0 1)
      (_hdom : BernSupport p q),
    2 * (p - q) ^ 2 ≤ Real.log 2 * binaryKLBits p q)
    (h_nextOne_mem_Icc : ∀ {N : ℕ} (μ : FiniteLaw N) (z : Word),
    nextOne μ z ∈ Set.Icc 0 1) :
    badProbability μ l (τ+ρ) ≤ Real.log 2*a/(2*τ^2)+startupMass s n c N := by
  classical
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < 2*τ^2 := mul_pos (by norm_num) (sq_pos_of_pos hτ)
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hnonneg (w : Word) (x : Bits N) :
      0 ≤ if (List.ofFn x).take w.length = w then μ.mass x else 0 := by
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl
  have hpoint (i : Fin N) (x : Bits N) :
      μ.mass x * (if τ+ρ < |l ((List.ofFn x).take i.val) -
          nextOne μ ((List.ofFn x).take i.val)| then 1 else 0) ≤
        Real.log 2 / (2*τ^2) * (μ.mass x * binaryKLBits
          (nextOne μ ((List.ofFn x).take i.val)) (b ((List.ofFn x).take i.val))) +
        μ.mass x * (if standardClock c (i.val/n*n) < s.literalTime n then 1 else 0) := by
    by_cases hm : μ.mass x = 0
    · simp [hm]
    have hmpos : 0 < μ.mass x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hm)
    let z := (List.ofFn x).take i.val
    have hz : z.length = i.val := by
      simp [z]
    have hzpos : 0 < prefixMass μ z := by
      apply hmpos.trans_le
      calc
        μ.mass x = if (List.ofFn x).take z.length = z then μ.mass x else 0 := by
          simp [hz, z]
        _ ≤ prefixMass μ z := Finset.single_le_sum
          (fun y _ => hnonneg z y) (Finset.mem_univ x)
    have hpinsker := h_binary_pinsker (nextOne μ z) (b z)
      (h_nextOne_mem_Icc μ z) (hb z)
      (close_helper_bernoulli_support μ b hb hdom i z hz hzpos)
    have hkl : 0 ≤ Real.log 2 * binaryKLBits (nextOne μ z) (b z) :=
      (mul_nonneg (by norm_num) (sq_nonneg _)).trans hpinsker
    have hbound : (if τ+ρ < |l z - nextOne μ z| then (1 : ℝ) else 0) ≤
        Real.log 2 * binaryKLBits (nextOne μ z) (b z) / (2*τ^2) +
        (if standardClock c (i.val/n*n) < s.literalTime n then 1 else 0) := by
      by_cases hs : standardClock c (i.val/n*n) < s.literalTime n
      · simp only [hs, ite_true]
        have hq := div_nonneg hkl hden.le
        split_ifs <;> linarith
      · simp only [hs, ite_false, add_zero]
        by_cases hbad : τ+ρ < |l z - nextOne μ z|
        · simp only [hbad, ite_true]
          have hc : |l z - b z| ≤ ρ := hclose z (by simpa [startup, hz] using hs)
          have htri : |l z - nextOne μ z| ≤ |l z - b z| + |b z - nextOne μ z| := by
            simpa only [sub_add_sub_cancel] using abs_add_le (l z - b z) (b z - nextOne μ z)
          have ht : τ < |b z - nextOne μ z| := by linarith
          have hsq : τ^2 ≤ (nextOne μ z - b z)^2 := by
            nlinarith [sq_abs (b z - nextOne μ z)]
          apply (le_div_iff₀ hden).mpr
          nlinarith
        · simp only [hbad, ite_false]
          exact div_nonneg hkl hden.le
    calc
      _ ≤ μ.mass x * (Real.log 2 * binaryKLBits (nextOne μ z) (b z) / (2*τ^2) +
          (if standardClock c (i.val/n*n) < s.literalTime n then 1 else 0)) :=
        mul_le_mul_of_nonneg_left hbound (μ.nonneg x)
      _ = _ := by ring
  calc
    badProbability μ l (τ+ρ) ≤
        (∑ i : Fin N, ∑ x : Bits N,
          (Real.log 2 / (2*τ^2) * (μ.mass x * binaryKLBits
            (nextOne μ ((List.ofFn x).take i.val)) (b ((List.ofFn x).take i.val))) +
          μ.mass x * (if standardClock c (i.val/n*n) < s.literalTime n then 1 else 0))) / N := by
      unfold badProbability expectation
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hpoint i x) hNpos.le
    _ = Real.log 2 / (2*τ^2) * avgKL μ b + startupMass s n c N := by
      unfold avgKL startupMass expectation
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, μ.sum_mass]
      simp only [Nat.mul_comm]
      ring_nf
    _ ≤ Real.log 2*a/(2*τ^2) + startupMass s n c N := by
      have h := mul_le_mul_of_nonneg_left hav (div_nonneg hlog hden.le)
      calc
        _ ≤ Real.log 2 / (2*τ^2) * a + startupMass s n c N := by linarith
        _ = _ := by ring

/-- Prediction failure bound: the probability that the kernel `l` mispredicts by more than
`τ + ρ` is at most `ln 2 · a / (2 τ²) + startupMass settings n c N`. -/
theorem prediction_failure_le {N : ℕ} (μ : FiniteLaw N) (hN : 0 < N)
    (settings : HNRejectionSettings) (n c : ℕ) (l b : Kernel) (hb : ValidKernel b)
    (hdom : SupportDominates μ b) (a τ ρ : ℝ) (hτ : 0 < τ)
    (hav : avgKL μ b ≤ a) (hclose : OffStartupClose settings n c l b ρ) :
    badProbability μ l (τ+ρ) ≤ Real.log 2*a/(2*τ^2) + startupMass settings n c N := by
  exact pinsker_markov μ hN l b hb hdom settings n c a τ ρ hτ hav hclose
    binary_pinsker nextOne_mem_Icc

/-- The Bernoulli divergence is at most the chi-squared bound
`(p - q)² / (q (1 - q) ln 2)`. -/
theorem binaryKL_le_square (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : 0 < q ∧ q < 1) :
    binaryKLBits p q ≤ (p-q)^2/(q*(1-q)*Real.log 2) := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq.2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
      a * Real.log (a / b) ≤ a * (a / b - 1) := by
    rcases ha.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hpos hb)) ha
  have halgebra :
      p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) =
        (p - q)^2 / (q * (1 - q)) := by
    field_simp [ne_of_gt hq.1, ne_of_gt hq']
    ring
  unfold binaryKLBits log2
  calc
    p * (Real.log (p / q) / Real.log 2) +
        (1 - p) * (Real.log ((1 - p) / (1 - q)) / Real.log 2) =
        (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) /
          Real.log 2 := by ring
    _ ≤ (p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1)) /
          Real.log 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (hterm p q hp.1 hq.1)
          (hterm (1 - p) (1 - q) (sub_nonneg.mpr hp.2) hq')) hlog.le
    _ = (p - q)^2 / (q * (1 - q) * Real.log 2) := by
      rw [halgebra, div_div]

/-- If `r` is within `α²` of the source except with probability `α²`, the `α`-smoothed
kernel has square error at most `2 α⁴ + 4 α²`. -/
theorem smoothed_squareError_le {N : ℕ} (μ : FiniteLaw N) (hN : 0 < N) (r : Kernel)
    (hr : ValidKernel r) (α : ℝ) (hα : 0 < α ∧ α ≤ 1 / 4)
    (h : badProbability μ r (α ^ 2) ≤ α ^ 2) :
    squareError μ (fun z => smooth α (r z)) ≤ 2*α^4+4*α^2 := by
  classical
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpoint (z : Word) :
      (smooth α (r z) - nextOne μ z)^2 ≤
        (2*α^4+2*α^2) + 2*(if α^2 < |r z - nextOne μ z| then 1 else 0) := by
    obtain ⟨hr0, hr1⟩ := hr z
    obtain ⟨hp0, hp1⟩ := nextOne_mem_Icc μ z
    have hmoment : (r z - nextOne μ z)^2 ≤
        α^4 + (if α^2 < |r z - nextOne μ z| then 1 else 0) := by
      by_cases hb : α^2 < |r z - nextOne μ z|
      · simp only [hb, ite_true]
        have he0 : 0 ≤ 1 - (r z - nextOne μ z) := by linarith
        have he1 : 0 ≤ 1 + (r z - nextOne μ z) := by linarith
        nlinarith [mul_nonneg he0 he1, sq_nonneg (α^2)]
      · simp only [hb, ite_false, add_zero]
        obtain ⟨he0, he1⟩ := abs_le.mp (le_of_not_gt hb)
        have hm := mul_nonneg (sub_nonneg.mpr he1)
          (show 0 ≤ α^2 + (r z - nextOne μ z) by linarith)
        nlinarith
    have hshift : -α ≤ smooth α (r z) - r z ∧ smooth α (r z) - r z ≤ α := by
      unfold smooth
      constructor <;> nlinarith [mul_nonneg hα.1.le hr0,
        mul_nonneg hα.1.le (sub_nonneg.mpr hr1)]
    have hshift_sq : (smooth α (r z) - r z)^2 ≤ α^2 := by
      have hm := mul_nonneg (sub_nonneg.mpr hshift.2)
        (show 0 ≤ α + (smooth α (r z) - r z) by linarith [hshift.1])
      nlinarith
    nlinarith [sq_nonneg ((smooth α (r z) - r z) - (r z - nextOne μ z))]
  have hweighted (i : Fin N) (x : Bits N) :
      μ.mass x * (smooth α (r ((List.ofFn x).take i.val)) -
          nextOne μ ((List.ofFn x).take i.val))^2 ≤
        μ.mass x * (2*α^4+2*α^2) +
          2*(μ.mass x * (if α^2 < |r ((List.ofFn x).take i.val) -
            nextOne μ ((List.ofFn x).take i.val)| then 1 else 0)) := by
    calc
      _ ≤ μ.mass x * ((2*α^4+2*α^2) +
          2*(if α^2 < |r ((List.ofFn x).take i.val) -
            nextOne μ ((List.ofFn x).take i.val)| then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (hpoint _) (μ.nonneg x)
      _ = _ := by ring
  calc
    squareError μ (fun z => smooth α (r z)) ≤
        (∑ i : Fin N, ∑ x : Bits N,
          (μ.mass x * (2*α^4+2*α^2) +
            2*(μ.mass x * (if α^2 < |r ((List.ofFn x).take i.val) -
              nextOne μ ((List.ofFn x).take i.val)| then 1 else 0)))) / N := by
      unfold squareError expectation
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hweighted i x)
        hNpos.le
    _ = (2*α^4+2*α^2) + 2*badProbability μ r (α^2) := by
      unfold badProbability expectation
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        μ.sum_mass]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hNpos]
    _ ≤ 2*α^4+4*α^2 := by linarith

/-- The error function `g` at the dyadic precision `dyadic a` is at most `12 * dyadic a`. -/
theorem g_dyadic_le (a : ℕ) (ha : 2 ≤ a) :
    g (dyadic a) ≤ 12*dyadic a := by
  have hpos : 0 < dyadic a := by
    unfold dyadic
    exact div_pos (by norm_num) (pow_pos (by norm_num) _)
  have hquarter : dyadic a ≤ 1 / 4 := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ a := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hone : 0 < 1 - dyadic a := by linarith
  have hden : 0 < dyadic a * (1 - dyadic a) * Real.log 2 :=
    mul_pos (mul_pos hpos hone) (by linarith)
  have hratio : 2 * (dyadic a)^2 + 4 ≤
      12 * ((1 - dyadic a) * Real.log 2) := by
    nlinarith [mul_nonneg hone.le (sub_nonneg.mpr hlog),
      mul_nonneg hpos.le (sub_nonneg.mpr hquarter)]
  unfold g
  apply (div_le_iff₀ hden).2
  nlinarith [mul_le_mul_of_nonneg_left hratio (sq_nonneg (dyadic a))]

/-- A predictor and its smoothing at precision `a` are valid kernels, the smoothed
probabilities lie strictly between `0` and `1`, and `0 < dyadic a ≤ 1/4`. -/
theorem predictor_kernel_bounds (U : MachineInterface) (L : Predictor U) (a : ℕ) (ha : 2 ≤ a) :
    ValidKernel L.oneProbability ∧ ValidKernel (smoothKernel L a) ∧
      (∀ z, 0 < smoothKernel L a z ∧ smoothKernel L a z < 1) ∧ 0 < dyadic a ∧ dyadic a ≤ 1/4 := by
  have hr : ValidKernel L.oneProbability := by
    intro z
    exact ⟨coinProbability_nonneg _ _, coinProbability_le_one _ _⟩
  have hpos : 0 < dyadic a := by
    unfold dyadic
    exact div_pos (by norm_num) (pow_pos (by norm_num) _)
  have hquarter : dyadic a ≤ 1 / 4 := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ a := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hinterior : ∀ z, 0 < smoothKernel L a z ∧ smoothKernel L a z < 1 := by
    intro z
    obtain ⟨hz0, hz1⟩ := hr z
    have hcoef : 0 ≤ 1 - 2 * dyadic a := by linarith
    change 0 < dyadic a + (1 - 2 * dyadic a) * L.oneProbability z ∧
      dyadic a + (1 - 2 * dyadic a) * L.oneProbability z < 1
    constructor
    · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg hcoef hz0)
    · have hmul := mul_le_mul_of_nonneg_left hz1 hcoef
      nlinarith
  refine ⟨hr, ?_, hinterior, hpos, hquarter⟩
  intro z
  exact ⟨(hinterior z).1.le, (hinterior z).2.le⟩

/-- The average divergence of `μ` from the `α`-smoothed kernel is at most the square error
divided by `α (1 - α) ln 2`. -/
theorem reverseKL_average {N : ℕ} (μ : FiniteLaw N) (hN : 0 < N) (r : Kernel) (α : ℝ)
    (hα : 0 < α ∧ α ≤ 1 / 4) (hr : ValidKernel r)
    (h_binaryKL_le_square : ∀ (p q : ℝ) (_hp : p ∈ Set.Icc 0 1) (_hq : 0 < q ∧ q < 1),
    binaryKLBits p q ≤ (p - q) ^ 2 / (q * (1 - q) * Real.log 2))
    (h_nextOne_mem_Icc : ∀ {N : ℕ} (μ : FiniteLaw N) (z : Word),
    nextOne μ z ∈ Set.Icc 0 1) :
    avgKL μ (fun z => smooth α (r z)) ≤
      squareError μ (fun z => smooth α (r z)) / (α * (1 - α) * Real.log 2) := by
  classical
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : 0 < 1 - α := by linarith [hα.2]
  have hden : 0 < α * (1 - α) * Real.log 2 :=
    mul_pos (mul_pos hα.1 hone) hlog
  have hpoint (z : Word) :
      binaryKLBits (nextOne μ z) (smooth α (r z)) ≤
        (smooth α (r z) - nextOne μ z)^2 / (α * (1 - α) * Real.log 2) := by
    obtain ⟨hr0, hr1⟩ := hr z
    have hcoef : 0 ≤ 1 - 2 * α := by linarith [hα.2]
    have hbounds : α ≤ smooth α (r z) ∧ smooth α (r z) ≤ 1 - α := by
      unfold smooth
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg hcoef hr0)
      · have hmul := mul_le_mul_of_nonneg_left hr1 hcoef
        nlinarith
    have hq : 0 < smooth α (r z) ∧ smooth α (r z) < 1 := by
      constructor <;> linarith [hbounds.1, hbounds.2, hα.1]
    have hprod : α * (1 - α) ≤ smooth α (r z) * (1 - smooth α (r z)) := by
      have hm := mul_nonneg (sub_nonneg.mpr hbounds.1) (sub_nonneg.mpr hbounds.2)
      nlinarith
    calc
      _ ≤ (nextOne μ z - smooth α (r z))^2 /
          (smooth α (r z) * (1 - smooth α (r z)) * Real.log 2) :=
        h_binaryKL_le_square _ _ (h_nextOne_mem_Icc μ z) hq
      _ ≤ (nextOne μ z - smooth α (r z))^2 / (α * (1 - α) * Real.log 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden
          (mul_le_mul_of_nonneg_right hprod hlog.le)
      _ = _ := by congr 1; ring
  calc
    avgKL μ (fun z => smooth α (r z)) ≤
        (∑ i : Fin N, expectation μ (fun x =>
          (smooth α (r ((List.ofFn x).take i.val)) -
            nextOne μ ((List.ofFn x).take i.val))^2 /
              (α * (1 - α) * Real.log 2))) / N := by
      unfold avgKL expectation
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hpoint _) (μ.nonneg x)) hNpos.le
    _ = squareError μ (fun z => smooth α (r z)) /
        (α * (1 - α) * Real.log 2) := by
      unfold squareError expectation
      simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      ring

/-- The bad-event probability is one minus the good-event probability. -/
theorem good_bad_complement (U : MachineInterface) (L : Predictor U) {N : ℕ}
    (μ : FiniteLaw N) (hN : 0 < N) (ε : ℝ) :
    badProbability μ L.oneProbability ε = 1 - goodEventProbability L μ ε := by
  classical
  unfold badProbability goodEventProbability expectation GoodAt
  have hsplit (i : Fin N) (x : Bits N) :
      μ.mass x * (if ε < |L.oneProbability ((List.ofFn x).take i.val) -
          nextOne μ ((List.ofFn x).take i.val)| then 1 else 0) =
        μ.mass x - μ.mass x *
          (if |L.oneProbability ((List.ofFn x).take i.val) -
              nextOne μ ((List.ofFn x).take i.val)| ≤ ε then 1 else 0) := by
    by_cases h : |L.oneProbability ((List.ofFn x).take i.val) -
        nextOne μ ((List.ofFn x).take i.val)| ≤ ε
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  simp_rw [hsplit, Finset.sum_sub_distrib, μ.sum_mass]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [sub_div, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]

/-- If the good event has probability at least `1 - α²`, the average divergence of `μ` from
the smoothed predictor is at most `g α ≤ 12 α`. -/
theorem smoothed_avgKL_le (U : MachineInterface) (L : Predictor U) {N : ℕ}
    (μ : FiniteLaw N) (hN : 0 < N) (a : ℕ) (ha : 2 ≤ a) (α : ℝ) (hα : α = dyadic a)
    (hgood : 1 - α ^ 2 ≤ goodEventProbability L μ (α ^ 2)) :
    avgKL μ (smoothKernel L a) ≤ g α ∧ g α ≤ 12*α := by
  subst α
  obtain ⟨hr,hK,hinterior,hpos,hquarter⟩ := predictor_kernel_bounds U L a ha
  have hbad := good_bad_complement U L μ hN ((dyadic a)^2)
  have hs := smoothed_squareError_le μ hN L.oneProbability hr (dyadic a) ⟨hpos,hquarter⟩
    (by linarith)
  have hav := reverseKL_average μ hN L.oneProbability (dyadic a) ⟨hpos,hquarter⟩ hr
    binaryKL_le_square nextOne_mem_Icc
  refine ⟨le_trans hav ?_, g_dyadic_le a ha⟩
  change squareError μ (fun z => smooth (dyadic a) (L.oneProbability z)) / _ ≤ _
  unfold g
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hone : 0 < 1-dyadic a := by linarith
  exact div_le_div_of_nonneg_right hs (le_of_lt (mul_pos (mul_pos hpos hone) hlog))

/-- The accepted mass of a prefix `v` is the sum of the prefix masses of `v ++ [false]` and
`v ++ [true]`. -/
theorem survivalMass_eq (U : MachineInterface)
    (t : ℕ) (z v : Word) :
    acceptedMass U t z v = prefixQ U t z (v++[false]) + prefixQ U t z (v++[true]) := by
  classical
  have hsplit (v raw : Word) :
      (if (hnAcceptedBit v raw).isSome = true then (1 : ℝ) else 0) =
        (if raw.take (v ++ [false]).length = v ++ [false] then 1 else 0) +
        (if raw.take (v ++ [true]).length = v ++ [true] then 1 else 0) := by
    induction v generalizing raw with
    | nil =>
        cases raw with
        | nil => simp [hnAcceptedBit]
        | cons b raw => cases b <;> simp [hnAcceptedBit]
    | cons b v ih =>
        cases raw with
        | nil => simp [hnAcceptedBit]
        | cons c raw =>
            by_cases h : c = b
            · subst c
              simpa [hnAcceptedBit] using ih raw
            · simp [hnAcceptedBit, List.cons.injEq, h]
  unfold acceptedMass prefixQ coinProbability
  rw [← add_div, ← Finset.sum_add_distrib]
  exact congrArg (fun a : ℝ => a / (Fintype.card (Bits t) : ℝ))
    (Finset.sum_congr rfl fun r _ => by
      convert hsplit v (U.qEval t z r) using 1 <;> congr)

/-- The survivor's conditional probability of a one lies in `[0, 1]`. -/
theorem survivorOne_mem_Icc (U : MachineInterface)
    (t : ℕ) (z v : Word) :
    survivorOne U t z v ∈ Set.Icc 0 1 := by
  have hzero : 0 ≤ prefixQ U t z (v ++ [false]) :=
    coinProbability_nonneg _ _
  have hone : 0 ≤ prefixQ U t z (v ++ [true]) :=
    coinProbability_nonneg _ _
  dsimp only [survivorOne]
  split_ifs with h
  · exact ⟨div_nonneg hone h.le,
      (div_le_one h).mpr (le_add_of_nonneg_left hzero)⟩
  · norm_num

/-- The survivor law dominates the observed output mass on words of length at most `n`. -/
theorem survivorLaw_prefix_dominates (U : MachineInterface)
    (t : ℕ) (z w : Word) :
    qMass U t w z ≤ wordProbability (survivorOne U t z) [] w := by
  classical
  have hsplit (v raw : Word) :
      (if raw.take (v ++ [false]).length = v ++ [false] then (1 : ℝ) else 0) +
        (if raw.take (v ++ [true]).length = v ++ [true] then 1 else 0) ≤
      (if raw.take v.length = v then 1 else 0) := by
    induction v generalizing raw with
    | nil =>
        cases raw with
        | nil => simp
        | cons b raw => cases b <;> simp
    | cons b v ih =>
        cases raw with
        | nil => simp
        | cons c raw =>
            by_cases h : c = b
            · subst c
              simpa using ih raw
            · simp [List.cons.injEq, h]
  have hchildren (v : Word) :
      prefixQ U t z (v ++ [false]) + prefixQ U t z (v ++ [true]) ≤
        prefixQ U t z v := by
    unfold prefixQ coinProbability
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro r hr
    convert hsplit v (U.qEval t z r) using 1 <;> congr
  have hbit (v : Word) (b : Bool) :
      0 ≤ bitProb (survivorOne U t z v) b := by
    obtain ⟨h0, h1⟩ := survivorOne_mem_Icc U t z v
    cases b <;> simp only [bitProb, Bool.false_eq_true, ite_false, ite_true]
    · linarith
    · exact h0
  have hbranch (v : Word) (b : Bool) :
      (prefixQ U t z (v ++ [false]) + prefixQ U t z (v ++ [true])) *
          bitProb (survivorOne U t z v) b = prefixQ U t z (v ++ [b]) := by
    have h0 : 0 ≤ prefixQ U t z (v ++ [false]) := coinProbability_nonneg _ _
    have h1 : 0 ≤ prefixQ U t z (v ++ [true]) := coinProbability_nonneg _ _
    by_cases hs : 0 < prefixQ U t z (v ++ [false]) + prefixQ U t z (v ++ [true])
    · cases b <;> simp only [bitProb, survivorOne, hs, ite_true,
        Bool.false_eq_true, ite_false] <;> field_simp [ne_of_gt hs]
      ring
    · have hz0 : prefixQ U t z (v ++ [false]) = 0 := by linarith
      have hz1 : prefixQ U t z (v ++ [true]) = 0 := by linarith
      cases b <;> simp [hz0, hz1]
  have hstep (K : Kernel) (v : Word) (b : Bool) :
      wordProbability K [] (v ++ [b]) =
        wordProbability K [] v * bitProb (K v) b := by
    have hsnoc (m : ℕ) (x : Bits m) :
        wordProbability K [] (List.ofFn (Fin.snoc x b)) =
          wordProbability K [] (List.ofFn x) * bitProb (K (List.ofFn x)) b := by
      have hx : List.ofFn (Fin.snoc x b) = List.ofFn x ++ [b] := by
        rw [List.ofFn_succ_last]
        simp
      have ht (i : Fin m) :
          (List.ofFn x ++ [b]).take i.val = (List.ofFn x).take i.val :=
        List.take_append_of_le_length (by
          simp only [List.length_ofFn]
          exact Nat.le_of_lt i.isLt)
      rw [close_helper_wordProbability_product, close_helper_wordProbability_product,
        Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last,
        hx, ht]
      simp
    have hv : List.ofFn (Fin.snoc v.get b) = v ++ [b] := by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get]
    simpa only [hv, List.ofFn_get] using hsnoc v.length v.get
  have hdom (v : Word) : prefixQ U t z v ≤ wordProbability (survivorOne U t z) [] v := by
    induction v using List.reverseRecOn with
    | nil =>
        simpa [wordProbability, prefixQ] using
          (coinProbability_le_one t (fun _ => True))
    | append_singleton v b ih =>
        rw [hstep]
        calc
          prefixQ U t z (v ++ [b]) =
              (prefixQ U t z (v ++ [false]) + prefixQ U t z (v ++ [true])) *
                bitProb (survivorOne U t z v) b := (hbranch v b).symm
          _ ≤ prefixQ U t z v * bitProb (survivorOne U t z v) b :=
            mul_le_mul_of_nonneg_right (hchildren v) (hbit v b)
          _ ≤ wordProbability (survivorOne U t z) [] v *
                bitProb (survivorOne U t z v) b :=
            mul_le_mul_of_nonneg_right ih (hbit v b)
  apply le_trans _ (hdom w)
  unfold qMass prefixQ coinProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro r hr
  by_cases h : U.qEval t z r = w
  · simp [h]
  · simp only [h, ite_false]
    split_ifs <;> norm_num

/-- Once the time bound reaches `settings.literalTime n`, every prefix shorter than `n` has
accepted mass at least `2 ^ (-(literalSlope * n + literalOffset))`. -/
theorem survival_acceptance_lower (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n t : ℕ) (z v : Word) (hv : v.length < n) (ht : settings.literalTime n ≤ t) :
    (2:ℝ)^(-((settings.literalSlope*n+settings.literalOffset:ℕ):ℝ)) ≤ acceptedMass U t z v := by
  classical
  have hw : (v ++ [false]).length ≤ n := by
    simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt hv
  have hlower := (literal_qMass_lower U settings hreal.literals hreal.literal_bounds
    n t (v ++ [false]) z ht hw).2
  have hmass : qMass U t (v ++ [false]) z ≤ prefixQ U t z (v ++ [false]) := by
    unfold qMass prefixQ coinProbability
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro r hr
    by_cases h : U.qEval t z r = v ++ [false]
    · simp [h]
    · simp only [h, ite_false]
      split_ifs <;> norm_num
  rw [survivalMass_eq U t z v]
  exact le_trans hlower (le_trans hmass
    (le_add_of_nonneg_right (coinProbability_nonneg _ _)))

/-- The probability that the first accepted trial among `R` outputs a one is
`(1 - (1 - acceptedMass) ^ R)` times the survivor's probability of a one. -/
theorem firstSuccess_law (U : MachineInterface)
    (t R : ℕ) (z v : Word) (hs : 0 < acceptedMass U t z v) :
    uniformProbability (fun r : Fin R → Bits t => rejectionBit U t R z v r = true) =
      (1-(1-acceptedMass U t z v)^R)*survivorOne U t z v := by
  classical
  have htrue (v raw : Word) :
      hnAcceptedBit v raw = some true ↔
        raw.take (v ++ [true]).length = v ++ [true] := by
    induction v generalizing raw with
    | nil =>
        cases raw with
        | nil => simp [hnAcceptedBit]
        | cons b raw => cases b <;> simp [hnAcceptedBit]
    | cons b v ih =>
        cases raw with
        | nil => simp [hnAcceptedBit]
        | cons c raw =>
            by_cases h : c = b
            · subst c
              simpa [hnAcceptedBit] using ih raw
            · simp [hnAcceptedBit, List.cons.injEq, h]
  let C : ℝ := Fintype.card (Bits t)
  let a : ℝ := ∑ r : Bits t,
    if hnAcceptedBit v (U.qEval t z r) = some true then 1 else 0
  let d : ℝ := ∑ r : Bits t,
    if hnAcceptedBit v (U.qEval t z r) = none then 1 else 0
  let q (n : ℕ) : ℝ := ∑ r : Fin n → Bits t,
    if rejectionBit U t n z v r = true then 1 else 0
  have hC : C ≠ 0 := by
    dsimp only [C]
    exact_mod_cast Fintype.card_ne_zero (α := Bits t)
  have hcard (n : ℕ) : (Fintype.card (Fin n → Bits t) : ℝ) = C ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have ha : a / C = prefixQ U t z (v ++ [true]) := by
    simp only [a, C, prefixQ, coinProbability, htrue]
    apply congrArg (fun s : ℝ => s / (Fintype.card (Bits t) : ℝ))
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> rfl
  have hd : d / C = 1 - acceptedMass U t z v := by
    have hcompl (r : Bits t) :
        (if hnAcceptedBit v (U.qEval t z r) = none then (1 : ℝ) else 0) =
          1 - (if (hnAcceptedBit v (U.qEval t z r)).isSome then 1 else 0) := by
      cases hnAcceptedBit v (U.qEval t z r) <;> simp
    dsimp only [d, acceptedMass, coinProbability]
    simp_rw [hcompl, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [sub_div, div_self hC]
    apply congrArg (fun s : ℝ => 1 - s / C)
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> rfl
  have hcount (n : ℕ) : q (n + 1) = C ^ n * a + d * q n := by
    have hpoint (r : Bits t) (tail : Fin n → Bits t) :
        (if rejectionBit U t (n + 1) z v (Fin.cons r tail) = true then (1 : ℝ) else 0) =
          (if hnAcceptedBit v (U.qEval t z r) = some true then 1 else 0) +
          (if hnAcceptedBit v (U.qEval t z r) = none then 1 else 0) *
            (if rejectionBit U t n z v tail = true then 1 else 0) := by
      cases h : hnAcceptedBit v (U.qEval t z r) with
      | none => simp [rejectionBit, List.ofFn_succ, h]
      | some b => cases b <;> simp [rejectionBit, List.ofFn_succ, h]
    calc
      q (n + 1) = ∑ r : Bits t, ∑ tail : Fin n → Bits t,
          if rejectionBit U t (n + 1) z v (Fin.cons r tail) = true then 1 else 0 := by
        dsimp only [q]
        rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bits t)).sum_comp
          (fun r => if rejectionBit U t (n + 1) z v r = true then (1 : ℝ) else 0)]
        rw [Fintype.sum_prod_type]
        rfl
      _ = C ^ n * a + d * q n := by
        simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        dsimp only [C, a, d, q]
  have hprob (n : ℕ) :
      uniformProbability (fun r : Fin n → Bits t => rejectionBit U t n z v r = true) =
        q n / C ^ n := by
    dsimp only [uniformProbability, q]
    rw [hcard]
    apply congrArg (fun s : ℝ => s / C ^ n)
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> rfl
  have hratio : prefixQ U t z (v ++ [true]) =
      acceptedMass U t z v * survivorOne U t z v := by
    unfold survivorOne
    rw [← survivalMass_eq U t z v, ite_eq_left hs]
    field_simp
  rw [hprob]
  induction R with
  | zero => simp [q, rejectionBit]
  | succ n ih =>
      have hrec : q (n + 1) / C ^ (n + 1) =
          a / C + (d / C) * (q n / C ^ n) := by
        rw [hcount, pow_succ]
        field_simp
      rw [hrec, ha, hd, ih, hratio, pow_succ]
      ring

/-- With `hnRepetitionCount settings n k` independent trials of acceptance probability at
least `s`, all trials fail with probability at most `1 / k`. -/
theorem hnRepetition_failure_le
    (settings : HNRejectionSettings)
    (n k : ℕ) (s : ℝ) (hk : 1 ≤ k)
    (hs : (2 : ℝ) ^ (-((settings.literalSlope * n + settings.literalOffset : ℕ) : ℝ)) ≤ s ∧
      s ≤ 1) :
    (1-s)^(hnRepetitionCount settings n k) ≤ 1/(k:ℝ) := by
  let C : ℕ := 2 ^ (settings.literalSlope * n + settings.literalOffset)
  let m : ℕ := Nat.log2 k + 1
  have hC : 0 < (C : ℝ) := by
    dsimp [C]
    positivity
  have hsC : (C : ℝ)⁻¹ ≤ s := by
    simpa only [C, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] using hs.1
  have hCs : 1 ≤ (C : ℝ) * s := by
    have h := mul_le_mul_of_nonneg_left hsC hC.le
    simpa only [mul_inv_cancel₀ (ne_of_gt hC)] using h
  have hbase : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hblock : (1 - s) ^ C ≤ (1 / 2 : ℝ) := by
    calc
      (1 - s) ^ C ≤ (Real.exp (-s)) ^ C :=
        pow_le_pow_left₀ hbase (Real.one_sub_le_exp_neg s) C
      _ = Real.exp (-((C : ℝ) * s)) := by
        rw [← Real.exp_natCast_mul, mul_neg]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg hCs)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hkm : (k : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_log2_self (n := k)).le
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  change (1 - s) ^ (C * m) ≤ 1 / (k : ℝ)
  calc
    (1 - s) ^ (C * m) = ((1 - s) ^ C) ^ m := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (pow_nonneg hbase C) hblock m
    _ = 1 / (2 : ℝ) ^ m := by rw [div_pow, one_pow]
    _ ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hkpos hkm

/-- The rejection sampler is realised by a polynomial-time predictor with the prescribed
one-probabilities. -/
theorem hnRejection_realized (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n c k : ℕ) (hn : 0 < n) :
    ∃ L : Predictor U, PolynomialClock L.clock ∧ ∀ h,
      L.oneProbability h = hnRejectionOneProbability U settings n c k h := by
  exact hreal.rejection_ppt n c k hn

/-- A predictor with the one-probabilities of the rejection sampler has its good-event
probability equal to that of the rejection sampler. -/
theorem rejection_good_transfer (U : MachineInterface)
    (settings : HNRejectionSettings)
    (n c k : ℕ) (L : Predictor U)
    (hlaw : ∀ h, L.oneProbability h = hnRejectionOneProbability U settings n c k h)
    {N : ℕ} (μ : FiniteLaw N) (ε : ℝ) :
    goodEventProbability L μ ε = hnRejectionGoodProbability U settings n c k μ ε := by
  classical
  simp only [goodEventProbability, hnRejectionGoodProbability, GoodAt, hlaw]

/-- Under a `q`-budget, the survivor kernel is valid and its support dominates the support
of `μ`. -/
theorem survivor_budget_support (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    {N : ℕ} (μ : FiniteLaw N) (n c : ℕ) (a : ℝ) (hn : 0 < n) (h : HasQBudget U μ n c a)
    (h_survivorLaw_prefix_dominates : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (t n : ℕ) (z w : Word) (_hw : w.length ≤ n),
    qMass U t w z ≤ wordProbability (survivorOne U t z) [] w)
    (h_survivorOne_mem_Icc : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (t : ℕ) (z v : Word),
    survivorOne U t z v ∈ Set.Icc 0 1) :
    ValidKernel (survivorKernel U n c) ∧ SupportDominates μ (survivorKernel U n c) := by
  classical
  have hK : ValidKernel (survivorKernel U n c) := by
    intro z
    exact h_survivorOne_mem_Icc U settings hreal _ _ _
  refine ⟨hK, ?_⟩
  obtain ⟨cost, hcost, _⟩ := h
  intro x hx
  rw [close_helper_wordProbability_product]
  apply Finset.prod_pos
  intro i hi
  obtain ⟨e, he, _⟩ := bit_block_bijection N n hn
  let j : Fin (blockCount N n) := (e i).1
  have hj : j.val = i.val / n := (he i).1
  have hlen : (blockWord x n j.val).length = min n (N - j.val * n) := by
    simp [blockWord]
  let k : Fin (blockWord x n j.val).length := ⟨i.val % n, by
    rw [hlen, ← (he i).2]
    exact (e i).2.isLt⟩
  have hw : (blockWord x n j.val).length ≤ n := by
    rw [hlen]
    exact min_le_left _ _
  have hp : 0 < wordProbability
      (survivorOne U (standardClock c (j.val * n)) (blockHistory x n j.val))
      [] (blockWord x n j.val) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) (-cost j x))
      (le_trans (hcost j x hx)
        (h_survivorLaw_prefix_dominates U settings hreal _ n _ _ hw))
  unfold wordProbability at hp
  have hf := Finset.prod_ne_zero_iff.mp (ne_of_gt hp) k (Finset.mem_univ k)
  have hstart : j.val * n ≤ i.val := by
    rw [hj]
    exact Nat.div_mul_le_self _ _
  have hsplit : j.val * n + k.val = i.val := by
    change j.val * n + i.val % n = i.val
    rw [hj]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val n
  have hk : k.val < n := Nat.mod_lt i.val hn
  have hhistory : ((List.ofFn x).take i.val).take (j.val * n) =
      blockHistory x n j.val := by
    simp only [blockHistory, List.take_take, Nat.min_eq_left hstart]
  have hprefix : ((List.ofFn x).take i.val).drop (j.val * n) =
      (blockWord x n j.val).take k.val := by
    simp only [blockWord, List.drop_take, List.take_take,
      Nat.min_eq_left hk.le]
    congr 1
    omega
  have hbit : (blockWord x n j.val).get k = x i := by
    change (((List.ofFn x).drop (j.val * n)).take n)[k.val] = x i
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    exact Fin.ext hsplit
  have hkernel : survivorKernel U n c ((List.ofFn x).take i.val) =
      survivorOne U (standardClock c (j.val * n)) (blockHistory x n j.val)
        ((blockWord x n j.val).take k.val) := by
    simp only [survivorKernel, List.length_take, List.length_ofFn,
      Nat.min_eq_left i.isLt.le, ← hj, hhistory, hprefix]
  have hnonneg : 0 ≤ bitProb
      (survivorKernel U n c ((List.ofFn x).take i.val)) (x i) := by
    obtain ⟨h0, h1⟩ := hK ((List.ofFn x).take i.val)
    cases x i <;> simp only [bitProb, Bool.false_eq_true, ite_false, ite_true]
    · linarith
    · exact h0
  apply lt_of_le_of_ne hnonneg
  simpa only [List.nil_append, hbit, ← hkernel, ne_comm] using hf

/-- Under a `q`-budget `a`, the cross entropy of `μ` against the survivor kernel is at most
`entropyBits μ + a * N`. -/
theorem survivor_crossEntropy_le (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    {N : ℕ} (μ : FiniteLaw N) (n c : ℕ) (a : ℝ) (hn : 0 < n) (h : HasQBudget U μ n c a)
    (h_survivorLaw_prefix_dominates : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (t n : ℕ) (z w : Word) (_hw : w.length ≤ n),
    qMass U t w z ≤ wordProbability (survivorOne U t z) [] w)
    (h_bit_block_bijection : ∀ (N n : ℕ) (_hn : 0 < n),
    ∃ e : Fin N ≃ (j : Fin (blockCount N n)) × Fin (min n (N - j.val * n)),
      (∀ i, (e i).1.val = i.val / n ∧ (e i).2.val = i.val % n) ∧
      (∀ p, (e.symm p).val = p.1.val * n + p.2.val))
    (h_qBudget_iff_log_le : ∀ (U : MachineInterface) (t : ℕ) (w z : Word) (b : ℝ)
      (_hQ : 0 < qMass U t w z),
    QBudget U t w z b ↔ -log2 (qMass U t w z) ≤ b) :
    crossEntropy μ (survivorKernel U n c) ≤ entropyBits μ+a*N := by
  classical
  obtain ⟨cost, hcost, havg⟩ := h
  obtain ⟨e, he, hinv⟩ := h_bit_block_bijection N n hn
  let B (x : Bits N) (j : Fin (blockCount N n)) : ℝ :=
    wordProbability
      (survivorOne U (standardClock c (j.val * n)) (blockHistory x n j.val))
      [] (blockWord x n j.val)
  have hpath (x : Bits N) :
      wordProbability (survivorKernel U n c) [] (List.ofFn x) = ∏ j, B x j := by
    rw [close_helper_wordProbability_product]
    rw [← e.symm.prod_comp (fun i : Fin N =>
      bitProb (survivorKernel U n c ((List.ofFn x).take i.val)) (x i))]
    rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro j hj
    have hlen : (blockWord x n j.val).length = min n (N - j.val * n) := by
      simp [blockWord]
    symm
    dsimp only [B, wordProbability]
    apply Fintype.prod_equiv (finCongr hlen)
    intro k
    let i : Fin N := e.symm ⟨j, finCongr hlen k⟩
    have hjdiv : j.val = i.val / n := by
      simpa only [i, Equiv.apply_symm_apply] using (he i).1
    have hidx : j.val * n + k.val = i.val := by
      simpa only [i, finCongr_apply, Fin.val_cast] using
        (hinv ⟨j, finCongr hlen k⟩).symm
    have hk : k.val < n := by
      have hlt : k.val < min n (N - j.val * n) := by
        simpa only [hlen] using k.isLt
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hstart : j.val * n ≤ i.val := by omega
    have hhistory : ((List.ofFn x).take i.val).take (j.val * n) =
        blockHistory x n j.val := by
      simp only [blockHistory, List.take_take, Nat.min_eq_left hstart]
    have hprefix : ((List.ofFn x).take i.val).drop (j.val * n) =
        (blockWord x n j.val).take k.val := by
      simp only [blockWord, List.drop_take, List.take_take, Nat.min_eq_left hk.le]
      congr 1
      omega
    have hbit : (blockWord x n j.val).get k = x i := by
      change (((List.ofFn x).drop (j.val * n)).take n)[k.val] = x i
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1
      exact Fin.ext hidx
    have hkernel : survivorKernel U n c ((List.ofFn x).take i.val) =
        survivorOne U (standardClock c (j.val * n)) (blockHistory x n j.val)
          ((blockWord x n j.val).take k.val) := by
      simp only [survivorKernel, List.length_take, List.length_ofFn,
        Nat.min_eq_left i.isLt.le, ← hjdiv, hhistory, hprefix]
    change bitProb
      (survivorOne U (standardClock c (j.val * n)) (blockHistory x n j.val)
        ([] ++ (blockWord x n j.val).take k.val))
      ((blockWord x n j.val).get k) =
        bitProb (survivorKernel U n c ((List.ofFn x).take i.val)) (x i)
    rw [List.nil_append, hbit, hkernel]
  apply le_trans ?_ havg
  unfold crossEntropy expectation
  apply Finset.sum_le_sum
  intro x hx
  by_cases hzero : μ.mass x = 0
  · simp [hzero]
  have hmass : 0 < μ.mass x := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hzero)
  have hQ (j : Fin (blockCount N n)) :
      0 < qMass U (standardClock c (j.val * n))
        (blockWord x n j.val) (blockHistory x n j.val) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hcost j x hmass)
  have hdom (j : Fin (blockCount N n)) :
      qMass U (standardClock c (j.val * n))
        (blockWord x n j.val) (blockHistory x n j.val) ≤ B x j :=
    h_survivorLaw_prefix_dominates U settings hreal _ n _ _
      (List.length_take_le n _)
  have hpos (j : Fin (blockCount N n)) : 0 < B x j :=
    lt_of_lt_of_le (hQ j) (hdom j)
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  change -log2 (wordProbability (survivorKernel U n c) [] (List.ofFn x)) ≤
    ∑ j, cost j x
  rw [hpath]
  have hlog : -log2 (∏ j, B x j) = ∑ j, -log2 (B x j) := by
    unfold log2
    rw [Real.log_prod (fun j _ => (hpos j).ne')]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hlog]
  apply Finset.sum_le_sum
  intro j hj
  have hmono : log2 (qMass U (standardClock c (j.val * n))
      (blockWord x n j.val) (blockHistory x n j.val)) ≤ log2 (B x j) :=
    div_le_div_of_nonneg_right (Real.log_le_log (hQ j) (hdom j))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact le_trans (neg_le_neg hmono)
    ((h_qBudget_iff_log_le U _ _ _ _ (hQ j)).mp (hcost j x hmass))

/-- Under a `q`-budget `a`, the average divergence of `μ` from the survivor kernel is at
most `a`. -/
theorem qBudget_avgKL_le (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    {N : ℕ} (μ : FiniteLaw N) (n c : ℕ) (a : ℝ) (hn : 0 < n)
    (hN : 0 < N) (h : HasQBudget U μ n c a) :
    avgKL μ (survivorKernel U n c) ≤ a := by
  obtain ⟨hK,hdom⟩ := survivor_budget_support U settings hreal μ n c a hn h
    (fun U _ _ t _ z w _ => survivorLaw_prefix_dominates U t z w)
    (fun U _ _ => survivorOne_mem_Icc U)
  have hce := survivor_crossEntropy_le U settings hreal μ n c a hn h
    (fun U _ _ t _ z w _ => survivorLaw_prefix_dominates U t z w) bit_block_bijection
    qBudget_iff_log_le
  rw [crossEntropy_chain μ _ hdom] at hce
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  nlinarith

/-- The startup mass is at most `(literalTime n + n) / N`. -/
theorem startupMass_le
    (settings : HNRejectionSettings)
    (n c N : ℕ) (hn : 0 < n) :
    startupMass settings n c N ≤ (settings.literalTime n+n:ℕ)/(N:ℝ) := by
  classical
  have hclock (s : ℕ) : s ≤ standardClock c s := by
    unfold standardClock
    refine le_trans ?_ (le_max_right _ _)
    by_cases hs : s = 0
    · simp [hs]
    · simpa only [pow_one] using
        (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hs) (show 1 ≤ c + 1 by omega))
  have hindex (i : Fin N)
      (hi : standardClock c (i.val / n * n) < settings.literalTime n) :
      i.val < settings.literalTime n + n := by
    have hstart := lt_of_le_of_lt (hclock (i.val / n * n)) hi
    have hmod := Nat.mod_lt i.val hn
    have hdiv : i.val / n * n + i.val % n = i.val := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod i.val n
    omega
  let rounds : Finset (Fin N) := Finset.univ.filter
    (fun i => standardClock c (i.val / n * n) < settings.literalTime n)
  have hcard : rounds.card ≤ settings.literalTime n + n := by
    calc
      rounds.card ≤ (Finset.range (settings.literalTime n + n)).card := by
        apply Finset.card_le_card_of_injOn Fin.val
        · intro i hi
          exact Finset.mem_range.mpr (hindex i (Finset.mem_filter.mp hi).2)
        · intro i hi j hj hij
          exact Fin.ext hij
      _ = settings.literalTime n + n := Finset.card_range _
  unfold startupMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    (∑ i : Fin N, if standardClock c (i.val / n * n) < settings.literalTime n
        then (1 : ℝ) else 0) = (rounds.card : ℝ) := by
      simp [rounds]
    _ ≤ ((settings.literalTime n + n : ℕ) : ℝ) := Nat.cast_le.mpr hcard

/-- Off the startup, the rejection sampler's one-probability is within `1 / k` of the
survivor kernel. -/
theorem rejection_offStartup (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n c k : ℕ) (hn : 0 < n) (hk : 1 ≤ k)
    (h_survivorOne_mem_Icc : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (t : ℕ) (z v : Word),
    survivorOne U t z v ∈ Set.Icc 0 1)
    (h_survival_acceptance_lower : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n t : ℕ) (z v : Word) (_hv : v.length < n) (_ht : settings.literalTime n ≤ t),
    (2 : ℝ) ^ (-((settings.literalSlope * n + settings.literalOffset : ℕ) : ℝ)) ≤
      acceptedMass U t z v)
    (h_firstSuccess_law : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (t R : ℕ) (z v : Word) (_hs : 0 < acceptedMass U t z v),
    uniformProbability (fun r : Fin R → Bits t => rejectionBit U t R z v r = true) =
      (1-(1-acceptedMass U t z v)^R)*survivorOne U t z v)
    (h_hnRepetition_failure_le : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n k : ℕ) (s : ℝ) (_hk : 1 ≤ k)
    (_hs : (2 : ℝ) ^ (-((settings.literalSlope * n + settings.literalOffset : ℕ) : ℝ)) ≤ s ∧
      s ≤ 1),
    (1-s)^(hnRepetitionCount settings n k) ≤ 1/(k:ℝ)) :
    OffStartupClose settings n c (hnRejectionOneProbability U settings n c k)
      (survivorKernel U n c) (1 / (k : ℝ)) := by
  classical
  intro h hstartup
  let j := h.length / n * n
  let t := standardClock c j
  let z := h.take j
  let v := h.drop j
  have ht : settings.literalTime n ≤ t := Nat.le_of_not_gt hstartup
  have hv : v.length < n := by
    dsimp only [v, j]
    rw [List.length_drop, ← Nat.mod_eq_sub_div_mul]
    exact Nat.mod_lt _ hn
  have hlower := h_survival_acceptance_lower U settings hreal n t z v hv ht
  have hpositive : 0 < acceptedMass U t z v :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlower
  have hupper : acceptedMass U t z v ≤ 1 := coinProbability_le_one _ _
  have hsurvivor := h_survivorOne_mem_Icc U settings hreal t z v
  have hfailure := h_hnRepetition_failure_le U settings hreal n k
    (acceptedMass U t z v) hk ⟨hlower, hupper⟩
  have hgate : ¬(n = 0 ∨
      standardClock c (h.length / n * n) < settings.literalTime n) := by
    rintro (hzero | htime)
    · exact Nat.ne_of_gt hn hzero
    · exact hstartup htime
  have hlaw : hnRejectionOneProbability U settings n c k h =
      (1 - (1 - acceptedMass U t z v) ^ hnRepetitionCount settings n k) *
        survivorOne U t z v := by
    rw [← h_firstSuccess_law U settings hreal t (hnRepetitionCount settings n k)
      z v hpositive]
    dsimp only [hnRejectionOneProbability, hnRejectionOutput, uniformProbability,
      rejectionBit, j, t, z, v]
    simp only [ite_eq_right hgate]
    apply congrArg (fun a : ℝ =>
      a / (Fintype.card (Fin (hnRepetitionCount settings n k) → Bits t) : ℝ))
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> rfl
  have hfailure_nonneg :
      0 ≤ (1 - acceptedMass U t z v) ^ hnRepetitionCount settings n k :=
    pow_nonneg (sub_nonneg.mpr hupper) _
  change |hnRejectionOneProbability U settings n c k h - survivorOne U t z v| ≤ _
  rw [hlaw]
  have herr :
      (1 - (1 - acceptedMass U t z v) ^ hnRepetitionCount settings n k) *
          survivorOne U t z v - survivorOne U t z v =
        -((1 - acceptedMass U t z v) ^ hnRepetitionCount settings n k *
          survivorOne U t z v) := by ring
  rw [herr, abs_neg, abs_of_nonneg (mul_nonneg hfailure_nonneg hsurvivor.1)]
  calc
    (1 - acceptedMass U t z v) ^ hnRepetitionCount settings n k *
        survivorOne U t z v ≤
        (1 - acceptedMass U t z v) ^ hnRepetitionCount settings n k := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hsurvivor.2 hfailure_nonneg
    _ ≤ 1 / (k : ℝ) := hfailure

/-- Numerical bounds for the tolerance `d = min δ (1/2)` and the accuracy index
`hnAccuracyIndex δ`: `0 < d ≤ δ`, `1/k ≤ d/2` and `ln 2 · (d³/8) / (2 (d/2)²) ≤ d/2`. -/
theorem rejection_tolerance (δ : ℝ) (hδ : 0 < δ) :
    let d := min δ (1/2);
      0 < d ∧ d ≤ δ ∧ 1 ≤ hnAccuracyIndex δ ∧ 1/(hnAccuracyIndex δ:ℝ) ≤ d/2 ∧
      Real.log 2*(d^3/8)/(2*(d/2)^2) ≤ d/2 := by
  let d : ℝ := min δ (1/2)
  change 0 < d ∧ d ≤ δ ∧ 1 ≤ hnAccuracyIndex δ ∧
    1/(hnAccuracyIndex δ:ℝ) ≤ d/2 ∧
    Real.log 2*(d^3/8)/(2*(d/2)^2) ≤ d/2
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hk : 1 ≤ hnAccuracyIndex δ := le_max_left _ _
  have hkr : 0 < (hnAccuracyIndex δ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hceil : 2 / d ≤ (hnAccuracyIndex δ : ℝ) := by
    refine (Nat.le_ceil (2 / d)).trans ?_
    change (⌈2 / d⌉₊ : ℝ) ≤ (max 1 ⌈2 / d⌉₊ : ℕ)
    exact_mod_cast (le_max_right 1 ⌈2 / d⌉₊)
  have hmul : 2 ≤ (hnAccuracyIndex δ : ℝ) * d :=
    (div_le_iff₀ hd).mp hceil
  have hrecip : 1/(hnAccuracyIndex δ:ℝ) ≤ d/2 := by
    apply (div_le_iff₀ hkr).mpr
    nlinarith
  refine ⟨hd, min_le_left _ _, hk, hrecip, ?_⟩
  have hcancel : Real.log 2*(d^3/8)/(2*(d/2)^2) = Real.log 2*d/4 := by
    field_simp [ne_of_gt hd]
    ring
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [hcancel]
  nlinarith [mul_le_mul_of_nonneg_right hlog (le_of_lt hd)]

/-- If the bad event for the rejection sampler at tolerance `τ + ρ ≤ δ` has probability at
most `δ`, the good probability at `δ` is at least `1 - δ`. -/
theorem rejection_good_of_bad (U : MachineInterface)
    (settings : HNRejectionSettings)
    {N : ℕ} (μ : FiniteLaw N) (hN : 0 < N) (n c k : ℕ) (τ ρ δ : ℝ)
    (hsmall : τ + ρ ≤ δ)
    (hbad : badProbability μ (hnRejectionOneProbability U settings n c k) (τ + ρ) ≤ δ) :
    1-δ ≤ hnRejectionGoodProbability U settings n c k μ δ := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let err (i : Fin N) (x : Bits N) : ℝ :=
    |hnRejectionOneProbability U settings n c k ((List.ofFn x).take i.val) -
      nextOne μ ((List.ofFn x).take i.val)|
  have hcover (i : Fin N) (x : Bits N) :
      μ.mass x ≤ μ.mass x * (if τ+ρ < err i x then 1 else 0) +
        μ.mass x * (if err i x ≤ δ then 1 else 0) := by
    by_cases hb : τ+ρ < err i x <;> by_cases hg : err i x ≤ δ <;>
      simp [hb, hg] <;> linarith [μ.nonneg x]
  have hsum : (N : ℝ) ≤
      (∑ i : Fin N, ∑ x : Bits N, μ.mass x * (if τ+ρ < err i x then 1 else 0)) +
      (∑ i : Fin N, ∑ x : Bits N, μ.mass x * (if err i x ≤ δ then 1 else 0)) := by
    calc
      (N : ℝ) = ∑ i : Fin N, ∑ x : Bits N, μ.mass x := by simp [μ.sum_mass]
      _ ≤ ∑ i : Fin N, ∑ x : Bits N,
          (μ.mass x * (if τ+ρ < err i x then 1 else 0) +
            μ.mass x * (if err i x ≤ δ then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hcover i x
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hprob : 1 ≤ badProbability μ (hnRejectionOneProbability U settings n c k) (τ+ρ) +
      hnRejectionGoodProbability U settings n c k μ δ := by
    unfold badProbability expectation hnRejectionGoodProbability
    rw [← add_div]
    exact (le_div_iff₀ hNpos).2 (by simpa only [one_mul] using hsum)
  linarith

/-- For every real `x` and `δ > 0`, the ratio `x / N` is at most `δ / 4` for all large `N`. -/
theorem eventually_div_le
    (x δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → x/(N:ℝ) ≤ δ/4 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x / (δ / 4))
  refine ⟨max 1 n, le_max_left _ _, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1)
      (le_trans (le_max_left 1 n) hN))
  have hnN : (n : ℝ) ≤ N := by
    exact_mod_cast (le_trans (le_max_right 1 n) hN)
  have hδ4 : 0 < δ / 4 := by positivity
  apply (div_le_iff₀ hNpos).2
  have hx : x < (n : ℝ) * (δ / 4) := (div_lt_iff₀ hδ4).1 hn
  nlinarith

/-- A `q`-compressible source has rejection-sampler parameters `n`, `c` for which the good
probability is at least `1 - δ` for all large `N`. -/
theorem qCompressible_rejection_parameters (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (h : QCompressible U X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n c N₀ : ℕ, 0 < n ∧ 1 ≤ N₀ ∧ ∀ N, N₀ ≤ N →
      1-δ ≤ hnRejectionGoodProbability U settings n c (hnAccuracyIndex δ) (X N) δ := by
  let d : ℝ := min δ (1/2)
  obtain ⟨hd,hdd,hk,hrec,hnum⟩ := rejection_tolerance δ hδ
  change 0 < d at hd
  obtain ⟨n,c,N₁,hn,hN₁,hbudget⟩ := h (d^3/8) (by positivity)
  obtain ⟨N₂,hN₂,htail⟩ := eventually_div_le (settings.literalTime n+n)
    (2*d) (by positivity)
  refine ⟨n,c,max N₁ N₂,hn,le_trans hN₁ (le_max_left _ _),?_⟩
  intro N hN
  have h1 := le_trans (le_max_left N₁ N₂) hN
  have h2 := le_trans (le_max_right N₁ N₂) hN
  have hNpos : 0 < N := lt_of_lt_of_le hN₁ h1
  have hb := hbudget N h1
  obtain ⟨hvalid,hdom⟩ := survivor_budget_support U settings hreal (X N) n c (d^3/8) hn hb
    (fun U _ _ t _ z w _ => survivorLaw_prefix_dominates U t z w)
    (fun U _ _ => survivorOne_mem_Icc U)
  have hav := qBudget_avgKL_le U settings hreal (X N) n c (d^3/8) hn hNpos hb
  have hclose := rejection_offStartup U settings hreal n c (hnAccuracyIndex δ) hn hk
    (fun U _ _ => survivorOne_mem_Icc U) survival_acceptance_lower
    (fun U _ _ => firstSuccess_law U) (fun _ settings _ => hnRepetition_failure_le settings)
  have hbad := prediction_failure_le (X N) hNpos settings n c _ _ hvalid hdom (d^3/8) (d/2)
    (1/(hnAccuracyIndex δ:ℝ)) (by positivity) hav hclose
  have hs := startupMass_le settings n c N hn
  have ht := htail N h2
  simp only [Nat.cast_add] at hs
  dsimp [d] at hbad ht
  apply rejection_good_of_bad U settings (X N) hNpos n c (hnAccuracyIndex δ) (d/2)
    (1/(hnAccuracyIndex δ:ℝ)) δ
  · linarith
  · linarith

/-- A `q`-compressible source is predictable by the rejection sampler. -/
theorem qCompressible_hnRejection (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (h : QCompressible U X) :
    HNRejectionPredictable U settings X := by
  intro δ hδ
  exact qCompressible_rejection_parameters U settings hreal X h δ hδ

/-- A source predictable by the rejection sampler is predictable. -/
theorem hnRejection_predictable (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (h : HNRejectionPredictable U settings X) :
    Predictable U X := by
  intro δ hδ
  obtain ⟨n,c,N₀,hn,hN₀,hgood⟩ := h δ hδ
  obtain ⟨L,hPPT,hlaw⟩ := hnRejection_realized U settings hreal n c (hnAccuracyIndex δ) hn
  refine ⟨L,hPPT,N₀,hN₀,?_⟩
  intro N hN
  rw [rejection_good_transfer U settings n c (hnAccuracyIndex δ) L hlaw]
  exact hgood N hN

/-- A `q`-compressible source is predictable. -/
theorem qCompressible_predictable (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (h : QCompressible U X) :
    Predictable U X := by
  exact hnRejection_predictable U settings hreal X (qCompressible_hnRejection U settings hreal X h)

/-- The probability that the smoothed sampler outputs a one on uniform coins is the smoothed
kernel `smoothKernel L a z`. -/
theorem smoothSampler_law (U : MachineInterface)
    (L : Predictor U) (a : ℕ) (ha : 2 ≤ a) (z : Word) :
    coinProbability (a + L.clock z.length) (fun r => sampleSmooth L a z (seedStream r) = true) =
      smoothKernel L a z := by
  classical
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  let t := L.clock z.length
  let S : ℝ := ∑ q : Bits t, if U.rEval t L.program z q = some [true] then 1 else 0
  have hout (q : Bits t) :
      ((U.rEval t L.program z q).getD []).headD false = true ↔
        U.rEval t L.program z q = some [true] := by
    obtain ⟨c, hc⟩ := L.total z q
    rw [hc]
    cases c <;> simp
  have hsample (p : Bits b) (c : Bool) (q : Bits t) :
      sampleSmooth L (b + 1) z (seedStream (Fin.append (Fin.snoc p c) q)) =
        if p = (fun _ => false) then c else ((U.rEval t L.program z q).getD []).headD false := by
    have hpref (i : Fin b) :
        seedStream (Fin.append (Fin.snoc p c) q) i.val = p i := by
      unfold seedStream
      rw [dite_eq_left (by omega)]
      change Fin.append (Fin.snoc p c) q (Fin.castAdd t i.castSucc) = p i
      simp
    have hbit : seedStream (Fin.append (Fin.snoc p c) q) b = c := by
      unfold seedStream
      rw [dite_eq_left (by omega)]
      change Fin.append (Fin.snoc p c) q (Fin.castAdd t (Fin.last b)) = c
      simp
    have htail :
        (fun i : Fin t => seedStream (Fin.append (Fin.snoc p c) q) (b + 1 + i.val)) = q := by
      funext i
      unfold seedStream
      rw [dite_eq_left (by omega)]
      change Fin.append (Fin.snoc p c) q (Fin.natAdd (b + 1) i) = q i
      simp
    have hall : (List.range b).all (fun i => !(seedStream (Fin.append (Fin.snoc p c) q) i)) = true ↔
        p = (fun _ => false) := by
      rw [List.all_eq_true]
      constructor
      · intro h
        funext i
        have hi := h i.val (List.mem_range.mpr i.isLt)
        rw [hpref] at hi
        simpa using hi
      · rintro rfl i hi
        rw [hpref ⟨i, List.mem_range.mp hi⟩]
        rfl
    simp only [sampleSmooth, Nat.add_sub_cancel, hbit]
    change (if (List.range b).all (fun i => !(seedStream (Fin.append (Fin.snoc p c) q) i)) = true
      then c else ((U.rEval t L.program z
        (fun i : Fin t => seedStream (Fin.append (Fin.snoc p c) q) (b+1+i.val))).getD []).headD
          false) = _
    simp only [hall, htail]
  have hcard (n : ℕ) : (Fintype.card (Bits n) : ℝ) = (2 : ℝ)^n := by
    simp [Bits]
  have hsum (A B : ℝ) :
      (∑ p : Bits b, if p = (fun _ => false) then A else B) = A + ((2 : ℝ)^b - 1)*B := by
    calc
      _ = ∑ p : Bits b, ((if p = (fun _ => false) then A-B else 0) + B) := by
        apply Finset.sum_congr rfl
        intro p _
        split <;> ring
      _ = _ := by
        simp [Finset.sum_add_distrib]
        ring
  have hinner (p : Bits b) (c : Bool) :
      (∑ q : Bits t, if sampleSmooth L (b+1) z
        (seedStream (Fin.append (Fin.snoc p c) q)) = true then (1 : ℝ) else 0) =
        if p = (fun _ => false) then (if c = true then (2 : ℝ)^t else 0) else S := by
    simp_rw [hsample]
    by_cases hp : p = (fun _ => false)
    · simp [hp]
    · simp only [hp, ite_false, hout]
      rfl
  have hcount :
      (∑ r : Bits (b+1+t), if sampleSmooth L (b+1) z (seedStream r) = true then (1 : ℝ) else 0) =
        (2 : ℝ)^t + 2*((2 : ℝ)^b-1)*S := by
    rw [← (Fin.appendEquiv (b+1) t).sum_comp, Fintype.sum_prod_type]
    rw [← (Fin.snocEquiv (fun _ : Fin (b+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    change (∑ c : Bool, ∑ p : Bits b, ∑ q : Bits t,
      if sampleSmooth L (b+1) z (seedStream (Fin.append (Fin.snoc p c) q)) = true
      then (1 : ℝ) else 0) = _
    simp_rw [hinner]
    simp [hsum]
    ring
  have hprob : (∑ r : Bits (b+1+t),
      if sampleSmooth L (b+1) z (seedStream r) = true then (1 : ℝ) else 0) /
      (Fintype.card (Bits (b+1+t)) : ℝ) =
        1/(2 : ℝ)^(b+1) + (1-2*(1/(2 : ℝ)^(b+1)))*(S/(Fintype.card (Bits t) : ℝ)) := by
    rw [hcount, hcard, hcard, pow_add, pow_succ]
    field_simp
  simp only [coinProbability, smoothKernel, smooth, dyadic, Predictor.oneProbability,
    programSuccess]
  convert hprob using 2
  · apply Finset.sum_congr rfl
    intro r _
    by_cases h : sampleSmooth L (b+1) z (seedStream r) = true <;> simp [h]
  · dsimp only [S]
    congr 2
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : U.rEval (L.clock z.length) L.program z q = some [true] <;> simp [t, h]

/-- The coding parameters `codingParams n a` are valid. -/
theorem codingParams_bounds
    (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a) :
    ValidCodingParams n a (codingParams n a) := by
  have hnext (x : ℕ) (hx : 0 < x) : x ≤ nextPower x ∧ nextPower x < 2*x := by
    by_cases hsmall : x ≤ 1
    · simp only [nextPower, ite_eq_left hsmall]
      omega
    · simp only [nextPower, ite_eq_right hsmall]
      constructor
      · have h := Nat.lt_log2_self (n := x-1)
        omega
      · rw [pow_succ]
        have h := Nat.log2_self_le (show x-1 ≠ 0 by omega)
        omega
  let x := max 16 (max (4*n) (4*2^a))
  have hx16 : 16 ≤ x := le_max_left _ _
  have hxn : 4*n ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hxa : 4*2^a ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have hl := hnext n hn
  have hr := hnext x (by omega)
  have hpow : 4 ≤ 2^a := by
    calc
      4 = (2:ℕ)^2 := by norm_num
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
  have hxcap : x ≤ 4*n*2^a := by
    dsimp only [x]
    refine max_le ?_ (max_le ?_ ?_) <;> nlinarith
  have hrcap : nextPower x ≤ 8*n*2^a := by
    calc
      nextPower x ≤ 2*x := le_of_lt hr.2
      _ ≤ 2*(4*n*2^a) := Nat.mul_le_mul_left 2 hxcap
      _ = 8*n*2^a := by ring
  have hlpos : (0:ℝ) < nextPower n := by exact_mod_cast (lt_of_lt_of_le hn hl.1)
  have hrpos : (0:ℝ) < nextPower x := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < x) hr.1)
  change ValidCodingParams n a
    ⟨nextPower n, nextPower x, 4*(nextPower x)^2, 2*nextPower n*nextPower x,
      32*nextPower n*(nextPower x)^3, (32*nextPower n*(nextPower x)^3)^3⟩
  refine ⟨hl.1, hl.2, hx16.trans hr.1, hxn.trans hr.1, hxa.trans hr.1,
    hrcap, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [gridStep, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [ne_of_gt hlpos, ne_of_gt hrpos]
    ring
  · simp only [tolerance, gridStep, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [ne_of_gt hlpos, ne_of_gt hrpos]
    ring

/-- The variance of the empirical frequency of `S` independent samples is at most
`1 / (4 S)`. -/
theorem empirical_variance_le
    (S : ℕ) (hS : 0 < S) (θ : ℝ) :
    empiricalVariance S θ ≤ 1/(4*(S:ℝ)) := by
  classical
  let centered (n : ℕ) (coins : Bits n) : ℝ :=
    ∑ i, ((if coins i then (1 : ℝ) else 0) - θ)
  have hweight (n : ℕ) (coins : Bits n) (b : Bool) :
      bernoulliWeight (n+1) θ (Fin.snoc coins b) =
        bernoulliWeight n θ coins * bitProb θ b := by
    simp [bernoulliWeight, Fin.prod_univ_castSucc]
  have hcentered (n : ℕ) (coins : Bits n) (b : Bool) :
      centered (n+1) (Fin.snoc coins b) =
        centered n coins + ((if b then (1 : ℝ) else 0) - θ) := by
    dsimp only [centered]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit (n : ℕ) (f : Bits (n+1) → ℝ) :
      (∑ coins : Bits (n+1), bernoulliWeight (n+1) θ coins * f coins) =
        ∑ coins : Bits n, bernoulliWeight n θ coins *
          ((1-θ) * f (Fin.snoc coins false) + θ * f (Fin.snoc coins true)) := by
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
      Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ coins : Bits n,
      bernoulliWeight (n+1) θ (Fin.snoc coins b) * f (Fin.snoc coins b)) = _
    simp only [hweight, Fintype.sum_bool, bitProb, Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro coins _
    ring
  have hmoments (n : ℕ) :
      (∑ coins : Bits n, bernoulliWeight n θ coins) = 1 ∧
      (∑ coins : Bits n, bernoulliWeight n θ coins * (centered n coins)^2) =
        (n : ℝ) * θ * (1-θ) := by
    induction n with
    | zero => simp [bernoulliWeight, centered, Bits]
    | succ n ih =>
      constructor
      · have h := hsplit n (fun _ => 1)
        simpa [ih.1] using h
      · rw [hsplit]
        simp only [hcentered, Bool.false_eq_true, ↓reduceIte]
        calc
          _ = ∑ coins : Bits n,
              (bernoulliWeight n θ coins * (centered n coins)^2 +
                θ*(1-θ)*bernoulliWeight n θ coins) := by
            apply Finset.sum_congr rfl
            intro coins _
            ring
          _ = (n : ℝ)*θ*(1-θ) + θ*(1-θ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, ih.2, mul_one]
          _ = ((n+1 : ℕ) : ℝ)*θ*(1-θ) := by
            push_cast
            ring
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hmean (coins : Bits S) :
      empiricalMean coins - θ = centered S coins / (S : ℝ) := by
    simp only [centered, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, empiricalMean]
    field_simp [ne_of_gt hSpos]
  have hvariance : empiricalVariance S θ = θ*(1-θ)/(S : ℝ) := by
    unfold empiricalVariance
    simp_rw [hmean, div_pow, div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul, (hmoments S).2]
    field_simp [ne_of_gt hSpos]
  rw [hvariance]
  have hbound : θ*(1-θ) ≤ (1 : ℝ)/4 := by
    nlinarith [sq_nonneg (θ - 1/2)]
  calc
    θ*(1-θ)/(S : ℝ) ≤ ((1 : ℝ)/4)/(S : ℝ) :=
      div_le_div_of_nonneg_right hbound (le_of_lt hSpos)
    _ = 1/(4*(S : ℝ)) := by ring

/-- By Chebyshev's inequality, `K ^ 3` samples estimate `θ` within `1 / K` except with
probability at most `1 / (4 K)`. -/
theorem empirical_markov (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (K : ℕ) (hK : 0 < K) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1)
    (h_empirical_variance_le : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (S : ℕ) (_hS : 0 < S) (θ : ℝ) (_hθ : θ ∈ Set.Icc 0 1),
    empiricalVariance S θ ≤ 1 / (4 * (S : ℝ))) :
    empiricalBad (K ^ 3) θ (1 / (K : ℝ)) ≤ 1 / (4 * (K : ℝ)) := by
  classical
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hthreshold : (0 : ℝ) < 1/(K : ℝ) := one_div_pos.mpr hKpos
  have hmarkov :
      empiricalBad (K^3) θ (1/(K : ℝ)) * (1/(K : ℝ))^2 ≤
        empiricalVariance (K^3) θ := by
    simp only [empiricalBad, empiricalVariance, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro coins _
    have hweight : 0 ≤ bernoulliWeight (K^3) θ coins := by
      unfold bernoulliWeight
      apply Finset.prod_nonneg
      intro i _
      unfold bitProb
      split <;> linarith [hθ.1, hθ.2]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hweight
    by_cases hbad : 1/(K : ℝ) < |empiricalMean coins - θ|
    · simp only [hbad, ite_true, one_mul]
      calc
        (1/(K : ℝ))^2 ≤ |empiricalMean coins - θ|^2 :=
          (sq_le_sq₀ (le_of_lt hthreshold) (abs_nonneg _)).mpr (le_of_lt hbad)
        _ = (empiricalMean coins - θ)^2 := sq_abs _
    · simp only [hbad, ite_false, zero_mul]
      exact sq_nonneg _
  calc
    empiricalBad (K^3) θ (1/(K : ℝ)) ≤
        empiricalVariance (K^3) θ / (1/(K : ℝ))^2 :=
      (le_div_iff₀ (sq_pos_of_pos hthreshold)).mpr hmarkov
    _ ≤ (1/(4*((K^3 : ℕ) : ℝ))) / (1/(K : ℝ))^2 :=
      div_le_div_of_nonneg_right
        (h_empirical_variance_le U settings hreal (K^3) (pow_pos hK 3) θ hθ)
        (sq_nonneg _)
    _ = 1/(4*(K : ℝ)) := by
      rw [Nat.cast_pow]
      field_simp [ne_of_gt hKpos]

/-- Estimating a probability `θ` from `K ^ 3` samples is accurate to within `1 / K` except
with probability at most `1 / (4 K)`. -/
theorem estimate_accuracy (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (K : ℕ) (hK : 0 < K) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 1) :
    empiricalBad (K ^ 3) θ (1 / (K : ℝ)) ≤ 1 / (4 * (K : ℝ)) := by
  exact empirical_markov U settings hreal K hK θ hθ
    (fun _ _ _ S hS θ _ => empirical_variance_le S hS θ)

/-- For each `θ` at most one rounding shift is bad. -/
theorem badShift_card_le_one
    (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (θ : ℝ) :
    (badShifts (codingParams n a) θ).card ≤ 1 := by
  classical
  let p := codingParams n a
  have hp : ValidCodingParams n a p := codingParams_bounds n a hn ha
  obtain ⟨hell, _, hR, _, _, _, _, hG, _, _, hMh, hwidth⟩ := hp
  have hellpos : (0 : ℝ) < p.ell := by exact_mod_cast (lt_of_lt_of_le hn hell)
  have hRpos : (0 : ℝ) < p.R := by exact_mod_cast (show 0 < p.R by omega)
  have hh : 0 < gridStep p := by unfold gridStep; positivity
  have hGpos : (0 : ℝ) < p.G := by rw [hG]; positivity
  have hGne : (p.G : ℝ) ≠ 0 := ne_of_gt hGpos
  have hspan (s t : Fin p.M) :
      2 * tolerance p + ((s.val : ℝ) - t.val) * gridStep p < 1 / (p.G : ℝ) := by
    have hs : (s.val : ℝ) + 1 ≤ p.M := by exact_mod_cast (show s.val + 1 ≤ p.M by omega)
    have hs' := mul_le_mul_of_nonneg_right hs (le_of_lt hh)
    have ht : 0 ≤ (t.val : ℝ) * gridStep p := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hh)
    linarith
  have hlower (s : Fin p.M) (j : Fin p.G)
      (hj : (j.val + 1 / 2 : ℝ) / (p.G : ℝ) ∈ Set.Icc
        (max 0 (θ - tolerance p) + s.val * gridStep p)
        (min 1 (θ + tolerance p) + s.val * gridStep p)) :
      θ - tolerance p + s.val * gridStep p ≤ (j.val + 1 / 2 : ℝ) / (p.G : ℝ) := by
    linarith [le_max_right 0 (θ - tolerance p), hj.1]
  have hupper (s : Fin p.M) (j : Fin p.G)
      (hj : (j.val + 1 / 2 : ℝ) / (p.G : ℝ) ∈ Set.Icc
        (max 0 (θ - tolerance p) + s.val * gridStep p)
        (min 1 (θ + tolerance p) + s.val * gridStep p)) :
      (j.val + 1 / 2 : ℝ) / (p.G : ℝ) ≤ θ + tolerance p + s.val * gridStep p := by
    linarith [min_le_right 1 (θ + tolerance p), hj.2]
  change (badShifts p θ).card ≤ 1
  apply Finset.card_le_one.mpr
  intro s hs t ht
  have hsbad := (Finset.mem_filter.mp hs).2
  have htbad := (Finset.mem_filter.mp ht).2
  unfold GoodShiftAt at hsbad htbad
  push Not at hsbad htbad
  obtain ⟨j, hj⟩ := hsbad
  obtain ⟨k, hk⟩ := htbad
  have hsjlo := hlower s j hj
  have hsjhi := hupper s j hj
  have htklo := hlower t k hk
  have htkhi := hupper t k hk
  have hindex (s t : Fin p.M) (j k : Fin p.G)
      (hjhi : (j.val + 1 / 2 : ℝ) / (p.G : ℝ) ≤ θ + tolerance p + s.val * gridStep p)
      (hklo : θ - tolerance p + t.val * gridStep p ≤ (k.val + 1 / 2 : ℝ) / (p.G : ℝ)) :
      j.val ≤ k.val := by
    have hdiff : (j.val : ℝ) - k.val < 1 := by
      calc
        (j.val : ℝ) - k.val =
            ((j.val + 1 / 2 : ℝ) / (p.G : ℝ) -
              (k.val + 1 / 2 : ℝ) / (p.G : ℝ)) * (p.G : ℝ) := by
          field_simp
          ring
        _ ≤ (2 * tolerance p + ((s.val : ℝ) - t.val) * gridStep p) * (p.G : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hGpos)
        _ < (1 / (p.G : ℝ)) * (p.G : ℝ) := mul_lt_mul_of_pos_right (hspan s t) hGpos
        _ = 1 := one_div_mul_cancel hGne
    have hlt : j.val < k.val + 1 := by exact_mod_cast (show (j.val : ℝ) < k.val + 1 by linarith)
    omega
  have hjk : j = k := Fin.ext (le_antisymm (hindex s t j k hsjhi htklo)
    (hindex t s k j htkhi hsjlo))
  subst k
  have hshift (s t : Fin p.M)
      (hlo : θ - tolerance p + s.val * gridStep p ≤ (j.val + 1 / 2 : ℝ) / (p.G : ℝ))
      (hhi : (j.val + 1 / 2 : ℝ) / (p.G : ℝ) ≤ θ + tolerance p + t.val * gridStep p) :
      s.val ≤ t.val := by
    by_contra h
    have hts : (t.val : ℝ) + 1 ≤ s.val := by exact_mod_cast (show t.val + 1 ≤ s.val by omega)
    have hts' := mul_le_mul_of_nonneg_right hts (le_of_lt hh)
    linarith
  exact Fin.ext (le_antisymm (hshift s t hsjlo htkhi) (hshift t s htklo hsjhi))

/-- A union bound over the at most `n` bit positions: some rounding shift is good for the
predictor on `z` and `w`, as at most one shift is bad per position. -/
theorem shift_union_bound (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (h_codingParams_bounds : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a),
    ValidCodingParams n a (codingParams n a))
    (h_badShift_card_le_one : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (θ : ℝ) (_hθ : θ ∈ Set.Icc 0 1),
    (badShifts (codingParams n a) θ).card ≤ 1) :
    ∃ s : Fin (codingParams n a).M, GoodShift L n a z w s := by
  classical
  let p := codingParams n a
  let B : Finset (Fin p.M) := Finset.univ.biUnion fun i : Fin w.length =>
    badShifts p (smoothKernel L a (z ++ w.take i.val))
  have hkernel : ValidKernel (smoothKernel L a) :=
    (predictor_kernel_bounds U L a ha).2.1
  have hcard : B.card ≤ w.length := by
    calc
      B.card ≤ ∑ i : Fin w.length,
          (badShifts p (smoothKernel L a (z ++ w.take i.val))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin w.length, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        exact h_badShift_card_le_one U settings hreal n a hn ha _ (hkernel _)
      _ = w.length := by simp
  have hp : ValidCodingParams n a p :=
    h_codingParams_bounds U settings hreal n a hn ha
  obtain ⟨hell, _, hR, _, _, _, hM, _⟩ := hp
  have hnM : n < p.M := by
    rw [hM]
    have hellpos : 0 < p.ell := lt_of_lt_of_le hn hell
    nlinarith
  have hlt : B.card < (Finset.univ : Finset (Fin p.M)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      lt_of_le_of_lt (le_trans hcard hw) hnM
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨s, ?_⟩
  intro i
  by_contra hbad
  apply hs
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩

/-- For every `z` and every `w` of length at most `n` there is a good rounding shift. -/
theorem exists_goodShift (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n) :
    ∃ s : Fin (codingParams n a).M, GoodShift L n a z w s := by
  exact shift_union_bound U settings hreal L n a hn ha z w hw
    (fun _ _ _ => codingParams_bounds)
    (fun _ _ _ n a hn ha θ _ => badShift_card_le_one n a hn ha θ)

/-- Two estimates within the tolerance of `θ` have the same rounding at a good shift. -/
theorem rounded_estimates_agree
    (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (θ v v' : ℝ)
    (hv0 : v ∈ Set.Icc 0 1)
    (hv1 : v' ∈ Set.Icc 0 1) (s : Fin (codingParams n a).M)
    (hs : GoodShiftAt (codingParams n a) θ s)
    (hv : |v - θ| ≤ tolerance (codingParams n a))
    (hv' : |v' - θ| ≤ tolerance (codingParams n a)) :
    roundClamp (codingParams n a) s.val v = roundClamp (codingParams n a) s.val v' := by
  let p := codingParams n a
  have hp : ValidCodingParams n a p := codingParams_bounds n a hn ha
  obtain ⟨_, _, hR, _, _, _, _, hG, _⟩ := hp
  have hGtwo : 2 ≤ p.G := by
    rw [hG]
    nlinarith
  have hGpos : (0 : ℝ) < p.G := by
    exact_mod_cast (show 0 < p.G by omega)
  have hno (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
      (hxθ : |x - θ| ≤ tolerance p) (hyθ : |y - θ| ≤ tolerance p) :
      ¬ roundIndex p s.val x < roundIndex p s.val y := by
    intro hlt
    let j := roundIndex p s.val x
    have hjone : 1 ≤ j := le_max_left _ _
    have hycap : roundIndex p s.val y ≤ p.G - 1 :=
      max_le (by omega) (min_le_left _ _)
    have hjcap : j < p.G - 1 := lt_of_lt_of_le hlt hycap
    have hxraw : ⌈(p.G : ℝ) * (x + s.val * gridStep p) - 1/2⌉₊ ≤ j := by
      have hmin : min (p.G - 1)
          ⌈(p.G : ℝ) * (x + s.val * gridStep p) - 1/2⌉₊ ≤ j :=
        le_max_right _ _
      omega
    have hyraw : j < ⌈(p.G : ℝ) * (y + s.val * gridStep p) - 1/2⌉₊ := by
      change j < max 1 (min (p.G - 1)
        ⌈(p.G : ℝ) * (y + s.val * gridStep p) - 1/2⌉₊) at hlt
      omega
    have hxceil := Nat.ceil_le.mp hxraw
    have hyceil := Nat.lt_ceil.mp hyraw
    have hblo : x + s.val * gridStep p ≤ (j + 1/2 : ℝ) / (p.G : ℝ) := by
      apply (le_div_iff₀ hGpos).mpr
      nlinarith only [hxceil]
    have hbhi : (j + 1/2 : ℝ) / (p.G : ℝ) < y + s.val * gridStep p := by
      apply (div_lt_iff₀ hGpos).mpr
      nlinarith only [hyceil]
    have hxlo : max 0 (θ - tolerance p) ≤ x := by
      apply max_le hx.1
      linarith [(abs_le.mp hxθ).1]
    have hyhi : y ≤ min 1 (θ + tolerance p) := by
      apply le_min hy.2
      linarith [(abs_le.mp hyθ).2]
    apply hs ⟨j, by change j < p.G; omega⟩
    exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hindex : roundIndex p s.val v = roundIndex p s.val v' :=
    le_antisymm (le_of_not_gt (hno v' v hv1 hv0 hv' hv))
      (le_of_not_gt (hno v v' hv0 hv1 hv hv'))
  change roundIndex p s.val v / (p.G : ℝ) = roundIndex p s.val v' / (p.G : ℝ)
  rw [hindex]

/-- A rounded and clamped estimate lies between `1 / G` and `1 - 1 / G`. -/
theorem roundedPair_positive
    (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (s : ℕ) (v : ℝ) :
    1/((codingParams n a).G:ℝ) ≤ roundClamp (codingParams n a) s v ∧
      roundClamp (codingParams n a) s v ≤ 1-1/((codingParams n a).G:ℝ) := by
  let p := codingParams n a
  have hp : ValidCodingParams n a p := codingParams_bounds n a hn ha
  obtain ⟨_, _, hR, _, _, _, _, hG, _⟩ := hp
  have hGtwo : 2 ≤ p.G := by
    rw [hG]
    nlinarith
  have hGpos : (0 : ℝ) < p.G := by
    exact_mod_cast (show 0 < p.G by omega)
  have hlow : 1 ≤ roundIndex p s v := by
    unfold roundIndex
    exact le_max_left _ _
  have hupp : roundIndex p s v + 1 ≤ p.G := by
    have hindex : roundIndex p s v ≤ p.G - 1 := by
      unfold roundIndex
      exact max_le (by omega) (min_le_left _ _)
    omega
  have hlow_real : (1 : ℝ) ≤ roundIndex p s v := by exact_mod_cast hlow
  have hupp_real : (roundIndex p s v : ℝ) + 1 ≤ p.G := by exact_mod_cast hupp
  change 1 / (p.G : ℝ) ≤ roundIndex p s v / (p.G : ℝ) ∧
    roundIndex p s v / (p.G : ℝ) ≤ 1 - 1 / (p.G : ℝ)
  constructor
  · exact div_le_div_of_nonneg_right hlow_real (le_of_lt hGpos)
  · calc
      roundIndex p s v / (p.G : ℝ) ≤ ((p.G : ℝ) - 1) / (p.G : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hGpos)
      _ = 1 - 1 / (p.G : ℝ) := by rw [sub_div, div_self (ne_of_gt hGpos)]

/-- At a good shift the rounded bit probability has relative error at most `1 / R` against
the true bit probability. -/
theorem rounded_relative_error
    (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (θ v : ℝ)
    (hv0 : v ∈ Set.Icc 0 1)
    (s : Fin (codingParams n a).M) (b : Bool) (hfloor : dyadic a ≤ θ ∧ θ ≤ 1 - dyadic a)
    (hv : |v - θ| ≤ tolerance (codingParams n a)) :
    |bitProb (roundClamp (codingParams n a) s.val v) b - bitProb θ b| ≤
      bitProb θ b / ((codingParams n a).R : ℝ) ∧
      (1 - 1 / ((codingParams n a).R : ℝ)) * bitProb θ b ≤
        bitProb (roundClamp (codingParams n a) s.val v) b := by
  let p := codingParams n a
  have hp : ValidCodingParams n a p := codingParams_bounds n a hn ha
  obtain ⟨hell, _, hR, _, hpow, _, hM, hG, _, _, hMh, hwidth⟩ := hp
  have hRpos : (0 : ℝ) < p.R := by exact_mod_cast (show 0 < p.R by omega)
  have hRne : (p.R : ℝ) ≠ 0 := ne_of_gt hRpos
  have hGtwo : 2 ≤ p.G := by rw [hG]; nlinarith
  have hGpos : (0 : ℝ) < p.G := by exact_mod_cast (show 0 < p.G by omega)
  have hGne : (p.G : ℝ) ≠ 0 := ne_of_gt hGpos
  have hellpos : 0 < p.ell := lt_of_lt_of_le hn hell
  have hh : 0 ≤ gridStep p := by unfold gridStep; positivity
  have hMone : (1 : ℝ) ≤ p.M := by
    exact_mod_cast (show 1 ≤ p.M by rw [hM]; nlinarith)
  have hhbound : gridStep p ≤ 1 / (p.G : ℝ) := by
    calc
      gridStep p = 1 * gridStep p := (one_mul _).symm
      _ ≤ (p.M : ℝ) * gridStep p := mul_le_mul_of_nonneg_right hMone hh
      _ = 1 / (p.G : ℝ) := hMh
  have htolerance : 4 * tolerance p ≤ 1 / (p.G : ℝ) := by linarith
  have hshift0 : 0 ≤ (s.val : ℝ) * gridStep p := mul_nonneg (Nat.cast_nonneg _) hh
  have hshift : (s.val : ℝ) * gridStep p ≤ 1 / (p.G : ℝ) := by
    calc
      (s.val : ℝ) * gridStep p ≤ (p.M : ℝ) * gridStep p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast s.isLt.le) hh
      _ = 1 / (p.G : ℝ) := hMh
  have hα : 4 / (p.R : ℝ) ≤ dyadic a := by
    unfold dyadic
    apply (div_le_div_iff₀ hRpos (pow_pos (by norm_num : (0 : ℝ) < 2) a)).mpr
    have hpow_real : 4 * (2 : ℝ)^a ≤ p.R := by exact_mod_cast hpow
    simpa only [one_mul] using hpow_real
  have hRG : (p.R : ℝ) ≤ p.G := by
    exact_mod_cast (show p.R ≤ p.G by rw [hG]; nlinarith)
  have hαgrid : 1 / (p.G : ℝ) ≤ dyadic a := by
    calc
      1 / (p.G : ℝ) ≤ 1 / (p.R : ℝ) := one_div_le_one_div_of_le hRpos hRG
      _ ≤ 4 / (p.R : ℝ) := div_le_div_of_nonneg_right (by norm_num) hRpos.le
      _ ≤ dyadic a := hα
  have hθgrid : 1 / (p.G : ℝ) ≤ θ ∧ θ ≤ 1 - 1 / (p.G : ℝ) := by
    constructor <;> linarith [hfloor.1, hfloor.2]
  let j : ℕ := ⌈(p.G : ℝ) * (v + s.val * gridStep p) - 1/2⌉₊
  have harg : -1 < (p.G : ℝ) * (v + s.val * gridStep p) - 1/2 := by
    have hx : 0 ≤ (p.G : ℝ) * (v + s.val * gridStep p) :=
      mul_nonneg hGpos.le (by linarith [hv0.1])
    linarith
  have hceil : |(j : ℝ) - (p.G : ℝ) * (v + s.val * gridStep p)| ≤ 1/2 := by
    have hlo := Nat.le_ceil ((p.G : ℝ) * (v + s.val * gridStep p) - 1/2)
    have hhi := Nat.ceil_lt_add_one_of_gt_neg_one harg
    change (p.G : ℝ) * (v + s.val * gridStep p) - 1/2 ≤ (j : ℝ) at hlo
    change (j : ℝ) < (p.G : ℝ) * (v + s.val * gridStep p) - 1/2 + 1 at hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hround : |(j : ℝ) / (p.G : ℝ) - (v + s.val * gridStep p)| ≤
      1 / (2 * (p.G : ℝ)) := by
    rw [show (j : ℝ) / (p.G : ℝ) - (v + s.val * gridStep p) =
      ((j : ℝ) - (p.G : ℝ) * (v + s.val * gridStep p)) / (p.G : ℝ) by
        field_simp, abs_div, abs_of_pos hGpos]
    calc
      _ ≤ (1/2) / (p.G : ℝ) := div_le_div_of_nonneg_right hceil hGpos.le
      _ = _ := by ring
  have hraw : |(j : ℝ) / (p.G : ℝ) - θ| ≤ 2 / (p.G : ℝ) := by
    have hhalf : 1 / (2 * (p.G : ℝ)) = (1 / (p.G : ℝ)) / 2 := by ring
    have hshiftabs : |v + s.val * gridStep p - v| = (s.val : ℝ) * gridStep p := by
      rw [add_sub_cancel_left, abs_of_nonneg hshift0]
    have htriangle := abs_sub_le ((j : ℝ) / (p.G : ℝ)) (v + s.val * gridStep p) θ
    have htriangle' := abs_sub_le (v + s.val * gridStep p) v θ
    change |v - θ| ≤ tolerance p at hv
    rw [hshiftabs] at htriangle'
    rw [hhalf] at hround
    rw [show 2 / (p.G : ℝ) = 2 * (1 / (p.G : ℝ)) by ring]
    linarith
  have hcap : ((p.G - 1 : ℕ) : ℝ) / (p.G : ℝ) = 1 - 1 / (p.G : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hGne]
  have hclamp : roundClamp p s.val v =
      max (1 / (p.G : ℝ)) (min (1 - 1 / (p.G : ℝ)) ((j : ℝ) / (p.G : ℝ))) := by
    simp only [roundClamp, roundIndex, Nat.cast_max, Nat.cast_min, Nat.cast_one]
    rw [← max_div_div_right hGpos.le, ← min_div_div_right hGpos.le, hcap]
  have herror : |roundClamp p s.val v - θ| ≤ 2 / (p.G : ℝ) := by
    have hmin := abs_min_sub_min_le_max
      (1 - 1 / (p.G : ℝ)) ((j : ℝ) / (p.G : ℝ)) (1 - 1 / (p.G : ℝ)) θ
    simp only [sub_self, abs_zero,
      max_eq_right (abs_nonneg ((j : ℝ) / (p.G : ℝ) - θ)), min_eq_right hθgrid.2] at hmin
    have hmax := abs_max_sub_max_le_max
      (1 / (p.G : ℝ)) (min (1 - 1 / (p.G : ℝ)) ((j : ℝ) / (p.G : ℝ)))
      (1 / (p.G : ℝ)) θ
    simp only [sub_self, abs_zero,
      max_eq_right (abs_nonneg (min (1 - 1 / (p.G : ℝ)) ((j : ℝ) / (p.G : ℝ)) - θ)),
      max_eq_right hθgrid.1] at hmax
    rw [hclamp]
    exact hmax.trans (hmin.trans hraw)
  have hprob : 4 / (p.R : ℝ) ≤ bitProb θ b := by
    cases b <;> simp only [bitProb, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [hfloor.1, hfloor.2]
  have hrelative : 2 / (p.G : ℝ) ≤ bitProb θ b / (p.R : ℝ) := by
    calc
      2 / (p.G : ℝ) = ((1/2) / (p.R : ℝ)) / (p.R : ℝ) := by
        rw [hG]
        push_cast
        field_simp [hRne]
        ring
      _ ≤ (4 / (p.R : ℝ)) / (p.R : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (by norm_num) hRpos.le) hRpos.le
      _ ≤ bitProb θ b / (p.R : ℝ) := div_le_div_of_nonneg_right hprob hRpos.le
  have habs : |bitProb (roundClamp p s.val v) b - bitProb θ b| ≤
      bitProb θ b / (p.R : ℝ) := by
    have heq : |bitProb (roundClamp p s.val v) b - bitProb θ b| =
        |roundClamp p s.val v - θ| := by
      cases b
      · simp only [bitProb, Bool.false_eq_true, ↓reduceIte]
        rw [show 1 - roundClamp p s.val v - (1 - θ) = -(roundClamp p s.val v - θ) by ring,
          abs_neg]
      · rfl
    rw [heq]
    exact herror.trans hrelative
  change |bitProb (roundClamp p s.val v) b - bitProb θ b| ≤ bitProb θ b / (p.R : ℝ) ∧ _
  refine ⟨habs, ?_⟩
  have hlo := (abs_le.mp habs).1
  change (1 - 1 / (p.R : ℝ)) * bitProb θ b ≤ bitProb (roundClamp p s.val v) b
  simp only [div_eq_mul_inv] at hlo ⊢
  nlinarith

/-- The arithmetic-coding state of a word `w` has depth `|w|`, positive width and lies inside
`[0, G ^ |w|]`; its relative width is the probability of `w` under the model `q / G`. -/
theorem arithmeticInterval_invariant
    (G : ℕ) (hG : 2 ≤ G) (q : Word → ℕ) (hq : ∀ v, 1 ≤ q v ∧ q v < G) (w : Word) :
    let st := arithmeticState G q w;
      st.depth = w.length ∧ 0 < st.width ∧ st.lo+st.width ≤ G^st.depth ∧
      (st.width:ℝ)/(G:ℝ)^st.depth = wordProbability (fun v => q v/(G:ℝ)) [] w := by
  have hstate (v : Word) (b : Bool) :
      arithmeticState G q (v ++ [b]) =
        intervalStep G (q v) b (arithmeticState G q v) := by
    simp only [arithmeticState, List.length_append, List.length_singleton,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.take_append_of_le_length (Nat.le_refl v.length), List.take_length,
      List.getElem?_append_right (Nat.le_refl v.length)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    apply List.foldl_ext
    intro st i hi
    have hi' := List.mem_range.mp hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hi'),
      List.getElem?_append_left hi']
  have hproduct (K : Kernel) (v : Word) (b : Bool) :
      wordProbability K [] (v ++ [b]) =
        wordProbability K [] v * bitProb (K v) b := by
    have hsnoc (m : ℕ) (x : Bits m) :
        wordProbability K [] (List.ofFn (Fin.snoc x b)) =
          wordProbability K [] (List.ofFn x) * bitProb (K (List.ofFn x)) b := by
      have hx : List.ofFn (Fin.snoc x b) = List.ofFn x ++ [b] := by
        rw [List.ofFn_succ_last]
        simp
      have ht (i : Fin m) :
          (List.ofFn x ++ [b]).take i.val = (List.ofFn x).take i.val :=
        List.take_append_of_le_length (by
          simp only [List.length_ofFn]
          exact Nat.le_of_lt i.isLt)
      rw [close_helper_wordProbability_product, close_helper_wordProbability_product,
        Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last,
        hx, ht]
      simp
    have hv : List.ofFn (Fin.snoc v.get b) = v ++ [b] := by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get]
    simpa only [hv, List.ofFn_get] using hsnoc v.length v.get
  have hGne : (G : ℝ) ≠ 0 := by
    exact_mod_cast (show G ≠ 0 by omega)
  induction w using List.reverseRecOn with
  | nil => simp [arithmeticState, wordProbability]
  | append_singleton v b ih =>
      let st := arithmeticState G q v
      change st.depth = v.length ∧ 0 < st.width ∧ st.lo + st.width ≤ G^st.depth ∧
        (st.width : ℝ) / (G : ℝ)^st.depth =
          wordProbability (fun v => q v / (G : ℝ)) [] v at ih
      obtain ⟨hd, hW, hunit, hprob⟩ := ih
      obtain ⟨hqpos, hqlt⟩ := hq v
      have hqle : q v ≤ G := hqlt.le
      have hsubpos : 0 < G - q v := Nat.sub_pos_of_lt hqlt
      have hqpos' : 0 < q v := by omega
      have hbound : (st.lo + st.width) * G ≤ G^(st.depth + 1) := by
        simpa only [pow_succ] using Nat.mul_le_mul_right G hunit
      have hsplit : st.lo * G + st.width * (G - q v) + st.width * q v =
          (st.lo + st.width) * G := by
        calc
          _ = st.lo * G + st.width * ((G - q v) + q v) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hqle]; ring
      rw [hstate, hproduct]
      change (intervalStep G (q v) b st).depth = (v ++ [b]).length ∧
        0 < (intervalStep G (q v) b st).width ∧
        (intervalStep G (q v) b st).lo + (intervalStep G (q v) b st).width ≤
          G^(intervalStep G (q v) b st).depth ∧
        ((intervalStep G (q v) b st).width : ℝ) /
          (G : ℝ)^(intervalStep G (q v) b st).depth =
          wordProbability (fun v => q v / (G : ℝ)) [] v *
            bitProb ((q v : ℝ) / (G : ℝ)) b
      cases b <;> simp only [intervalStep, Bool.false_eq_true, ite_false, ite_true,
        List.length_append, List.length_singleton]
      · refine ⟨by omega, Nat.mul_pos hW hsubpos, ?_, ?_⟩
        · calc
            st.lo * G + st.width * (G - q v) ≤ (st.lo + st.width) * G := by
              nlinarith [Nat.sub_le G (q v)]
            _ ≤ G^(st.depth + 1) := hbound
        · rw [Nat.cast_mul, Nat.cast_sub hqle, pow_succ, bitProb]
          simp only [Bool.false_eq_true, ite_false]
          rw [← hprob]
          field_simp [hGne]
      · refine ⟨by omega, Nat.mul_pos hW hqpos', ?_, ?_⟩
        · rw [hsplit]
          exact hbound
        · rw [Nat.cast_mul, pow_succ, bitProb]
          simp only [ite_true]
          rw [← hprob]
          field_simp [hGne]

/-- The payload number lies, as a binary fraction, in the half-open arithmetic interval
`[lo, lo + width) / G ^ depth`. -/
theorem midpoint_payload_mem
    (G : ℕ) (hG : 2 ≤ G) (st : ArithmeticState) (hW : 0 < st.width)
    (hunit : st.lo + st.width ≤ G ^ st.depth) :
    (st.lo : ℝ) / (G : ℝ) ^ st.depth ≤
        (payloadNumerator G st : ℝ) / (2 : ℝ) ^ (payloadSize G st) ∧
      (payloadNumerator G st : ℝ) / (2 : ℝ) ^ (payloadSize G st) <
        (st.lo + st.width : ℕ) / (G : ℝ) ^ st.depth := by
  let e := st.depth * (Nat.log2 G + 1)
  have hden_bound : G^st.depth ≤ 2^e := by
    calc
      G^st.depth ≤ (2^(Nat.log2 G + 1))^st.depth :=
        pow_le_pow_left' (Nat.lt_log2_self.le) _
      _ = 2^e := by rw [← pow_mul]; simp only [e, Nat.mul_comm]
  have hcand : 2*G^st.depth ≤ st.width*2^(e+1) := by
    have hpow : 2*G^st.depth ≤ 2^(e+1) := by
      rw [pow_succ]
      nlinarith
    have hwidth : 1 ≤ st.width := hW
    nlinarith
  have hsize : 2*G^st.depth ≤ st.width*2^(payloadSize G st) := by
    unfold payloadSize
    cases hfind : (List.range (st.depth*(Nat.log2 G+1)+3)).find?
        (fun k => decide (2*G^st.depth ≤ st.width*2^k)) with
    | none =>
        have hmem : e+1 ∈ List.range (st.depth*(Nat.log2 G+1)+3) := by
          apply List.mem_range.mpr
          dsimp only [e]
          omega
        have hnot := List.find?_eq_none.mp hfind (e+1) hmem
        simp only [decide_eq_true_eq] at hnot
        exact (hnot hcand).elim
    | some k =>
        simpa only [Option.getD_some, decide_eq_true_eq] using List.find?_some hfind
  have hDpos : 0 < G^st.depth := pow_pos (by omega) _
  have hPpos : 0 < 2^(payloadSize G st) := pow_pos (by decide) _
  have hquot_lo := Nat.lt_div_mul_add (a := (2*st.lo+st.width)*2^(payloadSize G st))
    (b := 2*G^st.depth) (by omega)
  have hquot_hi := Nat.div_mul_le_self
    ((2*st.lo+st.width)*2^(payloadSize G st)) (2*G^st.depth)
  change (2*st.lo+st.width)*2^(payloadSize G st) <
    payloadNumerator G st * (2*G^st.depth) + 2*G^st.depth at hquot_lo
  change payloadNumerator G st * (2*G^st.depth) ≤
    (2*st.lo+st.width)*2^(payloadSize G st) at hquot_hi
  have hlo : st.lo*2^(payloadSize G st) ≤ payloadNumerator G st*G^st.depth := by
    nlinarith only [hquot_lo, hsize]
  have hhi : payloadNumerator G st*G^st.depth <
      (st.lo+st.width)*2^(payloadSize G st) := by
    have hwidth_pow : 0 < st.width*2^(payloadSize G st) := Nat.mul_pos hW hPpos
    nlinarith only [hquot_hi, hwidth_pow]
  have hDpos_real : (0 : ℝ) < (G:ℝ)^st.depth := by exact_mod_cast hDpos
  have hPpos_real : (0 : ℝ) < (2:ℝ)^(payloadSize G st) := by exact_mod_cast hPpos
  constructor
  · apply (div_le_div_iff₀ hDpos_real hPpos_real).mpr
    exact_mod_cast hlo
  · apply (div_lt_div_iff₀ hPpos_real hDpos_real).mpr
    exact_mod_cast hhi

/-- The payload size is at most `-log₂ (width / G ^ depth) + 2`. -/
theorem payloadLength_le
    (G : ℕ) (hG : 2 ≤ G) (st : ArithmeticState) (hW : 0 < st.width)
    (hunit : st.width ≤ G ^ st.depth) :
    (payloadSize G st : ℝ) ≤ -log2 ((st.width : ℝ) / (G : ℝ) ^ st.depth) + 2 := by
  let e := st.depth * (Nat.log2 G + 1)
  have hden_bound : G^st.depth ≤ 2^e := by
    calc
      G^st.depth ≤ (2^(Nat.log2 G + 1))^st.depth :=
        pow_le_pow_left' (Nat.lt_log2_self.le) _
      _ = 2^e := by rw [← pow_mul]; simp only [e, Nat.mul_comm]
  have hcand : 2*G^st.depth ≤ st.width*2^(e+1) := by
    have hpow : 2*G^st.depth ≤ 2^(e+1) := by
      rw [pow_succ]
      nlinarith
    have hwidth : 1 ≤ st.width := hW
    nlinarith
  have hDpos : 0 < G^st.depth := pow_pos (by omega) _
  have hWpos_real : (0 : ℝ) < st.width := by exact_mod_cast hW
  have hDpos_real : (0 : ℝ) < (G:ℝ)^st.depth := by exact_mod_cast hDpos
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold payloadSize
  cases hfind : (List.range (st.depth*(Nat.log2 G+1)+3)).find?
      (fun k => decide (2*G^st.depth ≤ st.width*2^k)) with
  | none =>
      have hmem : e+1 ∈ List.range (st.depth*(Nat.log2 G+1)+3) := by
        apply List.mem_range.mpr
        dsimp only [e]
        omega
      have hnot := List.find?_eq_none.mp hfind (e+1) hmem
      simp only [decide_eq_true_eq] at hnot
      exact (hnot hcand).elim
  | some k =>
      simp only [Option.getD_some]
      have hkpos : 0 < k := by
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq] at hpred
        by_contra hk
        have hkzero : k = 0 := by omega
        simp only [hkzero, pow_zero, mul_one] at hpred
        omega
      obtain ⟨_, i, hi, hik, hfirst⟩ := List.find?_eq_some_iff_getElem.mp hfind
      simp only [List.length_range, List.getElem_range] at hi hik hfirst
      have hprev : st.width*2^(k-1) < 2*G^st.depth := by
        have hnot := hfirst (k-1) (by omega)
        have hnot' : ¬ 2*G^st.depth ≤ st.width*2^(k-1) := by
          simpa using hnot
        omega
      have hprev_real : (st.width:ℝ)*(2:ℝ)^(k-1) < 2*(G:ℝ)^st.depth := by
        exact_mod_cast hprev
      have hlog := Real.log_lt_log
        (by positivity : (0:ℝ) < (st.width:ℝ)*(2:ℝ)^(k-1)) hprev_real
      rw [Real.log_mul hWpos_real.ne' (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) hDpos_real.ne', Nat.cast_sub hkpos,
        Nat.cast_one] at hlog
      unfold log2
      rw [Real.log_div hWpos_real.ne' hDpos_real.ne']
      apply (mul_le_mul_iff_left₀ hlogpos).mp
      field_simp [hlogpos.ne']
      nlinarith

/-- Arithmetic decoding with a model `dec` that agrees with the encoder's model `enc` on the
prefixes of `w` recovers `w` from any fraction `num / den` in the interval of `w`. -/
theorem arithmeticDecode_correct
    (G : ℕ) (hG : 2 ≤ G) (enc dec : Word → ℕ)
    (he : ∀ v, 1 ≤ enc v ∧ enc v < G) (w : Word)
    (num den : ℕ)
    (hagree : ∀ i : Fin w.length, enc (w.take i.val) = dec (w.take i.val))
    (hmem : let st := arithmeticState G enc w;
      st.lo * den ≤ num * G ^ st.depth ∧ num * G ^ st.depth < (st.lo + st.width) * den) :
    arithmeticDecode G dec w.length num den = w := by
  have hstate (q : Word → ℕ) (v : Word) (b : Bool) :
      arithmeticState G q (v ++ [b]) =
        intervalStep G (q v) b (arithmeticState G q v) := by
    simp only [arithmeticState, List.length_append, List.length_singleton,
      List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.take_append_of_le_length (Nat.le_refl v.length), List.take_length,
      List.getElem?_append_right (Nat.le_refl v.length)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    apply List.foldl_ext
    intro st i hi
    have hi' := List.mem_range.mp hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hi'),
      List.getElem?_append_left hi']
  have haux (m : ℕ) (v : Word) :
      arithmeticDecodeAux G dec num den (m + 1) (arithmeticState G dec v) v =
        let u := arithmeticDecodeAux G dec num den m (arithmeticState G dec v) v
        let st := arithmeticState G dec u
        let b := decide (¬ (num * G^(st.depth + 1) <
          (st.lo * G + st.width * (G - dec u)) * den))
        u ++ [b] := by
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
        let st := arithmeticState G dec v
        let b := decide (¬ (num * G^(st.depth + 1) <
          (st.lo * G + st.width * (G - dec v)) * den))
        simpa only [arithmeticDecodeAux, ← hstate] using ih (v ++ [b])
  have hnext (m : ℕ) :
      arithmeticDecode G dec (m + 1) num den =
        let v := arithmeticDecode G dec m num den
        let st := arithmeticState G dec v
        let b := decide (¬ (num * G^(st.depth + 1) <
          (st.lo * G + st.width * (G - dec v)) * den))
        v ++ [b] := haux m []
  have hGpos : 0 < G := by omega
  revert hagree hmem
  induction w using List.reverseRecOn with
  | nil => intros; rfl
  | append_singleton v b ih =>
      intro hagree hmem
      have hprefix : ∀ i : Fin v.length, enc (v.take i.val) = dec (v.take i.val) := by
        intro i
        have h := hagree ⟨i.val, by
          simp only [List.length_append, List.length_singleton]
          omega⟩
        simpa only [List.take_append_of_le_length (Nat.le_of_lt i.isLt)] using h
      have hlast : enc v = dec v := by
        have h := hagree ⟨v.length, by
          simp only [List.length_append, List.length_singleton]
          omega⟩
        simpa only [List.take_append_of_le_length (Nat.le_refl v.length),
          List.take_length] using h
      have hsame : arithmeticState G enc v = arithmeticState G dec v := by
        unfold arithmeticState
        apply List.foldl_ext
        intro st i hi
        rw [hprefix ⟨i, List.mem_range.mp hi⟩]
      let st := arithmeticState G enc v
      have hqle : enc v ≤ G := (he v).2.le
      have hsplit : st.lo * G + st.width * (G - enc v) + st.width * enc v =
          (st.lo + st.width) * G := by
        calc
          _ = st.lo * G + st.width * ((G - enc v) + enc v) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hqle]; ring
      change (arithmeticState G enc (v ++ [b])).lo * den ≤
          num * G^(arithmeticState G enc (v ++ [b])).depth ∧
        num * G^(arithmeticState G enc (v ++ [b])).depth <
          ((arithmeticState G enc (v ++ [b])).lo +
            (arithmeticState G enc (v ++ [b])).width) * den at hmem
      rw [hstate] at hmem
      change (intervalStep G (enc v) b st).lo * den ≤
          num * G^(intervalStep G (enc v) b st).depth ∧
        num * G^(intervalStep G (enc v) b st).depth <
          ((intervalStep G (enc v) b st).lo +
            (intervalStep G (enc v) b st).width) * den at hmem
      have hparent : st.lo * den ≤ num * G^st.depth ∧
          num * G^st.depth < (st.lo + st.width) * den := by
        have hlo : st.lo * G ≤ (intervalStep G (enc v) b st).lo := by
          cases b <;> simp [intervalStep]
        have hhi : (intervalStep G (enc v) b st).lo +
            (intervalStep G (enc v) b st).width ≤ (st.lo + st.width) * G := by
          cases b
          · simp only [intervalStep, Bool.false_eq_true, ite_false]
            nlinarith [Nat.sub_le G (enc v)]
          · simpa only [intervalStep, ite_true] using hsplit.le
        have hdepth : (intervalStep G (enc v) b st).depth = st.depth + 1 := by
          cases b <;> rfl
        rw [hdepth, pow_succ] at hmem
        constructor
        · apply (Nat.mul_le_mul_right_iff hGpos).mp
          calc
            st.lo * den * G = st.lo * G * den := by ring
            _ ≤ (intervalStep G (enc v) b st).lo * den := Nat.mul_le_mul_right den hlo
            _ ≤ num * (G^st.depth * G) := hmem.1
            _ = num * G^st.depth * G := by ring
        · apply (Nat.mul_lt_mul_right hGpos).mp
          calc
            num * G^st.depth * G = num * (G^st.depth * G) := by ring
            _ < ((intervalStep G (enc v) b st).lo +
                (intervalStep G (enc v) b st).width) * den := hmem.2
            _ ≤ (st.lo + st.width) * G * den := Nat.mul_le_mul_right den hhi
            _ = (st.lo + st.width) * den * G := by ring
      have hbit : decide (¬ (num * G^(st.depth + 1) <
          (st.lo * G + st.width * (G - enc v)) * den)) = b := by
        cases b
        · simp only [intervalStep, Bool.false_eq_true, ite_false] at hmem
          simp [hmem.2]
        · simp only [intervalStep, ite_true] at hmem
          simp [Nat.not_lt.mpr hmem.1]
      rw [List.length_append, List.length_singleton, hnext, ih hprefix hparent]
      change v ++ [decide (¬ (num * G^((arithmeticState G dec v).depth + 1) <
        ((arithmeticState G dec v).lo * G +
          (arithmeticState G dec v).width * (G - dec v)) * den))] = v ++ [b]
      rw [← hsame, ← hlast]
      exact congrArg (fun bit => v ++ [bit]) hbit

/-- For an accurate encoder, the payload size is at most `-log₂ P(w) + 3`, where `P` is the
smoothed word probability: the width of the arithmetic interval is the product of the
rounded bit probabilities, which lose only a constant factor against `P(w)`. -/
theorem payload_loss_product (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (r : Bits (codingCoinCount L n a z))
    (haccurate : AccurateEncoder L n a z w r) (s : Fin (codingParams n a).M)
    (h_rounded_relative_error : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (θ v : ℝ)
    (_hv0 : v ∈ Set.Icc 0 1)
    (s : Fin (codingParams n a).M) (b : Bool) (_hfloor : dyadic a ≤ θ ∧ θ ≤ 1 - dyadic a)
    (_hv : |v - θ| ≤ tolerance (codingParams n a)),
    |bitProb (roundClamp (codingParams n a) s.val v) b - bitProb θ b| ≤
      bitProb θ b / ((codingParams n a).R : ℝ) ∧
      (1 - 1 / ((codingParams n a).R : ℝ)) * bitProb θ b ≤
        bitProb (roundClamp (codingParams n a) s.val v) b)
    (h_arithmeticInterval_invariant : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (G : ℕ) (_hG : 2 ≤ G) (q : Word → ℕ) (_hq : ∀ v, 1 ≤ q v ∧ q v < G) (w : Word),
    let st := arithmeticState G q w;
      st.depth = w.length ∧ 0 < st.width ∧ st.lo + st.width ≤ G ^ st.depth ∧
      (st.width : ℝ) / (G : ℝ) ^ st.depth = wordProbability (fun v => q v / (G : ℝ)) [] w)
    (h_payloadLength_le : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (G : ℕ) (_hG : 2 ≤ G) (st : ArithmeticState) (_hW : 0 < st.width)
    (_hunit : st.width ≤ G ^ st.depth),
    (payloadSize G st : ℝ) ≤ -log2 ((st.width : ℝ) / (G : ℝ) ^ st.depth) + 2)
    (h_codingParams_bounds : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a),
    ValidCodingParams n a (codingParams n a)) :
    (payloadSize (codingParams n a).G (arithmeticState (codingParams n a).G
      (fun v => estimateIndex L n a s.val z (z ++ v) (seedStream r)) w) : ℝ) ≤
      -log2 (wordProbability (smoothKernel L a) z w) + 3 := by
  let p := codingParams n a
  let q : Word → ℕ := fun v => estimateIndex L n a s.val z (z ++ v) (seedStream r)
  have hp : ValidCodingParams n a p :=
    h_codingParams_bounds U settings hreal n a hn ha
  obtain ⟨hnell, _, hR, hRn, _, _, _, hG, hK, hS, _⟩ :=
    hp
  have hellpos : 0 < p.ell := lt_of_lt_of_le hn hnell
  have hRpos : (0 : ℝ) < p.R := by exact_mod_cast (show 0 < p.R by omega)
  have hGtwo : 2 ≤ p.G := by rw [hG]; nlinarith
  have hSpos : (0 : ℝ) < p.S := by
    have : 0 < p.S := by rw [hS, hK]; positivity
    exact_mod_cast this
  have hq (v : Word) : 1 ≤ q v ∧ q v < p.G := by
    dsimp only [q, estimateIndex, roundedCountExact]
    constructor
    · exact le_max_left _ _
    · have : max 1 (min (p.G - 1)
          ⌈(p.G : ℚ) * ((estimatorCount L n a z (z ++ v)
            ((z ++ v).length - z.length) (seedStream r) : ℚ) / p.S +
            (s.val : ℚ) / (8 * p.ell * p.R^3)) - 1/2⌉₊) ≤ p.G - 1 :=
        max_le (by omega) (min_le_left _ _)
      exact lt_of_le_of_lt this (by omega)
  -- Rational arithmetic and real arithmetic choose the same grid index.
  have hexact (count : ℕ) : roundedCountExact p s.val count =
      roundIndex p s.val ((count : ℝ) / p.S) := by
    have hceil (x : ℚ) : ⌈x⌉₊ = ⌈(x : ℝ)⌉₊ :=
      (Nat.map_ceil (Rat.castHom ℝ) Rat.cast_strictMono x).symm
    have hcast : (((p.G : ℚ) * ((count : ℚ) / p.S +
          (s.val : ℚ) / (8 * p.ell * p.R^3)) - 1/2 : ℚ) : ℝ) =
        (p.G : ℝ) * ((count : ℝ) / p.S + s.val * gridStep p) - 1/2 := by
      push_cast
      unfold gridStep
      ring
    unfold roundedCountExact roundIndex
    rw [hceil, hcast]
  let v : Fin w.length → ℝ := fun i =>
    (estimatorCount L n a z (z ++ w.take i.val) i.val (seedStream r) : ℝ) / p.S
  have hv (i : Fin w.length) : v i ∈ Set.Icc 0 1 := by
    have hcount : estimatorCount L n a z (z ++ w.take i.val) i.val
        (seedStream r) ≤ p.S := by
      exact (List.length_filter_le _ _).trans_eq List.length_range
    refine ⟨div_nonneg (Nat.cast_nonneg _) hSpos.le, ?_⟩
    exact (div_le_one hSpos).mpr (by exact_mod_cast hcount)
  have hagree (i : Fin w.length) : (q (w.take i.val) : ℝ) / p.G =
      roundClamp p s.val (v i) := by
    dsimp only [q, estimateIndex]
    rw [List.length_append, List.length_take, Nat.min_eq_left i.isLt.le,
      Nat.add_sub_cancel_left]
    change (roundedCountExact p s.val _ : ℝ) / p.G = _
    rw [hexact]
    rfl
  obtain ⟨hraw, hvalid, hinterior, hαpos, hαquarter⟩ :=
    predictor_kernel_bounds U L a ha
  have hfloor (h : Word) : dyadic a ≤ smoothKernel L a h ∧
      smoothKernel L a h ≤ 1 - dyadic a := by
    have hcoef : 0 ≤ 1 - 2 * dyadic a := by linarith
    have hlo := mul_nonneg hcoef (hraw h).1
    have hhi := mul_le_mul_of_nonneg_left (hraw h).2 hcoef
    change dyadic a ≤ dyadic a + (1 - 2 * dyadic a) * L.oneProbability h ∧
      dyadic a + (1 - 2 * dyadic a) * L.oneProbability h ≤ 1 - dyadic a
    constructor <;> linarith
  have hbit (i : Fin w.length) :
      0 < bitProb (smoothKernel L a (z ++ w.take i.val)) (w.get i) := by
    have hi := hinterior (z ++ w.take i.val)
    cases w.get i <;> simp only [bitProb, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith
  have hinv : 1 / (p.R : ℝ) ≤ 1 :=
    (div_le_one hRpos).mpr (by exact_mod_cast (show 1 ≤ p.R by omega))
  have hfactor : 0 ≤ 1 - 1 / (p.R : ℝ) := by linarith
  have hrelative (i : Fin w.length) :
      (1 - 1 / (p.R : ℝ)) *
          bitProb (smoothKernel L a (z ++ w.take i.val)) (w.get i) ≤
        bitProb ((q (w.take i.val) : ℝ) / p.G) (w.get i) := by
    rw [hagree]
    exact (h_rounded_relative_error U settings hreal n a hn ha _ _ (hv i) s
      (w.get i) (hfloor _) (haccurate i)).2
  have hproduct : (1 - 1 / (p.R : ℝ))^w.length *
      wordProbability (smoothKernel L a) z w ≤
        wordProbability (fun v => (q v : ℝ) / p.G) [] w := by
    simpa only [wordProbability, List.nil_append, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => mul_nonneg hfactor (hbit i).le) (fun i _ => hrelative i)
  have hlength : 4 * (w.length : ℝ) ≤ p.R := by
    exact_mod_cast (le_trans (Nat.mul_le_mul_left 4 hw) hRn)
  have hloss : (w.length : ℝ) / p.R ≤ 1/4 := by
    apply (div_le_iff₀ hRpos).mpr
    linarith
  have hhalf : (1/2 : ℝ) ≤ (1 - 1 / (p.R : ℝ))^w.length := by
    have hb := one_add_mul_le_pow (a := -(1 / (p.R : ℝ))) (by linarith) w.length
    have heq : 1 + (w.length : ℝ) * -(1 / (p.R : ℝ)) =
        1 - (w.length : ℝ) / p.R := by ring
    rw [heq] at hb
    simpa only [sub_eq_add_neg] using (show (1/2 : ℝ) ≤
      (1 + -(1 / (p.R : ℝ)))^w.length by linarith)
  have hprobpos : 0 < wordProbability (smoothKernel L a) z w :=
    Finset.prod_pos (fun i _ => hbit i)
  have hdom : wordProbability (smoothKernel L a) z w / 2 ≤
      wordProbability (fun v => (q v : ℝ) / p.G) [] w := by
    calc
      _ = (1/2 : ℝ) * wordProbability (smoothKernel L a) z w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hhalf hprobpos.le
      _ ≤ _ := hproduct
  let st := arithmeticState p.G q w
  obtain ⟨_, hW, hunit, hwidth⟩ :=
    h_arithmeticInterval_invariant U settings hreal p.G hGtwo q hq w
  change st.lo + st.width ≤ p.G^st.depth at hunit
  have hpayload := h_payloadLength_le U settings hreal p.G hGtwo st hW
    (show st.width ≤ p.G^st.depth by omega)
  have hlog := Real.log_le_log (div_pos hprobpos (by norm_num)) hdom
  rw [Real.log_div hprobpos.ne' (by norm_num)] at hlog
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogloss : -log2 (wordProbability (fun v => (q v : ℝ) / p.G) [] w) ≤
      -log2 (wordProbability (smoothKernel L a) z w) + 1 := by
    have := div_le_div_of_nonneg_right hlog hlog2pos.le
    rw [sub_div, div_self hlog2pos.ne'] at this
    unfold log2
    linarith
  change (payloadSize p.G st : ℝ) ≤ _
  change (payloadSize p.G st : ℝ) ≤ -log2 ((st.width : ℝ) / (p.G : ℝ)^st.depth) + 2
    at hpayload
  rw [hwidth] at hpayload
  linarith

/-- For an accurate encoder the arithmetic payload has size at most `-log₂ P(w) + 3`, where
`P` is the smoothed word probability. -/
theorem arithmeticPayload_length_le (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (r : Bits (codingCoinCount L n a z))
    (haccurate : AccurateEncoder L n a z w r) (s : Fin (codingParams n a).M) :
    (payloadSize (codingParams n a).G (arithmeticState (codingParams n a).G
      (fun v => estimateIndex L n a s.val z (z++v) (seedStream r)) w):ℝ) ≤
      -log2 (wordProbability (smoothKernel L a) z w)+3 := by
  exact payload_loss_product U settings hreal L n a hn ha z w hw r haccurate s
    (fun _ _ _ => rounded_relative_error) (fun _ _ _ => arithmeticInterval_invariant)
    (fun _ _ _ => payloadLength_le) (fun _ _ _ => codingParams_bounds)

/-- The metadata of a code has length at most `64 * log₂ (n * 2 ^ a + 2) + 64`. -/
theorem codingMetadata_le
    (n a m s k : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (hm : m ≤ n) (hs : s < (codingParams n a).M) (hk : k ≤ m) :
    (metadata m n a s k:ℝ) ≤ 64*log2 ((n:ℝ)*2^a+2)+64 := by
  let Q : ℝ := (n : ℝ) * 2^a + 2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have hnQ : (n : ℝ) ≤ Q := by
    dsimp [Q]
    nlinarith
  have hpQ : (2 : ℝ)^a ≤ Q := by
    dsimp [Q]
    nlinarith
  have hQ1 : 1 ≤ Q := hn1.trans hnQ
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : 0 ≤ log2 Q := div_nonneg (Real.log_nonneg hQ1) hlogpos.le
  have hsmall : Q + 1 ≤ 32 * Q^2 := by nlinarith [sq_nonneg (Q - 1)]
  obtain ⟨_, hell, _, _, _, hR, hM, _⟩ :=
    codingParams_bounds n a hn ha
  have hellQ : ((codingParams n a).ell : ℝ) ≤ 2 * Q := by
    have hell' : ((codingParams n a).ell : ℝ) < 2 * (n : ℝ) := by
      exact_mod_cast hell
    linarith
  have hRQ : ((codingParams n a).R : ℝ) ≤ 8 * Q := by
    have hR' : ((codingParams n a).R : ℝ) ≤ 8 * (n : ℝ) * 2^a := by
      exact_mod_cast hR
    dsimp [Q]
    linarith
  have hMQ : ((codingParams n a).M : ℝ) ≤ 32 * Q^2 := by
    calc
      ((codingParams n a).M : ℝ) =
          2 * ((codingParams n a).ell : ℝ) * ((codingParams n a).R : ℝ) := by
        exact_mod_cast hM
      _ ≤ (2 * (2 * Q)) * (8 * Q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hellQ (by norm_num)) hRQ
          (Nat.cast_nonneg _) (by positivity)
      _ = 32 * Q^2 := by ring
  have hsQ : (s : ℝ) + 1 ≤ 32 * Q^2 := by
    have hs' : (s : ℝ) + 1 ≤ (codingParams n a).M := by exact_mod_cast hs
    exact hs'.trans hMQ
  have haQ : (a : ℝ) ≤ Q := by
    have hap : (a : ℝ) ≤ (2 : ℝ)^a := by
      exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
    exact hap.trans hpQ
  have hlogcap : Real.log (32 * Q^2) = 5 * Real.log 2 + 2 * Real.log Q := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (32 : ℝ) = (2 : ℝ)^5 by norm_num, Real.log_pow]
    norm_num
  have hE (j : ℕ) (hj : (j : ℝ) + 1 ≤ 32 * Q^2) :
      (E j : ℝ) ≤ 4 * log2 Q + 11 := by
    have hpow : (2 : ℝ)^(Nat.log2 (j+1)) ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.log2_self_le (Nat.succ_ne_zero j)
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log2 (j+1)))
      (hpow.trans hj)
    rw [Real.log_pow, hlogcap] at hlog
    have hbound : (Nat.log2 (j+1) : ℝ) ≤ 5 + 2 * log2 Q := by
      calc
        (Nat.log2 (j+1) : ℝ) ≤ (5 * Real.log 2 + 2 * Real.log Q) / Real.log 2 :=
          (le_div_iff₀ hlogpos).2 hlog
        _ = 5 + 2 * log2 Q := by
          unfold log2
          field_simp
    simp only [E, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hmQ : (m : ℝ) ≤ Q := (by exact_mod_cast hm : (m : ℝ) ≤ n).trans hnQ
  have hkQ : (k : ℝ) ≤ Q := (by exact_mod_cast hk : (k : ℝ) ≤ m).trans hmQ
  have hmE := hE m (by linarith)
  have hnE := hE n (by linarith)
  have haE := hE a (by linarith)
  have hsE := hE s hsQ
  have hkE := hE k (by linarith)
  change (metadata m n a s k : ℝ) ≤ 64 * log2 Q + 64
  simp only [metadata, Nat.cast_add, Nat.cast_one]
  linarith

/-- The data encoded by an accurate encoder is a constructed code of length at most
`-log₂ P(w) + 64 * log₂ (n * 2 ^ a + 2) + 67`: either the word is stored literally, or the
payload (at most `-log₂ P(w) + 3` bits) is preceded by metadata of bounded size. -/
theorem code_format_length (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (s : Fin (codingParams n a).M) (r : Bits (codingCoinCount L n a z))
    (haccurate : AccurateEncoder L n a z w r)
    (h_arithmeticPayload_length_le : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (z w : Word) (_hw : w.length ≤ n)
    (r : Bits (codingCoinCount L n a z))
    (_haccurate : AccurateEncoder L n a z w r) (s : Fin (codingParams n a).M),
    (payloadSize (codingParams n a).G (arithmeticState (codingParams n a).G
      (fun v => estimateIndex L n a s.val z (z ++ v) (seedStream r)) w) : ℝ) ≤
      -log2 (wordProbability (smoothKernel L a) z w) + 3)
    (h_codingMetadata_le : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a m s k : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (_hm : m ≤ n) (_hs : s < (codingParams n a).M) (_hk : k ≤ m),
    (metadata m n a s k : ℝ) ≤ 64 * log2 ((n : ℝ) * 2 ^ a + 2) + 64)
    (h_gamma_length : ∀ (j : ℕ),
    (gamma j).length = E j) :
    ConstructedCode n a (encodeData L n a s.val z w (seedStream r)) ∧
      ((encodeData L n a s.val z w (seedStream r)).length : ℝ) ≤
        -log2 (wordProbability (smoothKernel L a) z w) + 64 * log2 ((n : ℝ) * 2 ^ a + 2) +
          67 := by
  let st := arithmeticState (codingParams n a).G
    (fun v => estimateIndex L n a s.val z (z++v) (seedStream r)) w
  let k := payloadSize (codingParams n a).G st
  have hpayload : (k : ℝ) ≤ -log2 (wordProbability (smoothKernel L a) z w)+3 :=
    h_arithmeticPayload_length_le U settings hreal L n a hn ha z w hw r haccurate s
  have hfixed (width value : ℕ) : (fixedBits width value).length = width := by
    simp [fixedBits]
  have hencode : encodeData L n a s.val z w (seedStream r) =
      if w = [] ∨ w.length < k then [false] ++ gamma w.length ++ w
      else [true] ++ gamma w.length ++ gamma n ++ gamma a ++ gamma s.val ++ gamma k ++
        fixedBits k (payloadNumerator (codingParams n a).G st) := rfl
  rw [hencode]
  by_cases hliteral : w = [] ∨ w.length < k
  · rw [ite_eq_left hliteral]
    constructor
    · exact Or.inl ⟨w.length, w, hw, rfl, rfl⟩
    · have hm : w.length ≤ k := by
        rcases hliteral with hempty | hlong
        · simp [hempty]
        · exact hlong.le
      have hmeta := h_codingMetadata_le U settings hreal n a w.length s.val 0
        hn ha hw s.isLt (Nat.zero_le _)
      have hoverhead : 1+E w.length ≤ metadata w.length n a s.val 0 := by
        simp only [metadata]
        omega
      have hlength : (([false] ++ gamma w.length ++ w).length : ℝ) ≤
          (metadata w.length n a s.val 0 : ℝ)+(k : ℝ) := by
        simp only [List.length_append, List.length_singleton, h_gamma_length]
        exact_mod_cast Nat.add_le_add hoverhead hm
      linarith
  · rw [ite_eq_right hliteral]
    have hk : k ≤ w.length := le_of_not_gt (fun h => hliteral (Or.inr h))
    constructor
    · exact Or.inr ⟨w.length, s.val, k,
        fixedBits k (payloadNumerator (codingParams n a).G st),
        hw, s.isLt, hk, hfixed _ _, rfl⟩
    · have hmeta := h_codingMetadata_le U settings hreal n a w.length s.val k
        hn ha hw s.isLt hk
      have hlength :
          (([true] ++ gamma w.length ++ gamma n ++ gamma a ++ gamma s.val ++ gamma k ++
            fixedBits k (payloadNumerator (codingParams n a).G st)).length : ℝ) =
          (metadata w.length n a s.val k : ℝ)+(k : ℝ) := by
        simp only [List.length_append, List.length_singleton, h_gamma_length, hfixed,
          metadata, Nat.cast_add]
      linarith

/-- The code of an accurate encoder is a constructed code of length at most
`-log₂ P(w) + 64 * log₂ (n * 2 ^ a + 2) + 67`. -/
theorem code_length_le (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (s : Fin (codingParams n a).M) (r : Bits (codingCoinCount L n a z))
    (haccurate : AccurateEncoder L n a z w r) :
    ConstructedCode n a (encodeData L n a s.val z w (seedStream r)) ∧
      ((encodeData L n a s.val z w (seedStream r)).length:ℝ) ≤
      -log2 (wordProbability (smoothKernel L a) z w)+64*log2 ((n:ℝ)*2^a+2)+67 := by
  exact code_format_length U settings hreal L n a hn ha z w hw s r haccurate
    arithmeticPayload_length_le (fun _ _ _ => codingMetadata_le) gamma_length

/-- A random seed gives an accurate encoder with positive probability. -/
theorem encoder_accurate_mass (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (h_codingParams_bounds : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a),
    ValidCodingParams n a (codingParams n a)) :
    0 < coinProbability (codingCoinCount L n a z) (fun r => AccurateEncoder L n a z w r) := by
  classical
  let p := codingParams n a
  obtain ⟨hnell, _, hR, _, _, _, _, _, hK, hS, _⟩ :=
    h_codingParams_bounds U settings hreal n a hn ha
  have hKpos : 0 < p.K := by
    dsimp only [p]
    rw [hK]
    have hellpos : 0 < (codingParams n a).ell := lt_of_lt_of_le hn hnell
    have hRpos : 0 < (codingParams n a).R := by omega
    positivity
  have hKS : p.K ≤ p.S := by
    change (codingParams n a).K ≤ (codingParams n a).S
    rw [hS]
    exact Nat.le_self_pow (by decide) _
  have hSpos : 0 < p.S := lt_of_lt_of_le hKpos hKS
  let B := a + sampleClock L z n
  have haB : a ≤ B := Nat.le_add_right _ _
  have hBpos : 0 < B := by omega
  let θ : ℕ → ℝ := fun i => smoothKernel L a (z ++ w.take i)
  let c : ℕ → ℕ := fun i => ⌊θ i * p.S⌋₊
  have hθ (i : ℕ) : θ i ∈ Set.Icc 0 1 :=
    (predictor_kernel_bounds U L a ha).2.1 _
  have hc (i : ℕ) : c i ≤ p.S := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hθ i).2
  -- The smoothing branch can supply either bit, independently in every block.
  let r : Bits (codingCoinCount L n a z) := fun k =>
    decide (k.val % B = a-1 ∧ k.val / B % p.S < c (k.val / B / p.S))
  have hbit (i j k : ℕ) (hi : i < n) (hj : j < p.S) (hk : k < a) :
      seedStream r ((i*p.S+j)*B+k) = decide (k = a-1 ∧ j < c i) := by
    have hkB : k < B := lt_of_lt_of_le hk haB
    have hij : i*p.S+j < n*p.S := by nlinarith
    have hfit : (i*p.S+j)*B+k < codingCoinCount L n a z := by
      change (i*p.S+j)*B+k < n*p.S*B
      have := Nat.mul_le_mul_right B (show i*p.S+j+1 ≤ n*p.S by omega)
      nlinarith
    have hdiv : ((i*p.S+j)*B+k)/B = i*p.S+j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hkB]
      simp
    have hround : (i*p.S+j)/p.S = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSpos, Nat.div_eq_of_lt hj]
      simp
    simp only [seedStream, dite_eq_left hfit, r, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hkB, hdiv, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hj, hround]
  have hsample (i j : ℕ) (hi : i < n) (hj : j < p.S) :
      sampleSmooth L a (z ++ w.take i)
        (fun k => seedStream r ((i*p.S+j)*B+k)) = decide (j < c i) := by
    have hall : (List.range (a-1)).all
        (fun k => !(seedStream r ((i*p.S+j)*B+k))) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      have hk' := List.mem_range.mp hk
      rw [hbit i j k hi hj (by omega)]
      simp [show k ≠ a-1 by omega]
    simp only [sampleSmooth, hall, ↓reduceIte]
    rw [hbit i j (a-1) hi hj (by omega)]
    simp
  have hfilter (s t : ℕ) :
      ((List.range s).filter (fun j => decide (j < t))).length = min s t := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      by_cases hst : s < t
      · simp [hst, Nat.min_eq_left (by omega : s ≤ t)]
      · simp [hst, Nat.min_eq_right (by omega : t ≤ s),
          Nat.min_eq_right (by omega : t ≤ s+1)]
  have hcount (i : ℕ) (hi : i < n) :
      estimatorCount L n a z (z ++ w.take i) i (seedStream r) = c i := by
    unfold estimatorCount
    change ((List.range p.S).filter (fun j =>
      sampleSmooth L a (z ++ w.take i)
        (fun k => seedStream r ((i*p.S+j)*B+k)))).length = c i
    have heq := List.filter_congr (l := List.range p.S)
      (fun j hj => hsample i j hi (List.mem_range.mp hj))
    rw [heq, hfilter, Nat.min_eq_right (hc i)]
  have haccurate : AccurateEncoder L n a z w r := by
    intro i
    change |(estimatorCount L n a z (z ++ w.take i.val) i.val
      (seedStream r) : ℝ)/p.S - θ i.val| ≤ 1/(p.K:ℝ)
    rw [hcount i.val (lt_of_lt_of_le i.isLt hw)]
    have hnonneg : 0 ≤ θ i.val * p.S := mul_nonneg (hθ i.val).1 (Nat.cast_nonneg _)
    have hfloor : (c i.val : ℝ) ≤ θ i.val * p.S := Nat.floor_le hnonneg
    have hceil : θ i.val * p.S < (c i.val : ℝ) + 1 := Nat.lt_floor_add_one _
    have hSr : (0 : ℝ) < p.S := Nat.cast_pos.mpr hSpos
    have hKr : (0 : ℝ) < p.K := Nat.cast_pos.mpr hKpos
    have hdown : (c i.val : ℝ)/p.S ≤ θ i.val := (div_le_iff₀ hSr).mpr hfloor
    rw [abs_of_nonpos (sub_nonpos.mpr hdown)]
    have herr : θ i.val - (c i.val : ℝ)/p.S ≤ 1/(p.S:ℝ) := by
      apply (le_div_iff₀ hSr).mpr
      have hcancel : ((c i.val : ℝ)/p.S) * p.S = c i.val := div_mul_cancel₀ _ hSr.ne'
      nlinarith
    have hrecip : 1/(p.S:ℝ) ≤ 1/(p.K:ℝ) :=
      one_div_le_one_div_of_le hKr (by exact_mod_cast hKS)
    linarith
  unfold coinProbability
  apply div_pos _ (Nat.cast_pos.mpr Fintype.card_pos)
  have hmass : (1 : ℝ) ≤ ∑ q : Bits (codingCoinCount L n a z),
      if AccurateEncoder L n a z w q then (1:ℝ) else 0 := by
    have h := Finset.single_le_sum (f := fun q : Bits (codingCoinCount L n a z) =>
      if AccurateEncoder L n a z w q then (1:ℝ) else 0)
      (s := Finset.univ) (a := r) (fun q _ => by split <;> norm_num) (Finset.mem_univ r)
    simpa only [ite_eq_left haccurate] using h
  linarith

/-- An event of positive probability among uniform coins is non-empty. -/
theorem positive_coin_event (t : ℕ) (P : Bits t → Prop) (h : 0 < coinProbability t P) :
    ∃ r, P r := by
  classical
  by_contra hnone
  have hz : coinProbability t P = 0 := by
    simp [coinProbability, not_exists.mp hnone]
  linarith

/-- At a good shift there is a seed for which the encoder is accurate. -/
theorem exists_accurateEncoder (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n) :
    ∃ r : Bits (codingCoinCount L n a z), AccurateEncoder L n a z w r := by
  apply positive_coin_event (codingCoinCount L n a z)
  exact encoder_accurate_mass U settings hreal L n a hn ha z w hw
    (fun _ _ _ => codingParams_bounds)

/-- A contiguous window of uniform coins has the uniform law. -/
theorem close_helper_coin_window (start width total : ℕ) (hfit : start + width ≤ total)
    (P : Bits width → Prop) :
    coinProbability total (fun r => P (fun k => r ⟨start + k.val, by omega⟩)) =
      coinProbability width P := by
  classical
  have hp := uniform_prefix_probability (start + width) total hfit
    (fun r => P (fun k => r (Fin.natAdd start k)))
  change coinProbability total (fun r => P (fun k => r ⟨start + k.val, by omega⟩)) =
    coinProbability (start + width) (fun r => P (fun k => r (Fin.natAdd start k))) at hp
  rw [hp]
  unfold coinProbability
  rw [← (Fin.appendEquiv start width).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, Fin.append_right]
  rw [Fintype.card_congr (Fin.appendEquiv start width).symm, Fintype.card_prod,
    Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Bits start) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Independent applications of a Boolean sampler have its Bernoulli product law. -/
theorem close_helper_iid_bool_law (B S : ℕ) (f : Bits B → Bool) (θ : ℝ)
    (hlaw : coinProbability B (fun r => f r = true) = θ) (g : Bits S → ℝ) :
    (∑ r : Fin S → Bits B, g (fun j => f (r j))) /
        (Fintype.card (Bits B) : ℝ)^S =
      ∑ b : Bits S, bernoulliWeight S θ b * g b := by
  classical
  let C : ℝ := Fintype.card (Bits B)
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hone (v : Bool → ℝ) :
      (∑ r : Bits B, v (f r)) = C * ((1-θ)*v false + θ*v true) := by
    have ht : (∑ r : Bits B, if f r = true then (1:ℝ) else 0) = C*θ := by
      have hx := (div_eq_iff hC).mp hlaw
      rw [mul_comm] at hx
      convert hx using 1
      apply Finset.sum_congr rfl
      intro r _
      by_cases hb : f r = true <;> simp [hb]
    calc
      _ = ∑ r : Bits B,
          ((if f r = true then (1:ℝ) else 0)*v true +
          (1-(if f r = true then (1:ℝ) else 0))*v false) := by
        apply Finset.sum_congr rfl
        intro r _
        cases f r <;> simp
      _ = C * ((1-θ)*v false + θ*v true) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_sub_distrib, ht]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        dsimp only [C]
        ring
  have hraw (S : ℕ) (g : Bits S → ℝ) :
      (∑ r : Fin S → Bits B, g (fun j => f (r j))) =
        C^S * ∑ b : Bits S, bernoulliWeight S θ b * g b := by
    induction S with
    | zero =>
      simp only [bernoulliWeight, Fin.prod_univ_zero, pow_zero, one_mul]
      simp only [Bits, Fintype.sum_unique]
      congr 1
      funext j
      exact j.elim0
    | succ S ih =>
      rw [← (Fin.snocEquiv (fun _ : Fin (S+1) => Bits B)).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      change (∑ r : Fin S → Bits B, ∑ q : Bits B,
        g (fun j => f ((Fin.snoc r q : Fin (S+1) → Bits B) j))) = _
      have hsnoc (r : Fin S → Bits B) (q : Bits B) :
          (fun j => f ((Fin.snoc r q : Fin (S+1) → Bits B) j)) =
            Fin.snoc (fun j => f (r j)) (f q) := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp
        · simp
      simp_rw [hsnoc]
      have hsum (r : Fin S → Bits B) :
          (∑ q : Bits B, g (Fin.snoc (fun j => f (r j)) (f q))) =
            C * ((1-θ)*g (Fin.snoc (fun j => f (r j)) false) +
              θ*g (Fin.snoc (fun j => f (r j)) true)) :=
        hone (fun b => g (Fin.snoc (fun j => f (r j)) b))
      simp_rw [hsum]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ih (fun b => g (Fin.snoc b false)),
        ih (fun b => g (Fin.snoc b true))]
      have hweight (b : Bits S) (c : Bool) :
          bernoulliWeight (S+1) θ (Fin.snoc b c) =
            bernoulliWeight S θ b * bitProb θ c := by
        simp [bernoulliWeight, Fin.prod_univ_castSucc]
      have hsplit : (∑ b : Bits (S+1), bernoulliWeight (S+1) θ b * g b) =
          (1-θ)*(∑ b : Bits S, bernoulliWeight S θ b * g (Fin.snoc b false)) +
          θ*(∑ b : Bits S, bernoulliWeight S θ b * g (Fin.snoc b true)) := by
        rw [← (Fin.snocEquiv (fun _ : Fin (S+1) => Bool)).sum_comp,
          Fintype.sum_prod_type]
        change (∑ c : Bool, ∑ b : Bits S,
          bernoulliWeight (S+1) θ (Fin.snoc b c) * g (Fin.snoc b c)) = _
        simp only [hweight, Fintype.sum_bool, bitProb, Bool.false_eq_true, ↓reduceIte]
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hsplit, pow_succ]
      ring
  rw [hraw]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hC)

/-- Reindexing a uniform tape into equal blocks preserves the sampler product law. -/
theorem close_helper_coin_block_expectation (B S : ℕ) (f : Bits B → Bool) (θ : ℝ)
    (hlaw : coinProbability B (fun r => f r = true) = θ) (g : Bits S → ℝ) :
    (∑ r : Bits (S*B), g (fun j =>
      f (fun k => r (finProdFinEquiv (j,k))))) / (Fintype.card (Bits (S*B)) : ℝ) =
      ∑ b : Bits S, bernoulliWeight S θ b * g b := by
  classical
  let e : (Fin S → Bits B) ≃ Bits (S*B) :=
    (Equiv.curry (Fin S) (Fin B) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  have he (r : Fin S → Bits B) :
      (fun j => f (fun k => e r (finProdFinEquiv (j,k)))) = (fun j => f (r j)) := by
    funext j
    congr 1
    funext k
    simp [e, Equiv.arrowCongr, Equiv.curry]
  rw [← e.sum_comp, Fintype.card_congr e.symm]
  simp_rw [he]
  have hc : (Fintype.card (Fin S → Bits B) : ℝ) = (Fintype.card (Bits B) : ℝ)^S := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hc]
  exact close_helper_iid_bool_law B S f θ hlaw g

/-- Disjoint estimator blocks have the Bernoulli empirical tail law. -/
theorem close_helper_estimator_bad_probability {U : MachineInterface}
    (L : Predictor U) (n a : ℕ) (ha : 0 < a) (z h : Word) (i : ℕ)
    (hi : i < n) (hh : h.length = z.length + i)
    (hlaw : coinProbability (a + L.clock h.length)
      (fun r => sampleSmooth L a h (seedStream r) = true) = smoothKernel L a h)
    (ξ : ℝ) :
    coinProbability (codingCoinCount L n a z) (fun r =>
      ξ < |(estimatorCount L n a z h i (seedStream r) : ℝ) /
        (codingParams n a).S - smoothKernel L a h|) =
      empiricalBad (codingParams n a).S (smoothKernel L a h) ξ := by
  classical
  let S := (codingParams n a).S
  let B := a + sampleClock L z n
  let T := a + L.clock h.length
  let start := i*S*B
  let f : Bits B → Bool := fun r => sampleSmooth L a h (seedStream r)
  have hclock : L.clock h.length ≤ sampleClock L z n := by
    rw [hh]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (L.clock (z.length+j.val)))
      (Finset.mem_univ (⟨i, by omega⟩ : Fin (n+1)))
  have hTB : T ≤ B := Nat.add_le_add_left hclock a
  have hsmooth (c d : ℕ → Bool) (heq : ∀ k < T, c k = d k) :
      sampleSmooth L a h c = sampleSmooth L a h d := by
    have hall : (List.range (a-1)).all (fun k => !(c k)) =
        (List.range (a-1)).all (fun k => !(d k)) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      apply forall_congr'
      intro k
      apply imp_congr_right
      intro hk
      rw [heq k (by have := List.mem_range.mp hk; dsimp [T]; omega)]
    have hlast : c (a-1) = d (a-1) := heq _ (by dsimp [T]; omega)
    have htail : (fun k : Fin (L.clock h.length) => c (a+k.val)) =
        (fun k : Fin (L.clock h.length) => d (a+k.val)) := by
      funext k
      exact heq _ (by dsimp [T]; omega)
    simp only [sampleSmooth, hall, hlast, htail]
  have hf : coinProbability B (fun r => f r = true) = smoothKernel L a h := by
    have hp := uniform_prefix_probability T B hTB
      (fun r => sampleSmooth L a h (seedStream r) = true)
    have heq (r : Bits B) : f r = sampleSmooth L a h (seedStream (takeBits hTB r)) := by
      apply hsmooth
      intro k hk
      simp only [seedStream, dite_eq_left hk, dite_eq_left (lt_of_lt_of_le hk hTB), takeBits]
    simpa only [← heq] using hp.trans hlaw
  have hfit : start + S*B ≤ codingCoinCount L n a z := by
    change i*S*B + S*B ≤ n*S*B
    calc
      i*S*B + S*B = (i+1)*S*B := by ring
      _ ≤ n*S*B := Nat.mul_le_mul_right B (Nat.mul_le_mul_right S (by omega))
  have hsample (r : Bits (codingCoinCount L n a z)) (j : Fin S) :
      sampleSmooth L a h (fun k => seedStream r ((i*S+j.val)*B+k)) =
        f (fun k => r ⟨start+(finProdFinEquiv (j,k)).val, by
          have := (finProdFinEquiv (j,k)).isLt
          omega⟩) := by
    apply hsmooth
    intro k hk
    have hkB : k < B := lt_of_lt_of_le hk hTB
    have hv : start + (finProdFinEquiv (j, (⟨k,hkB⟩ : Fin B))).val =
        (i*S+j.val)*B+k := by
      change i*S*B + (k+B*j.val) = (i*S+j.val)*B+k
      ring
    have hkr : (i*S+j.val)*B+k < codingCoinCount L n a z := by
      rw [← hv]
      have := (finProdFinEquiv (j, (⟨k,hkB⟩ : Fin B))).isLt
      omega
    simp only [seedStream, dite_eq_left hkB, dite_eq_left hkr]
    congr 1
    exact Fin.ext hv.symm
  have hcount (m : ℕ) (q : ℕ → Bool) :
      (((List.range m).filter q).length : ℝ) =
        ∑ j : Fin m, if q j.val then (1:ℝ) else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add,
        ih, Fin.sum_univ_castSucc]
      cases hq : q m <;> simp [hq]
  have hmean (r : Bits (codingCoinCount L n a z)) :
      (estimatorCount L n a z h i (seedStream r) : ℝ)/S =
        empiricalMean (fun j : Fin S => f (fun k : Fin B => r ⟨start+(finProdFinEquiv (j,k)).val,
          by have := (finProdFinEquiv (j,k)).isLt; omega⟩)) := by
    unfold estimatorCount
    rw [hcount]
    unfold empiricalMean
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hsample r j]
  let P : Bits S → Prop := fun b => ξ < |empiricalMean b - smoothKernel L a h|
  change coinProbability (codingCoinCount L n a z) (fun r =>
    ξ < |(estimatorCount L n a z h i (seedStream r) : ℝ)/S - smoothKernel L a h|) = _
  simp_rw [hmean]
  change coinProbability (codingCoinCount L n a z) (fun r =>
    (fun q : Bits (S*B) => P (fun j => f (fun k => q (finProdFinEquiv (j,k)))))
      (fun k => r ⟨start+k.val, by omega⟩)) = _
  rw [close_helper_coin_window start (S*B) (codingCoinCount L n a z) hfit
    (fun q : Bits (S*B) => P (fun j => f (fun k => q (finProdFinEquiv (j,k)))))]
  unfold coinProbability empiricalBad
  exact close_helper_coin_block_expectation B S f (smoothKernel L a h) hf
    (fun b => if P b then 1 else 0)

/-- A fixed-width payload recovers every integer that fits in its width. -/
theorem close_helper_fixedBits_value (k v : ℕ) (hv : v < 2 ^ k) :
    bigValue (fixedBits k v) = v := by
  induction k generalizing v with
  | zero => simp only [pow_zero] at hv; simp [fixedBits, bigValue, show v = 0 by omega]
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
    have hhalf : v/2 < 2^k := by
      rw [pow_succ] at hv
      omega
    have hbit : (if v.testBit 0 then 1 else 0 : ℕ) = v%2 := by
      rw [Nat.testBit_zero]
      have := Nat.mod_lt v (by decide : 0 < 2)
      split <;> simp_all
    rw [hbits]
    simp only [bigValue, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 2 * bigValue (fixedBits k (v/2)) + _ = v
    rw [ih _ hhalf, hbit]
    omega

/-- For a good shift and an accurate encoder, the private decoding of the code fails with
probability at most `|w| / (4 K)` (a union bound over the bit positions). -/
theorem decoder_failure_union (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (s : Fin (codingParams n a).M)
    (hs : GoodShift L n a z w s) (r : Bits (codingCoinCount L n a z))
    (he : AccurateEncoder L n a z w r)
    (h_rounded_estimates_agree : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a)
    (θ v v' : ℝ) (_hθ : θ ∈ Set.Icc 0 1)
    (_hv0 : v ∈ Set.Icc 0 1)
    (_hv1 : v' ∈ Set.Icc 0 1) (s : Fin (codingParams n a).M)
    (_hs : GoodShiftAt (codingParams n a) θ s)
    (_hv : |v - θ| ≤ tolerance (codingParams n a))
    (_hv' : |v' - θ| ≤ tolerance (codingParams n a)),
    roundClamp (codingParams n a) s.val v = roundClamp (codingParams n a) s.val v')
    (h_midpoint_payload_mem : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (G : ℕ) (_hG : 2 ≤ G) (st : ArithmeticState) (_hW : 0 < st.width)
    (_hunit : st.lo + st.width ≤ G ^ st.depth),
    (st.lo : ℝ) / (G : ℝ) ^ st.depth ≤
        (payloadNumerator G st : ℝ) / (2 : ℝ) ^ (payloadSize G st) ∧
      (payloadNumerator G st : ℝ) / (2 : ℝ) ^ (payloadSize G st) <
        (st.lo + st.width : ℕ) / (G : ℝ) ^ st.depth)
    (h_arithmeticDecode_correct : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (G : ℕ) (_hG : 2 ≤ G) (enc dec : Word → ℕ)
    (_he : ∀ v, 1 ≤ enc v ∧ enc v < G) (_hd : ∀ v, 1 ≤ dec v ∧ dec v < G) (w : Word)
    (num den : ℕ) (_hden : 0 < den)
    (_hagree : ∀ i : Fin w.length, enc (w.take i.val) = dec (w.take i.val))
    (_hmem : let st := arithmeticState G enc w;
      st.lo * den ≤ num * G ^ st.depth ∧ num * G ^ st.depth < (st.lo + st.width) * den),
    arithmeticDecode G dec w.length num den = w)
    (h_smoothSampler_law : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (L : Predictor U) (a : ℕ) (_ha : 2 ≤ a) (z : Word),
    coinProbability (a + L.clock z.length) (fun r => sampleSmooth L a z (seedStream r) = true) =
      smoothKernel L a z)
    (h_estimate_accuracy : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (K : ℕ) (_hK : 0 < K) (θ : ℝ) (_hθ : θ ∈ Set.Icc 0 1),
    empiricalBad (K ^ 3) θ (1 / (K : ℝ)) ≤ 1 / (4 * (K : ℝ)))
    (h_codingParams_bounds : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a),
    ValidCodingParams n a (codingParams n a))
    (h_gamma_roundtrip : ∀ (j : ℕ) (rest : Word),
    parseGamma (gamma j ++ rest) = some (j, rest)) :
    1 - (w.length : ℝ) / (4 * (codingParams n a).K) ≤
      privateSuccess L n a (encodeData L n a s.val z w (seedStream r)) z w := by
  classical
  let p := codingParams n a
  obtain ⟨hnell, _, hR, _, _, _, _, hG, hK, hS, _⟩ :=
    h_codingParams_bounds U settings hreal n a hn ha
  have hGtwo : 2 ≤ p.G := by dsimp only [p]; rw [hG]; nlinarith
  have hKpos : 0 < p.K := by
    dsimp only [p]
    rw [hK]
    have : 0 < (codingParams n a).ell := lt_of_lt_of_le hn hnell
    positivity
  have hSpos : (0 : ℝ) < p.S := by
    have : 0 < p.S := by change 0 < (codingParams n a).S; rw [hS]; exact pow_pos hKpos _
    exact_mod_cast this
  let enc : Word → ℕ := fun v => estimateIndex L n a s.val z (z ++ v) (seedStream r)
  let st := arithmeticState p.G enc w
  let k := payloadSize p.G st
  let num := payloadNumerator p.G st
  have hindex (coins : ℕ → Bool) (v : Word) :
      1 ≤ estimateIndex L n a s.val z (z ++ v) coins ∧
        estimateIndex L n a s.val z (z ++ v) coins < p.G := by
    dsimp only [estimateIndex, roundedCountExact]
    refine ⟨le_max_left _ _, lt_of_le_of_lt (b := p.G - 1) ?_ (by omega)⟩
    exact max_le (by omega) (min_le_left _ _)
  have hexact (count : ℕ) : roundedCountExact p s.val count =
      roundIndex p s.val ((count : ℝ) / p.S) := by
    have hceil (x : ℚ) : ⌈x⌉₊ = ⌈(x : ℝ)⌉₊ :=
      (Nat.map_ceil (Rat.castHom ℝ) Rat.cast_strictMono x).symm
    have hcast : (((p.G : ℚ) * ((count : ℚ) / p.S +
          (s.val : ℚ) / (8 * p.ell * p.R^3)) - 1/2 : ℚ) : ℝ) =
        (p.G : ℝ) * ((count : ℝ) / p.S + s.val * gridStep p) - 1/2 := by
      push_cast
      unfold gridStep
      ring
    unfold roundedCountExact roundIndex
    rw [hceil, hcast]
  have hmean (coins : ℕ → Bool) (i : Fin w.length) :
      (estimatorCount L n a z (z ++ w.take i.val) i.val coins : ℝ) / p.S ∈
        Set.Icc 0 1 := by
    have hcount : estimatorCount L n a z (z ++ w.take i.val) i.val coins ≤ p.S :=
      (List.length_filter_le _ _).trans_eq List.length_range
    exact ⟨div_nonneg (Nat.cast_nonneg _) hSpos.le,
      (div_le_one hSpos).mpr (by exact_mod_cast hcount)⟩
  have hencode : encodeData L n a s.val z w (seedStream r) =
      if w = [] ∨ w.length < k then [false] ++ gamma w.length ++ w
      else [true] ++ gamma w.length ++ gamma n ++ gamma a ++ gamma s.val ++ gamma k ++
        fixedBits k num := rfl
  have hdecode (q : Bits (codingCoinCount L n a z)) (hq : AccurateEncoder L n a z w q) :
      decoderOutput L (encodeData L n a s.val z w (seedStream r)) z (seedStream q) =
        some w := by
    rw [hencode]
    by_cases hliteral : w = [] ∨ w.length < k
    · rw [ite_eq_left hliteral]
      simp [decoderOutput, parseCode, h_gamma_roundtrip]
    · rw [ite_eq_right hliteral]
      let dec : Word → ℕ := fun v => estimateIndex L n a s.val z (z ++ v) (seedStream q)
      have hagree (i : Fin w.length) : enc (w.take i.val) = dec (w.take i.val) := by
        have hr := h_rounded_estimates_agree U settings hreal n a hn ha
          (smoothKernel L a (z ++ w.take i.val)) _ _
          ((predictor_kernel_bounds U L a ha).2.1 _) (hmean (seedStream r) i)
          (hmean (seedStream q) i) s (hs i) (he i) (hq i)
        unfold roundClamp at hr
        have hround : roundIndex p s.val
            ((estimatorCount L n a z (z ++ w.take i.val) i.val (seedStream r) : ℝ) / p.S) =
            roundIndex p s.val
            ((estimatorCount L n a z (z ++ w.take i.val) i.val (seedStream q) : ℝ) / p.S) := by
          exact_mod_cast (div_left_inj₀ (by exact_mod_cast (show p.G ≠ 0 by omega))).mp hr
        dsimp only [enc, dec, estimateIndex]
        rw [List.length_append, List.length_take, Nat.min_eq_left i.isLt.le,
          Nat.add_sub_cancel_left]
        change roundedCountExact p s.val _ = roundedCountExact p s.val _
        rw [hexact, hexact]
        exact hround
      obtain ⟨_, hW, hunit, _⟩ :=
        arithmeticInterval_invariant p.G hGtwo enc (hindex _) w
      have hDpos : (0 : ℝ) < (p.G : ℝ)^st.depth := by positivity
      have hPpos : (0 : ℝ) < (2 : ℝ)^k := by positivity
      obtain ⟨hlo, hhi⟩ := h_midpoint_payload_mem U settings hreal p.G hGtwo st hW hunit
      have hmem : st.lo * 2^k ≤ num * p.G^st.depth ∧
          num * p.G^st.depth < (st.lo + st.width) * 2^k := by
        constructor
        · exact_mod_cast (div_le_div_iff₀ hDpos hPpos).mp hlo
        · exact_mod_cast (div_lt_div_iff₀ hPpos hDpos).mp hhi
      have hnum : num < 2^k := by
        have hcap : ((st.lo + st.width : ℕ) : ℝ) / (p.G : ℝ)^st.depth ≤ 1 :=
          (div_le_one hDpos).mpr (by exact_mod_cast hunit)
        exact_mod_cast (div_lt_one hPpos).mp (lt_of_lt_of_le hhi hcap)
      have hout := h_arithmeticDecode_correct U settings hreal p.G hGtwo enc dec
        (hindex _) (hindex _) w num (2^k) (by positivity) hagree hmem
      have hk : k ≤ w.length := by omega
      have hparse : parseCode ([true] ++ gamma w.length ++ gamma n ++ gamma a ++
          gamma s.val ++ gamma k ++ fixedBits k num) =
          some (true, w.length, n, a, s.val, k, fixedBits k num) := by
        simp [parseCode, List.append_assoc, h_gamma_roundtrip, hw, ha, s.isLt, hk, fixedBits]
      simp only [decoderOutput, hparse]
      change some (arithmeticDecode p.G dec w.length (bigValue (fixedBits k num)) (2^k)) =
        some w
      rw [close_helper_fixedBits_value k num hnum]
      exact congrArg some hout
  let Bad : Fin w.length → Bits (codingCoinCount L n a z) → Prop := fun i q =>
    tolerance p < |(estimatorCount L n a z (z ++ w.take i.val) i.val (seedStream q) : ℝ) /
      p.S - smoothKernel L a (z ++ w.take i.val)|
  have hbad (i : Fin w.length) :
      coinProbability (codingCoinCount L n a z) (Bad i) ≤ 1 / (4 * (p.K : ℝ)) := by
    have hlaw := close_helper_estimator_bad_probability L n a (by omega) z
      (z ++ w.take i.val) i.val (lt_of_lt_of_le i.isLt hw)
      (by simp [List.length_take])
      (h_smoothSampler_law U settings hreal L a ha _) (tolerance p)
    change coinProbability _ (Bad i) = empiricalBad p.S _ (tolerance p) at hlaw
    rw [hlaw]
    change empiricalBad (codingParams n a).S _ (1 / ((codingParams n a).K : ℝ)) ≤ _
    rw [hS]
    exact h_estimate_accuracy U settings hreal p.K hKpos _
      ((predictor_kernel_bounds U L a ha).2.1 _)
  have hpoint (q : Bits (codingCoinCount L n a z)) :
      (1 : ℝ) - (∑ i : Fin w.length, if Bad i q then 1 else 0) ≤
        if decoderOutput L (encodeData L n a s.val z w (seedStream r)) z
          (seedStream q) = some w then 1 else 0 := by
    by_cases hq : AccurateEncoder L n a z w q
    · rw [ite_eq_left (hdecode q hq)]
      have : 0 ≤ ∑ i : Fin w.length, if Bad i q then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
      linarith
    · obtain ⟨i, hi⟩ := not_forall.mp hq
      have hi' : Bad i q := lt_of_not_ge hi
      have hsum : (1 : ℝ) ≤ ∑ j : Fin w.length, if Bad j q then 1 else 0 := by
        have hh := Finset.single_le_sum (f := fun j => if Bad j q then (1 : ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
        simpa only [ite_eq_left hi'] using hh
      split <;> linarith
  have hcard : (0 : ℝ) < Fintype.card (Bits (codingCoinCount L n a z)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hunion : 1 - (∑ i : Fin w.length,
      coinProbability (codingCoinCount L n a z) (Bad i)) ≤
      privateSuccess L n a (encodeData L n a s.val z w (seedStream r)) z w := by
    have hsum := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hpoint q)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    rw [Finset.sum_comm] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hcard.le
    simp only [sub_div, div_self hcard.ne'] at hdiv
    simp only [coinProbability, privateSuccess, div_eq_mul_inv, Finset.sum_mul]
    simp only [div_eq_mul_inv, Finset.sum_mul] at hdiv
    convert hdiv using 1
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : decoderOutput L (encodeData L n a s.val z w (seedStream r)) z
        (seedStream q) = some w <;> simp only [hq, ite_true, ite_false]
  have htail : (∑ i : Fin w.length, coinProbability (codingCoinCount L n a z) (Bad i)) ≤
      (w.length : ℝ) / (4 * p.K) := by
    calc
      _ ≤ ∑ _i : Fin w.length, 1 / (4 * (p.K : ℝ)) :=
        Finset.sum_le_sum (fun i _ => hbad i)
      _ = _ := by simp; ring
  change 1 - (w.length : ℝ) / (4 * p.K) ≤ _
  linarith

/-- For `m ≤ n` bit positions the union-bound failure probability `m / (4 K)` leaves
success probability at least `2/3`. -/
theorem coding_union_slack (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n a m : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (hm : m ≤ n)
    (h_codingParams_bounds : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n a : ℕ) (_hn : 0 < n) (_ha : 2 ≤ a),
    ValidCodingParams n a (codingParams n a)) :
    (2/3:ℝ) ≤ 1-(m:ℝ)/(4*(codingParams n a).K) := by
  obtain ⟨hnell, _, hR, _, _, _, _, _, hK, _⟩ :=
    h_codingParams_bounds U settings hreal n a hn ha
  have hRcube : 1 ≤ (codingParams n a).R ^ 3 :=
    one_le_pow₀ (by omega)
  have hnK : n ≤ (codingParams n a).K := by
    calc
      n ≤ (codingParams n a).ell := hnell
      _ ≤ 32 * (codingParams n a).ell := by omega
      _ ≤ 32 * (codingParams n a).ell * (codingParams n a).R ^ 3 := by
        simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left (32 * (codingParams n a).ell) hRcube
      _ = (codingParams n a).K := hK.symm
  have hKpos : (0 : ℝ) < (codingParams n a).K := by
    exact_mod_cast (lt_of_lt_of_le hn hnK)
  have hmK : (m : ℝ) ≤ (codingParams n a).K := by
    exact_mod_cast (hm.trans hnK)
  have hden : (0 : ℝ) < 4 * (codingParams n a).K := by positivity
  have hfailure : (m : ℝ) / (4 * (codingParams n a).K) ≤ 1 / 3 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  linarith

/-- At a good shift and an accurate encoder, the decoder given the encoded data succeeds on
`w` with probability at least `2/3`. -/
theorem fixedCode_decoder_success (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (z w : Word) (hw : w.length ≤ n)
    (s : Fin (codingParams n a).M)
    (hs : GoodShift L n a z w s) (r : Bits (codingCoinCount L n a z))
    (he : AccurateEncoder L n a z w r) :
    (2/3:ℝ) ≤ privateSuccess L n a (encodeData L n a s.val z w (seedStream r)) z w := by
  have hfail := decoder_failure_union U settings hreal L n a hn ha z w hw s hs r he
    (fun _ _ _ n a hn ha θ v v' _ => rounded_estimates_agree n a hn ha θ v v')
    (fun _ _ _ => midpoint_payload_mem)
    (fun _ _ _ G hG enc dec he _ w num den _ =>
      arithmeticDecode_correct G hG enc dec he w num den)
    (fun U _ _ => smoothSampler_law U)
    estimate_accuracy (fun _ _ _ => codingParams_bounds) gamma_roundtrip
  exact le_trans
    (coding_union_slack U settings hreal n a w.length hn ha hw
      (fun _ _ _ => codingParams_bounds)) hfail

/-- A finite table indexed by a bounded string length belongs to Cobham's algebra. -/
theorem close_helper_length_table {n : ℕ} {g : (Fin n → Word) → Word}
    (hg : Complexity.Cobham g) (f : ℕ → Word) (B : ℕ) :
    Complexity.Cobham (fun v => f (min (g v).length B)) := by
  induction B with
  | zero => simpa using (Complexity.Cobham.const (n := n) (f 0))
  | succ B ih =>
    have hc := Complexity.Cobham.lenLeFlag_mem
      (Complexity.Cobham.const (List.replicate B false)) hg
    refine (Complexity.Cobham.iteFn hc ih (Complexity.Cobham.const (f (B+1)))).of_eq ?_
    intro v
    by_cases hle : (g v).length ≤ B
    · have hflag : Complexity.Cobham.lenLeFlag (List.replicate B false) (g v) =
          [true] := by simp [hle]
      simp [hflag, Complexity.caseBit₀, Nat.min_eq_left hle,
        Nat.min_eq_left (show (g v).length ≤ B+1 by omega)]
    · have hflag : Complexity.Cobham.lenLeFlag (List.replicate B false) (g v) =
          [false] := by
        rcases Complexity.Cobham.lenLeFlag_flag (List.replicate B false) (g v)
          with h | h
        · have := (Complexity.Cobham.lenLeFlag_eq_true_iff _ _).mp h
          simp only [List.length_replicate] at this
          exact False.elim (hle this)
        · exact h
      simp [hflag, Complexity.caseBit₀,
        Nat.min_eq_right (show B+1 ≤ (g v).length by omega)]

/-- Comparison of a binary fraction with a fixed rational threshold is in FP. -/
theorem close_helper_dyadic_threshold_FP (A B : ℕ) :
    (fun w : Word => [decide (B * 2^w.length ≤ A * bigValue w)]) ∈ Complexity.FP := by
  let step := fun (b : Bool) (v : Fin 2 → Word) =>
    List.replicate ((A * (if b then 1 else 0) + min (v 1).length A) / 2) false
  have hstep (b : Bool) : Complexity.Cobham (step b) :=
    close_helper_length_table (Complexity.Cobham.proj 1)
      (fun s => List.replicate ((A * (if b then 1 else 0) + s) / 2) false) A
  let run := fun w => Complexity.recNotation (n := 0) (fun _ => [])
    (step false) (step true) w Fin.elim0
  have hbound (w : Word) (v : Fin 0 → Word) :
      (Complexity.recNotation (fun _ => []) (step false) (step true) w v).length ≤ A := by
    cases w with
    | nil => simp
    | cons b w =>
      have hmin := Nat.min_le_right
        (Complexity.recNotation (fun _ : Fin 0 → Word => []) (step false) (step true) w v).length A
      cases b <;>
        simp only [Complexity.recNotation_cons, Bool.cond_false, Bool.cond_true, step,
          List.length_replicate, Bool.false_eq_true,
          ↓reduceIte, Nat.mul_zero, Nat.mul_one, Nat.zero_add] <;> omega
  have hfold (w : Word) (r : ℕ) :
      w.foldl (fun r b => 2*r + if b then 1 else 0) r =
        2^w.length*r + bigValue w := by
    induction w generalizing r with
    | nil => simp [bigValue]
    | cons b w ih =>
      simp only [List.foldl_cons, bigValue, List.length_cons, Nat.mul_zero, Nat.zero_add]
      rw [ih, ih, pow_succ]
      ring
  have hcons (b : Bool) (w : Word) :
      bigValue (b::w) = (if b then 1 else 0)*2^w.length + bigValue w := by
    simp only [bigValue, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    rw [hfold, Nat.mul_comm]
    rfl
  have hquot (w : Word) : (run w).length = A * bigValue w / 2^w.length := by
    induction w with
    | nil => simp [run, bigValue]
    | cons b w ih =>
      have hm : min (run w).length A = (run w).length :=
        Nat.min_eq_left (hbound w Fin.elim0)
      have heq : run (b::w) =
          List.replicate ((A * (if b then 1 else 0) + min (run w).length A) / 2) false := by
        cases b <;> rfl
      rw [heq, List.length_replicate, hm, ih, hcons, List.length_cons, pow_succ,
        ← Nat.div_div_eq_div_mul]
      congr 1
      rw [Nat.mul_add]
      rw [show A * ((if b then 1 else 0) * 2^w.length) =
        2^w.length * (A * (if b then 1 else 0)) by ring]
      rw [Nat.mul_add_div (by positivity)]
  have hrun : Complexity.Cobham (fun v : Fin 1 → Word => run (v 0)) := by
    have hr := Complexity.Cobham.boundedRec (n := 0) Complexity.Cobham.empty
      (hstep false) (hstep true) (Complexity.Cobham.const (List.replicate A false))
      (by intro w v; simpa using hbound w v)
    refine hr.of_eq ?_
    intro v
    congr 1
    funext i
    exact i.elim0
  have hout := close_helper_length_table hrun (fun s => [decide (B ≤ s)]) A
  apply Complexity.CobhamFP_subset_FP
  refine hout.of_eq ?_
  intro v
  rw [Nat.min_eq_left (hbound (v 0) Fin.elim0), hquot]
  simp only [Nat.le_div_iff_mul_le (show 0 < 2^(v 0).length by positivity)]

/-- The arithmetic decoding of a payload is polynomial-time computable, given that the
model's integer probabilities are. -/
theorem decoderLocal_FP (G m : ℕ) (q : Word → ℕ) :
    (fun payload => arithmeticDecode G q m (bigValue payload) (2 ^ payload.length)) ∈
      Complexity.FP := by
  have haux (k : ℕ) (st : ArithmeticState) (acc : Word) :
      (fun payload => arithmeticDecodeAux G q (bigValue payload) (2^payload.length)
        k st acc) ∈ Complexity.FP := by
    induction k generalizing st acc with
    | zero => exact Complexity.constFn_mem_FP acc
    | succ m ih =>
      have hc := close_helper_dyadic_threshold_FP (G^(st.depth+1))
        (st.lo*G+st.width*(G-q acc))
      have ht := ih (intervalStep G (q acc) true st) (acc++[true])
      have hf := ih (intervalStep G (q acc) false st) (acc++[false])
      have hs := Complexity.Cobham.selectHeadFn_mem_FP hc ht hf
      convert hs using 1
      funext payload
      simp only [arithmeticDecodeAux, Complexity.Cobham.selectHead, List.head?_cons]
      have heq : decide (¬ (bigValue payload * G^(st.depth+1) <
          (st.lo*G+st.width*(G-q acc))*2^payload.length)) =
          decide ((st.lo*G+st.width*(G-q acc))*2^payload.length ≤
            G^(st.depth+1)*bigValue payload) := by
        congr 1
        rw [Nat.not_lt, Nat.mul_comm (bigValue payload)]
      rw [heq]
      cases h : decide ((st.lo*G+st.width*(G-q acc))*2^payload.length ≤
        G^(st.depth+1)*bigValue payload) <;> simp
  exact haux m ⟨0,1,0⟩ []

/-- The decoder of a polynomial-time predictor has a polynomial running time bound
(`DecoderRuntime`). -/
theorem decoder_time_bound (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (hPPT : PolynomialClock L.clock) :
    ∃ D e, DecoderRuntime settings L D e := by
  exact hreal.decoder_ppt L hPPT

/-- The compiled decoder consists of the decoder header, the encoded predictor program,
the program itself and the code. -/
theorem compiledDecoder_length (U : MachineInterface) (settings : HNRejectionSettings)
    (L : Predictor U) (code : Word) :
    (compiledDecoder settings L code).length =
      settings.decoderHeader.length + E L.program.length + L.program.length + code.length := by
  simp [compiledDecoder, gamma_length, Nat.add_assoc]

/-- Smoothed coding: for a polynomial-time predictor there is a polynomial time bound such
that every word `w` of length at most `n` has a description of length at most
`-log₂ P(w) + overhead` that succeeds with probability at least `2/3`. -/
theorem smoothed_coding (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (L : Predictor U) (hPPT : PolynomialClock L.clock) :
    ∃ D e : ℕ, DecoderRuntime settings L D e ∧ ∀ n a,
      0 < n → 2 ≤ a → ∀ z w, w.length ≤ n → ∃ d : Word,
        (d.length:ℝ) ≤ -log2 (wordProbability (smoothKernel L a) z w)+overhead settings L n a ∧
        ∀ T, D*(z.length+n+2^a+2)^e ≤ T → (2/3:ℝ) ≤ programSuccess U T d z w := by
  obtain ⟨D,e,hruntime⟩ := decoder_time_bound U settings hreal L hPPT
  refine ⟨D,e,hruntime,?_⟩
  intro n a hn ha z w hw
  obtain ⟨s,hs⟩ := exists_goodShift U settings hreal L n a hn ha z w hw
  obtain ⟨r,hr⟩ := exists_accurateEncoder U settings hreal L n a hn ha z w hw
  let code := encodeData L n a s.val z w (seedStream r)
  obtain ⟨hcode,hlen⟩ := code_length_le U settings hreal L n a hn ha z w hw s r hr
  refine ⟨compiledDecoder settings L code,?_,?_⟩
  · rw [compiledDecoder_length U settings]
    push_cast
    dsimp [overhead]
    linarith
  · intro T hT
    rw [(hruntime.2.2 n a code z hn ha hcode).2 T hT |>.2 w]
    exact fixedCode_decoder_success U settings hreal L n a hn ha z w hw s hs r hr

/-- Explicit form of the coding overhead: the program, its length code, the decoder header,
and `64 * log₂ (n * 2 ^ a + 2) + 67` further bits. -/
theorem coding_overhead_explicit (U : MachineInterface)
    (settings : HNRejectionSettings)
    (L : Predictor U) (n a : ℕ) :
    overhead settings L n a = L.program.length + E L.program.length +
      settings.decoderHeader.length + 64 * log2 ((n : ℝ) * 2 ^ a + 2) + 67 := by
  rfl

/-- Every `δ > 0` admits a dyadic precision `a ≥ 2` with `dyadic a ≤ δ / 48`. -/
theorem dyadic_precision (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℕ, 2 ≤ a ∧ 0 < dyadic a ∧ dyadic a ≤ δ/48 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (δ / 48))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 2, by omega, ?_, ?_⟩
  · unfold dyadic
    positivity
  · unfold dyadic
    apply (one_div_le (by positivity) (div_pos hδ (by norm_num))).2
    exact hn.le.trans (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_add_right n 2))

/-- A predictable source has, for each `δ > 0`, a fixed polynomial-time predictor that
predicts it up to `(dyadic a) ^ 2` with a smoothing precision `dyadic a ≤ δ / 48`. -/
theorem exists_fixed_smoothedPredictor (U : MachineInterface)
    (X : SourceFamily) (h : Predictable U X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℕ, ∃ L : Predictor U, 2 ≤ a ∧ dyadic a ≤ δ/48 ∧
      PolynomialClock L.clock ∧ PredictsAt L X ((dyadic a)^2) ∧ g (dyadic a) ≤ 12*dyadic a := by
  obtain ⟨a,ha,hpos,hsmall⟩ := dyadic_precision δ hδ
  obtain ⟨L,hPPT,N₀,hN₀,hgood⟩ := h ((dyadic a)^2) (sq_pos_of_pos hpos)
  exact ⟨a,L,ha,hsmall,hPPT,⟨N₀,hN₀,hgood⟩,g_dyadic_le a ha⟩

/-- A polynomial coding clock `D * (|z| + n + 2 ^ a + 2) ^ e` is eventually bounded by a
monomial `N ^ c` for all `z` of length at most `N`. -/
theorem codingClock_eventually_monomial (D e n a : ℕ) (he : 1 ≤ e) :
    ∃ c N₀, 1 ≤ c ∧ 2 ≤ N₀ ∧ ∀ N, N₀ ≤ N → ∀ z : Word, z.length ≤ N →
      D*(z.length+n+2^a+2)^e ≤ N^c := by
  refine ⟨e + 1, max 2 (max (n + 2^a + 2) (D * 2^e)), by omega,
    le_max_left _ _, ?_⟩
  intro N hN z hz
  have hfixed : n + 2^a + 2 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hcoeff : D * 2^e ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hbase : z.length + n + 2^a + 2 ≤ 2 * N := by omega
  calc
    D * (z.length + n + 2^a + 2)^e ≤ D * (2 * N)^e :=
      Nat.mul_le_mul_left D (Nat.pow_le_pow_left hbase e)
    _ = (D * 2^e) * N^e := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ N * N^e := Nat.mul_le_mul_right _ hcoeff
    _ = N^(e + 1) := by rw [pow_succ, Nat.mul_comm]

/-- There are at most `N / n + 1` blocks, each of length at most `n`, and the history of
block `j` has length `j * n ≤ N`. -/
theorem block_geometry (N n : ℕ) (hn : 0 < n) :
    (blockCount N n : ℝ) ≤ (N : ℝ) / (n : ℝ) + 1 ∧
      ∀ x : Bits N, ∀ j : Fin (blockCount N n),
        (blockWord x n j.val).length ≤ n ∧ (blockHistory x n j.val).length = j.val * n ∧
          j.val * n ≤ N := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcount : blockCount N n * n ≤ N + n := by
    calc
      blockCount N n * n ≤ N + n - 1 := Nat.div_mul_le_self _ _
      _ ≤ N + n := Nat.sub_le _ _
  refine ⟨?_, ?_⟩
  · calc
      (blockCount N n : ℝ) ≤ ((N : ℝ) + n) / n := by
        apply (le_div_iff₀ hnR).2
        exact_mod_cast hcount
      _ = (N : ℝ) / n + 1 := by rw [add_div, div_self hnR.ne']
  · intro x j
    have hj : j.val < (N + n - 1) / n := j.isLt
    have hstart : j.val * n ≤ N := by
      have hmul := (Nat.lt_div_iff_mul_lt hn).1 hj
      omega
    refine ⟨List.length_take_le n _, ?_, hstart⟩
    simp only [blockHistory, List.length_take, List.length_ofFn,
      Nat.min_eq_left hstart]

/-- The block-wise codelengths `-log₂ P(block | history)` add up to `-log₂ P(x)`. -/
lemma close_helper_block_log_sum {N : ℕ} (K : Kernel)
    (hpos : ∀ z, 0 < K z ∧ K z < 1) (x : Bits N) (n : ℕ) (hn : 0 < n) :
    (∑ j : Fin (blockCount N n),
      -log2 (wordProbability K (blockHistory x n j.val) (blockWord x n j.val))) =
      -log2 (wordProbability K [] (List.ofFn x)) := by
  classical
  have hbit (z : Word) (b : Bool) : 0 < bitProb (K z) b := by
    cases b <;> simp only [bitProb, Bool.false_eq_true, ite_false, ite_true]
    · exact sub_pos.mpr (hpos z).2
    · exact (hpos z).1
  have hlog (z w : Word) :
      -log2 (wordProbability K z w) =
        ∑ i : Fin w.length, -log2 (bitProb (K (z ++ w.take i.val)) (w.get i)) := by
    unfold log2 wordProbability
    rw [Real.log_prod (fun i _ => (hbit _ _).ne')]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.sum_neg_distrib]
  obtain ⟨e, he, hinv⟩ := bit_block_bijection N n hn
  let loss : Fin N → ℝ := fun i =>
    -log2 (bitProb (K ((List.ofFn x).take i.val)) (x i))
  have hblock (j : Fin (blockCount N n)) :
      -log2 (wordProbability K (blockHistory x n j.val) (blockWord x n j.val)) =
        ∑ i : Fin (min n (N - j.val * n)), loss (e.symm ⟨j, i⟩) := by
    rw [hlog]
    have hlen : (blockWord x n j.val).length = min n (N - j.val * n) := by
      simp [blockWord]
    apply Fintype.sum_equiv (finCongr hlen)
    intro i
    have hi : i.val < n := by
      have hlt : i.val < min n (N - j.val * n) := by
        simpa only [hlen] using i.isLt
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hidx : (e.symm ⟨j, finCongr hlen i⟩).val = j.val * n + i.val := by
      simpa using hinv ⟨j, finCongr hlen i⟩
    have hprefix : blockHistory x n j.val ++ (blockWord x n j.val).take i.val =
        (List.ofFn x).take (j.val * n + i.val) := by
      simp only [blockHistory, blockWord, List.take_take, min_eq_left hi.le]
      exact List.take_add.symm
    have hget : (blockWord x n j.val).get i = x (e.symm ⟨j, finCongr hlen i⟩) := by
      have hi' : i.val < (((List.ofFn x).drop (j.val * n)).take n).length := i.isLt
      change (((List.ofFn x).drop (j.val * n)).take n)[i.val]'hi' =
        x (e.symm ⟨j, finCongr hlen i⟩)
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      exact hidx.symm
    dsimp only [loss]
    rw [hprefix, hidx, hget]
  simp_rw [hblock]
  rw [← Fintype.sum_sigma (fun p => loss (e.symm p))]
  rw [e.symm.sum_comp]
  rw [hlog]
  symm
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := x)))
  intro i
  simp only [loss, List.nil_append, List.get_eq_getElem, List.getElem_ofFn]
  rfl

/-- Coding a source block by block with codes of length `-log₂ P(w) + H` gives an `rK`-budget
of `avgKL μ K + H / n + H / N` per bit. -/
theorem block_code_budget (U : MachineInterface)
    {N : ℕ} (μ : FiniteLaw N) (L : Predictor U) (n a c : ℕ) (hn : 0 < n) (ha : 2 ≤ a)
    (hN : 0 < N) (H : ℝ) (hH : 0 ≤ H) (K : Kernel) (hK : K = smoothKernel L a)
    (hchain : crossEntropy μ K = entropyBits μ + N * avgKL μ K)
    (hcount : (blockCount N n : ℝ) ≤ (N : ℝ) / (n : ℝ) + 1)
    (hgeom : ∀ x : Bits N, ∀ j : Fin (blockCount N n), (blockWord x n j.val).length ≤ n ∧
      (blockHistory x n j.val).length = j.val * n ∧ j.val * n ≤ N)
    (hmin : ∀ (U : MachineInterface) (t : ℕ) (w z : Word) (k : ℕ)
      (_hne : ∃ b, RKBudget U t w z b),
    RKBudget U t w z k ↔ rkCost U t w z ≤ k)
    (hcode : ∀ z w, z.length ≤ N → w.length ≤ n → ∃ d : Word,
      (d.length : ℝ) ≤ -log2 (wordProbability K z w) + H ∧
        (2 / 3 : ℝ) ≤ programSuccess U (standardClock c N) d z w) :
    HasRKBudget U μ n c (avgKL μ K + H / (n : ℝ) + H / (N : ℝ)) := by
  classical
  let cost : Fin (blockCount N n) → Bits N → ℕ := fun j x =>
    if 0 < μ.mass x then
      rkCost U (standardClock c N) (blockWord x n j.val) (blockHistory x n j.val)
    else 0
  have hdescription (j : Fin (blockCount N n)) (x : Bits N) :
      RKBudget U (standardClock c N) (blockWord x n j.val) (blockHistory x n j.val)
        (rkCost U (standardClock c N) (blockWord x n j.val) (blockHistory x n j.val)) ∧
      (rkCost U (standardClock c N) (blockWord x n j.val)
        (blockHistory x n j.val) : ℝ) ≤
        -log2 (wordProbability K (blockHistory x n j.val) (blockWord x n j.val)) + H := by
    obtain ⟨hw, hlen, hstart⟩ := hgeom x j
    obtain ⟨d, hd, hs⟩ := hcode (blockHistory x n j.val) (blockWord x n j.val)
      (by omega) hw
    have hb : RKBudget U (standardClock c N) (blockWord x n j.val)
        (blockHistory x n j.val) d.length := ⟨d, le_rfl, hs⟩
    have hne := Exists.intro d.length hb
    refine ⟨(hmin _ _ _ _ _ hne).2 le_rfl, ?_⟩
    exact (Nat.cast_le.mpr ((hmin _ _ _ _ _ hne).1 hb)).trans hd
  refine ⟨cost, ?_, ?_⟩
  · intro j x hx
    simpa only [cost, hx, ite_true] using (hdescription j x).1
  · have hpos : ∀ z, 0 < K z ∧ K z < 1 := by
      rw [hK]
      exact (predictor_kernel_bounds U L a ha).2.2.1
    have hpoint (x : Bits N) (hx : 0 < μ.mass x) :
        (∑ j, (cost j x : ℝ)) ≤
          -log2 (wordProbability K [] (List.ofFn x)) + (blockCount N n : ℝ) * H := by
      calc
        (∑ j, (cost j x : ℝ)) ≤ ∑ j : Fin (blockCount N n),
            (-log2 (wordProbability K (blockHistory x n j.val)
              (blockWord x n j.val)) + H) := by
          apply Finset.sum_le_sum
          intro j hj
          simpa only [cost, hx, ite_true] using (hdescription j x).2
        _ = _ := by
          rw [Finset.sum_add_distrib, close_helper_block_log_sum K hpos x n hn]
          simp
    have hexpect : expectation μ (fun x => ∑ j, (cost j x : ℝ)) ≤
        crossEntropy μ K + (blockCount N n : ℝ) * H := by
      unfold crossEntropy
      unfold expectation
      calc
        _ ≤ ∑ x, μ.mass x *
            (-log2 (wordProbability K [] (List.ofFn x)) + (blockCount N n : ℝ) * H) := by
          apply Finset.sum_le_sum
          intro x hx
          by_cases hmass : 0 < μ.mass x
          · exact mul_le_mul_of_nonneg_left (hpoint x hmass) (μ.nonneg x)
          · have hz : μ.mass x = 0 := le_antisymm (le_of_not_gt hmass) (μ.nonneg x)
            simp [hz]
        _ = _ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_mass, one_mul]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc
      _ ≤ crossEntropy μ K + (blockCount N n : ℝ) * H := hexpect
      _ ≤ crossEntropy μ K + ((N : ℝ) / n + 1) * H :=
        add_le_add_right (mul_le_mul_of_nonneg_right hcount hH) _
      _ = _ := by
        rw [hchain]
        field_simp [hnR, hNR]
        ring

/-- A kernel with all conditional probabilities strictly between `0` and `1` dominates the
support of every finite law. -/
theorem positive_kernel_support {N : ℕ} (μ : FiniteLaw N) (K : Kernel)
    (hint : ∀ z, 0 < K z ∧ K z < 1) :
    SupportDominates μ K := by
  intro x hx
  unfold wordProbability
  apply Finset.prod_pos
  intro i hi
  unfold bitProb
  split
  · exact (hint _).1
  · linarith [(hint (([] : Word) ++ (List.ofFn x).take i.val)).2]

/-- The coding overhead is nonnegative. -/
theorem overhead_nonneg (settings : HNRejectionSettings) {U : MachineInterface}
    (L : Predictor U) (n a : ℕ) (hn : 0 < n) :
    0 ≤ overhead settings L n a := by
  have hlog : 0 ≤ log2 ((n : ℝ) * 2 ^ a + 2) := by
    unfold log2
    apply div_nonneg
    · apply Real.log_nonneg
      have hprod : 0 ≤ (n : ℝ) * 2 ^ a := by positivity
      linarith
    · exact Real.log_nonneg (by norm_num)
  unfold overhead
  positivity

/-- For `N ≥ 2` the standard clock `standardClock c N` equals the monomial `N ^ (c + 1)`. -/
theorem standardClock_eq_monomial (c N : ℕ) (hN : 2 ≤ N) :
    standardClock c N = N^(c+1) := by
  unfold standardClock
  exact max_eq_right (Nat.pow_le_pow_left hN (c+1))

/-- An `rK`-budget `a` is also an `rK`-budget `b` for every `b ≥ a`. -/
theorem HasRKBudget.mono {N : ℕ} (U : MachineInterface) (μ : FiniteLaw N) (n c : ℕ)
    {a b : ℝ} (h : HasRKBudget U μ n c a) (hab : a ≤ b) :
    HasRKBudget U μ n c b := by
  obtain ⟨cost,hcost,hbound⟩ := h
  refine ⟨cost,hcost,le_trans hbound ?_⟩
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg N))

/-- A fixed polynomial-time predictor that predicts the source `X` yields an `rK`-budget of
`g α + overhead / n + overhead / N` per bit for all large `N`. -/
theorem fixedPredictor_prequential_coding (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (L : Predictor U) (hPPT : PolynomialClock L.clock) (a : ℕ)
    (ha : 2 ≤ a) (α : ℝ) (hα : α = dyadic a) (hL : PredictsAt L X (α ^ 2)) (n : ℕ)
    (hn : 0 < n) :
    ∃ c N₀, 1 ≤ N₀ ∧ ∀ N, N₀ ≤ N →
      HasRKBudget U (X N) n c
        (g α + overhead settings L n a / (n : ℝ) + overhead settings L n a / (N : ℝ)) := by
  obtain ⟨D,e,hruntime,hcode⟩ := smoothed_coding U settings hreal L hPPT
  obtain ⟨c,N₁,hc,hN₁,hclock⟩ := codingClock_eventually_monomial D e n a
    hruntime.2.1
  obtain ⟨N₂,hN₂,hgood⟩ := hL
  refine ⟨c,max N₁ N₂,le_trans (by omega : 1 ≤ N₁) (le_max_left _ _),?_⟩
  intro N hN
  have h1 := le_trans (le_max_left N₁ N₂) hN
  have h2 := le_trans (le_max_right N₁ N₂) hN
  have hNpos : 0 < N := by omega
  obtain ⟨hr,_,hinterior,hpos,hquarter⟩ := predictor_kernel_bounds U L a ha
  have hdom := positive_kernel_support (X N) (smoothKernel L a) hinterior
  have hchain := crossEntropy_chain (X N) (smoothKernel L a) hdom
  have hav := (smoothed_avgKL_le U L (X N) hNpos a ha α hα (hgood N h2)).1
  obtain ⟨hcount,hgeom⟩ := block_geometry N n hn
  have hbudget := block_code_budget U (X N) L n a c hn ha hNpos
    (overhead settings L n a) (overhead_nonneg settings L n a hn) (smoothKernel L a) rfl
    hchain hcount hgeom rkBudget_iff_min_le (by
    intro z w hz hw
    obtain ⟨d,hlen,hd⟩ := hcode n a hn ha z w hw
    refine ⟨d,hlen,hd _ ?_⟩
    have hm := hclock N h1 z hz
    rw [standardClock_eq_monomial c N (by omega)]
    exact le_trans hm (Nat.pow_le_pow_right (by omega) (by omega)))
  apply HasRKBudget.mono U (X N) n c hbudget
  linarith

/-- For every `δ > 0` the coding overhead per bit is at most `δ / 4` once `n` exceeds the
threshold `overheadThreshold settings L a δ`. -/
theorem codingOverhead_perBit_le (U : MachineInterface)
    (settings : HNRejectionSettings)
    (L : Predictor U) (a : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    1 ≤ overheadThreshold settings L a δ ∧ ∀ n, overheadThreshold settings L a δ ≤ n →
      overhead settings L n a/(n:ℝ) ≤ δ/4 := by
  let K : ℝ := L.program.length + E L.program.length +
    settings.decoderHeader.length + 64 * a + 67
  have hthreshold : 1 ≤ overheadThreshold settings L a δ := by
    apply Nat.one_le_ceil_iff.mpr
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  refine ⟨hthreshold, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := hthreshold.trans hn
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1R
  have hspos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hs_sq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnpos.le
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  -- Apply the logarithm's tangent bound to sqrt(n + 2) / 2.
  have hlogsmall : log2 ((n : ℝ) + 2) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hpluspos : 0 < (n : ℝ) + 2 := by linarith
    have hspluspos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr hpluspos
    have hsplus : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt (n : ℝ) + 1 := by
      nlinarith [Real.sq_sqrt hpluspos.le]
    have htangent := Real.log_le_sub_one_of_pos
      (div_pos hspluspos (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div hspluspos.ne' (by norm_num), Real.log_sqrt hpluspos.le]
      at htangent
    unfold log2
    apply (div_le_iff₀ hlogpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hloghalf)]
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hpowpos : (0 : ℝ) < 2 ^ a := by positivity
  have hlogsplit : log2 ((n : ℝ) * 2 ^ a + 2) ≤
      (a : ℝ) + log2 ((n : ℝ) + 2) := by
    have hmono := Real.log_le_log (by positivity : 0 < (n : ℝ) * 2 ^ a + 2)
      (show (n : ℝ) * 2 ^ a + 2 ≤ ((n : ℝ) + 2) * 2 ^ a by nlinarith)
    rw [Real.log_mul (by positivity) hpowpos.ne', Real.log_pow] at hmono
    unfold log2
    apply (div_le_iff₀ hlogpos).mpr
    have hcancel : Real.log ((n : ℝ) + 2) / Real.log 2 * Real.log 2 =
        Real.log ((n : ℝ) + 2) := div_mul_cancel₀ _ hlogpos.ne'
    nlinarith
  have hover : overhead settings L n a ≤ K + 128 * Real.sqrt (n : ℝ) := by
    unfold overhead
    dsimp only [K]
    linarith
  have hceil : max 1 (max (8 * K / δ) ((1024 / δ) ^ 2)) ≤ (n : ℝ) := by
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hK : 8 * K / δ ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hceil)
  have hs : (1024 / δ) ^ 2 ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hceil)
  have hKmul : 8 * K ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hK
  have hslow : 1024 / δ ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hs
  have hsmul : 1024 ≤ Real.sqrt (n : ℝ) * δ := (div_le_iff₀ hδ).mp hslow
  have hlinear : K ≤ δ / 8 * (n : ℝ) := by nlinarith
  have hslinear : 128 * Real.sqrt (n : ℝ) ≤ δ / 8 * (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hsmul hspos.le]
  apply (div_le_iff₀ hnpos).mpr
  linarith

/-- A `q`-budget `a` is also a `q`-budget `b` for every `b ≥ a`. -/
theorem HasQBudget.mono {N : ℕ} (U : MachineInterface) (μ : FiniteLaw N) (n c : ℕ)
    {a b : ℝ} (h : HasQBudget U μ n c a) (hab : a ≤ b) :
    HasQBudget U μ n c b := by
  obtain ⟨cost,hcost,hbound⟩ := h
  refine ⟨cost,hcost,le_trans hbound ?_⟩
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg N))

/-- A predictable source is `rK`-compressible with large blocks. -/
theorem predictable_largeBlocks (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (h : Predictable U X) :
    RKCompressibleLargeBlocks U X := by
  intro δ hδ
  obtain ⟨a,L,ha,hα,hPPT,hL,hg⟩ := exists_fixed_smoothedPredictor U X h δ hδ
  obtain ⟨hthreshold,hover⟩ := codingOverhead_perBit_le U settings L a δ hδ
  refine ⟨overheadThreshold settings L a δ, hthreshold, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le hthreshold hn
  obtain ⟨c,N₁,hN₁,hcode⟩ := fixedPredictor_prequential_coding U settings hreal X L hPPT a ha
    (dyadic a) rfl hL n hnpos
  obtain ⟨N₂,hN₂,htail⟩ := eventually_div_le (overhead settings L n a) δ hδ
  refine ⟨c,max N₁ N₂,le_trans hN₁ (le_max_left _ _),?_⟩
  intro N hN
  apply HasRKBudget.mono U (X N) n c (hcode N (le_trans (le_max_left _ _) hN))
  have h1 := hover n hn
  have h2 := htail N (le_trans (le_max_right _ _) hN)
  linarith

/-- If a description `d` succeeds with probability at least `2/3` at time `t`, the output
mass at any time `T ≥ wrapperTime settings t d z` is at least `2/3` times
`2 ^ (-(header + E |d| + |d|))`. -/
theorem guessDecoder_success_cylinder (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (t T : ℕ) (d z w : Word) (hd : (2 / 3 : ℝ) ≤ programSuccess U t d z w)
    (hT : wrapperTime settings t d z ≤ T) :
    (2/3:ℝ)*(2:ℝ)^(-((settings.wrapperHeader.length+E d.length+d.length:ℕ):ℝ)) ≤ qMass U T w z := by
  classical
  let p : Word := settings.wrapperHeader ++ gamma d.length ++ d
  have hlen : p.length = settings.wrapperHeader.length + E d.length + d.length := by
    simp only [p, List.length_append, gamma_length]
  have hfit : p.length + t ≤ T := by
    rw [hlen]
    exact (le_max_right _ _).trans hT
  have hunique (r s : Bits t) (R : Bits T)
      (hr : HasWordPrefix (p ++ List.ofFn r) R)
      (hs : HasWordPrefix (p ++ List.ofFn s) R) : r = s := by
    apply List.ofFn_injective
    apply List.append_right_injective p
    have hr' : (List.ofFn R).take (p.length + t) = p ++ List.ofFn r := by
      simpa only [HasWordPrefix, List.length_append, List.length_ofFn] using hr
    have hs' : (List.ofFn R).take (p.length + t) = p ++ List.ofFn s := by
      simpa only [HasWordPrefix, List.length_append, List.length_ofFn] using hs
    exact hr'.symm.trans hs'
  have hpoint (R : Bits T) :
      (∑ r : Bits t, if U.rEval t d z r = some w ∧
        HasWordPrefix (p ++ List.ofFn r) R then (1 : ℝ) else 0) ≤
      (if U.qEval T z R = w then (1 : ℝ) else 0) := by
    by_cases hex : ∃ r : Bits t, U.rEval t d z r = some w ∧
        HasWordPrefix (p ++ List.ofFn r) R
    · obtain ⟨r, hs, hp⟩ := hex
      have hout : U.qEval T z R = w :=
        hreal.guessing t T d z w r R hT hp hs
      rw [hout, ite_eq_left rfl]
      have hsum : (∑ s : Bits t, if U.rEval t d z s = some w ∧
          HasWordPrefix (p ++ List.ofFn s) R then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp [hs, hp]
        · intro s hmem hne
          have hfalse : ¬ (U.rEval t d z s = some w ∧
              HasWordPrefix (p ++ List.ofFn s) R) := by
            intro h
            exact hne (hunique s r R h.2 hp)
          simp [hfalse]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ r))
      exact hsum.le
    · have hn := not_exists.mp hex
      simp only [hn, ite_false, Finset.sum_const_zero]
      split_ifs <;> norm_num
  have hbound : (∑ r : Bits t, coinProbability T (fun R =>
      U.rEval t d z r = some w ∧ HasWordPrefix (p ++ List.ofFn r) R)) ≤
      qMass U T w z := by
    unfold coinProbability qMass
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    apply Finset.sum_le_sum
    intro R hR
    convert hpoint R using 1 <;> congr
    funext r
    split_ifs <;> rfl
  have hmass (r : Bits t) : coinProbability T (fun R =>
      U.rEval t d z r = some w ∧ HasWordPrefix (p ++ List.ofFn r) R) =
      (if U.rEval t d z r = some w then (1 : ℝ) else 0) *
        (2 : ℝ) ^ (-((p.length + t : ℕ) : ℝ)) := by
    by_cases hs : U.rEval t d z r = some w
    · simp only [hs, true_and, ite_true, one_mul]
      convert cylinder_mass T (p ++ List.ofFn r) (by simpa using hfit) using 1
      simp only [List.length_append, List.length_ofFn]
    · simp [coinProbability, hs]
  have hscale : (2 : ℝ) ^ (-((p.length + t : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(p.length : ℝ)) / (Fintype.card (Bits t) : ℝ) := by
    simp only [Nat.cast_add, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  calc
    (2 / 3 : ℝ) * (2 : ℝ) ^ (-((settings.wrapperHeader.length +
        E d.length + d.length : ℕ) : ℝ)) ≤
        programSuccess U t d z w * (2 : ℝ) ^ (-(p.length : ℝ)) := by
      rw [hlen]
      exact mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg (by norm_num) _)
    _ = ∑ r : Bits t, coinProbability T (fun R =>
        U.rEval t d z r = some w ∧ HasWordPrefix (p ++ List.ofFn r) R) := by
      simp_rw [hmass]
      rw [← Finset.sum_mul, hscale]
      unfold programSuccess coinProbability
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      congr
      funext r
      split_ifs <;> rfl
    _ ≤ qMass U T w z := hbound

/-- Once the time bound reaches `settings.literalTime n`, every word of length at most `n`
has `rK`-budget `literalLength settings n`. -/
theorem literal_rkBudget (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n t : ℕ) (w z : Word) (ht : settings.literalTime n ≤ t) (hw : w.length ≤ n) :
    RKBudget U t w z (literalLength settings n) := by
  classical
  obtain ⟨p, d, hp, hd, hout⟩ := hreal.literals n w hw
  refine ⟨d, hd, ?_⟩
  have hsuccess : programSuccess U t d z w = 1 := by
    simp [programSuccess, coinProbability, (hout t ht z).2]
  rw [hsuccess]
  norm_num

/-- For descriptions of length at most `literalLength settings n`, the wrapper time is at most
the comparison time. -/
theorem wrapperTime_le_comparison (settings : HNRejectionSettings) (t n : ℕ) (d z : Word)
    (hd : d.length ≤ literalLength settings n) :
    wrapperTime settings t d z ≤ comparisonTime settings t n z := by
  have hlog : Nat.log2 (d.length + 1) ≤ Nat.log2 (literalLength settings n + 1) := by
    apply (Nat.le_log2 (Nat.succ_ne_zero _)).2
    exact le_trans (Nat.log2_self_le (Nat.succ_ne_zero _))
      (Nat.add_le_add_right hd 1)
  have hE : E d.length ≤ E (literalLength settings n) := by
    unfold E
    omega
  unfold wrapperTime comparisonTime
  apply max_le_max
  · exact Nat.mul_le_mul_left settings.wrapperCoefficient
      (Nat.pow_le_pow_left (by omega) settings.simulationDegree)
  · omega

/-- Output mass at least `2 / 3 * 2 ^ (-(header + E |d| + |d|))` for a description of
length at most `k` gives the `q`-budget `k + comparisonOverhead settings n`. -/
theorem guess_mass_budget (U : MachineInterface)
    (settings : HNRejectionSettings)
    (T n k : ℕ) (w z d : Word) (hd : d.length ≤ k) (hk : k ≤ literalLength settings n)
    (hmass : (2 / 3 : ℝ) * (2 : ℝ) ^
      (-((settings.wrapperHeader.length + E d.length + d.length : ℕ) : ℝ)) ≤ qMass U T w z) :
    QBudget U T w z ((k:ℝ)+comparisonOverhead settings n) := by
  have hlog : Nat.log2 (d.length+1) ≤ Nat.log2 (literalLength settings n+1) := by
    apply (Nat.le_log2 (Nat.succ_ne_zero _)).2
    exact le_trans (Nat.log2_self_le (Nat.succ_ne_zero _))
      (Nat.add_le_add_right (le_trans hd hk) 1)
  have hE : E d.length ≤ E (literalLength settings n) := by
    unfold E
    omega
  have hdReal : (d.length:ℝ) ≤ (k:ℝ) := by exact_mod_cast hd
  have hEReal : (E d.length:ℝ) ≤ (E (literalLength settings n):ℝ) := by
    exact_mod_cast hE
  unfold QBudget
  calc
    (2:ℝ)^(-((k:ℝ)+comparisonOverhead settings n)) ≤
        (2:ℝ)^(-((settings.wrapperHeader.length+E d.length+d.length:ℕ):ℝ)+(-1:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      unfold comparisonOverhead
      push_cast
      linarith
    _ = (1/2:ℝ)*(2:ℝ)^(-((settings.wrapperHeader.length+E d.length+d.length:ℕ):ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_neg_one]
      ring
    _ ≤ (2/3:ℝ)*(2:ℝ)^(-((settings.wrapperHeader.length+E d.length+d.length:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 2/3)
        (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)
    _ ≤ qMass U T w z := hmass

/-- An `rK`-cost at time `t` gives the `q`-budget `rkCost + comparisonOverhead settings n`
at every time `T ≥ comparisonTime settings t n z`. -/
theorem rk_to_q (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n t T : ℕ) (w z : Word) (hclock : settings.literalTime n ≤ t) (hw : w.length ≤ n)
    (hT : comparisonTime settings t n z ≤ T) :
    QBudget U T w z ((rkCost U t w z:ℝ)+comparisonOverhead settings n) := by
  have hlit := literal_rkBudget U settings hreal n t w z hclock hw
  have hne : ∃ b, RKBudget U t w z b := ⟨literalLength settings n,hlit⟩
  have hmin := (rkBudget_iff_min_le U t w z (literalLength settings n) hne).mp hlit
  have hbudget := (rkBudget_iff_min_le U t w z (rkCost U t w z) hne).mpr (le_refl _)
  obtain ⟨d,hd,hs⟩ := hbudget
  have hfit := wrapperTime_le_comparison settings t n d z (le_trans hd hmin)
  have hmass := guessDecoder_success_cylinder U settings hreal t T d z w hs (le_trans hfit hT)
  exact guess_mass_budget U settings T n (rkCost U t w z) w z d hd hmin hmass

/-- For every `δ > 0` the comparison overhead per bit is at most `δ / 4` once `n` exceeds
`comparisonThreshold settings δ`. -/
theorem comparisonOverhead_perBit_le
    (settings : HNRejectionSettings)
    (δ : ℝ) (hδ : 0 < δ) :
    1 ≤ comparisonThreshold settings δ ∧ ∀ n, comparisonThreshold settings δ ≤ n →
      comparisonOverhead settings n/(n:ℝ) ≤ δ/4 := by
  let K : ℝ := settings.wrapperHeader.length + 2 * log2 (settings.literalHeader + 5) + 2
  have hthreshold : 1 ≤ comparisonThreshold settings δ := by
    apply Nat.one_le_ceil_iff.mpr
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  refine ⟨hthreshold, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := hthreshold.trans hn
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1R
  have hspos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hs_sq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnpos.le
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogsmall : log2 (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have htangent := Real.log_le_sub_one_of_pos
      (div_pos hspos (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div hspos.ne' (by norm_num), Real.log_sqrt hnpos.le] at htangent
    unfold log2
    apply (div_le_iff₀ hlogpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hloghalf)]
  have hlit : literalLength settings n ≤ 3 * n + settings.literalHeader + 1 := by
    have hlog : Nat.log2 (n + 1) ≤ n := by
      have h := Nat.log_lt_self 2 (Nat.succ_ne_zero n)
      rw [← Nat.log2_eq_log_two] at h
      exact Nat.le_of_lt_succ h
    unfold literalLength E
    omega
  have hlitR : (literalLength settings n : ℝ) ≤ 3 * (n : ℝ) + settings.literalHeader + 1 := by
    exact_mod_cast hlit
  have hlitplus : (literalLength settings n : ℝ) + 1 ≤
      (settings.literalHeader + 5 : ℝ) * (n : ℝ) := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ settings.literalHeader + 2)
      (sub_nonneg.mpr hn1R)]
  have hpow : (2 : ℝ) ^ (Nat.log2 (literalLength settings n + 1)) ≤
      (literalLength settings n : ℝ) + 1 := by
    exact_mod_cast Nat.log2_self_le (Nat.succ_ne_zero (literalLength settings n))
  have hlog := Real.log_le_log
    (by positivity : 0 < (2 : ℝ) ^ (Nat.log2 (literalLength settings n + 1)))
    (hpow.trans hlitplus)
  rw [Real.log_pow, Real.log_mul (by positivity) hnpos.ne'] at hlog
  have hlogsplit : (Nat.log2 (literalLength settings n + 1) : ℝ) ≤
      log2 (settings.literalHeader + 5) + log2 (n : ℝ) := by
    calc
      (Nat.log2 (literalLength settings n + 1) : ℝ) ≤
          (Real.log (settings.literalHeader + 5) + Real.log (n : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlogpos).mpr hlog
      _ = log2 (settings.literalHeader + 5) + log2 (n : ℝ) := by
        rw [add_div]
        rfl
  have hover : comparisonOverhead settings n ≤ K + 4 * Real.sqrt (n : ℝ) := by
    simp only [comparisonOverhead, E, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    dsimp only [K]
    linarith
  have hceil : max 1 (max (8 * K / δ) ((32 / δ) ^ 2)) ≤ (n : ℝ) := by
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hK : 8 * K / δ ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hceil)
  have hs : (32 / δ) ^ 2 ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hceil)
  have hKmul : 8 * K ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hK
  have hslow : 32 / δ ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hs
  have hsmul : 32 ≤ Real.sqrt (n : ℝ) * δ := (div_le_iff₀ hδ).mp hslow
  have hlinear : K ≤ δ / 8 * (n : ℝ) := by nlinarith
  have hslinear : 4 * Real.sqrt (n : ℝ) ≤ δ / 8 * (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hsmul hspos.le]
  apply (div_le_iff₀ hnpos).mpr
  linarith

/-- For words `z` with `√N ≤ |z| ≤ N`, the comparison time at `N ^ d` is eventually below
the standard clock `standardClock e |z|`. -/
theorem lateClock_dominates (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (d n : ℕ) (hd : 1 ≤ d) :
    ∃ e N₀ : ℕ, 2*d*settings.simulationDegree+2 ≤ e+1 ∧
      settings.literalTime n ≤ 2^(e+1) ∧ 2 ≤ N₀ ∧ settings.literalTime n ≤ N₀ ∧
      ∀ N, N₀ ≤ N → ∀ z : Word, Real.sqrt (N:ℝ) ≤ z.length → z.length ≤ N →
        comparisonTime settings (N^d) n z ≤ standardClock e z.length := by
  let K := literalLength settings n
  let H := settings.wrapperHeader.length + E K + K
  let D := max (settings.wrapperCoefficient * 3^settings.simulationDegree) (H + 1)
  let e := 2*d*settings.simulationDegree + settings.literalTime n + 1
  let N₀ := max 2 (max (settings.literalTime n) (max (K + 1) D))
  have he : 2*d*settings.simulationDegree + 2 ≤ e + 1 := by
    dsimp only [e]
    omega
  have hlit : settings.literalTime n ≤ 2^(e + 1) := by
    calc
      settings.literalTime n ≤ 2^(settings.literalTime n) :=
        (settings.literalTime n).lt_two_pow_self.le
      _ ≤ 2^(e + 1) := Nat.pow_le_pow_right (by norm_num) (by dsimp [e]; omega)
  refine ⟨e, N₀, he, hlit, le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro N hN z hlarge hz
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hK : K + 1 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hD : D ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNd : N ≤ N^d := Nat.le_self_pow (by omega) N
  have ht1 : 1 ≤ N^d := by omega
  have hdu : d ≤ d * settings.simulationDegree := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hreal.degrees.1
  have hpow : N^d ≤ N^(d * settings.simulationDegree) :=
    Nat.pow_le_pow_right (by omega) hdu
  have hbase : N^d + K + z.length + 1 ≤ 3 * N^d := by omega
  have hcost : comparisonTime settings (N^d) n z ≤
      N^(d * settings.simulationDegree + 1) := by
    unfold comparisonTime
    apply max_le
    · calc
        settings.wrapperCoefficient *
            (N^d + literalLength settings n + z.length + 1)^settings.simulationDegree ≤
            settings.wrapperCoefficient * (3 * N^d)^settings.simulationDegree :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
        _ = (settings.wrapperCoefficient * 3^settings.simulationDegree) *
            N^(d * settings.simulationDegree) := by
          rw [mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ D * N^(d * settings.simulationDegree) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
        _ ≤ N * N^(d * settings.simulationDegree) := Nat.mul_le_mul_right _ hD
        _ = N^(d * settings.simulationDegree + 1) := by
          rw [pow_succ, Nat.mul_comm]
    · change H + N^d ≤ N^(d * settings.simulationDegree + 1)
      calc
        H + N^d ≤ H * N^d + N^d :=
          Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left H ht1) _
        _ = (H + 1) * N^d := by ring
        _ ≤ D * N^d := Nat.mul_le_mul_right _ (le_max_right _ _)
        _ ≤ D * N^(d * settings.simulationDegree) := Nat.mul_le_mul_left _ hpow
        _ ≤ N * N^(d * settings.simulationDegree) := Nat.mul_le_mul_right _ hD
        _ = N^(d * settings.simulationDegree + 1) := by
          rw [pow_succ, Nat.mul_comm]
  have hsquare : N ≤ z.length^2 := by
    exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg z.length)).mp hlarge
  have hz1 : 1 ≤ z.length := by
    by_contra h
    have hz0 : z.length = 0 := by omega
    simp only [hz0, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsquare
    omega
  have hexp : 2 * (d * settings.simulationDegree + 1) ≤ e + 1 := by
    simpa only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] using he
  calc
    comparisonTime settings (N^d) n z ≤ N^(d * settings.simulationDegree + 1) := hcost
    _ ≤ (z.length^2)^(d * settings.simulationDegree + 1) :=
      Nat.pow_le_pow_left hsquare _
    _ = z.length^(2 * (d * settings.simulationDegree + 1)) := by rw [pow_mul]
    _ ≤ z.length^(e + 1) := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ standardClock e z.length := le_max_right _ _

/-- The blocks that start before `√N` cost at most `literalLength * (√N / n + 2)` in total. -/
theorem earlyBlocks_cost_le
    (settings : HNRejectionSettings)
    (N n : ℕ) (hn : 0 < n) :
    (∑ j : Fin (blockCount N n), if (j.val*n:ℕ) < Real.sqrt (N:ℝ)
        then (literalLength settings n:ℝ) else 0) ≤
      literalLength settings n*(Real.sqrt (N:ℝ)/(n:ℝ)+2) := by
  classical
  let early := Finset.univ.filter (fun j : Fin (blockCount N n) =>
    (j.val * n : ℕ) < Real.sqrt (N : ℝ))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcount : early.card ≤ ⌊Real.sqrt (N : ℝ) / (n : ℝ)⌋₊ + 1 := by
    calc
      early.card ≤ (Finset.range (⌊Real.sqrt (N : ℝ) / (n : ℝ)⌋₊ + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun j => j.val)
        · intro j hj
          have hjlt := (Finset.mem_filter.mp hj).2
          apply Finset.mem_range.mpr
          apply Nat.lt_succ_of_le
          apply Nat.le_floor
          apply le_of_lt
          apply (lt_div_iff₀ hnR).mpr
          simpa only [Nat.cast_mul] using hjlt
        · intro i hi j hj hij
          exact Fin.ext hij
      _ = ⌊Real.sqrt (N : ℝ) / (n : ℝ)⌋₊ + 1 := Finset.card_range _
  have hcountR : (early.card : ℝ) ≤ Real.sqrt (N : ℝ) / (n : ℝ) + 2 := by
    have hcast : (early.card : ℝ) ≤ (⌊Real.sqrt (N : ℝ) / (n : ℝ)⌋₊ : ℝ) + 1 := by
      exact_mod_cast hcount
    have hfloor := Nat.floor_le (div_nonneg (Real.sqrt_nonneg (N : ℝ)) hnR.le)
    linarith
  calc
    _ = (early.card : ℝ) * (literalLength settings n : ℝ) := by
      rw [← Finset.sum_filter]
      simp only [early, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt (N : ℝ) / (n : ℝ) + 2) * literalLength settings n :=
      mul_le_mul_of_nonneg_right hcountR (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-- Converting an `rK`-budget `ε` into a `q`-budget block by block: early blocks are
paid literally, late blocks by the comparison overhead. -/
theorem block_comparison_budget (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    {N : ℕ} (μ : FiniteLaw N) (n c e : ℕ) (hn : 0 < n) (hN : 2 ≤ N)
    (hlit : settings.literalTime n ≤ N) (ε : ℝ) (hbudget : HasRKBudget U μ n c ε)
    (hcount : (blockCount N n : ℝ) ≤ (N : ℝ) / (n : ℝ) + 1)
    (hgeom : ∀ x : Bits N, ∀ j : Fin (blockCount N n), (blockWord x n j.val).length ≤ n ∧
      (blockHistory x n j.val).length = j.val * n ∧ j.val * n ≤ N)
    (hclock : ∀ z : Word, Real.sqrt (N : ℝ) ≤ z.length → z.length ≤ N →
      comparisonTime settings (N ^ (c + 1)) n z ≤ standardClock e z.length)
    (hearlyClock : settings.literalTime n ≤ 2 ^ (e + 1))
    (hearly : (∑ j : Fin (blockCount N n),
      if (j.val * n : ℕ) < Real.sqrt (N : ℝ) then (literalLength settings n : ℝ) else 0) ≤
        literalLength settings n * (Real.sqrt (N : ℝ) / (n : ℝ) + 2))
    (h_rk_to_q : ∀ (U : MachineInterface)
    (settings : HNRejectionSettings) (_hreal : HNMachineRealization U settings)
    (n t T : ℕ) (w z : Word) (_hclock : settings.literalTime n ≤ t) (_hw : w.length ≤ n)
    (_hT : comparisonTime settings t n z ≤ T),
    QBudget U T w z ((rkCost U t w z:ℝ)+comparisonOverhead settings n))
    (h_rkBudget_iff_min_le : ∀ (U : MachineInterface) (t : ℕ) (w z : Word) (k : ℕ)
      (_hne : ∃ b, RKBudget U t w z b),
    RKBudget U t w z k ↔ rkCost U t w z ≤ k)
    (h_literal_qMass_lower : ∀ (U : MachineInterface) (settings : HNRejectionSettings)
      (_hlit : literalExecutionGoal U settings)
      (_hb : ∀ n, literalLength settings n ≤ settings.literalSlope * n + settings.literalOffset ∧
        literalLength settings n ≤ settings.literalTime n)
      (n t : ℕ) (w z : Word) (_ht : settings.literalTime n ≤ t) (_hw : w.length ≤ n),
    (2 : ℝ) ^ (-(literalLength settings n : ℝ)) ≤ qMass U t w z ∧
      (2 : ℝ) ^ (-((settings.literalSlope * n + settings.literalOffset : ℕ) : ℝ)) ≤
        qMass U t w z) :
    HasQBudget U μ n e (ε + comparisonOverhead settings n / (n : ℝ) +
      comparisonOverhead settings n / (N : ℝ) +
        literalLength settings n * (Real.sqrt (N : ℝ) / (n : ℝ) + 2) / (N : ℝ)) := by
  classical
  obtain ⟨cost, hcost, hbound⟩ := hbudget
  let qcost : Fin (blockCount N n) → Bits N → ℝ := fun j x =>
    if (j.val * n : ℕ) < Real.sqrt (N : ℝ) then (literalLength settings n : ℝ)
    else (cost j x : ℝ) + comparisonOverhead settings n
  have hover : 0 ≤ comparisonOverhead settings n := by
    unfold comparisonOverhead
    positivity
  have hold : standardClock c N = N ^ (c + 1) :=
    standardClock_eq_monomial c N hN
  have ht : settings.literalTime n ≤ standardClock c N := by
    rw [hold]
    apply hlit.trans
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < N) (by omega : 1 ≤ c + 1))
  refine ⟨qcost, ?_, ?_⟩
  · intro j x hx
    obtain ⟨hw, hlen, hstart⟩ := hgeom x j
    by_cases hearly : (j.val * n : ℕ) < Real.sqrt (N : ℝ)
    · dsimp only [qcost]
      simp only [hearly, ite_true]
      exact (h_literal_qMass_lower U settings hreal.literals hreal.literal_bounds
        n (standardClock e (j.val * n)) (blockWord x n j.val)
        (blockHistory x n j.val)
        (hearlyClock.trans (le_max_left _ _)) hw).1
    · have hb := hcost j x hx
      have hmin := (h_rkBudget_iff_min_le U (standardClock c N)
        (blockWord x n j.val) (blockHistory x n j.val) (cost j x)
        ⟨cost j x, hb⟩).1 hb
      have hT : comparisonTime settings (standardClock c N) n
          (blockHistory x n j.val) ≤ standardClock e (j.val * n) := by
        rw [hold, ← hlen]
        apply hclock
        · rw [hlen]
          exact le_of_not_gt hearly
        · rw [hlen]
          exact hstart
      have hq := h_rk_to_q U settings hreal n (standardClock c N)
        (standardClock e (j.val * n)) (blockWord x n j.val)
        (blockHistory x n j.val) ht hw hT
      dsimp only [qcost]
      simp only [hearly, ite_false]
      unfold QBudget at hq ⊢
      apply le_trans _ hq
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      exact neg_le_neg (add_le_add (Nat.cast_le.mpr hmin) le_rfl)
  · have hpoint (x : Bits N) :
        (∑ j, qcost j x) ≤ (∑ j, (cost j x : ℝ)) +
          (blockCount N n : ℝ) * comparisonOverhead settings n +
          ∑ j : Fin (blockCount N n),
            if (j.val * n : ℕ) < Real.sqrt (N : ℝ)
            then (literalLength settings n : ℝ) else 0 := by
      calc
        (∑ j, qcost j x) ≤ ∑ j : Fin (blockCount N n),
            ((cost j x : ℝ) + comparisonOverhead settings n +
              if (j.val * n : ℕ) < Real.sqrt (N : ℝ)
              then (literalLength settings n : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          have hnonneg : 0 ≤ (cost j x : ℝ) := Nat.cast_nonneg _
          dsimp only [qcost]
          split_ifs <;> linarith
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp
    have hexpect : expectation μ (fun x => ∑ j, qcost j x) ≤
        expectation μ (fun x => ∑ j, (cost j x : ℝ)) +
          (blockCount N n : ℝ) * comparisonOverhead settings n +
          ∑ j : Fin (blockCount N n),
            if (j.val * n : ℕ) < Real.sqrt (N : ℝ)
            then (literalLength settings n : ℝ) else 0 := by
      unfold expectation
      calc
        _ ≤ ∑ x, μ.mass x * ((∑ j, (cost j x : ℝ)) +
            (blockCount N n : ℝ) * comparisonOverhead settings n +
            ∑ j : Fin (blockCount N n),
              if (j.val * n : ℕ) < Real.sqrt (N : ℝ)
              then (literalLength settings n : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x)
        _ = _ := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, μ.sum_mass, one_mul, one_mul]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc
      expectation μ (fun x => ∑ j, qcost j x) ≤
          entropyBits μ + ε * N +
            ((N : ℝ) / n + 1) * comparisonOverhead settings n +
            literalLength settings n * (Real.sqrt (N : ℝ) / n + 2) := by
        have hcomparison := mul_le_mul_of_nonneg_right hcount hover
        linarith
      _ = _ := by
        field_simp [hnR, hNR]
        ring

/-- For all large `N`, an `rK`-budget `ε` of any law on `N`-bit strings gives a `q`-budget
`ε` plus the comparison overhead per bit and the early-block cost. -/
theorem prequential_rk_to_q (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (n c : ℕ) (hn : 0 < n) (ε : ℝ) :
    ∃ e N₀ : ℕ, 2 ≤ N₀ ∧ settings.literalTime n ≤ N₀ ∧ ∀ N, N₀ ≤ N →
      ∀ μ : FiniteLaw N, HasRKBudget U μ n c ε →
        HasQBudget U μ n e (ε + comparisonOverhead settings n / (n : ℝ) +
          comparisonOverhead settings n / (N : ℝ) +
          literalLength settings n * (Real.sqrt (N : ℝ) / (n : ℝ) + 2) / (N : ℝ)) := by
  obtain ⟨e,N₀,he,hstartup,hN₀,hlit,hclock⟩ := lateClock_dominates U settings hreal (c+1) n
    (by omega)
  refine ⟨e,N₀,hN₀,hlit,?_⟩
  intro N hN μ hb
  obtain ⟨hcount,hgeom⟩ := block_geometry N n hn
  exact block_comparison_budget U settings hreal μ n c e hn (by omega) (by omega) ε hb hcount
    hgeom (hclock N hN) hstartup (earlyBlocks_cost_le settings N n hn)
    rk_to_q rkBudget_iff_min_le literal_qMass_lower

/-- For every `δ > 0` the comparison and early-block tail is at most `δ / 2` per bit for all
large `N`. -/
theorem eventually_comparisonTail_le
    (settings : HNRejectionSettings)
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N, N₀ ≤ N →
      comparisonOverhead settings n/(N:ℝ)+
      literalLength settings n*(Real.sqrt (N:ℝ)/(n:ℝ)+2)/(N:ℝ) ≤ δ/2 := by
  let L : ℝ := literalLength settings n
  let A : ℝ := comparisonOverhead settings n + 2 * L
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (max (4 * A / δ) ((4 * L / δ) ^ 2)))
  have hN₀pos : 1 ≤ N₀ := by
    exact_mod_cast (le_max_left 1 (max (4 * A / δ) ((4 * L / δ) ^ 2))).trans hN₀
  refine ⟨N₀, hN₀pos, ?_⟩
  intro N hN
  have hlarge : max 1 (max (4 * A / δ) ((4 * L / δ) ^ 2)) ≤ (N : ℝ) :=
    hN₀.trans (Nat.cast_le.mpr hN)
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) (hN₀pos.trans hN))
  have hconst : 4 * A / δ ≤ (N : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hsquare : (4 * L / δ) ^ 2 ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hroot : 4 * L / δ ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le hsquare
  have hconstmul : 4 * A ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp hconst
  have hrootmul : 4 * L ≤ Real.sqrt (N : ℝ) * δ := (div_le_iff₀ hδ).mp hroot
  have hlinear : 4 * L * Real.sqrt (N : ℝ) ≤ (N : ℝ) * δ := by
    calc
      _ ≤ (Real.sqrt (N : ℝ) * δ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hrootmul (Real.sqrt_nonneg _)
      _ = Real.sqrt (N : ℝ) ^ 2 * δ := by ring
      _ = (N : ℝ) * δ := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hdiv : Real.sqrt (N : ℝ) / (n : ℝ) ≤ Real.sqrt (N : ℝ) :=
    div_le_self (Real.sqrt_nonneg _) hn1
  have hlit : L * (Real.sqrt (N : ℝ) / (n : ℝ) + 2) ≤
      L * (Real.sqrt (N : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hdiv (le_refl 2)) (Nat.cast_nonneg _)
  rw [← add_div]
  apply (div_le_iff₀ hNpos).mpr
  change comparisonOverhead settings n + L * (Real.sqrt (N : ℝ) / (n : ℝ) + 2) ≤ _
  calc
    _ ≤ A + L * Real.sqrt (N : ℝ) := by dsimp only [A]; nlinarith [hlit]
    _ ≤ δ / 2 * (N : ℝ) := by nlinarith [hconstmul, hlinear]

/-- A source that is `rK`-compressible with large blocks is `q`-compressible. -/
theorem largeBlocks_qCompressible (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings)
    (X : SourceFamily) (h : RKCompressibleLargeBlocks U X) :
    QCompressible U X := by
  intro δ hδ
  have hquarter : 0 < δ/4 := by linarith
  obtain ⟨n₁,hn₁,hblocks⟩ := h (δ/4) hquarter
  obtain ⟨hthreshold,hover⟩ := comparisonOverhead_perBit_le settings δ hδ
  let n := max n₁ (comparisonThreshold settings δ)
  have hn : 0 < n := lt_of_lt_of_le hn₁ (le_max_left _ _)
  obtain ⟨c,N₁,hN₁,hrk⟩ := hblocks n (le_max_left _ _)
  obtain ⟨e,N₂,hN₂,hliteral,hconvert⟩ := prequential_rk_to_q U settings hreal n c hn (δ/4)
  obtain ⟨N₃,hN₃,htail⟩ := eventually_comparisonTail_le settings n hn δ hδ
  refine ⟨n,e,max N₁ (max N₂ N₃),hn,le_trans hN₁ (le_max_left _ _),?_⟩
  intro N hN
  have h1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have h2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  apply HasQBudget.mono U (X N) n e (hconvert N h2 (X N) (hrk N h1))
  have hhead := hover n (le_max_right _ _)
  have hlast := htail N h3
  linarith

/-- Every machine realization satisfies the Hirahara–Nanashima equivalence. -/
theorem hnEquivalence_of_realization (U : MachineInterface)
    (settings : HNRejectionSettings) (hreal : HNMachineRealization U settings) :
    HNEquivalenceTarget U settings := by
  intro X
  have hQP := qCompressible_predictable U settings hreal X
  have hQH := qCompressible_hnRejection U settings hreal X
  have hHP := hnRejection_predictable U settings hreal X
  have hPR := predictable_largeBlocks U settings hreal X
  have hRQ := largeBlocks_qCompressible U settings hreal X
  exact ⟨⟨hQP,fun h => hRQ (hPR h)⟩,
    ⟨fun h => hQP (hRQ h),hPR⟩,
    ⟨hHP,fun h => hQH (hRQ (hPR h))⟩⟩

/-- There is a machine realization that satisfies the Hirahara–Nanashima equivalence
`HNEquivalenceTarget` (Theorem 6.1 of Hirahara and Nanashima in the form stated there). -/
theorem hnEquivalence :
    ∃ U settings, HNMachineRealization U settings ∧ HNEquivalenceTarget U settings := by
  obtain ⟨U,settings,hreal⟩ := exists_realization
  exact ⟨U,settings,hreal,hnEquivalence_of_realization U settings hreal⟩

end
end HiraharaNanashima
