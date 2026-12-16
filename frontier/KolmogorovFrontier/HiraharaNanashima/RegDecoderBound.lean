/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderMain

/-!
# Size facts and the polynomial bound of the decoder

All sizes of the decoder are bounded by `T`, the length of the padded input plus one;
the total running time of the register machine is a polynomial in `T`.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Sizes from the padded input -/

/-- Each component of the decoder input (program with its length prefix, code, `z`, `n`, `2 ^ a`,
`b` and the number of padding bits) is at most the length of the padded input plus one. -/
theorem padded_facts (program code z : Word) (n a b S : ℕ) :
    (gamma program.length ++ program ++ code).length ≤
      (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n (2 ^ a)
        b).length + 1 ∧
    z.length ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n (2 ^ a)
        b).length + 1 ∧
    code.length ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n
        (2 ^ a) b).length + 1 ∧
    program.length ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n
        (2 ^ a) b).length + 1 ∧
    n ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n (2 ^ a)
        b).length + 1 ∧
    2 ^ a ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n (2 ^ a)
        b).length + 1 ∧
    b ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n (2 ^ a)
        b).length + 1 ∧
    n * S * (a + b) ≤ (decoderPaddedInput program code z (List.replicate (n * S * (a + b)) false) n
        (2 ^ a) b).length + 1 := by
  simp only [decoderPaddedInput, encodeWord, List.length_append, List.length_replicate]
  generalize 2 ^ a = A
  generalize n * S * (a + b) = B
  omega

/-! ## Coding parameters -/

/-- `nextPower x` is at least `1`. -/
theorem nextPower_pos (x : ℕ) : 1 ≤ nextPower x := by
  unfold nextPower
  split
  · exact le_rfl
  · exact Nat.one_le_two_pow

/-- The coding parameters satisfy `4 ≤ G`, `G ≤ S` and `M ≤ S`. -/
theorem codingParams_facts (n a : ℕ) :
    4 ≤ (codingParams n a).G ∧ (codingParams n a).G ≤ (codingParams n a).S ∧
      (codingParams n a).M ≤ (codingParams n a).S := by
  have hl := nextPower_pos n
  have hr := nextPower_pos (max 16 (max (4 * n) (4 * 2 ^ a)))
  simp only [codingParams]
  generalize nextPower n = l at hl
  generalize nextPower (max 16 (max (4 * n) (4 * 2 ^ a))) = r at hr
  have hK : 1 ≤ 32 * l * r ^ 3 := by
    have : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
    nlinarith
  have hcube : 32 * l * r ^ 3 ≤ (32 * l * r ^ 3) ^ 3 := by
    calc 32 * l * r ^ 3 = (32 * l * r ^ 3) ^ 1 := (pow_one _).symm
      _ ≤ (32 * l * r ^ 3) ^ 3 := Nat.pow_le_pow_right hK (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
    omega
  · have h1 : 4 * r ^ 2 ≤ 32 * l * r ^ 3 := by
      have : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right hr (by omega)
      nlinarith
    omega
  · have h1 : 2 * l * r ≤ 32 * l * r ^ 3 := by
      have : r ≤ r ^ 3 := by
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ 3 := Nat.pow_le_pow_right hr (by omega)
      nlinarith
    omega

/-- The binary length of `x ^ k` is at most `k` times the binary length of `x`, for `k ≥ 1`. -/
theorem bits_length_pow (x k : ℕ) (hk : 1 ≤ k) : (x ^ k).bits.length ≤ k * x.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  calc x ^ k < (2 ^ x.size) ^ k := Nat.pow_lt_pow_left (Nat.lt_size_self x) (by omega)
    _ = 2 ^ (k * x.size) := by rw [← pow_mul, Nat.mul_comm]

/-! ## The pad exponent -/

/-- For all `n` and `a` there is an exponent `j` with `n ≤ 2 ^ j` and `a ≤ j`. -/
theorem exists_pad (n a : ℕ) : ∃ j, n ≤ 2 ^ j ∧ a ≤ j :=
  ⟨n + a, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by omega) (by omega)), by omega⟩

/-- The least pad exponent `j` with `n ≤ 2 ^ j` and `a ≤ j` satisfies `2 ^ j ≤ 2 * n + 2 ^ a`
for `n > 0`. -/
theorem pad_le (n a : ℕ) (hn : 0 < n) :
    2 ^ (Nat.find (exists_pad n a)) ≤ 2 * n + 2 ^ a := by
  classical
  rcases h : Nat.find (exists_pad n a) with _ | j
  · rw [pow_zero]
    generalize 2 ^ a = A
    omega
  · have hmin := Nat.find_min (exists_pad n a) (show j < Nat.find (exists_pad n a) by omega)
    rw [not_and_or] at hmin
    rcases hmin with h1 | h1
    · rw [pow_succ]
      generalize 2 ^ a = A
      generalize 2 ^ j = B at h1 ⊢
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      generalize 2 ^ a = A at this ⊢
      generalize 2 ^ (j + 1) = B at this ⊢
      omega

/-! ## Polynomial bounds -/

/-- The prefix bound with the loop count and the pad length as separate parameters. -/
def prefixBoundG {fb K : ℕ} (SC : SetupCalls fb K) (Wl zl cl J P : ℕ) : ℕ :=
  (4 * Wl + 4 * zl + 4) + (SC.cL.A * (Wl + 1) ^ SC.cL.e + (SC.cC.A * (Wl + 1) ^ SC.cC.e + (1 +
    J * (2 * (SC.cT.A * (cl + 2 * P + 1) ^ SC.cT.e + SC.cD.A * (2 * P + 1) ^ SC.cD.e) + 3))))

/-- `prefixBound` is `prefixBoundG` with loop count `j₀ + 1` and pad length `2 ^ j₀`. -/
theorem prefixBound_eq {fb K : ℕ} (SC : SetupCalls fb K) (Wl zl cl j₀ : ℕ) :
    prefixBound SC Wl zl cl j₀ = prefixBoundG SC Wl zl cl (j₀ + 1) (2 ^ j₀) := rfl

/-- The total bound in terms of `T`. -/
def totalB {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K) (W T : ℕ) : ℕ :=
  prefixBoundG SC T T T (3 * T) (3 * T) + (2 + (setupBound SC (512 * T) T T T (3 * T) +
    ((T * (roundBound RC W (16 * T) + 2) + 1) + (3 * T + 1))))

/-- Every affine function `k * S M + j` of a positive size function `S` is `PolyB` in `S`. -/
theorem PolyB.lin {S : ℕ → ℕ} (hS : ∀ M, 1 ≤ S M) (k j : ℕ) : PolyB S (fun M => k * S M + j) :=
  ((PolyB.const k).mul PolyB.self).add hS (PolyB.const j)

/-- A function `A * (k * S M + j) ^ e` is `PolyB` in a positive size function `S`. -/
theorem PolyB.cpowlin {S : ℕ → ℕ} (hS : ∀ M, 1 ≤ S M) (A e k j : ℕ) :
    PolyB S (fun M => A * (k * S M + j) ^ e) := (PolyB.lin hS k j).cmulpow A e

/-- The total bound `totalB` is a polynomial in `M + 1`, where `T = M + 1`. -/
theorem totalB_poly {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K) (W : ℕ) :
    PolyB (fun M => M + 1) (fun M => totalB SC RC W (M + 1)) := by
  have hS : ∀ M : ℕ, 1 ≤ M + 1 := fun M => by omega
  -- the prefix
  have p1 : PolyB (fun M => M + 1) (fun M => prefixBoundG SC (M + 1) (M + 1) (M + 1) (3 * (M + 1))
      (3 * (M + 1))) := by
    unfold prefixBoundG
    refine ((PolyB.lin hS 8 4).add hS ((PolyB.cpowlin hS SC.cL.A SC.cL.e 1 1).add hS
      ((PolyB.cpowlin hS SC.cC.A SC.cC.e 1 1).add hS ((PolyB.const 1).add hS
      ((PolyB.lin hS 3 0).mul (((PolyB.const 2).mul ((PolyB.cpowlin hS SC.cT.A SC.cT.e 7 1).add hS
      (PolyB.cpowlin hS SC.cD.A SC.cD.e 6 1))).add hS (PolyB.const 3))))))).mono (fun M => ?_)
    apply le_of_eq
    ring_nf
  -- the setup
  have p2 : PolyB (fun M => M + 1) (fun M => setupBound SC (512 * (M + 1)) (M + 1) (M + 1) (M + 1)
      (3 * (M + 1))) := by
    unfold setupBound
    refine ((((((((((PolyB.cpowlin hS SC.cM.A SC.cM.e 512 1).add hS
      (PolyB.cpowlin hS SC.cN.A SC.cN.e 512 1)).add hS
      (PolyB.cpowlin hS SC.cA.A SC.cA.e 512 1)).add hS
      (PolyB.cpowlin hS SC.cS.A SC.cS.e 512 1)).add hS
      (PolyB.cpowlin hS SC.cP.A SC.cP.e 512 1)).add hS
      (PolyB.cpowlin hS SC.cG.A SC.cG.e 6 1)).add hS
      (PolyB.cpowlin hS SC.cU.A SC.cU.e 5 1)).add hS
      (PolyB.cpowlin hS SC.cA1.A SC.cA1.e 1 1)).add hS (PolyB.const 2)).add hS
      (PolyB.lin hS 5 2)).mono (fun M => ?_)
    apply le_of_eq
    ring_nf
  -- one round
  have psamp : PolyB (fun M => M + 1) (fun M => sampleBound W (16 * (M + 1)) (16 * (M + 1))
      (16 * (M + 1)) + 2) := by
    unfold sampleBound
    refine ((((PolyB.lin hS 176 0).add hS (PolyB.lin hS 96 0)).add hS
      ((PolyB.const (7 + 2 * W)).mul (PolyB.lin hS 16 1))).add hS (PolyB.const 22)).mono
      (fun M => ?_)
    apply le_of_eq
    ring_nf
  have ploop : PolyB (fun M => M + 1) (fun M => 16 * (M + 1) * (sampleBound W (16 * (M + 1))
      (16 * (M + 1)) (16 * (M + 1)) + 2) + 1) :=
    ((PolyB.lin hS 16 0).mul psamp).add hS (PolyB.const 1)
  have pcalls : PolyB (fun M => M + 1) (fun M => RC.cJ.A * (6 * (16 * (M + 1))) ^ RC.cJ.e +
      RC.cST.A * (8 * (16 * (M + 1))) ^ RC.cST.e + RC.cVD.A * (9 * (16 * (M + 1))) ^ RC.cVD.e +
      RC.cLO.A * (9 * (16 * (M + 1))) ^ RC.cLO.e + RC.cWD.A * (9 * (16 * (M + 1))) ^ RC.cWD.e +
      RC.cSC.A * (9 * (16 * (M + 1))) ^ RC.cSC.e) := by
    refine (((((PolyB.cpowlin hS RC.cJ.A RC.cJ.e 96 0).add hS
      (PolyB.cpowlin hS RC.cST.A RC.cST.e 128 0)).add hS
      (PolyB.cpowlin hS RC.cVD.A RC.cVD.e 144 0)).add hS
      (PolyB.cpowlin hS RC.cLO.A RC.cLO.e 144 0)).add hS
      (PolyB.cpowlin hS RC.cWD.A RC.cWD.e 144 0)).add hS
      (PolyB.cpowlin hS RC.cSC.A RC.cSC.e 144 0) |>.mono (fun M => ?_)
    apply le_of_eq
    ring_nf
  have p3 : PolyB (fun M => M + 1) (fun M => roundBound RC W (16 * (M + 1))) := by
    unfold roundBound
    refine ((((PolyB.lin hS 80 2).add hS ploop).add hS pcalls).add hS
      (PolyB.lin hS 160 9)).mono (fun M => ?_)
    apply le_of_eq
    ring_nf
  unfold totalB
  refine (p1.add hS ((PolyB.const 2).add hS (p2.add hS ((((PolyB.self.mul (p3.add hS
    (PolyB.const 2))).add hS (PolyB.const 1))).add hS (PolyB.lin hS 3 1))))).mono (fun M => ?_)
  apply le_of_eq
  ring_nf


/-! ## Comparison with the total bound -/

/-- `prefixBoundG` is monotone in all of its numeric parameters. -/
theorem prefixBoundG_mono {fb K : ℕ} (SC : SetupCalls fb K) {Wl zl cl J P Wl' zl' cl' J' P' : ℕ}
    (h1 : Wl ≤ Wl') (h2 : zl ≤ zl') (h3 : cl ≤ cl') (h4 : J ≤ J') (h5 : P ≤ P') :
    prefixBoundG SC Wl zl cl J P ≤ prefixBoundG SC Wl' zl' cl' J' P' := by
  unfold prefixBoundG
  gcongr

/-- `setupBound` is monotone in all of its numeric parameters. -/
theorem setupBound_mono {fb K : ℕ} (SC : SetupCalls fb K) {F m n a P F' m' n' a' P' : ℕ}
    (h1 : F ≤ F') (h2 : m ≤ m') (h3 : n ≤ n') (h4 : a ≤ a') (h5 : P ≤ P') :
    setupBound SC F m n a P ≤ setupBound SC F' m' n' a' P' := by
  unfold setupBound
  gcongr

/-- The running time of the literal-writing part (prefix bound plus the final copy) is at most
`totalB` when all sizes are at most `T`. -/
theorem lit_bound_le {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K) (W T Wl zl cl wl : ℕ)
    (h1 : Wl ≤ T) (h2 : zl ≤ T) (h3 : cl ≤ T) (h4 : wl ≤ T) (hT : 1 ≤ T) :
    prefixBound SC Wl zl cl 0 + (2 + (3 * wl + 1)) ≤ totalB SC RC W T := by
  rw [prefixBound_eq]
  have := prefixBoundG_mono SC (J := 0 + 1) (P := 2 ^ 0) (Wl' := T) (zl' := T) (cl' := T)
    (J' := 3 * T) (P' := 3 * T) h1 h2 h3 (by omega) (by simp; omega)
  unfold totalB
  omega

/-- The running time of the prefix, the setup and the rounds up to a tag is at most `totalB`
when all sizes are bounded in terms of `T`. -/
theorem tag_bound_le {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K)
    (W T Wl zl cl j₀ F m n a P : ℕ) (h1 : Wl ≤ T) (h2 : zl ≤ T) (h3 : cl ≤ T) (h4 : j₀ + 1 ≤ 3 * T)
    (h5 : 2 ^ j₀ ≤ 3 * T) (h6 : F ≤ 512 * T) (h7 : m ≤ T) (h8 : n ≤ T) (h9 : a ≤ T)
    (h10 : P ≤ 3 * T) :
    prefixBound SC Wl zl cl j₀ + (2 + (setupBound SC F m n a P +
      ((m * (roundBound RC W (16 * T) + 2) + 1) + (3 * m + 1)))) ≤ totalB SC RC W T := by
  rw [prefixBound_eq]
  have e1 := prefixBoundG_mono SC (Wl' := T) (zl' := T) (cl' := T) (J' := 3 * T) (P' := 3 * T)
    h1 h2 h3 h4 h5
  have e2 := setupBound_mono SC (F' := 512 * T) (m' := T) (n' := T) (a' := T) (P' := 3 * T)
    h6 h7 h8 h9 h10
  have e3 : m * (roundBound RC W (16 * T) + 2) ≤ T * (roundBound RC W (16 * T) + 2) :=
    Nat.mul_le_mul_right _ h7
  unfold totalB
  omega

/-- The encoding of a vector of four unary blocks of lengths `m`, `n`, `a`, `s` and a payload,
all of size at most `T`, has length at most `512 * T`. -/
theorem encodeVec_five_length_le (m n a s : ℕ) (payload : Word) (T : ℕ) (hm : m ≤ T) (hn : n ≤ T)
    (ha : a ≤ T) (hs : s ≤ T) (hp : payload.length ≤ T) (hT : 1 ≤ T) :
    (Complexity.Cobham.encodeVec ![List.replicate m false, List.replicate n false,
      List.replicate a false, List.replicate s false, payload]).length ≤ 512 * T := by
  simp [Complexity.Cobham.encodeVec]
  omega

end RM
end HiraharaNanashima
