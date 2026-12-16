/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderRound

/-!
# The decoder program: loading, parsing, pads, setup, rounds

The phases of the decoder register machine as point specifications.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Emitting a register -/

/-- Emit the contents of register `r` (consuming it). -/
def Frag.emitReg (r : ℕ) : Frag := Frag.forPop r (Frag.emit false) (Frag.emit true)

/-- Popping the word `w` from register `r` and appending each bit to the output yields the data
with register `r` emptied and `w` appended to the output. -/
theorem emitReg_post (r : ℕ) (s : StreamInputs) :
    ∀ (w : Word) (d : Data), r < d.regs.length → d.regs.getD r [] = w →
      forPopPost r (fun _ d => { d with output := d.output ++ [false] })
        (fun _ d => { d with output := d.output ++ [true] }) s w d =
      { d with regs := d.regs.set r [], output := d.output ++ w } := by
  intro w
  induction w with
  | nil =>
    intro d _ hw
    simp only [forPopPost, List.append_nil]
    rw [set_eq_self_of_getD _ _ _ hw]
  | cons b w ih =>
    intro d hlen hw
    simp only [forPopPost]
    rw [ih _ (by cases b <;> simpa using hlen) (by cases b <;> exact getD_set_same _ _ _ hlen)]
    cases b <;> simp [List.set_set]

/-- `Frag.emitReg r` moves the contents of register `r` to the output in `3 * |w| + 1` steps. -/
theorem emitReg_fr (r : ℕ) (s : StreamInputs) (d : Data) (hr : r < d.regs.length) :
    FR (Frag.emitReg r) s d
      { d with regs := d.regs.set r [], output := d.output ++ d.regs.getD r [] }
      (3 * (d.regs.getD r []).length + 1) := by
  have S := Spec.forPop (r := r) (pre := fun _ d => r < d.regs.length)
    ((Spec.emit false).mono (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
    ((Spec.emit true).mono (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (fun _ _ h => h)
    (fun _ d w h => by simpa using h) (fun _ _ h => ⟨h, h⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
  refine (S.fr (s := s) (d := d) hr (emitReg_post r s _ d hr rfl)).mono ?_
  have := forPopBound_le (r := r) (s := s) (pre := fun _ d => r < d.regs.length)
    (G₀ := fun _ d => { d with output := d.output ++ [false] })
    (G₁ := fun _ d => { d with output := d.output ++ [true] })
    (B₀ := fun _ _ => 1) (B₁ := fun _ _ => 1) 1
    (fun d w h => by simpa using h) (fun d h => ⟨h, h⟩) (fun d h => ⟨le_rfl, le_rfl⟩)
    (d.regs.getD r []) d hr
  omega

/-! ## Loading the program stream and the advice -/

/-- Load the program stream into register `0` and the advice word into register `1`, each read
through the scratch register `28` and reversed back. -/
def Frag.load : Frag :=
  Frag.readProgramRev 28 ;; Frag.moveRev 28 0 ;; Frag.readAdviceRev 28 ;; Frag.moveRev 28 1

/-- `Frag.load` puts the program word `Win` and the advice `z` into the registers `inp` and `adv`
within `4 |Win| + 4 |z| + 4` steps. -/
theorem load_fr (Win z : Word) (coins : ℕ → Bool) (E : ℕ) :
    FR Frag.load ⟨fun i => Win[i]?, z, coins⟩ ⟨DR.empty.regs E, 0, 0, 0, []⟩
      ⟨{ DR.empty with inp := Win, adv := z }.regs E, Win.length + 1, z.length + 1, 0, []⟩
      (4 * Win.length + 4 * z.length + 4) := by
  have h1 := (Spec.readProgramRev 28 Win).fr (s := ⟨fun i => Win[i]?, z, coins⟩)
    (d := ⟨DR.empty.regs E, 0, 0, 0, []⟩)
    (d' := ⟨{ DR.empty with tmp := Win.reverse }.regs E, Win.length + 1, 0, 0, []⟩)
    ⟨by simp, fun i _ => rfl⟩ (by simp [DR.empty])
  have h2 := FR.moveRev (s := ⟨fun i => Win[i]?, z, coins⟩)
    (d := ⟨{ DR.empty with tmp := Win.reverse }.regs E, Win.length + 1, 0, 0, []⟩)
    (d' := ⟨{ DR.empty with inp := Win }.regs E, Win.length + 1, 0, 0, []⟩) (src := 28) (dst := 0)
    (by decide) (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide)) (by simp [DR.empty])
  have h3 := (Spec.readAdviceRev 28).fr (s := ⟨fun i => Win[i]?, z, coins⟩)
    (d := ⟨{ DR.empty with inp := Win }.regs E, Win.length + 1, 0, 0, []⟩)
    (d' := ⟨{ DR.empty with inp := Win, tmp := z.reverse }.regs E, Win.length + 1, z.length + 1, 0,
      []⟩) (by simp) (by simp [DR.empty])
  have h4 := FR.moveRev (s := ⟨fun i => Win[i]?, z, coins⟩)
    (d := ⟨{ DR.empty with inp := Win, tmp := z.reverse }.regs E, Win.length + 1, z.length + 1, 0,
      []⟩)
    (d' := ⟨{ DR.empty with inp := Win, adv := z }.regs E, Win.length + 1, z.length + 1, 0, []⟩)
    (src := 28) (dst := 1) (by decide) (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide))
    (by simp [DR.empty])
  refine (h1.seq (h2.seq (h3.seq h4))).mono ?_
  simp [DR.empty]
  omega

/-! ## The front test -/

/-- `fTest v` is `[false]` if `decFrontFn v` is empty, and `true :: decFrontFn v` otherwise. -/
theorem fTest_eq (v : Fin 3 → Word) :
    fTest v = if decFrontFn v = [] then [false] else true :: decFrontFn v := by
  unfold fTest
  cases h : decFrontFn v with
  | nil => simp [Complexity.caseBit₀]
  | cons b w => simp [Complexity.caseBit₀]

/-- On a literal code `[false] ++ gamma m ++ w` with `|w| = m`, the front function returns
`false :: w`, whatever the pad length. -/
theorem front_lit (P m : ℕ) (w : Word) (hw : w.length = m) :
    decFrontFn ![[false] ++ gamma m ++ w, List.replicate P false, List.replicate P false] =
      false :: w := by
  unfold decFrontFn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  rw [parseCodeWithPads_lit _ _ m w hw]
  rfl

/-- On a tagged code with pad length `2 ^ i`, the front function returns the encoded parameter
vector (prefixed by `true`) when `n ≤ 2 ^ i` and `a ≤ i`, and is empty otherwise. -/
theorem front_tag (i m n a s k : ℕ) (payload : Word) (h1 : m ≤ n)
    (h3 : s < (codingParams n a).M) (h4 : k ≤ m) (h5 : payload.length = k) (hn : 0 < n)
    (ha : 2 ≤ a) :
    decFrontFn ![[true] ++ gamma m ++ gamma n ++ gamma a ++ gamma s ++ gamma k ++ payload,
      List.replicate (2 ^ i) false, List.replicate (2 ^ i) false] =
      if n ≤ 2 ^ i ∧ a ≤ i then
        true :: Complexity.Cobham.encodeVec ![List.replicate m false, List.replicate n false,
          List.replicate a false, List.replicate s false, payload]
      else [] := by
  unfold decFrontFn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, List.length_replicate]
  rw [parseCodeWithPads_tag _ _ m n a s k payload h1 h3 h4 h5, Nat.log2_two_pow]
  by_cases h : n ≤ 2 ^ i ∧ a ≤ i
  · have h' : 0 < n ∧ n ≤ 2 ^ i ∧ 2 ≤ a ∧ a ≤ i := ⟨hn, h.1, ha, h.2⟩
    have hpow : 2 ^ a ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h.2
    rw [ite_eq_left h', ite_eq_left h]
    have e1 : (n > 2 ^ i) = False := by simp; omega
    have e2 : (2 ^ a > 2 ^ i) = False := by simp; omega
    simp only [e1, e2, decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
  · have h' : ¬ (0 < n ∧ n ≤ 2 ^ i ∧ 2 ≤ a ∧ a ≤ i) := fun h'' => h ⟨h''.2.1, h''.2.2.2⟩
    rw [ite_eq_right h', ite_eq_right h]

/-! ## The pads loop -/

/-- The pads loop doubles the pad register until the front test first succeeds, at pad length
`2 ^ j₀`, and leaves the front in register `fl`; the cost is `(j₀ + 1) * (2 * Cb + 3)`. -/
theorem pads_fr {fb K : ℕ} (cT : CallFrag fTest ![3, 4, 4] 5 fb K)
    (cD : CallFrag fDbl ![4] 4 fb K) (s : StreamInputs) (E : ℕ) (hfb : 29 ≤ fb)
    (hK : fb + K ≤ 29 + E) (R : DR) (pc ac cc : ℕ) (o : Word)
    (hpad : R.pad = [false]) (hfl : R.fl = []) (j₀ : ℕ) (FRv : Word)
    (hbefore : ∀ i < j₀, decFrontFn ![R.code, List.replicate (2 ^ i) false,
      List.replicate (2 ^ i) false] = [])
    (hstop : decFrontFn
      ![R.code, List.replicate (2 ^ j₀) false, List.replicate (2 ^ j₀) false] = FRv)
    (hne : FRv ≠ []) (Cb : ℕ) (hCT : cT.A * (R.code.length + 2 * 2 ^ j₀ + 1) ^ cT.e ≤ Cb)
    (hCD : cD.A * (2 * 2 ^ j₀ + 1) ^ cD.e ≤ Cb) :
    FR (Frag.whileFlag cT.F 5 cD.F) s ⟨R.regs E, pc, ac, cc, o⟩
      ⟨{ R with pad := List.replicate (2 ^ j₀) false, fl := FRv }.regs E, pc, ac, cc, o⟩
      ((j₀ + 1) * (2 * Cb + 3)) := by
  intro P base hP
  have hframe : ∀ R' : DR, fb + K ≤ (R'.regs E).length ∧
      ∀ i, fb ≤ i → i < fb + K → (R'.regs E).getD i [] = [] := fun R' =>
    ⟨by simp only [DR.regs_length]; omega, fun i h1 _ => DR.getD_high R' E i (by omega)⟩
  have hargs : ∀ i, (fun x => ({ R with pad := List.replicate (2 ^ i) false }.regs E).getD
      (![3, 4, 4] x) []) =
      ![R.code, List.replicate (2 ^ i) false, List.replicate (2 ^ i) false] := by
    intro i; funext x; fin_cases x <;> simp
  have hpow : ∀ i ≤ j₀, 2 ^ i ≤ 2 ^ j₀ := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have hBT : ∀ i ≤ j₀, cT.A * (∑ x : Fin 3, (({ R with pad := List.replicate (2 ^ i) false }.regs
      E).getD (![3, 4, 4] x) []).length + (({ R with pad := List.replicate (2 ^ i) false }.regs
      E).getD 5 []).length + 1) ^ cT.e ≤ Cb := by
    intro i hi
    refine le_trans (callCost_le _ _ _ _ ?_) hCT
    have := hpow i hi
    simp [Fin.sum_univ_three, hfl]
    omega
  have h := reach_whileFlag (flag := 5) cT.spec cD.spec hP s Cb j₀
    (seq := fun i => ⟨{ R with pad := List.replicate (2 ^ i) false }.regs E, pc, ac, cc, o⟩)
    (E := ⟨{ R with pad := List.replicate (2 ^ j₀) false, fl := FRv }.regs E, pc, ac, cc, o⟩)
    (fun i hi => by
      dsimp only
      rw [hargs i, fTest_eq, hbefore i hi]
      simp only [↓reduceIte, DR.set_fl]
      refine ⟨hframe _, hBT i hi.le, [], ?_, hframe _, ?_, ?_⟩
      · simp
      · refine le_trans (callCost_le _ _ _ _ ?_) hCD
        have := hpow i hi.le
        simp
        omega
      · apply data_eq _ rfl
        have e : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
        simp [fDbl, hfl, List.replicate_append_replicate, e])
    (by
      dsimp only
      rw [hargs j₀, fTest_eq, hstop]
      simp only [hne, ↓reduceIte, DR.set_fl]
      exact ⟨hframe _, hBT j₀ le_rfl, FRv, by simp, rfl⟩)
  have h0 : (⟨{ R with pad := List.replicate (2 ^ 0) false }.regs E, pc, ac, cc, o⟩ : Data) =
      ⟨R.regs E, pc, ac, cc, o⟩ := by
    apply data_eq _ rfl
    congr 1
    ext <;> simp [hpad]
  beta_reduce at h
  rw [h0] at h
  exact h


/-! ## The setup of the arithmetic decoder -/

/-- The Cobham calls outside the rounds. -/
structure SetupCalls (fb K : ℕ) where
  /-- parses the program `L` out of the input stream (register 0) into register 2 -/
  cL : CallFrag fParseL ![0] 2 fb K
  /-- parses the code out of the input stream (register 0) into register 3 -/
  cC : CallFrag fParseC ![0] 3 fb K
  /-- tests the code against the pad bounds, writing the flag-prefixed parsed front to
  register 5 -/
  cT : CallFrag fTest ![3, 4, 4] 5 fb K
  /-- doubles the pad word in register 4 -/
  cD : CallFrag fDbl ![4] 4 fb K
  /-- extracts the unary `m` from the parsed front (register 5) into register 6 -/
  cM : CallFrag fExM ![5] 6 fb K
  /-- extracts the unary `n` from the parsed front (register 5) into register 7 -/
  cN : CallFrag fExN ![5] 7 fb K
  /-- extracts the unary `a` from the parsed front (register 5) into register 8 -/
  cA : CallFrag fExA ![5] 8 fb K
  /-- extracts the unary shift `s` from the parsed front (register 5) into register 9 -/
  cS : CallFrag fExS ![5] 9 fb K
  /-- extracts the payload from the parsed front (register 5) into register 10 -/
  cP : CallFrag fExP ![5] 10 fb K
  /-- computes `G` in binary from `m`, `n`, `a` and the pad, into register 11 -/
  cG : CallFrag fBase ![6, 7, 8, 4] 11 fb K
  /-- computes the unary sample count `S` from `n`, `a` and the pad, into register 12 -/
  cU : CallFrag fRuler ![7, 8, 4] 12 fb K
  /-- computes the unary `a - 1` from `a` (register 8) into register 13 -/
  cA1 : CallFrag fTail ![8] 13 fb K

/-- Extract the parameters, compute `G`, `S`, `a-1`, initialize the interval. -/
def Frag.setup {fb K : ℕ} (SC : SetupCalls fb K) : Frag :=
  SC.cM.F ;; SC.cN.F ;; SC.cA.F ;; SC.cS.F ;; SC.cP.F ;; SC.cG.F ;; SC.cU.F ;; SC.cA1.F ;;
    Frag.push 15 true ;; Frag.push 16 true ;; Frag.copy 6 18 28

/-- Registers during the setup. -/
def DR.stup (R : DR) (um un ua ush pay gb us ua1 wd sc rd : Word) : DR :=
  { R with um := um, un := un, ua := ua, ush := ush, pay := pay, gb := gb, us := us, ua1 := ua1,
           wd := wd, sc := sc, rd := rd }

/-- Unfolding of `encodeVec` on a vector of five words as nested pairs. -/
theorem encodeVec_five (x0 x1 x2 x3 x4 : Word) :
    Complexity.Cobham.encodeVec ![x0, x1, x2, x3, x4] =
      Complexity.pair (Complexity.pair (Complexity.pair (Complexity.pair (Complexity.pair [] x4) x3)
        x2) x1) x0 := by
  simp [Complexity.Cobham.encodeVec]

/-- Bound for the setup in terms of the size `F` of the parsed front and the parameters. -/
def setupBound {fb K : ℕ} (SC : SetupCalls fb K) (F m n a P : ℕ) : ℕ :=
  SC.cM.A * (F + 1) ^ SC.cM.e + SC.cN.A * (F + 1) ^ SC.cN.e + SC.cA.A * (F + 1) ^ SC.cA.e +
    SC.cS.A * (F + 1) ^ SC.cS.e + SC.cP.A * (F + 1) ^ SC.cP.e +
    SC.cG.A * (m + n + a + P + 1) ^ SC.cG.e + SC.cU.A * (n + a + P + 1) ^ SC.cU.e +
    SC.cA1.A * (a + 1) ^ SC.cA1.e + 2 + (5 * m + 2)

/-- The setup fragment extracts the parameters from the parsed front, computes `G`, `S` and
`a - 1`, and initializes the interval registers, within `setupBound` steps. -/
theorem setup_fr {fb K : ℕ} (SC : SetupCalls fb K) (s : StreamInputs) (E : ℕ) (hfb : 29 ≤ fb)
    (hK : fb + K ≤ 29 + E) (R : DR) (pc ac cc : ℕ) (o : Word) (m n a sh P : ℕ) (payload : Word)
    (hfl : R.fl = Complexity.Cobham.encodeVec ![List.replicate m false, List.replicate n false,
      List.replicate a false, List.replicate sh false, payload])
    (hpad : R.pad = List.replicate P false)
    (hum : R.um = []) (hun : R.un = []) (hua : R.ua = []) (hush : R.ush = []) (hpay : R.pay = [])
    (hgb : R.gb = []) (hus : R.us = []) (hua1 : R.ua1 = []) (hwd : R.wd = []) (hsc : R.sc = [])
    (hrd : R.rd = []) (htmp : R.tmp = [])
    (hn : 0 < n) (ha : 2 ≤ a) (haP : a ≤ Nat.log2 P) (hmn : m ≤ n) :
    FR (Frag.setup SC) s ⟨R.regs E, pc, ac, cc, o⟩
      ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
        (List.replicate sh false) payload (codingParams n a).G.bits
        (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) [true] [true]
        (List.replicate m false)).regs E, pc, ac, cc, o⟩
      (setupBound SC R.fl.length m n a P) := by
  have e0 : R = R.stup R.um R.un R.ua R.ush R.pay R.gb R.us R.ua1 R.wd R.sc R.rd := rfl
  have h1 := SC.cM.fr s
    (R.stup R.um R.un R.ua R.ush R.pay R.gb R.us R.ua1 R.wd R.sc R.rd) E pc ac cc
    o hfb hK
    (d' := ⟨(R.stup (List.replicate m false) R.un R.ua R.ush R.pay R.gb R.us R.ua1 R.wd R.sc
      R.rd).regs E, pc, ac, cc, o⟩) (by apply data_eq _ rfl; simp [DR.stup, fExM, hfl])
  have h2 := SC.cN.fr s
    (R.stup (List.replicate m false) R.un R.ua R.ush R.pay R.gb R.us R.ua1 R.wd R.sc
    R.rd) E pc ac cc o hfb hK (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) R.ua
      R.ush R.pay R.gb R.us R.ua1 R.wd R.sc R.rd).regs E, pc, ac, cc, o⟩)
    (by apply data_eq _ rfl; simp [DR.stup, fExN, hfl])
  have h3 := SC.cA.fr s (R.stup (List.replicate m false) (List.replicate n false) R.ua R.ush R.pay
    R.gb R.us R.ua1 R.wd R.sc R.rd) E pc ac cc o hfb hK (d' := ⟨(R.stup (List.replicate m false)
      (List.replicate n false) (List.replicate a false) R.ush R.pay R.gb R.us R.ua1 R.wd R.sc
      R.rd).regs E, pc, ac, cc, o⟩)
    (by apply data_eq _ rfl; simp [DR.stup, fExA, hfl])
  have h4 := SC.cS.fr s (R.stup (List.replicate m false) (List.replicate n false)
    (List.replicate a false) R.ush R.pay R.gb R.us R.ua1 R.wd R.sc R.rd) E pc ac cc o hfb hK
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) R.pay R.gb R.us R.ua1 R.wd R.sc R.rd).regs E, pc, ac, cc, o⟩)
    (by apply data_eq _ rfl; simp [DR.stup, fExS, hfl])
  have h5 := SC.cP.fr s (R.stup (List.replicate m false) (List.replicate n false)
    (List.replicate a false) (List.replicate sh false) R.pay R.gb R.us R.ua1 R.wd R.sc R.rd) E pc ac
    cc o hfb hK
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload R.gb R.us R.ua1 R.wd R.sc R.rd).regs E, pc, ac, cc, o⟩)
    (by apply data_eq _ rfl; simp [DR.stup, fExP, hfl])
  have h6 := SC.cG.fr s (R.stup (List.replicate m false) (List.replicate n false)
    (List.replicate a false) (List.replicate sh false) payload R.gb R.us R.ua1 R.wd R.sc R.rd) E pc
    ac cc o hfb hK
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload (codingParams n a).G.bits R.us R.ua1 R.wd R.sc R.rd).regs E,
      pc, ac, cc, o⟩)
    (by
      apply data_eq _ rfl
      have hc : 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 P ∧ m ≤ n := ⟨hn, ha, haP, hmn⟩
      simp [DR.stup, fBase, decBaseFn, hpad, hc])
  have h7 := SC.cU.fr s (R.stup (List.replicate m false) (List.replicate n false)
    (List.replicate a false) (List.replicate sh false) payload (codingParams n a).G.bits R.us R.ua1
    R.wd R.sc R.rd) E pc ac cc o hfb hK
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) R.ua1 R.wd R.sc R.rd).regs E, pc, ac, cc, o⟩)
    (by
      apply data_eq _ rfl
      have hc : 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 P := ⟨hn, ha, haP⟩
      simp [DR.stup, fRuler, decRulerFn, hpad, hc])
  have h8 := SC.cA1.fr s (R.stup (List.replicate m false) (List.replicate n false)
    (List.replicate a false) (List.replicate sh false) payload (codingParams n a).G.bits
    (List.replicate (codingParams n a).S false) R.ua1 R.wd R.sc R.rd) E pc ac cc o hfb hK
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) R.wd R.sc
      R.rd).regs E, pc, ac, cc, o⟩)
    (by apply data_eq _ rfl; simp [DR.stup, fTail, List.tail_replicate])
  have h9 := FR.push (s := s) (d := ⟨(R.stup (List.replicate m false) (List.replicate n false)
      (List.replicate a false) (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) R.wd R.sc
      R.rd).regs E, pc, ac, cc, o⟩)
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) [true] R.sc
      R.rd).regs E, pc, ac, cc, o⟩) 15 true (by simp [DR.stup, hwd])
  have h10 := FR.push (s := s) (d := ⟨(R.stup (List.replicate m false) (List.replicate n false)
      (List.replicate a false) (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) [true] R.sc
      R.rd).regs E, pc, ac, cc, o⟩)
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) [true] [true]
      R.rd).regs E, pc, ac, cc, o⟩) 16 true (by simp [DR.stup, hsc])
  have h11 := FR.copy (s := s) (d := ⟨(R.stup (List.replicate m false) (List.replicate n false)
      (List.replicate a false) (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) [true] [true]
      R.rd).regs E, pc, ac, cc, o⟩)
    (d' := ⟨(R.stup (List.replicate m false) (List.replicate n false) (List.replicate a false)
      (List.replicate sh false) payload (codingParams n a).G.bits
      (List.replicate (codingParams n a).S false) (List.replicate (a - 1) false) [true] [true]
      (List.replicate m false)).regs E, pc, ac, cc, o⟩) (src := 6) (dst := 18) (tmp := 28)
    (by decide) (by decide) (by decide) (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide))
    (DR.lt_len _ _ _ (by decide)) (by simp [DR.stup, htmp]) (by simp [DR.stup, hrd])
  have hall := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
    (h10.seq h11)))))))))
  refine (hall.of_eq_left (by rw [← e0])).mono ?_
  simp only [setupBound]
  simp [DR.stup, hum, hun, hua, hush, hpay, hgb, hus, hua1, Fin.sum_univ_four, Fin.sum_univ_three,
    hpad]
  omega


/-! ## The rounds -/

/-- The decoding state after `i` rounds. -/
noncomputable def roundSt (V : StreamMachine) (prog z : Word) (coins : ℕ → Bool) (n a sh k : ℕ)
    (payload : Word) (i : ℕ) : ArithmeticState × Word × ℕ :=
  (List.range i).foldl (fun st _ => dRound V prog z coins n a sh k payload st) (⟨0, 1, 0⟩, [], 0)

/-- The state after `i + 1` rounds is one `dRound` applied to the state after `i` rounds. -/
theorem roundSt_succ (V : StreamMachine) (prog z : Word) (coins : ℕ → Bool) (n a sh k : ℕ)
    (payload : Word) (i : ℕ) :
    roundSt V prog z coins n a sh k payload (i + 1) =
      dRound V prog z coins n a sh k payload (roundSt V prog z coins n a sh k payload i) := by
  unfold roundSt
  rw [foldl_range_succ]

/-- After `i` rounds the interval has depth `i`, the output has length `i`, and the interval lies
inside `[0, G ^ i]`. -/
theorem roundSt_inv (V : StreamMachine) (prog z : Word) (coins : ℕ → Bool) (n a sh k : ℕ)
    (payload : Word) (hG : 2 ≤ (codingParams n a).G) (i : ℕ) :
    (roundSt V prog z coins n a sh k payload i).1.depth = i ∧
    (roundSt V prog z coins n a sh k payload i).2.1.length = i ∧
    (roundSt V prog z coins n a sh k payload i).1.lo +
      (roundSt V prog z coins n a sh k payload i).1.width ≤ (codingParams n a).G ^ i := by
  induction i with
  | zero => simp [roundSt]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [roundSt_succ]
    generalize roundSt V prog z coins n a sh k payload i = st at h1 h2 h3
    simp only [dRound]
    refine ⟨by rw [intervalStep_depth, h1], by simp [h2], ?_⟩
    have key : ∀ (j : ℕ) (bit : Bool), j ≤ (codingParams n a).G →
        (intervalStep (codingParams n a).G j bit st.1).lo +
          (intervalStep (codingParams n a).G j bit st.1).width ≤
        (codingParams n a).G ^ (i + 1) := by
      intro j bit hj
      have := intervalStep_inv _ j bit st.1 hj (by rw [h1]; exact h3)
      rwa [intervalStep_depth, h1] at this
    exact key _ _ (roundedCountExact_le _ _ _ hG)

/-- Registers during the rounds. -/
def DR.rcs (R : DR) (rd lo wd sc vd : Word) : DR :=
  { R with rd := rd, lo := lo, wd := wd, sc := sc, vd := vd }

/-- Data before round `i`. -/
noncomputable def roundSeq (V : StreamMachine) (s : StreamInputs) (E : ℕ) (R : DR) (pc ac : ℕ)
    (o : Word) (m n a sh : ℕ) (payload : Word) (i : ℕ) : Data :=
  ⟨(R.rcs (List.replicate (m - i) false)
      (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.lo.bits
      (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.width.bits
      ((codingParams n a).G ^ (roundSt V R.prog R.adv s.coins n a sh payload.length payload
        i).1.depth).bits
      (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).2.1).regs E,
    pc, ac, (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).2.2, o⟩

/-- The loop over the `m` rounds takes the setup data to `roundSeq … m`, within
`m * (roundBound C V.workTapes NB + 2) + 1` steps. -/
theorem rounds_fr (V : StreamMachine) {fb K : ℕ} (C : RoundCalls fb K) (E : ℕ)
    (hE : 2 * V.workTapes ≤ E) (hfb : 29 ≤ fb) (hK : fb + K ≤ 29 + E) (s : StreamInputs)
    (R : DR) (pc ac : ℕ) (o : Word) (m n a sh b P NB : ℕ) (payload : Word)
    (hn : 0 < n) (ha : 2 ≤ a) (haP : a ≤ Nat.log2 P) (hmn : m ≤ n)
    (hun : R.un = List.replicate n false) (hua : R.ua = List.replicate a false)
    (hpad : R.pad = List.replicate P false) (hush : R.ush = List.replicate sh false)
    (hpay : R.pay = payload) (hgb : R.gb = (codingParams n a).G.bits)
    (hus : R.us = List.replicate (codingParams n a).S false)
    (hua1 : R.ua1 = List.replicate (a - 1) false)
    (hrd : R.rd = List.replicate m false) (hlo : R.lo = []) (hwd : R.wd = [true])
    (hsc : R.sc = [true]) (hvd : R.vd = [])
    (hsn : R.sn = []) (hcnt : R.cnt = []) (hjb : R.jb = []) (hstp : R.stp = [])
    (hcc : R.cc = []) (hany : R.anyc = []) (hpr : R.pr = []) (had : R.ad = []) (hout : R.out = [])
    (htmp : R.tmp = [])
    (hV : ∀ v : Word, v.length ≤ n → ∀ r : Bits b,
      ∃ w, (streamInterface V).rEval b R.prog (R.adv ++ v) r = some w)
    (h16 : 16 ≤ NB) (hS : (codingParams n a).S ≤ NB) (hnN : n ≤ NB) (haN : a ≤ NB) (hPN : P ≤ NB)
    (hshN : sh ≤ NB) (hbN : b ≤ NB) (hpayN : payload.length ≤ NB)
    (hsz : R.prog.length + R.adv.length + n + 1 ≤ NB)
    (hGd : ∀ i < m, ((codingParams n a).G ^ (i + 1)).bits.length ≤ NB)
    (hG2 : 2 ≤ (codingParams n a).G) :
    FR (Frag.forPop 18 (Frag.round V C) Frag.empty) s ⟨R.regs E, pc, ac, 0, o⟩
      (roundSeq V s E R pc ac o m n a sh payload m)
      (m * (roundBound C V.workTapes NB + 2) + 1) := by
  have h := FR.forPop_rep (r := 18) (F₀ := Frag.round V C) (F₁ := Frag.empty) (s := s) (k := m)
    (C := roundBound C V.workTapes NB) (seq := roundSeq V s E R pc ac o m n a sh payload)
    (fun i _ => by simp [roundSeq, DR.rcs])
    (fun i hi => by
      obtain ⟨hd, hl, hinv⟩ :=
        roundSt_inv V R.prog R.adv s.coins n a sh payload.length payload hG2 i
      have hr := round_fr V C E hE hfb hK s
        (R.rcs (List.replicate (m - i - 1) false)
          (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.lo.bits
          (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.width.bits
          ((codingParams n a).G ^ (roundSt V R.prog R.adv s.coins n a sh payload.length payload
            i).1.depth).bits
          (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).2.1)
        pc ac o n a sh b P NB payload
        (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.lo
        (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.width
        (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).1.depth
        (roundSt V R.prog R.adv s.coins n a sh payload.length payload i).2.2
        hn ha haP hun hua hpad hush hpay hgb hus hua1 rfl rfl rfl hsn hcnt hjb hstp hcc hany hpr had
        hout htmp (hV _ (by simp only [DR.rcs]; omega)) h16 hS hnN haN hPN hshN hbN hpayN
        (by simp only [DR.rcs]; omega) (by rw [hd]; exact hGd i hi) (by rw [hd]; exact hinv) hG2
      refine (hr.of_eq_left (by simp [roundSeq, DR.rcs])).of_eq ?_
      simp only [roundSeq, roundSt_succ]
      apply data_eq _ rfl
      simp [DR.rcs, Nat.sub_sub])
  have e0 : roundSeq V s E R pc ac o m n a sh payload 0 = ⟨R.regs E, pc, ac, 0, o⟩ := by
    simp only [roundSeq]
    apply data_eq _ (by simp [roundSt])
    congr 1
    ext <;> simp [DR.rcs, roundSt, hrd, hlo, hwd, hsc, hvd]
  rw [e0] at h
  exact h


/-! ## The whole decoder -/

/-- The arithmetic-coding branch of the decoder: the setup, then one round for each bit of
register `18`, then emitting the decoded word from register `17`. -/
def Frag.decMain (V : StreamMachine) {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K) :
    Frag :=
  Frag.setup SC ;; Frag.forPop 18 (Frag.round V RC) Frag.empty ;; Frag.emitReg 17

/-- The common prefix of the decoder: load the inputs, parse the program and the code, and
double the pad until the front test succeeds. -/
def Frag.prefix {fb K : ℕ} (SC : SetupCalls fb K) : Frag :=
  Frag.load ;; SC.cL.F ;; SC.cC.F ;; Frag.push 4 false ;; Frag.whileFlag SC.cT.F 5 SC.cD.F

/-- The decoder register program: the prefix, then either emit the literal word (register `5`) or
run the arithmetic-coding branch `decMain`. -/
def Frag.decoder (V : StreamMachine) {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K) :
    Frag :=
  Frag.prefix SC ;; Frag.ifPop 5 Frag.empty (Frag.emitReg 5) (Frag.decMain V SC RC)

/-- Parsing `gamma |L| ++ (L ++ code)` yields the flag `true` followed by the pair `(L, code)`. -/
theorem decParseFn_eq (L code : Word) :
    decParseFn (gamma L.length ++ (L ++ code)) = true :: Complexity.pair L code := by
  simp [decParseFn, parseWord_encodeWord]

/-- Registers during the prefix. -/
def DR.pre (Win z L code pad fl : Word) : DR :=
  { DR.empty with inp := Win, adv := z, prog := L, code := code, pad := pad, fl := fl }

/-- Bound for the prefix. -/
def prefixBound {fb K : ℕ} (SC : SetupCalls fb K) (Wl zl cl j₀ : ℕ) : ℕ :=
  (4 * Wl + 4 * zl + 4) + (SC.cL.A * (Wl + 1) ^ SC.cL.e + (SC.cC.A * (Wl + 1) ^ SC.cC.e + (1 +
    (j₀ + 1) * (2 * (SC.cT.A * (cl + 2 * 2 ^ j₀ + 1) ^ SC.cT.e +
      SC.cD.A * (2 * 2 ^ j₀ + 1) ^ SC.cD.e)
      + 3))))

/-- The prefix fragment loads the inputs, parses the program `L` and the code, and finds the pad
length `2 ^ j₀` at which the front test first succeeds, within `prefixBound` steps. -/
theorem prefix_fr {fb K : ℕ} (SC : SetupCalls fb K) (E : ℕ) (hfb : 29 ≤ fb) (hK : fb + K ≤ 29 + E)
    (L code z : Word) (coins : ℕ → Bool) (j₀ : ℕ) (FRv : Word)
    (hbefore : ∀ i < j₀, decFrontFn ![code, List.replicate (2 ^ i) false,
      List.replicate (2 ^ i) false] = [])
    (hstop : decFrontFn ![code, List.replicate (2 ^ j₀) false, List.replicate (2 ^ j₀) false] = FRv)
    (hne : FRv ≠ []) :
    FR (Frag.prefix SC) ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩
      ⟨DR.empty.regs E, 0, 0, 0, []⟩
      ⟨(DR.pre (gamma L.length ++ L ++ code) z L code (List.replicate (2 ^ j₀) false) FRv).regs E,
        (gamma L.length ++ L ++ code).length + 1, z.length + 1, 0, []⟩
      (prefixBound SC (gamma L.length ++ L ++ code).length z.length code.length j₀) := by
  have h1 := load_fr (gamma L.length ++ L ++ code) z coins E
  have h1' := h1.of_eq (d₂ := ⟨(DR.pre (gamma L.length ++ L ++ code) z [] [] [] []).regs E,
    (gamma L.length ++ L ++ code).length + 1, z.length + 1, 0, []⟩) rfl
  have h2 := SC.cL.fr ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩
    (DR.pre (gamma L.length ++ L ++ code) z [] [] [] []) E _ _ 0 [] hfb hK
    (d' := ⟨(DR.pre (gamma L.length ++ L ++ code) z L [] [] []).regs E,
      (gamma L.length ++ L ++ code).length + 1, z.length + 1, 0, []⟩)
    (by apply data_eq _ rfl; simp [DR.pre, fParseL, decParseFn_eq])
  have h3 := SC.cC.fr ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩
    (DR.pre (gamma L.length ++ L ++ code) z L [] [] []) E _ _ 0 [] hfb hK
    (d' := ⟨(DR.pre (gamma L.length ++ L ++ code) z L code [] []).regs E,
      (gamma L.length ++ L ++ code).length + 1, z.length + 1, 0, []⟩)
    (by apply data_eq _ rfl; simp [DR.pre, fParseC, decParseFn_eq])
  have h4 := FR.push (s := ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩)
    (d := ⟨(DR.pre (gamma L.length ++ L ++ code) z L code [] []).regs E,
      (gamma L.length ++ L ++ code).length + 1, z.length + 1, 0, []⟩)
    (d' := ⟨(DR.pre (gamma L.length ++ L ++ code) z L code [false] []).regs E,
      (gamma L.length ++ L ++ code).length + 1, z.length + 1, 0, []⟩)
    4 false (by simp [DR.pre, DR.empty])
  have h5 := pads_fr SC.cT SC.cD ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩ E hfb hK
    (DR.pre (gamma L.length ++ L ++ code) z L code [false] [])
    ((gamma L.length ++ L ++ code).length + 1) (z.length + 1) 0 [] rfl rfl j₀ FRv
    hbefore hstop hne (SC.cT.A * (code.length + 2 * 2 ^ j₀ + 1) ^ SC.cT.e +
      SC.cD.A * (2 * 2 ^ j₀ + 1) ^ SC.cD.e) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  refine ((h1'.seq (h2.seq (h3.seq (h4.seq h5)))).of_eq rfl).mono ?_
  simp [prefixBound, DR.pre, DR.empty]

/-- The literal case: the code is `[false] ++ gamma m ++ w`. -/
theorem decoder_lit_fr (V : StreamMachine) {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K)
    (E : ℕ) (hfb : 29 ≤ fb) (hK : fb + K ≤ 29 + E) (L z : Word) (coins : ℕ → Bool) (m : ℕ)
    (w : Word) (hw : w.length = m) :
    FR (Frag.decoder V SC RC)
      ⟨fun i => (gamma L.length ++ L ++ ([false] ++ gamma m ++ w))[i]?, z, coins⟩
      ⟨DR.empty.regs E, 0, 0, 0, []⟩
      ⟨(DR.pre (gamma L.length ++ L ++ ([false] ++ gamma m ++ w)) z L ([false] ++ gamma m ++ w)
          (List.replicate (2 ^ 0) false) []).regs E,
        (gamma L.length ++ L ++ ([false] ++ gamma m ++ w)).length + 1, z.length + 1, 0, w⟩
      (prefixBound SC (gamma L.length ++ L ++ ([false] ++ gamma m ++ w)).length z.length
        ([false] ++ gamma m ++ w).length 0 + (2 + (3 * w.length + 1))) := by
  have h1 := prefix_fr SC E hfb hK L ([false] ++ gamma m ++ w) z coins 0 (false :: w)
    (fun i hi => absurd hi (by omega)) (front_lit _ m w hw) (by simp)
  have h2 := FR.ifPop_false (r := 5) (FE := Frag.empty) (F₁ := Frag.decMain V SC RC)
    (s := ⟨fun i => (gamma L.length ++ L ++ ([false] ++ gamma m ++ w))[i]?, z, coins⟩)
    (d := ⟨(DR.pre (gamma L.length ++ L ++ ([false] ++ gamma m ++ w)) z L ([false] ++ gamma m ++ w)
      (List.replicate (2 ^ 0) false) (false :: w)).regs E,
      (gamma L.length ++ L ++ ([false] ++ gamma m ++ w)).length + 1, z.length + 1, 0, []⟩)
    (w := w) (by simp [DR.pre])
    (emitReg_fr 5 _ _ (DR.lt_len _ _ _ (by decide)))
  refine (h1.seq h2).of_eq ?_
  apply data_eq _ rfl
  simp [DR.pre]


/-- The arithmetic-coding case. -/
theorem decoder_tag_fr (V : StreamMachine) {fb K : ℕ} (SC : SetupCalls fb K) (RC : RoundCalls fb K)
    (E : ℕ) (hE : 2 * V.workTapes ≤ E) (hfb : 29 ≤ fb) (hK : fb + K ≤ 29 + E)
    (L z code : Word) (coins : ℕ → Bool) (m n a sh k b NB : ℕ) (payload : Word)
    (hcode : code = [true] ++ gamma m ++ gamma n ++ gamma a ++ gamma sh ++ gamma k ++ payload)
    (h1 : m ≤ n) (h3 : sh < (codingParams n a).M) (h4 : k ≤ m) (h5 : payload.length = k)
    (hn : 0 < n) (ha : 2 ≤ a)
    (hV : ∀ v : Word, v.length ≤ n → ∀ r : Bits b,
      ∃ w, (streamInterface V).rEval b L (z ++ v) r = some w)
    (j₀ : ℕ) (hj₀ : ∀ i, i < j₀ → ¬ (n ≤ 2 ^ i ∧ a ≤ i)) (hj₀' : n ≤ 2 ^ j₀ ∧ a ≤ j₀)
    (h16 : 16 ≤ NB) (hS : (codingParams n a).S ≤ NB) (hnN : n ≤ NB) (haN : a ≤ NB)
    (hPN : 2 ^ j₀ ≤ NB) (hshN : sh ≤ NB) (hbN : b ≤ NB) (hpayN : payload.length ≤ NB)
    (hsz : L.length + z.length + n + 1 ≤ NB)
    (hGd : ∀ i < m, ((codingParams n a).G ^ (i + 1)).bits.length ≤ NB)
    (hG2 : 2 ≤ (codingParams n a).G) :
    ∃ dF : Data, dF.output = (roundSt V L z coins n a sh k payload m).2.1 ∧
      FR (Frag.decoder V SC RC) ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩
        ⟨DR.empty.regs E, 0, 0, 0, []⟩ dF
        (prefixBound SC (gamma L.length ++ L ++ code).length z.length code.length j₀ +
          (2 + (setupBound SC (Complexity.Cobham.encodeVec ![List.replicate m false,
            List.replicate n false, List.replicate a false, List.replicate sh false,
            payload]).length
            m n a (2 ^ j₀) + ((m * (roundBound RC V.workTapes NB + 2) + 1) + (3 * m + 1))))) := by
  set encV := Complexity.Cobham.encodeVec ![List.replicate m false, List.replicate n false,
    List.replicate a false, List.replicate sh false, payload] with hencV
  set s : StreamInputs := ⟨fun i => (gamma L.length ++ L ++ code)[i]?, z, coins⟩ with hs
  set Win := gamma L.length ++ L ++ code with hWin
  have hf1 := prefix_fr SC E hfb hK L code z coins j₀ (true :: encV)
    (fun i hi => by
      rw [hcode, front_tag i m n a sh k payload h1 h3 h4 h5 hn ha, ite_eq_right (hj₀ i hi)])
    (by
      rw [hcode, front_tag j₀ m n a sh k payload h1 h3 h4 h5 hn ha, ite_eq_left hj₀'])
    (by simp)
  -- the setup
  have haP : a ≤ Nat.log2 (2 ^ j₀) := by rw [Nat.log2_two_pow]; exact hj₀'.2
  have hf2 := setup_fr SC s E hfb hK (DR.pre Win z L code (List.replicate (2 ^ j₀) false) encV)
    (Win.length + 1) (z.length + 1) 0 [] m n a sh (2 ^ j₀) payload rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl hn ha haP h1
  -- the rounds
  have hf3 := rounds_fr V RC E hE hfb hK s
    ((DR.pre Win z L code (List.replicate (2 ^ j₀) false) encV).stup (List.replicate m false)
      (List.replicate n false) (List.replicate a false) (List.replicate sh false) payload
      (codingParams n a).G.bits (List.replicate (codingParams n a).S false)
      (List.replicate (a - 1) false) [true] [true] (List.replicate m false))
    (Win.length + 1) (z.length + 1) [] m n a sh b (2 ^ j₀) NB payload hn ha haP h1
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hV h16 hS hnN haN hPN hshN hbN hpayN hsz hGd hG2
  -- emit the decoded word
  have hf4 := emitReg_fr 17 s (roundSeq V s E ((DR.pre Win z L code (List.replicate (2 ^ j₀) false)
      encV).stup (List.replicate m false)
      (List.replicate n false) (List.replicate a false) (List.replicate sh false) payload
      (codingParams n a).G.bits (List.replicate (codingParams n a).S false)
      (List.replicate (a - 1) false) [true] [true] (List.replicate m false))
      (Win.length + 1) (z.length + 1) [] m n a sh payload m) (DR.lt_len _ _ _ (by decide))
  have hmain := FR.ifPop_true (r := 5) (FE := Frag.empty) (F₀ := Frag.emitReg 5) (s := s)
    (d := ⟨(DR.pre Win z L code (List.replicate (2 ^ j₀) false) (true :: encV)).regs E,
      Win.length + 1, z.length + 1, 0, []⟩) (w := encV) (by simp [DR.pre])
    ((hf2.seq (hf3.seq hf4)).of_eq_left (by simp [DR.pre]))
  have hlen := (roundSt_inv V L z coins n a sh payload.length payload hG2 m).2.1
  refine ⟨_, ?_, (hf1.seq hmain).mono ?_⟩
  · simp [roundSeq, DR.stup, DR.rcs, DR.pre, DR.empty, h5, hs]
  · gcongr
    all_goals first
      | exact le_rfl
      | simp [roundSeq, DR.rcs, DR.stup, DR.pre, hs, hlen]

end RM
end HiraharaNanashima
