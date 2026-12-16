/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegDecoderSpec

/-!
# One sample of the decoder

`sample_fr`: the fragment `Frag.sample V` reads `a-1` coins; if all are false it uses the
next coin as the sample, otherwise it skips a coin and runs `V` (simulated, real coins on
demand) on the program in register 2 with advice `z ++ v`, and uses its first output bit.
A true sample is counted in register 22. Everything else is restored.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## The simulated run -/

/-- Inputs of the simulated machine: program `prog`, advice `adv`, coins from `q` on. -/
def simInV (prog adv : Word) (coins : ℕ → Bool) (q : ℕ) : StreamInputs :=
  ⟨fun i => prog[i]?, adv, fun i => coins (q + i)⟩

/-- The configuration of the simulated machine at its first halting time. -/
noncomputable def simCfgV (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (q : ℕ) :
    StreamCfg :=
  streamRun V (simInV prog adv coins q)
    (haltTime V (simInV prog adv coins q) (initialCfg V false)) (initialCfg V false)

/-- If the run of `M` stops within `b` steps, then the first halting time is at most `b`. -/
theorem haltTime_le (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (b : ℕ)
    (h : (streamRun M s b c).stopped = true) : haltTime M s c ≤ b := by
  by_contra hlt
  have := (haltTime_spec M s c ⟨b, h⟩).2 b (by omega)
  rw [h] at this
  cases this

/-- If `V` halts within `b` steps on every `b` coins, the simulated run on the real coins from
`q` on has stopped after `b` steps. -/
theorem halts_of_rEval (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (q b : ℕ)
    (hV : ∀ r : Bits b, ∃ w, (streamInterface V).rEval b prog adv r = some w) :
    (streamRun V (simInV prog adv coins q) b (initialCfg V false)).stopped = true := by
  obtain ⟨w, hw⟩ := hV (fun i => coins (q + i.val))
  have hagree := streamRun_coins_agree V (fun i => prog[i]?) adv
    (seedStream (fun i : Fin b => coins (q + i.val))) (fun i => coins (q + i))
    (initialCfg V false) b
    (fun i hi => by
      simp only [initialCfg, Nat.zero_add] at hi
      simp [seedStream, hi])
  simp only [streamInterface] at hw
  split_ifs at hw with hst
  · simp only [simInV]
    rw [← hagree]
    exact hst

/-- If the first `a - 1` coins are all false, the sample is the next coin and `a` coins are
consumed. -/
theorem dSample_allFalse (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (a : ℕ)
    (v : Word) (q : ℕ) (h : nTrue coins q (a - 1) = 0) :
    dSample V prog adv coins a v q = (coins (q + (a - 1)), q + a) := by
  unfold dSample
  rw [ite_eq_left ((nTrue_eq_zero_iff coins q (a - 1)).mp h)]

/-- If some of the first `a - 1` coins is true and the simulated run halts, the sample is the
first output bit of the simulated run, and the coins consumed are `a` plus its coin cursor. -/
theorem dSample_sim (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (a : ℕ)
    (v : Word) (q : ℕ) (h : nTrue coins q (a - 1) ≠ 0)
    (hh : ∃ t, (streamRun V (simInV prog (adv ++ v) coins (q + a)) t (initialCfg V false)).stopped
      = true) :
    dSample V prog adv coins a v q =
      ((simCfgV V prog (adv ++ v) coins (q + a)).output.headD false,
        q + a + (simCfgV V prog (adv ++ v) coins (q + a)).coinCursor) := by
  have e : haltTime V (simInV prog (adv ++ v) coins (q + a)) (initialCfg V false) =
      Nat.find hh := by
    have h1 := haltTime_spec V (simInV prog (adv ++ v) coins (q + a)) (initialCfg V false) hh
    apply le_antisymm
    · exact haltTime_le _ _ _ _ (Nat.find_spec hh)
    · exact Nat.find_min' hh h1.1
  unfold simCfgV
  rw [e]
  unfold dSample
  rw [ite_eq_right (fun h' => h ((nTrue_eq_zero_iff coins q (a - 1)).mpr h'))]
  simp only [simInV] at hh ⊢
  rw [dite_eq_left hh]

/-! ## Register-level lemmas for the simulation -/

/-- Outside the special registers and the tape registers, the simulated register file agrees
with the base register file `B`. -/
theorem simRegs_getD_dec (W : ℕ) (B : List Word) (prog adv : Word) (c : StreamCfg) (f i : ℕ)
    (h25 : i ≠ 25) (h26 : i ≠ 26) (h27 : i ≠ 27) (h20 : i ≠ 20)
    (ht : ¬ (29 ≤ i ∧ i < 29 + 2 * W)) :
    (simRegs (decLay W) W B prog adv c f).getD i [] = B.getD i [] := by
  rw [simRegs_getD]
  split_ifs with hi
  · have e1 : ¬(29 ≤ i ∧ i < 29 + W) := by omega
    have e2 : ¬(29 + W ≤ i ∧ i < 29 + W + W) := by omega
    simp only [simView, decLay, h25, h26, h27, h20, e1, e2, ↓reduceIte]
  · rw [getD_of_length_le _ _ (by omega)]

/-- A register from `29` on, empty in `B`, holds in the simulated register file a word of
length at most `b` when every work tape of the simulated configuration has size at most `b`. -/
theorem simRegs_getD_tape (W : ℕ) (B : List Word) (prog adv : Word) (c : StreamCfg) (f i b : ℕ)
    (hi : 29 ≤ i) (hB : B.getD i [] = []) (hb : ∀ t, tsize (c.work.getD t ([], [])) ≤ b) :
    ((simRegs (decLay W) W B prog adv c f).getD i []).length ≤ b := by
  rw [simRegs_getD]
  split_ifs with hl
  · by_cases h1 : 29 ≤ i ∧ i < 29 + W
    · simp only [simView, decLay, show i ≠ 25 by omega, show i ≠ 26 by omega,
        show i ≠ 27 by omega, show i ≠ 20 by omega, h1, and_self, ↓reduceIte]
      have := hb (i - 29); simp only [tsize] at this; omega
    · by_cases h2 : 29 + W ≤ i ∧ i < 29 + W + W
      · simp only [simView, decLay, show i ≠ 25 by omega, show i ≠ 26 by omega,
          show i ≠ 27 by omega, show i ≠ 20 by omega, h1, h2, and_self, ↓reduceIte]
        have := hb (i - (29 + W)); simp only [tsize] at this; omega
      · simp only [simView, decLay, show i ≠ 25 by omega, show i ≠ 26 by omega,
          show i ≠ 27 by omega, show i ≠ 20 by omega, h1, h2, ↓reduceIte, hB]
        simp
  · simp

/-- Clearing the tape registers of the simulation in the registers left after the simulation
and the counting step gives the original registers with registers 22, 25, 26 updated. -/
theorem simClean_regs (W E : ℕ) (R : DR) (prog adv : Word) (c : StreamCfg)
    (newcnt : Word) (hcc : R.cc = []) (hout : R.out = []) (htmp : R.tmp = []) :
    clearR (((((((simRegs (decLay W) W (R.regs E) prog adv c 0).set 27 []).set 28 c.output).set 28
      []).set 22 newcnt).set 25 []).set 26 []) 29 (2 * W) =
      (((R.regs E).set 22 newcnt).set 25 []).set 26 [] := by
  apply list_eq_of_getD
  · simp [clearR_length, simRegs_length]
  · intro i
    rw [clearR_getD]
    by_cases ht : 29 ≤ i ∧ i < 29 + 2 * W
    · rw [ite_eq_left ht, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
        getD_set_ne _ _ _ _ (by omega), DR.getD_high R E i (by omega)]
    · rw [ite_eq_right ht]
      have hL : (simRegs (decLay W) W (R.regs E) prog adv c 0).length = 29 + E := by
        simp [simRegs_length]
      by_cases h26 : i = 26
      · subst h26
        rw [getD_set_same _ _ _ (by simp [hL]; omega),
          getD_set_same _ _ _ (by simp; omega)]
      by_cases h25 : i = 25
      · subst h25
        rw [getD_set_ne _ _ _ _ (by decide), getD_set_same _ _ _ (by simp [hL]; omega),
          getD_set_ne _ _ _ _ (by decide), getD_set_same _ _ _ (by simp; omega)]
      by_cases h22 : i = 22
      · subst h22
        rw [getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
          getD_set_same _ _ _ (by simp [hL]; omega), getD_set_ne _ _ _ _ (by decide),
          getD_set_ne _ _ _ _ (by decide), getD_set_same _ _ _ (by simp; omega)]
      by_cases h28 : i = 28
      · subst h28
        rw [getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
          getD_set_ne _ _ _ _ (by decide), getD_set_same _ _ _ (by simp [hL]; omega),
          getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
          getD_set_ne _ _ _ _ (by decide), DR.getD_tmp, htmp]
      by_cases h27 : i = 27
      · subst h27
        rw [getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
          getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
          getD_set_ne _ _ _ _ (by decide), getD_set_same _ _ _ (by simp [hL]; omega),
          getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
          getD_set_ne _ _ _ _ (by decide), DR.getD_out, hout]
      rw [getD_set_ne _ _ _ _ (Ne.symm h26), getD_set_ne _ _ _ _ (Ne.symm h25),
        getD_set_ne _ _ _ _ (Ne.symm h22), getD_set_ne _ _ _ _ (Ne.symm h28),
        getD_set_ne _ _ _ _ (Ne.symm h28), getD_set_ne _ _ _ _ (Ne.symm h27),
        getD_set_ne _ _ _ _ (Ne.symm h26), getD_set_ne _ _ _ _ (Ne.symm h25),
        getD_set_ne _ _ _ _ (Ne.symm h22)]
      by_cases h20 : i = 20
      · subst h20
        rw [simRegs_getD, ite_eq_left (by simp; omega)]
        simp [simView, decLay, hcc]
      · exact simRegs_getD_dec W _ prog adv c 0 i h25 h26 h27 h20 ht

/-- Registers after counting the first output bit `w.headD false` and clearing register 28. -/
def headBitRegs (l : List Word) (w : Word) : List Word :=
  (l.set 28 []).set 22 (if w.headD false then true :: l.getD 22 [] else l.getD 22 [])

/-- The fragment `Frag.headBit` counts the first bit of the word in register 28 in register 22
and clears register 28, in `w.length + 4` steps. -/
theorem headBit_fr (s : StreamInputs) (d : Data) (w : Word) (hw : d.regs.getD 28 [] = w)
    (h28 : 28 < d.regs.length) :
    FR Frag.headBit s d { d with regs := headBitRegs d.regs w } (w.length + 4) := by
  unfold headBitRegs
  have h22 : (d.regs.set 28 []).getD 22 [] = d.regs.getD 22 [] := getD_set_ne _ _ _ _ (by decide)
  cases w with
  | nil =>
    have hA := FR.ifPop_nil (F₀ := Frag.empty) (F₁ := Frag.push 22 true) hw (FR.empty s d)
    have hB := FR.clear (s := s) (d := d) (d' := { d with regs := d.regs.set 28 [] }) 28 rfl
    refine (hA.seq hB).mono (by rw [hw]; simp) |>.of_eq ?_
    simp only [List.headD_nil, Bool.false_eq_true, ↓reduceIte]
    rw [← h22, set_getD_self]
  | cons b r =>
    cases b with
    | false =>
      have hA := FR.ifPop_false (FE := Frag.empty) (F₁ := Frag.push 22 true) hw
        (FR.empty s { d with regs := d.regs.set 28 r })
      have hB := FR.clear (s := s) (d := { d with regs := d.regs.set 28 r })
        (d' := { d with regs := d.regs.set 28 [] }) 28 (by simp [List.set_set])
      refine (hA.seq hB).mono (by simp only [getD_set_same _ _ _ h28]; simp; omega) |>.of_eq ?_
      simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
      rw [← h22, set_getD_self]
    | true =>
      have hA := FR.ifPop_true (FE := Frag.empty) (F₀ := Frag.empty) (s := s) hw
        (FR.push (d := { d with regs := d.regs.set 28 r })
          (d' := { d with regs := (d.regs.set 28 r).set 22 (true :: d.regs.getD 22 []) }) 22 true
          (by simp))
      have hB := FR.clear (s := s)
        (d := { d with regs := (d.regs.set 28 r).set 22 (true :: d.regs.getD 22 []) })
        (d' := { d with regs := (d.regs.set 28 []).set 22 (true :: d.regs.getD 22 []) }) 28 (by
          simp only [Data.mk.injEq, and_true]
          rw [List.set_comm _ _ (show (28:ℕ) ≠ 22 by decide), List.set_set,
            List.set_comm _ _ (show (22:ℕ) ≠ 28 by decide)])
      refine (hA.seq hB).mono ?_ |>.of_eq (by simp)
      rw [getD_set_ne _ _ _ _ (show (22:ℕ) ≠ 28 by decide), getD_set_same _ _ _ h28]
      simp; omega

/-- The register file of a decoder state has more than `i` registers for every `i < 29`. -/
theorem DR.lt_len (R : DR) (E i : ℕ) (h : i < 29) : i < (R.regs E).length := by
  simp only [DR.regs_length]; omega

/-- Bound for the simulation part of a sample. -/
def simPartBound (W b anyLen sz : ℕ) : ℕ := anyLen + 6 * sz + (7 + 2 * W) * (b + 1) + 17

/-- The fragment `Frag.simPart V` simulates `V` on the program in register 2 with advice
`adv ++ vd`, counts the first output bit in register 22, advances the coin cursor and restores
the other registers, within `simPartBound` steps. -/
theorem simPart_fr (V : StreamMachine) (E : ℕ) (hE : 2 * V.workTapes ≤ E) (s : StreamInputs)
    (R : DR) (pc ac q : ℕ) (o : Word) (b : ℕ)
    (hcc : R.cc = []) (hpr : R.pr = []) (had : R.ad = []) (hout : R.out = []) (htmp : R.tmp = [])
    (hhalt : (streamRun V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1)) b
      (initialCfg V false)).stopped = true) :
    FR (Frag.simPart V) s ⟨R.regs E, pc, ac, q, o⟩
      ⟨{ R with anyc := [], cnt :=
          if (simCfgV V R.prog (R.adv ++ R.vd) s.coins (q + 1)).output.headD false
          then true :: R.cnt else R.cnt }.regs E, pc, ac,
        q + 1 + (simCfgV V R.prog (R.adv ++ R.vd) s.coins (q + 1)).coinCursor, o⟩
      (simPartBound V.workTapes b R.anyc.length (R.prog.length + R.adv.length + R.vd.length)) := by
  -- the simulated run
  have hht : haltTime V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1)) (initialCfg V false) ≤ b :=
    haltTime_le _ _ _ _ hhalt
  have hcfgdef : simCfgV V R.prog (R.adv ++ R.vd) s.coins (q + 1) =
      streamRun V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1))
        (haltTime V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1)) (initialCfg V false))
        (initialCfg V false) := rfl
  generalize hcfg : simCfgV V R.prog (R.adv ++ R.vd) s.coins (q + 1) = cfg at hcfgdef ⊢
  generalize hT : haltTime V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1))
    (initialCfg V false) = T at hht hcfgdef
  have hout_le : cfg.output.length ≤ b := by
    have := streamRun_output_le V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1))
      (initialCfg V false) T
    have h0 : (initialCfg V false).output.length = 0 := rfl
    rw [hcfgdef]; omega
  have htape : ∀ t, tsize (cfg.work.getD t ([], [])) ≤ b := by
    intro t
    have := streamRun_tsize V (simInV R.prog (R.adv ++ R.vd) s.coins (q + 1))
      (initialCfg V false) T t
    rw [initialCfg_tsize] at this
    rw [hcfgdef]; omega
  -- step 1: forget the true coins
  have h1 := FR.clear (s := s) (d := ⟨R.regs E, pc, ac, q, o⟩)
    (d' := ⟨{ R with anyc := [] }.regs E, pc, ac, q, o⟩) 21 (by simp)
  -- step 2: skip the last coin
  have h2 : FR (Frag.ifCoin Frag.empty Frag.empty) s ⟨{ R with anyc := [] }.regs E, pc, ac, q, o⟩
      ⟨{ R with anyc := [] }.regs E, pc, ac, q + 1, o⟩ (2 + 0) := by
    cases hc : s.coins q
    · exact FR.ifCoin_false hc (FR.empty s _)
    · exact FR.ifCoin_true hc (FR.empty s _)
  -- steps 3-5: the simulator program and advice
  have h3 := FR.copy (s := s) (d := ⟨{ R with anyc := [] }.regs E, pc, ac, q + 1, o⟩)
    (d' := ⟨{ R with anyc := [], ad := R.vd }.regs E, pc, ac, q + 1, o⟩) (src := 17) (dst := 26)
    (tmp := 28) (by decide) (by decide) (by decide) (DR.lt_len _ _ _ (by decide))
    (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide)) (by simp [htmp]) (by simp [had])
  have h4 := FR.copy (s := s) (d := ⟨{ R with anyc := [], ad := R.vd }.regs E, pc, ac, q + 1, o⟩)
    (d' := ⟨{ R with anyc := [], ad := R.adv ++ R.vd }.regs E, pc, ac, q + 1, o⟩) (src := 1)
    (dst := 26) (tmp := 28) (by decide) (by decide) (by decide) (DR.lt_len _ _ _ (by decide))
    (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide)) (by simp [htmp]) (by simp)
  have h5 := FR.copy (s := s)
    (d := ⟨{ R with anyc := [], ad := R.adv ++ R.vd }.regs E, pc, ac, q + 1, o⟩)
    (d' := ⟨{ R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E, pc, ac, q + 1, o⟩)
    (src := 2) (dst := 25) (tmp := 28) (by decide) (by decide) (by decide)
    (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide))
    (by simp [htmp]) (by simp [hpr])
  -- step 6: the simulation
  have hlay : (decLay V.workTapes).Ok V.workTapes
      ({ R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E).length := by
    simp only [SimLayout.Ok, decLay, DR.regs_length]; omega
  have hentry : SimEntry V (decLay V.workTapes) false 0
      ⟨{ R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E, pc, ac, q + 1, o⟩ := by
    refine ⟨hlay, ?_⟩
    apply simRegs_init (M := V) (lay := decLay V.workTapes) _ _ _ 0 false hlay rfl rfl
    · simp [decLay, hout]
    · simp [decLay, hcc]
    · intro t _; exact DR.getD_high _ _ _ (by simp only [decLay]; omega)
    · intro t _; exact DR.getD_high _ _ _ (by simp only [decLay]; omega)
  have hin : simIn (decLay V.workTapes) decMode s
      ⟨{ R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E, pc, ac, q + 1, o⟩ =
      simInV R.prog (R.adv ++ R.vd) s.coins (q + 1) := by
    simp [simIn, simInputs, decMode, decLay, Data.at, simInV]
  have h6 := (Spec.sim (M := V) (lay := decLay V.workTapes) (mode := decMode) false rfl).fr (s := s)
    (d := ⟨{ R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E, pc, ac, q + 1, o⟩)
    (d' := ⟨simRegs (decLay V.workTapes) V.workTapes
      ({ R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E) R.prog
      (R.adv ++ R.vd) cfg 0,
      pc, ac, q + 1 + cfg.coinCursor, o⟩)
    ⟨hentry, b, by rw [hin]; exact hhalt⟩ (by
      rw [hin, hT, ← hcfgdef]
      simp [simData, decMode, decLay])
  rw [hin, hT] at h6
  -- abbreviations for the register lists after the simulation
  generalize hB : { R with anyc := [], ad := R.adv ++ R.vd, pr := R.prog }.regs E = B at h6 hlay
  have hBcc : B.getD 20 [] = [] := by rw [← hB]; simp [hcc]
  have hBtmp : B.getD 28 [] = [] := by rw [← hB]; simp [htmp]
  have hBcnt : B.getD 22 [] = R.cnt := by rw [← hB]; simp
  have hBhigh : ∀ i, 29 ≤ i → B.getD i [] = [] := fun i hi => by
    rw [← hB]; exact DR.getD_high _ _ _ hi
  have hBlen : B.length = 29 + E := by rw [← hB]; simp
  generalize hSR :
    simRegs (decLay V.workTapes) V.workTapes B R.prog (R.adv ++ R.vd) cfg 0 = SR at h6
  have hSRlen : SR.length = 29 + E := by rw [← hSR, simRegs_length, hBlen]
  have hSR27 : SR.getD 27 [] = cfg.output.reverse := by
    rw [← hSR, simRegs_getD, ite_eq_left (by omega)]; simp [simView, decLay]
  have hSR28 : SR.getD 28 [] = [] := by
    rw [← hSR, simRegs_getD_dec _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by omega), hBtmp]
  have hSR22 : SR.getD 22 [] = R.cnt := by
    rw [← hSR, simRegs_getD_dec _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by omega), hBcnt]
  have hSR25 : (SR.getD 25 []).length ≤ R.prog.length := by
    rw [← hSR, simRegs_getD, ite_eq_left (by omega)]; simp [simView, decLay]
  have hSR26 : (SR.getD 26 []).length ≤ R.adv.length + R.vd.length := by
    rw [← hSR, simRegs_getD, ite_eq_left (by omega)]; simp [simView, decLay]
  -- step 7: move the output to register 28
  have h7 := FR.moveRev (s := s) (d := ⟨SR, pc, ac, q + 1 + cfg.coinCursor, o⟩)
    (d' := ⟨(SR.set 27 []).set 28 cfg.output, pc, ac, q + 1 + cfg.coinCursor, o⟩) (src := 27)
    (dst := 28) (by decide) (by simp only [hSRlen]; omega) (by simp only [hSRlen]; omega)
    (by simp only [hSR27, hSR28, List.reverse_reverse, List.append_nil])
  -- step 8: count the first output bit
  have h8 := headBit_fr s ⟨(SR.set 27 []).set 28 cfg.output, pc, ac, q + 1 + cfg.coinCursor, o⟩
    cfg.output (getD_set_same _ _ _ (by simp only [List.length_set, hSRlen]; omega))
    (by simp only [List.length_set, hSRlen]; omega)
  have hX22 : ((SR.set 27 []).set 28 cfg.output).getD 22 [] = R.cnt := by
    rw [getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide), hSR22]
  simp only [headBitRegs, hX22] at h8
  -- step 9: clean up
  generalize hY : (((SR.set 27 []).set 28 cfg.output).set 28 []).set 22
    (if cfg.output.headD false then true :: R.cnt else R.cnt) = Y at h8
  have hY25 : (Y.getD 25 []).length ≤ R.prog.length := by
    rw [← hY, getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
      getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide)]; exact hSR25
  have hY26 : ((Y.set 25 []).getD 26 []).length ≤ R.adv.length + R.vd.length := by
    rw [← hY, getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
      getD_set_ne _ _ _ _ (by decide), getD_set_ne _ _ _ _ (by decide),
      getD_set_ne _ _ _ _ (by decide)]; exact hSR26
  have h9a := FR.clear (s := s) (d := ⟨Y, pc, ac, q + 1 + cfg.coinCursor, o⟩)
    (d' := ⟨Y.set 25 [], pc, ac, q + 1 + cfg.coinCursor, o⟩) 25 rfl
  have h9b := FR.clear (s := s) (d := ⟨Y.set 25 [], pc, ac, q + 1 + cfg.coinCursor, o⟩)
    (d' := ⟨(Y.set 25 []).set 26 [], pc, ac, q + 1 + cfg.coinCursor, o⟩) 26 rfl
  have h9c := FR.clearRange s b (2 * V.workTapes) 29
    ⟨(Y.set 25 []).set 26 [], pc, ac, q + 1 + cfg.coinCursor, o⟩ (fun i hi1 hi2 => by
      simp only
      rw [← hY, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
        getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
        getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega), ← hSR]
      exact simRegs_getD_tape _ _ _ _ _ _ _ _ hi1 (hBhigh i hi1) htape)
  have hfinal : clearR ((Y.set 25 []).set 26 []) 29 (2 * V.workTapes) =
      { R with anyc := [],
               cnt := if cfg.output.headD false then true :: R.cnt else R.cnt }.regs E := by
    rw [← hY, ← hSR, ← hB, simClean_regs _ _ _ _ _ _ _ (by simp [hcc]) (by simp [hout])
      (by simp [htmp])]
    simp only [DR.set_cnt, DR.set_pr, DR.set_ad]
    congr 1
    ext <;> simp [hpr, had]
  subst hB
  have hall := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq
    (h9a.seq (h9b.seq h9c)))))))))
  refine (hall.of_eq (by simp only [hfinal])).mono ?_
  simp only [simPartBound, DR.getD_anyc, DR.getD_vd, DR.getD_adv, DR.getD_prog,
    List.length_reverse, hSR27]
  simp only [List.getD_eq_getElem?_getD] at hY25 hY26 ⊢
  have hT4 : 4 * T ≤ 4 * b := by omega
  nlinarith


/-! ## The coin loop and the whole sample -/

/-- Data during the coin loop. -/
def coinSeq (s : StreamInputs) (E : ℕ) (R : DR) (pc ac q : ℕ) (o : Word) (k i : ℕ) : Data :=
  ⟨{ R with cc := List.replicate (k - i) false,
            anyc := List.replicate (nTrue s.coins q i) true }.regs E,
    pc, ac, q + i, o⟩

/-- The coin loop reads `k` coins and leaves in register 21 one `true` for each true coin
among them, in `k * 5 + 1` steps. -/
theorem coinLoop_fr (s : StreamInputs) (E : ℕ) (R : DR) (pc ac q : ℕ) (o : Word) (k : ℕ)
    (hcc : R.cc = List.replicate k false) (hany : R.anyc = []) :
    FR (Frag.forPop 20 Frag.coinStep Frag.empty) s ⟨R.regs E, pc, ac, q, o⟩
      ⟨{ R with cc := [], anyc := List.replicate (nTrue s.coins q k) true }.regs E,
        pc, ac, q + k, o⟩
      (k * (3 + 2) + 1) := by
  have h := FR.forPop_rep (r := 20) (F₀ := Frag.coinStep) (F₁ := Frag.empty) (s := s) (k := k)
    (C := 3)
    (seq := coinSeq s E R pc ac q o k)
    (fun i _ => by simp [coinSeq])
    (fun i _ => by
      cases hc : s.coins (q + i)
      · refine (FR.ifCoin_false (by simpa [coinSeq] using hc) ((FR.empty s _).of_eq ?_)).mono
          (by omega)
        simp only [coinSeq]
        apply data_eq
        · simp [nTrue, hc, Nat.sub_sub]
        · omega
      · refine (FR.ifCoin_true (by simpa [coinSeq] using hc) (FR.push 21 true ?_)).mono (by omega)
        simp only [coinSeq]
        apply data_eq
        · simp [nTrue, hc, Nat.sub_sub, List.replicate_succ]
        · omega)
  have e0 : ({ R with cc := List.replicate k false, anyc := [] } : DR) = R := by
    ext <;> simp [hcc, hany]
  simpa [coinSeq, nTrue, e0] using h

/-- Bound for one sample. -/
def sampleBound (W a b sz : ℕ) : ℕ := 11 * a + 6 * sz + (7 + 2 * W) * (b + 1) + 20

/-- The fragment `Frag.sample V` computes the decoder sample `dSample`: it adds a true sample to
the count in register 22, moves the coin cursor to the position given by `dSample`, and
restores the other registers, within `sampleBound` steps. -/
theorem sample_fr (V : StreamMachine) (E : ℕ) (hE : 2 * V.workTapes ≤ E) (s : StreamInputs)
    (R : DR) (pc ac q : ℕ) (o : Word) (a b : ℕ) (ha : 2 ≤ a)
    (hua1 : R.ua1 = List.replicate (a - 1) false)
    (hcc : R.cc = []) (hany : R.anyc = []) (hpr : R.pr = []) (had : R.ad = []) (hout : R.out = [])
    (htmp : R.tmp = [])
    (hV : ∀ r : Bits b, ∃ w, (streamInterface V).rEval b R.prog (R.adv ++ R.vd) r = some w) :
    FR (Frag.sample V) s ⟨R.regs E, pc, ac, q, o⟩
      ⟨{ R with cnt := if (dSample V R.prog R.adv s.coins a R.vd q).1 then true :: R.cnt
          else R.cnt }.regs E, pc, ac, (dSample V R.prog R.adv s.coins a R.vd q).2, o⟩
      (sampleBound V.workTapes a b (R.prog.length + R.adv.length + R.vd.length)) := by
  have h1 := FR.copy (s := s) (d := ⟨R.regs E, pc, ac, q, o⟩)
    (d' := ⟨{ R with cc := List.replicate (a - 1) false }.regs E, pc, ac, q, o⟩) (src := 13)
    (dst := 20) (tmp := 28) (by decide) (by decide) (by decide) (DR.lt_len _ _ _ (by decide))
    (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide)) (by simp [htmp])
    (by simp [hua1, hcc])
  have h2 := coinLoop_fr s E { R with cc := List.replicate (a - 1) false } pc ac q o (a - 1) rfl
    (by simp [hany])
  have hnt := nTrue_le s.coins q (a - 1)
  by_cases hz : nTrue s.coins q (a - 1) = 0
  · rw [dSample_allFalse V R.prog R.adv s.coins a R.vd q hz]
    have h3 : FR (Frag.ifPop 21 Frag.lastCoin Frag.empty (Frag.simPart V)) s
        ⟨{ R with cc := [], anyc := List.replicate (nTrue s.coins q (a - 1)) true }.regs E, pc, ac,
          q + (a - 1), o⟩
        ⟨{ R with cnt := if s.coins (q + (a - 1)) then true :: R.cnt else R.cnt }.regs E, pc, ac,
          q + a, o⟩ (2 + 3) := by
      apply FR.ifPop_nil (by simp [hz])
      cases hc : s.coins (q + (a - 1))
      · refine (FR.ifCoin_false (by simpa using hc) ((FR.empty s _).of_eq ?_)).mono (by omega)
        apply data_eq
        · ext; simp [hz, hcc, hany]
        · dsimp only; omega
      · refine (FR.ifCoin_true (by simpa using hc) (FR.push 22 true ?_)).mono (by omega)
        apply data_eq
        · simp only [DR.set_cnt, DR.getD_cnt]; congr 1; ext <;> simp [hz, hcc, hany]
        · dsimp only; omega
    refine (h1.seq (h2.seq h3)).mono ?_
    dsimp only
    simp only [sampleBound, DR.getD_ua1, hua1, List.length_replicate]
    omega
  · obtain ⟨t, ht⟩ : ∃ t, nTrue s.coins q (a - 1) = t + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_ne_zero hz).symm⟩
    have hqa : q + (a - 1) + 1 = q + a := by omega
    have hhalt := halts_of_rEval V R.prog (R.adv ++ R.vd) s.coins (q + a) b hV
    rw [dSample_sim V R.prog R.adv s.coins a R.vd q hz ⟨b, hhalt⟩]
    have h4 := simPart_fr V E hE s { R with cc := [], anyc := List.replicate t true } pc ac
      (q + (a - 1)) o b rfl hpr had hout htmp (by rw [hqa]; exact hhalt)
    simp only [hqa] at h4
    have h3 := FR.ifPop_true (r := 21) (FE := Frag.lastCoin) (F₀ := Frag.empty) (s := s)
      (d := ⟨{ R with cc := [], anyc := List.replicate (nTrue s.coins q (a - 1)) true }.regs E, pc,
        ac, q + (a - 1), o⟩) (w := List.replicate t true) (by simp [ht, List.replicate_succ])
      (h4.of_eq_left (by simp))
    refine ((h1.seq (h2.seq h3)).of_eq ?_).mono ?_
    · apply data_eq
      · congr 1; ext <;> simp [hcc, hany]
      · rfl
    · dsimp only
      simp only [sampleBound, simPartBound, DR.getD_ua1, hua1, List.length_replicate]
      omega

end RM
end HiraharaNanashima
