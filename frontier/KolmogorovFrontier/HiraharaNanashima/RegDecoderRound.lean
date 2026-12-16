/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderCalls

/-!
# One round of the decoder

`sampleLoop_fr`: `S` samples counted in unary. `round_fr`: one round — the samples, the
rounded count `j`, one arithmetic-decoding step on the binary registers `lo`, `width`,
`G^depth` and the decoded prefix; it realizes `dRound`.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- The draw accumulator after `i` samples. -/
noncomputable def drawAcc (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (a : ℕ)
    (vd : Word) (q i : ℕ) : ℕ × ℕ :=
  (List.range i).foldl (fun acc _ => dDraw V prog adv coins a vd acc) (0, q)

/-- The accumulator after `i + 1` samples is one more draw applied to the accumulator after
`i` samples. -/
theorem drawAcc_succ (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (a : ℕ)
    (vd : Word) (q i : ℕ) :
    drawAcc V prog adv coins a vd q (i + 1) =
      dDraw V prog adv coins a vd (drawAcc V prog adv coins a vd q i) := by
  unfold drawAcc
  rw [foldl_range_succ]

/-- Among `i` samples at most `i` are counted. -/
theorem drawAcc_fst_le (V : StreamMachine) (prog adv : Word) (coins : ℕ → Bool) (a : ℕ)
    (vd : Word) (q i : ℕ) : (drawAcc V prog adv coins a vd q i).1 ≤ i := by
  induction i with
  | zero => simp [drawAcc]
  | succ i ih =>
    rw [drawAcc_succ]
    simp only [dDraw]
    split <;> omega

/-- Data during the sample loop. -/
noncomputable def sampleSeq (V : StreamMachine) (s : StreamInputs) (E : ℕ) (R : DR) (pc ac q : ℕ)
    (o : Word) (a S i : ℕ) : Data :=
  ⟨{ R with sn := List.replicate (S - i) false,
             cnt := List.replicate (drawAcc V R.prog R.adv s.coins a R.vd q i).1 true }.regs E,
    pc, ac, (drawAcc V R.prog R.adv s.coins a R.vd q i).2, o⟩

/-- The loop over the unary sample counter `sn` performs `S` draws: it counts the true samples
in `cnt`, advances the cursor, empties `sn`, and takes at most `S` times the bound of one sample
plus two, plus one, steps. -/
theorem sampleLoop_fr (V : StreamMachine) (E : ℕ) (hE : 2 * V.workTapes ≤ E) (s : StreamInputs)
    (R : DR) (pc ac q : ℕ) (o : Word) (a b S : ℕ) (ha : 2 ≤ a)
    (hsn : R.sn = List.replicate S false) (hcnt : R.cnt = [])
    (hua1 : R.ua1 = List.replicate (a - 1) false)
    (hcc : R.cc = []) (hany : R.anyc = []) (hpr : R.pr = []) (had : R.ad = []) (hout : R.out = [])
    (htmp : R.tmp = [])
    (hV : ∀ r : Bits b, ∃ w, (streamInterface V).rEval b R.prog (R.adv ++ R.vd) r = some w) :
    FR (Frag.forPop 19 (Frag.sample V) Frag.empty) s ⟨R.regs E, pc, ac, q, o⟩
      ⟨{ R with sn := [],
                cnt := List.replicate (drawAcc V R.prog R.adv s.coins a R.vd q S).1 true }.regs E,
        pc, ac, (drawAcc V R.prog R.adv s.coins a R.vd q S).2, o⟩
      (S * (sampleBound V.workTapes a b (R.prog.length + R.adv.length + R.vd.length) + 2) + 1) := by
  have h := FR.forPop_rep (r := 19) (F₀ := Frag.sample V) (F₁ := Frag.empty) (s := s) (k := S)
    (C := sampleBound V.workTapes a b (R.prog.length + R.adv.length + R.vd.length))
    (seq := sampleSeq V s E R pc ac q o a S)
    (fun i _ => by simp [sampleSeq])
    (fun i _ => by
      have hs := sample_fr V E hE s { R with sn := List.replicate (S - i - 1) false,
                                             cnt := List.replicate
                                               (drawAcc V R.prog R.adv s.coins a R.vd q i).1 true }
        pc ac
        (drawAcc V R.prog R.adv s.coins a R.vd q i).2 o a b ha hua1 hcc hany hpr had hout htmp hV
      refine (hs.of_eq_left (by simp [sampleSeq])).of_eq ?_
      simp only [sampleSeq]
      apply data_eq
      · rw [drawAcc_succ]
        simp only [dDraw]
        cases (dSample V R.prog R.adv s.coins a R.vd
          (drawAcc V R.prog R.adv s.coins a R.vd q i).2).1
        · simp [Nat.sub_sub]
        · simp [Nat.sub_sub, List.replicate_succ]
      · rw [drawAcc_succ]; rfl)
  have e0 : ({ R with sn := List.replicate S false, cnt := [] } : DR) = R := by
    ext <;> simp [hsn, hcnt]
  simpa [sampleSeq, drawAcc, e0] using h

/-! ## The arithmetic step on binary registers -/

/-- On binary registers `G`, `j`, the payload, `lo`, `width`, `G ^ d` and the decoded prefix,
`decStepFn` outputs the extended prefix together with the interval after `intervalStep`. -/
theorem decStepFn_eval (G j lo w d : ℕ) (payload vd : Word) :
    decStepFn ![G.bits, j.bits, payload, lo.bits, w.bits, (G ^ d).bits, vd] =
      Complexity.pair (vd ++ [decide (¬ (bigValue payload * G ^ (d + 1) <
          (lo * G + w * (G - j)) * 2 ^ payload.length))])
        (Complexity.pair (intervalStep G j (decide (¬ (bigValue payload * G ^ (d + 1) <
            (lo * G + w * (G - j)) * 2 ^ payload.length))) ⟨lo, w, d⟩).lo.bits
          (Complexity.pair (intervalStep G j (decide (¬ (bigValue payload * G ^ (d + 1) <
              (lo * G + w * (G - j)) * 2 ^ payload.length))) ⟨lo, w, d⟩).width.bits
            (G ^ (intervalStep G j (decide (¬ (bigValue payload * G ^ (d + 1) <
              (lo * G + w * (G - j)) * 2 ^ payload.length))) ⟨lo, w, d⟩).depth).bits)) := by
  by_cases hb : bigValue payload * (G ^ d * G) < (lo * G + w * (G - j)) * 2 ^ payload.length
  · have hb' : ¬ ((lo * G + w * (G - j)) * 2 ^ payload.length ≤ bigValue payload * (G ^ d * G)) :=
      by omega
    simp [decStepFn, wordValue_bits, pow_succ, hb, intervalStep]
  · have hb' : (lo * G + w * (G - j)) * 2 ^ payload.length ≤ bigValue payload * (G ^ d * G) :=
      by omega
    simp [decStepFn, wordValue_bits, pow_succ, hb, intervalStep]

/-- On unary registers `n`, `a`, `P`, `sh` and the count `c`, `fRound` outputs the binary
rounded count `roundedCountExact (codingParams n a) sh c`. -/
theorem fRound_eval (v : Fin 5 → Word) (n a P sh c : ℕ) (h0 : v 0 = List.replicate n false)
    (h1 : v 1 = List.replicate a false) (h2 : v 2 = List.replicate P false)
    (h3 : v 3 = List.replicate sh false) (h4 : v 4 = List.replicate c true) (hn : 0 < n)
    (ha : 2 ≤ a) (haP : a ≤ Nat.log2 P) :
    fRound v = (roundedCountExact (codingParams n a) sh c).bits := by
  simp [fRound, decRoundFn, h0, h1, h2, h3, h4, binCount_rep, wordValue_bits, hn, ha, haP]

/-- The rounded count never exceeds the denominator `G` when `2 ≤ G`. -/
theorem roundedCountExact_le (p : CodingParams) (s c : ℕ) (hG : 2 ≤ p.G) :
    roundedCountExact p s c ≤ p.G := by
  unfold roundedCountExact
  omega


/-! ## One round -/

/-- The Cobham calls of a round. -/
structure RoundCalls (fb K : ℕ) where
  /-- computes the rounded count in binary from the unary count of true samples, into
  register 23 -/
  cJ : CallFrag fRound ![7, 8, 4, 9, 22] 23 fb K
  /-- performs the decoding step on `G`, the rounded count, the payload, `lo`, `width`, the
  scale and the decoded prefix, into register 24 -/
  cST : CallFrag decStepFn ![11, 23, 10, 14, 15, 16, 17] 24 fb K
  /-- extracts the new decoded prefix from the step result into register 17 -/
  cVD : CallFrag fFst ![24] 17 fb K
  /-- extracts the new `lo` from the step result into register 14 -/
  cLO : CallFrag fSndFst ![24] 14 fb K
  /-- extracts the new `width` from the step result into register 15 -/
  cWD : CallFrag fSndSndFst ![24] 15 fb K
  /-- extracts the new scale `G^depth` from the step result into register 16 -/
  cSC : CallFrag fSndSndSnd ![24] 16 fb K

/-- One round: `S` samples, the rounded count, one decoding step, cleanup. -/
def Frag.round (V : StreamMachine) {fb K : ℕ} (C : RoundCalls fb K) : Frag :=
  Frag.copy 12 19 28 ;; Frag.forPop 19 (Frag.sample V) Frag.empty ;; C.cJ.F ;; C.cST.F ;;
    C.cVD.F ;; C.cLO.F ;; C.cWD.F ;; C.cSC.F ;; Frag.clear 22 ;; Frag.clear 23 ;; Frag.clear 24

/-- Bound for one round when all sizes are at most `NB`. -/
def roundBound {fb K : ℕ} (C : RoundCalls fb K) (W NB : ℕ) : ℕ :=
  (5 * NB + 2) + (NB * (sampleBound W NB NB NB + 2) + 1) + C.cJ.A * (6 * NB) ^ C.cJ.e +
    C.cST.A * (8 * NB) ^ C.cST.e + C.cVD.A * (9 * NB) ^ C.cVD.e + C.cLO.A * (9 * NB) ^ C.cLO.e +
    C.cWD.A * (9 * NB) ^ C.cWD.e + C.cSC.A * (9 * NB) ^ C.cSC.e + (NB + 1) + (NB + 1) +
    (8 * NB + 7)

/-- Registers during a round. -/
def DR.rnd (R : DR) (cnt jb stp vd lo wd sc : Word) : DR :=
  { R with sn := [], cnt := cnt, jb := jb, stp := stp, vd := vd, lo := lo, wd := wd, sc := sc }

/-- `sampleBound` is monotone in all three size parameters. -/
theorem sampleBound_mono {W a b sz a' b' sz' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : sz ≤ sz') :
    sampleBound W a b sz ≤ sampleBound W a' b' sz' := by
  unfold sampleBound
  have : (7 + 2 * W) * (b + 1) ≤ (7 + 2 * W) * (b' + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- One round `Frag.round` realizes `dRound`: from the registers of a decoder state it updates
`lo`, `width`, `G ^ depth`, the decoded prefix and the cursor as `dRound` does, within
`roundBound` steps. -/
theorem round_fr (V : StreamMachine) {fb K : ℕ} (C : RoundCalls fb K) (E : ℕ)
    (hE : 2 * V.workTapes ≤ E) (hfb : 29 ≤ fb) (hK : fb + K ≤ 29 + E) (s : StreamInputs)
    (R : DR) (pc ac : ℕ) (o : Word) (n a sh b P NB : ℕ) (payload : Word)
    (lo w d cur : ℕ)
    (hn : 0 < n) (ha : 2 ≤ a) (haP : a ≤ Nat.log2 P)
    (hun : R.un = List.replicate n false) (hua : R.ua = List.replicate a false)
    (hpad : R.pad = List.replicate P false) (hush : R.ush = List.replicate sh false)
    (hpay : R.pay = payload) (hgb : R.gb = (codingParams n a).G.bits)
    (hus : R.us = List.replicate (codingParams n a).S false)
    (hua1 : R.ua1 = List.replicate (a - 1) false)
    (hlo : R.lo = lo.bits) (hwd : R.wd = w.bits)
    (hsc : R.sc = ((codingParams n a).G ^ d).bits)
    (hsn : R.sn = []) (hcnt : R.cnt = []) (hjb : R.jb = []) (hstp : R.stp = [])
    (hcc : R.cc = []) (hany : R.anyc = []) (hpr : R.pr = []) (had : R.ad = []) (hout : R.out = [])
    (htmp : R.tmp = [])
    (hV : ∀ r : Bits b, ∃ v, (streamInterface V).rEval b R.prog (R.adv ++ R.vd) r = some v)
    (h16 : 16 ≤ NB) (hS : (codingParams n a).S ≤ NB) (hnN : n ≤ NB) (haN : a ≤ NB) (hPN : P ≤ NB)
    (hshN : sh ≤ NB) (hbN : b ≤ NB) (hpayN : payload.length ≤ NB)
    (hsz : R.prog.length + R.adv.length + R.vd.length + 1 ≤ NB)
    (hGd : ((codingParams n a).G ^ (d + 1)).bits.length ≤ NB)
    (hinv : lo + w ≤ (codingParams n a).G ^ d)
    (hG2 : 2 ≤ (codingParams n a).G) :
    FR (Frag.round V C) s ⟨R.regs E, pc, ac, cur, o⟩
      ⟨{ R with lo := (dRound V R.prog R.adv s.coins n a sh payload.length payload
                  (⟨lo, w, d⟩, R.vd, cur)).1.lo.bits,
                wd := (dRound V R.prog R.adv s.coins n a sh payload.length payload
                  (⟨lo, w, d⟩, R.vd, cur)).1.width.bits,
                sc := ((codingParams n a).G ^ (dRound V R.prog R.adv s.coins n a sh payload.length
                  payload (⟨lo, w, d⟩, R.vd, cur)).1.depth).bits,
                vd := (dRound V R.prog R.adv s.coins n a sh payload.length payload
                  (⟨lo, w, d⟩, R.vd, cur)).2.1 }.regs E,
        pc, ac, (dRound V R.prog R.adv s.coins n a sh payload.length payload
          (⟨lo, w, d⟩, R.vd, cur)).2.2, o⟩
      (roundBound C V.workTapes NB) := by
  -- the values of the round
  generalize hGdef : (codingParams n a).G = G at hgb hsc hGd hinv hG2
  generalize hSdef : (codingParams n a).S = S at hus hS
  set D := drawAcc V R.prog R.adv s.coins a R.vd cur S with hD
  have hD1 : D.1 ≤ S := drawAcc_fst_le _ _ _ _ _ _ _ _
  set j := roundedCountExact (codingParams n a) sh D.1 with hj
  have hjG : j ≤ G := by rw [hj, ← hGdef]; exact roundedCountExact_le _ _ _ (by omega)
  set bit := decide (¬ (bigValue payload * G ^ (d + 1) < (lo * G + w * (G - j)) *
    2 ^ payload.length)) with hbit
  set st' := intervalStep G j bit ⟨lo, w, d⟩ with hst'
  have hround : dRound V R.prog R.adv s.coins n a sh payload.length payload
      (⟨lo, w, d⟩, R.vd, cur) =
      (st', R.vd ++ [bit], D.2) := by
    rw [hst', hbit, hj, hD, ← hGdef, ← hSdef]; rfl
  rw [hround]
  -- size facts
  have hG1 : 1 ≤ G := by omega
  have hGle : ∀ x, x ≤ G ^ (d + 1) → x.bits.length ≤ NB := fun x hx =>
    (bits_length_mono hx).trans hGd
  have hGd1 : G ^ d ≤ G ^ (d + 1) := Nat.pow_le_pow_right hG1 (by omega)
  have hGG : G ≤ G ^ (d + 1) := by
    calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ (d + 1) := Nat.pow_le_pow_right hG1 (by omega)
  have hinv' := intervalStep_inv G j bit ⟨lo, w, d⟩ hjG hinv
  rw [← hst'] at hinv'
  have hdep : st'.depth = d + 1 := by rw [hst']; exact intervalStep_depth _ _ _ _
  rw [hdep] at hinv'
  have sGb : G.bits.length ≤ NB := hGle G hGG
  have sj : j.bits.length ≤ NB := hGle j (by omega)
  have slo : lo.bits.length ≤ NB := hGle lo (by omega)
  have sw : w.bits.length ≤ NB := hGle w (by omega)
  have sGd : (G ^ d).bits.length ≤ NB := hGle _ hGd1
  have slo' : st'.lo.bits.length ≤ NB := hGle _ (by omega)
  have sw' : st'.width.bits.length ≤ NB := hGle _ (by omega)
  have sGd' : (G ^ st'.depth).bits.length ≤ NB := by rw [hdep]; exact hGd
  -- the step result
  set STP := Complexity.pair (R.vd ++ [bit]) (Complexity.pair st'.lo.bits
    (Complexity.pair st'.width.bits (G ^ st'.depth).bits)) with hSTP
  have sSTP : STP.length ≤ 7 * NB + 6 := by
    simp only [hSTP, Complexity.pair_length, List.length_append, List.length_singleton]
    omega
  -- step 1: copy the sample counter
  have r1 := FR.copy (s := s) (d := ⟨R.regs E, pc, ac, cur, o⟩)
    (d' := ⟨{ R with sn := List.replicate S false }.regs E, pc, ac, cur, o⟩) (src := 12) (dst := 19)
    (tmp := 28) (by decide) (by decide) (by decide) (DR.lt_len _ _ _ (by decide))
    (DR.lt_len _ _ _ (by decide)) (DR.lt_len _ _ _ (by decide)) (by simp [htmp])
    (by simp [hus, hsn])
  have r1' := r1.mono (B' := 5 * NB + 2) (by simp [hus]; omega)
  -- step 2: the samples
  have r2 := sampleLoop_fr V E hE s { R with sn := List.replicate S false } pc ac cur o a b S ha rfl
    hcnt hua1 hcc hany hpr had hout htmp hV
  have r2' := (r2.of_eq (d₂ := ⟨{ R with sn := [], cnt := List.replicate D.1 true }.regs E, pc, ac,
      D.2, o⟩) rfl).mono (B' := NB * (sampleBound V.workTapes NB NB NB + 2) + 1) (by
    have := sampleBound_mono (W := V.workTapes) (show a ≤ NB from haN) (show b ≤ NB from hbN)
      (show R.prog.length + R.adv.length + R.vd.length ≤ NB by omega)
    have := Nat.mul_le_mul hS (Nat.add_le_add_right this 2)
    simpa using this)
  -- step 3: the rounded count
  have r3 := C.cJ.fr s (R.rnd (List.replicate D.1 true) R.jb R.stp R.vd R.lo R.wd R.sc) E pc ac
    D.2 o hfb hK
    (d' := ⟨(R.rnd (List.replicate D.1 true) j.bits R.stp R.vd R.lo R.wd R.sc).regs E, pc, ac,
      D.2, o⟩)
    (by
      apply data_eq _ rfl
      rw [fRound_eval _ n a P sh D.1 (by simp [DR.rnd, hun]) (by simp [DR.rnd, hua])
        (by simp [DR.rnd, hpad]) (by simp [DR.rnd, hush]) (by simp [DR.rnd]) hn ha haP, ← hj]
      simp [DR.rnd])
  have r3' := r3.mono (B' := C.cJ.A * (6 * NB) ^ C.cJ.e) (by
    apply callCost_le
    simp [Fin.sum_univ_five, DR.rnd, hun, hua, hpad, hush, hjb]
    omega)
  -- step 4: the decoding step
  have hargs : (fun i => ((R.rnd (List.replicate D.1 true) j.bits R.stp R.vd R.lo R.wd R.sc).regs
      E).getD (![11, 23, 10, 14, 15, 16, 17] i) []) =
      ![G.bits, j.bits, payload, lo.bits, w.bits, (G ^ d).bits, R.vd] := by
    funext i
    fin_cases i <;> simp [DR.rnd, hgb, hpay, hlo, hwd, hsc]
  have r4 := C.cST.fr s (R.rnd (List.replicate D.1 true) j.bits R.stp R.vd R.lo R.wd R.sc) E pc ac
    D.2 o hfb hK
    (d' := ⟨(R.rnd (List.replicate D.1 true) j.bits STP R.vd R.lo R.wd R.sc).regs E, pc, ac,
      D.2, o⟩)
    (by
      apply data_eq _ rfl
      rw [hargs, decStepFn_eval]
      simp [DR.rnd, hSTP, hst', hbit])
  have r4' := r4.mono (B' := C.cST.A * (8 * NB) ^ C.cST.e) (by
    apply callCost_le
    have hargs' : ∀ i, ((R.rnd (List.replicate D.1 true) j.bits R.stp R.vd R.lo R.wd R.sc).regs
        E).getD (![11, 23, 10, 14, 15, 16, 17] i) [] =
        ![G.bits, j.bits, payload, lo.bits, w.bits, (G ^ d).bits, R.vd] i :=
      fun i => congrFun hargs i
    simp only [hargs']
    simp [Fin.sum_univ_seven, DR.rnd, hstp]
    omega)
  -- steps 5-8: unpack the step result
  have r5 := C.cVD.fr s (R.rnd (List.replicate D.1 true) j.bits STP R.vd R.lo R.wd R.sc) E pc ac D.2
    o hfb hK
    (d' := ⟨(R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) R.lo R.wd R.sc).regs E, pc,
      ac, D.2, o⟩)
    (by apply data_eq _ rfl; simp [DR.rnd, fFst, hSTP])
  have r5' := r5.mono (B' := C.cVD.A * (9 * NB) ^ C.cVD.e) (by
    apply callCost_le; simp [DR.rnd]; omega)
  have r6 := C.cLO.fr s (R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) R.lo R.wd R.sc)
    E pc ac D.2 o hfb hK
    (d' := ⟨(R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) st'.lo.bits R.wd R.sc).regs
      E, pc, ac, D.2, o⟩)
    (by apply data_eq _ rfl; simp [DR.rnd, fSndFst, hSTP])
  have r6' := r6.mono (B' := C.cLO.A * (9 * NB) ^ C.cLO.e) (by
    apply callCost_le; simp [DR.rnd, hlo]; omega)
  have r7 := C.cWD.fr s (R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) st'.lo.bits R.wd
    R.sc) E pc ac D.2 o hfb hK
    (d' := ⟨(R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      R.sc).regs E, pc, ac, D.2, o⟩)
    (by apply data_eq _ rfl; simp [DR.rnd, fSndSndFst, hSTP])
  have r7' := r7.mono (B' := C.cWD.A * (9 * NB) ^ C.cWD.e) (by
    apply callCost_le; simp [DR.rnd, hwd]; omega)
  have r8 := C.cSC.fr s (R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) st'.lo.bits
    st'.width.bits R.sc) E pc ac D.2 o hfb hK
    (d' := ⟨(R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩)
    (by apply data_eq _ rfl; simp [DR.rnd, fSndSndSnd, hSTP])
  have r8' := r8.mono (B' := C.cSC.A * (9 * NB) ^ C.cSC.e) (by
    apply callCost_le; simp [DR.rnd, hsc]; omega)
  -- steps 9-11: cleanup
  have r9 := FR.clear (s := s)
    (d := ⟨(R.rnd (List.replicate D.1 true) j.bits STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩)
    (d' := ⟨(R.rnd [] j.bits STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩) 22 (by simp [DR.rnd])
  have r9' := r9.mono (B' := NB + 1) (by simp [DR.rnd]; omega)
  have r10 := FR.clear (s := s)
    (d := ⟨(R.rnd [] j.bits STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩)
    (d' := ⟨(R.rnd [] [] STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩) 23 (by simp [DR.rnd])
  have r10' := r10.mono (B' := NB + 1) (by simp [DR.rnd]; omega)
  have r11 := FR.clear (s := s)
    (d := ⟨(R.rnd [] [] STP (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩)
    (d' := ⟨(R.rnd [] [] [] (R.vd ++ [bit]) st'.lo.bits st'.width.bits
      (G ^ st'.depth).bits).regs E, pc, ac, D.2, o⟩) 24 (by simp [DR.rnd])
  have r11' := r11.mono (B' := 8 * NB + 7) (by simp [DR.rnd]; omega)
  have r2'' := r2'.of_eq (d₂ := ⟨(R.rnd (List.replicate D.1 true) R.jb R.stp R.vd R.lo R.wd
    R.sc).regs E, pc, ac, D.2, o⟩) (by apply data_eq _ rfl; rfl)
  have hall := r1'.seq (r2''.seq (r3'.seq (r4'.seq (r5'.seq (r6'.seq (r7'.seq (r8'.seq
    (r9'.seq (r10'.seq r11')))))))))
  refine (hall.of_eq ?_).mono ?_
  · apply data_eq _ rfl
    congr 1
    ext <;> simp [DR.rnd, hsn, hcnt, hjb, hstp]
  · unfold roundBound
    omega

end RM
end HiraharaNanashima
