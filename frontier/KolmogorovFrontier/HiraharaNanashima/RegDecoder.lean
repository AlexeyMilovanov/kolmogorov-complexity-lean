/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegDecoderBound

/-!
# The arithmetic-coding decoder as a register machine

`rm_decoder_demand_machine` states that the arithmetic-coding decoder is realised by a
stream machine running in time polynomial in the padded input, relative to the
polynomial-time computability of the parsing, coding-parameter and interval-step functions,
which are taken as hypotheses.

The register machine is `Frag.decoder` (RegDecoderMain.lean): it reads the program stream
`encodeWord L ++ code` and the advice, parses the code with doubling pads, and for an
arithmetic code runs `m` rounds of `S` samples each (a sample reads `a` coins and possibly
simulates `V` with real coins on demand), followed by one decoding step on binary registers.
Correctness of the phases: `sample_fr`, `round_fr`, `rounds_fr`, `decoder_lit_fr`,
`decoder_tag_fr`; the polynomial bound: `totalB_poly`.
-/

public section

namespace HiraharaNanashima
namespace RM

/-- Given polynomial-time computability of the parsing, coding-parameter, rounding and
arithmetic-interval-step functions, the reference decoder `eval` of a constructed code is
simulated by a stream machine `decoder` that halts with the same output within
`A * (padded input length + 1) ^ k` steps, whenever the simulated machine `V` halts on all
short inputs. -/
theorem rm_decoder_demand_machine (V : StreamMachine)
    -- parse `encodeWord x ++ rest`
    (h_parse : (fun w : Word => match parseWord w with
      | none => []
      | some (x, rest) => true :: Complexity.pair x rest) ∈ Complexity.FP)
    -- parse the code with numeric pads (unary fields)
    (h_front : Complexity.Cobham.FPn (fun v : Fin 3 → Word =>
      match parseCodeWithPads (v 1).length (v 2).length (v 0) with
      | none => []
      | some (tag,m,n,a,s,_,payload) =>
        if tag && (n > (v 1).length || 2^a > (v 2).length) then []
        else if tag then
          true :: Complexity.Cobham.encodeVec
            ![List.replicate m false,List.replicate n false,
              List.replicate a false,List.replicate s false,payload]
        else false :: payload))
    -- the base G in binary
    (h_base : Complexity.Cobham.FPn (fun v : Fin 4 → Word =>
      if 0 < (v 1).length ∧ 2 ≤ (v 2).length ∧
          (v 2).length ≤ Nat.log2 (v 3).length ∧ (v 0).length ≤ (v 1).length then
        true :: (codingParams (v 1).length (v 2).length).G.bits
      else false :: (2 : ℕ).bits))
    -- the number S of samples per round, in unary
    (h_ruler : Complexity.Cobham (fun v : Fin 3 → Word =>
      if 0 < (v 0).length ∧ 2 ≤ (v 1).length ∧ (v 1).length ≤ Nat.log2 (v 2).length then
        true :: List.replicate (codingParams (v 0).length (v 1).length).S false
      else []))
    -- unary to binary
    (h_count : Complexity.Cobham (fun v : Fin 1 → Word => ((v 0).length + 1).bits))
    -- rounding of an empirical count
    (h_round : Complexity.Cobham.FPn (fun v : Fin 5 → Word =>
      let n := (v 0).length
      let a := (v 1).length
      if 0 < n ∧ 2 ≤ a ∧ a ≤ Nat.log2 (v 2).length then
        (roundedCountExact (codingParams n a) (v 3).length (wordValue (v 4))).bits
      else (1 : ℕ).bits))
    -- one arithmetic-decoding step
    (h_step : Complexity.Cobham.FPn (fun v : Fin 7 → Word =>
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
            scale.bits)))) :
    ∃ eval : Word → Word → Word → (ℕ → Bool) → Word,
      (∀ program code z coins, eval program code z coins =
        match parseCode code with
        | none => []
        | some (tag,m,n,a,s,k,payload) =>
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
  classical
  -- Cobham membership of the call functions
  obtain ⟨KL, hKL⟩ := exists_callFrag (cob_fParseL h_parse)
  obtain ⟨KC, hKC⟩ := exists_callFrag (cob_fParseC h_parse)
  obtain ⟨KT, hKT⟩ := exists_callFrag (cob_fTest h_front)
  obtain ⟨KD, hKD⟩ := exists_callFrag cob_fDbl
  obtain ⟨KM, hKM⟩ := exists_callFrag cob_fExM
  obtain ⟨KN, hKN⟩ := exists_callFrag cob_fExN
  obtain ⟨KA, hKA⟩ := exists_callFrag cob_fExA
  obtain ⟨KS, hKS⟩ := exists_callFrag cob_fExS
  obtain ⟨KP, hKP⟩ := exists_callFrag cob_fExP
  obtain ⟨KG, hKG⟩ := exists_callFrag (cob_fBase h_base)
  obtain ⟨KU, hKU⟩ := exists_callFrag (cob_fRuler h_ruler)
  obtain ⟨KA1, hKA1⟩ := exists_callFrag cob_fTail
  obtain ⟨KJ, hKJ⟩ := exists_callFrag (cob_fRound h_round h_count)
  obtain ⟨KST, hKST⟩ := exists_callFrag (cob_fStep h_step)
  obtain ⟨KVD, hKVD⟩ := exists_callFrag cob_fFst
  obtain ⟨KLO, hKLO⟩ := exists_callFrag cob_fSndFst
  obtain ⟨KWD, hKWD⟩ := exists_callFrag cob_fSndSndFst
  obtain ⟨KSC, hKSC⟩ := exists_callFrag cob_fSndSndSnd
  -- the register file: 29 named registers, the simulator tapes, the scratch frame
  set K := KL + KC + KT + KD + KM + KN + KA + KS + KP + KG + KU + KA1 + KJ + KST + KVD + KLO +
    KWD + KSC with hKdef
  set fb := 29 + 2 * V.workTapes with hfbdef
  set E := 2 * V.workTapes + K with hEdef
  have hfb : 29 ≤ fb := by omega
  have hK : fb + K ≤ 29 + E := by omega
  have hE : 2 * V.workTapes ≤ E := by omega
  have ha1 : ∀ i : Fin 1, (![0] : Fin 1 → ℕ) i < fb := by intro i; fin_cases i; simp; omega
  obtain ⟨fL⟩ := hKL ![0] 2 fb ha1 (by omega)
  obtain ⟨fC⟩ := hKC ![0] 3 fb ha1 (by omega)
  obtain ⟨fT⟩ := hKT ![3, 4, 4] 5 fb (by intro i; fin_cases i <;> simp <;> omega) (by omega)
  obtain ⟨fD⟩ := hKD ![4] 4 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fM⟩ := hKM ![5] 6 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fN⟩ := hKN ![5] 7 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fA⟩ := hKA ![5] 8 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fS⟩ := hKS ![5] 9 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fP⟩ := hKP ![5] 10 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fG⟩ := hKG ![6, 7, 8, 4] 11 fb (by intro i; fin_cases i <;> simp <;> omega) (by omega)
  obtain ⟨fU⟩ := hKU ![7, 8, 4] 12 fb (by intro i; fin_cases i <;> simp <;> omega) (by omega)
  obtain ⟨fA1⟩ := hKA1 ![8] 13 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fJ⟩ := hKJ ![7, 8, 4, 9, 22] 23 fb (by intro i; fin_cases i <;> simp <;> omega) (by omega)
  obtain ⟨fST⟩ := hKST ![11, 23, 10, 14, 15, 16, 17] 24 fb
    (by intro i; fin_cases i <;> simp <;> omega) (by omega)
  obtain ⟨fVD⟩ := hKVD ![24] 17 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fLO⟩ := hKLO ![24] 14 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fWD⟩ := hKWD ![24] 15 fb (by intro i; fin_cases i; simp; omega) (by omega)
  obtain ⟨fSC⟩ := hKSC ![24] 16 fb (by intro i; fin_cases i; simp; omega) (by omega)
  let SC : SetupCalls fb K := ⟨fL.weaken (by omega), fC.weaken (by omega), fT.weaken (by omega),
    fD.weaken (by omega), fM.weaken (by omega), fN.weaken (by omega), fA.weaken (by omega),
    fS.weaken (by omega), fP.weaken (by omega), fG.weaken (by omega), fU.weaken (by omega),
    fA1.weaken (by omega)⟩
  let RC : RoundCalls fb K := ⟨fJ.weaken (by omega), fST.weaken (by omega),
    fVD.weaken (by omega), fLO.weaken (by omega), fWD.weaken (by omega), fSC.weaken (by omega)⟩
  -- the polynomial bound
  obtain ⟨A0, d0, hA0⟩ := totalB_poly SC RC V.workTapes
  refine ⟨evalD V, fun _ _ _ _ => rfl, compile (Frag.decoder V SC RC).program 0 (29 + E),
    8 * (A0 + 1), d0 + 1, by positivity, by omega, ?_⟩
  intro program code z n a b hn ha hcode hV coins
  set T := (decoderPaddedInput program code z (List.replicate (n*(codingParams n a).S*(a+b)) false)
    n (2^a) b).length + 1 with hTdef
  obtain ⟨hWT, hzT, hcT, hpT, hnT, haT, hbT, hnSab⟩ :=
    padded_facts program code z n a b (codingParams n a).S
  rw [← hTdef] at hWT hzT hcT hpT hnT haT hbT hnSab
  have hT1 : 1 ≤ T := by omega
  obtain ⟨hG4, hGS, hMS⟩ := codingParams_facts n a
  have hS1 : (codingParams n a).S ≤ T := by
    have h1 : (codingParams n a).S ≤ n * (codingParams n a).S := Nat.le_mul_of_pos_left _ hn
    have h2 : n * (codingParams n a).S ≤ n * (codingParams n a).S * (a + b) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hnS : n * (codingParams n a).S ≤ T := by
    have h2 : n * (codingParams n a).S ≤ n * (codingParams n a).S * (a + b) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have haT' : a ≤ T := (Nat.lt_two_pow_self).le.trans haT
  -- the decoder run as a fragment
  obtain ⟨dF, B, hout, hfr, hB⟩ : ∃ (dF : Data) (B : ℕ), dF.output = evalD V program code z coins ∧
      FR (Frag.decoder V SC RC) ⟨fun i => (gamma program.length ++ program ++ code)[i]?, z, coins⟩
        ⟨DR.empty.regs E, 0, 0, 0, []⟩ dF B ∧ B ≤ totalB SC RC V.workTapes T := by
    rcases hcode with ⟨m, w, hm, hw, rfl⟩ | ⟨m, s', k, payload, hm, hs', hk, hpl, rfl⟩
    · refine ⟨_, _, ?_, decoder_lit_fr V SC RC E hfb hK program z coins m w hw, ?_⟩
      · exact (evalD_lit V program _ z coins m w (parseCode_lit m w hw)).symm
      · exact lit_bound_le SC RC V.workTapes T _ _ _ _ hWT hzT hcT (by omega) hT1
    · have hsS : s' ≤ T := by omega
      have hj₀ := Nat.find_spec (exists_pad n a)
      have hj₀P := pad_le n a hn
      have hj₀lt : Nat.find (exists_pad n a) < 2 ^ Nat.find (exists_pad n a) := Nat.lt_two_pow_self
      obtain ⟨dF, hdF, hfr⟩ := decoder_tag_fr V SC RC E hE hfb hK program z _ coins m n a s' k b
        (16 * T) payload rfl hm hs' hk hpl hn ha hV (Nat.find (exists_pad n a))
        (fun i hi => Nat.find_min (exists_pad n a) hi) hj₀ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun i hi => by
          have e1 := bits_length_pow (codingParams n a).G (i + 1) (by omega)
          have e2 := bits_length_le_self (codingParams n a).G
          have e3 : (i + 1) * ((codingParams n a).G.bits.length) ≤ n * (codingParams n a).G :=
            Nat.mul_le_mul (by omega) e2
          have e4 : n * (codingParams n a).G ≤ n * (codingParams n a).S := Nat.mul_le_mul_left _ hGS
          omega) (by omega)
      refine ⟨dF, _, ?_, hfr, ?_⟩
      · rw [hdF, evalD_tag V program _ z coins m n a s' k payload
          (parseCode_tag m n a s' k payload hm ha hs' hk hpl)]
        rfl
      · exact tag_bound_le SC RC V.workTapes T _ _ _ _ _ m n a _ hWT hzT hcT (by omega) (by omega)
          (encodeVec_five_length_le m n a s' payload T (by omega) hnT haT' hsS (by omega) hT1)
          (by omega) hnT haT' (by omega)
  -- the register machine run
  set F := Frag.decoder V SC RC with hF
  have hP : Placed F.program 0 (F.code 0) := by
    intro i hi
    simp only [Frag.program, Nat.zero_add]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hA := hfr F.program 0 hP
  have hhalt : F.program[0 + F.len]? = some .halt := by simp [Frag.program, F.len_eq]
  have hB2 := reach_ins (s := ⟨fun i => (gamma program.length ++ program ++ code)[i]?, z, coins⟩)
    (x := dF.at (0 + F.len)) rfl rfl hhalt
  obtain ⟨t, ht, hrun⟩ := hA.trans hB2
  have hinit : RM.init 0 (29 + E) = (⟨DR.empty.regs E, 0, 0, 0, []⟩ : Data).at 0 := by
    simp only [RM.init, Data.at, DR.empty_regs]
  rw [← hinit] at hrun
  have hstop : (RM.run F.program ⟨fun i => (gamma program.length ++ program ++ code)[i]?, z, coins⟩
      t (RM.init 0 (29 + E))).stopped = true := by
    rw [hrun]; simp [stepIns]
  obtain ⟨k, hk, hall⟩ := compile_correct F.program 0 (29 + E)
    ⟨fun i => (gamma program.length ++ program ++ code)[i]?, z, coins⟩ false t hstop
  have hrep := hall k le_rfl
  refine ⟨k, ?_, hrep.2.2.2.2.2.1.trans hstop, ?_⟩
  · have hA0T : totalB SC RC V.workTapes T ≤ A0 * T ^ d0 := hA0 _
    have hpow : T ^ d0 ≤ T ^ (d0 + 1) := Nat.pow_le_pow_right hT1 (by omega)
    have hpow1 : 1 ≤ T ^ (d0 + 1) := Nat.one_le_pow _ _ hT1
    have h1 : A0 * T ^ d0 ≤ A0 * T ^ (d0 + 1) := Nat.mul_le_mul_left _ hpow
    calc k ≤ 8 * t := hk
      _ ≤ 8 * (A0 * T ^ (d0 + 1) + T ^ (d0 + 1)) := by omega
      _ = 8 * (A0 + 1) * T ^ (d0 + 1) := by ring
  · rw [hrep.2.2.2.2.1, hrun]
    simp [stepIns, Data.at, hout]


end RM
end HiraharaNanashima
