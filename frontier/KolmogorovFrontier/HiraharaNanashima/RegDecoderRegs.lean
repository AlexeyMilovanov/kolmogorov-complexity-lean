/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegDecoderFacts

/-!
# The register file of the decoder machine

29 named registers followed by `E` registers that are empty outside the simulation
(the simulator work tapes and the scratch frame of the Cobham calls).
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- The named registers of the decoder. -/
@[ext] structure DR where
  /-- register 0: program stream (`encodeWord L ++ code`) -/
  inp : Word
  /-- register 1: advice `z` -/
  adv : Word
  /-- register 2: program `L` of the simulated machine -/
  prog : Word
  /-- register 3: the code -/
  code : Word
  /-- register 4: pad word `X` -/
  pad : Word
  /-- register 5: flag / parsed front -/
  fl : Word
  /-- register 6: unary `m` -/
  um : Word
  /-- register 7: unary `n` -/
  un : Word
  /-- register 8: unary `a` -/
  ua : Word
  /-- register 9: unary shift `s` -/
  ush : Word
  /-- register 10: payload -/
  pay : Word
  /-- register 11: `G` in binary -/
  gb : Word
  /-- register 12: unary sample count `S` -/
  us : Word
  /-- register 13: unary `a-1` -/
  ua1 : Word
  /-- register 14: `lo` in binary -/
  lo : Word
  /-- register 15: `width` in binary -/
  wd : Word
  /-- register 16: `G^depth` in binary -/
  sc : Word
  /-- register 17: decoded prefix -/
  vd : Word
  /-- register 18: round counter -/
  rd : Word
  /-- register 19: sample counter -/
  sn : Word
  /-- register 20: coin counter (also the simulator fuel register) -/
  cc : Word
  /-- register 21: true coins seen -/
  anyc : Word
  /-- register 22: unary count of true samples -/
  cnt : Word
  /-- register 23: rounded count in binary -/
  jb : Word
  /-- register 24: result of the decoding step -/
  stp : Word
  /-- register 25: simulator program -/
  pr : Word
  /-- register 26: simulator advice -/
  ad : Word
  /-- register 27: simulator output (reversed) -/
  out : Word
  /-- register 28: scratch register for copies -/
  tmp : Word

/-- The register file: named registers, then `E` empty registers. -/
def DR.regs (R : DR) (E : ℕ) : List Word :=
  [R.inp, R.adv, R.prog, R.code, R.pad, R.fl, R.um, R.un, R.ua, R.ush, R.pay, R.gb, R.us,
    R.ua1, R.lo, R.wd, R.sc, R.vd, R.rd, R.sn, R.cc, R.anyc, R.cnt, R.jb, R.stp, R.pr, R.ad,
    R.out, R.tmp] ++ List.replicate E []

/-- All registers empty. -/
def DR.empty : DR :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], []⟩

/-- The register file has the 29 named registers plus the `E` empty ones. -/
@[simp] theorem DR.regs_length (R : DR) (E : ℕ) : (R.regs E).length = 29 + E := by
  simp [DR.regs]; omega

/-- Register 0 of the register file is `inp`. -/
@[simp] theorem DR.getD_inp (R : DR) (E : ℕ) : (R.regs E).getD 0 [] = R.inp := rfl
/-- Register 1 of the register file is `adv`. -/
@[simp] theorem DR.getD_adv (R : DR) (E : ℕ) : (R.regs E).getD 1 [] = R.adv := rfl
/-- Register 2 of the register file is `prog`. -/
@[simp] theorem DR.getD_prog (R : DR) (E : ℕ) : (R.regs E).getD 2 [] = R.prog := rfl
/-- Register 3 of the register file is `code`. -/
@[simp] theorem DR.getD_code (R : DR) (E : ℕ) : (R.regs E).getD 3 [] = R.code := rfl
/-- Register 4 of the register file is `pad`. -/
@[simp] theorem DR.getD_pad (R : DR) (E : ℕ) : (R.regs E).getD 4 [] = R.pad := rfl
/-- Register 5 of the register file is `fl`. -/
@[simp] theorem DR.getD_fl (R : DR) (E : ℕ) : (R.regs E).getD 5 [] = R.fl := rfl
/-- Register 6 of the register file is `um`. -/
@[simp] theorem DR.getD_um (R : DR) (E : ℕ) : (R.regs E).getD 6 [] = R.um := rfl
/-- Register 7 of the register file is `un`. -/
@[simp] theorem DR.getD_un (R : DR) (E : ℕ) : (R.regs E).getD 7 [] = R.un := rfl
/-- Register 8 of the register file is `ua`. -/
@[simp] theorem DR.getD_ua (R : DR) (E : ℕ) : (R.regs E).getD 8 [] = R.ua := rfl
/-- Register 9 of the register file is `ush`. -/
@[simp] theorem DR.getD_ush (R : DR) (E : ℕ) : (R.regs E).getD 9 [] = R.ush := rfl
/-- Register 10 of the register file is `pay`. -/
@[simp] theorem DR.getD_pay (R : DR) (E : ℕ) : (R.regs E).getD 10 [] = R.pay := rfl
/-- Register 11 of the register file is `gb`. -/
@[simp] theorem DR.getD_gb (R : DR) (E : ℕ) : (R.regs E).getD 11 [] = R.gb := rfl
/-- Register 12 of the register file is `us`. -/
@[simp] theorem DR.getD_us (R : DR) (E : ℕ) : (R.regs E).getD 12 [] = R.us := rfl
/-- Register 13 of the register file is `ua1`. -/
@[simp] theorem DR.getD_ua1 (R : DR) (E : ℕ) : (R.regs E).getD 13 [] = R.ua1 := rfl
/-- Register 14 of the register file is `lo`. -/
@[simp] theorem DR.getD_lo (R : DR) (E : ℕ) : (R.regs E).getD 14 [] = R.lo := rfl
/-- Register 15 of the register file is `wd`. -/
@[simp] theorem DR.getD_wd (R : DR) (E : ℕ) : (R.regs E).getD 15 [] = R.wd := rfl
/-- Register 16 of the register file is `sc`. -/
@[simp] theorem DR.getD_sc (R : DR) (E : ℕ) : (R.regs E).getD 16 [] = R.sc := rfl
/-- Register 17 of the register file is `vd`. -/
@[simp] theorem DR.getD_vd (R : DR) (E : ℕ) : (R.regs E).getD 17 [] = R.vd := rfl
/-- Register 18 of the register file is `rd`. -/
@[simp] theorem DR.getD_rd (R : DR) (E : ℕ) : (R.regs E).getD 18 [] = R.rd := rfl
/-- Register 19 of the register file is `sn`. -/
@[simp] theorem DR.getD_sn (R : DR) (E : ℕ) : (R.regs E).getD 19 [] = R.sn := rfl
/-- Register 20 of the register file is `cc`. -/
@[simp] theorem DR.getD_cc (R : DR) (E : ℕ) : (R.regs E).getD 20 [] = R.cc := rfl
/-- Register 21 of the register file is `anyc`. -/
@[simp] theorem DR.getD_anyc (R : DR) (E : ℕ) : (R.regs E).getD 21 [] = R.anyc := rfl
/-- Register 22 of the register file is `cnt`. -/
@[simp] theorem DR.getD_cnt (R : DR) (E : ℕ) : (R.regs E).getD 22 [] = R.cnt := rfl
/-- Register 23 of the register file is `jb`. -/
@[simp] theorem DR.getD_jb (R : DR) (E : ℕ) : (R.regs E).getD 23 [] = R.jb := rfl
/-- Register 24 of the register file is `stp`. -/
@[simp] theorem DR.getD_stp (R : DR) (E : ℕ) : (R.regs E).getD 24 [] = R.stp := rfl
/-- Register 25 of the register file is `pr`. -/
@[simp] theorem DR.getD_pr (R : DR) (E : ℕ) : (R.regs E).getD 25 [] = R.pr := rfl
/-- Register 26 of the register file is `ad`. -/
@[simp] theorem DR.getD_ad (R : DR) (E : ℕ) : (R.regs E).getD 26 [] = R.ad := rfl
/-- Register 27 of the register file is `out`. -/
@[simp] theorem DR.getD_out (R : DR) (E : ℕ) : (R.regs E).getD 27 [] = R.out := rfl
/-- Register 28 of the register file is `tmp`. -/
@[simp] theorem DR.getD_tmp (R : DR) (E : ℕ) : (R.regs E).getD 28 [] = R.tmp := rfl

/-- Overwriting register 0 of the register file changes exactly the field `inp`. -/
@[simp] theorem DR.set_inp (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 0 w = { R with inp := w }.regs E := rfl
/-- Overwriting register 1 of the register file changes exactly the field `adv`. -/
@[simp] theorem DR.set_adv (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 1 w = { R with adv := w }.regs E := rfl
/-- Overwriting register 2 of the register file changes exactly the field `prog`. -/
@[simp] theorem DR.set_prog (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 2 w = { R with prog := w }.regs E := rfl
/-- Overwriting register 3 of the register file changes exactly the field `code`. -/
@[simp] theorem DR.set_code (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 3 w = { R with code := w }.regs E := rfl
/-- Overwriting register 4 of the register file changes exactly the field `pad`. -/
@[simp] theorem DR.set_pad (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 4 w = { R with pad := w }.regs E := rfl
/-- Overwriting register 5 of the register file changes exactly the field `fl`. -/
@[simp] theorem DR.set_fl (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 5 w = { R with fl := w }.regs E := rfl
/-- Overwriting register 6 of the register file changes exactly the field `um`. -/
@[simp] theorem DR.set_um (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 6 w = { R with um := w }.regs E := rfl
/-- Overwriting register 7 of the register file changes exactly the field `un`. -/
@[simp] theorem DR.set_un (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 7 w = { R with un := w }.regs E := rfl
/-- Overwriting register 8 of the register file changes exactly the field `ua`. -/
@[simp] theorem DR.set_ua (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 8 w = { R with ua := w }.regs E := rfl
/-- Overwriting register 9 of the register file changes exactly the field `ush`. -/
@[simp] theorem DR.set_ush (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 9 w = { R with ush := w }.regs E := rfl
/-- Overwriting register 10 of the register file changes exactly the field `pay`. -/
@[simp] theorem DR.set_pay (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 10 w = { R with pay := w }.regs E := rfl
/-- Overwriting register 11 of the register file changes exactly the field `gb`. -/
@[simp] theorem DR.set_gb (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 11 w = { R with gb := w }.regs E := rfl
/-- Overwriting register 12 of the register file changes exactly the field `us`. -/
@[simp] theorem DR.set_us (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 12 w = { R with us := w }.regs E := rfl
/-- Overwriting register 13 of the register file changes exactly the field `ua1`. -/
@[simp] theorem DR.set_ua1 (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 13 w = { R with ua1 := w }.regs E := rfl
/-- Overwriting register 14 of the register file changes exactly the field `lo`. -/
@[simp] theorem DR.set_lo (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 14 w = { R with lo := w }.regs E := rfl
/-- Overwriting register 15 of the register file changes exactly the field `wd`. -/
@[simp] theorem DR.set_wd (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 15 w = { R with wd := w }.regs E := rfl
/-- Overwriting register 16 of the register file changes exactly the field `sc`. -/
@[simp] theorem DR.set_sc (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 16 w = { R with sc := w }.regs E := rfl
/-- Overwriting register 17 of the register file changes exactly the field `vd`. -/
@[simp] theorem DR.set_vd (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 17 w = { R with vd := w }.regs E := rfl
/-- Overwriting register 18 of the register file changes exactly the field `rd`. -/
@[simp] theorem DR.set_rd (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 18 w = { R with rd := w }.regs E := rfl
/-- Overwriting register 19 of the register file changes exactly the field `sn`. -/
@[simp] theorem DR.set_sn (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 19 w = { R with sn := w }.regs E := rfl
/-- Overwriting register 20 of the register file changes exactly the field `cc`. -/
@[simp] theorem DR.set_cc (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 20 w = { R with cc := w }.regs E := rfl
/-- Overwriting register 21 of the register file changes exactly the field `anyc`. -/
@[simp] theorem DR.set_anyc (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 21 w = { R with anyc := w }.regs E := rfl
/-- Overwriting register 22 of the register file changes exactly the field `cnt`. -/
@[simp] theorem DR.set_cnt (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 22 w = { R with cnt := w }.regs E := rfl
/-- Overwriting register 23 of the register file changes exactly the field `jb`. -/
@[simp] theorem DR.set_jb (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 23 w = { R with jb := w }.regs E := rfl
/-- Overwriting register 24 of the register file changes exactly the field `stp`. -/
@[simp] theorem DR.set_stp (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 24 w = { R with stp := w }.regs E := rfl
/-- Overwriting register 25 of the register file changes exactly the field `pr`. -/
@[simp] theorem DR.set_pr (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 25 w = { R with pr := w }.regs E := rfl
/-- Overwriting register 26 of the register file changes exactly the field `ad`. -/
@[simp] theorem DR.set_ad (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 26 w = { R with ad := w }.regs E := rfl
/-- Overwriting register 27 of the register file changes exactly the field `out`. -/
@[simp] theorem DR.set_out (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 27 w = { R with out := w }.regs E := rfl
/-- Overwriting register 28 of the register file changes exactly the field `tmp`. -/
@[simp] theorem DR.set_tmp (R : DR) (E : ℕ) (w : Word) :
    (R.regs E).set 28 w = { R with tmp := w }.regs E := rfl

/-- Index 0 of the register file exists and holds `inp`. -/
@[simp] theorem DR.getElem?_inp (R : DR) (E : ℕ) : (R.regs E)[0]? = some R.inp := rfl
/-- Index 1 of the register file exists and holds `adv`. -/
@[simp] theorem DR.getElem?_adv (R : DR) (E : ℕ) : (R.regs E)[1]? = some R.adv := rfl
/-- Index 2 of the register file exists and holds `prog`. -/
@[simp] theorem DR.getElem?_prog (R : DR) (E : ℕ) : (R.regs E)[2]? = some R.prog := rfl
/-- Index 3 of the register file exists and holds `code`. -/
@[simp] theorem DR.getElem?_code (R : DR) (E : ℕ) : (R.regs E)[3]? = some R.code := rfl
/-- Index 4 of the register file exists and holds `pad`. -/
@[simp] theorem DR.getElem?_pad (R : DR) (E : ℕ) : (R.regs E)[4]? = some R.pad := rfl
/-- Index 5 of the register file exists and holds `fl`. -/
@[simp] theorem DR.getElem?_fl (R : DR) (E : ℕ) : (R.regs E)[5]? = some R.fl := rfl
/-- Index 6 of the register file exists and holds `um`. -/
@[simp] theorem DR.getElem?_um (R : DR) (E : ℕ) : (R.regs E)[6]? = some R.um := rfl
/-- Index 7 of the register file exists and holds `un`. -/
@[simp] theorem DR.getElem?_un (R : DR) (E : ℕ) : (R.regs E)[7]? = some R.un := rfl
/-- Index 8 of the register file exists and holds `ua`. -/
@[simp] theorem DR.getElem?_ua (R : DR) (E : ℕ) : (R.regs E)[8]? = some R.ua := rfl
/-- Index 9 of the register file exists and holds `ush`. -/
@[simp] theorem DR.getElem?_ush (R : DR) (E : ℕ) : (R.regs E)[9]? = some R.ush := rfl
/-- Index 10 of the register file exists and holds `pay`. -/
@[simp] theorem DR.getElem?_pay (R : DR) (E : ℕ) : (R.regs E)[10]? = some R.pay := rfl
/-- Index 11 of the register file exists and holds `gb`. -/
@[simp] theorem DR.getElem?_gb (R : DR) (E : ℕ) : (R.regs E)[11]? = some R.gb := rfl
/-- Index 12 of the register file exists and holds `us`. -/
@[simp] theorem DR.getElem?_us (R : DR) (E : ℕ) : (R.regs E)[12]? = some R.us := rfl
/-- Index 13 of the register file exists and holds `ua1`. -/
@[simp] theorem DR.getElem?_ua1 (R : DR) (E : ℕ) : (R.regs E)[13]? = some R.ua1 := rfl
/-- Index 14 of the register file exists and holds `lo`. -/
@[simp] theorem DR.getElem?_lo (R : DR) (E : ℕ) : (R.regs E)[14]? = some R.lo := rfl
/-- Index 15 of the register file exists and holds `wd`. -/
@[simp] theorem DR.getElem?_wd (R : DR) (E : ℕ) : (R.regs E)[15]? = some R.wd := rfl
/-- Index 16 of the register file exists and holds `sc`. -/
@[simp] theorem DR.getElem?_sc (R : DR) (E : ℕ) : (R.regs E)[16]? = some R.sc := rfl
/-- Index 17 of the register file exists and holds `vd`. -/
@[simp] theorem DR.getElem?_vd (R : DR) (E : ℕ) : (R.regs E)[17]? = some R.vd := rfl
/-- Index 18 of the register file exists and holds `rd`. -/
@[simp] theorem DR.getElem?_rd (R : DR) (E : ℕ) : (R.regs E)[18]? = some R.rd := rfl
/-- Index 19 of the register file exists and holds `sn`. -/
@[simp] theorem DR.getElem?_sn (R : DR) (E : ℕ) : (R.regs E)[19]? = some R.sn := rfl
/-- Index 20 of the register file exists and holds `cc`. -/
@[simp] theorem DR.getElem?_cc (R : DR) (E : ℕ) : (R.regs E)[20]? = some R.cc := rfl
/-- Index 21 of the register file exists and holds `anyc`. -/
@[simp] theorem DR.getElem?_anyc (R : DR) (E : ℕ) : (R.regs E)[21]? = some R.anyc := rfl
/-- Index 22 of the register file exists and holds `cnt`. -/
@[simp] theorem DR.getElem?_cnt (R : DR) (E : ℕ) : (R.regs E)[22]? = some R.cnt := rfl
/-- Index 23 of the register file exists and holds `jb`. -/
@[simp] theorem DR.getElem?_jb (R : DR) (E : ℕ) : (R.regs E)[23]? = some R.jb := rfl
/-- Index 24 of the register file exists and holds `stp`. -/
@[simp] theorem DR.getElem?_stp (R : DR) (E : ℕ) : (R.regs E)[24]? = some R.stp := rfl
/-- Index 25 of the register file exists and holds `pr`. -/
@[simp] theorem DR.getElem?_pr (R : DR) (E : ℕ) : (R.regs E)[25]? = some R.pr := rfl
/-- Index 26 of the register file exists and holds `ad`. -/
@[simp] theorem DR.getElem?_ad (R : DR) (E : ℕ) : (R.regs E)[26]? = some R.ad := rfl
/-- Index 27 of the register file exists and holds `out`. -/
@[simp] theorem DR.getElem?_out (R : DR) (E : ℕ) : (R.regs E)[27]? = some R.out := rfl
/-- Index 28 of the register file exists and holds `tmp`. -/
@[simp] theorem DR.getElem?_tmp (R : DR) (E : ℕ) : (R.regs E)[28]? = some R.tmp := rfl

/-- The entry at the in-range index 0 of the register file is `inp`. -/
@[simp] theorem DR.getElem_inp (R : DR) (E : ℕ) (h : 0 < (R.regs E).length) :
    (R.regs E)[0]'h = R.inp := rfl
/-- The entry at the in-range index 1 of the register file is `adv`. -/
@[simp] theorem DR.getElem_adv (R : DR) (E : ℕ) (h : 1 < (R.regs E).length) :
    (R.regs E)[1]'h = R.adv := rfl
/-- The entry at the in-range index 2 of the register file is `prog`. -/
@[simp] theorem DR.getElem_prog (R : DR) (E : ℕ) (h : 2 < (R.regs E).length) :
    (R.regs E)[2]'h = R.prog := rfl
/-- The entry at the in-range index 3 of the register file is `code`. -/
@[simp] theorem DR.getElem_code (R : DR) (E : ℕ) (h : 3 < (R.regs E).length) :
    (R.regs E)[3]'h = R.code := rfl
/-- The entry at the in-range index 4 of the register file is `pad`. -/
@[simp] theorem DR.getElem_pad (R : DR) (E : ℕ) (h : 4 < (R.regs E).length) :
    (R.regs E)[4]'h = R.pad := rfl
/-- The entry at the in-range index 5 of the register file is `fl`. -/
@[simp] theorem DR.getElem_fl (R : DR) (E : ℕ) (h : 5 < (R.regs E).length) :
    (R.regs E)[5]'h = R.fl := rfl
/-- The entry at the in-range index 6 of the register file is `um`. -/
@[simp] theorem DR.getElem_um (R : DR) (E : ℕ) (h : 6 < (R.regs E).length) :
    (R.regs E)[6]'h = R.um := rfl
/-- The entry at the in-range index 7 of the register file is `un`. -/
@[simp] theorem DR.getElem_un (R : DR) (E : ℕ) (h : 7 < (R.regs E).length) :
    (R.regs E)[7]'h = R.un := rfl
/-- The entry at the in-range index 8 of the register file is `ua`. -/
@[simp] theorem DR.getElem_ua (R : DR) (E : ℕ) (h : 8 < (R.regs E).length) :
    (R.regs E)[8]'h = R.ua := rfl
/-- The entry at the in-range index 9 of the register file is `ush`. -/
@[simp] theorem DR.getElem_ush (R : DR) (E : ℕ) (h : 9 < (R.regs E).length) :
    (R.regs E)[9]'h = R.ush := rfl
/-- The entry at the in-range index 10 of the register file is `pay`. -/
@[simp] theorem DR.getElem_pay (R : DR) (E : ℕ) (h : 10 < (R.regs E).length) :
    (R.regs E)[10]'h = R.pay := rfl
/-- The entry at the in-range index 11 of the register file is `gb`. -/
@[simp] theorem DR.getElem_gb (R : DR) (E : ℕ) (h : 11 < (R.regs E).length) :
    (R.regs E)[11]'h = R.gb := rfl
/-- The entry at the in-range index 12 of the register file is `us`. -/
@[simp] theorem DR.getElem_us (R : DR) (E : ℕ) (h : 12 < (R.regs E).length) :
    (R.regs E)[12]'h = R.us := rfl
/-- The entry at the in-range index 13 of the register file is `ua1`. -/
@[simp] theorem DR.getElem_ua1 (R : DR) (E : ℕ) (h : 13 < (R.regs E).length) :
    (R.regs E)[13]'h = R.ua1 := rfl
/-- The entry at the in-range index 14 of the register file is `lo`. -/
@[simp] theorem DR.getElem_lo (R : DR) (E : ℕ) (h : 14 < (R.regs E).length) :
    (R.regs E)[14]'h = R.lo := rfl
/-- The entry at the in-range index 15 of the register file is `wd`. -/
@[simp] theorem DR.getElem_wd (R : DR) (E : ℕ) (h : 15 < (R.regs E).length) :
    (R.regs E)[15]'h = R.wd := rfl
/-- The entry at the in-range index 16 of the register file is `sc`. -/
@[simp] theorem DR.getElem_sc (R : DR) (E : ℕ) (h : 16 < (R.regs E).length) :
    (R.regs E)[16]'h = R.sc := rfl
/-- The entry at the in-range index 17 of the register file is `vd`. -/
@[simp] theorem DR.getElem_vd (R : DR) (E : ℕ) (h : 17 < (R.regs E).length) :
    (R.regs E)[17]'h = R.vd := rfl
/-- The entry at the in-range index 18 of the register file is `rd`. -/
@[simp] theorem DR.getElem_rd (R : DR) (E : ℕ) (h : 18 < (R.regs E).length) :
    (R.regs E)[18]'h = R.rd := rfl
/-- The entry at the in-range index 19 of the register file is `sn`. -/
@[simp] theorem DR.getElem_sn (R : DR) (E : ℕ) (h : 19 < (R.regs E).length) :
    (R.regs E)[19]'h = R.sn := rfl
/-- The entry at the in-range index 20 of the register file is `cc`. -/
@[simp] theorem DR.getElem_cc (R : DR) (E : ℕ) (h : 20 < (R.regs E).length) :
    (R.regs E)[20]'h = R.cc := rfl
/-- The entry at the in-range index 21 of the register file is `anyc`. -/
@[simp] theorem DR.getElem_anyc (R : DR) (E : ℕ) (h : 21 < (R.regs E).length) :
    (R.regs E)[21]'h = R.anyc := rfl
/-- The entry at the in-range index 22 of the register file is `cnt`. -/
@[simp] theorem DR.getElem_cnt (R : DR) (E : ℕ) (h : 22 < (R.regs E).length) :
    (R.regs E)[22]'h = R.cnt := rfl
/-- The entry at the in-range index 23 of the register file is `jb`. -/
@[simp] theorem DR.getElem_jb (R : DR) (E : ℕ) (h : 23 < (R.regs E).length) :
    (R.regs E)[23]'h = R.jb := rfl
/-- The entry at the in-range index 24 of the register file is `stp`. -/
@[simp] theorem DR.getElem_stp (R : DR) (E : ℕ) (h : 24 < (R.regs E).length) :
    (R.regs E)[24]'h = R.stp := rfl
/-- The entry at the in-range index 25 of the register file is `pr`. -/
@[simp] theorem DR.getElem_pr (R : DR) (E : ℕ) (h : 25 < (R.regs E).length) :
    (R.regs E)[25]'h = R.pr := rfl
/-- The entry at the in-range index 26 of the register file is `ad`. -/
@[simp] theorem DR.getElem_ad (R : DR) (E : ℕ) (h : 26 < (R.regs E).length) :
    (R.regs E)[26]'h = R.ad := rfl
/-- The entry at the in-range index 27 of the register file is `out`. -/
@[simp] theorem DR.getElem_out (R : DR) (E : ℕ) (h : 27 < (R.regs E).length) :
    (R.regs E)[27]'h = R.out := rfl
/-- The entry at the in-range index 28 of the register file is `tmp`. -/
@[simp] theorem DR.getElem_tmp (R : DR) (E : ℕ) (h : 28 < (R.regs E).length) :
    (R.regs E)[28]'h = R.tmp := rfl

/-- Every register of index at least 29 of the register file is empty. -/
theorem DR.getD_high (R : DR) (E i : ℕ) (h : 29 ≤ i) : (R.regs E).getD i [] = [] := by
  simp only [DR.regs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
    List.getElem?_replicate]
  split <;> rfl

/-- With all named registers empty, the register file is `29 + E` empty registers. -/
theorem DR.empty_regs (E : ℕ) : DR.empty.regs E = List.replicate (29 + E) [] := by
  simp [DR.regs, DR.empty, List.replicate_add]

end RM
end HiraharaNanashima
