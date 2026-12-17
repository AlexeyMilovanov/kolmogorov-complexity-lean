/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix

/-!
# Input locality and sublinear prefix extraction after two frames

A clocked run of a universal multi-tape description for `t` steps inspects only the first `t`
symbols of its input. On inputs of the form `delimit u ++ (delimit w ++ v)` the middle component
`w` and a prefix of `v` whose length is computed from the first two components can be extracted in
time and space independent of the length of `v`.

## Main definitions

* `Turing.MultiTapeTM.copyLenAfterTwoFramesTM`: a one-work-tape machine that skips two delimited
  frames and then copies as many input symbols as there are `true` cells on its work tape.

## Main results

* `Turing.MultiTapeTM.Universal.simulate_congr_take`: a `t`-step run reads only `x.take t`.
* `Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor_encProd_take`: the same for the
  trailing component of a conditional input.
* `Turing.MultiTapeTM.ComputableInOWithOutput.sndAfterTwoFrames`: the middle component of a
  three-component input in time linear in the first two frames.
* `Turing.MultiTapeTM.exists_runPath_copyLenAfterTwoFrames`: the run of `copyLenAfterTwoFramesTM`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterTwoFrames`: prefix extraction after two
  frames in time independent of the length of the trailing component.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

private lemma simulate_congr_take_inputSymbol (x : List ℕ) {p t : ℕ} (hp : p ≤ t) :
    inputSymbol x p = inputSymbol (x.take t) p := by
  by_cases hzero : p = 0
  · simp [inputSymbol, hzero]
  · have hidx : p - 1 < t := by omega
    simp only [inputSymbol, ite_eq_right hzero, List.head?_drop]
    exact (List.getElem?_take_of_lt hidx).symm

private lemma simulate_congr_take_moveInput (p : ℕ) (a : Option ℕ) (m : SignType) :
    moveInput p a m ≤ p + 1 := by
  cases m with
  | zero => simp [moveInput]
  | neg => simp [moveInput]; omega
  | pos => simp only [moveInput]; split_ifs <;> omega

private lemma simulate_congr_take_step_inputPos (d : Desc) (x : List ℕ) (c : SCfg) :
    (step d x c).1.inputPos ≤ c.inputPos + 1 := by
  rw [step_eq_stepWith]
  cases hs : c.state with
  | none => simp [stepWith, hs]
  | some q =>
      simp only [stepWith, hs]
      split <;> simp [simulate_congr_take_moveInput]

private lemma simulate_congr_take_step_congr (d : Desc) (x : List ℕ) (t : ℕ)
    (c : SCfg) (hp : c.inputPos ≤ t) :
    step d x c = step d (x.take t) c := by
  have hsym := simulate_congr_take_inputSymbol x hp
  calc
    step d x c = stepWith d c (inputSymbol x c.inputPos) := step_eq_stepWith d x c
    _ = stepWith d c (inputSymbol (x.take t) c.inputPos) := by rw [hsym]
    _ = step d (x.take t) c := (step_eq_stepWith d (x.take t) c).symm

private lemma simulate_congr_take_stepOut_congr (d : Desc) (x : List ℕ) (t : ℕ)
    (c : SCfg × List ℕ) (hp : c.1.inputPos ≤ t) :
    stepOut d x c = stepOut d (x.take t) c := by
  have hstep := simulate_congr_take_step_congr d x t c.1 hp
  simp only [stepOut]
  rw [hstep]

private lemma simulate_congr_take_stepOut_inputPos (d : Desc) (x : List ℕ)
    (c : SCfg × List ℕ) :
    (stepOut d x c).1.inputPos ≤ c.1.inputPos + 1 := by
  change (step d x c.1).1.inputPos ≤ c.1.inputPos + 1
  exact simulate_congr_take_step_inputPos d x c.1

private theorem simulate_congr_take_iterate (d : Desc) (x : List ℕ) (t k : ℕ) :
    k ≤ t →
      (stepOut d x)^[k] (init d, []) = (stepOut d (x.take t))^[k] (init d, []) ∧
        ((stepOut d x)^[k] (init d, [])).1.inputPos ≤ k + 1 := by
  induction k with
  | zero =>
      intro _
      constructor
      · rfl
      · simp [init]
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      constructor
      · have hstep :
            stepOut d x ((stepOut d x)^[k] (init d, [])) =
              stepOut d (x.take t) ((stepOut d (x.take t))^[k] (init d, [])) := by
          rw [← hprev.1]
          exact simulate_congr_take_stepOut_congr d x t _ (by omega)
        calc
          (stepOut d x)^[k + 1] (init d, []) =
              stepOut d x ((stepOut d x)^[k] (init d, [])) :=
            Function.iterate_succ_apply' _ _ _
          _ = stepOut d (x.take t) ((stepOut d (x.take t))^[k] (init d, [])) := hstep
          _ = (stepOut d (x.take t))^[k + 1] (init d, []) :=
            (Function.iterate_succ_apply' _ _ _).symm
      · have hpos := simulate_congr_take_stepOut_inputPos d x
            ((stepOut d x)^[k] (init d, []))
        have hle : ((stepOut d x)^[k] (init d, [])).1.inputPos + 1 ≤ k + 1 + 1 := by
          omega
        simpa only [Function.iterate_succ_apply'] using hpos.trans hle

/-- A clocked run of `t` steps of a universal description depends only on the first `t` input
symbols: `simulate d x t = simulate d (x.take t) t`. -/
theorem simulate_congr_take (d : Turing.MultiTapeTM.Universal.Desc) (x : List ℕ) (t : ℕ) :
    Turing.MultiTapeTM.Universal.simulate d x t =
      Turing.MultiTapeTM.Universal.simulate d (x.take t) t := by
  unfold simulate
  exact congrArg (fun c : SCfg × List ℕ => (c.2, c.1.state.isNone))
    (simulate_congr_take_iterate d x t t (Nat.le_refl t)).1

end Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov.DescriptionMethod

/-- A conditional universal run of `t` steps on the auxiliary input `encProd encBits encBits (y, r)`
depends only on the first `t` bits of the trailing component `r`. -/
theorem condUniversalTMRunFor_encProd_take (p y r : List Bool) (t : ℕ) :
    Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor p
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits (y, r)) t =
    Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor p
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (y, r.take t)) t := by
  let pre := Cslib.Encoding.delimit (Cslib.Encoding.dropDelimited p) ++
    Cslib.Encoding.delimit y
  have htake : (pre ++ r).take t = (pre ++ r.take t).take t := by
    calc
      (pre ++ r).take t = pre.take t ++ r.take (t - pre.length) := List.take_append
      _ = pre.take t ++ (r.take t).take (t - pre.length) := by
        rw [List.take_take, Nat.min_eq_left (Nat.sub_le t pre.length)]
      _ = (pre ++ r.take t).take t := List.take_append.symm
  have hinput : ((pre ++ r).map Turing.MultiTapeTM.Universal.eBit).take t =
      ((pre ++ r.take t).map Turing.MultiTapeTM.Universal.eBit).take t := by
    rw [← List.map_take, ← List.map_take, htake]
  let d := Turing.MultiTapeTM.Universal.decodeDesc (Cslib.Encoding.undelimit p)
  have hsim : Turing.MultiTapeTM.Universal.simulate d
      ((pre ++ r).map Turing.MultiTapeTM.Universal.eBit) t =
      Turing.MultiTapeTM.Universal.simulate d
        ((pre ++ r.take t).map Turing.MultiTapeTM.Universal.eBit) t := by
    calc
      Turing.MultiTapeTM.Universal.simulate d ((pre ++ r).map Turing.MultiTapeTM.Universal.eBit) t =
          Turing.MultiTapeTM.Universal.simulate d
            (((pre ++ r).map Turing.MultiTapeTM.Universal.eBit).take t) t :=
        Turing.MultiTapeTM.Universal.simulate_congr_take d _ t
      _ = Turing.MultiTapeTM.Universal.simulate d
          (((pre ++ r.take t).map Turing.MultiTapeTM.Universal.eBit).take t) t :=
        congrArg (fun x => Turing.MultiTapeTM.Universal.simulate d x t) hinput
      _ = Turing.MultiTapeTM.Universal.simulate d ((pre ++ r.take t).map
          Turing.MultiTapeTM.Universal.eBit) t :=
        (Turing.MultiTapeTM.Universal.simulate_congr_take d _ t).symm
  have hrun : d.runFor ((pre ++ r).map Turing.MultiTapeTM.Universal.eBit) t =
      d.runFor ((pre ++ r.take t).map Turing.MultiTapeTM.Universal.eBit) t := by
    simpa only [Turing.MultiTapeTM.Universal.Desc.runFor] using
      congrArg (fun x : List ℕ × Bool => if x.2 then some x.1 else none) hsim
  simpa only [Cslib.Kolmogorov.DescriptionMethod.condUniversalTMRunFor,
    Cslib.Kolmogorov.DescriptionMethod.condUniversalTMProgram,
    Cslib.Kolmogorov.DescriptionMethod.universalTMRunFor,
    Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append,
    Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply,
    List.append_assoc, pre, d] using
    congrArg (fun x : Option (List ℕ) => x.map (List.map (· != 0))) hrun

end Cslib.Kolmogorov.DescriptionMethod

namespace Turing.MultiTapeTM

/-- On `delimit (encA a) ++ (delimit (encB b) ++ v)`, the middle component `b` is computable in
time and charged space linear in `|encA a| + |encB b|`, independently of `v`. -/
theorem ComputableInOWithOutput.sndAfterTwoFrames {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    Turing.MultiTapeTM.ComputableInOWithOutput (fun p : α × (β × List Bool) => p.2.1)
      (Turing.MultiTapeTM.encProd encA (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits))
      encB
      (fun p => (encA p.1).length + (encB p.2.1).length)
      (fun p => (encA p.1).length + (encB p.2.1).length) := by
  let e : Fin (0 + 2) ↪ Fin 3 :=
    { toFun := fun i => ⟨i.val, by omega⟩
      inj' := by
        intro i j h
        apply Fin.ext
        change (⟨i.val, by omega⟩ : Fin 3).val = (⟨j.val, by omega⟩ : Fin 3).val
        exact congrArg (fun z : Fin 3 => z.val) h }
  let ws₀ : Fin 3 → List Bool := fun _ => []
  let emit :=
    (emitWord (Function.Embedding.refl (Fin (0 + 2))) true).freezeInput.extendTapes e
  let tm :=
    ((appendRead frameValueReader (Fin.last 2)).seq
      (appendRead frameValueReader (0 : Fin 3))).seq emit
  refine ⟨100, ⟨3, _, inferInstance, tm, ?_⟩, ?_⟩
  · intro p
    let u := encA p.1
    let w := encB p.2.1
    let v := p.2.2
    let x := encProd encA (encProd encB encBits) p
    let wsA := Function.update ws₀ (Fin.last 2) u
    let wsAB := Function.update wsA (0 : Fin 3) w
    let pA := 1 + (delimit u).length
    let pB := pA + (delimit w).length
    have hrA : frameValueReader.read frameValueReader.q₀ x =
        (u, (delimit u).length) := by
      change frameValueReader.read false
        (encProd encA (encProd encB encBits) p) = _
      simp only [encProd_apply, encBits_apply]
      exact read_frameValueReader u (delimit w ++ v)
    have hA := (transformsTapesAt_appendRead frameValueReader (Fin.last 2) x
        ⟨1, by simp⟩ (by simp) []).wordsAt (p := 1) (p' := pA)
      (ws := ws₀) (ws' := wsA) (e := [])
      (fun q hq => ⟨rfl, hq, rfl⟩)
      (fun _ _ _ _ _ hQ => by
        simpa only [Nat.sub_self, List.drop_zero, hrA, List.nil_append] using hQ)
    simp only [Nat.sub_self, List.drop_zero, hrA, List.nil_append] at hA
    have hdrop : x.drop (delimit u).length = delimit w ++ v := by
      simp [x, encProd_apply, encBits_apply, u, w, v]
    have hpB : pA - 1 = (delimit u).length := by
      dsimp [pA]
      omega
    have hrB : frameValueReader.read frameValueReader.q₀ (x.drop (pA - 1)) =
        (w, (delimit w).length) := by
      rw [hpB, hdrop]
      exact read_frameValueReader w v
    have hB := (transformsTapesAt_appendRead frameValueReader (0 : Fin 3) x
        ⟨pA, by simp [pA, x, u, encProd_apply, encBits_apply, length_delimit]; omega⟩
        (by dsimp [pA]; omega) []).wordsAt
      (p := pA) (p' := pB) (ws := wsA) (ws' := wsAB) (e := [])
      (fun q hq => ⟨rfl, hq, by simp [wsA, ws₀]⟩)
      (fun _ _ _ _ _ hQ => by
        simpa only [hrB, List.nil_append] using hQ)
    simp only [hrB, List.nil_append] at hB
    have he0 : e 0 = (0 : Fin 3) := by apply Fin.ext; rfl
    have he1 : e 1 = (1 : Fin 3) := by apply Fin.ext; rfl
    let wsSmall : Fin (0 + 2) → List Bool := fun i => wsAB (e i)
    have hEmitSmall :=
      (transformsTapes_emitWord (Function.Embedding.refl (Fin (0 + 2))) true w).words
        (ws := wsSmall) (ws' := wsSmall) (e := w)
        (fun _ => ⟨by simp [wsSmall, he0, wsAB, wsA, ws₀],
          by simp [wsSmall, he1, wsAB, wsA, ws₀]⟩)
        (fun _ _ _ h => h)
    have hEmit := hEmitSmall.freezeInput x pB
    have hEmitFull := hEmit.extendTapes e (big := wsAB) (big' := wsAB)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    have hABC := (hA.seq hB).seq hEmitFull
    obtain ⟨p', ws', _, hrun, ⟨_, _, _, rfl⟩, hspace⟩ := hABC.mono
      (t' := 100 * (u.length + w.length + 1))
      (s' := 100 * (u.length + w.length + 1))
      (by simp only [length_delimit, List.length_nil]; omega)
      (by omega)
      x ⟨1, by simp [x, encProd_apply, encBits_apply]⟩ ws₀ [] ⟨rfl, rfl, rfl⟩
    have hstart : tm.initCfg x =
        wordsCfgAt x ⟨1, by simp [x, encProd_apply, encBits_apply]⟩ (some tm.q₀) ws₀ [] := by
      rw [tm.initCfg_eq_wordsCfg]
      rfl
    have hrunInit : tm.runFrom (tm.initCfg x) (100 * (u.length + w.length + 1)) =
        wordsCfgAt x p' none ws' w := by
      rw [hstart]
      simpa only [List.nil_append] using hrun
    have hspaceInit : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x)
        (100 * (u.length + w.length + 1))).space ≤ 100 * (u.length + w.length + 1) := by
      rw [hstart]
      exact hspace
    obtain ⟨rp, h0, h1, h2, h3⟩ := (exists_runPath_iff_runFrom rfl).mpr
      ⟨hrunInit, hspaceInit⟩
    exact computesInTimeAndSpace_iff_exists_runPath.mpr
      ⟨rp, h0, (congrArg Cfg.Halted h1).mpr rfl, (congrArg Cfg.output h1).trans rfl,
        h2, h3⟩
  · intro p
    dsimp only
    omega

/-- The five control states of `copyLenAfterTwoFramesTM`: skipping the marker and the bit of a
cell of the first frame, the same for the second frame, and copying. -/
inductive CopyAfterTwoFramesState
  | skipMarker₁ | skipBit₁ | skipMarker₂ | skipBit₂ | copy
  deriving DecidableEq, Fintype

/-- A one-work-tape machine that skips two delimited frames of its input and then copies input
symbols to the output while its work tape shows `true`, moving both heads right. -/
noncomputable def copyLenAfterTwoFramesTM : MultiTapeTM 1 Bool CopyAfterTwoFramesState :=
  MultiTapeTM.ofTr .skipMarker₁ fun q inp work =>
    let halt : Action 1 Bool CopyAfterTwoFramesState :=
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }
    let skip (next : CopyAfterTwoFramesState) : Action 1 Bool CopyAfterTwoFramesState :=
      { inputTape := 1, workTapes := fun _ => (none, 0), output := none, state := some next }
    match q with
    | .skipMarker₁ =>
      match inp with
      | some true => skip .skipBit₁
      | some false => skip .skipMarker₂
      | none => halt
    | .skipBit₁ =>
      match inp with
      | some _ => skip .skipMarker₁
      | none => halt
    | .skipMarker₂ =>
      match inp with
      | some true => skip .skipBit₂
      | some false => skip .copy
      | none => halt
    | .skipBit₂ =>
      match inp with
      | some _ => skip .skipMarker₂
      | none => halt
    | .copy =>
      match work 0, inp with
      | some true, some b =>
          { inputTape := 1, workTapes := fun _ => (none, 1), output := some b, state := some .copy }
      | _, _ => halt

/-- Started with `1^L` on its work tape on input `delimit u ++ (delimit w ++ v)`,
`copyLenAfterTwoFramesTM` halts with output `v.take L` within `2|u| + 2|w| + L + 3` steps and
space `2|u| + 2|w| + L + 4`. -/
private lemma exists_runPath_copyLenAfterTwoFrames_symbol_of_drop
    {k : ℕ} {State : Type} {w rest : List Bool} {a : Bool} {i : ℕ}
    (hd : w.drop i = a :: rest) (c : Cfg k Bool State w) (hc : c.inputPos.val = i + 1) :
    c.inputSymbol = some a ∧ w.drop (i + 1) = rest := by
  have hi : i < w.length := by
    by_contra h
    simp [List.drop_of_length_le (not_lt.mp h)] at hd
  obtain ⟨ha, hr⟩ := List.cons_eq_cons.mp
    ((List.drop_eq_getElem_cons hi).symm.trans hd)
  exact ⟨by rw [inputSymbolInner i (by omega) hi, ha], hr⟩

private def exists_runPath_copyLenAfterTwoFrames_cfg (input : List Bool)
    (st : Option CopyAfterTwoFramesState) (pos : Fin (input.length + 2))
    (work : List Bool) (wp : ℤ) (out : List Bool) :
    Cfg 1 Bool CopyAfterTwoFramesState input :=
  ⟨st, pos, fun _ => tapeOfList work, fun _ => wp, out⟩

private theorem exists_runPath_copyLenAfterTwoFrames_skip₁
    (u rest input work : List Bool) (i : ℕ)
    (hw : input.drop i = Cslib.Encoding.delimit u ++ rest)
    (hi : i + 2 * u.length + 2 < input.length + 2) (out : List Bool) :
    copyLenAfterTwoFramesTM.runFrom
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
        ⟨i + 1, by omega⟩ work 0 out) (2 * u.length + 1) =
      exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
        ⟨i + 2 * u.length + 2, hi⟩ work 0 out := by
  induction u generalizing i with
  | nil =>
    have h := (exists_runPath_copyLenAfterTwoFrames_symbol_of_drop hw
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
        ⟨i + 1, by omega⟩ work 0 out) rfl).1
    have hs : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
          ⟨i + 1, by omega⟩ work 0 out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
          ⟨i + 2, by simpa using hi⟩ work 0 out := by
      rw [step_of_state rfl, h]
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, runFrom_one] using hs
  | cons b u ih =>
    simp only [List.length_cons] at hi
    rw [Cslib.Encoding.delimit_cons] at hw
    have h0 := exists_runPath_copyLenAfterTwoFrames_symbol_of_drop hw
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
        ⟨i + 1, by omega⟩ work 0 out) rfl
    have h1 := exists_runPath_copyLenAfterTwoFrames_symbol_of_drop h0.2
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipBit₁)
        ⟨i + 2, by omega⟩ work 0 out) rfl
    have hs0 : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
          ⟨i + 1, by omega⟩ work 0 out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipBit₁)
          ⟨i + 2, by omega⟩ work 0 out := by
      rw [step_of_state rfl, h0.1]
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    have hs1 : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipBit₁)
          ⟨i + 2, by omega⟩ work 0 out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
          ⟨i + 2 + 1, by omega⟩ work 0 out := by
      rw [step_of_state rfl, h1.1]
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    conv_lhs => rw [show 2 * (b :: u).length + 1 = 1 + (1 + (2 * u.length + 1)) by
      simp only [List.length_cons]; omega]
    rw [runFrom_add, runFrom_one, hs0, runFrom_add, runFrom_one, hs1,
      ih (i + 2) h1.2 (by omega)]
    congr 1
    ext
    simp only [List.length_cons]
    omega

private theorem exists_runPath_copyLenAfterTwoFrames_skip₂
    (u rest input work : List Bool) (i : ℕ)
    (hw : input.drop i = Cslib.Encoding.delimit u ++ rest)
    (hi : i + 2 * u.length + 2 < input.length + 2) (out : List Bool) :
    copyLenAfterTwoFramesTM.runFrom
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
        ⟨i + 1, by omega⟩ work 0 out) (2 * u.length + 1) =
      exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
        ⟨i + 2 * u.length + 2, hi⟩ work 0 out := by
  induction u generalizing i with
  | nil =>
    have h := (exists_runPath_copyLenAfterTwoFrames_symbol_of_drop hw
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
        ⟨i + 1, by omega⟩ work 0 out) rfl).1
    have hs : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
          ⟨i + 1, by omega⟩ work 0 out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
          ⟨i + 2, by simpa using hi⟩ work 0 out := by
      rw [step_of_state rfl, h]
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, runFrom_one] using hs
  | cons b u ih =>
    simp only [List.length_cons] at hi
    rw [Cslib.Encoding.delimit_cons] at hw
    have h0 := exists_runPath_copyLenAfterTwoFrames_symbol_of_drop hw
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
        ⟨i + 1, by omega⟩ work 0 out) rfl
    have h1 := exists_runPath_copyLenAfterTwoFrames_symbol_of_drop h0.2
      (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipBit₂)
        ⟨i + 2, by omega⟩ work 0 out) rfl
    have hs0 : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
          ⟨i + 1, by omega⟩ work 0 out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipBit₂)
          ⟨i + 2, by omega⟩ work 0 out := by
      rw [step_of_state rfl, h0.1]
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    have hs1 : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipBit₂)
          ⟨i + 2, by omega⟩ work 0 out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂)
          ⟨i + 2 + 1, by omega⟩ work 0 out := by
      rw [step_of_state rfl, h1.1]
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    conv_lhs => rw [show 2 * (b :: u).length + 1 = 1 + (1 + (2 * u.length + 1)) by
      simp only [List.length_cons]; omega]
    rw [runFrom_add, runFrom_one, hs0, runFrom_add, runFrom_one, hs1,
      ih (i + 2) h1.2 (by omega)]
    congr 1
    ext
    simp only [List.length_cons]
    omega

private theorem exists_runPath_copyLenAfterTwoFrames_copy (input : List Bool) (L : ℕ) :
    ∀ (rem p j : ℕ) (hp : p ≤ input.length), j + rem = L → ∀ (out : List Bool),
      ∃ t ≤ rem + 1, ∃ pos wp,
        copyLenAfterTwoFramesTM.runFrom
          (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
            ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) out) t =
          exists_runPath_copyLenAfterTwoFrames_cfg input none pos
            (List.replicate L true) wp (out ++ (input.drop p).take rem) := by
  intro rem
  induction rem with
  | zero =>
    intro p j hp hj out
    have hjL : j = L := by omega
    rw [hjL]
    have hw : tapeOfList (List.replicate L true) (L : ℤ) = none := by
      simp [tapeOfList]
    have hstep : copyLenAfterTwoFramesTM.step
        (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
          ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) out) =
        exists_runPath_copyLenAfterTwoFrames_cfg input none
          ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) out := by
      rw [step_of_state rfl]
      have hws : (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
          ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) out).workTapeSymbols 0 = none := by
        simp [Cfg.workTapeSymbols, exists_runPath_copyLenAfterTwoFrames_cfg, hw]
      cases hinp : (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
          ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) out).inputSymbol <;>
        tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM, hws, hinp]
    exact ⟨1, le_rfl, ⟨p + 1, by omega⟩, (L : ℤ), by simp [runFrom_one, hstep]⟩
  | succ rem ih =>
    intro p j hp hj out
    have hj_lt : j < L := by omega
    have hw : tapeOfList (List.replicate L true) (j : ℤ) = some true := by
      simp [tapeOfList, hj_lt]
    by_cases hpend : p < input.length
    · have hsym : (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
          ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) out).inputSymbol = some input[p] :=
        inputSymbolInner p (by simp [exists_runPath_copyLenAfterTwoFrames_cfg]; omega) hpend
      have hstep : copyLenAfterTwoFramesTM.step
          (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
            ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) out) =
          exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
            ⟨p + 2, by omega⟩ (List.replicate L true) ((j + 1 : ℕ) : ℤ)
            (out ++ [input[p]]) := by
        rw [Nat.cast_add, Nat.cast_one, step_of_state rfl, hsym]
        tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM, hw]
      obtain ⟨t, ht, pos, wp, hrec⟩ := ih (p + 1) (j + 1) (by omega) (by omega)
        (out ++ [input[p]])
      refine ⟨1 + t, by omega, pos, wp, ?_⟩
      rw [runFrom_add, runFrom_one, hstep, hrec, List.drop_eq_getElem_cons hpend,
        List.take_succ_cons, List.append_assoc, List.singleton_append]
    · have hpeq : p = input.length := by omega
      subst hpeq
      have hsym : (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
          ⟨input.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) out).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (.inr rfl)
      have hstep : copyLenAfterTwoFramesTM.step
          (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
            ⟨input.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) out) =
          exists_runPath_copyLenAfterTwoFrames_cfg input none
            ⟨input.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) out := by
        rw [step_of_state rfl, hsym]
        have hws : (exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy)
            ⟨input.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) out).workTapeSymbols 0 =
            some true := by
          simpa [Cfg.workTapeSymbols, exists_runPath_copyLenAfterTwoFrames_cfg] using hw
        tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM, hws]
      exact ⟨1, by omega, ⟨input.length + 1, by omega⟩, (j : ℤ), by
        simp [runFrom_one, hstep]⟩

/-- The two-frame copying machine outputs the first `L` symbols of the final component,
with time and space bounded by the lengths of the first two components and `L`. -/
theorem exists_runPath_copyLenAfterTwoFrames (u w v : List Bool) (L : ℕ) :
    ∃ p : copyLenAfterTwoFramesTM.RunPath
        (Cslib.Encoding.delimit u ++ (Cslib.Encoding.delimit w ++ v)),
      p.head = wordsCfg (Cslib.Encoding.delimit u ++ (Cslib.Encoding.delimit w ++ v))
        (some copyLenAfterTwoFramesTM.q₀) (fun _ => List.replicate L true) [] ∧
      p.last.Halted ∧ p.last.output = v.take L ∧
      p.time ≤ 2 * u.length + 2 * w.length + L + 3 ∧
      p.space ≤ 2 * u.length + 2 * w.length + L + 4 := by
  let input := Cslib.Encoding.delimit u ++ (Cslib.Encoding.delimit w ++ v)
  have hskip₁ := exists_runPath_copyLenAfterTwoFrames_skip₁ u
    (Cslib.Encoding.delimit w ++ v) input (List.replicate L true) 0
    (by simp [input]) (by simp [input]; omega) []
  have hdrop₁ : input.drop (2 * u.length + 1) = Cslib.Encoding.delimit w ++ v := by
    dsimp [input]
    rw [← Cslib.Encoding.length_delimit u, List.drop_left]
  have hskip₂ := exists_runPath_copyLenAfterTwoFrames_skip₂ w v input
    (List.replicate L true) (2 * u.length + 1) (by rw [hdrop₁]) (by
      dsimp [input]
      simp only [Cslib.Encoding.length_delimit, List.length_append]
      omega) []
  let prelen := 2 * u.length + 2 * w.length + 2
  have hcopy := exists_runPath_copyLenAfterTwoFrames_copy input L L prelen 0
    (by dsimp [prelen, input]; simp only [Cslib.Encoding.length_delimit, List.length_append]; omega)
    (by omega) []
  obtain ⟨t, ht, pos, wp, hcopy_run⟩ := hcopy
  have hprelen : prelen = (Cslib.Encoding.delimit u).length +
      (Cslib.Encoding.delimit w).length := by
    dsimp [prelen]
    simp only [Cslib.Encoding.length_delimit]
    omega
  have hdrop : input.drop prelen = v := by
    rw [hprelen]
    dsimp [input]
    rw [← List.drop_drop, List.drop_left, List.drop_left]
  have hcomb : copyLenAfterTwoFramesTM.runFrom
      (wordsCfg input (some copyLenAfterTwoFramesTM.q₀)
        (fun _ => List.replicate L true) [])
        (2 * u.length + 1 + ((2 * w.length + 1) + t)) =
      exists_runPath_copyLenAfterTwoFrames_cfg input none pos
        (List.replicate L true) wp (v.take L) := by
    have hhead_eq : wordsCfg input (some copyLenAfterTwoFramesTM.q₀)
        (fun _ => List.replicate L true) [] =
        exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₁)
          ⟨0 + 1, by simp⟩ (List.replicate L true) 0 [] := by
      tm_step [exists_runPath_copyLenAfterTwoFrames_cfg, copyLenAfterTwoFramesTM]
    rw [hhead_eq, runFrom_add, hskip₁]
    have hpos : (⟨0 + 2 * u.length + 2, by
          dsimp [input]
          simp only [Cslib.Encoding.length_delimit, List.length_append]
          omega⟩ : Fin (input.length + 2)) =
        ⟨2 * u.length + 1 + 1, by
          dsimp [input]
          simp only [Cslib.Encoding.length_delimit, List.length_append]
          omega⟩ := by
      apply Fin.ext
      change 0 + 2 * u.length + 2 = 2 * u.length + 1 + 1
      omega
    have hcfg := congrArg (fun pos : Fin (input.length + 2) =>
      exists_runPath_copyLenAfterTwoFrames_cfg input (some .skipMarker₂) pos
        (List.replicate L true) 0 []) hpos
    rw [hcfg, runFrom_add, hskip₂]
    have hpos' : (⟨2 * u.length + 1 + 2 * w.length + 2, by
          dsimp [input]
          simp only [Cslib.Encoding.length_delimit, List.length_append]
          omega⟩ : Fin (input.length + 2)) =
        ⟨prelen + 1, by
          dsimp [input, prelen]
          simp only [Cslib.Encoding.length_delimit, List.length_append]
          omega⟩ := by
      apply Fin.ext
      change 2 * u.length + 1 + 2 * w.length + 2 = prelen + 1
      dsimp [prelen]
      omega
    have hcfg' := congrArg (fun pos : Fin (input.length + 2) =>
      exists_runPath_copyLenAfterTwoFrames_cfg input (some .copy) pos
        (List.replicate L true) 0 []) hpos'
    rw [hcfg']
    simpa [hdrop] using hcopy_run
  let p := MultiTapeNTM.RunPath.ofDeterministic copyLenAfterTwoFramesTM
    (wordsCfg input (some copyLenAfterTwoFramesTM.q₀)
      (fun _ => List.replicate L true) [])
    (2 * u.length + 1 + ((2 * w.length + 1) + t))
  refine ⟨p, rfl, ?_, ?_, ?_, ?_⟩
  · change (copyLenAfterTwoFramesTM.runFrom _
      (2 * u.length + 1 + ((2 * w.length + 1) + t))).Halted
    rw [hcomb]
    rfl
  · change (copyLenAfterTwoFramesTM.runFrom _
      (2 * u.length + 1 + ((2 * w.length + 1) + t))).output = v.take L
    rw [hcomb]
    rfl
  · change 2 * u.length + 1 + ((2 * w.length + 1) + t) ≤ _
    omega
  · have hs := p.space_le_mul_time_add_one
    have hpt : p.time = 2 * u.length + 1 + ((2 * w.length + 1) + t) := rfl
    change p.space ≤ _
    omega

/-- If a length `L (a, b)` is computable in unary from `(a, b)` within time `O(T_L)` and space
`O(S_L)`, then `(a, (b, v)) ↦ v.take (L (a, b))` is computable within time
`O(|encA a| + |encB b| + T_L)` and space `O(|encA a| + |encB b| + S_L)`, independently of the
length of `v`. -/
theorem ComputableInOWithOutput.takeAfterTwoFrames
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L T_L S_L : α × β → ℕ}
    (hL : Turing.MultiTapeTM.ComputableInOWithOutput L
      (Turing.MultiTapeTM.encProd encA encB) Turing.MultiTapeTM.encUnary T_L S_L) :
    Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : α × (β × List Bool) => p.2.2.take (L (p.1, p.2.1)))
      (Turing.MultiTapeTM.encProd encA (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits
      (fun p => (encA p.1).length + (encB p.2.1).length + T_L (p.1, p.2.1))
      (fun p => (encA p.1).length + (encB p.2.1).length + S_L (p.1, p.2.1)) := by
  have hpair : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : α × (β × List Bool) => (p.1, p.2.1))
      (Turing.MultiTapeTM.encProd encA
        (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encProd encA encB)
      (fun p => (encA p.1).length +
        ((encA p.1).length + (encB p.2.1).length))
      (fun p => (encA p.1).length +
        ((encA p.1).length + (encB p.2.1).length)) :=
    (Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame encA
      (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits)).prod
      (Turing.MultiTapeTM.ComputableInOWithOutput.sndAfterTwoFrames encA encB)
  have hcompL : Turing.MultiTapeTM.ComputableInOWithOutput
      (fun p : α × (β × List Bool) => L (p.1, p.2.1))
      (Turing.MultiTapeTM.encProd encA
        (Turing.MultiTapeTM.encProd encB Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encUnary
      (fun p => (encA p.1).length + (encB p.2.1).length + T_L (p.1, p.2.1))
      (fun p => (encA p.1).length + (encB p.2.1).length + S_L (p.1, p.2.1)) := by
    have h := hL.comp hpair
    refine h.mono 2 (fun p => ?_) (fun p => ?_)
    · omega
    · omega
  obtain ⟨c, ⟨k, Q, hfin, tmL, htmL⟩, hlen⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hcompL
  let tm := tmL.outputToWord.seq
    (Turing.MultiTapeTM.copyLenAfterTwoFramesTM.extendTapes
      (Turing.MultiTapeTM.tapeEmb (Fin.last k)))
  let C : ℕ := 6 * c + 2 * k + 20
  have hC (n : ℕ) : C * n = 6 * (c * n) + 2 * k * n + 20 * n := by
    dsimp only [C]
    ring
  refine ⟨C, ⟨k + 1, _, inferInstance, tm, fun ⟨a, ⟨b, v⟩⟩ => ?_⟩,
    fun ⟨a, ⟨b, v⟩⟩ => ?_⟩
  · simp only [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply]
    set u := encA a
    set w := encB b
    set x := Cslib.Encoding.delimit u ++ (Cslib.Encoding.delimit w ++ v)
    have hphase1 := (htmL (a, (b, v))).outputToWord
    obtain ⟨ws₁, em₁, ⟨hws₁, hem₁⟩, p₀, hp₀_head, hp₀_last, hp₀_time, hp₀_space⟩ :=
      hphase1 x (fun _ => []) [] ⟨by simp [x, u, w], rfl⟩
    subst hws₁
    subst hem₁
    obtain ⟨p₁, hp₁_head, hp₁_halt, hp₁_out, hp₁_time, hp₁_space⟩ :=
      Turing.MultiTapeTM.exists_runPath_copyLenAfterTwoFrames u w v (L (a, b))
    let p₁_ext := p₁.map (Turing.MultiTapeTM.embedHom
      Turing.MultiTapeTM.copyLenAfterTwoFramesTM
      (Turing.MultiTapeTM.tapeEmb (Fin.last k))
      (fun _ => Turing.tapeOfList []) (fun _ => 0))
    have hp₁_ext_head : p₁_ext.head =
        p₀.last.withState (some
          (Turing.MultiTapeTM.copyLenAfterTwoFramesTM.extendTapes
            (Turing.MultiTapeTM.tapeEmb (Fin.last k))).q₀) := by
      simp only [p₁_ext, RelSeries.head_map, hp₁_head,
        Turing.MultiTapeTM.embedHom_apply, Turing.MultiTapeTM.extendTapes_q₀,
        hp₀_last, List.append_nil]
      refine (Turing.MultiTapeTM.embed_wordsCfg
        (Turing.MultiTapeTM.tapeEmb (Fin.last k))
        (ws' := Function.update (fun _ => []) (Fin.last k)
          (List.replicate (L (a, b)) true))
        (fun j => by simp [Fin.eq_zero j])
        (fun l hl => by
          have hne : l ≠ Fin.last k := fun h => hl ⟨0, by simp [h]⟩
          simp [hne])).trans rfl
    have hp₀_halt : p₀.last.Halted := by rw [hp₀_last]; rfl
    obtain ⟨q, hq_head, hq_last, hq_time, hq_space, -⟩ :=
      Turing.MultiTapeTM.exists_runPath_seq (p₀ := p₀) (p₁ := p₁_ext)
        hp₀_halt hp₁_ext_head
    have hq_init : q.head = tm.initCfg x := by
      rw [hq_head, hp₀_head]
      simp only [Turing.Cfg.mapState, Turing.MultiTapeTM.handOver,
        Turing.wordsCfg, Turing.MultiTapeNTM.initCfg, Turing.tapeOfList_nil,
        tm, Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine,
        Turing.MultiTapeTM.outputToWord]
      rfl
    have hq_halt : q.last.Halted := by
      rw [hq_last]
      simpa [p₁_ext, Turing.MultiTapeTM.embedHom_apply, Turing.Cfg.mapState,
        Turing.Cfg.Halted] using hp₁_halt
    have hq_out : q.last.output = v.take (L (a, b)) := by
      rw [hq_last]
      simpa [p₁_ext, Turing.MultiTapeTM.embedHom_apply, Turing.Cfg.mapState] using hp₁_out
    have hlen_unary : (Turing.MultiTapeTM.encUnary (L (a, b))).length = L (a, b) := by
      simp
    have hT_le : q.time ≤ C *
        ((encA a).length + (encB b).length + T_L (a, b) + 1) := by
      let n := u.length + w.length + T_L (a, b) + 1
      change q.length ≤ C * n
      change p₀.length ≤ c *
          ((encA a).length + (encB b).length + T_L (a, b) + 1) +
            (Turing.MultiTapeTM.encUnary (L (a, b))).length + 2 at hp₀_time
      change p₁.length ≤ 2 * u.length + 2 * w.length + L (a, b) + 3 at hp₁_time
      have hp₁_t : p₁_ext.length = p₁.length := rfl
      have hq_len : q.length ≤ p₀.length + p₁_ext.length := hq_time
      have hp₁_ext_len : p₁_ext.length ≤
          2 * u.length + 2 * w.length + L (a, b) + 3 := by
        rw [hp₁_t]
        exact hp₁_time
      rw [hlen_unary] at hp₀_time
      change p₀.length ≤ c * n + L (a, b) + 2 at hp₀_time
      have hL1 := (htmL (a, (b, v))).length_output_le
      rw [hlen_unary] at hL1
      change L (a, b) ≤ c * n at hL1
      have hq_bound : q.length ≤
          (c * n + L (a, b) + 2) +
            (2 * u.length + 2 * w.length + L (a, b) + 3) := by
        exact hq_len.trans (Nat.add_le_add hp₀_time hp₁_ext_len)
      have hq_bound' : q.length ≤ 3 * (c * n) +
          2 * (u.length + w.length) + 5 := by
        omega
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hCeq := hC n
      have hfinal : 3 * (c * n) + 2 * (u.length + w.length) + 5 ≤ C * n := by
        rw [hCeq]
        omega
      exact hq_bound'.trans hfinal
    have hS_le : q.space ≤ C *
        ((encA a).length + (encB b).length + S_L (a, b) + 1) := by
      have hp₁_s : p₁_ext.space ≤ p₁.space + ((k + 1) - 1) :=
        Turing.MultiTapeTM.space_map_embedHom_le ..
      have hq_space' : q.space ≤ p₀.space + p₁_ext.space := hq_space
      let n := u.length + w.length + S_L (a, b) + 1
      change q.space ≤ C * n
      change p₀.space ≤ c *
          ((encA a).length + (encB b).length + S_L (a, b) + 1) +
            2 * (Turing.MultiTapeTM.encUnary (L (a, b))).length + k + 4 at hp₀_space
      rw [hlen_unary] at hp₀_space
      change p₀.space ≤ c * n + 2 * L (a, b) + k + 4 at hp₀_space
      have hL1 := hlen (a, (b, v))
      rw [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] at hL1
      change L (a, b) ≤ c * n at hL1
      change p₁.space ≤ 2 * u.length + 2 * w.length + L (a, b) + 4 at hp₁_space
      have hq_bound : q.space ≤
          (c * n + 2 * L (a, b) + k + 4) +
            (2 * u.length + 2 * w.length + L (a, b) + 4 + k) := by
        exact hq_space'.trans (Nat.add_le_add hp₀_space (hp₁_s.trans (by omega)))
      have hq_bound' : q.space ≤ c * n + 3 * L (a, b) +
          2 * (u.length + w.length) + 2 * k + 8 := by
        omega
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hLbound : L (a, b) ≤ c * n := hL1
      have hmulk : 2 * k ≤ 2 * k * n := Nat.le_mul_of_pos_right (2 * k) hn
      have hCeq := hC n
      have hfinal : c * n + 3 * L (a, b) +
          2 * (u.length + w.length) + 2 * k + 8 ≤ C * n := by
        rw [hCeq]
        omega
      exact hq_bound'.trans hfinal
    have hq_run : tm.runFrom (tm.initCfg x) q.time = q.last := by
      rw [← hq_init]
      exact (Turing.MultiTapeTM.runPath_last_eq_runFrom q).symm
    refine ⟨⟨q.time, by rw [hq_run]; exact hq_halt,
      by rw [hq_run]; exact hq_out⟩, ?_, ?_⟩
    · refine Turing.MultiTapeTM.runsInTime_iff_halted.mpr ?_
      have hrunT : tm.runFrom (tm.initCfg x)
          (C * ((encA a).length + (encB b).length + T_L (a, b) + 1)) = q.last := by
        rw [← hq_init]
        exact Turing.MultiTapeTM.runFrom_eq_of_runPath hq_halt hT_le
      rw [hrunT]
      exact hq_halt
    · exact Turing.MultiTapeTM.runsInSpace_of_runPath hq_init hq_halt hS_le
  · have hL1 := hlen (a, (b, v))
    rw [Turing.MultiTapeTM.encUnary_apply, List.length_replicate] at hL1
    rw [Turing.MultiTapeTM.encBits_apply]
    refine (List.length_take_le _ _).trans
      (hL1.trans (Nat.mul_le_mul_right _ ?_))
    dsimp only [C]
    omega

end Turing.MultiTapeTM
