/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegSpec
public import KolmogorovFrontier.HiraharaNanashima.RegSim
public import KolmogorovFrontier.HiraharaNanashima.RegCobham

/-!
# Library of RM fragments with specifications

* `Frag.ofGen`: turn a code generator from `cobham_call` into a fragment with a spec;
* `Frag.sim`: the stream-machine simulator as a fragment (unbounded and bounded);
* uniform bounds for `forPop` loops.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Fragments from code generators -/

/-- The fragment whose code at base `b` is `gen b`, for a generator of constant length. -/
def Frag.ofGen (gen : ℕ → List Instr) (hlen : ∀ b b', (gen b).length = (gen b').length) : Frag :=
  ⟨gen, (gen 0).length, fun b => hlen b 0⟩

/-- A `cobham_call` instance as a fragment specification. -/
theorem Spec.ofCall {n : ℕ} {f : (Fin n → Word) → Word} {K A e : ℕ} {args : Fin n → ℕ}
    {out fb : ℕ} {gen : ℕ → List Instr} (hlen : ∀ b b', (gen b).length = (gen b').length)
    (hgen : ∀ (P : List Instr) (base : ℕ), Placed P base (gen base) →
        ∀ (s : StreamInputs) (x : Cfg), x.pc = base → x.stopped = false →
          fb + K ≤ x.regs.length → (∀ i, fb ≤ i → i < fb + K → x.regs.getD i [] = []) →
          Reach P s x
            { x with pc := base + (gen base).length,
                     regs := x.regs.set out (f (fun i => x.regs.getD (args i) [])) }
            (A * (∑ i : Fin n, (x.regs.getD (args i) []).length +
              (x.regs.getD out []).length + 1) ^ e)) :
    Spec (Frag.ofGen gen hlen)
      (fun _ d => fb + K ≤ d.regs.length ∧ ∀ i, fb ≤ i → i < fb + K → d.regs.getD i [] = [])
      (fun _ d => { d with regs := d.regs.set out (f (fun i => d.regs.getD (args i) [])) })
      (fun _ d => A * (∑ i : Fin n, (d.regs.getD (args i) []).length +
        (d.regs.getD out []).length + 1) ^ e) := by
  intro P base hP s d hd
  have := hgen P base hP s (d.at base) rfl rfl hd.1 hd.2
  refine this.of_eq ?_
  simp [Frag.ofGen, Data.at, hlen base 0]

/-! ## The simulator as a fragment -/

/-- The fragment that simulates the stream machine `M` in the layout `lay` and the mode
`mode`, starting from state `start`. -/
def Frag.sim (M : StreamMachine) (lay : SimLayout) (mode : SimMode) (start : ℕ) : Frag :=
  ⟨simCode M lay mode start, 1 + 5 * (M.table.length + 1),
    fun b => simCode_length M lay mode start b⟩

/-- Inputs of the simulated machine, read off the entry data. -/
def simIn (lay : SimLayout) (mode : SimMode) (s : StreamInputs) (d : Data) : StreamInputs :=
  simInputs mode s (d.regs.getD lay.pr []) (d.regs.getD lay.ad []) (d.at 0)

/-- Data after simulating up to configuration `c` with `f` fuel units left. -/
def simData (M : StreamMachine) (lay : SimLayout) (mode : SimMode) (d : Data) (c : StreamCfg)
    (f : ℕ) : Data :=
  ⟨simRegs lay M.workTapes d.regs (d.regs.getD lay.pr []) (d.regs.getD lay.ad []) c f,
   d.pcur, d.acur, d.ccur + (if mode.realCoins then c.coinCursor else 0), d.output⟩

/-- Entry condition: the special registers hold the program and advice, the output, fuel
and tape registers are as for the initial configuration. -/
def SimEntry (M : StreamMachine) (lay : SimLayout) (mode' : Bool) (f : ℕ) (d : Data) : Prop :=
  lay.Ok M.workTapes d.regs.length ∧
  simRegs lay M.workTapes d.regs (d.regs.getD lay.pr []) (d.regs.getD lay.ad [])
    (initialCfg M mode') f = d.regs

open Classical in
/-- First halting time (when the simulated machine halts at all). -/
noncomputable def haltTime (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) : ℕ :=
  if h : ∃ t, (streamRun M s t c).stopped = true then Nat.find h else 0

/-- If the simulated machine halts, `haltTime` is a halting time, and it is the first one. -/
theorem haltTime_spec (M : StreamMachine) (s : StreamInputs) (c : StreamCfg)
    (h : ∃ t, (streamRun M s t c).stopped = true) :
    (streamRun M s (haltTime M s c) c).stopped = true ∧
    ∀ t' < haltTime M s c, (streamRun M s t' c).stopped = false := by
  classical
  simp only [haltTime, h, ↓reduceDIte]
  refine ⟨Nat.find_spec h, fun t' ht' => ?_⟩
  have := Nat.find_min h ht'
  simpa using this

/-- Unbounded simulation (fuel register empty and unused). -/
theorem Spec.sim {M : StreamMachine} {lay : SimLayout} {mode : SimMode} (mode' : Bool)
    (hb : mode.bounded = false) :
    Spec (Frag.sim M lay mode (if mode' then M.qStart else M.rStart))
      (fun s d => SimEntry M lay mode' 0 d ∧
        ∃ t, (streamRun M (simIn lay mode s d) t (initialCfg M mode')).stopped = true)
      (fun s d => simData M lay mode d
        (streamRun M (simIn lay mode s d) (haltTime M (simIn lay mode s d) (initialCfg M mode'))
          (initialCfg M mode')) 0)
      (fun s d => 4 * haltTime M (simIn lay mode s d) (initialCfg M mode') + 1) := by
  intro P base hP s d hd
  obtain ⟨⟨hlay, hregs⟩, hex⟩ := hd
  obtain ⟨hstop, _⟩ := haltTime_spec M (simIn lay mode s d) (initialCfg M mode') hex
  have := sim_complete mode' hP s (d.regs.getD lay.pr []) (d.regs.getD lay.ad []) 0 (d.at base)
    rfl rfl hlay hregs hb (haltTime M (simIn lay mode s d) (initialCfg M mode'))
    (by simpa [simIn, simInputs, Data.at] using hstop)
  refine this.of_eq ?_
  simp only [simCfg, simPc, simData, Data.at, Frag.sim, simIn]
  have hs : (streamRun M (simInputs mode s (d.regs.getD lay.pr []) (d.regs.getD lay.ad [])
      { pc := base, regs := d.regs, programCursor := d.pcur, adviceCursor := d.acur,
        coinCursor := d.ccur, output := d.output, stopped := false })
      (haltTime M (simInputs mode s (d.regs.getD lay.pr []) (d.regs.getD lay.ad [])
        { pc := 0, regs := d.regs, programCursor := d.pcur, adviceCursor := d.acur,
          coinCursor := d.ccur, output := d.output, stopped := false }) (initialCfg M mode'))
      (initialCfg M mode')).stopped = true := by
    simpa [simIn, simInputs, Data.at] using hstop
  simp only [simInputs] at hs ⊢
  simp only [hs, ↓reduceIte, simExit]
  congr 1; omega

open Classical in
/-- The step at which a bounded simulation with fuel `N` stops: the first halting time
if it is at most `N`, otherwise `N`. -/
noncomputable def boundedStop (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (N : ℕ) : ℕ :=
  if ∃ t, t ≤ N ∧ (streamRun M s t c).stopped = true then haltTime M s c else N

/-- `boundedStop` is at most the fuel `N`; the run at `N` equals the run at `boundedStop`;
the machine has not stopped before it, and it has stopped there if it is below `N`. -/
theorem boundedStop_spec (M : StreamMachine) (s : StreamInputs) (c : StreamCfg) (N : ℕ) :
    boundedStop M s c N ≤ N ∧
    streamRun M s N c = streamRun M s (boundedStop M s c N) c ∧
    (∀ t' < boundedStop M s c N, (streamRun M s t' c).stopped = false) ∧
    (boundedStop M s c N < N → (streamRun M s (boundedStop M s c N) c).stopped = true) := by
  classical
  unfold boundedStop
  split_ifs with h
  · obtain ⟨t₁, ht₁N, ht₁⟩ := h
    have hex : ∃ t, (streamRun M s t c).stopped = true := ⟨t₁, ht₁⟩
    obtain ⟨hstop, hmin⟩ := haltTime_spec M s c hex
    have hle : haltTime M s c ≤ N := by
      by_contra hlt
      have := hmin t₁ (by omega)
      rw [ht₁] at this; cases this
    exact ⟨hle, streamRun_frozen _ _ _ _ _ hstop hle, hmin, fun _ => hstop⟩
  · push Not at h
    refine ⟨le_refl _, rfl, fun t' ht' => ?_, fun h' => absurd h' (lt_irrefl _)⟩
    have := h t' (by omega)
    simpa using this

/-- Bounded simulation with the fuel register holding `N` units. -/
theorem Spec.simBounded {M : StreamMachine} {lay : SimLayout} {mode : SimMode} (mode' : Bool)
    (hb : mode.bounded = true) :
    Spec (Frag.sim M lay mode (if mode' then M.qStart else M.rStart))
      (fun _ d => SimEntry M lay mode' (d.regs.getD lay.fuel []).length d)
      (fun s d => simData M lay mode d
        (streamRun M (simIn lay mode s d)
          (boundedStop M (simIn lay mode s d) (initialCfg M mode') (d.regs.getD lay.fuel []).length)
          (initialCfg M mode'))
        ((d.regs.getD lay.fuel []).length -
          boundedStop M (simIn lay mode s d) (initialCfg M mode') (d.regs.getD lay.fuel []).length))
      (fun _ d => 4 * (d.regs.getD lay.fuel []).length + 2) := by
  intro P base hP s d hd
  beta_reduce
  obtain ⟨hlay, hregs⟩ := hd
  have hsM : simInputs mode s (d.regs.getD lay.pr []) (d.regs.getD lay.ad []) (d.at base) =
      simIn lay mode s d := by simp [simIn, simInputs, Data.at]
  obtain ⟨hle, _, hmin, hlt⟩ := boundedStop_spec M (simIn lay mode s d) (initialCfg M mode')
    (d.regs.getD lay.fuel []).length
  have hA := sim_enter mode' hP s (d.regs.getD lay.pr []) (d.regs.getD lay.ad [])
    (d.regs.getD lay.fuel []).length (d.at base) rfl rfl hregs
  generalize hN : (d.regs.getD lay.fuel []).length = N at *
  generalize ht' : boundedStop M (simIn lay mode s d) (initialCfg M mode') N = t' at *
  have hB := sim_run_lemma hP s (d.regs.getD lay.pr []) (d.regs.getD lay.ad []) d.regs (d.at base)
    hlay t' (initialCfg M mode') N (by simp [initialCfg])
    (fun t'' ht'' => by rw [hsM]; exact hmin t'' ht'') (fun _ => hle)
  rw [hsM] at hB
  simp only [hb, ↓reduceIte] at hB
  by_cases hst : (streamRun M (simIn lay mode s d) t' (initialCfg M mode')).stopped = true
  · refine (hA.trans hB).mono (by omega) |>.of_eq ?_
    simp only [simCfg, simPc, hst, ↓reduceIte, simData, Data.at, Frag.sim, simExit]
    congr 1
    omega
  · have hns : (streamRun M (simIn lay mode s d) t' (initialCfg M mode')).stopped = false := by
      simpa using hst
    have ht'N : t' = N := by
      by_contra hne
      exact hst (hlt (lt_of_le_of_ne hle hne))
    subst ht'N
    have hC := sim_out_of_fuel (start := if mode' then M.qStart else M.rStart) hP s
      (d.regs.getD lay.pr []) (d.regs.getD lay.ad []) d.regs (d.at base) hlay hb _ hns
    simp only [Nat.sub_self] at hB ⊢
    refine ((hA.trans hB).trans hC).mono (by omega) |>.of_eq ?_
    simp only [simCfg, simPc, simData, Data.at, Frag.sim, simExit]
    congr 1
    omega

/-! ## Uniformly bounded loops -/

/-- If the bodies of a `forPop` loop cost at most `C` on every state satisfying an invariant
preserved by popping and by the bodies, the loop over a word `w` costs at most
`(C + 2) * |w| + 1`. -/
theorem forPopBound_le {r : ℕ} {G₀ G₁ : StreamInputs → Data → Data}
    {B₀ B₁ : StreamInputs → Data → ℕ} {s : StreamInputs} {pre : StreamInputs → Data → Prop} (C : ℕ)
    (hpop : ∀ d w, pre s d → pre s { d with regs := d.regs.set r w })
    (hstay : ∀ d, pre s d → pre s (G₀ s d) ∧ pre s (G₁ s d))
    (hB : ∀ d, pre s d → B₀ s d ≤ C ∧ B₁ s d ≤ C) :
    ∀ (w : Word) (d : Data), pre s d →
      forPopBound r G₀ G₁ B₀ B₁ s w d ≤ (C + 2) * w.length + 1 := by
  intro w
  induction w with
  | nil => intro d _; simp [forPopBound]
  | cons b w ih =>
    intro d hd
    have hd₁ := hpop d w hd
    have h₁ := hB _ hd₁
    cases b
    · have := ih _ (hstay _ hd₁).1
      simp only [forPopBound, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      nlinarith [h₁.1]
    · have := ih _ (hstay _ hd₁).2
      simp only [forPopBound, ↓reduceIte, List.length_cons]
      nlinarith [h₁.2]

/-! ## Reading a whole stream into a register -/

/-- Read the rest of the program stream, pushing each bit on `dst` (so `dst` receives the
remaining word reversed). -/
def Frag.readProgramRev (dst : ℕ) : Frag :=
  ⟨fun base =>
    [.program (base + 3) (base + 1) (base + 2), .push dst false base, .push dst true base],
   3, fun _ => rfl⟩

/-- Specification of `Frag.readProgramRev`: the rest `W.drop d.pcur` of the program word is
pushed onto `dst` reversed, in at most `2 * (|W| - d.pcur) + 1` steps. -/
theorem Spec.readProgramRev (dst : ℕ) (W : Word) :
    Spec (Frag.readProgramRev dst)
      (fun s d => d.pcur ≤ W.length ∧ ∀ i, d.pcur ≤ i → s.program i = W[i]?)
      (fun _ d => { d with pcur := W.length + 1,
                           regs := d.regs.set dst ((W.drop d.pcur).reverse ++ d.regs.getD dst []) })
      (fun _ d => 2 * (W.length - d.pcur) + 1) := by
  intro P base hP s d hd
  beta_reduce
  have e0 : P[base]? = some (.program (base + 3) (base + 1) (base + 2)) := by
    simpa [Frag.readProgramRev] using hP 0 (by simp [Frag.readProgramRev])
  have e1 : P[base + 1]? = some (.push dst false base) := by
    simpa [Frag.readProgramRev] using hP 1 (by simp [Frag.readProgramRev])
  have e2 : P[base + 2]? = some (.push dst true base) := by
    simpa [Frag.readProgramRev] using hP 2 (by simp [Frag.readProgramRev])
  obtain ⟨hle, hprog⟩ := hd
  generalize hk : W.length - d.pcur = k
  induction k generalizing d with
  | zero =>
    have hpc : d.pcur = W.length := by omega
    have hnone : s.program d.pcur = none := by
      rw [hprog d.pcur le_rfl, hpc]; simp
    refine (reach_ins (s := s) (x := d.at base) rfl rfl e0).of_eq ?_
    simp only [stepIns, Data.at, hnone, streamBranch]
    simp only [hpc, List.drop_length, List.reverse_nil, List.nil_append, set_getD_self,
      Frag.readProgramRev]
  | succ k ih =>
    have hlt : d.pcur < W.length := by omega
    have hb : s.program d.pcur = some (W[d.pcur]'hlt) := by
      rw [hprog d.pcur le_rfl, List.getElem?_eq_getElem hlt]
    let d₁ : Data :=
      { d with pcur := d.pcur + 1, regs := d.regs.set dst (W[d.pcur]'hlt :: d.regs.getD dst []) }
    have hB : Reach P s (d.at base) (d₁.at base) 2 := by
      have hA := reach_ins (s := s) (x := d.at base) rfl rfl e0
      cases hbv : W[d.pcur]'hlt
      · have hA' : Reach P s (d.at base) ({ d with pcur := d.pcur + 1 }.at (base + 1)) 1 :=
          hA.of_eq (by simp [stepIns, Data.at, hb, hbv, streamBranch])
        have hC := reach_ins (s := s) (x := { d with pcur := d.pcur + 1 }.at (base + 1)) rfl rfl e1
        exact (hA'.trans hC).of_eq (by simp [stepIns, Data.at, d₁, hbv])
      · have hA' : Reach P s (d.at base) ({ d with pcur := d.pcur + 1 }.at (base + 2)) 1 :=
          hA.of_eq (by simp [stepIns, Data.at, hb, hbv, streamBranch])
        have hC := reach_ins (s := s) (x := { d with pcur := d.pcur + 1 }.at (base + 2)) rfl rfl e2
        exact (hA'.trans hC).of_eq (by simp [stepIns, Data.at, d₁, hbv])
    have hC := ih d₁ (by simp [d₁]; omega) (fun i hi => hprog i (by simp [d₁] at hi; omega))
      (by simp [d₁]; omega)
    refine (hB.trans hC).mono (by omega) |>.of_eq ?_
    simp only [d₁, Data.at, Frag.readProgramRev]
    congr 1
    rw [List.set_set]
    by_cases hdst : dst < d.regs.length
    · rw [getD_set_same _ _ _ hdst, List.drop_eq_getElem_cons hlt, List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]

/-- Read the rest of the advice stream, pushing each bit on `dst`. -/
def Frag.readAdviceRev (dst : ℕ) : Frag :=
  ⟨fun base =>
    [.advice (base + 3) (base + 1) (base + 2), .push dst false base, .push dst true base],
   3, fun _ => rfl⟩

/-- Specification of `Frag.readAdviceRev`: the rest of the advice stream is pushed onto `dst`
reversed, in at most `2 * (|advice| - d.acur) + 1` steps. -/
theorem Spec.readAdviceRev (dst : ℕ) :
    Spec (Frag.readAdviceRev dst)
      (fun s d => d.acur ≤ s.advice.length)
      (fun s d => { d with acur := s.advice.length + 1,
                           regs := d.regs.set dst
                             ((s.advice.drop d.acur).reverse ++ d.regs.getD dst []) })
      (fun s d => 2 * (s.advice.length - d.acur) + 1) := by
  intro P base hP s d hd
  beta_reduce
  have e0 : P[base]? = some (.advice (base + 3) (base + 1) (base + 2)) := by
    simpa [Frag.readAdviceRev] using hP 0 (by simp [Frag.readAdviceRev])
  have e1 : P[base + 1]? = some (.push dst false base) := by
    simpa [Frag.readAdviceRev] using hP 1 (by simp [Frag.readAdviceRev])
  have e2 : P[base + 2]? = some (.push dst true base) := by
    simpa [Frag.readAdviceRev] using hP 2 (by simp [Frag.readAdviceRev])
  generalize hk : s.advice.length - d.acur = k
  induction k generalizing d with
  | zero =>
    have hpc : d.acur = s.advice.length := by omega
    have hnone : s.advice[d.acur]? = none := by rw [hpc]; simp
    refine (reach_ins (s := s) (x := d.at base) rfl rfl e0).of_eq ?_
    simp only [stepIns, Data.at, hnone, streamBranch]
    simp only [hpc, List.drop_length, List.reverse_nil, List.nil_append, set_getD_self,
      Frag.readAdviceRev]
  | succ k ih =>
    have hlt : d.acur < s.advice.length := by omega
    have hb : s.advice[d.acur]? = some (s.advice[d.acur]'hlt) := List.getElem?_eq_getElem hlt
    let d₁ : Data :=
      { d with acur := d.acur + 1,
               regs := d.regs.set dst (s.advice[d.acur]'hlt :: d.regs.getD dst []) }
    have hB : Reach P s (d.at base) (d₁.at base) 2 := by
      have hA := reach_ins (s := s) (x := d.at base) rfl rfl e0
      cases hbv : s.advice[d.acur]'hlt
      · have hA' : Reach P s (d.at base) ({ d with acur := d.acur + 1 }.at (base + 1)) 1 :=
          hA.of_eq (by simp [stepIns, Data.at, hb, hbv, streamBranch])
        have hC := reach_ins (s := s) (x := { d with acur := d.acur + 1 }.at (base + 1)) rfl rfl e1
        exact (hA'.trans hC).of_eq (by simp [stepIns, Data.at, d₁, hbv])
      · have hA' : Reach P s (d.at base) ({ d with acur := d.acur + 1 }.at (base + 2)) 1 :=
          hA.of_eq (by simp [stepIns, Data.at, hb, hbv, streamBranch])
        have hC := reach_ins (s := s) (x := { d with acur := d.acur + 1 }.at (base + 2)) rfl rfl e2
        exact (hA'.trans hC).of_eq (by simp [stepIns, Data.at, d₁, hbv])
    have hC := ih d₁ (by simp [d₁]; omega) (by simp [d₁]; omega)
    refine (hB.trans hC).mono (by omega) |>.of_eq ?_
    simp only [d₁, Data.at, Frag.readAdviceRev]
    congr 1
    rw [List.set_set]
    by_cases hdst : dst < d.regs.length
    · rw [getD_set_same _ _ _ hdst, List.drop_eq_getElem_cons hlt, List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]

/-! ## While loops controlled by a flag register -/

/-- `whileFlag test flag body`: run `test` (which leaves a word in register `flag`), pop
`flag`; on `false` run `body` and repeat, otherwise exit. -/
def Frag.whileFlag (test : Frag) (flag : ℕ) (body : Frag) : Frag where
  code base :=
    let X := base + test.len + 2 + body.len
    test.code base ++ ([.pop flag X (base + test.len + 1) X] ++
      (body.code (base + test.len + 1) ++ [.jump base]))
  len := test.len + 2 + body.len
  len_eq b := by simp [test.len_eq, body.len_eq]; omega

/-- Reachability for `Frag.whileFlag`: if the `test` and `body` specifications hold along a
sequence of `k` continuing iterations followed by a stopping one, each costing at most `C`,
then the loop reaches the exit state in `(k + 1) * (2 * C + 3)` steps. -/
theorem reach_whileFlag {test body : Frag} {flag : ℕ} {preT preB : StreamInputs → Data → Prop}
    {GT GB : StreamInputs → Data → Data} {BT BB : StreamInputs → Data → ℕ}
    (hT : Spec test preT GT BT) (hB : Spec body preB GB BB)
    {P : List Instr} {base : ℕ} (hP : Placed P base ((Frag.whileFlag test flag body).code base))
    (s : StreamInputs) (C : ℕ) (k : ℕ) (seq : ℕ → Data) (E : Data)
    (hcont : ∀ i < k, preT s (seq i) ∧ BT s (seq i) ≤ C ∧ ∃ w,
      (GT s (seq i)).regs.getD flag [] = false :: w ∧
      preB s { GT s (seq i) with regs := (GT s (seq i)).regs.set flag w } ∧
      BB s { GT s (seq i) with regs := (GT s (seq i)).regs.set flag w } ≤ C ∧
      GB s { GT s (seq i) with regs := (GT s (seq i)).regs.set flag w } = seq (i + 1))
    (hstop : preT s (seq k) ∧ BT s (seq k) ≤ C ∧ ∃ w,
      (GT s (seq k)).regs.getD flag [] = true :: w ∧
      E = { GT s (seq k) with regs := (GT s (seq k)).regs.set flag w }) :
    Reach P s ((seq 0).at base) (E.at (base + (Frag.whileFlag test flag body).len))
      ((k + 1) * (2 * C + 3)) := by
  have hPT : Placed P base (test.code base) := hP.left
  have r1 := hP.right
  simp only [test.len_eq] at r1
  have hpop : P[base + test.len]? = some (.pop flag (base + test.len + 2 + body.len)
      (base + test.len + 1) (base + test.len + 2 + body.len)) := by
    simpa using r1 0 (by simp)
  have r2 := r1.right
  simp only [List.length_singleton] at r2
  have hPB : Placed P (base + test.len + 1) (body.code (base + test.len + 1)) := r2.left
  have r3 := r2.right
  simp only [body.len_eq] at r3
  have hjmp : P[base + test.len + 1 + body.len]? = some (.jump base) := by
    simpa using r3 0 (by simp)
  have hlen : (Frag.whileFlag test flag body).len = test.len + 2 + body.len := rfl
  -- prove by induction from the end: from seq i reach E within (k - i + 1) * (C + 3)
  suffices h : ∀ j, j ≤ k → Reach P s ((seq (k - j)).at base)
      (E.at (base + (Frag.whileFlag test flag body).len)) ((j + 1) * (2 * C + 3)) by
    simpa using h k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hpre, hbt, w, hw, hE⟩ := hstop
    simp only [Nat.sub_zero]
    have hA := hT P base hPT s (seq k) hpre
    have hBp := reach_pop_cons (s := s) (x := (GT s (seq k)).at (base + test.len)) rfl rfl hpop hw
    refine (hA.trans hBp).mono (by nlinarith) |>.of_eq ?_
    simp [hE, Data.at, hlen]; omega
  | succ j ih =>
    intro hj
    have hi : k - (j + 1) < k := by omega
    obtain ⟨hpre, hbt, w, hw, hpreB, hbb, hnext⟩ := hcont (k - (j + 1)) hi
    have hA := hT P base hPT s (seq (k - (j + 1))) hpre
    have hBp := reach_pop_cons (s := s)
      (x := (GT s (seq (k - (j + 1)))).at (base + test.len)) rfl rfl hpop hw
    have hC := hB P (base + test.len + 1) hPB s _ hpreB
    have hJ := reach_ins (s := s)
      (x := (GB s { GT s (seq (k - (j + 1))) with
        regs := (GT s (seq (k - (j + 1)))).regs.set flag w }).at
          (base + test.len + 1 + body.len)) rfl rfl hjmp
    have hrest := ih (by omega)
    rw [show k - j = k - (j + 1) + 1 by omega, ← hnext] at hrest
    have hBp' : Reach P s ((GT s (seq (k - (j + 1)))).at (base + test.len))
        ({ GT s (seq (k - (j + 1))) with
          regs := (GT s (seq (k - (j + 1)))).regs.set flag w }.at (base + test.len + 1)) 1 :=
      hBp.of_eq (by simp [Data.at])
    have hJ' : Reach P s
        ((GB s { GT s (seq (k - (j + 1))) with
          regs := (GT s (seq (k - (j + 1)))).regs.set flag w }).at
            (base + test.len + 1 + body.len))
        ((GB s { GT s (seq (k - (j + 1))) with
          regs := (GT s (seq (k - (j + 1)))).regs.set flag w }).at base) 1 :=
      hJ.of_eq (by simp [stepIns, Data.at])
    refine ((((hA.trans hBp').trans hC).trans hJ').trans hrest).mono ?_
    nlinarith

end RM
end HiraharaNanashima
