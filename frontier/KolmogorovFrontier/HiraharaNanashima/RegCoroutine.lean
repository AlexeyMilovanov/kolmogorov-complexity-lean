/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.Cobham
public import KolmogorovFrontier.HiraharaNanashima.RegLib

/-!
# FP coroutines as stream machines

A coroutine is given by polynomial-time register operations `init`, `next`, `ask`,
`done`, `out`; it requests a private coin exactly when `ask` holds. The register
machine below reads its input and advice, runs the coroutine with coins taken from
the coin stream on demand, and emits `out` of the final register. It is compiled to
a stream machine with a polynomial step bound.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-- Register file of the coroutine machine: seven named registers and a scratch frame. -/
def cregs (input z st flag b outw tmp : Word) (K : ℕ) : List Word :=
  [input, z, st, flag, b, outw, tmp] ++ List.replicate K []

/-- The register file `cregs` has `7 + K` registers. -/
theorem cregs_length (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).length = 7 + K := by
  simp [cregs]; omega

/-- The scratch frame registers `7, …, 6 + K` of `cregs` are empty. -/
theorem cregs_frame (input z st flag b outw tmp : Word) (K : ℕ) :
    ∀ i, 7 ≤ i → i < 7 + K → (cregs input z st flag b outw tmp K).getD i [] = [] := by
  intro i h1 h2
  simp only [cregs, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp [show i - 7 < K by omega]

/-- Register `0` of `cregs` holds the input. -/
@[simp] theorem cregs_get0 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 0 [] = input := rfl
/-- Register `1` of `cregs` holds the advice. -/
@[simp] theorem cregs_get1 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 1 [] = z := rfl
/-- Register `2` of `cregs` holds the coroutine state. -/
@[simp] theorem cregs_get2 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 2 [] = st := rfl
/-- Register `3` of `cregs` holds the flag. -/
@[simp] theorem cregs_get3 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 3 [] = flag := rfl
/-- Register `4` of `cregs` holds the current bit. -/
@[simp] theorem cregs_get4 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 4 [] = b := rfl
/-- Register `5` of `cregs` holds the output word. -/
@[simp] theorem cregs_get5 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 5 [] = outw := rfl
/-- Register `6` of `cregs` is the temporary register. -/
@[simp] theorem cregs_get6 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).getD 6 [] = tmp := rfl

/-- Register `0` of `cregs`, read with `[·]?`, is the input. -/
@[simp] theorem cregs_getElem?0 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[0]? = some input := rfl
/-- Register `1` of `cregs`, read with `[·]?`, is the advice. -/
@[simp] theorem cregs_getElem?1 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[1]? = some z := rfl
/-- Register `2` of `cregs`, read with `[·]?`, is the coroutine state. -/
@[simp] theorem cregs_getElem?2 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[2]? = some st := rfl
/-- Register `3` of `cregs`, read with `[·]?`, is the flag. -/
@[simp] theorem cregs_getElem?3 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[3]? = some flag := rfl
/-- Register `4` of `cregs`, read with `[·]?`, is the current bit. -/
@[simp] theorem cregs_getElem?4 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[4]? = some b := rfl
/-- Register `5` of `cregs`, read with `[·]?`, is the output word. -/
@[simp] theorem cregs_getElem?5 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[5]? = some outw := rfl
/-- Register `6` of `cregs`, read with `[·]?`, is the temporary register. -/
@[simp] theorem cregs_getElem?6 (input z st flag b outw tmp : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K)[6]? = some tmp := rfl

/-- Overwriting register `0` of `cregs` replaces the input. -/
@[simp] theorem cregs_set0 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 0 w = cregs w z st flag b outw tmp K := rfl
/-- Overwriting register `1` of `cregs` replaces the advice. -/
@[simp] theorem cregs_set1 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 1 w = cregs input w st flag b outw tmp K := rfl
/-- Overwriting register `2` of `cregs` replaces the coroutine state. -/
@[simp] theorem cregs_set2 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 2 w = cregs input z w flag b outw tmp K := rfl
/-- Overwriting register `3` of `cregs` replaces the flag. -/
@[simp] theorem cregs_set3 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 3 w = cregs input z st w b outw tmp K := rfl
/-- Overwriting register `4` of `cregs` replaces the current bit. -/
@[simp] theorem cregs_set4 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 4 w = cregs input z st flag w outw tmp K := rfl
/-- Overwriting register `5` of `cregs` replaces the output word. -/
@[simp] theorem cregs_set5 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 5 w = cregs input z st flag b w tmp K := rfl
/-- Overwriting register `6` of `cregs` replaces the temporary register. -/
@[simp] theorem cregs_set6 (input z st flag b outw tmp w : Word) (K : ℕ) :
    (cregs input z st flag b outw tmp K).set 6 w = cregs input z st flag b outw w K := rfl

/-- The all-empty register file of length `7 + K` is `cregs` with empty named registers. -/
theorem cregs_init (K : ℕ) : List.replicate (7 + K) ([] : Word) = cregs [] [] [] [] [] [] [] K := by
  simp [cregs, List.replicate_add]

/-! ## Helpers for concrete-data reasoning -/

/-- If the sequential composition of `F` and `G` is placed in a program, so is `F`. -/
theorem Placed.fseq_left {P : List Instr} {base : ℕ} {F G : Frag}
    (h : Placed P base ((F ;; G).code base)) : Placed P base (F.code base) := Placed.left h

/-- If the sequential composition of `F` and `G` is placed in a program, so is `G`, right
after `F`. -/
theorem Placed.fseq_right {P : List Instr} {base : ℕ} {F G : Frag}
    (h : Placed P base ((F ;; G).code base)) : Placed P (base + F.len) (G.code (base + F.len)) := by
  have := Placed.right h
  rwa [F.len_eq] at this

/-- A placed fragment with a specification takes a configuration satisfying the precondition to
the configuration with the postcondition data, within the bound `B`, after the fragment. -/
theorem Spec.reach_of {F : Frag} {pre : StreamInputs → Data → Prop}
    {post : StreamInputs → Data → Data}
    {B : StreamInputs → Data → ℕ} (h : Spec F pre post B) {P : List Instr} {base : ℕ}
    (hP : Placed P base (F.code base)) {s : StreamInputs} {d d' : Data} (hd : pre s d)
    (hpost : post s d = d') : Reach P s (d.at base) (d'.at (base + F.len)) (B s d) :=
  (h P base hP s d hd).of_eq (by rw [hpost])

/-! ## Loading the input and advice -/

/-- The fragment that loads the input into register `0` and the advice into register `1`. -/
def Frag.coLoad : Frag :=
  Frag.readProgramRev 6 ;; (Frag.moveRev 6 0 ;; (Frag.readAdviceRev 6 ;; Frag.moveRev 6 1))

/-- Running `coLoad` from empty registers puts the input and advice in registers `0` and `1`,
in at most `4 * |input| + 4 * |z| + 4` steps. -/
theorem coLoad_reach {P : List Instr} {base : ℕ} (hP : Placed P base (Frag.coLoad.code base))
    (input z : Word) (coins : ℕ → Bool) (K : ℕ) :
    Reach P ⟨fun i => input[i]?, z, coins⟩
      ((⟨cregs [] [] [] [] [] [] [] K, 0, 0, 0, []⟩ : Data).at base)
      ((⟨cregs input z [] [] [] [] [] K, input.length + 1, z.length + 1, 0, []⟩ : Data).at
        (base + Frag.coLoad.len))
      (4 * input.length + 4 * z.length + 4) := by
  have hP1 := hP.fseq_left
  have hP2 := hP.fseq_right.fseq_left
  have hP3 := hP.fseq_right.fseq_right.fseq_left
  have hP4 := hP.fseq_right.fseq_right.fseq_right
  have h1 := (Spec.readProgramRev 6 input).reach_of hP1
    (s := ⟨fun i => input[i]?, z, coins⟩) (d := ⟨cregs [] [] [] [] [] [] [] K, 0, 0, 0, []⟩)
    (d' := ⟨cregs [] [] [] [] [] [] input.reverse K, input.length + 1, 0, 0, []⟩)
    ⟨by simp, fun i _ => rfl⟩ (by simp)
  have h2 := (Spec.moveRev 6 0 (by decide)).reach_of hP2
    (s := ⟨fun i => input[i]?, z, coins⟩)
    (d := ⟨cregs [] [] [] [] [] [] input.reverse K, input.length + 1, 0, 0, []⟩)
    (d' := ⟨cregs input [] [] [] [] [] [] K, input.length + 1, 0, 0, []⟩)
    ⟨by simp [cregs_length]; omega, by simp [cregs_length]⟩ (by simp)
  have h3 := (Spec.readAdviceRev 6).reach_of hP3
    (s := ⟨fun i => input[i]?, z, coins⟩)
    (d := ⟨cregs input [] [] [] [] [] [] K, input.length + 1, 0, 0, []⟩)
    (d' := ⟨cregs input [] [] [] [] [] z.reverse K, input.length + 1, z.length + 1, 0, []⟩)
    (by simp) (by simp)
  have h4 := (Spec.moveRev 6 1 (by decide)).reach_of hP4
    (s := ⟨fun i => input[i]?, z, coins⟩)
    (d := ⟨cregs input [] [] [] [] [] z.reverse K, input.length + 1, z.length + 1, 0, []⟩)
    (d' := ⟨cregs input z [] [] [] [] [] K, input.length + 1, z.length + 1, 0, []⟩)
    ⟨by simp [cregs_length]; omega, by simp [cregs_length]; omega⟩ (by simp)
  refine (((h1.trans h2).trans h3).trans h4).mono ?_ |>.of_eq ?_
  · simp only [Nat.sub_zero, cregs_get6, List.length_reverse]
    omega
  · simp only [Frag.coLoad, Frag.seq, Frag.readProgramRev, Frag.moveRev, Frag.readAdviceRev,
      Nat.add_assoc]

/-! ## Emitting a register -/

/-- Emitting register `5` letter by letter appends its content `w` to the output and empties
the register. -/
theorem emitLoop_post (s : StreamInputs) :
    ∀ (w : Word) (d : Data), 5 < d.regs.length → d.regs.getD 5 [] = w →
      forPopPost 5 (fun _ d => { d with output := d.output ++ [false] })
        (fun _ d => { d with output := d.output ++ [true] }) s w d =
      { d with regs := d.regs.set 5 [], output := d.output ++ w } := by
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

/-- Specification of the loop that emits register `5` bit by bit, with a linear step bound. -/
theorem emitLoop_spec :
    Spec (Frag.forPop 5 (Frag.emit false) (Frag.emit true)) (fun _ d => 5 < d.regs.length)
      (fun s d => forPopPost 5 (fun _ d => { d with output := d.output ++ [false] })
        (fun _ d => { d with output := d.output ++ [true] }) s (d.regs.getD 5 []) d)
      (fun s d => forPopBound 5 (fun _ d => { d with output := d.output ++ [false] })
        (fun _ d => { d with output := d.output ++ [true] }) (fun _ _ => 1) (fun _ _ => 1) s
        (d.regs.getD 5 []) d) :=
  Spec.forPop ((Spec.emit false).mono (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
    ((Spec.emit true).mono (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (fun _ _ h => h)
    (fun _ d w h => by simpa using h) (fun _ _ h => ⟨h, h⟩) (fun _ _ _ => ⟨rfl, rfl⟩)

/-! ## One coroutine tick -/

/-- One coroutine tick: evaluate `ask` into the flag register, fetch a bit (a private coin when
the flag is set, `false` otherwise) into register `4`, then apply `next` and clear register `4`. -/
def Frag.coBody (Fa Fn : Frag) : Frag :=
  Fa ;; (Frag.ifPop 3 Frag.empty (Frag.push 4 false)
    (Frag.ifCoin (Frag.push 4 false) (Frag.push 4 true)) ;; (Fn ;; Frag.clear 4))

/-- One tick `coBody` replaces the state `st` by `next st bit`, with `bit` the next coin if
`ask st` and `false` otherwise, and advances the coin counter accordingly. -/
theorem coBody_reach {Fa Fn : Frag} {ask : Word → Bool} {next : Word → Bool → Word}
    {K Ka Kn Aa An ea en : ℕ} (hKa : Ka ≤ K) (hKn : Kn ≤ K)
    (Sa : Spec Fa
      (fun _ d => 7 + Ka ≤ d.regs.length ∧ ∀ i, 7 ≤ i → i < 7 + Ka → d.regs.getD i [] = [])
      (fun _ d => { d with
        regs := d.regs.set 3
          ((fun v : Fin 1 → Word => [ask (v 0)]) (fun i => d.regs.getD (![2] i) [])) })
      (fun _ d => Aa * (∑ i : Fin 1, (d.regs.getD (![2] i) []).length +
        (d.regs.getD 3 []).length + 1) ^ ea))
    (Sn : Spec Fn
      (fun _ d => 7 + Kn ≤ d.regs.length ∧ ∀ i, 7 ≤ i → i < 7 + Kn → d.regs.getD i [] = [])
      (fun _ d => { d with
        regs := d.regs.set 2
          ((fun v : Fin 2 → Word => next (v 0) ((v 1).headD false))
            (fun i => d.regs.getD (![2, 4] i) [])) })
      (fun _ d => An * (∑ i : Fin 2, (d.regs.getD (![2, 4] i) []).length +
        (d.regs.getD 2 []).length + 1) ^ en))
    {P : List Instr} {base : ℕ} (hP : Placed P base ((Frag.coBody Fa Fn).code base))
    (s : StreamInputs) (inp zz st : Word) (pc ac cc : ℕ) (o : Word) :
    Reach P s ((⟨cregs inp zz st [] [] [] [] K, pc, ac, cc, o⟩ : Data).at base)
      ((⟨cregs inp zz (next st (if ask st then s.coins cc else false)) [] [] [] [] K, pc, ac,
          cc + (if ask st then 1 else 0), o⟩ : Data).at (base + (Frag.coBody Fa Fn).len))
      (Aa * (st.length + 1) ^ ea + 5 + An * (2 * st.length + 2) ^ en + 2) := by
  have hP1 := hP.fseq_left
  have hP2 := hP.fseq_right.fseq_left
  have hP3 := hP.fseq_right.fseq_right.fseq_left
  have hP4 := hP.fseq_right.fseq_right.fseq_right
  have hframe : ∀ (a b c d e f g : Word) (Kx : ℕ), Kx ≤ K →
      7 + Kx ≤ (cregs a b c d e f g K).length ∧
      ∀ i, 7 ≤ i → i < 7 + Kx → (cregs a b c d e f g K).getD i [] = [] := by
    intro a b c d e f g Kx hKx
    exact ⟨by rw [cregs_length]; omega, fun i h1 h2 => cregs_frame a b c d e f g K i h1 (by omega)⟩
  -- the ask call
  have h1 := Sa.reach_of hP1 (s := s) (d := ⟨cregs inp zz st [] [] [] [] K, pc, ac, cc, o⟩)
    (d' := ⟨cregs inp zz st [ask st] [] [] [] K, pc, ac, cc, o⟩) (hframe _ _ _ _ _ _ _ _ hKa)
    (by simp)
  -- the branch: produce the bit in register 4
  let bit := if ask st then s.coins cc else false
  have h2 : Reach P s
      ((⟨cregs inp zz st [ask st] [] [] [] K, pc, ac, cc, o⟩ : Data).at (base + Fa.len))
      ((⟨cregs inp zz st [] [bit] [] [] K, pc, ac, cc + (if ask st then 1 else 0), o⟩ : Data).at
        (base + Fa.len + (Frag.ifPop 3 Frag.empty (Frag.push 4 false)
          (Frag.ifCoin (Frag.push 4 false) (Frag.push 4 true))).len)) 5 := by
    have Sif := Spec.ifPop (r := 3) Spec.empty (Spec.push 4 false)
      (Spec.ifCoin (Spec.push 4 false) (Spec.push 4 true))
    refine (Sif.reach_of hP2 (s := s) (d := ⟨cregs inp zz st [ask st] [] [] [] K, pc, ac, cc, o⟩)
      (d' := ⟨cregs inp zz st [] [bit] [] [] K, pc, ac, cc + (if ask st then 1 else 0), o⟩)
      ?_ ?_).mono ?_
    · simp only [ifPopPre, cregs_get3]
      cases ask st <;> simp
    · simp only [ifPopPost, cregs_get3, bit]
      cases ha : ask st <;> cases hc : s.coins cc <;> simp [cregs_set3, cregs_set4, hc]
    · simp only [ifPopBound, cregs_get3]
      cases ask st <;> cases s.coins cc <;> simp
  -- the next call
  have h3 := Sn.reach_of hP3 (s := s)
    (d := ⟨cregs inp zz st [] [bit] [] [] K, pc, ac, cc + (if ask st then 1 else 0), o⟩)
    (d' := ⟨cregs inp zz (next st bit) [] [bit] [] [] K, pc, ac, cc + (if ask st then 1 else 0), o⟩)
    (hframe _ _ _ _ _ _ _ _ hKn) (by simp)
  -- clear register 4
  have h4 := (Spec.clear 4).reach_of hP4 (s := s)
    (d := ⟨cregs inp zz (next st bit) [] [bit] [] [] K, pc, ac, cc + (if ask st then 1 else 0), o⟩)
    (d' := ⟨cregs inp zz (next st bit) [] [] [] [] K, pc, ac, cc + (if ask st then 1 else 0), o⟩)
    trivial (by simp)
  refine (((h1.trans h2).trans h3).trans h4).mono ?_ |>.of_eq ?_
  · dsimp only
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      cregs_get2, cregs_get3, cregs_get4, List.length_nil, List.length_singleton,
      Nat.add_zero]
    have h' : An * (st.length + 1 + st.length + 1) ^ en ≤ An * (2 * st.length + 2) ^ en := by
      apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega
    omega
  · simp only [Frag.coBody, Frag.seq, Nat.add_assoc, bit]

/-- Specification of `coBody` on register files of the form `cregs`, with a bound polynomial in
the length of the state. -/
theorem coBody_spec {Fa Fn : Frag} {ask : Word → Bool} {next : Word → Bool → Word}
    {K Ka Kn Aa An ea en : ℕ} (hKa : Ka ≤ K) (hKn : Kn ≤ K)
    (Sa : Spec Fa
      (fun _ d => 7 + Ka ≤ d.regs.length ∧ ∀ i, 7 ≤ i → i < 7 + Ka → d.regs.getD i [] = [])
      (fun _ d => { d with
        regs := d.regs.set 3
          ((fun v : Fin 1 → Word => [ask (v 0)]) (fun i => d.regs.getD (![2] i) [])) })
      (fun _ d => Aa * (∑ i : Fin 1, (d.regs.getD (![2] i) []).length +
        (d.regs.getD 3 []).length + 1) ^ ea))
    (Sn : Spec Fn
      (fun _ d => 7 + Kn ≤ d.regs.length ∧ ∀ i, 7 ≤ i → i < 7 + Kn → d.regs.getD i [] = [])
      (fun _ d => { d with
        regs := d.regs.set 2
          ((fun v : Fin 2 → Word => next (v 0) ((v 1).headD false))
            (fun i => d.regs.getD (![2, 4] i) [])) })
      (fun _ d => An * (∑ i : Fin 2, (d.regs.getD (![2, 4] i) []).length +
        (d.regs.getD 2 []).length + 1) ^ en)) :
    Spec (Frag.coBody Fa Fn) (fun _ d => ∃ inp zz st, d.regs = cregs inp zz st [] [] [] [] K)
      (fun s d => ⟨cregs (d.regs.getD 0 []) (d.regs.getD 1 [])
          (next (d.regs.getD 2 []) (if ask (d.regs.getD 2 []) then s.coins d.ccur else false))
          [] [] [] [] K, d.pcur, d.acur, d.ccur + (if ask (d.regs.getD 2 []) then 1 else 0),
          d.output⟩)
      (fun _ d => Aa * ((d.regs.getD 2 []).length + 1) ^ ea + 5 +
        An * (2 * (d.regs.getD 2 []).length + 2) ^ en + 2) := by
  intro P base hP s d hd
  obtain ⟨inp, zz, st, hregs⟩ := hd
  obtain ⟨regs, pc, ac, cc, o⟩ := d
  simp only at hregs
  subst hregs
  simpa using coBody_reach hKa hKn Sa Sn hP s inp zz st pc ac cc o

/-- The coroutine run stays fixed once `done` holds. -/
theorem tick_fixed {done ask : Word → Bool} {next : Word → Bool → Word} {coins : ℕ → Bool}
    (st : Word × ℕ) (h : done st.1 = true) :
    (fun st : Word × ℕ => if done st.1 then st else
      (next st.1 (if ask st.1 then coins st.2 else false),
        st.2 + if ask st.1 then 1 else 0)) st = st := by
  simp [h]

/-- The five phase bounds of the coroutine machine add up to a single bound `A0 * M`. -/
theorem coroutine_arith (tRM X1 X2 X3 X4 X5 M Ai CC Ao Al A0 : ℕ)
    (h : tRM ≤ X1 + X2 + X3 + X4 + X5 + 1) (b1 : X1 ≤ 4 * M) (b2 : X2 ≤ Ai * M)
    (b3 : X3 ≤ (2 * CC + 3) * M) (b4 : X4 ≤ Ao * M) (b5 : X5 ≤ (3 * Al + 1) * M) (b6 : 1 ≤ M)
    (hA0 : A0 = 4 + Ai + (2 * CC + 3) + Ao + 3 * Al + 3) : tRM ≤ A0 * M := by
  subst hA0
  have : (4 + Ai + (2 * CC + 3) + Ao + 3 * Al + 3) * M =
      4 * M + Ai * M + (2 * CC + 3) * M + Ao * M + (3 * Al + 1) * M + M + M := by ring
  rw [this]
  omega

/-! ## The coroutine machine -/

/-- A coroutine with polynomial-time `init`, `next`, `ask`, `done`, `out` is simulated by a
stream machine: if it halts after `t` ticks with states of length at most `W`, the machine
stops within polynomially many steps in `t + W + |input| + |z|` and outputs `out` of the
final state. -/
theorem rm_register_coroutine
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
  classical
  have cinit : Complexity.Cobham (fun v : Fin 2 → Word => init (v 0) (v 1)) :=
    Complexity.Cobham.FPn_imp_cobham hinit
  have cnext : Complexity.Cobham (fun v : Fin 2 → Word => next (v 0) ((v 1).headD false)) :=
    Complexity.Cobham.FPn_imp_cobham hnext
  have cask : Complexity.Cobham (fun v : Fin 1 → Word => [ask (v 0)]) :=
    Complexity.FP_subset_CobhamFP hask
  have cdone : Complexity.Cobham (fun v : Fin 1 → Word => [done (v 0)]) :=
    Complexity.FP_subset_CobhamFP hdone
  have cout : Complexity.Cobham (fun v : Fin 1 → Word => out (v 0)) :=
    Complexity.FP_subset_CobhamFP hout
  obtain ⟨Ki, Ai, ei, hci⟩ := cobham_call cinit
  obtain ⟨Kn, An, en, hcn⟩ := cobham_call cnext
  obtain ⟨Ka, Aa, ea, hca⟩ := cobham_call cask
  obtain ⟨Kd, Ad, ed, hcd⟩ := cobham_call cdone
  obtain ⟨Ko, Ao, eo, hco⟩ := cobham_call cout
  obtain ⟨Al, el, hlenout⟩ := cobham_length_bound cout
  obtain ⟨gi, hgil, hgi⟩ := hci ![0, 1] 2 7 (by intro i; fin_cases i <;> decide) (by decide)
  obtain ⟨gn, hgnl, hgn⟩ := hcn ![2, 4] 2 7 (by intro i; fin_cases i <;> decide) (by decide)
  obtain ⟨ga, hgal, hga⟩ := hca ![2] 3 7 (by intro i; fin_cases i; decide) (by decide)
  obtain ⟨gd, hgdl, hgd⟩ := hcd ![2] 3 7 (by intro i; fin_cases i; decide) (by decide)
  obtain ⟨go, hgol, hgo⟩ := hco ![2] 5 7 (by intro i; fin_cases i; decide) (by decide)
  have Si := Spec.ofCall (f := fun v : Fin 2 → Word => init (v 0) (v 1)) hgil hgi
  have Sn := Spec.ofCall (f := fun v : Fin 2 → Word => next (v 0) ((v 1).headD false)) hgnl hgn
  have Sa := Spec.ofCall (f := fun v : Fin 1 → Word => [ask (v 0)]) hgal hga
  have Sd := Spec.ofCall (f := fun v : Fin 1 → Word => [done (v 0)]) hgdl hgd
  have So := Spec.ofCall (f := fun v : Fin 1 → Word => out (v 0)) hgol hgo
  set K := Ki + Kn + Ka + Kd + Ko with hK
  set Fi := Frag.ofGen gi hgil
  set Fn := Frag.ofGen gn hgnl
  set Fa := Frag.ofGen ga hgal
  set Fd := Frag.ofGen gd hgdl
  set Fo := Frag.ofGen go hgol
  set body := Frag.coBody Fa Fn
  set loop := Frag.whileFlag Fd 3 body
  set emitL := Frag.forPop 5 (Frag.emit false) (Frag.emit true)
  set F : Frag := Frag.seq Frag.coLoad (Frag.seq Fi (Frag.seq loop (Frag.seq Fo emitL)))
  have Sbody := coBody_spec (K := K) (by omega) (by omega) Sa Sn
  -- constants
  set E := ed + ea + en
  set CC := Ad + Aa + 7 + An * 2 ^ en
  set D := ei + E + 1 + eo + el + 1
  set A0 := 4 + Ai + (2 * CC + 3) + Ao + 3 * Al + 3
  refine ⟨compile F.program 0 (7 + K), 8 * A0, D, by positivity, by omega, ?_⟩
  intro input z coins t W tick run hdoneT hW
  set s : StreamInputs := ⟨fun i => input[i]?, z, coins⟩ with hs
  have hex : ∃ j, done (run j).1 = true := ⟨t, hdoneT⟩
  set k₀ := Nat.find hex with hk₀
  have hk₀done : done (run k₀).1 = true := Nat.find_spec hex
  have hk₀le : k₀ ≤ t := Nat.find_min' hex hdoneT
  have hbefore : ∀ j < k₀, done (run j).1 = false := fun j hj => by
    have := Nat.find_min hex hj; simpa using this
  have hrun_succ : ∀ j, run (j+1) = tick (run j) := fun j =>
    Function.iterate_succ_apply' tick j _
  have hrun_fix : ∀ j, k₀ ≤ j → run j = run k₀ := by
    intro j hj
    induction j with
    | zero => have : k₀ = 0 := by omega
              rw [this]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hj with h | h
      · rw [h]
      · rw [hrun_succ, ih (by omega)]
        exact tick_fixed (run k₀) hk₀done
  have hWj : ∀ j ≤ k₀, (run j).1.length ≤ W := fun j hj => hW j (by omega)
  -- program placement
  have hPF : Placed F.program 0 (F.code 0) := by
    intro i hi
    simp only [Frag.program, Nat.zero_add]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hP_load := hPF.fseq_left
  have hP_init := hPF.fseq_right.fseq_left
  have hP_loop := hPF.fseq_right.fseq_right.fseq_left
  have hP_out := hPF.fseq_right.fseq_right.fseq_right.fseq_left
  have hP_emit := hPF.fseq_right.fseq_right.fseq_right.fseq_right
  have hframe : ∀ (a b c d e f g : Word) (Kx : ℕ), Kx ≤ K →
      7 + Kx ≤ (cregs a b c d e f g K).length ∧
      ∀ i, 7 ≤ i → i < 7 + Kx → (cregs a b c d e f g K).getD i [] = [] := by
    intro a b c d e f g Kx hKx
    exact ⟨by rw [cregs_length]; omega, fun i h1 h2 => cregs_frame a b c d e f g K i h1 (by omega)⟩
  -- phase 1: load input and advice
  have r1 := coLoad_reach hP_load input z coins K
  -- phase 2: initial register
  let seq : ℕ → Data := fun j =>
    ⟨cregs input z (run j).1 [] [] [] [] K, input.length + 1, z.length + 1, (run j).2, []⟩
  have r2 := Si.reach_of hP_init (s := s)
    (d := ⟨cregs input z [] [] [] [] [] K, input.length + 1, z.length + 1, 0, []⟩)
    (d' := seq 0) (hframe _ _ _ _ _ _ _ _ (by omega)) (by simp [seq, run])
  -- phase 3: the loop
  set C := Ad * (W + 1) ^ ed + Aa * (W + 1) ^ ea + 5 + An * (2 * W + 2) ^ en + 2 with hC
  have r3 := reach_whileFlag Sd Sbody hP_loop s C k₀ seq (seq k₀) (by
      intro i hi
      have hWi := hWj i (by omega)
      have hnd := hbefore i hi
      refine ⟨hframe _ _ _ _ _ _ _ _ (by omega), ?_, [], ?_, ⟨_, _, _, rfl⟩, ?_, ?_⟩
      · simp only [seq, Fin.sum_univ_one, Matrix.cons_val_zero, cregs_get2, cregs_get3,
          List.length_nil, Nat.add_zero]
        have : Ad * ((run i).1.length + 1) ^ ed ≤ Ad * (W + 1) ^ ed :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · simp [seq, hnd]
      · simp only [seq, cregs_set3, cregs_get2]
        have h1 : Aa * ((run i).1.length + 1) ^ ea ≤ Aa * (W + 1) ^ ea :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        have h2 : An * (2 * (run i).1.length + 2) ^ en ≤ An * (2 * W + 2) ^ en :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · simp only [seq, cregs_set3, cregs_get0, cregs_get1, cregs_get2]
        rw [hrun_succ i]
        simp only [tick, hnd, hs, Bool.false_eq_true, ↓reduceIte]
        rfl)
    (by
      have hWk := hWj k₀ le_rfl
      refine ⟨hframe _ _ _ _ _ _ _ _ (by omega), ?_, [], ?_, ?_⟩
      · simp only [seq, Fin.sum_univ_one, Matrix.cons_val_zero, cregs_get2, cregs_get3,
          List.length_nil, Nat.add_zero]
        have : Ad * ((run k₀).1.length + 1) ^ ed ≤ Ad * (W + 1) ^ ed :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · simp [seq, hk₀done]
      · simp [seq])
  -- phase 4: the output register
  have r4 := So.reach_of hP_out (s := s) (d := seq k₀)
    (d' := ⟨cregs input z (run k₀).1 [] [] (out (run k₀).1) [] K, input.length + 1, z.length + 1,
      (run k₀).2, []⟩) (hframe _ _ _ _ _ _ _ _ (by omega)) (by simp [seq])
  -- phase 5: emit it
  have r5 := emitLoop_spec.reach_of hP_emit (s := s)
    (d := ⟨cregs input z (run k₀).1 [] [] (out (run k₀).1) [] K, input.length + 1, z.length + 1,
      (run k₀).2, []⟩)
    (d' := ⟨cregs input z (run k₀).1 [] [] [] [] K, input.length + 1, z.length + 1,
      (run k₀).2, out (run k₀).1⟩) (by simp [cregs_length]; omega)
    (by rw [emitLoop_post s _ _ (by simp [cregs_length]; omega) (by simp)]; simp)
  -- phase 6: halt
  have hhalt : F.program[F.len]? = some .halt := by simp [Frag.program, F.len_eq]
  set dF : Data := ⟨cregs input z (run k₀).1 [] [] [] [] K, input.length + 1, z.length + 1,
      (run k₀).2, out (run k₀).1⟩ with hdF
  have r6 := reach_ins (s := s) (x := dF.at F.len) rfl rfl hhalt
  have haddr : 0 + Frag.coLoad.len + Fi.len + loop.len + Fo.len + emitL.len = F.len := by
    simp only [F, Frag.seq]; omega
  have rall := (((((r1.trans r2).trans r3).trans r4).trans r5)).of_eq (y' := dF.at F.len)
    (by rw [← haddr])
  obtain ⟨tRM, htRM, hrunRM⟩ := rall.trans r6
  have hinit : RM.init 0 (7 + K) = (⟨cregs [] [] [] [] [] [] [] K, 0, 0, 0, []⟩ : Data).at 0 := by
    simp only [RM.init, Data.at, cregs_init]
  rw [← hinit] at hrunRM
  have hstopRM : (RM.run F.program s tRM (RM.init 0 (7 + K))).stopped = true := by
    rw [hrunRM]; simp [stepIns]
  obtain ⟨k, hk, hall⟩ := compile_correct F.program 0 (7 + K) s false tRM hstopRM
  have hrep := hall k le_rfl
  refine ⟨k, ?_, ?_, ?_⟩
  · -- the polynomial bound
    simp only [seq, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      cregs_get0, cregs_get1, cregs_get2, cregs_get5, List.length_nil, Nat.add_zero] at htRM
    set st := (run k₀).1 with hstdef
    set N := t + W + List.length input + List.length z + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hpow : ∀ a, a ≤ D → N ^ a ≤ N ^ D := fun a ha => Nat.pow_le_pow_right hN1 ha
    have hst : st.length ≤ W := hWj k₀ le_rfl
    have hND : N ≤ N ^ D := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ D := hpow 1 (by omega)
    have b1 : 4 * List.length input + 4 * List.length z + 4 ≤ 4 * N ^ D := by omega
    have b2 : Ai * (List.length input + List.length z + 1) ^ ei ≤ Ai * N ^ D :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans (hpow _ (by omega)))
    have hE : ∀ a, a ≤ E → (W + 1) ^ a ≤ N ^ E := fun a ha =>
      (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right hN1 ha)
    have hE1 : 1 ≤ N ^ E := Nat.one_le_pow _ _ hN1
    have bC : C ≤ CC * N ^ E := by
      have e1 := Nat.mul_le_mul_left Ad (hE ed (by omega))
      have e2 := Nat.mul_le_mul_left Aa (hE ea (by omega))
      have e3 : An * (2 * W + 2) ^ en ≤ An * 2 ^ en * N ^ E := by
        rw [show 2 * W + 2 = 2 * (W + 1) by ring, mul_pow, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hE en (by omega))
      simp only [hC, CC]
      nlinarith
    have b3 : (k₀ + 1) * (2 * C + 3) ≤ (2 * CC + 3) * N ^ D := by
      have hk1 : k₀ + 1 ≤ N := by omega
      have hED : N * N ^ E ≤ N ^ D := by
        rw [← pow_succ']; exact hpow _ (by omega)
      calc (k₀ + 1) * (2 * C + 3) ≤ N * (2 * (CC * N ^ E) + 3 * N ^ E) := by
            apply Nat.mul_le_mul hk1; omega
        _ = (2 * CC + 3) * (N * N ^ E) := by ring
        _ ≤ (2 * CC + 3) * N ^ D := Nat.mul_le_mul_left _ hED
    have b4 : Ao * (st.length + 1) ^ eo ≤ Ao * N ^ D :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans (hpow _ (by omega)))
    have b5 : forPopBound 5
          (fun x d => { regs := d.regs, pcur := d.pcur, acur := d.acur, ccur := d.ccur,
                        output := d.output ++ [false] })
          (fun x d => { regs := d.regs, pcur := d.pcur, acur := d.acur, ccur := d.ccur,
                        output := d.output ++ [true] })
          (fun x x_1 => 1) (fun x x_1 => 1) s (out st)
          ⟨cregs input z st [] [] (out st) [] K, List.length input + 1, List.length z + 1,
            (run k₀).2, []⟩ ≤ (3 * Al + 1) * N ^ D := by
      have hfp := forPopBound_le (r := 5) (s := s) (pre := fun _ d => 5 < d.regs.length)
        (G₀ := fun x d => { regs := d.regs, pcur := d.pcur, acur := d.acur, ccur := d.ccur,
                            output := d.output ++ [false] })
        (G₁ := fun x d => { regs := d.regs, pcur := d.pcur, acur := d.acur, ccur := d.ccur,
                            output := d.output ++ [true] })
        (B₀ := fun _ _ => 1) (B₁ := fun _ _ => 1) 1
        (fun d w h => by simpa using h) (fun d h => ⟨h, h⟩) (fun d h => ⟨le_rfl, le_rfl⟩)
        (out st)
        ⟨cregs input z st [] [] (out st) [] K, List.length input + 1, List.length z + 1,
          (run k₀).2, []⟩
        (by simp [cregs_length]; omega)
      have hlo := hlenout (fun _ => st)
      simp only [Fin.sum_univ_one] at hlo
      have hlo' : (out st).length ≤ Al * N ^ D :=
        hlo.trans (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (by omega) _).trans (hpow _ (by omega))))
      have h1D : 1 ≤ N ^ D := Nat.one_le_pow _ _ hN1
      have h3 : (1 + 2) * (out st).length + 1 ≤ 3 * (Al * N ^ D) + N ^ D :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hlo') h1D
      calc _ ≤ (1 + 2) * (out st).length + 1 := hfp
        _ ≤ 3 * (Al * N ^ D) + N ^ D := h3
        _ = (3 * Al + 1) * N ^ D := by ring
    have b6 : 1 ≤ N ^ D := Nat.one_le_pow _ _ hN1
    have htot : tRM ≤ A0 * N ^ D :=
      coroutine_arith _ _ _ _ _ _ _ _ _ _ _ _ htRM b1 b2 b3 b4 b5 b6 rfl
    calc k ≤ 8 * tRM := hk
      _ ≤ 8 * (A0 * N ^ D) := Nat.mul_le_mul_left _ htot
      _ = 8 * A0 * N ^ D := by ring
  · exact hrep.2.2.2.2.2.1.trans hstopRM
  · rw [hrep.2.2.2.2.1, hrunRM]
    simp only [stepIns, dF, Data.at]
    rw [hrun_fix t hk₀le]

end RM
end HiraharaNanashima
