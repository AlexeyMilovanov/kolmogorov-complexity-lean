/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.HiraharaNanashima.RegCoroutine

/-!
# Toolkit for the decoder register machine

* `FR F s d d' B`: the fragment `F`, placed anywhere, runs from data `d` to its exit with
  data `d'` within `B` steps (a point specification);
* reach lemmas for branches, loops over unary registers and register-range clearing;
* facts about stream machines used by the simulation (agreement of runs on coin prefixes,
  growth of tapes and output);
* arithmetic on binary words.
-/

@[expose] public section

namespace HiraharaNanashima
namespace RM

/-! ## Point specifications -/

/-- `F` placed anywhere runs from `d` to its exit with data `d'` within `B` steps. -/
def FR (F : Frag) (s : StreamInputs) (d d' : Data) (B : ℕ) : Prop :=
  ∀ (P : List Instr) (base : ℕ), Placed P base (F.code base) →
    Reach P s (d.at base) (d'.at (base + F.len)) B

/-- A point specification stays valid when the step bound is increased. -/
theorem FR.mono {F : Frag} {s : StreamInputs} {d d' : Data} {B B' : ℕ}
    (h : FR F s d d' B) (hB : B ≤ B') : FR F s d d' B' :=
  fun P base hP => (h P base hP).mono hB

/-- A point specification may be rewritten along an equality of the final data. -/
theorem FR.of_eq {F : Frag} {s : StreamInputs} {d d₁ d₂ : Data} {B : ℕ}
    (h : FR F s d d₁ B) (e : d₁ = d₂) : FR F s d d₂ B := e ▸ h

/-- A point specification may be rewritten along an equality of the initial data. -/
theorem FR.of_eq_left {F : Frag} {s : StreamInputs} {d₁ d₂ d' : Data} {B : ℕ}
    (h : FR F s d₁ d' B) (e : d₁ = d₂) : FR F s d₂ d' B := e ▸ h

/-- Equality of decoder-style data from equality of the register lists and cursors. -/
theorem data_eq {r₁ r₂ : List Word} {pc ac c₁ c₂ : ℕ} {o : Word} (hr : r₁ = r₂) (hc : c₁ = c₂) :
    (⟨r₁, pc, ac, c₁, o⟩ : Data) = ⟨r₂, pc, ac, c₂, o⟩ := by
  subst hr; subst hc; rfl

/-- Point specifications compose along sequential composition; the bounds add. -/
theorem FR.seq {F G : Frag} {s : StreamInputs} {d d₁ d₂ : Data} {B₁ B₂ : ℕ}
    (h₁ : FR F s d d₁ B₁) (h₂ : FR G s d₁ d₂ B₂) : FR (F;; G) s d d₂ (B₁ + B₂) := by
  intro P base hP
  have hP₁ : Placed P base (F.code base) := hP.left
  have hP₂ : Placed P (base + F.len) (G.code (base + F.len)) := by
    have := hP.right; rwa [F.len_eq] at this
  have := (h₁ P base hP₁).trans (h₂ P (base + F.len) hP₂)
  simpa [Frag.seq, Nat.add_assoc] using this

/-- A uniform specification of `F` yields the point specification at any data satisfying its
precondition. -/
theorem Spec.fr {F : Frag} {pre : StreamInputs → Data → Prop} {post : StreamInputs → Data → Data}
    {B : StreamInputs → Data → ℕ} (h : Spec F pre post B) {s : StreamInputs} {d d' : Data}
    (hd : pre s d) (hpost : post s d = d') : FR F s d d' (B s d) :=
  fun P base hP => (h P base hP s d hd).of_eq (by rw [hpost])

/-- A point specification is a uniform specification whose precondition singles out the
given stream inputs and data. -/
theorem FR.toSpec {F : Frag} {s : StreamInputs} {d d' : Data} {B : ℕ} (h : FR F s d d' B) :
    Spec F (fun s' d₀ => s' = s ∧ d₀ = d) (fun _ _ => d') (fun _ _ => B) := by
  rintro P base hP s' d₀ ⟨rfl, rfl⟩
  exact h P base hP

/-- Every fragment satisfies the uniform specification with the unsatisfiable precondition. -/
theorem Spec.false_pre (F : Frag) :
    Spec F (fun _ _ => False) (fun _ d => d) (fun _ _ => 0) := by
  intro P base _ s d hd
  exact hd.elim

/-- The empty fragment leaves the data unchanged in zero steps. -/
theorem FR.empty (s : StreamInputs) (d : Data) : FR Frag.empty s d d 0 :=
  Spec.empty.fr trivial rfl

/-- Pushing the bit `b` onto register `r` takes one step. -/
theorem FR.push {s : StreamInputs} {d d' : Data} (r : ℕ) (b : Bool)
    (h : { d with regs := d.regs.set r (b :: d.regs.getD r []) } = d') :
    FR (Frag.push r b) s d d' 1 :=
  (Spec.push r b).fr trivial h

/-- Emitting the bit `b` appends it to the output in one step. -/
theorem FR.emit {s : StreamInputs} {d d' : Data} (b : Bool)
    (h : { d with output := d.output ++ [b] } = d') : FR (Frag.emit b) s d d' 1 :=
  (Spec.emit b).fr trivial h

/-- Clearing register `r` takes its length plus one steps. -/
theorem FR.clear {s : StreamInputs} {d d' : Data} (r : ℕ)
    (h : { d with regs := d.regs.set r [] } = d') :
    FR (Frag.clear r) s d d' ((d.regs.getD r []).length + 1) :=
  (Spec.clear r).fr trivial h

/-- Copying register `src` in front of `dst` through the empty scratch register `tmp` takes
`5 * |src| + 2` steps and leaves `src` unchanged. -/
theorem FR.copy {s : StreamInputs} {d d' : Data} {src dst tmp : ℕ} (h1 : src ≠ dst)
    (h2 : src ≠ tmp) (h3 : dst ≠ tmp) (hs : src < d.regs.length) (hd : dst < d.regs.length)
    (ht : tmp < d.regs.length) (htmp : d.regs.getD tmp [] = [])
    (h : { d with regs := d.regs.set dst (d.regs.getD src [] ++ d.regs.getD dst []) } = d') :
    FR (Frag.copy src dst tmp) s d d' (5 * (d.regs.getD src []).length + 2) :=
  (Spec.copy src dst tmp h1 h2 h3).fr ⟨hs, hd, ht, htmp⟩ h

/-- Moving register `src` reversed in front of `dst` empties `src` and takes `2 * |src| + 1`
steps. -/
theorem FR.moveRev {s : StreamInputs} {d d' : Data} {src dst : ℕ} (hne : src ≠ dst)
    (hs : src < d.regs.length) (hd : dst < d.regs.length)
    (h : { d with regs := (d.regs.set src []).set dst ((d.regs.getD src []).reverse ++
      d.regs.getD dst []) } = d') :
    FR (Frag.moveRev src dst) s d d' (2 * (d.regs.getD src []).length + 1) :=
  (Spec.moveRev src dst hne).fr ⟨hs, hd⟩ h

/-! ## Branches -/

/-- On an empty register, `ifPop` runs the empty-branch fragment `FE`. -/
theorem FR.ifPop_nil {r : ℕ} {FE F₀ F₁ : Frag} {s : StreamInputs} {d d' : Data} {B : ℕ}
    (hr : d.regs.getD r [] = []) (h : FR FE s d d' B) :
    FR (Frag.ifPop r FE F₀ F₁) s d d' (2 + B) := by
  have S := Spec.ifPop (r := r) h.toSpec (Spec.false_pre F₀) (Spec.false_pre F₁)
  have hpre : ifPopPre r (fun s' d₀ => s' = s ∧ d₀ = d) (fun _ _ => False) (fun _ _ => False)
      s d := by
    unfold ifPopPre; rw [hr]; exact ⟨rfl, rfl⟩
  have hpost : ifPopPost r (fun _ _ => d') (fun _ d => d) (fun _ d => d) s d = d' := by
    unfold ifPopPost; rw [hr]
  exact (S.fr hpre hpost).mono (Nat.le_of_eq (by unfold ifPopBound; rw [hr]))

/-- On a register starting with `false`, `ifPop` pops it and runs the fragment `F₀`. -/
theorem FR.ifPop_false {r : ℕ} {FE F₀ F₁ : Frag} {s : StreamInputs} {d d' : Data} {B : ℕ}
    {w : Word} (hr : d.regs.getD r [] = false :: w)
    (h : FR F₀ s { d with regs := d.regs.set r w } d' B) :
    FR (Frag.ifPop r FE F₀ F₁) s d d' (2 + B) := by
  have S := Spec.ifPop (r := r) (Spec.false_pre FE) h.toSpec (Spec.false_pre F₁)
  have hpre : ifPopPre r (fun _ _ => False)
      (fun s' d₀ => s' = s ∧ d₀ = { d with regs := d.regs.set r w }) (fun _ _ => False) s d := by
    unfold ifPopPre; rw [hr]; exact ⟨rfl, rfl⟩
  have hpost : ifPopPost r (fun _ d => d) (fun _ _ => d') (fun _ d => d) s d = d' := by
    unfold ifPopPost; rw [hr]; rfl
  exact (S.fr hpre hpost).mono (Nat.le_of_eq (by unfold ifPopBound; rw [hr]; rfl))

/-- On a register starting with `true`, `ifPop` pops it and runs the fragment `F₁`. -/
theorem FR.ifPop_true {r : ℕ} {FE F₀ F₁ : Frag} {s : StreamInputs} {d d' : Data} {B : ℕ}
    {w : Word} (hr : d.regs.getD r [] = true :: w)
    (h : FR F₁ s { d with regs := d.regs.set r w } d' B) :
    FR (Frag.ifPop r FE F₀ F₁) s d d' (2 + B) := by
  have S := Spec.ifPop (r := r) (Spec.false_pre FE) (Spec.false_pre F₀) h.toSpec
  have hpre : ifPopPre r (fun _ _ => False) (fun _ _ => False)
      (fun s' d₀ => s' = s ∧ d₀ = { d with regs := d.regs.set r w }) s d := by
    unfold ifPopPre; rw [hr]; exact ⟨rfl, rfl⟩
  have hpost : ifPopPost r (fun _ d => d) (fun _ d => d) (fun _ _ => d') s d = d' := by
    unfold ifPopPost; rw [hr]; rfl
  exact (S.fr hpre hpost).mono (Nat.le_of_eq (by unfold ifPopBound; rw [hr]; rfl))

/-- If the next coin is `false`, `ifCoin` consumes it and runs `F₀`. -/
theorem FR.ifCoin_false {F₀ F₁ : Frag} {s : StreamInputs} {d d' : Data} {B : ℕ}
    (hc : s.coins d.ccur = false) (h : FR F₀ s { d with ccur := d.ccur + 1 } d' B) :
    FR (Frag.ifCoin F₀ F₁) s d d' (2 + B) := by
  have S := Spec.ifCoin h.toSpec (Spec.false_pre F₁)
  have := S.fr (s := s) (d := d) (d' := d') (by rw [hc]; exact ⟨rfl, rfl⟩) (by rw [hc]; rfl)
  exact this.mono (Nat.le_of_eq (by rw [hc]; rfl))

/-- If the next coin is `true`, `ifCoin` consumes it and runs `F₁`. -/
theorem FR.ifCoin_true {F₀ F₁ : Frag} {s : StreamInputs} {d d' : Data} {B : ℕ}
    (hc : s.coins d.ccur = true) (h : FR F₁ s { d with ccur := d.ccur + 1 } d' B) :
    FR (Frag.ifCoin F₀ F₁) s d d' (2 + B) := by
  have S := Spec.ifCoin (Spec.false_pre F₀) h.toSpec
  have := S.fr (s := s) (d := d) (d' := d') (by rw [hc]; exact ⟨rfl, rfl⟩) (by rw [hc]; rfl)
  exact this.mono (Nat.le_of_eq (by rw [hc]; rfl))

/-! ## Loops over a unary register -/

/-- A `forPop` loop over `k` zero bits: `seq i` is the data before the `i`-th pop, the body
starts after the pop and ends in `seq (i+1)`. -/
theorem FR.forPop_rep {r : ℕ} {F₀ F₁ : Frag} {s : StreamInputs} {k C : ℕ} {seq : ℕ → Data}
    (hreg : ∀ i ≤ k, (seq i).regs.getD r [] = List.replicate (k - i) false)
    (hbody : ∀ i < k, FR F₀ s
      { seq i with regs := (seq i).regs.set r (List.replicate (k - i - 1) false) }
      (seq (i + 1)) C) :
    FR (Frag.forPop r F₀ F₁) s (seq 0) (seq k) (k * (C + 2) + 1) := by
  intro P base hP
  have hpop0 : P[base]? = some (.pop r (base + 3 + F₀.len + F₁.len) (base + 1)
      (base + 2 + F₀.len)) := by
    simpa [Frag.forPop] using hP 0 (by simp [Frag.forPop])
  have hrest := hP.right
  have hF₀ : Placed P (base + 1) (F₀.code (base + 1)) := by simpa using hrest.left
  have hrest₂ := hrest.right
  simp only [List.length_singleton, F₀.len_eq] at hrest₂
  have hj₀ : P[base + 1 + F₀.len]? = some (.jump base) := by
    simpa using hrest₂ 0 (by simp)
  have hlen : base + (Frag.forPop r F₀ F₁).len = base + 3 + F₀.len + F₁.len := by
    simp only [Frag.forPop]; omega
  rw [hlen]
  suffices h : ∀ j, j ≤ k → Reach P s ((seq (k - j)).at base)
      ((seq k).at (base + 3 + F₀.len + F₁.len)) (j * (C + 2) + 1) by
    simpa using h k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have hr := hreg k le_rfl
    simp only [Nat.sub_self, List.replicate_zero] at hr
    simpa using (reach_pop_nil (s := s) (x := (seq k).at base) rfl rfl hpop0 hr).of_eq
      (y' := (seq k).at (base + 3 + F₀.len + F₁.len)) (by simp [Data.at])
  | succ j ih =>
    intro hj
    have hi : k - (j + 1) < k := by omega
    have hr := hreg (k - (j + 1)) (by omega)
    have hk : k - (k - (j + 1)) = (k - (k - (j + 1)) - 1) + 1 := by omega
    rw [hk, List.replicate_succ] at hr
    have hA := reach_pop_cons (s := s) (x := (seq (k - (j + 1))).at base) rfl rfl hpop0 hr
    have hB := hbody (k - (j + 1)) hi P (base + 1) hF₀
    have hC := reach_ins (s := s) (x := (seq (k - (j + 1) + 1)).at (base + 1 + F₀.len)) rfl rfl hj₀
    have hD := ih (by omega)
    rw [show k - j = k - (j + 1) + 1 by omega] at hD
    set dI : Data := { seq (k - (j + 1)) with
      regs := (seq (k - (j + 1))).regs.set r
        (List.replicate (k - (k - (j + 1)) - 1) false) } with hdI
    have hA' : Reach P s ((seq (k - (j + 1))).at base) (dI.at (base + 1)) 1 :=
      hA.of_eq (by simp [Data.at, dI])
    have hC' : Reach P s ((seq (k - (j + 1) + 1)).at (base + 1 + F₀.len))
        ((seq (k - (j + 1) + 1)).at base) 1 := hC.of_eq (by simp [stepIns, Data.at])
    refine (((hA'.trans hB).trans hC').trans hD).mono ?_
    rw [Nat.succ_mul]; omega

/-! ## Clearing a range of registers -/

/-- The fragment clearing the `k` registers `r, …, r+k-1` one after another. -/
def Frag.clearRange (r : ℕ) : ℕ → Frag
  | 0 => Frag.empty
  | k + 1 => Frag.clear r;; Frag.clearRange (r + 1) k

/-- Registers `r, …, r+k-1` set to empty. -/
def clearR (l : List Word) (r : ℕ) : ℕ → List Word
  | 0 => l
  | k + 1 => clearR (l.set r []) (r + 1) k

/-- Clearing a range of registers does not change the number of registers. -/
theorem clearR_length (l : List Word) (r k : ℕ) : (clearR l r k).length = l.length := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih => simp [clearR, ih]

/-- After clearing registers `r, …, r+k-1`, register `i` is empty if it lies in the range and
unchanged otherwise. -/
theorem clearR_getD (l : List Word) (r k i : ℕ) :
    (clearR l r k).getD i [] = if r ≤ i ∧ i < r + k then [] else l.getD i [] := by
  induction k generalizing l r with
  | zero => simp [clearR]
  | succ k ih =>
    simp only [clearR, ih, getD_set]
    by_cases h1 : r + 1 ≤ i ∧ i < r + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : r = i
      · subst h2
        by_cases h3 : r < l.length
        · simp [h3]
        · simp only [h3, and_false, ↓reduceIte, getD_of_length_le l r (by omega)]
          split_ifs <;> rfl
      · simp only [h2, false_and, ↓reduceIte]
        rw [ite_eq_right (by omega)]

/-- Clearing `k` consecutive registers, each of length at most `C`, takes `k * (C + 1)`
steps. -/
theorem FR.clearRange (s : StreamInputs) (C : ℕ) :
    ∀ (k r : ℕ) (d : Data), (∀ i, r ≤ i → i < r + k → (d.regs.getD i []).length ≤ C) →
      FR (Frag.clearRange r k) s d { d with regs := clearR d.regs r k } (k * (C + 1)) := by
  intro k
  induction k with
  | zero =>
    intro r d _
    change FR Frag.empty s d _ _
    exact ((FR.empty s d).mono (Nat.zero_le _)).of_eq (by simp [clearR])
  | succ k ih =>
    intro r d hC
    have h1 := FR.clear (s := s) (d := d) (d' := { d with regs := d.regs.set r [] }) r rfl
    have h2 := ih (r + 1) { d with regs := d.regs.set r [] } (fun i hi1 hi2 => by
      simp only [getD_set]
      split_ifs
      · simp
      · exact hC i (by omega) (by omega))
    have := (h1.seq h2).mono (B' := (k + 1) * (C + 1)) (by
      have := hC r le_rfl (by omega)
      rw [Nat.succ_mul]; omega)
    exact this

end RM
end HiraharaNanashima
