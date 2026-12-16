/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import KolmogorovFrontier.Shared.Protocols
public import KolmogorovFrontier.KeyAgreementHardness.Activation
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Flip-symmetric cells and the information-theoretic phase of key-agreement amplification

A *cell* records one random bit pair `(X, Y)` held by Alice and Bob, its public parts (leaf
transcript bits and gate bits by level) and a ghost flag `g`. A law of cells is *flip-symmetric*
if flipping both bits preserves the mass of every flagged cell. Flip symmetry is preserved by
XOR of independent cells and by single-attempt reconciliation of two independent cells; the
disagreement probability `e` and the mass `u` of unflagged cells obey `e ↦ r e`, `u ↦ u^r` under
XOR of `r` cells and `e ↦ e²`, `u ↦ 2e + 2u` under reconciliation, which gives a doubly
exponential decay over the levels. Guessing Alice's bits of `K` independent flip-symmetric cells
from their public parts succeeds with probability at most `K u + 2^{-K}`.

The level structure acts on `K · 4^s · r` cells: level `0` XORs groups of `r` cells, and each of
`s` further levels reconciles consecutive pairs and XORs consecutive pairs of the results. The
same computation on bits is an alternating protocol, the information-theoretic phase, whose
transcript lists the gate bits level by level.

## Main definitions

* `Cslib.Crypto.KAAmp.Cell`, `Cslib.Crypto.KAAmp.FlipSym`, `Cslib.Crypto.KAAmp.disagreeMass`,
  `Cslib.Crypto.KAAmp.openMass`, `Cslib.Crypto.KAAmp.xorNode`, `Cslib.Crypto.KAAmp.recNode`.
* `Cslib.Crypto.KAAmp.xorLaw`, `Cslib.Crypto.KAAmp.recLaw`, `Cslib.Crypto.KAAmp.levelLaw`.
* `Cslib.Crypto.KAAmp.topCells`: the levels on lists of cells.
* `Cslib.Crypto.KAAmp.itPhase`: the information-theoretic phase as an alternating protocol.

## Main results

* `Cslib.Crypto.KAAmp.flipSym_map`: flip symmetry of an image law.
* `Cslib.Probability.PMF.iid_toOuterMeasure_pi`: product events under `iid`.
* `Cslib.Crypto.KAAmp.iid_map_chunks`: consecutive blocks of an `iid` sequence are `iid`.
* `Cslib.Crypto.KAAmp.openMass_levelLaw_le`, `Cslib.Crypto.KAAmp.disagreeMass_levelLaw_le`.
* `Cslib.Crypto.KAAmp.iid_guess_le`: the orbit bound for guessing flip-symmetric bits.
* `Cslib.Crypto.KAAmp.law_topCells`, `Cslib.Crypto.KAAmp.levelCells_spec`.
* `Cslib.Crypto.KAAmp.run_itPhase`, `Cslib.Crypto.KAAmp.isPoly_itPhase`.

## References

* T. Holenstein, *Key agreement from weak bit agreement*, STOC 2005 (ECCC TR04-102), §3.
-/

-- Expose `Cell.flip` so the public theorem `Cell.flip_g` can reduce its field projection.
@[expose] public section

open Turing.MultiTapeTM

namespace Cslib.Crypto.KAAmp

/-- A cell: Alice's bit `x`, Bob's bit `y`, the public leaf part `lp`, the public gate list `gl`
(entry `t` holds the gate bits of level `t + 1` below the cell), and the ghost flag `g`. -/
structure Cell where
  /-- Alice's bit. -/
  x : Bool
  /-- Bob's bit. -/
  y : Bool
  /-- The public leaf part. -/
  lp : List Bool
  /-- The public gate bits, by level. -/
  gl : List (List Bool)
  /-- The ghost flag. -/
  g : Bool
  deriving DecidableEq, Inhabited

/-- The cell with both bits negated. -/
def Cell.flip (c : Cell) : Cell := { c with x := !c.x, y := !c.y }

/-- A law of cells is flip-symmetric if flipping preserves the mass of every flagged cell. -/
def FlipSym (μ : PMF Cell) : Prop := ∀ c : Cell, c.g = true → μ c.flip = μ c

/-- The probability that the two bits of a cell differ. -/
noncomputable def disagreeMass (μ : PMF Cell) : ℝ := (μ.toOuterMeasure {c | c.x ≠ c.y}).toReal

/-- The probability that a cell is not flagged. -/
noncomputable def openMass (μ : PMF Cell) : ℝ := (μ.toOuterMeasure {c | c.g = false}).toReal

/-- Level-by-level concatenation of gate lists. -/
def mergeGL (ls : List (List (List Bool))) : List (List Bool) :=
  (List.range (ls.foldr (fun l n => max l.length n) 0)).map fun t =>
    ls.flatMap fun l => l.getD t []

/-- The XOR of a list of cells: the bits are XORed, the public parts concatenated, and the cell
is flagged if some cell is. -/
def xorNode (cs : List Cell) : Cell where
  x := cs.foldr (fun c b => Bool.xor c.x b) false
  y := cs.foldr (fun c b => Bool.xor c.y b) false
  lp := cs.flatMap Cell.lp
  gl := mergeGL (cs.map Cell.gl)
  g := cs.any Cell.g

/-- Single-attempt reconciliation of two cells: Alice publishes the parity `a.x xor b.x`, Bob
publishes whether it equals his parity; on acceptance both keep their first bit, otherwise both
output `false`. The result is flagged iff it is accepted and both cells are flagged. -/
def recNode (a b : Cell) : Cell :=
  let par := Bool.xor a.x b.x
  let acc := par == Bool.xor a.y b.y
  { x := acc && a.x, y := acc && a.y, lp := a.lp ++ b.lp,
    gl := mergeGL [a.gl, b.gl] ++ [[par, acc]], g := acc && a.g && b.g }

/-- The `n` consecutive blocks of length `m` of a list. -/
def chunks {α : Type*} (m n : ℕ) (l : List α) : List (List α) :=
  (List.range n).map fun j => (l.drop (j * m)).take m

/-- Flipping twice is the identity. -/
theorem Cell.flip_flip (c : Cell) : c.flip.flip = c := by
  cases c; simp [Cell.flip]

/-- Flipping keeps the flag. -/
theorem Cell.flip_g (c : Cell) : c.flip.g = c.g := rfl

/-- The XOR of the two bits of an XOR node is the XOR of the bit differences of the cells. -/
theorem xorNode_x_xor_y (cs : List Cell) :
    Bool.xor (xorNode cs).x (xorNode cs).y =
      cs.foldr (fun c b => Bool.xor (Bool.xor c.x c.y) b) false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      change Bool.xor (Bool.xor c.x (xorNode cs).x)
          (Bool.xor c.y (xorNode cs).y) =
        Bool.xor (Bool.xor c.x c.y)
          (cs.foldr (fun c b => Bool.xor (Bool.xor c.x c.y) b) false)
      rw [← ih]
      cases c.x <;> cases c.y <;>
        cases hx : (xorNode cs).x <;> cases hy : (xorNode cs).y <;> rfl

/-- Below the length of every gate list, the merged gate list at level `t` is the concatenation
of the entries at level `t`. -/
theorem getD_mergeGL (ls : List (List (List Bool))) (t : ℕ)
    (h : ∀ l ∈ ls, t < l.length) :
    (mergeGL ls).getD t [] = ls.flatMap fun l => l.getD t [] := by
  cases ls with
  | nil => simp [mergeGL]
  | cons l ls =>
      have ht : t < (l :: ls).foldr (fun l n => max l.length n) 0 := by
        change t < max l.length (ls.foldr (fun l n => max l.length n) 0)
        exact lt_of_lt_of_le (h l (by simp)) (Nat.le_max_left _ _)
      rw [mergeGL, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
        List.getElem_range]

/-- Merging a nonempty family of gate lists of common length `n` gives length `n`. -/
theorem length_mergeGL_of_forall_length_eq (ls : List (List (List Bool))) (n : ℕ)
    (hls : ls ≠ []) (h : ∀ l ∈ ls, l.length = n) : (mergeGL ls).length = n := by
  cases ls with
  | nil => exact (hls rfl).elim
  | cons l ls =>
      have hfoldBound : ∀ xs : List (List (List Bool)),
          (∀ q ∈ xs, q.length = n) →
            xs.foldr (fun q k => max q.length k) 0 ≤ n := by
        intro xs
        induction xs with
        | nil =>
            intro _
            exact Nat.zero_le _
        | cons q xs ih =>
            intro hxs
            rw [List.foldr_cons]
            apply (Nat.max_le).2
            constructor
            · exact le_of_eq (hxs q (by simp))
            · apply ih
              intro r hr
              exact hxs r (by simp [hr])
      have htail : ls.foldr (fun q k => max q.length k) 0 ≤ n :=
        hfoldBound ls (by
          intro q hq
          exact h q (by simp [hq]))
      have hl : l.length = n := h l (by simp)
      have hfold : (l :: ls).foldr (fun q k => max q.length k) 0 = n := by
        rw [List.foldr_cons, hl]
        exact max_eq_left htail
      simpa only [mergeGL, List.length_map, List.length_range] using hfold

/-- If a map `Φ` is, on the flagged part, a mass-preserving involution under which the image
cell flips, then the image law is flip-symmetric. -/
theorem flipSym_map {Ω : Type*} (ρ : PMF Ω) (f : Ω → Cslib.Crypto.KAAmp.Cell)
    (Φ : Ω → Ω)
    (hΦ : ∀ ω, (f ω).g = true → Φ (Φ ω) = ω)
    (hρ : ∀ ω, (f ω).g = true → ρ (Φ ω) = ρ ω)
    (hf : ∀ ω, (f ω).g = true → f (Φ ω) = (f ω).flip) :
    Cslib.Crypto.KAAmp.FlipSym (ρ.map f) := by
  intro c hc
  let Ψ : Ω → Ω := fun ω => if (f ω).g = true then Φ ω else ω
  have hΨ : Function.Involutive Ψ := by
    intro ω
    by_cases hflag : (f ω).g = true
    · have hflag' : (f (Φ ω)).g = true := by
        rw [hf ω hflag, Cell.flip_g]
        exact hflag
      simp [Ψ, hflag, hflag', hΦ ω hflag]
    · simp [Ψ, hflag]
  let e : Equiv.Perm Ω := Function.Involutive.toPerm Ψ hΨ
  let massAt : Cell → Ω → ENNReal := fun z ω =>
    @ite ENNReal (z = f ω) (Classical.propDecidable _) (ρ ω) 0
  rw [PMF.map_apply, PMF.map_apply]
  change (∑' ω, massAt c.flip ω) = ∑' ω, massAt c ω
  calc
    (∑' ω, massAt c.flip ω) = ∑' ω, massAt c.flip (e ω) := by
      exact (Equiv.tsum_eq e (massAt c.flip)).symm
    _ = ∑' ω, massAt c ω := by
      apply tsum_congr
      intro ω
      change @ite ENNReal (c.flip = f (Ψ ω)) (Classical.propDecidable _)
          (ρ (Ψ ω)) 0 =
        @ite ENNReal (c = f ω) (Classical.propDecidable _) (ρ ω) 0
      by_cases hflag : (f ω).g = true
      · rw [show Ψ ω = Φ ω by simp [Ψ, hflag]]
        rw [hf ω hflag, hρ ω hflag]
        have hflip : (c.flip = (f ω).flip) = (c = f ω) := by
          apply propext
          constructor
          · intro h
            calc
              c = c.flip.flip := (Cell.flip_flip c).symm
              _ = (f ω).flip.flip := congrArg Cell.flip h
              _ = f ω := Cell.flip_flip (f ω)
          · intro h
            exact congrArg Cell.flip h
        rw [hflip]
      · have hne : c ≠ f ω := by
          intro h
          apply hflag
          simpa [h] using hc
        have hflipne : c.flip ≠ f ω := by
          intro h
          apply hflag
          calc
            (f ω).g = (c.flip).g := congrArg Cell.g h.symm
            _ = c.g := Cell.flip_g c
            _ = true := hc
        rw [show Ψ ω = ω by simp [Ψ, hflag]]
        simp [hflipne, hne]

end Cslib.Crypto.KAAmp

namespace Cslib.Probability.PMF

/-- Under `iid μ n`, the probability that every coordinate `i` lies in `A i` is the product of
the `μ (A i)`. -/
theorem iid_toOuterMeasure_pi {α : Type*} (μ : PMF α) (n : ℕ) (A : Fin n → Set α) :
    (iid μ n).toOuterMeasure {ω | ∀ i, ω i ∈ A i} = ∏ i, μ.toOuterMeasure (A i) := by
  rw [← piFin_const μ n]
  exact toOuterMeasure_piFin_forall (fun _ => μ) A

/-- Under `iid μ n`, each coordinate has law `μ`. -/
theorem iid_toOuterMeasure_coord {α : Type*} (μ : PMF α) (n : ℕ) (i : Fin n) (A : Set α) :
    (iid μ n).toOuterMeasure {ω | ω i ∈ A} = μ.toOuterMeasure A := by
  exact toOuterMeasure_iid_eval μ i A

/-- Union bound under `iid μ n`: some coordinate lies in `A` with probability at most
`n · μ A`. -/
theorem iid_toOuterMeasure_exists_le {α : Type*} (μ : PMF α) (n : ℕ) (A : Set α) :
    (iid μ n).toOuterMeasure {ω | ∃ i, ω i ∈ A} ≤ n * μ.toOuterMeasure A := by
  rw [← piFin_const μ n]
  simpa using toOuterMeasure_piFin_exists_le (fun _ : Fin n => μ) (fun _ : Fin n => A)

end Cslib.Probability.PMF

namespace Cslib.Crypto.KAAmp

private def iid_map_chunks_equiv {α : Type*} (m n : ℕ) :
    (Fin (n * m) → α) ≃ (Fin n → Fin m → α) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans
    (Equiv.curry (Fin n) (Fin m) α)

private lemma iid_map_chunks_list {α : Type*} (m n : ℕ) (ω : Fin (n * m) → α) :
    chunks m n (List.ofFn ω) =
      List.ofFn fun j : Fin n => List.ofFn fun i : Fin m =>
        ω (finProdFinEquiv (j, i)) := by
  classical
  refine List.ext_getElem (by simp [chunks]) fun j hj₁ hj₂ => ?_
  have hj : j < n := by simpa [chunks] using hj₁
  let j' : Fin n := ⟨j, hj⟩
  simp only [chunks, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hlen : (((List.ofFn ω).drop (j * m)).take m).length = m := by
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    have hmul : (j + 1) * m ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
    rw [Nat.add_mul, one_mul] at hmul
    exact Nat.min_eq_left (Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hmul))
  refine List.ext_getElem (by simpa using hlen) ?_
  intro i hi₁ hi₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  apply congrArg ω
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private lemma iid_map_chunks_reindex {α : Type*} (μ : PMF α) (m n : ℕ) :
    (Cslib.Probability.PMF.iid μ (n * m)).map (iid_map_chunks_equiv m n) =
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid μ m) n := by
  classical
  ext ψ
  rw [Cslib.Probability.PMF.map_equiv_apply]
  simp only [Cslib.Probability.PMF.iid_apply]
  calc
    (∏ k : Fin (n * m), μ ((iid_map_chunks_equiv m n).symm ψ k)) =
        ∏ p : Fin n × Fin m, μ (ψ p.1 p.2) := by
      exact Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    _ = ∏ j : Fin n, ∏ i : Fin m, μ (ψ j i) := by
      simpa using Fintype.prod_prod_type (fun p : Fin n × Fin m => μ (ψ p.1 p.2))

/-- Mapping `f` over the `n` consecutive blocks of length `m` of an `iid μ (n * m)` sequence
gives `n` independent draws of the image of `iid μ m` under `f ∘ List.ofFn`. -/
theorem iid_map_chunks {α β : Type*} (μ : PMF α) (m n : ℕ)
    (f : List α → β) :
    (Cslib.Probability.PMF.iid μ (n * m)).map
        (fun ω => (Cslib.Crypto.KAAmp.chunks m n (List.ofFn ω)).map f) =
      (Cslib.Probability.PMF.iid
        ((Cslib.Probability.PMF.iid μ m).map fun ω => f (List.ofFn ω)) n).map List.ofFn := by
  let g : (Fin m → α) → β := fun ω => f (List.ofFn ω)
  let h : (Fin n → Fin m → α) → List β := fun ψ => List.ofFn fun j => g (ψ j)
  change (Cslib.Probability.PMF.iid μ (n * m)).map
      (fun ω => (chunks m n (List.ofFn ω)).map f) =
    (Cslib.Probability.PMF.iid ((Cslib.Probability.PMF.iid μ m).map g) n).map List.ofFn
  have hfun : (fun ω => (chunks m n (List.ofFn ω)).map f) =
      h ∘ iid_map_chunks_equiv m n := by
    funext ω
    rw [iid_map_chunks_list]
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    apply congrArg f
    apply congrArg List.ofFn
    funext i
    rfl
  rw [hfun, ← PMF.map_comp, iid_map_chunks_reindex]
  change (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid μ m) n).map
      (List.ofFn ∘ fun ψ j => g (ψ j)) = _
  rw [← PMF.map_comp, ← Cslib.Probability.PMF.iid_map]

/-- The law of the XOR node of `r` independent `μ`-cells. -/
noncomputable def xorLaw (μ : PMF Cell) (r : ℕ) : PMF Cell :=
  (Cslib.Probability.PMF.iid μ r).map fun ω => xorNode (List.ofFn ω)

private theorem flipSym_xorLaw_xorFold_set {α : Type} (g : α → Bool) (l : List α)
    (i : ℕ) (hi : i < l.length) (a : α) :
    (l.set i a).foldr (fun x b => Bool.xor (g x) b) false =
      Bool.xor (l.foldr (fun x b => Bool.xor (g x) b) false)
        (Bool.xor (g l[i]) (g a)) := by
  induction l generalizing i a with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.foldr_cons, List.getElem_cons_zero]
          cases hx : g x <;> cases ha : g a <;>
            cases ht : xs.foldr (fun x b => Bool.xor (g x) b) false <;>
              simp
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          simp only [List.set_cons_succ, List.foldr_cons, List.getElem_cons_succ]
          rw [ih i hi' a]
          cases hx : g x <;>
            cases ht : xs.foldr (fun x b => Bool.xor (g x) b) false <;>
              cases hj : g xs[i] <;> cases ha : g a <;> simp

private theorem flipSym_xorLaw_xorNode_update {r : ℕ} (ω : Fin r → Cell) (i : Fin r) :
    xorNode (List.ofFn (Function.update ω i (ω i).flip)) =
      (xorNode (List.ofFn ω)).flip := by
  let u := Function.update ω i (ω i).flip
  have hfieldMap {β : Type} (g : Cell → β) (hg : ∀ c, g c.flip = g c) :
      List.map g (List.ofFn u) = List.map g (List.ofFn ω) := by
    have hfun : (fun j => g (u j)) = fun j => g (ω j) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [u, hg]
      · simp [u, Function.update_of_ne hji]
    calc
      _ = List.ofFn (fun j => g (u j)) := List.map_ofFn
      _ = List.ofFn (fun j => g (ω j)) := congrArg List.ofFn hfun
      _ = _ := List.map_ofFn.symm
  have hlpMap := hfieldMap Cell.lp (by intro c; rfl)
  have hlp : (List.ofFn u).flatMap Cell.lp = (List.ofFn ω).flatMap Cell.lp := by
    calc
      _ = List.flatMap id ((List.ofFn u).map Cell.lp) := by
        simpa using (List.flatMap_map Cell.lp id (List.ofFn u)).symm
      _ = List.flatMap id ((List.ofFn ω).map Cell.lp) := congrArg (List.flatMap id) hlpMap
      _ = _ := by simpa using List.flatMap_map Cell.lp id (List.ofFn ω)
  have hgl := hfieldMap Cell.gl (by intro c; rfl)
  have hgcoord : ∀ j, (u j).g = (ω j).g := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [u, Cell.flip_g]
    · simp [u, Function.update_of_ne hji]
  have hg : (List.ofFn u).any Cell.g = (List.ofFn ω).any Cell.g := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨c, hc, hcg⟩
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hc
      refine ⟨ω j, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
      rw [← hgcoord j]
      simpa [hj] using hcg
    · rintro ⟨c, hc, hcg⟩
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hc
      refine ⟨u j, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
      rw [hgcoord j]
      simpa [hj] using hcg
  have hList : (List.ofFn ω).set i (ω i).flip = List.ofFn u := by
    simpa [u] using List.set_ofFn ω i (ω i).flip
  have hx : (List.ofFn u).foldr (fun c b => Bool.xor c.x b) false =
      !(List.ofFn ω).foldr (fun c b => Bool.xor c.x b) false := by
    have h := flipSym_xorLaw_xorFold_set Cell.x (List.ofFn ω) i.val (by simp) (ω i).flip
    rw [hList] at h
    simpa [List.getElem_ofFn, Cell.flip] using h
  have hy : (List.ofFn u).foldr (fun c b => Bool.xor c.y b) false =
      !(List.ofFn ω).foldr (fun c b => Bool.xor c.y b) false := by
    have h := flipSym_xorLaw_xorFold_set Cell.y (List.ofFn ω) i.val (by simp) (ω i).flip
    rw [hList] at h
    simpa [List.getElem_ofFn, Cell.flip] using h
  simp only [Cell.flip]
  rw [Cell.mk.injEq]
  exact ⟨by simpa [xorNode, u, Cell.flip] using hx,
    by simpa [xorNode, u, Cell.flip] using hy, hlp,
    by simpa [xorNode, u, Cell.flip] using congrArg mergeGL hgl,
    by simpa [xorNode, u, Cell.flip] using hg⟩

/-- The XOR of independent flip-symmetric cells is flip-symmetric. -/
theorem flipSym_xorLaw {μ : PMF Cell} (hμ : FlipSym μ) (r : ℕ) : FlipSym (xorLaw μ r) := by
  classical
  let f : (Fin r → Cell) → Cell := fun ω => xorNode (List.ofFn ω)
  let Φ : (Fin r → Cell) → (Fin r → Cell) := fun ω =>
    if h : ∃ i : Fin r, (ω i).g = true then
      Function.update ω (Fin.find (fun i => (ω i).g = true) h)
        ((ω (Fin.find (fun i => (ω i).g = true) h)).flip)
    else ω
  have hsome (ω : Fin r → Cell) (hflag : (f ω).g = true) :
      ∃ i : Fin r, (ω i).g = true := by
    have hany : (List.ofFn ω).any Cell.g = true := by
      simpa [f, xorNode] using hflag
    obtain ⟨c, hc, hcg⟩ := List.any_eq_true.mp hany
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
    refine ⟨i, ?_⟩
    rw [hi]
    exact hcg
  have hmass (ω : Fin r → Cell) (i : Fin r) (hi : (ω i).g = true) :
      Cslib.Probability.PMF.iid μ r (Function.update ω i (ω i).flip) =
        Cslib.Probability.PMF.iid μ r ω := by
    rw [Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases hji : j = i
    · subst j
      simpa [Function.update_apply] using hμ (ω i) hi
    · simp [Function.update_of_ne hji]
  unfold xorLaw
  apply flipSym_map (Cslib.Probability.PMF.iid μ r) f Φ
  · intro ω hflag
    have hex := hsome ω hflag
    let i := Fin.find (fun j => (ω j).g = true) hex
    have hi : (ω i).g = true := by
      exact Fin.find_spec hex
    have hΦω : Φ ω = Function.update ω i (ω i).flip := by
      unfold Φ
      rw [dite_eq_left hex]
    have hpred : ∀ j, (Function.update ω i (ω i).flip j).g = (ω j).g := by
      intro j
      by_cases hji : j = i
      · subst j
        simp [Cell.flip_g]
      · simp [Function.update_of_ne hji]
    have hnext : ∃ j : Fin r, (Function.update ω i (ω i).flip j).g = true :=
      ⟨i, by rw [hpred]; exact hi⟩
    have hfind : Fin.find (fun j => (Function.update ω i (ω i).flip j).g = true) hnext = i := by
      dsimp [i]
      apply Fin.find_congr'
      intro j
      rw [hpred j]
    have hΦupdated :
        Φ (Function.update ω i (ω i).flip) =
          Function.update (Function.update ω i (ω i).flip) i
            ((Function.update ω i (ω i).flip i).flip) := by
      unfold Φ
      rw [dite_eq_left hnext, hfind]
    calc
      Φ (Φ ω) = Φ (Function.update ω i (ω i).flip) := by rw [hΦω]
      _ = Function.update (Function.update ω i (ω i).flip) i
            ((Function.update ω i (ω i).flip i).flip) := hΦupdated
      _ = ω := by simp [Cell.flip, Function.update_idem]
  · intro ω hflag
    have hex := hsome ω hflag
    let i := Fin.find (fun j => (ω j).g = true) hex
    have hi : (ω i).g = true := Fin.find_spec hex
    have hΦω : Φ ω = Function.update ω i (ω i).flip := by
      unfold Φ
      rw [dite_eq_left hex]
    rw [hΦω]
    exact hmass ω i hi
  · intro ω hflag
    have hex := hsome ω hflag
    let i := Fin.find (fun j => (ω j).g = true) hex
    have hΦω : Φ ω = Function.update ω i (ω i).flip := by
      unfold Φ
      rw [dite_eq_left hex]
    rw [hΦω]
    exact flipSym_xorLaw_xorNode_update ω i

/-- The XOR of `r` independent cells disagrees with probability at most `r` times that of one
cell. -/
theorem disagreeMass_xorLaw_le (μ : PMF Cell) (r : ℕ) :
    disagreeMass (xorLaw μ r) ≤ r * disagreeMass μ := by
  classical
  let A : Set Cell := {c | c.x ≠ c.y}
  let f : (Fin r → Cell) → Cell := fun ω => xorNode (List.ofFn ω)
  have hfold_mem : ∀ cs : List Cell,
      cs.foldr (fun c b => Bool.xor (Bool.xor c.x c.y) b) false = true →
        ∃ c ∈ cs, c.x ≠ c.y := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro h
      simp only [List.foldr_cons] at h
      by_cases hxy : c.x = c.y
      · have htail : cs.foldr (fun c b => Bool.xor (Bool.xor c.x c.y) b) false = true := by
          simpa [hxy] using h
        obtain ⟨d, hd, hdiff⟩ := ih htail
        exact ⟨d, List.mem_cons_of_mem _ hd, hdiff⟩
      · exact ⟨c, by simp, hxy⟩
  have hevent : f ⁻¹' A ⊆ {ω | ∃ i, ω i ∈ A} := by
    intro ω hω
    have hdis : (xorNode (List.ofFn ω)).x ≠ (xorNode (List.ofFn ω)).y := by
      simpa [f, A] using hω
    have hfold :
        (List.ofFn ω).foldr (fun c b => Bool.xor (Bool.xor c.x c.y) b) false = true := by
      rw [← xorNode_x_xor_y (List.ofFn ω)]
      cases hx : (xorNode (List.ofFn ω)).x <;>
        cases hy : (xorNode (List.ofFn ω)).y <;> simp_all
    obtain ⟨c, hc, hbad⟩ := hfold_mem (List.ofFn ω) hfold
    simp only [List.mem_ofFn] at hc
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by simpa [A, hi] using hbad⟩
  have hmeasure :
      (Cslib.Probability.PMF.iid μ r).toOuterMeasure (f ⁻¹' A) ≤
        (r : ENNReal) * μ.toOuterMeasure A := by
    calc
      _ ≤ (Cslib.Probability.PMF.iid μ r).toOuterMeasure {ω | ∃ i, ω i ∈ A} :=
        MeasureTheory.measure_mono hevent
      _ ≤ _ := Cslib.Probability.PMF.iid_toOuterMeasure_exists_le μ r A
  unfold disagreeMass xorLaw
  rw [PMF.toOuterMeasure_map_apply]
  calc
    ((Cslib.Probability.PMF.iid μ r).toOuterMeasure
      ((fun ω => xorNode (List.ofFn ω)) ⁻¹' {c | c.x ≠ c.y})).toReal ≤
        ((r : ENNReal) * μ.toOuterMeasure {c | c.x ≠ c.y}).toReal := by
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _))
        hmeasure
    _ = (r : ℝ) * (μ.toOuterMeasure {c | c.x ≠ c.y}).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- The XOR of `r` independent cells is unflagged exactly when all of them are. -/
theorem openMass_xorLaw (μ : PMF Cell) (r : ℕ) :
    openMass (xorLaw μ r) = openMass μ ^ r := by
  classical
  let A : Set Cell := {c | c.g = false}
  let f : (Fin r → Cell) → Cell := fun ω => xorNode (List.ofFn ω)
  have hevent : f ⁻¹' A = {ω | ∀ i, ω i ∈ A} := by
    ext ω
    simp [f, A, xorNode, List.any_eq_false, List.mem_ofFn]
  calc
    openMass (xorLaw μ r) =
        ((Cslib.Probability.PMF.iid μ r).toOuterMeasure (f ⁻¹' A)).toReal := by
      simp [openMass, xorLaw, f, A, PMF.toOuterMeasure_map_apply]
    _ = ((Cslib.Probability.PMF.iid μ r).toOuterMeasure
        {ω | ∀ i, ω i ∈ A}).toReal := by rw [hevent]
    _ = (∏ i : Fin r, μ.toOuterMeasure A).toReal := by
      rw [Cslib.Probability.PMF.iid_toOuterMeasure_pi]
    _ = (μ.toOuterMeasure A).toReal ^ r := by
      rw [Fin.prod_const, ENNReal.toReal_pow]
    _ = openMass μ ^ r := by rfl

/-- The law of the reconciliation of two independent `μ`-cells. -/
noncomputable def recLaw (μ : PMF Cell) : PMF Cell :=
  (Cslib.Probability.PMF.iid μ 2).map fun ω => recNode (ω 0) (ω 1)

private lemma flipSym_recLaw_recNode_flag (a b : Cell) :
    (recNode a.flip b.flip).g = (recNode a b).g := by
  cases a; cases b; simp [Cell.flip, recNode]

private lemma flipSym_recLaw_recNode_flip (a b : Cell) (h : (recNode a b).g = true) :
    recNode a.flip b.flip = (recNode a b).flip := by
  cases a with
  | mk ax ay alp agl ag =>
    cases b with
    | mk bx bybit blp bgl bg =>
      cases ax <;> cases ay <;> cases bx <;> cases bybit <;>
        cases ag <;> cases bg <;> simp [Cell.flip, recNode] at h ⊢

private lemma flipSym_recLaw_recNode_flags (a b : Cell) (h : (recNode a b).g = true) :
    a.g = true ∧ b.g = true := by
  cases a with
  | mk ax ay alp agl ag =>
    cases b with
    | mk bx bybit blp bgl bg =>
      cases ax <;> cases ay <;> cases bx <;> cases bybit <;>
        cases ag <;> cases bg <;> simp [recNode] at h ⊢

/-- Reconciliation of independent flip-symmetric cells is flip-symmetric. -/
theorem flipSym_recLaw {μ : PMF Cell} (hμ : FlipSym μ) : FlipSym (recLaw μ) := by
  classical
  let f : (Fin 2 → Cell) → Cell := fun ω => recNode (ω 0) (ω 1)
  let Φ : (Fin 2 → Cell) → (Fin 2 → Cell) := fun ω =>
    if (f ω).g = true then fun i => (ω i).flip else ω
  have hflag (ω : Fin 2 → Cell) : (f (Φ ω)).g = (f ω).g := by
    by_cases h : (f ω).g = true
    · simp [Φ, h, f, flipSym_recLaw_recNode_flag]
    · simp [Φ, h]
  have hΦ : ∀ ω, (f ω).g = true → Φ (Φ ω) = ω := by
    intro ω hω
    have hω' : (f (fun i => (ω i).flip)).g = true := by
      simpa [Φ, hω] using (hflag ω).trans hω
    dsimp only [Φ]
    rw [ite_eq_left hω, ite_eq_left hω']
    funext i
    simp [Cell.flip_flip]
  have hρ : ∀ ω, (f ω).g = true →
      Cslib.Probability.PMF.iid μ 2 (Φ ω) =
        Cslib.Probability.PMF.iid μ 2 ω := by
    intro ω hω
    have hflags := flipSym_recLaw_recNode_flags (ω 0) (ω 1) (by simpa [f] using hω)
    simp only [Cslib.Probability.PMF.iid_apply, Fin.prod_univ_two, Φ, hω,
      ↓reduceIte, Fin.isValue]
    rw [hμ (ω 0) hflags.1, hμ (ω 1) hflags.2]
  have hf : ∀ ω, (f ω).g = true → f (Φ ω) = (f ω).flip := by
    intro ω hω
    have hrec : recNode (ω 0).flip (ω 1).flip = (recNode (ω 0) (ω 1)).flip :=
      flipSym_recLaw_recNode_flip _ _ (by simpa [f] using hω)
    simpa [f, Φ, hω] using hrec
  change FlipSym ((Cslib.Probability.PMF.iid μ 2).map f)
  exact flipSym_map (Cslib.Probability.PMF.iid μ 2) f Φ hΦ hρ hf

/-- A reconciled cell disagrees with probability at most the square of that of one cell. -/
theorem disagreeMass_recLaw_le (μ : PMF Cell) :
    disagreeMass (recLaw μ) ≤ disagreeMass μ ^ 2 := by
  classical
  let bad : Set Cell := {c | c.x ≠ c.y}
  let f : (Fin 2 → Cell) → Cell := fun ω => recNode (ω 0) (ω 1)
  have hsub : f ⁻¹' bad ⊆ {ω | ∀ i, ω i ∈ bad} := by
    intro ω hω i
    fin_cases i
    · cases hacc : (Bool.xor (ω 0).x (ω 1).x == Bool.xor (ω 0).y (ω 1).y) with
      | false => simp [f, bad, recNode, hacc] at hω
      | true =>
        have hfirst : (ω 0).x ≠ (ω 0).y := by
          simpa [f, bad, recNode, hacc] using hω
        exact hfirst
    · cases hacc : (Bool.xor (ω 0).x (ω 1).x == Bool.xor (ω 0).y (ω 1).y) with
      | false => simp [f, bad, recNode, hacc] at hω
      | true =>
        have hfirst : (ω 0).x ≠ (ω 0).y := by
          simpa [f, bad, recNode, hacc] using hω
        have hpar : Bool.xor (ω 0).x (ω 1).x = Bool.xor (ω 0).y (ω 1).y := by
          simpa using hacc
        intro heq
        have heq' : (ω 1).x = (ω 1).y := by
          simpa using heq
        apply hfirst
        have hpar' := hpar
        rw [heq'] at hpar'
        exact Bool.xor_left_inj.mp hpar'
  calc
    disagreeMass (recLaw μ) =
        ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure (f ⁻¹' bad)).toReal := by
          simp [disagreeMass, recLaw, f, bad, PMF.toOuterMeasure_map_apply]
    _ ≤ ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure
        {ω | ∀ i, ω i ∈ bad}).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub
    _ = disagreeMass μ ^ 2 := by
          rw [Cslib.Probability.PMF.iid_toOuterMeasure_pi]
          simp [disagreeMass, bad]

/-- A reconciled cell is unflagged with probability at most `2e + 2u`. -/
theorem openMass_recLaw_le (μ : PMF Cell) :
    openMass (recLaw μ) ≤ 2 * disagreeMass μ + 2 * openMass μ := by
  classical
  let ρ := Cslib.Probability.PMF.iid μ 2
  let f : (Fin 2 → Cell) → Cell := fun ω => recNode (ω 0) (ω 1)
  let bad₀ : Set (Fin 2 → Cell) := {ω | (ω 0).x ≠ (ω 0).y}
  let bad₁ : Set (Fin 2 → Cell) := {ω | (ω 1).x ≠ (ω 1).y}
  let open₀ : Set (Fin 2 → Cell) := {ω | (ω 0).g = false}
  let open₁ : Set (Fin 2 → Cell) := {ω | (ω 1).g = false}
  let event : Set (Fin 2 → Cell) := {ω | (f ω).g = false}
  have hcover : event ⊆ bad₀ ∪ bad₁ ∪ open₀ ∪ open₁ := by
    intro ω hω
    simp only [Set.mem_union]
    change (recNode (ω 0) (ω 1)).g = false at hω
    by_cases hacc : Bool.xor (ω 0).x (ω 1).x == Bool.xor (ω 0).y (ω 1).y
    · have hflags : (ω 0).g = false ∨ (ω 1).g = false := by
        cases h₀ : (ω 0).g <;> cases h₁ : (ω 1).g <;>
          simp_all [recNode]
      rcases hflags with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · have hbad : (ω 0).x ≠ (ω 0).y ∨ (ω 1).x ≠ (ω 1).y := by
        by_cases h₀ : (ω 0).x = (ω 0).y
        · by_cases h₁ : (ω 1).x = (ω 1).y
          · exact False.elim (hacc (by simp [h₀, h₁]))
          · exact Or.inr h₁
        · exact Or.inl h₀
      rcases hbad with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
  have hbadMass₀ : (ρ.toOuterMeasure bad₀).toReal = disagreeMass μ := by
    change ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure
      {ω | ω 0 ∈ {c | c.x ≠ c.y}}).toReal = _
    rw [Cslib.Probability.PMF.iid_toOuterMeasure_coord]
    rfl
  have hbadMass₁ : (ρ.toOuterMeasure bad₁).toReal = disagreeMass μ := by
    change ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure
      {ω | ω 1 ∈ {c | c.x ≠ c.y}}).toReal = _
    rw [Cslib.Probability.PMF.iid_toOuterMeasure_coord]
    rfl
  have hopenMass₀ : (ρ.toOuterMeasure open₀).toReal = openMass μ := by
    change ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure
      {ω | ω 0 ∈ {c | c.g = false}}).toReal = _
    rw [Cslib.Probability.PMF.iid_toOuterMeasure_coord]
    rfl
  have hopenMass₁ : (ρ.toOuterMeasure open₁).toReal = openMass μ := by
    change ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure
      {ω | ω 1 ∈ {c | c.g = false}}).toReal = _
    rw [Cslib.Probability.PMF.iid_toOuterMeasure_coord]
    rfl
  have h01 : (ρ.toOuterMeasure (bad₀ ∪ bad₁)).toReal ≤
      (ρ.toOuterMeasure bad₀).toReal + (ρ.toOuterMeasure bad₁).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_add ρ (by
      intro ω hω
      exact hω)
  have h012 : (ρ.toOuterMeasure (bad₀ ∪ bad₁ ∪ open₀)).toReal ≤
      (ρ.toOuterMeasure (bad₀ ∪ bad₁)).toReal + (ρ.toOuterMeasure open₀).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_add ρ (by
      intro ω hω
      exact hω)
  have h0123 : (ρ.toOuterMeasure (bad₀ ∪ bad₁ ∪ open₀ ∪ open₁)).toReal ≤
      (ρ.toOuterMeasure (bad₀ ∪ bad₁ ∪ open₀)).toReal + (ρ.toOuterMeasure open₁).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_le_add ρ (by
      intro ω hω
      exact hω)
  have hleft : openMass (recLaw μ) = (ρ.toOuterMeasure event).toReal := by
    simp [openMass, recLaw, ρ, event, f, PMF.toOuterMeasure_map_apply]
  calc
    openMass (recLaw μ) = (ρ.toOuterMeasure event).toReal := hleft
    _ ≤ (ρ.toOuterMeasure (bad₀ ∪ bad₁ ∪ open₀ ∪ open₁)).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono ρ hcover
    _ ≤ 2 * disagreeMass μ + 2 * openMass μ := by
      linarith [h01, h012, h0123, hbadMass₀, hbadMass₁, hopenMass₀, hopenMass₁]

/-- The level laws: level `0` is the XOR of `r` cells, level `t + 1` the XOR of two independent
reconciliations of level-`t` cells. -/
noncomputable def levelLaw (μ : PMF Cell) (r : ℕ) : ℕ → PMF Cell
  | 0 => xorLaw μ r
  | t + 1 => xorLaw (recLaw (levelLaw μ r t)) 2

/-- Every level law of a flip-symmetric law is flip-symmetric. -/
theorem flipSym_levelLaw {μ : PMF Cell} (hμ : FlipSym μ) (r t : ℕ) :
    FlipSym (levelLaw μ r t) := by
  induction t with
  | zero =>
      simpa [levelLaw] using flipSym_xorLaw hμ r
  | succ t ih =>
      simpa [levelLaw] using flipSym_xorLaw (flipSym_recLaw ih) 2

/-- If `r e ≤ 1/32`, level `t` disagrees with probability at most `(1/2)^(2^t) / 16`. -/
theorem disagreeMass_levelLaw_le (μ : PMF Cell) (r : ℕ)
    (h0 : (r : ℝ) * disagreeMass μ ≤ 1 / 32) (t : ℕ) :
    disagreeMass (levelLaw μ r t) ≤ (1 / 2 : ℝ) ^ (2 ^ t) / 16 := by
  induction t with
  | zero =>
      have hbase := (disagreeMass_xorLaw_le μ r).trans h0
      norm_num [levelLaw] at ⊢
      exact hbase
  | succ t ih =>
      let e := disagreeMass (levelLaw μ r t)
      let q := (1 / 2 : ℝ) ^ (2 ^ t) / 16
      have ih' : e ≤ q := ih
      have he : 0 ≤ e := by
        dsimp [e, disagreeMass]
        exact ENNReal.toReal_nonneg
      have hsq : e ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ he ih' 2
      have hstep : disagreeMass (levelLaw μ r (t + 1)) ≤ 2 * e ^ 2 := by
        change disagreeMass (xorLaw (recLaw (levelLaw μ r t)) 2) ≤
          2 * disagreeMass (levelLaw μ r t) ^ 2
        calc
          _ ≤ 2 * disagreeMass (recLaw (levelLaw μ r t)) := by
            simpa using disagreeMass_xorLaw_le (recLaw (levelLaw μ r t)) 2
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_left (disagreeMass_recLaw_le _) (by norm_num)
      have hscale : 2 * q ^ 2 ≤ (1 / 2 : ℝ) ^ (2 ^ (t + 1)) / 16 := by
        dsimp [q]
        have hexp : 2 ^ (t + 1) = 2 ^ t * 2 := by rw [Nat.pow_succ]
        rw [hexp, pow_mul]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (2 ^ t))]
      calc
        disagreeMass (levelLaw μ r (t + 1)) ≤ 2 * e ^ 2 := hstep
        _ ≤ 2 * q ^ 2 := by exact mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (2 ^ (t + 1)) / 16 := hscale

/-- If `r e ≤ 1/32` and `u^r ≤ 1/32`, level `t` is unflagged with probability at most
`(1/2)^(2^t) / 16`. -/
theorem openMass_levelLaw_le (μ : PMF Cell) (r : ℕ)
    (h0 : (r : ℝ) * disagreeMass μ ≤ 1 / 32) (h1 : openMass μ ^ r ≤ 1 / 32) (t : ℕ) :
    openMass (levelLaw μ r t) ≤ (1 / 2 : ℝ) ^ (2 ^ t) / 16 := by
  induction t with
  | zero =>
      have hbase : openMass (levelLaw μ r 0) ≤ 1 / 32 := by
        simpa [levelLaw, openMass_xorLaw] using h1
      norm_num at hbase ⊢
      exact hbase
  | succ t ih =>
      let ν := levelLaw μ r t
      let q : ℝ := (1 / 2 : ℝ) ^ (2 ^ t) / 16
      have he : disagreeMass ν ≤ q := by
        simpa [ν, q] using disagreeMass_levelLaw_le μ r h0 t
      have hu : openMass ν ≤ q := by
        simpa [ν, q] using ih
      have hrec : openMass (recLaw ν) ≤ 4 * q := by
        calc
          openMass (recLaw ν) ≤ 2 * disagreeMass ν + 2 * openMass ν :=
            openMass_recLaw_le ν
          _ ≤ 4 * q := by nlinarith
      have hrec_nonneg : 0 ≤ openMass (recLaw ν) := by
        dsimp [openMass]
        exact ENNReal.toReal_nonneg
      have hrec_sq : openMass (recLaw ν) ^ 2 ≤ (4 * q) ^ 2 :=
        pow_le_pow_left₀ hrec_nonneg hrec 2
      have hscale : (4 * q) ^ 2 = (1 / 2 : ℝ) ^ (2 ^ (t + 1)) / 16 := by
        dsimp [q]
        have hexp : 2 ^ (t + 1) = 2 ^ t * 2 := by rw [Nat.pow_succ]
        rw [hexp, pow_mul]
        ring
      change openMass (xorLaw (recLaw ν) 2) ≤ _
      rw [openMass_xorLaw]
      calc
        openMass (recLaw ν) ^ 2 ≤ (4 * q) ^ 2 := hrec_sq
        _ = (1 / 2 : ℝ) ^ (2 ^ (t + 1)) / 16 := hscale

/-- Guessing Alice's bits of `K` independent flip-symmetric cells from their public parts
succeeds with probability at most `K · u + 2^{-K}`. -/
theorem iid_guess_le {μ : PMF Cslib.Crypto.KAAmp.Cell}
    (hμ : Cslib.Crypto.KAAmp.FlipSym μ) (K : ℕ)
    (guess : (Fin K → List Bool × List (List Bool)) → PMF (List Bool)) :
    (((Cslib.Probability.PMF.iid μ K).bind fun ω =>
        (guess fun j => ((ω j).lp, (ω j).gl)).map
          fun k => decide (k = List.ofFn fun j => (ω j).x)) true).toReal ≤
      K * Cslib.Crypto.KAAmp.openMass μ + (1 / 2 : ℝ) ^ K := by
  classical
  let ρ := Cslib.Probability.PMF.iid μ K
  let view (ω : Fin K → Cslib.Crypto.KAAmp.Cell) :=
    fun j => ((ω j).lp, (ω j).gl)
  let key (ω : Fin K → Cslib.Crypto.KAAmp.Cell) :=
    List.ofFn fun j => (ω j).x
  let E : Set (Fin K → Cslib.Crypto.KAAmp.Cell) := {ω | ∀ j, (ω j).g = true}
  let success : ENNReal :=
    ∑' ω, ρ ω * guess (view ω) (key ω)
  let bad : ENNReal :=
    ∑' ω, (if ω ∈ E then 0 else ρ ω * guess (view ω) (key ω))
  let good : ENNReal :=
    ∑' ω, (if ω ∈ E then ρ ω * guess (view ω) (key ω) else 0)
  have hprob :
      (((ρ).bind fun ω =>
          (guess (view ω)).map fun k => decide (k = key ω)) true) = success := by
    rw [PMF.bind_apply]
    unfold success
    refine tsum_congr fun ω => ?_
    rw [Cslib.Probability.PMF.map_apply_true]
    simp only [view, key]
    rw [tsum_eq_single (List.ofFn fun j => (ω j).x)]
    · simp
    · intro k hk
      by_cases heq : k = List.ofFn fun j => (ω j).x
      · exact (hk heq).elim
      · simp [heq]
  have hsplit : success = bad + good := by
    unfold success bad good
    rw [← tsum_add]
    refine tsum_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  have hbad : bad ≤ ρ.toOuterMeasure Eᶜ := by
    unfold bad
    calc
      _ ≤ ∑' ω, (if ω ∈ Eᶜ then ρ ω else 0) := by
        refine tsum_le_tsum fun ω => ?_
        by_cases hω : ω ∈ E
        · simp [hω]
        · simp only [hω, Set.mem_compl_iff, ite_not]
          calc
            ρ ω * guess (view ω) (key ω) ≤ ρ ω * 1 :=
              mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
            _ = ρ ω := by simp
      _ = ρ.toOuterMeasure Eᶜ := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun ω => ?_
        by_cases hω : ω ∈ Eᶜ <;> simp [hω]
  have hEcompl : Eᶜ = {ω | ∃ j, (ω j).g = false} := by
    ext ω
    simp [E]
  have hbad' : ρ.toOuterMeasure Eᶜ ≤
      (K : ENNReal) * μ.toOuterMeasure {c | c.g = false} := by
    rw [hEcompl]
    simpa [ρ] using
      Cslib.Probability.PMF.iid_toOuterMeasure_exists_le μ K {c | c.g = false}
  have hgood : good ≤ (1 / 2 : ENNReal) ^ K := by
    let φ (T : Fin K → Bool) (ω : Fin K → Cslib.Crypto.KAAmp.Cell) :
        Fin K → Cslib.Crypto.KAAmp.Cell :=
      fun j => if T j then (ω j).flip else ω j
    let q (ω : Fin K → Cslib.Crypto.KAAmp.Cell) := guess (view ω) (key ω)
    have hflag (T : Fin K → Bool) (ω : Fin K → Cslib.Crypto.KAAmp.Cell) :
        (φ T ω ∈ E) ↔ ω ∈ E := by
      have hpoint (j : Fin K) : (φ T ω j).g = (ω j).g := by
        by_cases ht : T j <;> simp [φ, ht, Cslib.Crypto.KAAmp.Cell.flip]
      constructor
      · intro h j
        have hj := h j
        rw [hpoint j] at hj
        exact hj
      · intro h j
        rw [hpoint j]
        exact h j
    have hview (T : Fin K → Bool) (ω : Fin K → Cslib.Crypto.KAAmp.Cell) :
        view (φ T ω) = view ω := by
      funext j
      by_cases hj : T j <;> simp [φ, view, hj, Cslib.Crypto.KAAmp.Cell.flip]
    have hinv (T : Fin K → Bool) : Function.Involutive (φ T) := by
      intro ω
      funext j
      by_cases hj : T j <;> simp [φ, hj, Cslib.Crypto.KAAmp.Cell.flip_flip]
    have hmass (T : Fin K → Bool) (ω : Fin K → Cslib.Crypto.KAAmp.Cell)
        (hω : ω ∈ E) : ρ (φ T ω) = ρ ω := by
      rw [Cslib.Probability.PMF.iid_apply, Cslib.Probability.PMF.iid_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : T j
      · simp [φ, hj, hμ (ω j) (hω j)]
      · simp [φ, hj]
    have hinj (ω : Fin K → Cslib.Crypto.KAAmp.Cell) (hω : ω ∈ E) :
        Function.Injective (fun T : Fin K → Bool => key (φ T ω)) := by
      intro T₁ T₂ hkeys
      have hfun : (fun j => (φ T₁ ω j).x) = fun j => (φ T₂ ω j).x :=
        List.ofFn_injective (by simpa [key] using hkeys)
      funext j
      have hj := congrFun hfun j
      by_cases h₁ : T₁ j = true
      · by_cases h₂ : T₂ j = true
        · simp [h₁, h₂]
        · have hne : (ω j).flip.x ≠ (ω j).x := by
            cases hx : (ω j).x <;> simp [Cslib.Crypto.KAAmp.Cell.flip, hx]
          exact False.elim (hne (by simpa [φ, h₁, h₂] using hj))
      · by_cases h₂ : T₂ j = true
        · have hne : (ω j).x ≠ (ω j).flip.x := by
            cases hx : (ω j).x <;> simp [Cslib.Crypto.KAAmp.Cell.flip, hx]
          exact False.elim (hne (by simpa [φ, h₁, h₂] using hj))
        · simp [h₁, h₂]
    have hmask (ω : Fin K → Cslib.Crypto.KAAmp.Cell) (hω : ω ∈ E) :
        (∑ T : Fin K → Bool, guess (view ω) (key (φ T ω))) ≤ 1 := by
      calc
        (∑ T : Fin K → Bool, guess (view ω) (key (φ T ω))) =
            ∑' T : Fin K → Bool, guess (view ω) (key (φ T ω)) := by simp
        _ ≤ ∑' k : List Bool, guess (view ω) k :=
          tsum_comp_le_tsum_of_injective (hinj ω hω) (guess (view ω))
        _ = 1 := (guess (view ω)).tsum_coe
    have hsumT (T : Fin K → Bool) :
        good = ∑' ω, (if ω ∈ E then ρ ω * q (φ T ω) else 0) := by
      let e : Equiv.Perm (Fin K → Cslib.Crypto.KAAmp.Cell) :=
        Function.Involutive.toPerm (φ T) (hinv T)
      calc
        good = ∑' ω, (if e ω ∈ E then ρ (e ω) * q (e ω) else 0) := by
          unfold good
          rw [← e.tsum_eq fun ω => if ω ∈ E then ρ ω * q ω else 0]
        _ = ∑' ω, (if ω ∈ E then ρ ω * q (φ T ω) else 0) := by
          refine tsum_congr fun ω => ?_
          by_cases hω : ω ∈ E
          · have hω' : e ω ∈ E := (hflag T ω).2 hω
            rw [ite_eq_left hω', ite_eq_left hω]
            change ρ (φ T ω) * q (φ T ω) = ρ ω * q (φ T ω)
            exact congrArg (fun z => z * q (φ T ω)) (hmass T ω hω)
          · have hω' : e ω ∉ E := fun he => hω ((hflag T ω).1 he)
            simp [hω, hω']
    have hsumAverage :
        (Fintype.card (Fin K → Bool) : ENNReal) * good ≤ ρ.toOuterMeasure E := by
      have hleft :
          (Fintype.card (Fin K → Bool) : ENNReal) * good =
            ∑ T : Fin K → Bool, ∑' ω,
              (if ω ∈ E then ρ ω * q (φ T ω) else 0) := by
        calc
          _ = ∑ T : Fin K → Bool, good := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ T : Fin K → Bool, ∑' ω,
                (if ω ∈ E then ρ ω * q (φ T ω) else 0) := by
              apply Finset.sum_congr rfl
              intro T _
              exact hsumT T
      have hswap :
          (∑ T : Fin K → Bool, ∑' ω,
            (if ω ∈ E then ρ ω * q (φ T ω) else 0)) =
          ∑' ω, ∑ T : Fin K → Bool,
            (if ω ∈ E then ρ ω * q (φ T ω) else 0) := by
        calc
          _ = ∑' T : Fin K → Bool, ∑' ω,
                (if ω ∈ E then ρ ω * q (φ T ω) else 0) := by simp
          _ = ∑' ω, ∑' T : Fin K → Bool,
                (if ω ∈ E then ρ ω * q (φ T ω) else 0) := tsum_comm
          _ = _ := by simp
      rw [hleft, hswap]
      calc
        _ ≤ ∑' ω, (if ω ∈ E then ρ ω else 0) := by
          refine tsum_le_tsum fun ω => ?_
          by_cases hω : ω ∈ E
          · simp only [hω, ↓reduceIte]
            have hsum : (∑ T : Fin K → Bool, q (φ T ω)) =
                ∑ T : Fin K → Bool, guess (view ω) (key (φ T ω)) := by
              apply Finset.sum_congr rfl
              intro T _
              simp [q, hview]
            rw [← Finset.mul_sum, hsum]
            calc
              ρ ω * (∑ T : Fin K → Bool, guess (view ω) (key (φ T ω))) =
                  (∑ T : Fin K → Bool, guess (view ω) (key (φ T ω))) * ρ ω :=
                mul_comm _ _
              _ ≤ 1 * ρ ω := mul_le_mul_of_nonneg_right (hmask ω hω) zero_le
              _ = ρ ω := one_mul _
          · simp [hω]
        _ = ρ.toOuterMeasure E := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun ω => ?_
          by_cases hω : ω ∈ E <;> simp [hω]
    have hcard : (Fintype.card (Fin K → Bool) : ENNReal) = (2 : ENNReal) ^ K := by
      simp
    have hcard_ne_zero : (Fintype.card (Fin K → Bool) : ENNReal) ≠ 0 := by
      rw [hcard]
      positivity
    have hcard_ne_top : (Fintype.card (Fin K → Bool) : ENNReal) ≠ ⊤ := by
      rw [hcard]
      simp
    have hgood_div : good ≤ ρ.toOuterMeasure E /
        (Fintype.card (Fin K → Bool) : ENNReal) := by
      apply (ENNReal.le_div_iff_mul_le
        (Or.inl hcard_ne_zero) (Or.inl hcard_ne_top)).2
      simpa [mul_comm] using hsumAverage
    have hE_le_one : ρ.toOuterMeasure E ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_le_one ρ E
    calc
      good ≤ ρ.toOuterMeasure E /
          (Fintype.card (Fin K → Bool) : ENNReal) := hgood_div
      _ ≤ 1 /
          (Fintype.card (Fin K → Bool) : ENNReal) := by
        calc
          ρ.toOuterMeasure E / (Fintype.card (Fin K → Bool) : ENNReal) =
              ρ.toOuterMeasure E * (Fintype.card (Fin K → Bool) : ENNReal)⁻¹ :=
            div_eq_mul_inv _ _
          _ ≤ 1 * (Fintype.card (Fin K → Bool) : ENNReal)⁻¹ :=
            mul_le_mul_of_nonneg_right hE_le_one (by positivity)
          _ = 1 / (Fintype.card (Fin K → Bool) : ENNReal) := (div_eq_mul_inv _ _).symm
      _ = (1 / 2 : ENNReal) ^ K := by
        rw [hcard]
        simp only [div_eq_mul_inv, one_mul]
        exact ENNReal.inv_pow
  have hbound : success ≤
      (K : ENNReal) * μ.toOuterMeasure {c | c.g = false} + (1 / 2 : ENNReal) ^ K := by
    rw [hsplit]
    exact add_le_add (hbad.trans hbad') hgood
  have hfin₁ : ((K : ENNReal) * μ.toOuterMeasure {c | c.g = false}) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
  have hfin₂ : ((1 / 2 : ENNReal) ^ K) ≠ ⊤ := by simp
  calc
    (((Cslib.Probability.PMF.iid μ K).bind fun ω =>
        (guess fun j => ((ω j).lp, (ω j).gl)).map
          fun k => decide (k = List.ofFn fun j => (ω j).x)) true).toReal ≤
        ((K : ENNReal) * μ.toOuterMeasure {c | c.g = false} +
          (1 / 2 : ENNReal) ^ K).toReal :=
      ENNReal.toReal_mono (ne_of_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr
        ⟨hfin₁, hfin₂⟩))) (hprob ▸ hbound)
    _ = K * Cslib.Crypto.KAAmp.openMass μ + (1 / 2 : ℝ) ^ K := by
      simp only [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, Cslib.Crypto.KAAmp.openMass,
        ENNReal.toReal_pow]
      norm_num [ENNReal.toReal_div]

/-- Level `0`: the XORs of the `W` consecutive groups of `r` leaves. -/
def level0 (r W : ℕ) (leaves : List Cell) : List Cell := (chunks r W leaves).map xorNode

/-- Reconciliation of consecutive pairs of cells. -/
def recLevel (cs : List Cell) : List Cell :=
  (chunks 2 (cs.length / 2) cs).map fun p => recNode (p.getD 0 default) (p.getD 1 default)

/-- XOR of consecutive pairs of cells. -/
def xorLevel (cs : List Cell) : List Cell := (chunks 2 (cs.length / 2) cs).map xorNode

/-- One level: reconcile consecutive pairs, then XOR consecutive pairs of the results. -/
def levelUp (cs : List Cell) : List Cell := xorLevel (recLevel cs)

/-- The top cells: level `0` with `K · 4^s` groups of `r` leaves, followed by `s` levels. -/
def topCells (r s K : ℕ) (leaves : List Cell) : List Cell :=
  levelUp^[s] (level0 r (K * 4 ^ s) leaves)

private lemma law_levelCells_recLevel (μ : PMF Cell) (m : ℕ) :
    (Cslib.Probability.PMF.iid μ (m * 2)).map
        (fun ω => recLevel (List.ofFn ω)) =
      (Cslib.Probability.PMF.iid (recLaw μ) m).map List.ofFn := by
  let f : List Cell → Cell := fun p => recNode (p.getD 0 default) (p.getD 1 default)
  have hleft :
      (fun ω : Fin (m * 2) → Cell => recLevel (List.ofFn ω)) =
        (fun ω => (chunks 2 m (List.ofFn ω)).map f) := by
    funext ω
    simp [recLevel, f, chunks]
  have hright :
      (Cslib.Probability.PMF.iid μ 2).map (fun ω => f (List.ofFn ω)) = recLaw μ := by
    rw [recLaw]
    congr 1
  rw [hleft, iid_map_chunks μ 2 m f, hright]

private lemma law_levelCells_xorLevel (μ : PMF Cell) (m : ℕ) :
    (Cslib.Probability.PMF.iid μ (m * 2)).map
        (fun ω => xorLevel (List.ofFn ω)) =
      (Cslib.Probability.PMF.iid (xorLaw μ 2) m).map List.ofFn := by
  let f : List Cell → Cell := xorNode
  have hleft :
      (fun ω : Fin (m * 2) → Cell => xorLevel (List.ofFn ω)) =
        (fun ω => (chunks 2 m (List.ofFn ω)).map f) := by
    funext ω
    simp [xorLevel, f, chunks]
  have hright :
      (Cslib.Probability.PMF.iid μ 2).map (fun ω => f (List.ofFn ω)) = xorLaw μ 2 := by
    rfl
  rw [hleft, iid_map_chunks μ 2 m f, hright]

private lemma law_levelCells_levelUp (μ : PMF Cell) (m : ℕ) :
    (Cslib.Probability.PMF.iid μ (m * 4)).map
        (fun ω => levelUp (List.ofFn ω)) =
      (Cslib.Probability.PMF.iid (xorLaw (recLaw μ) 2) m).map List.ofFn := by
  have hmul : m * 4 = (m * 2) * 2 := by omega
  rw [hmul]
  calc
    (Cslib.Probability.PMF.iid μ ((m * 2) * 2)).map
        (fun ω => levelUp (List.ofFn ω)) =
      ((Cslib.Probability.PMF.iid μ ((m * 2) * 2)).map
          (fun ω => recLevel (List.ofFn ω))).map xorLevel := by
        change (Cslib.Probability.PMF.iid μ ((m * 2) * 2)).map
          ((fun cs => xorLevel cs) ∘ fun ω => recLevel (List.ofFn ω)) = _
        rw [← PMF.map_comp]
    _ = ((Cslib.Probability.PMF.iid (recLaw μ) (m * 2)).map List.ofFn).map xorLevel := by
      rw [law_levelCells_recLevel]
    _ = (Cslib.Probability.PMF.iid (recLaw μ) (m * 2)).map
        (fun ω => xorLevel (List.ofFn ω)) := by
      rw [PMF.map_comp]
      rfl
    _ = (Cslib.Probability.PMF.iid (xorLaw (recLaw μ) 2) m).map List.ofFn :=
      law_levelCells_xorLevel (recLaw μ) m

/-- For `K · 4^s · r` independent `μ`-leaves, the cells after `t ≤ s` levels are
`K · 4^(s-t)` independent cells of the level law `t`. -/
theorem law_levelCells (μ : PMF Cell) (r s K t : ℕ) (ht : t ≤ s) :
    (Cslib.Probability.PMF.iid μ (K * 4 ^ s * r)).map
        (fun ω => levelUp^[t] (level0 r (K * 4 ^ s) (List.ofFn ω))) =
      (Cslib.Probability.PMF.iid (levelLaw μ r t) (K * 4 ^ (s - t))).map List.ofFn := by
  induction t generalizing r s K with
  | zero =>
      simpa [levelLaw, xorLaw, level0] using
        (iid_map_chunks μ r (K * 4 ^ s) xorNode)
  | succ t ih =>
      let m := K * 4 ^ (s - (t + 1))
      have hcount : K * 4 ^ (s - t) = m * 4 := by
        have hsub : s - t = (s - (t + 1)) + 1 := by omega
        rw [hsub, pow_succ, Nat.mul_assoc]
      have hiter (ω : Fin (K * 4 ^ s * r) → Cell) :
          levelUp^[t + 1] (level0 r (K * 4 ^ s) (List.ofFn ω)) =
            levelUp (levelUp^[t] (level0 r (K * 4 ^ s) (List.ofFn ω))) := by
        simpa only [Nat.add_one] using
          (Function.iterate_succ_apply' levelUp t
            (level0 r (K * 4 ^ s) (List.ofFn ω)))
      rw [show (fun ω : Fin (K * 4 ^ s * r) → Cell =>
          levelUp^[t + 1] (level0 r (K * 4 ^ s) (List.ofFn ω))) =
            (fun ω => levelUp (levelUp^[t] (level0 r (K * 4 ^ s) (List.ofFn ω)))) from by
              funext ω
              exact hiter ω]
      change (Cslib.Probability.PMF.iid μ (K * 4 ^ s * r)).map
          ((fun cs => levelUp cs) ∘
            fun ω => levelUp^[t] (level0 r (K * 4 ^ s) (List.ofFn ω))) = _
      rw [← PMF.map_comp]
      rw [ih r s K (by omega)]
      rw [hcount]
      rw [PMF.map_comp]
      simpa [Function.comp_def, levelLaw, m] using
        (law_levelCells_levelUp (levelLaw μ r t) m)

/-- For `K · 4^s · r` independent `μ`-leaves, the top cells are `K` independent cells of the
level law `s`. -/
theorem law_topCells (μ : PMF Cell) (r s K : ℕ) :
    (Cslib.Probability.PMF.iid μ (K * 4 ^ s * r)).map
        (fun ω => topCells r s K (List.ofFn ω)) =
      (Cslib.Probability.PMF.iid (levelLaw μ r s) K).map List.ofFn := by
  have h := law_levelCells μ r s K s (Nat.le_refl s)
  have hc : K * 4 ^ (s - s) = K := by simp
  rw [hc] at h
  simpa [topCells] using h

/-- The parity of a list of bits. -/
def xorBits (l : List Bool) : Bool := l.foldr Bool.xor false

/-- The parities of the `W` consecutive groups of `r` bits. -/
def groupXor (r W : ℕ) (xs : List Bool) : List Bool := (chunks r W xs).map xorBits

/-- The acceptance bits of the gates of one level: gate `i` accepts iff the parities of the
values `2i`, `2i + 1` of the two parties agree. -/
def accList (vA vB : List Bool) : List Bool :=
  (List.range (vA.length / 2)).map fun i =>
    Bool.xor (vA.getD (2 * i) false) (vA.getD (2 * i + 1) false) ==
      Bool.xor (vB.getD (2 * i) false) (vB.getD (2 * i + 1) false)

/-- The public bits of one level: for each gate, Alice's parity and the acceptance bit. -/
def gateSeg (vA vB : List Bool) : List Bool :=
  (List.range (vA.length / 2)).flatMap fun i =>
    [Bool.xor (vA.getD (2 * i) false) (vA.getD (2 * i + 1) false), (accList vA vB).getD i false]

/-- The values of one party after one level: the reconciled outputs `acc_i && v_{2i}`, XORed
in consecutive pairs. -/
def nextVals (v accs : List Bool) : List Bool :=
  (chunks 2 (v.length / 4) ((List.range (v.length / 2)).map fun i =>
    accs.getD i false && v.getD (2 * i) false)).map xorBits

/-- The cell with its leaf part erased and its flag cleared. -/
def Cell.forget (c : Cell) : Cell := { c with lp := [], g := false }

/-- Mapping an entrywise function commutes with taking consecutive chunks. -/
private theorem level_cells_spec_chunks_map {α β : Type*} (m n : ℕ) (l : List α)
    (f : α → β) : chunks m n (l.map f) = (chunks m n l).map (List.map f) := by
  simp [chunks, ← List.map_drop, ← List.map_take]

/-- Erasing the leaf parts and flags of an XOR node gives the XOR node of the erased cells. -/
private theorem levelCells_spec_xor_node_forget (cs : List Cell) :
    Cell.forget (xorNode cs) = xorNode (cs.map Cell.forget) := by
  simp [Cell.forget, xorNode, List.foldr_map, List.map_map, Function.comp_def]

/-- Erasing the leaf parts and flags of a reconciliation node gives the node of the erased cells. -/
private theorem levelCells_spec_rec_node_forget (a b : Cell) :
    Cell.forget (recNode a b) = recNode (Cell.forget a) (Cell.forget b) := by
  simp [Cell.forget, recNode]

/-- Looking up an erased cell agrees with erasing the corresponding looked-up cell,
including the default. -/
private theorem levelCells_spec_get_d_map_forget (cs : List Cell) (i : ℕ) :
    (cs.map Cell.forget).getD i default = Cell.forget (cs.getD i default) := by
  induction cs generalizing i with
  | nil =>
      simp only [List.map_nil, List.getD_nil]
      rfl
  | cons c cs ih =>
      cases i with
      | zero => rfl
      | succ i => simpa using ih i

/-- Erasing cells commutes with pairwise reconciliation. -/
private theorem levelCells_spec_rec_level_map_forget (cs : List Cell) :
    recLevel (cs.map Cell.forget) = (recLevel cs).map Cell.forget := by
  unfold recLevel
  rw [show (cs.map Cell.forget).length = cs.length by simp]
  rw [level_cells_spec_chunks_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def]
  rw [levelCells_spec_get_d_map_forget, levelCells_spec_get_d_map_forget,
    levelCells_spec_rec_node_forget]

/-- Erasing cells commutes with pairwise XOR. -/
private theorem levelCells_spec_xor_level_map_forget (cs : List Cell) :
    xorLevel (cs.map Cell.forget) = (xorLevel cs).map Cell.forget := by
  simp [xorLevel, level_cells_spec_chunks_map, List.map_map, Function.comp_def,
    levelCells_spec_xor_node_forget]

/-- Erasing cells commutes with one complete level. -/
private theorem levelCells_spec_level_up_map_forget (cs : List Cell) :
    levelUp (cs.map Cell.forget) = (levelUp cs).map Cell.forget := by
  rw [levelUp, levelUp, levelCells_spec_rec_level_map_forget,
    levelCells_spec_xor_level_map_forget]

/-- Erasing cells commutes with the initial XOR layer. -/
private theorem levelCells_spec_level0_map_forget (r W : ℕ) (leaves : List Cell) :
    level0 r W (leaves.map Cell.forget) = (level0 r W leaves).map Cell.forget := by
  simp [level0, level_cells_spec_chunks_map, List.map_map, Function.comp_def,
    levelCells_spec_xor_node_forget]

/-- One level divides the number of cells by four. -/
private theorem level_cells_level_up_length (cs : List Cell) :
    (levelUp cs).length = cs.length / 4 := by
  simp [levelUp, recLevel, xorLevel, chunks, Nat.div_div_eq_div_mul]

/-- The initial level has `K * 4^s` cells, and each complete level divides this count by four. -/
private theorem level_cells_count (r s K : ℕ) (leaves : List Cell) (t : ℕ)
    (ht : t ≤ s) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    (cs t).length = K * 4 ^ (s - t) := by
  dsimp only
  induction t with
  | zero => simp [level0, chunks]
  | succ t ih =>
      have ht' : t ≤ s := Nat.le_trans (Nat.le_succ t) ht
      rw [Function.iterate_succ_apply', level_cells_level_up_length, ih ht']
      have hexp : s - t = (s - (t + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      rw [← Nat.mul_assoc, Nat.mul_comm (K * 4 ^ (s - (t + 1))) 4,
        Nat.mul_div_right _ (by decide : 0 < 4)]

private lemma cell_chunk_mem {α : Type*} {m n : ℕ}
    {l : List α} {p : List α} {x : α} (hp : p ∈ chunks m n l) (hx : x ∈ p) : x ∈ l := by
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

private lemma cell_chunk2_length {cs p : List Cell}
    (hp : p ∈ chunks 2 (cs.length / 2) cs) (heven : cs.length % 2 = 0) : p.length = 2 := by
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hj : j < cs.length / 2 := List.mem_range.mp hj
  have hbound : j * 2 + 2 ≤ cs.length := by omega
  change ((cs.drop (j * 2)).take 2).length = 2
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

private lemma merged_gate_depth_zero (cs : List Cell)
    (hgl : ∀ c ∈ cs, c.gl = []) :
    (cs.map Cell.gl).foldr (fun l n => max l.length n) 0 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc : c.gl = [] := hgl c (by simp)
      have htail : ∀ c ∈ cs, c.gl = [] := by
        intro d hd
        exact hgl d (by simp [hd])
      simpa [hc] using ih htail

private lemma level_cells_level0_depth (r W : ℕ) (leaves : List Cell)
    (hgl : ∀ c ∈ leaves, c.gl = []) :
    ∀ c ∈ level0 r W leaves, c.gl.length = 0 := by
  intro c hc
  unfold level0 at hc
  rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hgl' : ∀ c ∈ (leaves.drop (j * r)).take r, c.gl = [] := by
    intro d hd
    exact hgl d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  have hfold := merged_gate_depth_zero ((leaves.drop (j * r)).take r) hgl'
  change (mergeGL (((leaves.drop (j * r)).take r).map Cell.gl)).length = 0
  rw [mergeGL, hfold]
  simp

private lemma level_cells_level_up_depth (cs : List Cell) (n : ℕ)
    (hdiv : 4 ∣ cs.length) (hdepth : ∀ c ∈ cs, c.gl.length = n) :
    ∀ c ∈ levelUp cs, c.gl.length = n + 1 := by
  have hrecLen : (recLevel cs).length = cs.length / 2 := by simp [recLevel, chunks]
  obtain ⟨q, hq⟩ := hdiv
  have hcsEven : cs.length % 2 = 0 := by omega
  have hrecEven : (recLevel cs).length % 2 = 0 := by rw [hrecLen, hq]; omega
  have hrecDepth : ∀ a ∈ recLevel cs, a.gl.length = n + 1 := by
    intro a ha
    unfold recLevel at ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    have hpLen := cell_chunk2_length hp hcsEven
    have h0idx : 0 < p.length := by rw [hpLen]; omega
    have h1idx : 1 < p.length := by rw [hpLen]; omega
    have h0 : p.getD 0 default ∈ cs := by
      apply cell_chunk_mem hp
      rw [List.getD_eq_getElem _ _ h0idx]
      exact List.getElem_mem _
    have h1 : p.getD 1 default ∈ cs := by
      apply cell_chunk_mem hp
      rw [List.getD_eq_getElem _ _ h1idx]
      exact List.getElem_mem _
    have hg0 := hdepth (p.getD 0 default) h0
    have hg1 := hdepth (p.getD 1 default) h1
    have hmerge :
        (mergeGL [(p.getD 0 default).gl, (p.getD 1 default).gl]).length = n := by
      apply length_mergeGL_of_forall_length_eq
      · simp
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hg0
        · exact hg1
    simp only [recNode, List.length_append, List.length_singleton]
    rw [hmerge]
  intro c hc
  unfold levelUp at hc
  change c ∈ (chunks 2 ((recLevel cs).length / 2) (recLevel cs)).map xorNode at hc
  rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
  have hpLen := cell_chunk2_length hp hrecEven
  have hnonempty : p.map Cell.gl ≠ [] := by
    intro hnil
    have hmaplen : (p.map Cell.gl).length = p.length := by simp
    rw [hnil] at hmaplen
    simp only [List.length_nil] at hmaplen
    rw [hpLen] at hmaplen
    omega
  have hdepth' : ∀ l ∈ p.map Cell.gl, l.length = n + 1 := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨a, ha, rfl⟩
    exact hrecDepth a (cell_chunk_mem hp ha)
  exact length_mergeGL_of_forall_length_eq (p.map Cell.gl) (n + 1) hnonempty hdepth'

/-- After `t` levels, every gate list has depth `t`. -/
private theorem level_cells_depth (r s K : ℕ) (leaves : List Cell)
    (_hlen : leaves.length = K * 4 ^ s * r) (hgl : ∀ c ∈ leaves, c.gl = []) (t : ℕ)
    (ht : t ≤ s) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    ∀ c ∈ cs t, c.gl.length = t := by
  dsimp only
  induction t with
  | zero =>
      exact level_cells_level0_depth r (K * 4 ^ s) leaves hgl
  | succ t ih =>
      have ht' : t ≤ s := Nat.le_trans (Nat.le_succ t) ht
      have hlen' := level_cells_count r s K leaves t ht'
      have hexp : s - t = (s - (t + 1)) + 1 := by omega
      have hdiv : 4 ∣ (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).length := by
        rw [hlen', hexp, pow_succ]
        refine ⟨K * 4 ^ (s - (t + 1)), ?_⟩
        ring
      have hdepth : ∀ c ∈ levelUp^[t] (level0 r (K * 4 ^ s) leaves), c.gl.length = t :=
        fun c hc => ih ht' c hc
      rw [Function.iterate_succ_apply']
      exact level_cells_level_up_depth _ t hdiv hdepth

/-- Each level has the expected number of cells and the expected gate-list depth. -/
private theorem level_cells_shape (r s K : ℕ) (leaves : List Cell)
    (hlen : leaves.length = K * 4 ^ s * r) (hgl : ∀ c ∈ leaves, c.gl = []) (t : ℕ)
    (ht : t ≤ s) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    (cs t).length = K * 4 ^ (s - t) ∧ ∀ c ∈ cs t, c.gl.length = t := by
  exact ⟨level_cells_count r s K leaves t ht,
    level_cells_depth r s K leaves hlen hgl t ht⟩

private lemma chunks_pair_eq (cs : List Cell) (i : ℕ)
    (hi : i < cs.length / 2) :
    (chunks 2 (cs.length / 2) cs)[i]'(by
      simpa only [chunks, List.length_map, List.length_range] using hi) =
      [cs[2 * i], cs[2 * i + 1]] := by
  have hfull : 2 * i + 1 < cs.length := by omega
  simp only [chunks, List.getElem_map, List.getElem_range]
  apply List.ext_getElem
  · simp
    omega
  · intro j hj₁ hj₂
    have hj : j = 0 ∨ j = 1 := by simp at hj₂; omega
    rcases hj with rfl | rfl <;> simp [List.getElem_drop, Nat.mul_comm]

private lemma map_get_d_eq (cs : List Cell) (f : Cell → Bool)
    (hf : f (default : Cell) = false) (i : ℕ) (hi : i < cs.length) :
    (cs.map f).getD i false = f cs[i] := by
  rw [← hf]
  rw [List.getD_map, List.getD_eq_getElem (l := cs) (d := default) hi]

private lemma rec_level_values (cs : List Cell) :
    (recLevel cs).map Cell.x =
        (List.range (cs.length / 2)).map fun i =>
          (accList (cs.map Cell.x) (cs.map Cell.y)).getD i false &&
            (cs.map Cell.x).getD (2 * i) false ∧
      (recLevel cs).map Cell.y =
        (List.range (cs.length / 2)).map fun i =>
          (accList (cs.map Cell.x) (cs.map Cell.y)).getD i false &&
            (cs.map Cell.y).getD (2 * i) false := by
  constructor <;> apply List.ext_getElem
  · simp [recLevel, chunks]
  · intro i hi₁ hi₂
    have hi : i < cs.length / 2 := by simpa [recLevel, chunks] using hi₁
    have hfull : 2 * i + 1 < cs.length := by omega
    have hx0 : (cs.map Cell.x).getD (2 * i) false = cs[2 * i].x :=
      map_get_d_eq cs Cell.x rfl _ (by omega)
    have hx1 : (cs.map Cell.x).getD (2 * i + 1) false = cs[2 * i + 1].x :=
      map_get_d_eq cs Cell.x rfl _ (by omega)
    have hy0 : (cs.map Cell.y).getD (2 * i) false = cs[2 * i].y :=
      map_get_d_eq cs Cell.y rfl _ (by omega)
    have hy1 : (cs.map Cell.y).getD (2 * i + 1) false = cs[2 * i + 1].y :=
      map_get_d_eq cs Cell.y rfl _ (by omega)
    have hacc :
        (accList (cs.map Cell.x) (cs.map Cell.y)).getD i false =
          (Bool.xor (cs[2 * i].x) (cs[2 * i + 1].x) ==
            Bool.xor (cs[2 * i].y) (cs[2 * i + 1].y)) := by
      have hidx : i < (accList (cs.map Cell.x) (cs.map Cell.y)).length := by
        simpa [accList] using hi
      rw [List.getD_eq_getElem (l := accList (cs.map Cell.x) (cs.map Cell.y))
        (d := false) hidx]
      simp only [accList, List.getElem_map, List.getElem_range]
      rw [hx0, hx1, hy0, hy1]
    simp only [List.getElem_map, List.getElem_range]
    unfold recLevel
    simp only [List.getElem_map]
    rw [chunks_pair_eq cs i hi]
    rw [show ([cs[2 * i], cs[2 * i + 1]] : List Cell).getD 0 default = cs[2 * i] by rfl]
    rw [show ([cs[2 * i], cs[2 * i + 1]] : List Cell).getD 1 default = cs[2 * i + 1] by rfl]
    simp only [recNode]
    rw [hacc, hx0]
  · simp [recLevel, chunks]
  · intro i hi₁ hi₂
    have hi : i < cs.length / 2 := by simpa [recLevel, chunks] using hi₁
    have hfull : 2 * i + 1 < cs.length := by omega
    have hx0 : (cs.map Cell.x).getD (2 * i) false = cs[2 * i].x :=
      map_get_d_eq cs Cell.x rfl _ (by omega)
    have hx1 : (cs.map Cell.x).getD (2 * i + 1) false = cs[2 * i + 1].x :=
      map_get_d_eq cs Cell.x rfl _ (by omega)
    have hy0 : (cs.map Cell.y).getD (2 * i) false = cs[2 * i].y :=
      map_get_d_eq cs Cell.y rfl _ (by omega)
    have hy1 : (cs.map Cell.y).getD (2 * i + 1) false = cs[2 * i + 1].y :=
      map_get_d_eq cs Cell.y rfl _ (by omega)
    have hacc :
        (accList (cs.map Cell.x) (cs.map Cell.y)).getD i false =
          (Bool.xor (cs[2 * i].x) (cs[2 * i + 1].x) ==
            Bool.xor (cs[2 * i].y) (cs[2 * i + 1].y)) := by
      have hidx : i < (accList (cs.map Cell.x) (cs.map Cell.y)).length := by
        simpa [accList] using hi
      rw [List.getD_eq_getElem (l := accList (cs.map Cell.x) (cs.map Cell.y))
        (d := false) hidx]
      simp only [accList, List.getElem_map, List.getElem_range]
      rw [hx0, hx1, hy0, hy1]
    simp only [List.getElem_map, List.getElem_range]
    unfold recLevel
    simp only [List.getElem_map]
    rw [chunks_pair_eq cs i hi]
    rw [show ([cs[2 * i], cs[2 * i + 1]] : List Cell).getD 0 default = cs[2 * i] by rfl]
    rw [show ([cs[2 * i], cs[2 * i + 1]] : List Cell).getD 1 default = cs[2 * i + 1] by rfl]
    simp only [recNode]
    rw [hacc, hy0]

private lemma xor_level_values (cs : List Cell) :
    (xorLevel cs).map Cell.x =
      (chunks 2 (cs.length / 2) (cs.map Cell.x)).map xorBits ∧
    (xorLevel cs).map Cell.y =
      (chunks 2 (cs.length / 2) (cs.map Cell.y)).map xorBits := by
  constructor
  · calc
      (xorLevel cs).map Cell.x =
          (chunks 2 (cs.length / 2) cs).map (fun p => xorBits (p.map Cell.x)) := by
        unfold xorLevel
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        simp [xorNode, xorBits, List.foldr_map]
      _ = (chunks 2 (cs.length / 2) (cs.map Cell.x)).map xorBits := by
        change (chunks 2 (cs.length / 2) cs).map
            (xorBits ∘ List.map Cell.x) = _
        rw [← List.map_map, ← level_cells_spec_chunks_map 2 (cs.length / 2) cs Cell.x]
  · calc
      (xorLevel cs).map Cell.y =
          (chunks 2 (cs.length / 2) cs).map (fun p => xorBits (p.map Cell.y)) := by
        unfold xorLevel
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        simp [xorNode, xorBits, List.foldr_map]
      _ = (chunks 2 (cs.length / 2) (cs.map Cell.y)).map xorBits := by
        change (chunks 2 (cs.length / 2) cs).map
            (xorBits ∘ List.map Cell.y) = _
        rw [← List.map_map, ← level_cells_spec_chunks_map 2 (cs.length / 2) cs Cell.y]

/-- One level updates each party's values by reconciliation followed by pairwise XOR. -/
private theorem level_cells_one_step_values (cs : List Cell) :
    (levelUp cs).map Cell.x =
        nextVals (cs.map Cell.x) (accList (cs.map Cell.x) (cs.map Cell.y)) ∧
      (levelUp cs).map Cell.y =
        nextVals (cs.map Cell.y) (accList (cs.map Cell.x) (cs.map Cell.y)) := by
  rcases rec_level_values cs with ⟨hx, hy⟩
  rcases xor_level_values (recLevel cs) with ⟨hx', hy'⟩
  have hrecLen : (recLevel cs).length = cs.length / 2 := by simp [recLevel, chunks]
  constructor
  · rw [levelUp, hx', hx]
    rw [hrecLen, Nat.div_div_eq_div_mul]
    simp [nextVals, List.length_map]
  · rw [levelUp, hy', hy]
    rw [hrecLen, Nat.div_div_eq_div_mul]
    simp [nextVals, List.length_map]

/-- Applying the one-level value calculation gives the update between each adjacent pair of
levels. -/
private theorem level_cells_value_update (r s K : ℕ) (leaves : List Cell)
    (t : ℕ) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    ∀ u < t,
      ((cs (u + 1)).map Cell.x =
          nextVals ((cs u).map Cell.x) (accList ((cs u).map Cell.x) ((cs u).map Cell.y))) ∧
        (cs (u + 1)).map Cell.y =
          nextVals ((cs u).map Cell.y) (accList ((cs u).map Cell.x) ((cs u).map Cell.y)) := by
  dsimp only
  intro u hu
  rw [Function.iterate_succ_apply']
  exact level_cells_one_step_values _

private theorem chunks_flatten_of_length {α : Type*} (m n : ℕ) (l : List α)
    (hlen : l.length = n * m) : (chunks m n l).flatten = l := by
  induction n generalizing l with
  | zero =>
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      simp [chunks, hl]
  | succ n ih =>
      have hmul : (n + 1) * m = n * m + m := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul] at hlen
      have hN : n * m ≤ l.length := by rw [hlen]; exact Nat.le_add_right _ _
      have hchunks : chunks m (n + 1) l =
          chunks m n l ++ [l.drop (n * m) |>.take m] := by
        simp [chunks, List.range_succ, List.map_append]
      rw [hchunks, List.flatten_append, List.flatten_singleton]
      have hprefixLen : (l.take (n * m)).length = n * m := by simp [Nat.min_eq_left hN]
      have hprefix : chunks m n l = chunks m n (l.take (n * m)) := by
        unfold chunks
        apply List.map_congr_left
        intro j hj
        have hj' : j < n := List.mem_range.mp hj
        have hbound : j * m + m ≤ n * m := by
          calc
            j * m + m = (j + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj')
        rw [List.drop_take]
        simp only [List.take_take]
        rw [Nat.min_eq_left (Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hbound))]
      rw [hprefix, ih (l.take (n * m)) hprefixLen]
      have htailLen : (l.drop (n * m)).length = m := by
        simp only [List.length_drop]
        omega
      have htailTake : (l.drop (n * m)).take m = l.drop (n * m) :=
        List.take_of_length_le (by rw [htailLen])
      rw [htailTake]
      exact List.take_append_drop (n * m) l

private theorem flat_map_chunks_flatten {α β : Type*}
    (xs : List (List α)) (f : α → List β) :
    xs.flatMap (fun q => q.flatMap f) = xs.flatten.flatMap f := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.flatMap_cons, List.flatten_cons, ih, List.flatMap_append]

private theorem flat_map_chunks {α β : Type*} (m n : ℕ)
    (l : List α)
    (hlen : l.length = n * m) (f : α → List β) :
    (chunks m n l).flatMap (fun q => q.flatMap f) = l.flatMap f := by
  rw [flat_map_chunks_flatten, chunks_flatten_of_length m n l hlen]

private theorem rec_node_gate_depth (a b : Cell) (d : ℕ)
    (ha : a.gl.length = d) (hb : b.gl.length = d) : (recNode a b).gl.length = d + 1 := by
  have hmerge : (mergeGL [a.gl, b.gl]).length = d := by
    apply length_mergeGL_of_forall_length_eq
    · simp
    · intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | rfl | hnil
      · exact ha
      · exact hb
      · simp at hnil
  simp [recNode, hmerge]

private theorem rec_node_old_gate_bits (a b : Cell) (d u : ℕ)
    (ha : a.gl.length = d) (hb : b.gl.length = d) (hu : u < d) :
    (recNode a b).gl.getD u [] = a.gl.getD u [] ++ b.gl.getD u [] := by
  have hmerge : (mergeGL [a.gl, b.gl]).length = d := by
    apply length_mergeGL_of_forall_length_eq
    · simp
    · intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | rfl | hnil
      · exact ha
      · exact hb
      · simp at hnil
  have hget : (mergeGL [a.gl, b.gl]).getD u [] = a.gl.getD u [] ++ b.gl.getD u [] := by
    rw [getD_mergeGL]
    · simp
    · intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | rfl | hnil
      · simpa [ha] using hu
      · simpa [hb] using hu
      · simp at hnil
  change (mergeGL [a.gl, b.gl] ++ [[Bool.xor a.x b.x,
      Bool.xor a.x b.x == Bool.xor a.y b.y]]).getD u [] = _
  rw [List.getD_append _ _ _ _ (by simpa [hmerge] using hu), hget]

private theorem rec_node_current_gate_bits (a b : Cell) (d : ℕ)
    (ha : a.gl.length = d) (hb : b.gl.length = d) :
    (recNode a b).gl.getD d [] =
      [Bool.xor a.x b.x, Bool.xor a.x b.x == Bool.xor a.y b.y] := by
  have hmerge : (mergeGL [a.gl, b.gl]).length = d := by
    apply length_mergeGL_of_forall_length_eq
    · simp
    · intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | rfl | hnil
      · exact ha
      · exact hb
      · simp at hnil
  change (mergeGL [a.gl, b.gl] ++ [[Bool.xor a.x b.x,
      Bool.xor a.x b.x == Bool.xor a.y b.y]]).getD d [] = _
  rw [List.getD_append_right _ _ _ _ (by rw [hmerge])]
  simp [hmerge]

private theorem xor_node_gate_bits (cs : List Cell) (d u : ℕ)
    (hdepth : ∀ c ∈ cs, c.gl.length = d) (hu : u < d) :
    (xorNode cs).gl.getD u [] = cs.flatMap (fun c => c.gl.getD u []) := by
  change (mergeGL (cs.map Cell.gl)).getD u [] = _
  rw [getD_mergeGL]
  · simp only [List.flatMap_map]
  · intro l hl
    rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
    rw [hdepth c hc]
    exact hu

private theorem chunks_pair_values (l : List Cell) (i : ℕ)
    (hi : i < l.length / 2) :
    let p := (chunks 2 (l.length / 2) l).getD i []
    p.getD 0 default = l.getD (2 * i) default ∧
      p.getD 1 default = l.getD (2 * i + 1) default := by
  dsimp only
  unfold chunks
  rw [List.getD_map_range _ _ hi]
  constructor
  · simp [Nat.mul_comm]
  · simp [Nat.mul_comm]

private theorem chunks_pair_source_get_d {α : Type*} [Inhabited α]
    (l : List α) (i : ℕ) :
    let p := (l.drop (2 * i)).take 2
    p.getD 0 default = l.getD (2 * i) default ∧
      p.getD 1 default = l.getD (2 * i + 1) default := by
  dsimp only
  constructor
  · simp [Nat.mul_comm]
  · simp [Nat.mul_comm]

private theorem chunks_pair_flat_map {α β : Type*} [Inhabited α]
    (l : List α) (i : ℕ)
    (hi : i < l.length / 2) (f : α → List β) :
    ((l.drop (2 * i)).take 2).flatMap f =
      f (l.getD (2 * i) default) ++ f (l.getD (2 * i + 1) default) := by
  let p := (l.drop (2 * i)).take 2
  have hi' : i + 1 ≤ l.length / 2 := Nat.succ_le_of_lt hi
  have hdivle : (l.length / 2) * 2 ≤ l.length := Nat.div_mul_le_self _ _
  have hspan : 2 * i + 2 ≤ l.length := by
    calc
      2 * i + 2 = (i + 1) * 2 := by omega
      _ ≤ (l.length / 2) * 2 := Nat.mul_le_mul_right 2 hi'
      _ ≤ l.length := hdivle
  have hlen : p.length = 2 := by
    simp only [p, List.length_take, List.length_drop]
    omega
  have h0 : p[0] = l.getD (2 * i) default := by
    have h := List.getD_take_drop l (i * 2) (w := 2) (i := 0) (by decide) default
    have hpos : 0 < p.length := by omega
    calc
      p[0] = p.getD 0 default := (List.getD_eq_getElem _ _ hpos).symm
      _ = l.getD (2 * i) default := by simp [p, Nat.mul_comm]
  have h1 : p[1] = l.getD (2 * i + 1) default := by
    have h := List.getD_take_drop l (i * 2) (w := 2) (i := 1) (by decide) default
    have hpos : 1 < p.length := by omega
    calc
      p[1] = p.getD 1 default := (List.getD_eq_getElem _ _ hpos).symm
      _ = l.getD (2 * i + 1) default := by simp [p, Nat.mul_comm]
  have hpair : p = [l.getD (2 * i) default, l.getD (2 * i + 1) default] := by
    apply List.ext_getElem (by simpa [List.length_singleton] using hlen)
    intro j hj₁ hj₂
    cases j with
    | zero => simpa using h0
    | succ j =>
        cases j with
        | zero => simpa using h1
        | succ j => omega
  rw [show (l.drop (2 * i)).take 2 = p from rfl, hpair]
  simp

private theorem rec_level_gate_depth (cs : List Cell) (d : ℕ)
    (hdepth : ∀ c ∈ cs, c.gl.length = d) :
    ∀ c ∈ recLevel cs, c.gl.length = d + 1 := by
  intro c hc
  unfold recLevel at hc
  simp only [List.mem_map] at hc
  rcases hc with ⟨p, hp, rfl⟩
  simp only [chunks, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, hpi⟩
  rw [← hpi]
  have hpair := chunks_pair_source_get_d cs i
  have hdivle : (cs.length / 2) * 2 ≤ cs.length := Nat.div_mul_le_self _ _
  have hi' : i + 1 ≤ cs.length / 2 := Nat.succ_le_of_lt hi
  have hidx0 : 2 * i < cs.length := by omega
  have hidx1 : 2 * i + 1 < cs.length := by omega
  have hmem0 : cs.getD (2 * i) default ∈ cs := by
    rw [List.getD_eq_getElem _ _ hidx0]
    exact List.getElem_mem hidx0
  have hmem1 : cs.getD (2 * i + 1) default ∈ cs := by
    rw [List.getD_eq_getElem _ _ hidx1]
    exact List.getElem_mem hidx1
  have hpair0 : ((cs.drop (i * 2)).take 2).getD 0 default =
      cs.getD (2 * i) default := by simp [Nat.mul_comm]
  have hpair1 : ((cs.drop (i * 2)).take 2).getD 1 default =
      cs.getD (2 * i + 1) default := by simp [Nat.mul_comm]
  rw [hpair0, hpair1]
  exact rec_node_gate_depth _ _ _ (hdepth _ hmem0) (hdepth _ hmem1)

private theorem rec_level_preserves_old_gate_bits (cs : List Cell) (d u : ℕ)
    (hdiv : 2 ∣ cs.length) (hdepth : ∀ c ∈ cs, c.gl.length = d) (hu : u < d) :
    (recLevel cs).flatMap (fun c => c.gl.getD u []) =
      cs.flatMap (fun c => c.gl.getD u []) := by
  have hlen : cs.length = (cs.length / 2) * 2 := by
    rcases hdiv with ⟨k, hk⟩
    omega
  have hpoint : ∀ p ∈ chunks 2 (cs.length / 2) cs,
      (recNode (p.getD 0 default) (p.getD 1 default)).gl.getD u [] =
        p.flatMap (fun c => c.gl.getD u []) := by
    intro p hp
    simp only [chunks, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, hpi⟩
    rw [← hpi]
    have hpair := chunks_pair_source_get_d cs i
    have hdivle : (cs.length / 2) * 2 ≤ cs.length := Nat.div_mul_le_self _ _
    have hi' : i + 1 ≤ cs.length / 2 := Nat.succ_le_of_lt hi
    have hidx0 : 2 * i < cs.length := by omega
    have hidx1 : 2 * i + 1 < cs.length := by omega
    have hmem0 : cs.getD (2 * i) default ∈ cs := by
      rw [List.getD_eq_getElem _ _ hidx0]
      exact List.getElem_mem hidx0
    have hmem1 : cs.getD (2 * i + 1) default ∈ cs := by
      rw [List.getD_eq_getElem _ _ hidx1]
      exact List.getElem_mem hidx1
    have hpair0 : ((cs.drop (i * 2)).take 2).getD 0 default =
        cs.getD (2 * i) default := by simp [Nat.mul_comm]
    have hpair1 : ((cs.drop (i * 2)).take 2).getD 1 default =
        cs.getD (2 * i + 1) default := by simp [Nat.mul_comm]
    have hflat := chunks_pair_flat_map cs i hi
      (fun c => c.gl.getD u [])
    rw [hpair0, hpair1]
    rw [rec_node_old_gate_bits _ _ d u
      (hdepth _ hmem0) (hdepth _ hmem1) hu]
    simpa [Nat.mul_comm] using hflat.symm
  unfold recLevel
  rw [List.flatMap_map]
  calc
    (chunks 2 (cs.length / 2) cs).flatMap
        (fun p => (recNode (p.getD 0 default) (p.getD 1 default)).gl.getD u []) =
      (chunks 2 (cs.length / 2) cs).flatMap
        (fun p => p.flatMap (fun c => c.gl.getD u [])) :=
      List.flatMap_congr hpoint
    _ = cs.flatMap (fun c => c.gl.getD u []) :=
      flat_map_chunks 2 (cs.length / 2) cs hlen _

private theorem rec_level_emits_gate_bits (cs : List Cell) (d : ℕ)
    (hdepth : ∀ c ∈ cs, c.gl.length = d) :
    (recLevel cs).flatMap (fun c => c.gl.getD d []) =
      gateSeg (cs.map Cell.x) (cs.map Cell.y) := by
  unfold recLevel
  rw [List.flatMap_map]
  unfold chunks
  rw [List.flatMap_map]
  change (List.range (cs.length / 2)).flatMap
      (fun i => (recNode (((cs.drop (i * 2)).take 2).getD 0 default)
        (((cs.drop (i * 2)).take 2).getD 1 default)).gl.getD d []) = _
  unfold gateSeg
  simp only [List.length_map]
  apply List.flatMap_congr
  intro i hi
  have hi : i < cs.length / 2 := List.mem_range.mp hi
  have hpair := chunks_pair_source_get_d cs i
  have hdivle : (cs.length / 2) * 2 ≤ cs.length := Nat.div_mul_le_self _ _
  have hi' : i + 1 ≤ cs.length / 2 := Nat.succ_le_of_lt hi
  have hidx0 : 2 * i < cs.length := by omega
  have hidx1 : 2 * i + 1 < cs.length := by omega
  have hmem0 : cs.getD (2 * i) default ∈ cs := by
    rw [List.getD_eq_getElem _ _ hidx0]
    exact List.getElem_mem hidx0
  have hmem1 : cs.getD (2 * i + 1) default ∈ cs := by
    rw [List.getD_eq_getElem _ _ hidx1]
    exact List.getElem_mem hidx1
  have hpair0 : ((cs.drop (i * 2)).take 2).getD 0 default =
      cs.getD (2 * i) default := by simp [Nat.mul_comm]
  have hpair1 : ((cs.drop (i * 2)).take 2).getD 1 default =
      cs.getD (2 * i + 1) default := by simp [Nat.mul_comm]
  rw [hpair0, hpair1]
  rw [rec_node_current_gate_bits _ _ d
    (hdepth _ hmem0) (hdepth _ hmem1)]
  have hacc :
      (accList (cs.map Cell.x) (cs.map Cell.y)).getD i false =
        (Bool.xor ((cs.map Cell.x).getD (2 * i) false)
          ((cs.map Cell.x).getD (2 * i + 1) false) ==
        Bool.xor ((cs.map Cell.y).getD (2 * i) false)
          ((cs.map Cell.y).getD (2 * i + 1) false)) := by
    simp only [accList, List.length_map]
    exact List.getD_map_range _ _ hi
  have hx0 : (cs.map Cell.x).getD (2 * i) false = (cs.getD (2 * i) default).x := by
    rw [← show Cell.x (default : Cell) = false from rfl]
    exact List.getD_map cs default Cell.x
  have hx1 : (cs.map Cell.x).getD (2 * i + 1) false =
      (cs.getD (2 * i + 1) default).x := by
    rw [← show Cell.x (default : Cell) = false from rfl]
    exact List.getD_map cs default Cell.x
  have hy0 : (cs.map Cell.y).getD (2 * i) false = (cs.getD (2 * i) default).y := by
    rw [← show Cell.y (default : Cell) = false from rfl]
    exact List.getD_map cs default Cell.y
  have hy1 : (cs.map Cell.y).getD (2 * i + 1) false =
      (cs.getD (2 * i + 1) default).y := by
    rw [← show Cell.y (default : Cell) = false from rfl]
    exact List.getD_map cs default Cell.y
  rw [hacc, hx0, hx1, hy0, hy1]

private theorem xor_level_preserves_old_gate_bits (cs : List Cell) (d u : ℕ)
    (hdiv : 2 ∣ cs.length) (hdepth : ∀ c ∈ cs, c.gl.length = d) (hu : u < d) :
    (xorLevel cs).flatMap (fun c => c.gl.getD u []) =
      cs.flatMap (fun c => c.gl.getD u []) := by
  have hlen : cs.length = (cs.length / 2) * 2 := by
    rcases hdiv with ⟨k, hk⟩
    omega
  have hpoint : ∀ p ∈ chunks 2 (cs.length / 2) cs,
      (xorNode p).gl.getD u [] = p.flatMap (fun c => c.gl.getD u []) := by
    intro p hp
    simp only [chunks, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, hi, hpi⟩
    have hdepthP : ∀ c ∈ p, c.gl.length = d := by
      intro c hc
      apply hdepth c
      rw [← hpi] at hc
      exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
    exact xor_node_gate_bits p d u hdepthP hu
  unfold xorLevel
  rw [List.flatMap_map]
  calc
    (chunks 2 (cs.length / 2) cs).flatMap
        (fun p => (xorNode p).gl.getD u []) =
      (chunks 2 (cs.length / 2) cs).flatMap
        (fun p => p.flatMap (fun c => c.gl.getD u [])) :=
      List.flatMap_congr hpoint
    _ = cs.flatMap (fun c => c.gl.getD u []) :=
      flat_map_chunks 2 (cs.length / 2) cs hlen _

/-- A complete level preserves the concatenation of every older gate entry. -/
private theorem level_up_preserves_old_gate_bits (cs : List Cell) (d : ℕ)
    (hdiv : 4 ∣ cs.length) (hdepth : ∀ c ∈ cs, c.gl.length = d) (u : ℕ) (hu : u < d) :
    (levelUp cs).flatMap (fun c => c.gl.getD u []) = cs.flatMap (fun c => c.gl.getD u []) := by
  have hdiv2 : 2 ∣ cs.length := dvd_trans (by decide : 2 ∣ 4) hdiv
  have hlenRec : (recLevel cs).length = cs.length / 2 := by simp [recLevel, chunks]
  have hdivRec : 2 ∣ (recLevel cs).length := by
    rw [hlenRec]
    rcases hdiv with ⟨k, hk⟩
    have hquot : cs.length / 2 = 2 * k := by omega
    rw [hquot]
    exact ⟨k, rfl⟩
  have hdepthRec := rec_level_gate_depth cs d hdepth
  change (xorLevel (recLevel cs)).flatMap (fun c => c.gl.getD u []) = _
  calc
    (xorLevel (recLevel cs)).flatMap (fun c => c.gl.getD u []) =
        (recLevel cs).flatMap (fun c => c.gl.getD u []) :=
      xor_level_preserves_old_gate_bits (recLevel cs) (d + 1) u
        hdivRec hdepthRec (by omega)
    _ = cs.flatMap (fun c => c.gl.getD u []) :=
      rec_level_preserves_old_gate_bits cs d u hdiv2 hdepth hu

/-- The new gate entries of a complete level are its parity and acceptance transcript. -/
private theorem level_up_emits_gate_bits (cs : List Cell) (d : ℕ)
    (hdiv : 4 ∣ cs.length) (hdepth : ∀ c ∈ cs, c.gl.length = d) :
    (levelUp cs).flatMap (fun c => c.gl.getD d []) =
      gateSeg (cs.map Cell.x) (cs.map Cell.y) := by
  have hdiv2 : 2 ∣ cs.length := dvd_trans (by decide : 2 ∣ 4) hdiv
  have hlenRec : (recLevel cs).length = cs.length / 2 := by simp [recLevel, chunks]
  have hdivRec : 2 ∣ (recLevel cs).length := by
    rw [hlenRec]
    rcases hdiv with ⟨k, hk⟩
    have hquot : cs.length / 2 = 2 * k := by omega
    rw [hquot]
    exact ⟨k, rfl⟩
  have hdepthRec := rec_level_gate_depth cs d hdepth
  change (xorLevel (recLevel cs)).flatMap (fun c => c.gl.getD d []) = _
  calc
    (xorLevel (recLevel cs)).flatMap (fun c => c.gl.getD d []) =
        (recLevel cs).flatMap (fun c => c.gl.getD d []) :=
      xor_level_preserves_old_gate_bits (recLevel cs) (d + 1) d
        hdivRec hdepthRec (by omega)
    _ = gateSeg (cs.map Cell.x) (cs.map Cell.y) :=
      rec_level_emits_gate_bits cs d hdepth

/-- The gate entries at each level form its parity and acceptance transcript. -/
private theorem level_cells_gate_segments (r s K : ℕ) (leaves : List Cell)
    (hlen : leaves.length = K * 4 ^ s * r) (hgl : ∀ c ∈ leaves, c.gl = []) (t : ℕ)
    (ht : t ≤ s) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    ∀ u < t, (cs t).flatMap (fun c => c.gl.getD u []) =
      gateSeg ((cs u).map Cell.x) ((cs u).map Cell.y) := by
  dsimp only
  induction t with
  | zero =>
      intro u hu
      omega
  | succ t ih =>
      intro u hu
      have ht' : t ≤ s := by omega
      have hcount : (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).length =
          K * 4 ^ (s - t) := by
        simpa only using level_cells_count r s K leaves t ht'
      have hdepth : ∀ c ∈ levelUp^[t] (level0 r (K * 4 ^ s) leaves), c.gl.length = t := by
        simpa only using level_cells_depth r s K leaves hlen hgl t ht'
      have hexp : s - t = (s - (t + 1)) + 1 := by omega
      have hlen4 : (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).length =
          (K * 4 ^ (s - (t + 1))) * 4 := by
        rw [hcount, hexp, pow_succ, Nat.mul_assoc]
      have hdiv : 4 ∣ (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).length := by
        rw [hlen4]
        exact ⟨K * 4 ^ (s - (t + 1)), by simp [Nat.mul_comm]⟩
      rw [Function.iterate_succ_apply']
      by_cases hlt : u < t
      · rw [level_up_preserves_old_gate_bits
          _ t hdiv hdepth u hlt]
        exact ih ht' u hlt
      · have heq : u = t := by omega
        subst u
        exact level_up_emits_gate_bits
          _ t hdiv hdepth


private lemma chunks_succ {α : Type*} (m n : ℕ) (l : List α) :
    chunks m (n + 1) l = l.take m :: chunks m n (l.drop m) := by
  apply List.ext_getElem
  · simp [chunks]
  · intro j hj₁ hj₂
    cases j with
    | zero => simp [chunks]
    | succ j =>
      have hj : j < n := by
        simp only [chunks, List.length_map, List.length_range, List.length_cons] at hj₂
        omega
      simp only [chunks, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
      simp only [List.drop_drop, Nat.succ_mul, Nat.add_comm]

private lemma chunks_flatten {α : Type*} (m n : ℕ)
    (l : List α) (hlen : l.length = n * m) : (chunks m n l).flatten = l := by
  induction n generalizing l with
  | zero =>
      have hl : l.length = 0 := by simpa using hlen
      cases l with
      | nil => simp [chunks]
      | cons a l => simp at hl
  | succ n ih =>
      rw [chunks_succ]
      have hdrop : (l.drop m).length = n * m := by
        simp only [List.length_drop]
        rw [hlen, Nat.succ_mul]
        omega
      rw [List.flatten_cons, ih _ hdrop, List.take_append_drop]

private lemma chunks_member_length {α : Type*} (m n : ℕ)
    (l : List α) (hlen : l.length = n * m) {p : List α} (hp : p ∈ chunks m n l) :
    p.length = m := by
  rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
  have hi : i < n := List.mem_range.mp hi
  have hbound : i * m + m ≤ l.length := by
    rw [hlen]
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
    simpa [Nat.succ_mul, Nat.add_comm] using h
  simp only [List.length_take, List.length_drop]
  omega

private lemma chunks_flat_map {α β : Type*} (m n : ℕ)
    (l : List α) (hlen : l.length = n * m) (f : α → List β) :
    (chunks m n l).flatMap (fun p => p.flatMap f) = l.flatMap f := by
  calc
    (chunks m n l).flatMap (fun p => p.flatMap f) =
        (chunks m n l).flatten.flatMap f := by
      simp only [List.flatten_eq_flatMap]
      exact (List.flatMap_assoc (l := chunks m n l) (f := id) (g := f)).symm
    _ = l.flatMap f := by rw [chunks_flatten m n l hlen]

private lemma xor_chunks_leaf_parts (m n : ℕ) (cs : List Cell)
    (hlen : cs.length = n * m) :
    ((chunks m n cs).map xorNode).flatMap Cell.lp = cs.flatMap Cell.lp := by
  rw [List.flatMap_map]
  change (chunks m n cs).flatMap (fun p => p.flatMap Cell.lp) = _
  exact chunks_flat_map m n cs hlen Cell.lp

private lemma level_cells_level0_leaf_parts (r W : ℕ) (leaves : List Cell)
    (hlen : leaves.length = W * r) :
    (level0 r W leaves).flatMap Cell.lp = leaves.flatMap Cell.lp := by
  exact xor_chunks_leaf_parts r W leaves hlen

private lemma rec_node_leaf_parts (n : ℕ) (cs p : List Cell)
    (hlen : cs.length = n * 2) (hp : p ∈ chunks 2 n cs) :
    (recNode (p.getD 0 default) (p.getD 1 default)).lp = p.flatMap Cell.lp := by
  have hpLength := chunks_member_length 2 n cs hlen hp
  cases p with
  | nil => simp at hpLength
  | cons a p =>
    cases p with
    | nil => simp at hpLength
    | cons b p =>
      have hnil : p = [] := by
        cases p with
        | nil => rfl
        | cons c p => simp at hpLength
      subst p
      simp [recNode]

private lemma rec_level_leaf_parts (n : ℕ) (cs : List Cell)
    (hlen : cs.length = n * 2) : (recLevel cs).flatMap Cell.lp = cs.flatMap Cell.lp := by
  have hcount : cs.length / 2 = n := by
    rw [hlen, Nat.mul_comm n 2, Nat.mul_div_right n (by decide : 0 < 2)]
  unfold recLevel
  rw [hcount, List.flatMap_map]
  calc
    List.flatMap (fun p => (recNode (p.getD 0 default) (p.getD 1 default)).lp)
        (chunks 2 n cs) = List.flatMap (fun p => p.flatMap Cell.lp) (chunks 2 n cs) := by
      apply List.flatMap_congr
      intro p hp
      exact rec_node_leaf_parts n cs p hlen hp
    _ = cs.flatMap Cell.lp :=
      chunks_flat_map 2 n cs hlen Cell.lp

private lemma xor_level_leaf_parts (n : ℕ) (cs : List Cell)
    (hlen : cs.length = n * 2) : (xorLevel cs).flatMap Cell.lp = cs.flatMap Cell.lp := by
  have hcount : cs.length / 2 = n := by
    rw [hlen, Nat.mul_comm n 2, Nat.mul_div_right n (by decide : 0 < 2)]
  unfold xorLevel
  rw [hcount]
  exact xor_chunks_leaf_parts 2 n cs hlen

private lemma level_up_leaf_parts (n : ℕ) (cs : List Cell)
    (hlen : cs.length = n * 4) : (levelUp cs).flatMap Cell.lp = cs.flatMap Cell.lp := by
  have hrecLen : (recLevel cs).length = n * 2 := by
    simp only [recLevel, List.length_map, chunks, List.length_map, List.length_range]
    rw [hlen]
    omega
  unfold levelUp
  rw [xor_level_leaf_parts n (recLevel cs) hrecLen]
  exact rec_level_leaf_parts (n * 2) cs (by simpa [Nat.mul_assoc] using hlen)

/-- Cell operations preserve the concatenation of the public leaf parts. -/
private theorem level_cells_leaf_parts (r s K : ℕ) (leaves : List Cell)
    (hlen : leaves.length = K * 4 ^ s * r) (t : ℕ) (ht : t ≤ s) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    (cs t).flatMap Cell.lp = leaves.flatMap Cell.lp := by
  dsimp only
  induction t with
  | zero =>
      exact level_cells_level0_leaf_parts r (K * 4 ^ s) leaves hlen
  | succ t ih =>
      have ht' : t ≤ s := by omega
      have hcount := level_cells_count r s K leaves t ht'
      dsimp only at hcount
      have hexp : s - t = (s - (t + 1)) + 1 := by omega
      have hlenT : (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).length =
          (K * 4 ^ (s - (t + 1))) * 4 := by
        rw [hcount, hexp, pow_succ]
        exact (Nat.mul_assoc K (4 ^ (s - (t + 1))) 4).symm
      rw [Function.iterate_succ_apply']
      calc
        (levelUp (levelUp^[t] (level0 r (K * 4 ^ s) leaves))).flatMap Cell.lp =
            (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).flatMap Cell.lp :=
          level_up_leaf_parts (K * 4 ^ (s - (t + 1))) _ hlenT
        _ = leaves.flatMap Cell.lp := ih ht'

/-- Clearing leaf parts and flags commutes with every level. -/
private theorem level_cells_forget (r s K : ℕ) (leaves : List Cell) (t : ℕ) :
    levelUp^[t] (level0 r (K * 4 ^ s) (leaves.map Cell.forget)) =
      (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).map Cell.forget := by
  induction t with
  | zero => exact levelCells_spec_level0_map_forget _ _ _
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        levelCells_spec_level_up_map_forget]

/-- What the levels compute on leaves with empty gate lists: the number of cells and the depth
of their gate lists, the values of each level from those of the level below, the gate bits of
each level, the concatenated leaf parts, and the commutation with forgetting leaf parts and
flags. -/
theorem levelCells_spec (r s K : ℕ) (leaves : List Cell)
    (hlen : leaves.length = K * 4 ^ s * r) (hgl : ∀ c ∈ leaves, c.gl = []) (t : ℕ)
    (ht : t ≤ s) :
    let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
    (cs t).length = K * 4 ^ (s - t) ∧
    (∀ c ∈ cs t, c.gl.length = t) ∧
    (cs 0).map Cell.x = groupXor r (K * 4 ^ s) (leaves.map Cell.x) ∧
    (cs 0).map Cell.y = groupXor r (K * 4 ^ s) (leaves.map Cell.y) ∧
    (∀ u < t, (cs (u + 1)).map Cell.x =
        nextVals ((cs u).map Cell.x) (accList ((cs u).map Cell.x) ((cs u).map Cell.y)) ∧
      (cs (u + 1)).map Cell.y =
        nextVals ((cs u).map Cell.y) (accList ((cs u).map Cell.x) ((cs u).map Cell.y))) ∧
    (∀ u < t, (cs t).flatMap (fun c => c.gl.getD u []) =
        gateSeg ((cs u).map Cell.x) ((cs u).map Cell.y)) ∧
    (cs t).flatMap Cell.lp = leaves.flatMap Cell.lp ∧
    levelUp^[t] (level0 r (K * 4 ^ s) (leaves.map Cell.forget)) = (cs t).map Cell.forget := by
  have hshape := level_cells_shape r s K leaves hlen hgl t ht
  have hbase :
      let cs := fun u => levelUp^[u] (level0 r (K * 4 ^ s) leaves)
      (cs 0).map Cell.x = groupXor r (K * 4 ^ s) (leaves.map Cell.x) ∧
        (cs 0).map Cell.y = groupXor r (K * 4 ^ s) (leaves.map Cell.y) := by
    constructor <;>
      simp [level0, groupXor, chunks, xorBits, xorNode, List.map_map, ← List.map_drop,
        ← List.map_take, List.foldr_map]
  have hvalues := level_cells_value_update r s K leaves t
  have hgates := level_cells_gate_segments r s K leaves hlen hgl t ht
  have hlp := level_cells_leaf_parts r s K leaves hlen t ht
  have hforget := level_cells_forget r s K leaves t
  exact ⟨hshape.1, hshape.2, hbase.1, hbase.2, hvalues, hgates, hlp, hforget⟩

/-- Segment `t` of width `W` of a transcript. -/
def segment (W t : ℕ) (τ : List Bool) : List Bool := (τ.drop (t * W)).take W

/-- A party's values after `k` levels, reading the acceptance bits of segment `u` at its odd
positions. -/
def valsAfter (W k : ℕ) (v τ : List Bool) : List Bool :=
  (List.range k).foldl (fun v u => nextVals v (Cslib.Kolmogorov.oddBits (segment W u τ))) v

/-- The information-theoretic phase: a coinless protocol on `K κ · 4^(s κ) · r κ` private bits
per party. Its transcript has `s κ` segments of width `W = K κ · 4^(s κ)`; at position `p` of a
segment, Alice sends the parity of her pair `p / 2` and Bob whether that parity equals his, as
long as `p` is below the current number of values, and `false` otherwise. The keys are the
values after `s κ` levels. -/
def itPhase (r s K : ℕ → ℕ) : AltProtocol where
  rounds κ := s κ * (K κ * 4 ^ s κ)
  coinsA _ := 0
  coinsB _ := 0
  msgA κ x _ τ :=
    let W := K κ * 4 ^ s κ
    let v := valsAfter W (τ.length / W) (groupXor (r κ) W x) τ
    let p := τ.length % W
    if p < v.length then
      Bool.xor (v.getD (2 * (p / 2)) false) (v.getD (2 * (p / 2) + 1) false)
    else false
  msgB κ y _ τ :=
    let W := K κ * 4 ^ s κ
    let v := valsAfter W (τ.length / W) (groupXor (r κ) W y) τ
    let p := τ.length % W
    if p < v.length then
      (τ.getD (τ.length - 1) false ==
        Bool.xor (v.getD (2 * (p / 2)) false) (v.getD (2 * (p / 2) + 1) false))
    else false
  outA κ x _ τ := valsAfter (K κ * 4 ^ s κ) (s κ) (groupXor (r κ) (K κ * 4 ^ s κ) x) τ
  outB κ y _ τ := valsAfter (K κ * 4 ^ s κ) (s κ) (groupXor (r κ) (K κ * 4 ^ s κ) y) τ

/-- The public gate bits of the top cells, level by level, each level padded to width `W`. -/
def gateView (W s : ℕ) (tops : List Cell) : List Bool :=
  (List.range s).flatMap fun t =>
    let seg := tops.flatMap fun c => c.gl.getD t []
    seg ++ List.replicate (W - seg.length) false

/-- The unflagged cells with empty public parts built from two lists of bits. -/
def bitCells (xs ys : List Bool) : List Cell :=
  List.zipWith (fun x y => (⟨x, y, [], [], false⟩ : Cell)) xs ys

private theorem gate_view_segment_flat_map (W s : ℕ) (f : ℕ → List Bool)
    (hlen : ∀ u, u < s → (f u).length = W) (u : ℕ) (hu : u < s) :
    segment W u ((List.range s).flatMap f) = f u := by
  induction s with
  | zero => omega
  | succ s ih =>
      have hprefixLen : ((List.range s).flatMap f).length = s * W := by
        rw [List.length_flatMap]
        have hmap : List.map (fun u => (f u).length) (List.range s) =
            List.map (fun _ : ℕ => W) (List.range s) := by
          apply List.map_congr_left
          intro i hi
          exact hlen i (Nat.lt_succ_of_lt (List.mem_range.mp hi))
        rw [hmap]
        simp
      have hflat : (List.range s.succ).flatMap f = (List.range s).flatMap f ++ f s := by
        simp [List.range_succ, List.flatMap_append]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with heq | hlt
      · subst u
        have hlast : (f s).length = W := hlen s (by omega)
        rw [hflat]
        simp [segment, hprefixLen, hlast]
      · have hdrop : u * W ≤ ((List.range s).flatMap f).length := by
          rw [hprefixLen]
          exact Nat.mul_le_mul_right W (Nat.le_of_lt hlt)
        have hremain : W ≤ (((List.range s).flatMap f).drop (u * W)).length := by
          simp only [List.length_drop, hprefixLen]
          have hmul : u * W + W ≤ s * W := by
            calc
              u * W + W = (u + 1) * W := by simp [Nat.succ_mul]
              _ ≤ s * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hlt)
          omega
        calc
          segment W u ((List.range s.succ).flatMap f) =
              (((List.range s).flatMap f).drop (u * W) ++ f s).take W := by
            rw [hflat]
            simp only [segment]
            rw [List.drop_append_of_le_length hdrop]
          _ = (((List.range s).flatMap f).drop (u * W)).take W :=
            List.take_append_of_le_length hremain
          _ = f u := ih (fun i hi => hlen i (by omega)) hlt

private theorem gate_seg_length (vA vB : List Bool) :
    (gateSeg vA vB).length = 2 * (vA.length / 2) := by
  simp [gateSeg, List.length_flatMap, Nat.mul_comm]

private theorem odd_bits_pair_flat_map_append {α : Type}
    (l : List α) (f g : α → Bool) (tail : List Bool) :
    Cslib.Kolmogorov.oddBits (l.flatMap (fun a => [f a, g a]) ++ tail) =
      l.map g ++ Cslib.Kolmogorov.oddBits tail := by
  induction l with
  | nil => simp
  | cons a l ih =>
      change Cslib.Kolmogorov.oddBits
          (f a :: g a :: (l.flatMap (fun a => [f a, g a]) ++ tail)) =
        g a :: (l.map g ++ Cslib.Kolmogorov.oddBits tail)
      dsimp [Cslib.Kolmogorov.oddBits]
      rw [ih]

private theorem odd_bits_gate_seg_append (vA vB : List Bool)
    (tail : List Bool) :
    Cslib.Kolmogorov.oddBits (gateSeg vA vB ++ tail) =
      accList vA vB ++ Cslib.Kolmogorov.oddBits tail := by
  have hmap :
      List.map (fun i => (accList vA vB).getD i false)
        (List.range (vA.length / 2)) = accList vA vB := by
    apply List.map_congr_left
    intro i hi
    have hii : i < (accList vA vB).length := by
      simpa [accList] using List.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hii]
    simp [accList, List.getElem_map, List.getElem_range]
  rw [← hmap]
  simpa [gateSeg] using (odd_bits_pair_flat_map_append
      (List.range (vA.length / 2))
      (fun i => Bool.xor (vA.getD (2 * i) false) (vA.getD (2 * i + 1) false))
      (fun i => (accList vA vB).getD i false) tail)

private theorem next_vals_append (v a b : List Bool)
    (ha : a.length = v.length / 2) :
    nextVals v (a ++ b) = nextVals v a := by
  unfold nextVals
  have hmap :
      List.map (fun i => (a ++ b).getD i false && v.getD (2 * i) false)
        (List.range (v.length / 2)) =
      List.map (fun i => a.getD i false && v.getD (2 * i) false)
        (List.range (v.length / 2)) := by
    apply List.map_congr_left
    intro i hi
    have hii : i < a.length := by
      rw [ha]
      exact List.mem_range.mp hi
    rw [List.getD_append _ _ _ _ hii]
  rw [hmap]

private theorem vals_after_succ (W k : ℕ) (v τ : List Bool) :
    valsAfter W (k + 1) v τ =
      nextVals (valsAfter W k v τ) (Cslib.Kolmogorov.oddBits (segment W k τ)) := by
  simp [valsAfter, List.range_succ, List.foldl_append]

private theorem bit_cells_map_x (xs ys : List Bool)
    (hxy : xs.length = ys.length) : (bitCells xs ys).map Cell.x = xs := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons y ys => simp at hxy
  | cons x xs ih =>
      cases ys with
      | nil => simp at hxy
      | cons y ys =>
        simp only [bitCells, List.zipWith_cons_cons, List.map_cons]
        congr 1
        exact ih ys (by simpa using hxy)

private theorem bit_cells_map_y (xs ys : List Bool)
    (hxy : xs.length = ys.length) : (bitCells xs ys).map Cell.y = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons y ys => simp at hxy
  | cons x xs ih =>
      cases ys with
      | nil => simp at hxy
      | cons y ys =>
        simp only [bitCells, List.zipWith_cons_cons, List.map_cons]
        congr 1
        exact ih ys (by simpa using hxy)

private theorem bit_cells_gate_lists (xs ys : List Bool) :
    ∀ c ∈ bitCells xs ys, c.gl = [] := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bitCells]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bitCells]
    | cons y ys =>
      change (∀ c ∈ (⟨x, y, [], [], false⟩ : Cell) :: bitCells xs ys, c.gl = [])
      rw [List.forall_mem_cons]
      constructor
      · rfl
      · exact ih ys

/-- Reading gate acceptance bits through the padded segments computes the cell values at every
level. -/
private theorem run_it_phase_values (r s K : ℕ → ℕ) (κ : ℕ)
    (xs ys : List Bool)
    (hx : xs.length = K κ * 4 ^ s κ * r κ)
    (hy : ys.length = K κ * 4 ^ s κ * r κ) :
    ∀ k, k ≤ s κ →
      valsAfter (K κ * 4 ^ s κ) k
          (groupXor (r κ) (K κ * 4 ^ s κ) xs)
          (gateView (K κ * 4 ^ s κ) (s κ)
            (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
        (levelUp^[k] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.x ∧
      valsAfter (K κ * 4 ^ s κ) k
          (groupXor (r κ) (K κ * 4 ^ s κ) ys)
          (gateView (K κ * 4 ^ s κ) (s κ)
            (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
        (levelUp^[k] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.y := by
  let W := K κ * 4 ^ s κ
  let cs := fun u => levelUp^[u] (level0 (r κ) W (bitCells xs ys))
  let vA := fun u => (cs u).map Cell.x
  let vB := fun u => (cs u).map Cell.y
  have hcellsLen : (bitCells xs ys).length = K κ * 4 ^ s κ * r κ := by
    simp [bitCells, List.length_zipWith, hx, hy]
  have hgl := bit_cells_gate_lists xs ys
  have hspec := levelCells_spec (r κ) (s κ) (K κ) (bitCells xs ys)
    hcellsLen hgl (s κ) (Nat.le_refl _)
  rcases hspec with ⟨_, _, hbaseX, hbaseY, hstep, hgate, _, _⟩
  have hlenCs : ∀ u, u ≤ s κ → (cs u).length = K κ * 4 ^ (s κ - u) := by
    intro u hu
    have hs := levelCells_spec (r κ) (s κ) (K κ) (bitCells xs ys)
      hcellsLen hgl u hu
    simpa [cs, W] using hs.1
  have hbaseX' : (cs 0).map Cell.x = groupXor (r κ) W xs := by
    have hbase : (cs 0).map Cell.x =
        groupXor (r κ) W ((bitCells xs ys).map Cell.x) := by
      simpa [cs, W] using hbaseX
    rw [bit_cells_map_x xs ys (hx.trans hy.symm)] at hbase
    exact hbase
  have hbaseY' : (cs 0).map Cell.y = groupXor (r κ) W ys := by
    have hbase : (cs 0).map Cell.y =
        groupXor (r κ) W ((bitCells xs ys).map Cell.y) := by
      simpa [cs, W] using hbaseY
    rw [bit_cells_map_y xs ys (hx.trans hy.symm)] at hbase
    exact hbase
  have hsegment : ∀ u, u < s κ →
      segment W u (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
        gateSeg (vA u) (vB u) ++
          List.replicate (W - (gateSeg (vA u) (vB u)).length) false := by
    intro u hu
    let f : ℕ → List Bool := fun t =>
      (cs (s κ)).flatMap (fun c => c.gl.getD t []) ++
        List.replicate (W - ((cs (s κ)).flatMap (fun c => c.gl.getD t [])).length) false
    have hflen : ∀ t, t < s κ → (f t).length = W := by
      intro t ht
      have hgt := hgate t ht
      have hvlen : (vA t).length = K κ * 4 ^ (s κ - t) := by
        simp [vA, hlenCs t (Nat.le_of_lt ht)]
      have hvle : (vA t).length ≤ W := by
        calc
          (vA t).length = K κ * 4 ^ (s κ - t) := hvlen
          _ ≤ K κ * 4 ^ s κ := Nat.mul_le_mul_left (K κ)
            (Nat.pow_le_pow_right (by omega) (Nat.sub_le (s κ) t))
          _ = W := rfl
      have hgateLe : (gateSeg (vA t) (vB t)).length ≤ W := by
        rw [gate_seg_length]
        omega
      have hconcatLen :
          ((cs (s κ)).flatMap (fun c => c.gl.getD t [])).length =
            (gateSeg (vA t) (vB t)).length := congrArg List.length hgt
      have hgateLe' :
          (gateSeg ((cs t).map Cell.x) ((cs t).map Cell.y)).length ≤ W := by
        simpa [vA, vB] using hgateLe
      dsimp [f]
      simp only [List.length_append, List.length_replicate]
      rw [hconcatLen]
      omega
    have hseg := gate_view_segment_flat_map W (s κ) f hflen u hu
    calc
      segment W u (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) = f u := by
        simpa [gateView, topCells, cs, W, f] using hseg
      _ = gateSeg (vA u) (vB u) ++
          List.replicate (W - (gateSeg (vA u) (vB u)).length) false := by
        dsimp [f]
        rw [hgate u hu]
  have hvals : ∀ k, k ≤ s κ →
      valsAfter W k (groupXor (r κ) W xs)
        (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) = vA k ∧
      valsAfter W k (groupXor (r κ) W ys)
        (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) = vB k := by
    intro k
    induction k with
    | zero =>
        intro _
        constructor <;> simp [valsAfter, vA, vB, hbaseX', hbaseY', cs]
    | succ k ih =>
        intro hk
        have hklt : k < s κ := by omega
        have hprev := ih (Nat.le_of_lt hklt)
        have hdec : Cslib.Kolmogorov.oddBits
            (segment W k (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys)))) =
            accList (vA k) (vB k) ++
              Cslib.Kolmogorov.oddBits
                (List.replicate (W - (gateSeg (vA k) (vB k)).length) false) := by
          rw [hsegment k hklt]
          exact odd_bits_gate_seg_append _ _ _
        have haccA : (accList (vA k) (vB k)).length = (vA k).length / 2 := by
          simp [accList]
        have haccB : (accList (vA k) (vB k)).length = (vB k).length / 2 := by
          simp [accList, vA, vB]
        have hnA : nextVals (vA k)
              (Cslib.Kolmogorov.oddBits
                (segment W k (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys))))) =
              nextVals (vA k) (accList (vA k) (vB k)) := by
          rw [hdec]
          exact next_vals_append _ _ _ haccA
        have hnB : nextVals (vB k)
              (Cslib.Kolmogorov.oddBits
                (segment W k (gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys))))) =
              nextVals (vB k) (accList (vA k) (vB k)) := by
          rw [hdec]
          exact next_vals_append _ _ _ haccB
        have hu := hstep k hklt
        constructor
        · rw [vals_after_succ, hprev.1, hnA]
          exact hu.1.symm
        · rw [vals_after_succ, hprev.2, hnB]
          exact hu.2.symm
  intro k hk
  have h := hvals k hk
  exact ⟨by simpa [vA, cs, W] using h.1, by simpa [vB, cs, W] using h.2⟩

/-- Reading a prefix through its first `k` complete width-`W` segments leaves the computed values
unchanged. -/
private theorem prefix_values
    (W k P : ℕ) (v τ : List Bool) (hW : 0 < W) (hcomplete : k ≤ P / W) :
    valsAfter W k v (τ.take P) = valsAfter W k v τ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hprev : k ≤ P / W := by omega
      have hmul : (k + 1) * W ≤ P := by
        exact (Nat.le_trans (Nat.mul_le_mul_right W hcomplete) (Nat.div_mul_le_self P W))
      have hmul' : k * W + W ≤ P := by
        simpa [Nat.add_mul] using hmul
      have hbound : W ≤ P - k * W := by omega
      have hseg : segment W k (τ.take P) = segment W k τ := by
        unfold segment
        rw [List.drop_take, List.take_take]
        simp [Nat.min_eq_left hbound]
      unfold valsAfter at ih ⊢
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih hprev, hseg]

private theorem pair_get_d
    (f g : ℕ → Bool) (m i : ℕ)
    (hi : i < m) :
    ((List.range m).flatMap fun j => [f j, g j]).getD (2 * i) false = f i ∧
    ((List.range m).flatMap fun j => [f j, g j]).getD (2 * i + 1) false = g i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hl : ((List.range m).flatMap fun j => [f j, g j]).length = 2 * m := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i m with h | h
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact ih h
    · have him : i = m := by omega
      subst him
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]

private theorem gate_seg_get_d (vA vB : List Bool) (i : ℕ)
    (hi : i < vA.length / 2) :
    (gateSeg vA vB).getD (2 * i) false =
      Bool.xor (vA.getD (2 * i) false) (vA.getD (2 * i + 1) false) ∧
    (gateSeg vA vB).getD (2 * i + 1) false =
      (Bool.xor (vA.getD (2 * i) false) (vA.getD (2 * i + 1) false) ==
        Bool.xor (vB.getD (2 * i) false) (vB.getD (2 * i + 1) false)) := by
  have h := pair_get_d
    (fun j => Bool.xor (vA.getD (2 * j) false) (vA.getD (2 * j + 1) false))
    (fun j => (accList vA vB).getD j false) (vA.length / 2) i hi
  have hacc : (accList vA vB).getD i false =
      (Bool.xor (vA.getD (2 * i) false) (vA.getD (2 * i + 1) false) ==
        Bool.xor (vB.getD (2 * i) false) (vB.getD (2 * i + 1) false)) := by
    have hii : i < (accList vA vB).length := by simpa [accList] using hi
    rw [List.getD_eq_getElem _ _ hii]
    simp [accList, List.getElem_map, List.getElem_range]
  unfold gateSeg
  exact ⟨h.1, by rw [h.2]; exact hacc⟩

private theorem transcript_segment_get_d (W u p : ℕ) (τ : List Bool)
    (hp : p < W) :
    (segment W u τ).getD p false = τ.getD (u * W + p) false := by
  simp [segment, List.getD_eq_getElem?_getD, hp, List.getElem?_drop,
    Nat.add_comm]

/-- The message equation at one position, from the shape of the segment and the values. -/
private theorem transcript_message_at_position (r s K : ℕ → ℕ) (κ : ℕ)
    (xs ys rA rB : List Bool) (τ vA vB : List Bool) (u p P : ℕ)
    (hu : u < s κ) (hp : p < K κ * 4 ^ s κ) (hP : P = u * (K κ * 4 ^ s κ) + p)
    (hPl : P < τ.length)
    (hseg : segment (K κ * 4 ^ s κ) u τ =
      gateSeg vA vB ++ List.replicate (K κ * 4 ^ s κ - (gateSeg vA vB).length) false)
    (hlenA : vA.length = K κ * 4 ^ (s κ - u)) (hlenB : vB.length = vA.length)
    (hvA : valsAfter (K κ * 4 ^ s κ) u (groupXor (r κ) (K κ * 4 ^ s κ) xs) (τ.take P) = vA)
    (hvB : valsAfter (K κ * 4 ^ s κ) u (groupXor (r κ) (K κ * 4 ^ s κ) ys) (τ.take P) = vB) :
    τ[P]'hPl =
      if P % 2 = 0 then (itPhase r s K).msgA κ xs rA (τ.take P)
        else (itPhase r s K).msgB κ ys rB (τ.take P) := by
  have hWpos : 0 < K κ * 4 ^ s κ := by omega
  have h4s : 4 ∣ 4 ^ (s κ - u) := by
    apply dvd_pow_self
    omega
  have h4W : 4 ∣ K κ * 4 ^ s κ := by
    apply Dvd.dvd.mul_left
    apply dvd_pow_self
    omega
  obtain ⟨c, hc⟩ := h4W
  have hmodW : P % (K κ * 4 ^ s κ) = p := by
    rw [hP, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  have hdivW : P / (K κ * 4 ^ s κ) = u := by
    rw [hP, Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt hp, Nat.zero_add]
  have hc2 : u * (K κ * 4 ^ s κ) = 4 * (u * c) := by rw [hc]; ring
  have hPpar : P % 2 = p % 2 := by
    omega
  have hn4 : vA.length % 4 = 0 := by
    rw [hlenA]
    obtain ⟨d, hd⟩ := h4s
    rw [hd, Nat.mul_left_comm]
    exact Nat.mul_mod_right _ _
  have hlenP : (τ.take P).length = P := by
    simp; omega
  have hgl : (gateSeg vA vB).length = vA.length := by
    rw [gate_seg_length]
    omega
  have hnW : vA.length ≤ K κ * 4 ^ s κ := by
    rw [hlenA]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  have hbit : τ[P]'hPl = (segment (K κ * 4 ^ s κ) u τ).getD p false := by
    rw [transcript_segment_get_d _ _ _ _ hp, ← hP,
      List.getD_eq_getElem _ _ hPl]
  have hmsgA : (itPhase r s K).msgA κ xs rA (τ.take P) =
      if p < vA.length then
        Bool.xor (vA.getD (2 * (p / 2)) false) (vA.getD (2 * (p / 2) + 1) false)
      else false := by
    simp only [itPhase, hlenP, hdivW, hmodW, hvA]
  have hmsgB : (itPhase r s K).msgB κ ys rB (τ.take P) =
      if p < vB.length then
        ((τ.take P).getD (P - 1) false ==
          Bool.xor (vB.getD (2 * (p / 2)) false) (vB.getD (2 * (p / 2) + 1) false))
      else false := by
    simp only [itPhase, hlenP, hdivW, hmodW, hvB]
  rw [hbit, hseg]
  by_cases hpn : p < vA.length
  · have hpn2 : p < 2 * (vA.length / 2) := by omega
    have hgetD : (gateSeg vA vB ++ List.replicate (K κ * 4 ^ s κ - (gateSeg vA vB).length)
        false).getD p false = (gateSeg vA vB).getD p false :=
      List.getD_append _ _ _ _ (by omega)
    rw [hgetD, hmsgA, hmsgB, hlenB]
    simp only [hpn, ite_true]
    rcases Nat.even_or_odd' p with ⟨i, hi | hi⟩
    · have hP2 : P % 2 = 0 := by omega
      have h := (gate_seg_get_d vA vB i (by omega)).1
      have hi2 : 2 * (p / 2) = 2 * i := by omega
      rw [ite_eq_left hP2, hi2, hi, h]
    · have hP2 : ¬ P % 2 = 0 := by omega
      have h := (gate_seg_get_d vA vB i (by omega))
      have hi2 : 2 * (p / 2) = 2 * i := by omega
      have hprev : (τ.take P).getD (P - 1) false = (gateSeg vA vB).getD (2 * i) false := by
        have h1 : (τ.take P).getD (P - 1) false = τ.getD (P - 1) false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
          rw [ite_eq_left (by omega)]
        have hPm : P - 1 = u * (K κ * 4 ^ s κ) + (p - 1) := by omega
        have hp1 : p - 1 < K κ * 4 ^ s κ := by omega
        have h2 := transcript_segment_get_d (K κ * 4 ^ s κ) u (p - 1) τ hp1
        rw [h1, hPm, ← h2, hseg]
        have hp1' : p - 1 = 2 * i := by omega
        rw [hp1']
        exact List.getD_append _ _ _ _ (by omega)
      rw [ite_eq_right hP2, hprev, hi2, h.1, hi, h.2]
  · have hpn' : (gateSeg vA vB).length ≤ p := by omega
    have hgetD : (gateSeg vA vB ++ List.replicate (K κ * 4 ^ s κ - (gateSeg vA vB).length)
        false).getD p false = false := by
      rw [List.getD_append_right _ _ _ _ hpn']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [hgetD, hmsgA, hmsgB, hlenB]
    simp only [hpn, ite_false]
    split <;> rfl

/-- The gate view has `s κ` segments of width `W`, and segment `u` is the gate segment of level
`u`, padded with `false`. -/
private theorem transcript_gate_segments (r s K : ℕ → ℕ) (κ : ℕ)
    (xs ys : List Bool)
    (hx : xs.length = K κ * 4 ^ s κ * r κ)
    (hy : ys.length = K κ * 4 ^ s κ * r κ) :
    (gateView (K κ * 4 ^ s κ) (s κ)
      (topCells (r κ) (s κ) (K κ) (bitCells xs ys))).length = s κ * (K κ * 4 ^ s κ) ∧
    ∀ u, u < s κ →
      segment (K κ * 4 ^ s κ) u (gateView (K κ * 4 ^ s κ) (s κ)
        (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
        gateSeg ((levelUp^[u] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.x)
            ((levelUp^[u] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.y) ++
          List.replicate (K κ * 4 ^ s κ - (gateSeg
            ((levelUp^[u] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.x)
            ((levelUp^[u] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.y)).length)
            false ∧
      ((levelUp^[u] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.x).length =
        K κ * 4 ^ (s κ - u) ∧
      ((levelUp^[u] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.y).length =
        K κ * 4 ^ (s κ - u) := by
  let W := K κ * 4 ^ s κ
  let cs := fun u => levelUp^[u] (level0 (r κ) W (bitCells xs ys))
  let vA := fun u => (cs u).map Cell.x
  let vB := fun u => (cs u).map Cell.y
  have hcellsLen : (bitCells xs ys).length = K κ * 4 ^ s κ * r κ := by
    simp [bitCells, List.length_zipWith, hx, hy]
  have hgl := bit_cells_gate_lists xs ys
  have hspec := levelCells_spec (r κ) (s κ) (K κ) (bitCells xs ys)
    hcellsLen hgl (s κ) (Nat.le_refl _)
  rcases hspec with ⟨_, _, _, _, _, hgate, _, _⟩
  have hlenCs : ∀ u, u ≤ s κ → (cs u).length = K κ * 4 ^ (s κ - u) := by
    intro u hu
    have hs := levelCells_spec (r κ) (s κ) (K κ) (bitCells xs ys)
      hcellsLen hgl u hu
    simpa [cs, W] using hs.1
  let f : ℕ → List Bool := fun t =>
    (cs (s κ)).flatMap (fun c => c.gl.getD t []) ++
      List.replicate (W - ((cs (s κ)).flatMap (fun c => c.gl.getD t [])).length) false
  have hflen : ∀ t, t < s κ → (f t).length = W := by
    intro t ht
    have hgt := hgate t ht
    have hvlen : (vA t).length = K κ * 4 ^ (s κ - t) := by
      simp [vA, hlenCs t (Nat.le_of_lt ht)]
    have hvle : (vA t).length ≤ W := by
      calc
        (vA t).length = K κ * 4 ^ (s κ - t) := hvlen
        _ ≤ K κ * 4 ^ s κ := Nat.mul_le_mul_left (K κ)
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le (s κ) t))
        _ = W := rfl
    have hgateLe : (gateSeg (vA t) (vB t)).length ≤ W := by
      rw [gate_seg_length]
      omega
    have hconcatLen :
        ((cs (s κ)).flatMap (fun c => c.gl.getD t [])).length =
          (gateSeg (vA t) (vB t)).length := congrArg List.length hgt
    have hgateLe' :
        (gateSeg ((cs t).map Cell.x) ((cs t).map Cell.y)).length ≤ W := by
      simpa [vA, vB] using hgateLe
    dsimp [f]
    simp only [List.length_append, List.length_replicate]
    rw [hconcatLen]
    omega
  have hgv : gateView W (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys)) =
      (List.range (s κ)).flatMap f := rfl
  refine ⟨?_, ?_⟩
  · rw [hgv, List.length_flatMap]
    have hmap : List.map (fun u => (f u).length) (List.range (s κ)) =
        List.map (fun _ : ℕ => W) (List.range (s κ)) := by
      apply List.map_congr_left
      intro i hi
      exact hflen i (List.mem_range.mp hi)
    rw [hmap]
    simp only [List.map_const', List.length_range, List.sum_replicate,
      Nat.nsmul_eq_mul, mul_eq_mul_left_iff]
    exact Or.inl rfl
  · intro u hu
    have hseg := gate_view_segment_flat_map W (s κ) f hflen u hu
    have hl := hlenCs u (Nat.le_of_lt hu)
    refine ⟨?_, ?_, ?_⟩
    · rw [hgv, hseg]
      dsimp [f]
      rw [hgate u hu]
    · simpa [cs] using hl
    · simpa [cs] using hl

/-- The padded gate segments satisfy the phase's message equations at every transcript position. -/
private theorem run_it_phase_transcript (r s K : ℕ → ℕ) (κ : ℕ)
    (xs ys rA rB : List Bool)
    (hx : xs.length = K κ * 4 ^ s κ * r κ)
    (hy : ys.length = K κ * 4 ^ s κ * r κ)
    (hvalues : ∀ k, k ≤ s κ →
      valsAfter (K κ * 4 ^ s κ) k
          (groupXor (r κ) (K κ * 4 ^ s κ) xs)
          (gateView (K κ * 4 ^ s κ) (s κ)
            (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
        (levelUp^[k] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.x ∧
      valsAfter (K κ * 4 ^ s κ) k
          (groupXor (r κ) (K κ * 4 ^ s κ) ys)
          (gateView (K κ * 4 ^ s κ) (s κ)
            (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
        (levelUp^[k] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys))).map Cell.y) :
    (itPhase r s K).transcript κ xs ys rA rB =
      gateView (K κ * 4 ^ s κ) (s κ)
        (topCells (r κ) (s κ) (K κ) (bitCells xs ys)) := by
  obtain ⟨hlenτ, hsegs⟩ := transcript_gate_segments r s K κ xs ys hx hy
  generalize hτ : gateView (K κ * 4 ^ s κ) (s κ)
    (topCells (r κ) (s κ) (K κ) (bitCells xs ys)) = τ at hlenτ hsegs hvalues ⊢
  have hbit : ∀ P (hP : P < τ.length),
      τ[P]'hP = if P % 2 = 0 then (itPhase r s K).msgA κ xs rA (τ.take P)
        else (itPhase r s K).msgB κ ys rB (τ.take P) := by
    intro P hP
    have hrounds : P < s κ * (K κ * 4 ^ s κ) := by simpa [hlenτ] using hP
    have hwidthPos : 0 < K κ * 4 ^ s κ := by
      rcases Nat.eq_zero_or_pos (K κ * 4 ^ s κ) with h | h
      · rw [h] at hrounds; simp at hrounds
      · exact h
    have hu : P / (K κ * 4 ^ s κ) < s κ := by
      apply (Nat.div_lt_iff_lt_mul hwidthPos).2
      simpa [Nat.mul_comm] using hrounds
    have hp : P % (K κ * 4 ^ s κ) < K κ * 4 ^ s κ := Nat.mod_lt _ hwidthPos
    have hdecomp : P = P / (K κ * 4 ^ s κ) * (K κ * 4 ^ s κ) + P % (K κ * 4 ^ s κ) := by
      have := Nat.div_add_mod P (K κ * 4 ^ s κ)
      rw [Nat.mul_comm] at this
      omega
    have hprefA := prefix_values (K κ * 4 ^ s κ)
      (P / (K κ * 4 ^ s κ)) P (groupXor (r κ) (K κ * 4 ^ s κ) xs) τ hwidthPos (Nat.le_refl _)
    have hprefB := prefix_values (K κ * 4 ^ s κ)
      (P / (K κ * 4 ^ s κ)) P (groupXor (r κ) (K κ * 4 ^ s κ) ys) τ hwidthPos (Nat.le_refl _)
    have hv := hvalues (P / (K κ * 4 ^ s κ)) (Nat.le_of_lt hu)
    have hs := hsegs (P / (K κ * 4 ^ s κ)) hu
    exact transcript_message_at_position r s K κ xs ys rA rB τ _ _
      (P / (K κ * 4 ^ s κ)) (P % (K κ * 4 ^ s κ)) P hu hp hdecomp hP hs.1 hs.2.1
      (hs.2.2.trans hs.2.1.symm) (hprefA.trans hv.1) (hprefB.trans hv.2)
  let step : List Bool → ℕ → List Bool := fun t i =>
    t ++ [if i % 2 = 0 then (itPhase r s K).msgA κ xs rA t
      else (itPhase r s K).msgB κ ys rB t]
  let F : ℕ → List Bool := fun n => (List.range n).foldl step []
  have hsucc (n : ℕ) : F (n + 1) = F n ++
      [if n % 2 = 0 then (itPhase r s K).msgA κ xs rA (F n)
        else (itPhase r s K).msgB κ ys rB (F n)] := by
    dsimp [F, step]
    rw [List.range_succ, List.foldl_append]
    simp
  have hprefix : ∀ n, n ≤ s κ * (K κ * 4 ^ s κ) → F n = τ.take n := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [F]
    | succ n ih =>
        intro hn
        have hnlt : n < τ.length := by rw [hlenτ]; omega
        rw [hsucc, ih (by omega), ← hbit n hnlt]
        rw [List.take_add_one, List.getElem?_eq_getElem hnlt]
        simp
  change F (s κ * (K κ * 4 ^ s κ)) = τ
  calc
    F (s κ * (K κ * 4 ^ s κ)) = τ.take (s κ * (K κ * 4 ^ s κ)) := hprefix _ (Nat.le_refl _)
    _ = τ := by rw [List.take_eq_self_iff, hlenτ]

/-- On inputs of `K κ · 4^(s κ) · r κ` bits, the run of the phase is given by the top cells of
the bit cells: the transcript is their gate view, the keys are their bits. -/
theorem run_itPhase (r s K : ℕ → ℕ) (κ : ℕ) (xs ys rA rB : List Bool)
    (hx : xs.length = K κ * 4 ^ s κ * r κ) (hy : ys.length = K κ * 4 ^ s κ * r κ) :
    (itPhase r s K).run κ xs ys rA rB =
      let tops := topCells (r κ) (s κ) (K κ) (bitCells xs ys)
      (gateView (K κ * 4 ^ s κ) (s κ) tops, tops.map Cell.x, tops.map Cell.y) := by
  have hvalues := run_it_phase_values r s K κ xs ys hx hy
  have htranscript := run_it_phase_transcript r s K κ xs ys rA rB hx hy hvalues
  have hvaluesTop := hvalues (s κ) (Nat.le_refl _)
  have htop : levelUp^[s κ] (level0 (r κ) (K κ * 4 ^ s κ) (bitCells xs ys)) =
      topCells (r κ) (s κ) (K κ) (bitCells xs ys) := rfl
  have hvaluesTopX : valsAfter (K κ * 4 ^ s κ) (s κ)
        (groupXor (r κ) (K κ * 4 ^ s κ) xs)
        (gateView (K κ * 4 ^ s κ) (s κ)
          (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
      (topCells (r κ) (s κ) (K κ) (bitCells xs ys)).map Cell.x := by
    simpa [htop] using hvaluesTop.1
  have hvaluesTopY : valsAfter (K κ * 4 ^ s κ) (s κ)
        (groupXor (r κ) (K κ * 4 ^ s κ) ys)
        (gateView (K κ * 4 ^ s κ) (s κ)
          (topCells (r κ) (s κ) (K κ) (bitCells xs ys))) =
      (topCells (r κ) (s κ) (K κ) (bitCells xs ys)).map Cell.y := by
    simpa [htop] using hvaluesTop.2
  change
    ((itPhase r s K).transcript κ xs ys rA rB,
      valsAfter (K κ * 4 ^ s κ) (s κ)
        (groupXor (r κ) (K κ * 4 ^ s κ) xs)
        ((itPhase r s K).transcript κ xs ys rA rB),
      valsAfter (K κ * 4 ^ s κ) (s κ)
        (groupXor (r κ) (K κ * 4 ^ s κ) ys)
        ((itPhase r s K).transcript κ xs ys rA rB)) =
      (gateView (K κ * 4 ^ s κ) (s κ) (topCells (r κ) (s κ) (K κ) (bitCells xs ys)),
        (topCells (r κ) (s κ) (K κ) (bitCells xs ys)).map Cell.x,
        (topCells (r κ) (s κ) (K κ) (bitCells xs ys)).map Cell.y)
  rw [htranscript, hvaluesTopX, hvaluesTopY]

private def isPoly_itPhase_groupXorIndexed (p : (ℕ × ℕ) × List Bool) : List Bool :=
  (List.range p.1.2).map fun j =>
    Cslib.BitString.listDot ((p.2.drop (j * p.1.1)).take p.1.1) (List.replicate p.1.1 true)

private lemma isPoly_itPhase_xorBits_eq_listDot (l : List Bool) (n : ℕ)
    (hl : l.length ≤ n) :
    xorBits l = Cslib.BitString.listDot l (List.replicate n true) := by
  induction l generalizing n with
  | nil => simp [xorBits]
  | cons a l ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      have hn : l.length ≤ n := by simp at hl; omega
      change Bool.xor a (xorBits l) = _
      simp only [List.replicate_succ, Cslib.BitString.listDot_cons, Bool.mul_eq_and,
        Bool.and_true, Bool.add_eq_xor]
      rw [← ih n hn]

private lemma isPoly_itPhase_groupXor_eq_indexed (r W : ℕ) (xs : List Bool) :
    groupXor r W xs = isPoly_itPhase_groupXorIndexed ((r, W), xs) := by
  simp only [groupXor, chunks, isPoly_itPhase_groupXorIndexed, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro j hj
  apply isPoly_itPhase_xorBits_eq_listDot
  exact List.length_take_le r _

/-- Level-zero grouping is polynomial-time from unary group parameters and its bit-list input. -/
private theorem is_poly_it_phase_group_xor :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => groupXor q.1.1 q.1.2 q.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  have hIndexed : Turing.MultiTapeTM.ComputableInPolyTime isPoly_itPhase_groupXorIndexed
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
    polytime [isPoly_itPhase_groupXorIndexed]
  simpa only [isPoly_itPhase_groupXor_eq_indexed] using hIndexed

private def oddBitsIndexed (l : List Bool) : List Bool :=
  (List.range (l.length / 2)).map fun i => l.getD (2 * i + 1) false

private lemma oddBitsLength (l : List Bool) :
    (Cslib.Kolmogorov.oddBits l).length = l.length / 2 := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton b =>
      change 0 = 1 / 2
      decide
  | cons_cons b₀ b₁ rest ihRest ihSingleton =>
      simp only [Cslib.Kolmogorov.oddBits, List.length_cons]
      rw [ihRest]
      omega

private lemma oddBitsGetD (l : List Bool) (i : ℕ) :
    (Cslib.Kolmogorov.oddBits l).getD i false = l.getD (2 * i + 1) false := by
  induction l using List.twoStepInduction generalizing i with
  | nil => rfl
  | singleton b => cases i <;> rfl
  | cons_cons b₀ b₁ rest ihRest ihSingleton =>
      cases i with
      | zero => rfl
      | succ i =>
          have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
          simpa [Cslib.Kolmogorov.oddBits, hidx] using ihRest i

private lemma oddBits_eq_indexed (l : List Bool) :
    Cslib.Kolmogorov.oddBits l = oddBitsIndexed l := by
  apply List.ext_getElem
  · rw [oddBitsLength]
    simp [oddBitsIndexed]
  · intro i hi₁ hi₂
    have hidx : 2 * i + 1 < l.length := by
      rw [oddBitsLength] at hi₁
      omega
    rw [← List.getD_eq_getElem _ _ hi₁]
    simpa [oddBitsIndexed] using oddBitsGetD l i

private def nextValsIndexed (v accs : List Bool) : List Bool :=
  (List.range (v.length / 4)).map fun j =>
    Bool.xor (accs.getD (2 * j) false && v.getD (4 * j) false)
      (accs.getD (2 * j + 1) false && v.getD (4 * j + 2) false)

private lemma nextVals_eq_indexed (v accs : List Bool) :
    nextVals v accs = nextValsIndexed v accs := by
  apply List.ext_getElem
  · simp [nextVals, chunks, nextValsIndexed]
  · intro j hj₁ hj₂
    have hj : j < v.length / 4 := by
      simpa [nextVals, chunks] using hj₁
    have hpair : 2 * j + 1 < v.length / 2 := by omega
    have htwo : 2 ≤
        (((List.range (v.length / 2)).map
          (fun i => accs.getD i false && v.getD (2 * i) false)).drop (j * 2)).length := by
      rw [List.length_drop, List.length_map, List.length_range]
      have hsum : 2 + j * 2 ≤ v.length / 2 := by omega
      exact Nat.le_sub_of_add_le hsum
    have hchunk :
        (((List.range (v.length / 2)).map
          (fun i => accs.getD i false && v.getD (2 * i) false)).drop (j * 2)).take 2 =
          [accs.getD (2 * j) false && v.getD (4 * j) false,
            accs.getD (2 * j + 1) false && v.getD (4 * j + 2) false] := by
      apply List.ext_getElem
      · rw [List.length_take]
        simp only [List.length_cons, List.length_nil]
        rw [Nat.min_eq_left htwo]
      · intro i hi₁ hi₂
        have hi : i < 2 := by simpa using hi₂
        interval_cases i
        · simp [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
            Nat.mul_comm, Nat.mul_left_comm]
        · simp only [List.getD_eq_getElem?_getD, List.getElem_take, List.getElem_drop,
            List.getElem_map, List.getElem_range, List.getElem_cons_succ, List.getElem_cons_zero]
          have hidx : 2 * (j * 2 + 1) = j * 4 + 2 := by omega
          rw [hidx]
          rw [Nat.mul_comm j 2]
          rw [Nat.mul_comm j 4]
    simp only [nextVals, chunks, List.getElem_map, List.getElem_range,
      nextValsIndexed, List.getElem_map, List.getElem_range]
    rw [hchunk]
    simp [xorBits]

private lemma nextVals_length_le (v accs : List Bool) :
    (nextVals v accs).length ≤ v.length := by
  simp [nextVals, chunks]
  omega

/-- Iterating the values update over the first `k` transcript segments is polynomial-time. -/
private theorem is_poly_it_phase_vals_after :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        valsAfter q.1.1 q.1.2 q.2.1 q.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits := by
  let par : ((ℕ × ℕ) × (List Bool × List Bool)) → ℕ × List Bool :=
    fun q => (q.1.1, q.2.2)
  let elems : ((ℕ × ℕ) × (List Bool × List Bool)) → List ℕ :=
    fun q => List.range q.1.2
  let initial : ((ℕ × ℕ) × (List Bool × List Bool)) → List Bool :=
    fun q => q.2.1
  let step : (ℕ × List Bool) → List Bool → ℕ → List Bool :=
    fun p v u => nextVals v (Cslib.Kolmogorov.oddBits (segment p.1 u p.2))
  let indexedStep : (ℕ × List Bool) → List Bool → ℕ → List Bool :=
    fun p v u => nextValsIndexed v (oddBitsIndexed (segment p.1 u p.2))
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime par
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    polytime
  have helems : Turing.MultiTapeTM.ComputableInPolyTime elems
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    polytime [elems]
  have hinitial : Turing.MultiTapeTM.ComputableInPolyTime initial
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits := by
    polytime
  have hindexedStep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × ℕ =>
        indexedStep p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits := by
    polytime [indexedStep, oddBitsIndexed, nextValsIndexed, segment]
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × ℕ => step p.1.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary)
      Turing.MultiTapeTM.encBits := by
    simpa only [step, nextVals_eq_indexed, oddBits_eq_indexed] using hindexedStep
  let invariant : ((ℕ × ℕ) × (List Bool × List Bool)) → List ℕ → List Bool → Prop :=
    fun q _ state => (Turing.MultiTapeTM.encBits state).length ≤
      (Turing.MultiTapeTM.encBits (initial q)).length
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := par) (list := elems) (init := initial) (step := step)
    hpar helems hinitial hstep invariant
    (by intro q; simp [invariant, initial])
    (by
      intro q consumed state value _ hstate
      simp only [invariant, Turing.MultiTapeTM.encBits_apply] at hstate ⊢
      exact (nextVals_length_le state
        (Cslib.Kolmogorov.oddBits (segment q.1.1 value q.2.2))).trans hstate)
    (size := fun q => (Turing.MultiTapeTM.encBits (initial q)).length)
    hinitial.polyBounded_length
    (by
      intro q consumed state _ hstate
      exact hstate)
  simpa [valsAfter, par, elems, initial, step] using hfold.1

/-- Alice's message is polynomial-time when the grouping and transcript-driven value update are. -/
private theorem is_poly_it_phase_msg_a {r s K : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hK : Turing.MultiTapeTM.ComputableInPolyTime K
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (h4 : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => 4 ^ s κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hgroup : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => groupXor q.1.1 q.1.2 q.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hvals : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        valsAfter q.1.1 q.1.2 q.2.1 q.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (itPhase r s K).msgA p.1 p.2.1 p.2.2.1 p.2.2.2)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBool := by
  let P := ℕ × (List Bool × (List Bool × List Bool))
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => p.1) Cslib.Crypto.AltProtocol.encPartyIn encUnary := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun p : P => p.1)
      (encProd encUnary (encProd encBits (encProd encBits encBits))) encUnary
    exact Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hparts : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => p.2) Cslib.Crypto.AltProtocol.encPartyIn
        (encProd encBits (encProd encBits encBits)) := by
    change Turing.MultiTapeTM.ComputableInPolyTime (fun p : P => p.2)
      (encProd encUnary (encProd encBits (encProd encBits encBits)))
        (encProd encBits (encProd encBits encBits))
    exact Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hx : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => p.2.1) Cslib.Crypto.AltProtocol.encPartyIn encBits := hparts.fst'
  have hparts' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => p.2.2) Cslib.Crypto.AltProtocol.encPartyIn
        (encProd encBits encBits) := hparts.snd'
  have hτ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => p.2.2.2) Cslib.Crypto.AltProtocol.encPartyIn encBits := hparts'.snd'
  have hrκ := hr.comp hκ
  have hKκ := hK.comp hκ
  have h4κ := h4.comp hκ
  have hW : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => K p.1 * 4 ^ s p.1)
      Cslib.Crypto.AltProtocol.encPartyIn encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hKκ.prod h4κ)
  have hgroupIn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => ((r p.1, K p.1 * 4 ^ s p.1), p.2.1))
      Cslib.Crypto.AltProtocol.encPartyIn
        (encProd (encProd encUnary encUnary) encBits) :=
    (hrκ.prod hW).prod hx
  have hgroupP := hgroup.comp hgroupIn
  have hτlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hτ
  have hlevels := Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hτlen hW
  have hvalsIn : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P =>
        ((K p.1 * 4 ^ s p.1, p.2.2.2.length / (K p.1 * 4 ^ s p.1)),
          (groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1, p.2.2.2)))
      Cslib.Crypto.AltProtocol.encPartyIn
        (encProd (encProd encUnary encUnary) (encProd encBits encBits)) :=
    (hW.prod hlevels).prod (hgroupP.prod hτ)
  have hvalsP := hvals.comp hvalsIn
  have hvlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hvalsP
  have hp := Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hτlen hW
  have hpHalf := (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 2).comp hp
  have hidx0 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => 2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2))
      Cslib.Crypto.AltProtocol.encPartyIn encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const 2).prod hpHalf)
  have hidx1 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : P => 2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2) + 1)
      Cslib.Crypto.AltProtocol.encPartyIn encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hidx0.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  have hbit0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hvalsP hidx0 false
  have hbit1 := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput hvalsP hidx1 false
  have hparity := Turing.MultiTapeTM.ComputableInPolyTime.bool_xor.comp (hbit0.prod hbit1)
  have hcond := Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hp hvlen
  have hmsg := Turing.MultiTapeTM.ComputableInPolyTime.ite' hcond hparity
    (Turing.MultiTapeTM.ComputableInPolyTime.const false)
  simpa [itPhase] using hmsg

/-- Bob's message is polynomial-time when the grouping and transcript-driven value update are. -/
private theorem is_poly_it_phase_msg_b {r s K : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hK : Turing.MultiTapeTM.ComputableInPolyTime K
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (h4 : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => 4 ^ s κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hgroup : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => groupXor q.1.1 q.1.2 q.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hvals : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        valsAfter q.1.1 q.1.2 q.2.1 q.2.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (itPhase r s K).msgB p.1 p.2.1 p.2.2.1 p.2.2.2)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBool := by
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.1)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encUnary
      Cslib.Crypto.encBitsTriple
  have htail : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2)
      Cslib.Crypto.AltProtocol.encPartyIn Cslib.Crypto.encBitsTriple :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary
      Cslib.Crypto.encBitsTriple
  have hy : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.1)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).comp htail
  have htail' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2)
      Cslib.Crypto.AltProtocol.encPartyIn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)).comp htail
  have hτ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits).comp htail'
  have hKκ := hK.comp hκ
  have h4κ := h4.comp hκ
  have hW : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => K p.1 * 4 ^ s p.1)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hKκ.prod h4κ)
  have hrκ := hr.comp hκ
  have hgrouped : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBits := by
    exact hgroup.comp ((hrκ.prod hW).prod hy)
  have hτlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hτ
  have hlevels : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.2.length / (K p.1 * 4 ^ s p.1))
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_div' hτlen hW
  have hvalues : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        valsAfter (K p.1 * 4 ^ s p.1)
          (p.2.2.2.length / (K p.1 * 4 ^ s p.1))
          (groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1) p.2.2.2)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBits := by
    exact hvals.comp ((hW.prod hlevels).prod (hgrouped.prod hτ))
  have hpos : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.2.length % (K p.1 * 4 ^ s p.1))
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hτlen hW
  have hhalf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        (p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 2).comp hpos
  have hindex₀ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2))
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul'
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2) hhalf
  have hindex₁ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2) + 1)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      hindex₀ (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hvalue₀ := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput
    hvalues hindex₀ false
  have hvalue₁ := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput
    hvalues hindex₁ false
  have hparity : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        Bool.xor ((valsAfter (K p.1 * 4 ^ s p.1)
          (p.2.2.2.length / (K p.1 * 4 ^ s p.1))
          (groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1) p.2.2.2).getD
            (2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2)) false)
          ((valsAfter (K p.1 * 4 ^ s p.1)
          (p.2.2.2.length / (K p.1 * 4 ^ s p.1))
          (groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1) p.2.2.2).getD
            (2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2) + 1) false))
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBool := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bool_xor.comp
      (hvalue₀.prod hvalue₁)).of_enc_eq fun p => by simp [Bool.xor]
  have hlastIndex : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) => p.2.2.2.length - 1)
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hτlen
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hlast := Turing.MultiTapeTM.ComputableInPolyTime.bitsGetDWithInput
    hτ hlastIndex false
  have heq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × List Bool)) =>
        p.2.2.2.getD (p.2.2.2.length - 1) false ==
          Bool.xor ((valsAfter (K p.1 * 4 ^ s p.1)
            (p.2.2.2.length / (K p.1 * 4 ^ s p.1))
            (groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1) p.2.2.2).getD
              (2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2)) false)
            ((valsAfter (K p.1 * 4 ^ s p.1)
            (p.2.2.2.length / (K p.1 * 4 ^ s p.1))
            (groupXor (r p.1) (K p.1 * 4 ^ s p.1) p.2.1) p.2.2.2).getD
              (2 * ((p.2.2.2.length % (K p.1 * 4 ^ s p.1)) / 2) + 1) false))
      Cslib.Crypto.AltProtocol.encPartyIn Turing.MultiTapeTM.encBool := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.beq hlast hparity
  have hvaluesLen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits.comp hvalues
  have hguard := Turing.MultiTapeTM.ComputableInPolyTime.unary_lt' hpos hvaluesLen
  have hresult := hguard.ite' heq
    (Turing.MultiTapeTM.ComputableInPolyTime.const false)
  simpa [itPhase] using hresult

/-- The phase is polynomial-time when `r`, `s`, `K` and `κ ↦ 4^(s κ)` are polynomial-time. -/
theorem isPoly_itPhase {r s K : ℕ → ℕ}
    (hr : Turing.MultiTapeTM.ComputableInPolyTime r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hs : Turing.MultiTapeTM.ComputableInPolyTime s
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hK : Turing.MultiTapeTM.ComputableInPolyTime K
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (h4 : Turing.MultiTapeTM.ComputableInPolyTime (fun κ => 4 ^ s κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary) :
    (Cslib.Crypto.KAAmp.itPhase r s K).IsPoly := by
  have hWidth : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => K κ * 4 ^ s κ) Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hK.prod h4)
  have hRounds : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => s κ * (K κ * 4 ^ s κ))
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_mul.comp (hs.prod hWidth)
  have hgroup := is_poly_it_phase_group_xor
  have hvals := is_poly_it_phase_vals_after
  unfold Cslib.Crypto.AltProtocol.IsPoly
  refine ⟨hRounds, Turing.MultiTapeTM.ComputableInPolyTime.const 0,
    Turing.MultiTapeTM.ComputableInPolyTime.const 0,
    is_poly_it_phase_msg_a hr hK h4 hgroup hvals,
    is_poly_it_phase_msg_b hr hK h4 hgroup hvals, ?_, ?_⟩
  · polytime [itPhase]
  · polytime [itPhase]

end Cslib.Crypto.KAAmp
