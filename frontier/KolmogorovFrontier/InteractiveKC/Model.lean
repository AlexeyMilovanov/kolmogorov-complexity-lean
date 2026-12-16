/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.Shared.InteractiveModel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode

/-!
# Monotonicity, framing and invariance of interactive Kolmogorov complexity

The clocked interaction of two universal descriptions is monotone in the budget: a run that
succeeds within budget `t` succeeds with the same result within every larger budget. Consequently
interactive Kolmogorov complexity `IK^t(π, x, y)` is antitone in `t`. A program pair consisting
of two framed descriptions followed by their inputs runs exactly as the corresponding pair of
descriptions, which gives the invariance bound `IK^t(π, x, y) ≤ |wA| + |wB| + c` with no time
overhead.

## Main results

* `Cslib.Kolmogorov.jointRunFor_mono`, `Cslib.Kolmogorov.interactiveRunFor_mono`: monotonicity in
  the budget.
* `Cslib.Kolmogorov.interactiveAt_anti`, `Cslib.Kolmogorov.interactive_anti`: `IK^t` is antitone
  in `t`.
* `Cslib.Kolmogorov.interactiveRunFor_delimit_eDesc_append`: framing identity.
* `Cslib.Kolmogorov.interactiveAt_le_of_jointRunFor`, `Cslib.Kolmogorov.exists_interactiveAt_le`:
  invariance with explicit overhead.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025).
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Kolmogorov

/-- One micro-step does not depend on a larger budget: if both parties have used at most `t`
steps and the step with budget `t` does not time out, then the configuration was not timed out,
both parties have still used at most `t` steps afterwards, and the step with any budget `t' ≥ t`
gives the same configuration. -/
theorem jointStep_step_budget {dA : PartyDesc} {xA : List ℕ} {dB : PartyDesc} {xB : List ℕ}
    {t t' : ℕ} (ht : t ≤ t') (c : JointCfg)
    (huA : c.alice.used ≤ t) (huB : c.bob.used ≤ t)
    (hno : (jointStep dA xA dB xB t c).timedOut = false) :
    c.timedOut = false ∧
      (jointStep dA xA dB xB t c).alice.used ≤ t ∧
      (jointStep dA xA dB xB t c).bob.used ≤ t ∧
      jointStep dA xA dB xB t' c = jointStep dA xA dB xB t c := by
  have hcto : c.timedOut = false := by
    cases h : c.timedOut
    · rfl
    · rw [jointStep_timedOut h] at hno; exact absurd h (by simp [hno])
  refine ⟨hcto, ?_⟩
  unfold jointStep at hno ⊢
  simp only [hcto, Bool.false_eq_true, ↓reduceIte] at hno ⊢
  cases ha : c.aliceActive <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hno ⊢
  · rcases hst : c.bob.cfg.state with _ | (_ | _ | _ | n) <;>
      simp only [hst] at hno ⊢
    · split_ifs <;> simp [huA, huB]
    · by_cases hu : c.bob.used = t
      · simp [hu] at hno
      · have hu' : c.bob.used ≠ t' := by omega
        simp [hu, hu']; omega
    · split_ifs <;> simp [huA, huB]
    · split_ifs <;> simp [huA, huB]
    · by_cases hu : c.bob.used = t
      · simp [hu] at hno
      · have hu' : c.bob.used ≠ t' := by omega
        simp [hu, hu']; omega
  · rcases hst : c.alice.cfg.state with _ | (_ | _ | _ | n) <;>
      simp only [hst] at hno ⊢
    · split_ifs <;> simp [huA, huB]
    · by_cases hu : c.alice.used = t
      · simp [hu] at hno
      · have hu' : c.alice.used ≠ t' := by omega
        simp [hu, hu']; omega
    · split_ifs <;> simp [huA, huB]
    · split_ifs <;> simp [huA, huB]
    · by_cases hu : c.alice.used = t
      · simp [hu] at hno
      · have hu' : c.alice.used ≠ t' := by omega
        simp [hu, hu']; omega

/-- Before a timeout, the iterates of the micro-step from the initial configuration do not depend
on a larger budget, and both parties have used at most `t` steps. -/
theorem jointStep_iterate_budget {dA : PartyDesc} {xA : List ℕ} {dB : PartyDesc}
    {xB : List ℕ} {t t' : ℕ} (ht : t ≤ t') : ∀ k : ℕ,
      ((jointStep dA xA dB xB t)^[k] (jointInit dA dB)).timedOut = false →
      ((jointStep dA xA dB xB t)^[k] (jointInit dA dB)).alice.used ≤ t ∧
      ((jointStep dA xA dB xB t)^[k] (jointInit dA dB)).bob.used ≤ t ∧
      (jointStep dA xA dB xB t')^[k] (jointInit dA dB) =
        (jointStep dA xA dB xB t)^[k] (jointInit dA dB)
  | 0, _ => by simp [jointInit]
  | k + 1, hno => by
      rw [Function.iterate_succ_apply'] at hno
      have hck_no : ((jointStep dA xA dB xB t)^[k] (jointInit dA dB)).timedOut = false := by
        cases h : ((jointStep dA xA dB xB t)^[k] (jointInit dA dB)).timedOut
        · rfl
        · rw [jointStep_timedOut h] at hno; exact absurd h (by simp [hno])
      obtain ⟨huA, huB, heq⟩ := jointStep_iterate_budget ht k hck_no
      obtain ⟨-, huA', huB', hstep⟩ := jointStep_step_budget ht _ huA huB hno
      simp only [Function.iterate_succ_apply', heq]
      exact ⟨huA', huB', hstep⟩

/-- Monotonicity of the clocked pair in the budget: a run that succeeds within budget `t`
succeeds with the same transcript and outputs within every budget `t' ≥ t`. -/
theorem jointRunFor_mono {dA : PartyDesc} {xA : List ℕ} {dB : PartyDesc} {xB : List ℕ}
    {t t' : ℕ} {o : Triple} (ht : t ≤ t')
    (h : jointRunFor dA xA dB xB t = some o) :
    jointRunFor dA xA dB xB t' = some o := by
  unfold jointRunFor at h ⊢
  dsimp only at h ⊢
  set c := (jointStep dA xA dB xB t)^[4 * t + 4] (jointInit dA dB)
  split_ifs at h with hc
  obtain ⟨hto, hA, hB⟩ := hc
  have hto' : c.timedOut = false := by simpa using hto
  have hA' : c.alice.cfg.state = none := Option.isNone_iff_eq_none.mp hA
  have hB' : c.bob.cfg.state = none := Option.isNone_iff_eq_none.mp hB
  obtain ⟨-, -, heq⟩ := jointStep_iterate_budget (dA := dA) (xA := xA) (dB := dB) (xB := xB) ht
    (4 * t + 4) hto'
  have hstay : ∀ m, (jointStep dA xA dB xB t')^[m] c = c := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, jointStep_both_halted hA' hB']
  have hsplit : 4 * t' + 4 = (4 * t' - 4 * t) + (4 * t + 4) := by omega
  have hfinal : (jointStep dA xA dB xB t')^[4 * t' + 4] (jointInit dA dB) = c := by
    rw [hsplit, Function.iterate_add_apply, heq, hstay]
  simp only [hfinal, hto, hA, hB, and_self, ↓reduceIte]
  exact h

/-- Monotonicity of program pairs in the budget. -/
theorem interactiveRunFor_mono {pA pB : List Bool} {t t' : ℕ} {o : Triple}
    (ht : t ≤ t') (h : interactiveRunFor pA pB t = some o) :
    interactiveRunFor pA pB t' = some o :=
  jointRunFor_mono ht h

/-- Interactive Kolmogorov complexity `IK^t(π, x, y)` is antitone in the budget `t`. -/
theorem interactiveAt_anti {t t' : ℕ} (ht : t ≤ t') (π x y : List Bool) :
    interactiveAt t' π x y ≤ interactiveAt t π x y := by
  unfold interactiveAt
  refine le_iInf fun pA => le_iInf fun pB => le_iInf fun h => ?_
  exact iInf_le_of_le pA (iInf_le_of_le pB (iInf_le _ (interactiveRunFor_mono ht h)))

/-- Interactive complexity with a time schedule is antitone in the schedule. -/
theorem interactive_anti {t t' : ℕ → ℕ} (ht : ∀ n, t n ≤ t' n) (π x y : List Bool) :
    interactive t' π x y ≤ interactive t π x y :=
  interactiveAt_anti (ht π.length) π x y

/-- Framing identity: the program pair `(⟨dA⟩ ++ wA, ⟨dB⟩ ++ wB)`, where `⟨d⟩` is the framed
encoding of a description, runs as the pair of descriptions `dA`, `dB` on the inputs `wA`,
`wB`. -/
theorem interactiveRunFor_delimit_eDesc_append
    (dA : PartyDesc) (wA : List Bool) (dB : PartyDesc) (wB : List Bool) (t : ℕ) :
    interactiveRunFor
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++ wA)
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++ wB) t =
    jointRunFor dA (wA.map Turing.MultiTapeTM.Universal.eBit)
      dB (wB.map Turing.MultiTapeTM.Universal.eBit) t := by
  simp only [interactiveRunFor, Turing.MultiTapeTM.Universal.decodeDesc_undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append]

/-- Invariance with explicit overhead: a successful run of the descriptions `dA`, `dB` on the
inputs `wA`, `wB` within budget `t` bounds `IK^t` of its result by
`2 |eDesc dA| + 1 + |wA| + 2 |eDesc dB| + 1 + |wB|`. -/
theorem interactiveAt_le_of_jointRunFor
    {dA : PartyDesc} {wA : List Bool} {dB : PartyDesc} {wB : List Bool}
    {t : ℕ} {π x y : List Bool}
    (h : jointRunFor dA (wA.map Turing.MultiTapeTM.Universal.eBit)
      dB (wB.map Turing.MultiTapeTM.Universal.eBit) t = some (π, x, y)) :
    interactiveAt t π x y ≤
      ((2 * (Turing.MultiTapeTM.Universal.eDesc dA).length + 1 + wA.length +
        2 * (Turing.MultiTapeTM.Universal.eDesc dB).length + 1 + wB.length : ℕ) : ℕ∞) := by
  refine interactiveAt_le_natCast_iff.mpr
    ⟨Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++ wA,
     Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++ wB, ?_, le_of_eq ?_⟩
  · rw [interactiveRunFor_delimit_eDesc_append]; exact h
  · simp only [List.length_append, Cslib.Encoding.length_delimit]; omega

/-- Invariance in existential form: for fixed descriptions `dA`, `dB` there is a constant `c`
with `IK^t(π, x, y) ≤ |wA| + |wB| + c` for every successful run on inputs `wA`, `wB`. -/
theorem exists_interactiveAt_le (dA dB : PartyDesc) :
    ∃ c : ℕ, ∀ (wA wB : List Bool) (t : ℕ) (π x y : List Bool),
      jointRunFor dA (wA.map Turing.MultiTapeTM.Universal.eBit)
        dB (wB.map Turing.MultiTapeTM.Universal.eBit) t = some (π, x, y) →
      interactiveAt t π x y ≤ ((wA.length + wB.length + c : ℕ) : ℕ∞) := by
  refine ⟨2 * (Turing.MultiTapeTM.Universal.eDesc dA).length + 1 +
    2 * (Turing.MultiTapeTM.Universal.eDesc dB).length + 1, fun wA wB t π x y h => ?_⟩
  refine (interactiveAt_le_of_jointRunFor h).trans (le_of_eq ?_)
  congr 1; omega

end Cslib.Kolmogorov
