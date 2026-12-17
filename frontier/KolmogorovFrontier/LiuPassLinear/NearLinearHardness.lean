/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.LiuPassLinear.RateOnePRG
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Kolmogorov.AverageCase
public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Crypto.Computational.OneWay.LiuPass
public import CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
-- Needs the private `pmf_norm` helper used by the threshold reduction.
import all CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
-- Needs the private `Nat.size_le_log_two_add_one` and `Nat.size_eq_log_two_add_one` lemmas.
import all CslibFrontier.Crypto.Computational.OneWay.LiuPass
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Computational.OneWay.LengthPreserving
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
-- Needs the private `tm_step` tactic used in the multi-tape machine constructions.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# One-way functions and mild average-case hardness of `K^t` for near-linear `t`

For the pad-dominant generator `fullGenS` every truncated output `(G z).take (|G z| - c)` is
printed by an explicit multi-tape machine from the program `(H, z)`, where the header `H` holds the
generator parameters, the block index `k` and `ℓ = ⌊log₂ |z|⌋`. The machine computes the short core
on work tapes, skips the framed header and the core seed on the input tape, streams the rest of the
seed to the output in one pass and then prints the cached core. It runs in `|z| + poly(|H|, L)`
steps, so a universal machine gives `K^t(y) ≤ n + 2 ⌊log₂ n⌋ + b` for every `t(m) ≥ m + m^β`
(`β > 0`), where `m = |y|`. The Liu–Pass threshold reduction then turns any heuristic for `K^t` into
a distinguisher for the generator. Hence one-way functions exist if and only if `K^t` is mildly
hard on average, for every `t(n) ≥ (1 + ε) n` and every `t(n) ≥ n + ⌈n / k⌉ + c₀`.

## Main definitions

* `Cslib.Crypto.WitnessHeader`, `Cslib.Crypto.eWitnessHeader`: the header of a witness program.
* `Cslib.Crypto.witnessCore`, `Cslib.Crypto.witnessOut`: the output printed from `(H, z)`.
* `Turing.MultiTapeTM.copyRestOn`, `Turing.MultiTapeTM.skipCounted`: streaming suffix copy and
  counted input-head advance.
* `Cslib.Crypto.NearLinearWitness`: the witness bound at the budget `m + ⌈m / k⌉ + c₀`.

## Main results

* `Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInTimeAndSpace_enc`: a machine running in
  time `T a` gives `K^t(F a) ≤ |enc a| + c` for every `t ≥ T a`.
* `Cslib.Crypto.exists_computableInTimeAndSpace_witnessOut`: the witness machine runs in time
  `|z| + C · hsize(H)^e`.
* `Cslib.Crypto.OneWay.exists_condEPPRG_timeBoundedNat_take_le`: a conditional entropy-preserving
  generator whose truncated outputs have `K^t ≤ n + 2 ⌊log₂ n⌋ + b` for `t(m) ≥ m + m^β`.
* `Cslib.Crypto.OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_add_rpow_le`,
  `Cslib.Crypto.OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear`: one-way functions
  make `K^t` mildly hard on average for `t(n) ≥ n + n^β` and for `t(n) ≥ (1 + ε) n`.
* `Cslib.Crypto.exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverage_timeBoundedNat`,
  `Cslib.Crypto.exists_oneWay_iff_forall_linear_mildlyHardOnAverageToApprox_timeBoundedNat`:
  the near-linear equivalences.

## References

* Y. Liu and R. Pass, *On One-way Functions and Kolmogorov Complexity*, arXiv:2009.11514v1
  (ECCC TR20-052, revision 2), Theorem 3.1, Section 3.1 and Appendix A.
-/

public section

open Turing.MultiTapeTM

/-! ### The witness header and the witness output -/

namespace Cslib.Crypto

open Probability Probability.PMF BitString Filter
open scoped NNReal ENNReal

/-- Header carried by the witness program for a truncated `fullGenS` output: fixed numeric
parameters `(d, γ_core, γ, c)` are encoded in unary (`encUnary`), while the block index `k` and
log-seed-length `ℓ` are encoded in binary (`Cslib.Encoding.encNat`). -/
structure WitnessHeader where
  /-- The hash-gap parameter `d`. -/
  d : ℕ
  /-- The stretch parameter `γ_core`. -/
  γ_core : ℕ
  /-- The stretch parameter `γ`. -/
  γ : ℕ
  /-- The block index `k`. -/
  k : ℕ
  /-- The log-length `ℓ` of the seed. -/
  ℓ : ℕ
  /-- The number `c` of truncated output bits. -/
  c : ℕ

/-- Encoding of `WitnessHeader`: `d`, `γ_core`, `γ`, `c` in unary, `k` and `ℓ` in binary. -/
enc_structure eWitnessHeader : WitnessHeader where
  d : encUnary,
  γ_core : encUnary,
  γ : encUnary,
  k : Cslib.Encoding.encNat,
  ℓ : Cslib.Encoding.encNat,
  c : encUnary

/-- Upper bound on the decoded value of all header fields and core seed length, positive on every
header. -/
def WitnessHeader.hsize (imgLen : ℕ → ℕ) (H : WitnessHeader) : ℕ :=
  (eWitnessHeader H).length + H.k + H.ℓ + roCoreSeedLen imgLen H.d H.γ_core H.k + 1

/-- The truncated core: the core block on the first `L = roCoreSeedLen imgLen H.d H.γ_core H.k`
seed bits, with its last `H.c` bits removed. -/
def witnessCore (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (H : WitnessHeader) (z : List Bool) : List Bool :=
  let L := roCoreSeedLen imgLen H.d H.γ_core H.k
  let core := coreOut g imgLen H.d H.γ_core H.γ H.k H.ℓ (z.take L)
  core.take (core.length - H.c)

/-- The output printed from the witness program `(H, z)`: the seed without its core prefix,
followed by the truncated core. -/
def witnessOut (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (H : WitnessHeader) (z : List Bool) : List Bool :=
  z.drop (roCoreSeedLen imgLen H.d H.γ_core H.k) ++ witnessCore g imgLen H z

/-- The unary field `c` is bounded by the encoded header: `H.c ≤ |eWitnessHeader H|`. -/
theorem WitnessHeader.c_le_length_eWitnessHeader (H : WitnessHeader) :
    H.c ≤ (eWitnessHeader H).length := by
  simpa using eWitnessHeader_c_length_le H

/-- The header budget is positive: `1 ≤ H.hsize imgLen`. -/
theorem WitnessHeader.one_le_hsize (imgLen : ℕ → ℕ) (H : WitnessHeader) :
    1 ≤ H.hsize imgLen := by
  unfold WitnessHeader.hsize; omega

/-- Exact length of the witness program:
`|(H, z)| = |z| + 4 d + 4 γ_core + 4 γ + 4 size k + 4 size ℓ + 2 c + 11`. -/
theorem length_encProd_eWitnessHeader (H : WitnessHeader) (z : List Bool) :
    (encProd eWitnessHeader encBits (H, z)).length =
      z.length + 4 * H.d + 4 * H.γ_core + 4 * H.γ + 4 * H.k.size + 4 * H.ℓ.size + 2 * H.c +
        11 := by
  simp [eWitnessHeader_apply, eWitnessHeaderFields, ← Nat.size_eq_bits_len]
  omega

/-- Removing `c ≤ L + γ ⌊log₂ n⌋` bits from the end of `fullGenS σ g imgLen d γ_core γ z` gives the
witness output of the header `⟨d, γ_core, γ, k, ⌊log₂ |z|⌋, c⟩`, where `k` is the block index of
`|z|`, provided the core seed fits and `2 d ⌊log₂ k⌋ ≤ k`. -/
theorem fullGenS_take_eq_witnessOut (σ : ℕ → ℕ) (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ c : ℕ) (z : List Bool)
    (hL : roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) ≤ z.length)
    (hk : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ z.length)) ≤
      GeneratorReindex.parameter σ z.length)
    (hc : c ≤ roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) +
      γ * Nat.log 2 z.length) :
    let Gz := fullGenS σ g imgLen d γ_core γ z
    Gz.take (Gz.length - c) =
      witnessOut g imgLen
        ⟨d, γ_core, γ, GeneratorReindex.parameter σ z.length, Nat.log 2 z.length, c⟩ z := by
  let k := GeneratorReindex.parameter σ z.length
  let L := roCoreSeedLen imgLen d γ_core k
  let core := coreOut g imgLen d γ_core γ k (Nat.log 2 z.length) (z.take L)
  have hL' : L ≤ z.length := by simpa [k, L] using hL
  have hcoreLen : core.length = L + γ * Nat.log 2 z.length := by
    dsimp only [core]
    apply length_coreOut
    · exact hk
    · change L ≤ (z.take L).length
      rw [List.length_take, Nat.min_eq_left hL']
  have hcCore : c ≤ core.length := by
    rw [hcoreLen]
    exact hc
  have hfull : fullGenS σ g imgLen d γ_core γ z = z.drop L ++ core := by
    rw [fullGenS_eq_rawGenS σ g imgLen d γ_core γ z hL hk]
    rfl
  have hindex : z.length + γ * Nat.log 2 z.length - c =
      (z.drop L).length + (core.length - c) := by
    simp only [List.length_drop]
    rw [hcoreLen]
    omega
  change (fullGenS σ g imgLen d γ_core γ z).take
      ((fullGenS σ g imgLen d γ_core γ z).length - c) =
    z.drop L ++ core.take (core.length - c)
  rw [length_fullGenS, hfull, hindex, List.take_append]
  rw [List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

end Cslib.Crypto

/-! ### Clock-preserving universal simulation -/

namespace Cslib.Kolmogorov

/-- If `F` is computed by a multi-tape machine on inputs encoded by `enc` within time `T a`, then
for some constant `c`, every `a` and every `t ≥ T a`, `K^t(F a) ≤ |enc a| + c`. -/
theorem exists_timeBoundedAt_le_of_computableInTimeAndSpace_enc
    {α : Type} {enc : α ↪ List Bool} {F : α → List Bool} {T S : α → ℕ}
    (hF : Turing.MultiTapeTM.ComputableInTimeAndSpace F enc encBits T S) :
    ∃ c : ℕ, ∀ (a : α) {t : ℕ}, T a ≤ t →
      timeBoundedAt t (F a) ≤ (((enc a).length + c : ℕ) : ℕ∞) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hF
  obtain ⟨c, hc⟩ :=
    DescriptionMethod.exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨c, fun a {t} ht => (timeBoundedAt_anti ht).trans ((hc _ _).trans ?_)⟩
  have h1 :=
    DescriptionMethod.etimeBoundedComplexity_ofMultiTapeTM_le (htm a).2.1 (htm a).1
  simpa [Nat.cast_add] using add_le_add_right h1 (c : ℕ∞)

end Cslib.Kolmogorov

/-! ### Two input-tape combinators -/

namespace Turing.MultiTapeTM

/-- The one-tape `rewindWork` machine visits at most `p + 2` cells: its head stays within
`[-1, p]`. -/
private theorem space_rewindWork_le {Symbol : Type*} {input : List Symbol}
    (write : Option (Option Symbol)) (ip : Fin (input.length + 2)) (t : ℤ → Option Symbol)
    (out : List Symbol) {w : List Symbol} (hw : t = tapeOfList w) {p : ℕ} (hp : p ≤ w.length)
    (n : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic (rewindWork Symbol write)
        ⟨some (rewindWork Symbol write).q₀, ip, fun _ => t, fun _ => (p : ℤ), out⟩ n).space ≤
      p + 2 := by
  rw [MultiTapeNTM.RunPath.space, Fin.sum_univ_one]
  refine (spaceUsedByTape_le_card _ (S := .Icc (-1) (p : ℤ)) fun m _ => ?_).trans ?_
  · exact Finset.mem_Icc.2 (workTapePos_runFrom_rewindWork write ip t out hw hp m)
  · rw [Int.card_Icc]; omega

/-- One-state machine without work tapes that copies the input from the current head position to
the output, one symbol per step, and halts at the right end of the input. -/
noncomputable def copyRestTM (Symbol : Type*) : MultiTapeTM 0 Symbol Unit :=
  MultiTapeTM.ofTr () fun _ inp _ =>
    match inp with
    | some b => { inputTape := 1, workTapes := Fin.elim0, output := some b, state := some () }
    | none => { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

/-- `copyRestTM` lifted to `k` untouched work tapes. -/
noncomputable def copyRestOn (k : ℕ) (Symbol : Type*) : MultiTapeTM k Symbol Unit :=
  (copyRestTM Symbol).extendTapes (noTapes k)

/-- The tapeless machine scans the suffix beginning at `p₀` and halts just past the input. -/
private theorem transformsTapesAt_copyRestOn_runFrom {Symbol : Type*} (x : List Symbol)
    (p₀ : ℕ) (out : List Symbol) (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≤ x.length + 1) :
    (copyRestTM Symbol).runFrom
      (⟨some (), ⟨p₀, by omega⟩, nofun, nofun, out⟩ : Cfg 0 Symbol Unit x)
      (x.length + 2 - p₀) =
    (⟨none, ⟨x.length + 1, by omega⟩, nofun, nofun, out ++ x.drop (p₀ - 1)⟩ :
      Cfg 0 Symbol Unit x) := by
  have hmain : ∀ n (p : Fin (x.length + 2)) out,
      x.length + 1 - p.val = n → 1 ≤ p.val → p.val ≤ x.length + 1 →
      (copyRestTM Symbol).runFrom
        (⟨some (), p, nofun, nofun, out⟩ : Cfg 0 Symbol Unit x)
        (x.length + 2 - p.val) =
      (⟨none, ⟨x.length + 1, by omega⟩, nofun, nofun, out ++ x.drop (p.val - 1)⟩ :
        Cfg 0 Symbol Unit x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p out hrem hp₀ hp₀'
      cases n with
      | zero =>
        have hp₀end : p.val = x.length + 1 := by omega
        let cfg : Cfg 0 Symbol Unit x :=
          ⟨some (), p, nofun, nofun, out⟩
        have hsym : cfg.inputSymbol = none :=
          inputSymbol_eq_none_of_boundary (Or.inr (by simp [cfg, hp₀end]))
        have hstep : (copyRestTM Symbol).step cfg =
            ⟨none, ⟨x.length + 1, by omega⟩, nofun, nofun, out⟩ := by
          rw [step_of_state rfl, hsym]
          simp only [copyRestTM, tr_ofTr]
          apply Cfg.ext_zero_tapes
          · simp [Action.apply]
          · apply Fin.ext
            simpa [Action.apply, moveInputPos_zero] using hp₀end
          · simp [Action.apply, cfg]
        have hdrop : x.drop (p.val - 1) = [] := by rw [hp₀end]; simp
        rw [show x.length + 2 - p.val = 1 by omega]
        simpa [runFrom, cfg, hp₀end, hdrop] using hstep
      | succ m =>
        have hp₀le : p.val ≤ x.length := by omega
        let cfg : Cfg 0 Symbol Unit x :=
          ⟨some (), p, nofun, nofun, out⟩
        let nextHead : Fin (x.length + 2) := ⟨p.val + 1, by omega⟩
        let nextCfg : Cfg 0 Symbol Unit x :=
          ⟨some (), nextHead, nofun, nofun, out ++ [x[p.val - 1]]⟩
        have hsym : cfg.inputSymbol = some x[p.val - 1] :=
          inputSymbolInner (p.val - 1) (by simp [cfg]; omega) (by omega)
        have hpNotEnd : p.val ≠ x.length + 1 := by omega
        have hstep : (copyRestTM Symbol).step cfg = nextCfg := by
          rw [step_of_state rfl, hsym]
          simp only [copyRestTM, tr_ofTr]
          apply Cfg.ext_zero_tapes
          · rfl
          · change moveInputPos p 1 = nextHead
            exact moveInputPos_pos_of_ne_right p hpNotEnd
          · rfl
        have hrem' : x.length + 1 - nextHead.val = m := by
          dsimp [nextHead]
          omega
        have hp₀next : 1 ≤ nextHead.val := by dsimp [nextHead]; omega
        have hp₀'next : nextHead.val ≤ x.length + 1 := by dsimp [nextHead]; omega
        have hrun := ih m (by omega) nextHead (out ++ [x[p.val - 1]])
          hrem' hp₀next hp₀'next
        have htime : x.length + 2 - nextHead.val = m + 1 := by omega
        have hrun' : (copyRestTM Symbol).runFrom nextCfg (m + 1) =
            ⟨none, ⟨x.length + 1, by omega⟩, nofun, nofun,
              (out ++ [x[p.val - 1]]) ++ x.drop p.val⟩ := by
          simpa [nextCfg, nextHead, htime] using hrun
        have hdrop : x.drop (p.val - 1) = x[p.val - 1] :: x.drop p.val := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ p.val)] using
            (List.drop_eq_getElem_cons (i := p.val - 1) (by omega : p.val - 1 < x.length))
        rw [show x.length + 2 - p.val = (m + 1) + 1 by omega,
          runFrom, Function.iterate_succ_apply, hstep, ← runFrom, hrun']
        apply Cfg.ext_zero_tapes
        · rfl
        · rfl
        · simp [hdrop, List.append_assoc]
  exact hmain (x.length + 1 - p₀) ⟨p₀, by omega⟩ out rfl hp₀ hp₀'

/-- From input-head position `p₀` (`1 ≤ p₀ ≤ |x| + 1`), `copyRestOn` emits `x.drop (p₀ - 1)`,
moves the head to `|x| + 1` and leaves the work tapes unchanged, in time `|x| + 2 - p₀` and space
`k`. -/
theorem transformsTapesAt_copyRestOn {k : ℕ} {Symbol : Type*} (x : List Symbol)
    (ws₀ : Fin k → List Symbol) (p₀ : ℕ) (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≤ x.length + 1) :
    TransformsTapesAt (copyRestOn k Symbol)
      (fun input p ws => input = x ∧ p.val = p₀ ∧ ws = ws₀)
      (fun input _ _ p' ws' e =>
        input = x ∧ p'.val = x.length + 1 ∧ ws' = ws₀ ∧ e = x.drop (p₀ - 1))
      (x.length + 2 - p₀) k := by
  intro input p ws out hP
  rcases hP with ⟨hin, hp, hws⟩
  subst input
  subst ws
  have hpfin : p = ⟨p₀, by omega⟩ := Fin.ext hp
  rw [hpfin]
  let cfg : Cfg k Symbol Unit x := wordsCfgAt x ⟨p₀, by omega⟩ (some ()) ws₀ out
  have hcfg : noTapesCfg cfg =
      (⟨some (), ⟨p₀, by omega⟩, nofun, nofun, out⟩ : Cfg 0 Symbol Unit x) := by
    apply Cfg.ext rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl
  have hrun : (copyRestOn k Symbol).runFrom cfg (x.length + 2 - p₀) =
      wordsCfgAt x ⟨x.length + 1, by omega⟩ none ws₀ (out ++ x.drop (p₀ - 1)) := by
    change ((copyRestTM Symbol).extendTapes (noTapes k)).runFrom cfg _ = _
    rw [runFrom_noTapes, hcfg]
    rw [transformsTapesAt_copyRestOn_runFrom x p₀ out hp₀ hp₀']
    rfl
  refine ⟨⟨x.length + 1, by omega⟩, ws₀, x.drop (p₀ - 1), ?_,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · simpa [copyRestOn, extendTapes_q₀] using hrun
  · exact space_noTapes_le (copyRestTM Symbol) cfg _

/-- One-state machine with one work tape that advances the input head and the work head together
while the work tape reads `true`, and halts on the first other symbol. -/
noncomputable def skipCountedOne : MultiTapeTM 1 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ work =>
    match work 0 with
    | some true =>
        { inputTape := 1, workTapes := fun _ => (none, 1), output := none, state := some () }
    | _ =>
        { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

/-- Advance the input head by the unary count `L` written on work tape `i`, then rewind tape
`i`. -/
noncomputable def skipCounted {k : ℕ} (i : Fin k) :
    MultiTapeTM k Bool (Unit ⊕ RewindWorkState) :=
  (skipCountedOne.seq (rewindWork Bool)).extendTapes (tapeEmb i)

/-- The scan advances the input head through each true symbol, including input-head saturation. -/
private theorem skipCountedOne_runFrom_eq_of_le (x : List Bool)
    (p₀ L : ℕ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≤ x.length + 1) (out : List Bool) :
    ∀ j ≤ L,
      skipCountedOne.runFrom
          (wordsCfgAt x ⟨p₀, by omega⟩ (some ()) (fun _ => List.replicate L true) out) j =
        ⟨some (), ⟨min (x.length + 1) (p₀ + j), by omega⟩,
          fun _ => tapeOfList (List.replicate L true), fun _ => (j : ℤ), out⟩ := by
  intro j hj
  induction j with
  | zero =>
      simp [runFrom, wordsCfgAt, Nat.min_eq_right hp₀']
  | succ j ih =>
      have hj' : j < L := by omega
      have hbit : tapeOfList (List.replicate L true) (j : ℤ) = some true := by
        rw [show (j : ℤ) = ((j : ℕ) : ℤ) from rfl, tapeOfList_ofNat]
        simp [hj']
      let p : Fin (x.length + 2) := ⟨min (x.length + 1) (p₀ + j), by omega⟩
      let p' : Fin (x.length + 2) := ⟨min (x.length + 1) (p₀ + (j + 1)), by omega⟩
      have hmove : moveInputPos p SignType.pos = p' := by
        by_cases hlt : p₀ + j < x.length + 1
        · have hp : p.val = p₀ + j := by simp [p, Nat.min_eq_right (Nat.le_of_lt hlt)]
          have hne : p.val ≠ x.length + 1 := by omega
          rw [moveInputPos_pos_of_ne_right p hne]
          apply Fin.ext
          have hnext : p₀ + (j + 1) ≤ x.length + 1 := by omega
          simp [p', hp, Nat.min_eq_right hnext]
          omega
        · have hp : p.val = x.length + 1 := by simp [p]; omega
          have hp' : p = ⟨x.length + 1, by omega⟩ := Fin.ext hp
          have hRB : moveInputPos
              (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) (1 : SignType) =
              ⟨x.length + 1, by omega⟩ := by
            exact moveInputPos_rightBoundary (n := x.length)
          have htarget : p' = ⟨x.length + 1, by omega⟩ := by
            apply Fin.ext
            simp [p']
            omega
          simp [hp', htarget, hRB]
      rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by omega)]
      rw [step_of_state rfl]
      tm_step [skipCountedOne, hbit, hmove, wordsCfgAt]

/-- The counted scan terminates after `L + 1` steps and uses at most `L + 2` space. -/
private theorem skipCountedOne_run_termination_and_space (x : List Bool)
    (p₀ L : ℕ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≤ x.length + 1) (out : List Bool) :
    let cfg₀ : Cfg 1 Bool Unit x :=
      wordsCfgAt x ⟨p₀, by omega⟩ (some ()) (fun _ => List.replicate L true) out
    skipCountedOne.runFrom cfg₀ (L + 1) =
        ⟨none, ⟨min (x.length + 1) (p₀ + L), by omega⟩,
          fun _ => tapeOfList (List.replicate L true), fun _ => (L : ℤ), out⟩ ∧
      (MultiTapeNTM.RunPath.ofDeterministic skipCountedOne cfg₀ (L + 1)).space ≤ L + 2 := by
  let pL : Fin (x.length + 2) := ⟨min (x.length + 1) (p₀ + L), by omega⟩
  let cfg₀ : Cfg 1 Bool Unit x :=
    wordsCfgAt x ⟨p₀, by omega⟩ (some ()) (fun _ => List.replicate L true) out
  have hprefix := skipCountedOne_runFrom_eq_of_le x p₀ L hp₀ hp₀' out L le_rfl
  simp only [wordsCfgAt] at hprefix
  have hblank : tapeOfList (List.replicate L true) (L : ℤ) = none := by
    rw [show (L : ℤ) = ((L : ℕ) : ℤ) from rfl, tapeOfList_ofNat]
    simp
  have hrun : skipCountedOne.runFrom cfg₀ (L + 1) =
      ⟨none, pL, fun _ => tapeOfList (List.replicate L true), fun _ => (L : ℤ), out⟩ := by
    dsimp [cfg₀, wordsCfgAt]
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, hprefix]
    rw [step_of_state rfl]
    tm_step [skipCountedOne, hblank, pL]
  have hspace :
      (MultiTapeNTM.RunPath.ofDeterministic skipCountedOne cfg₀ (L + 1)).space ≤ L + 2 := by
    rw [MultiTapeNTM.RunPath.space, Fin.sum_univ_one]
    refine (spaceUsedByTape_le_card cfg₀ (S := Finset.Icc 0 (L : ℤ)) ?_).trans ?_
    · intro m hm
      have hmem : (skipCountedOne.runFrom cfg₀ m).workTapePos 0 ∈
          Finset.Icc 0 (L : ℤ) := by
        by_cases hmL : m ≤ L
        · have h := skipCountedOne_runFrom_eq_of_le x p₀ L hp₀ hp₀' out m hmL
          simpa only [wordsCfgAt] using (show (skipCountedOne.runFrom cfg₀ m).workTapePos 0 ∈
            Finset.Icc 0 (L : ℤ) from by rw [h]; simp; omega)
        · have hmEq : m = L + 1 := by omega
          rw [hmEq, hrun]
          simp [Finset.mem_Icc]
      exact hmem
    · rw [Int.card_Icc]
      omega
  exact ⟨by simpa [pL] using hrun, hspace⟩

/-- The counted scan followed by rewind transforms tapes with linear time and space bounds. -/
private theorem skipCountedOne_seq_rewind_transforms (x : List Bool)
    (p₀ L : ℕ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≤ x.length + 1) :
    TransformsTapesAt (skipCountedOne.seq (rewindWork Bool))
      (fun input p ws => input = x ∧ p.val = p₀ ∧ ws = fun _ => List.replicate L true)
      (fun input _ _ p' ws' e => input = x ∧
        p'.val = min (x.length + 1) (p₀ + L) ∧
        ws' = (fun _ => List.replicate L true) ∧ e = [])
      (2 * L + 3) (2 * L + 4) := by
  intro input p ws out hP
  rcases hP with ⟨hin, hp, hws⟩
  subst input
  subst ws
  have hpFin : p = ⟨p₀, by omega⟩ := Fin.ext hp
  rw [hpFin]
  let pL : Fin (x.length + 2) := ⟨min (x.length + 1) (p₀ + L), by omega⟩
  let word : List Bool := List.replicate L true
  let cfg₀ : Cfg 1 Bool Unit x :=
    wordsCfgAt x ⟨p₀, by omega⟩ (some skipCountedOne.q₀) (fun _ => word) out
  let mid : Cfg 1 Bool Unit x :=
    ⟨none, pL, fun _ => tapeOfList word, fun _ => (L : ℤ), out⟩
  let fin : Cfg 1 Bool RewindWorkState x :=
    ⟨none, pL, fun _ => tapeOfList word, fun _ => 0, out⟩
  have hscan0 := skipCountedOne_run_termination_and_space
    x p₀ L hp₀ hp₀' out
  have hscan : skipCountedOne.runFrom cfg₀ (L + 1) = mid := by
    simpa [cfg₀, mid, word, skipCountedOne, wordsCfgAt, pL] using hscan0.1
  have hmid : mid.Halted := by simp [mid, Cfg.Halted]
  have hrewind :
      (rewindWork Bool).runFrom (mid.withState (some (rewindWork Bool).q₀)) (L + 2) = fin := by
    change (rewindWork Bool).runFrom
      ⟨some (rewindWork Bool).q₀, pL, fun _ => tapeOfList word, fun _ => (L : ℤ), out⟩
      (L + 2) = fin
    exact runFrom_rewindWork_none (Symbol := Bool) pL (tapeOfList word) out rfl
      (p := L) (by simp [word])
  have hfin : fin.Halted := by simp [fin, Cfg.Halted]
  have hstart :
      wordsCfgAt (k := 1) (Symbol := Bool) (State := Unit ⊕ RewindWorkState)
          x ⟨p₀, by omega⟩ (some (skipCountedOne.seq (rewindWork Bool)).q₀)
          (fun _ => word) out =
        (wordsCfgAt (k := 1) (Symbol := Bool) (State := Unit)
          x ⟨p₀, by omega⟩ (some skipCountedOne.q₀) (fun _ => word) out).mapState
          (handOver (rewindWork Bool).q₀) := rfl
  have hrun := runFrom_seq hscan hmid hrewind hfin
  have hspaceRewind :
      (MultiTapeNTM.RunPath.ofDeterministic (rewindWork Bool)
        (mid.withState (some (rewindWork Bool).q₀)) (L + 2)).space ≤ L + 2 := by
    change (MultiTapeNTM.RunPath.ofDeterministic (rewindWork Bool)
      ⟨some (rewindWork Bool).q₀, pL, fun _ => tapeOfList word, fun _ => (L : ℤ), out⟩
      (L + 2)).space ≤ L + 2
    exact space_rewindWork_le (Symbol := Bool) none pL (tapeOfList word) out
      (w := word) rfl (p := L) (by simp [word]) (L + 2)
  have hrewindHalt :
      ((rewindWork Bool).runFrom (mid.withState (some (rewindWork Bool).q₀)) (L + 2)).Halted := by
    simpa [hrewind] using hfin
  have hspace := space_seq_le hscan hmid hrewindHalt
  have htotalSpace :
      (MultiTapeNTM.RunPath.ofDeterministic (skipCountedOne.seq (rewindWork Bool))
        (Cfg.mapState (handOver (rewindWork Bool).q₀) cfg₀) ((L + 1) + (L + 2))).space ≤
        2 * L + 4 := by
    calc
      _ ≤ (MultiTapeNTM.RunPath.ofDeterministic skipCountedOne cfg₀ (L + 1)).space +
          (MultiTapeNTM.RunPath.ofDeterministic (rewindWork Bool)
            (mid.withState (some (rewindWork Bool).q₀)) (L + 2)).space := hspace
      _ ≤ (L + 2) + (L + 2) := Nat.add_le_add hscan0.2 hspaceRewind
      _ = 2 * L + 4 := by omega
  have htime : (L + 1) + (L + 2) = 2 * L + 3 := by omega
  refine ⟨pL, fun _ => word, [], ?_, ?_, ?_⟩
  · rw [hstart, ← htime, hrun]
    simp [Cfg.mapState, fin, wordsCfgAt, word]
  · refine ⟨rfl, ?_, rfl, rfl⟩
    simp [pL]
  · rw [← htime, hstart]
    simpa [cfg₀, wordsCfgAt, skipCountedOne, word] using htotalSpace

/-- If work tape `i` holds `true^L`, then from input-head position `p₀` (`1 ≤ p₀ ≤ |x| + 1`)
`skipCounted i` moves the input head to `min (|x| + 1) (p₀ + L)`, restores the work tapes and emits
nothing, in time `2 L + 3` and space `2 L + 4 + (k - 1)`. -/
theorem transformsTapesAt_skipCounted {k : ℕ} (i : Fin k) (x : List Bool)
    (ws₀ : Fin k → List Bool) (p₀ L : ℕ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≤ x.length + 1) (hws : ws₀ i = List.replicate L true) :
    TransformsTapesAt (skipCounted i)
      (fun input p ws => input = x ∧ p.val = p₀ ∧ ws = ws₀)
      (fun input _ _ p' ws' e =>
        input = x ∧ p'.val = min (x.length + 1) (p₀ + L) ∧ ws' = ws₀ ∧ e = [])
      (2 * L + 3) (2 * L + 4 + (k - 1)) := by
  have hOne := skipCountedOne_seq_rewind_transforms x p₀ L hp₀ hp₀'
  have hLift := TransformsTapesAt.tapeEmb hOne i
  have hLift' : TransformsTapesAt ((skipCountedOne.seq (rewindWork Bool)).extendTapes (tapeEmb i))
      (fun input p ws => input = x ∧ p.val = p₀ ∧ ws = ws₀)
      (fun input _ _ p' ws' e => input = x ∧
        p'.val = min (x.length + 1) (p₀ + L) ∧ ws' = ws₀ ∧ e = [])
      (2 * L + 3) (2 * L + 4 + (k - 1)) := by
    apply hLift.imp
    · intro input p ws ⟨hin, hp, hws₀⟩
      subst ws
      refine ⟨hin, hp, ?_⟩
      funext j
      simp [hws]
    · intro input p ws p' ws' e hP hQ
      rcases hQ with ⟨v, ⟨hin, hp', hv, he⟩, hws'⟩
      have hv0 : v 0 = List.replicate L true := by rw [hv]
      have hupdate : Function.update ws₀ i (List.replicate L true) = ws₀ := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [hws]
        · simp [hj]
      have hwsFinal : ws' = ws₀ := by
        calc
          ws' = Function.update ws i (v 0) := hws'
          _ = Function.update ws₀ i (List.replicate L true) := by rw [hP.2.2, hv0]
          _ = ws₀ := hupdate
      exact ⟨hin, hp', hwsFinal, he⟩
    · rfl
    · rfl
  simpa [skipCounted] using hLift'

end Turing.MultiTapeTM

/-! ### The witness machine -/

namespace Cslib.Crypto

open Probability Probability.PMF BitString Filter
open scoped NNReal ENNReal

/-- The core seed length is computable in `O` with a polynomial in the header budget. -/
private theorem witnessCore_seedLen_computableInO {imgLen : ℕ → ℕ}
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ∃ e : ℕ, 1 ≤ e ∧
      ComputableInOWithOutput (fun H : WitnessHeader => roCoreSeedLen imgLen H.d H.γ_core H.k)
        eWitnessHeader encUnary (fun H => (H.hsize imgLen) ^ e)
        (fun H => (H.hsize imgLen) ^ e) := by
  let B : WitnessHeader → ℕ := fun H => H.hsize imgLen
  have hBpos (H : WitnessHeader) : 1 ≤ B H := by
    simpa [B] using WitnessHeader.one_le_hsize imgLen H
  have hHeaderLen (H : WitnessHeader) : (eWitnessHeader H).length ≤ B H := by
    simp only [B, WitnessHeader.hsize]
    omega
  have hkLe (H : WitnessHeader) : H.k ≤ B H := by
    simp only [B, WitnessHeader.hsize]
    omega
  have hKHeader : ComputableInOWithOutput WitnessHeader.k eWitnessHeader encUnary
      (fun H => (eWitnessHeader H).length + H.k) fun H => (eWitnessHeader H).length + H.k := by
    exact ComputableInOWithOutput.natToUnary.comp eWitnessHeader_k_inO
  have hTriple0 := eWitnessHeader_d_inO.prod
    (eWitnessHeader_γ_core_inO.prod hKHeader)
  have hTriple : ComputableInOWithOutput (fun H : WitnessHeader => (H.d, (H.γ_core, H.k)))
      eWitnessHeader (encProd encUnary (encProd encUnary encUnary)) B B := by
    refine hTriple0.mono 4 ?_ ?_
    · intro H
      have h := hHeaderLen H
      have hk := hkLe H
      omega
    · intro H
      have h := hHeaderLen H
      have hk := hkLe H
      omega
  obtain ⟨cTriple, hTripleLen⟩ := hTriple.length_le
  have hTripleEncoded : PolyBounded B
      (fun H => (encProd encUnary (encProd encUnary encUnary) (H.d, (H.γ_core, H.k))).length) :=
    PolyBounded.of_forall_le cTriple 1 (by simpa using hTripleLen)
  obtain ⟨seedT, seedS, hSeedTpoly, hSeedSpoly, hSeedO⟩ :=
    (computableInPolyTime_roCoreSeedLen himgLen).exists_computableInO
  have hSeedO0 := hSeedO.comp hTriple
  have hSeedTimePoly : PolyBounded B
      (fun H => B H + seedT (H.d, (H.γ_core, H.k))) := by
    exact PolyBounded.self.add (hSeedTpoly.comp hTripleEncoded)
  have hSeedSpacePoly : PolyBounded B
      (fun H => B H + seedS (H.d, (H.γ_core, H.k))) := by
    exact PolyBounded.self.add (hSeedSpoly.comp hTripleEncoded)
  obtain ⟨cSeedT, dSeedT, hSeedTbound⟩ := hSeedTimePoly.exists_le
  obtain ⟨cSeedS, dSeedS, hSeedSbound⟩ := hSeedSpacePoly.exists_le
  let e : ℕ := max dSeedT dSeedS + 1
  have he : 1 ≤ e := by dsimp [e]; omega
  have hSeedO' : ComputableInOWithOutput
      (fun H : WitnessHeader => roCoreSeedLen imgLen H.d H.γ_core H.k)
      eWitnessHeader encUnary (fun H => B H ^ e) fun H => B H ^ e := by
    refine hSeedO0.mono (max (cSeedT * 2 ^ dSeedT) (cSeedS * 2 ^ dSeedS)) ?_ ?_
    · intro H
      have hpow : B H ^ dSeedT ≤ B H ^ e := by
        apply Nat.pow_le_pow_right (by have := hBpos H; omega)
        dsimp [e]
        omega
      calc
        B H + seedT (H.d, (H.γ_core, H.k)) ≤ cSeedT * (B H + 1) ^ dSeedT :=
          hSeedTbound H
        _ ≤ cSeedT * (2 * B H) ^ dSeedT :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hBpos H; omega) _)
        _ = (cSeedT * 2 ^ dSeedT) * B H ^ dSeedT := by rw [Nat.mul_pow]; ring
        _ ≤ (cSeedT * 2 ^ dSeedT) * (B H ^ e + 1) :=
          Nat.mul_le_mul_left _ (hpow.trans (Nat.le_add_right _ _))
        _ ≤ max (cSeedT * 2 ^ dSeedT) (cSeedS * 2 ^ dSeedS) * (B H ^ e + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    · intro H
      have hpow : B H ^ dSeedS ≤ B H ^ e := by
        apply Nat.pow_le_pow_right (by have := hBpos H; omega)
        dsimp [e]
        omega
      calc
        B H + seedS (H.d, (H.γ_core, H.k)) ≤ cSeedS * (B H + 1) ^ dSeedS :=
          hSeedSbound H
        _ ≤ cSeedS * (2 * B H) ^ dSeedS :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hBpos H; omega) _)
        _ = (cSeedS * 2 ^ dSeedS) * B H ^ dSeedS := by rw [Nat.mul_pow]; ring
        _ ≤ (cSeedS * 2 ^ dSeedS) * (B H ^ e + 1) :=
          Nat.mul_le_mul_left _ (hpow.trans (Nat.le_add_right _ _))
        _ ≤ max (cSeedT * 2 ^ dSeedT) (cSeedS * 2 ^ dSeedS) * (B H ^ e + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  exact ⟨e, he, hSeedO'⟩

/-- A unary header field with a header-budget bound lifts to framed witness inputs. -/
private theorem computableInO_fst_of_header_bound {imgLen : ℕ → ℕ} {e : ℕ}
    (he : 1 ≤ e) {f : WitnessHeader → ℕ}
    (hf : ComputableInOWithOutput f eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen) :
    ComputableInOWithOutput (fun p : WitnessHeader × List Bool => f p.1)
      (encProd eWitnessHeader encBits) encUnary
      (fun p => (p.1.hsize imgLen) ^ e) fun p => (p.1.hsize imgLen) ^ e := by
  have hFrame : ComputableInOWithOutput (fun p : WitnessHeader × List Bool => p.1)
      (encProd eWitnessHeader encBits) eWitnessHeader
      (fun p => (eWitnessHeader p.1).length) fun p => (eWitnessHeader p.1).length :=
    ComputableInOWithOutput.fstAfterFrame eWitnessHeader encBits
  have h0 := hf.comp hFrame
  refine h0.mono 2 ?_ ?_ <;> intro p
  · have hpos := WitnessHeader.one_le_hsize imgLen p.1
    have hpow : p.1.hsize imgLen ≤ (p.1.hsize imgLen) ^ e := by
      calc
        p.1.hsize imgLen = (p.1.hsize imgLen) ^ 1 := by simp
        _ ≤ (p.1.hsize imgLen) ^ e := Nat.pow_le_pow_right (by omega) he
    have hlen : (eWitnessHeader p.1).length ≤ p.1.hsize imgLen := by
      simp only [WitnessHeader.hsize]
      omega
    change (eWitnessHeader p.1).length + p.1.hsize imgLen ≤
      2 * ((p.1.hsize imgLen) ^ e + 1)
    omega
  · have hpos := WitnessHeader.one_le_hsize imgLen p.1
    have hpow : p.1.hsize imgLen ≤ (p.1.hsize imgLen) ^ e := by
      calc
        p.1.hsize imgLen = (p.1.hsize imgLen) ^ 1 := by simp
        _ ≤ (p.1.hsize imgLen) ^ e := Nat.pow_le_pow_right (by omega) he
    have hlen : (eWitnessHeader p.1).length ≤ p.1.hsize imgLen := by
      simp only [WitnessHeader.hsize]
      omega
    change (eWitnessHeader p.1).length + p.1.hsize imgLen ≤
      2 * ((p.1.hsize imgLen) ^ e + 1)
    omega

/-- The core arguments and truncation count are computable from a framed header and seed. -/
private theorem witnessCoreArgs_computableInO {imgLen : ℕ → ℕ} {e : ℕ}
    (he : 1 ≤ e)
    (hL : ComputableInOWithOutput (fun H : WitnessHeader => roCoreSeedLen imgLen H.d H.γ_core H.k)
      eWitnessHeader encUnary (fun H => (H.hsize imgLen) ^ e)
      (fun H => (H.hsize imgLen) ^ e)) :
    ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool =>
        (CoreArgs.mk p.1.d p.1.γ_core p.1.γ p.1.k p.1.ℓ
          (p.2.take (roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k)), p.1.c))
      (encProd eWitnessHeader encBits) (encProd eCoreArgs encUnary)
      (fun p => (p.1.hsize imgLen) ^ e) (fun p => (p.1.hsize imgLen) ^ e) := by
  have hDHeader : ComputableInOWithOutput WitnessHeader.d eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen := by
    refine eWitnessHeader_d_inO.mono 1 ?_ ?_
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have hγCoreHeader : ComputableInOWithOutput WitnessHeader.γ_core eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen := by
    refine eWitnessHeader_γ_core_inO.mono 1 ?_ ?_
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have hγHeader : ComputableInOWithOutput WitnessHeader.γ eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen := by
    refine eWitnessHeader_γ_inO.mono 1 ?_ ?_
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have hK0 := ComputableInOWithOutput.natToUnary.comp eWitnessHeader_k_inO
  have hKHeader : ComputableInOWithOutput WitnessHeader.k eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen := by
    refine hK0.mono 2 ?_ ?_ <;> intro H
    · have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      have hk : H.k ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      have hk : H.k ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have hℓ0 := ComputableInOWithOutput.natToUnary.comp eWitnessHeader_ℓ_inO
  have hℓHeader : ComputableInOWithOutput WitnessHeader.ℓ eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen := by
    refine hℓ0.mono 2 ?_ ?_ <;> intro H
    · have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      have hℓ : H.ℓ ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      have hℓ : H.ℓ ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have hCHeader : ComputableInOWithOutput WitnessHeader.c eWitnessHeader encUnary
      (fun H => H.hsize imgLen) fun H => H.hsize imgLen := by
    refine eWitnessHeader_c_inO.mono 1 ?_ ?_
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · intro H
      have hlen : (eWitnessHeader H).length ≤ H.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have hD := computableInO_fst_of_header_bound he hDHeader
  have hγCore := computableInO_fst_of_header_bound he hγCoreHeader
  have hγ := computableInO_fst_of_header_bound he hγHeader
  have hK := computableInO_fst_of_header_bound he hKHeader
  have hℓ := computableInO_fst_of_header_bound he hℓHeader
  have hC := computableInO_fst_of_header_bound he hCHeader
  have hTake0 := ComputableInOWithOutput.takeAfterFrame hL
  have hTake : ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool =>
        p.2.take (roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k))
      (encProd eWitnessHeader encBits) encBits
      (fun p => (p.1.hsize imgLen) ^ e) fun p => (p.1.hsize imgLen) ^ e := by
    refine hTake0.mono 2 ?_ ?_ <;> intro p
    · have hpos := WitnessHeader.one_le_hsize imgLen p.1
      have hpow : p.1.hsize imgLen ≤ (p.1.hsize imgLen) ^ e := by
        calc
          p.1.hsize imgLen = (p.1.hsize imgLen) ^ 1 := by simp
          _ ≤ (p.1.hsize imgLen) ^ e := Nat.pow_le_pow_right (by omega) he
      have hlen : (eWitnessHeader p.1).length ≤ p.1.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      change (eWitnessHeader p.1).length + (p.1.hsize imgLen) ^ e ≤
        2 * ((p.1.hsize imgLen) ^ e + 1)
      omega
    · have hpos := WitnessHeader.one_le_hsize imgLen p.1
      have hpow : p.1.hsize imgLen ≤ (p.1.hsize imgLen) ^ e := by
        calc
          p.1.hsize imgLen = (p.1.hsize imgLen) ^ 1 := by simp
          _ ≤ (p.1.hsize imgLen) ^ e := Nat.pow_le_pow_right (by omega) he
      have hlen : (eWitnessHeader p.1).length ≤ p.1.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      change (eWitnessHeader p.1).length + (p.1.hsize imgLen) ^ e ≤
        2 * ((p.1.hsize imgLen) ^ e + 1)
      omega
  have hCoreArgs := eCoreArgs_mk_inO hD hγCore hγ hK hℓ hTake
  have hInput0 := hCoreArgs.prod hC
  refine hInput0.mono 7 ?_ ?_ <;> intro p <;> omega

/-- Polynomial-time core evaluation and truncation preserve polynomial `O` bounds. -/
private theorem witnessCore_computableInO_postprocess {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ} (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) {e : ℕ}
    (hInput : ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool =>
        (CoreArgs.mk p.1.d p.1.γ_core p.1.γ p.1.k p.1.ℓ
          (p.2.take (roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k)), p.1.c))
      (encProd eWitnessHeader encBits) (encProd eCoreArgs encUnary)
      (fun p => (p.1.hsize imgLen) ^ e) (fun p => (p.1.hsize imgLen) ^ e)) :
    ∃ d : ℕ, 1 ≤ d ∧
      ComputableInOWithOutput
        (fun p : WitnessHeader × List Bool => witnessCore g imgLen p.1 p.2)
        (encProd eWitnessHeader encBits) encBits
        (fun p => (p.1.hsize imgLen) ^ d) (fun p => (p.1.hsize imgLen) ^ d) := by
  let inputFunc : WitnessHeader × List Bool → CoreArgs × ℕ := fun p =>
    (CoreArgs.mk p.1.d p.1.γ_core p.1.γ p.1.k p.1.ℓ
      (p.2.take (roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k)), p.1.c)
  let post : CoreArgs × ℕ → List Bool := fun q =>
    let core := coreOut g imgLen q.1.d q.1.γ_core q.1.γ q.1.k q.1.ℓ q.1.zc
    core.take (core.length - q.2)
  have hEval : ComputableInPolyTime
      (fun q : CoreArgs × ℕ => coreOut g imgLen q.1.d q.1.γ_core q.1.γ q.1.k q.1.ℓ q.1.zc)
      (encProd eCoreArgs encUnary) encBits := by
    exact (computableInPolyTime_coreOut hg himgLen).comp
      (ComputableInPolyTime.fst eCoreArgs encUnary)
  have hPostPoly : ComputableInPolyTime post (encProd eCoreArgs encUnary) encBits := by
    dsimp [post]
    fun_prop
  obtain ⟨postT, postS, hPostTpoly, hPostSpoly, hPostO⟩ := hPostPoly.exists_computableInO
  obtain ⟨cInputLen, hInputLen⟩ := hInput.length_le
  have hInputEncodedPoly : PolyBounded (fun p : WitnessHeader × List Bool => p.1.hsize imgLen)
      (fun p => (encProd eCoreArgs encUnary (inputFunc p)).length) := by
    refine PolyBounded.of_forall_le (cInputLen * 2) e ?_
    intro p
    have hpos := WitnessHeader.one_le_hsize imgLen p.1
    have hpow : (p.1.hsize imgLen) ^ e ≤ (p.1.hsize imgLen + 1) ^ e :=
      Nat.pow_le_pow_left (by omega) _
    have hpowpos : 1 ≤ (p.1.hsize imgLen + 1) ^ e :=
      Nat.one_le_pow e _ (by omega)
    calc
      (encProd eCoreArgs encUnary (inputFunc p)).length ≤
          cInputLen * ((p.1.hsize imgLen) ^ e + 1) := hInputLen p
      _ ≤ cInputLen * (2 * ((p.1.hsize imgLen + 1) ^ e)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (cInputLen * 2) * (p.1.hsize imgLen + 1) ^ e := by ring
  have hCoreTimePoly : PolyBounded (fun p : WitnessHeader × List Bool => p.1.hsize imgLen)
      (fun p => (p.1.hsize imgLen) ^ e + postT (inputFunc p)) := by
    exact (PolyBounded.self.pow e).add (hPostTpoly.comp hInputEncodedPoly)
  have hCoreSpacePoly : PolyBounded (fun p : WitnessHeader × List Bool => p.1.hsize imgLen)
      (fun p => (p.1.hsize imgLen) ^ e + postS (inputFunc p)) := by
    exact (PolyBounded.self.pow e).add (hPostSpoly.comp hInputEncodedPoly)
  obtain ⟨cCoreT, dCoreT, hCoreTbound⟩ := hCoreTimePoly.exists_le
  obtain ⟨cCoreS, dCoreS, hCoreSbound⟩ := hCoreSpacePoly.exists_le
  have hCoreRaw := hPostO.comp hInput
  let d : ℕ := max dCoreT dCoreS + 1
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hCoreWidened :
      ComputableInOWithOutput
        (fun p : WitnessHeader × List Bool => post (inputFunc p))
        (encProd eWitnessHeader encBits) encBits
        (fun p => (p.1.hsize imgLen) ^ d) fun p => (p.1.hsize imgLen) ^ d := by
    refine hCoreRaw.mono (max (cCoreT * 2 ^ dCoreT) (cCoreS * 2 ^ dCoreS)) ?_ ?_
    · intro p
      have hpow : (p.1.hsize imgLen) ^ dCoreT ≤ (p.1.hsize imgLen) ^ d := by
        apply Nat.pow_le_pow_right (by have := WitnessHeader.one_le_hsize imgLen p.1; omega)
        dsimp [d]
        omega
      calc
        (p.1.hsize imgLen) ^ e + postT (inputFunc p) ≤
            cCoreT * (p.1.hsize imgLen + 1) ^ dCoreT := hCoreTbound p
        _ ≤ cCoreT * (2 * (p.1.hsize imgLen)) ^ dCoreT :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
            have := WitnessHeader.one_le_hsize imgLen p.1
            omega) _)
        _ = (cCoreT * 2 ^ dCoreT) * (p.1.hsize imgLen) ^ dCoreT := by
          rw [Nat.mul_pow]; ring
        _ ≤ (cCoreT * 2 ^ dCoreT) * ((p.1.hsize imgLen) ^ d + 1) :=
          Nat.mul_le_mul_left _ (hpow.trans (Nat.le_add_right _ _))
        _ ≤ max (cCoreT * 2 ^ dCoreT) (cCoreS * 2 ^ dCoreS) *
            ((p.1.hsize imgLen) ^ d + 1) := Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    · intro p
      have hpow : (p.1.hsize imgLen) ^ dCoreS ≤ (p.1.hsize imgLen) ^ d := by
        apply Nat.pow_le_pow_right (by have := WitnessHeader.one_le_hsize imgLen p.1; omega)
        dsimp [d]
        omega
      calc
        (p.1.hsize imgLen) ^ e + postS (inputFunc p) ≤
            cCoreS * (p.1.hsize imgLen + 1) ^ dCoreS := hCoreSbound p
        _ ≤ cCoreS * (2 * (p.1.hsize imgLen)) ^ dCoreS :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
            have := WitnessHeader.one_le_hsize imgLen p.1
            omega) _)
        _ = (cCoreS * 2 ^ dCoreS) * (p.1.hsize imgLen) ^ dCoreS := by
          rw [Nat.mul_pow]; ring
        _ ≤ (cCoreS * 2 ^ dCoreS) * ((p.1.hsize imgLen) ^ d + 1) :=
          Nat.mul_le_mul_left _ (hpow.trans (Nat.le_add_right _ _))
        _ ≤ max (cCoreT * 2 ^ dCoreT) (cCoreS * 2 ^ dCoreS) *
            ((p.1.hsize imgLen) ^ d + 1) := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hEq : (fun p : WitnessHeader × List Bool => post (inputFunc p)) =
      (fun p => witnessCore g imgLen p.1 p.2) := by
    funext p
    rcases p with ⟨H, z⟩
    simp [post, inputFunc, witnessCore]
  have hCore : ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool => witnessCore g imgLen p.1 p.2)
      (encProd eWitnessHeader encBits) encBits
      (fun p => (p.1.hsize imgLen) ^ d) fun p => (p.1.hsize imgLen) ^ d := by
    simpa [hEq] using hCoreWidened
  exact ⟨d, hd, hCore⟩

/-- For polynomial-time `g` and `imgLen`, the core seed length and the truncated core are computed
from the witness program `(H, z)` in time and space `hsize(H)^e`, independently of `|z|`. -/
theorem exists_computableInO_witnessCore {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ∃ e : ℕ, 1 ≤ e ∧
      ComputableInOWithOutput
        (fun p : WitnessHeader × List Bool => roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k)
        (encProd eWitnessHeader encBits) encUnary
        (fun p => (p.1.hsize imgLen) ^ e) (fun p => (p.1.hsize imgLen) ^ e) ∧
      ComputableInOWithOutput
        (fun p : WitnessHeader × List Bool => witnessCore g imgLen p.1 p.2)
        (encProd eWitnessHeader encBits) encBits
        (fun p => (p.1.hsize imgLen) ^ e) (fun p => (p.1.hsize imgLen) ^ e) := by
  obtain ⟨eSeed, heSeed, hSeed⟩ :=
    witnessCore_seedLen_computableInO himgLen
  have hArgs := witnessCoreArgs_computableInO heSeed hSeed
  obtain ⟨eCore, heCore, hCore⟩ :=
    witnessCore_computableInO_postprocess hg himgLen hArgs
  let e : ℕ := max eSeed eCore
  have he : 1 ≤ e := by dsimp [e]; omega
  have hFrame : ComputableInOWithOutput (fun p : WitnessHeader × List Bool => p.1)
      (encProd eWitnessHeader encBits) eWitnessHeader
      (fun p => (eWitnessHeader p.1).length) fun p => (eWitnessHeader p.1).length :=
    ComputableInOWithOutput.fstAfterFrame eWitnessHeader encBits
  have hSeedPair0 := hSeed.comp hFrame
  have hSeedPair : ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool => roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k)
      (encProd eWitnessHeader encBits) encUnary
      (fun p => (p.1.hsize imgLen) ^ eSeed) fun p => (p.1.hsize imgLen) ^ eSeed := by
    refine hSeedPair0.mono 2 ?_ ?_
    · intro p
      have hB := WitnessHeader.one_le_hsize imgLen p.1
      have hpow : p.1.hsize imgLen ≤ (p.1.hsize imgLen) ^ eSeed :=
        calc
          p.1.hsize imgLen = (p.1.hsize imgLen) ^ 1 := by simp
          _ ≤ (p.1.hsize imgLen) ^ eSeed :=
            Nat.pow_le_pow_right (by omega) heSeed
      change (eWitnessHeader p.1).length + (p.1.hsize imgLen) ^ eSeed ≤
        2 * ((p.1.hsize imgLen) ^ eSeed + 1)
      have hlen : (eWitnessHeader p.1).length ≤ p.1.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
    · intro p
      have hB := WitnessHeader.one_le_hsize imgLen p.1
      have hpow : p.1.hsize imgLen ≤ (p.1.hsize imgLen) ^ eSeed :=
        calc
          p.1.hsize imgLen = (p.1.hsize imgLen) ^ 1 := by simp
          _ ≤ (p.1.hsize imgLen) ^ eSeed :=
            Nat.pow_le_pow_right (by omega) heSeed
      change (eWitnessHeader p.1).length + (p.1.hsize imgLen) ^ eSeed ≤
        2 * ((p.1.hsize imgLen) ^ eSeed + 1)
      have hlen : (eWitnessHeader p.1).length ≤ p.1.hsize imgLen := by
        simp only [WitnessHeader.hsize]
        omega
      omega
  have heSeedLe : eSeed ≤ e := by dsimp [e]; omega
  have heCoreLe : eCore ≤ e := by dsimp [e]; omega
  have hSeedFinal : ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool => roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k)
      (encProd eWitnessHeader encBits) encUnary
      (fun p => (p.1.hsize imgLen) ^ e) fun p => (p.1.hsize imgLen) ^ e := by
    refine hSeedPair.mono 1 ?_ ?_ <;> intro p
    · simpa only [one_mul] using
        (Nat.pow_le_pow_right (by have := WitnessHeader.one_le_hsize imgLen p.1; omega)
          heSeedLe).trans (Nat.le_add_right _ _)
    · simpa only [one_mul] using
        (Nat.pow_le_pow_right (by have := WitnessHeader.one_le_hsize imgLen p.1; omega)
          heSeedLe).trans (Nat.le_add_right _ _)
  have hCoreFinal : ComputableInOWithOutput
      (fun p : WitnessHeader × List Bool => witnessCore g imgLen p.1 p.2)
      (encProd eWitnessHeader encBits) encBits
      (fun p => (p.1.hsize imgLen) ^ e) fun p => (p.1.hsize imgLen) ^ e := by
    refine hCore.mono 1 ?_ ?_ <;> intro p
    · simpa only [one_mul] using
        (Nat.pow_le_pow_right (by have := WitnessHeader.one_le_hsize imgLen p.1; omega)
          heCoreLe).trans (Nat.le_add_right _ _)
    · simpa only [one_mul] using
        (Nat.pow_le_pow_right (by have := WitnessHeader.one_le_hsize imgLen p.1; omega)
          heCoreLe).trans (Nat.le_add_right _ _)
  exact ⟨e, he, hSeedFinal, hCoreFinal⟩

/-- Two computations on disjoint work-tape blocks leave their outputs cached on selected tapes. -/
private theorem witnessOut_cached_words
    {α : Type} {enc : α ↪ List Bool} {L : α → ℕ} {W : α → List Bool}
    {k₁ k₂ K : ℕ} {State₁ State₂ : Type}
    (e₁ : Fin (k₁ + 1) ↪ Fin K) (e₂ : Fin (k₂ + 1) ↪ Fin K)
    (hdisjoint : ∀ i j, e₁ i ≠ e₂ j)
    (tm₁ : Turing.MultiTapeTM k₁ Bool State₁) (tm₂ : Turing.MultiTapeTM k₂ Bool State₂)
    (a : α) (t₁ s₁ t₂ s₂ : ℕ)
    (h₁ : tm₁.ComputesTidilyInTimeAndSpace (enc a) (List.replicate (L a) true) t₁ s₁)
    (h₂ : tm₂.ComputesTidilyInTimeAndSpace (enc a) (W a) t₂ s₂) :
    TransformsTapesAt ((tm₁.outputToWord.extendTapes e₁).seq
      (tm₂.outputToWord.extendTapes e₂))
      (fun input p ws => input = enc a ∧ p.val = 1 ∧ ws = fun _ => [])
      (fun input _ _ p' ws' emitted => input = enc a ∧ p'.val = 1 ∧
        ws' = Function.update
          (Function.update (fun _ => []) (e₁ (Fin.last k₁)) (List.replicate (L a) true))
          (e₂ (Fin.last k₂)) (W a) ∧ emitted = [])
      (t₁ + L a + 2 + (t₂ + (W a).length + 2))
      (s₁ + 2 * L a + k₁ + 4 + (K - (k₁ + 1)) +
        (s₂ + 2 * (W a).length + k₂ + 4 + (K - (k₂ + 1)))) := by
  have hphase₁ : TransformsTapesAt (tm₁.outputToWord.extendTapes e₁)
      (fun input p ws => input = enc a ∧ p.val = 1 ∧ ws = fun _ => [])
      (fun input _ _ p' ws' emitted => input = enc a ∧ p'.val = 1 ∧
        ws' = Function.update (fun _ => []) (e₁ (Fin.last k₁))
          (List.replicate (L a) true) ∧ emitted = [])
      (t₁ + L a + 2)
      (s₁ + 2 * L a + k₁ + 4 + (K - (k₁ + 1))) := by
    simpa [List.length_replicate] using
      ((h₁.outputToWord_onTape (e := e₁) (V := e₁ (Fin.last k₁)) rfl).transformsTapesAt_eq)
  have hphase₂ : TransformsTapesAt (tm₂.outputToWord.extendTapes e₂)
      (fun input p ws => input = enc a ∧ p.val = 1 ∧
        ws = Function.update (fun _ => []) (e₁ (Fin.last k₁))
          (List.replicate (L a) true))
      (fun input _ _ p' ws' emitted => input = enc a ∧ p'.val = 1 ∧
        ws' = Function.update
          (Function.update (fun _ => []) (e₁ (Fin.last k₁))
            (List.replicate (L a) true))
          (e₂ (Fin.last k₂)) (W a) ∧ emitted = [])
      (t₂ + (W a).length + 2)
      (s₂ + 2 * (W a).length + k₂ + 4 + (K - (k₂ + 1))) := by
    apply (h₂.outputToWord_extendTapes e₂).transformsTapesAt.imp
    · intro input p ws ⟨hin, hp, hws⟩
      refine ⟨Fin.ext hp, hin, ?_⟩
      intro j
      rw [hws]
      rw [Function.update_of_ne (hdisjoint (Fin.last k₁) j).symm]
    · intro input p ws p' ws' emitted hP hQ
      rcases hP with ⟨hin, hp, hws⟩
      rcases hQ with ⟨hp', hws', hem⟩
      refine ⟨hin, by simpa using congrArg Fin.val hp', ?_, hem⟩
      rw [hws] at hws'
      exact hws'
    · rfl
    · rfl
  exact hphase₁.seq_eq hphase₂

/-- The framed input machine skips the core seed and streams the remaining seed suffix. -/
private theorem witnessOut_stream_suffix
    {k : ℕ} (i dest : Fin k) (hi : i ≠ dest)
    (u z : List Bool) (L : ℕ) (ws₀ : Fin k → List Bool)
    (hwi : ws₀ i = List.replicate L true) (hwd : ws₀ dest = []) :
    TransformsTapesAt
      (((appendRead frameValueReader dest).seq (skipCounted i)).seq (copyRestOn k Bool))
      (fun input p ws => input = delimit u ++ z ∧ p.val = 1 ∧ ws = ws₀)
      (fun input _ _ p' ws' emitted => input = delimit u ++ z ∧
        p'.val = input.length + 1 ∧ ws' = Function.update ws₀ dest u ∧
        emitted = z.drop L)
      (z.length + 4 * (u.length + L + k + 1))
      (4 * (u.length + L + k + 1)) := by
  let x := delimit u ++ z
  let m := (delimit u).length
  let p₁ := 1 + m
  let p₂ := min (x.length + 1) (p₁ + L)
  let ws₁ := Function.update ws₀ dest u
  have hr : frameValueReader.read frameValueReader.q₀ x = (u, m) := by
    simpa [frameValueReader, x, m] using read_frameValueReader u z
  have hread₀ := transformsTapesAt_appendRead frameValueReader dest x
    (⟨1, by simp⟩ : Fin (x.length + 2)) (by simp) []
  have hread₀' := hread₀
  simp only [Nat.sub_self, List.drop_zero] at hread₀'
  have hread : TransformsTapesAt (appendRead frameValueReader dest)
      (fun input p ws => input = x ∧ p.val = 1 ∧ ws = ws₀)
      (fun input _ _ p' ws' emitted => input = x ∧ p'.val = p₁ ∧
        ws' = ws₁ ∧ emitted = [])
      (1 + ((m + 1) + (u.length + 2))) (u.length + 2 + (k - 1)) := by
    have h := hread₀'.imp
      (P' := fun input p ws => input = x ∧ p.val = 1 ∧ ws = ws₀)
      (Q' := fun input _ _ p' ws' emitted => input = x ∧ p'.val = p₁ ∧
        ws' = ws₁ ∧ emitted = [])
      (fun input p ws ⟨hx, hp, hws⟩ => ⟨hx, hp, by simp [hws, hwd]⟩)
      (by
        intro input p ws p' ws' emitted hP hQ
        rcases hP with ⟨hx, hp, hws⟩
        rcases hQ with ⟨hp', hws', hem⟩
        refine ⟨hx, ?_, ?_, hem⟩
        · rw [hr] at hp'
          simpa [p₁, m] using hp'
        · rw [hr] at hws'
          simpa [ws₁, hws, List.nil_append] using hws')
      le_rfl le_rfl
    simpa [m, hr, List.nil_append] using h
  have hwi₁ : ws₁ i = List.replicate L true := by
    simp [ws₁, Function.update_of_ne hi, hwi]
  have hskip₀ := transformsTapesAt_skipCounted i x ws₁ p₁ L
    (by dsimp [p₁, m]; omega)
    (by dsimp [p₁, m, x]; simp only [List.length_append]; omega)
    hwi₁
  have hskip : TransformsTapesAt (skipCounted i)
      (fun input p ws => input = x ∧ p.val = p₁ ∧ ws = ws₁)
      (fun input _ _ p' ws' emitted => input = x ∧ p'.val = p₂ ∧
        ws' = ws₁ ∧ emitted = [])
      (2 * L + 3) (2 * L + 4 + (k - 1)) := by
    simpa [p₂] using hskip₀
  have hp₁le : p₁ ≤ p₂ := by
    dsimp [p₂]
    apply le_min
    · dsimp [p₁, m, x]
      simp only [List.length_append]
      omega
    · omega
  have hp₂pos : 1 ≤ p₂ := by omega
  have hp₂bound : p₂ ≤ x.length + 1 := Nat.min_le_left _ _
  have hframeLen : m = 2 * u.length + 1 := by simp [m, length_delimit]
  have hmin : p₂ - 1 = m + min z.length L := by
    dsimp [p₂, p₁, x, m]
    rw [List.length_append]
    omega
  have hdrop : x.drop (p₂ - 1) = z.drop L := by
    rw [hmin, List.drop_append]
    have hprefix : (delimit u).drop (m + min z.length L) = [] := by
      apply List.drop_eq_nil_of_le
      dsimp [m]
      omega
    have hoff : m + min z.length L - (delimit u).length = min z.length L := by simp [m]
    rw [hprefix, hoff]
    simp only [List.nil_append]
    by_cases hL : L ≤ z.length
    · simp [Nat.min_eq_right hL]
    · have hL' : z.length ≤ L := by omega
      simp [Nat.min_eq_left hL', List.drop_eq_nil_of_le hL']
  have hcopy₀ := transformsTapesAt_copyRestOn x ws₁ p₂ hp₂pos hp₂bound
  have hcopy : TransformsTapesAt (copyRestOn k Bool)
      (fun input p ws => input = x ∧ p.val = p₂ ∧ ws = ws₁)
      (fun input _ _ p' ws' emitted => input = x ∧ p'.val = x.length + 1 ∧
        ws' = ws₁ ∧ emitted = z.drop L)
      (x.length + 2 - p₂) k := by
    simpa [hdrop] using hcopy₀
  have hrun := (hread.seq_eq hskip).seq_eq hcopy
  have hcopyTime : x.length + 2 - p₂ ≤ z.length + 1 := by
    have hxlen : x.length = m + z.length := by
      dsimp [x]
      simp [m]
    omega
  have htime : 1 + ((m + 1) + (u.length + 2)) + (2 * L + 3) +
      (x.length + 2 - p₂) ≤ z.length + 4 * (u.length + L + k + 1) := by
    have hk : 2 ≤ k := by
      have hval : i.val ≠ dest.val := fun h => hi (Fin.ext h)
      omega
    rw [hframeLen]
    omega
  have hspace : u.length + 2 + (k - 1) + (2 * L + 4 + (k - 1)) + k ≤
      4 * (u.length + L + k + 1) := by omega
  refine hrun.imp (fun input p ws ⟨hx, hp, hws⟩ => ⟨by simpa [x] using hx, hp, hws⟩) (by
    intro input p ws p' ws' emitted hP hQ
    rcases hQ with ⟨hx, hp, hws, he⟩
    refine ⟨by simpa [x] using hx, ?_, by simpa [ws₁] using hws, ?_⟩
    · have hlen := congrArg List.length hx
      omega
    · simpa [List.nil_append] using he) htime hspace

/-- The machine emits a cached core word while leaving the input head and work tapes unchanged. -/
private theorem witnessOut_emit_cached_word
    {k : ℕ} (e : Fin (0 + 2) ↪ Fin k) (w : List Bool) :
    TransformsTapesAt (emitWord e true).freezeInput
      (fun _input _p ws => ws (e 0) = w ∧ ws (e 1) = [])
      (fun _input p ws p' ws' emitted => p' = p ∧ ws' = ws ∧ emitted = w)
      (2 * w.length + 8) (2 * w.length + k + 10) := by
  exact (transformsTapes_emitWord e true w).freezeInput

/-- A uniform `TransformsTapesAt` certificate gives the encoded input-output computation. -/
private theorem witnessOut_from_transformsTapesAt
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {F : α → β}
    {T S : α → ℕ} {k : ℕ} {State : Type} [Finite State]
    (tm : Turing.MultiTapeTM k Bool State)
    (h : ∀ a, TransformsTapesAt tm
      (fun input p ws => input = encIn a ∧ p.val = 1 ∧ ws = fun _ => [])
      (fun input _ _ _ _ emitted => input = encIn a ∧ emitted = encOut (F a))
      (T a) (S a)) :
    ComputableInTimeAndSpace F encIn encOut T S := by
  refine ⟨k, State, inferInstance, tm, fun a => ?_⟩
  obtain ⟨p', ws', emitted, hrun, hQ, hspace⟩ :=
    h a (encIn a) ⟨1, by simp⟩ (fun _ => []) [] ⟨rfl, rfl, rfl⟩
  let c₀ : Turing.Cfg k Bool State (encIn a) :=
    wordsCfgAt (k := k) (Symbol := Bool) (State := State)
      (encIn a) ⟨1, by simp⟩ (some tm.q₀) (fun _ => []) []
  let c₁ : Turing.Cfg k Bool State (encIn a) :=
    wordsCfgAt (k := k) (Symbol := Bool) (State := State)
      (encIn a) p' none ws' emitted
  have hc₁ : c₁.Halted := by simp [c₁, wordsCfgAt, Turing.Cfg.Halted]
  obtain ⟨rp, hhead, hlast, htime, hspace'⟩ :=
    (exists_runPath_iff_runFrom (cfg := c₀) (cfg' := c₁) hc₁).mpr
      ⟨by simpa [c₀, c₁, List.nil_append] using hrun,
        by simpa [c₀] using hspace⟩
  exact computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨rp, by simpa [c₀, wordsCfgAt, Turing.Cfg.init_eq_wordsCfg] using hhead,
      (congrArg Turing.Cfg.Halted hlast).mpr hc₁,
      (congrArg Turing.Cfg.output hlast).trans (by simpa [c₁, wordsCfgAt] using hQ.2),
      htime, hspace'⟩

/-- The witness output is computed by a multi-tape machine in time `|z| + C · hsize(H)^e`, with
leading coefficient `1` on `|z|`, and space `C · hsize(H)^e`. -/
theorem exists_computableInTimeAndSpace_witnessOut {g : List Bool → List Bool}
    {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ∃ C e : ℕ, 1 ≤ C ∧ 1 ≤ e ∧
      ComputableInTimeAndSpace
        (fun p : WitnessHeader × List Bool => witnessOut g imgLen p.1 p.2)
        (encProd eWitnessHeader encBits) encBits
        (fun p => p.2.length + C * (p.1.hsize imgLen) ^ e)
        (fun p => C * (p.1.hsize imgLen) ^ e) := by
  obtain ⟨e, he, hL_inO, hCore_inO⟩ := exists_computableInO_witnessCore hg himgLen
  let seedLen : WitnessHeader × List Bool → ℕ := fun p =>
    roCoreSeedLen imgLen p.1.d p.1.γ_core p.1.k
  let coreWord : WitnessHeader × List Bool → List Bool := fun p =>
    witnessCore g imgLen p.1 p.2
  let headerSize : WitnessHeader × List Bool → ℕ := fun p => p.1.hsize imgLen
  have hseed : ComputableInOWithOutput seedLen (encProd eWitnessHeader encBits) encUnary
      (fun p => (headerSize p) ^ e) (fun p => (headerSize p) ^ e) := by
    simpa [seedLen, headerSize] using hL_inO
  have hcore : ComputableInOWithOutput coreWord (encProd eWitnessHeader encBits) encBits
      (fun p => (headerSize p) ^ e) (fun p => (headerSize p) ^ e) := by
    simpa [coreWord, headerSize] using hCore_inO
  obtain ⟨c₁, ⟨k₁, State₁, hfinite₁, tm₁, htm₁⟩, hlen₁⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hseed
  obtain ⟨c₂, ⟨k₂, State₂, hfinite₂, tm₂, htm₂⟩, hlen₂⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.inO hcore
  let : Finite State₁ := hfinite₁
  let : Finite State₂ := hfinite₂
  let K := k₁ + k₂ + 4
  let e₁ : Fin (k₁ + 1) ↪ Fin K :=
    ⟨fun i => ⟨i.val, by dsimp [K]; omega⟩,
      by
        intro i j h
        apply Fin.ext
        have hv := congrArg Fin.val h
        change i.val = j.val at hv
        exact hv⟩
  let e₂ : Fin (k₂ + 1) ↪ Fin K :=
    ⟨fun j => ⟨k₁ + 1 + j.val, by dsimp [K]; omega⟩,
      by
        intro i j h
        apply Fin.ext
        have hv := congrArg Fin.val h
        change k₁ + 1 + i.val = k₁ + 1 + j.val at hv
        omega⟩
  let e₃ : Fin (0 + 2) ↪ Fin K :=
    ⟨fun j => ⟨k₁ + k₂ + 1 + j.val, by dsimp [K]; omega⟩,
      by
        intro i j h
        apply Fin.ext
        have hv := congrArg Fin.val h
        change k₁ + k₂ + 1 + i.val = k₁ + k₂ + 1 + j.val at hv
        omega⟩
  let T₁ : Fin K := e₁ (Fin.last k₁)
  let T₂ : Fin K := e₂ (Fin.last k₂)
  let T₃ : Fin K := e₃ (Fin.last 1)
  let T₄ : Fin K := ⟨k₁ + k₂ + 3, by dsimp [K]; omega⟩
  have hdisjoint : ∀ i j, e₁ i ≠ e₂ j := by
    intro i j h
    have hv := congrArg Fin.val h
    change i.val = k₁ + 1 + j.val at hv
    omega
  have hT₁val : T₁.val = k₁ := by change k₁ = k₁; rfl
  have hT₂val : T₂.val = k₁ + k₂ + 1 := by
    change k₁ + 1 + k₂ = k₁ + k₂ + 1
    omega
  have hT₃val : T₃.val = k₁ + k₂ + 2 := by
    change k₁ + k₂ + 1 + 1 = k₁ + k₂ + 2
    omega
  have hT₄val : T₄.val = k₁ + k₂ + 3 := rfl
  have hT₁T₂ : T₁ ≠ T₂ := by
    intro h
    have hv := congrArg Fin.val h
    rw [hT₁val, hT₂val] at hv
    omega
  have hT₁T₃ : T₁ ≠ T₃ := by
    intro h
    have hv := congrArg Fin.val h
    rw [hT₁val, hT₃val] at hv
    omega
  have hT₂T₃ : T₂ ≠ T₃ := by
    intro h
    have hv := congrArg Fin.val h
    rw [hT₂val, hT₃val] at hv
    omega
  have hT₁T₄ : T₁ ≠ T₄ := by
    intro h
    have hv := congrArg Fin.val h
    rw [hT₁val, hT₄val] at hv
    omega
  have hT₂T₄ : T₂ ≠ T₄ := by
    intro h
    have hv := congrArg Fin.val h
    rw [hT₂val, hT₄val] at hv
    omega
  have hT₃T₄ : T₃ ≠ T₄ := by
    intro h
    have hv := congrArg Fin.val h
    rw [hT₃val, hT₄val] at hv
    omega
  have hT₂T₁ : T₂ ≠ T₁ := hT₁T₂.symm
  have hT₃T₁ : T₃ ≠ T₁ := hT₁T₃.symm
  have hT₃T₂ : T₃ ≠ T₂ := hT₂T₃.symm
  have hT₄T₁ : T₄ ≠ T₁ := hT₁T₄.symm
  have hT₄T₂ : T₄ ≠ T₂ := hT₂T₄.symm
  have hT₄T₃ : T₄ ≠ T₃ := hT₃T₄.symm
  have he₃₀ : e₃ (⟨0, by omega⟩ : Fin (0 + 2)) = T₂ := by
    apply Fin.ext
    change k₁ + k₂ + 1 = T₂.val
    rw [hT₂val]
  have he₃₁ : e₃ (Fin.last 1) = T₃ := rfl
  let tmWrite := (tm₁.outputToWord.extendTapes e₁).seq (tm₂.outputToWord.extendTapes e₂)
  let tmStream := ((appendRead frameValueReader T₄).seq (skipCounted T₁)).seq
    (copyRestOn K Bool)
  let tmEmit := (emitWord e₃ true).freezeInput
  let tmWitness := (tmWrite.seq tmStream).seq tmEmit
  let C := 100 * (c₁ + c₂ + K + 1)
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hta : ∀ p : WitnessHeader × List Bool,
      TransformsTapesAt tmWitness
        (fun input q ws => input = encProd eWitnessHeader encBits p ∧
          q.val = 1 ∧ ws = fun _ => [])
        (fun input _ _ _ _ emitted => input = encProd eWitnessHeader encBits p ∧
          emitted = encBits (witnessOut g imgLen p.1 p.2))
        (p.2.length + C * (headerSize p) ^ e) (C * (headerSize p) ^ e) := by
    intro p
    let B := headerSize p
    let R := B ^ e
    let q₁ := c₁ * R
    let q₂ := c₂ * R
    let qK := K * R
    let L := seedLen p
    let W := coreWord p
    let ws₀ : Fin K → List Bool :=
      Function.update
        (Function.update (fun _ => []) (e₁ (Fin.last k₁)) (List.replicate L true))
        (e₂ (Fin.last k₂)) W
    let ws₁ : Fin K → List Bool := Function.update ws₀ T₄ (eWitnessHeader p.1)
    have hB : 1 ≤ B := by exact WitnessHeader.one_le_hsize imgLen p.1
    have hR : 1 ≤ R := by
      dsimp [R]
      exact Nat.one_le_pow _ _ hB
    have hBR : B ≤ R := by
      dsimp [R]
      calc
        B = B ^ 1 := by simp
        _ ≤ B ^ e := Nat.pow_le_pow_right (by omega) he
    have hq₁self : c₁ ≤ q₁ := by
      have h := Nat.mul_le_mul_left c₁ hR
      simpa [q₁] using h
    have hq₂self : c₂ ≤ q₂ := by
      have h := Nat.mul_le_mul_left c₂ hR
      simpa [q₂] using h
    have hqKself : K ≤ qK := by
      have h := Nat.mul_le_mul_left K hR
      simpa [qK] using h
    have hcost₁ : c₁ * (R + 1) ≤ 2 * q₁ := by
      calc
        c₁ * (R + 1) = c₁ * R + c₁ := by simp [Nat.mul_add]
        _ ≤ q₁ + q₁ := Nat.add_le_add (by rfl) hq₁self
        _ = 2 * q₁ := by omega
    have hcost₂ : c₂ * (R + 1) ≤ 2 * q₂ := by
      calc
        c₂ * (R + 1) = c₂ * R + c₂ := by simp [Nat.mul_add]
        _ ≤ q₂ + q₂ := Nat.add_le_add (by rfl) hq₂self
        _ = 2 * q₂ := by omega
    have hL : L ≤ 2 * q₁ := by
      have h := hlen₁ p
      simpa [L, seedLen, encUnary_apply, headerSize] using h.trans hcost₁
    have hW : W.length ≤ 2 * q₂ := by
      have h := hlen₂ p
      simpa [W, coreWord, encBits, headerSize] using h.trans hcost₂
    have hrun₁ : tm₁.ComputesTidilyInTimeAndSpace
        (encProd eWitnessHeader encBits p) (List.replicate L true)
        (c₁ * (R + 1)) (c₁ * (R + 1)) := by
      simpa [L, seedLen, encUnary_apply, headerSize] using htm₁ p
    have hrun₂ : tm₂.ComputesTidilyInTimeAndSpace
        (encProd eWitnessHeader encBits p) W
        (c₂ * (R + 1)) (c₂ * (R + 1)) := by
      simpa [W, coreWord, encBits, headerSize] using htm₂ p
    have hwrite := witnessOut_cached_words
      (enc := encProd eWitnessHeader encBits) (L := seedLen) (W := coreWord)
      e₁ e₂ hdisjoint tm₁ tm₂ p (c₁ * (R + 1)) (c₁ * (R + 1))
      (c₂ * (R + 1)) (c₂ * (R + 1)) hrun₁ hrun₂
    have he₁₂ : e₁ (Fin.last k₁) ≠ e₂ (Fin.last k₂) :=
      hdisjoint (Fin.last k₁) (Fin.last k₂)
    have he₁T₃ : e₁ (Fin.last k₁) ≠ T₃ := by simpa [T₁] using hT₁T₃
    have he₂T₃ : e₂ (Fin.last k₂) ≠ T₃ := by simpa [T₂] using hT₂T₃
    have he₁T₄ : e₁ (Fin.last k₁) ≠ T₄ := by simpa [T₁] using hT₁T₄
    have he₂T₄ : e₂ (Fin.last k₂) ≠ T₄ := by simpa [T₂] using hT₂T₄
    have hws₀T₁ : ws₀ T₁ = List.replicate L true := by
      simp [ws₀, T₁, he₁₂]
    have hws₀T₂ : ws₀ T₂ = W := by simp [ws₀, T₂]
    have hws₀T₃ : ws₀ T₃ = [] := by
      simp [ws₀, he₁T₃.symm, he₂T₃.symm]
    have hws₀T₄ : ws₀ T₄ = [] := by
      simp [ws₀, he₁T₄.symm, he₂T₄.symm]
    have hws₁T₂ : ws₁ T₂ = W := by simp [ws₁, hT₂T₄, hws₀T₂]
    have hws₁T₃ : ws₁ T₃ = [] := by simp [ws₁, hT₃T₄, hws₀T₃]
    have hstream₀ := witnessOut_stream_suffix
      T₁ T₄ hT₁T₄ (eWitnessHeader p.1) p.2 L ws₀ hws₀T₁ hws₀T₄
    have hx : encProd eWitnessHeader encBits p = delimit (eWitnessHeader p.1) ++ p.2 := by
      simp [encProd_apply]
    have hstream : TransformsTapesAt tmStream
        (fun input q ws => input = encProd eWitnessHeader encBits p ∧
          q.val = 1 ∧ ws = ws₀)
        (fun input _ _ q' ws' emitted => input = encProd eWitnessHeader encBits p ∧
          q'.val = (encProd eWitnessHeader encBits p).length + 1 ∧
          ws' = Function.update ws₀ T₄ (eWitnessHeader p.1) ∧
          emitted = p.2.drop L)
        (p.2.length + 4 * ((eWitnessHeader p.1).length + L + K + 1))
        (4 * ((eWitnessHeader p.1).length + L + K + 1)) := by
      exact hstream₀.imp
        (fun input q ws hq => ⟨hq.1.trans hx, hq.2.1, hq.2.2⟩)
        (fun input q ws q' ws' emitted hq hrun =>
          ⟨hrun.1.trans hx.symm,
            by
              have hin : input = encProd eWitnessHeader encBits p := hrun.1.trans hx.symm
              have hp := hrun.2.1
              have hlen := congrArg List.length hin
              omega,
            hrun.2.2.1, hrun.2.2.2⟩)
        le_rfl le_rfl
    have hstream' := by simpa only [ws₀, T₁, T₂, L, W] using hstream
    have hwriteStream := hwrite.seq_eq hstream'
    have hEmit₀ := witnessOut_emit_cached_word e₃ W
    have he₃zero : e₃ 0 = T₂ := by simpa using he₃₀
    have he₃one : e₃ 1 = T₃ := by simpa using he₃₁
    have hws₁zero : ws₁ (e₃ 0) = W := by rw [he₃zero]; exact hws₁T₂
    have hws₁one : ws₁ (e₃ 1) = [] := by rw [he₃one]; exact hws₁T₃
    have hEmit : TransformsTapesAt tmEmit
        (fun input q ws => input = encProd eWitnessHeader encBits p ∧
          q.val = (encProd eWitnessHeader encBits p).length + 1 ∧ ws = ws₁)
        (fun input _ _ q' ws' emitted => input = encProd eWitnessHeader encBits p ∧
          q'.val = (encProd eWitnessHeader encBits p).length + 1 ∧
          ws' = ws₁ ∧ emitted = W)
        (2 * W.length + 8) (2 * W.length + K + 10) := by
      exact hEmit₀.imp
        (fun input q ws hq => by
          rcases hq with ⟨hin, hpos, hws⟩
          subst ws
          exact ⟨hws₁zero, hws₁one⟩)
        (fun input q ws q' ws' emitted hq hrun => by
          rcases hq with ⟨hin, hpos, hws⟩
          rcases hrun with ⟨hpos', hws', hem⟩
          have hval : q'.val = q.val := congrArg Fin.val hpos'
          exact ⟨hin, hval.trans hpos, hws'.trans hws, hem⟩)
        le_rfl le_rfl
    have hcombined := hwriteStream.seq_eq hEmit
    have hBenc : (eWitnessHeader p.1).length ≤ B := by
      dsimp [B, headerSize, WitnessHeader.hsize]
      omega
    have hKbound : K ≤ qK := hqKself
    have hwriteTime :
        (c₁ * (R + 1) + L + 2 + (c₂ * (R + 1) + W.length + 2)) ≤
          4 * q₁ + 4 * q₂ + 4 * R := by
      have hconst : 4 ≤ 4 * R := by omega
      omega
    have hwriteSpace :
        (c₁ * (R + 1) + 2 * L + k₁ + 4 + (K - (k₁ + 1)) +
          (c₂ * (R + 1) + 2 * W.length + k₂ + 4 + (K - (k₂ + 1)))) ≤
          6 * q₁ + 6 * q₂ + 2 * qK + 8 * R := by
      have hK1 : k₁ + 4 + (K - (k₁ + 1)) ≤ K + 4 := by dsimp [K]; omega
      have hK2 : k₂ + 4 + (K - (k₂ + 1)) ≤ K + 4 := by dsimp [K]; omega
      have hconst : 8 ≤ 8 * R := by omega
      omega
    have hstreamArg : (eWitnessHeader p.1).length + L + K + 1 ≤
        R + 2 * q₁ + qK + R := by omega
    have hstreamTime : p.2.length + 4 * ((eWitnessHeader p.1).length + L + K + 1) ≤
        p.2.length + 8 * q₁ + 4 * qK + 8 * R := by
      have h := Nat.mul_le_mul_left 4 hstreamArg
      omega
    have hstreamSpace : 4 * ((eWitnessHeader p.1).length + L + K + 1) ≤
        8 * q₁ + 4 * qK + 8 * R := by
      have h := Nat.mul_le_mul_left 4 hstreamArg
      omega
    have hemitTime : 2 * W.length + 8 ≤ 4 * q₂ + 8 * R := by
      have hconst : 8 ≤ 8 * R := by omega
      omega
    have hemitSpace : 2 * W.length + K + 10 ≤ 4 * q₂ + qK + 10 * R := by
      have hconst : 10 ≤ 10 * R := by omega
      omega
    have htimeCoeff :
        (4 * q₁ + 4 * q₂ + 4 * R) +
          (8 * q₁ + 4 * qK + 8 * R) + (4 * q₂ + 8 * R) ≤
          100 * (q₁ + q₂ + qK + R) := by omega
    have hspaceCoeff :
        (6 * q₁ + 6 * q₂ + 2 * qK + 8 * R) +
          (8 * q₁ + 4 * qK + 8 * R) + (4 * q₂ + qK + 10 * R) ≤
          100 * (q₁ + q₂ + qK + R) := by omega
    have hCR : C * R = 100 * (q₁ + q₂ + qK + R) := by
      dsimp [C, q₁, q₂, qK]
      dsimp [K]
      ring
    have htime :
        (c₁ * (R + 1) + L + 2 + (c₂ * (R + 1) + W.length + 2)) +
          (p.2.length + 4 * ((eWitnessHeader p.1).length + L + K + 1)) +
          (2 * W.length + 8) ≤ p.2.length + C * R := by
      rw [hCR]
      omega
    have hspace :
        (c₁ * (R + 1) + 2 * L + k₁ + 4 + (K - (k₁ + 1)) +
          (c₂ * (R + 1) + 2 * W.length + k₂ + 4 + (K - (k₂ + 1)))) +
          4 * ((eWitnessHeader p.1).length + L + K + 1) +
          (2 * W.length + K + 10) ≤ C * R := by
      rw [hCR]
      omega
    have hbounded : TransformsTapesAt tmWitness
        (fun input q ws => input = encProd eWitnessHeader encBits p ∧
          q.val = 1 ∧ ws = fun _ => [])
        (fun input _ _ _ _ emitted => input = encProd eWitnessHeader encBits p ∧
          emitted = encBits (witnessOut g imgLen p.1 p.2))
        (p.2.length + C * R) (C * R) := by
      exact hcombined.imp
        (fun input q ws hq => hq)
        (fun input q ws q' ws' emitted hq hrun => by
          rcases hrun with ⟨hin, hpos, hws, hem⟩
          exact ⟨hin, by simpa [witnessOut, seedLen, coreWord, encBits, List.nil_append] using hem⟩)
        htime hspace
    simpa [B, R, headerSize, tmWitness, tmWrite, tmStream, tmEmit, witnessOut,
      seedLen, coreWord, C] using hbounded
  refine ⟨C, e, hC, he, ?_⟩
  simpa [headerSize] using
    (witnessOut_from_transformsTapesAt tmWitness hta)

/-- For every budget `t ≥ |z| + C · hsize(H)^e`, the time-bounded complexity of the witness output
is at most the length of the witness program plus a constant. -/
theorem exists_timeBoundedAt_witnessOut_le {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary) :
    ∃ C e c_sim : ℕ, 1 ≤ C ∧ 1 ≤ e ∧
      ∀ (H : WitnessHeader) (z : List Bool) {t : ℕ},
        z.length + C * (H.hsize imgLen) ^ e ≤ t →
        Cslib.Kolmogorov.timeBoundedAt t (witnessOut g imgLen H z) ≤
          (((encProd eWitnessHeader encBits (H, z)).length + c_sim : ℕ) : ℕ∞) := by
  obtain ⟨C, e, hC, he, hmachine⟩ := exists_computableInTimeAndSpace_witnessOut hg himgLen
  obtain ⟨c_sim, hsim⟩ :=
    Cslib.Kolmogorov.exists_timeBoundedAt_le_of_computableInTimeAndSpace_enc hmachine
  refine ⟨C, e, c_sim, hC, he, ?_⟩
  intro H z t htime
  have htime' :
      (fun p : WitnessHeader × List Bool =>
        p.2.length + C * (p.1.hsize imgLen) ^ e) (H, z) ≤ t := by
    simpa using htime
  simpa using hsim (H, z) htime'

/-! ### The witness bound under the stretched schedule -/

/-- The stretched schedule eventually selects a block whose core and padded index power fit the
seed. -/
private theorem fullGenS_block_bounds
    {imgLen : ℕ → ℕ} {c_i d_i e : ℕ} {β : ℝ}
    (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    (d γ_core γ : ℕ) :
    let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
    let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
    ∀ᶠ n : ℕ in atTop,
      γ + 2 ≤ GeneratorReindex.parameter σ n ∧
      4 ≤ GeneratorReindex.parameter σ n ∧
      2 * (d * Nat.log 2 (GeneratorReindex.parameter σ n)) ≤
        GeneratorReindex.parameter σ n ∧
      roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤ n ∧
      roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤
        (GeneratorReindex.parameter σ n) ^ (d_i + 4) ∧
      (GeneratorReindex.parameter σ n + 1) ^ D ≤ n := by
  let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
  let σ : ℕ → ℕ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
  have hseed : ∀ᶠ q : ℕ in atTop,
      roCoreSeedLen imgLen d γ_core (q + 1) ≤ q ^ (d_i + 4) := by
    filter_upwards [eventually_ge_atTop (max 8 (c_i * 2 ^ d_i + 2 * d + γ_core + 4))]
      with q hq
    have hq8 : 8 ≤ q := le_trans (le_max_left _ _) hq
    have hqM : c_i * 2 ^ d_i + 2 * d + γ_core + 4 ≤ q :=
      le_trans (le_max_right _ _) hq
    have hlog : Nat.log 2 (q + 1) ≤ q + 1 := Nat.log_le_self 2 (q + 1)
    have himg_q1 : imgLen (q + 1) ≤ q ^ (d_i + 1) := by
      calc
        imgLen (q + 1) ≤ c_i * (q + 2) ^ d_i := himg_le (q + 1)
        _ ≤ c_i * (2 * q) ^ d_i := by gcongr; omega
        _ = c_i * 2 ^ d_i * q ^ d_i := by rw [Nat.mul_pow]; ring
        _ ≤ q * q ^ d_i := by gcongr; omega
        _ = q ^ (d_i + 1) := (pow_succ' q d_i).symm
    have hh2 : roH2Rows d γ_core (q + 1) ≤ 2 * q ^ 2 := by
      have hd := Nat.mul_le_mul_left d hlog
      have hγ := Nat.mul_le_mul_left γ_core hlog
      have hlin : roH2Rows d γ_core (q + 1) ≤ (2 * d + γ_core + 3) * (q + 1) := by
        rw [show (2 * d + γ_core + 3) * (q + 1) =
          2 * (d * (q + 1)) + γ_core * (q + 1) + 3 * (q + 1) by ring]
        unfold roH2Rows roMMax
        omega
      calc
        roH2Rows d γ_core (q + 1) ≤ (2 * d + γ_core + 3) * (q + 1) := hlin
        _ ≤ q * (2 * q) := by gcongr <;> omega
        _ = 2 * q ^ 2 := by ring
    have hpow2 : q ^ (d_i + 2) ≤ q ^ (d_i + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : q ^ 3 ≤ q ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 8 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq8
    have hpow_sq : q ^ 2 ≤ q ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      roCoreSeedLen imgLen d γ_core (q + 1) ≤
          2 * q ^ (d_i + 3) + (2 * q) * q ^ (d_i + 1) + (2 * q ^ 2) * (2 * q) := by
        unfold roCoreSeedLen roRegWidth
        gcongr <;> omega
      _ = 2 * q ^ (d_i + 3) + 2 * q ^ (d_i + 2) + 4 * q ^ 3 := by
        rw [show 2 * q * q ^ (d_i + 1) = 2 * q ^ (d_i + 2) by rw [pow_succ']; ring]
        ring
      _ ≤ q * q ^ (d_i + 3) :=
        (by omega : _ ≤ 8 * q ^ (d_i + 3)).trans (Nat.mul_le_mul_right _ hq8)
      _ = q ^ (d_i + 4) := (pow_succ' q (d_i + 3)).symm
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hseed
  have hparam : Tendsto (GeneratorReindex.parameter σ) atTop atTop :=
    GeneratorReindex.parameter_tendsto σ
  have hlarge : ∀ᶠ n : ℕ in atTop,
      max (γ + 2) 4 ≤ GeneratorReindex.parameter σ n :=
    hparam.eventually (eventually_ge_atTop (max (γ + 2) 4))
  have hseedLarge : ∀ᶠ n : ℕ in atTop, K + 1 ≤ GeneratorReindex.parameter σ n :=
    hparam.eventually (eventually_ge_atTop (K + 1))
  have hgap : ∀ᶠ n : ℕ in atTop,
      2 * (d * Nat.log 2 (GeneratorReindex.parameter σ n)) ≤
        GeneratorReindex.parameter σ n := by
    have h := hparam.eventually (Nat.eventually_mul_log_le (2 * d) Nat.one_lt_two)
    simpa only [Nat.mul_assoc] using h
  have hfits0 : ∀ᶠ n : ℕ in atTop, σ 0 ≤ n := eventually_ge_atTop (σ 0)
  filter_upwards [hlarge, hseedLarge, hgap, hfits0] with n hlarge hseedLarge hgap hn
  let k := GeneratorReindex.parameter σ n
  let L := roCoreSeedLen imgLen d γ_core k
  have hlarge' : max (γ + 2) 4 ≤ k := by simpa only [k] using hlarge
  have hseedLarge' : K + 1 ≤ k := by simpa only [k] using hseedLarge
  have hkγ : γ + 2 ≤ k := (le_max_left _ _).trans hlarge'
  have hk4 : 4 ≤ k := (le_max_right _ _).trans hlarge'
  have hkseed : L ≤ k ^ (d_i + 4) := by
    have hK' : K ≤ k - 1 := by omega
    have h := hK (k - 1) hK'
    have hq : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
    have hL : L ≤ (k - 1) ^ (d_i + 4) := by simpa [L, hq] using h
    exact hL.trans (Nat.pow_le_pow_left (Nat.sub_le k 1) (d_i + 4))
  have hparamFits : σ k ≤ n := GeneratorReindex.parameter_fits hn
  have hLpos : 1 ≤ L := by
    dsimp [L]
    have := roCoreSeedLen_ge_succ imgLen d γ_core k
    omega
  have hpowpos : 1 ≤ (k + 1) ^ D := Nat.one_le_pow D (k + 1) (by omega)
  have hLfit : L ≤ n := by
    have hLσ : L ≤ σ k := by
      dsimp [σ]
      calc
        L = L * 1 := by simp
        _ ≤ L * (k + 1) ^ D := Nat.mul_le_mul_left L hpowpos
    exact hLσ.trans hparamFits
  have hpowerFit : (k + 1) ^ D ≤ n := by
    have hpowσ : (k + 1) ^ D ≤ σ k := by
      dsimp [σ]
      calc
        (k + 1) ^ D = 1 * (k + 1) ^ D := by simp
        _ ≤ L * (k + 1) ^ D := Nat.mul_le_mul_right _ hLpos
    exact hpowσ.trans hparamFits
  exact ⟨hkγ, hk4, hgap, hLfit, hkseed, hpowerFit⟩

/-- The full-generator truncation is the witness-machine output and has length close to the seed. -/
private theorem fullGenS_take_truncation
    {g : List Bool → List Bool} {imgLen : ℕ → ℕ} (σ : ℕ → ℕ)
    (d γ_core γ n c : ℕ) (z : List Bool)
    (hc : c ≤ γ + 1) (hz : z.length = n)
    (hblock : γ + 2 ≤ GeneratorReindex.parameter σ n)
    (hcore : roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ n) ≤ n)
    (hgap : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ n)) ≤
      GeneratorReindex.parameter σ n)
    (hn : 4 ≤ n) :
    let H : WitnessHeader :=
      ⟨d, γ_core, γ, GeneratorReindex.parameter σ n, Nat.log 2 n, c⟩
    let Gz := fullGenS σ g imgLen d γ_core γ z
    let y := Gz.take (Gz.length - c)
    y.length = n + γ * Nat.log 2 n - c ∧
      y = witnessOut g imgLen H z ∧
      1 ≤ y.length ∧ n ≤ y.length + 1 ∧ n ≤ 2 * y.length := by
  let k := GeneratorReindex.parameter σ n
  let L := roCoreSeedLen imgLen d γ_core k
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
  let Gz := fullGenS σ g imgLen d γ_core γ z
  let y := Gz.take (Gz.length - c)
  have hlog : 2 ≤ Nat.log 2 n := by
    exact Nat.le_log_of_pow_le (by norm_num) (by norm_num at hn ⊢; omega)
  have hL : L ≤ z.length := by simpa [L, k, hz] using hcore
  have hblock' : γ + 1 ≤ k := by omega
  have hcut : c ≤ L + γ * Nat.log 2 z.length := by
    have hLlower : γ + 1 ≤ L := by
      calc
        γ + 1 ≤ k := hblock'
        _ ≤ L := (Nat.le_succ k).trans (roCoreSeedLen_ge_succ imgLen d γ_core k)
    rw [hz]
    omega
  have hcut' : c ≤ roCoreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter σ z.length) + γ * Nat.log 2 z.length := by
    simpa [L, k, hz] using hcut
  have hL' : roCoreSeedLen imgLen d γ_core (GeneratorReindex.parameter σ z.length) ≤ z.length := by
    simpa [hz] using hL
  have hgap' : 2 * (d * Nat.log 2 (GeneratorReindex.parameter σ z.length)) ≤
      GeneratorReindex.parameter σ z.length := by
    simpa [hz] using hgap
  have hfull := fullGenS_take_eq_witnessOut σ g imgLen d γ_core γ c z hL' hgap' hcut'
  have hGlen : Gz.length = n + γ * Nat.log 2 n := by
    dsimp [Gz]
    rw [length_fullGenS, hz]
  have hcutG : c ≤ Gz.length := by
    by_cases hγ : γ = 0
    · simp only [hγ] at hc ⊢
      rw [hGlen]
      omega
    · have hγpos : 1 ≤ γ := Nat.one_le_iff_ne_zero.mpr hγ
      have hγlog : γ + 1 ≤ γ * Nat.log 2 n := by
        have hmul := Nat.mul_le_mul_left γ hlog
        omega
      rw [hGlen]
      omega
  have hylen : y.length = n + γ * Nat.log 2 n - c := by
    dsimp [y]
    simp only [List.length_take, hGlen]
    exact Nat.min_eq_left (Nat.sub_le _ _)
  have hywit : y = witnessOut g imgLen H z := by
    dsimp [y, Gz, H, k, L]
    simpa [hz] using hfull
  have hmlower : n - 1 ≤ y.length := by
    rw [hylen]
    by_cases hγ : γ = 0
    · simp [hγ] at hc ⊢
      omega
    · have hγpos : 1 ≤ γ := Nat.one_le_iff_ne_zero.mpr hγ
      have hγlog : γ + 1 ≤ γ * Nat.log 2 n := by
        have hmul := Nat.mul_le_mul_left γ hlog
        omega
      omega
  have hnm1 : n ≤ y.length + 1 := by omega
  have hmpos : 1 ≤ y.length := by omega
  have hn2m : n ≤ 2 * y.length := by omega
  exact ⟨hylen, hywit, hmpos, hnm1, hn2m⟩

/- The next three lemmas isolate the header-size estimate, the schedule's power absorption, and
the change from the seed length to the truncated output length. -/
/-! ### Runtime budget estimates -/

/-- The witness header size is bounded by the core seed power and seed logarithm. -/
private theorem fullGenS_runtime_header_size
    {imgLen : ℕ → ℕ} {e : ℕ}
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    (d γ_core γ : ℕ) {β : ℝ} :
    let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
    let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 →
      let k := GeneratorReindex.parameter σ n
      let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
      (H.hsize imgLen : ℝ) ≤
        6 * (k : ℝ) ^ (d_i + 4) + 5 * (Nat.log 2 n : ℝ) +
          (4 * d + 4 * γ_core + 6 * γ + 22 : ℝ) := by
  dsimp only
  have hblocks := fullGenS_block_bounds
    (e := e) (β := β) himg_le d γ_core γ
  filter_upwards [hblocks] with n hb
  intro c hc
  let k := GeneratorReindex.parameter
    (fun k => roCoreSeedLen imgLen d γ_core k *
      (k + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4)) n
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
  rcases hb with ⟨_, hk4, _, _, hLpow, _⟩
  have hLlower : k ≤ roCoreSeedLen imgLen d γ_core k := by
    have := roCoreSeedLen_ge_succ imgLen d γ_core k
    omega
  have hkSize : k.size ≤ k + 1 := by
    have hs := Nat.size_le_log_two_add_one k
    have hlog := Nat.log_le_self 2 k
    omega
  have hℓSize : (Nat.log 2 n).size ≤ Nat.log 2 n + 1 := by
    have hs := Nat.size_le_log_two_add_one (Nat.log 2 n)
    have hlog := Nat.log_le_self 2 (Nat.log 2 n)
    omega
  have hprod := length_encProd_eWitnessHeader H ([] : List Bool)
  simp only [List.length_nil] at hprod
  have hheader : (eWitnessHeader H).length ≤
      4 * d + 4 * γ_core + 4 * γ + 4 * k.size +
        4 * (Nat.log 2 n).size + 2 * c + 11 := by
    calc
      (eWitnessHeader H).length ≤
          (encProd eWitnessHeader encBits (H, ([] : List Bool))).length := by
        simp [encProd_apply, length_delimit]
        omega
      _ = 4 * d + 4 * γ_core + 4 * γ + 4 * k.size +
          4 * (Nat.log 2 n).size + 2 * c + 11 := by simpa [H] using hprod
  have hsizeNat : H.hsize imgLen ≤
      6 * roCoreSeedLen imgLen d γ_core k + 5 * Nat.log 2 n +
        (4 * d + 4 * γ_core + 6 * γ + 22) := by
    change (eWitnessHeader H).length + k + Nat.log 2 n +
        roCoreSeedLen imgLen d γ_core k + 1 ≤
      6 * roCoreSeedLen imgLen d γ_core k + 5 * Nat.log 2 n +
        (4 * d + 4 * γ_core + 6 * γ + 22)
    have hc' : 2 * c ≤ 2 * (γ + 1) := Nat.mul_le_mul_left 2 hc
    omega
  have hsizeReal : (H.hsize imgLen : ℝ) ≤
      6 * (roCoreSeedLen imgLen d γ_core k : ℝ) + 5 * (Nat.log 2 n : ℝ) +
        (4 * d + 4 * γ_core + 6 * γ + 22 : ℝ) := by
    exact_mod_cast hsizeNat
  have hLpowReal : (roCoreSeedLen imgLen d γ_core k : ℝ) ≤
      (k : ℝ) ^ (d_i + 4) := by
    exact_mod_cast hLpow
  have hpoly := mul_le_mul_of_nonneg_left hLpowReal (by norm_num : (0 : ℝ) ≤ 6)
  change (H.hsize imgLen : ℝ) ≤
    6 * (k : ℝ) ^ (d_i + 4) + 5 * (Nat.log 2 n : ℝ) +
      (4 * d + 4 * γ_core + 6 * γ + 22 : ℝ)
  linarith [hsizeReal, hpoly]

/-- The stretched schedule bounds the polynomial witness-header budget by a quarter of `n ^ β`. -/
private theorem fullGenS_runtime_power_bound
    {imgLen : ℕ → ℕ} {C e : ℕ} (hC : 1 ≤ C) (he : 1 ≤ e)
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    (d γ_core γ : ℕ) {β : ℝ} (hβ : 0 < β)
    (hsizeBound :
      let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
      let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
      ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 →
        let k := GeneratorReindex.parameter σ n
        let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
        (H.hsize imgLen : ℝ) ≤
          6 * (k : ℝ) ^ (d_i + 4) + 5 * (Nat.log 2 n : ℝ) +
            (4 * d + 4 * γ_core + 6 * γ + 22 : ℝ)) :
    let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
    let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 →
      let k := GeneratorReindex.parameter σ n
      let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
      C * (H.hsize imgLen : ℝ) ^ e ≤ (n : ℝ) ^ β / 4 := by
  let D : ℕ := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
  let σ : ℕ → ℕ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
  let q : ℕ := d_i + 4
  let p : ℕ := q * e
  let A : ℝ := (4 * d + 4 * γ_core + 6 * γ + 22 : ℝ)
  let Kbase : ℝ := (C : ℝ) * (3 : ℝ) ^ e
  let K1 : ℝ := Kbase * (6 : ℝ) ^ e
  let Q : ℝ := (Real.log 2)⁻¹
  let K2 : ℝ := Kbase * (5 : ℝ) ^ e * Q ^ e
  let K3 : ℝ := Kbase * A ^ e
  let δ : ℝ := β / (2 * (e : ℝ))
  dsimp only [D, σ] at hsizeBound ⊢
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hblocks := fullGenS_block_bounds
    (e := e) (β := β) himg_le d γ_core γ
  dsimp only [D, σ] at hblocks
  have hparam : Tendsto (GeneratorReindex.parameter σ) atTop atTop :=
    GeneratorReindex.parameter_tendsto σ
  have hKexp : 0 < 4 * β := by positivity
  have hNatKpow : Tendsto (fun k : ℕ => (k : ℝ) ^ (4 * β)) atTop atTop :=
    (tendsto_rpow_atTop hKexp).comp tendsto_natCast_atTop_atTop
  have hKshift : (fun k : ℕ => (k : ℝ) ^ (4 * β)) ≤ᶠ[atTop]
      (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (4 * β)) := by
    filter_upwards [] with k
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast Nat.le_succ k
  have hKparam : Tendsto
      (fun n : ℕ => ((GeneratorReindex.parameter σ n + 1 : ℕ) : ℝ) ^ (4 * β))
      atTop atTop :=
    (Filter.tendsto_atTop_mono' atTop hKshift hNatKpow).comp hparam
  have hKevent : ∀ᶠ n : ℕ in atTop,
      12 * K1 ≤ ((GeneratorReindex.parameter σ n + 1 : ℕ) : ℝ) ^ (4 * β) :=
    hKparam.eventually_ge_atTop (12 * K1)
  have hlogLittle : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ δ) :=
    (isLittleO_log_rpow_atTop hδ).comp_tendsto tendsto_natCast_atTop_atTop
  have hlogEvent : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    filter_upwards [hlogLittle.eventuallyLE, eventually_ge_atTop 1] with n hn hn1
    have hlogNonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn1)
    have hpowNonneg : 0 ≤ (n : ℝ) ^ δ := Real.rpow_nonneg (by positivity) δ
    simpa [Real.norm_of_nonneg hlogNonneg, Real.norm_of_nonneg hpowNonneg] using hn
  have hlogBudgetEvent : ∀ᶠ n : ℕ in atTop,
      12 * K2 ≤ (n : ℝ) ^ (β / 2) := by
    have h := (tendsto_rpow_atTop (by positivity : 0 < β / 2)).comp
      tendsto_natCast_atTop_atTop
    exact h.eventually_ge_atTop (12 * K2)
  have hconstEvent : ∀ᶠ n : ℕ in atTop, 12 * K3 ≤ (n : ℝ) ^ β := by
    have h := (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
    exact h.eventually_ge_atTop (12 * K3)
  let r : ℕ := (d_i + 4) * e
  have hceilBase : (r : ℝ) ≤ (Nat.ceil ((r : ℝ) / β) : ℝ) * β :=
    (div_le_iff₀ hβ).mp (Nat.le_ceil ((r : ℝ) / β))
  have hDexp : (p : ℝ) + 4 * β ≤ (D : ℝ) * β := by
    have hrp : p = r := by dsimp [p, q, r]
    rw [hrp, show D = Nat.ceil ((r : ℝ) / β) + 4 by rfl]
    push_cast
    nlinarith [hceilBase]
  have hδe : δ * (e : ℝ) = β / 2 := by
    dsimp [δ]
    field_simp
  have hδPow (n : ℕ) : ((n : ℝ) ^ δ) ^ e = (n : ℝ) ^ (β / 2) := by
    calc
      ((n : ℝ) ^ δ) ^ e = ((n : ℝ) ^ δ) ^ (e : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = (n : ℝ) ^ (δ * (e : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ) ^ (β / 2) := by rw [hδe]
  have hhalfPow (n : ℕ) :
      (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 2) = (n : ℝ) ^ β := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity)]
    congr 1; ring
  have hsumBound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      (x + y + z) ^ e ≤ (3 : ℝ) ^ e * (x ^ e + y ^ e + z ^ e) := by
    let f : ℕ → ℝ := fun i => if i = 0 then x else if i = 1 then y else z
    have hf : ∀ i ∈ Finset.range 3, 0 ≤ f i := by
      intro i hi
      simp only [f]
      split_ifs <;> positivity
    have hmean := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (s := Finset.range 3) (f := f) (p := (e : ℝ)) (by exact_mod_cast he) hf
    have hsum : (∑ i ∈ Finset.range 3, f i) = x + y + z := by
      norm_num [Finset.sum_range_succ, f]
    have hsumPow : (∑ i ∈ Finset.range 3, f i ^ e) =
        x ^ e + y ^ e + z ^ e := by
      norm_num [Finset.sum_range_succ, f]
    have hcastSub : (e : ℝ) - 1 = ((e - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub he]
      norm_num
    have hfirst : (x + y + z) ^ e ≤
        (3 : ℝ) ^ (e - 1) * (x ^ e + y ^ e + z ^ e) := by
      simpa [hsum, hsumPow, hcastSub, Real.rpow_natCast] using hmean
    calc
      (x + y + z) ^ e ≤ (3 : ℝ) ^ (e - 1) * (x ^ e + y ^ e + z ^ e) := hfirst
      _ ≤ (3 : ℝ) ^ e * (x ^ e + y ^ e + z ^ e) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le e 1)
  filter_upwards [hsizeBound, hblocks, hKevent, hlogEvent, hlogBudgetEvent,
    hconstEvent] with n hbsize hblk hK hlog hlogBudget hconst
  intro c hc
  let k := GeneratorReindex.parameter σ n
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
  rcases hblk with ⟨_, _, _, _, _, hfit⟩
  have hsize : (H.hsize imgLen : ℝ) ≤
      6 * (k : ℝ) ^ q + 5 * (Nat.log 2 n : ℝ) + A := by
    simpa [H, k, A, q, σ, D] using hbsize c hc
  let x : ℝ := 6 * (k : ℝ) ^ q
  let y : ℝ := 5 * (Nat.log 2 n : ℝ)
  let z : ℝ := A
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z, A]; positivity
  have hsizePow : (H.hsize imgLen : ℝ) ^ e ≤ (x + y + z) ^ e := by
    apply pow_le_pow_left₀ (by positivity) hsize
  have hmainBound : (C : ℝ) * (H.hsize imgLen : ℝ) ^ e ≤
      Kbase * (x ^ e + y ^ e + z ^ e) := by
    calc
      (C : ℝ) * (H.hsize imgLen : ℝ) ^ e ≤ (C : ℝ) * (x + y + z) ^ e :=
        mul_le_mul_of_nonneg_left hsizePow (by positivity)
      _ ≤ (C : ℝ) * ((3 : ℝ) ^ e * (x ^ e + y ^ e + z ^ e)) :=
        mul_le_mul_of_nonneg_left (hsumBound hx hy hz) (by positivity : 0 ≤ (C : ℝ))
      _ = Kbase * (x ^ e + y ^ e + z ^ e) := by dsimp [Kbase]; ring
  have hpowK : ((k : ℝ) ^ q) ^ e = (k : ℝ) ^ p := by
    exact_mod_cast (Nat.pow_mul k q e).symm
  have hxpow : x ^ e = (6 : ℝ) ^ e * (k : ℝ) ^ p := by
    dsimp [x]
    rw [mul_pow, hpowK]
  have hlogNat : (Nat.log 2 n : ℝ) ≤ (Real.log 2)⁻¹ * (n : ℝ) ^ δ := by
    have hlogb : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      simpa using (Real.natLog_le_logb n 2)
    calc
      (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := hlogb
      _ = Real.log (n : ℝ) / Real.log 2 := rfl
      _ ≤ (n : ℝ) ^ δ / Real.log 2 :=
        div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le
      _ = (Real.log 2)⁻¹ * (n : ℝ) ^ δ := by ring
  have hlogPow : (Nat.log 2 n : ℝ) ^ e ≤
      (Real.log 2)⁻¹ ^ e * (n : ℝ) ^ (β / 2) := by
    calc
      (Nat.log 2 n : ℝ) ^ e ≤ ((Real.log 2)⁻¹ * (n : ℝ) ^ δ) ^ e :=
        pow_le_pow_left₀ (by positivity) hlogNat e
      _ = (Real.log 2)⁻¹ ^ e * ((n : ℝ) ^ δ) ^ e := by rw [mul_pow]
      _ = (Real.log 2)⁻¹ ^ e * (n : ℝ) ^ (β / 2) := by rw [hδPow]
  have hlogBudget : Kbase * (5 : ℝ) ^ e * (Nat.log 2 n : ℝ) ^ e ≤
      (n : ℝ) ^ β / 12 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    calc
      (Kbase * (5 : ℝ) ^ e * (Nat.log 2 n : ℝ) ^ e) * 12 =
          12 * (Kbase * (5 : ℝ) ^ e * (Nat.log 2 n : ℝ) ^ e) := by ring
      _ ≤ (12 * Kbase * (5 : ℝ) ^ e) *
            ((Real.log 2)⁻¹ ^ e * (n : ℝ) ^ (β / 2)) := by
        calc
          12 * (Kbase * (5 : ℝ) ^ e * (Nat.log 2 n : ℝ) ^ e) =
              (12 * Kbase * (5 : ℝ) ^ e) * (Nat.log 2 n : ℝ) ^ e := by ring
          _ ≤ (12 * Kbase * (5 : ℝ) ^ e) *
                ((Real.log 2)⁻¹ ^ e * (n : ℝ) ^ (β / 2)) :=
            mul_le_mul_of_nonneg_left hlogPow (by positivity)
      _ = (12 * K2) * (n : ℝ) ^ (β / 2) := by dsimp [K2, Q]; ring
      _ ≤ (n : ℝ) ^ (β / 2) * (n : ℝ) ^ (β / 2) :=
        mul_le_mul_of_nonneg_right hlogBudget (by positivity)
      _ = (n : ℝ) ^ β := hhalfPow n
  have hconstBudget : K3 ≤ (n : ℝ) ^ β / 12 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    dsimp [K3]
    nlinarith [hconst]
  have hfitReal : (((k + 1 : ℕ) : ℝ) ^ D) ≤ (n : ℝ) := by
    have hfit' : (k + 1) ^ D ≤ n := by simpa [k, σ, D] using hfit
    exact_mod_cast hfit'
  let b : ℝ := ((k + 1 : ℕ) : ℝ)
  have hbbase : 1 ≤ b := by
    dsimp [b]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
  have hbD : b ^ ((D : ℝ) * β) = (b ^ D) ^ β := by
    rw [← Real.rpow_natCast b D, Real.rpow_mul (by positivity)]
  have hschedule : b ^ ((p : ℝ) + 4 * β) ≤ (n : ℝ) ^ β := by
    calc
      b ^ ((p : ℝ) + 4 * β) ≤ b ^ ((D : ℝ) * β) :=
        Real.rpow_le_rpow_of_exponent_le hbbase hDexp
      _ = (b ^ D) ^ β := hbD
      _ ≤ (n : ℝ) ^ β := Real.rpow_le_rpow (by positivity) hfitReal hβ.le
  have hsplit : b ^ (p : ℝ) * b ^ (4 * β) = b ^ ((p : ℝ) + 4 * β) :=
    (Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity)).symm
  have hkpow : (k : ℝ) ^ p ≤ b ^ p := by
    dsimp [b]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ k) p)
  have hkpowR : (k : ℝ) ^ p ≤ b ^ (p : ℝ) := by
    calc
      (k : ℝ) ^ p ≤ b ^ p := hkpow
      _ = b ^ (p : ℝ) := (Real.rpow_natCast b p).symm
  have hfirstBudget : K1 * (k : ℝ) ^ p ≤ (n : ℝ) ^ β / 12 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    calc
      (K1 * (k : ℝ) ^ p) * 12 = 12 * (K1 * (k : ℝ) ^ p) := by ring
      _ ≤ b ^ (p : ℝ) * b ^ (4 * β) := by
        calc
          12 * (K1 * (k : ℝ) ^ p) = (12 * K1) * (k : ℝ) ^ p := by ring
          _ ≤ (12 * K1) * b ^ (p : ℝ) :=
            mul_le_mul_of_nonneg_left hkpowR (by positivity)
          _ ≤ b ^ (4 * β) * b ^ (p : ℝ) := by
            exact mul_le_mul_of_nonneg_right hK (by positivity)
          _ = b ^ (p : ℝ) * b ^ (4 * β) := by ring
      _ = b ^ ((p : ℝ) + 4 * β) := hsplit
      _ ≤ (n : ℝ) ^ β := hschedule
  have htotal : K1 * (k : ℝ) ^ p +
      Kbase * (5 : ℝ) ^ e * (Nat.log 2 n : ℝ) ^ e + K3 ≤ (n : ℝ) ^ β / 4 := by
    linarith [hfirstBudget, hlogBudget, hconstBudget]
  change (C : ℝ) * (H.hsize imgLen : ℝ) ^ e ≤ (n : ℝ) ^ β / 4
  calc
    (C : ℝ) * (H.hsize imgLen : ℝ) ^ e ≤
        Kbase * (x ^ e + y ^ e + z ^ e) := hmainBound
    _ = K1 * (k : ℝ) ^ p +
        Kbase * (5 : ℝ) ^ e * (Nat.log 2 n : ℝ) ^ e + K3 := by
      dsimp [K1, Kbase, K3, x, y, z, A]
      rw [hxpow]
      ring
    _ ≤ (n : ℝ) ^ β / 4 := htotal

/-- For each permitted truncation, the seed length plus a quarter-power allowance fits the clock. -/
private theorem fullGenS_runtime_truncated_clock
    (γ : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 →
      let m := n + γ * Nat.log 2 n - c
      (n : ℝ) + (n : ℝ) ^ β / 4 ≤ (m : ℝ) + (m : ℝ) ^ β := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (nhds 1) := by
    convert tendsto_const_nhds.sub hinv using 1; simp
  have hfactor : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) ^ β) atTop (nhds 1) := by
    have h := (Real.continuousAt_rpow_const (1 : ℝ) β (Or.inl (by norm_num))).tendsto.comp hbase
    change Tendsto ((fun x : ℝ => x ^ β) ∘
      (fun n : ℕ => 1 - (n : ℝ)⁻¹)) atTop (nhds 1)
    rw [Real.one_rpow] at h
    exact h
  have hfactor_event : ∀ᶠ n : ℕ in atTop, (3 / 4 : ℝ) < (1 - (n : ℝ)⁻¹) ^ β :=
    hfactor.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  have hpow_event : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ β :=
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [hfactor_event, hpow_event, eventually_ge_atTop 4] with n hfactor hnβ hn4
  intro c hc
  let m := n + γ * Nat.log 2 n - c
  have hlog : 2 ≤ Nat.log 2 n := by
    exact Nat.le_log_of_pow_le (by norm_num) (by norm_num at hn4 ⊢; omega)
  have hm_lower : n - 1 ≤ m := by
    by_cases hγ : γ = 0
    · have hc' : c ≤ 1 := by simpa [hγ] using hc
      dsimp [m]
      omega
    · have hγpos : 1 ≤ γ := Nat.one_le_iff_ne_zero.mpr hγ
      have hmul := Nat.mul_le_mul_left γ hlog
      dsimp [m]
      omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnR
  have hfactor_nonneg : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr hinv_le
  have hbase_eq : (n : ℝ) - 1 = (n : ℝ) * (1 - (n : ℝ)⁻¹) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hfactor_eq : ((n - 1 : ℕ) : ℝ) ^ β =
      (n : ℝ) ^ β * (1 - (n : ℝ)⁻¹) ^ β := by
    rw [hsub_cast, hbase_eq, Real.mul_rpow (by positivity) hfactor_nonneg]
  have hm_cast : ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lower
  have hm_rpow : ((n - 1 : ℕ) : ℝ) ^ β ≤ (m : ℝ) ^ β :=
    Real.rpow_le_rpow (by positivity) hm_cast hβ.le
  have hnβ_nonneg : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  have hm_rpow_lower : (n : ℝ) ^ β / 2 ≤ (m : ℝ) ^ β := by
    calc
      (n : ℝ) ^ β / 2 ≤ (n : ℝ) ^ β * (1 - (n : ℝ)⁻¹) ^ β := by
        nlinarith [mul_le_mul_of_nonneg_left hfactor.le hnβ_nonneg]
      _ = ((n - 1 : ℕ) : ℝ) ^ β := hfactor_eq.symm
      _ ≤ (m : ℝ) ^ β := hm_rpow
  have hm_cast_lower : (n : ℝ) - 1 ≤ (m : ℝ) := by
    rw [← hsub_cast]
    exact hm_cast
  dsimp only [m]
  linarith

/-- The witness-machine budget is eventually absorbed by the `m + m ^ β` clock. -/
private theorem fullGenS_runtime_budget
    {imgLen : ℕ → ℕ} {C e : ℕ} (hC : 1 ≤ C) (he : 1 ≤ e)
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    (d γ_core γ : ℕ) {β : ℝ} (hβ : 0 < β) :
    let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
    let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 →
      let H : WitnessHeader :=
        ⟨d, γ_core, γ, GeneratorReindex.parameter σ n, Nat.log 2 n, c⟩
      let m := n + γ * Nat.log 2 n - c
      ((n + C * (H.hsize imgLen) ^ e : ℕ) : ℝ) ≤
        (m : ℝ) + (m : ℝ) ^ β := by
  let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
  let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
  dsimp only [D, σ]
  have hsizeBound := fullGenS_runtime_header_size
    (e := e) (β := β) himg_le d γ_core γ
  have hpower := fullGenS_runtime_power_bound
    hC he himg_le d γ_core γ hβ hsizeBound
  have hclock := fullGenS_runtime_truncated_clock γ hβ
  filter_upwards [hpower, hclock] with n hpow hclk
  intro c hc
  let k := GeneratorReindex.parameter σ n
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
  let m := n + γ * Nat.log 2 n - c
  have hpow' : C * (H.hsize imgLen : ℝ) ^ e ≤ (n : ℝ) ^ β / 4 := by
    simpa [H, k, σ, D, Nat.cast_add, Nat.cast_mul] using hpow c hc
  have hclk' : (n : ℝ) + (n : ℝ) ^ β / 4 ≤ (m : ℝ) + (m : ℝ) ^ β := by
    simpa [m] using hclk c hc
  change ((n + C * (H.hsize imgLen) ^ e : ℕ) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ β
  push_cast
  calc
    (n : ℝ) + C * (H.hsize imgLen : ℝ) ^ e =
        C * (H.hsize imgLen : ℝ) ^ e + n := by ring
    _ ≤ (n : ℝ) ^ β / 4 + (n : ℝ) := by linarith [hpow']
    _ = (n : ℝ) + (n : ℝ) ^ β / 4 := by ring
    _ ≤ (m : ℝ) + (m : ℝ) ^ β := hclk'

/-- The witness header and seed encode within the description-length bound. -/
private theorem fullGenS_description_length
    {imgLen : ℕ → ℕ} {c_sim : ℕ} {c_i d_i e : ℕ}
    (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    (d γ_core γ : ℕ) {β : ℝ} :
    let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
    let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
    let b := 4 * d + 4 * γ_core + 6 * γ + 21 + c_sim
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 →
      let H : WitnessHeader :=
        ⟨d, γ_core, γ, GeneratorReindex.parameter σ n, Nat.log 2 n, c⟩
      (encProd eWitnessHeader encBits (H, List.replicate n false)).length + c_sim ≤
        n + 2 * Nat.log 2 n + b := by
  have hblocks := fullGenS_block_bounds
    (e := e) (β := β) himg_le d γ_core γ
  have hloglog : ∀ᶠ n : ℕ in atTop, 4 * (Nat.log 2 n).size ≤ Nat.log 2 n + 4 := by
    have haux : ∀ᶠ q : ℕ in atTop, 4 * Nat.log 2 q ≤ q :=
      Nat.eventually_mul_log_le 4 Nat.one_lt_two
    filter_upwards [(Nat.tendsto_log_atTop Nat.one_lt_two).eventually haux] with n hn
    have hs := Nat.mul_le_mul_left 4 (Nat.size_le_log_two_add_one (Nat.log 2 n))
    omega
  filter_upwards [hblocks, hloglog] with n hb hloglog
  intro c hc
  let k := GeneratorReindex.parameter
    (fun k => roCoreSeedLen imgLen d γ_core k *
      (k + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4)) n
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
  have hk4 : (k + 1) ^ 4 ≤ n := by
    have hD : 4 ≤ Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4 := by omega
    have hpow := hb.2.2.2.2.2
    exact (Nat.pow_le_pow_right (by omega) hD).trans hpow
  have hkpos : k ≠ 0 := by
    have hklarge := hb.1
    omega
  have hpowlog : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hkpos
  have hpowbits : 2 ^ (4 * (k.size - 1)) ≤ n := by
    have hmul : 4 * (k.size - 1) = Nat.log 2 k * 4 := by
      have hsize := Nat.size_eq_log_two_add_one hkpos
      omega
    calc
      2 ^ (4 * (k.size - 1)) = 2 ^ (Nat.log 2 k * 4) := by rw [hmul]
      _ = (2 ^ Nat.log 2 k) ^ 4 := by rw [Nat.pow_mul]
      _ ≤ k ^ 4 := Nat.pow_le_pow_left hpowlog 4
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ n := hk4
  have hbitlen : 4 * k.size ≤ Nat.log 2 n + 4 := by
    have hlog := Nat.le_log_of_pow_le (by norm_num) hpowbits
    have hsize := Nat.size_eq_log_two_add_one hkpos
    omega
  have hbitlen' : 4 * (GeneratorReindex.parameter
      (fun q => roCoreSeedLen imgLen d γ_core q *
        (q + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4)) n).size ≤
      Nat.log 2 n + 4 := by simpa only [k] using hbitlen
  change (encProd eWitnessHeader encBits
      ((⟨d, γ_core, γ,
        GeneratorReindex.parameter (fun q => roCoreSeedLen imgLen d γ_core q *
          (q + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4)) n,
        Nat.log 2 n, c⟩ : WitnessHeader), List.replicate n false)).length + c_sim ≤
    n + 2 * Nat.log 2 n + (4 * d + 4 * γ_core + 6 * γ + 21 + c_sim)
  rw [length_encProd_eWitnessHeader, List.length_replicate]
  dsimp only
  omega

/-- Under the stretched schedule with `D = ⌈(d_i + 4) e / β⌉ + 4`, eventually in `n`, every
truncation `y` of `fullGenS` by `c ≤ γ + 1` bits of a seed of length `n` has length
`n + γ ⌊log₂ n⌋ - c` and satisfies `K^t(y) ≤ n + 2 ⌊log₂ n⌋ + b` for every
`t ≥ T_wit`, where `T_wit ≤ |y| + |y|^β`. -/
theorem timeBoundedAt_fullGenS_take_le {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    {C e c_sim : ℕ} (hC : 1 ≤ C) (he : 1 ≤ e)
    (hwit_tm : ∀ (H : WitnessHeader) (z : List Bool) {t : ℕ},
      z.length + C * (H.hsize imgLen) ^ e ≤ t →
      Cslib.Kolmogorov.timeBoundedAt t (witnessOut g imgLen H z) ≤
        (((encProd eWitnessHeader encBits (H, z)).length + c_sim : ℕ) : ℕ∞))
    {c_i d_i : ℕ} (himg_le : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i)
    (d γ_core γ : ℕ) {β : ℝ} (hβ : 0 < β) :
    let D := Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4
    let σ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
    let b := 4 * d + 4 * γ_core + 6 * γ + 21 + c_sim
    ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
      let Gz := fullGenS σ g imgLen d γ_core γ z
      let y := Gz.take (Gz.length - c)
      y.length = n + γ * Nat.log 2 n - c ∧
      ∃ T_wit : ℕ, (T_wit : ℝ) ≤ (y.length : ℝ) + (y.length : ℝ) ^ β ∧
        ∀ {t : ℕ}, T_wit ≤ t →
          Cslib.Kolmogorov.timeBoundedAt t y ≤ ((n + 2 * Nat.log 2 n + b : ℕ) : ℕ∞) := by
  dsimp only
  have hblocks := fullGenS_block_bounds
    (e := e) (β := β) himg_le d γ_core γ
  have hbudget := fullGenS_runtime_budget
    hC he himg_le d γ_core γ hβ
  have hdescription := fullGenS_description_length
    (c_sim := c_sim) (e := e) (β := β) himg_le d γ_core γ
  filter_upwards [hblocks, hbudget, hdescription, eventually_ge_atTop 4] with
      n hb htimeBudget hdescription hn
  intro c hc z hz
  let k := GeneratorReindex.parameter (fun k =>
    roCoreSeedLen imgLen d γ_core k *
      (k + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4)) n
  let H : WitnessHeader := ⟨d, γ_core, γ, k, Nat.log 2 n, c⟩
  let Gz := fullGenS (fun k =>
    roCoreSeedLen imgLen d γ_core k *
      (k + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4))
      g imgLen d γ_core γ z
  let y := Gz.take (Gz.length - c)
  have hblock : γ + 2 ≤ k := by simpa [k] using hb.1
  have hgap : 2 * (d * Nat.log 2 k) ≤ k := by
    simpa [k] using hb.2.2.1
  have hcore : roCoreSeedLen imgLen d γ_core k ≤ n := by
    simpa [k] using hb.2.2.2.1
  have htrunc := fullGenS_take_truncation
    (g := g) (imgLen := imgLen)
    (fun k => roCoreSeedLen imgLen d γ_core k *
      (k + 1) ^ (Nat.ceil ((((d_i + 4) * e : ℕ) : ℝ) / β) + 4))
    d γ_core γ n c z hc hz (by simpa [k] using hblock) (by simpa [k] using hcore)
    (by simpa [k] using hgap) hn
  dsimp only [k, H, Gz, y] at htrunc
  rcases htrunc with ⟨hylen, hywit, hypos, _, _⟩
  let T_wit := n + C * (H.hsize imgLen) ^ e
  have htimeBound : (T_wit : ℝ) ≤ (y.length : ℝ) + (y.length : ℝ) ^ β := by
    have h := htimeBudget c hc
    dsimp only [H] at h
    rw [hylen]
    exact h
  have hdescription' :
      (encProd eWitnessHeader encBits (H, z)).length + c_sim ≤
        n + 2 * Nat.log 2 n + (4 * d + 4 * γ_core + 6 * γ + 21 + c_sim) := by
    have h := hdescription c hc
    dsimp only [H, k] at h
    rw [length_encProd_eWitnessHeader] at h ⊢
    simp only [List.length_replicate] at h
    rw [hz]
    exact h
  have hdesc_cast :
      (((encProd eWitnessHeader encBits (H, z)).length + c_sim : ℕ) : ℕ∞) ≤
        ((n + 2 * Nat.log 2 n +
          (4 * d + 4 * γ_core + 6 * γ + 21 + c_sim) : ℕ) : ℕ∞) := by
    exact_mod_cast hdescription'
  refine ⟨hylen, T_wit, htimeBound, ?_⟩
  intro t ht
  have htime : n + C * (H.hsize imgLen) ^ e ≤ t := by
    simpa only [T_wit] using ht
  rw [hywit]
  have htime' : z.length + C * (H.hsize imgLen) ^ e ≤ t := by omega
  exact (hwit_tm H z htime').trans hdesc_cast

/-- Concrete linear-slack witness property for truncated outputs of `G` at budget
`m + ⌈m / k⌉ + c₀`. -/
def NearLinearWitness (G : List Bool → List Bool) (γ a k : ℕ) : Prop :=
  ∃ b c₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
    let y := (G z).take ((G z).length - c)
    Cslib.Kolmogorov.timeBoundedAt (y.length + (y.length + k - 1) / k + c₀) y ≤
      ((n + a * Nat.log 2 n + b : ℕ) : ℕ∞)

/-- A one-way function yields, for all `δ γ` and `β > 0`, a `(1 / n^δ, γ)`-conditional
entropy-preserving generator `G` such that for every `t` with `m + m^β ≤ t(m)` eventually, the
truncations of `G` on seeds of length `n` by `c ≤ γ + 1` bits eventually have
`K^t ≤ n + 2 ⌊log₂ n⌋ + b`. -/
theorem OneWay.exists_condEPPRG_timeBoundedNat_take_le
    {f : List Bool → List Bool} (hf : OneWay f) (δ γ : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ (G : List Bool → List Bool) (α b : ℕ),
      CondEPPRG G (fun n => 1 / (n : ℝ) ^ δ) γ α ∧
      ∀ t : ℕ → ℕ, (∀ᶠ m : ℕ in atTop, (m : ℝ) + (m : ℝ) ^ β ≤ t m) →
        ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
          Cslib.Kolmogorov.timeBoundedNat t ((G z).take ((G z).length - c)) ≤
            n + 2 * Nat.log 2 n + b := by
  obtain ⟨g, hg, hlen⟩ := OneWay.exists_lengthPreserving hf
  let imgLen : ℕ → ℕ := fun k => k
  have himgLen : ∀ x, (g x).length = imgLen x.length := by
    intro x
    simp [imgLen, hlen]
  have himgLen_poly : ComputableInPolyTime imgLen encUnary encUnary := by
    simpa [imgLen] using
      (ComputableInPolyTime.id' : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary)
  have himg_le : ∀ k, imgLen k ≤ 1 * (k + 1) ^ 1 := by
    intro k
    simp [imgLen]
  obtain ⟨C, e, c_sim, hC, he, hwit_tm⟩ :=
    exists_timeBoundedAt_witnessOut_le hg.polyTime himgLen_poly
  let D : ℕ := Nat.ceil ((((1 + 4) * e : ℕ) : ℝ) / β) + 4
  let E : ℕ := 1 + D + 5
  let γ_core : ℕ := γ * (2 * E)
  let d : ℕ := 2 * (E * (2 * δ + 4) + 4)
  let σ : ℕ → ℕ := fun k => roCoreSeedLen imgLen d γ_core k * (k + 1) ^ D
  let G : List Bool → List Bool := fullGenS σ g imgLen d γ_core γ
  let b : ℕ := 4 * d + 4 * γ_core + 6 * γ + 21 + c_sim
  have hcond : CondEPPRG G (fun n => 1 / (n : ℝ) ^ δ) γ (2 * d + 4) := by
    simpa [G, σ, d, γ_core, E, imgLen] using
      (OneWay.condEPPRG_fullGenS hg himgLen himgLen_poly himg_le δ γ D)
  have hfull := timeBoundedAt_fullGenS_take_le hC he hwit_tm himg_le d γ_core γ hβ
  have hfull' : ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
      let Gz := G z
      let y := Gz.take (Gz.length - c)
      y.length = n + γ * Nat.log 2 n - c ∧
        ∃ T_wit : ℕ, (T_wit : ℝ) ≤ (y.length : ℝ) + (y.length : ℝ) ^ β ∧
          ∀ {t : ℕ}, T_wit ≤ t →
            Cslib.Kolmogorov.timeBoundedAt t y ≤ ((n + 2 * Nat.log 2 n + b : ℕ) : ℕ∞) := by
    simpa [D, σ, b, G] using hfull
  refine ⟨G, 2 * d + 4, b, hcond, ?_⟩
  intro t ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
  filter_upwards [hfull', Filter.eventually_ge_atTop (max N 1 + γ + 1)] with n hn hlarge
  intro c hc z hz
  let y := (G z).take ((G z).length - c)
  have hdata := hn c hc z hz
  dsimp [y] at hdata
  obtain ⟨hylen, ⟨T_wit, hT, hK⟩⟩ := hdata
  have hm_ge : max N 1 ≤ y.length := by
    rw [hylen]
    omega
  have hmN : N ≤ y.length := (le_max_left N 1).trans hm_ge
  have hm_pos : 1 ≤ y.length := (le_max_right N 1).trans hm_ge
  have htime_real : (y.length : ℝ) + 1 ≤ (t y.length : ℝ) := by
    have hclock := hN y.length hmN
    have hpow : (1 : ℝ) ≤ (y.length : ℝ) ^ β :=
      Real.one_le_rpow (by exact_mod_cast hm_pos) (le_of_lt hβ)
    linarith
  have htime : y.length + 1 ≤ t y.length := by
    exact_mod_cast htime_real
  have hTnat : T_wit ≤ t y.length := by
    exact_mod_cast hT.trans (hN y.length hmN)
  have hKt : Cslib.Kolmogorov.timeBoundedAt (t y.length) y ≤
      ((n + 2 * Nat.log 2 n + b : ℕ) : ℕ∞) := by
    simpa [y] using (hK (t := t y.length) hTnat)
  exact (Cslib.Kolmogorov.timeBoundedNat_le_iff
    (Cslib.Kolmogorov.timeBounded_ne_top htime)).mpr hKt

private lemma exists_condEPPRG_nearLinearWitness_sqrt_budget (m k : ℕ) (hk : 0 < k) :
    (m : ℝ) + (m : ℝ) ^ (1 / 2 : ℝ) ≤
      ((m + (m + k - 1) / k + k : ℕ) : ℝ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmR : 0 ≤ (m : ℝ) := by positivity
  have hdivNat := Nat.div_add_mod (m + k - 1) k
  have hmod := Nat.mod_lt (m + k - 1) (by omega)
  have hceil : m ≤ ((m + k - 1) / k) * k := by
    rw [Nat.mul_comm _ k]
    omega
  have hdiv : (m : ℝ) / (k : ℝ) ≤ (((m + k - 1) / k : ℕ) : ℝ) := by
    rw [div_le_iff₀ hkR]
    exact_mod_cast hceil
  have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) / (k : ℝ) + k := by
    rw [← Real.sqrt_eq_rpow]
    have hsquare : Real.sqrt (m : ℝ) * (k : ℝ) ≤ (m : ℝ) + (k : ℝ) ^ 2 := by
      have hnonneg := sq_nonneg (Real.sqrt (m : ℝ) - (k : ℝ))
      nlinarith [Real.sq_sqrt hmR, Real.sqrt_nonneg (m : ℝ)]
    have hdiv' : Real.sqrt (m : ℝ) ≤ ((m : ℝ) + (k : ℝ) ^ 2) / (k : ℝ) :=
      (le_div_iff₀ hkR).2 hsquare
    calc
      Real.sqrt (m : ℝ) ≤ ((m : ℝ) + (k : ℝ) ^ 2) / (k : ℝ) := hdiv'
      _ = (m : ℝ) / (k : ℝ) + k := by
        rw [add_div, pow_two, mul_div_cancel_right₀ _ hkR.ne']
  push_cast
  linarith

/-- A one-way function yields, for all `δ γ` and `k > 0`, a `(1 / n^δ, γ)`-conditional
entropy-preserving generator with the near-linear witness property at budget
`m + ⌈m / k⌉ + c₀`. -/
theorem OneWay.exists_condEPPRG_nearLinearWitness
    {f : List Bool → List Bool} (hf : OneWay f) (δ γ k : ℕ) (hk : 0 < k) :
    ∃ (G : List Bool → List Bool) (α : ℕ),
      CondEPPRG G (fun n => 1 / (n : ℝ) ^ δ) γ α ∧ NearLinearWitness G γ 2 k := by
  obtain ⟨g, hg, hlen⟩ := OneWay.exists_lengthPreserving hf
  let imgLen : ℕ → ℕ := fun n => n
  have himgLen : ∀ x, (g x).length = imgLen x.length := by
    intro x
    simpa [imgLen] using hlen x
  have himgLen_poly : ComputableInPolyTime imgLen encUnary encUnary := by
    simpa [imgLen] using (ComputableInPolyTime.id' (encIn := encUnary))
  have himg_le : ∀ j, imgLen j ≤ 1 * (j + 1) ^ 1 := by
    intro j
    simp [imgLen]
  obtain ⟨C, e, c_sim, hC, he, hwit_tm⟩ :=
    exists_timeBoundedAt_witnessOut_le hg.polyTime himgLen_poly
  let β : ℝ := 1 / 2
  let D := Nat.ceil ((((1 + 4) * e : ℕ) : ℝ) / β) + 4
  let γ_core := γ * (2 * (1 + D + 5))
  let d := 2 * ((1 + D + 5) * (2 * δ + 4) + 4)
  let σ := fun j => roCoreSeedLen imgLen d γ_core j * (j + 1) ^ D
  let G := fullGenS σ g imgLen d γ_core γ
  let b := 4 * d + 4 * γ_core + 6 * γ + 21 + c_sim
  have hcond : CondEPPRG G (fun n => 1 / (n : ℝ) ^ δ) γ (2 * d + 4) := by
    simpa [G, σ, d, γ_core] using
      (OneWay.condEPPRG_fullGenS hg himgLen himgLen_poly himg_le δ γ D)
  have hlarge := timeBoundedAt_fullGenS_take_le (g := g) (imgLen := imgLen)
    hC he hwit_tm (c_i := 1) (d_i := 1) himg_le d γ_core γ (β := β) (by norm_num [β])
  refine ⟨G, 2 * d + 4, hcond, ?_⟩
  refine ⟨b, k, ?_⟩
  filter_upwards [hlarge] with n hn
  intro c hc z hz
  let y := (G z).take ((G z).length - c)
  have hy := hn c hc z hz
  have hy' : y.length = n + γ * Nat.log 2 n - c ∧
      ∃ T_wit : ℕ, (T_wit : ℝ) ≤ (y.length : ℝ) + (y.length : ℝ) ^ β ∧
        ∀ {t : ℕ}, T_wit ≤ t →
          Cslib.Kolmogorov.timeBoundedAt t y ≤ ((n + 2 * Nat.log 2 n + b : ℕ) : ℕ∞) := by
    simpa [y, G, σ, β, D, d, γ_core, b] using hy
  obtain ⟨_, T_wit, hT, hbound⟩ := hy'
  have hbudgetR : (T_wit : ℝ) ≤
      ((y.length + (y.length + k - 1) / k + k : ℕ) : ℝ) :=
    hT.trans (exists_condEPPRG_nearLinearWitness_sqrt_budget y.length k hk)
  have hbudget : T_wit ≤ y.length + (y.length + k - 1) / k + k := by
    exact_mod_cast hbudgetR
  simpa [y] using hbound hbudget

/-! ### The threshold reduction -/

/-- Arithmetic of the threshold reduction: under `2 d + a + 3 ≤ γ`, `c ≤ γ + 1`, `n` large and
`⌊log₂ n⌋ ≥ γ + 2 d + b + 6`, the truncated length `m = n + γ ⌊log₂ n⌋ - c` satisfies `n ≤ m`,
`4 ≤ m`, `4 m ≤ n²`, and the witness bound `n + a ⌊log₂ n⌋ + b` is below the threshold
`m - (2 ⌊log₂ n⌋ + 3) - d (⌊log₂ m⌋ + 1)`. -/
private theorem threshold_arith_bounds_log {γ d a b n c m : ℕ}
    (hγ : 2 * d + a + 3 ≤ γ) (hc_le : c ≤ γ + 1)
    (hn_4γ : 4 * (γ + 1) + 4 ≤ n) (hlog_n_ge : γ + 2 * d + b + 6 ≤ Nat.log 2 n)
    (hm_def : m = n + γ * Nat.log 2 n - c) :
    n ≤ m ∧ m ≤ n + γ * Nat.log 2 n ∧ 4 ≤ m ∧
      n + a * Nat.log 2 n + b < m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) ∧
      4 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
  set m₀ := n + γ * Nat.log 2 n with hm₀_def
  have hm_le_m₀ : m ≤ m₀ := by omega
  have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hm₀_le : m ≤ (γ + 1) * n := by nlinarith only [hm_le_m₀, hm₀_def, hlog_le]
  have hm_le_nat : 4 * m ≤ n * n := by
    calc
      4 * m ≤ 4 * ((γ + 1) * n) := Nat.mul_le_mul_left 4 hm₀_le
      _ = (4 * (γ + 1)) * n := (mul_assoc _ _ _).symm
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have hlog_m_le : Nat.log 2 m ≤ 2 * Nat.log 2 n + 1 := by
    have hn_lt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hm_lt_pow : m < 2 ^ (2 * Nat.log 2 n + 2) := by
      calc
        m ≤ n * n := by omega
        _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) :=
          Nat.mul_lt_mul'' hn_lt_pow hn_lt_pow
        _ = 2 ^ (2 * Nat.log 2 n + 2) := by rw [← pow_add]; congr 1; omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hm_lt_pow)
  have hbound_log :
      n + a * Nat.log 2 n + b + (2 * Nat.log 2 n + 3) +
          d * (Nat.log 2 m + 1) + c < n + γ * Nat.log 2 n := by
    nlinarith only [hγ, hc_le, hlog_n_ge, hlog_m_le]
  refine ⟨by omega, hm_le_m₀, by omega, by omega, ?_⟩
  exact_mod_cast hm_le_nat.trans_eq (sq n).symm

/-- Real-distribution bound of the threshold distinguisher: if every truncation by `c` bits of
`G` on seeds of length `n` has `K^t ≤ n + a ⌊log₂ n⌋ + b`, below the threshold, and the
conditional output has entropy at least `n - α ⌊log₂ n⌋`, then the threshold distinguisher built
from a heuristic `H` accepts `G` on the conditioning event with probability at most
`1 - 1 / m + 2^{m - (n - α ⌊log₂ n⌋ - c - 3)} (1 - p)`, where `p` is the one-sided
`d (⌊log₂ m⌋ + 1)`-approximation success probability of `H` on uniform strings of length `m`. -/
theorem condEPPRG_real_threshold_accept_le_of_take_le
    {G : List Bool → List Bool} {γ α d a b n c m : ℕ} {t : ℕ → ℕ}
    (hG_len : ∀ z : List Bool, (G z).length = z.length + γ * Nat.log 2 z.length)
    (hwit_n : ∀ z : List Bool, z.length = n →
      Cslib.Kolmogorov.timeBoundedNat t ((G z).take ((G z).length - c)) ≤
        n + a * Nat.log 2 n + b)
    (E_n : Finset (Cslib.BitString n)) (hE_n : E_n.Nonempty)
    (hn_ent : (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset E_n hE_n).map fun x =>
        Cslib.BitString.ofList (n + γ * Nat.log 2 n) (G (List.ofFn x))))
    (hlog_bound : (γ + 5) + α * Nat.log 2 n ≤ n)
    (hc_le : c ≤ γ + 1) (hm_def : m = n + γ * Nat.log 2 n - c)
    (hm_le_m₀ : m ≤ n + γ * Nat.log 2 n) (hm_pos : 1 ≤ m)
    (hKt_low : n + a * Nat.log 2 n + b < m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1))
    (H : List Bool → Cslib.ProbComp ℕ) :
    ((((PMF.uniformOfFinset E_n hE_n).map List.ofFn).map G).bind
      (fun y => let m := n + γ * Nat.log 2 n - c; Cslib.ProbComp.eval
        ((fun v => decide
          (m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) ≤ v)) <$>
          H (y.take m))) true).toReal ≤
      1 - 1 / (m : ℝ) +
      (2 : ℝ) ^ ((m : ℝ) - (((n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ)) - 3)) *
        (1 - (((Cslib.BitString.uniformList m).bind fun x =>
          (Cslib.ProbComp.eval (H x)).map fun v =>
            decide (Cslib.Kolmogorov.timeBoundedNat t x - d * (Nat.log 2 m + 1) ≤ v ∧
              v ≤ Cslib.Kolmogorov.timeBoundedNat t x)) true).toReal) := by
  set m₀ : ℕ := n + γ * Nat.log 2 n with hm₀_def
  set k : ℕ := 2 * Nat.log 2 n + 3 with hk_def
  set g_err : ℕ := d * (Nat.log 2 m + 1) with hg_err_def
  have hthr_eq : m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) =
      m - k - g_err := by
    simp only [← hk_def, ← hg_err_def]
  let p_full : PMF (Cslib.BitString m₀) :=
    (PMF.uniformOfFinset E_n hE_n).map fun x =>
      Cslib.BitString.ofList m₀ (G (List.ofFn x))
  let pG_dist : PMF (Cslib.BitString m) :=
    p_full.map fun y => Cslib.BitString.ofList m ((List.ofFn y).take m)
  have hpG_map :
      pG_dist.map List.ofFn =
        (((PMF.uniformOfFinset E_n hE_n).map List.ofFn).map G).map (List.take m) := by
    simp only [pG_dist, p_full, PMF.map_comp, Function.comp_def]
    congr 1 with x : 1
    simp [Cslib.BitString.ofFn_ofList, hG_len, ← hm₀_def, hm_le_m₀]
  have hreal_eq :
      ((((PMF.uniformOfFinset E_n hE_n).map List.ofFn).map G).bind fun y =>
        let m := n + γ * Nat.log 2 n - c
        Cslib.ProbComp.eval
          ((fun v => decide
            (m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) ≤ v)) <$> H (y.take m))) =
        (pG_dist.map List.ofFn).bind fun y =>
          (Cslib.ProbComp.eval (H y)).map fun v => decide (m - k - g_err ≤ v) := by
    simp only [hpG_map, pmf_norm, Cslib.ProbComp.eval_map, ← hm₀_def, ← hm_def, hthr_eq]
  set B : ℝ := (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ) with hB_def
  have hB3 : 3 ≤ B := by
    have hlog_real : ((γ : ℝ) + 5) + (α : ℝ) * (Nat.log 2 n : ℝ) ≤ n := by
      exact_mod_cast hlog_bound
    have hc_real : (c : ℝ) ≤ γ + 1 := by exact_mod_cast hc_le
    linarith only [hB_def, hlog_real, hc_real]
  have hent_pG : B ≤ PMF.entropy pG_dist := by
    have htake := Cslib.Probability.PMF.entropy_ofList_take_ge hm_le_m₀ p_full
    have hsub : ((m₀ - m : ℕ) : ℝ) = c := by
      exact_mod_cast (show m₀ - m = c by omega)
    linarith only [hB_def, hn_ent, htake, hsub]
  have hlow : ∀ y ∈ pG_dist.support,
      Cslib.Kolmogorov.timeBoundedNat t (List.ofFn y) < m - k - g_err := by
    intro y hy
    have hy' : List.ofFn y ∈ (pG_dist.map List.ofFn).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
    rw [hpG_map] at hy'
    supp_cases hy' with ⟨_, ⟨_, ⟨x, -, rfl⟩, rfl⟩, hwy⟩
    have htrunc_eq : (G (List.ofFn x)).take ((G (List.ofFn x)).length - c) = List.ofFn y := by
      rw [hG_len, List.length_ofFn, ← hm₀_def, ← hm_def, hwy]
    have hKt := hwit_n (List.ofFn x) List.length_ofFn
    rw [htrunc_eq] at hKt
    exact hKt.trans_lt hKt_low
  rw [hreal_eq]
  exact Cslib.Kolmogorov.generator_threshold_accept_le hm_pos hB3 hent_pG k g_err hlow
    (fun y => Cslib.ProbComp.eval (H y))

private def mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen
    (γ n : ℕ) : ℕ := n + γ * Nat.log 2 n

private theorem mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen_succ_le
    (γ n : ℕ) :
    mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ (n + 1) ≤
      mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ n + γ + 1 := by
  dsimp [mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen]
  linarith [Nat.mul_le_mul_left γ (Nat.log_add_one_le 2 n)]

private def mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen (γ m : ℕ) : ℕ :=
  Nat.findGreatest
    (fun k => mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ k ≤ m)
    m + 1

private theorem mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_lt_stretchLen_seedLen
    (γ m : ℕ) :
    m < mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ
        (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen γ m) ∧
      mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ
          (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen γ m) ≤
        m + γ + 1 := by
  let n₀ := Nat.findGreatest
    (fun k => mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ k ≤ m) m
  have hn₀_le_m : n₀ ≤ m := Nat.findGreatest_le m
  have hn₀_spec :
      mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ n₀ ≤ m :=
    Nat.findGreatest_spec
      (P := fun k =>
        mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ k ≤ m)
      (Nat.zero_le m)
      (by simp [mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen])
  have hgt :
      m < mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ (n₀ + 1) := by
    rcases hn₀_le_m.lt_or_eq with hlt | heq
    · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun k =>
          mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ k ≤ m)
        (Nat.lt_succ_self n₀) (by omega))
    · simp only [heq, mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen]
      omega
  exact ⟨hgt,
    (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen_succ_le γ n₀).trans
      (by omega)⟩

private theorem mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen_bound
    (γ m : ℕ) :
    m < (γ + 1) * mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen γ m := by
  have hgt :=
    (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_lt_stretchLen_seedLen γ m).1
  dsimp [mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen] at hgt
  nlinarith
    [Nat.log_le_self 2
      (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen γ m)]

private theorem mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_tendsto_seedLen
    (γ : ℕ) :
    Tendsto (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen γ)
      atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun N =>
    ⟨(γ + 1) * N, fun m hm => by_contra fun hlt => ?_⟩
  nlinarith
    [mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen_bound γ m]

private def mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdValue
    (γ d c n : ℕ) : ℕ :=
  let m := n + γ * Nat.log 2 n - c
  m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1)

private theorem
mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_computableInPolyTime_thresholdValue
    (γ d c : ℕ) :
    ComputableInPolyTime
      (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdValue
        γ d c)
      encUnary encUnary := by
  unfold mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdValue
  have hlog := ComputableInPolyTime.unary_log_two
  have hm := ComputableInPolyTime.unary_sub'
    (.unary_add' .id' (.unary_mul' (.const γ) hlog)) (.const c)
  exact ComputableInPolyTime.unary_sub'
    (hm.unary_sub' (.unary_add' (.unary_mul' (.const 2) hlog) (.const 3)))
    (.unary_mul' (.const d) (.unary_add' (hlog.comp hm) (.const 1)))

private noncomputable def
    mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher
    (γ d c : ℕ) (H : List Bool → ProbComp ℕ) :
    Distinguisher := fun n y =>
  (fun v => decide
    (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdValue
      γ d c n ≤ v)) <$>
    H (y.take (n + γ * Nat.log 2 n - c))

private theorem
    mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_isPPT_thresholdDistinguisher
    (γ d c : ℕ) {H : List Bool → ProbComp ℕ}
    (hH : IsPPTOn encBits encNat H) :
    IsPPT encBool
      (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher
        γ d c H) := by
  have hp1 := ComputableInPolyTime.fst encUnary encBits
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take (p.1 + γ * Nat.log 2 p.1 - c))
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (.snd encUnary encBits)
      (.unary_sub' (.unary_add' hp1
        (.unary_mul' (.const γ)
          (ComputableInPolyTime.unary_log_two.comp hp1))) (.const c))
  have hthr : ComputableInPolyTime
      (fun pair : (ℕ × List Bool) × ℕ =>
        mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdValue
          γ d c pair.1.1)
      (encProd (encProd encUnary encBits) encNat) encUnary :=
    (
mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_computableInPolyTime_thresholdValue
      γ d c).comp (hp1.comp (.fst _ _))
  refine (hH.preprocess hprep).map_with ?_
  simpa using hthr.unary_le' (hthr.binary_min_unary' (.snd _ _))

private theorem
mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_oneSided_succ_le_of_threshold_bounds
    {γ α n c m : ℕ} (hm4 : 4 ≤ m) (hn_pos : 1 ≤ n) (hm_ge_n : n ≤ m)
    (hm_le_nsq : 4 * (m : ℝ) ≤ (n : ℝ) ^ 2) (hm_add : m + c = n + γ * Nat.log 2 n)
    {p_succ p_ideal p_real : ℝ} (hp_succ_le : p_succ ≤ 1)
    (hclaim1 : p_succ - (2 : ℝ) ^ (-((2 * Nat.log 2 n + 3 : ℕ) : ℝ)) ≤ p_ideal)
    (hclaim2 : p_real ≤ 1 - 1 / (m : ℝ) +
      (2 : ℝ) ^ ((m : ℝ) - (((n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ)) - 3)) *
        (1 - p_succ))
    (hadv_diff : p_ideal - p_real ≤ 1 / (n : ℝ) ^ 2) :
    p_succ ≤ 1 - 1 / ((16 * (m + 1) ^ (γ + α + 2) : ℕ) : ℝ) := by
  by_contra! h_contra
  have hfail_nonneg : 0 ≤ 1 - p_succ := by linarith only [hp_succ_le]
  have hfail_lt : 1 - p_succ < 1 / ((16 * (m + 1) ^ (γ + α + 2) : ℕ) : ℝ) := by
    linarith only [h_contra]
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_pow : (2 : ℝ) ^ (-((2 * Nat.log 2 n + 3 : ℕ) : ℝ)) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hsq : 2 * n ^ 2 ≤ 2 ^ (2 * Nat.log 2 n + 3) := by
      calc
        2 * n ^ 2 = 2 * (n * n) := by ring
        _ ≤ 2 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn_lt.le hn_lt.le)
        _ = 2 ^ (2 * Nat.log 2 n + 3) := by rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (mod_cast hsq)
  set B : ℝ := (n : ℝ) - (α : ℝ) * (Nat.log 2 n : ℝ) - (c : ℝ) with hB_def
  have hexp_eq : (m : ℝ) - (B - 3) = (((γ + α) * Nat.log 2 n + 3 : ℕ) : ℝ) := by
    have hm_real : (m : ℝ) + (c : ℝ) = (n : ℝ) + (γ : ℝ) * (Nat.log 2 n : ℝ) := by
      exact_mod_cast hm_add
    rw [hB_def]; push_cast; linarith only [hm_real]
  have hexp_bound : (2 : ℝ) ^ ((m : ℝ) - (B - 3)) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ (γ + α) := by
    rw [hexp_eq, Real.rpow_natCast]
    have hpow_nat : 2 ^ ((γ + α) * Nat.log 2 n + 3) ≤ 8 * (m + 1) ^ (γ + α) := by
      have hlog_pow : 2 ^ Nat.log 2 n ≤ m + 1 :=
        (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans (by omega)
      calc
        2 ^ ((γ + α) * Nat.log 2 n + 3) = 8 * (2 ^ Nat.log 2 n) ^ (γ + α) := by
          rw [pow_add, mul_comm (γ + α), pow_mul, mul_comm]; rfl
        _ ≤ 8 * (m + 1) ^ (γ + α) := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hlog_pow _)
    exact_mod_cast hpow_nat
  have hq_cancel :
      (8 * ((m + 1 : ℕ) : ℝ) ^ (γ + α)) * (1 / ((16 * (m + 1) ^ (γ + α + 2) : ℕ) : ℝ)) =
        1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_add ((m : ℝ) + 1) (γ + α) 2]; field_simp [hm1]; ring
  have hprod_le :
      (2 : ℝ) ^ ((m : ℝ) - (B - 3)) * (1 - p_succ) ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
    (mul_le_mul hexp_bound hfail_lt.le hfail_nonneg (by positivity)).trans_eq hq_cancel
  have hfail_le_sq : 1 - p_succ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ (γ + α) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity : 8 * (m + 1) ^ (γ + α) ≠ 0)
    exact (le_mul_of_one_le_left hfail_nonneg h1).trans
      ((mul_le_mul_of_nonneg_left hfail_lt.le (by positivity)).trans_eq hq_cancel)
  have h_comb : 1 / (m : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 + 3 / (2 * (n : ℝ) ^ 2) := by
    have hdiv_add : 1 / (2 * (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2 = 3 / (2 * (n : ℝ) ^ 2) := by ring
    have hdiv_m : 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) + 1 / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) =
        1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    linarith only [hclaim1, hclaim2, hadv_diff, hk_pow, hprod_le, hfail_le_sq, hdiv_add, hdiv_m]
  have h1_lt : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 < 1 / (2 * (m : ℝ)) := by
    have h2m : 2 * m < (m + 1) ^ 2 := by nlinarith only [hm4]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast h2m)
  have h2_le : 3 / (2 * (n : ℝ) ^ 2) ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm_le_nsq]
  have h_half : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by ring
  linarith only [h_comb, h1_lt, h2_le, h_half]

/-- A `(1 / n², γ)`-conditional entropy-preserving generator whose truncations by `c ≤ γ + 1`
bits eventually have `K^t ≤ n + a ⌊log₂ n⌋ + b`, with `2 d + a + 3 ≤ γ` and `m + 1 ≤ t(m)`
eventually, makes `K^t` mildly hard on average to approximate from below within
`d (⌊log₂ n⌋ + 1)`. -/
theorem CondEPPRG.mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le
    {G : List Bool → List Bool} {γ α : ℕ} (d a b : ℕ) (hγ : 2 * d + a + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) {t : ℕ → ℕ}
    (ht : ∀ᶠ m : ℕ in atTop, m + 1 ≤ t m)
    (hwit : ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
      Cslib.Kolmogorov.timeBoundedNat t ((G z).take ((G z).length - c)) ≤
        n + a * Nat.log 2 n + b) :
    Cslib.Complexity.MildlyHardOnAverageToOneSidedApprox
      (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  obtain ⟨_, hG_len, E, hE, hG_sec, hG_ent⟩ := hG
  let q : Polynomial ℕ := Polynomial.C 16 * (Polynomial.X + 1) ^ (γ + α + 2)
  have hq_eval (m : ℕ) : q.eval m = 16 * (m + 1) ^ (γ + α + 2) := by simp [q]
  have hq_pos (m : ℕ) : 0 < q.eval m := by rw [hq_eval]; positivity
  refine ⟨q, hq_pos, fun H hH => ?_⟩
  have hall_sec : ∀ᶠ n : ℕ in atTop, ∀ c : Fin (γ + 2),
      (Game.advantage
        ((((PMF.uniformOfFinset (E n) (hE n)).map List.ofFn).map G).bind
          fun y => ProbComp.eval
            (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher
              γ d c.val H n y))
        ((BitString.uniformList (n + γ * Nat.log 2 n)).bind
          fun y => ProbComp.eval
            (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher
              γ d c.val H n y)) : ℝ) ≤ 1 / (n : ℝ) ^ 2 :=
    Filter.eventually_all.mpr fun c => hG_sec
      (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher
        γ d c.val H)
      (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_isPPT_thresholdDistinguisher
        γ d c.val hH)
  have h_ev_n : ∀ᶠ n : ℕ in atTop, ∀ (c : Fin (γ + 2)) (m : ℕ),
      m = n + γ * Nat.log 2 n - c.val →
      (((BitString.uniformList m).bind fun x =>
        (ProbComp.eval (H x)).map fun v =>
          decide (Cslib.Kolmogorov.timeBoundedNat t x - d * (Nat.log 2 m + 1) ≤ v ∧
            v ≤ Cslib.Kolmogorov.timeBoundedNat t x)) true).toReal ≤
        1 - 1 / ((q.eval m : ℕ) : ℝ) := by
    obtain ⟨N_t, hN_t⟩ := Filter.eventually_atTop.1 ht
    filter_upwards [hall_sec, hG_ent, hwit,
      eventually_ge_atTop (4 * (γ + 1) + 4),
      Nat.eventually_le_log (γ + 2 * d + b + 6) Nat.one_lt_two,
      Nat.eventually_add_mul_log_le (γ + 5) α Nat.one_lt_two,
      eventually_ge_atTop N_t] with
      n hn_sec hn_ent hn_wit hn_4γ hlog_n_ge hlog_bound hn_t c m hm_def
    have hc_le : c.val ≤ γ + 1 := Nat.le_of_lt_succ c.isLt
    obtain ⟨hm_ge_n, hm_le_m₀, hm4, hKt_low, hm_le_nsq⟩ :=
      threshold_arith_bounds_log hγ hc_le hn_4γ hlog_n_ge hm_def
    have hm_pos : 1 ≤ m := by omega
    have ht_ge_m : m + 1 ≤ t m := hN_t m (by omega)
    have hwit_n : ∀ z : List Bool, z.length = n →
        Cslib.Kolmogorov.timeBoundedNat t ((G z).take ((G z).length - c.val)) ≤
          n + a * Nat.log 2 n + b := fun z hz => hn_wit c.val hc_le z hz
    have hclaim2 := condEPPRG_real_threshold_accept_le_of_take_le hG_len hwit_n
      (E n) (hE n) hn_ent hlog_bound hc_le hm_def hm_le_m₀ hm_pos hKt_low H
    have hideal_eq :
        ((BitString.uniformList (n + γ * Nat.log 2 n)).bind fun y =>
          ProbComp.eval
            (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher
              γ d c.val H n y)) =
        (BitString.uniformList m).bind fun y =>
          (ProbComp.eval (H y)).map fun v =>
            decide (m - (2 * Nat.log 2 n + 3) - d * (Nat.log 2 m + 1) ≤ v) := by
      simp only [
        mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdDistinguisher,
        mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_thresholdValue,
        ProbComp.eval_map, ← hm_def, ← BitString.uniformList_take hm_le_m₀,
        PMF.bind_map]
      rfl
    have hclaim1 := Cslib.Kolmogorov.uniformList_threshold_accept_ge ht_ge_m
      (2 * Nat.log 2 n + 3)
      (d * (Nat.log 2 m + 1)) (fun y => ProbComp.eval (H y))
    have hadv := hn_sec c
    rw [Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, hideal_eq, abs_sub_comm] at hadv
    rw [hq_eval]
    exact
mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_oneSided_succ_le_of_threshold_bounds
      hm4 (by omega) hm_ge_n hm_le_nsq (by omega) (toReal_apply_le_one _ _)
      hclaim1 hclaim2 ((le_abs_self _).trans hadv)
  filter_upwards
      [(mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_tendsto_seedLen γ).eventually
        h_ev_n]
      with m hm
  obtain ⟨hseed_lt, hseed_le⟩ :=
    mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_lt_stretchLen_seedLen γ m
  exact hm ⟨mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_stretchLen γ
    (mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le_seedLen γ m) - m, by omega⟩
    m (Nat.sub_sub_self hseed_lt.le).symm

/-- Under `4 d + a + 3 ≤ γ`, the hypotheses of the one-sided reduction make `K^t` mildly hard on
average to approximate within `d (⌊log₂ n⌋ + 1)`. -/
theorem CondEPPRG.mildlyHardOnAverageToApprox_timeBoundedNat_of_take_le
    {G : List Bool → List Bool} {γ α : ℕ} (d a b : ℕ) (hγ : 4 * d + a + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α) {t : ℕ → ℕ}
    (ht : ∀ᶠ m : ℕ in atTop, m + 1 ≤ t m)
    (hwit : ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool, z.length = n →
      Cslib.Kolmogorov.timeBoundedNat t ((G z).take ((G z).length - c)) ≤
        n + a * Nat.log 2 n + b) :
    Cslib.Complexity.MildlyHardOnAverageToApprox
      (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  have hOne := CondEPPRG.mildlyHardOnAverageToOneSidedApprox_timeBoundedNat_of_take_le
    (2 * d) a b (by omega) hG ht hwit
  have hComputable : ComputableInPolyTime
      (fun x : List Bool => d * (Nat.log 2 x.length + 1)) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  exact Cslib.Complexity.MildlyHardOnAverageToOneSidedApprox.mildlyHardOnAverageToApprox
    hComputable (by simpa [Nat.mul_assoc] using hOne)

/-- A `(1 / n², γ)`-conditional entropy-preserving generator with the near-linear witness
property at budget `m + ⌈m / k⌉ + c₀` gives a constant `c₀` such that `K^t` is mildly hard on
average to approximate within `d ⌊log₂ n⌋` for every `t ≥ n + ⌈n / k⌉ + c₀`. -/
theorem CondEPPRG.exists_nearLinear_mildlyHardOnAverageToApprox_timeBoundedNat
    {G : List Bool → List Bool} {γ α : ℕ} (d a k : ℕ)
    (hγ : 4 * d + a + 3 ≤ γ)
    (hG : CondEPPRG G (fun n => 1 / (n : ℝ) ^ 2) γ α)
    (hwit : NearLinearWitness G γ a k) :
    ∃ c₀ : ℕ, ∀ {t : ℕ → ℕ},
      (∀ n, n + (n + k - 1) / k + c₀ ≤ t n) →
      Cslib.Complexity.MildlyHardOnAverageToApprox
        (fun n => d * Nat.log 2 n) (Cslib.Kolmogorov.timeBoundedNat t) := by
  obtain ⟨b, c₁, hwit'⟩ := hwit
  refine ⟨c₁ + 1, fun {t} ht => ?_⟩
  have ht_min : ∀ n, n + 1 ≤ t n := by
    intro n
    have h := ht n
    have hq : 1 ≤ (n + k - 1) / k + (c₁ + 1) := by
      simpa [Nat.add_assoc] using Nat.le_add_left 1 ((n + k - 1) / k + c₁)
    calc
      n + 1 ≤ n + ((n + k - 1) / k + (c₁ + 1)) := Nat.add_le_add_left hq n
      _ = n + (n + k - 1) / k + (c₁ + 1) := (Nat.add_assoc _ _ _).symm
      _ ≤ t n := h
  have hwit_t : ∀ᶠ n : ℕ in atTop, ∀ c : ℕ, c ≤ γ + 1 → ∀ z : List Bool,
      z.length = n →
        Cslib.Kolmogorov.timeBoundedNat t ((G z).take ((G z).length - c)) ≤
          n + a * Nat.log 2 n + b := by
    filter_upwards [hwit'] with n hn
    intro c hc z hz
    let y := (G z).take ((G z).length - c)
    have hbudget : y.length + (y.length + k - 1) / k + c₁ ≤ t y.length := by
      calc
        y.length + (y.length + k - 1) / k + c₁ ≤
            y.length + (y.length + k - 1) / k + (c₁ + 1) :=
          Nat.add_le_add_left (Nat.le_succ c₁) _
        _ ≤ t y.length := ht y.length
    have htime : y.length + 1 ≤ t y.length := by
      have h := ht y.length
      have hq : 1 ≤ (y.length + k - 1) / k + (c₁ + 1) := by
        simpa [Nat.add_assoc] using Nat.le_add_left 1 ((y.length + k - 1) / k + c₁)
      calc
        y.length + 1 ≤ y.length + ((y.length + k - 1) / k + (c₁ + 1)) :=
          Nat.add_le_add_left hq _
        _ = y.length + (y.length + k - 1) / k + (c₁ + 1) := (Nat.add_assoc _ _ _).symm
        _ ≤ t y.length := h
    have hK : Cslib.Kolmogorov.timeBounded t y ≤
        (n + a * Nat.log 2 n + b : ℕ∞) := by
      rw [Cslib.Kolmogorov.timeBounded_eq_timeBoundedAt]
      exact (Cslib.Kolmogorov.timeBoundedAt_anti hbudget).trans (hn c hc z hz)
    simpa [y] using
      (Cslib.Kolmogorov.timeBoundedNat_le_iff
        (Cslib.Kolmogorov.timeBounded_ne_top htime)).mpr hK
  exact Cslib.Complexity.MildlyHardOnAverageToApprox.mono
    (fun n => Nat.mul_le_mul_left d (Nat.le_succ (Nat.log 2 n)))
    (hG.mildlyHardOnAverageToApprox_timeBoundedNat_of_take_le d a b hγ
      (Filter.Eventually.of_forall ht_min) hwit_t)

/-! ### One-way functions imply hardness of near-linear `K^t` -/

/-- If one-way functions exist, then `K^t` is mildly hard on average to approximate within
`d (⌊log₂ n⌋ + 1)` for every `t` with `n + n^β ≤ t(n)` eventually (`β > 0`). -/
theorem OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_add_rpow_le
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) {β : ℝ} (hβ : 0 < β)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) + (n : ℝ) ^ β ≤ t n) :
    Cslib.Complexity.MildlyHardOnAverageToApprox
      (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  obtain ⟨G, α, b, hG, hwit⟩ :=
    hf.exists_condEPPRG_timeBoundedNat_take_le 2 (4 * d + 5) hβ
  have ht₁ : ∀ᶠ m : ℕ in atTop, m + 1 ≤ t m := by
    filter_upwards [ht, eventually_ge_atTop 1] with m hm hm₁
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₁
    have hpow : 1 ≤ (m : ℝ) ^ β := Real.one_le_rpow hmR hβ.le
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ (t m : ℝ) := by
      calc
        ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast Nat.cast_add m 1
        _ ≤ (m : ℝ) + (m : ℝ) ^ β := by linarith
        _ ≤ (t m : ℝ) := hm
    exact_mod_cast hcast
  exact hG.mildlyHardOnAverageToApprox_timeBoundedNat_of_take_le d 2 b le_rfl ht₁
    (hwit t ht)

/-- If one-way functions exist, then `K^t` is mildly hard on average for every `t` with
`n + n^β ≤ t(n)` eventually (`β > 0`). -/
theorem OneWay.mildlyHardOnAverage_timeBoundedNat_of_add_rpow_le
    {f : List Bool → List Bool} (hf : OneWay f) {β : ℝ} (hβ : 0 < β)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) + (n : ℝ) ^ β ≤ t n) :
    Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) := by
  exact (OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_add_rpow_le
    hf 0 hβ ht).mildlyHardOnAverage

/-- If one-way functions exist, then `K^t` is mildly hard on average to approximate within
`d (⌊log₂ n⌋ + 1)` for every `t` with `(1 + ε) n ≤ t(n)` eventually (`ε > 0`). -/
theorem OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    Cslib.Complexity.MildlyHardOnAverageToApprox
      (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  have hroot : ∀ᶠ n : ℕ in atTop, (n : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ) ≤ t n := by
    filter_upwards [ht, eventually_ge_atTop ⌈1 / ε ^ 2⌉₊] with n hn hnN
    have hn_real : (⌈1 / ε ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have hεn : 1 ≤ ε ^ 2 * (n : ℝ) := by
      simpa only [mul_comm] using
        (div_le_iff₀ (sq_pos_of_pos hε)).mp ((Nat.le_ceil (1 / ε ^ 2)).trans hn_real)
    have hsquare : (n : ℝ) ≤ (ε * (n : ℝ)) ^ 2 := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := by ring
        _ ≤ (ε ^ 2 * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hεn (Nat.cast_nonneg n)
        _ = (ε * (n : ℝ)) ^ 2 := by ring
    have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ε * (n : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_left (by positivity)).2 hsquare
    have hlin : (n : ℝ) + (n : ℝ) ^ (1 / 2 : ℝ) ≤ (1 + ε) * (n : ℝ) := by
      nlinarith only [hsqrt]
    exact hlin.trans hn
  exact hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_add_rpow_le d
    (β := (1 / 2 : ℝ)) (by norm_num) hroot

/-- If one-way functions exist, then `K^t` is mildly hard on average to approximate within
`d ⌈log₂ n⌉` for every `t` with `(1 + ε) n ≤ t(n)` eventually (`ε > 0`). -/
theorem OneWay.mildlyHardOnAverageToApprox_clog_timeBoundedNat_of_linear
    {f : List Bool → List Bool} (hf : OneWay f) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    Cslib.Complexity.MildlyHardOnAverageToApprox
      (fun n => d * Nat.clog 2 n) (Cslib.Kolmogorov.timeBoundedNat t) := by
  exact Cslib.Complexity.MildlyHardOnAverageToApprox.mono
    (fun n => Nat.mul_le_mul_left d (Cslib.Complexity.nat_clog_two_le_log_two_succ n))
    (OneWay.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear hf d hε ht)

/-- If one-way functions exist, then `K^t` is mildly hard on average for every `t` with
`(1 + ε) n ≤ t(n)` eventually (`ε > 0`). -/
theorem OneWay.mildlyHardOnAverage_timeBoundedNat_of_linear
    {f : List Bool → List Bool} (hf : OneWay f) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) := by
  exact (hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear 0 hε ht).mildlyHardOnAverage

/-! ### Equivalences -/

/-- If `t` is polynomial-time computable, `n + 1 ≤ t(n)` eventually and `K^t` is mildly hard on
average, then one-way functions exist. -/
theorem exists_oneWay_of_eventually_mildlyHardOnAverage_timeBoundedNat
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary)
    (ht : ∀ᶠ n : ℕ in atTop, n + 1 ≤ t n)
    (hK : Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t)) :
    ∃ F : List Bool → List Bool, OneWay F := by
  let t' : ℕ → ℕ := fun n => max (t n) (n + 1)
  have ht'_comp : ComputableInPolyTime t' encUnary encUnary := by
    simpa [t'] using ComputableInPolyTime.unary_max' ht_comp (by fun_prop)
  have ht'_ge : ∀ n, n + 1 ≤ t' n := by
    intro n
    exact le_max_right _ _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht
  have hK' : Cslib.Complexity.MildlyHardOnAverage
      (Cslib.Kolmogorov.timeBoundedNat t') := by
    unfold Cslib.Complexity.MildlyHardOnAverage
    exact Cslib.Complexity.MildlyHardOnAverageWith.mono
      (by
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        intro x hx v hv
        have heq : Cslib.Kolmogorov.timeBoundedNat t' x =
            Cslib.Kolmogorov.timeBoundedNat t x := by
          simp [Cslib.Kolmogorov.timeBoundedNat, Cslib.Kolmogorov.timeBounded,
            t', hx, max_eq_left (hN n hn)]
        simpa [heq] using hv)
      hK
  exact Cslib.Crypto.exists_oneWay_of_mildlyHardOnAverage_timeBoundedNat
    ht'_comp ht'_ge hK'

/-- For polynomial-time computable `t` with `(1 + ε) n ≤ t(n)` eventually (`ε > 0`), one-way
functions exist if and only if `K^t` is mildly hard on average. -/
theorem exists_oneWay_iff_mildlyHardOnAverage_timeBoundedNat_of_linear
    {t : ℕ → ℕ} (ht_comp : ComputableInPolyTime t encUnary encUnary) {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩
    exact hf.mildlyHardOnAverage_timeBoundedNat_of_linear hε ht
  · intro hK
    have ht_one : ∀ᶠ n : ℕ in atTop, n + 1 ≤ t n := by
      filter_upwards [ht, eventually_ge_atTop ⌈1 / ε⌉₊] with n hn hnN
      have hnR : (⌈1 / ε⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      have hεn : (1 / ε : ℝ) ≤ (n : ℝ) := (Nat.le_ceil (1 / ε)).trans hnR
      have hone : (1 : ℝ) ≤ ε * (n : ℝ) := by
        simpa only [mul_comm] using (div_le_iff₀ hε).mp hεn
      have hlinear : (n : ℝ) + 1 ≤ (1 + ε) * (n : ℝ) := by nlinarith
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (t n : ℝ) := by
        calc
          ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast Nat.cast_add n 1
          _ ≤ (1 + ε) * (n : ℝ) := hlinear
          _ ≤ (t n : ℝ) := hn
      exact_mod_cast hcast
    let t' : ℕ → ℕ := fun n => max (t n) (n + 1)
    have ht'_comp : ComputableInPolyTime t' encUnary encUnary := by
      exact ComputableInPolyTime.unary_max' ht_comp (by fun_prop)
    have ht'_ge : ∀ n, n + 1 ≤ t' n := fun n => le_max_right _ _
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ht_one
    have hK' : Cslib.Complexity.MildlyHardOnAverage
        (Cslib.Kolmogorov.timeBoundedNat t') := by
      unfold Cslib.Complexity.MildlyHardOnAverage at hK ⊢
      apply Cslib.Complexity.MildlyHardOnAverageWith.mono ?_ hK
      filter_upwards [eventually_ge_atTop N] with n hn
      intro x hx v hv
      have htn := max_eq_left (hN n hn)
      have htnx : t' x.length = t x.length := by simpa [t', hx] using htn
      have hval : Cslib.Kolmogorov.timeBoundedNat t' x =
          Cslib.Kolmogorov.timeBoundedNat t x := by
        simp [Cslib.Kolmogorov.timeBoundedNat, Cslib.Kolmogorov.timeBounded, htnx]
      simpa [hval] using hv
    exact exists_oneWay_of_mildlyHardOnAverage_timeBoundedNat ht'_comp ht'_ge hK'

/-- **Liu–Pass on the near-linear range.** One-way functions exist if and only if for every
`k > 0` there is `c₀` such that `K^t` is mildly hard on average for every polynomially bounded `t`
with `n + ⌈n / k⌉ + c₀ ≤ t(n)` for all `n`. -/
theorem exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverage_timeBoundedNat :
    (∃ f : List Bool → List Bool, Cslib.Crypto.OneWay f) ↔
      ∀ (k : ℕ), 0 < k → ∃ c₀ : ℕ, ∀ (t : ℕ → ℕ),
        Cslib.PolynomiallyBounded t →
        (∀ n, n + (n + k - 1) / k + c₀ ≤ t n) →
        Cslib.Complexity.MildlyHardOnAverage (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩ k hk
    refine ⟨0, ?_⟩
    intro t _ ht
    have hlinear : ∀ n : ℕ, (1 + 1 / (k : ℝ)) * (n : ℝ) ≤ t n := by
      intro (n : ℕ)
      let q : ℕ := (n + k - 1) / k
      have hdiv : q * k + (n + k - 1) % k = n + k - 1 := by
        simpa [q, Nat.mul_comm] using (Nat.div_add_mod (n + k - 1) k)
      have hmod : (n + k - 1) % k < k := Nat.mod_lt _ hk
      have hnq : n ≤ q * k := by omega
      have hratio : (n : ℝ) / (k : ℝ) ≤ (q : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hk)]
        exact_mod_cast hnq
      calc
        (1 + 1 / (k : ℝ)) * (n : ℝ) = (n : ℝ) + (n : ℝ) / (k : ℝ) := by ring
        _ ≤ (n : ℝ) + (q : ℝ) := by linarith only [hratio]
        _ ≤ (t n : ℝ) := by
          have hnat : n + q ≤ t n := by simpa [q] using ht n
          exact_mod_cast hnat
    exact hf.mildlyHardOnAverage_timeBoundedNat_of_linear
      (ε := 1 / (k : ℝ)) (by positivity) (Filter.Eventually.of_forall hlinear)
  · intro h
    obtain ⟨c₀, h₀⟩ := h 1 (by omega)
    let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (c₀ + 1)
    have heval (n : ℕ) : p.eval n = 2 * n + (c₀ + 1) := by
      simp [p]
    have hpoly : Cslib.PolynomiallyBounded (fun n => p.eval n) :=
      Cslib.PolynomiallyBounded.polynomial_eval p
    have hclock : ∀ n, n + 1 ≤ p.eval n := by
      intro n
      rw [heval]
      omega
    have hbudget : ∀ n, n + (n + 1 - 1) / 1 + c₀ ≤ p.eval n := by
      intro n
      have hdiv : (n + 1 - 1) / 1 = n := by omega
      rw [hdiv, heval]
      omega
    have hK : Cslib.Complexity.MildlyHardOnAverage
        (Cslib.Kolmogorov.timeBoundedNat fun n => p.eval n) :=
      h₀ (fun n => p.eval n) hpoly hbudget
    exact exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
      ⟨p, hclock, hK⟩

/-- One-way functions exist if and only if for all `d` and `k > 0` there is `c₀` such that `K^t`
is mildly hard on average to approximate within `d ⌊log₂ n⌋` for every polynomially bounded `t`
with `n + ⌈n / k⌉ + c₀ ≤ t(n)` for all `n`. -/
theorem exists_oneWay_iff_forall_nearLinear_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, Cslib.Crypto.OneWay f) ↔
      ∀ (d k : ℕ), 0 < k → ∃ c₀ : ℕ, ∀ (t : ℕ → ℕ),
        Cslib.PolynomiallyBounded t →
        (∀ n, n + (n + k - 1) / k + c₀ ≤ t n) →
        Cslib.Complexity.MildlyHardOnAverageToApprox
          (fun n => d * Nat.log 2 n) (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩ d k hk
    refine ⟨0, fun t _ ht => ?_⟩
    have hceil : ∀ n : ℕ, (n : ℝ) / (k : ℝ) ≤ (((n + k - 1) / k : ℕ) : ℝ) := by
      intro n
      have hdiv := Nat.div_add_mod (n + k - 1) k
      have hmod := Nat.mod_lt (n + k - 1) hk
      have hmul : n ≤ ((n + k - 1) / k) * k := by
        rw [Nat.mul_comm _ k]
        omega
      have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
      rw [div_le_iff₀ hkR]
      exact_mod_cast hmul
    have hlinear : ∀ n : ℕ, (1 + 1 / (k : ℝ)) * (n : ℝ) ≤ (t n : ℝ) := by
      intro n
      have htime := ht n
      have htimeR : (n : ℝ) + (((n + k - 1) / k : ℕ) : ℝ) ≤ (t n : ℝ) := by
        exact_mod_cast (by simpa using htime)
      calc
        (1 + 1 / (k : ℝ)) * (n : ℝ) = (n : ℝ) + (n : ℝ) / (k : ℝ) := by ring
        _ ≤ (n : ℝ) + (((n + k - 1) / k : ℕ) : ℝ) := by
          linarith [hceil n]
        _ ≤ (t n : ℝ) := htimeR
    have hlinEv : ∀ᶠ n : ℕ in atTop, (1 + 1 / (k : ℝ)) * (n : ℝ) ≤ t n :=
      Filter.Eventually.of_forall hlinear
    exact Cslib.Complexity.MildlyHardOnAverageToApprox.mono
      (fun n => Nat.mul_le_mul_left d (Nat.le_succ (Nat.log 2 n)))
      (hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear d
        (ε := 1 / (k : ℝ)) (by positivity) hlinEv)
  · intro h
    obtain ⟨c₀, hc₀⟩ := h 0 1 (by norm_num)
    let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (c₀ + 1)
    have hp_eval (n : ℕ) : p.eval n = 2 * n + (c₀ + 1) := by
      simp [p]
    have hp_poly : Cslib.PolynomiallyBounded (fun n : ℕ => p.eval n) :=
      Cslib.PolynomiallyBounded.polynomial_eval p
    have hp_budget : ∀ n : ℕ, n + (n + 1 - 1) / 1 + c₀ ≤ p.eval n := by
      intro n
      rw [hp_eval]
      omega
    have happrox := hc₀ (fun n : ℕ => p.eval n) hp_poly hp_budget
    have hK : Cslib.Complexity.MildlyHardOnAverage
        (Cslib.Kolmogorov.timeBoundedNat fun n : ℕ => p.eval n) := by
      simpa using happrox.mildlyHardOnAverage
    apply exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
    refine ⟨p, ?_, hK⟩
    intro n
    rw [hp_eval]
    omega

/-- One-way functions exist if and only if, for all `d` and `ε > 0`, `K^t` is mildly hard on
average to approximate within `d (⌊log₂ n⌋ + 1)` for every function `t` with `(1 + ε) n ≤ t(n)`
eventually. -/
theorem exists_oneWay_iff_forall_linear_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ t : ℕ → ℕ,
        (∀ᶠ n : ℕ in atTop, (1 + ε) * (n : ℝ) ≤ t n) →
        Cslib.Complexity.MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1)) (Cslib.Kolmogorov.timeBoundedNat t) := by
  constructor
  · rintro ⟨f, hf⟩ d ε hε t ht
    exact hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear d hε ht
  · intro h
    let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1
    have hp_eval (n : ℕ) : p.eval n = 2 * n + 1 := by
      simp [p]
    have hp_linear (n : ℕ) :
        (1 + (1 : ℝ)) * (n : ℝ) ≤ ((p.eval n : ℕ) : ℝ) := by
      rw [hp_eval]
      push_cast
      norm_num
    have hhard := h 0 1 (by norm_num) (fun n => p.eval n)
      (Filter.Eventually.of_forall hp_linear)
    have hhard' : Cslib.Complexity.MildlyHardOnAverage
        (Cslib.Kolmogorov.timeBoundedNat fun n => p.eval n) := by
      simpa using hhard.mildlyHardOnAverage
    apply exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
    exact ⟨p, (fun n => by rw [hp_eval]; omega), hhard'⟩

/-- One-way functions exist if and only if, for all `d` and `ε > 0`, `K^t` is mildly hard on
average to approximate within `d (⌊log₂ n⌋ + 1)` for every polynomial `t = p` with
`(1 + ε) n ≤ p(n)` for all `n`. -/
theorem exists_oneWay_iff_forall_linear_polynomial_mildlyHardOnAverageToApprox_timeBoundedNat :
    (∃ f : List Bool → List Bool, OneWay f) ↔
      ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ p : Polynomial ℕ,
        (∀ n : ℕ, (1 + ε) * (n : ℝ) ≤ ((p.eval n : ℕ) : ℝ)) →
        Cslib.Complexity.MildlyHardOnAverageToApprox
          (fun n => d * (Nat.log 2 n + 1))
          (Cslib.Kolmogorov.timeBoundedNat fun n => p.eval n) := by
  constructor
  · rintro ⟨f, hf⟩ d ε hε p hp
    exact hf.mildlyHardOnAverageToApprox_timeBoundedNat_of_linear d hε
      (Filter.Eventually.of_forall hp)
  · intro h
    let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1
    have hp_eval (n : ℕ) : p.eval n = 2 * n + 1 := by
      simp [p]
    have hp_clock : ∀ n : ℕ, n + 1 ≤ p.eval n := by
      intro n
      rw [hp_eval]
      omega
    have hp_linear : ∀ n : ℕ,
        (1 + (1 : ℝ)) * (n : ℝ) ≤ ((p.eval n : ℕ) : ℝ) := by
      intro n
      rw [hp_eval]
      push_cast
      norm_num
    have hhard := h 0 1 (by norm_num : (0 : ℝ) < 1) p hp_linear
    exact exists_oneWay_of_exists_mildlyHardOnAverage_timeBoundedNat
      ⟨p, hp_clock, hhard.mildlyHardOnAverage⟩

end Cslib.Crypto
