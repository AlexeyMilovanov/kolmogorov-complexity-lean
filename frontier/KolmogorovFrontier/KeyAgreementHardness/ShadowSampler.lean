/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowRun
-- Needs the `.eq_def` equations for `shadowParams` and `buildShadowTranscript`.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowRun
public import KolmogorovFrontier.KeyAgreementHardness.Normalization
public import KolmogorovFrontier.KeyAgreementHardness.GoldreichLevin
public import KolmogorovFrontier.KeyAgreementHardness.SamplerCoding
import KolmogorovFrontier.KeyAgreementConverse.Replay
import KolmogorovFrontier.InteractiveKC.Promise
public import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.Shared.TimeBoundedLifts
import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.Rows
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ListOption
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# The shadow-transcript sampler

The shadow transcript is sampled from uniform coins by one computable sampler. The transcript
determines its components, so the sampler puts small mass on every single shadow transcript; this is
why the shadow transcript is close to incompressible. The file also contains the error reduction for
promise problems that are decided on infinitely many slices.

## Main definitions

* `Cslib.Kolmogorov.shadowSamplerCoins`, `Cslib.Kolmogorov.shadowTranscriptSampler`: the sampler of
  shadow transcripts and its number of coins.

## Main results

* `Cslib.Kolmogorov.buildShadowTranscript_injective`: the shadow transcript determines its
  components.
* `Cslib.Kolmogorov.samplerLaw_shadowTranscriptSampler_le`: a shadow transcript has probability at
  most `4 / (RA RB) · 2^{-N₀}` under the sampler.
* `Cslib.Kolmogorov.computable_shadowTranscriptSampler`: the sampler and its coin length are
  computable.
* `Cslib.Complexity.exists_amplified_slice_solver_of_mem_ioPromiseBPP`: a promise problem in
  `IoPromiseBPP` has one polynomial-time verifier that errs with probability at most `2^{-m}` on
  infinitely many nonempty slices of length `m`.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Theorem 5.1 and
  Lemma 5.3.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Theorem 1.4.
-/

public section

open Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Kolmogorov Turing.MultiTapeTM.Universal

namespace Cslib.Kolmogorov

/-! ### The shadow-transcript sampler -/

/-- The number of coins of the shadow-transcript sampler. -/
def shadowSamplerCoins (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) : ℕ :=
  let sp := shadowParams P m C_N n
  sp.sA + sp.sB + (Nat.log 2 sp.sA + 1) + (Nat.log 2 sp.sB + 1) + sp.sA ^ 2 + sp.sA +
    sp.sB ^ 2 + sp.sB + sp.ℓ * sp.keyL

/-- The shadow-transcript sampler: from coins `rA, rB, αBits, βBits, h, wRaw, g, vRaw,
masksFlat` it runs `P` on `rA, rB`, decodes the guessed lengths `α ≤ sA + 1`, `β ≤ sB + 1`, and
returns the shadow transcript with digests `wRaw.take α`, `vRaw.take β` (or `[]` if a guess is
out of range). -/
def shadowTranscriptSampler (P : Cslib.Crypto.MachineProtocol) (D_P C_P m C_N n : ℕ)
    (coins : List Bool) : List Bool :=
  let sp := shadowParams P m C_N n
  let rA := coins.take sp.sA
  let c₁ := coins.drop sp.sA
  let rB := c₁.take sp.sB
  let c₂ := c₁.drop sp.sB
  let αBits := c₂.take (Nat.log 2 sp.sA + 1)
  let c₃ := c₂.drop (Nat.log 2 sp.sA + 1)
  let βBits := c₃.take (Nat.log 2 sp.sB + 1)
  let c₄ := c₃.drop (Nat.log 2 sp.sB + 1)
  let h := c₄.take (sp.sA ^ 2)
  let c₅ := c₄.drop (sp.sA ^ 2)
  let wRaw := c₅.take sp.sA
  let c₆ := c₅.drop sp.sA
  let g := c₆.take (sp.sB ^ 2)
  let c₇ := c₆.drop (sp.sB ^ 2)
  let vRaw := c₇.take sp.sB
  let masksFlat := c₇.drop sp.sB
  let α := Cslib.BitString.boundedBinaryValue (sp.sA + 1) αBits
  let β := Cslib.BitString.boundedBinaryValue (sp.sB + 1) βBits
  let π := ((jointRunFor P.alice ((sdNat sp.κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((sdNat sp.κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (sp.κ ^ D_P + C_P)).getD ([], [], [])).1
  if α ≤ sp.sA ∧ β ≤ sp.sB then
    buildShadowTranscript sp h (wRaw.take α) masksFlat g (vRaw.take β) π
  else []

/-- The shadow transcript determines its components when the blocks fit into `M`. -/
theorem buildShadowTranscript_injective (sp : ShadowParams)
    {h₁ w₁ mf₁ g₁ v₁ π₁ h₂ w₂ mf₂ g₂ v₂ π₂ : List Bool}
    (hh₁ : h₁.length = sp.sA ^ 2) (hw₁ : w₁.length ≤ sp.sA) (hmf₁ : mf₁.length = sp.ℓ * sp.keyL)
    (hg₁ : g₁.length = sp.sB ^ 2) (hv₁ : v₁.length ≤ sp.sB)
    (hh₂ : h₂.length = sp.sA ^ 2) (hw₂ : w₂.length ≤ sp.sA) (hmf₂ : mf₂.length = sp.ℓ * sp.keyL)
    (hg₂ : g₂.length = sp.sB ^ 2) (hv₂ : v₂.length ≤ sp.sB)
    (hlenA : sp.lenA = sp.sA ^ 2 + (sp.sA + 1) + sp.ℓ * sp.keyL)
    (hlenB : sp.lenB = sp.sB ^ 2 + (sp.sB + 1))
    (hM : sp.lenA ≤ sp.M ∧ sp.lenB ≤ sp.M)
    (heq : buildShadowTranscript sp h₁ w₁ mf₁ g₁ v₁ π₁ =
           buildShadowTranscript sp h₂ w₂ mf₂ g₂ v₂ π₂) :
    h₁ = h₂ ∧ w₁ = w₂ ∧ mf₁ = mf₂ ∧ g₁ = g₂ ∧ v₁ = v₂ ∧ π₁ = π₂ := by
  let blockA₁ := h₁ ++ wpad sp.sA w₁ ++ mf₁
  let blockA₂ := h₂ ++ wpad sp.sA w₂ ++ mf₂
  let blockB₁ := g₁ ++ wpad sp.sB v₁
  let blockB₂ := g₂ ++ wpad sp.sB v₂
  let paddedA₁ := blockA₁ ++ List.replicate (sp.M - blockA₁.length) false
  let paddedA₂ := blockA₂ ++ List.replicate (sp.M - blockA₂.length) false
  let paddedB₁ := blockB₁ ++ List.replicate (sp.M - blockB₁.length) false
  let paddedB₂ := blockB₂ ++ List.replicate (sp.M - blockB₂.length) false
  let inter₁ := interleave paddedA₁ paddedB₁
  let inter₂ := interleave paddedA₂ paddedB₂
  have hblockA₁ : blockA₁.length = sp.lenA := by
    simp only [blockA₁, List.length_append, hh₁, length_wpad hw₁, hmf₁, hlenA]
  have hblockA₂ : blockA₂.length = sp.lenA := by
    simp only [blockA₂, List.length_append, hh₂, length_wpad hw₂, hmf₂, hlenA]
  have hblockB₁ : blockB₁.length = sp.lenB := by
    simp only [blockB₁, List.length_append, hg₁, length_wpad hv₁, hlenB]
  have hblockB₂ : blockB₂.length = sp.lenB := by
    simp only [blockB₂, List.length_append, hg₂, length_wpad hv₂, hlenB]
  have hpaddedA₁ : paddedA₁.length = sp.M := by
    simp only [paddedA₁, List.length_append, List.length_replicate, hblockA₁]
    omega
  have hpaddedA₂ : paddedA₂.length = sp.M := by
    simp only [paddedA₂, List.length_append, List.length_replicate, hblockA₂]
    omega
  have hpaddedB₁ : paddedB₁.length = sp.M := by
    simp only [paddedB₁, List.length_append, List.length_replicate, hblockB₁]
    omega
  have hpaddedB₂ : paddedB₂.length = sp.M := by
    simp only [paddedB₂, List.length_append, List.length_replicate, hblockB₂]
    omega
  have hinterLen₁ : inter₁.length = 2 * sp.M := by
    dsimp [inter₁]
    rw [length_interleave (by rw [hpaddedA₁, hpaddedB₁]), hpaddedA₁]
  have hinterLen₂ : inter₂.length = 2 * sp.M := by
    dsimp [inter₂]
    rw [length_interleave (by rw [hpaddedA₂, hpaddedB₂]), hpaddedA₂]
  have hprefix₁ : (buildShadowTranscript sp h₁ w₁ mf₁ g₁ v₁ π₁).take (2 * sp.M) = inter₁ := by
    rw [buildShadowTranscript.eq_def]
    change (((inter₁ ++ List.replicate (2 * sp.padPairs) false) ++ π₁) ++
      List.replicate sp.padBit false).take (2 * sp.M) = inter₁
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [hinterLen₁]),
      List.take_of_length_le (by rw [hinterLen₁])]
  have hprefix₂ : (buildShadowTranscript sp h₂ w₂ mf₂ g₂ v₂ π₂).take (2 * sp.M) = inter₂ := by
    rw [buildShadowTranscript.eq_def]
    change (((inter₂ ++ List.replicate (2 * sp.padPairs) false) ++ π₂) ++
      List.replicate sp.padBit false).take (2 * sp.M) = inter₂
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [hinterLen₂]),
      List.take_of_length_le (by rw [hinterLen₂])]
  have hinter : inter₁ = inter₂ := by
    have h := congrArg (List.take (2 * sp.M)) heq
    rw [hprefix₁, hprefix₂] at h
    exact h
  have hpaddedA : paddedA₁ = paddedA₂ := by
    have h := congrArg evenBits hinter
    dsimp only [inter₁, inter₂] at h
    rw [evenBits_interleave (by rw [hpaddedA₁, hpaddedB₁]),
      evenBits_interleave (by rw [hpaddedA₂, hpaddedB₂])] at h
    exact h
  have hpaddedB : paddedB₁ = paddedB₂ := by
    have h := congrArg oddBits hinter
    dsimp only [inter₁, inter₂] at h
    rw [oddBits_interleave (by rw [hpaddedA₁, hpaddedB₁]),
      oddBits_interleave (by rw [hpaddedA₂, hpaddedB₂])] at h
    exact h
  have hA : blockA₁ = blockA₂ := by
    have h := hpaddedA
    have h' : blockA₁ ++ List.replicate (sp.M - sp.lenA) false =
        blockA₂ ++ List.replicate (sp.M - sp.lenA) false := by
      simpa only [paddedA₁, paddedA₂, hblockA₁, hblockA₂] using h
    exact List.append_cancel_right h'
  have hB : blockB₁ = blockB₂ := by
    have h := hpaddedB
    have h' : blockB₁ ++ List.replicate (sp.M - sp.lenB) false =
        blockB₂ ++ List.replicate (sp.M - sp.lenB) false := by
      simpa only [paddedB₁, paddedB₂, hblockB₁, hblockB₂] using h
    exact List.append_cancel_right h'
  have hh : h₁ = h₂ := by
    have h := congrArg (List.take (sp.sA ^ 2)) hA
    simpa only [blockA₁, blockA₂, List.append_assoc,
      List.take_left' hh₁, List.take_left' hh₂] using h
  have hArest : wpad sp.sA w₁ ++ mf₁ = wpad sp.sA w₂ ++ mf₂ := by
    have h : h₁ ++ (wpad sp.sA w₁ ++ mf₁) = h₂ ++ (wpad sp.sA w₂ ++ mf₂) := by
      simpa only [blockA₁, blockA₂, List.append_assoc] using hA
    rw [hh] at h
    exact List.append_cancel_left h
  have hwpad₁ : (wpad sp.sA w₁).length = sp.sA + 1 := length_wpad hw₁
  have hwpad₂ : (wpad sp.sA w₂).length = sp.sA + 1 := length_wpad hw₂
  have hwpad : wpad sp.sA w₁ = wpad sp.sA w₂ := by
    have h := congrArg (List.take (sp.sA + 1)) hArest
    rw [List.take_left' hwpad₁, List.take_left' hwpad₂] at h
    exact h
  have hw : w₁ = w₂ := by
    have h := congrArg unwpad hwpad
    simpa only [unwpad_wpad] using h
  have hmf : mf₁ = mf₂ := by
    have h : wpad sp.sA w₁ ++ mf₁ = wpad sp.sA w₁ ++ mf₂ := by
      simpa only [hw] using hArest
    exact List.append_cancel_left h
  have hg : g₁ = g₂ := by
    have h := congrArg (List.take (sp.sB ^ 2)) hB
    simpa only [blockB₁, blockB₂, List.append_assoc,
      List.take_left' hg₁, List.take_left' hg₂] using h
  have hBrest : wpad sp.sB v₁ = wpad sp.sB v₂ := by
    have h : g₁ ++ wpad sp.sB v₁ = g₂ ++ wpad sp.sB v₂ := by
      simpa only [blockB₁, blockB₂, List.append_assoc] using hB
    rw [hg] at h
    exact List.append_cancel_left h
  have hv : v₁ = v₂ := by
    have h := congrArg unwpad hBrest
    simpa only [unwpad_wpad] using h
  have hBuild : inter₁ ++ List.replicate (2 * sp.padPairs) false ++ π₁ ++
      List.replicate sp.padBit false =
    inter₂ ++ List.replicate (2 * sp.padPairs) false ++ π₂ ++
      List.replicate sp.padBit false := by
    simpa only [buildShadowTranscript.eq_def, inter₁, inter₂] using heq
  have htail : π₁ ++ List.replicate sp.padBit false =
      π₂ ++ List.replicate sp.padBit false := by
    have h := List.append_cancel_left (by
      simpa only [List.append_assoc, hinter] using hBuild)
    exact List.append_cancel_left h
  have hπ : π₁ = π₂ := List.append_cancel_right htail
  exact ⟨hh, hw, hmf, hg, hv, hπ⟩

/-- The product of the two transcript rectangle sizes is at most four times `2` to the sum of the
digest lengths. -/
private theorem card_product_le_four_pow_add
    {P : Cslib.Crypto.MachineProtocol} {m C_N n : ℕ} {π w v : List Bool}
    (hw : w.length = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card)
    (hv : v.length = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card) :
    (P.aliceCoins (shadowParams P m C_N n).κ π).card *
        (P.bobCoins (shadowParams P m C_N n).κ π).card ≤
      4 * 2 ^ (w.length + v.length) := by
  have hA : (P.aliceCoins (shadowParams P m C_N n).κ π).card ≤ 2 ^ (w.length + 1) := by
    rw [hw]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have hB : (P.bobCoins (shadowParams P m C_N n).κ π).card ≤ 2 ^ (v.length + 1) := by
    rw [hv]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  calc
    _ ≤ 2 ^ (w.length + 1) * 2 ^ (v.length + 1) := Nat.mul_le_mul hA hB
    _ = 4 * 2 ^ (w.length + v.length) := by rw [← Nat.pow_add]; ring

/-- Every list of length `k` is the list of values of a function from `Fin k`. -/
theorem samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists
    {k : ℕ} {l : List Bool} (hl : l.length = k) :
    ∃ f : Fin k → Bool, List.ofFn f = l := by
  subst hl
  exact ⟨fun i => l.get i, List.ofFn_get l⟩

/-- A list can be split into a prefix of any length at most its length and its suffix. -/
private theorem exists_list_prefix_suffix
    {L : List Bool} {k : ℕ} (hk : k ≤ L.length) :
    ∃ x y : List Bool, x.length = k ∧ y.length = L.length - k ∧ L = x ++ y :=
  ⟨L.take k, L.drop k, by simp; omega, by simp, (List.take_append_drop k L).symm⟩

/-- A coin list of the sampler's length splits into its nine input fields. -/
private theorem exists_sampler_coin_fields
    (P : Cslib.Crypto.MachineProtocol) (m C_N n : ℕ) {L : List Bool}
    (hL : L.length = shadowSamplerCoins P m C_N n) :
    ∃ rA rB αB βB h' wR g' vR mf' : List Bool,
      rA.length = (shadowParams P m C_N n).sA ∧ rB.length = (shadowParams P m C_N n).sB ∧
      αB.length = Nat.log 2 (shadowParams P m C_N n).sA + 1 ∧
      βB.length = Nat.log 2 (shadowParams P m C_N n).sB + 1 ∧
      h'.length = (shadowParams P m C_N n).sA ^ 2 ∧ wR.length = (shadowParams P m C_N n).sA ∧
      g'.length = (shadowParams P m C_N n).sB ^ 2 ∧ vR.length = (shadowParams P m C_N n).sB ∧
      mf'.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL ∧
      L = rA ++ (rB ++ (αB ++ (βB ++ (h' ++ (wR ++ (g' ++ (vR ++ mf'))))))) := by
  unfold shadowSamplerCoins at hL
  dsimp only at hL
  generalize shadowParams P m C_N n = sp at hL ⊢
  generalize sp.sA ^ 2 = q1 at hL ⊢
  generalize sp.sB ^ 2 = q2 at hL ⊢
  generalize sp.ℓ * sp.keyL = q3 at hL ⊢
  obtain ⟨rA, y1, h1, h1', e1⟩ :=
    exists_list_prefix_suffix
      (L := L) (k := sp.sA) (by omega)
  obtain ⟨rB, y2, h2, h2', e2⟩ :=
    exists_list_prefix_suffix
      (L := y1) (k := sp.sB) (by omega)
  obtain ⟨αB, y3, h3, h3', e3⟩ :=
    exists_list_prefix_suffix
      (L := y2) (k := Nat.log 2 sp.sA + 1) (by omega)
  obtain ⟨βB, y4, h4, h4', e4⟩ :=
    exists_list_prefix_suffix
      (L := y3) (k := Nat.log 2 sp.sB + 1) (by omega)
  obtain ⟨h', y5, h5, h5', e5⟩ :=
    exists_list_prefix_suffix
      (L := y4) (k := q1) (by omega)
  obtain ⟨wR, y6, h6, h6', e6⟩ :=
    exists_list_prefix_suffix
      (L := y5) (k := sp.sA) (by omega)
  obtain ⟨g', y7, h7, h7', e7⟩ :=
    exists_list_prefix_suffix
      (L := y6) (k := q2) (by omega)
  obtain ⟨vR, mf', h8, h8', e8⟩ :=
    exists_list_prefix_suffix
      (L := y7) (k := sp.sB) (by omega)
  refine ⟨rA, rB, αB, βB, h', wR, g', vR, mf', h1, h2, h3, h4, h5, h6, h7, h8, by omega, ?_⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

/-- The sampler reads the nine fields from a correctly sized concatenated coin list. -/
private theorem shadow_transcript_sampler_eq_of_coin_fields
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P m C_N n : ℕ)
    {rA rB αB βB h' wR g' vR mf' : List Bool}
    (hrA : rA.length = (shadowParams P m C_N n).sA)
    (hrB : rB.length = (shadowParams P m C_N n).sB)
    (hαB : αB.length = Nat.log 2 (shadowParams P m C_N n).sA + 1)
    (hβB : βB.length = Nat.log 2 (shadowParams P m C_N n).sB + 1)
    (hh' : h'.length = (shadowParams P m C_N n).sA ^ 2)
    (hwR : wR.length = (shadowParams P m C_N n).sA)
    (hg' : g'.length = (shadowParams P m C_N n).sB ^ 2)
    (hvR : vR.length = (shadowParams P m C_N n).sB) :
    shadowTranscriptSampler P D_P C_P m C_N n
        (rA ++ (rB ++ (αB ++ (βB ++ (h' ++ (wR ++ (g' ++ (vR ++ mf')))))))) =
      if Cslib.BitString.boundedBinaryValue ((shadowParams P m C_N n).sA + 1) αB ≤
            (shadowParams P m C_N n).sA ∧
          Cslib.BitString.boundedBinaryValue ((shadowParams P m C_N n).sB + 1) βB ≤
            (shadowParams P m C_N n).sB then
        buildShadowTranscript (shadowParams P m C_N n) h'
          (wR.take (Cslib.BitString.boundedBinaryValue ((shadowParams P m C_N n).sA + 1) αB))
          mf' g'
          (vR.take (Cslib.BitString.boundedBinaryValue ((shadowParams P m C_N n).sB + 1) βB))
          ((jointRunFor P.alice
            ((sdNat (shadowParams P m C_N n).κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
            P.bob ((sdNat (shadowParams P m C_N n).κ ++ rB).map
              Turing.MultiTapeTM.Universal.eBit)
            ((shadowParams P m C_N n).κ ^ D_P + C_P)).getD ([], [], [])).1
      else [] := by
  unfold shadowTranscriptSampler
  dsimp only
  rw [List.take_left' hrA, List.drop_left' hrA, List.take_left' hrB, List.drop_left' hrB,
    List.take_left' hαB, List.drop_left' hαB, List.take_left' hβB, List.drop_left' hβB,
    List.take_left' hh', List.drop_left' hh', List.take_left' hwR, List.drop_left' hwR,
    List.take_left' hg', List.drop_left' hg', List.take_left' hvR, List.drop_left' hvR]

/-- A shadow transcript with correctly sized fields is nonempty. -/
private theorem build_shadow_transcript_ne_nil
    (sp : ShadowParams) {h w masksFlat g v π : List Bool}
    (hh : h.length = sp.sA ^ 2) (hw : w.length ≤ sp.sA) (hmf : masksFlat.length = sp.ℓ * sp.keyL)
    (hg : g.length = sp.sB ^ 2) (hv : v.length ≤ sp.sB)
    (hlenA : sp.lenA = sp.sA ^ 2 + (sp.sA + 1) + sp.ℓ * sp.keyL)
    (hlenB : sp.lenB = sp.sB ^ 2 + (sp.sB + 1))
    (hM : sp.lenA ≤ sp.M ∧ sp.lenB ≤ sp.M) :
    buildShadowTranscript sp h w masksFlat g v π ≠ [] := by
  have hbA : (h ++ wpad sp.sA w ++ masksFlat).length = sp.lenA := by
    simp only [List.length_append, hh, length_wpad hw, hmf, hlenA]
  have hbB : (g ++ wpad sp.sB v).length = sp.lenB := by
    simp only [List.length_append, hg, length_wpad hv, hlenB]
  have hpA : ((h ++ wpad sp.sA w ++ masksFlat) ++
      List.replicate (sp.M - (h ++ wpad sp.sA w ++ masksFlat).length) false).length = sp.M := by
    simp only [List.length_append, List.length_replicate, hbA]
    omega
  have hpB : ((g ++ wpad sp.sB v) ++
      List.replicate (sp.M - (g ++ wpad sp.sB v).length) false).length = sp.M := by
    simp only [List.length_append, List.length_replicate, hbB]
    omega
  intro hnil
  simp only [buildShadowTranscript.eq_def, List.append_eq_nil_iff] at hnil
  have hlen := congrArg List.length hnil.1.1.1
  rw [length_interleave (by rw [hpA, hpB]), hpA] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- A coin list producing a given shadow transcript decomposes into transcript coins, canonical
digest-length encodings, fixed fields, and suffixes of the raw digest words. -/
private theorem exists_coin_fields_of_sampler_eq
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {m C_N n : ℕ} {π h w masksFlat g v : List Bool}
    (hw : w.length = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card)
    (hv : v.length = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card)
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hmf : masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL)
    {L : List Bool} (hL : L.length = shadowSamplerCoins P m C_N n)
    (hs : shadowTranscriptSampler P D_P C_P m C_N n L =
      buildShadowTranscript (shadowParams P m C_N n) h w masksFlat g v π) :
    ∃ (a : Fin (P.coinsA (shadowParams P m C_N n).κ) → Bool)
      (b : Fin (P.coinsB (shadowParams P m C_N n).κ) → Bool) (uw uv : List Bool),
      a ∈ P.aliceCoins (shadowParams P m C_N n).κ π ∧
      b ∈ P.bobCoins (shadowParams P m C_N n).κ π ∧
      uw.length = (shadowParams P m C_N n).sA - w.length ∧
      uv.length = (shadowParams P m C_N n).sB - v.length ∧
      L = List.ofFn a ++ (List.ofFn b ++
        (Cslib.BitString.binaryWord (Nat.log 2 (shadowParams P m C_N n).sA + 1) w.length ++
        (Cslib.BitString.binaryWord (Nat.log 2 (shadowParams P m C_N n).sB + 1) v.length ++
        (h ++ ((w ++ uw) ++ (g ++ ((v ++ uv) ++ masksFlat))))))) := by
  classical
  have hwle : w.length ≤ (shadowParams P m C_N n).sA := by
    rw [hw]
    calc
      Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card ≤
          Nat.log 2 (2 ^ (shadowParams P m C_N n).sA) :=
        Nat.log_mono_right (by
          calc (P.aliceCoins (shadowParams P m C_N n).κ π).card ≤
                Fintype.card (Fin (shadowParams P m C_N n).sA → Bool) :=
                  by simpa only [shadowParams.eq_def, ShadowParams.sA] using
                    (P.aliceCoins (shadowParams P m C_N n).κ π).card_le_univ
            _ = 2 ^ (shadowParams P m C_N n).sA := by simp)
      _ = (shadowParams P m C_N n).sA := Nat.log_pow (by decide) _
  have hvle : v.length ≤ (shadowParams P m C_N n).sB := by
    rw [hv]
    calc
      Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card ≤
          Nat.log 2 (2 ^ (shadowParams P m C_N n).sB) :=
        Nat.log_mono_right (by
          calc (P.bobCoins (shadowParams P m C_N n).κ π).card ≤
                Fintype.card (Fin (shadowParams P m C_N n).sB → Bool) :=
                  by simpa only [shadowParams.eq_def, ShadowParams.sB] using
                    (P.bobCoins (shadowParams P m C_N n).κ π).card_le_univ
            _ = 2 ^ (shadowParams P m C_N n).sB := by simp)
      _ = (shadowParams P m C_N n).sB := Nat.log_pow (by decide) _
  have hlenA : (shadowParams P m C_N n).lenA =
      (shadowParams P m C_N n).sA ^ 2 + ((shadowParams P m C_N n).sA + 1) +
        (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL := by
    rw [shadowParams.eq_def]
    simp only [sq]
  have hlenB : (shadowParams P m C_N n).lenB =
      (shadowParams P m C_N n).sB ^ 2 + ((shadowParams P m C_N n).sB + 1) := by
    rw [shadowParams.eq_def]
    simp only [sq]
  have hM : (shadowParams P m C_N n).lenA ≤ (shadowParams P m C_N n).M ∧
      (shadowParams P m C_N n).lenB ≤ (shadowParams P m C_N n).M :=
    ⟨by rw [shadowParams.eq_def]; exact le_max_left _ _,
      by rw [shadowParams.eq_def]; exact le_max_right _ _⟩
  obtain ⟨rA, rB, αB, βB, h', wR, g', vR, mf', hrA, hrB, hαB, hβB, hh', hwR, hg', hvR, hmf',
    hLeq⟩ := exists_sampler_coin_fields P m C_N n hL
  subst hLeq
  rw [shadow_transcript_sampler_eq_of_coin_fields P D_P C_P m
    C_N n hrA hrB hαB hβB hh' hwR hg' hvR] at hs
  generalize hα : Cslib.BitString.boundedBinaryValue ((shadowParams P m C_N n).sA + 1) αB = α
    at hs
  generalize hβ : Cslib.BitString.boundedBinaryValue ((shadowParams P m C_N n).sB + 1) βB = β
    at hs
  by_cases hc : α ≤ (shadowParams P m C_N n).sA ∧ β ≤ (shadowParams P m C_N n).sB
  swap
  · rw [ite_eq_right hc] at hs
    exact absurd hs.symm
      (build_shadow_transcript_ne_nil _ hh hwle hmf hg
        hvle hlenA hlenB hM)
  rw [ite_eq_left hc] at hs
  obtain ⟨hh_eq, hw_eq, hmf_eq, hg_eq, hv_eq, hπ_eq⟩ :=
    buildShadowTranscript_injective (shadowParams P m C_N n)
      hh' (by simp only [List.length_take]; omega) hmf' hg' (by simp only [List.length_take]; omega)
      hh hwle hmf hg hvle hlenA hlenB hM hs
  have hαw : α = w.length := by
    have := congrArg List.length hw_eq
    simp only [List.length_take] at this
    omega
  have hβv : β = v.length := by
    have := congrArg List.length hv_eq
    simp only [List.length_take] at this
    omega
  subst hh_eq hmf_eq hg_eq
  -- the two protocol coin vectors
  obtain ⟨a, rfl⟩ :=
    samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists
      (k := P.coinsA (shadowParams P m C_N n).κ)
      (by simpa only [shadowParams.eq_def, ShadowParams.sA] using hrA)
  obtain ⟨b, rfl⟩ :=
    samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists
      (k := P.coinsB (shadowParams P m C_N n).κ)
      (by simpa only [shadowParams.eq_def, ShadowParams.sB] using hrB)
  have hrun := jointRunFor_mono (hT (shadowParams P m C_N n).κ)
    (P.some_outcome_of_length (rA := List.ofFn a) (rB := List.ofFn b) hrA hrB)
  rw [hrun] at hπ_eq
  simp only [Option.getD_some] at hπ_eq
  have hmem := (P.outcome_mem_rect_iff (shadowParams P m C_N n).κ π a b).1.mp hπ_eq
  -- the canonical encodings of the guessed lengths
  have hαlt : w.length < 2 ^ (Nat.log 2 (shadowParams P m C_N n).sA + 1) :=
    lt_of_le_of_lt hwle (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hβlt : v.length < 2 ^ (Nat.log 2 (shadowParams P m C_N n).sB + 1) :=
    lt_of_le_of_lt hvle (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hαB_eq : αB = Cslib.BitString.binaryWord
      (Nat.log 2 (shadowParams P m C_N n).sA + 1) w.length := by
    apply Cslib.BitString.binaryValue_injective_of_length_eq
    · rw [hαB, Cslib.BitString.length_binaryWord hαlt]
    · rw [Cslib.BitString.binaryValue_binaryWord]
      rw [Cslib.BitString.boundedBinaryValue_eq] at hα
      omega
  have hβB_eq : βB = Cslib.BitString.binaryWord
      (Nat.log 2 (shadowParams P m C_N n).sB + 1) v.length := by
    apply Cslib.BitString.binaryValue_injective_of_length_eq
    · rw [hβB, Cslib.BitString.length_binaryWord hβlt]
    · rw [Cslib.BitString.binaryValue_binaryWord]
      rw [Cslib.BitString.boundedBinaryValue_eq] at hβ
      omega
  refine ⟨a, b, wR.drop α, vR.drop β, hmem.1, hmem.2, ?_, ?_, ?_⟩
  · simp only [List.length_drop]; omega
  · simp only [List.length_drop]; omega
  · have e1 : wR = w ++ wR.drop α := by
      have := List.take_append_drop α wR
      rw [hw_eq] at this
      exact this.symm
    have e2 : vR = v ++ vR.drop β := by
      have := List.take_append_drop β vR
      rw [hv_eq] at this
      exact this.symm
    rw [hαB_eq, hβB_eq, ← e1, ← e2]

/-- The number of coin strings producing a shadow transcript is bounded by the size of the
transcript rectangle times the possible suffixes of the two raw digest words. -/
private theorem sampler_fiber_card_le
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P : ℕ}
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {m C_N n : ℕ} {π h w masksFlat g v : List Bool}
    (hw : w.length = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card)
    (hv : v.length = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card)
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hmf : masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL) :
    (Finset.univ.filter fun c : Fin (shadowSamplerCoins P m C_N n) → Bool =>
      shadowTranscriptSampler P D_P C_P m C_N n (List.ofFn c) =
        buildShadowTranscript (shadowParams P m C_N n) h w masksFlat g v π).card ≤
      ((P.aliceCoins (shadowParams P m C_N n).κ π).card *
        (P.bobCoins (shadowParams P m C_N n).κ π).card) *
        2 ^ ((shadowParams P m C_N n).sA - w.length) *
        2 ^ ((shadowParams P m C_N n).sB - v.length) := by
  classical
  let fiber := Finset.univ.filter fun c : Fin (shadowSamplerCoins P m C_N n) → Bool =>
    shadowTranscriptSampler P D_P C_P m C_N n (List.ofFn c) =
      buildShadowTranscript (shadowParams P m C_N n) h w masksFlat g v π
  let T : Finset (((Fin (P.coinsA (shadowParams P m C_N n).κ) → Bool) ×
      (Fin (P.coinsB (shadowParams P m C_N n).κ) → Bool)) ×
      (Fin ((shadowParams P m C_N n).sA - w.length) → Bool) ×
      (Fin ((shadowParams P m C_N n).sB - v.length) → Bool)) :=
    (P.aliceCoins (shadowParams P m C_N n).κ π ×ˢ P.bobCoins (shadowParams P m C_N n).κ π) ×ˢ
      (Finset.univ ×ˢ Finset.univ)
  let G : (((Fin (P.coinsA (shadowParams P m C_N n).κ) → Bool) ×
      (Fin (P.coinsB (shadowParams P m C_N n).κ) → Bool)) ×
      (Fin ((shadowParams P m C_N n).sA - w.length) → Bool) ×
      (Fin ((shadowParams P m C_N n).sB - v.length) → Bool)) → List Bool :=
    fun x => List.ofFn x.1.1 ++ (List.ofFn x.1.2 ++
        (Cslib.BitString.binaryWord (Nat.log 2 (shadowParams P m C_N n).sA + 1) w.length ++
        (Cslib.BitString.binaryWord (Nat.log 2 (shadowParams P m C_N n).sB + 1) v.length ++
        (h ++ ((w ++ List.ofFn x.2.1) ++ (g ++ ((v ++ List.ofFn x.2.2) ++ masksFlat)))))))
  have hsub : fiber.image List.ofFn ⊆ T.image G := by
    intro L hL
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hL
    have hc' : shadowTranscriptSampler P D_P C_P m C_N n (List.ofFn c) =
        buildShadowTranscript (shadowParams P m C_N n) h w masksFlat g v π := by
      simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] using hc
    obtain ⟨a, b, uw, uv, ha, hb, huw, huv, hLeq⟩ :=
      exists_coin_fields_of_sampler_eq hT hw hv hh hg hmf
        (by simp) hc'
    obtain ⟨fu, hfu⟩ :=
      samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists huw
    obtain ⟨fv, hfv⟩ :=
      samplerLaw_shadowTranscriptSampler_le_fiberCount_ofFnExists huv
    refine Finset.mem_image.mpr ⟨((a, b), fu, fv), ?_, ?_⟩
    · simp only [T, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨ha, hb⟩
    · simp only [G, hfu, hfv]
      exact hLeq.symm
  calc
    fiber.card = (fiber.image List.ofFn).card :=
      (Finset.card_image_of_injective _ List.ofFn_injective).symm
    _ ≤ (T.image G).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = ((P.aliceCoins (shadowParams P m C_N n).κ π).card *
        (P.bobCoins (shadowParams P m C_N n).κ π).card) *
        2 ^ ((shadowParams P m C_N n).sA - w.length) *
        2 ^ ((shadowParams P m C_N n).sB - v.length) := by
      simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      ring

/-- Point-mass bound: a shadow transcript of a transcript `π` with digests of lengths
`⌊log₂ |A_π|⌋` and `⌊log₂ |B_π|⌋` has probability at most `4 / (RA RB) · 2^{-N₀}` under the
sampler. -/
theorem samplerLaw_shadowTranscriptSampler_le {P : Cslib.Crypto.MachineProtocol}
    {D_P C_P : ℕ} (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {m C_N n : ℕ} {π h w masksFlat g v : List Bool}
    (_hA : (P.aliceCoins (shadowParams P m C_N n).κ π).Nonempty)
    (_hB : (P.bobCoins (shadowParams P m C_N n).κ π).Nonempty)
    (hw : w.length = Nat.log 2 (P.aliceCoins (shadowParams P m C_N n).κ π).card)
    (hv : v.length = Nat.log 2 (P.bobCoins (shadowParams P m C_N n).κ π).card)
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hmf : masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL) :
    (samplerLaw (shadowTranscriptSampler P D_P C_P m C_N) (shadowSamplerCoins P m C_N) n
        (buildShadowTranscript (shadowParams P m C_N n) h w masksFlat g v π)).toReal ≤
      4 / ((shadowParams P m C_N n).RA * (shadowParams P m C_N n).RB : ℝ) *
        (2 : ℝ)⁻¹ ^ (shadowParams P m C_N n).N₀ := by
  let sp := shadowParams P m C_N n
  let A := P.aliceCoins sp.κ π
  let B := P.bobCoins sp.κ π
  let fiber := Finset.univ.filter fun c : Fin (shadowSamplerCoins P m C_N n) → Bool =>
    shadowTranscriptSampler P D_P C_P m C_N n (List.ofFn c) =
      buildShadowTranscript sp h w masksFlat g v π
  have hAcard : A.card ≤ 2 ^ sp.sA := by
    calc
      A.card ≤ Fintype.card (Fin sp.sA → Bool) := by
        simpa only [sp, shadowParams.eq_def, ShadowParams.sA] using A.card_le_univ
      _ = 2 ^ sp.sA := by simp
  have hBcard : B.card ≤ 2 ^ sp.sB := by
    calc
      B.card ≤ Fintype.card (Fin sp.sB → Bool) := by
        simpa only [sp, shadowParams.eq_def, ShadowParams.sB] using B.card_le_univ
      _ = 2 ^ sp.sB := by simp
  have hwle : w.length ≤ sp.sA := by
    rw [hw]
    calc
      Nat.log 2 A.card ≤ Nat.log 2 (2 ^ sp.sA) := Nat.log_mono_right hAcard
      _ = sp.sA := Nat.log_pow (by decide) _
  have hvle : v.length ≤ sp.sB := by
    rw [hv]
    calc
      Nat.log 2 B.card ≤ Nat.log 2 (2 ^ sp.sB) := Nat.log_mono_right hBcard
      _ = sp.sB := Nat.log_pow (by decide) _
  have hcount := sampler_fiber_card_le hT hw hv hh hg hmf
  have hlogs := card_product_le_four_pow_add
    (P := P) (m := m) (C_N := C_N) (n := n) (π := π) hw hv
  change (Finset.univ.filter (fun c : Fin (shadowSamplerCoins P m C_N n) → Bool =>
      shadowTranscriptSampler P D_P C_P m C_N n (List.ofFn c) =
        buildShadowTranscript sp h w masksFlat g v π)).card ≤ _ at hcount
  have hcount' : fiber.card ≤ 4 * 2 ^ (sp.sA + sp.sB) := by
    calc
      fiber.card ≤ (A.card * B.card) * 2 ^ (sp.sA - w.length) *
          2 ^ (sp.sB - v.length) := by
            simpa [A, B, fiber] using hcount
      _ ≤ (4 * 2 ^ (w.length + v.length)) * 2 ^ (sp.sA - w.length) *
          2 ^ (sp.sB - v.length) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlogs)
      _ = 4 * 2 ^ (sp.sA + sp.sB) := by
            have hp : 2 ^ (w.length + v.length) * 2 ^ (sp.sA - w.length) *
                2 ^ (sp.sB - v.length) =
                2 ^ ((w.length + v.length) + (sp.sA - w.length) + (sp.sB - v.length)) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
            calc
              _ = 4 * (2 ^ (w.length + v.length) * 2 ^ (sp.sA - w.length) *
                  2 ^ (sp.sB - v.length)) := by ring
              _ = 4 * 2 ^ ((w.length + v.length) + (sp.sA - w.length) +
                  (sp.sB - v.length)) := by rw [hp]
              _ = 4 * 2 ^ (sp.sA + sp.sB) := by congr 2; omega
  have hcoins : shadowSamplerCoins P m C_N n =
      (Nat.log 2 sp.sA + 1) + (Nat.log 2 sp.sB + 1) + sp.N₀ + sp.sA + sp.sB := by
    simp [shadowSamplerCoins, sp, shadowParams]
    ring
  have hmass := samplerLaw_apply (shadowTranscriptSampler P D_P C_P m C_N)
    (shadowSamplerCoins P m C_N) n (buildShadowTranscript sp h w masksFlat g v π)
  change ((samplerLaw (shadowTranscriptSampler P D_P C_P m C_N)
    (shadowSamplerCoins P m C_N) n (buildShadowTranscript sp h w masksFlat g v π)).toReal) ≤ _
  rw [hmass]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  have hcountReal : (fiber.card : ℝ) ≤ 4 * (2 : ℝ) ^ (sp.sA + sp.sB) := by
    exact_mod_cast hcount'
  calc
    (fiber.card : ℝ) / (2 : ℝ) ^ shadowSamplerCoins P m C_N n ≤
        (4 * (2 : ℝ) ^ (sp.sA + sp.sB)) /
          (2 : ℝ) ^ shadowSamplerCoins P m C_N n :=
      div_le_div_of_nonneg_right hcountReal (by positivity)
    _ = 4 / ((sp.RA * sp.RB : ℝ)) * (2 : ℝ)⁻¹ ^ sp.N₀ := by
      rw [hcoins]
      have hRA : (sp.RA : ℝ) = (2 : ℝ) ^ (Nat.log 2 sp.sA + 1) := by
        simp [sp, shadowParams, Cslib.Probability.dyadicSize]
      have hRB : (sp.RB : ℝ) = (2 : ℝ) ^ (Nat.log 2 sp.sB + 1) := by
        simp [sp, shadowParams, Cslib.Probability.dyadicSize]
      rw [hRA, hRB]
      field_simp
      simp only [pow_add]
      have hcancel (k : ℕ) : (1 / (2 : ℝ)) ^ k * (2 : ℝ) ^ k = 1 := by
        rw [div_eq_mul_inv, one_mul, ← mul_pow]
        norm_num
      have hExpanded : (2 : ℝ) ^ Nat.log 2 sp.sA * (2 : ℝ) ^ 1 *
          ((2 : ℝ) ^ Nat.log 2 sp.sB * (2 : ℝ) ^ 1) * (2 : ℝ) ^ sp.N₀ *
          (2 : ℝ) ^ sp.sA * (2 : ℝ) ^ sp.sB * (1 / (2 : ℝ)) ^ sp.N₀ =
          4 * (2 : ℝ) ^ sp.sA * (2 : ℝ) ^ sp.sB *
            (2 : ℝ) ^ Nat.log 2 sp.sA * (2 : ℝ) ^ Nat.log 2 sp.sB := by
        calc
          _ = 4 * ((2 : ℝ) ^ sp.sA * (2 : ℝ) ^ sp.sB *
              (2 : ℝ) ^ Nat.log 2 sp.sA * (2 : ℝ) ^ Nat.log 2 sp.sB) *
              ((1 / (2 : ℝ)) ^ sp.N₀ * (2 : ℝ) ^ sp.N₀) := by
                simp only [pow_one]
                ring
          _ = _ := by rw [hcancel]; ring
      calc
        _ = 4 * (2 : ℝ) ^ sp.sA * (2 : ℝ) ^ sp.sB *
            (2 : ℝ) ^ Nat.log 2 sp.sA * (2 : ℝ) ^ Nat.log 2 sp.sB := by
              simp only [pow_one]
              ring
        _ = _ := hExpanded.symm

/-- The sampler's coin length is polynomial-time computable from unary `n`. -/
private theorem shadow_sampler_coins_computable_in_poly_time
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (m C_N : ℕ) (hm : 1 ≤ m) :
    Turing.MultiTapeTM.ComputableInPolyTime (shadowSamplerCoins P m C_N)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  have hA : ComputableInPolyTime (fun n => (shadowParams P m C_N n).sA) encUnary encUnary :=
    computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sA) (by simp)
  have hB : ComputableInPolyTime (fun n => (shadowParams P m C_N n).sB) encUnary encUnary :=
    computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sB) (by simp)
  have hkey : ComputableInPolyTime (fun n => (shadowParams P m C_N n).keyL) encUnary encUnary :=
    computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.keyL) (by simp)
  have hℓ : ComputableInPolyTime (fun n => (shadowParams P m C_N n).ℓ) encUnary encUnary :=
    computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.ℓ) (by simp)
  have hlogA := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hA
  have hlogB := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hB
  have hone : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.const 1
  have hlogA1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogA hone
  have hlogB1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogB hone
  have hsum1 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hA hB
  have hsum2 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum1 hlogA1
  have hsum3 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum2 hlogB1
  have hA2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hA
  have hsum4 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum3 hA2
  have hsum5 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum4 hA
  have hB2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hB
  have hsum6 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum5 hB2
  have hsum7 := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum6 hB
  have hℓkey := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' hℓ hkey
  have hcoins := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsum7 hℓkey
  exact hcoins.of_enc_eq (by intro n; rfl)

/-- The sampler parses its coin word, runs the bounded joint interpreter, and assembles the shadow
transcript in polynomial time. -/
private theorem shadow_transcript_sampler_computable_in_poly_time
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P m C_N : ℕ) (hm : 1 ≤ m) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => shadowTranscriptSampler P D_P C_P m C_N p.1 p.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits := by
  let par := fun q : ℕ × List Bool => shadowParams P m C_N q.1
  let n := fun q : ℕ × List Bool => q.1
  let coins := fun q : ℕ × List Bool => q.2
  let sA := fun q => (par q).sA
  let sB := fun q => (par q).sB
  let κ := fun q => (par q).κ
  let keyL := fun q => (par q).keyL
  let ell := fun q => (par q).ℓ
  let maxBlock := fun q => (par q).M
  let pairPad := fun q => (par q).padPairs
  let bitPad := fun q => (par q).padBit
  let alphaLen := fun q => Nat.log 2 (sA q) + 1
  let betaLen := fun q => Nat.log 2 (sB q) + 1
  have hn : ComputableInPolyTime n (encProd encUnary encBits) encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hcoins : ComputableInPolyTime coins (encProd encUnary encBits) encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have hκ : ComputableInPolyTime κ (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.κ) (by simp)).comp hn
  have hsA : ComputableInPolyTime sA (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sA) (by simp)).comp hn
  have hsB : ComputableInPolyTime sB (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.sB) (by simp)).comp hn
  have hkey : ComputableInPolyTime keyL (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.keyL) (by simp)).comp hn
  have hell : ComputableInPolyTime ell (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.ℓ) (by simp)).comp hn
  have hmaxBlock : ComputableInPolyTime maxBlock (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.M) (by simp)).comp hn
  have hpairPad : ComputableInPolyTime pairPad (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.padPairs) (by simp)).comp hn
  have hbitPad : ComputableInPolyTime bitPad (encProd encUnary encBits) encUnary :=
    (computableInPolyTime_shadowParams hP m C_N hm (f := ShadowParams.padBit) (by simp)).comp hn
  have hlogA := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hsA
  have hlogB := (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const 2).comp hsB
  have hone : ComputableInPolyTime (fun _ : ℕ × List Bool => 1)
      (encProd encUnary encBits) encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 1
  have halphaLen : ComputableInPolyTime alphaLen (encProd encUnary encBits) encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogA hone
  have hbetaLen : ComputableInPolyTime betaLen (encProd encUnary encBits) encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hlogB hone
  let rA := fun q => (coins q).take (sA q)
  let c1 := fun q => (coins q).drop (sA q)
  let rB := fun q => (c1 q).take (sB q)
  let c2 := fun q => (c1 q).drop (sB q)
  let alphaBits := fun q => (c2 q).take (alphaLen q)
  let c3 := fun q => (c2 q).drop (alphaLen q)
  let betaBits := fun q => (c3 q).take (betaLen q)
  let c4 := fun q => (c3 q).drop (betaLen q)
  let h := fun q => (c4 q).take (sA q ^ 2)
  let c5 := fun q => (c4 q).drop (sA q ^ 2)
  let wRaw := fun q => (c5 q).take (sA q)
  let c6 := fun q => (c5 q).drop (sA q)
  let g := fun q => (c6 q).take (sB q ^ 2)
  let c7 := fun q => (c6 q).drop (sB q ^ 2)
  let vRaw := fun q => (c7 q).take (sB q)
  let masksFlat := fun q => (c7 q).drop (sB q)
  have hrA := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hcoins hsA
  have hc1 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hcoins hsA
  have hrB := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc1 hsB
  have hc2 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc1 hsB
  have hAlphaBits := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc2 halphaLen
  have hc3 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc2 halphaLen
  have hBetaBits := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc3 hbetaLen
  have hc4 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc3 hbetaLen
  have hsA2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsA
  have hh := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc4 hsA2
  have hc5 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc4 hsA2
  have hwRaw := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc5 hsA
  have hc6 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc5 hsA
  have hsB2 := (Turing.MultiTapeTM.ComputableInPolyTime.unary_pow 2).comp hsB
  have hg := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc6 hsB2
  have hc7 := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc6 hsB2
  have hvRaw := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hc7 hsB
  have hmasksFlat := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hc7 hsB
  have hcapA := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsA hone
  have hcapB := Turing.MultiTapeTM.ComputableInPolyTime.unary_add' hsB hone
  let alpha := fun q => Cslib.BitString.boundedBinaryValue (sA q + 1) (alphaBits q)
  let beta := fun q => Cslib.BitString.boundedBinaryValue (sB q + 1) (betaBits q)
  have halpha := Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    hcapA hAlphaBits
  have hbeta := Turing.MultiTapeTM.ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    hcapB hBetaBits
  let wordA := fun q => (wRaw q).take (alpha q)
  let wordB := fun q => (vRaw q).take (beta q)
  have hwordA := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hwRaw halpha
  have hwordB := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hvRaw hbeta
  have hsdNat :=
    Cslib.Kolmogorov.computableInPolyTime_sdNat_unary.comp hκ
  let inputA := fun q => Cslib.Kolmogorov.sdNat (κ q) ++ rA q
  let inputB := fun q => Cslib.Kolmogorov.sdNat (κ q) ++ rB q
  have hinputA := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hsdNat hrA
  have hinputB := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hsdNat hrB
  have hbudget : ComputableInPolyTime (fun q => (κ q) ^ D_P + C_P)
      (encProd encUnary encBits) encUnary := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D_P).comp hκ)
      (Turing.MultiTapeTM.ComputableInPolyTime.const C_P)
  have harg : ComputableInPolyTime
      (fun q : ℕ × List Bool =>
        (P.alice, (inputA q, (P.bob, (inputB q, (κ q) ^ D_P + C_P)))))
      (encProd encUnary encBits)
      (encProd Turing.MultiTapeTM.Universal.eDesc
        (encProd encBits
          (encProd Turing.MultiTapeTM.Universal.eDesc (encProd encBits encUnary)))) := by
    exact (Turing.MultiTapeTM.ComputableInPolyTime.const P.alice).prod
      (hinputA.prod
        ((Turing.MultiTapeTM.ComputableInPolyTime.const P.bob).prod (hinputB.prod hbudget)))
  have hrunOpt := Cslib.Kolmogorov.computableInPolyTime_jointRunFor.comp harg
  have hrun := Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput hrunOpt
    (Turing.MultiTapeTM.ComputableInPolyTime.const ([], [], []))
  have hπ :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst encBits
      (encProd encBits encBits)).comp hrun
  let π := fun q =>
    ((jointRunFor P.alice ((Cslib.Kolmogorov.sdNat (κ q) ++ rA q).map
      Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat (κ q) ++ rB q).map
        Turing.MultiTapeTM.Universal.eBit) ((κ q) ^ D_P + C_P)).getD ([], [], [])).1
  let blockA0 := fun q => h q ++ wpad (sA q) (wordA q)
  let blockA := fun q => blockA0 q ++ masksFlat q
  let blockB := fun q => g q ++ wpad (sB q) (wordB q)
  have hwpadA : ComputableInPolyTime (fun q => wpad (sA q) (wordA q))
      (encProd encUnary encBits) encBits := by
    have hlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hwordA
    have hzeros := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hsA hlen)
    have hmarker : ComputableInPolyTime (fun _ : ℕ × List Bool => [true])
        (encProd encUnary encBits) encBits := Turing.MultiTapeTM.ComputableInPolyTime.const [true]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hwordA
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hmarker hzeros)).of_enc_eq
        (by intro q; rfl)
  have hblockA0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hh hwpadA
  have hblockA := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hblockA0 hmasksFlat
  have hblockAlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hblockA
  have hblockApadN := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hmaxBlock hblockAlen
  have hblockApad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hblockApadN
  have hpaddedA := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hblockA hblockApad
  have hwpadB : ComputableInPolyTime (fun q => wpad (sB q) (wordB q))
      (encProd encUnary encBits) encBits := by
    have hlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hwordB
    have hzeros := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hsB hlen)
    have hmarker : ComputableInPolyTime (fun _ : ℕ × List Bool => [true])
        (encProd encUnary encBits) encBits := Turing.MultiTapeTM.ComputableInPolyTime.const [true]
    exact (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hwordB
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hmarker hzeros)).of_enc_eq
        (by intro q; rfl)
  have hblockB := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hg hwpadB
  have hblockBlen := Turing.MultiTapeTM.ComputableInPolyTime.length_bits_comp hblockB
  have hblockBpadN := Turing.MultiTapeTM.ComputableInPolyTime.unary_sub' hmaxBlock hblockBlen
  have hblockBpad := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hblockBpadN
  have hpaddedB := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hblockB hblockBpad
  have hinter := computableInPolyTime_interleave.comp (hpaddedA.prod hpaddedB)
  have htwo : ComputableInPolyTime (fun _ : ℕ × List Bool => 2)
      (encProd encUnary encBits) encUnary := Turing.MultiTapeTM.ComputableInPolyTime.const 2
  have htwoPadPairs := Turing.MultiTapeTM.ComputableInPolyTime.unary_mul' htwo hpairPad
  have hpairPadBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp htwoPadPairs
  have htrans0 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hinter hpairPadBits
  have htrans1 := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend htrans0 hπ
  have hbitPadBits := (Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate false).comp hbitPad
  have htrans := Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend htrans1 hbitPadBits
  have hbuilt : ComputableInPolyTime
      (fun q => buildShadowTranscript (par q) (h q) (wordA q) (masksFlat q)
        (g q) (wordB q) (π q)) (encProd encUnary encBits) encBits := by
    exact htrans.of_enc_eq (by intro q; rfl)
  have hguardA := Turing.MultiTapeTM.ComputableInPolyTime.unary_le' halpha hsA
  have hguardB := Turing.MultiTapeTM.ComputableInPolyTime.unary_le' hbeta hsB
  have hguard0 := Turing.MultiTapeTM.ComputableInPolyTime.bool_and' hguardA hguardB
  have hguard : ComputableInPolyTime
      (fun q => decide (alpha q ≤ sA q ∧ beta q ≤ sB q))
      (encProd encUnary encBits) encBool := by
    exact hguard0.of_enc_eq (by intro q; simp [alpha, beta, alphaBits, betaBits, c1, c2, c3, coins])
  have hresult : ComputableInPolyTime
      (fun q => if alpha q ≤ sA q ∧ beta q ≤ sB q then
        buildShadowTranscript (par q) (h q) (wordA q) (masksFlat q)
          (g q) (wordB q) (π q) else [])
      (encProd encUnary encBits) encBits := by
    exact (hguard.ite' hbuilt (Turing.MultiTapeTM.ComputableInPolyTime.const [])).of_enc_eq (by
      intro q
      simp)
  exact hresult.of_enc_eq (by
    intro q
    rfl)

/-- The shadow-transcript sampler and its coin length are computable. -/
theorem computable_shadowTranscriptSampler {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly)
    (D_P C_P m C_N : ℕ) (hm : 1 ≤ m) :
    Computable (fun p : ℕ × List Bool => shadowTranscriptSampler P D_P C_P m C_N p.1 p.2) ∧
    Computable (shadowSamplerCoins P m C_N) := by
  constructor
  · have hpoly := shadow_transcript_sampler_computable_in_poly_time hP D_P C_P m C_N hm
    exact hpoly.isComputable.computable
      (Turing.MultiTapeTM.computable_encProd Turing.MultiTapeTM.computable_encUnary Computable.id)
      Computable.id (by intro; rfl)
  · have hpoly := shadow_sampler_coins_computable_in_poly_time hP m C_N hm
    exact hpoly.isComputable.computable Turing.MultiTapeTM.computable_encUnary
      (Primrec.list_length.to_comp) (by intro n; simp [Turing.MultiTapeTM.encUnary_apply])

end Cslib.Kolmogorov

namespace Cslib.Complexity

/-- Error reduction on the good slices: a promise problem in `IoPromiseBPP` has a single
polynomial-time verifier which, on infinitely many nonempty slices of length `m`, errs with
probability at most `2^{-m}`. -/
theorem exists_amplified_slice_solver_of_mem_ioPromiseBPP {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} (hQ : Q ∈ IoPromiseBPP enc) :
    ∃ (p_amp : Polynomial ℕ) (V_amp : α × List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V_amp
        (Turing.MultiTapeTM.encProd enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBool ∧
      ∃ᶠ m : ℕ in Filter.atTop,
        (Q.restrict (lengthSlice enc m)).promise.Nonempty ∧
        ∀ a : α, (enc a).length = m →
          (a ∈ Q.yes →
            (((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
                V_amp (a, List.ofFn r) = false).card : ℝ) / 2 ^ (p_amp.eval m)) ≤
              (2 : ℝ)⁻¹ ^ m) ∧
          (a ∈ Q.no →
            (((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
                V_amp (a, List.ofFn r) = true).card : ℝ) / 2 ^ (p_amp.eval m)) ≤
              (2 : ℝ)⁻¹ ^ m) := by
  rcases hQ with ⟨p, V, hV, hfreq⟩
  let q : Polynomial ℕ := Polynomial.X
  let p_amp : Polynomial ℕ := 12 * q * p
  let V_amp : α × List Bool → Bool := repeatMajority enc (6 * q) p V
  refine ⟨p_amp, V_amp, ?_, ?_⟩
  · exact computableInPolyTime_repeatMajority hV (6 * q) p
  · apply hfreq.mono
    intro m hm
    rcases hm with ⟨hnonempty, hsolve⟩
    refine ⟨hnonempty, ?_⟩
    intro a ha
    have hamp := hsolve.repeatMajority q
    constructor
    · intro hyes
      have hwrong := (hamp a).1 ⟨hyes, ha⟩
      have hnat := hwrong
      simp only [ErrorExponentAt, q, Polynomial.eval_X] at hnat
      rw [ha] at hnat
      have hreal : (2 : ℝ) ^ m *
          ((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
            V_amp (a, List.ofFn r) = false).card : ℝ) ≤
          (2 : ℝ) ^ p_amp.eval m := by
        exact_mod_cast hnat
      have hpow : 0 < (2 : ℝ) ^ m := by positivity
      have hden : 0 < (2 : ℝ) ^ p_amp.eval m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpow.le)
      have hscaled :
          ((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
            V_amp (a, List.ofFn r) = false).card : ℝ) ≤
            ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ p_amp.eval m := by
        simpa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow)] using hmul
      have herr :
          ((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
            V_amp (a, List.ofFn r) = false).card : ℝ) / (2 : ℝ) ^ p_amp.eval m ≤
            ((2 : ℝ) ^ m)⁻¹ :=
        (div_le_iff₀ hden).2 hscaled
      simpa [inv_pow] using herr
    · intro hno
      have hwrong := (hamp a).2 ⟨hno, ha⟩
      have hnat := hwrong
      simp only [ErrorExponentAt, q, Polynomial.eval_X] at hnat
      rw [ha] at hnat
      have hreal : (2 : ℝ) ^ m *
          ((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
            V_amp (a, List.ofFn r) = true).card : ℝ) ≤
          (2 : ℝ) ^ p_amp.eval m := by
        exact_mod_cast hnat
      have hpow : 0 < (2 : ℝ) ^ m := by positivity
      have hden : 0 < (2 : ℝ) ^ p_amp.eval m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hpow.le)
      have hscaled :
          ((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
            V_amp (a, List.ofFn r) = true).card : ℝ) ≤
            ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ p_amp.eval m := by
        simpa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow)] using hmul
      have herr :
          ((Finset.univ.filter fun r : Fin (p_amp.eval m) → Bool =>
            V_amp (a, List.ofFn r) = true).card : ℝ) / (2 : ℝ) ^ p_amp.eval m ≤
            ((2 : ℝ) ^ m)⁻¹ :=
        (div_le_iff₀ hden).2 hscaled
      simpa [inv_pow] using herr

end Cslib.Complexity
