/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- Needs the definitions of `shadowParams`, `rescale`, and protocol padding helpers.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowAlice
-- Needs private shadow-Alice state encoders and replay transition helpers.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowAlice
public import KolmogorovFrontier.KeyAgreementHardness.ShadowBob
public import KolmogorovFrontier.KeyAgreementHardness.ShadowRun
-- Needs the private replay-transition decomposition lemmas.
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
# Programs of the shadow parties

The shadow parties are compiled into two fixed descriptions. Framed with the parameters and followed
by the input, they are short programs that produce the shadow transcript and the padded
Goldreich–Levin outputs within a polynomial time budget; this witnesses the small interactive
complexity of the real instances.

## Main results

* `Cslib.Kolmogorov.exists_shadowPartyDescs`: two fixed descriptions and constants depending only on
  the protocol and its clock such that, eventually in `n`, the shadow programs produce the shadow
  transcript and the padded Goldreich–Levin outputs within every budget `t ≥ n κ ^ D₂`, with
  explicit length bounds.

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

/-- The sum of the four protocol lengths is bounded by one power plus an additive constant. -/
theorem exists_shadowPartyDescs_protocolLengthBound
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) :
    ∃ D₃ : ℕ, ∀ κ,
      P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃ := by
  let f : ℕ → ℕ := fun κ =>
    P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ
  have hA : Cslib.PolynomiallyBounded P.coinsA := hP.2.1.polynomiallyBounded
  have hB : Cslib.PolynomiallyBounded P.coinsB := hP.2.2.polynomiallyBounded
  have hmsg : Cslib.PolynomiallyBounded P.msgLen :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_msgLen hP).polynomiallyBounded
  have hkey : Cslib.PolynomiallyBounded P.keyLen :=
    (Cslib.Crypto.MachineProtocol.computableInPolyTime_keyLen hP).polynomiallyBounded
  have hf : Cslib.PolynomiallyBounded f := by
    dsimp [f]
    exact ((hA.add hB).add hmsg).add hkey
  obtain ⟨D, C, hbound⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hf
  let D₃ := max D (C + 1)
  refine ⟨D₃, ?_⟩
  intro κ
  by_cases hκ : κ = 0
  · subst κ
    have hpow : (0 : ℕ) ^ D ≤ 1 := by cases D <;> simp
    have hD₃ : C + 1 ≤ D₃ := le_max_right D (C + 1)
    have hD₃pos : 0 < D₃ := by dsimp [D₃]; omega
    have hzero : f 0 ≤ C + 1 := by
      calc
        f 0 ≤ 0 ^ D + C := hbound 0
        _ ≤ 1 + C := Nat.add_le_add_right hpow C
        _ = C + 1 := by omega
    change f 0 ≤ 0 ^ D₃ + D₃
    rw [Nat.zero_pow hD₃pos, zero_add]
    exact hzero.trans hD₃
  · have hpow : κ ^ D ≤ κ ^ D₃ :=
      Nat.pow_le_pow_right (by omega) (le_max_left D (C + 1))
    have hC : C ≤ D₃ := le_trans (Nat.le_succ C) (le_max_right D (C + 1))
    calc
      P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ = f κ := rfl
      _ ≤ κ ^ D + C := hbound κ
      _ ≤ κ ^ D₃ + D₃ := Nat.add_le_add hpow hC

/-- The quadratic block and linear coin block together are bounded by one square. -/
private theorem squareBound (s R : ℕ) (h : s + 1 ≤ R) :
    s ^ 2 + s ≤ R ^ 2 := by
  have hpow : (s + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left h 2
  calc
    s ^ 2 + s ≤ (s + 1) ^ 2 := by nlinarith
    _ ≤ R ^ 2 := hpow

/-- The mask-row factor is absorbed into the polynomial program-length coefficient. -/
private theorem coefficientBound (C L : ℕ) :
    1 + (C + 3) * L ≤ (C + 3) * (L + 1) := by
  rw [Nat.mul_add]
  omega

/-- Encoded headers, input fields, and a bounded data block fit the claimed Alice program length. -/
private theorem aliceLengthBound
    {a m c d n x data cap hdr : ℕ}
    (hx : x ≤ n) (hdata : data ≤ cap) (hheader : a ≤ hdr) :
    a + m + c + d + n + x + data ≤ cap + 3 * n + hdr + m + c + d := by
  omega

-- The program-length arithmetic expands the encoded input and protocol polynomials.
-- The encoded-input and polynomial arithmetic require an increased heartbeat limit.
set_option maxHeartbeats 1600000 in
-- The polynomial length bound has a large arithmetic proof term.
/-- Both framed program lengths are bounded using protocol and supplied block lengths. -/
private theorem programLengths
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (dA dB : PartyDesc) :
    ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 → ∀ᶠ n : ℕ in Filter.atTop,
      let sp := shadowParams P m C_N n
      let c_hdr := (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA)).length +
        (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB)).length
      ∀ {α β : ℕ} (_hα : α ≤ sp.sA) (_hβ : β ≤ sp.sB)
        {a' : Fin sp.sA → Bool} {b' : Fin sp.sB → Bool}
        {h g masksFlat : List Bool},
        h.length = sp.sA ^ 2 → g.length = sp.sB ^ 2 →
        masksFlat.length = sp.ℓ * sp.keyL →
        let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
          (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
            masksFlat)
        let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
          (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
        pA.length + pB.length ≤
            sp.N₀ + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
              2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr ∧
          pA.length ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
            3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
              (sdNat d).length := by
  intro m C_N d hm hd
  filter_upwards [shadowParams_length_eq (P := P) hP (D₃ := D₃) (C₃ := D₃)
    (m := m) (C_N := C_N) hm hbnd] with n hparams
  intro sp c_hdr α β hα hβ a' b' h g masksFlat hh hg hmf pA pB
  have hpA : pA.length =
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA)).length +
        (sdNat m).length + (sdNat C_N).length + (sdNat d).length + (sdNat n).length +
        (sdNat α).length + sp.sA ^ 2 + sp.sA + sp.ℓ * sp.keyL := by
    simp only [pA, List.length_append, hh, List.length_ofFn, hmf]
    omega
  have hpB : pB.length =
      (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB)).length +
        (sdNat m).length + (sdNat C_N).length + (sdNat d).length + (sdNat n).length +
        (sdNat β).length + sp.sB ^ 2 + sp.sB := by
    simp only [pB, List.length_append, hg, List.length_ofFn]
    omega
  have hαlen : (sdNat α).length ≤ (sdNat sp.sA).length := length_sdNat_mono hα
  have hβlen : (sdNat β).length ≤ (sdNat sp.sB).length := length_sdNat_mono hβ
  have hN₀ : sp.N₀ = sp.sA + sp.sB + sp.sA ^ 2 + sp.sB ^ 2 + sp.ℓ * sp.keyL := by
    dsimp [sp, shadowParams]
    simp only [Nat.pow_two]
  constructor
  · rw [hpA, hpB, hN₀]
    dsimp [c_hdr]
    omega
  · rcases hparams with ⟨hlenEq, _⟩
    have hlenEq' : 2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n := by
      change 2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n at hlenEq
      exact hlenEq
    have hM : sp.M ≤ n := by omega
    have hsaM : sp.sA ≤ sp.M := by
      dsimp [sp, shadowParams]
      omega
    have hsbM : sp.sB ≤ sp.M := by
      dsimp [sp, shadowParams]
      omega
    have hsaN : sp.sA ≤ n := hsaM.trans hM
    have hαn : α ≤ n := hα.trans hsaN
    have hαlenN : (sdNat α).length ≤ (sdNat n).length := length_sdNat_mono hαn
    have hsaBound : sp.sA ≤ sp.κ ^ D₃ + D₃ := by
      have h := hbnd sp.κ
      change P.coinsA sp.κ ≤ sp.κ ^ D₃ + D₃
      omega
    have hkeyBound : sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
      have h := hbnd sp.κ
      change P.keyLen sp.κ ≤ sp.κ ^ D₃ + D₃
      omega
    let R := sp.κ ^ D₃ + D₃ + 1
    have hsaR : sp.sA + 1 ≤ R := by dsimp [R]; omega
    have hkeyR : sp.keyL ≤ R := by dsimp [R]; omega
    have hRpos : 1 ≤ R := by dsimp [R]; omega
    have hRlt : 0 < R := by omega
    have hRpow : R ≤ R ^ 2 := by
      calc
        R = R ^ 1 := by simp
        _ ≤ R ^ 2 := Nat.pow_le_pow_right hRlt (by omega)
    have hquad : sp.sA ^ 2 + sp.sA ≤ R ^ 2 := by
      exact squareBound sp.sA R hsaR
    have hmask : sp.ℓ * sp.keyL ≤ sp.ℓ * R := Nat.mul_le_mul_left sp.ℓ hkeyR
    have hdata : sp.sA ^ 2 + sp.sA + sp.ℓ * sp.keyL ≤ R ^ 2 + sp.ℓ * R :=
      Nat.add_le_add hquad hmask
    have hℓ : sp.ℓ = (C_N + 3) * n.size := by rfl
    have hcoeff : 1 + sp.ℓ ≤ (C_N + 3) * (n.size + 1) := by
      rw [hℓ]
      exact coefficientBound C_N n.size
    have hdataBound : sp.sA ^ 2 + sp.sA + sp.ℓ * sp.keyL ≤
        (C_N + 3) * (n.size + 1) * R ^ 2 := by
      calc
        sp.sA ^ 2 + sp.sA + sp.ℓ * sp.keyL ≤ R ^ 2 + sp.ℓ * R := hdata
        _ ≤ R ^ 2 + sp.ℓ * R ^ 2 := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left sp.ℓ hRpow) _
        _ = (1 + sp.ℓ) * R ^ 2 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (C_N + 3) * (n.size + 1) * R ^ 2 := by
          exact Nat.mul_le_mul_right _ hcoeff
    have hdataBound' : sp.sA ^ 2 + sp.sA + sp.ℓ * sp.keyL ≤
        (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 := by
      simpa [R] using hdataBound
    have hheader :
        (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA)).length ≤ c_hdr := by
      dsimp [c_hdr]
      omega
    rw [hpA]
    simpa [Nat.add_assoc] using (aliceLengthBound
      (a := (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA)).length)
      (m := (sdNat m).length) (c := (sdNat C_N).length) (d := (sdNat d).length)
      (n := (sdNat n).length) (x := (sdNat α).length)
      (data := sp.sA ^ 2 + sp.sA + sp.ℓ * sp.keyL)
      (cap := (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2)
      (hdr := c_hdr) hαlenN hdataBound' hheader)

/-- The activation cost charged to a compiled shadow party (Alice or Bob, given by its step
function `step`) with input `w = sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r`: before the
absorbed halt, `C * (q(κ₀ + C_N + |w|) + q(s.κ + C_N + |w| + |enc s|) * (n + d + 1 if the
activation halts, else 1) + |w| + |enc s| + 1)` where `κ₀ = rescale m n`; afterwards `15`. -/
private def exists_shadowPartyDescs_cost
    (step : List Bool × (ShadowState × Option Bool) → ShadowState × PartyAct)
    (q : Polynomial ℕ) (C m C_N d n : ℕ) (w : List Bool) :
    ShadowState ⊕ List Bool → Option Bool → ℕ
  | .inl s, ev => C * (q.eval (rescale m n + C_N + w.length) +
      q.eval (s.κ + C_N + w.length + (encShadowState s).length) *
        (match (step (w, (s, ev))).2 with
          | .halt _ => s.nBin + d + 1
          | _ => 1) +
      w.length + (encShadowState s).length + 1)
  | .inr _, _ => 15

/-- Monotonicity of `RealizedBy` in the cost function. -/
private theorem exists_shadowPartyDescs_realizedBy_mono {σ : Type} {A : PartyStep σ}
    {d : PartyDesc} {x : List ℕ} {c c' : σ → Option Bool → ℕ}
    (h : A.RealizedBy d x c) (hc : ∀ s ev, c s ev ≤ c' s ev) : A.RealizedBy d x c' := by
  obtain ⟨R, h0, hR⟩ := h
  refine ⟨R, h0, fun t s ps ev hRs hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR t s ps ev hRs (le_trans (Nat.add_le_add_left (hc s ev) _) hb)
  exact ⟨h1, h2.trans (Nat.add_le_add_left (hc s ev) _), h3⟩

/-- Compile the two shadow parties with halts absorbed via `exists_partyDesc_realizing_inO`,
applied to the certificates of
`computableInO_shadowAlice` / `computableInO_shadowBob`; the descriptions, the polynomial `q`
and the constant `C` depend only on `(P, D_P, C_P)`, and the realization holds for every input
of the form `sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r`, with the activation cost
`exists_shadowPartyDescs_cost`. (Proof: weaken the cost of 8.15 using the bounds
`TI + SI ≤ q(rescale m n + C_N + |w|)` and `TF + SF ≤ q(...) * halt factor`, with `q` the sum
of the two polynomials; `RealizedBy` is monotone in the cost.) -/
private theorem exists_shadowPartyDescs_realize
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (D_P C_P : ℕ) :
    ∃ (dA dB : PartyDesc) (q : Polynomial ℕ) (C : ℕ),
      ∀ (m C_N d n : ℕ) (r : List Bool),
        let w := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ r
        (PartyStep.absorbHalt (⟨shadowAliceInit P D_P C_P w, fun s ev =>
            shadowAliceStep P D_P C_P (w, (s, ev))⟩ : PartyStep ShadowState)).RealizedBy
          dA (w.map Turing.MultiTapeTM.Universal.eBit)
          (exists_shadowPartyDescs_cost (shadowAliceStep P D_P C_P) q C m C_N d n w) ∧
        (PartyStep.absorbHalt (⟨shadowBobInit P D_P C_P w, fun s ev =>
            shadowBobStep P D_P C_P (w, (s, ev))⟩ : PartyStep ShadowState)).RealizedBy
          dB (w.map Turing.MultiTapeTM.Universal.eBit)
          (exists_shadowPartyDescs_cost (shadowBobStep P D_P C_P) q C m C_N d n w) := by
  obtain ⟨qA, ⟨TIA, SIA, hIA, hIAb⟩, hAns, ⟨TFA, SFA, hFA, hFAb⟩⟩ :=
    computableInO_shadowAlice hP D_P C_P
  obtain ⟨qB, ⟨TIB, SIB, hIB, hIBb⟩, hBns, ⟨TFB, SFB, hFB, hFBb⟩⟩ :=
    computableInO_shadowBob hP D_P C_P
  obtain ⟨dA, CA, hRA⟩ := exists_partyDesc_realizing_inO hFA hIA hAns
  obtain ⟨dB, CB, hRB⟩ := exists_partyDesc_realizing_inO hFB hIB hBns
  refine ⟨dA, dB, qA + qB, CA + CB, ?_⟩
  intro m C_N d n r w
  constructor
  · refine exists_shadowPartyDescs_realizedBy_mono (hRA w) ?_
    intro s ev
    cases s with
    | inr out => simp [exists_shadowPartyDescs_cost]
    | inl s₀ =>
      simp only [exists_shadowPartyDescs_cost]
      have h1 : TIA w + SIA w ≤ qA.eval (rescale m n + C_N + w.length) :=
        hIAb m C_N d n r
      have h2 : TFA (w, (s₀, ev)) + SFA (w, (s₀, ev)) ≤
          qA.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length) *
            (match (shadowAliceStep P D_P C_P (w, (s₀, ev))).2 with
              | .halt _ => s₀.nBin + d + 1
              | _ => 1) := hFAb m C_N d n r s₀ ev
      simp only [Polynomial.eval_add]
      generalize hf : (match (shadowAliceStep P D_P C_P (w, (s₀, ev))).2 with
        | .halt _ => s₀.nBin + d + 1
        | _ => 1) = f at h2 ⊢
      have hp1 : qA.eval (rescale m n + C_N + w.length) ≤
          qA.eval (rescale m n + C_N + w.length) + qB.eval (rescale m n + C_N + w.length) :=
        Nat.le_add_right _ _
      have hp2 : qA.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length) * f ≤
          (qA.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length) +
            qB.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length)) * f :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      refine Nat.mul_le_mul (Nat.le_add_right _ _) ?_
      omega
  · refine exists_shadowPartyDescs_realizedBy_mono (hRB w) ?_
    intro s ev
    cases s with
    | inr out => simp [exists_shadowPartyDescs_cost]
    | inl s₀ =>
      simp only [exists_shadowPartyDescs_cost]
      have h1 : TIB w + SIB w ≤ qB.eval (rescale m n + C_N + w.length) :=
        hIBb m C_N d n r
      have h2 : TFB (w, (s₀, ev)) + SFB (w, (s₀, ev)) ≤
          qB.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length) *
            (match (shadowBobStep P D_P C_P (w, (s₀, ev))).2 with
              | .halt _ => s₀.nBin + d + 1
              | _ => 1) := hFBb m C_N d n r s₀ ev
      simp only [Polynomial.eval_add]
      generalize hf : (match (shadowBobStep P D_P C_P (w, (s₀, ev))).2 with
        | .halt _ => s₀.nBin + d + 1
        | _ => 1) = f at h2 ⊢
      have hp1 : qB.eval (rescale m n + C_N + w.length) ≤
          qA.eval (rescale m n + C_N + w.length) + qB.eval (rescale m n + C_N + w.length) :=
        Nat.le_add_left _ _
      have hp2 : qB.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length) * f ≤
          (qA.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length) +
            qB.eval (s₀.κ + C_N + w.length + (encShadowState s₀).length)) * f :=
        Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      refine Nat.mul_le_mul (Nat.le_add_left _ _) ?_
      omega

/-- Auxiliary estimate for
`exists_shadowPartyDescs_haltCost_step1_replayStateBound`:
bound the two shadow input lengths by a polynomial in the rescaled parameter, `C_N`, and `m`. -/
private theorem inputLengthsBound
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ L : Polynomial ℕ, ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {α β : ℕ} (_ : α ≤ sp.sA) (_ : β ≤ sp.sB)
          {a' : Fin sp.sA → Bool} {b' : Fin sp.sB → Bool}
          {h g masksFlat : List Bool},
          h.length = sp.sA ^ 2 → g.length = sp.sB ^ 2 →
          masksFlat.length = sp.ℓ * sp.keyL →
          let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
            List.ofFn a' ++ masksFlat
          let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
            List.ofFn b'
          wA.length ≤ L.eval (sp.κ + C_N + m) ∧
            wB.length ≤ L.eval (sp.κ + C_N + m) := by
  let Q : Polynomial ℕ := Polynomial.X ^ D₃ + Polynomial.C D₃
  let L : Polynomial ℕ :=
    (3 * Polynomial.X + 1) + (3 * Polynomial.X + 1) + 7 +
      (3 * Polynomial.X ^ 2 + 1) + (3 * Q + 1) + Q ^ 2 + Q +
        ((Polynomial.X + 3) * Polynomial.X ^ 2) * Q
  refine ⟨L, ?_⟩
  intro m C_N d hm hd
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun _ hn => hn⟩] with n hn
  intro sp α β hα hβ a' b' h g masksFlat hh hg hmf wA wB
  let x := sp.κ + C_N + m
  let q := x ^ D₃ + D₃
  have hκx : sp.κ ≤ x := by dsimp [x]; omega
  have hCNx : C_N ≤ x := by dsimp [x]; omega
  have hmx : m ≤ x := by dsimp [x]; omega
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hq : sp.κ ^ D₃ + D₃ ≤ q := by
    dsimp [q]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hκx D₃) D₃
  have hfields : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
    simpa [sp, shadowParams] using hbnd (rescale m n)
  have hAq : sp.sA ≤ q := by omega
  have hBq : sp.sB ≤ q := by omega
  have hKeyq : sp.keyL ≤ q := by omega
  have hαq : α ≤ q := hα.trans hAq
  have hβq : β ≤ q := hβ.trans hBq
  have hnsize : n.size ≤ m * sp.κ := by
    simpa [sp, shadowParams] using
      (shadowParams_length_eq_sizeBound (by omega) hn)
  have hmk : m * sp.κ ≤ x ^ 2 := by
    calc
      m * sp.κ ≤ x * x := Nat.mul_le_mul hmx hκx
      _ = x ^ 2 := by rw [pow_two]
  have hnsizeX : n.size ≤ x ^ 2 := hnsize.trans hmk
  have hsd (z : ℕ) : (sdNat z).length ≤ 3 * z + 1 := by
    rw [length_sdNat]
    have hz := Nat.size_le_self z
    have hzz := Nat.size_le_self z.size
    omega
  have hsdm : (sdNat m).length ≤ 3 * x + 1 := by
    calc
      (sdNat m).length ≤ 3 * m + 1 := hsd m
      _ ≤ 3 * x + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hmx) 1
  have hsdCN : (sdNat C_N).length ≤ 3 * x + 1 := by
    calc
      (sdNat C_N).length ≤ 3 * C_N + 1 := hsd C_N
      _ ≤ 3 * x + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hCNx) 1
  have hsdd : (sdNat d).length ≤ 7 := by
    exact (hsd d).trans (by omega)
  have hsdn : (sdNat n).length ≤ 3 * x ^ 2 + 1 := by
    rw [length_sdNat]
    have hss : n.size.size ≤ n.size := Nat.size_le_self _
    calc
      n.size + 2 * n.size.size + 1 ≤ 3 * n.size + 1 := by omega
      _ ≤ 3 * x ^ 2 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hnsizeX) 1
  have hsdα : (sdNat α).length ≤ 3 * q + 1 := by
    calc
      (sdNat α).length ≤ 3 * α + 1 := hsd α
      _ ≤ 3 * q + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hαq) 1
  have hsdβ : (sdNat β).length ≤ 3 * q + 1 := by
    calc
      (sdNat β).length ≤ 3 * β + 1 := hsd β
      _ ≤ 3 * q + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hβq) 1
  have hsqA : sp.sA ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hAq 2
  have hsqB : sp.sB ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hBq 2
  have hlenH : h.length ≤ q ^ 2 := by rw [hh]; exact hsqA
  have hlenG : g.length ≤ q ^ 2 := by rw [hg]; exact hsqB
  have hlenA : (List.ofFn a').length ≤ q := by simpa using hAq
  have hlenB : (List.ofFn b').length ≤ q := by simpa using hBq
  have hsizeBound : sp.ℓ ≤ (x + 3) * x ^ 2 := by
    change (C_N + 3) * n.size ≤ (x + 3) * x ^ 2
    exact Nat.mul_le_mul (by omega) hnsizeX
  have hmaskBound : sp.ℓ * sp.keyL ≤ ((x + 3) * x ^ 2) * q :=
    Nat.mul_le_mul hsizeBound hKeyq
  have hEval : L.eval x =
      (3 * x + 1) + (3 * x + 1) + 7 + (3 * x ^ 2 + 1) +
        (3 * q + 1) + q ^ 2 + q + ((x + 3) * x ^ 2) * q := by
    simp [L, Q, q]
  constructor
  · change (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
      List.ofFn a' ++ masksFlat).length ≤ L.eval x
    simp only [List.length_append, List.length_ofFn]
    rw [hEval]
    omega
  · change (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
      List.ofFn b').length ≤ L.eval x
    simp only [List.length_append, List.length_ofFn]
    rw [hEval]
    omega

/-! Replay-state invariants used to bound shadow Alice's encoding. -/

/-- The encoded binary-length header for `n` is no longer than the full shadow input. -/
private theorem
shadowAliceRp_step1_inputHeaderSize
    {P : Cslib.Crypto.MachineProtocol} :
    ∀ (m C_N d n : ℕ) {α : ℕ} (_ : α ≤ (shadowParams P m C_N n).sA)
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      h.length = (shadowParams P m C_N n).sA ^ 2 →
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL →
        let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat
        n.size ≤ wA.length := by
  intro m C_N d n α hα a' h masksFlat hh hmf
  dsimp only
  simp only [List.length_append, length_sdNat]
  omega

/-- A shadow-Alice activation leaves the parsed coordinates, stored block and masks unchanged. -/
private theorem
    shadowAliceRp_act_step1_frame
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (w : List Bool) (s : ShadowState) (ev : Option Bool) :
    let s' := (shadowAliceStep P D_P C_P (w, (s, ev))).1;
    s'.nBin = s.nBin ∧ s'.κ = s.κ ∧ s'.ownBlock = s.ownBlock ∧ s'.masksBuf = s.masksBuf := by
  dsimp only
  unfold shadowAliceStep
  extract_lets w s ev dm dc dd dn dα C_N d rest n κ sA sB msgL keyL ℓ M padBit padPairs a
    masksFlat T PA finish s₁ s₂ counted ctr evIn r
  have h1 : s₁.nBin = s.nBin ∧ s₁.κ = s.κ ∧ s₁.ownBlock = s.ownBlock ∧
      s₁.masksBuf = s.masksBuf := by
    dsimp [s₁]
    split_ifs <;> simp
  have h2 : s₂.nBin = s.nBin ∧ s₂.κ = s.κ ∧ s₂.ownBlock = s.ownBlock ∧
      s₂.masksBuf = s.masksBuf := by
    dsimp [s₂]
    split_ifs <;> simp [h1]
  split_ifs <;> cases r.2 <;> simp [h2, s]

/-- Auxiliary estimate for
`shadowAliceRp_act_step2_phaseCounter_step1_decodeControl`:
decode the five self-delimiting header fields of the shadow-Alice input; on a state storing `n`
and `κ = (shadowParams P m C_N n).κ`, one activation is the generic phase schedule, with the
phase-2 branch given by `shadowAlicePhaseTwoReplayStep`. -/
private theorem
    shadowAliceRp_act_step2_phaseCounter_step1_decodeControl_step1_decode
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P m C_N d n α : ℕ)
    (a' : Fin (shadowParams P m C_N n).sA → Bool) (h masksFlat : List Bool)
    (s : ShadowState) (ev : Option Bool)
    (hn : s.nBin = n) (hκ : s.κ = (shadowParams P m C_N n).κ) :
    shadowAliceStep P D_P C_P
        (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
          masksFlat, (s, ev)) =
      (let sp := shadowParams P m C_N n
       let rest := (h ++ List.ofFn a') ++ masksFlat
       let a := (rest.drop (sp.sA ^ 2)).take sp.sA
       let parsedMasks := rest.drop (sp.sA ^ 2 + sp.sA)
       let finish : List Bool → PartyAct := fun k =>
         .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL parsedMasks) ++
           List.replicate (n - sp.ℓ + d) false)
       let T := sp.κ ^ D_P + C_P
       let PA := P.alice.toPartyStep
         ((sdNat sp.κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
       let s₁ := if s.phase = 0 ∧ sp.M ≤ s.ctr then
         { s with phase := 1, ctr := 0 } else s
       let s₂ := if s₁.phase = 1 ∧ sp.padPairs ≤ s₁.ctr then
         { s₁ with phase := 2, ctr := 0 } else s₁
       if s₂.phase = 0 then
         ({ s₂ with ctr := s₂.ctr + 1 }, .send (s₂.ownBlock.getD s₂.ctr false))
       else if s₂.phase = 1 then
         ({ s₂ with ctr := s₂.ctr + 1 }, .send false)
       else if s₂.phase = 2 then
         shadowAlicePhaseTwoReplayStep
           sp.msgL sp.padBit T PA finish s₂ ev
       else
         (s₂, finish (s₂.innerOut.getD []))) := by
  obtain ⟨nB, κ, ob, mb, ph, c, ps, io⟩ := s
  simp only at hn hκ
  subst hn hκ
  simp only [shadowAliceStep, List.append_assoc, sdNat,
    decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  rfl

/-- Auxiliary estimate for
`shadowAliceRp_act_step2_phaseCounter_step1_decodeControl`:
the state component of the generic phase schedule is the schedule of its state components. -/
private theorem
    shadowAliceRp_act_step2_phaseCounter_step1_decodeControl_step2_project
    (c0 c1 c2 : Prop) [Decidable c0] [Decidable c1] [Decidable c2]
    (s₂ : ShadowState) (b0 : Bool) (X : ShadowState × PartyAct) (act3 : PartyAct) :
    (if c0 then (({ s₂ with ctr := s₂.ctr + 1 } : ShadowState), PartyAct.send b0)
      else if c1 then (({ s₂ with ctr := s₂.ctr + 1 } : ShadowState), PartyAct.send false)
      else if c2 then X else (s₂, act3)).1 =
    (if c0 then ({ s₂ with ctr := s₂.ctr + 1 } : ShadowState)
      else if c1 then ({ s₂ with ctr := s₂.ctr + 1 } : ShadowState)
      else if c2 then X.1 else s₂) := by
  split_ifs <;> rfl

/-- Auxiliary estimate for
`shadowAliceRp_act_step2_phaseCounter`:
decode the shadow-Alice header and expose the phase-specific schedule in its control fields. -/
private theorem
    shadowAliceRp_act_step2_phaseCounter_step1_decodeControl
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {α : ℕ}
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      let sp := shadowParams P m C_N n
      let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
        List.ofFn a' ++ masksFlat
      ∀ (s : ShadowState) (ev : Option Bool),
        s.nBin = n → s.κ = sp.κ →
      ((shadowAliceStep P D_P C_P (wA, (s, ev))).1.phase,
        (shadowAliceStep P D_P C_P (wA, (s, ev))).1.ctr) =
      (let rest := (h ++ List.ofFn a') ++ masksFlat
       let a := (rest.drop (sp.sA ^ 2)).take sp.sA
       let parsedMasks := rest.drop (sp.sA ^ 2 + sp.sA)
       let finish : List Bool → PartyAct := fun k =>
         .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL parsedMasks) ++
           List.replicate (n - sp.ℓ + d) false)
       let T := sp.κ ^ D_P + C_P
       let PA := P.alice.toPartyStep
         ((sdNat sp.κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
       let s₁ := if s.phase = 0 ∧ sp.M ≤ s.ctr then
         { s with phase := 1, ctr := 0 } else s
       let s₂ := if s₁.phase = 1 ∧ sp.padPairs ≤ s₁.ctr then
         { s₁ with phase := 2, ctr := 0 } else s₁
       let sOut :=
         if s₂.phase = 0 then { s₂ with ctr := s₂.ctr + 1 }
         else if s₂.phase = 1 then { s₂ with ctr := s₂.ctr + 1 }
         else if s₂.phase = 2 then
           (shadowAlicePhaseTwoReplayStep
             sp.msgL sp.padBit T PA finish s₂ ev).1
         else s₂
       (sOut.phase, sOut.ctr)) := by
  intro m C_N d n α a' h masksFlat sp wA s ev hn hκ
  have hfull :=
    shadowAliceRp_act_step2_phaseCounter_step1_decodeControl_step1_decode
      (P := P) D_P C_P m C_N d n α a' h masksFlat s ev hn hκ
  have hstate := (congrArg Prod.fst hfull).trans
    (shadowAliceRp_act_step2_phaseCounter_step1_decodeControl_step2_project
      _ _ _ _ _ _ _)
  exact congrArg (fun t : ShadowState => (t.phase, t.ctr)) hstate

/-- Auxiliary estimate for
`shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule`:
bound the phase and counter after one phase-2 inner replay activation. -/
private theorem
    shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule_step1_innerReplay
    (L pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (ev : Option Bool) (hphase : s.phase = 2) :
    let sOut := (shadowAlicePhaseTwoReplayStep
      L pb T PA fin s ev).1
    sOut.phase ≤ 3 ∧ sOut.ctr ≤ max s.ctr L := by
  dsimp only
  unfold shadowAlicePhaseTwoReplayStep
  extract_lets counted ctr evIn r
  have hctr : ctr ≤ max s.ctr L := by
    dsimp only [ctr]
    split_ifs with hc
    · simp only [counted, Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · exact Nat.le_max_left _ _
  split_ifs <;> cases r.2 <;> dsimp only <;> omega

/-- Auxiliary estimate for
`shadowAliceRp_act_step2_phaseCounter`:
track the generic phase-specific schedule after the input header has been decoded. -/
private theorem
shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule
    (M padPairs L n pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (ev : Option Bool) (hpad : padPairs ≤ n)
    (hphase : s.phase ≤ 3) (hctr : s.ctr ≤ M + n + L) :
    let s₁ := if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
    let s₂ := if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then
      { s₁ with phase := 2, ctr := 0 } else s₁
    let sOut :=
      if s₂.phase = 0 then { s₂ with ctr := s₂.ctr + 1 }
      else if s₂.phase = 1 then { s₂ with ctr := s₂.ctr + 1 }
      else if s₂.phase = 2 then
        (shadowAlicePhaseTwoReplayStep
          L pb T PA fin s₂ ev).1
      else s₂
    sOut.phase ≤ 3 ∧ sOut.ctr ≤ M + n + L := by
  dsimp only
  let s₁ : ShadowState :=
    if s.phase = 0 ∧ M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ : ShadowState :=
    if s₁.phase = 1 ∧ padPairs ≤ s₁.ctr then
      { s₁ with phase := 2, ctr := 0 } else s₁
  change
    (if s₂.phase = 0 then { s₂ with ctr := s₂.ctr + 1 }
     else if s₂.phase = 1 then { s₂ with ctr := s₂.ctr + 1 }
     else if s₂.phase = 2 then
       (shadowAlicePhaseTwoReplayStep
         L pb T PA fin s₂ ev).1
     else s₂).phase ≤ 3 ∧
    (if s₂.phase = 0 then { s₂ with ctr := s₂.ctr + 1 }
     else if s₂.phase = 1 then { s₂ with ctr := s₂.ctr + 1 }
     else if s₂.phase = 2 then
       (shadowAlicePhaseTwoReplayStep
         L pb T PA fin s₂ ev).1
     else s₂).ctr ≤ M + n + L
  by_cases h01 : s.phase = 0 ∧ M ≤ s.ctr
  · have hs₁ : s₁ = { s with phase := 1, ctr := 0 } := by simp [s₁, h01]
    by_cases hpad0 : padPairs = 0
    · have hs₂ : s₂ = { s with phase := 2, ctr := 0 } := by
        simp [s₂, hs₁, hpad0]
      have hcore :=
        shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule_step1_innerReplay
          L pb T PA fin s₂ ev (by simp [hs₂])
      have hmax : max s₂.ctr L ≤ M + n + L := by simp [hs₂]
      simpa [hs₂] using And.imp_right (fun h => h.trans hmax) hcore
    · have hpadpos : 0 < padPairs := Nat.pos_of_ne_zero hpad0
      have hs₂ : s₂ = { s with phase := 1, ctr := 0 } := by
        simp [s₂, hs₁, Nat.not_le_of_gt hpadpos]
      simp only [hs₂]
      simp only [↓reduceIte]
      constructor
      · simp
      · simp
        omega
  · have hs₁ : s₁ = s := by simp [s₁, h01]
    by_cases h12 : s.phase = 1 ∧ padPairs ≤ s.ctr
    · have hs₂ : s₂ = { s with phase := 2, ctr := 0 } := by simp [s₂, hs₁, h12]
      have hcore :=
        shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule_step1_innerReplay
          L pb T PA fin s₂ ev (by simp [hs₂])
      have hmax : max s₂.ctr L ≤ M + n + L := by simp [hs₂]
      simpa [hs₂] using And.imp_right (fun h => h.trans hmax) hcore
    · have hs₂ : s₂ = s := by simp [s₂, hs₁, h12]
      by_cases h0 : s.phase = 0
      · have hM : ¬ M ≤ s.ctr := by
          intro hM
          exact h01 ⟨h0, hM⟩
        have hctr : s.ctr < M := Nat.lt_of_not_ge hM
        simp [hs₂, h0]; omega
      · by_cases h1 : s.phase = 1
        · have hpad : ¬ padPairs ≤ s.ctr := by
            intro hp
            exact h12 ⟨h1, hp⟩
          have hctr : s.ctr < padPairs := Nat.lt_of_not_ge hpad
          simp [hs₂, h1]; omega
        · by_cases h2 : s.phase = 2
          · have hcore :=
              shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule_step1_innerReplay
                L pb T PA fin s ev h2
            have hmax : max s.ctr L ≤ M + n + L := by
              apply max_le
              · exact hctr
              · omega
            simpa [hs₂, h2] using And.imp_right (fun h => h.trans hmax) hcore
          · have h3 : s.phase = 3 := by omega
            simpa [hs₂, h3] using And.intro hphase hctr

/-- Auxiliary estimate for
`shadowAliceRp_act`:
track the phase and counter through the phase-specific activation schedule. -/
private theorem
    shadowAliceRp_act_step2_phaseCounter
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {α : ℕ}
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      let sp := shadowParams P m C_N n
      let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
        List.ofFn a' ++ masksFlat
      ∀ (s : ShadowState) (ev : Option Bool),
        s.nBin = n → s.κ = sp.κ →
        s.phase ≤ 3 → s.ctr ≤ sp.M + n + sp.msgL →
      let s' := (shadowAliceStep P D_P C_P (wA, (s, ev))).1;
        s'.phase ≤ 3 ∧ s'.ctr ≤ sp.M + n + sp.msgL := by
  intro m C_N d n α a' h masksFlat sp wA s ev hn hκ hphase hctr
  let rest := (h ++ List.ofFn a') ++ masksFlat
  let a := (rest.drop (sp.sA ^ 2)).take sp.sA
  let parsedMasks := rest.drop (sp.sA ^ 2 + sp.sA)
  let finish : List Bool → PartyAct := fun k =>
    .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL parsedMasks) ++
      List.replicate (n - sp.ℓ + d) false)
  let T := sp.κ ^ D_P + C_P
  let PA := P.alice.toPartyStep
    ((sdNat sp.κ ++ a).map Turing.MultiTapeTM.Universal.eBit) T
  let s₁ := if s.phase = 0 ∧ sp.M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
  let s₂ := if s₁.phase = 1 ∧ sp.padPairs ≤ s₁.ctr then
    { s₁ with phase := 2, ctr := 0 } else s₁
  let sOut :=
    if s₂.phase = 0 then { s₂ with ctr := s₂.ctr + 1 }
    else if s₂.phase = 1 then { s₂ with ctr := s₂.ctr + 1 }
    else if s₂.phase = 2 then
      (shadowAlicePhaseTwoReplayStep
        sp.msgL sp.padBit T PA finish s₂ ev).1
    else s₂
  have hdecode :=
    shadowAliceRp_act_step2_phaseCounter_step1_decodeControl
      (P := P) D_P C_P m C_N d n (α := α) (a' := a') (h := h)
      (masksFlat := masksFlat) s ev hn hκ
  have hpad : sp.padPairs ≤ n := by
    dsimp [sp, shadowParams]
    omega
  have hsched :=
    shadowAliceRp_act_step2_phaseCounter_step2_phaseSchedule
      sp.M sp.padPairs sp.msgL n sp.padBit T PA finish s ev hpad hphase hctr
  have hphaseState :
      (shadowAliceStep P D_P C_P (wA, (s, ev))).1.phase = sOut.phase :=
    congrArg Prod.fst hdecode
  have hctrState :
      (shadowAliceStep P D_P C_P (wA, (s, ev))).1.ctr = sOut.ctr :=
    congrArg Prod.snd hdecode
  exact ⟨by simpa only [hphaseState] using hsched.1,
    by simpa only [hctrState] using hsched.2⟩

/-- Auxiliary estimate for
`shadowAliceRp_control`:
one shadow-Alice activation preserves the parsed coordinates, stored block and masks, and the
phase and counter bounds. -/
private theorem
shadowAliceRp_act
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {α : ℕ}
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      let sp := shadowParams P m C_N n
      let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
        List.ofFn a' ++ masksFlat
      ∀ (s : ShadowState) (ev : Option Bool),
        s.nBin = n → s.κ = sp.κ →
        s.ownBlock.length ≤ wA.length + sp.sA → s.masksBuf = [] →
        s.phase ≤ 3 → s.ctr ≤ sp.M + n + sp.msgL →
      let s' := (shadowAliceStep P D_P C_P (wA, (s, ev))).1;
        s'.nBin = n ∧ s'.κ = sp.κ ∧
          s'.ownBlock.length ≤ wA.length + sp.sA ∧ s'.masksBuf = [] ∧
          s'.phase ≤ 3 ∧ s'.ctr ≤ sp.M + n + sp.msgL := by
  intro m C_N d n α a' h masksFlat sp wA s ev hn hκ hown hmasks hphase hctr
  change (shadowAliceStep P D_P C_P (wA, (s, ev))).1.nBin = n ∧
    (shadowAliceStep P D_P C_P (wA, (s, ev))).1.κ = sp.κ ∧
    (shadowAliceStep P D_P C_P (wA, (s, ev))).1.ownBlock.length ≤ wA.length + sp.sA ∧
    (shadowAliceStep P D_P C_P (wA, (s, ev))).1.masksBuf = [] ∧
    (shadowAliceStep P D_P C_P (wA, (s, ev))).1.phase ≤ 3 ∧
    (shadowAliceStep P D_P C_P (wA, (s, ev))).1.ctr ≤ sp.M + n + sp.msgL
  have hframe :=
    shadowAliceRp_act_step1_frame
      (P := P) D_P C_P wA s ev
  have hcontrol :=
    shadowAliceRp_act_step2_phaseCounter
      (P := P) D_P C_P m C_N d n (α := α) (a' := a') (h := h)
      (masksFlat := masksFlat) s ev hn hκ hphase hctr
  rcases hframe with ⟨hn', hκ', hown', hmasks'⟩
  rcases hcontrol with ⟨hphase', hctr'⟩
  exact ⟨hn'.trans hn, hκ'.trans hκ, by simpa [hown'] using hown,
    by simpa [hmasks'] using hmasks, hphase', hctr'⟩

/-- Auxiliary estimate for
`shadowAliceRp`:
track the parsed header and the shadow Alice control fields across arbitrary replay events. -/
private theorem
shadowAliceRp_control
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {α : ℕ} (_ : α ≤ (shadowParams P m C_N n).sA)
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      h.length = (shadowParams P m C_N n).sA ^ 2 →
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL →
        let sp := shadowParams P m C_N n
        let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat
        let A : PartyStep ShadowState :=
          ⟨shadowAliceInit P D_P C_P wA, fun s ev => shadowAliceStep P D_P C_P (wA, (s, ev))⟩
        let AA := A.absorbHalt
        ∀ (eventsA : List (Option Bool)) {s : ShadowState},
          AA.replayState AA.init eventsA = .inl s →
            s.nBin = n ∧ s.κ = sp.κ ∧
              s.ownBlock.length ≤ wA.length + sp.sA ∧ s.masksBuf = [] ∧
              s.phase ≤ 3 ∧ s.ctr ≤ sp.M + n + sp.msgL := by
  intro m C_N d n α hα a' h masksFlat hh hmf sp wA A AA eventsA
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧
        s.ownBlock.length ≤ wA.length + sp.sA ∧ s.masksBuf = [] ∧
        s.phase ≤ 3 ∧ s.ctr ≤ sp.M + n + sp.msgL
    | .inr _ => True
  have hh' : h.length = P.coinsA (rescale m n) ^ 2 := by
    simpa [sp, shadowParams] using hh
  have hinitFields : A.init.nBin = n ∧ A.init.κ = rescale m n ∧
      A.init.phase = 0 ∧ A.init.ctr = 0 ∧ A.init.masksBuf = [] ∧
      A.init.ownBlock = h ++ wpad sp.sA
        (Cslib.BitString.LinearHash.wordHash (min α sp.sA) h (List.ofFn a')) ++ masksFlat := by
    simpa [A, wA, sp, stepRun_shadowParties_aliceParty, shadowParams] using
      (stepRun_shadowParties_aliceInit_fields
        (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
        (α := α) (a' := a') (h := h) (masksFlat := masksFlat) hh')
  rcases hinitFields with ⟨hinitN, hinitκ, hinitPhase, hinitCtr, hinitMasks, hinitOwn⟩
  have hword : (Cslib.BitString.LinearHash.wordHash (min α sp.sA) h
      (List.ofFn a')).length ≤ sp.sA := by
    rw [Cslib.BitString.LinearHash.length_wordHash]
    exact Nat.min_le_right _ _
  have hsdα : 1 ≤ (sdNat α).length := by
    rw [length_sdNat]
    omega
  have hinitOwnLen : A.init.ownBlock.length ≤ wA.length + sp.sA := by
    rw [hinitOwn]
    simp only [List.length_append, hh', hmf, length_wpad hword]
    dsimp only [wA]
    simp only [List.length_append, List.length_ofFn]
    omega
  have hinitGood : Good AA.init := by
    change A.init.nBin = n ∧ A.init.κ = sp.κ ∧
      A.init.ownBlock.length ≤ wA.length + sp.sA ∧ A.init.masksBuf = [] ∧
      A.init.phase ≤ 3 ∧ A.init.ctr ≤ sp.M + n + sp.msgL
    refine ⟨hinitN, ?_, hinitOwnLen, hinitMasks, ?_, ?_⟩
    · simpa [sp, shadowParams] using hinitκ
    · rw [hinitPhase]
      omega
    · rw [hinitCtr]
      omega
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (AA.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, AA, A, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hsn, hsk, hsown, hsmasks, hsphase, hsctr⟩
        have hraw :=
          shadowAliceRp_act
            (P := P) D_P C_P m C_N d n (α := α) (a' := a') (h := h)
            (masksFlat := masksFlat) s ev hsn (by simpa [sp, shadowParams] using hsk)
            hsown hsmasks hsphase hsctr
        cases hact : shadowAliceStep P D_P C_P (wA, (s, ev)) with
        | mk s' act =>
            have hstate : (shadowAliceStep P D_P C_P (wA, (s, ev))).1 = s' :=
              congrArg Prod.fst hact
            have hraw0 := hraw
            rw [hstate] at hraw0
            have hraw' : s'.nBin = n ∧ s'.κ = sp.κ ∧
                s'.ownBlock.length ≤ wA.length + sp.sA ∧ s'.masksBuf = [] ∧
                s'.phase ≤ 3 ∧ s'.ctr ≤ sp.M + n + sp.msgL := by
              simpa [wA, sp] using hraw0
            rcases hraw' with ⟨hn', hκ', hown', hmasks', hphase', hctr'⟩
            cases act <;> simp [Good, AA, A, PartyStep.absorbHalt, hact,
              hn', hκ', hown', hmasks', hphase', hctr']
  have hstate : ∀ (st : ShadowState ⊕ List Bool) (events : List (Option Bool)),
      Good st → Good (AA.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil => intro hs; simpa [PartyStep.replayState] using hs
    | cons ev events ih =>
        intro hs
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hs)
  intro s hr
  have hs := hstate AA.init eventsA hinitGood
  simpa [Good, hr] using hs

/-- Auxiliary estimate for
`shadowAliceRp_step3_innerParty`:
running at most `j` computing steps of a party keeps the party invariant indexed by the number of
used steps, and uses at most `j` more steps. -/
private theorem
shadowAliceRp_step3_innerParty_step1_partyRun
    {d : PartyDesc} {D : ℕ} (hD : descLen d ≤ D) (x : List ℕ) :
    ∀ (j : ℕ) (ps : PartyState), PartyInv D x.length ps.used ps →
      PartyInv D x.length (partyRun d x j ps).used (partyRun d x j ps) ∧
        (partyRun d x j ps).used ≤ ps.used + j := by
  intro j
  induction j with
  | zero => intro ps h; exact ⟨h, by simp [partyRun]⟩
  | succ j ih =>
    intro ps h
    have hopt : ∀ o : Option ℕ, o.elim [] (fun v => [v]) = o.toList := by
      intro o; cases o <;> rfl
    have hc : (⟨(step d x ps.cfg).1, ps.out ++ (step d x ps.cfg).2.toList, ps.used + 1⟩ :
        PartyState) = partyComputeStep d x ps := by
      unfold partyComputeStep
      dsimp only
      rw [hopt]
    unfold partyRun
    split
    · exact ⟨h, Nat.le_add_right _ _⟩
    · exact ⟨h, Nat.le_add_right _ _⟩
    · exact ⟨h, Nat.le_add_right _ _⟩
    · dsimp only
      rw [hc]
      have hu : (partyComputeStep d x ps).used = ps.used + 1 := rfl
      obtain ⟨h1, h2⟩ := ih (partyComputeStep d x ps)
        (by rw [hu]; exact partyInv_computeStep hD h)
      refine ⟨h1, ?_⟩
      omega

/-- Auxiliary estimate for
`shadowAliceRp_step3_innerParty`:
one activation of the abstract party of a description keeps the party invariant indexed by the
used steps, keeps the used steps within the budget, and a halt output is at most the budget
long. -/
private theorem
shadowAliceRp_step3_innerParty_step2_activation
    {d : PartyDesc} {D : ℕ} (hD : descLen d ≤ D) (h5 : 5 ≤ D) (x : List ℕ) (t : ℕ)
    (ps : PartyState) (ev : Option Bool) (h : PartyInv D x.length ps.used ps)
    (hu : ps.used ≤ t) :
    PartyInv D x.length ((d.toPartyStep x t).step ps ev).1.used ((d.toPartyStep x t).step ps ev).1 ∧
    ((d.toPartyStep x t).step ps ev).1.used ≤ t ∧
    ∀ o, ((d.toPartyStep x t).step ps ev).2 = .halt o → o.length ≤ t := by
  have hq : resumeState ev ≤ D := by
    cases ev with
    | none => simp [resumeState]; omega
    | some b => cases b <;> simp [resumeState] <;> omega
  have h0 : PartyInv D x.length
      ({ ps with cfg := { ps.cfg with state := some (resumeState ev) } } : PartyState).used
      ({ ps with cfg := { ps.cfg with state := some (resumeState ev) } } : PartyState) :=
    ⟨inv_setState hq h.cfg, h.out_len, h.out_val, h.used_le⟩
  obtain ⟨h1, h2⟩ :=
    shadowAliceRp_step3_innerParty_step1_partyRun
      hD x (t - ps.used) _ h0
  have h3 : (partyRun d x (t - ps.used)
      { ps with cfg := { ps.cfg with state := some (resumeState ev) } }).used ≤ t := by
    have : ({ ps with cfg := { ps.cfg with state := some (resumeState ev) } } :
        PartyState).used = ps.used := rfl
    omega
  unfold PartyDesc.toPartyStep
  dsimp only
  generalize partyRun d x (t - ps.used)
      { ps with cfg := { ps.cfg with state := some (resumeState ev) } } = ps' at h1 h3
  refine ⟨?_, ?_, ?_⟩
  · split <;> exact h1
  · split <;> exact h3
  · intro o ho
    split at ho
    · injection ho with ho
      subst ho
      simpa using h1.out_len.trans h3
    all_goals simp at ho

/-- Auxiliary estimate for
`shadowAliceRp_step3_innerParty`:
the first halt output of a replay of the abstract party of a description from a state satisfying
the invariant is at most the budget long. -/
private theorem
shadowAliceRp_step3_innerParty_step3_replay
    {d : PartyDesc} {D : ℕ} (hD : descLen d ≤ D) (h5 : 5 ≤ D) (x : List ℕ) (t : ℕ) :
    ∀ (evs : List (Option Bool)) (ps : PartyState), PartyInv D x.length ps.used ps →
      ps.used ≤ t →
      ∀ o, ((d.toPartyStep x t).replay ps evs).findSome? PartyAct.haltOut? = some o →
        o.length ≤ t := by
  intro evs
  induction evs with
  | nil => intro ps _ _ o ho; simp [PartyStep.replay] at ho
  | cons ev evs ih =>
    intro ps h hu o ho
    obtain ⟨h1, h2, h3⟩ :=
      shadowAliceRp_step3_innerParty_step2_activation
        hD h5 x t ps ev h hu
    simp only [PartyStep.replay, List.findSome?_cons] at ho
    cases hact : ((d.toPartyStep x t).step ps ev).2 with
    | send b =>
      rw [hact] at ho
      simp only [PartyAct.haltOut?] at ho
      exact ih _ h1 h2 o ho
    | stuck =>
      rw [hact] at ho
      simp only [PartyAct.haltOut?] at ho
      exact ih _ h1 h2 o ho
    | halt o' =>
      rw [hact] at ho
      simp only [PartyAct.haltOut?] at ho
      cases ho
      exact h3 _ hact

/-- Auxiliary lemma for
`shadowAliceRp_step3_innerParty_step4_shadowStep`:
on any input `w`, one shadow-Alice activation either keeps the inner party state or replaces it by
one activation of the inner party `PA` of `P.alice` (on `sdNat κ` and the coins parsed from `w`, at
budget `κ ^ D_P + C_P`), and either keeps the stored output or stores the first halt output (or
`[]`) of a replay of `PA` from the current inner state. -/
private theorem
shadowAliceRp_step3_innerParty_step4_shadowStep_aux_shape
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (w : List Bool) (s : ShadowState) (ev : Option Bool) (PA : PartyStep PartyState)
    (hPA : P.alice.toPartyStep ((sdNat s.κ ++
      ((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
        (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2.drop
          (P.coinsA s.κ ^ 2)).take (P.coinsA s.κ)).map Turing.MultiTapeTM.Universal.eBit)
      (s.κ ^ D_P + C_P) = PA) :
    ((shadowAliceStep P D_P C_P (w, (s, ev))).1.innerPs = s.innerPs ∨
      ∃ evIn, (shadowAliceStep P D_P C_P (w, (s, ev))).1.innerPs = (PA.step s.innerPs evIn).1) ∧
    ((shadowAliceStep P D_P C_P (w, (s, ev))).1.innerOut = s.innerOut ∨
      ∃ evs, (shadowAliceStep P D_P C_P (w, (s, ev))).1.innerOut =
        some (((PA.replay s.innerPs evs).findSome? PartyAct.haltOut?).getD [])) := by
  unfold shadowAliceStep
  extract_lets w₀ s₀ ev₀ dm dc dd dn dα C_N d rest₀ n κ sA sB msgL keyL ℓ M padBit
    padPairs a₀ masksFlat T PA₀ finish s₁ s₂ counted ctr evIn r
  have hPA0 : PA₀ = PA := hPA
  have h1 : s₁.innerPs = s.innerPs ∧ s₁.innerOut = s.innerOut := by
    dsimp [s₁]
    split_ifs <;> simp [s₀]
  have h2 : s₂.innerPs = s.innerPs ∧ s₂.innerOut = s.innerOut := by
    dsimp [s₂]
    split_ifs <;> simp [h1]
  have hr0 : r.1 = (PA₀.step s₂.innerPs evIn).1 := rfl
  have hr : r.1 = (PA.step s.innerPs evIn).1 := by rw [hr0, h2.1, hPA0]
  have hk : ∀ evs, ((PA₀.replay s₂.innerPs evs).findSome? PartyAct.haltOut?).getD [] =
      ((PA.replay s.innerPs evs).findSome? PartyAct.haltOut?).getD [] := by
    intro evs
    rw [hPA0, h2.1]
  split_ifs <;> cases r.2
  all_goals first
    | exact ⟨Or.inl h2.1, Or.inl h2.2⟩
    | exact ⟨Or.inr ⟨evIn, hr⟩, Or.inl h2.2⟩
    | exact ⟨Or.inl h2.1, Or.inr ⟨evIn :: List.replicate T none, congrArg some (hk _)⟩⟩

/-- Auxiliary estimate for
`shadowAliceRp_step3_innerParty`:
one shadow-Alice activation, from a state with `κ = sp.κ` whose inner party satisfies the
invariant indexed by its used steps (with used steps at most `T = κ ^ D_P + C_P`) and whose stored
output has length at most `T`, keeps `κ`, the invariant, the bound on the used steps and the bound
on the stored output. The inner state changes only through one activation of the inner party of
`P.alice` on `sdNat κ ++ a'` at budget `T`, and `innerOut` is set only to the first
halt output of a replay of the inner party. -/
private theorem
shadowAliceRp_step3_innerParty_step4_shadowStep
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {α : ℕ} (_ : α ≤ (shadowParams P m C_N n).sA)
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      h.length = (shadowParams P m C_N n).sA ^ 2 →
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL →
        let sp := shadowParams P m C_N n
        let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat
        ∀ (s : ShadowState), s.κ = sp.κ →
          PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.alice) 5)
            ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
            s.innerPs.used s.innerPs →
          s.innerPs.used ≤ sp.κ ^ D_P + C_P →
          (s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧
            out.length ≤ sp.κ ^ D_P + C_P) →
          ∀ ev : Option Bool,
            (shadowAliceStep P D_P C_P (wA, (s, ev))).1.κ = sp.κ ∧
            PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.alice) 5)
              ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
              (shadowAliceStep P D_P C_P (wA, (s, ev))).1.innerPs.used
              (shadowAliceStep P D_P C_P (wA, (s, ev))).1.innerPs ∧
            (shadowAliceStep P D_P C_P (wA, (s, ev))).1.innerPs.used ≤ sp.κ ^ D_P + C_P ∧
            ((shadowAliceStep P D_P C_P (wA, (s, ev))).1.innerOut = none ∨
              ∃ out, (shadowAliceStep P D_P C_P (wA, (s, ev))).1.innerOut = some out ∧
                out.length ≤ sp.κ ^ D_P + C_P) := by
  intro m C_N d n α hα a' h masksFlat hh hmf sp wA s hκ hParty hused hOut ev
  have hD : Turing.MultiTapeTM.Universal.descLen P.alice ≤
      max (Turing.MultiTapeTM.Universal.descLen P.alice) 5 := Nat.le_max_left _ _
  have h5 : 5 ≤ max (Turing.MultiTapeTM.Universal.descLen P.alice) 5 := Nat.le_max_right _ _
  have hrest : (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting wA).2).2).2).2).2 =
        h ++ (List.ofFn a' ++ masksFlat) := by
    simp only [wA, List.append_assoc, sdNat, decodeSelfDelimiting_selfDelimitingCode_append]
  have hh2 : h.length = P.coinsA s.κ ^ 2 := by
    rw [hκ]
    exact hh
  have hA2 : (List.ofFn a').length = P.coinsA s.κ := by
    rw [List.length_ofFn, hκ]
    rfl
  have ha : (((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting wA).2).2).2).2).2.drop
        (P.coinsA s.κ ^ 2)).take (P.coinsA s.κ)) = List.ofFn a' := by
    rw [hrest, List.drop_left' hh2]
    exact List.take_left' hA2
  have hPA : P.alice.toPartyStep ((sdNat s.κ ++
      ((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
        (decodeSelfDelimiting (decodeSelfDelimiting wA).2).2).2).2).2.drop
          (P.coinsA s.κ ^ 2)).take (P.coinsA s.κ)).map Turing.MultiTapeTM.Universal.eBit)
      (s.κ ^ D_P + C_P) =
      P.alice.toPartyStep ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit)
        (sp.κ ^ D_P + C_P) := by
    rw [ha, hκ]
  obtain ⟨hPs, hOutShape⟩ :=
    shadowAliceRp_step3_innerParty_step4_shadowStep_aux_shape
      (P := P) D_P C_P wA s ev _ hPA
  have hκ' : (shadowAliceStep P D_P C_P (wA, (s, ev))).1.κ = s.κ :=
    (shadowAliceRp_act_step1_frame
      (P := P) D_P C_P wA s ev).2.1
  refine ⟨hκ'.trans hκ, ?_, ?_, ?_⟩
  · rcases hPs with hsame | ⟨e, hstep⟩
    · rw [hsame]
      exact hParty
    · rw [hstep]
      exact (shadowAliceRp_step3_innerParty_step2_activation
        (d := P.alice) hD h5
        ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit)
        (sp.κ ^ D_P + C_P) s.innerPs e hParty hused).1
  · rcases hPs with hsame | ⟨e, hstep⟩
    · rw [hsame]
      exact hused
    · rw [hstep]
      exact (shadowAliceRp_step3_innerParty_step2_activation
        (d := P.alice) hD h5
        ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit)
        (sp.κ ^ D_P + C_P) s.innerPs e hParty hused).2.1
  · rcases hOutShape with hsame | ⟨evs, hout⟩
    · rw [hsame]
      exact hOut
    · right
      refine ⟨_, hout, ?_⟩
      cases hf : ((P.alice.toPartyStep
          ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit)
          (sp.κ ^ D_P + C_P)).replay s.innerPs evs).findSome? PartyAct.haltOut? with
      | none => simp
      | some out =>
          have ho :=
            shadowAliceRp_step3_innerParty_step3_replay
              (d := P.alice) hD h5
              ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit)
              (sp.κ ^ D_P + C_P) evs s.innerPs hParty hused out hf
          simpa using ho

/-- Auxiliary estimate for
`shadowAliceRp`:
keep the inner Alice state within its bounded execution invariant and bound a stored inner
output. -/
private theorem
shadowAliceRp_step3_innerParty
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {α : ℕ} (_ : α ≤ (shadowParams P m C_N n).sA)
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      h.length = (shadowParams P m C_N n).sA ^ 2 →
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL →
        let sp := shadowParams P m C_N n
        let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat
        let A : PartyStep ShadowState :=
          ⟨shadowAliceInit P D_P C_P wA, fun s ev => shadowAliceStep P D_P C_P (wA, (s, ev))⟩
        let AA := A.absorbHalt
        ∀ (eventsA : List (Option Bool)) {s : ShadowState},
          AA.replayState AA.init eventsA = .inl s →
            PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.alice) 5)
                ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
                (sp.κ ^ D_P + C_P) s.innerPs ∧
              (s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧
                out.length ≤ sp.κ ^ D_P + C_P) := by
  intro m C_N d n α hα a' h masksFlat hh hmf sp wA A AA eventsA s hr
  let D := max (Turing.MultiTapeTM.Universal.descLen P.alice) 5
  let X := ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
  let T := sp.κ ^ D_P + C_P
  let OutBound : Option (List Bool) → Prop := fun out =>
    out = none ∨ ∃ bits, out = some bits ∧ bits.length ≤ T
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.κ = sp.κ ∧ PartyInv D X s.innerPs.used s.innerPs ∧ s.innerPs.used ≤ T ∧
        OutBound s.innerOut
    | .inr _ => True
  have hh' : h.length = P.coinsA (rescale m n) ^ 2 := by
    simpa [sp, shadowParams] using hh
  have hfields :=
    stepRun_shadowParties_aliceInit_fields
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n) (α := α)
    (a' := a') (h := h) (masksFlat := masksFlat) hh'
  have hA_κ : A.init.κ = sp.κ := by
    change (stepRun_shadowParties_aliceParty P D_P C_P wA).init.κ = rescale m n
    exact hfields.2.1
  have hDrop : List.drop (P.coinsA (rescale m n) ^ 2)
      (h ++ (List.ofFn a' ++ masksFlat)) = List.ofFn a' ++ masksFlat := List.drop_left' hh'
  have hspA : sp.sA = P.coinsA (rescale m n) := by simp [sp, shadowParams]
  have hTake : List.take (P.coinsA (rescale m n)) (List.ofFn a' ++ masksFlat) = List.ofFn a' := by
    rw [← hspA]
    exact List.take_left' (by simp [sp])
  have hspκ : sp.κ = rescale m n := by simp [sp, shadowParams]
  have hA_inner : A.init.innerPs =
      (P.alice.toPartyStep ((sdNat sp.κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit) T).init := by
    change (shadowAliceInit P D_P C_P wA).innerPs = _
    simp only [shadowAliceInit, wA, List.append_assoc, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, hDrop, hTake]
    rw [hspκ]
    rfl
  have hA_out : A.init.innerOut = none := by
    change (shadowAliceInit P D_P C_P wA).innerOut = none
    rfl
  have hCfg : Turing.MultiTapeTM.Universal.Inv D X 0
      (Turing.MultiTapeTM.Universal.init P.alice) := by
    exact Turing.MultiTapeTM.Universal.inv_mono_D (Nat.le_max_left _ _) (Nat.le_refl 0)
      (Turing.MultiTapeTM.Universal.inv_init P.alice
        ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit))
  have hInit : Good AA.init := by
    change A.init.κ = sp.κ ∧ PartyInv D X A.init.innerPs.used A.init.innerPs ∧
      A.init.innerPs.used ≤ T ∧ OutBound A.init.innerOut
    rw [hA_inner]
    refine ⟨hA_κ, ?_, Nat.zero_le _, ?_⟩
    · change PartyInv D X 0 ⟨Turing.MultiTapeTM.Universal.init P.alice, [], 0⟩
      exact ⟨hCfg, by simp, by intro o ho; simp at ho, Nat.le_refl 0⟩
    · simp [OutBound, hA_out]
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (AA.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out =>
        simp [Good, AA, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hκ, hParty, hused, hOut⟩
        have hPres :=
          shadowAliceRp_step3_innerParty_step4_shadowStep
            (P := P) D_P C_P m C_N d n (α := α) hα (a' := a') (h := h)
            (masksFlat := masksFlat) hh hmf s hκ hParty hused hOut ev
        cases hraw : shadowAliceStep P D_P C_P (wA, (s, ev)) with
        | mk s' act =>
            have hPres' : s'.κ = sp.κ ∧ PartyInv D X s'.innerPs.used s'.innerPs ∧
                s'.innerPs.used ≤ T ∧ OutBound s'.innerOut := by
              rw [hraw] at hPres
              simpa only [Prod.fst, D, X, T] using hPres
            have hAbsorb : AA.step (.inl s) ev =
                (match act with
                | .halt out => (.inr out, .halt out)
                | _ => (.inl s', act)) := by
              simp only [AA, A, PartyStep.absorbHalt, hraw]; cases act <;> rfl
            rw [hAbsorb]
            cases act with
            | send b =>
                change Good (.inl s')
                exact hPres'
            | halt out =>
                trivial
            | stuck =>
                change Good (.inl s')
                exact hPres'
  have hReplay : ∀ (st : ShadowState ⊕ List Bool)
      (events : List (Option Bool)), Good st → Good (AA.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil =>
        intro hst
        simpa [PartyStep.replayState] using hst
    | cons ev events ih =>
        intro hst
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hst)
  have hsGood := hReplay AA.init eventsA hInit
  rw [hr] at hsGood
  simp only [Good] at hsGood
  rcases hsGood with ⟨_, hParty, hused, hOut⟩
  exact ⟨partyInv_mono hused hParty, hOut⟩

/-- Auxiliary estimate for
`shadowAliceRp_step4_encodeSize`:
bound the encoded control fields, including the binary counter, from their state invariants. -/
private theorem
shadowAliceRp_step4_encodeSize_step1_controlFields
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N n W : ℕ),
      let sp := shadowParams P m C_N n
      ∀ s : ShadowState, n.size ≤ W → s.nBin = n → s.κ = sp.κ →
        s.ownBlock.length ≤ W + sp.sA → s.masksBuf = [] → s.phase ≤ 3 →
        s.ctr ≤ sp.M + n + sp.msgL →
          (Cslib.Encoding.encNat s.nBin).length + s.κ + s.ownBlock.length +
            s.masksBuf.length + s.phase +
            (Cslib.Encoding.encNat s.ctr).length ≤
              R.eval (sp.κ + C_N + m + W) := by
  let K := D₃ + 1
  let E := 2 * D₃ + 2
  let cM := 2 * K * K + 5 * K + 2
  let c := cM + 2 * K + 9
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ E, ?_⟩
  intro m C_N n W sp s hnsize hn hκ hown hmasks hphase hctr
  let X := sp.κ + C_N + m + W
  let Z := X + 1
  let T := Z ^ E
  have hκX : sp.κ ≤ X := by dsimp [X]; omega
  have hCNX : C_N ≤ X := by dsimp [X]; omega
  have hWX : W ≤ X := by dsimp [X]; omega
  have hXZ : X ≤ Z := by dsimp [Z]; omega
  have hZpos : 1 ≤ Z := by dsimp [Z]; omega
  have hTpos : 1 ≤ T := by
    dsimp [T]
    calc
      1 = 1 ^ E := by simp
      _ ≤ Z ^ E := Nat.pow_le_pow_left (by omega) E
  have hpowD : sp.κ ^ D₃ ≤ Z ^ D₃ :=
    Nat.pow_le_pow_left (by omega) D₃
  have hpowDpos : 1 ≤ Z ^ D₃ := by
    calc
      1 = 1 ^ D₃ := by simp
      _ ≤ Z ^ D₃ := Nat.pow_le_pow_left (by omega) D₃
  have hpowDE : Z ^ D₃ ≤ T := by
    dsimp [T, E]
    exact Nat.pow_le_pow_right hZpos (by omega)
  have hpow2E : Z ^ (2 * D₃) ≤ T := by
    dsimp [T, E]
    exact Nat.pow_le_pow_right hZpos (by omega)
  have hpowD2E : Z ^ (D₃ + 2) ≤ T := by
    dsimp [T, E]
    exact Nat.pow_le_pow_right hZpos (by omega)
  have hparamSum :
      P.coinsA (rescale m n) + P.coinsB (rescale m n) +
        P.msgLen (rescale m n) + P.keyLen (rescale m n) ≤
        (rescale m n) ^ D₃ + D₃ := hbnd (rescale m n)
  have hA : sp.sA ≤ sp.κ ^ D₃ + D₃ := by
    dsimp [sp, shadowParams]
    omega
  have hB : sp.sB ≤ sp.κ ^ D₃ + D₃ := by
    dsimp [sp, shadowParams]
    omega
  have hmsg : sp.msgL ≤ sp.κ ^ D₃ + D₃ := by
    dsimp [sp, shadowParams]
    omega
  have hkey : sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
    dsimp [sp, shadowParams]
    omega
  have hbudget : sp.κ ^ D₃ + D₃ ≤ K * (Z ^ D₃) := by
    calc
      sp.κ ^ D₃ + D₃ ≤ Z ^ D₃ + D₃ * (Z ^ D₃) := by
        apply Nat.add_le_add hpowD
        calc
          D₃ = D₃ * 1 := by omega
          _ ≤ D₃ * (Z ^ D₃) := Nat.mul_le_mul_left D₃ hpowDpos
      _ = K * (Z ^ D₃) := by dsimp [K]; ring
  have hApoly : sp.sA ≤ K * (Z ^ D₃) := hA.trans hbudget
  have hBpoly : sp.sB ≤ K * (Z ^ D₃) := hB.trans hbudget
  have hmsgpoly : sp.msgL ≤ K * (Z ^ D₃) := hmsg.trans hbudget
  have hkeypoly : sp.keyL ≤ K * (Z ^ D₃) := hkey.trans hbudget
  have hA_T : sp.sA ≤ K * T := by
    calc
      sp.sA ≤ K * (Z ^ D₃) := hApoly
      _ ≤ K * T := Nat.mul_le_mul_left K hpowDE
  have hB_T : sp.sB ≤ K * T := by
    calc
      sp.sB ≤ K * (Z ^ D₃) := hBpoly
      _ ≤ K * T := Nat.mul_le_mul_left K hpowDE
  have hmsg_T : sp.msgL ≤ K * T := by
    calc
      sp.msgL ≤ K * (Z ^ D₃) := hmsgpoly
      _ ≤ K * T := Nat.mul_le_mul_left K hpowDE
  have hkey_T : sp.keyL ≤ K * T := by
    calc
      sp.keyL ≤ K * (Z ^ D₃) := hkeypoly
      _ ≤ K * T := Nat.mul_le_mul_left K hpowDE
  have hsq (u : ℕ) (hu : u ≤ K * (Z ^ D₃)) :
      u * u ≤ K * K * T := by
    calc
      u * u ≤ (K * (Z ^ D₃)) * (K * (Z ^ D₃)) := Nat.mul_le_mul hu hu
      _ = K * K * ((Z ^ D₃) * (Z ^ D₃)) := by ring
      _ = K * K * (Z ^ (2 * D₃)) := by rw [← Nat.pow_add]; congr 2; omega
      _ ≤ K * K * T := Nat.mul_le_mul_left (K * K) hpow2E
  have hell' : (C_N + 3) * n.size ≤ 3 * (Z ^ 2) := by
    have hcn3 : C_N + 3 ≤ X + 3 := Nat.add_le_add_right hCNX 3
    have hx3 : X + 3 ≤ 3 * Z := by dsimp [Z]; omega
    have hnX : n.size ≤ X := hnsize.trans hWX
    calc
      (C_N + 3) * n.size ≤ (X + 3) * X := Nat.mul_le_mul hcn3 hnX
      _ ≤ (3 * Z) * Z := Nat.mul_le_mul hx3 hXZ
      _ = 3 * (Z ^ 2) := by rw [pow_two]; ring
  have hell : sp.ℓ ≤ 3 * (Z ^ 2) := by
    simpa [sp, shadowParams] using hell'
  have hsqA : sp.sA * sp.sA ≤ K * K * T := hsq sp.sA hApoly
  have hsqB : sp.sB * sp.sB ≤ K * K * T := hsq sp.sB hBpoly
  have hℓkey : sp.ℓ * sp.keyL ≤ 3 * K * T := by
    calc
      sp.ℓ * sp.keyL ≤ (3 * (Z ^ 2)) * (K * (Z ^ D₃)) :=
        Nat.mul_le_mul hell hkeypoly
      _ = 3 * K * ((Z ^ 2) * (Z ^ D₃)) := by ring
      _ = 3 * K * (Z ^ (D₃ + 2)) := by
        rw [← Nat.pow_add]
        exact congrArg (fun e => 3 * K * Z ^ e) (by omega)
      _ ≤ 3 * K * T := Nat.mul_le_mul_left (3 * K) hpowD2E
  have hAplus : sp.sA + 1 ≤ (K + 1) * T := by
    calc
      sp.sA + 1 ≤ K * T + T := Nat.add_le_add hA_T hTpos
      _ = (K + 1) * T := by ring
  have hBplus : sp.sB + 1 ≤ (K + 1) * T := by
    calc
      sp.sB + 1 ≤ K * T + T := Nat.add_le_add hB_T hTpos
      _ = (K + 1) * T := by ring
  have hlenA : sp.lenA ≤ (K * K + 4 * K + 1) * T := by
    have hraw :
        sp.sA * sp.sA + (sp.sA + 1) + sp.ℓ * sp.keyL ≤
          (K * K * T) + ((K + 1) * T) + (3 * K * T) := by omega
    calc
      sp.lenA ≤ (K * K * T) + ((K + 1) * T) + (3 * K * T) := by
        simpa [sp, shadowParams] using hraw
      _ = (K * K + 4 * K + 1) * T := by ring
  have hlenB : sp.lenB ≤ (K * K + K + 1) * T := by
    have hraw :
        sp.sB * sp.sB + (sp.sB + 1) ≤ (K * K * T) + ((K + 1) * T) := by omega
    calc
      sp.lenB ≤ (K * K * T) + ((K + 1) * T) := by
        simpa [sp, shadowParams] using hraw
      _ = (K * K + K + 1) * T := by ring
  have hMraw : sp.M ≤ sp.lenA + sp.lenB := by
    dsimp [sp, shadowParams]
    omega
  have hM : sp.M ≤ cM * T := by
    calc
      sp.M ≤ sp.lenA + sp.lenB := hMraw
      _ ≤ (K * K + 4 * K + 1) * T + (K * K + K + 1) * T :=
        Nat.add_le_add hlenA hlenB
      _ = cM * T := by dsimp [cM]; ring
  have hctrSize :
      (Cslib.Encoding.encNat s.ctr).length ≤ sp.M + W + sp.msgL + 2 := by
    rw [Turing.MultiTapeTM.length_encNat_eq_size]
    calc
      s.ctr.size ≤ (sp.M + n + sp.msgL).size := Nat.size_le_size hctr
      _ ≤ (sp.M + n).size + sp.msgL.size + 1 := Nat.size_add_le _ _
      _ ≤ sp.M.size + n.size + 1 + sp.msgL.size + 1 := by
        have h := Nat.size_add_le sp.M n
        omega
      _ ≤ sp.M + W + sp.msgL + 2 := by
        have hMsize : sp.M.size ≤ sp.M := Nat.size_le_self _
        have hNsize : n.size ≤ W := hnsize
        have hmsgsize : sp.msgL.size ≤ sp.msgL := Nat.size_le_self _
        omega
  have hκ_T : sp.κ ≤ T := by
    calc
      sp.κ ≤ X := hκX
      _ ≤ Z := hXZ
      _ ≤ T := by
        dsimp [T, E]
        calc
          Z = Z ^ 1 := by simp
          _ ≤ Z ^ (2 * D₃ + 2) := Nat.pow_le_pow_right hZpos (by omega)
  have hW_T' : W ≤ T := by
    calc
      W ≤ X := hWX
      _ ≤ Z := hXZ
      _ ≤ T := by
        dsimp [T, E]
        calc
          Z = Z ^ 1 := by simp
          _ ≤ Z ^ (2 * D₃ + 2) := Nat.pow_le_pow_right hZpos (by omega)
  have hown_T : s.ownBlock.length ≤ (K + 1) * T := by
    calc
      s.ownBlock.length ≤ W + sp.sA := hown
      _ ≤ T + K * T := Nat.add_le_add hW_T' hA_T
      _ = (K + 1) * T := by ring
  have hctr_T :
      (Cslib.Encoding.encNat s.ctr).length ≤ (cM + K + 3) * T := by
    calc
      (Cslib.Encoding.encNat s.ctr).length ≤ sp.M + W + sp.msgL + 2 := hctrSize
      _ ≤ cM * T + T + K * T + 2 * T := by omega
      _ = (cM + K + 3) * T := by ring
  have hNenc : (Cslib.Encoding.encNat s.nBin).length ≤ W := by
    rw [hn, Turing.MultiTapeTM.length_encNat_eq_size]
    exact hnsize
  have hmasksZero : s.masksBuf.length = 0 := by simp [hmasks]
  have hmain :
      (Cslib.Encoding.encNat s.nBin).length + s.κ + s.ownBlock.length +
        s.masksBuf.length + s.phase + (Cslib.Encoding.encNat s.ctr).length ≤ c * T := by
    rw [hmasksZero]
    have hphase_T : s.phase ≤ 3 * T := by omega
    calc
      _ ≤ T + T + (K + 1) * T + 3 * T + (cM + K + 3) * T := by
        omega
      _ = c * T := by dsimp [c, cM]; ring
  have heval :
      (Polynomial.C c * (Polynomial.X + 1) ^ E).eval X = c * T := by
    simp [T, Z, X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
  change (Cslib.Encoding.encNat s.nBin).length + s.κ + s.ownBlock.length +
      s.masksBuf.length + s.phase + (Cslib.Encoding.encNat s.ctr).length ≤
    (Polynomial.C c * (Polynomial.X + 1) ^ E).eval X
  rw [heval]
  exact hmain

/-- Auxiliary estimate for
`shadowAliceRp_step4_encodeSize`:
bound the encoded inner Alice state using `length_ePartyState_le` and its `PartyInv`. -/
private theorem
shadowAliceRp_step4_encodeSize_step2_innerParty
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N n X : ℕ) {a' : Fin (shadowParams P m C_N n).sA → Bool},
      (shadowParams P m C_N n).κ ≤ X → ∀ ps : PartyState,
        PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.alice) 5)
          ((sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
            Turing.MultiTapeTM.Universal.eBit).length
          ((shadowParams P m C_N n).κ ^ D_P + C_P) ps →
        (ePartyState ps).length ≤ R.eval X := by
  let D := max (Turing.MultiTapeTM.Universal.descLen P.alice) 5
  let E := max 1 (max D₃ D_P)
  let C := 2000 * (D + 1) ^ 2 * (D₃ + C_P + 10)
  refine ⟨Polynomial.C C * (Polynomial.X + 1) ^ E, ?_⟩
  intro m C_N n X a' hκ ps hInv
  let sp := shadowParams P m C_N n
  let q := (X + 1) ^ E
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hE : 1 ≤ E := by dsimp [E]; omega
  have hbase : 1 ≤ X + 1 := by omega
  have hq : 1 ≤ q := by
    dsimp [q]
    exact Nat.one_le_pow _ _ (by omega)
  have hXq : X + 1 ≤ q := by
    dsimp [q]
    calc
      X + 1 = (X + 1) ^ 1 := by simp
      _ ≤ (X + 1) ^ E := Nat.pow_le_pow_right hbase (by dsimp [E]; omega)
  have hκ' : sp.κ ≤ X := hκ
  have hκD₃ : sp.κ ^ D₃ ≤ q := by
    dsimp [q]
    calc
      sp.κ ^ D₃ ≤ (X + 1) ^ D₃ :=
        Nat.pow_le_pow_left (by omega : sp.κ ≤ X + 1) D₃
      _ ≤ (X + 1) ^ E := Nat.pow_le_pow_right hbase (by dsimp [E]; omega)
  have hκDP : sp.κ ^ D_P ≤ q := by
    dsimp [q]
    calc
      sp.κ ^ D_P ≤ (X + 1) ^ D_P :=
        Nat.pow_le_pow_left (by omega : sp.κ ≤ X + 1) D_P
      _ ≤ (X + 1) ^ E := Nat.pow_le_pow_right hbase (by dsimp [E]; omega)
  have hsA : sp.sA ≤ sp.κ ^ D₃ + D₃ := by
    have hsAeq : sp.sA = P.coinsA sp.κ := by simp [sp, shadowParams]
    rw [hsAeq]
    have hh := hbnd sp.κ
    omega
  have hsAq : sp.sA ≤ (D₃ + 1) * q := by
    calc
      sp.sA ≤ q + D₃ := hsA.trans (Nat.add_le_add_right hκD₃ D₃)
      _ ≤ (D₃ + 1) * q := by nlinarith [hq]
  have hInput :
      ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length ≤
        (D₃ + 5) * q := by
    have hsd : (sdNat sp.κ).length ≤ 3 * sp.κ + 1 := by
      rw [length_sdNat]
      have hsize := Nat.size_le_self sp.κ
      have hsize' := Nat.size_le_self sp.κ.size
      omega
    simp only [List.length_map, List.length_append, List.length_ofFn]
    have hsdq : (sdNat sp.κ).length ≤ 3 * q := by omega
    change (sdNat sp.κ).length + sp.sA ≤ (D₃ + 5) * q
    calc
      (sdNat sp.κ).length + sp.sA ≤ 3 * q + (D₃ + 1) * q :=
        Nat.add_le_add hsdq hsAq
      _ ≤ (D₃ + 5) * q := by nlinarith [hq]
  have htime : sp.κ ^ D_P + C_P ≤ (C_P + 1) * q := by
    calc
      sp.κ ^ D_P + C_P ≤ q + C_P := Nat.add_le_add_right hκDP C_P
      _ ≤ (C_P + 1) * q := by nlinarith [hq]
  have hInput4 := Nat.mul_le_mul_left 4 hInput
  have hTimeCoeff := Nat.mul_le_mul_left (48 * D ^ 2 + 92 * D + 3) htime
  have hConst := Nat.mul_le_mul_left (22 * D + 14) hq
  have hstate := length_ePartyState_le hInv
  change (ePartyState ps).length ≤
      2 * cfgBound D
          ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
          (sp.κ ^ D_P + C_P) +
        1 + 2 * ((sp.κ ^ D_P + C_P) * (2 * D + 1)) + 1 +
          (sp.κ ^ D_P + C_P) at hstate
  have hstate' : (ePartyState ps).length ≤
      (4 * (D₃ + 5) + (48 * D ^ 2 + 92 * D + 3) * (C_P + 1) + 22 * D + 14) * q := by
    calc
      (ePartyState ps).length ≤
          2 * cfgBound D
              ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
              (sp.κ ^ D_P + C_P) +
            1 + 2 * ((sp.κ ^ D_P + C_P) * (2 * D + 1)) + 1 +
              (sp.κ ^ D_P + C_P) := hstate
      _ ≤ _ := by
        dsimp [cfgBound, tapeBound]
        nlinarith [hInput4, hTimeCoeff, hConst]
  have hcoeff :
      4 * (D₃ + 5) + (48 * D ^ 2 + 92 * D + 3) * (C_P + 1) + 22 * D + 14 ≤ C := by
    dsimp [C]
    nlinarith
  have hfinal : (ePartyState ps).length ≤ C * q := by
    exact hstate'.trans (Nat.mul_le_mul_right q hcoeff)
  have heval : (Polynomial.C C * (Polynomial.X + 1) ^ E).eval X = C * q := by
    simp [q]
  simpa only [heval] using hfinal

/-- Auxiliary estimate for
`shadowAliceRp_step4_encodeSize`:
bound the encoded stored output from its length invariant. -/
private theorem
shadowAliceRp_step4_encodeSize_step3_innerOutput
    (D_P C_P : ℕ) :
    ∃ R : Polynomial ℕ, ∀ (X : ℕ) (s : ShadowState), s.κ ≤ X →
      (s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧
        out.length ≤ s.κ ^ D_P + C_P) →
      (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits s.innerOut).length ≤
        R.eval X := by
  refine ⟨Polynomial.C (C_P + 2) * (Polynomial.X + 1) ^ D_P, ?_⟩
  intro X s hκ hout
  have hpow : s.κ ^ D_P ≤ (X + 1) ^ D_P :=
    Nat.pow_le_pow_left (by omega) D_P
  have hpos : 1 ≤ (X + 1) ^ D_P := by
    calc
      1 = 1 ^ D_P := by simp
      _ ≤ (X + 1) ^ D_P := Nat.pow_le_pow_left (by omega) D_P
  cases hio : s.innerOut with
  | none =>
      simp only [Turing.MultiTapeTM.encSilentOption_none, List.length_nil]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rw [Nat.add_mul]
      omega
  | some out =>
      have houtLen : out.length ≤ s.κ ^ D_P + C_P := by
        rcases hout with hnone | ⟨out', houtEq, houtLen⟩
        · simp [hio] at hnone
        · have houtEq' : out' = out := Option.some.inj (houtEq.symm.trans hio)
          subst out'
          exact houtLen
      simp only [Turing.MultiTapeTM.encSilentOption_some, List.length_cons,
        Turing.MultiTapeTM.encBits_apply]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have hcoeff : C_P ≤ C_P * (X + 1) ^ D_P := by
        calc
          C_P = C_P * 1 := by simp
          _ ≤ C_P * (X + 1) ^ D_P := Nat.mul_le_mul_left C_P hpos
      rw [Nat.add_mul]
      omega

/-- Auxiliary estimate for
`shadowAliceRp_step4_encodeSize`:
the fixed tuple encoding of a shadow state is bounded by the sum of its encoded fields. -/
private theorem
shadowAliceRp_step4_encodeSize_step4_recordFields
    (s : ShadowState) :
    (encShadowState s).length ≤ 256 *
      ((Cslib.Encoding.encNat s.nBin).length + s.κ + s.ownBlock.length +
        s.masksBuf.length + s.phase + (Cslib.Encoding.encNat s.ctr).length +
        (ePartyState s.innerPs).length +
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits s.innerOut).length + 1) := by
  simp only [encShadowState_apply, encShadowStateFields, Turing.MultiTapeTM.length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate, Turing.MultiTapeTM.encBits_apply]
  omega

/-- Auxiliary estimate for
`shadowAliceRp`:
estimate the encoded shadow state from the phase, counter, block, and inner-party bounds. -/
private theorem
shadowAliceRp_step4_encodeSize
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N d n : ℕ) {α : ℕ}
      (_hα : α ≤ (shadowParams P m C_N n).sA)
      {a' : Fin (shadowParams P m C_N n).sA → Bool} {h masksFlat : List Bool},
      h.length = (shadowParams P m C_N n).sA ^ 2 →
      masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL →
        let sp := shadowParams P m C_N n
        let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat
        ∀ s : ShadowState,
          n.size ≤ wA.length → s.nBin = n → s.κ = sp.κ →
          s.ownBlock.length ≤ wA.length + sp.sA → s.masksBuf = [] →
          s.phase ≤ 3 → s.ctr ≤ sp.M + n + sp.msgL →
          PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.alice) 5)
            ((sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit).length
            (sp.κ ^ D_P + C_P) s.innerPs →
          (s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧
            out.length ≤ sp.κ ^ D_P + C_P) →
      (encShadowState s).length ≤ R.eval (sp.κ + C_N + m + wA.length) := by
  obtain ⟨Rctrl, hctrl⟩ :=
    shadowAliceRp_step4_encodeSize_step1_controlFields
      hbnd
  obtain ⟨Rinner, hinner⟩ :=
    shadowAliceRp_step4_encodeSize_step2_innerParty
      (P := P) D_P C_P hbnd
  obtain ⟨Rout, hout⟩ :=
    shadowAliceRp_step4_encodeSize_step3_innerOutput
      D_P C_P
  refine ⟨Polynomial.C 256 * (Rctrl + Rinner + Rout + 1), ?_⟩
  intro m C_N d n α hα a' h masksFlat hh hmf sp wA s hnsize hn hκ hown hmasks
    hphase hctr hParty hOut
  let X := sp.κ + C_N + m + wA.length
  have hXκ : sp.κ ≤ X := by dsimp [X]; omega
  have hcontrol := hctrl m C_N n wA.length s hnsize hn hκ hown hmasks hphase hctr
  have hinner := hinner m C_N n X hXκ s.innerPs hParty
  have hOut' : s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧
      out.length ≤ s.κ ^ D_P + C_P := by simpa [hκ] using hOut
  have hout' := hout X s (by
    rw [hκ]
    exact hXκ) hOut'
  have hfields :=
    shadowAliceRp_step4_encodeSize_step4_recordFields
      s
  have hsum :
      (Cslib.Encoding.encNat s.nBin).length + s.κ + s.ownBlock.length +
        s.masksBuf.length + s.phase + (Cslib.Encoding.encNat s.ctr).length +
        (ePartyState s.innerPs).length +
        (Turing.MultiTapeTM.encSilentOption Turing.MultiTapeTM.encBits s.innerOut).length + 1 ≤
      (Rctrl + Rinner + Rout + 1).eval X := by
    have hcontrol' :
        (Cslib.Encoding.encNat s.nBin).length + s.κ + s.ownBlock.length +
          s.masksBuf.length + s.phase + (Cslib.Encoding.encNat s.ctr).length ≤
            Rctrl.eval X := by
      simpa [X] using hcontrol
    have heval : (Rctrl + Rinner + Rout + 1).eval X =
        Rctrl.eval X + Rinner.eval X + Rout.eval X + 1 := by simp
    rw [heval]
    omega
  have hmul := Nat.mul_le_mul_left 256 hsum
  have hEval : 256 * (Rctrl + Rinner + Rout + 1).eval X =
      (Polynomial.C 256 * (Rctrl + Rinner + Rout + 1)).eval
        (sp.κ + C_N + m + wA.length) := by simp [X]
  exact hfields.trans (hmul.trans (le_of_eq hEval))

/-- Auxiliary estimate for
`exists_shadowPartyDescs_haltCost_step1_replayStateBound`:
bound every non-halted Alice replay state by a polynomial in its actual input length and the
outer parameters. The input-length estimate bounds this polynomial uniformly in the outer
parameters. -/
private theorem shadowAliceRp
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (_hP : P.IsPoly) (_hfix : P.FixedLength)
    (_hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {α : ℕ} (_ : α ≤ sp.sA) {a' : Fin sp.sA → Bool}
          {h masksFlat : List Bool},
          h.length = sp.sA ^ 2 → masksFlat.length = sp.ℓ * sp.keyL →
          let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
            List.ofFn a' ++ masksFlat
          let A : PartyStep ShadowState :=
            ⟨shadowAliceInit P D_P C_P wA, fun s ev =>
              shadowAliceStep P D_P C_P (wA, (s, ev))⟩
          let AA := A.absorbHalt
          ∀ (eventsA : List (Option Bool)) {s : ShadowState},
            AA.replayState AA.init eventsA = .inl s →
              s.nBin = n ∧ s.κ = sp.κ ∧
                (encShadowState s).length ≤ R.eval (sp.κ + C_N + m + wA.length) := by
  obtain ⟨R, hR⟩ :=
    shadowAliceRp_step4_encodeSize
      (P := P) D_P C_P hbnd
  refine ⟨R, ?_⟩
  intro m C_N d hm hd
  apply Filter.Eventually.of_forall
  intro n sp α hα a' h masksFlat hh hmf wA A AA eventsA s hr
  have hnsize :=
    shadowAliceRp_step1_inputHeaderSize
      (P := P) m C_N d n (α := α) hα (a' := a') (h := h)
      (masksFlat := masksFlat) hh hmf
  have hctrl :=
    shadowAliceRp_control
      (P := P) D_P C_P m C_N d n (α := α) hα (a' := a') (h := h)
      (masksFlat := masksFlat) hh hmf eventsA hr
  rcases hctrl with ⟨hn, hκ, hown, hmasks, hphase, hctr⟩
  have hinner :=
    shadowAliceRp_step3_innerParty
      (P := P) D_P C_P m C_N d n (α := α) hα (a' := a') (h := h)
      (masksFlat := masksFlat) hh hmf eventsA hr
  rcases hinner with ⟨hParty, hout⟩
  exact ⟨hn, hκ, hR m C_N d n hα (a' := a') (h := h) (masksFlat := masksFlat) hh hmf s
    hnsize hn hκ hown hmasks hphase hctr hParty hout⟩

/-- Auxiliary estimate for
`shadowBobRp`: propagate the
parsed length and rescaled parameter through Bob's replay. The `inr` states created by an absorbed
halt stay halted, so every final `inl` state inherits the two coordinates from the initial state. -/
private theorem
shadowBobRp_step1_coordinates
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s → s.nBin = n ∧ s.κ = sp.κ := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.nBin = n ∧ s.κ = sp.κ
    | .inr _ => True
  have hinit : Good BB.init := by
    have hg' : g.length = P.coinsB (rescale m n) ^ 2 := by
      simpa [sp, shadowParams] using hg
    have hfields :=
      stepRun_shadowParties_bobInit_fields
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (β := β) (b' := b') (g := g) hg'
    change B.init.nBin = n ∧ B.init.κ = sp.κ
    constructor
    · exact hfields.1
    · simpa [B, stepRun_shadowParties_bobParty, wB, sp, shadowParams] using hfields.2.1
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (BB.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, BB, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hsn, hsk⟩
        have hcoords : (shadowBobStep P D_P C_P (wB, (s, ev))).1.nBin = s.nBin ∧
            (shadowBobStep P D_P C_P (wB, (s, ev))).1.κ = s.κ := by
          unfold shadowBobStep
          extract_lets w1 s1 ev1 dm dc dd dn dβ C_N d rest n κ sA sB msgL keyL ℓ M padBit padPairs b
            T PB fin s₁ s₂ j lo buf counted ctr evIn r k1 k2
          have h1n : s₁.nBin = s.nBin := by dsimp [s₁]; split_ifs <;> rfl
          have h1κ : s₁.κ = s.κ := by dsimp [s₁]; split_ifs <;> rfl
          have h2n : s₂.nBin = s.nBin := by dsimp [s₂]; split_ifs <;> simp [h1n]
          have h2κ : s₂.κ = s.κ := by dsimp [s₂]; split_ifs <;> simp [h1κ]
          simp only [h2n, h2κ]
          split_ifs <;> cases r.2 <;> simp [h2n, h2κ]
        cases hstep : shadowBobStep P D_P C_P (wB, (s, ev)) with
        | mk s' act =>
            have hcoords' : s'.nBin = s.nBin ∧ s'.κ = s.κ := by
              simpa [hstep] using hcoords
            have hnewn : s'.nBin = n := hcoords'.1.trans hsn
            have hnewκ : s'.κ = sp.κ := hcoords'.2.trans hsk
            dsimp [BB, B, PartyStep.absorbHalt]
            cases act <;> simp [Good, hstep, hnewn, hnewκ]
  have hstate : ∀ (st : ShadowState ⊕ List Bool) (events : List (Option Bool)),
      Good st → Good (BB.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil => intro hs; simpa [PartyStep.replayState] using hs
    | cons ev events ih =>
        intro hs
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hs)
  intro s hr
  have hs := hstate BB.init eventsB hinit
  simpa [Good, hr] using hs

/-- Auxiliary estimate for
`shadowBobRp_step2_resources`:
Bob's published block is fixed after initialization and fits in the input plus its padding. -/
private theorem
shadowBobRp_step2_resources_step1_ownBlock
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s →
          s.ownBlock.length ≤ wB.length + sp.sB + 1 := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.ownBlock = B.init.ownBlock
    | .inr _ => True
  have hg' : g.length = P.coinsB (rescale m n) ^ 2 := by
    simpa [sp, shadowParams] using hg
  have hfields :=
    stepRun_shadowParties_bobInit_fields
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (β := β) (b' := b') (g := g) hg'
  have hinitBlock : B.init.ownBlock =
      g ++ wpad sp.sB (Cslib.BitString.LinearHash.wordHash (min β sp.sB) g (List.ofFn b')) := by
    simpa [B, stepRun_shadowParties_bobParty, wB, sp, shadowParams] using hfields.2.2.2.2.2
  have hhash :
      (Cslib.BitString.LinearHash.wordHash (min β sp.sB) g (List.ofFn b')).length ≤ sp.sB := by
    rw [Cslib.BitString.LinearHash.length_wordHash]
    exact Nat.min_le_right _ _
  have hlenG : sp.sB ^ 2 = g.length := by
    simpa [sp, shadowParams] using hg'.symm
  have hlen : B.init.ownBlock.length = sp.sB ^ 2 + sp.sB + 1 := by
    rw [hinitBlock, List.length_append, hlenG, length_wpad hhash]
    omega
  have hinit : Good BB.init := by
    simp [Good, BB, B, PartyStep.absorbHalt]
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (BB.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, BB, PartyStep.absorbHalt]
    | inl s =>
        have hpres : (shadowBobStep P D_P C_P (wB, (s, ev))).1.ownBlock = s.ownBlock := by
          unfold shadowBobStep
          extract_lets w1 s1 ev1 dm dc dd dn dβ C_N' d' rest n' κ sA sB msgL keyL ℓ M padBit
            padPairs b T PB fin s₁ s₂ j lo buf counted ctr evIn r k1 k2
          have h1 : s₁.ownBlock = s.ownBlock := by
            dsimp [s₁]
            split_ifs <;> rfl
          have h2 : s₂.ownBlock = s.ownBlock := by
            dsimp [s₂]
            split_ifs <;> simp [h1]
          split_ifs <;> cases r.2 <;> simp [h2]
        cases hstep : shadowBobStep P D_P C_P (wB, (s, ev)) with
        | mk s' act =>
            have hpres' : s'.ownBlock = s.ownBlock := by simpa [hstep] using hpres
            dsimp [BB, B, PartyStep.absorbHalt]
            cases act <;> simp [Good, hstep, hs, hpres']
  have hstate : ∀ (st : ShadowState ⊕ List Bool) (events : List (Option Bool)),
      Good st → Good (BB.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil => intro hs; simpa [PartyStep.replayState] using hs
    | cons ev events ih =>
        intro hs
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hs)
  intro s hr
  have hs := hstate BB.init eventsB hinit
  have hsame : s.ownBlock = B.init.ownBlock := by
    have hs' : Good (.inl s) := by simpa only [hr] using hs
    simpa only [Good] using hs'
  have hwb : sp.sB ^ 2 ≤ wB.length := by
    dsimp [wB]
    simp only [List.length_append, hlenG]
    omega
  rw [hsame, hlen]
  omega

/-- Auxiliary estimate for
`shadowBobRp_step2_resources_step2_schedule`:
one Bob activation preserves the phase-indexed bounds on its counter. -/
private theorem
shadowBobRp_step2_resources_step2_schedule_step1_singleActivation
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      ∀ (s : ShadowState) (ev : Option Bool),
        s.nBin = n → s.κ = sp.κ → s.phase ≤ 3 →
        (s.phase = 0 → s.ctr ≤ sp.M) →
        (s.phase = 1 → s.ctr ≤ sp.padPairs) →
        (s.phase = 2 ∨ s.phase = 3 → s.ctr ≤ sp.msgL) →
        let s' := (shadowBobStep P D_P C_P (wB, (s, ev))).1
        s'.nBin = n ∧ s'.κ = sp.κ ∧ s'.phase ≤ 3 ∧
          (s'.phase = 0 → s'.ctr ≤ sp.M) ∧
          (s'.phase = 1 → s'.ctr ≤ sp.padPairs) ∧
          (s'.phase = 2 ∨ s'.phase = 3 → s'.ctr ≤ sp.msgL) := by
  intro m C_N d n β hβ b' g hg sp wB s ev hn hκ hph h0 h1 h23 s'
  have hdec :=
    stepRun_shadowParties_bobReplay_transitions_decode
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d)
      (n := n) (β := β) (b' := b') (g := g) hg
  have hCN : List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting wB).2).1 = C_N :=
    hdec.2.2.2.1
  dsimp only [s']
  unfold shadowBobStep
  extract_lets w1 s1 ev1 dm dc dd dn dβ CN' d' rest n' κ' sA sB msgL keyL ℓ M padBit padPairs b T PB
    fin s₁ s₂ j lo buf counted ctr evIn r kk1 kk2
  have hCN': CN' = C_N := hCN
  have hn' : n' = n := hn
  have hκ' : κ' = sp.κ := hκ
  have hM : M = sp.M := by
    simp only [M, sA, sB, ℓ, keyL, hCN', hn', hκ', sp, shadowParams]
  have hpad : padPairs = sp.padPairs := by
    simp only [padPairs, padBit, M, sA, sB, ℓ, msgL, keyL, hCN', hn', hκ', sp, shadowParams]
  have hmsg : msgL = sp.msgL := by
    simp only [msgL, hκ', sp, shadowParams]
  have h1n : s₁.nBin = n := by dsimp [s₁]; split_ifs <;> simpa using hn
  have h1κ : s₁.κ = sp.κ := by dsimp [s₁]; split_ifs <;> simpa using hκ
  have h2n : s₂.nBin = n := by dsimp [s₂]; split_ifs <;> simpa using h1n
  have h2κ : s₂.κ = sp.κ := by dsimp [s₂]; split_ifs <;> simpa using h1κ
  have hph' : s1.phase ≤ 3 := hph
  have h0' : s1.phase = 0 → s1.ctr ≤ M := by rw [hM]; exact h0
  have h1' : s1.phase = 1 → s1.ctr ≤ padPairs := by rw [hpad]; exact h1
  have h23' : s1.phase = 2 ∨ s1.phase = 3 → s1.ctr ≤ msgL := by rw [hmsg]; exact h23
  have h1ph : s₁.phase ≤ 3 := by dsimp [s₁]; split_ifs <;> simp [hph']
  have h1c0 : s₁.phase = 0 → s₁.ctr < M := by
    dsimp [s₁]; split_ifs with hc
    · intro h; simp at h
    · intro h; have := h0' h; omega
  have h1c1 : s₁.phase = 1 → s₁.ctr ≤ padPairs := by
    dsimp [s₁]; split_ifs with hc
    · intro _; exact Nat.zero_le _
    · exact h1'
  have h1c23 : s₁.phase = 2 ∨ s₁.phase = 3 → s₁.ctr ≤ msgL := by
    dsimp [s₁]; split_ifs with hc
    · intro h; simp at h
    · exact h23'
  have h2ph : s₂.phase ≤ 3 := by dsimp [s₂]; split_ifs <;> simp [h1ph]
  have h2c0 : s₂.phase = 0 → s₂.ctr < M := by
    dsimp [s₂]; split_ifs with hc
    · intro h; simp at h
    · exact h1c0
  have h2c1 : s₂.phase = 1 → s₂.ctr < padPairs := by
    dsimp [s₂]; split_ifs with hc
    · intro h; simp at h
    · intro h; have := h1c1 h; omega
  have h2c23 : s₂.phase = 2 ∨ s₂.phase = 3 → s₂.ctr ≤ msgL := by
    dsimp [s₂]; split_ifs with hc
    · intro _; exact Nat.zero_le _
    · exact h1c23
  have hctr : s₂.phase = 2 → ctr ≤ msgL := by
    intro h2
    have h := h2c23 (Or.inl h2)
    dsimp only [ctr]
    split_ifs with hc
    · simp only [counted, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hlt, _⟩, _⟩ := hc
      omega
    · exact h
  have hj : j = s₂.ctr := rfl
  by_cases hp0 : s₂.phase = 0
  · rw [ite_eq_left hp0]
    dsimp only
    refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
    · intro _; have := h2c0 hp0; omega
    · intro h; omega
    · intro h; omega
  by_cases hp1 : s₂.phase = 1
  · rw [ite_eq_right hp0, ite_eq_left hp1]
    dsimp only
    refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
    · intro h; omega
    · intro _; have := h2c1 hp1; omega
    · intro h; omega
  by_cases hp2 : s₂.phase = 2
  · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_left hp2]
    have hc := hctr hp2
    by_cases hA : ctr < msgL ∧ ctr % 2 = 1
    · rw [ite_eq_left hA]
      split
      · dsimp only
        refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
        · intro h; omega
        · intro h; omega
        · intro _; omega
      · dsimp only
        refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
        · intro h; omega
        · intro h; omega
        · intro _; omega
      · dsimp only
        refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
        · intro h; omega
        · intro h; omega
        · intro _; omega
    · rw [ite_eq_right hA]
      by_cases hB : ctr = msgL ∧ msgL % 2 = 1
      · rw [ite_eq_left hB]
        by_cases hpb : padBit = 1
        · rw [ite_eq_left hpb]
          dsimp only
          refine ⟨h2n, h2κ, by omega, ?_, ?_, ?_⟩
          · intro h; omega
          · intro h; omega
          · intro _; omega
        · rw [ite_eq_right hpb]
          dsimp only
          refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
          · intro h; omega
          · intro h; omega
          · intro _; omega
      · rw [ite_eq_right hB]
        dsimp only
        refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
        · intro h; omega
        · intro h; omega
        · intro _; omega
  · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_right hp2]
    dsimp only
    refine ⟨h2n, h2κ, h2ph, ?_, ?_, ?_⟩
    · intro h; omega
    · intro h; omega
    · intro h; have := h2c23 h; omega

/-- Auxiliary estimate for
`shadowBobRp_step2_resources`:
the phase and counter follow the scheduled block, padding, and protocol intervals. -/
private theorem
shadowBobRp_step2_resources_step2_schedule
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s →
          s.phase ≤ 3 ∧
          s.ctr ≤ n + sp.sA ^ 2 + sp.sA + 1 + sp.ℓ * sp.keyL + sp.sB ^ 2 +
            sp.sB + sp.msgL + 1 := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧ s.phase ≤ 3 ∧
        (s.phase = 0 → s.ctr ≤ sp.M) ∧
        (s.phase = 1 → s.ctr ≤ sp.padPairs) ∧
        (s.phase = 2 ∨ s.phase = 3 → s.ctr ≤ sp.msgL)
    | .inr _ => True
  have hg' : g.length = P.coinsB (rescale m n) ^ 2 := by
    simpa [sp, shadowParams] using hg
  have hinitFields :=
    stepRun_shadowParties_bobInit_fields
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (β := β) (b' := b') (g := g) hg'
  have hinit : Good BB.init := by
    change B.init.nBin = n ∧ B.init.κ = sp.κ ∧ B.init.phase ≤ 3 ∧
      (B.init.phase = 0 → B.init.ctr ≤ sp.M) ∧
      (B.init.phase = 1 → B.init.ctr ≤ sp.padPairs) ∧
      (B.init.phase = 2 ∨ B.init.phase = 3 → B.init.ctr ≤ sp.msgL)
    rcases hinitFields with ⟨hn, hκ, hphase, hctr, _⟩
    change B.init.nBin = n at hn
    change B.init.κ = rescale m n at hκ
    change B.init.phase = 0 at hphase
    change B.init.ctr = 0 at hctr
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · exact hκ
    · omega
    · intro hp
      rw [hctr]
      exact Nat.zero_le _
    · intro hp
      omega
    · intro hp
      omega
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (BB.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, BB, B, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hsn, hsk, hphase, hctr0, hctr1, hctr23⟩
        have hraw :=
          shadowBobRp_step2_resources_step2_schedule_step1_singleActivation
            (P := P) D_P C_P m C_N d n hβ (b' := b') (g := g) hg s ev hsn hsk
            hphase hctr0 hctr1 hctr23
        cases hact : shadowBobStep P D_P C_P (wB, (s, ev)) with
        | mk s' act =>
            have hraw' : s'.nBin = n ∧ s'.κ = sp.κ ∧ s'.phase ≤ 3 ∧
                (s'.phase = 0 → s'.ctr ≤ sp.M) ∧
                (s'.phase = 1 → s'.ctr ≤ sp.padPairs) ∧
                (s'.phase = 2 ∨ s'.phase = 3 → s'.ctr ≤ sp.msgL) := by
              have hfst : (shadowBobStep P D_P C_P (wB, (s, ev))).1 = s' := by rw [hact]
              rw [← hfst]
              exact hraw
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hraw'
            cases act with
            | send b =>
                have h : (BB.step (.inl s) ev).1 = .inl s' := by
                  simp [BB, B, PartyStep.absorbHalt, hact]
                rw [h]
                exact ⟨a1, a2, a3, a4, a5, a6⟩
            | halt k =>
                have h : (BB.step (.inl s) ev).1 = .inr k := by
                  simp [BB, B, PartyStep.absorbHalt, hact]
                rw [h]
                trivial
            | stuck =>
                have h : (BB.step (.inl s) ev).1 = .inl s' := by
                  simp [BB, B, PartyStep.absorbHalt, hact]
                rw [h]
                exact ⟨a1, a2, a3, a4, a5, a6⟩
  have hstate : ∀ (st : ShadowState ⊕ List Bool) (events : List (Option Bool)),
      Good st → Good (BB.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil => intro hs; simpa [PartyStep.replayState] using hs
    | cons ev events ih =>
        intro hs
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hs)
  intro s hr
  have hs := hstate BB.init eventsB hinit
  rcases (show Good (.inl s) from by simpa only [hr] using hs) with
    ⟨_hn, _hκ, hphase, hctr0, hctr1, hctr23⟩
  have hM : sp.M ≤ sp.sA ^ 2 + (sp.sA + 1) + sp.ℓ * sp.keyL +
      sp.sB ^ 2 + (sp.sB + 1) := by
    dsimp [sp, shadowParams]
    simp only [pow_two]
    simp only [Nat.max_def]
    split_ifs <;> omega
  have hpad : sp.padPairs ≤ n := by
    dsimp [sp, shadowParams]
    omega
  have hctr : s.ctr ≤ sp.M + sp.padPairs + sp.msgL := by
    omega
  exact ⟨hphase, by omega⟩

/-- One activation of the shadow Bob keeps his coordinates `nBin`, `κ`; it ends in phase `0`
only from phase `0`, with the counter advanced by one; and it changes the mask buffer only by
appending one bit, in phase `0`, at a counter inside the mask interval computed from `κ`, `n`
and the `C_N` decoded from his input. -/
private theorem
shadowBobRp_step2_resources_step3_masksBuf_aux_struct
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (w : List Bool)
    (s : ShadowState) (ev : Option Bool) (X : ShadowState × PartyAct)
    (hX : X = shadowBobStep P D_P C_P (w, (s, ev))) :
    X.1.nBin = s.nBin ∧ X.1.κ = s.κ ∧
      (X.1.phase = 0 → s.phase = 0 ∧ X.1.ctr = s.ctr + 1) ∧
      (X.1.masksBuf = s.masksBuf ∨
        (X.1.phase = 0 ∧
          P.coinsA s.κ * P.coinsA s.κ + (P.coinsA s.κ + 1) ≤ s.ctr ∧
          s.ctr < P.coinsA s.κ * P.coinsA s.κ + (P.coinsA s.κ + 1) +
            (List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting w).2).1 + 3) *
              s.nBin.size * P.keyLen s.κ ∧
          X.1.masksBuf.length = s.masksBuf.length + 1)) := by
  unfold shadowBobStep at hX
  extract_lets w' s' ev' dm dc dd dn dβ CN d' rest n' κ' sA sB msgL keyL ℓ M padBit padPairs b''
    T PB finish s₁ s₂ j lo buf counted ctr evIn r k1 k2 at hX
  have hs' : s' = s := rfl
  have h₂ : s₂.nBin = s.nBin ∧ s₂.κ = s.κ ∧ s₂.masksBuf = s.masksBuf := by
    simp only [s₂, s₁]
    split_ifs <;> simp [hs']
  obtain ⟨h2n, h2k, h2b⟩ := h₂
  have h20 : s₂.phase = 0 → s₂ = s := by
    simp only [s₂, s₁]
    split_ifs <;> simp [hs']
  by_cases hp0 : s₂.phase = 0
  · have hs2 : s₂ = s := h20 hp0
    rw [ite_eq_left hp0] at hX
    subst hX
    have hj : j = s.ctr := congrArg ShadowState.ctr hs2
    refine ⟨h2n, h2k, fun _ => ⟨by rw [← hs2]; exact hp0, by change j + 1 = s.ctr + 1; rw [hj]⟩,
      ?_⟩
    by_cases hin : lo ≤ j ∧ j < lo + ℓ * keyL
    · right
      have hbuf : buf = s₂.masksBuf ++ [ev'.getD false] := ite_eq_left hin
      obtain ⟨hin1, hin2⟩ := hin
      rw [hj] at hin1 hin2
      refine ⟨hp0, hin1, hin2, ?_⟩
      change buf.length = s.masksBuf.length + 1
      rw [hbuf, h2b, List.length_append, List.length_singleton]
    · left
      have hbuf : buf = s₂.masksBuf := ite_eq_right hin
      change buf = s.masksBuf
      rw [hbuf, h2b]
  · rw [ite_eq_right hp0] at hX
    split_ifs at hX <;> (try split at hX) <;> subst hX <;>
      first
      | exact ⟨h2n, h2k, fun h => absurd h hp0, Or.inl h2b⟩
      | exact ⟨h2n, h2k, fun h => by simp at h, Or.inl h2b⟩

/-- Auxiliary estimate for
`shadowBobRp_step2_resources`:
Bob records at most the bits in the fixed mask interval. -/
private theorem
shadowBobRp_step2_resources_step3_masksBuf
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s → s.masksBuf.length ≤ sp.ℓ * sp.keyL := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧ s.masksBuf.length ≤ sp.ℓ * sp.keyL ∧
        (s.phase = 0 → s.masksBuf.length ≤ s.ctr - (sp.sA * sp.sA + (sp.sA + 1)))
    | .inr _ => True
  have hg' : g.length = P.coinsB (rescale m n) ^ 2 := by
    simpa [sp, shadowParams] using hg
  have hfields :=
    stepRun_shadowParties_bobInit_fields
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (β := β) (b' := b') (g := g) hg'
  have hdec :=
    stepRun_shadowParties_bobReplay_transitions_decode
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d)
      (n := n) (β := β) (b' := b') (g := g) hg
  have hCN : List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting wB).2).1 = C_N :=
    hdec.2.2.2.1
  have hℓK : sp.ℓ * sp.keyL = (C_N + 3) * n.size * P.keyLen sp.κ := rfl
  have hlo : sp.sA * sp.sA + (sp.sA + 1) =
      P.coinsA sp.κ * P.coinsA sp.κ + (P.coinsA sp.κ + 1) := rfl
  have hinit : Good BB.init := by
    rcases hfields with ⟨hn, hκ, _, _, hbuf, _⟩
    change B.init.nBin = n at hn
    change B.init.κ = rescale m n at hκ
    change B.init.masksBuf = [] at hbuf
    change B.init.nBin = n ∧ B.init.κ = sp.κ ∧ B.init.masksBuf.length ≤ sp.ℓ * sp.keyL ∧
      (B.init.phase = 0 →
        B.init.masksBuf.length ≤ B.init.ctr - (sp.sA * sp.sA + (sp.sA + 1)))
    rw [hbuf]
    exact ⟨hn, hκ, Nat.zero_le _, fun _ => Nat.zero_le _⟩
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (BB.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, BB, B, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hsn, hsk, hlen, hlen0⟩
        obtain ⟨h1, h2, h3, h4⟩ :=
          shadowBobRp_step2_resources_step3_masksBuf_aux_struct
            P D_P C_P wB s ev _ rfl
        rw [hCN, hsn, hsk, ← hℓK, ← hlo] at h4
        have hgood : Good (.inl (shadowBobStep P D_P C_P (wB, (s, ev))).1) := by
          refine ⟨h1.trans hsn, h2.trans hsk, ?_, ?_⟩
          · rcases h4 with h4 | ⟨hp, _, hlt, hl⟩
            · rw [h4]
              exact hlen
            · have := hlen0 (h3 hp).1
              omega
          · intro hp
            obtain ⟨hp', hc⟩ := h3 hp
            have := hlen0 hp'
            rcases h4 with h4 | ⟨_, hge, hlt, hl⟩
            · rw [h4, hc]
              omega
            · omega
        cases hact : shadowBobStep P D_P C_P (wB, (s, ev)) with
        | mk s' act =>
            rw [hact] at hgood
            cases act with
            | send b =>
                have h : (BB.step (.inl s) ev).1 = .inl s' := by
                  simp [BB, B, PartyStep.absorbHalt, hact]
                rw [h]
                exact hgood
            | halt k =>
                have h : (BB.step (.inl s) ev).1 = .inr k := by
                  simp [BB, B, PartyStep.absorbHalt, hact]
                rw [h]
                trivial
            | stuck =>
                have h : (BB.step (.inl s) ev).1 = .inl s' := by
                  simp [BB, B, PartyStep.absorbHalt, hact]
                rw [h]
                exact hgood
  have hstate : ∀ (st : ShadowState ⊕ List Bool) (events : List (Option Bool)),
      Good st → Good (BB.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil => intro hs; simpa [PartyStep.replayState] using hs
    | cons ev events ih =>
        intro hs
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hs)
  intro s hr
  have hs := hstate BB.init eventsB hinit
  rcases (show Good (.inl s) from by simpa only [hr] using hs) with ⟨_, _, hlen, _⟩
  exact hlen

/-- Running a party for any number of computing steps preserves the step-indexed `PartyInv`. -/
private theorem
shadowBobRp_step2_resources_step4_innerParty_aux_partyRunInv
    {d : PartyDesc} {x : List ℕ} {D : ℕ}
    (hD : Turing.MultiTapeTM.Universal.descLen d ≤ D) :
    ∀ (steps : ℕ) (p : PartyState),
      PartyInv D x.length p.used p →
        PartyInv D x.length (partyRun d x steps p).used (partyRun d x steps p) := by
  intro steps
  induction steps with
  | zero =>
      intro p hp
      simpa [partyRun] using hp
  | succ steps ih =>
      intro p hp
      cases hstate : p.cfg.state with
      | none =>
          simpa [partyRun, hstate] using hp
      | some q =>
          by_cases hq1 : q = 1
          · subst q
            simpa [partyRun, hstate] using hp
          · by_cases hq2 : q = 2
            · subst q
              simpa [partyRun, hstate] using hp
            · have hnext₀ := partyInv_computeStep hD hp
              have hopt : (Turing.MultiTapeTM.Universal.step d x p.cfg).2.elim []
                  (fun v => [v]) = (Turing.MultiTapeTM.Universal.step d x p.cfg).2.toList := by
                cases (Turing.MultiTapeTM.Universal.step d x p.cfg).2 <;> rfl
              have hnext : PartyInv D x.length (partyComputeStep d x p).used
                  (partyComputeStep d x p) := by
                simpa [partyComputeStep, hopt] using hnext₀
              have hrun := ih (partyComputeStep d x p) hnext
              simpa [partyRun, hstate, hq1, hq2, partyComputeStep, hopt] using hrun

/-- A clocked party activation preserves the invariant indexed by the current step count. -/
private theorem
shadowBobRp_step2_resources_step4_innerParty_aux_activationInv
    {d : PartyDesc} {x : List ℕ} {D T : ℕ}
    (hD : Turing.MultiTapeTM.Universal.descLen d ≤ D)
    (hresume : ∀ ev : Option Bool, resumeState ev ≤ D)
    (p : PartyState) (ev : Option Bool) (hp : p.used ≤ T)
    (hInv : PartyInv D x.length p.used p) :
    PartyInv D x.length ((d.toPartyStep x T).step p ev).1.used
      ((d.toPartyStep x T).step p ev).1 ∧
      ((d.toPartyStep x T).step p ev).1.used ≤ T := by
  let p₀ : PartyState := { p with cfg := { p.cfg with state := some (resumeState ev) } }
  have hInv₀ : PartyInv D x.length p₀.used p₀ := by
    refine ⟨?_, hInv.out_len, hInv.out_val, hInv.used_le⟩
    simpa [p₀] using Turing.MultiTapeTM.Universal.inv_setState (hresume ev) hInv.cfg
  have hrun :=
    shadowBobRp_step2_resources_step4_innerParty_aux_partyRunInv
      hD (T - p.used) p₀ hInv₀
  have hrunUsed := used_partyRun_le d x (T - p.used) p₀
  have hp₀ : p₀.used = p.used := rfl
  have hbound : (partyRun d x (T - p.used) p₀).used ≤ T := by
    calc
      (partyRun d x (T - p.used) p₀).used ≤ p₀.used + (T - p.used) := hrunUsed.2
      _ = T := by rw [hp₀]; omega
  have hfst : ((d.toPartyStep x T).step p ev).1 = partyRun d x (T - p.used) p₀ := by
    cases hstate : (partyRun d x (T - p.used) p₀).cfg.state with
    | none => simp [PartyDesc.toPartyStep, p₀, hstate]
    | some q =>
        cases q with
        | zero => simp [PartyDesc.toPartyStep, p₀, hstate]
        | succ q =>
            cases q with
            | zero => simp [PartyDesc.toPartyStep, p₀, hstate]
            | succ q =>
                cases q with
                | zero => simp [PartyDesc.toPartyStep, p₀, hstate]
                | succ q => simp [PartyDesc.toPartyStep, p₀, hstate]
  constructor
  · rw [hfst]
    exact hrun
  · rw [hfst]
    exact hbound

/-- One activation of the shadow Bob only changes the inner party state by (at most) one
activation of the inner Bob. -/
private theorem
shadowBobRp_step2_resources_step4_innerParty_aux_struct
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (w : List Bool)
    (s : ShadowState) (ev : Option Bool) (X : ShadowState × PartyAct)
    (hX : X = shadowBobStep P D_P C_P (w, (s, ev))) :
    X.1.nBin = s.nBin ∧ X.1.κ = s.κ ∧
      (X.1.innerPs = s.innerPs ∨ ∃ ev',
        X.1.innerPs = ((P.bob.toPartyStep
          ((sdNat s.κ ++ ((((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2).drop
        (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ))).map Turing.MultiTapeTM.Universal.eBit)
          (s.κ ^ D_P + C_P)).step s.innerPs ev').1) := by
  unfold shadowBobStep at hX
  extract_lets w' s' ev' dm dc dd dn dβ CN d' rest n' κ' sA sB msgL keyL ℓ M padBit padPairs b''
    T PB finish s₁ s₂ j lo buf counted ctr evIn r k1 k2 at hX
  have hs' : s' = s := rfl
  have hPB : PB = P.bob.toPartyStep
      ((sdNat s.κ ++ ((((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2).drop
        (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ))).map Turing.MultiTapeTM.Universal.eBit)
          (s.κ ^ D_P + C_P) := rfl
  have h₂ : s₂.nBin = s.nBin ∧ s₂.κ = s.κ ∧ s₂.innerPs = s.innerPs := by
    simp only [s₂, s₁]
    split_ifs <;> simp [hs']
  obtain ⟨h2n, h2k, h2p⟩ := h₂
  split_ifs at hX <;> (try split at hX) <;> subst hX <;>
    first
    | exact ⟨h2n, h2k, Or.inl h2p⟩
    | exact ⟨h2n, h2k, Or.inr ⟨evIn, by rw [← hPB, ← h2p]⟩⟩

/-- Auxiliary estimate for
`shadowBobRp_step2_resources`:
the inner Bob state stays within the protocol's clocked `PartyInv`. -/
private theorem
shadowBobRp_step2_resources_step4_innerParty
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s →
          PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5)
            ((sdNat sp.κ).length + sp.sB) (sp.κ ^ D_P + C_P) s.innerPs := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB
  let D := max (Turing.MultiTapeTM.Universal.descLen P.bob) 5
  let X := (sdNat sp.κ).length + sp.sB
  let T := sp.κ ^ D_P + C_P
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧
        PartyInv D X s.innerPs.used s.innerPs ∧ s.innerPs.used ≤ T
    | .inr _ => True
  have hdecode :=
    stepRun_shadowParties_bobReplay_transitions_decode
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d)
      (n := n) (β := β) (b' := b') (g := g) hg
  have hκ : sp.κ = rescale m n := by simp [sp, shadowParams]
  have hinitN : B.init.nBin = n := by
    change (shadowBobInit P D_P C_P wB).nBin = n
    exact hdecode.1
  have hinitκ : B.init.κ = sp.κ := by
    change (shadowBobInit P D_P C_P wB).κ = sp.κ
    rw [hκ]
    exact hdecode.2.1
  let xB := ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit)
  have hbLen : (List.ofFn b').length = sp.sB := List.length_ofFn
  have hxB : xB.length = X := by
    simp only [xB, X, List.length_map, List.length_append, hbLen]
  have hres : ∀ ev : Option Bool, resumeState ev ≤ D := by
    intro ev
    refine le_trans ?_ (Nat.le_max_right _ _)
    cases ev with
    | none => simp [resumeState]
    | some b => cases b <;> simp [resumeState]
  have hinitParty : PartyInv D X 0 ((P.bob.toPartyStep xB T).init) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hinit := Turing.MultiTapeTM.Universal.inv_init P.bob xB
      have hinit' := Turing.MultiTapeTM.Universal.inv_mono_D (D' := D)
        (Nat.le_max_left _ _) (j' := 0) le_rfl hinit
      change Turing.MultiTapeTM.Universal.Inv D X 0 (Turing.MultiTapeTM.Universal.init P.bob)
      rw [← hxB]
      exact hinit'
    · simp [PartyDesc.toPartyStep]
    · simp [PartyDesc.toPartyStep]
    · simp [PartyDesc.toPartyStep]
  have hinitInner : B.init.innerPs = (P.bob.toPartyStep xB T).init := by
    exact hdecode.2.2.1
  have hinitGood : Good BB.init := by
    change B.init.nBin = n ∧ B.init.κ = sp.κ ∧
      PartyInv D X B.init.innerPs.used B.init.innerPs ∧ B.init.innerPs.used ≤ T
    refine ⟨hinitN, hinitκ, ?_, ?_⟩
    · rw [hinitInner]
      simpa [PartyDesc.toPartyStep] using hinitParty
    · simp [hinitInner, PartyDesc.toPartyStep, T]
  have hstep1 : ∀ (s : ShadowState) (ev : Option Bool), s.nBin = n → s.κ = sp.κ →
      PartyInv D X s.innerPs.used s.innerPs → s.innerPs.used ≤ T →
      (shadowBobStep P D_P C_P (wB, (s, ev))).1.nBin = n ∧
        (shadowBobStep P D_P C_P (wB, (s, ev))).1.κ = sp.κ ∧
        PartyInv D X (shadowBobStep P D_P C_P (wB, (s, ev))).1.innerPs.used
          (shadowBobStep P D_P C_P (wB, (s, ev))).1.innerPs ∧
        (shadowBobStep P D_P C_P (wB, (s, ev))).1.innerPs.used ≤ T := by
    intro s ev hsn hsk hinv hused
    obtain ⟨h1, h2, h3⟩ :=
      shadowBobRp_step2_resources_step4_innerParty_aux_struct
        P D_P C_P wB s ev _ rfl
    refine ⟨h1.trans hsn, h2.trans hsk, ?_⟩
    rcases h3 with h3 | ⟨ev', h3⟩
    · rw [h3]
      exact ⟨hinv, hused⟩
    · have hbdec : (((decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
          (decodeSelfDelimiting (decodeSelfDelimiting wB).2).2).2).2).2).drop
            (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ) = List.ofFn b' := by
        have hg' : g.length = P.coinsB s.κ ^ 2 := by rw [hsk]; exact hg
        have hrest : (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
            (decodeSelfDelimiting (decodeSelfDelimiting wB).2).2).2).2).2 = g ++ List.ofFn b' :=
          hdecode.2.2.2.2.2
        rw [hrest, List.drop_left' hg']
        exact List.take_of_length_le (by rw [hsk]; exact hbLen.le)
      rw [hbdec, hsk] at h3
      have hinv' : PartyInv D xB.length s.innerPs.used s.innerPs := by
        rw [hxB]; exact hinv
      have hact :=
        shadowBobRp_step2_resources_step4_innerParty_aux_activationInv
          (d := P.bob) (x := xB) (D := D) (T := T) (Nat.le_max_left _ _) hres s.innerPs ev'
          hused hinv'
      rw [hxB] at hact
      rw [h3]
      exact hact
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (BB.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, BB, B, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hsn, hsk, hparty, hused⟩
        have hpres := hstep1 s ev hsn hsk hparty hused
        cases hact : shadowBobStep P D_P C_P (wB, (s, ev)) with
        | mk s' act =>
            rw [hact] at hpres
            have hpres' : s'.nBin = n ∧ s'.κ = sp.κ ∧
                PartyInv D X s'.innerPs.used s'.innerPs ∧ s'.innerPs.used ≤ T := hpres
            dsimp [BB, B, PartyStep.absorbHalt]
            rw [hact]
            cases act <;> simp [Good, hpres'.1, hpres'.2.1, hpres'.2.2.1, hpres'.2.2.2]
  have hstate : ∀ (st : ShadowState ⊕ List Bool) (events : List (Option Bool)),
      Good st → Good (BB.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil => intro hs; simpa [PartyStep.replayState] using hs
    | cons ev events ih =>
        intro hs
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hs)
  intro s hr
  have hs := hstate BB.init eventsB hinitGood
  have hs' : Good (.inl s) := by simpa only [hr] using hs
  have hparty : PartyInv D X s.innerPs.used s.innerPs := hs'.2.2.1
  have hused : s.innerPs.used ≤ T := hs'.2.2.2
  exact partyInv_mono hused hparty

/-- Auxiliary estimate for
`shadowBobRp_step2_resources_step5_innerOut`:
one shadow-Bob activation, from a state whose inner party satisfies the invariant indexed by its
used steps (at most `T = κ ^ D_P + C_P`) and whose stored output has length at most `T`, keeps `κ`,
the invariant, the bound on the used steps and the bound on the stored output. The inner state
changes only through one activation of the inner party of `P.bob`, and `innerOut` is set only to
the first halt output of a replay of it. -/
private theorem
shadowBobRp_step2_resources_step5_innerOut_step1_shadowStep
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (w : List Bool)
    (s : ShadowState) (ev : Option Bool) :
    let rest := (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting w).2).2).2).2).2
    let b := (rest.drop (P.coinsB s.κ ^ 2)).take (P.coinsB s.κ)
    let x := (sdNat s.κ ++ b).map Turing.MultiTapeTM.Universal.eBit
    PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5) x.length s.innerPs.used
      s.innerPs →
    s.innerPs.used ≤ s.κ ^ D_P + C_P →
    (s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧ out.length ≤ s.κ ^ D_P + C_P) →
    let r := (shadowBobStep P D_P C_P (w, (s, ev))).1
    r.κ = s.κ ∧
      PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5) x.length r.innerPs.used
        r.innerPs ∧
      r.innerPs.used ≤ s.κ ^ D_P + C_P ∧
      (r.innerOut = none ∨ ∃ out, r.innerOut = some out ∧ out.length ≤ s.κ ^ D_P + C_P) := by
  intro rest b x hP hu hO
  unfold shadowBobStep
  extract_lets w1 s1 ev1 dm dc dd dn dβ C_N d rest' n κ sA sB msgL keyL ℓ M padBit padPairs b' T PB
    fin s₁ s₂ j lo buf counted ctr evIn r k1 k2 fin2
  have hD : Turing.MultiTapeTM.Universal.descLen P.bob ≤
      max (Turing.MultiTapeTM.Universal.descLen P.bob) 5 := Nat.le_max_left _ _
  have h5 : 5 ≤ max (Turing.MultiTapeTM.Universal.descLen P.bob) 5 := Nat.le_max_right _ _
  have h1κ : s₁.κ = s.κ := by dsimp [s₁, s1]; split_ifs <;> rfl
  have h1P : s₁.innerPs = s.innerPs := by dsimp [s₁, s1]; split_ifs <;> rfl
  have h1O : s₁.innerOut = s.innerOut := by dsimp [s₁, s1]; split_ifs <;> rfl
  have h2κ : s₂.κ = s.κ := by dsimp [s₂]; split_ifs <;> simp [h1κ]
  have h2P : s₂.innerPs = s.innerPs := by dsimp [s₂]; split_ifs <;> simp [h1P]
  have h2O : s₂.innerOut = s.innerOut := by dsimp [s₂]; split_ifs <;> simp [h1O]
  have hPB : PB = P.bob.toPartyStep x (s.κ ^ D_P + C_P) := rfl
  have hP2 : PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5) x.length
      s₂.innerPs.used s₂.innerPs := by
    rw [h2P]; exact hP
  have hu2 : s₂.innerPs.used ≤ s.κ ^ D_P + C_P := by rw [h2P]; exact hu
  have hact :=
    shadowAliceRp_step3_innerParty_step2_activation
      hD h5 x (s.κ ^ D_P + C_P) s₂.innerPs evIn hP2 hu2
  rw [← hPB] at hact
  have hk1 : k1.length ≤ s.κ ^ D_P + C_P := by
    have := shadowAliceRp_step3_innerParty_step3_replay
      hD h5 x (s.κ ^ D_P + C_P) (evIn :: List.replicate T none) s₂.innerPs hP2 hu2
    rw [← hPB] at this
    dsimp only [k1]
    cases hf : List.findSome? PartyAct.haltOut?
        (PB.replay s₂.innerPs (evIn :: List.replicate T none)) with
    | none => simp
    | some o => simpa using this o hf
  have hQ2 : s₂.κ = s.κ ∧
      PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5) x.length
        s₂.innerPs.used s₂.innerPs ∧
      s₂.innerPs.used ≤ s.κ ^ D_P + C_P ∧
      (s₂.innerOut = none ∨ ∃ out, s₂.innerOut = some out ∧ out.length ≤ s.κ ^ D_P + C_P) :=
    ⟨h2κ, hP2, hu2, by rw [h2O]; exact hO⟩
  have hr1 : PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5) x.length
      r.1.used r.1 := hact.1
  have hr2 : r.1.used ≤ s.κ ^ D_P + C_P := hact.2.1
  have hk2 : k2.length ≤ s.κ ^ D_P + C_P := by
    have := shadowAliceRp_step3_innerParty_step3_replay
      hD h5 x (s.κ ^ D_P + C_P) (List.replicate (T + 1) none) s₂.innerPs hP2 hu2
    rw [← hPB] at this
    dsimp only [k2]
    cases hf : List.findSome? PartyAct.haltOut?
        (PB.replay s₂.innerPs (List.replicate (T + 1) none)) with
    | none => simp
    | some o => simpa using this o hf
  dsimp only [fin2]
  split_ifs
  all_goals try exact hQ2
  all_goals try split
  all_goals first
    | exact ⟨h2κ, hr1, hr2, hQ2.2.2.2⟩
    | exact ⟨h2κ, hP2, hu2, Or.inr ⟨k1, rfl, hk1⟩⟩

/-- Auxiliary estimate for
`shadowBobRp_step2_resources`:
every stored key is an output produced within the same clocked protocol budget. -/
private theorem
shadowBobRp_step2_resources_step5_innerOut
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s →
          (∀ out, s.innerOut = some out → out.length ≤ sp.κ ^ D_P + C_P) := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB
  let D := max (Turing.MultiTapeTM.Universal.descLen P.bob) 5
  let rest := (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting wB).2).2).2).2).2
  let xl : ℕ → ℕ := fun κ =>
    ((sdNat κ ++ (rest.drop (P.coinsB κ ^ 2)).take (P.coinsB κ)).map
      Turing.MultiTapeTM.Universal.eBit).length
  let Good : ShadowState ⊕ List Bool → Prop
    | .inl s => s.κ = sp.κ ∧ PartyInv D (xl s.κ) s.innerPs.used s.innerPs ∧
        s.innerPs.used ≤ s.κ ^ D_P + C_P ∧
        (s.innerOut = none ∨ ∃ out, s.innerOut = some out ∧ out.length ≤ s.κ ^ D_P + C_P)
    | .inr _ => True
  have hinitκ : B.init.κ = sp.κ := by
    have hcoords :=
      shadowBobRp_step1_coordinates
        (P := P) D_P C_P m C_N d n hβ (b' := b') hg [] (s := B.init)
        rfl
    exact hcoords.2
  have hinit : Good BB.init := by
    change B.init.κ = sp.κ ∧ PartyInv D (xl B.init.κ) B.init.innerPs.used B.init.innerPs ∧
      B.init.innerPs.used ≤ B.init.κ ^ D_P + C_P ∧
      (B.init.innerOut = none ∨ ∃ out, B.init.innerOut = some out ∧
        out.length ≤ B.init.κ ^ D_P + C_P)
    refine ⟨hinitκ, ?_, Nat.zero_le _, Or.inl rfl⟩
    change PartyInv D (xl B.init.κ) 0 ⟨Turing.MultiTapeTM.Universal.init P.bob, [], 0⟩
    refine ⟨?_, by simp, by intro o ho; simp at ho, Nat.le_refl 0⟩
    exact Turing.MultiTapeTM.Universal.inv_mono_D (Nat.le_max_left _ _) (Nat.le_refl 0)
      (Turing.MultiTapeTM.Universal.inv_init P.bob _)
  have hstep : ∀ (st : ShadowState ⊕ List Bool) (ev : Option Bool),
      Good st → Good (BB.step st ev).1 := by
    intro st ev hs
    cases st with
    | inr out => simp [Good, BB, PartyStep.absorbHalt]
    | inl s =>
        rcases hs with ⟨hκ, hParty, hused, hOut⟩
        have hPres :=
          shadowBobRp_step2_resources_step5_innerOut_step1_shadowStep
            P D_P C_P wB s ev hParty hused hOut
        cases hraw : shadowBobStep P D_P C_P (wB, (s, ev)) with
        | mk s' act =>
            have hPres' : s'.κ = s.κ ∧
                PartyInv D (xl s.κ) s'.innerPs.used s'.innerPs ∧
                s'.innerPs.used ≤ s.κ ^ D_P + C_P ∧
                (s'.innerOut = none ∨ ∃ out, s'.innerOut = some out ∧
                  out.length ≤ s.κ ^ D_P + C_P) := by
              simp only [hraw] at hPres
              exact hPres
            obtain ⟨hκ', hP', hu', hO'⟩ := hPres'
            have hG : Good (.inl s') := by
              change s'.κ = sp.κ ∧ PartyInv D (xl s'.κ) s'.innerPs.used s'.innerPs ∧
                s'.innerPs.used ≤ s'.κ ^ D_P + C_P ∧
                (s'.innerOut = none ∨ ∃ out, s'.innerOut = some out ∧
                  out.length ≤ s'.κ ^ D_P + C_P)
              rw [hκ']
              exact ⟨hκ, hP', hu', hO'⟩
            have hAbsorb : BB.step (.inl s) ev =
                (match act with
                | .halt out => (.inr out, .halt out)
                | _ => (.inl s', act)) := by
              simp only [BB, B, PartyStep.absorbHalt, hraw]; cases act <;> rfl
            rw [hAbsorb]
            cases act with
            | send b => exact hG
            | halt out => trivial
            | stuck => exact hG
  have hReplay : ∀ (st : ShadowState ⊕ List Bool)
      (events : List (Option Bool)), Good st → Good (BB.replayState st events) := by
    intro st events
    induction events generalizing st with
    | nil =>
        intro hst
        simpa [PartyStep.replayState] using hst
    | cons ev events ih =>
        intro hst
        simp only [PartyStep.replayState]
        exact ih _ (hstep st ev hst)
  intro s hr out hout
  have hsGood := hReplay BB.init eventsB hinit
  rw [hr] at hsGood
  simp only [Good] at hsGood
  rcases hsGood with ⟨hκ, _, _, hOut⟩
  rw [← hκ]
  rcases hOut with h | ⟨o, ho, hlen⟩
  · rw [h] at hout; simp at hout
  · rw [ho] at hout
    injection hout with hout
    subst hout
    exact hlen

/-- Auxiliary estimate for
`shadowBobRp`: establish the
replay invariant for Bob's mutable fields. The counter is bounded by the phase schedule, the mask
buffer by the fixed mask interval, and the inner party and stored key by its clocked budget. -/
private theorem
shadowBobRp_step2_resources
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) :
    ∀ (m C_N d n : ℕ) {β : ℕ} (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B : PartyStep ShadowState :=
        ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let BB := B.absorbHalt
      ∀ (eventsB : List (Option Bool)) {s : ShadowState},
        BB.replayState BB.init eventsB = .inl s →
          s.ownBlock.length ≤ wB.length + sp.sB + 1 ∧
          s.masksBuf.length ≤ sp.ℓ * sp.keyL ∧ s.phase ≤ 3 ∧
          s.ctr ≤ n + sp.sA ^ 2 + sp.sA + 1 + sp.ℓ * sp.keyL + sp.sB ^ 2 +
            sp.sB + sp.msgL + 1 ∧
          PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5)
            ((sdNat sp.κ).length + sp.sB) (sp.κ ^ D_P + C_P) s.innerPs ∧
          (∀ out, s.innerOut = some out → out.length ≤ sp.κ ^ D_P + C_P) := by
  intro m C_N d n β hβ b' g hg sp wB B BB eventsB s hr
  have hblock :=
    shadowBobRp_step2_resources_step1_ownBlock
      (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  have hschedule :=
    shadowBobRp_step2_resources_step2_schedule
      (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  have hmasks :=
    shadowBobRp_step2_resources_step3_masksBuf
      (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  have hparty :=
    shadowBobRp_step2_resources_step4_innerParty
      (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  have hout :=
    shadowBobRp_step2_resources_step5_innerOut
      (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  exact ⟨hblock, hmasks, hschedule.1, hschedule.2, hparty, hout⟩

/-! The two estimates below isolate the scalar fields and the inner party encoding, so the final
state estimate only has to add the record framing and stored output. -/

-- The encoded-state estimate expands nested polynomial bounds and needs additional heartbeats.
set_option maxHeartbeats 1600000 in
-- The encoded-state estimate expands nested polynomial bounds.
/-- Auxiliary estimate for
`shadowBobRp_step3_encodeState`:
bound the first six encoded fields of a Bob state from the resource and counter bounds. -/
private theorem
shadowBobRp_step3_encodeState_step1_scalarFields
    {P : Cslib.Crypto.MachineProtocol} {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N n wLen : ℕ) {s : ShadowState},
      n.size ≤ wLen → s.nBin = n → s.κ = (shadowParams P m C_N n).κ →
      s.ownBlock.length ≤ wLen + (shadowParams P m C_N n).sB + 1 →
      s.masksBuf.length ≤ (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL →
      s.phase ≤ 3 →
      s.ctr ≤ n + (shadowParams P m C_N n).sA ^ 2 + (shadowParams P m C_N n).sA + 1 +
        (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL +
        (shadowParams P m C_N n).sB ^ 2 + (shadowParams P m C_N n).sB +
        (shadowParams P m C_N n).msgL + 1 →
      let sp := shadowParams P m C_N n
      let x := sp.κ + C_N + m + wLen
      (encNat s.nBin).length + s.κ + s.ownBlock.length + s.masksBuf.length + s.phase +
        (encNat s.ctr).length ≤ R.eval x := by
  let Q : Polynomial ℕ := Polynomial.X ^ D₃ + Polynomial.C D₃
  let E : Polynomial ℕ := (Polynomial.X + Polynomial.C 3) * Polynomial.X
  let V : Polynomial ℕ := Polynomial.C 2 + Polynomial.C 2 * Q ^ 2 +
    Polynomial.C 3 * Q + E * Q
  let R : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Q + E * Q + V +
    Polynomial.C 5
  refine ⟨R, ?_⟩
  intro m C_N n wLen s hnsize hn hκ hown hmasks hphase hctr
  dsimp only
  let sp := shadowParams P m C_N n
  let x := sp.κ + C_N + m + wLen
  let q := Q.eval x
  let e := E.eval x
  let v := V.eval x
  have hxκ : sp.κ ≤ x := by dsimp [x]; omega
  have hxC : C_N ≤ x := by dsimp [x]; omega
  have hxw : wLen ≤ x := by dsimp [x]; omega
  have hxn : n.size ≤ x := hnsize.trans hxw
  have hfields : sp.sA + sp.sB + sp.msgL + sp.keyL ≤ sp.κ ^ D₃ + D₃ := by
    simpa [sp, shadowParams] using hbnd sp.κ
  have hQeval : q = x ^ D₃ + D₃ := by
    simp [q, Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  have hqκ : sp.κ ^ D₃ + D₃ ≤ q := by
    rw [hQeval]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hxκ D₃) D₃
  have hsA : sp.sA ≤ q := by omega
  have hsB : sp.sB ≤ q := by omega
  have hmsg : sp.msgL ≤ q := by omega
  have hkey : sp.keyL ≤ q := by omega
  have hEeval : e = (x + 3) * x := by
    simp [e, E, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X]
  have hCN3 : C_N + 3 ≤ x + 3 := by omega
  have hEll : sp.ℓ ≤ e := by
    rw [hEeval]
    change (C_N + 3) * n.size ≤ (x + 3) * x
    exact Nat.mul_le_mul hCN3 hxn
  have hmaskProd : sp.ℓ * sp.keyL ≤ e * q := Nat.mul_le_mul hEll hkey
  have hsqA : sp.sA ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hsA 2
  have hsqB : sp.sB ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hsB 2
  have hVeval : v = 2 + 2 * q ^ 2 + 3 * q + e * q := by
    simp [v, V, q, e, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  have hctrBound : s.ctr ≤ n + v := by
    calc
      s.ctr ≤ n + sp.sA ^ 2 + sp.sA + 1 + sp.ℓ * sp.keyL + sp.sB ^ 2 +
          sp.sB + sp.msgL + 1 := hctr
      _ ≤ n + v := by rw [hVeval]; nlinarith [hsA, hsB, hmsg, hmaskProd, hsqA, hsqB]
  have hsizeCtr : s.ctr.size ≤ n.size + v + 1 := by
    calc
      s.ctr.size ≤ (n + v).size := Nat.size_le_size hctrBound
      _ ≤ max n.size v.size + 1 := Nat.size_add_le_max _ _
      _ ≤ n.size + v + 1 := by
        have hvsize : v.size ≤ v := Nat.size_le_self v
        omega
  have hnEnc : (encNat s.nBin).length ≤ wLen := by
    rw [hn, encNat_apply, Nat.size_eq_bits_len]
    exact hnsize
  have hown' : s.ownBlock.length ≤ x + q + 1 := by
    calc
      s.ownBlock.length ≤ wLen + sp.sB + 1 := hown
      _ ≤ x + q + 1 := by omega
  have hmasks' : s.masksBuf.length ≤ e * q := by
    exact hmasks.trans hmaskProd
  have hctrEnc : (encNat s.ctr).length ≤ x + v + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact hsizeCtr.trans (by omega)
  have hR : R.eval x = 4 * x + q + e * q + v + 5 := by
    simp [R, q, e, v, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  calc
    (encNat s.nBin).length + s.κ + s.ownBlock.length + s.masksBuf.length + s.phase +
        (encNat s.ctr).length
        ≤ wLen + x + (x + q + 1) + e * q + 3 + (x + v + 1) := by
          nlinarith [hnEnc, hxκ, hown', hmasks', hphase, hctrEnc]
    _ ≤ R.eval x := by rw [hR]; nlinarith [hxw]

/-- Auxiliary estimate for
`shadowBobRp_step3_encodeState`:
bound the encoded inner Bob state by a polynomial using the party invariant and the protocol
resource bound. -/
private theorem
shadowBobRp_step3_encodeState_step2_innerParty
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N n wLen : ℕ) {s : ShadowState},
      PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5)
        ((sdNat (shadowParams P m C_N n).κ).length + (shadowParams P m C_N n).sB)
        ((shadowParams P m C_N n).κ ^ D_P + C_P) s.innerPs →
      (ePartyState s.innerPs).length ≤ R.eval
        ((shadowParams P m C_N n).κ + C_N + m + wLen) := by
  let q : Polynomial ℕ := Polynomial.X ^ D₃ + Polynomial.C D₃
  let Xp : Polynomial ℕ := 3 * Polynomial.X + Polynomial.C 1 + q
  let Tp : Polynomial ℕ := Polynomial.X ^ D_P + Polynomial.C C_P
  let D := max (Turing.MultiTapeTM.Universal.descLen P.bob) 5
  let tapeP : Polynomial ℕ := 2 * (Tp + 1) + 2 + 3 * (2 * Tp) * (2 * D + 3)
  let cfgP : Polynomial ℕ := 2 * (D + 1) + 1 + (2 * (Xp + 1) + 1 + D * (2 * tapeP + 1))
  let R : Polynomial ℕ := 2 * cfgP + 1 + 2 * (Tp * (2 * D + 1)) + 1 + Tp
  refine ⟨R, ?_⟩
  intro m C_N n wLen s hParty
  let sp := shadowParams P m C_N n
  let x := sp.κ + C_N + m + wLen
  have hxκ : sp.κ ≤ x := by dsimp [x]; omega
  have hres : sp.sB ≤ sp.κ ^ D₃ + D₃ := by
    have h := hbnd sp.κ
    dsimp [sp, shadowParams] at h ⊢
    omega
  have hq : sp.κ ^ D₃ + D₃ ≤ q.eval x := by
    have hpow : sp.κ ^ D₃ ≤ x ^ D₃ := Nat.pow_le_pow_left hxκ D₃
    simp [q]
    omega
  have hsdκ : (sdNat sp.κ).length ≤ 3 * sp.κ + 1 := by
    rw [length_sdNat]
    have hs₁ := Nat.size_le_self sp.κ
    have hs₂ := Nat.size_le_self sp.κ.size
    omega
  have hX : (sdNat sp.κ).length + sp.sB ≤ Xp.eval x := by
    have hXp : Xp.eval x = 3 * x + 1 + q.eval x := by simp [Xp, q]
    rw [hXp]
    omega
  have hT : sp.κ ^ D_P + C_P ≤ Tp.eval x := by
    have hTp : Tp.eval x = x ^ D_P + C_P := by simp [Tp]
    rw [hTp]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hxκ D_P) C_P
  have hcfg : cfgBound D ((sdNat sp.κ).length + sp.sB) (sp.κ ^ D_P + C_P) ≤
      cfgBound D (Xp.eval x) (Tp.eval x) := by
    unfold cfgBound tapeBound
    gcongr
  have hinner := length_ePartyState_le hParty
  have hbound : (ePartyState s.innerPs).length ≤
      2 * cfgBound D (Xp.eval x) (Tp.eval x) + 1 +
        2 * (Tp.eval x * (2 * D + 1)) + 1 + Tp.eval x := by
    calc
      (ePartyState s.innerPs).length ≤
          2 * cfgBound D ((sdNat sp.κ).length + sp.sB) (sp.κ ^ D_P + C_P) + 1 +
            2 * ((sp.κ ^ D_P + C_P) * (2 * D + 1)) + 1 + (sp.κ ^ D_P + C_P) := hinner
      _ ≤ _ := by gcongr
  have hR : R.eval x =
      2 * cfgBound D (Xp.eval x) (Tp.eval x) + 1 +
        2 * (Tp.eval x * (2 * D + 1)) + 1 + Tp.eval x := by
    simp [R, cfgP, tapeP, cfgBound, Turing.MultiTapeTM.Universal.cfgBound,
      Turing.MultiTapeTM.Universal.tapeBound, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one]
  change (ePartyState s.innerPs).length ≤ R.eval x
  rw [hR]
  exact hbound

/-- Auxiliary estimate for
`shadowBobRp_step3_encodeState`:
expand the structure encoding into its eight framed fields. -/
private theorem
shadowBobRp_step3_encodeState_step3_recordLength
    (s : ShadowState) :
    (encShadowState s).length ≤
      128 * ((encNat s.nBin).length + s.κ + s.ownBlock.length + s.masksBuf.length + s.phase +
        (encNat s.ctr).length + (ePartyState s.innerPs).length +
        (encSilentOption encBits s.innerOut).length) + 127 := by
  simp only [encShadowState_apply, encShadowStateFields, length_encProd, encUnary_apply,
    List.length_replicate, encBits_apply]
  omega

/-- Auxiliary estimate for
`shadowBobRp`: prove the
encoding estimate from the structural bounds on each Bob state by a field-by-field size
calculation. -/
private theorem
shadowBobRp_step3_encodeState
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N d n : ℕ) {β : ℕ}
      (_ : β ≤ (shadowParams P m C_N n).sB)
      {b' : Fin (shadowParams P m C_N n).sB → Bool} {g : List Bool},
      g.length = (shadowParams P m C_N n).sB ^ 2 →
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      ∀ {s : ShadowState}, n.size ≤ wB.length → s.nBin = n → s.κ = sp.κ →
        s.ownBlock.length ≤ wB.length + sp.sB + 1 →
        s.masksBuf.length ≤ sp.ℓ * sp.keyL → s.phase ≤ 3 →
        s.ctr ≤ n + sp.sA ^ 2 + sp.sA + 1 + sp.ℓ * sp.keyL + sp.sB ^ 2 +
          sp.sB + sp.msgL + 1 →
        PartyInv (max (Turing.MultiTapeTM.Universal.descLen P.bob) 5)
          ((sdNat sp.κ).length + sp.sB) (sp.κ ^ D_P + C_P) s.innerPs →
        (∀ out, s.innerOut = some out → out.length ≤ sp.κ ^ D_P + C_P) →
        (encShadowState s).length ≤ R.eval (sp.κ + C_N + m + wB.length) := by
  obtain ⟨R₁, h₁⟩ :=
    shadowBobRp_step3_encodeState_step1_scalarFields
      (P := P) hbnd
  obtain ⟨R₂, h₂⟩ :=
    shadowBobRp_step3_encodeState_step2_innerParty
      (P := P) D_P C_P hbnd
  let R := Polynomial.C 128 *
      (R₁ + R₂ + (Polynomial.X ^ D_P + Polynomial.C C_P) + Polynomial.C 1) +
        Polynomial.C 127
  refine ⟨R, ?_⟩
  intro m C_N d n β hβ b' g hg sp wB s hnsize hn hκ hown hmasks hphase hctr hParty hout
  have hfields := h₁ m C_N n wB.length hnsize hn hκ hown hmasks hphase hctr
  have hinner := h₂ m C_N n wB.length hParty
  let x := sp.κ + C_N + m + wB.length
  have hxκ : sp.κ ≤ x := by dsimp [x]; omega
  have hT : sp.κ ^ D_P + C_P ≤ (Polynomial.X ^ D_P + Polynomial.C C_P).eval x := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hxκ D_P) C_P
  have houtEnc : (encSilentOption encBits s.innerOut).length ≤
      sp.κ ^ D_P + C_P + 1 := by
    cases hOut : s.innerOut with
    | none => simp
    | some out =>
        have ho := hout out hOut
        simp only [encSilentOption_some, List.length_cons, encBits_apply]
        omega
  have hrec :=
    shadowBobRp_step3_encodeState_step3_recordLength s
  have hEval : R.eval x = 128 * (R₁.eval x + R₂.eval x +
      (Polynomial.X ^ D_P + Polynomial.C C_P).eval x + 1) + 127 := by
    simp [R, Polynomial.eval_add, Polynomial.eval_mul]
  have hfields' : (encNat s.nBin).length + s.κ + s.ownBlock.length + s.masksBuf.length +
      s.phase + (encNat s.ctr).length ≤ R₁.eval x := by
    simpa [sp, x, shadowParams] using hfields
  have hinner' : (ePartyState s.innerPs).length ≤ R₂.eval x := by
    simpa [sp, x, shadowParams] using hinner
  have hsum : (encNat s.nBin).length + s.κ + s.ownBlock.length + s.masksBuf.length +
      s.phase + (encNat s.ctr).length + (ePartyState s.innerPs).length +
      (encSilentOption encBits s.innerOut).length ≤
      R₁.eval x + R₂.eval x + (Polynomial.X ^ D_P + Polynomial.C C_P).eval x + 1 := by
    omega
  calc
    (encShadowState s).length ≤ 128 * ((encNat s.nBin).length + s.κ + s.ownBlock.length +
        s.masksBuf.length + s.phase + (encNat s.ctr).length +
        (ePartyState s.innerPs).length + (encSilentOption encBits s.innerOut).length) + 127 := hrec
    _ ≤ 128 * (R₁.eval x + R₂.eval x +
        (Polynomial.X ^ D_P + Polynomial.C C_P).eval x + 1) + 127 := by omega
    _ = R.eval x := hEval.symm

/-- Auxiliary estimate for
`exists_shadowPartyDescs_haltCost_step1_replayStateBound`:
bound every non-halted Bob replay state by a polynomial in its actual input length and the outer
parameters. -/
private theorem shadowBobRp
    {P : Cslib.Crypto.MachineProtocol} (D_P C_P : ℕ)
    (_hP : P.IsPoly) (_hfix : P.FixedLength)
    (_hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ R : Polynomial ℕ, ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {β : ℕ} (_ : β ≤ sp.sB) {b' : Fin sp.sB → Bool}
          {g : List Bool}, g.length = sp.sB ^ 2 →
          let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
            List.ofFn b'
          let B : PartyStep ShadowState :=
            ⟨shadowBobInit P D_P C_P wB, fun s ev =>
              shadowBobStep P D_P C_P (wB, (s, ev))⟩
          let BB := B.absorbHalt
          ∀ (eventsB : List (Option Bool)) {s : ShadowState},
            BB.replayState BB.init eventsB = .inl s →
              s.nBin = n ∧ s.κ = sp.κ ∧
                (encShadowState s).length ≤ R.eval (sp.κ + C_N + m + wB.length) := by
  obtain ⟨R, hEncode⟩ :=
    shadowBobRp_step3_encodeState
      (P := P) D_P C_P hbnd
  refine ⟨R, ?_⟩
  intro m C_N d hm hd
  refine Filter.Eventually.of_forall ?_
  intro n sp β hβ b' g hg wB B BB eventsB s hr
  have hcoords := shadowBobRp_step1_coordinates
    (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  have hfields :=
    shadowBobRp_step2_resources
      (P := P) D_P C_P m C_N d n hβ hg eventsB hr
  have hnsize : n.size ≤ wB.length := by
    have hn : n.size ≤ (sdNat n).length := by simp [length_sdNat]; omega
    have hw : (sdNat n).length ≤ wB.length := by
      dsimp [wB]
      simp only [List.length_append]
      omega
    exact hn.trans hw
  rcases hfields with ⟨hown, hmasks, hphase, hctr, hparty, hout⟩
  refine ⟨hcoords.1, hcoords.2, ?_⟩
  simpa [sp, wB] using
    (hEncode m C_N d n hβ hg hnsize hcoords.1 hcoords.2 hown hmasks hphase hctr hparty hout)

-- The replay induction combines the input, state, and clock polynomial estimates.
-- The replay induction expands several nested polynomial evaluation bounds.
set_option maxHeartbeats 1600000 in
-- The replay induction combines input, state, and clock polynomial estimates.
/-- Bound the input
lengths and the encoded states on every replay trajectory. The state bounds record the parsed
length and rescaled parameter as well as the size needed to bound one activation. -/
private theorem replayStateBound
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    (D_P C_P : ℕ) (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ S : Polynomial ℕ, ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {π : List Bool} {a' : Fin sp.sA → Bool} {b' : Fin sp.sB → Bool},
          a' ∈ P.aliceCoins sp.κ π → b' ∈ P.bobCoins sp.κ π →
          ∀ {α β : ℕ} (_ : α ≤ sp.sA) (_ : β ≤ sp.sB)
            {h g masksFlat : List Bool},
            h.length = sp.sA ^ 2 → g.length = sp.sB ^ 2 →
            masksFlat.length = sp.ℓ * sp.keyL →
            let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
              List.ofFn a' ++ masksFlat
            let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
              List.ofFn b'
            let A : PartyStep ShadowState :=
              ⟨shadowAliceInit P D_P C_P wA, fun s ev =>
                shadowAliceStep P D_P C_P (wA, (s, ev))⟩
            let B : PartyStep ShadowState :=
              ⟨shadowBobInit P D_P C_P wB, fun s ev =>
                shadowBobStep P D_P C_P (wB, (s, ev))⟩
            let AA := A.absorbHalt
            let BB := B.absorbHalt
            wA.length ≤ S.eval (sp.κ + C_N + m) ∧
            wB.length ≤ S.eval (sp.κ + C_N + m) ∧
            ∀ (eventsA eventsB : List (Option Bool)),
              (match AA.replayState AA.init eventsA with
                | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧
                    (encShadowState s).length ≤ S.eval (sp.κ + C_N + m)
                | .inr _ => True) ∧
              (match BB.replayState BB.init eventsB with
                | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧
                    (encShadowState s).length ≤ S.eval (sp.κ + C_N + m)
                | .inr _ => True) := by
  obtain ⟨L, hL⟩ :=
    inputLengthsBound
      (P := P) (D₃ := D₃) hbnd
  obtain ⟨RA, hRA⟩ :=
    shadowAliceRp
      (P := P) D_P C_P hP hfix hT hbnd
  obtain ⟨RB, hRB⟩ :=
    shadowBobRp
      (P := P) D_P C_P hP hfix hT hbnd
  let F : Polynomial ℕ := Polynomial.X + L
  let S : Polynomial ℕ := L + RA.comp F + RB.comp F
  refine ⟨S, ?_⟩
  intro m C_N d hm hd
  filter_upwards [hL m C_N d hm hd, hRA m C_N d hm hd, hRB m C_N d hm hd]
    with n hlen hReplayA hReplayB
  intro sp π a' b' ha hb α β hα hβ h g masksFlat hh hg hmf wA wB A B AA BB
  let x := sp.κ + C_N + m
  have hWA : wA.length ≤ L.eval x := by
    exact (hlen (a' := a') (b' := b') hα hβ hh hg hmf).1
  have hWB : wB.length ≤ L.eval x := by
    exact (hlen (a' := a') (b' := b') hα hβ hh hg hmf).2
  have hF : F.eval x = x + L.eval x := by simp [F]
  have hargA : x + wA.length ≤ F.eval x := by rw [hF]; omega
  have hargB : x + wB.length ≤ F.eval x := by rw [hF]; omega
  have hEvalS : S.eval x = L.eval x + RA.eval (F.eval x) + RB.eval (F.eval x) := by
    simp [S, Polynomial.eval_comp, F, Polynomial.eval_add, Polynomial.eval_X]
  have hWAS : wA.length ≤ S.eval x := by rw [hEvalS]; omega
  have hWBS : wB.length ≤ S.eval x := by rw [hEvalS]; omega
  refine ⟨hWAS, hWBS, ?_⟩
  intro eventsA eventsB
  constructor
  · cases hr : AA.replayState AA.init eventsA with
    | inl s =>
        have hs := hReplayA (a' := a') hα hh hmf eventsA hr
        rcases hs with ⟨hn, hκs, hlen⟩
        refine ⟨hn, hκs, ?_⟩
        have hlen' : (encShadowState s).length ≤ RA.eval (x + wA.length) := by
          change (encShadowState s).length ≤ RA.eval (sp.κ + C_N + m + wA.length)
          exact hlen
        have hpoly : RA.eval (x + wA.length) ≤ RA.eval (F.eval x) := RA.eval_mono hargA
        have hpoly' : RA.eval (F.eval x) ≤ S.eval x := by rw [hEvalS]; omega
        exact hlen'.trans (hpoly.trans hpoly')
    | inr out => simp
  · cases hr : BB.replayState BB.init eventsB with
      | inl s =>
          have hs := hReplayB (b' := b') hβ hg eventsB hr
          rcases hs with ⟨hn, hκs, hlen⟩
          refine ⟨hn, hκs, ?_⟩
          have hlen' : (encShadowState s).length ≤ RB.eval (x + wB.length) := by
            change (encShadowState s).length ≤ RB.eval (sp.κ + C_N + m + wB.length)
            exact hlen
          have hpoly : RB.eval (x + wB.length) ≤ RB.eval (F.eval x) := RB.eval_mono hargB
          have hpoly' : RB.eval (F.eval x) ≤ S.eval x := by rw [hEvalS]; omega
          exact hlen'.trans (hpoly.trans hpoly')
      | inr out => simp

/-- Substitute
polynomial bounds on an input and state into the activation-cost formula, keeping the separate
factor for a halting activation. -/
private theorem activationCostBound
    (q : Polynomial ℕ) (C : ℕ) (S : Polynomial ℕ) :
    ∃ R : Polynomial ℕ,
      ∀ {step : List Bool × (ShadowState × Option Bool) → ShadowState × PartyAct}
        (m C_N d n : ℕ) {w : List Bool} {s : ShadowState} (ev : Option Bool),
        d ≤ 2 → s.nBin = n → s.κ = rescale m n →
        w.length ≤ S.eval (rescale m n + C_N + m) →
        (encShadowState s).length ≤ S.eval (rescale m n + C_N + m) →
        exists_shadowPartyDescs_cost step q C m C_N d n w (.inl s) ev ≤
          R.eval (rescale m n + C_N + m) *
            (match (step (w, (s, ev))).2 with | .halt _ => n + 3 | _ => 1) := by
  let r : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * S
  let R : Polynomial ℕ := Polynomial.C C *
    (Polynomial.C 2 * (q.comp r) + Polynomial.C 2 * S + 1)
  refine ⟨R, ?_⟩
  intro step m C_N d n w s ev hd hn hκ hw hs
  let x := rescale m n + C_N + m
  have hrval : r.eval x = x + 2 * S.eval x := by simp [r]
  have hw' : w.length ≤ S.eval x := by simpa [x] using hw
  have hs' : (encShadowState s).length ≤ S.eval x := by simpa [x] using hs
  have harg₁ : rescale m n + C_N + w.length ≤ r.eval x := by
    calc
      rescale m n + C_N + w.length ≤ x + S.eval x := by dsimp [x]; omega
      _ ≤ x + 2 * S.eval x := by omega
      _ = r.eval x := hrval.symm
  have harg₂ : s.κ + C_N + w.length + (encShadowState s).length ≤ r.eval x := by
    calc
      s.κ + C_N + w.length + (encShadowState s).length ≤
          rescale m n + C_N + S.eval x + S.eval x := by rw [hκ]; omega
      _ ≤ x + 2 * S.eval x := by dsimp [x]; omega
      _ = r.eval x := hrval.symm
  have hq₁ : q.eval (rescale m n + C_N + w.length) ≤ q.eval (r.eval x) :=
    q.eval_mono harg₁
  have hq₂ : q.eval (s.κ + C_N + w.length + (encShadowState s).length) ≤
      q.eval (r.eval x) := q.eval_mono harg₂
  have hRval : R.eval x = C * (2 * q.eval (r.eval x) + 2 * S.eval x + 1) := by
    simp [R, Polynomial.eval_comp]
  cases hact : (step (w, (s, ev))).2 with
  | halt out =>
      simp only [exists_shadowPartyDescs_cost, hact]
      rw [hRval]
      have hfactor : s.nBin + d + 1 ≤ n + 3 := by omega
      have hprod : q.eval (s.κ + C_N + w.length + (encShadowState s).length) *
          (s.nBin + d + 1) ≤ q.eval (r.eval x) * (n + 3) :=
        Nat.mul_le_mul hq₂ hfactor
      have hinner : q.eval (rescale m n + C_N + w.length) +
          q.eval (s.κ + C_N + w.length + (encShadowState s).length) *
            (s.nBin + d + 1) + w.length + (encShadowState s).length + 1 ≤
          q.eval (r.eval x) + q.eval (r.eval x) * (n + 3) +
            2 * S.eval x + 1 := by omega
      have hn3 : 1 ≤ n + 3 := by omega
      have hqscale : q.eval (r.eval x) ≤ q.eval (r.eval x) * (n + 3) :=
        Nat.le_mul_of_pos_right _ hn3
      have hsscale : 2 * S.eval x + 1 ≤ (2 * S.eval x + 1) * (n + 3) :=
        Nat.le_mul_of_pos_right _ hn3
      have hbig : q.eval (r.eval x) + q.eval (r.eval x) * (n + 3) +
          2 * S.eval x + 1 ≤
          (2 * q.eval (r.eval x) + 2 * S.eval x + 1) * (n + 3) := by
        calc
          q.eval (r.eval x) + q.eval (r.eval x) * (n + 3) +
              2 * S.eval x + 1 ≤
              q.eval (r.eval x) * (n + 3) + q.eval (r.eval x) * (n + 3) +
                (2 * S.eval x + 1) * (n + 3) := by omega
          _ = (2 * q.eval (r.eval x) + 2 * S.eval x + 1) * (n + 3) := by ring
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left C (hinner.trans hbig)
  | send b =>
      simp only [exists_shadowPartyDescs_cost, hact]
      rw [hRval]
      have hinner : q.eval (rescale m n + C_N + w.length) +
          q.eval (s.κ + C_N + w.length + (encShadowState s).length) +
            w.length + (encShadowState s).length + 1 ≤
          2 * q.eval (r.eval x) + 2 * S.eval x + 1 := by omega
      simpa using Nat.mul_le_mul_left C hinner
  | stuck =>
      simp only [exists_shadowPartyDescs_cost, hact]
      rw [hRval]
      have hinner : q.eval (rescale m n + C_N + w.length) +
          q.eval (s.κ + C_N + w.length + (encShadowState s).length) +
            w.length + (encShadowState s).length + 1 ≤
          2 * q.eval (r.eval x) + 2 * S.eval x + 1 := by omega
      simpa using Nat.mul_le_mul_left C hinner

/-- Sum a uniform
per-activation bound along a replay. The `haltCost` recursion stops at its first halt, so only
one activation can use the larger halting factor. -/
private theorem replayCostBound
    {σ : Type} (A : PartyStep σ) (cost : σ → Option Bool → ℕ) (Inv : σ → Prop)
    (B H fuel : ℕ) (evs : List (Option Bool))
    (hstep : ∀ s ev, Inv s → Inv (A.step s ev).1)
    (hcost : ∀ s ev, Inv s →
      cost s ev ≤ B * (match (A.step s ev).2 with | .halt _ => H | _ => 1)) :
    ∀ s, Inv s → A.haltCost cost fuel s evs ≤ fuel * B + H * B := by
  induction fuel generalizing evs with
  | zero => intro s hInv; simp [PartyStep.haltCost]
  | succ fuel ih =>
      intro s hInv
      cases evs with
      | nil => simp [PartyStep.haltCost]
      | cons ev evs =>
          cases hres : A.step s ev with
          | mk s' act =>
              cases hact : act with
              | halt out =>
                  simp only [PartyStep.haltCost, hres, hact]
                  have hc := hcost s ev hInv
                  have hc' : cost s ev ≤ B * H := by simpa [hres, hact] using hc
                  calc
                    cost s ev ≤ B * H := hc'
                    _ = H * B := Nat.mul_comm _ _
                    _ ≤ (fuel + 1) * B + H * B := Nat.le_add_left _ _
              | send b =>
                  simp only [PartyStep.haltCost, hres, hact]
                  have hc : cost s ev ≤ B := by simpa [hres, hact] using hcost s ev hInv
                  have hi := ih evs s' (by simpa [hres] using hstep s ev hInv)
                  calc
                    cost s ev + A.haltCost cost fuel s' evs ≤ B + (fuel * B + H * B) :=
                      Nat.add_le_add hc hi
                    _ = (fuel + 1) * B + H * B := by ring
              | stuck =>
                  simp only [PartyStep.haltCost, hres, hact]
                  have hc : cost s ev ≤ B := by simpa [hres, hact] using hcost s ev hInv
                  have hi := ih evs s' (by simpa [hres] using hstep s ev hInv)
                  calc
                    cost s ev + A.haltCost cost fuel s' evs ≤ B + (fuel * B + H * B) :=
                      Nat.add_le_add hc hi
                    _ = (fuel + 1) * B + H * B := by ring

-- The final cost induction unfolds several replay and polynomial bounds at once.
set_option maxHeartbeats 1600000 in
-- The final cost induction unfolds several replay and polynomial bounds at once.
/-- Bound the state size and clock for `exists_shadowPartyDescs`.
For the shadow parties of the run of `stepRun_shadowParties` (inputs as in the target), with the
activation cost `exists_shadowPartyDescs_cost` for ANY polynomial `q` and constant `C`, there is a
polynomial `Q` (depending only on `P`, `D_P`, `C_P`, `D₃`, `q`, `C`, not on `m, C_N, d, n`) such
that for every `m ≥ 2 D₃ + 1`, `C_N`, `d ≤ 2`, eventually in `n`, the total cost each party pays
up to its first halt, along the replay of the other party's transcript (followed by `none`
events), is at most `(2 n + 6) * Q(κ + C_N + m)` (`κ = rescale m n`).  The proof bounds
`|encShadowState s|` along the run by `poly(κ) + O(|w|)` (the inner `P`-states stay on the
trajectory of `P.alice`/`P.bob` within `κ ^ D_P + C_P` steps, by 7.14-7.17; the counters are
binary; `ownBlock`, `masksBuf` have length `≤ sp.M`), `|w| ≤ (C_N+3)(n.size+1)(κ^D₃+D₃+1)^2 +
O(log n)`, `n.size ≤ m (log₂ κ + 2)`, and there are at most `n + 4` sends and one halt of
factor `n + d + 1 ≤ n + 3`. -/
private theorem exists_shadowPartyDescs_haltCost
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength) (D_P C_P : ℕ)
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃)
    (q : Polynomial ℕ) (C : ℕ) :
    ∃ Q : Polynomial ℕ, ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 →
      ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {π : List Bool} {a' : Fin sp.sA → Bool} {b' : Fin sp.sB → Bool},
          a' ∈ P.aliceCoins sp.κ π → b' ∈ P.bobCoins sp.κ π →
          ∀ {α β : ℕ} (_ : α ≤ sp.sA) (_ : β ≤ sp.sB)
            {h g masksFlat : List Bool},
            h.length = sp.sA ^ 2 → g.length = sp.sB ^ 2 →
            masksFlat.length = sp.ℓ * sp.keyL →
            let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
              List.ofFn a' ++ masksFlat
            let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
              List.ofFn b'
            ∀ {πt zA zB : List Bool},
              stepRun (⟨shadowAliceInit P D_P C_P wA, fun s ev =>
                  shadowAliceStep P D_P C_P (wA, (s, ev))⟩ : PartyStep ShadowState)
                (⟨shadowBobInit P D_P C_P wB, fun s ev =>
                  shadowBobStep P D_P C_P (wB, (s, ev))⟩ : PartyStep ShadowState)
                (2 * n + 10) = some (πt, zA, zB) →
              (PartyStep.absorbHalt (⟨shadowAliceInit P D_P C_P wA, fun s ev =>
                  shadowAliceStep P D_P C_P (wA, (s, ev))⟩ : PartyStep ShadowState)).haltCost
                (exists_shadowPartyDescs_cost (shadowAliceStep P D_P C_P) q C m C_N d n wA)
                (2 * n + 10)
                (PartyStep.absorbHalt (⟨shadowAliceInit P D_P C_P wA, fun s ev =>
                  shadowAliceStep P D_P C_P (wA, (s, ev))⟩ : PartyStep ShadowState)).init
                ((none :: (oddBits πt).map some) ++ List.replicate (2 * n + 10) none) ≤
                (2 * n + 6) * Q.eval (sp.κ + C_N + m) ∧
              (PartyStep.absorbHalt (⟨shadowBobInit P D_P C_P wB, fun s ev =>
                  shadowBobStep P D_P C_P (wB, (s, ev))⟩ : PartyStep ShadowState)).haltCost
                (exists_shadowPartyDescs_cost (shadowBobStep P D_P C_P) q C m C_N d n wB)
                (2 * n + 10)
                (PartyStep.absorbHalt (⟨shadowBobInit P D_P C_P wB, fun s ev =>
                  shadowBobStep P D_P C_P (wB, (s, ev))⟩ : PartyStep ShadowState)).init
                (((evenBits πt).map some) ++ List.replicate (2 * n + 10) none) ≤
                (2 * n + 6) * Q.eval (sp.κ + C_N + m) := by
  obtain ⟨S, hS⟩ := replayStateBound
    hP hfix D_P C_P hT hbnd
  obtain ⟨R, hR⟩ := activationCostBound q C S
  let Q : Polynomial ℕ := Polynomial.C 2 * (R + Polynomial.C 15)
  refine ⟨Q, ?_⟩
  intro m C_N d hm hd
  filter_upwards [hS m C_N d hm hd, Filter.eventually_ge_atTop (1 : ℕ)] with n hstate hn
  intro sp π a' b' ha hb α β hα hβ h g masksFlat hh hg hmf wA wB πt zA zB hrun
  let partyA : PartyStep ShadowState :=
    ⟨shadowAliceInit P D_P C_P wA, fun s ev => shadowAliceStep P D_P C_P (wA, (s, ev))⟩
  let partyB : PartyStep ShadowState :=
    ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
  let absA := partyA.absorbHalt
  let absB := partyB.absorbHalt
  let x := rescale m n + C_N + m
  let eventsA := (none :: (oddBits πt).map some) ++ List.replicate (2 * n + 10) none
  let eventsB := ((evenBits πt).map some) ++ List.replicate (2 * n + 10) none
  let costA := exists_shadowPartyDescs_cost (shadowAliceStep P D_P C_P) q C m C_N d n wA
  let costB := exists_shadowPartyDescs_cost (shadowBobStep P D_P C_P) q C m C_N d n wB
  let InvA : ShadowState ⊕ List Bool → Prop :=
    fun s => ∃ hist, absA.replayState absA.init hist = s
  let InvB : ShadowState ⊕ List Bool → Prop :=
    fun s => ∃ hist, absB.replayState absB.init hist = s
  have hSizes := hstate ha hb hα hβ hh hg hmf
  rcases hSizes with ⟨hwa, hwb, hReplay⟩
  have hκsp : sp.κ = rescale m n := rfl
  change wA.length ≤ S.eval (sp.κ + C_N + m) at hwa
  change wB.length ≤ S.eval (sp.κ + C_N + m) at hwb
  have hWA : wA.length ≤ S.eval x := by
    change wA.length ≤ S.eval (sp.κ + C_N + m)
    exact hwa
  have hWB : wB.length ≤ S.eval x := by
    change wB.length ≤ S.eval (sp.κ + C_N + m)
    exact hwb
  have hReplayA (hist : List (Option Bool)) :
      match absA.replayState absA.init hist with
      | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧
          (encShadowState s).length ≤ S.eval (sp.κ + C_N + m)
      | .inr _ => True := by
      exact (hReplay hist []).1
  have hReplayB (hist : List (Option Bool)) :
      match absB.replayState absB.init hist with
      | .inl s => s.nBin = n ∧ s.κ = sp.κ ∧
          (encShadowState s).length ≤ S.eval (sp.κ + C_N + m)
      | .inr _ => True := by
      exact (hReplay [] hist).2
  have happendA : ∀ (s : ShadowState ⊕ List Bool) (hist : List (Option Bool))
      (ev : Option Bool),
      absA.replayState s (hist ++ [ev]) = (absA.step (absA.replayState s hist) ev).1 := by
    intro s hist
    induction hist generalizing s with
    | nil => intro ev; rfl
    | cons hd hist ih =>
        intro ev
        simpa only [List.cons_append, PartyStep.replayState] using
          ih (absA.step s hd).1 ev
  have happendB : ∀ (s : ShadowState ⊕ List Bool) (hist : List (Option Bool))
      (ev : Option Bool),
      absB.replayState s (hist ++ [ev]) = (absB.step (absB.replayState s hist) ev).1 := by
    intro s hist
    induction hist generalizing s with
    | nil => intro ev; rfl
    | cons hd hist ih =>
        intro ev
        simpa only [List.cons_append, PartyStep.replayState] using
          ih (absB.step s hd).1 ev
  have hstepA : ∀ s ev, InvA s → InvA (absA.step s ev).1 := by
    intro s ev hs
    rcases hs with ⟨hist, hhist⟩
    refine ⟨hist ++ [ev], ?_⟩
    rw [happendA absA.init hist ev, hhist]
  have hstepB : ∀ s ev, InvB s → InvB (absB.step s ev).1 := by
    intro s ev hs
    rcases hs with ⟨hist, hhist⟩
    refine ⟨hist ++ [ev], ?_⟩
    rw [happendB absB.init hist ev, hhist]
  have hinitA : InvA absA.init := ⟨[], by simp [PartyStep.replayState]⟩
  have hinitB : InvB absB.init := ⟨[], by simp [PartyStep.replayState]⟩
  let Bcost := R.eval x + 15
  have hcostA : ∀ s ev, InvA s →
      costA s ev ≤ Bcost * (match (absA.step s ev).2 with | .halt _ => n + 3 | _ => 1) := by
    intro s ev hs
    cases s with
    | inl s =>
        rcases hs with ⟨hist, hhist⟩
        have hst := hReplayA hist
        simp only [hhist] at hst
        rcases hst with ⟨hn', hκ', hlen'⟩
        have hWA' : wA.length ≤ S.eval (rescale m n + C_N + m) := by
          simpa [x] using hWA
        have hlen'' : (encShadowState s).length ≤
            S.eval (rescale m n + C_N + m) := by
          simpa [hκsp] using hlen'
        have hκ'' : s.κ = rescale m n := by
          exact hκ'.trans hκsp
        have hpoly := hR (step := shadowAliceStep P D_P C_P)
          m C_N d n (w := wA) (s := s) ev hd hn' hκ'' hWA' hlen''
        have hactA : (absA.step (.inl s) ev).2 =
            (shadowAliceStep P D_P C_P (wA, (s, ev))).2 := by
          dsimp [absA, partyA, PartyStep.absorbHalt]
          cases hstep : shadowAliceStep P D_P C_P (wA, (s, ev)) with
          | mk s' act => cases act <;> rfl
        have hpoly' : costA (.inl s) ev ≤ R.eval x *
            (match (absA.step (.inl s) ev).2 with | .halt _ => n + 3 | _ => 1) := by
          calc
            costA (.inl s) ev ≤ R.eval x *
                (match (shadowAliceStep P D_P C_P (wA, (s, ev))).2 with
                  | .halt _ => n + 3 | _ => 1) := by
                    simpa only [costA, x] using hpoly
            _ = R.eval x * (match (absA.step (.inl s) ev).2 with
                  | .halt _ => n + 3 | _ => 1) := by rw [← hactA]
        exact hpoly'.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    | inr out =>
        have hpos : 15 ≤ Bcost * (n + 3) := by
          dsimp [Bcost]
          nlinarith
        have hactInrA : (absA.step (.inr out) ev).2 = .halt out := rfl
        change 15 ≤ Bcost * (match (absA.step (.inr out) ev).2 with
          | .halt _ => n + 3 | _ => 1)
        rw [hactInrA]
        exact hpos
  have hcostB : ∀ s ev, InvB s →
      costB s ev ≤ Bcost * (match (absB.step s ev).2 with | .halt _ => n + 3 | _ => 1) := by
    intro s ev hs
    cases s with
    | inl s =>
        rcases hs with ⟨hist, hhist⟩
        have hst := hReplayB hist
        simp only [hhist] at hst
        rcases hst with ⟨hn', hκ', hlen'⟩
        have hWB' : wB.length ≤ S.eval (rescale m n + C_N + m) := by
          simpa [x] using hWB
        have hlen'' : (encShadowState s).length ≤
            S.eval (rescale m n + C_N + m) := by
          simpa [hκsp] using hlen'
        have hκ'' : s.κ = rescale m n := by
          exact hκ'.trans hκsp
        have hpoly := hR (step := shadowBobStep P D_P C_P)
          m C_N d n (w := wB) (s := s) ev hd hn' hκ'' hWB' hlen''
        have hactB : (absB.step (.inl s) ev).2 =
            (shadowBobStep P D_P C_P (wB, (s, ev))).2 := by
          dsimp [absB, partyB, PartyStep.absorbHalt]
          cases hstep : shadowBobStep P D_P C_P (wB, (s, ev)) with
          | mk s' act => cases act <;> rfl
        have hpoly' : costB (.inl s) ev ≤ R.eval x *
            (match (absB.step (.inl s) ev).2 with | .halt _ => n + 3 | _ => 1) := by
          calc
            costB (.inl s) ev ≤ R.eval x *
                (match (shadowBobStep P D_P C_P (wB, (s, ev))).2 with
                  | .halt _ => n + 3 | _ => 1) := by
                    simpa only [costB, x] using hpoly
            _ = R.eval x * (match (absB.step (.inl s) ev).2 with
                  | .halt _ => n + 3 | _ => 1) := by rw [← hactB]
        exact hpoly'.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    | inr out =>
        have hpos : 15 ≤ Bcost * (n + 3) := by
          dsimp [Bcost]
          nlinarith
        have hactInrB : (absB.step (.inr out) ev).2 = .halt out := rfl
        change 15 ≤ Bcost * (match (absB.step (.inr out) ev).2 with
          | .halt _ => n + 3 | _ => 1)
        rw [hactInrB]
        exact hpos
  have hsumA := replayCostBound
    absA costA InvA Bcost (n + 3) (2 * n + 10) eventsA hstepA hcostA
  have hsumB := replayCostBound
    absB costB InvB Bcost (n + 3) (2 * n + 10) eventsB hstepB hcostB
  have hcoeff : (2 * n + 10) + (n + 3) ≤ 2 * (2 * n + 6) := by omega
  have hsumBound : (2 * n + 10) * Bcost + (n + 3) * Bcost ≤
      (2 * n + 6) * (2 * Bcost) := by
    calc
      (2 * n + 10) * Bcost + (n + 3) * Bcost =
          ((2 * n + 10) + (n + 3)) * Bcost := by ring
      _ ≤ (2 * (2 * n + 6)) * Bcost := Nat.mul_le_mul_right _ hcoeff
      _ = (2 * n + 6) * (2 * Bcost) := by ring
  have hQeval : Q.eval (sp.κ + C_N + m) = 2 * Bcost := by
    simp [x, hκsp, Q, Bcost, Polynomial.eval_add]
  constructor
  · have hsumA' : absA.haltCost costA (2 * n + 10) absA.init eventsA ≤
        (2 * n + 10) * Bcost + (n + 3) * Bcost :=
      hsumA absA.init hinitA
    calc
      (PartyStep.absorbHalt partyA).haltCost costA (2 * n + 10)
          (PartyStep.absorbHalt partyA).init eventsA ≤
          (2 * n + 10) * Bcost + (n + 3) * Bcost := by
            simpa [absA, partyA] using hsumA'
      _ ≤ (2 * n + 6) * (2 * Bcost) := hsumBound
      _ = (2 * n + 6) * Q.eval (sp.κ + C_N + m) := by rw [hQeval]
  · have hsumB' : absB.haltCost costB (2 * n + 10) absB.init eventsB ≤
        (2 * n + 10) * Bcost + (n + 3) * Bcost :=
      hsumB absB.init hinitB
    calc
      (PartyStep.absorbHalt partyB).haltCost costB (2 * n + 10)
          (PartyStep.absorbHalt partyB).init eventsB ≤
          (2 * n + 10) * Bcost + (n + 3) * Bcost := by
            simpa [absB, partyB] using hsumB'
      _ ≤ (2 * n + 6) * (2 * Bcost) := hsumBound
      _ = (2 * n + 6) * Q.eval (sp.κ + C_N + m) := by rw [hQeval]

/-- A polynomial over `ℕ` is bounded by a constant times the power of its degree on `x ≥ 1`. -/
private theorem exists_shadowPartyDescs_evalBound (Q : Polynomial ℕ) :
    ∃ c : ℕ, ∀ x : ℕ, 1 ≤ x → Q.eval x ≤ c * x ^ Q.natDegree := by
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i, fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hx (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- The dyadic root tends to infinity. -/
theorem rescale_eventually_ge (m K : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in Filter.atTop, K ≤ rescale m n := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (m * K))] with n hn
  have h1 : m * K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h2 : K ≤ Nat.log 2 n / m :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1)
  calc K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (Nat.log 2 n / m) := Nat.pow_le_pow_right (by norm_num) h2

/-- Bound the clock for `exists_shadowPartyDescs` using the dyadic rescaling. For a
polynomial `Q` there is `D₂` (namely `Q.natDegree + 2`) such that for every `m ≥ 1` and `C_N`,
eventually in `n`: `(2 n + 6) * Q(κ + C_N + m) ≤ n * κ ^ D₂` and the fuel `2 n + 10` is at most
`4 t + 4` for every `t ≥ n * κ ^ D₂` (here `κ = rescale m n = 2 ^ (⌊log₂ n⌋ / m) → ∞`). -/
private theorem exists_shadowPartyDescs_clock
    (P : Cslib.Crypto.MachineProtocol) (Q : Polynomial ℕ) :
    ∃ D₂ : ℕ, ∀ m C_N : ℕ, 1 ≤ m → ∀ᶠ n : ℕ in Filter.atTop,
      (2 * n + 6) * Q.eval ((shadowParams P m C_N n).κ + C_N + m) ≤
          n * (shadowParams P m C_N n).κ ^ D₂ ∧
        ∀ t : ℕ, n * (shadowParams P m C_N n).κ ^ D₂ ≤ t → 2 * n + 10 ≤ 4 * t + 4 := by
  obtain ⟨c, hc⟩ := exists_shadowPartyDescs_evalBound Q
  refine ⟨Q.natDegree + 2, fun m C_N hm => ?_⟩
  filter_upwards [rescale_eventually_ge m
      (max (C_N + m) (4 * c * 2 ^ Q.natDegree + 1)) hm,
    Filter.eventually_ge_atTop 3] with n hκ hn3
  have hκ' : (shadowParams P m C_N n).κ = rescale m n := rfl
  rw [hκ']
  generalize rescale m n = κ at hκ ⊢
  have hκ1 : C_N + m ≤ κ := le_trans (le_max_left _ _) hκ
  have hκ2 : 4 * c * 2 ^ Q.natDegree + 1 ≤ κ := le_trans (le_max_right _ _) hκ
  have hκpos : 1 ≤ κ := by omega
  refine ⟨?_, fun t ht => ?_⟩
  · have hx : κ + C_N + m ≤ 2 * κ := by omega
    have hQ := hc (κ + C_N + m) (by omega)
    have hκsq : κ ≤ κ ^ 2 := by
      calc κ = κ ^ 1 := (pow_one κ).symm
        _ ≤ κ ^ 2 := Nat.pow_le_pow_right hκpos (by norm_num)
    calc (2 * n + 6) * Q.eval (κ + C_N + m)
        ≤ (4 * n) * (c * (2 * κ) ^ Q.natDegree) :=
          Nat.mul_le_mul (by omega)
            (hQ.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)))
      _ = n * ((4 * c * 2 ^ Q.natDegree) * κ ^ Q.natDegree) := by
          rw [mul_pow]; ring
      _ ≤ n * (κ ^ 2 * κ ^ Q.natDegree) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_right _
              ((by omega : 4 * c * 2 ^ Q.natDegree ≤ κ).trans hκsq))
      _ = n * κ ^ (Q.natDegree + 2) := by ring
  · have hpow : 1 ≤ κ ^ (Q.natDegree + 2) := Nat.one_le_pow _ _ hκpos
    have : n ≤ n * κ ^ (Q.natDegree + 2) := Nat.le_mul_of_pos_right _ hpow
    omega

/-- Compile the shadow parties and
prove that their budgeted interaction agrees with the abstract shadow-party run, using the
realization, replay-cost, clock, and delimiter bounds. -/
private theorem compiledRunBounds
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) (hfix : P.FixedLength)
    (D_P C_P : ℕ) (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P)
    {D₃ : ℕ}
    (hbnd : ∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) :
    ∃ (dA dB : PartyDesc) (D₂ : ℕ),
      ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 → ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {π : List Bool} {a' : Fin sp.sA → Bool} {b' : Fin sp.sB → Bool},
          a' ∈ P.aliceCoins sp.κ π → b' ∈ P.bobCoins sp.κ π →
          ∀ {α β : ℕ} (_hα : α ≤ sp.sA) (_hβ : β ≤ sp.sB)
            {h g masksFlat : List Bool},
            h.length = sp.sA ^ 2 → g.length = sp.sB ^ 2 →
            masksFlat.length = sp.ℓ * sp.keyL →
            let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
                masksFlat)
            let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
            let (_, kA, kB) := P.outcome sp.κ (List.ofFn a') (List.ofFn b')
            let masks := Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat
            let πt := buildShadowTranscript sp h
              (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
              (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π
            let zA := Cslib.Crypto.glBits kA masks ++ List.replicate (n - sp.ℓ + d) false
            let zB := Cslib.Crypto.glBits kB masks ++ List.replicate (n - sp.ℓ + d) false
            ∀ t : ℕ, n * sp.κ ^ D₂ ≤ t →
              interactiveRunFor pA pB t = some (πt, zA, zB) := by
  obtain ⟨dA, dB, q, C, hreal⟩ := exists_shadowPartyDescs_realize hP D_P C_P
  obtain ⟨Q, hQ⟩ := exists_shadowPartyDescs_haltCost hP hfix D_P C_P hT hbnd q C
  obtain ⟨D₂, hD₂⟩ := exists_shadowPartyDescs_clock P Q
  refine ⟨dA, dB, D₂, ?_⟩
  intro m C_N d hm hd
  have hm1 : 1 ≤ m := by omega
  filter_upwards [hQ m C_N d hm hd, hD₂ m C_N hm1,
    shadowParams_length_eq (P := P) hP (D₃ := D₃) (C₃ := D₃) (m := m) (C_N := C_N) hm hbnd]
    with n hQn hclk hlen
  intro sp π a' b' ha hb α β hα hβ h g masksFlat hh hg hmf pA pB
  have hstep := stepRun_shadowParties (D_P := D_P) (C_P := C_P) (d := d) hfix
    (hT (rescale m n)) hlen ha hb hα hβ hh hg hmf
  intro masks πt zA zB t ht
  obtain ⟨hclk1, hclk2⟩ := hclk
  have hstep' : stepRun
      (⟨shadowAliceInit P D_P C_P (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat), fun s ev =>
        shadowAliceStep P D_P C_P (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
          List.ofFn a' ++ masksFlat, (s, ev))⟩ : PartyStep ShadowState)
      (⟨shadowBobInit P D_P C_P (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
          List.ofFn b'), fun s ev =>
        shadowBobStep P D_P C_P (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
          List.ofFn b', (s, ev))⟩ : PartyStep ShadowState)
      (2 * n + 10) = some (πt, zA, zB) := hstep
  have hQ' := hQn ha hb hα hβ hh hg hmf hstep'
  have hwA : sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++
      (sdNat α ++ h ++ List.ofFn a' ++ masksFlat) =
      sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
        List.ofFn a' ++ masksFlat := by simp [List.append_assoc]
  have hwB : sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++
      (sdNat β ++ g ++ List.ofFn b') =
      sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++
        List.ofFn b' := by simp [List.append_assoc]
  have hA := (hreal m C_N d n (sdNat α ++ h ++ List.ofFn a' ++ masksFlat)).1
  have hB := (hreal m C_N d n (sdNat β ++ g ++ List.ofFn b')).2
  simp only [hwA] at hA
  simp only [hwB] at hB
  have hbudget : (2 * n + 6) * Q.eval (sp.κ + C_N + m) ≤ t := hclk1.trans ht
  rw [interactiveRunFor_delimit_eDesc_append]
  exact jointRunFor_eq_stepRun_of_realized hA hB
    ((stepRun_absorbHalt _ _ _).trans hstep')
    (hQ'.1.trans hbudget) (hQ'.2.trans hbudget)

/-- Compilation of the shadow parties: two fixed descriptions and constants `D₂`, `D₃`,
`c_hdr` depending only on `P` and its clock, such that for every root exponent
`m ≥ 2 D₃ + 1`, threshold constant `C_N` and pad `d ≤ 2`, eventually in `n`, the shadow programs
(framed description followed by the input) produce the shadow transcript and the padded
Goldreich–Levin outputs within every budget `t ≥ n κ ^ D₂`, with the stated length bounds. -/
theorem exists_shadowPartyDescs {P : Cslib.Crypto.MachineProtocol}
    (hP : P.IsPoly) (hfix : P.FixedLength) (D_P C_P : ℕ)
    (hT : ∀ κ, P.time κ ≤ κ ^ D_P + C_P) :
    ∃ (dA dB : PartyDesc) (D₂ D₃ c_hdr : ℕ),
      (∀ κ, P.coinsA κ + P.coinsB κ + P.msgLen κ + P.keyLen κ ≤ κ ^ D₃ + D₃) ∧
      ∀ (m C_N d : ℕ), 2 * D₃ + 1 ≤ m → d ≤ 2 → ∀ᶠ n : ℕ in Filter.atTop,
        let sp := shadowParams P m C_N n
        ∀ {π : List Bool} {a' : Fin (P.coinsA sp.κ) → Bool}
          {b' : Fin (P.coinsB sp.κ) → Bool},
          a' ∈ P.aliceCoins sp.κ π → b' ∈ P.bobCoins sp.κ π →
          ∀ {α β : ℕ} (_ : α ≤ sp.sA) (_ : β ≤ sp.sB)
            {h g masksFlat : List Bool},
            h.length = sp.sA ^ 2 → g.length = sp.sB ^ 2 →
            masksFlat.length = sp.ℓ * sp.keyL →
            let pA := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA) ++
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
                masksFlat)
            let pB := Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB) ++
              (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b')
            let (_, kA, kB) := P.outcome sp.κ (List.ofFn a') (List.ofFn b')
            let masks := Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat
            let πt := buildShadowTranscript sp h
              (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
              (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π
            let zA := Cslib.Crypto.glBits kA masks ++ List.replicate (n - sp.ℓ + d) false
            let zB := Cslib.Crypto.glBits kB masks ++ List.replicate (n - sp.ℓ + d) false
            ∀ t : ℕ, n * sp.κ ^ D₂ ≤ t →
              interactiveRunFor pA pB t = some (πt, zA, zB) ∧
              pA.length + pB.length ≤
                sp.N₀ + 2 * (sdNat n).length + (sdNat sp.sA).length + (sdNat sp.sB).length +
                  2 * (sdNat m).length + 2 * (sdNat C_N).length + 2 * (sdNat d).length + c_hdr ∧
              pA.length ≤ (C_N + 3) * (n.size + 1) * (sp.κ ^ D₃ + D₃ + 1) ^ 2 +
                3 * (sdNat n).length + c_hdr + (sdNat m).length + (sdNat C_N).length +
                (sdNat d).length := by
  obtain ⟨D₃, hbnd⟩ := exists_shadowPartyDescs_protocolLengthBound hP
  obtain ⟨dA, dB, D₂, hrun⟩ :=
    compiledRunBounds hP hfix D_P C_P hT hbnd
  let c_hdr := (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dA)).length +
    (Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc dB)).length
  have hlength := programLengths hP hbnd dA dB
  refine ⟨dA, dB, D₂, D₃, c_hdr, hbnd, ?_⟩
  intro m C_N d hm hd
  filter_upwards [hrun m C_N d hm hd, hlength m C_N d hm hd] with n hr hl
  intro sp π a' b' ha hb α β hα hβ h g masksFlat hh hg hmf pA pB masks πt zA zB t ht
  have hrun' : interactiveRunFor pA pB t = some (πt, zA, zB) :=
    hr ha hb hα hβ hh hg hmf t ht
  have hlength' := hl hα hβ (a' := a') (b' := b') hh hg hmf
  exact ⟨hrun', hlength'.1, hlength'.2⟩

end Cslib.Kolmogorov
