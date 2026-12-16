/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
-- Needs the bodies of shadowParams, shadowAliceInit, shadowBobInit, and wpad.
import all KolmogorovFrontier.KeyAgreementHardness.ShadowProtocol
public import KolmogorovFrontier.KeyAgreementHardness.ShadowAlice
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
# The run of the shadow parties

On coins in the rectangle of a transcript of the inner protocol, the two shadow parties exchange
their padded blocks, the padding and the inner transcript, and both output the Goldreich–Levin bits
of their keys. This file defines the resulting shadow transcript and computes the run.

## Main definitions

* `Cslib.Kolmogorov.buildShadowTranscript`: the shadow transcript of an inner transcript, the two
  padded blocks and the padding.

## Main results

* `Cslib.Kolmogorov.stepRun_shadowParties`: on coins in the rectangle of a transcript `π` of a
  fixed-length protocol, the shadow parties produce the shadow transcript and both output the
  Goldreich–Levin bits of their keys, padded.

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

/-- The shadow transcript: the interleaved padded blocks `h ++ wpad sA w ++ masksFlat` and
`g ++ wpad sB v`, then `2 padPairs` zeros, then the transcript `π` of the inner protocol, then
`padBit` zeros. -/
def buildShadowTranscript (sp : ShadowParams) (h w masksFlat g v π : List Bool) : List Bool :=
  let blockA := h ++ wpad sp.sA w ++ masksFlat
  let blockB := g ++ wpad sp.sB v
  interleave (blockA ++ List.replicate (sp.M - blockA.length) false)
    (blockB ++ List.replicate (sp.M - blockB.length) false) ++
  List.replicate (2 * sp.padPairs) false ++
  π ++ List.replicate sp.padBit false

/-- Alice's party step in the shadow protocol, initialized with Alice's input. -/
def stepRun_shadowParties_aliceParty (P : Cslib.Crypto.MachineProtocol)
    (D_P C_P : ℕ) (wA : List Bool) : PartyStep ShadowState :=
  ⟨shadowAliceInit P D_P C_P wA, fun s ev => shadowAliceStep P D_P C_P (wA, (s, ev))⟩

/-- Bob's party step in the shadow protocol, initialized with Bob's input. -/
def stepRun_shadowParties_bobParty (P : Cslib.Crypto.MachineProtocol)
    (D_P C_P : ℕ) (wB : List Bool) : PartyStep ShadowState :=
  ⟨shadowBobInit P D_P C_P wB, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩

/-- Alice's shadow initial state decodes the input fields and stores her hashed, padded block. -/
theorem stepRun_shadowParties_aliceInit_fields
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n α : ℕ}
    {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {h masksFlat : List Bool}
    (hh : h.length = P.coinsA (rescale m n) ^ 2) :
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
      List.ofFn a' ++ masksFlat
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    A.init.nBin = n ∧ A.init.κ = rescale m n ∧ A.init.phase = 0 ∧ A.init.ctr = 0 ∧
      A.init.masksBuf = [] ∧
      A.init.ownBlock = h ++ wpad (P.coinsA (rescale m n))
        (Cslib.BitString.LinearHash.wordHash (min α (P.coinsA (rescale m n))) h
          (List.ofFn a')) ++ masksFlat := by
  intro wA A
  simp only [stepRun_shadowParties_aliceParty, shadowAliceInit, List.append_assoc, sdNat,
    decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, List.map_append,
    List.map_take, List.map_drop, List.map_ofFn, true_and, A, wA]
  have h1 : List.take (P.coinsA (rescale m n) ^ 2) (h ++ (List.ofFn a' ++ masksFlat)) = h :=
    List.take_left' hh
  have h2 : List.drop (P.coinsA (rescale m n) ^ 2) (h ++ (List.ofFn a' ++ masksFlat)) =
      List.ofFn a' ++ masksFlat := List.drop_left' hh
  have h3 : List.drop (P.coinsA (rescale m n) ^ 2 + P.coinsA (rescale m n))
      (h ++ (List.ofFn a' ++ masksFlat)) = masksFlat := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, List.length_ofFn, hh])
  have h4 : List.take (P.coinsA (rescale m n)) (List.ofFn a' ++ masksFlat) = List.ofFn a' :=
    List.take_left' (by simp)
  rw [h1, h2, h3, h4]

/-- Bob's shadow initial state decodes the input fields and stores his hashed, padded block. -/
theorem stepRun_shadowParties_bobInit_fields
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n β : ℕ}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {g : List Bool}
    (hg : g.length = P.coinsB (rescale m n) ^ 2) :
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    B.init.nBin = n ∧ B.init.κ = rescale m n ∧ B.init.phase = 0 ∧ B.init.ctr = 0 ∧
      B.init.masksBuf = [] ∧
      B.init.ownBlock = g ++ wpad (P.coinsB (rescale m n))
        (Cslib.BitString.LinearHash.wordHash (min β (P.coinsB (rescale m n))) g
          (List.ofFn b')) := by
  intro wB B
  simp only [stepRun_shadowParties_bobParty, shadowBobInit, List.append_assoc, sdNat,
    decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, List.map_append,
    List.map_take, List.map_drop, List.map_ofFn, true_and, B, wB]
  have h1 : List.take (P.coinsB (rescale m n) ^ 2) (g ++ List.ofFn b') = g :=
    List.take_left' hg
  have h2 : List.drop (P.coinsB (rescale m n) ^ 2) (g ++ List.ofFn b') = List.ofFn b' :=
    List.drop_left' hg
  have h4 : List.take (P.coinsB (rescale m n)) (List.ofFn b') = List.ofFn b' :=
    List.take_of_length_le (by simp)
  rw [h1, h2, h4]

private theorem alice_phase0_send
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n α : ℕ} {r wA : List Bool}
    (hw : wA = sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ r)
    (s : ShadowState) (hn : s.nBin = n) (hκ : s.κ = rescale m n) (hp : s.phase = 0)
    (hj : s.ctr < (shadowParams P m C_N n).M) (ev : Option Bool) :
    (stepRun_shadowParties_aliceParty P D_P C_P wA).step s ev =
      ({ s with ctr := s.ctr + 1 }, .send (s.ownBlock.getD s.ctr false)) := by
  subst hw
  have hM : (shadowParams P m C_N n).M = max
      (P.coinsA (rescale m n) * P.coinsA (rescale m n) + (P.coinsA (rescale m n) + 1) +
        (C_N + 3) * n.size * P.keyLen (rescale m n))
      (P.coinsB (rescale m n) * P.coinsB (rescale m n) + (P.coinsB (rescale m n) + 1)) := rfl
  rw [hM] at hj
  have hj' : ¬ (P.coinsA (rescale m n) * P.coinsA (rescale m n) + (P.coinsA (rescale m n) + 1) +
        (C_N + 3) * n.size * P.keyLen (rescale m n) ≤ s.ctr ∧
      P.coinsB (rescale m n) * P.coinsB (rescale m n) + (P.coinsB (rescale m n) + 1) ≤ s.ctr) := by
    omega
  simp [stepRun_shadowParties_aliceParty, shadowAliceStep, sdNat,
    decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, hn, hκ, hp, hj']

private theorem bob_phase0_send
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n β : ℕ} {r wB : List Bool}
    (hw : wB = sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ r)
    (lo K : ℕ)
    (hlo : lo = P.coinsA (rescale m n) * P.coinsA (rescale m n) + (P.coinsA (rescale m n) + 1))
    (hK : K = (C_N + 3) * n.size * P.keyLen (rescale m n))
    (s : ShadowState) (hn : s.nBin = n) (hκ : s.κ = rescale m n) (hp : s.phase = 0)
    (hj : s.ctr < (shadowParams P m C_N n).M) (ev : Option Bool) :
    (stepRun_shadowParties_bobParty P D_P C_P wB).step s ev =
      ({ s with
          ctr := s.ctr + 1,
          masksBuf := (if (lo ≤ s.ctr) ∧ (s.ctr < lo + K)
            then s.masksBuf ++ [ev.getD false] else s.masksBuf) },
        .send (s.ownBlock.getD s.ctr false)) := by
  subst hw hlo hK
  have hM : (shadowParams P m C_N n).M = max
      (P.coinsA (rescale m n) * P.coinsA (rescale m n) + (P.coinsA (rescale m n) + 1) +
        (C_N + 3) * n.size * P.keyLen (rescale m n))
      (P.coinsB (rescale m n) * P.coinsB (rescale m n) + (P.coinsB (rescale m n) + 1)) := rfl
  rw [hM] at hj
  have hj' : ¬ (P.coinsA (rescale m n) * P.coinsA (rescale m n) + (P.coinsA (rescale m n) + 1) +
        (C_N + 3) * n.size * P.keyLen (rescale m n) ≤ s.ctr ∧
      P.coinsB (rescale m n) * P.coinsB (rescale m n) + (P.coinsB (rescale m n) + 1) ≤ s.ctr) := by
    omega
  simp [stepRun_shadowParties_bobParty, shadowBobStep, sdNat,
    decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, hn, hκ, hp, hj']

private theorem bob_send_transition
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n β : ℕ} {r wB : List Bool}
    (hw : wB = sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ r)
    (lo K : ℕ)
    (hlo : lo = P.coinsA (rescale m n) * P.coinsA (rescale m n) + (P.coinsA (rescale m n) + 1))
    (hK : K = (C_N + 3) * n.size * P.keyLen (rescale m n))
    (Bi : ShadowState) (hn : Bi.nBin = n) (hκ : Bi.κ = rescale m n) (hp : Bi.phase = 0)
    (j : ℕ) (hj : j < (shadowParams P m C_N n).M) (mb : List Bool) (ev : Option Bool) :
    (stepRun_shadowParties_bobParty P D_P C_P wB).step
        ({ Bi with ctr := j, masksBuf := mb } : ShadowState) ev =
      ({ Bi with
          ctr := j + 1,
          masksBuf := (if (lo ≤ j) ∧ (j < lo + K)
            then mb ++ [ev.getD false] else mb) },
        .send (Bi.ownBlock.getD j false)) :=
  bob_phase0_send
    (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n) (β := β)
    hw lo K hlo hK ({ Bi with ctr := j, masksBuf := mb } : ShadowState) hn hκ hp hj ev

private theorem reset_counter
    (s : ShadowState) (h : s.ctr = 0) :
    ({ s with ctr := 0 } : ShadowState) = s := by
  cases s; simp_all

private theorem reset_both_counters
    (s : ShadowState) (h : s.ctr = 0)
    (h' : s.masksBuf = []) : ({ s with ctr := 0, masksBuf := [] } : ShadowState) = s := by
  cases s; simp_all

private theorem padded_block_bit
    (l : List Bool) (k j : ℕ) :
    (l ++ List.replicate k false).getD j false = l.getD j false := by
  by_cases hj : j < l.length
  · rw [List.getD_append _ _ _ _ hj]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h1 : l.getD j false = false := List.getD_eq_default _ _ (by omega)
    have h2 : (List.replicate k false).getD (j - l.length) false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp
    rw [h1, h2]

private theorem mask_buffer_at_step
    (lo : ℕ) (mf : List Bool) (j : ℕ) (x : Bool)
    (hx : lo ≤ j → j < lo + mf.length → x = mf.getD (j - lo) false) :
    (if lo ≤ j + 1 then mf.take (j + 1 - lo) else []) =
      (if lo ≤ j ∧ j < lo + mf.length then
        (if lo ≤ j then mf.take (j - lo) else []) ++ [x]
      else (if lo ≤ j then mf.take (j - lo) else [])) := by
  by_cases h1 : lo ≤ j
  · by_cases h2 : j < lo + mf.length
    · have hx' := hx h1 h2
      have hlt : j - lo < mf.length := by omega
      have e : j + 1 - lo = (j - lo) + 1 := by omega
      simp only [h1, h2, ite_true, and_self, e, List.take_add_one, show lo ≤ j + 1 by omega]
      rw [List.getElem?_eq_getElem hlt]
      simp [hx', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · have hge : mf.length ≤ j - lo := by omega
      have hge' : mf.length ≤ j + 1 - lo := by omega
      simp [h1, h2, show lo ≤ j + 1 by omega, List.take_of_length_le hge,
        List.take_of_length_le hge']
  · by_cases h3 : lo ≤ j + 1
    · have e : j + 1 - lo = 0 := by omega
      simp [h1, h3, e]
    · simp [h1, h3]

/-- During phase zero, the parties send the bits of their blocks and Bob accumulates the mask
bits. -/
private theorem block_exchange_state_transitions
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {α β : ℕ} {h g masksFlat : List Bool}
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hmf : masksFlat.length =
      (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL) :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
      List.ofFn a' ++ masksFlat
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let xs := A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false
    let ys := B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false
    let lo := sp.sA ^ 2 + (sp.sA + 1)
    let masksAt : ℕ → List Bool := fun j =>
      if lo ≤ j then masksFlat.take (j - lo) else []
    let sA : ℕ → ShadowState := fun j => { A.init with ctr := j }
    let sB : ℕ → ShadowState := fun j => { B.init with ctr := j, masksBuf := masksAt j }
    xs.length = sp.M ∧ ys.length = sp.M ∧ sA 0 = A.init ∧ sB 0 = B.init ∧
      (∀ j, j < sp.M → ∀ ev,
        A.step (sA j) ev = (sA (j + 1), .send (xs.getD j false))) ∧
      (∀ j, j < sp.M →
        B.step (sB j) (some (xs.getD j false)) =
          (sB (j + 1), .send (ys.getD j false))) ∧
      sA sp.M = { A.init with ctr := sp.M } ∧
      sB sp.M = { B.init with ctr := sp.M, masksBuf := masksFlat } := by
  intro sp wA wB A B xs ys lo masksAt sA sB
  obtain ⟨hAn, hAκ, hAp, hAc, hAm, hAob⟩ :=
    stepRun_shadowParties_aliceInit_fields
      (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (α := α) (a' := a') (h := h) (masksFlat := masksFlat) hh
  obtain ⟨hBn, hBκ, hBp, hBc, hBm, hBob⟩ :=
    stepRun_shadowParties_bobInit_fields
      (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (β := β) (b' := b') (g := g) hg
  have hAn' : A.init.nBin = n := hAn
  have hAκ' : A.init.κ = rescale m n := hAκ
  have hAp' : A.init.phase = 0 := hAp
  have hAm' : A.init.masksBuf = [] := hAm
  have hAc' : A.init.ctr = 0 := hAc
  have hBn' : B.init.nBin = n := hBn
  have hBκ' : B.init.κ = rescale m n := hBκ
  have hBp' : B.init.phase = 0 := hBp
  have hBm' : B.init.masksBuf = [] := hBm
  have hBc' : B.init.ctr = 0 := hBc
  have hAob' : A.init.ownBlock = h ++ wpad sp.sA
      (Cslib.BitString.LinearHash.wordHash (min α sp.sA) h (List.ofFn a')) ++ masksFlat := hAob
  have hBob' : B.init.ownBlock = g ++ wpad sp.sB
      (Cslib.BitString.LinearHash.wordHash (min β sp.sB) g (List.ofFn b')) := hBob
  have hwlA : (Cslib.BitString.LinearHash.wordHash (min α sp.sA) h (List.ofFn a')).length
      = min α sp.sA := Cslib.BitString.LinearHash.length_wordHash _ _ _
  have hwlB : (Cslib.BitString.LinearHash.wordHash (min β sp.sB) g (List.ofFn b')).length
      = min β sp.sB := Cslib.BitString.LinearHash.length_wordHash _ _ _
  have hlenA : A.init.ownBlock.length = sp.lenA := by
    rw [hAob', List.length_append, List.length_append, hh, hmf,
      length_wpad (by omega)]
    change _ = sp.sA * sp.sA + (sp.sA + 1) + sp.ℓ * sp.keyL
    rw [pow_two]
  have hlenB : B.init.ownBlock.length = sp.lenB := by
    rw [hBob', List.length_append, hg, length_wpad (by omega)]
    change _ = sp.sB * sp.sB + (sp.sB + 1)
    rw [pow_two]
  have hMA : sp.lenA ≤ sp.M := Nat.le_max_left _ _
  have hMB : sp.lenB ≤ sp.M := Nat.le_max_right _ _
  have hxsLen : xs.length = sp.M := by
    simp only [xs, List.length_append, List.length_replicate]; omega
  have hysLen : ys.length = sp.M := by
    simp only [ys, List.length_append, List.length_replicate]; omega
  have hxs : ∀ j, xs.getD j false = A.init.ownBlock.getD j false :=
    fun j => padded_block_bit _ _ _
  have hys : ∀ j, ys.getD j false = B.init.ownBlock.getD j false :=
    fun j => padded_block_bit _ _ _
  have hlo : lo + masksFlat.length = sp.lenA := by
    change _ = sp.sA * sp.sA + (sp.sA + 1) + sp.ℓ * sp.keyL
    change sp.sA ^ 2 + (sp.sA + 1) + masksFlat.length = _
    rw [hmf, pow_two]
  have hloM : lo + masksFlat.length ≤ sp.M := by omega
  have hlolen : (h ++ wpad sp.sA
      (Cslib.BitString.LinearHash.wordHash (min α sp.sA) h (List.ofFn a'))).length = lo := by
    rw [List.length_append, hh, length_wpad (by omega)]
  refine ⟨hxsLen, hysLen, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact reset_counter
      _ hAc'
  · have hl : ¬ lo ≤ 0 := by
      have : 1 ≤ lo := by change 1 ≤ sp.sA ^ 2 + (sp.sA + 1); omega
      omega
    change ({ B.init with ctr := 0, masksBuf := if lo ≤ 0 then masksFlat.take (0 - lo) else [] }
      : ShadowState) = B.init
    rw [ite_eq_right hl]
    exact reset_both_counters
      _ hBc' hBm'
  · intro j hj ev
    have := alice_phase0_send
      (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (α := α) (r := h ++ List.ofFn a' ++ masksFlat) (wA := wA)
      (by simp [wA, List.append_assoc]) (sA j) (by simp only [sA]; exact hAn')
      (by simp only [sA]; exact hAκ') (by simp only [sA]; exact hAp') hj ev
    refine this.trans ?_
    have e : (sA j).ownBlock.getD (sA j).ctr false = xs.getD j false := (hxs j).symm
    rw [e]
  · intro j hj
    have hlo2 : lo = P.coinsA (rescale m n) * P.coinsA (rescale m n) +
        (P.coinsA (rescale m n) + 1) := by
      change sp.sA ^ 2 + (sp.sA + 1) = _
      rw [pow_two]; rfl
    have hK : masksFlat.length = (C_N + 3) * n.size * P.keyLen (rescale m n) := hmf
    have this' : B.step (sB j) (some (xs.getD j false)) =
        ({ B.init with
           ctr := j + 1,
           masksBuf := if lo ≤ j ∧ j < lo + masksFlat.length
             then masksAt j ++ [xs.getD j false] else masksAt j },
          .send (B.init.ownBlock.getD j false)) :=
      bob_send_transition
        (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
        (β := β) (r := g ++ List.ofFn b') (wB := wB)
        (by simp [wB, List.append_assoc]) lo masksFlat.length hlo2 hK
        B.init hBn' hBκ' hBp' j hj (masksAt j) (some (xs.getD j false))
    have hmask :=
      mask_buffer_at_step
        lo masksFlat j (xs.getD j false) (by
      intro h1 h2
      rw [hxs j, hAob', List.getD_append_right _ _ _ _ (by omega), hlolen])
    have hm : (if lo ≤ j ∧ j < lo + masksFlat.length
        then masksAt j ++ [xs.getD j false] else masksAt j) = masksAt (j + 1) := hmask.symm
    rw [this', hm, hys j]
  · have hmM : masksAt sp.M = masksFlat := by
      change (if lo ≤ sp.M then masksFlat.take (sp.M - lo) else []) = _
      rw [ite_eq_left (by omega), List.take_of_length_le (by omega)]
    change ({ B.init with ctr := sp.M, masksBuf := masksAt sp.M } : ShadowState) = _
    rw [hmM]

/-- If both parties send once at each index, their paired sends are interleaved in the
transcript. -/
private theorem paired_sends_append_interleave
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ)
    (sA : ℕ → σ) (sB : ℕ → τ) (xs ys : List Bool) (fuel : ℕ)
    (ev : Option Bool) (tr : List Bool)
    (hlen : xs.length = ys.length)
    (hA : ∀ j, j < xs.length → ∀ e,
      A.step (sA j) e = (sA (j + 1), .send (xs.getD j false)))
    (hB : ∀ j, j < xs.length →
      B.step (sB j) (some (xs.getD j false)) = (sB (j + 1), .send (ys.getD j false))) :
    stepRunAux A B (2 * xs.length + fuel) (sA 0) none (sB 0) none true ev tr =
      stepRunAux A B fuel (sA xs.length) none (sB xs.length) none true
        (ys.foldl (fun _ b => some b) ev)
        (tr ++ interleave xs ys) := by
  induction xs generalizing ys sA sB fuel ev tr with
  | nil =>
      have hys : ys.length = 0 := by simpa using hlen.symm
      have hys' : ys = [] := List.eq_nil_of_length_eq_zero hys
      subst ys
      simp [interleave]
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hA0 : A.step (sA 0) ev = (sA 1, .send x) := by
            simpa using hA 0 (by simp) ev
          have hB0 : B.step (sB 0) (some x) = (sB 1, .send y) := by
            simpa using hB 0 (by simp)
          have hA' : ∀ j, j < xs.length → ∀ e,
              A.step (sA (j + 1)) e =
                (sA (j + 1 + 1), .send (xs.getD j false)) := by
            intro j hj e
            have hj' : j + 1 < (x :: xs).length := by simp; omega
            simpa using hA (j + 1) hj' e
          have hB' : ∀ j, j < xs.length →
              B.step (sB (j + 1)) (some (xs.getD j false)) =
                (sB (j + 1 + 1), .send (ys.getD j false)) := by
            intro j hj
            have hj' : j + 1 < (x :: xs).length := by simp; omega
            simpa using hB (j + 1) hj'
          have hfuel : 2 * (xs.length + 1) + fuel = (2 * xs.length + fuel) + 1 + 1 := by omega
          have hlenCons : (x :: xs).length = xs.length + 1 := by simp
          rw [hlenCons, hfuel]
          conv_lhs => rw [stepRunAux]
          simp only [hA0, Option.isSome_none, Bool.false_eq_true, ite_false]
          conv_lhs => rw [stepRunAux]
          simp only [hB0, Option.isSome_none, Bool.false_eq_true, ite_false]
          have htr : tr ++ [x] ++ [y] = tr ++ [x, y] := by simp [List.append_assoc]
          rw [htr]
          rw [ih (fun i => sA (i + 1)) (fun i => sB (i + 1)) ys fuel
            (some y) (tr ++ [x, y]) hlen' hA' hB']
          simp [interleave, List.append_assoc]

/-- After the first `2 * M` activations, both padded blocks are interleaved in the transcript and
Bob has collected the mask block. -/
private theorem block_exchange_run
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {α β : ℕ} {h g masksFlat : List Bool}
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hmf : masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL) :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let blockTr := interleave
      (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
      (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
    ∀ fuel : ℕ, ∃ ev : Option Bool,
      stepRunAux A B (2 * sp.M + fuel) A.init none B.init none true none [] =
        stepRunAux A B fuel { A.init with ctr := sp.M } none
          { B.init with ctr := sp.M, masksBuf := masksFlat } none true ev blockTr := by
  let sp := shadowParams P m C_N n
  let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++
    List.ofFn a' ++ masksFlat
  let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
  let A := stepRun_shadowParties_aliceParty P D_P C_P wA
  let B := stepRun_shadowParties_bobParty P D_P C_P wB
  let blockTr := interleave
    (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
    (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
  let xs := A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false
  let ys := B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false
  let lo := sp.sA ^ 2 + (sp.sA + 1)
  let masksAt : ℕ → List Bool := fun j =>
    if lo ≤ j then masksFlat.take (j - lo) else []
  let sA : ℕ → ShadowState := fun j => { A.init with ctr := j }
  let sB : ℕ → ShadowState := fun j => { B.init with ctr := j, masksBuf := masksAt j }
  change ∀ fuel : ℕ, ∃ ev : Option Bool,
    stepRunAux A B (2 * sp.M + fuel) A.init none B.init none true none [] =
      stepRunAux A B fuel { A.init with ctr := sp.M } none
        { B.init with ctr := sp.M, masksBuf := masksFlat } none true ev blockTr
  obtain ⟨hxs, hys, hA0, hB0, hAstep, hBstep, hAend, hBend⟩ :=
    block_exchange_state_transitions
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (a' := a') (b' := b') (α := α) (β := β) hh hg hmf
  have hlen : xs.length = ys.length := hxs.trans hys.symm
  have hxsLen : (A.init.ownBlock ++
      List.replicate (sp.M - A.init.ownBlock.length) false).length = sp.M := by
    simpa only [xs] using hxs
  have hysLen : (B.init.ownBlock ++
      List.replicate (sp.M - B.init.ownBlock.length) false).length = sp.M := by
    simpa only [ys] using hys
  have hAstep' : ∀ j, j < xs.length → ∀ e,
      A.step ({ A.init with ctr := j }) e =
        ({ A.init with ctr := j + 1 }, .send (xs.getD j false)) := by
    intro j hj e
    have hjM : j < sp.M := by rw [← hxs]; exact hj
    have h := hAstep j hjM e
    change A.step ({ A.init with ctr := j }) e =
      ({ A.init with ctr := j + 1 }, .send (xs.getD j false)) at h
    exact h
  have hBstep' : ∀ j, j < xs.length →
      B.step (sB j) (some (xs.getD j false)) = (sB (j + 1), .send (ys.getD j false)) := by
    intro j hj
    have hjM : j < sp.M := by rw [← hxs]; exact hj
    have h := hBstep j hjM
    change B.step (sB j) (some (xs.getD j false)) =
      (sB (j + 1), .send (ys.getD j false)) at h
    exact h
  have hA0' : { A.init with ctr := 0 } = A.init := by
    change sA 0 = A.init
    exact hA0
  have hB0' : { B.init with ctr := 0, masksBuf := masksAt 0 } = B.init := by
    change sB 0 = B.init
    exact hB0
  have hAend'' : { A.init with ctr := xs.length } = { A.init with ctr := sp.M } := by
    rw [hxs]
  have hBend'' : { B.init with ctr := xs.length, masksBuf := masksAt xs.length } =
      { B.init with ctr := sp.M, masksBuf := masksFlat } := by
    rw [hxs]
    change sB sp.M = { B.init with ctr := sp.M, masksBuf := masksFlat }
    exact hBend
  intro fuel
  have hrun := paired_sends_append_interleave
    A B sA sB
    xs ys fuel none [] hlen hAstep' hBstep'
  simp only [List.nil_append, sA, sB] at hrun
  rw [hA0', hB0', hAend'', hBend''] at hrun
  refine ⟨ys.foldl (fun _ b => some b) none, ?_⟩
  simpa only [blockTr, xs, ys, hxsLen] using hrun

/-- The next `2 * padPairs` activations send false padding bits. If `padPairs = 0`, the first
phase-2 activation performs the phase switch lazily. -/
private theorem pair_padding_run
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {α β : ℕ} {h g masksFlat : List Bool} :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sA0 : ShadowState := { A.init with ctr := sp.M }
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sA1 : ShadowState :=
      if sp.padPairs = 0 then sA0 else { sA0 with phase := 1, ctr := sp.padPairs }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    ∀ (fuel : ℕ) (ev : Option Bool) (tr : List Bool), ∃ ev' : Option Bool,
      stepRunAux A B (2 * sp.padPairs + fuel) sA0 none sB0 none true ev tr =
        stepRunAux A B fuel sA1 none sB1 none true ev'
          (tr ++ List.replicate (2 * sp.padPairs) false) := by
  let sp := shadowParams P m C_N n
  let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
    masksFlat
  let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
  let A := stepRun_shadowParties_aliceParty P D_P C_P wA
  let B := stepRun_shadowParties_bobParty P D_P C_P wB
  let sA0 : ShadowState := { A.init with ctr := sp.M }
  let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
  let sA1 : ShadowState :=
    if sp.padPairs = 0 then sA0 else { sA0 with phase := 1, ctr := sp.padPairs }
  let sB1 : ShadowState :=
    if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
  change ∀ (fuel : ℕ) (ev : Option Bool) (tr : List Bool), ∃ ev' : Option Bool,
    stepRunAux A B (2 * sp.padPairs + fuel) sA0 none sB0 none true ev tr =
      stepRunAux A B fuel sA1 none sB1 none true ev'
        (tr ++ List.replicate (2 * sp.padPairs) false)
  let sAAt : ℕ → ShadowState := fun j =>
    if j = 0 then sA0 else { sA0 with phase := 1, ctr := j }
  let sBAt : ℕ → ShadowState := fun j =>
    if j = 0 then sB0 else { sB0 with phase := 1, ctr := j }
  let padBase := (n - P.msgLen (rescale m n) - (n - P.msgLen (rescale m n)) % 2) / 2
  let blockMax := max
    (P.coinsA (rescale m n) * P.coinsA (rescale m n) +
      (P.coinsA (rescale m n) + 1) + (C_N + 3) * n.size * P.keyLen (rescale m n))
    (P.coinsB (rescale m n) * P.coinsB (rescale m n) +
      (P.coinsB (rescale m n) + 1))
  have hAinitN : A.init.nBin = n := by
    simp [A, stepRun_shadowParties_aliceParty, shadowAliceInit, wA, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  have hAinitκ : A.init.κ = rescale m n := by
    simp [A, stepRun_shadowParties_aliceParty, shadowAliceInit, wA, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  have hAinitPhase : A.init.phase = 0 := by
    simp [A, stepRun_shadowParties_aliceParty, shadowAliceInit, wA, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  have hBinitN : B.init.nBin = n := by
    simp [B, stepRun_shadowParties_bobParty, shadowBobInit, wB, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  have hBinitκ : B.init.κ = rescale m n := by
    simp [B, stepRun_shadowParties_bobParty, shadowBobInit, wB, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  have hBinitPhase : B.init.phase = 0 := by
    simp [B, stepRun_shadowParties_bobParty, shadowBobInit, wB, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  have hA0N : sA0.nBin = n := by simp [sA0, hAinitN]
  have hA0κ : sA0.κ = rescale m n := by simp [sA0, hAinitκ]
  have hA0Phase : sA0.phase = 0 := by simp [sA0, hAinitPhase]
  have hA0Ctr : sA0.ctr = sp.M := by simp [sA0]
  have hB0N : sB0.nBin = n := by simp [sB0, hBinitN]
  have hB0κ : sB0.κ = rescale m n := by simp [sB0, hBinitκ]
  have hB0Phase : sB0.phase = 0 := by simp [sB0, hBinitPhase]
  have hB0Ctr : sB0.ctr = sp.M := by simp [sB0]
  have hMparams :
      blockMax = sp.M := by
    rfl
  have hPadparams : padBase - sp.M = sp.padPairs := by
    rfl
  have hMleft :
      P.coinsA (rescale m n) * P.coinsA (rescale m n) +
        (P.coinsA (rescale m n) + 1) + (C_N + 3) * n.size * P.keyLen (rescale m n) ≤ sp.M := by
    change _ ≤ max _ _
    exact Nat.le_max_left _ _
  have hMright :
      P.coinsB (rescale m n) * P.coinsB (rescale m n) +
        (P.coinsB (rescale m n) + 1) ≤ sp.M := by
    change _ ≤ max _ _
    exact Nat.le_max_right _ _
  have hfirstA (hpos : 0 < sp.padPairs) (ev : Option Bool) :
      A.step sA0 ev = ({ sA0 with phase := 1, ctr := 1 }, .send false) := by
    have hp : 0 < padBase - sp.M := by
      rw [hPadparams]
      exact hpos
    have hPadFirstA :
        ¬ padBase ≤ P.coinsA (rescale m n) * P.coinsA (rescale m n) +
          (P.coinsA (rescale m n) + 1) + (C_N + 3) * n.size * P.keyLen (rescale m n) := by
      omega
    have hPadFirstB :
        ¬ padBase ≤ P.coinsB (rescale m n) * P.coinsB (rescale m n) +
          (P.coinsB (rescale m n) + 1) := by
      omega
    simp [A, stepRun_shadowParties_aliceParty, shadowAliceStep,
      wA, sdNat, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits, hA0N, hA0κ, hA0Phase, hA0Ctr, hMleft, hMright,
      hPadFirstA, hPadFirstB, padBase]
  have hfirstB (hpos : 0 < sp.padPairs) (ev : Option Bool) :
      B.step sB0 ev = ({ sB0 with phase := 1, ctr := 1 }, .send false) := by
    have hp : 0 < padBase - sp.M := by
      rw [hPadparams]
      exact hpos
    have hPadFirstA :
        ¬ padBase ≤ P.coinsA (rescale m n) * P.coinsA (rescale m n) +
          (P.coinsA (rescale m n) + 1) + (C_N + 3) * n.size * P.keyLen (rescale m n) := by
      omega
    have hPadFirstB :
        ¬ padBase ≤ P.coinsB (rescale m n) * P.coinsB (rescale m n) +
          (P.coinsB (rescale m n) + 1) := by
      omega
    simp [B, stepRun_shadowParties_bobParty, shadowBobStep,
      wB, sdNat, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits, hB0N, hB0κ, hB0Phase, hB0Ctr, hMleft, hMright,
      hPadFirstA, hPadFirstB, padBase]
  have hnextA (j : ℕ) (hj : j < sp.padPairs) (ev : Option Bool) :
      A.step { sA0 with phase := 1, ctr := j } ev =
        ({ sA0 with phase := 1, ctr := j + 1 }, .send false) := by
    have hj' : j < padBase - sp.M := by rw [hPadparams]; exact hj
    have hPadNextM : ¬ padBase ≤ j + sp.M := by
      omega
    have hPadNextMax : ¬ padBase ≤ j + blockMax := by
      rw [hMparams]
      exact hPadNextM
    simp [A, stepRun_shadowParties_aliceParty, shadowAliceStep, wA, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits,
      hA0N, hA0κ, hMparams, hPadNextM, padBase, blockMax]
  have hnextB (j : ℕ) (hj : j < sp.padPairs) (ev : Option Bool) :
      B.step { sB0 with phase := 1, ctr := j } ev =
        ({ sB0 with phase := 1, ctr := j + 1 }, .send false) := by
    have hj' : j < padBase - sp.M := by rw [hPadparams]; exact hj
    have hPadNextM : ¬ padBase ≤ j + sp.M := by
      omega
    have hPadNextMax : ¬ padBase ≤ j + blockMax := by
      rw [hMparams]
      exact hPadNextM
    simp [B, stepRun_shadowParties_bobParty, shadowBobStep, wB, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits,
      hB0N, hB0κ, hMparams, hPadNextM, padBase, blockMax]
  have hstepA (j : ℕ) (hj : j < sp.padPairs) (ev : Option Bool) :
      A.step (sAAt j) ev = (sAAt (j + 1), .send false) := by
    by_cases hj0 : j = 0
    · subst j
      simpa [sAAt] using hfirstA (by omega) ev
    · have hj1 : j + 1 ≠ 0 := by omega
      simpa [sAAt, hj0, hj1] using hnextA j hj ev
  have hstepB (j : ℕ) (hj : j < sp.padPairs) (ev : Option Bool) :
      B.step (sBAt j) ev = (sBAt (j + 1), .send false) := by
    by_cases hj0 : j = 0
    · subst j
      simpa [sBAt] using hfirstB (by omega) ev
    · have hj1 : j + 1 ≠ 0 := by omega
      simpa [sBAt, hj0, hj1] using hnextB j hj ev
  have hrun : ∀ (j k : ℕ), j + k ≤ sp.padPairs → ∀ (fuel : ℕ)
      (ev : Option Bool) (tr : List Bool),
      stepRunAux A B (2 * k + fuel) (sAAt j) none (sBAt j) none true ev tr =
        stepRunAux A B fuel (sAAt (j + k)) none (sBAt (j + k)) none true
          (if k = 0 then ev else some false) (tr ++ List.replicate (2 * k) false) := by
    intro j k
    induction k generalizing j with
    | zero =>
        intro hj fuel ev tr
        simp [sAAt, sBAt]
    | succ k ih =>
        intro hj fuel ev tr
        have hjlt : j < sp.padPairs := by omega
        have hj' : j + 1 + k ≤ sp.padPairs := by omega
        have hnum : 2 * (k + 1) + fuel = (2 * k + fuel) + 2 := by omega
        calc
          stepRunAux A B (2 * (k + 1) + fuel) (sAAt j) none (sBAt j) none true ev tr =
              stepRunAux A B (2 * k + fuel) (sAAt (j + 1)) none (sBAt (j + 1)) none true
                (some false) (tr ++ [false, false]) := by
            rw [hnum]
            have hA := hstepA j hjlt ev
            have hB := hstepB j hjlt (some false)
            simp only [stepRunAux, Option.isSome, Bool.false_eq_true, ite_false, hA]
            simp only [hB, List.append_assoc]
            rfl
          _ = stepRunAux A B fuel (sAAt (j + 1 + k)) none (sBAt (j + 1 + k)) none true
                (if k = 0 then some false else some false)
                ((tr ++ [false, false]) ++ List.replicate (2 * k) false) := by
            simpa using ih (j + 1) hj' fuel (some false) (tr ++ [false, false])
          _ = stepRunAux A B fuel (sAAt (j + (k + 1))) none (sBAt (j + (k + 1))) none true
                (if k + 1 = 0 then ev else some false)
                (tr ++ List.replicate (2 * (k + 1)) false) := by
            have hidx : j + 1 + k = j + (k + 1) := by omega
            have htrans :
                (tr ++ [false, false]) ++ List.replicate (2 * k) false =
                  tr ++ List.replicate (2 * (k + 1)) false := by
              rw [List.append_assoc, show 2 * (k + 1) = 2 + 2 * k by omega]
              rw [show [false, false] = List.replicate 2 false by rfl]
              rw [← List.replicate_add]
            rw [hidx]
            simp only [ite_self, Nat.succ_ne_zero, ite_false, htrans]
  intro fuel ev tr
  refine ⟨if sp.padPairs = 0 then ev else some false, ?_⟩
  simpa [sAAt, sBAt, sA1, sB1] using
    hrun 0 sp.padPairs (by omega) fuel ev tr

/-- The inner protocol run at time `P.time κ` aligns with the shadow parties' transcript and
keys. -/
theorem stepRun_shadowParties_innerRun
    {P : Cslib.Crypto.MachineProtocol} (hfix : P.FixedLength)
    {D_P C_P κ : ℕ} (hT : P.time κ ≤ κ ^ D_P + C_P)
    {π : List Bool} {a' : Fin (P.coinsA κ) → Bool} {b' : Fin (P.coinsB κ) → Bool}
    (ha' : a' ∈ P.aliceCoins κ π) (hb' : b' ∈ P.bobCoins κ π) :
    let xA := (sdNat κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit
    let xB := (sdNat κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit
    let T := κ ^ D_P + C_P
    let o := P.outcome κ (List.ofFn a') (List.ofFn b')
    stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2) ∧ π.length = P.msgLen κ := by
  let xA := (sdNat κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit
  let xB := (sdNat κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit
  let T := κ ^ D_P + C_P
  let o := P.outcome κ (List.ofFn a') (List.ofFn b')
  have haLen : (List.ofFn a').length = P.coinsA κ := by simp
  have hbLen : (List.ofFn b').length = P.coinsB κ := by simp
  have hRunTime : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB (P.time κ) = some o := by
    simpa [o, xA, xB] using P.some_outcome_of_length haLen hbLen
  have hRunT : Cslib.Kolmogorov.jointRunFor P.alice xA P.bob xB T = some o :=
    Cslib.Kolmogorov.jointRunFor_mono hT hRunTime
  have hOut : P.outcome κ (List.ofFn a') (List.ofFn b') =
      (π, P.aliceKeyOf κ π a', P.bobKeyOf κ π b') :=
    (P.outcome_mem_rect_iff κ π a' b').2 ha' hb'
  have hRunStep : stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
      some o := by
    rw [← Cslib.Kolmogorov.jointRunFor_eq_stepRun]
    exact hRunT
  change stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
      some (P.outcome κ (List.ofFn a') (List.ofFn b')) at hRunStep
  have hπ : π.length = P.msgLen κ := by
    have hlen := P.length_transcript_outcome_eq_msgLen hfix haLen hbLen
    rw [hOut] at hlen
    simpa using hlen
  constructor
  · rw [hOut] at hRunStep
    simpa [o, hOut, xA, xB, T, List.map_append] using hRunStep
  · exact hπ

private theorem replayState_append
    {σ : Type} (Q : PartyStep σ) (s : σ) (l₁ l₂ : List (Option Bool)) :
    Q.replayState s (l₁ ++ l₂) = Q.replayState (Q.replayState s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons e l ih => exact ih _

private theorem replay_getElem
    {σ : Type} (Q : PartyStep σ) :
    ∀ (s : σ) (evs : List (Option Bool)) (j : ℕ), j < evs.length →
      (Q.replay s evs)[j]? =
        some (Q.step (Q.replayState s (evs.take j)) (evs.getD j none)).2 := by
  intro s evs
  induction evs generalizing s with
  | nil => intro j hj; simp at hj
  | cons e evs ih =>
      intro j hj
      cases j with
      | zero => simp [PartyStep.replay, PartyStep.replayState]
      | succ j =>
          have hj' : j < evs.length := by simpa using hj
          simpa [PartyStep.replay, PartyStep.replayState] using ih (Q.step s e).1 j hj'

private theorem replayState_take_succ
    {σ : Type} (Q : PartyStep σ) (s : σ) (evs : List (Option Bool)) (j : ℕ)
    (hj : j < evs.length) :
    Q.replayState s (evs.take (j + 1)) =
      (Q.step (Q.replayState s (evs.take j)) (evs.getD j none)).1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj,
    replayState_append]
  simp [PartyStep.replayState, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem replay_run_states
    {σ : Type} (Q : PartyStep σ) (st : ℕ → σ) (evs : List (Option Bool)) (K : ℕ)
    (hK : K ≤ evs.length)
    (hstep : ∀ j, j < K → (Q.step (st j) (evs.getD j none)).1 = st (j + 1)) :
    ∀ j, j ≤ K → Q.replayState (st 0) (evs.take j) = st j := by
  intro j
  induction j with
  | zero => intro _; simp [PartyStep.replayState]
  | succ j ih =>
      intro hj
      rw [replayState_take_succ Q _ evs
        j (by omega), ih (by omega), hstep j (by omega)]

private theorem findSome_eq_halt
    {acts : List PartyAct} {k : ℕ} {out : List Bool}
    (hk : acts[k]? = some (.halt out)) (hpre : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    acts.findSome? PartyAct.haltOut? = some out := by
  induction acts generalizing k with
  | nil => simp at hk
  | cons a acts ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          rfl
      | succ k =>
          obtain ⟨b, hb⟩ := hpre 0 (by omega)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          simp only [List.findSome?_cons, PartyAct.haltOut?]
          exact ih (by simpa using hk) (fun i hi => by simpa using hpre (i + 1) (by omega))

private theorem findSome_append_of_sends
    {l₁ l₂ : List PartyAct} (h : ∀ i, i < l₁.length → ∃ b, l₁[i]? = some (.send b)) :
    (l₁ ++ l₂).findSome? PartyAct.haltOut? = l₂.findSome? PartyAct.haltOut? := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
      obtain ⟨b, hb⟩ := h 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.cons_append, List.findSome?_cons, PartyAct.haltOut?]
      exact ih (fun i hi => by simpa using h (i + 1) (by simpa using hi))

private theorem oddBits_getElem? :
    ∀ (l : List Bool) (i : ℕ), (oddBits l)[i]? = l[2 * i + 1]? := by
  intro l
  induction l using List.twoStepInduction with
  | nil => intro i; simp [oddBits]
  | singleton b => intro i; simp [oddBits]
  | cons_cons a b rest ih _ =>
      intro i
      cases i with
      | zero => simp [oddBits]
      | succ i =>
          simp only [oddBits, List.getElem?_cons_succ]
          rw [ih i, show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.getElem?_cons_succ]

private theorem replay_event
    (l : List Bool) (r : List (Option Bool)) (j : ℕ) (hj1 : 1 ≤ j) (hj : 2 * j ≤ l.length) :
    ((none :: (oddBits l).map some) ++ r).getD j none = some (l.getD (2 * j - 1) false) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hlen : i < (oddBits l).length := by
    rw [length_oddBits]
    omega
  have hi : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  rw [hi, List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_append_left (by simpa using hlen), List.getElem?_map,
    oddBits_getElem?,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp

/-- The phase-2 branch of `shadowAliceStep`, with the decoded parameters (message length `L`,
parity bit `pb`, inner budget `T`, inner party `PA`, and halting action `fin`) as arguments. -/
def shadowAlicePhaseTwoReplayStep
    (L pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (ev : Option Bool) : ShadowState × PartyAct :=
  let counted := decide (s.ctr < L ∧ s.ctr % 2 = 1) && ev.isSome
  let ctr := if counted then s.ctr + 1 else s.ctr
  let evIn := if counted then ev else none
  if ctr < L ∧ ctr % 2 = 0 then
    let r := PA.step s.innerPs evIn
    match r.2 with
    | .send b => ({ s with ctr := ctr + 1, innerPs := r.1 }, .send b)
    | .halt k => ({ s with ctr := ctr, innerPs := r.1 }, fin k)
    | .stuck => ({ s with ctr := ctr, innerPs := r.1 }, .halt [])
  else if ctr = L ∧ L % 2 = 0 then
    let k := (PA.replay s.innerPs (evIn :: List.replicate T none)).findSome?
      PartyAct.haltOut? |>.getD []
    if pb = 1 then ({ s with phase := 3, ctr := ctr, innerOut := some k }, .send false)
    else ({ s with ctr := ctr }, fin k)
  else
    let k := (PA.replay s.innerPs (List.replicate (T + 1) none)).findSome?
      PartyAct.haltOut? |>.getD []
    ({ s with ctr := ctr }, fin k)

private theorem replayPhase2_event_irrel
    (L pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (hs : s.ctr % 2 = 0) (ev : Option Bool) :
    shadowAlicePhaseTwoReplayStep L pb T PA fin s ev =
      shadowAlicePhaseTwoReplayStep L pb T PA fin s none := by
  simp [shadowAlicePhaseTwoReplayStep, hs]

private theorem replayPhase2_send
    (L pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (j : ℕ) (ev : Option Bool) (ps' : PartyState) (b : Bool)
    (hctr : s.ctr = 2 * j - 1) (hj : 2 * j < L)
    (hev : (j = 0 ∧ ev = none) ∨ (1 ≤ j ∧ ev.isSome = true))
    (hstep : PA.step s.innerPs ev = (ps', .send b)) :
    shadowAlicePhaseTwoReplayStep L pb T PA fin s ev =
      ({ s with ctr := 2 * j + 1, innerPs := ps' }, .send b) := by
  rcases hev with ⟨rfl, rfl⟩ | ⟨hj1, hsome⟩
  · have h0 : s.ctr = 0 := by simpa using hctr
    have hL : 0 < L := by omega
    simp [shadowAlicePhaseTwoReplayStep, h0, hL, hstep]
  · have hodd : s.ctr % 2 = 1 := by omega
    have hlt : s.ctr < L := by omega
    have hc1 : s.ctr + 1 < L := by omega
    have hc2 : (s.ctr + 1) % 2 = 0 := by omega
    have hc3 : s.ctr + 1 + 1 = 2 * j + 1 := by omega
    simp only [shadowAlicePhaseTwoReplayStep, hodd, hlt, hsome,
      and_self, decide_true, Bool.and_self, ite_true, hc1, hc2, hstep, hc3]

private theorem replayPhase2_even_end
    (L pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (j : ℕ) (ev : Option Bool)
    (hctr : s.ctr = 2 * j - 1) (hj : 2 * j = L)
    (hev : (j = 0 ∧ ev = none) ∨ (1 ≤ j ∧ ev.isSome = true)) :
    shadowAlicePhaseTwoReplayStep L pb T PA fin s ev =
      (let k := (PA.replay s.innerPs (ev :: List.replicate T none)).findSome?
          PartyAct.haltOut? |>.getD []
        if pb = 1 then ({ s with phase := 3, ctr := L, innerOut := some k }, .send false)
        else ({ s with ctr := L }, fin k)) := by
  rcases hev with ⟨rfl, rfl⟩ | ⟨hj1, hsome⟩
  · have h0 : s.ctr = 0 := by simpa using hctr
    have hL : L = 0 := by omega
    subst hL
    simp [shadowAlicePhaseTwoReplayStep, h0]
  · have hodd : s.ctr % 2 = 1 := by omega
    have hlt : s.ctr < L := by omega
    have hc1 : ¬ s.ctr + 1 < L := by omega
    have hc2 : s.ctr + 1 = L := by omega
    have hc3 : L % 2 = 0 := by omega
    simp only [shadowAlicePhaseTwoReplayStep, hodd, hlt, hsome,
      and_self, decide_true, Bool.and_self, hc2, hc3, lt_self_iff_false, and_true,
      ↓reduceIte]

private theorem replayPhase2_odd_end
    (L pb T : ℕ) (PA : PartyStep PartyState) (fin : List Bool → PartyAct)
    (s : ShadowState) (ev : Option Bool) (hctr : s.ctr = L) (hL : L % 2 = 1) :
    shadowAlicePhaseTwoReplayStep L pb T PA fin s ev =
      ({ s with ctr := L }, fin
        ((PA.replay s.innerPs (List.replicate (T + 1) none)).findSome?
          PartyAct.haltOut? |>.getD [])) := by
  have h2 : L % 2 ≠ 0 := by omega
  simp [shadowAlicePhaseTwoReplayStep, hctr, h2]

/-- Decoding the input `wA` of the shadow Alice: on a state storing `n` and `κ = rescale m n`,
`shadowAliceStep` computes the parameters of `shadowParams P m C_N n` and runs its phase-2 branch
as `shadowAlicePhaseTwoReplayStep`. -/
private theorem alicePhase2_decode
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n α : ℕ}
    {a' : Fin (P.coinsA (rescale m n)) → Bool} {h masksFlat : List Bool}
    (hh : h.length = P.coinsA (rescale m n) ^ 2)
    (s : ShadowState) (hn : s.nBin = n) (hκ : s.κ = rescale m n) (ev : Option Bool) :
    shadowAliceStep P D_P C_P
        (sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
          masksFlat, (s, ev)) =
      (let sp := shadowParams P m C_N n
      let fin : List Bool → PartyAct := fun k =>
        .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
          List.replicate (n - sp.ℓ + d) false)
      let s₁ := if s.phase = 0 ∧ sp.M ≤ s.ctr then { s with phase := 1, ctr := 0 } else s
      let s₂ := if s₁.phase = 1 ∧ sp.padPairs ≤ s₁.ctr then
        { s₁ with phase := 2, ctr := 0 } else s₁
      if s₂.phase = 0 then
        ({ s₂ with ctr := s₂.ctr + 1 }, .send (s₂.ownBlock.getD s₂.ctr false))
      else if s₂.phase = 1 then
        ({ s₂ with ctr := s₂.ctr + 1 }, .send false)
      else if s₂.phase = 2 then
        shadowAlicePhaseTwoReplayStep sp.msgL sp.padBit
          (sp.κ ^ D_P + C_P)
          (P.alice.toPartyStep ((sdNat sp.κ ++ List.ofFn a').map
            Turing.MultiTapeTM.Universal.eBit) (sp.κ ^ D_P + C_P)) fin s₂ ev
      else
        (s₂, fin (s₂.innerOut.getD []))) := by
  have h2 : List.drop (P.coinsA (rescale m n) ^ 2) (h ++ (List.ofFn a' ++ masksFlat)) =
      List.ofFn a' ++ masksFlat := List.drop_left' hh
  have h3 : List.drop (P.coinsA (rescale m n) ^ 2 + P.coinsA (rescale m n))
      (h ++ (List.ofFn a' ++ masksFlat)) = masksFlat := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, List.length_ofFn, hh])
  have h4 : List.take (P.coinsA (rescale m n)) (List.ofFn a' ++ masksFlat) = List.ofFn a' :=
    List.take_left' (by simp)
  obtain ⟨nB, κ, ob, mb, ph, c, ps, io⟩ := s
  simp only at hn hκ
  subst hn hκ
  simp only [shadowAliceStep, List.append_assoc, sdNat,
    decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, h2, h3, h4]
  rfl

/-- Alice's shadow party replays the inner transcript after the padding boundary, including the
optional parity bit, and reaches her first halt output. -/
private theorem aliceReplay_matches
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {α : ℕ} {h masksFlat : List Bool}
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL) :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    let sA0 : ShadowState := { A.init with ctr := sp.M }
    let sA1 : ShadowState :=
      if sp.padPairs = 0 then sA0 else { sA0 with phase := 1, ctr := sp.padPairs }
    let A₁ : PartyStep ShadowState :=
      ⟨sA1, fun s ev => shadowAliceStep P D_P C_P (wA, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let actsA := A₁.replay A₁.init
      ((none :: (oddBits π').map some) ++ List.replicate (sp.msgL + 3) none)
    aliceConsistentWith A₁ (sp.msgL + 3) π' ∧
      actsA.findSome? PartyAct.haltOut? = some
        (Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
          List.replicate (n - sp.ℓ + d) false) ∧
      (∀ ev, A₁.step A₁.init ev = A₁.step A₁.init none) := by
  intro sp wA A sA0 sA1 A₁ π' actsA
  have hh' : h.length = P.coinsA (rescale m n) ^ 2 := hh
  obtain ⟨hAn, hAκ, hAph, -, -, -⟩ :=
    stepRun_shadowParties_aliceInit_fields
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n) (α := α)
      (a' := a') (h := h) (masksFlat := masksFlat) hh'
  have hAn' : A.init.nBin = n := hAn
  have hAκ' : A.init.κ = rescale m n := hAκ
  have hAph' : A.init.phase = 0 := hAph
  let L := sp.msgL
  let pb := sp.padBit
  let T := sp.κ ^ D_P + C_P
  let xA := (sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit
  let xB := (sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit
  let PA := P.alice.toPartyStep xA T
  let PB := P.bob.toPartyStep xB T
  let fin : List Bool → PartyAct := fun k =>
    .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
      List.replicate (n - sp.ℓ + d) false)
  let X := (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
  let Y := (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
  have hinner' : stepRun PA PB (4 * T + 4) = some (π, X, Y) := hinner
  have hπL : π.length = L := hπ
  have hpb1 : pb < 2 := Nat.mod_lt _ (by norm_num)
  have hπ'len : π'.length = L + pb := by
    simp only [π', List.length_append, List.length_replicate, hπL]
    rfl
  -- the inner Alice
  have hboth := (toPartyStep_consistent_iff P.alice xA P.bob xB T π).1
    ⟨X, Y, by rw [jointRunFor_eq_stepRun]; exact hinner'⟩
  have hconsA : aliceConsistentWith PA T π := hboth.1
  let Ein : List (Option Bool) := none :: (oddBits π).map some
  let actsIn := PA.replay PA.init (Ein ++ List.replicate T none)
  have hEinLen : Ein.length = L / 2 + 1 := by
    simp only [Ein, List.length_cons, List.length_map, length_oddBits, hπL]
  have hXfind : actsIn.findSome? PartyAct.haltOut? = some X := by
    have hrun : stepRun PA PB (4 * T + 4) = some (π,
        (PA.replay PA.init ((none :: (oddBits π).map some) ++ List.replicate T none)).findSome?
          PartyAct.haltOut? |>.getD [],
        (PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none)).findSome?
          PartyAct.haltOut? |>.getD []) :=
      stepRun_of_consistent PA PB (boundA := T) (boundB := T) (fuel := 4 * T + 4)
        (by omega) hboth.1 hboth.2
    obtain ⟨k, -, out, hkout, hpre⟩ := hconsA.2.2
    have hf := findSome_eq_halt
      hkout hpre
    rw [hinner', hf] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq, Option.getD_some] at hrun
    change (PA.replay PA.init ((none :: (oddBits π).map some) ++ List.replicate T none)).findSome?
      PartyAct.haltOut? = some X
    rw [hf, hrun.2.1]
  -- the inner sends
  have hInSend : ∀ j, 2 * j < L →
      PA.step (PA.replayState PA.init (Ein.take j)) (Ein.getD j none) =
        (PA.replayState PA.init (Ein.take (j + 1)), .send (π.getD (2 * j) false)) := by
    intro j hj
    have hjE : j < Ein.length := by omega
    have h1 := hconsA.1 j (by omega)
    have h2 := replay_getElem PA PA.init
      (Ein ++ List.replicate T none) j (by simp; omega)
    have htake : (Ein ++ List.replicate T none).take j = Ein.take j :=
      List.take_append_of_le_length (by omega)
    have hget : (Ein ++ List.replicate T none).getD j none = Ein.getD j none := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hjE]
    rw [htake, hget] at h2
    have h1' : (PA.replay PA.init ((none :: (oddBits π).map some) ++
        List.replicate T none))[j]? = some (.send (π.getD (2 * j) false)) := by
      rw [h1, List.getD_eq_getElem _ _ (by omega)]
    have hact : (PA.step (PA.replayState PA.init (Ein.take j)) (Ein.getD j none)).2 =
        .send (π.getD (2 * j) false) := by
      have := h2.symm.trans h1'
      simpa using this
    rw [replayState_take_succ PA
      PA.init Ein j hjE]
    exact Prod.ext rfl hact
  -- decoded steps of the shadow Alice
  have h10 : (1 : ℕ) = 0 ↔ False := by decide
  have h11 : (1 : ℕ) = 1 ↔ True := by decide
  have h20 : (2 : ℕ) = 0 ↔ False := by decide
  have h21 : (2 : ℕ) = 1 ↔ False := by decide
  have h22 : (2 : ℕ) = 2 ↔ True := by decide
  have h30 : (3 : ℕ) = 0 ↔ False := by decide
  have h31 : (3 : ℕ) = 1 ↔ False := by decide
  have h32 : (3 : ℕ) = 2 ↔ False := by decide
  have hD2 : ∀ s : ShadowState, s.nBin = n → s.κ = rescale m n → s.phase = 2 → ∀ ev,
      A₁.step s ev =
        shadowAlicePhaseTwoReplayStep L pb T PA fin s ev := by
    intro s hn hκ hph ev
    change shadowAliceStep P D_P C_P (wA, (s, ev)) = _
    rw [alicePhase2_decode hh' s hn hκ ev]
    simp only [hph, h20, h21, false_and, ↓reduceIte]
    rfl
  have hD3 : ∀ s : ShadowState, s.nBin = n → s.κ = rescale m n → s.phase = 3 → ∀ ev,
      A₁.step s ev = (s, fin (s.innerOut.getD [])) := by
    intro s hn hκ hph ev
    change shadowAliceStep P D_P C_P (wA, (s, ev)) = _
    rw [alicePhase2_decode hh' s hn hκ ev]
    simp only [hph, h30, h31, h32, false_and, ↓reduceIte]
    rfl
  let S0 : ShadowState := { A.init with phase := 2, ctr := 0 }
  have hD1 : ∀ ev, A₁.step A₁.init ev =
      shadowAlicePhaseTwoReplayStep L pb T PA fin S0 ev := by
    intro ev
    have hn1 : sA1.nBin = n := by
      by_cases hpp : sp.padPairs = 0 <;> simp [sA1, sA0, hpp, hAn']
    have hκ1 : sA1.κ = rescale m n := by
      by_cases hpp : sp.padPairs = 0 <;> simp [sA1, sA0, hpp, hAκ']
    simp only [A₁]
    rw [alicePhase2_decode hh' sA1 hn1 hκ1 ev]
    by_cases hpp : sp.padPairs = 0
    · have hpp' : (shadowParams P m C_N n).padPairs = 0 := hpp
      simp only [sA1, sA0, sp, hpp', hAph', ↓reduceIte, le_refl, and_self, h20, h21]
      rfl
    · have hpp' : ¬ (shadowParams P m C_N n).padPairs = 0 := hpp
      simp only [sA1, sA0, sp, hpp', ↓reduceIte, le_refl, and_self, h10, h20, h21, false_and]
      rfl
  -- the trajectory
  let J := (L + 1) / 2
  let K := (L + pb + 1) / 2
  have hJdef : J = (L + 1) / 2 := rfl
  have hKdef : K = (L + pb + 1) / 2 := rfl
  let ps : ℕ → PartyState := fun j => PA.replayState PA.init (Ein.take j)
  let st : ℕ → ShadowState := fun j =>
    if j ≤ J then { A.init with phase := 2, ctr := 2 * j - 1, innerPs := ps j }
    else { A.init with phase := 3, ctr := L, innerPs := ps J, innerOut := some X }
  have hstLe : ∀ j, j ≤ J →
      st j = { A.init with phase := 2, ctr := 2 * j - 1, innerPs := ps j } := by
    intro j hj
    simp only [st, ite_eq_left hj]
  have hstGt : st (J + 1) =
      { A.init with phase := 3, ctr := L, innerPs := ps J, innerOut := some X } := by
    simp only [st, ite_eq_right (show ¬ (J + 1 ≤ J) by omega)]
  have hAinner : A.init.innerPs = PA.init := by
    have h2 : List.drop (P.coinsA (rescale m n) ^ 2) (h ++ (List.ofFn a' ++ masksFlat)) =
        List.ofFn a' ++ masksFlat := List.drop_left' hh'
    have h4 : List.take (P.coinsA (rescale m n)) (List.ofFn a' ++ masksFlat) = List.ofFn a' :=
      List.take_left' (by simp)
    simp only [A, wA, stepRun_shadowParties_aliceParty, shadowAliceInit, List.append_assoc, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, h2, h4]
    rfl
  have hst0 : st 0 = S0 := by
    rw [hstLe 0 (Nat.zero_le _)]
    simp only [S0, ps, List.take_zero, PartyStep.replayState, Nat.mul_zero, Nat.zero_sub]
    rw [hAinner]
  have hstn : ∀ j, (st j).nBin = n := by
    intro j
    by_cases hj : j ≤ J
    · simp only [hstLe j hj, hAn']
    · simp only [st, ite_eq_right hj, hAn']
  have hstκ : ∀ j, (st j).κ = rescale m n := by
    intro j
    by_cases hj : j ≤ J
    · simp only [hstLe j hj, hAκ']
    · simp only [st, ite_eq_right hj, hAκ']
  -- the events
  let E : List (Option Bool) := (none :: (oddBits π').map some) ++ List.replicate (L + 3) none
  have hElen : E.length = 1 + (L + pb) / 2 + (L + 3) := by
    simp only [E, List.length_append, List.length_cons, List.length_map, length_oddBits,
      hπ'len, List.length_replicate]
    omega
  have hEin_ev : ∀ j, 1 ≤ j → 2 * j ≤ L → Ein.getD j none = some (π.getD (2 * j - 1) false) := by
    intro j hj1 hj
    have := replay_event π [] j hj1 (by omega)
    rw [List.append_nil] at this
    exact this
  have hE_ev : ∀ j, 2 * j ≤ L → E.getD j none = Ein.getD j none := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · rw [replay_event π' _ j hj0 (by omega),
        hEin_ev j hj0 hj]
      have : π'.getD (2 * j - 1) false = π.getD (2 * j - 1) false := by
        simp only [π']
        rw [List.getD_append _ _ _ _ (by omega)]
      rw [this]
  have hEv : ∀ j, 2 * j ≤ L →
      (j = 0 ∧ Ein.getD j none = none) ∨ (1 ≤ j ∧ (Ein.getD j none).isSome = true) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · left; exact ⟨rfl, rfl⟩
    · right; refine ⟨hj0, ?_⟩; rw [hEin_ev j hj0 hj]; rfl
  -- the inner halt outputs
  have hK6 : L % 2 = 0 → (PA.replay (ps J) (Ein.getD J none :: List.replicate T none)).findSome?
      PartyAct.haltOut? = some X := by
    intro hLe
    have hJlt : J < Ein.length := by omega
    have hsplit : Ein ++ List.replicate T none =
        Ein.take J ++ (Ein.getD J none :: List.replicate T none) := by
      have hdrop : Ein.drop J = [Ein.getD J none] := by
        rw [List.drop_eq_getElem_cons hJlt, List.drop_eq_nil_of_le (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJlt]
      conv_lhs => rw [← List.take_append_drop J Ein]
      simp only [hdrop, List.append_assoc, List.singleton_append]
    have hrep : actsIn = PA.replay PA.init (Ein.take J) ++
        PA.replay (ps J) (Ein.getD J none :: List.replicate T none) := by
      change PA.replay PA.init (Ein ++ List.replicate T none) = _
      rw [hsplit, PartyStep.replay_append]
    have hpre : ∀ i, i < (PA.replay PA.init (Ein.take J)).length →
        ∃ b, (PA.replay PA.init (Ein.take J))[i]? = some (.send b) := by
      intro i hi
      have hiJ : i < J := by simp at hi; omega
      have h1 := hconsA.1 i (by omega)
      have h2 : actsIn[i]? = (PA.replay PA.init (Ein.take J))[i]? := by
        rw [hrep, List.getElem?_append_left hi]
      exact ⟨_, h2.symm.trans h1⟩
    have := findSome_append_of_sends
      (l₂ := PA.replay (ps J) (Ein.getD J none :: List.replicate T none)) hpre
    rw [← hrep, hXfind] at this
    exact this.symm
  have hK7 : L % 2 = 1 → (PA.replay (ps J) (List.replicate (T + 1) none)).findSome?
      PartyAct.haltOut? = some X := by
    intro hLo
    have hJE : J = Ein.length := by omega
    have hpsJ : ps J = PA.replayState PA.init Ein := by
      change PA.replayState PA.init (Ein.take J) = _
      rw [hJE, List.take_length]
    have hrepA := PA.replay_append PA.init Ein (List.replicate (T + 1) none)
    have hrepB := PA.replay_append PA.init (Ein ++ List.replicate T none) [none]
    have hlist : Ein ++ List.replicate T none ++ [none] = Ein ++ List.replicate (T + 1) none := by
      rw [List.append_assoc, List.replicate_succ']
    rw [hlist] at hrepB
    have hfind1 : (PA.replay PA.init (Ein ++ List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut? = some X := by
      rw [hrepB, List.findSome?_append]
      change (actsIn.findSome? PartyAct.haltOut?).or _ = some X
      rw [hXfind]
      rfl
    have hpre : ∀ i, i < (PA.replay PA.init Ein).length →
        ∃ b, (PA.replay PA.init Ein)[i]? = some (.send b) := by
      intro i hi
      have hiE : i < Ein.length := by simpa using hi
      have h1 := hconsA.1 i (by omega)
      have hrepT := PA.replay_append PA.init Ein (List.replicate T none)
      have h2 : actsIn[i]? = (PA.replay PA.init Ein)[i]? := by
        change (PA.replay PA.init (Ein ++ List.replicate T none))[i]? = _
        rw [hrepT, List.getElem?_append_left hi]
      exact ⟨_, h2.symm.trans h1⟩
    have := findSome_append_of_sends
      (l₂ := PA.replay (PA.replayState PA.init Ein) (List.replicate (T + 1) none)) hpre
    rw [← hrepA, hfind1] at this
    rw [hpsJ]
    exact this.symm
  -- the steps of the shadow Alice along the trajectory
  have hSend : ∀ j, j < J →
      A₁.step (st j) (E.getD j none) = (st (j + 1), .send (π'.getD (2 * j) false)) := by
    intro j hj
    have h2j : 2 * j < L := by omega
    rw [hD2 (st j) (hstn j) (hstκ j) (by rw [hstLe j hj.le]), hE_ev j h2j.le, hstLe j hj.le,
      replayPhase2_send L pb T PA fin
        ({ A.init with phase := 2, ctr := 2 * j - 1, innerPs := ps j } : ShadowState) j
        (Ein.getD j none) (ps (j + 1)) (π.getD (2 * j) false) rfl h2j (hEv j h2j.le)
        (hInSend j h2j),
      hstLe (j + 1) (by omega)]
    have hπ' : π'.getD (2 * j) false = π.getD (2 * j) false := by
      simp only [π']
      rw [List.getD_append _ _ _ _ (by omega)]
    rw [hπ', show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  have hEndEven : L % 2 = 0 → A₁.step (st J) (E.getD J none) =
      (if pb = 1 then
        (({ A.init with phase := 3, ctr := L, innerPs := ps J, innerOut := some X } :
          ShadowState), PartyAct.send false)
      else (({ A.init with phase := 2, ctr := L, innerPs := ps J } : ShadowState), fin X)) := by
    intro hLe
    have h2J : 2 * J = L := by omega
    rw [hD2 (st J) (hstn J) (hstκ J) (by rw [hstLe J le_rfl]), hE_ev J h2J.le, hstLe J le_rfl,
      replayPhase2_even_end L pb T PA fin
        ({ A.init with phase := 2, ctr := 2 * J - 1, innerPs := ps J } : ShadowState) J
        (Ein.getD J none) rfl h2J (hEv J h2J.le)]
    have hk : ((PA.replay (ps J) (Ein.getD J none :: List.replicate T none)).findSome?
        PartyAct.haltOut? |>.getD []) = X := by
      rw [hK6 hLe]
      rfl
    simp only []
    rw [hk]
  have hEndOdd : L % 2 = 1 → (A₁.step (st J) (E.getD J none)).2 = fin X := by
    intro hLo
    have hctr : (st J).ctr = L := by
      rw [hstLe J le_rfl]
      change 2 * J - 1 = L
      omega
    rw [hD2 (st J) (hstn J) (hstκ J) (by rw [hstLe J le_rfl]),
      replayPhase2_odd_end L pb T PA fin (st J)
        _ hctr hLo]
    have hinJ : (st J).innerPs = ps J := by rw [hstLe J le_rfl]
    change fin ((PA.replay (st J).innerPs (List.replicate (T + 1) none)).findSome?
      PartyAct.haltOut? |>.getD []) = fin X
    rw [hinJ, hK7 hLo]
    rfl
  have hAll : ∀ j, j < K →
      A₁.step (st j) (E.getD j none) = (st (j + 1), .send (π'.getD (2 * j) false)) := by
    intro j hj
    by_cases hjJ : j < J
    · exact hSend j hjJ
    · have hjeq : j = J := by omega
      have hLe : L % 2 = 0 := by omega
      have hpb : pb = 1 := by omega
      subst hjeq
      rw [hEndEven hLe, ite_eq_left hpb, hstGt]
      have hπ'L : π'.getD (2 * J) false = false := by
        simp only [π']
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp
      rw [hπ'L]
  have hHalt : (A₁.step (st K) (E.getD K none)).2 = fin X := by
    by_cases hLe : L % 2 = 0
    · by_cases hpb : pb = 1
      · have hK : K = J + 1 := by omega
        rw [hK, hD3 (st (J + 1)) (hstn _) (hstκ _) (by rw [hstGt]), hstGt]
        rfl
      · have hK : K = J := by omega
        rw [hK, hEndEven hLe, ite_eq_right hpb]
    · have hK : K = J := by omega
      rw [hK]
      exact hEndOdd (by omega)
  -- the replay of the shadow Alice
  have hKE : K < E.length := by omega
  have hrunS := replay_run_states A₁ st E K hKE.le
    (fun j hj => by rw [hAll j hj])
  have hacts : ∀ j, j < K →
      (A₁.replay (st 0) E)[j]? = some (.send (π'.getD (2 * j) false)) := by
    intro j hj
    rw [replay_getElem A₁ (st 0) E j
      (by omega), hrunS j hj.le, hAll j hj]
  have hactK : (A₁.replay (st 0) E)[K]? = some (fin X) := by
    rw [replay_getElem A₁ (st 0) E K
      hKE, hrunS K le_rfl, ← hHalt]
  have hfirst : ∀ ev, A₁.step A₁.init ev = A₁.step (st 0) ev := by
    intro ev
    rw [hD1 ev, hD2 (st 0) (hstn 0) (hstκ 0) (by rw [hst0]), hst0]
  have hreplay0 : A₁.replay A₁.init E = A₁.replay (st 0) E := by
    change A₁.replay A₁.init (none :: ((oddBits π').map some ++ List.replicate (L + 3) none)) =
      A₁.replay (st 0) (none :: ((oddBits π').map some ++ List.replicate (L + 3) none))
    simp only [PartyStep.replay, hfirst]
  let outA := Cslib.Crypto.glBits X (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
    List.replicate (n - sp.ℓ + d) false
  have hfindA : (A₁.replay (st 0) E).findSome? PartyAct.haltOut? = some outA :=
    findSome_eq_halt hactK
      (fun i hi => ⟨_, hacts i hi⟩)
  change aliceConsistentWith A₁ (L + 3) π' ∧
      (A₁.replay A₁.init E).findSome? PartyAct.haltOut? = some outA ∧
      (∀ ev, A₁.step A₁.init ev = A₁.step A₁.init none)
  refine ⟨?_, ?_, ?_⟩
  · unfold aliceConsistentWith
    intro acts
    have hactsE : acts = A₁.replay (st 0) E := hreplay0
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [hactsE, hacts j (by omega), List.getD_eq_getElem _ _ hj]
    · intro heven
      have hK2 : π'.length / 2 = K := by omega
      rw [hactsE, hfindA, hK2, hactK]
      rfl
    · refine ⟨K, by omega, outA, ?_, ?_⟩
      · rw [hactsE]
        exact hactK
      · intro i hi
        rw [hactsE]
        exact ⟨_, hacts i hi⟩
  · rw [hreplay0]
    exact hfindA
  · intro ev
    rw [hD1 ev, hD1 none]
    exact replayPhase2_event_irrel L pb T PA fin S0
      rfl ev

private theorem findSome_eq_bob_halt
    {acts : List PartyAct} {k : ℕ} {out : List Bool}
    (hhalt : acts[k]? = some (.halt out))
    (hprior : ∀ i < k, ∃ b, acts[i]? = some (.send b)) :
    acts.findSome? PartyAct.haltOut? = some out := by
  induction acts generalizing k with
  | nil => simp at hhalt
  | cons act acts ih =>
      cases k with
      | zero =>
          have h : act = .halt out := by simpa using hhalt
          subst act
          simp [List.findSome?_cons, PartyAct.haltOut?]
      | succ k =>
          have hfirst : ∃ b, some act = some (.send b) := by
            simpa using hprior 0 (by omega)
          obtain ⟨b, hb⟩ := hfirst
          have hact : act = .send b := by simpa using hb
          have htailHalt : acts[k]? = some (.halt out) := by simpa using hhalt
          have htailSend : ∀ i < k, ∃ b, acts[i]? = some (.send b) := by
            intro i hi
            have h := hprior (i + 1) (by omega)
            simpa using h
          simpa [List.findSome?_cons, PartyAct.haltOut?, hact] using
            ih htailHalt htailSend

/-- The phase-2 state of the shadow Bob used in the replay of his post-padding run: his initial
state with the recorded masks, phase `2`, counter `c`, and inner party state `ps`. -/
private def bobReplayPhase2
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (wB masksFlat : List Bool) (c : ℕ)
    (ps : PartyState) : ShadowState :=
  { shadowBobInit P D_P C_P wB with masksBuf := masksFlat, phase := 2, ctr := c, innerPs := ps }

/-- Decoding of Bob's shadow input `wB` for
`bobReplay_initialTransitions`: the initial state
stores `n`, `κ = rescale m n` and the inner Bob started on `sdNat κ ++ b'`, and the fields of `wB`
read by `shadowBobStep` decode to `C_N`, `d` and `g ++ b'`. -/
theorem stepRun_shadowParties_bobReplay_transitions_decode
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2) :
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    (shadowBobInit P D_P C_P wB).nBin = n ∧
    (shadowBobInit P D_P C_P wB).κ = rescale m n ∧
    (shadowBobInit P D_P C_P wB).innerPs = (P.bob.toPartyStep
      ((sdNat (rescale m n) ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit)
      (rescale m n ^ D_P + C_P)).init ∧
    List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting wB).2).1 = C_N ∧
    List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting wB).2).2).1 = d ∧
    (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting wB).2).2).2).2).2 = g ++ List.ofFn b' := by
  intro wB
  have hg' : g.length = P.coinsB (rescale m n) ^ 2 := hg
  have h2 : List.drop (P.coinsB (rescale m n) ^ 2) (g ++ List.ofFn b') = List.ofFn b' :=
    List.drop_left' hg'
  have h4 : List.take (P.coinsB (rescale m n)) (List.ofFn b') = List.ofFn b' :=
    List.take_of_length_le (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wB, shadowBobInit, sdNat, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits]
  · simp [wB, shadowBobInit, sdNat, decodeSelfDelimiting_selfDelimitingCode_append,
      Nat.foldr_bit_bits]
  · simp only [wB, shadowBobInit, sdNat, List.append_assoc,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, h2, h4]
  · simp [wB, sdNat, decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  · simp [wB, sdNat, decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits]
  · simp [wB, sdNat, decodeSelfDelimiting_selfDelimitingCode_append]

/-- The local transitions of the shadow Bob after the padding boundary follow from decoding `wB`.
(a) The
first activation from the post-padding state `sB1` acts as from phase `2`, counter `0`.  (b) At
an even counter `c` with `c + 1 < msgL`, an event `some e` is fed to the inner Bob, who sends
`b`; the counter advances by two.  (c) At an even counter `c` with `c + 1 = msgL` (so `msgL` is
odd) the event is fed and the inner replay on `some e :: none^T` gives the key `k`; Bob either
sends the parity bit and moves to phase `3` or halts with the padded GL output.  (d) At counter
`msgL` with `msgL` even, he halts with the key computed from the inner replay on `none^(T+1)`.
(e) In phase `3` he halts with the stored key. -/
private theorem bobReplay_initialTransitions
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let T := sp.κ ^ D_P + C_P
    let PB := P.bob.toPartyStep
      ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
    let S := bobReplayPhase2 P D_P C_P wB masksFlat
    let fin : List Bool → PartyAct := fun k =>
      .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false)
    (∀ ev, shadowBobStep P D_P C_P (wB, (sB1, ev)) =
      shadowBobStep P D_P C_P (wB, (S 0 PB.init, ev))) ∧
    (∀ (c : ℕ) (ps : PartyState) (e b : Bool), c % 2 = 0 → c + 1 < sp.msgL →
      (PB.step ps (some e)).2 = .send b →
      shadowBobStep P D_P C_P (wB, (S c ps, some e)) =
        (S (c + 2) (PB.step ps (some e)).1, .send b)) ∧
    (∀ (c : ℕ) (ps : PartyState) (e : Bool), c % 2 = 0 → c + 1 = sp.msgL →
      let k := ((PB.replay ps (some e :: List.replicate T none)).findSome?
        PartyAct.haltOut?).getD []
      shadowBobStep P D_P C_P (wB, (S c ps, some e)) =
        if sp.padBit = 1 then
          ({ S c ps with phase := 3, ctr := c + 1, innerOut := some k }, .send false)
        else (S (c + 1) ps, fin k)) ∧
    (∀ (c : ℕ) (ps : PartyState) (ev : Option Bool), c = sp.msgL → sp.msgL % 2 = 0 →
      let k := ((PB.replay ps (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut?).getD []
      shadowBobStep P D_P C_P (wB, (S c ps, ev)) = (S c ps, fin k)) ∧
    (∀ (c : ℕ) (ps : PartyState) (k : List Bool) (ev : Option Bool),
      shadowBobStep P D_P C_P
          (wB, ({ S c ps with phase := 3, innerOut := some k }, ev)) =
        ({ S c ps with phase := 3, innerOut := some k }, fin k)) := by
  intro sp wB B sB0 sB1 T PB S fin
  have hdec :=
    stepRun_shadowParties_bobReplay_transitions_decode
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d)
      (n := n) (β := β) (b' := b') (g := g) hg
  have hN : (shadowBobInit P D_P C_P wB).nBin = n := hdec.1
  have hκ : (shadowBobInit P D_P C_P wB).κ = rescale m n := hdec.2.1
  have hps : (shadowBobInit P D_P C_P wB).innerPs = (P.bob.toPartyStep
      ((sdNat (rescale m n) ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit)
      (rescale m n ^ D_P + C_P)).init := hdec.2.2.1
  have hCN : List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting wB).2).1 = C_N :=
    hdec.2.2.2.1
  have hd : List.foldr Nat.bit 0 (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting wB).2).2).1 = d := hdec.2.2.2.2.1
  have hrest : (decodeSelfDelimiting (decodeSelfDelimiting (decodeSelfDelimiting
      (decodeSelfDelimiting (decodeSelfDelimiting wB).2).2).2).2).2 = g ++ List.ofFn b' :=
    hdec.2.2.2.2.2
  have hph : (shadowBobInit P D_P C_P wB).phase = 0 := rfl
  have hg' : g.length = P.coinsB (rescale m n) ^ 2 := hg
  have h2 : List.drop (P.coinsB (rescale m n) ^ 2) (g ++ List.ofFn b') = List.ofFn b' :=
    List.drop_left' hg'
  have h4 : List.take (P.coinsB (rescale m n)) (List.ofFn b') = List.ofFn b' :=
    List.take_of_length_le (by simp)
  have h20 : (2:ℕ) ≠ 0 := by decide
  have h21 : (2:ℕ) ≠ 1 := by decide
  have h10 : (1:ℕ) ≠ 0 := by decide
  have h30 : (3:ℕ) ≠ 0 := by decide
  have h31 : (3:ℕ) ≠ 1 := by decide
  have h32 : (3:ℕ) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) the first activation after the padding acts as from phase `2`, counter `0`
    intro ev
    by_cases hpp : sp.padPairs = 0
    · simp only [sp, shadowParams] at hpp
      simp only [sB1, sB0, B, stepRun_shadowParties_bobParty, sp, shadowParams, PB, T, S,
        bobReplayPhase2, shadowBobStep, hN, hκ,
        hps, hCN, hd, hrest, h2, h4, hph, hpp, h20, h21, le_refl, and_self, and_true,
        false_and, ↓reduceIte]
    · simp only [sp, shadowParams] at hpp
      simp only [sB1, sB0, B, stepRun_shadowParties_bobParty, sp, shadowParams, PB, T, S,
        bobReplayPhase2, shadowBobStep, hN, hκ,
        hps, hCN, hd, hrest, h2, h4, hpp, h20, h21, h10, le_refl, and_self, and_true,
        false_and, ↓reduceIte]
  · -- (b) an even counter below `msgL - 1`: the inner Bob answers
    intro c ps e b hc hlt hsend
    simp only [sp, shadowParams] at hlt
    simp only [PB, T, sp, shadowParams] at hsend
    have hcl : c < P.msgLen (rescale m n) := by omega
    have hodd : (c + 1) % 2 = 1 := by omega
    have hc2 : c + 1 + 1 = c + 2 := rfl
    simp only [PB, T, sp, shadowParams, S,
      bobReplayPhase2, shadowBobStep, hN, hκ,
      hCN, hrest, h2, h4, h20, h21, hc, hcl, hlt, hodd, hsend, hc2, and_self,
      false_and, ↓reduceIte, decide_true, Bool.and_true, Option.isSome_some]
  · -- (c) the last message of `P` is Alice's (`msgL` odd)
    intro c ps e hc heq
    simp only [sp, shadowParams] at heq
    have hcl : c < P.msgLen (rescale m n) := by omega
    have hnlt : ¬ (c + 1 < P.msgLen (rescale m n)) := by omega
    have heqT : (c + 1 = P.msgLen (rescale m n)) = True := eq_true heq
    have hmod1 : P.msgLen (rescale m n) % 2 = 1 := by omega
    by_cases hpb : sp.padBit = 1
    · simp only [sp, shadowParams] at hpb
      simp only [PB, T, sp, shadowParams, S,
        bobReplayPhase2, shadowBobStep, hN, hκ,
        hCN, hrest, h2, h4, h20, h21, hc, hcl, hnlt, heqT, hmod1, hpb, and_self,
        false_and, ↓reduceIte, decide_true, Bool.and_true, Option.isSome_some]
    · simp only [sp, shadowParams] at hpb
      simp only [PB, T, sp, shadowParams, S, fin,
        bobReplayPhase2, shadowBobStep, hN, hκ,
        hCN, hd, hrest, h2, h4, h20, h21, hc, hcl, hnlt, heqT, hmod1, hpb, and_self,
        false_and, ↓reduceIte, decide_true, Bool.and_true, Option.isSome_some]
  · -- (d) the counter is `msgL` with `msgL` even: Bob finishes his inner run alone
    intro c ps ev hc hmod
    simp only [sp, shadowParams] at hc hmod
    subst hc
    have hmod1 : ¬ (P.msgLen (rescale m n) % 2 = 1) := by omega
    simp only [PB, T, sp, shadowParams, S, fin,
      bobReplayPhase2, shadowBobStep, hN, hκ,
      hCN, hd, hrest, h2, h4, h20, h21, hmod1, lt_self_iff_false, and_self,
      false_and, and_false, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
  · -- (e) phase `3`: halt with the stored key
    intro c ps k ev
    simp only [sp, shadowParams, S, fin,
      bobReplayPhase2, shadowBobStep, hN, hκ,
      hCN, hd, h30, h31, h32, false_and, ↓reduceIte, Option.getD_some]

/-- Facts about the inner Bob of `P` follow from the inner run `hinner`. Replayed alone on Alice's
bits of `π` followed by `T` empty events, he sends `π[2j+1]` at activation `j`, halts after only
sends at some activation `k ≤ T` with the output `o.2.2`, and, if `|π|` is odd, halts exactly at
activation `|π| / 2`. -/
private theorem bob_inner_replay
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2)) :
    let sp := shadowParams P m C_N n
    let T := sp.κ ^ D_P + C_P
    let PB := P.bob.toPartyStep
      ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
    let o := P.outcome sp.κ (List.ofFn a') (List.ofFn b')
    let acts := PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none)
    (∀ (j : ℕ) (hj : 2 * j + 1 < π.length), acts[j]? = some (.send π[2 * j + 1])) ∧
    (π.length % 2 = 1 → acts[π.length / 2]? = some (.halt o.2.2)) ∧
    ∃ k ≤ T, acts[k]? = some (.halt o.2.2) ∧ ∀ i < k, ∃ b, acts[i]? = some (.send b) := by
  let sp := shadowParams P m C_N n
  let T := sp.κ ^ D_P + C_P
  let xA := (sdNat sp.κ ++ List.ofFn a').map Turing.MultiTapeTM.Universal.eBit
  let xB := (sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit
  let o := P.outcome sp.κ (List.ofFn a') (List.ofFn b')
  let PA := P.alice.toPartyStep xA T
  let PB := P.bob.toPartyStep xB T
  let acts := PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none)
  have hrun : stepRun PA PB (4 * T + 4) = some (π, o.2.1, o.2.2) := by
    simpa [sp, T, xA, xB, o, PA, PB] using hinner
  have hjoint : jointRunFor P.alice xA P.bob xB T = some (π, o.2.1, o.2.2) := by
    rw [jointRunFor_eq_stepRun]
    exact hrun
  have hconsistent := (toPartyStep_consistent_iff P.alice xA P.bob xB T π).mp
    ⟨o.2.1, o.2.2, hjoint⟩
  have hB : bobConsistentWith PB T π := by
    simpa [PB] using hconsistent.2
  change
    (∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      acts[j]? = some (.send π[2 * j + 1])) ∧
    (π.length % 2 = 1 →
      acts[π.length / 2]? = some (.halt (acts.findSome? PartyAct.haltOut? |>.getD []))) ∧
    ∃ k ≤ T, ∃ out, acts[k]? = some (.halt out) ∧
      ∀ i < k, ∃ b, acts[i]? = some (.send b) at hB
  rcases hB with ⟨hsend, _, ⟨k, hk, out, hhalt, hprior⟩⟩
  let evs := (evenBits π).map some
  let actsLong := PB.replay PB.init (evs ++ List.replicate (4 * T + 4) none)
  have htrace := stepRun_trace hrun (4 * T + 4) (by omega)
  have hfindLong : actsLong.findSome? (fun a => match a with
      | .halt result => some result
      | _ => none) = some o.2.2 := by
    change (PB.replay PB.init (((evenBits π).map some) ++
      List.replicate (4 * T + 4) none)).findSome? (fun a => match a with
        | .halt result => some result
        | _ => none) = some o.2.2
    exact htrace.2.2.2
  have hpad : List.replicate (4 * T + 4) (none : Option Bool) =
      List.replicate T none ++ List.replicate (3 * T + 4) none := by
    rw [show 4 * T + 4 = T + (3 * T + 4) by omega, List.replicate_add]
  have hevents : evs ++ List.replicate (4 * T + 4) none =
      (evs ++ List.replicate T none) ++ List.replicate (3 * T + 4) none := by
    calc
      evs ++ List.replicate (4 * T + 4) none =
          evs ++ (List.replicate T none ++ List.replicate (3 * T + 4) none) := by rw [hpad]
      _ = (evs ++ List.replicate T none) ++ List.replicate (3 * T + 4) none :=
        (List.append_assoc ..).symm
  have hlong : actsLong = acts ++
      PB.replay (PB.replayState PB.init (evs ++ List.replicate T none))
        (List.replicate (3 * T + 4) none) := by
    change PB.replay PB.init (evs ++ List.replicate (4 * T + 4) none) = _
    rw [hevents, PB.replay_append]
  have hfindShort : acts.findSome? (fun a => match a with
      | .halt result => some result
      | _ => none) = some out := by
    have hfindAux {l : List PartyAct} {j : ℕ} {z : List Bool}
        (hh : l[j]? = some (.halt z))
        (hp : ∀ i < j, ∃ b, l[i]? = some (.send b)) :
        l.findSome? (fun a => match a with
          | .halt result => some result
          | _ => none) = some z := by
      induction l generalizing j with
      | nil => simp at hh
      | cons act tail ih =>
        cases j with
        | zero =>
            have h : act = .halt z := by simpa using hh
            subst act
            rfl
        | succ j =>
            obtain ⟨b, hb⟩ := hp 0 (by omega)
            have ha : act = .send b := by simpa using hb
            have hh' : tail[j]? = some (.halt z) := by simpa using hh
            have hp' : ∀ i < j, ∃ b, tail[i]? = some (.send b) := by
              intro i hi
              obtain ⟨b, hb⟩ := hp (i + 1) (by omega)
              exact ⟨b, by simpa using hb⟩
            simpa [ha] using ih hh' hp'
    exact hfindAux hhalt hprior
  have hfindLongOut : actsLong.findSome? (fun a => match a with
      | .halt result => some result
      | _ => none) = some out := by
    rw [hlong, List.findSome?_append, hfindShort]
    simp
  have hout : out = o.2.2 := Option.some.inj (hfindLongOut.symm.trans hfindLong)
  have hrawLen : evs.length = (π.length + 1) / 2 := by
    simp [evs, length_evenBits]
  have hshortRaw : acts = PB.replay PB.init evs ++
      PB.replay (PB.replayState PB.init evs) (List.replicate T none) := by
    change PB.replay PB.init (evs ++ List.replicate T none) = _
    exact PB.replay_append PB.init evs (List.replicate T none)
  have hoddExact : π.length % 2 = 1 → acts[π.length / 2]? = some (.halt o.2.2) := by
    intro hoddπ
    have hfirst := (stepRun_firstHalt hrun).2 hoddπ
    have hfirst' : (PB.replay PB.init evs)[π.length / 2]? = some (.halt o.2.2) := by
      simpa [PB, evs] using hfirst
    have hrawIndex : π.length / 2 < (PB.replay PB.init evs).length := by
      rw [PartyStep.length_replay, hrawLen]
      omega
    rw [hshortRaw, List.getElem?_append_left hrawIndex]
    exact hfirst'
  change
    (∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      acts[j]? = some (.send π[2 * j + 1])) ∧
    (π.length % 2 = 1 → acts[π.length / 2]? = some (.halt o.2.2)) ∧
    ∃ k' ≤ T, acts[k']? = some (.halt o.2.2) ∧
      ∀ i < k', ∃ b, acts[i]? = some (.send b)
  refine ⟨hsend, hoddExact, k, hk, ?_, hprior⟩
  · simpa [hout] using hhalt

private theorem bobReplayState_append_cons
    {σ : Type} (P : PartyStep σ) (s : σ) (l : List (Option Bool)) (x : Option Bool) :
    P.replayState s (l ++ [x]) = (P.step (P.replayState s l) x).1 := by
  induction l generalizing s with
  | nil => simp [PartyStep.replayState]
  | cons ev evs ih =>
      simp only [List.cons_append, PartyStep.replayState]
      exact ih _

private theorem bobReplay_getElem_cons
    {σ : Type} (P : PartyStep σ) (s : σ) (l₁ l₂ : List (Option Bool)) (x : Option Bool) :
    (P.replay s (l₁ ++ x :: l₂))[l₁.length]? = some (P.step (P.replayState s l₁) x).2 := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons ev evs ih =>
      simp only [List.cons_append, PartyStep.replay, PartyStep.replayState, List.length_cons,
        List.getElem?_cons_succ]
      exact ih _

private theorem evenBits_take_prefix
    (π r : List Bool) (j : ℕ) (hj : 2 * j ≤ π.length) :
    (evenBits (π ++ r)).take j = (evenBits π).take j := by
  apply List.ext_getElem
  · simp only [List.length_take, length_evenBits, List.length_append]
    omega
  · intro i h1 h2
    have hi : i < j := by
      simp only [List.length_take] at h2
      omega
    have hi2 : 2 * i < π.length := by omega
    simp only [List.getElem_take]
    rw [getElem_evenBits _ _ (by simp; omega), getElem_evenBits _ _ hi2,
      List.getElem_append_left]

/-- Before the boundary, the post-padding Bob state agrees with the
phase-2 state and the inner Bob replay state. -/
private theorem bobReplay_state
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let T := sp.κ ^ D_P + C_P
    let PB := P.bob.toPartyStep
      ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
    let S := bobReplayPhase2 P D_P C_P wB masksFlat
    let B₁ : PartyStep ShadowState :=
      ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let evπ : List (Option Bool) := (evenBits π).map some ++ List.replicate T none
    let evB : List (Option Bool) := (evenBits π').map some ++ List.replicate (sp.msgL + 3) none
    ∀ (j : ℕ), 1 ≤ j → j ≤ sp.msgL / 2 →
      B₁.replayState B₁.init (evB.take j) =
        S (2 * j) (PB.replayState PB.init (evπ.take j)) := by
  intro sp wB B sB0 sB1 T PB S B₁ π' evπ evB
  have hT := bobReplay_initialTransitions
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (b' := b') (β := β) (g := g) (masksFlat := masksFlat) hg
  have hI := bob_inner_replay
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (n := n)
    (π := π) (a' := a') (b' := b') hinner
  obtain ⟨ha, hb, -, -, -⟩ := hT
  obtain ⟨hsend, -, -⟩ := hI
  have hsp : sp.msgL = (shadowParams P m C_N n).msgL := rfl
  have hπ' : π.length = sp.msgL := hπ
  let E : List (Option Bool) := (evenBits π).map some
  have hElen : E.length = (π.length + 1) / 2 := by simp [E]
  -- both event lists agree with `E` on the first `j ≤ msgL / 2` events
  have hevπ : ∀ j, j ≤ sp.msgL / 2 → evπ.take j = E.take j := by
    intro j hj
    exact List.take_append_of_le_length (by rw [hElen]; omega)
  have hevB : ∀ j, j ≤ sp.msgL / 2 → evB.take j = E.take j := by
    intro j hj
    have hlen : j ≤ ((evenBits π').map some).length := by
      simp only [List.length_map, length_evenBits, π', List.length_append, List.length_replicate]
      omega
    change (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none).take j = E.take j
    rw [List.take_append_of_le_length hlen, ← List.map_take, ← List.map_take]
    congr 1
    exact evenBits_take_prefix
      π _ j (by omega)
  -- the inner replay state after the first `i` events
  let ps : ℕ → PartyState := fun i => PB.replayState PB.init (E.take i)
  have hsplit1 : ∀ i (hi : i < (evenBits π).length),
      E.take (i + 1) = E.take i ++ [some (evenBits π)[i]] := by
    intro i hi
    have hiE : i < E.length := by simpa [E] using hi
    rw [List.take_add_one, List.getElem?_eq_getElem hiE]
    simp [E]
  have hpsSucc : ∀ i (hi : i < (evenBits π).length),
      ps (i + 1) = (PB.step (ps i) (some (evenBits π)[i])).1 := by
    intro i hi
    change PB.replayState PB.init (E.take (i + 1)) = _
    rw [hsplit1 i hi,
      bobReplayState_append_cons]
  -- the inner Bob sends `π[2 i + 1]` at activation `i`
  have hK : ∀ i (hi : i < (evenBits π).length) (hlt : 2 * i + 1 < sp.msgL),
      (PB.step (ps i) (some (evenBits π)[i])).2 = .send π[2 * i + 1] := by
    intro i hi hlt
    have hiE : i < E.length := by simpa [E] using hi
    have h := hsend i (by omega)
    have hsplit : E ++ List.replicate T none =
        E.take i ++ (some (evenBits π)[i] :: (E.drop (i + 1) ++ List.replicate T none)) := by
      conv_lhs => rw [← List.take_append_drop (i + 1) E, hsplit1 i hi]
      simp
    have hlen : (E.take i).length = i := by
      rw [List.length_take]; omega
    have h' := bobReplay_getElem_cons
      PB PB.init (E.take i) (E.drop (i + 1) ++ List.replicate T none) (some (evenBits π)[i])
    rw [← hsplit, hlen] at h'
    change (PB.replay PB.init (E ++ List.replicate T none))[i]? = _ at h'
    rw [h] at h'
    exact (Option.some.inj h').symm
  -- one step of the post-padding Bob from a state acting as `S (2 i) (ps i)`
  have hnext : ∀ i (hi : i < (evenBits π).length), i < sp.msgL / 2 → ∀ st : ShadowState,
      (∀ ev, shadowBobStep P D_P C_P (wB, (st, ev)) =
        shadowBobStep P D_P C_P (wB, (S (2 * i) (ps i), ev))) →
      (shadowBobStep P D_P C_P (wB, (st, some (evenBits π)[i]))).1 =
        S (2 * (i + 1)) (ps (i + 1)) := by
    intro i hi hlt st hst
    rw [hst, hpsSucc i hi]
    have := hb (2 * i) (ps i) ((evenBits π)[i]) π[2 * i + 1] (by omega) (by omega)
      (hK i hi (by omega))
    rw [this]
    have h22 : 2 * i + 2 = 2 * (i + 1) := by ring
    rw [h22]
  have hstate : ∀ i (hi : i < (evenBits π).length),
      B₁.replayState B₁.init (E.take (i + 1)) =
      (shadowBobStep P D_P C_P (wB, (B₁.replayState B₁.init (E.take i),
        some (evenBits π)[i]))).1 := by
    intro i hi
    rw [hsplit1 i hi,
      bobReplayState_append_cons]
  intro j hj1 hjle
  rw [hevB j hjle, hevπ j hjle]
  change B₁.replayState B₁.init (E.take j) = S (2 * j) (ps j)
  induction j, hj1 using Nat.le_induction with
  | base =>
      have hi : 0 < (evenBits π).length := by simp only [length_evenBits]; omega
      rw [hstate 0 hi]
      exact hnext 0 hi (by omega) _ (by
        intro ev
        exact ha ev)
  | succ j hj ih =>
      have hi : j < (evenBits π).length := by simp only [length_evenBits]; omega
      rw [hstate j hi]
      have ih' := ih (by omega)
      rw [ih']
      exact hnext j hi (by omega) _ (fun ev => rfl)

/-- The local replay transitions and inner Bob send facts identify every inner-transcript
Bob send. -/
private theorem bobReplay_sends
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL)
    (hstate :
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B := stepRun_shadowParties_bobParty P D_P C_P wB
      let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
      let sB1 : ShadowState :=
        if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
      let T := sp.κ ^ D_P + C_P
      let PB := P.bob.toPartyStep
        ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
      let S := bobReplayPhase2 P D_P C_P wB masksFlat
      let B₁ : PartyStep ShadowState :=
        ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let π' := π ++ List.replicate sp.padBit false
      let evπ : List (Option Bool) := (evenBits π).map some ++ List.replicate T none
      let evB : List (Option Bool) := (evenBits π').map some ++ List.replicate (sp.msgL + 3) none
      ∀ (j : ℕ), 1 ≤ j → j ≤ sp.msgL / 2 →
        B₁.replayState B₁.init (evB.take j) =
          S (2 * j) (PB.replayState PB.init (evπ.take j))) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let B₁ : PartyStep ShadowState :=
      ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let actsB := B₁.replay B₁.init
      (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)
    (∀ (j : ℕ) (hj : 2 * j + 1 < π'.length),
      actsB[j]? = some (.send π'[2 * j + 1])) := by
  intro sp wB B sB0 sB1 B₁ π' actsB
  have hT := bobReplay_initialTransitions
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (b' := b') (β := β) (g := g) (masksFlat := masksFlat) hg
  have hI := bob_inner_replay
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (n := n)
    (π := π) (a' := a') (b' := b') hinner
  obtain ⟨ha, hb, hc, -, -⟩ := hT
  obtain ⟨hsend, -, -⟩ := hI
  let T := sp.κ ^ D_P + C_P
  let PB := P.bob.toPartyStep
    ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
  let S := bobReplayPhase2 P D_P C_P wB masksFlat
  let evπ : List (Option Bool) := (evenBits π).map some ++ List.replicate T none
  let evB : List (Option Bool) := (evenBits π').map some ++ List.replicate (sp.msgL + 3) none
  have hstate' : ∀ (j : ℕ), 1 ≤ j → j ≤ sp.msgL / 2 →
      B₁.replayState B₁.init (evB.take j) =
        S (2 * j) (PB.replayState PB.init (evπ.take j)) := hstate
  -- arithmetic facts, all stated with the atoms `sp.msgL` and `sp.padBit`
  have hπ' : π.length = sp.msgL := hπ
  have hpad : sp.padBit ≤ 1 := by
    simp only [sp, shadowParams]
    omega
  have hπ'len : π'.length = sp.msgL + sp.padBit := by
    change (π ++ List.replicate sp.padBit false).length = sp.msgL + sp.padBit
    rw [List.length_append, List.length_replicate, hπ']
  intro j hj
  have hjπ : 2 * j < π.length := by omega
  have hjπ' : 2 * j < π'.length := by omega
  have hjE : j < (evenBits π).length := by rw [length_evenBits]; omega
  have hjE' : j < (evenBits π').length := by rw [length_evenBits]; omega
  have hjB : j < evB.length := by
    change j < (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none).length
    rw [List.length_append, List.length_map]
    omega
  have hjπev : j < evπ.length := by
    change j < (((evenBits π).map some) ++ List.replicate T none).length
    rw [List.length_append, List.length_map]
    omega
  -- the activation `j` of the post-padding Bob
  have hrep := replay_getElem
    B₁ B₁.init evB j hjB
  change actsB[j]? = some ((shadowBobStep P D_P C_P
    (wB, (B₁.replayState B₁.init (evB.take j), evB.getD j none))).2) at hrep
  -- the event of the post-padding Bob is Alice's bit `π'[2 j]`
  have hev : evB.getD j none = some π'[2 * j] := by
    have hl : j < ((evenBits π').map some).length := by rw [List.length_map]; exact hjE'
    change (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none).getD j none = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_map,
      List.getElem?_eq_getElem hjE', getElem_evenBits π' j hjπ']
    rfl
  -- the event of the inner Bob is Alice's bit `π[2 j]`
  have hev2 : evπ.getD j none = some π[2 * j] := by
    have hl : j < ((evenBits π).map some).length := by rw [List.length_map]; exact hjE
    change (((evenBits π).map some) ++ List.replicate T none).getD j none = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_map,
      List.getElem?_eq_getElem hjE, getElem_evenBits π j hjπ]
    rfl
  have hπe : π'[2 * j] = π[2 * j] := by
    change (π ++ List.replicate sp.padBit false)[2 * j] = π[2 * j]
    rw [List.getElem_append_left hjπ]
  -- the state before activation `j` acts as the phase-2 state `S (2 j) ps_j`
  have hact : ∀ ev, shadowBobStep P D_P C_P
      (wB, (B₁.replayState B₁.init (evB.take j), ev)) =
      shadowBobStep P D_P C_P
        (wB, (S (2 * j) (PB.replayState PB.init (evπ.take j)), ev)) := by
    intro ev
    by_cases hj0 : j = 0
    · subst hj0
      exact ha ev
    · rw [hstate' j (by omega) (by omega)]
  rw [hrep, hev, hact]
  by_cases hlt : 2 * j + 1 < sp.msgL
  · -- an inner Bob send: transition (b)
    have hj1 : 2 * j + 1 < π.length := by omega
    have h1 := hsend j hj1
    have h2 := replay_getElem
      PB PB.init evπ j hjπev
    rw [hev2] at h2
    change (PB.replay PB.init evπ)[j]? = _ at h1
    rw [h1] at h2
    have h3 : (PB.step (PB.replayState PB.init (evπ.take j)) (some π[2 * j])).2 =
        .send (π[2 * j + 1]'hj1) := (Option.some.inj h2).symm
    have h4 : shadowBobStep P D_P C_P
        (wB, (S (2 * j) (PB.replayState PB.init (evπ.take j)), some π[2 * j])) =
        (S (2 * j + 2) (PB.step (PB.replayState PB.init (evπ.take j)) (some π[2 * j])).1,
          .send (π[2 * j + 1]'hj1)) :=
      hb (2 * j) (PB.replayState PB.init (evπ.take j)) π[2 * j] (π[2 * j + 1]'hj1)
        (by omega) hlt h3
    have hπe1 : π'[2 * j + 1] = π[2 * j + 1]'hj1 := by
      change (π ++ List.replicate sp.padBit false)[2 * j + 1] = π[2 * j + 1]
      rw [List.getElem_append_left hj1]
    rw [hπe, h4, hπe1]
  · -- the parity bit after the last message of `P`: transition (c)
    have hpb : sp.padBit = 1 := by omega
    have hmsg : 2 * j + 1 = sp.msgL := by omega
    have h4 := hc (2 * j) (PB.replayState PB.init (evπ.take j)) π'[2 * j] (by omega) hmsg
    have h5 : (shadowBobStep P D_P C_P
        (wB, (S (2 * j) (PB.replayState PB.init (evπ.take j)), some π'[2 * j]))).2 =
        .send false := by
      have h6 := congrArg Prod.snd h4
      have hpb' : (shadowParams P m C_N n).padBit = 1 := hpb
      rw [h6, ite_eq_left hpb']
    have hfalse : π'[2 * j + 1] = false := by
      have hle : π.length ≤ 2 * j + 1 := by omega
      change (π ++ List.replicate sp.padBit false)[2 * j + 1] = false
      rw [List.getElem_append_right hle]
      simp
    rw [h5, hfalse]

/-- The action at index `i` of a replay is the step, on the `i`-th event, from the state reached
after the first `i` events. -/
private theorem bobReplay_action
    {σ : Type} (Q : PartyStep σ) (s : σ) (l : List (Option Bool)) (i : ℕ) (x : Option Bool)
    (hx : l[i]? = some x) :
    (Q.replay s l)[i]? = some (Q.step (Q.replayState s (l.take i)) x).2 := by
  obtain ⟨hi, hxi⟩ := List.getElem?_eq_some_iff.mp hx
  have h := bobReplay_getElem_cons
    Q s (l.take i) (l.drop (i + 1)) x
  have hsplit : l.take i ++ x :: l.drop (i + 1) = l := by
    rw [← hxi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : (l.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left hi.le]
  rw [hsplit, hlen] at h
  exact h

/-- The state after `i + 1` events is one step from the state after `i` events. -/
private theorem bobReplay_takeSuccessor
    {σ : Type} (Q : PartyStep σ) (s : σ) (l : List (Option Bool)) (i : ℕ) (x : Option Bool)
    (hx : l[i]? = some x) :
    Q.replayState s (l.take (i + 1)) = (Q.step (Q.replayState s (l.take i)) x).1 := by
  rw [List.take_add_one, hx, Option.toList_some]
  exact bobReplayState_append_cons
    Q s (l.take i) x

/-- If the replay on `E ++ none^T` first halts (after only sends) at an index `k ≥ |E|`, then the
replay from the state after `E` on `none^(T+1)` first halts with the same output. -/
private theorem bobReplay_evenKey
    {τ : Type} (PB : PartyStep τ) (E : List (Option Bool)) (T k : ℕ) (out : List Bool)
    (hk : (PB.replay PB.init (E ++ List.replicate T none))[k]? = some (.halt out))
    (hprior : ∀ i < k, ∃ b,
      (PB.replay PB.init (E ++ List.replicate T none))[i]? = some (.send b))
    (hge : E.length ≤ k) :
    ((PB.replay (PB.replayState PB.init E) (List.replicate (T + 1) none)).findSome?
      PartyAct.haltOut?).getD [] = out := by
  have hsplit : PB.replay PB.init (E ++ List.replicate T none) =
      PB.replay PB.init E ++ PB.replay (PB.replayState PB.init E) (List.replicate T none) :=
    PB.replay_append _ _ _
  have hpre : (PB.replay PB.init E).length = E.length := PartyStep.length_replay _ _ _
  have hidx : ∀ i, (PB.replay PB.init (E ++ List.replicate T none))[E.length + i]? =
      (PB.replay (PB.replayState PB.init E) (List.replicate T none))[i]? := by
    intro i
    have hle : (PB.replay PB.init E).length ≤ E.length + i := by
      rw [hpre]; exact Nat.le_add_right _ _
    rw [hsplit, List.getElem?_append_right hle, hpre, Nat.add_sub_cancel_left]
  obtain ⟨r, rfl⟩ : ∃ r, k = E.length + r := ⟨k - E.length, by omega⟩
  have hR1 : (PB.replay (PB.replayState PB.init E) (List.replicate T none))[r]? =
      some (.halt out) := (hidx r).symm.trans hk
  have hR2 : ∀ i < r, ∃ b,
      (PB.replay (PB.replayState PB.init E) (List.replicate T none))[i]? = some (.send b) := by
    intro i hi
    obtain ⟨b, hb⟩ := hprior (E.length + i) (by omega)
    exact ⟨b, (hidx i).symm.trans hb⟩
  have hfind := findSome_eq_bob_halt hR1 hR2
  have hrep : PB.replay (PB.replayState PB.init E) (List.replicate (T + 1) none) =
      PB.replay (PB.replayState PB.init E) (List.replicate T none) ++
        PB.replay (PB.replayState (PB.replayState PB.init E) (List.replicate T none)) [none] := by
    rw [List.replicate_succ', PB.replay_append]
  calc ((PB.replay (PB.replayState PB.init E) (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut?).getD []
      = (((PB.replay (PB.replayState PB.init E) (List.replicate T none)).findSome?
          PartyAct.haltOut?).or
        ((PB.replay (PB.replayState (PB.replayState PB.init E) (List.replicate T none))
          [none]).findSome? PartyAct.haltOut?)).getD [] := by
        rw [hrep, List.findSome?_append]
    _ = ((some out).or
        ((PB.replay (PB.replayState (PB.replayState PB.init E) (List.replicate T none))
          [none]).findSome? PartyAct.haltOut?)).getD [] := by
        rw [hfind]
    _ = out := rfl

/-- If the first step on `x` halts with `out`, the first halt output of the replay on
`x :: none^T` is `out`. -/
private theorem bobReplay_oddKey
    {τ : Type} (PB : PartyStep τ) (s : τ) (x : Option Bool) (T : ℕ) (out : List Bool)
    (h : (PB.step s x).2 = .halt out) :
    ((PB.replay s (x :: List.replicate T none)).findSome? PartyAct.haltOut?).getD [] = out := by
  have e : PB.replay s (x :: List.replicate T none) =
      (PB.step s x).2 :: PB.replay (PB.step s x).1 (List.replicate T none) := rfl
  calc ((PB.replay s (x :: List.replicate T none)).findSome? PartyAct.haltOut?).getD []
      = ((((PB.step s x).2 :: PB.replay (PB.step s x).1 (List.replicate T none)).findSome?
          PartyAct.haltOut?)).getD [] := by rw [e]
    _ = (((PartyAct.halt out :: PB.replay (PB.step s x).1 (List.replicate T none)).findSome?
          PartyAct.haltOut?)).getD [] := by rw [h]
    _ = out := rfl

/-- The `q`-th event of `some^*(evenBits l) ++ rest` is `some l[2q]`. -/
private theorem bobReplay_evenGet
    (l : List Bool) (rest : List (Option Bool)) (q : ℕ) (b : Bool) (hl : l[2 * q]? = some b) :
    ((evenBits l).map some ++ rest)[q]? = some (some b) := by
  obtain ⟨h2, hb⟩ := List.getElem?_eq_some_iff.mp hl
  have hq : q < (evenBits l).length := by
    rw [length_evenBits]; omega
  have hq' : q < ((evenBits l).map some).length := by
    rw [List.length_map]; exact hq
  have hget : ((evenBits l).map some)[q]'hq' = some b := by
    rw [List.getElem_map, getElem_evenBits l q h2, hb]
  rw [List.getElem?_append_left hq', List.getElem?_eq_getElem hq', hget]

/-- The phase-`3` state reached from the phase-`2` state at counter `c` after the last message is
the phase-`3` version of the phase-`2` state at counter `c + 1`. -/
private theorem bobReplay_phase3Step
    (P : Cslib.Crypto.MachineProtocol) (D_P C_P : ℕ) (wB masksFlat : List Bool) (c : ℕ)
    (ps : PartyState) (k : List Bool) :
    ({ bobReplayPhase2 P D_P C_P wB masksFlat c
          ps with phase := 3, ctr := c + 1, innerOut := some k } : ShadowState) =
      { bobReplayPhase2 P D_P C_P wB masksFlat (c + 1)
          ps with phase := 3, innerOut := some k } := rfl

/-- The abstract terminal-halt argument: for a party `⟨s1, δ⟩` whose local transitions behave as
the post-padding shadow Bob (with the phase-2 states `S`, the phase-3 states `st3`, and the halt
action `fin`), and whose state before activation `j` is `S (2 j) ps_j` for `1 ≤ j ≤ L / 2`, the
action at index `|π'| / 2` of the replay is `fin out`. -/
private theorem bobReplay_abstract
    {σ τ : Type} (s1 : σ) (δ : σ → Option Bool → σ × PartyAct)
    (PB : PartyStep τ) (S : ℕ → τ → σ) (st3 : ℕ → τ → List Bool → σ)
    (fin : List Bool → PartyAct) (L padBit T : ℕ) (π out : List Bool)
    (hπ : π.length = L) (hpad : padBit < 2)
    (ha : ∀ ev, δ s1 ev = δ (S 0 PB.init) ev)
    (hc : ∀ (c : ℕ) (ps : τ) (e : Bool), c % 2 = 0 → c + 1 = L →
      let k := ((PB.replay ps (some e :: List.replicate T none)).findSome?
        PartyAct.haltOut?).getD []
      δ (S c ps) (some e) =
        if padBit = 1 then (st3 c ps k, .send false) else (S (c + 1) ps, fin k))
    (hd : ∀ (c : ℕ) (ps : τ) (ev : Option Bool), c = L → L % 2 = 0 →
      let k := ((PB.replay ps (List.replicate (T + 1) none)).findSome?
        PartyAct.haltOut?).getD []
      δ (S c ps) ev = (S c ps, fin k))
    (he : ∀ (c : ℕ) (ps : τ) (k : List Bool) (ev : Option Bool), (δ (st3 c ps k) ev).2 = fin k)
    (hsend : ∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      (PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none))[j]? =
        some (.send π[2 * j + 1]))
    (hodd : π.length % 2 = 1 →
      (PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none))[π.length / 2]? =
        some (.halt out))
    (hfirst : ∃ k ≤ T,
      (PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none))[k]? =
        some (.halt out) ∧
      ∀ i < k, ∃ b,
        (PB.replay PB.init (((evenBits π).map some) ++ List.replicate T none))[i]? =
          some (.send b))
    (hstate : ∀ (j : ℕ), 1 ≤ j → j ≤ L / 2 →
      PartyStep.replayState ⟨s1, δ⟩ s1
          ((((evenBits (π ++ List.replicate padBit false)).map some) ++
            List.replicate (L + 3) none).take j) =
        S (2 * j) (PB.replayState PB.init
          ((((evenBits π).map some) ++ List.replicate T none).take j))) :
    (PartyStep.replay ⟨s1, δ⟩ s1
        (((evenBits (π ++ List.replicate padBit false)).map some) ++
          List.replicate (L + 3) none))[(π ++ List.replicate padBit false).length / 2]? =
      some (fin out) := by
  let Q : PartyStep σ := ⟨s1, δ⟩
  let π' := π ++ List.replicate padBit false
  let E : List (Option Bool) := (evenBits π).map some
  let evπ : List (Option Bool) := E ++ List.replicate T none
  let evB : List (Option Bool) := ((evenBits π').map some) ++ List.replicate (L + 3) none
  have hstate' : ∀ (j : ℕ), 1 ≤ j → j ≤ L / 2 →
      Q.replayState s1 (evB.take j) = S (2 * j) (PB.replayState PB.init (evπ.take j)) := hstate
  have hsend' : ∀ (j : ℕ) (hj : 2 * j + 1 < π.length),
      (PB.replay PB.init evπ)[j]? = some (.send π[2 * j + 1]) := hsend
  have hodd' : π.length % 2 = 1 → (PB.replay PB.init evπ)[π.length / 2]? = some (.halt out) :=
    hodd
  have hfirst' : ∃ k ≤ T, (PB.replay PB.init evπ)[k]? = some (.halt out) ∧
      ∀ i < k, ∃ b, (PB.replay PB.init evπ)[i]? = some (.send b) := hfirst
  change (Q.replay s1 evB)[π'.length / 2]? = some (fin out)
  obtain ⟨q, hq⟩ : ∃ q, q = L / 2 := ⟨_, rfl⟩
  have hπ'len : π'.length = L + padBit := by
    simp only [π', List.length_append, List.length_replicate, hπ]
  have hlenE : E.length = (L + 1) / 2 := by
    simp only [E, List.length_map, length_evenBits, hπ]
  have hlenB : L + 3 ≤ evB.length := by
    simp only [evB, List.length_append, List.length_replicate]
    omega
  -- the state before activation `q` acts as the phase-2 state `S (2 q) ps_q`
  have hbeh : ∀ ev, Q.step (Q.replayState s1 (evB.take q)) ev =
      δ (S (2 * q) (PB.replayState PB.init (evπ.take q))) ev := by
    intro ev
    by_cases hq0 : q = 0
    · subst hq0
      simp only [List.take_zero, PartyStep.replayState, Nat.mul_zero]
      exact ha ev
    · rw [hstate' q (by omega) (by omega)]
  by_cases hL : L % 2 = 0
  · -- `L` even: the halt happens at activation `q = L / 2`, from the counter `L`
    have hidx : π'.length / 2 = q := by rw [hπ'len]; omega
    have hqlt : q < evB.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, evB[q]? = some x := ⟨evB[q], List.getElem?_eq_getElem hqlt⟩
    have hact := bobReplay_action
      Q s1 evB q x hx
    have hE : evπ.take q = E := List.take_left' (by rw [hlenE]; omega)
    obtain ⟨k, -, hkhalt, hkprior⟩ := hfirst'
    have hge : E.length ≤ k := by
      rw [hlenE]
      by_contra hlt
      have h1 := hsend' k (by omega)
      have h2 := h1.symm.trans hkhalt
      simp at h2
    have hkey := bobReplay_evenKey
      PB E T k out hkhalt hkprior hge
    have hstep : δ (S (2 * q) (PB.replayState PB.init E)) x =
        (S (2 * q) (PB.replayState PB.init E), fin out) := by
      have h := hd (2 * q) (PB.replayState PB.init E) x (by omega) hL
      have h' : δ (S (2 * q) (PB.replayState PB.init E)) x =
          (S (2 * q) (PB.replayState PB.init E),
            fin (((PB.replay (PB.replayState PB.init E) (List.replicate (T + 1) none)).findSome?
              PartyAct.haltOut?).getD [])) := h
      rw [hkey] at h'
      exact h'
    rw [hidx, hact, hbeh x, hE, hstep]
  · -- `L` odd: the inner Bob halts at activation `q = (L - 1) / 2`
    have hL1 : L % 2 = 1 := by omega
    have h2q : 2 * q + 1 = L := by omega
    have hlt : 2 * q < π.length := by omega
    have hπq : π[2 * q]? = some π[2 * q] := List.getElem?_eq_getElem hlt
    have hπ'q : π'[2 * q]? = some π[2 * q] :=
      (List.getElem?_append_left (l₂ := List.replicate padBit false) hlt).trans hπq
    have hevBq : evB[q]? = some (some π[2 * q]) :=
      bobReplay_evenGet
        π' _ q _ hπ'q
    have hevπq : evπ[q]? = some (some π[2 * q]) :=
      bobReplay_evenGet
        π _ q _ hπq
    have hhalt : (PB.step (PB.replayState PB.init (evπ.take q)) (some π[2 * q])).2 =
        .halt out := by
      have h1 := hodd' (by omega)
      rw [show π.length / 2 = q by omega] at h1
      have h2 := bobReplay_action
        PB PB.init evπ q _ hevπq
      exact Option.some.inj (h2.symm.trans h1)
    have hkey := bobReplay_oddKey
      PB (PB.replayState PB.init (evπ.take q)) (some π[2 * q]) T out hhalt
    have hstep : δ (S (2 * q) (PB.replayState PB.init (evπ.take q))) (some π[2 * q]) =
        if padBit = 1 then (st3 (2 * q) (PB.replayState PB.init (evπ.take q)) out, .send false)
        else (S (2 * q + 1) (PB.replayState PB.init (evπ.take q)), fin out) := by
      have h := hc (2 * q) (PB.replayState PB.init (evπ.take q)) π[2 * q] (by omega) h2q
      have h' : δ (S (2 * q) (PB.replayState PB.init (evπ.take q))) (some π[2 * q]) =
          if padBit = 1 then
            (st3 (2 * q) (PB.replayState PB.init (evπ.take q))
              (((PB.replay (PB.replayState PB.init (evπ.take q))
                (some π[2 * q] :: List.replicate T none)).findSome? PartyAct.haltOut?).getD []),
              .send false)
          else (S (2 * q + 1) (PB.replayState PB.init (evπ.take q)),
            fin (((PB.replay (PB.replayState PB.init (evπ.take q))
              (some π[2 * q] :: List.replicate T none)).findSome? PartyAct.haltOut?).getD [])) := h
      rw [hkey] at h'
      exact h'
    have hact := bobReplay_action
      Q s1 evB q _ hevBq
    by_cases hpb : padBit = 1
    · -- the parity bit is sent first; the halt comes at the next activation
      have hidx : π'.length / 2 = q + 1 := by rw [hπ'len]; omega
      have hlt1 : q + 1 < evB.length := by omega
      obtain ⟨x1, hx1⟩ : ∃ x, evB[q + 1]? = some x :=
        ⟨evB[q + 1], List.getElem?_eq_getElem hlt1⟩
      have hst : Q.replayState s1 (evB.take (q + 1)) =
          st3 (2 * q) (PB.replayState PB.init (evπ.take q)) out := by
        rw [bobReplay_takeSuccessor
          Q s1 evB q _ hevBq, hbeh, hstep, ite_eq_left hpb]
      have hact1 := bobReplay_action
        Q s1 evB (q + 1) x1 hx1
      rw [hidx, hact1, hst]
      exact congrArg some (he (2 * q) (PB.replayState PB.init (evπ.take q)) out x1)
    · -- no parity bit: the halt comes at activation `q`
      have hidx : π'.length / 2 = q := by rw [hπ'len]; omega
      rw [hidx, hact, hbeh, hstep, ite_eq_right hpb]

/-- At the terminal activation, the inner Bob's first halt and the odd/even boundary transition
recover the padded Goldreich--Levin output. -/
private theorem bobReplay_halts
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL)
    (hstate :
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B := stepRun_shadowParties_bobParty P D_P C_P wB
      let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
      let sB1 : ShadowState :=
        if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
      let T := sp.κ ^ D_P + C_P
      let PB := P.bob.toPartyStep
        ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
      let S := bobReplayPhase2 P D_P C_P wB masksFlat
      let B₁ : PartyStep ShadowState :=
        ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let π' := π ++ List.replicate sp.padBit false
      let evπ : List (Option Bool) := (evenBits π).map some ++ List.replicate T none
      let evB : List (Option Bool) := (evenBits π').map some ++ List.replicate (sp.msgL + 3) none
      ∀ (j : ℕ), 1 ≤ j → j ≤ sp.msgL / 2 →
        B₁.replayState B₁.init (evB.take j) =
          S (2 * j) (PB.replayState PB.init (evπ.take j))) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let B₁ : PartyStep ShadowState :=
      ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let actsB := B₁.replay B₁.init
      (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)
    actsB[π'.length / 2]? = some (.halt
      (Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
        (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false)) := by
  intro sp wB B sB0 sB1 B₁ π' actsB
  have hT := bobReplay_initialTransitions
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (b' := b') (β := β) (g := g) (masksFlat := masksFlat) hg
  have hI := bob_inner_replay
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (n := n)
    (π := π) (a' := a') (b' := b') hinner
  obtain ⟨ha, -, hc, hd, he⟩ := hT
  obtain ⟨hsend, hodd, hfirst⟩ := hI
  have hpad : sp.padBit < 2 := by
    change (n - sp.msgL) % 2 < 2
    omega
  have he' : ∀ (c : ℕ) (ps : PartyState) (k : List Bool) (ev : Option Bool),
      (shadowBobStep P D_P C_P (wB,
        ({ bobReplayPhase2 P D_P C_P wB masksFlat c
            ps with phase := 3, ctr := c + 1, innerOut := some k }, ev))).2 =
        .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
          List.replicate (n - sp.ℓ + d) false) := by
    intro c ps k ev
    exact (congrArg (fun st => (shadowBobStep P D_P C_P (wB, (st, ev))).2)
      (bobReplay_phase3Step
        P D_P C_P wB masksFlat c ps k)).trans (congrArg Prod.snd (he (c + 1) ps k ev))
  exact bobReplay_abstract
    (s1 := sB1) (δ := fun s ev => shadowBobStep P D_P C_P (wB, (s, ev)))
    (PB := P.bob.toPartyStep
      ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) (sp.κ ^ D_P + C_P))
    (S := bobReplayPhase2 P D_P C_P wB masksFlat)
    (st3 := fun c ps k =>
      { bobReplayPhase2 P D_P C_P wB masksFlat c
          ps with phase := 3, ctr := c + 1, innerOut := some k })
    (fin := fun k =>
      .halt (Cslib.Crypto.glBits k (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false))
    (L := sp.msgL) (padBit := sp.padBit) (T := sp.κ ^ D_P + C_P) (π := π)
    (out := (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2)
    hπ hpad ha hc hd he' hsend hodd hfirst hstate

/-- The phase-2 replay-state invariant, local transitions, and inner Bob facts determine
the sends and the terminal padded GL halt action. -/
private theorem bobReplay_nextState
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL)
    (hstate :
      let sp := shadowParams P m C_N n
      let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
      let B := stepRun_shadowParties_bobParty P D_P C_P wB
      let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
      let sB1 : ShadowState :=
        if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
      let T := sp.κ ^ D_P + C_P
      let PB := P.bob.toPartyStep
        ((sdNat sp.κ ++ List.ofFn b').map Turing.MultiTapeTM.Universal.eBit) T
      let S := bobReplayPhase2 P D_P C_P wB masksFlat
      let B₁ : PartyStep ShadowState :=
        ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
      let π' := π ++ List.replicate sp.padBit false
      let evπ : List (Option Bool) := (evenBits π).map some ++ List.replicate T none
      let evB : List (Option Bool) := (evenBits π').map some ++ List.replicate (sp.msgL + 3) none
      ∀ (j : ℕ), 1 ≤ j → j ≤ sp.msgL / 2 →
        B₁.replayState B₁.init (evB.take j) =
          S (2 * j) (PB.replayState PB.init (evπ.take j))) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let B₁ : PartyStep ShadowState :=
      ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let actsB := B₁.replay B₁.init
      (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)
    (∀ (j : ℕ) (hj : 2 * j + 1 < π'.length), actsB[j]? = some (.send π'[2 * j + 1])) ∧
    actsB[π'.length / 2]? = some (.halt
      (Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
        (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false)) := by
  exact ⟨
    bobReplay_sends
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (π := π) (a' := a') (b' := b') (β := β) (g := g) (masksFlat := masksFlat)
      hg hinner hπ hstate,
    bobReplay_halts
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
      (π := π) (a' := a') (b' := b') (β := β) (g := g) (masksFlat := masksFlat)
      hg hinner hπ hstate⟩

/-- The post-padding Bob replay on the inner transcript and optional parity bit follows from
the local transitions and inner Bob facts, by induction on the activation
index, the state before activation `j ≤ msgL / 2` is the phase-`2` state with counter `2 j` and
the inner Bob's replay state after the first `j` events, he sends `π'[2j+1]` at activation `j`
and he halts at activation `|π'| / 2` with the padded GL output. -/
private theorem bobReplay_run
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ} {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let B₁ : PartyStep ShadowState :=
      ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let actsB := B₁.replay B₁.init
      (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)
    (∀ (j : ℕ) (hj : 2 * j + 1 < π'.length), actsB[j]? = some (.send π'[2 * j + 1])) ∧
    actsB[π'.length / 2]? = some (.halt
      (Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
        (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false)) := by
  exact bobReplay_nextState
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N)
    (d := d) (n := n) (π := π) (a' := a') (b' := b') (β := β)
    (g := g) (masksFlat := masksFlat) hg hinner hπ
    (bobReplay_state
      (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N)
      (d := d) (n := n) (π := π) (a' := a') (b' := b') (β := β)
      (g := g) (masksFlat := masksFlat) hg hinner hπ)

/-- Bob's shadow party replays the inner transcript from the post-padding boundary and reaches
his first halt output. -/
private theorem innerPhase_bobReplay
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {β : ℕ}
    {g masksFlat : List Bool}
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL) :
    let sp := shadowParams P m C_N n
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let B₁ : PartyStep ShadowState :=
      ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
    let π' := π ++ List.replicate sp.padBit false
    let actsB := B₁.replay B₁.init
      (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)
    bobConsistentWith B₁ (sp.msgL + 3) π' ∧
      actsB.findSome? PartyAct.haltOut? = some
        (Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
          (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
          List.replicate (n - sp.ℓ + d) false) := by
  let sp := shadowParams P m C_N n
  let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
  let B := stepRun_shadowParties_bobParty P D_P C_P wB
  let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
  let sB1 : ShadowState :=
    if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
  let B₁ : PartyStep ShadowState :=
    ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
  let π' := π ++ List.replicate sp.padBit false
  let actsB := B₁.replay B₁.init
    (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)
  have hact := bobReplay_run
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (π := π) (a' := a') (b' := b') (β := β) (g := g) (masksFlat := masksFlat) hg hinner hπ
  have hmsg : ∀ (j : ℕ) (hj : 2 * j + 1 < π'.length),
      actsB[j]? = some (.send π'[2 * j + 1]) := hact.1
  have hterm := hact.2
  have hprior : ∀ i < π'.length / 2, ∃ b, actsB[i]? = some (.send b) := by
    intro i hi
    have hidx : 2 * i + 1 < π'.length := by omega
    exact ⟨π'[2 * i + 1], hmsg i hidx⟩
  have hfind := findSome_eq_bob_halt
    hterm hprior
  have hlenπ' : π'.length = sp.msgL + sp.padBit := by
    have h1 : π'.length = π.length + sp.padBit := by
      simp only [π', List.length_append, List.length_replicate]
    exact h1.trans (congrArg (· + sp.padBit) hπ)
  have hpadBit : sp.padBit ≤ 1 := by
    have : sp.padBit = (n - sp.msgL) % 2 := rfl
    omega
  refine ⟨?_, hfind⟩
  change
    (∀ (j : ℕ) (hj : 2 * j + 1 < π'.length),
      actsB[j]? = some (.send π'[2 * j + 1])) ∧
    (π'.length % 2 = 1 →
      actsB[π'.length / 2]? = some (.halt (actsB.findSome? PartyAct.haltOut? |>.getD []))) ∧
    ∃ k ≤ sp.msgL + 3, ∃ out, actsB[k]? = some (.halt out) ∧
      ∀ i < k, ∃ b, actsB[i]? = some (.send b)
  refine ⟨hmsg, ?_, ?_⟩
  · intro _
    rw [hfind]
    exact hterm
  · exact ⟨π'.length / 2, by omega, _, hterm, hprior⟩

private theorem scheduler_prefix
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) :
    ∀ (fuel : ℕ) (sA : σ) (hA : Option (List Bool)) (sB : τ)
      (hB : Option (List Bool)) (turn : Bool) (ev : Option Bool)
      (acc pre : List Bool),
      stepRunAux A B fuel sA hA sB hB turn ev (pre ++ acc) =
        (stepRunAux A B fuel sA hA sB hB turn ev acc).map
          (fun r : Triple => (pre ++ r.1, r.2.1, r.2.2)) := by
  intro fuel
  induction fuel with
  | zero => intro; simp [stepRunAux]
  | succ fuel ih =>
      intro sA hA sB hB turn ev acc pre
      cases hA with
      | some outA =>
          cases hB with
          | some outB => simp [stepRunAux]
          | none =>
              cases turn with
              | true => simp [stepRunAux]
              | false =>
                  rcases hstep : B.step sB ev with ⟨sB', act⟩
                  cases act <;> simp [stepRunAux, hstep, ih]
      | none =>
          cases hB with
          | some outB =>
              cases turn with
              | true =>
                  rcases hstep : A.step sA ev with ⟨sA', act⟩
                  cases act <;> simp [stepRunAux, hstep, ih]
              | false => simp [stepRunAux]
          | none =>
              cases turn with
              | true =>
                  rcases hstep : A.step sA ev with ⟨sA', act⟩
                  cases act <;> simp [stepRunAux, hstep, ih, List.append_assoc]
              | false =>
                  rcases hstep : B.step sB ev with ⟨sB', act⟩
                  cases act <;> simp [stepRunAux, hstep, ih, List.append_assoc]

private theorem scheduler_stepCount
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ)
    (A₀ : PartyStep σ) (B₀ : PartyStep τ)
    (hStepA : A₀.step = A.step) (hStepB : B₀.step = B.step) :
    ∀ (fuel : ℕ) (sA : σ) (hA : Option (List Bool)) (sB : τ)
      (hB : Option (List Bool)) (turn : Bool) (ev : Option Bool) (tr : List Bool),
      stepRunAux A B fuel sA hA sB hB turn ev tr =
        stepRunAux A₀ B₀ fuel sA hA sB hB turn ev tr := by
  intro fuel
  induction fuel with
  | zero => intro; simp [stepRunAux]
  | succ fuel ih =>
      intro sA hA sB hB turn ev tr
      cases hA with
      | some outA =>
          cases hB with
          | some outB => simp [stepRunAux]
          | none =>
              cases turn with
              | true => simp [stepRunAux]
              | false =>
                  rcases hstep : B.step sB ev with ⟨sB', act⟩
                  have hstep₀ : B₀.step sB ev = (sB', act) := by
                    simpa [hStepB] using hstep
                  cases act <;> simp [stepRunAux, hstep, hstep₀, ih]
      | none =>
          cases hB with
          | some outB =>
              cases turn with
              | true =>
                  rcases hstep : A.step sA ev with ⟨sA', act⟩
                  have hstep₀ : A₀.step sA ev = (sA', act) := by
                    simpa [hStepA] using hstep
                  cases act <;> simp [stepRunAux, hstep, hstep₀, ih]
              | false => simp [stepRunAux]
          | none =>
              cases turn with
              | true =>
                  rcases hstep : A.step sA ev with ⟨sA', act⟩
                  have hstep₀ : A₀.step sA ev = (sA', act) := by
                    simpa [hStepA] using hstep
                  cases act <;> simp [stepRunAux, hstep, hstep₀, ih]
              | false =>
                  rcases hstep : B.step sB ev with ⟨sB', act⟩
                  have hstep₀ : B₀.step sB ev = (sB', act) := by
                    simpa [hStepB] using hstep
                  cases act <;> simp [stepRunAux, hstep, hstep₀, ih]

private theorem scheduler_firstEvent
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ) (ev : Option Bool)
    (hFirst : A.step A.init ev = A.step A.init none) (fuel : ℕ) :
    stepRunAux A B fuel A.init none B.init none true ev [] = stepRun A B fuel := by
  cases fuel <;> simp [stepRun, stepRunAux, hFirst]

/-- A run with Alice-first initial states extends to one with an irrelevant first event and a
transcript prefix. -/
private theorem innerPhase_scheduler
    {σ τ : Type} (A : PartyStep σ) (B : PartyStep τ)
    (A₀ : PartyStep σ) (B₀ : PartyStep τ)
    {fuel : ℕ} {π tr x y : List Bool} {ev : Option Bool}
    (hStepA : A₀.step = A.step) (hStepB : B₀.step = B.step)
    (hRun : stepRun A₀ B₀ fuel = some (π, x, y))
    (hFirst : A₀.step A₀.init ev = A₀.step A₀.init none) :
    stepRunAux A B fuel A₀.init none B₀.init none true ev tr =
      some (tr ++ π, x, y) := by
  have hprefix := scheduler_prefix
    A B fuel A₀.init none B₀.init none true ev [] tr
  have hsame := scheduler_stepCount
    A B A₀ B₀ hStepA hStepB fuel A₀.init none B₀.init none true ev []
  have hevent := scheduler_firstEvent
    A₀ B₀ ev hFirst fuel
  have hprefix' : stepRunAux A B fuel A₀.init none B₀.init none true ev tr =
      (stepRunAux A B fuel A₀.init none B₀.init none true ev []).map
        (fun r : Triple => (tr ++ r.1, r.2.1, r.2.2)) := by
    simpa only [List.append_nil] using hprefix
  calc
    stepRunAux A B fuel A₀.init none B₀.init none true ev tr =
        (stepRunAux A B fuel A₀.init none B₀.init none true ev []).map
          (fun r : Triple => (tr ++ r.1, r.2.1, r.2.2)) := hprefix'
    _ = some (tr ++ π, x, y) := by
      rw [hsame, hevent, hRun]
      rfl

/-- The post-padding prefix and inner/parity suffix form `buildShadowTranscript`. -/
private theorem innerPhase_transcript
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {α β : ℕ} (hα : α ≤ (shadowParams P m C_N n).sA)
    (hβ : β ≤ (shadowParams P m C_N n).sB)
    {h g masksFlat : List Bool}
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2) :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let blockTr := interleave
      (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
      (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
    let tr := blockTr ++ List.replicate (2 * sp.padPairs) false
    buildShadowTranscript sp h
      (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
      (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π =
        tr ++ π ++ List.replicate sp.padBit false := by
  let sp := shadowParams P m C_N n
  let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
    masksFlat
  let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
  let A := stepRun_shadowParties_aliceParty P D_P C_P wA
  let B := stepRun_shadowParties_bobParty P D_P C_P wB
  let blockTr := interleave
    (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
    (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
  let tr := blockTr ++ List.replicate (2 * sp.padPairs) false
  have hα' : α ≤ P.coinsA (rescale m n) := by
    simpa [sp, shadowParams] using hα
  have hβ' : β ≤ P.coinsB (rescale m n) := by
    simpa [sp, shadowParams] using hβ
  have hlenA : h.length = sp.sA ^ 2 := by simpa [sp, shadowParams] using hh
  have hlenB : g.length = sp.sB ^ 2 := by simpa [sp, shadowParams] using hg
  have hwordA : (List.ofFn a').length = sp.sA := by simp [sp, shadowParams]
  have hAprefixLen : (h ++ List.ofFn a').length = sp.sA ^ 2 + sp.sA := by
    simp [hlenA, hwordA]
  have hArestMask :
      (h ++ (List.ofFn a' ++ masksFlat)).drop (sp.sA ^ 2 + sp.sA) = masksFlat := by
    rw [← List.append_assoc,
      List.drop_append_of_le_length (by omega : sp.sA ^ 2 + sp.sA ≤ (h ++ List.ofFn a').length),
      List.drop_eq_nil_of_le (by omega : (h ++ List.ofFn a').length ≤ sp.sA ^ 2 + sp.sA)]
    simp
  have hBrestTake : (g ++ List.ofFn b').take (sp.sB ^ 2) = g := by
    rw [List.take_append_of_le_length (by omega : sp.sB ^ 2 ≤ g.length)]
    exact List.take_of_length_le (by omega)
  have hArestDrop' : (h ++ (List.ofFn a' ++ masksFlat)).drop
      (P.coinsA (rescale m n) ^ 2) = List.ofFn a' ++ masksFlat := by
    have hlen : h.length = (P.coinsA (rescale m n)) ^ 2 := by
      simpa [sp, shadowParams] using hlenA
    rw [List.drop_append_of_le_length (by omega :
      (P.coinsA (rescale m n)) ^ 2 ≤ h.length)]
    simp [List.drop_eq_nil_of_le, hlen]
  have hArestMask' :
      (h ++ (List.ofFn a' ++ masksFlat)).drop
        (P.coinsA (rescale m n) ^ 2 + P.coinsA (rescale m n)) = masksFlat := by
    simpa [sp, shadowParams] using hArestMask
  have hBrestTake' : (g ++ List.ofFn b').take (P.coinsB (rescale m n) ^ 2) = g := by
    simpa [sp, shadowParams] using hBrestTake
  have hAblock : A.init.ownBlock =
      h ++ wpad sp.sA (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) ++ masksFlat := by
    simp [sp, shadowParams, A, stepRun_shadowParties_aliceParty, shadowAliceInit, wA, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits,
      Nat.min_eq_left hα', hlenA, hwordA, hArestDrop', hArestMask']
  have hBblock : B.init.ownBlock =
      g ++ wpad sp.sB (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) := by
    simp only [stepRun_shadowParties_bobParty, shadowBobInit, List.append_assoc, sdNat,
      decodeSelfDelimiting_selfDelimitingCode_append, Nat.foldr_bit_bits, hBrestTake',
      Nat.min_eq_left hβ', hlenB, shadowParams, List.drop_left', List.map_append, List.map_take,
      List.map_ofFn, List.append_cancel_left_eq, B, wB, sp]
    rw [List.take_of_length_le (by simp)]
  dsimp only [buildShadowTranscript, tr, blockTr]
  rw [hAblock, hBblock]

/-- From the post-padding boundary, the inner protocol trace includes the optional parity bit and
ends with both padded GL
outputs. -/
private theorem runInnerPhase
    {P : Cslib.Crypto.MachineProtocol} {D_P C_P m C_N d n : ℕ}
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    {α β : ℕ} (hα : α ≤ (shadowParams P m C_N n).sA)
    (hβ : β ≤ (shadowParams P m C_N n).sB)
    {h g masksFlat : List Bool}
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hinner :
      let xA := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn a').map
        Turing.MultiTapeTM.Universal.eBit
      let xB := (sdNat (shadowParams P m C_N n).κ ++ List.ofFn b').map
        Turing.MultiTapeTM.Universal.eBit
      let T := (shadowParams P m C_N n).κ ^ D_P + C_P
      let o := P.outcome (shadowParams P m C_N n).κ (List.ofFn a') (List.ofFn b')
      stepRun (P.alice.toPartyStep xA T) (P.bob.toPartyStep xB T) (4 * T + 4) =
        some (π, o.2.1, o.2.2))
    (hπ : π.length = (shadowParams P m C_N n).msgL) :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let A := stepRun_shadowParties_aliceParty P D_P C_P wA
    let B := stepRun_shadowParties_bobParty P D_P C_P wB
    let sA0 : ShadowState := { A.init with ctr := sp.M }
    let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
    let sA1 : ShadowState :=
      if sp.padPairs = 0 then sA0 else { sA0 with phase := 1, ctr := sp.padPairs }
    let sB1 : ShadowState :=
      if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
    let blockTr := interleave
      (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
      (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
    let tr := blockTr ++ List.replicate (2 * sp.padPairs) false
    ∀ ev : Option Bool,
      stepRunAux A B
        (2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10)
        sA1 none sB1 none true ev tr =
        some (buildShadowTranscript sp h
          (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
          (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
          Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
              (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
            List.replicate (n - sp.ℓ + d) false,
          Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
              (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
            List.replicate (n - sp.ℓ + d) false) := by
  let sp := shadowParams P m C_N n
  let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
    masksFlat
  let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
  let A := stepRun_shadowParties_aliceParty P D_P C_P wA
  let B := stepRun_shadowParties_bobParty P D_P C_P wB
  let sA0 : ShadowState := { A.init with ctr := sp.M }
  let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
  let sA1 : ShadowState :=
    if sp.padPairs = 0 then sA0 else { sA0 with phase := 1, ctr := sp.padPairs }
  let sB1 : ShadowState :=
    if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
  let blockTr := interleave
    (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
    (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
  let tr := blockTr ++ List.replicate (2 * sp.padPairs) false
  change ∀ ev : Option Bool,
    stepRunAux A B (2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10)
      sA1 none sB1 none true ev tr =
    some (buildShadowTranscript sp h
      (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
      (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
      Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
          (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false,
      Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
          (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++
        List.replicate (n - sp.ℓ + d) false)
  intro ev
  let π' := π ++ List.replicate sp.padBit false
  let A₁ : PartyStep ShadowState :=
    ⟨sA1, fun s ev => shadowAliceStep P D_P C_P (wA, (s, ev))⟩
  let B₁ : PartyStep ShadowState :=
    ⟨sB1, fun s ev => shadowBobStep P D_P C_P (wB, (s, ev))⟩
  have hAlice := aliceReplay_matches
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (π := π) (a' := a') (b' := b') (α := α) (h := h) (masksFlat := masksFlat) hh hinner hπ
  have hBob := innerPhase_bobReplay
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (π := π) (a' := a') (b' := b') (β := β) (g := g) (masksFlat := masksFlat) hg hinner hπ
  have hACons : aliceConsistentWith A₁ (sp.msgL + 3) π' := by
    exact hAlice.1
  have hBCons : bobConsistentWith B₁ (sp.msgL + 3) π' := by
    exact hBob.1
  have hFuel : (sp.msgL + 3) + (sp.msgL + 3) + 3 ≤
      2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10 := by omega
  have hRun₀ := stepRun_of_consistent A₁ B₁ hFuel hACons hBCons
  let outA := Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
    (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ + d) false
  let outB := Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
    (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ + d) false
  have hRun : stepRun A₁ B₁
      (2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10) =
      some (π', outA, outB) := by
    change stepRun A₁ B₁
      (2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10) =
      some (π',
        ((A₁.replay A₁.init
          ((none :: (oddBits π').map some) ++ List.replicate (sp.msgL + 3) none)).findSome?
            PartyAct.haltOut? |>.getD []),
        ((B₁.replay B₁.init
          (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)).findSome?
            PartyAct.haltOut? |>.getD [])) at hRun₀
    have hOutA :
        (A₁.replay A₁.init
          ((none :: (oddBits π').map some) ++ List.replicate (sp.msgL + 3) none)).findSome?
            PartyAct.haltOut? = some outA := by
      exact hAlice.2.1
    have hOutB :
        (B₁.replay B₁.init
          (((evenBits π').map some) ++ List.replicate (sp.msgL + 3) none)).findSome?
            PartyAct.haltOut? = some outB := by
      exact hBob.2
    rw [hOutA, hOutB] at hRun₀
    simpa [outA, outB] using hRun₀
  have hFirst : A₁.step A₁.init ev = A₁.step A₁.init none := by
    exact hAlice.2.2 ev
  have hAux := innerPhase_scheduler
    (tr := tr) A B A₁ B₁ rfl rfl hRun hFirst
  have hTranscript := innerPhase_transcript
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (π := π) (a' := a') (b' := b') (α := α) (β := β) (masksFlat := masksFlat) hα hβ hh hg
  change stepRunAux A B
      (2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10)
      A₁.init none B₁.init none true ev tr = _
  rw [hAux]
  simp only [π']
  have hTranscript' : tr ++ π ++ List.replicate sp.padBit false =
      buildShadowTranscript sp h
        (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a')) masksFlat g
        (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π := by
    simpa only [tr] using hTranscript.symm
  apply congrArg (fun t : List Bool => some (t,
    Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.1
      (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ + d) false,
    Cslib.Crypto.glBits (P.outcome sp.κ (List.ofFn a') (List.ofFn b')).2.2
      (Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat) ++ List.replicate (n - sp.ℓ + d) false))
  simpa only [List.append_assoc] using hTranscript'

/-- Run of the shadow parties: on coins in the rectangle of a transcript `π` of a fixed-length
protocol, guessed lengths `α ≤ sA`, `β ≤ sB` and words of the nominal lengths, the shadow parties
produce the shadow transcript and both output the Goldreich–Levin bits of their keys padded by
`n - ℓ + d` zeros. -/
theorem stepRun_shadowParties {P : Cslib.Crypto.MachineProtocol}
    (hfix : P.FixedLength) {D_P C_P m C_N d n : ℕ}
    (hT : P.time (rescale m n) ≤ (rescale m n) ^ D_P + C_P)
    (hlen : let sp := shadowParams P m C_N n
      2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n ∧ sp.ℓ ≤ n)
    {π : List Bool} {a' : Fin (P.coinsA (rescale m n)) → Bool}
    {b' : Fin (P.coinsB (rescale m n)) → Bool}
    (ha' : a' ∈ P.aliceCoins (rescale m n) π)
    (hb' : b' ∈ P.bobCoins (rescale m n) π)
    {α β : ℕ} (hα : α ≤ (shadowParams P m C_N n).sA) (hβ : β ≤ (shadowParams P m C_N n).sB)
    {h g masksFlat : List Bool}
    (hh : h.length = (shadowParams P m C_N n).sA ^ 2)
    (hg : g.length = (shadowParams P m C_N n).sB ^ 2)
    (hmf : masksFlat.length = (shadowParams P m C_N n).ℓ * (shadowParams P m C_N n).keyL) :
    let sp := shadowParams P m C_N n
    let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
      masksFlat
    let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
    let (_, kA, kB) := P.outcome sp.κ (List.ofFn a') (List.ofFn b')
    let masks := Cslib.BitString.listRows sp.ℓ sp.keyL masksFlat
    stepRun ⟨shadowAliceInit P D_P C_P wA, fun s ev =>
        shadowAliceStep P D_P C_P (wA, (s, ev))⟩
      ⟨shadowBobInit P D_P C_P wB, fun s ev =>
        shadowBobStep P D_P C_P (wB, (s, ev))⟩
      (2 * n + 10) =
      some (buildShadowTranscript sp h (Cslib.BitString.LinearHash.wordHash α h (List.ofFn a'))
              masksFlat g (Cslib.BitString.LinearHash.wordHash β g (List.ofFn b')) π,
            Cslib.Crypto.glBits kA masks ++ List.replicate (n - sp.ℓ + d) false,
            Cslib.Crypto.glBits kB masks ++ List.replicate (n - sp.ℓ + d) false) := by
  let sp := shadowParams P m C_N n
  let wA := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat α ++ h ++ List.ofFn a' ++
    masksFlat
  let wB := sdNat m ++ sdNat C_N ++ sdNat d ++ sdNat n ++ sdNat β ++ g ++ List.ofFn b'
  let A := stepRun_shadowParties_aliceParty P D_P C_P wA
  let B := stepRun_shadowParties_bobParty P D_P C_P wB
  let blockTr := interleave
    (A.init.ownBlock ++ List.replicate (sp.M - A.init.ownBlock.length) false)
    (B.init.ownBlock ++ List.replicate (sp.M - B.init.ownBlock.length) false)
  let sA0 : ShadowState := { A.init with ctr := sp.M }
  let sB0 : ShadowState := { B.init with ctr := sp.M, masksBuf := masksFlat }
  let sA1 : ShadowState :=
    if sp.padPairs = 0 then sA0 else { sA0 with phase := 1, ctr := sp.padPairs }
  let sB1 : ShadowState :=
    if sp.padPairs = 0 then sB0 else { sB0 with phase := 1, ctr := sp.padPairs }
  let phaseFuel :=
    2 * sp.M + 2 * sp.padPairs + 2 * sp.msgL + 2 * sp.padBit + 10
  have hlenEq : 2 * sp.M + 2 * sp.padPairs + sp.msgL + sp.padBit = n := by
    exact hlen.1
  have htotal : 2 * n + 10 = 2 * sp.M + 2 * sp.padPairs + phaseFuel := by
    rw [← hlenEq]
    dsimp [phaseFuel]
    ring
  have hInner := stepRun_shadowParties_innerRun hfix
    (D_P := D_P) (C_P := C_P) (κ := sp.κ)
    (hT := by simpa [sp, shadowParams] using hT) ha' hb'
  obtain ⟨ev₁, hBlock⟩ := block_exchange_run
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (a' := a') (b' := b') (α := α) (β := β) hh hg hmf
    (2 * sp.padPairs + phaseFuel)
  obtain ⟨ev₂, hPadding⟩ := pair_padding_run
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (a' := a') (b' := b') (α := α) (β := β) (h := h) (g := g) (masksFlat := masksFlat)
    phaseFuel ev₁ blockTr
  have hPhase := runInnerPhase
    (P := P) (D_P := D_P) (C_P := C_P) (m := m) (C_N := C_N) (d := d) (n := n)
    (π := π) (a' := a') (b' := b') (α := α) (β := β) (masksFlat := masksFlat)
    hα hβ hh hg
    (hinner := by simpa [sp, shadowParams] using hInner.1)
    (hπ := by
      change π.length = P.msgLen sp.κ
      exact hInner.2) ev₂
  change stepRunAux
      (stepRun_shadowParties_aliceParty P D_P C_P wA)
      (stepRun_shadowParties_bobParty P D_P C_P wB) (2 * n + 10)
      (stepRun_shadowParties_aliceParty P D_P C_P wA).init none
      (stepRun_shadowParties_bobParty P D_P C_P wB).init none true none [] = _
  rw [htotal]
  rw [Nat.add_assoc]
  rw [hBlock, hPadding]
  dsimp [phaseFuel]
  rw [hPhase]
  rfl

end Cslib.Kolmogorov
