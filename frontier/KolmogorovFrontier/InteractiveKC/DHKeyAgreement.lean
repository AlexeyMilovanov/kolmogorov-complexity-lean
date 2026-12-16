/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import KolmogorovFrontier.InteractiveKC.Promise
public import KolmogorovFrontier.Shared.Protocols
public import CslibFrontier.Crypto.Computational.KeyExchange
import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling.Verifier
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Foundations.Analysis.ENNRealFraction
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Negligible.InversePolynomial

/-!
# Diffie–Hellman-style key agreement implies hardness of `RIKtP`

A machine-level key-agreement protocol is Diffie–Hellman-style if the coin lengths of the two
parties sum to the security parameter `κ` and the coins are determined by the transcript; it has
the right shape if, on coins of the prescribed lengths, the transcript and Alice's key have length
`κ`. Suppose such a protocol has disagreement eventually at most `1/100`, time eventually at
most `t κ`, and real-or-random security against a uniform key of length `L κ ≤ κ` padded to
length `κ`. If, for every constant `C`, eventually `2 |sdNat n| + C ≤ σY n`,
`2 |sdNat n| + |sdNat (2 n)| + C ≤ σN n` and `σN n + C ≤ L n`, then `RIKtP t σY σN`
(restricted to any set containing the triples `(π, x, x)`) is not in `IoPromiseBPP`.

The proof turns a verifier for `RIKtP` into an eavesdropper that runs the verifier on
`(π, k, k)`. In the real view, `(π, x_A, x_A)` is a yes-instance with high probability: the
honest programs witness small interactive complexity, the transcript is incompressible because
coins map injectively to transcripts, and the joint plain complexity is bounded by the compressor
of the outcome. In the ideal view, `(π, z, z)` with an independent uniform key is a no-instance
with high probability, by counting. The eavesdropper therefore has advantage at least `1/4` on
infinitely many security parameters.

## Main definitions

* `Cslib.Crypto.MachineProtocol.Shape`, `Cslib.Crypto.MachineProtocol.DHStyle`.
* `Cslib.Crypto.paddedUniformKey`: a uniform key of length `L κ` padded to length `κ`.
* `Cslib.Crypto.dhProgram`: the honest program of a party.
* `Cslib.Kolmogorov.dhEavesdropper`: the eavesdropper built from a verifier.

## Main results

* `Cslib.Kolmogorov.RIKtP.restrict_not_mem_ioPromiseBPP_of_dhStyle`: DH-style key agreement
  implies that `RIKtP` restricted to any set containing the diagonal triples is not in
  `IoPromiseBPP`.
* `Cslib.Kolmogorov.RIKtP.not_mem_ioPromiseBPP_of_dhStyle`,
  `Cslib.Kolmogorov.RIKtP.not_mem_ioPromiseBPP_of_dhStyle_log`,
  `Cslib.Kolmogorov.RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_dhStyle_log`: the unrestricted
  form and the forms with logarithmic thresholds.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025).
-/

@[expose] public section

open scoped ENNReal NNReal

open Turing.MultiTapeTM

namespace Cslib.Crypto

namespace MachineProtocol

/-- Shape of a protocol: on coins of the prescribed lengths, the transcript and Alice's key both
have length `κ`. -/
def Shape (P : MachineProtocol) : Prop :=
  ∀ (κ : ℕ) (rA rB : List Bool), rA.length = P.coinsA κ → rB.length = P.coinsB κ →
    (P.outcome κ rA rB).1.length = κ ∧ (P.outcome κ rA rB).2.1.length = κ

/-- A protocol is Diffie–Hellman-style if the coin lengths sum to `κ` and the transcript
determines the coins: the map from coin pairs of the prescribed lengths to transcripts is
injective. -/
def DHStyle (P : MachineProtocol) : Prop :=
  ∀ κ : ℕ, P.coinsA κ + P.coinsB κ = κ ∧
    Set.InjOn (fun r : List Bool × List Bool => (P.outcome κ r.1 r.2).1)
      {r | r.1.length = P.coinsA κ ∧ r.2.length = P.coinsB κ}

end MachineProtocol

/-- The ideal key: a uniform word of length `L κ` followed by `κ - L κ` zeros. -/
noncomputable def paddedUniformKey (L : ℕ → ℕ) (κ : ℕ) : PMF (List Bool) :=
  (Cslib.BitString.uniformList (L κ)).map (· ++ List.replicate (κ - L κ) false)

/-- With `L = id` the padded key is the uniform word of length `κ`. -/
theorem paddedUniformKey_id (κ : ℕ) :
    paddedUniformKey id κ = Cslib.BitString.uniformList κ := by
  unfold paddedUniformKey
  simp only [id, Nat.sub_self, List.replicate_zero, List.append_nil]
  exact PMF.map_id _

/-- The honest program of a party with description `d` on security parameter `κ` and coins `r`:
the framed description followed by `sdNat κ ++ r`. -/
def dhProgram (d : Cslib.Kolmogorov.PartyDesc) (κ : ℕ) (r : List Bool) : List Bool :=
  Cslib.Encoding.delimit (Turing.MultiTapeTM.Universal.eDesc d) ++ (Cslib.Kolmogorov.sdNat κ ++ r)

/-- The length of an honest program. -/
theorem length_dhProgram (d : Cslib.Kolmogorov.PartyDesc) (κ : ℕ) (r : List Bool) :
    (dhProgram d κ r).length =
      2 * (Turing.MultiTapeTM.Universal.eDesc d).length + 1 +
        (Cslib.Kolmogorov.sdNat κ).length + r.length := by
  simp [dhProgram, Cslib.Encoding.length_delimit]; omega

/-- On coins of the prescribed lengths, the honest programs of a protocol produce the protocol
outcome within every budget `t ≥ P.time κ`. -/
theorem MachineProtocol.interactiveRunFor_dhProgram (P : MachineProtocol) {κ t : ℕ}
    (htime : P.time κ ≤ t) {rA rB : List Bool}
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    Cslib.Kolmogorov.interactiveRunFor (dhProgram P.alice κ rA) (dhProgram P.bob κ rB) t =
      some (P.outcome κ rA rB) := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (P.completes κ rA rB hA hB)
  have hOutcome : P.outcome κ rA rB = o := by
    unfold MachineProtocol.outcome
    rw [ho]
    rfl
  simp only [dhProgram]
  rw [Cslib.Kolmogorov.interactiveRunFor_delimit_eDesc_append]
  rw [hOutcome]
  exact Cslib.Kolmogorov.jointRunFor_mono htime ho

/-- The execution of a machine-level protocol is the image of one uniform tape of length
`coinsA κ + coinsB κ`, split into Alice's and Bob's coins. -/
theorem MachineProtocol.execute_eq (P : Cslib.Crypto.MachineProtocol) (κ : ℕ) :
    P.toKeyExchange.execute κ =
      (Cslib.BitString.uniformList (P.coinsA κ + P.coinsB κ)).map fun r =>
        let o := P.outcome κ (r.take (P.coinsA κ)) (r.drop (P.coinsA κ))
        (⟨o.1, o.2.1, o.2.2⟩ :
          Cslib.Crypto.KeyExchange.Outcome (List Bool) fun _ => List Bool) := by
  change ((Cslib.BitString.uniformList (P.coinsA κ)).bind fun rA =>
      (Cslib.BitString.uniformList (P.coinsB κ)).bind fun rB =>
        PMF.pure (⟨(P.outcome κ rA rB).1, (P.outcome κ rA rB).2.1,
          (P.outcome κ rA rB).2.2⟩ :
            Cslib.Crypto.KeyExchange.Outcome (List Bool) fun _ => List Bool)) = _
  rw [← Cslib.BitString.uniformList_bind_split (P.coinsA κ) (P.coinsB κ)]
  change (Cslib.BitString.uniformList (P.coinsA κ + P.coinsB κ)).bind
      (PMF.pure ∘ fun r =>
        let o := P.outcome κ (r.take (P.coinsA κ)) (r.drop (P.coinsA κ))
        (⟨o.1, o.2.1, o.2.2⟩ :
          Cslib.Crypto.KeyExchange.Outcome (List Bool) fun _ => List Bool)) = _
  exact PMF.bind_pure_comp _ _

end Cslib.Crypto

namespace Cslib.Kolmogorov

/-- The real view (transcript and Alice's key) of a machine-level protocol is the image of one
uniform tape of length `coinsA κ + coinsB κ`. -/
theorem realView_execute_eq (P : Cslib.Crypto.MachineProtocol) (κ : ℕ) :
    Cslib.Crypto.KeyExchange.realView (P.toKeyExchange.execute κ) =
      (Cslib.BitString.uniformList (P.coinsA κ + P.coinsB κ)).map fun r =>
        let o := P.outcome κ (r.take (P.coinsA κ)) (r.drop (P.coinsA κ))
        (⟨o.1, o.2.1⟩ : Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool) := by
  change (P.toKeyExchange.execute κ).map
    (fun outcome => (⟨outcome.transcript, outcome.aliceKey⟩ :
      Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool)) = _
  rw [Cslib.Crypto.MachineProtocol.execute_eq, PMF.map_comp]
  rfl

/-- The ideal view (transcript and an independent padded uniform key) of a machine-level protocol
is the image of one uniform tape of length `coinsA κ + coinsB κ + L κ`. -/
theorem idealView_execute_eq (P : Cslib.Crypto.MachineProtocol) (L : ℕ → ℕ) (κ : ℕ) :
    Cslib.Crypto.KeyExchange.idealView (fun _ => Cslib.Crypto.paddedUniformKey L κ)
        (P.toKeyExchange.execute κ) =
      (Cslib.BitString.uniformList (P.coinsA κ + P.coinsB κ + L κ)).map fun r =>
        let f := r.take (P.coinsA κ + P.coinsB κ)
        let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
        (⟨o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false⟩ :
          Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool) := by
  change (P.toKeyExchange.execute κ).bind (fun outcome =>
      (Cslib.Crypto.paddedUniformKey L κ).bind (fun z =>
        PMF.pure (⟨outcome.transcript, z⟩ :
          Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool))) = _
  rw [Cslib.Crypto.MachineProtocol.execute_eq, PMF.bind_map]
  simp only [Cslib.Crypto.paddedUniformKey, PMF.bind_map, Function.comp_def]
  change (Cslib.BitString.uniformList (P.coinsA κ + P.coinsB κ)).bind
      (fun f => (Cslib.BitString.uniformList (L κ)).bind (fun z =>
        PMF.pure (⟨(P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))).1,
          z ++ List.replicate (κ - L κ) false⟩ :
            Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool))) = _
  rw [← Cslib.BitString.uniformList_bind_split (P.coinsA κ + P.coinsB κ) (L κ)]
  change (Cslib.BitString.uniformList (P.coinsA κ + P.coinsB κ + L κ)).bind
      (PMF.pure ∘ fun r =>
        let f := r.take (P.coinsA κ + P.coinsB κ)
        let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
        (⟨o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false⟩ :
          Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool)) = _
  exact PMF.bind_pure_comp _ _

/-- Incompressibility of injective images of uniform words: if `F` is injective on words of
length `s`, a uniform word `r` of length `s` has `C(F r) < s - 5` with probability at most
`1/32`. -/
theorem toOuterMeasure_uniformList_plain_lt_le (s : ℕ) {F : List Bool → List Bool}
    (hF : Set.InjOn F {r | r.length = s}) :
    (Cslib.BitString.uniformList s).toOuterMeasure
      {r | plain (F r) < ((s - 5 : ℕ) : ℕ∞)} ≤ 1 / 32 := by
  classical
  by_cases hs : 5 ≤ s
  · let A : Set (List Bool) :=
      {r | r.length = s ∧ plain (F r) < ((s - 5 : ℕ) : ℕ∞)}
    let μ := Cslib.BitString.uniformList s
    have houter : μ.toOuterMeasure {r | plain (F r) < ((s - 5 : ℕ) : ℕ∞)} =
        μ.toOuterMeasure A := by
      rw [← PMF.toOuterMeasure_apply_inter_support]
      congr 1
      ext r
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, μ,
        Cslib.BitString.mem_support_uniformList_iff]
      exact and_comm
    have hfinite : A.Finite :=
      (List.finite_length_eq Bool s).subset fun r hr => hr.1
    have hF' : Set.InjOn F A := hF.mono fun r hr => hr.1
    have hcard : A.encard < 2 ^ (s - 5) := by
      calc
        A.encard = (F '' A).encard := hF'.encard_image.symm
        _ ≤ {x | Cslib.Kolmogorov.DescriptionMethod.universalTM.ecomplexity x <
            ((s - 5 : ℕ) : ℕ∞)}.encard := by
          apply Set.encard_le_encard
          rintro x ⟨r, hr, rfl⟩
          exact hr.2
        _ < 2 ^ (s - 5) := by
          simpa [plain] using
            (Cslib.Kolmogorov.DescriptionMethod.universalTM.encard_setOf_ecomplexity_lt
              (s - 5))
    have hcardNat : hfinite.toFinset.card ≤ 2 ^ (s - 5) := by
      have hc : (hfinite.toFinset.card : ℕ∞) < (2 ^ (s - 5) : ℕ∞) := by
        rw [← hfinite.encard_eq_coe_toFinset_card]
        exact hcard
      exact_mod_cast hc.le
    have hmass : μ.toOuterMeasure A ≤
        (hfinite.toFinset.card : ENNReal) * ((1 : ENNReal) / 2 ^ s) := by
      calc
        μ.toOuterMeasure A = μ.toOuterMeasure (hfinite.toFinset : Set (List Bool)) :=
          congrArg μ.toOuterMeasure hfinite.coe_toFinset.symm
        _ ≤ _ := Cslib.BitString.toOuterMeasure_uniformList_finset_le s hfinite.toFinset
    have hpow : (2 : ENNReal) ^ s = (2 : ENNReal) ^ (s - 5) * 32 := by
      rw [← Nat.sub_add_cancel hs, pow_add]
      norm_num
    have hpow0 : (2 : ENNReal) ^ (s - 5) ≠ 0 := by positivity
    have hpowTop : (2 : ENNReal) ^ (s - 5) ≠ ⊤ := by finiteness
    have hnum : (2 : ENNReal) ^ (s - 5) * ((1 : ENNReal) / 2 ^ s) = 1 / 32 := by
      calc
        _ = (2 : ENNReal) ^ (s - 5) * ((2 : ENNReal) ^ s)⁻¹ := by
          rw [ENNReal.div_eq_inv_mul]
          simp
        _ = (2 : ENNReal) ^ (s - 5) * ((2 : ENNReal) ^ (s - 5) * 32)⁻¹ := by
          rw [hpow]
        _ = 32⁻¹ := by
          rw [ENNReal.mul_inv (Or.inr (by norm_num : (32 : ENNReal) ≠ ⊤)) (Or.inl hpowTop),
            ← mul_assoc, ENNReal.mul_inv_cancel hpow0 hpowTop]
          simp
        _ = (1 : ENNReal) / 32 := by
          rw [ENNReal.div_eq_inv_mul]
          norm_num
    calc
      (Cslib.BitString.uniformList s).toOuterMeasure
          {r | plain (F r) < ((s - 5 : ℕ) : ℕ∞)} = μ.toOuterMeasure A := houter
      _ ≤ (hfinite.toFinset.card : ENNReal) * ((1 : ENNReal) / 2 ^ s) := hmass
      _ ≤ (2 : ENNReal) ^ (s - 5) * ((1 : ENNReal) / 2 ^ s) := by
          gcongr
          exact_mod_cast hcardNat
      _ = 1 / 32 := hnum
  · have hs' : s ≤ 5 := by omega
    have hzero : s - 5 = 0 := Nat.sub_eq_zero_of_le hs'
    have hempty : {r | plain (F r) < ((s - 5 : ℕ) : ℕ∞)} = ∅ := by
      simp [hzero]
    rw [hempty]
    simp

/-- The YES side: for a Diffie–Hellman-style protocol of the right shape, eventually in `κ` the
real view `(π, x)` gives a yes-instance `(π, x, x)` of `RIKtP` restricted to `S`, of encoded
length `5 κ + 2`, with probability at least `1 - 1/32 - disagreement κ`. -/
theorem dhRealView_yes_prob_ge {P : Cslib.Crypto.MachineProtocol}
    (hShape : P.Shape) (hDH : P.DHStyle)
    {t σY σN : ℕ → ℕ} {S : Set Triple} (hS : ∀ π x : List Bool, (π, x, x) ∈ S)
    (ht : ∀ᶠ κ in Filter.atTop, P.time κ ≤ t κ)
    (hY : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, 2 * (sdNat n).length + C ≤ σY n)
    (hN : ∀ C : ℕ, ∀ᶠ n in Filter.atTop,
      2 * (sdNat n).length + (sdNat (2 * n)).length + C ≤ σN n) :
    ∀ᶠ κ in Filter.atTop,
      (1 : ℝ≥0∞) - 1 / 32 - P.toKeyExchange.disagreement κ ≤
        (Cslib.Crypto.KeyExchange.realView (P.toKeyExchange.execute κ)).toOuterMeasure
          {v | (v.transcript, v.key, v.key) ∈ ((RIKtP t σY σN).restrict S).yes ∧
            (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2} := by
  obtain ⟨C₀, hplain⟩ := exists_plain_encBitsTriple_le
  let hA := 2 * (Turing.MultiTapeTM.Universal.eDesc P.alice).length + 1
  let hB := 2 * (Turing.MultiTapeTM.Universal.eDesc P.bob).length + 1
  have hevent : ∀ᶠ κ : ℕ in Filter.atTop,
      P.time κ ≤ t κ ∧
        2 * (sdNat κ).length + (hA + hB + 5) ≤ σY κ ∧
        2 * (sdNat κ).length + (sdNat (2 * κ)).length +
          (hA + hB + C₀ + 6) ≤ σN κ ∧
        (sdNat κ).length + hA ≤ κ ∧ 5 ≤ κ := by
    filter_upwards [ht, hY (hA + hB + 5), hN (hA + hB + C₀ + 6),
      eventually_length_sdNat_add_le_self hA,
      Filter.eventually_atTop.2 ⟨5, fun _ h => h⟩] with κ htκ hYκ hNκ hsdκ hκ
    exact ⟨htκ, hYκ, hNκ, hsdκ, hκ⟩
  filter_upwards [hevent] with κ hκ
  rcases hκ with ⟨htκ, hYκ, hNκ, hsdκ, hκ5⟩
  let cA := P.coinsA κ
  let cB := P.coinsB κ
  have hcoins : cA + cB = κ := (hDH κ).1
  let out (r : List Bool) := P.outcome κ (r.take cA) (r.drop cA)
  let transcript (r : List Bool) := (out r).1
  let aliceKey (r : List Bool) := (out r).2.1
  let bobKey (r : List Bool) := (out r).2.2
  let μ := (Cslib.BitString.uniformList κ).toOuterMeasure
  let pre : Set (List Bool) := {r |
    (transcript r, aliceKey r, aliceKey r) ∈ ((RIKtP t σY σN).restrict S).yes ∧
      (Cslib.Crypto.encBitsTriple (transcript r, aliceKey r, aliceKey r)).length = 5 * κ + 2}
  let badDis : Set (List Bool) := {r | aliceKey r ≠ bobKey r}
  let badComp : Set (List Bool) := {r |
    plain (transcript r) < ((κ - 5 : ℕ) : ℕ∞)}
  have hmap :
      (Cslib.Crypto.KeyExchange.realView (P.toKeyExchange.execute κ)).toOuterMeasure
        {v | (v.transcript, v.key, v.key) ∈ ((RIKtP t σY σN).restrict S).yes ∧
          (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2} =
        μ pre := by
    rw [realView_execute_eq, hcoins, PMF.toOuterMeasure_map_apply]
    congr 1
  have hdis : μ badDis = P.toKeyExchange.disagreement κ := by
    rw [Cslib.Crypto.KeyExchange.disagreement,
      Cslib.Crypto.MachineProtocol.execute_eq, hcoins, PMF.toOuterMeasure_map_apply]
    congr 1
  have hcoinInj : Set.InjOn transcript {r | r.length = κ} := by
    intro r hr r' hr' hrr
    have hcA : cA ≤ κ := by omega
    have ht (q : List Bool) (hq : q.length = κ) : (q.take cA).length = cA := by
      have hcAq : cA ≤ q.length := by omega
      rw [List.length_take, min_eq_left hcAq]
    have hd (q : List Bool) (hq : q.length = κ) : (q.drop cA).length = cB := by
      rw [List.length_drop, hq]
      omega
    change (P.outcome κ (r.take cA) (r.drop cA)).1 =
      (P.outcome κ (r'.take cA) (r'.drop cA)).1 at hrr
    rcases hDH κ with ⟨_, hinj⟩
    have hpairs : (r.take cA, r.drop cA) = (r'.take cA, r'.drop cA) := by
      apply hinj
      · exact ⟨ht r hr, hd r hr⟩
      · exact ⟨ht r' hr', hd r' hr'⟩
      · exact hrr
    calc
      r = r.take cA ++ r.drop cA := by simp
      _ = r'.take cA ++ r'.drop cA := by
        exact congrArg (fun q : List Bool × List Bool => q.1 ++ q.2) hpairs
      _ = r' := by simp
  have hbadComp : μ badComp ≤ 1 / 32 := by
    simpa [μ, badComp, transcript, out] using
      toOuterMeasure_uniformList_plain_lt_le κ hcoinInj
  have hfull : μ {r | r.length = κ} = 1 := by
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro r hr
    exact Cslib.BitString.length_of_mem_support_uniformList hr
  have hcover : {r | r.length = κ} ⊆ (pre ∪ badDis) ∪ badComp := by
    intro r hr
    change r.length = κ at hr
    by_cases hD : r ∈ badDis
    · exact Or.inl (Or.inr hD)
    by_cases hC : r ∈ badComp
    · exact Or.inr hC
    · left
      left
      have hAgree : (out r).2.1 = (out r).2.2 := by
        exact not_ne_iff.mp (by simpa [badDis, aliceKey, bobKey] using hD)
      have hcA : cA ≤ κ := by omega
      have hcAr : cA ≤ r.length := by
        calc
          cA ≤ cA + cB := Nat.le_add_right _ _
          _ = κ := hcoins
          _ = r.length := hr.symm
      have hTake : (r.take cA).length = cA := by
        rw [List.length_take, min_eq_left hcAr]
      have hDrop : (r.drop cA).length = cB := by
        rw [List.length_drop, hr]
        omega
      obtain ⟨hπ, hx⟩ := hShape κ (r.take cA) (r.drop cA) hTake hDrop
      have hπ' : (out r).1.length = κ := by simpa only [out] using hπ
      have hx' : (out r).2.1.length = κ := by simpa only [out] using hx
      have hRun₀ :
          Cslib.Kolmogorov.interactiveRunFor
            (Cslib.Crypto.dhProgram P.alice κ (r.take cA))
            (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)) (t κ) = some (out r) := by
        simpa only [out] using
          Cslib.Crypto.MachineProtocol.interactiveRunFor_dhProgram P htκ hTake hDrop
      have hout : out r = ((out r).1, (out r).2.1, (out r).2.1) := by
        cases h : out r with
        | mk π xy =>
          cases xy with
          | mk x y =>
            rw [h] at hAgree
            simp only [Prod.mk.injEq]
            exact ⟨trivial, trivial, hAgree.symm⟩
      have hRun := hRun₀.trans (congrArg some hout)
      have hlenA :
          (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length =
            hA + (sdNat κ).length + cA := by
        calc
          _ = 2 * (Turing.MultiTapeTM.Universal.eDesc P.alice).length + 1 +
              (sdNat κ).length + (r.take cA).length :=
                Cslib.Crypto.length_dhProgram P.alice κ (r.take cA)
          _ = _ := by simp [hA, hTake]
      have hlenB :
          (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)).length =
            hB + (sdNat κ).length + cB := by
        calc
          _ = 2 * (Turing.MultiTapeTM.Universal.eDesc P.bob).length + 1 +
              (sdNat κ).length + (r.drop cA).length :=
                Cslib.Crypto.length_dhProgram P.bob κ (r.drop cA)
          _ = _ := by simp [hB, hDrop]
      have hprog :
          (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length +
              (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)).length =
            hA + hB + 2 * (sdNat κ).length + κ := by
        rw [hlenA, hlenB]
        omega
      have hplainLower : κ - 5 ≤ plainNat (out r).1 := by
        have hle : ((κ - 5 : ℕ) : ℕ∞) ≤ (plainNat (out r).1 : ℕ∞) := by
          simpa only [natCast_plainNat, transcript] using le_of_not_gt (by
            simpa [badComp, transcript] using hC)
        exact ENat.natCast_le_natCast.mp hle
      have hprogBound :
          (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length +
              (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)).length ≤
            plainNat (out r).1 + σY κ := by
        calc
          _ = hA + hB + 2 * (sdNat κ).length + κ := hprog
          _ ≤ (κ - 5) + σY κ := by omega
          _ ≤ plainNat (out r).1 + σY κ := Nat.add_le_add_right hplainLower _
      have hinteractive :
          Cslib.Kolmogorov.interactive t (out r).1 (out r).2.1 (out r).2.1 ≤
            plain (out r).1 + (σY κ : ℕ∞) := by
        have hle := (interactiveAt_le_natCast_iff (t := t κ)
          (π := (out r).1) (x := (out r).2.1) (y := (out r).2.1)
          (k := (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length +
            (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)).length)).mpr
          ⟨_, _, hRun, le_rfl⟩
        have hcast :
            ((Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length +
                (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)).length : ℕ) ≤
              ((plainNat (out r).1 + σY κ : ℕ) : ℕ∞) := by
          exact_mod_cast hprogBound
        rw [interactive, hπ]
        exact hle.trans (by simpa [natCast_plainNat] using hcast)
      have hinteractive' :
          Cslib.Kolmogorov.interactive t (out r).1 (out r).2.1 (out r).2.1 ≤
            plain (out r).1 + (σY (out r).1.length : ℕ∞) := by
        calc
          _ ≤ plain (out r).1 + (σY κ : ℕ∞) := hinteractive
          _ = _ := by congr 1; rw [← hπ']
      have hrawYes :
          ((out r).1, (out r).2.1, (out r).2.1) ∈ rikYesRaw t σY := by
        change (out r).1.length = (out r).2.1.length ∧
          (out r).2.1.length = (out r).2.1.length ∧ _
        exact ⟨hπ'.trans hx'.symm, rfl, hinteractive'⟩
      have hPAle :
          (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length ≤ 2 * κ := by
        rw [hlenA]
        omega
      have hsdPA :
          (sdNat (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length).length ≤
            (sdNat (2 * κ)).length := length_sdNat_mono hPAle
      have hcompress := hplain (t κ)
        (Cslib.Crypto.dhProgram P.alice κ (r.take cA))
        (Cslib.Crypto.dhProgram P.bob κ (r.drop cA))
        ((out r).1, (out r).2.1, (out r).2.1) hRun
      have hcompress' :
          plain (Cslib.Crypto.encBitsTriple ((out r).1, (out r).2.1, (out r).2.1)) ≤
            ((hA + hB + 2 * (sdNat κ).length + κ + (sdNat (2 * κ)).length + C₀ : ℕ) : ℕ∞) := by
        calc
          _ ≤ ((
              (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length +
                (Cslib.Crypto.dhProgram P.bob κ (r.drop cA)).length +
                (sdNat
                  (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length).length + C₀ : ℕ) : ℕ∞) :=
              hcompress
          _ ≤ _ := by
            rw [hprog]
            exact_mod_cast (show
              hA + hB + 2 * (sdNat κ).length + κ +
                  (sdNat (Cslib.Crypto.dhProgram P.alice κ (r.take cA)).length).length + C₀ ≤
                hA + hB + 2 * (sdNat κ).length + κ + (sdNat (2 * κ)).length + C₀ by omega)
      have hnotNo :
          ((out r).1, (out r).2.1, (out r).2.1) ∉ rikNoRaw σN := by
        intro hno
        simp only [rikNoRaw, Set.mem_ofPred_eq] at hno
        have hnoIneq :
            plain (out r).1 + (σN κ : ℕ∞) ≤
              plain (Cslib.Crypto.encBitsTriple ((out r).1, (out r).2.1, (out r).2.1)) := by
          simpa only [hπ'] using hno.2.2
        have hplainLower' : ((κ - 5 : ℕ) : ℕ∞) ≤ plain (out r).1 := by
          rw [← natCast_plainNat]
          exact_mod_cast hplainLower
        have hlow :
            ((κ - 5 + σN κ : ℕ) : ℕ∞) ≤
              plain (out r).1 + (σN κ : ℕ∞) := by
          rw [Nat.cast_add]
          exact add_le_add_left hplainLower' _
        have hbad :
            ((κ - 5 + σN κ : ℕ) : ℕ∞) ≤
              ((hA + hB + 2 * (sdNat κ).length + κ +
                (sdNat (2 * κ)).length + C₀ : ℕ) : ℕ∞) :=
          le_trans hlow (le_trans hnoIneq hcompress')
        have hbadNat :
            κ - 5 + σN κ ≤
              hA + hB + 2 * (sdNat κ).length + κ + (sdNat (2 * κ)).length + C₀ :=
          ENat.natCast_le_natCast.mp hbad
        omega
      have hyes : ((out r).1, (out r).2.1, (out r).2.1) ∈ (RIKtP t σY σN).yes := by
        change ((out r).1, (out r).2.1, (out r).2.1) ∈
          rikYesRaw t σY \ rikNoRaw σN
        exact ⟨hrawYes, hnotNo⟩
      have hrestrict :
          ((out r).1, (out r).2.1, (out r).2.1) ∈ ((RIKtP t σY σN).restrict S).yes := by
        rw [Cslib.Complexity.PromiseProblem.yes_restrict]
        exact ⟨hyes, hS (out r).1 (out r).2.1⟩
      have henc :
          (Cslib.Crypto.encBitsTriple ((out r).1, (out r).2.1, (out r).2.1)).length =
            5 * κ + 2 := by
        simp [Cslib.Crypto.encBitsTriple, hπ', hx']; omega
      change (transcript r, aliceKey r, aliceKey r) ∈
          ((RIKtP t σY σN).restrict S).yes ∧
        (Cslib.Crypto.encBitsTriple (transcript r, aliceKey r, aliceKey r)).length = 5 * κ + 2
      exact ⟨by simpa [transcript, aliceKey, out] using hrestrict,
        by simpa [transcript, aliceKey, out] using henc⟩
  have hunion :
      1 ≤ μ pre + P.toKeyExchange.disagreement κ + 1 / 32 := by
    calc
      1 = μ {r | r.length = κ} := hfull.symm
      _ ≤ μ ((pre ∪ badDis) ∪ badComp) := μ.mono hcover
      _ ≤ μ (pre ∪ badDis) + μ badComp := MeasureTheory.measure_union_le _ _
      _ ≤ (μ pre + μ badDis) + μ badComp := by
        gcongr
        exact MeasureTheory.measure_union_le _ _
      _ = (μ pre + P.toKeyExchange.disagreement κ) + μ badComp := by rw [hdis]
      _ ≤ μ pre + P.toKeyExchange.disagreement κ + 1 / 32 := by
        gcongr
  rw [hmap]
  rw [tsub_le_iff_right, tsub_le_iff_right]
  simpa [add_assoc, add_comm, add_left_comm] using hunion

/-! The following lemmas show that a sufficiently incompressible random tape yields a no-instance
in the ideal view, and that such tapes have probability at least `31/32`. -/

/-- The encoded transcript and padded key determine the random tape on the stated length slice. -/
private theorem dh_ideal_view_tape_injective_of_dh_style
    {P : Cslib.Crypto.MachineProtocol} (hDH : P.DHStyle)
    {L : ℕ → ℕ} (κ : ℕ) :
    Set.InjOn
      (fun r : List Bool =>
        let f := r.take (P.coinsA κ + P.coinsB κ)
        let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
        Cslib.Crypto.encBitsTriple
          (o.1, r.drop (P.coinsA κ + P.coinsB κ) ++
            List.replicate (κ - L κ) false,
            r.drop (P.coinsA κ + P.coinsB κ) ++
              List.replicate (κ - L κ) false))
      {r | r.length = P.coinsA κ + P.coinsB κ + L κ} := by
  let cA := P.coinsA κ
  let cB := P.coinsB κ
  let c := cA + cB
  intro r hr r' hr' hEq
  have hdecoded := Cslib.Crypto.encBitsTriple.injective hEq
  simp only [Prod.mk.injEq] at hdecoded
  rcases hdecoded with ⟨htrans, hkeys⟩
  rcases hkeys with ⟨hkey, _⟩
  have hdrop : r.drop c = r'.drop c := List.append_cancel_right hkey
  have hlenTake (q : List Bool) (hq : q.length = c + L κ) :
      (q.take c).length = c := by
    have hle : c ≤ q.length := by
      rw [hq]
      dsimp [c]
      omega
    rw [List.length_take, min_eq_left hle]
  have hlenInnerTake (q : List Bool) (hq : q.length = c + L κ) :
      ((q.take c).take cA).length = cA := by
    have hcA : cA ≤ c := by
      dsimp [c]
      omega
    rw [List.length_take, hlenTake q hq, min_eq_left hcA]
  have hlenDrop (q : List Bool) (hq : q.length = c + L κ) :
      ((q.take c).drop cA).length = cB := by
    rw [List.length_drop, hlenTake q hq]
    dsimp [c]
    omega
  have hpair :
      ((r.take c).take cA, (r.take c).drop cA) =
        ((r'.take c).take cA, (r'.take c).drop cA) := by
    apply (hDH κ).2
    · exact ⟨hlenInnerTake r hr, hlenDrop r hr⟩
    · exact ⟨hlenInnerTake r' hr', hlenDrop r' hr'⟩
    · exact htrans
  have hprefix : r.take c = r'.take c := by
    calc
      r.take c = (r.take c).take cA ++ (r.take c).drop cA := by
        exact (List.take_append_drop cA (r.take c)).symm
      _ = (r'.take c).take cA ++ (r'.take c).drop cA := by
        exact congrArg (fun p : List Bool × List Bool => p.1 ++ p.2) hpair
      _ = r'.take c := List.take_append_drop cA (r'.take c)
  calc
    r = r.take c ++ r.drop c := (List.take_append_drop c r).symm
    _ = r'.take c ++ r'.drop c := by rw [hprefix, hdrop]
    _ = r' := List.take_append_drop c r'

/-- An incompressible tape yields an ideal view satisfying the no-condition and encoded length
bound. -/
private theorem dh_ideal_view_no_and_length_of_incompressible_tape
    {P : Cslib.Crypto.MachineProtocol} (hShape : P.Shape) (hDH : P.DHStyle)
    {t σY σN L : ℕ → ℕ} {S : Set Triple}
    (hS : ∀ π x : List Bool, (π, x, x) ∈ S)
    (hLκ : ∀ κ, L κ ≤ κ) (κ : ℕ)
    (hgap : σN κ + (Cslib.Kolmogorov.copyOverhead + 5) ≤ L κ)
    (r : List Bool)
    (hr : r.length = P.coinsA κ + P.coinsB κ + L κ)
    (hplain : ((P.coinsA κ + P.coinsB κ + L κ - 5 : ℕ) : ℕ∞) ≤
      plain (Cslib.Crypto.encBitsTriple
        (let f := r.take (P.coinsA κ + P.coinsB κ)
         let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
         (o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false,
           r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false)))) :
    (let f := r.take (P.coinsA κ + P.coinsB κ)
     let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
     (o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false,
       r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false)) ∈
        ((RIKtP t σY σN).restrict S).no ∧
      (Cslib.Crypto.encBitsTriple
        (let f := r.take (P.coinsA κ + P.coinsB κ)
         let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
         (o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false,
           r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false))).length =
        5 * κ + 2 := by
  let cA := P.coinsA κ
  let cB := P.coinsB κ
  let c := cA + cB
  let f := r.take c
  let o := P.outcome κ (f.take cA) (f.drop cA)
  let π := o.1
  let z := r.drop c ++ List.replicate (κ - L κ) false
  let a : Triple := (π, z, z)
  have hsum : cA + cB = κ := (hDH κ).1
  have hfr : c ≤ r.length := by
    dsimp [c, cA, cB]
    rw [hr]
    omega
  have hfLen : f.length = c := by
    dsimp [f]
    rw [List.length_take, min_eq_left hfr]
  have hA : (f.take cA).length = cA := by
    rw [List.length_take, hfLen, min_eq_left (Nat.le_add_right cA cB)]
  have hB : (f.drop cA).length = cB := by
    rw [List.length_drop, hfLen]
    dsimp [c]
    omega
  obtain ⟨hπ, _hKey⟩ := hShape κ (f.take cA) (f.drop cA) hA hB
  have hdropLen : (r.drop c).length = L κ := by
    rw [List.length_drop, hr]
    dsimp [c, cA, cB]
    omega
  have hzLen : z.length = κ := by
    dsimp [z]
    rw [List.length_append, hdropLen, List.length_replicate]
    exact Nat.add_sub_of_le (hLκ κ)
  have hπLen : π.length = κ := by simpa [π, o, f] using hπ
  have hπz : π.length = z.length := by omega
  have hplainUpper : plain π ≤ ((κ + Cslib.Kolmogorov.copyOverhead : ℕ) : ℕ∞) := by
    calc
      plain π ≤ ((π.length + Cslib.Kolmogorov.copyOverhead : ℕ) : ℕ∞) :=
        Cslib.Kolmogorov.plain_le_length_add π
      _ = ((κ + Cslib.Kolmogorov.copyOverhead : ℕ) : ℕ∞) := by rw [hπLen]
  have hnat : κ + Cslib.Kolmogorov.copyOverhead + σN κ + 5 ≤ c + L κ := by
    dsimp [c, cA, cB]
    omega
  have hnat' : κ + Cslib.Kolmogorov.copyOverhead + σN κ ≤ c + L κ - 5 := by
    omega
  have hgapCast :
      ((κ + Cslib.Kolmogorov.copyOverhead : ℕ) : ℕ∞) + (σN κ : ℕ∞) ≤
        ((c + L κ - 5 : ℕ) : ℕ∞) := by
    exact_mod_cast hnat'
  have hnoPlain : plain π + (σN κ : ℕ∞) ≤ plain (Cslib.Crypto.encBitsTriple a) := by
    calc
      plain π + (σN κ : ℕ∞) ≤
          ((κ + Cslib.Kolmogorov.copyOverhead : ℕ) : ℕ∞) + (σN κ : ℕ∞) :=
        add_le_add hplainUpper le_rfl
      _ ≤ ((c + L κ - 5 : ℕ) : ℕ∞) := hgapCast
      _ ≤ plain (Cslib.Crypto.encBitsTriple a) := by
        simpa [a, π, z, c, cA, cB] using hplain
  have hno : a ∈ (RIKtP t σY σN).no := by
    change a ∈ rikNoRaw σN
    simp only [rikNoRaw, Set.mem_ofPred_eq]
    exact ⟨hπz, rfl,
      by simpa [a, hπLen] using hnoPlain⟩
  have hnoRestr : a ∈ ((RIKtP t σY σN).restrict S).no := by
    rw [Cslib.Complexity.PromiseProblem.no_restrict]
    exact ⟨hno, by simpa [a, π, z] using hS π z⟩
  constructor
  · simpa [a, π, z, f, o, c, cA, cB] using hnoRestr
  · have henc : (Cslib.Crypto.encBitsTriple a).length = 5 * κ + 2 := by
      simp [Cslib.Crypto.encBitsTriple, a, π, z, hπLen, hzLen]; omega
    simpa [a, π, z, f, o, c, cA, cB] using henc

/-- For an injective encoding, if every incompressible tape belongs to `A`, then `A` has probability
at least `31/32` under the uniform distribution on tapes of length `s`. -/
private theorem uniformList_good_prob_ge_of_injective
    {s : ℕ} {F : List Bool → List Bool} {A : Set (List Bool)}
    (hF : Set.InjOn F {r | r.length = s})
    (hgood : ∀ r, r.length = s → ((s - 5 : ℕ) : ℕ∞) ≤ plain (F r) → r ∈ A) :
    (31 / 32 : ℝ≥0∞) ≤ (Cslib.BitString.uniformList s).toOuterMeasure A := by
  let μ := (Cslib.BitString.uniformList s).toOuterMeasure
  let bad := {r | plain (F r) < ((s - 5 : ℕ) : ℕ∞)}
  have hbad : μ bad ≤ 1 / 32 :=
    toOuterMeasure_uniformList_plain_lt_le s hF
  have hcover : {r | r.length = s} ⊆ A ∪ bad := by
    intro r hr
    by_cases hA : r ∈ A
    · exact Or.inl hA
    · right
      by_contra hnotbad
      exact hA (hgood r hr (not_lt.mp hnotbad))
  have hone : μ {r | r.length = s} = 1 := by
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro r hr
    exact Cslib.BitString.mem_support_uniformList_iff.mp hr
  have htotal : 1 ≤ μ (A ∪ bad) := by
    calc
      1 = μ {r | r.length = s} := hone.symm
      _ ≤ μ (A ∪ bad) := μ.mono hcover
  have hsum : 1 ≤ μ A + (1 / 32 : ℝ≥0∞) := by
    calc
      1 ≤ μ (A ∪ bad) := htotal
      _ ≤ μ A + μ bad := MeasureTheory.measure_union_le A bad
      _ ≤ μ A + (1 / 32 : ℝ≥0∞) := add_le_add_right hbad _
  have hfrac : (31 / 32 : ℝ≥0∞) + (1 / 32 : ℝ≥0∞) = 1 := by
    have hfracNN : (31 / 32 : ℝ≥0) + (1 / 32 : ℝ≥0) = 1 := by norm_num
    have hdiv31 : ((31 / 32 : ℝ≥0) : ℝ≥0∞) = (31 / 32 : ℝ≥0∞) :=
      ENNReal.coe_div (by norm_num : (32 : ℝ≥0) ≠ 0)
    have hdiv1 : ((1 / 32 : ℝ≥0) : ℝ≥0∞) = (1 / 32 : ℝ≥0∞) :=
      ENNReal.coe_div (by norm_num : (32 : ℝ≥0) ≠ 0)
    calc
      (31 / 32 : ℝ≥0∞) + (1 / 32 : ℝ≥0∞) =
          ((31 / 32 : ℝ≥0) : ℝ≥0∞) + ((1 / 32 : ℝ≥0) : ℝ≥0∞) := by rw [hdiv31, hdiv1]
      _ = ((31 / 32 : ℝ≥0) + (1 / 32 : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_add]
      _ = 1 := by
        rw [← ENNReal.coe_one]
        exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hfracNN
  by_contra h
  have hlt : μ A < (31 / 32 : ℝ≥0∞) := lt_of_not_ge h
  have hslt := ENNReal.add_lt_add_right (by norm_num : (1 / 32 : ℝ≥0∞) ≠ ∞) hlt
  rw [hfrac] at hslt
  exact (not_lt_of_ge hsum) hslt

/-- The NO side: for a Diffie–Hellman-style protocol of the right shape and a key length
`L κ ≤ κ` exceeding `σN` by an unbounded amount, eventually in `κ` the ideal view `(π, z)` gives
a no-instance `(π, z, z)` of `RIKtP` restricted to `S`, of encoded length `5 κ + 2`, with
probability at least `31/32`. -/
theorem dhIdealView_no_prob_ge {P : Cslib.Crypto.MachineProtocol}
    (hShape : P.Shape) (hDH : P.DHStyle)
    {t σY σN L : ℕ → ℕ} {S : Set Triple} (hS : ∀ π x : List Bool, (π, x, x) ∈ S)
    (hLκ : ∀ κ, L κ ≤ κ)
    (hL : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, σN n + C ≤ L n) :
    ∀ᶠ κ in Filter.atTop,
      (31 / 32 : ℝ≥0∞) ≤
        (Cslib.Crypto.KeyExchange.idealView (fun _ => Cslib.Crypto.paddedUniformKey L κ)
          (P.toKeyExchange.execute κ)).toOuterMeasure
          {v | (v.transcript, v.key, v.key) ∈ ((RIKtP t σY σN).restrict S).no ∧
            (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2} := by
  filter_upwards [hL (Cslib.Kolmogorov.copyOverhead + 5)] with κ hgap
  let F : List Bool → List Bool := fun r =>
    Cslib.Crypto.encBitsTriple
      (let f := r.take (P.coinsA κ + P.coinsB κ)
       let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
       (o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false,
         r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false))
  let A : Set (List Bool) := {r |
    (let f := r.take (P.coinsA κ + P.coinsB κ)
     let o := P.outcome κ (f.take (P.coinsA κ)) (f.drop (P.coinsA κ))
     (o.1, r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false,
       r.drop (P.coinsA κ + P.coinsB κ) ++ List.replicate (κ - L κ) false)) ∈
        ((RIKtP t σY σN).restrict S).no ∧
      (F r).length = 5 * κ + 2}
  have hF : Set.InjOn F {r | r.length = P.coinsA κ + P.coinsB κ + L κ} := by
    simpa [F] using dh_ideal_view_tape_injective_of_dh_style hDH κ
  have hgood : ∀ r, r.length = P.coinsA κ + P.coinsB κ + L κ →
      ((P.coinsA κ + P.coinsB κ + L κ - 5 : ℕ) : ℕ∞) ≤ plain (F r) → r ∈ A := by
    intro r hr hp
    apply dh_ideal_view_no_and_length_of_incompressible_tape hShape hDH hS hLκ κ hgap r hr
    simpa [F] using hp
  have hcount := uniformList_good_prob_ge_of_injective hF hgood
  change (31 / 32 : ℝ≥0∞) ≤
    (Cslib.Crypto.KeyExchange.idealView (fun _ => Cslib.Crypto.paddedUniformKey L κ)
      (P.toKeyExchange.execute κ)).toOuterMeasure _
  rw [Cslib.Kolmogorov.idealView_execute_eq]
  rw [PMF.toOuterMeasure_map_apply]
  simpa [A, F] using hcount

/-- The eavesdropper that runs a verifier `M` on `(π, k, k)` for the view `(π, k)`. -/
def dhEavesdropper (M : Triple → Cslib.ProbComp Bool) :
    Cslib.Crypto.KeyExchange.Eavesdropper (List Bool) (fun _ => List Bool) :=
  fun _ v => M (v.transcript, v.key, v.key)

/-- The eavesdropper built from a probabilistic polynomial-time verifier is probabilistic
polynomial-time. -/
theorem isPPT_dhEavesdropper {M : Triple → Cslib.ProbComp Bool}
    (hM : Cslib.Probability.IsPPTOn Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool M) :
    (dhEavesdropper M).IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits) := by
  have hk := Cslib.Crypto.KeyExchange.encView_key_polyTime Turing.MultiTapeTM.encBits
    (fun _ => Turing.MultiTapeTM.encBits)
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary _)
  have htr := Cslib.Crypto.KeyExchange.encView_transcript_polyTime Turing.MultiTapeTM.encBits
    (fun _ => Turing.MultiTapeTM.encBits)
    (Turing.MultiTapeTM.ComputableInPolyTime.snd Turing.MultiTapeTM.encUnary _)
  exact hM.preprocess (htr.prod (hk.prod hk))

/-- Advantage on a good slice: if `M` is correct with probability at least `2/3` on every
promise instance of `Q` of encoded length `5 κ + 2`, the real view gives a yes-instance of that
length with probability at least `1 - 1/32 - disagreement κ` with `disagreement κ ≤ 1/100`, and
the ideal view gives a no-instance of that length with probability at least `31/32`, then the
eavesdropper built from `M` has advantage at least `1/4` at `κ`. -/
theorem dhEavesdropper_advantage_ge {P : Cslib.Crypto.MachineProtocol}
    {Q : Cslib.Complexity.PromiseProblem Triple} {L : ℕ → ℕ}
    {M : Triple → Cslib.ProbComp Bool} {κ : ℕ}
    (hdis : P.toKeyExchange.disagreement κ ≤ 1 / 100)
    (hyes : (1 : ℝ≥0∞) - 1 / 32 - P.toKeyExchange.disagreement κ ≤
      (Cslib.Crypto.KeyExchange.realView (P.toKeyExchange.execute κ)).toOuterMeasure
        {v | (v.transcript, v.key, v.key) ∈ Q.yes ∧
          (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2})
    (hno : (31 / 32 : ℝ≥0∞) ≤
      (Cslib.Crypto.KeyExchange.idealView (fun _ => Cslib.Crypto.paddedUniformKey L κ)
        (P.toKeyExchange.execute κ)).toOuterMeasure
        {v | (v.transcript, v.key, v.key) ∈ Q.no ∧
          (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2})
    (hslice : ∀ a : Triple, (Cslib.Crypto.encBitsTriple a).length = 5 * κ + 2 →
      (a ∈ Q.yes → (2 / 3 : ℝ≥0∞) ≤ (Cslib.ProbComp.eval (M a)) true) ∧
      (a ∈ Q.no → (2 / 3 : ℝ≥0∞) ≤ (Cslib.ProbComp.eval (M a)) false)) :
    (1 / 4 : ℝ≥0) ≤
      Cslib.Crypto.Game.advantage
        (P.toKeyExchange.realGame (dhEavesdropper M) κ)
        (P.toKeyExchange.idealGame (fun n _ => Cslib.Crypto.paddedUniformKey L n)
          (dhEavesdropper M) κ) := by
  let V := Cslib.Crypto.KeyExchange.View (List Bool) fun _ => List Bool
  let ρ : PMF V := Cslib.Crypto.KeyExchange.realView (P.toKeyExchange.execute κ)
  let ι : PMF V := Cslib.Crypto.KeyExchange.idealView
    (fun _ => Cslib.Crypto.paddedUniformKey L κ) (P.toKeyExchange.execute κ)
  let f : V → PMF Bool := fun v => Cslib.ProbComp.eval (M (v.transcript, v.key, v.key))
  let Y : Set V := {v | (v.transcript, v.key, v.key) ∈ Q.yes ∧
    (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2}
  let N : Set V := {v | (v.transcript, v.key, v.key) ∈ Q.no ∧
    (Cslib.Crypto.encBitsTriple (v.transcript, v.key, v.key)).length = 5 * κ + 2}
  have hRealGame : P.toKeyExchange.realGame (dhEavesdropper M) κ = ρ.bind f := rfl
  have hIdealGame : P.toKeyExchange.idealGame
      (fun n _ => Cslib.Crypto.paddedUniformKey L n) (dhEavesdropper M) κ = ι.bind f := rfl
  have hbase : (1 : ℝ≥0∞) - 1 / 32 - 1 / 100 ≤
      (1 : ℝ≥0∞) - 1 / 32 - P.toKeyExchange.disagreement κ := by
    exact tsub_le_tsub_left hdis (1 - 1 / 32)
  have hsmallLoss : (1 : ℝ≥0∞) / 100 ≤ 1 / 32 :=
    ENNReal.div_le_div_left (by norm_num : (32 : ℝ≥0∞) ≤ 100) 1
  have hloss : (1 : ℝ≥0∞) / 32 + 1 / 100 ≤ 1 / 16 := by
    calc
      (1 : ℝ≥0∞) / 32 + 1 / 100 ≤ 1 / 32 + 1 / 32 :=
        by gcongr
      _ = 2 / 32 := by rw [ENNReal.div_add_div_same]; norm_num
      _ = 1 / 16 := by
        exact (ENNReal.div_eq_div_iff (a := (16 : ℝ≥0∞)) (b := (32 : ℝ≥0∞))
          (c := (2 : ℝ≥0∞)) (d := (1 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top
          (by norm_num) ENNReal.ofNat_ne_top).2 (by norm_num)
  have hbaseTight : (15 : ℝ≥0∞) / 16 ≤ 1 - 1 / 32 - 1 / 100 := by
    have htotal : (1 : ℝ≥0∞) / 32 + 1 / 100 + 15 / 16 ≤ 1 := by
      calc
        (1 : ℝ≥0∞) / 32 + 1 / 100 + 15 / 16 ≤ 1 / 16 + 15 / 16 :=
          add_le_add hloss le_rfl
        _ = 1 := by
          calc
            (1 : ℝ≥0∞) / 16 + 15 / 16 = 16 / 16 := by
              rw [ENNReal.div_add_div_same]
              norm_num
            _ = 1 := ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top
    have hlossFinite : (1 : ℝ≥0∞) / 32 + 1 / 100 ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num),
        ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)⟩
    calc
      (15 : ℝ≥0∞) / 16 ≤ 1 - ((1 : ℝ≥0∞) / 32 + 1 / 100) :=
        ENNReal.le_sub_of_add_le_left hlossFinite (by simpa [add_comm, add_left_comm,
          add_assoc] using htotal)
      _ = 1 - 1 / 32 - 1 / 100 := by rw [← tsub_add_eq_tsub_tsub]
  have hrealPoint : ∀ v, Y.indicator ρ v * (2 / 3 : ℝ≥0∞) ≤ ρ v * f v true := by
    intro v
    by_cases hv : v ∈ Y
    · have hcorrect := (hslice (v.transcript, v.key, v.key) hv.2).1 hv.1
      rw [Set.indicator_of_mem hv]
      exact mul_le_mul_of_nonneg_left hcorrect (by positivity)
    · rw [Set.indicator_of_notMem hv]
      simp
  have hrealBound : (ρ.toOuterMeasure Y) * (2 / 3 : ℝ≥0∞) ≤ (ρ.bind f) true := by
    rw [PMF.bind_apply]
    calc
      ρ.toOuterMeasure Y * (2 / 3 : ℝ≥0∞) =
          ∑' v, Y.indicator ρ v * (2 / 3 : ℝ≥0∞) := by
            rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
      _ ≤ ∑' v, ρ v * f v true := tsum_le_tsum hrealPoint
  have hRealProb : (2 / 3 : ℝ≥0∞) * (15 / 16 : ℝ≥0∞) ≤
      (P.toKeyExchange.realGame (dhEavesdropper M) κ) true := by
    rw [hRealGame]
    calc
      (2 / 3 : ℝ≥0∞) * (15 / 16 : ℝ≥0∞) ≤
          (2 / 3 : ℝ≥0∞) * ρ.toOuterMeasure Y :=
            mul_le_mul_of_nonneg_left (hbaseTight.trans (hbase.trans hyes))
              (by positivity)
      _ = ρ.toOuterMeasure Y * (2 / 3 : ℝ≥0∞) := by ac_rfl
      _ ≤ (ρ.bind f) true := hrealBound
  have hsumBool (v : V) : f v true + f v false = 1 := by
    calc
      f v true + f v false = f v false + f v true := add_comm _ _
      _ = 1 := by simpa only [tsum_bool] using (f v).tsum_coe
  have hthirdFinite : (2 / 3 : ℝ≥0∞) ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have hthirdSub : (1 : ℝ≥0∞) - 2 / 3 = 1 / 3 := by
    apply ENNReal.sub_eq_of_eq_add hthirdFinite
    calc
      (1 : ℝ≥0∞) = 3 / 3 := (ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top).symm
      _ = 1 / 3 + 2 / 3 := by rw [ENNReal.div_add_div_same]; norm_num
  have hidealPoint : ∀ v,
      ι v * f v true ≤ ι v * (1 / 3 : ℝ≥0∞) + Nᶜ.indicator ι v := by
    intro v
    by_cases hv : v ∈ N
    · have hcorrect := (hslice (v.transcript, v.key, v.key) hv.2).2 hv.1
      have hsum : (2 / 3 : ℝ≥0∞) + f v true ≤ 1 := by
        calc
          (2 / 3 : ℝ≥0∞) + f v true ≤ f v false + f v true :=
            add_le_add hcorrect le_rfl
          _ = 1 := by simpa [add_comm] using hsumBool v
      have hsmall : f v true ≤ (1 / 3 : ℝ≥0∞) := by
        calc
          f v true ≤ 1 - (2 / 3 : ℝ≥0∞) :=
            ENNReal.le_sub_of_add_le_left hthirdFinite hsum
          _ = 1 / 3 := hthirdSub
      have hnot : v ∉ Nᶜ := by simpa using hv
      rw [Set.indicator_of_notMem hnot]
      calc
        ι v * f v true ≤ ι v * (1 / 3 : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = ι v * (1 / 3 : ℝ≥0∞) + 0 := by simp
    · have hone : f v true ≤ 1 := PMF.coe_le_one (f v) true
      have hmul : ι v * f v true ≤ ι v := by
        calc
          ι v * f v true ≤ ι v * 1 :=
            mul_le_mul_of_nonneg_left hone (by positivity)
          _ = ι v := by simp
      have hvN : v ∈ Nᶜ := Set.mem_compl hv
      rw [Set.indicator_of_mem hvN]
      calc
        ι v * f v true ≤ ι v := hmul
        _ ≤ ι v + ι v * (1 / 3 : ℝ≥0∞) := le_add_right le_rfl
        _ = ι v * (1 / 3 : ℝ≥0∞) + ι v := by ac_rfl
  have hidealBound : (ι.bind f) true ≤ 1 / 3 + ι.toOuterMeasure Nᶜ := by
    rw [PMF.bind_apply]
    calc
      ∑' v, ι v * f v true ≤
          ∑' v, (ι v * (1 / 3 : ℝ≥0∞) + Nᶜ.indicator ι v) :=
        tsum_le_tsum hidealPoint
      _ = (∑' v, ι v * (1 / 3 : ℝ≥0∞)) + ∑' v, Nᶜ.indicator ι v := tsum_add
      _ = 1 / 3 + ι.toOuterMeasure Nᶜ := by
        rw [ENNReal.tsum_mul_right, ι.tsum_coe, one_mul, ← PMF.toOuterMeasure_apply]
  have hNleOne : ι.toOuterMeasure N ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc
      ∑' v, N.indicator ι v ≤ ∑' v, ι v := by
        refine tsum_le_tsum ?_
        intro v
        by_cases hv : v ∈ N <;> simp [hv]
      _ = 1 := ι.tsum_coe
  have hNfinite : ι.toOuterMeasure N ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hNleOne
  have hNsum : ι.toOuterMeasure N + ι.toOuterMeasure Nᶜ = 1 := by
    calc
      ι.toOuterMeasure N + ι.toOuterMeasure Nᶜ =
          ∑' v, (N.indicator ι v + Nᶜ.indicator ι v) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_add]
      _ = ∑' v, ι v := by
        refine tsum_congr fun v => ?_
        exact congrFun (Set.indicator_self_add_compl N ι) v
      _ = 1 := ι.tsum_coe
  have hNcomp : ι.toOuterMeasure Nᶜ ≤ 1 / 32 := by
    have hsub : ι.toOuterMeasure Nᶜ ≤ 1 - ι.toOuterMeasure N :=
      ENNReal.le_sub_of_add_le_left hNfinite (le_of_eq hNsum)
    calc
      ι.toOuterMeasure Nᶜ ≤ 1 - ι.toOuterMeasure N := hsub
      _ ≤ 1 - (31 / 32 : ℝ≥0∞) := tsub_le_tsub_left hno 1
      _ = 1 / 32 := by
        apply ENNReal.sub_eq_of_eq_add
          (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num))
        calc
          (1 : ℝ≥0∞) = 32 / 32 :=
            (ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top).symm
          _ = 1 / 32 + 31 / 32 := by rw [ENNReal.div_add_div_same]; norm_num
  have hIdealProb : (P.toKeyExchange.idealGame
      (fun n _ => Cslib.Crypto.paddedUniformKey L n) (dhEavesdropper M) κ) true ≤
        (1 / 3 + 1 / 32 : ℝ≥0∞) := by
    rw [hIdealGame]
    calc
      (ι.bind f) true ≤ 1 / 3 + ι.toOuterMeasure Nᶜ := hidealBound
      _ ≤ 1 / 3 + 1 / 32 := add_le_add le_rfl hNcomp
  have hRealProbR : (2 / 3 : ℝ) * (15 / 16 : ℝ) ≤
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.realGame (dhEavesdropper M) κ) : ℝ) := by
    rw [Cslib.Crypto.Game.coe_succProbability]
    have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hRealProb
    simpa [ENNReal.toReal_mul, ENNReal.toReal_div] using h
  have hthirdFinite' : (1 : ℝ≥0∞) / 3 ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have h32Finite : (1 : ℝ≥0∞) / 32 ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have hIdealBoundFinite : (1 : ℝ≥0∞) / 3 + 1 / 32 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hthirdFinite', h32Finite⟩
  have hIdealProbR :
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.idealGame (fun n _ => Cslib.Crypto.paddedUniformKey L n)
          (dhEavesdropper M) κ) : ℝ) ≤ 1 / 3 + 1 / 32 := by
    rw [Cslib.Crypto.Game.coe_succProbability]
    have h := ENNReal.toReal_mono hIdealBoundFinite hIdealProb
    rw [ENNReal.toReal_add hthirdFinite' h32Finite, ENNReal.toReal_div,
      ENNReal.toReal_div] at h
    simpa using h
  have hAdvReal : (1 / 4 : ℝ) ≤
      (Cslib.Crypto.Game.advantage
        (P.toKeyExchange.realGame (dhEavesdropper M) κ)
        (P.toKeyExchange.idealGame (fun n _ => Cslib.Crypto.paddedUniformKey L n)
          (dhEavesdropper M) κ) : ℝ) := by
    rw [Cslib.Crypto.Game.coe_advantage]
    have hdiff : (1 / 4 : ℝ) ≤
      (Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.realGame (dhEavesdropper M) κ) : ℝ) -
      Cslib.Crypto.Game.succProbability
        (P.toKeyExchange.idealGame (fun n _ => Cslib.Crypto.paddedUniformKey L n)
          (dhEavesdropper M) κ) := by
      linarith
    exact le_trans hdiff (le_abs_self _)
  exact NNReal.coe_le_coe.mp hAdvReal

/-- Good slices of an equal-length promise problem: if every promise instance of `Q` is a triple
of equal-length words and `Q ∈ IoPromiseBPP`, then some probabilistic polynomial-time `M` is
correct with probability at least `2/3` on all promise instances of encoded length `5 κ + 2`, for
infinitely many `κ`. -/
theorem frequently_slice_of_mem_ioPromiseBPP {Q : Cslib.Complexity.PromiseProblem Triple}
    (hQ : ∀ a ∈ Q.promise, a.1.length = a.2.1.length ∧ a.2.1.length = a.2.2.length)
    (h : Q ∈ Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple) :
    ∃ M : Triple → Cslib.ProbComp Bool,
      Cslib.Probability.IsPPTOn Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBool M ∧
      ∃ᶠ κ in Filter.atTop, ∀ a : Triple, (Cslib.Crypto.encBitsTriple a).length = 5 * κ + 2 →
        (a ∈ Q.yes → (2 / 3 : ℝ≥0∞) ≤ (Cslib.ProbComp.eval (M a)) true) ∧
        (a ∈ Q.no → (2 / 3 : ℝ≥0∞) ≤ (Cslib.ProbComp.eval (M a)) false) := by
  change ∃ (p : Polynomial ℕ) (V : Triple × List Bool → Bool),
    Turing.MultiTapeTM.ComputableInPolyTime V
      (Turing.MultiTapeTM.encProd Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool ∧
    ∃ᶠ m in Filter.atTop,
      (Q.restrict
        (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).promise.Nonempty ∧
      (Q.restrict
        (Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m)).SolvesWithBoundedError
        Cslib.Crypto.encBitsTriple p V at h
  rcases h with ⟨p, V, hV, hfreq⟩
  let M : Triple → Cslib.ProbComp Bool := fun a =>
    (fun w => V (a, w)) <$> Cslib.BitString.sampleList
      (p.eval (Cslib.Crypto.encBitsTriple a).length)
  refine ⟨M, Cslib.Probability.isPPTOn_sampleVerify p hV, ?_⟩
  apply Filter.frequently_atTop.mpr
  intro K
  obtain ⟨m, hmK, hdata⟩ := Filter.frequently_atTop.mp hfreq (5 * K + 2)
  rcases hdata with ⟨hne, hsolve⟩
  rcases hne with ⟨a, ha⟩
  change a ∈ (Q.yes ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m) ∪
    (Q.no ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m) at ha
  have haPromise : a ∈ Q.promise := by
    change a ∈ Q.yes ∪ Q.no
    exact ha.elim (fun hy => Or.inl hy.1) (fun hn => Or.inr hn.1)
  have haLength : (Cslib.Crypto.encBitsTriple a).length = m := by
    rcases ha with ha | ha
    · simpa [Cslib.Complexity.lengthSlice] using ha.2
    · simpa [Cslib.Complexity.lengthSlice] using ha.2
  have heqLength := hQ a haPromise
  have hencLength : (Cslib.Crypto.encBitsTriple a).length = 5 * a.1.length + 2 := by
    simp [Cslib.Crypto.encBitsTriple, Turing.MultiTapeTM.encProd_apply,
      Turing.MultiTapeTM.encBits_apply, Cslib.Encoding.length_delimit, heqLength.1,
      heqLength.2]
    omega
  have hmEq : m = 5 * a.1.length + 2 := haLength.symm.trans hencLength
  refine ⟨a.1.length, ?_, ?_⟩
  · omega
  · intro b hb
    have hbM : (Cslib.Crypto.encBitsTriple b).length = m := by omega
    constructor
    · intro hbYes
      have hbounded := (hsolve b).1 ?_
      · have hcount := Cslib.Complexity.boundedErrorAt_true_iff.mp hbounded
        change (2 : ℝ≥0∞) / 3 ≤ (Cslib.ProbComp.eval (M b)) true
        rw [show Cslib.ProbComp.eval (M b) =
          (Cslib.BitString.uniformList (p.eval (Cslib.Crypto.encBitsTriple b).length)).map
            (fun w => V (b, w)) by simp [M]]
        rw [Cslib.Complexity.uniformList_acceptCount]
        exact ENNReal.two_div_three_le_natCast_div_two_pow_iff.mpr hcount
      · change b ∈ Q.yes ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m
        exact ⟨hbYes, by simpa [Cslib.Complexity.lengthSlice] using hbM⟩
    · intro hbNo
      have hbounded := (hsolve b).2 ?_
      · change (2 : ℝ≥0∞) / 3 ≤ (Cslib.ProbComp.eval (M b)) false
        rw [show Cslib.ProbComp.eval (M b) =
          (Cslib.BitString.uniformList (p.eval (Cslib.Crypto.encBitsTriple b).length)).map
            (fun w => V (b, w)) by simp [M]]
        rw [Cslib.BitString.uniformList_map_apply]
        apply ENNReal.two_div_three_le_natCast_div_two_pow_iff.mpr
        exact hbounded
      · change b ∈ Q.no ∩ Cslib.Complexity.lengthSlice Cslib.Crypto.encBitsTriple m
        exact ⟨hbNo, by simpa [Cslib.Complexity.lengthSlice] using hbM⟩

/-- Diffie–Hellman-style key agreement implies hardness of `RIKtP`: let `P` be a
Diffie–Hellman-style protocol of the right shape with eventual disagreement at most `1/100` and
time eventually at most `t`, real-or-random secure against the padded uniform key of length
`L κ ≤ κ`, and let the thresholds satisfy, for every `C`, eventually
`2 |sdNat n| + C ≤ σY n`, `2 |sdNat n| + |sdNat (2 n)| + C ≤ σN n` and `σN n + C ≤ L n`. Then
`RIKtP t σY σN`, restricted to any set containing all triples `(π, x, x)`, is not in
`IoPromiseBPP`. -/
theorem RIKtP.restrict_not_mem_ioPromiseBPP_of_dhStyle
    {P : Cslib.Crypto.MachineProtocol} (hShape : P.Shape) (hDH : P.DHStyle)
    {t σY σN L : ℕ → ℕ} {S : Set Triple} (hS : ∀ π x : List Bool, (π, x, x) ∈ S)
    (hagree : ∀ᶠ κ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 100)
    (ht : ∀ᶠ κ in Filter.atTop, P.time κ ≤ t κ)
    (hLκ : ∀ κ, L κ ≤ κ)
    (hSec : P.toKeyExchange.EavSecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ _ => Cslib.Crypto.paddedUniformKey L κ))
    (hY : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, 2 * (sdNat n).length + C ≤ σY n)
    (hN : ∀ C : ℕ, ∀ᶠ n in Filter.atTop,
      2 * (sdNat n).length + (sdNat (2 * n)).length + C ≤ σN n)
    (hL : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, σN n + C ≤ L n) :
    (RIKtP t σY σN).restrict S ∉ Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  intro hmem
  have hQ : ∀ a ∈ ((RIKtP t σY σN).restrict S).promise,
      a.1.length = a.2.1.length ∧ a.2.1.length = a.2.2.length := by
    rintro a (⟨⟨⟨h1, h2, -⟩, -⟩, -⟩ | ⟨⟨h1, h2, -⟩, -⟩) <;> exact ⟨h1, h2⟩
  obtain ⟨M, hM, hfreq⟩ := frequently_slice_of_mem_ioPromiseBPP hQ hmem
  have hneg := hSec (dhEavesdropper M) (isPPT_dhEavesdropper hM)
  have h5 := (Cslib.Crypto.negligible_iff_eventually_le_inv_polynomial.mp hneg)
    (fun _ => 5) (by fun_prop) (fun _ => by norm_num)
  obtain ⟨κ, hH, hdis, hyes, hno, hadv⟩ := (hfreq.and_eventually (hagree.and
    ((dhRealView_yes_prob_ge hShape hDH hS ht hY hN).and
      ((dhIdealView_no_prob_ge (σY := σY) (t := t) hShape hDH hS hLκ hL).and h5)))).exists
  have h4 := NNReal.coe_le_coe.mpr (dhEavesdropper_advantage_ge hdis hyes hno hH)
  push_cast at h4 hadv
  linarith

/-- The `QDelta`-restricted form: under the hypotheses of
`RIKtP.restrict_not_mem_ioPromiseBPP_of_dhStyle`, `RIKtP t σY σN` restricted to `QDelta t Δ` is
not in `IoPromiseBPP`, for every `Δ`. -/
theorem RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_dhStyle
    {P : Cslib.Crypto.MachineProtocol} (hShape : P.Shape) (hDH : P.DHStyle)
    {t σY σN L Δ : ℕ → ℕ}
    (hagree : ∀ᶠ κ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 100)
    (ht : ∀ᶠ κ in Filter.atTop, P.time κ ≤ t κ)
    (hLκ : ∀ κ, L κ ≤ κ)
    (hSec : P.toKeyExchange.EavSecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ _ => Cslib.Crypto.paddedUniformKey L κ))
    (hY : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, 2 * (sdNat n).length + C ≤ σY n)
    (hN : ∀ C : ℕ, ∀ᶠ n in Filter.atTop,
      2 * (sdNat n).length + (sdNat (2 * n)).length + C ≤ σN n)
    (hL : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, σN n + C ≤ L n) :
    (RIKtP t σY σN).restrict (QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple :=
  RIKtP.restrict_not_mem_ioPromiseBPP_of_dhStyle hShape hDH (fun _ _ => Or.inl rfl)
    hagree ht hLκ hSec hY hN hL

/-- The unrestricted form with full-length keys: let `P` be a Diffie–Hellman-style protocol of
the right shape with negligible disagreement, secure against the uniform ideal key of length `κ`,
with time eventually at most `t`, and let the thresholds satisfy, for every `C`, eventually
`2 |sdNat n| + C ≤ σY n`, `2 |sdNat n| + |sdNat (2 n)| + C ≤ σN n` and `σN n + C ≤ n`. Then
`RIKtP t σY σN` is not in `IoPromiseBPP`. -/
theorem RIKtP.not_mem_ioPromiseBPP_of_dhStyle
    {P : Cslib.Crypto.MachineProtocol} (hShape : P.Shape) (hDH : P.DHStyle)
    (hCorr : Cslib.Crypto.Negligible (fun κ => (P.toKeyExchange.disagreement κ).toNNReal))
    (hSec : P.toKeyExchange.EavSecureBits Turing.MultiTapeTM.encBits)
    {t σY σN : ℕ → ℕ} (ht : ∀ᶠ n in Filter.atTop, P.time n ≤ t n)
    (hY : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, 2 * (sdNat n).length + C ≤ σY n)
    (hN : ∀ C : ℕ, ∀ᶠ n in Filter.atTop,
      2 * (sdNat n).length + (sdNat (2 * n)).length + C ≤ σN n)
    (hNup : ∀ C : ℕ, ∀ᶠ n in Filter.atTop, σN n + C ≤ n) :
    RIKtP t σY σN ∉ Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  have hres : (RIKtP t σY σN).restrict Set.univ = RIKtP t σY σN := by
    ext <;> simp
  have hagree : ∀ᶠ κ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 100 := by
    filter_upwards [(Cslib.Crypto.negligible_iff_eventually_le_inv_polynomial.mp hCorr)
      (fun _ => 100) (by fun_prop) (fun _ => by norm_num)] with κ hκ
    have hle : P.toKeyExchange.disagreement κ ≤ 1 :=
      (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
    have hne : P.toKeyExchange.disagreement κ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    rw [← ENNReal.coe_toNNReal hne]
    have : (P.toKeyExchange.disagreement κ).toNNReal ≤ 1 / 100 := by
      rw [← NNReal.coe_le_coe]; push_cast at hκ ⊢; linarith
    calc ((P.toKeyExchange.disagreement κ).toNNReal : ℝ≥0∞) ≤ ((1 / 100 : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.mpr this
      _ = 1 / 100 := by simp
  have hSec' : P.toKeyExchange.EavSecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ _ => Cslib.Crypto.paddedUniformKey id κ) := by
    have : (fun κ (_ : List Bool) => Cslib.Crypto.paddedUniformKey id κ) =
        fun n _ => Cslib.BitString.uniformList n := by
      funext κ _; exact Cslib.Crypto.paddedUniformKey_id κ
    rw [this]; exact hSec
  have := RIKtP.restrict_not_mem_ioPromiseBPP_of_dhStyle (S := Set.univ) (L := id) hShape hDH
    (fun _ _ => trivial) hagree ht (fun _ => le_rfl) hSec' hY hN hNup
  rwa [hres] at this

/-- Logarithmic thresholds with full-length keys: under the protocol hypotheses of
`RIKtP.not_mem_ioPromiseBPP_of_dhStyle`, for real `c₁ > 2` and `c₂ > 3`,
`RIKtP t ⌊c₁ log₂ n⌋ ⌊c₂ log₂ n⌋` is not in `IoPromiseBPP`. -/
theorem RIKtP.not_mem_ioPromiseBPP_of_dhStyle_log
    {P : Cslib.Crypto.MachineProtocol} (hShape : P.Shape) (hDH : P.DHStyle)
    (hCorr : Cslib.Crypto.Negligible (fun κ => (P.toKeyExchange.disagreement κ).toNNReal))
    (hSec : P.toKeyExchange.EavSecureBits Turing.MultiTapeTM.encBits)
    {t : ℕ → ℕ} (ht : ∀ᶠ n in Filter.atTop, P.time n ≤ t n)
    {c1 c2 : ℝ} (hc1 : 2 < c1) (hc2 : 3 < c2) :
    RIKtP t (logThreshold c1) (logThreshold c2) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  refine RIKtP.not_mem_ioPromiseBPP_of_dhStyle hShape hDH hCorr hSec ht (fun C => ?_)
    (fun C => ?_) (fun C => eventually_logThreshold_add_le_self c2 C)
  · filter_upwards [eventually_length_sdNat_le_logb 1 one_pos (ε := (c1 - 2) / 2)
      (by linarith) C] with n hn
    rw [one_mul] at hn
    apply Nat.le_floor
    push_cast at hn ⊢
    nlinarith
  · filter_upwards [eventually_length_sdNat_le_logb 1 one_pos (ε := (c2 - 3) / 3)
      (by linarith) C, eventually_length_sdNat_le_logb 2 two_pos (ε := (c2 - 3) / 3)
      (by linarith) 0] with n hn hn2
    rw [one_mul] at hn
    apply Nat.le_floor
    push_cast at hn hn2 ⊢
    nlinarith

/-- Logarithmic thresholds with short keys: under the protocol hypotheses of
`RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_dhStyle`, for real `2 < c₁`, `3 < c₂ < d` and a
padded key length `L ≤ id` with eventually `d log₂ n ≤ L n`,
`RIKtP t ⌊c₁ log₂ n⌋ ⌊c₂ log₂ n⌋` restricted to `QDelta t Δ` is not in `IoPromiseBPP`. -/
theorem RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_dhStyle_log
    {P : Cslib.Crypto.MachineProtocol} (hShape : P.Shape) (hDH : P.DHStyle)
    {t L Δ : ℕ → ℕ}
    (hagree : ∀ᶠ κ in Filter.atTop, P.toKeyExchange.disagreement κ ≤ 1 / 100)
    (ht : ∀ᶠ κ in Filter.atTop, P.time κ ≤ t κ)
    (hLκ : ∀ κ, L κ ≤ κ)
    (hSec : P.toKeyExchange.EavSecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ _ => Cslib.Crypto.paddedUniformKey L κ))
    {c1 c2 d : ℝ} (hc1 : 2 < c1) (hc2 : 3 < c2) (hd : c2 < d)
    (hLd : ∀ᶠ n : ℕ in Filter.atTop, d * Real.logb 2 n ≤ L n) :
    (RIKtP t (logThreshold c1) (logThreshold c2)).restrict (QDelta t Δ) ∉
      Cslib.Complexity.IoPromiseBPP Cslib.Crypto.encBitsTriple := by
  refine RIKtP.restrict_QDelta_not_mem_ioPromiseBPP_of_dhStyle hShape hDH hagree ht hLκ hSec
    (fun C => ?_) (fun C => ?_) (fun C => ?_)
  · filter_upwards [eventually_length_sdNat_le_logb 1 one_pos (ε := (c1 - 2) / 2)
      (by linarith) C] with n hn
    rw [one_mul] at hn
    apply Nat.le_floor
    push_cast at hn ⊢
    nlinarith
  · filter_upwards [eventually_length_sdNat_le_logb 1 one_pos (ε := (c2 - 3) / 3)
      (by linarith) C, eventually_length_sdNat_le_logb 2 two_pos (ε := (c2 - 3) / 3)
      (by linarith) 0] with n hn hn2
    rw [one_mul] at hn
    apply Nat.le_floor
    push_cast at hn hn2 ⊢
    nlinarith
  · have hlog : Filter.Tendsto (fun n : ℕ => Real.logb 2 n) Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hLd, hlog.eventually_ge_atTop ((C : ℝ) / (d - c2))] with n hn hl
    have h1 := logThreshold_le_real c2 (by linarith) n
    have hdc : 0 < d - c2 := by linarith
    have : (C : ℝ) ≤ (d - c2) * Real.logb 2 n := by
      rw [div_le_iff₀ hdc] at hl; linarith
    exact_mod_cast (show ((logThreshold c2 n + C : ℕ) : ℝ) ≤ L n by push_cast; linarith)

end Cslib.Kolmogorov
