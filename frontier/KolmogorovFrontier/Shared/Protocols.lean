/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.KeyExchange.KeyGuessing
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Probability.BitString
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import KolmogorovFrontier.RandomStringsOracle.Kolmogorov.EnumerationBound
public import KolmogorovFrontier.Shared.InteractiveModel

/-!
# Key-agreement protocols

Disagreement probability, bounded-error agreement, and eventual bounds on the success of key
guessers for key-exchange protocols. Machine-level protocols are pairs of party descriptions run
by the clocked interaction model on the security parameter and private coins; key agreement exists
if some polynomial-time machine-level protocol has negligible disagreement and is secure against
polynomial-time key guessers. Alternating protocols are a functional model with one message bit
per round.

## Main definitions

* `Cslib.Crypto.KeyExchange.disagreement`, `Cslib.Crypto.KeyExchange.CorrectWithError`,
  `Cslib.Crypto.KeyExchange.GuessBound`.
* `Cslib.Crypto.MachineProtocol` with `outcome`, `toKeyExchange`, `IsPoly`, `FixedLength`,
  `msgLen`, `keyLen`.
* `Cslib.Crypto.KeyAgreementExists`.
* `Cslib.Crypto.AltProtocol` with `transcript`, `run`, `toKeyExchange`, `IsPoly`, `KeyLength`,
  `OneBit`.

## Main results

* `Cslib.Crypto.KeyExchange.AnonKESecure.guessBound`: security against key guessers gives every
  inverse-polynomial guessing bound.
* `Cslib.Crypto.AltProtocol.computableInPolyTime_run`: polynomial-time alternating protocols run
  in polynomial time.

## References

* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Definition 2.11.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Crypto.KeyExchange

/-- The probability that the two parties output different keys on security parameter `n`. -/
noncomputable def disagreement {T : Type} {K : T → Type}
    (protocol : KeyExchange T K) (n : ℕ) : ℝ≥0∞ :=
  (protocol.execute n).toOuterMeasure {o | o.aliceKey ≠ o.bobKey}

/-- The keys disagree with probability at most `δ n` on every security parameter `n`. -/
def CorrectWithError {T : Type} {K : T → Type}
    (protocol : KeyExchange T K) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ n, protocol.disagreement n ≤ δ n

/-- Exact agreement is agreement with error `0`. -/
theorem correct_iff_correctWithError_zero {T : Type} {K : T → Type}
    (protocol : KeyExchange T K) :
    protocol.Correct ↔ protocol.CorrectWithError 0 := by
  constructor
  · intro h n
    change protocol.disagreement n ≤ 0
    unfold disagreement
    apply le_of_eq
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    apply Set.disjoint_left.mpr
    intro o ho hne
    exact hne (h n o ho)
  · intro h n o ho
    have hzero : protocol.disagreement n = 0 := le_antisymm (h n) zero_le
    have hdis : Disjoint (protocol.execute n).support
        {o' | o'.aliceKey ≠ o'.bobKey} := by
      apply (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp
      simpa [disagreement] using hzero
    have hnot : ¬ o.aliceKey ≠ o.bobKey := by
      exact Set.disjoint_left.mp hdis ho
    exact not_ne_iff.mp hnot

/-- Every polynomial-time key guesser eventually guesses the key with probability at most
`bound n`. -/
def GuessBound {T : Type} {K : T → Type} [∀ t, DecidableEq (K t)]
    (protocol : KeyExchange T K) (encT : T ↪ List Bool) (encK : (t : T) → K t ↪ List Bool)
    (bound : ℕ → ℝ) : Prop :=
  ∀ adversary : KeyGuesser T K, adversary.IsPPT encT encK →
    ∀ᶠ n in Filter.atTop, (Game.succProbability (protocol.anonKEGame adversary n) : ℝ) ≤ bound n

/-- A guessing bound may be replaced by an eventually larger one. -/
theorem GuessBound.mono_eventually {T : Type} {K : T → Type} [∀ t, DecidableEq (K t)]
    {protocol : KeyExchange T K} {encT : T ↪ List Bool} {encK : (t : T) → K t ↪ List Bool}
    {b b' : ℕ → ℝ} (h : protocol.GuessBound encT encK b)
    (hb : ∀ᶠ n in Filter.atTop, b n ≤ b' n) :
    protocol.GuessBound encT encK b' := by
  intro adversary hPPT
  filter_upwards [h adversary hPPT, hb] with n hbound hb
  exact hbound.trans hb

/-- Security against polynomial-time key guessers gives the guessing bound `(n + 1)^(-c)` for
every `c`. -/
theorem AnonKESecure.guessBound {T : Type} {K : T → Type} [∀ t, DecidableEq (K t)]
    {protocol : KeyExchange T K} {encT : T ↪ List Bool} {encK : (t : T) → K t ↪ List Bool}
    (hsec : protocol.AnonKESecure encT encK) {c : ℕ} :
    protocol.GuessBound encT encK (fun n => ((n + 1 : ℝ) ^ c)⁻¹) := by
  intro adversary hadv
  let ε : ℕ → NNReal := fun n => Game.succProbability (protocol.anonKEGame adversary n)
  have hnegl : Cslib.Crypto.Negligible ε := by
    simpa [ε] using hsec.2 adversary hadv
  have hδ : ((2 : NNReal) ^ c)⁻¹ > 0 := by positivity
  obtain ⟨m, hm⟩ := (Cslib.Crypto.negligible_iff ε).mp hnegl c
    ((2 : NNReal) ^ c)⁻¹ hδ
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn
  have hnm : m ≤ n := (Nat.le_max_left m 1).trans hn
  have hn1 : 1 ≤ n := (Nat.le_max_right m 1).trans hn
  have hscaled : (2 : NNReal) ^ c * ((n : NNReal) ^ c * ε n) < 1 := by
    calc
      (2 : NNReal) ^ c * ((n : NNReal) ^ c * ε n) <
          (2 : NNReal) ^ c * ((2 : NNReal) ^ c)⁻¹ :=
        mul_lt_mul_of_pos_left (hm n hnm) (by positivity)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero c (by norm_num))
  have hscaled' : ((2 : NNReal) * (n : NNReal)) ^ c * ε n < 1 := by
    simpa only [mul_pow, mul_assoc] using hscaled
  have hn0 : (0 : NNReal) < (n : NNReal) := by exact_mod_cast (by omega : 0 < n)
  have hsmall : ε n < (((2 : NNReal) * (n : NNReal)) ^ c)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ (pow_pos (mul_pos (by norm_num) hn0) c)).2
    simpa only [mul_comm] using hscaled'
  have hsmallR : (ε n : ℝ) < (((2 : ℝ) * (n : ℝ)) ^ c)⁻¹ := by
    exact_mod_cast hsmall
  have hbase : (n + 1 : ℝ) ≤ (2 : ℝ) * n := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hpow : (n + 1 : ℝ) ^ c ≤ ((2 : ℝ) * n) ^ c :=
    pow_le_pow_left₀ (by positivity) hbase c
  change (ε n : ℝ) ≤ ((n + 1 : ℝ) ^ c)⁻¹
  calc
    (ε n : ℝ) ≤ (((2 : ℝ) * n) ^ c)⁻¹ := le_of_lt hsmallR
    _ ≤ ((n + 1 : ℝ) ^ c)⁻¹ :=
      by
        simpa only [one_div] using
          one_div_le_one_div_of_le (pow_pos (by positivity) c) hpow

end Cslib.Crypto.KeyExchange

namespace Cslib.Crypto

/-- A machine-level protocol: two party descriptions, coin lengths, a step budget, and a proof that
on inputs `sdNat κ ++ coins` with coins of the prescribed lengths the interaction completes within
the budget. -/
structure MachineProtocol where
  alice : Cslib.Kolmogorov.PartyDesc
  bob : Cslib.Kolmogorov.PartyDesc
  coinsA : ℕ → ℕ
  coinsB : ℕ → ℕ
  time : ℕ → ℕ
  completes : ∀ (κ : ℕ) (rA rB : List Bool), rA.length = coinsA κ → rB.length = coinsB κ →
    (Cslib.Kolmogorov.jointRunFor alice
      ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (time κ)).isSome

namespace MachineProtocol

/-- The transcript and the two keys of the protocol on security parameter `κ` and coins `rA`,
`rB` (the empty triple if the interaction does not complete). -/
def outcome (P : MachineProtocol) (κ : ℕ) (rA rB : List Bool) : Cslib.Kolmogorov.Triple :=
  (Cslib.Kolmogorov.jointRunFor P.alice
    ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
    P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
    (P.time κ)).getD ([], [], [])

/-- The key exchange induced by a machine-level protocol with uniform coins. -/
noncomputable def toKeyExchange (P : MachineProtocol) :
    KeyExchange (List Bool) (fun _ => List Bool) where
  execute κ := do
    let rA ← Cslib.BitString.uniformList (P.coinsA κ)
    let rB ← Cslib.BitString.uniformList (P.coinsB κ)
    let o := P.outcome κ rA rB
    pure ⟨o.1, o.2.1, o.2.2⟩

/-- Polynomial efficiency: a polynomially bounded budget and polynomial-time coin lengths. -/
def IsPoly (P : MachineProtocol) : Prop :=
  Cslib.PolynomiallyBounded P.time ∧
    Turing.MultiTapeTM.ComputableInPolyTime P.coinsA
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary ∧
    Turing.MultiTapeTM.ComputableInPolyTime P.coinsB
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary

/-- The lengths of the transcript and of Alice's key depend only on the security parameter. -/
def FixedLength (P : MachineProtocol) : Prop :=
  ∀ κ rA rB rA' rB',
    rA.length = P.coinsA κ → rB.length = P.coinsB κ →
    rA'.length = P.coinsA κ → rB'.length = P.coinsB κ →
    (P.outcome κ rA rB).1.length = (P.outcome κ rA' rB').1.length ∧
    (P.outcome κ rA rB).2.1.length = (P.outcome κ rA' rB').2.1.length

/-- The transcript length on all-`false` coins. -/
def msgLen (P : MachineProtocol) (κ : ℕ) : ℕ :=
  (P.outcome κ (List.replicate (P.coinsA κ) false) (List.replicate (P.coinsB κ) false)).1.length

/-- The length of Alice's key on all-`false` coins. -/
def keyLen (P : MachineProtocol) (κ : ℕ) : ℕ :=
  (P.outcome κ (List.replicate (P.coinsA κ) false) (List.replicate (P.coinsB κ) false)).2.1.length

/-- In a fixed-length protocol, every outcome on coins of the prescribed lengths has transcript
length `P.msgLen κ`. -/
theorem length_transcript_outcome_eq_msgLen (P : MachineProtocol) (hP : P.FixedLength)
    {κ : ℕ} {rA rB : List Bool}
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    (P.outcome κ rA rB).1.length = P.msgLen κ := by
  simpa [msgLen] using
    (hP κ rA rB (List.replicate (P.coinsA κ) false)
      (List.replicate (P.coinsB κ) false) hA hB (by simp) (by simp)).1

/-- In a fixed-length protocol, Alice's key on coins of the prescribed lengths has length
`P.keyLen κ`. -/
theorem length_aliceKey_outcome_eq_keyLen (P : MachineProtocol) (hP : P.FixedLength)
    {κ : ℕ} {rA rB : List Bool}
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    (P.outcome κ rA rB).2.1.length = P.keyLen κ := by
  have hfixed := hP κ rA rB
    (List.replicate (P.coinsA κ) false) (List.replicate (P.coinsB κ) false)
    hA hB (by simp) (by simp)
  simpa [keyLen] using hfixed.2

/-- On coins of the prescribed lengths the interaction completes with result `P.outcome κ rA rB`. -/
theorem some_outcome_of_length (P : MachineProtocol) {κ : ℕ} {rA rB : List Bool}
    (hA : rA.length = P.coinsA κ) (hB : rB.length = P.coinsB κ) :
    Cslib.Kolmogorov.jointRunFor P.alice
      ((Cslib.Kolmogorov.sdNat κ ++ rA).map Turing.MultiTapeTM.Universal.eBit)
      P.bob ((Cslib.Kolmogorov.sdNat κ ++ rB).map Turing.MultiTapeTM.Universal.eBit)
      (P.time κ) = some (P.outcome κ rA rB) := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (P.completes κ rA rB hA hB)
  have hOutcome : P.outcome κ rA rB = o := by
    unfold MachineProtocol.outcome
    rw [ho]
    rfl
  rw [hOutcome]
  exact ho

end MachineProtocol

/-- Key agreement exists: some polynomial-time machine-level protocol has negligible
disagreement and is secure against polynomial-time key guessers. -/
def KeyAgreementExists : Prop :=
  ∃ P : MachineProtocol, P.IsPoly ∧
    Negligible (fun κ => (P.toKeyExchange.disagreement κ).toNNReal) ∧
    P.toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits)

/-- A strictly alternating protocol: number of rounds, coin lengths, one-bit message functions,
and output functions, each taking the security parameter, a private input, the coins, and the
transcript so far. -/
structure AltProtocol where
  rounds : ℕ → ℕ
  coinsA : ℕ → ℕ
  coinsB : ℕ → ℕ
  msgA : ℕ → List Bool → List Bool → List Bool → Bool
  msgB : ℕ → List Bool → List Bool → List Bool → Bool
  outA : ℕ → List Bool → List Bool → List Bool → List Bool
  outB : ℕ → List Bool → List Bool → List Bool → List Bool

namespace AltProtocol

/-- The transcript: `rounds κ` bits, Alice speaking in even rounds and Bob in odd rounds. -/
def transcript (Q : AltProtocol) (κ : ℕ) (xA xB rA rB : List Bool) : List Bool :=
  (List.range (Q.rounds κ)).foldl
    (fun t i => t ++ [if i % 2 = 0 then Q.msgA κ xA rA t else Q.msgB κ xB rB t]) []

/-- The transcript and the two outputs. -/
def run (Q : AltProtocol) (κ : ℕ) (xA xB rA rB : List Bool) : Cslib.Kolmogorov.Triple :=
  let t := Q.transcript κ xA xB rA rB
  (t, Q.outA κ xA rA t, Q.outB κ xB rB t)

/-- The key exchange induced by an alternating protocol with empty private inputs and uniform
coins. -/
noncomputable def toKeyExchange (Q : AltProtocol) :
    KeyExchange (List Bool) (fun _ => List Bool) where
  execute κ := do
    let rA ← Cslib.BitString.uniformList (Q.coinsA κ)
    let rB ← Cslib.BitString.uniformList (Q.coinsB κ)
    let o := Q.run κ [] [] rA rB
    pure ⟨o.1, o.2.1, o.2.2⟩

/-- The encoding of the arguments of a party function: the security parameter in unary, then the
private input, the coins, and the transcript. -/
abbrev encPartyIn : ℕ × (List Bool × (List Bool × List Bool)) ↪ List Bool :=
  Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Cslib.Crypto.encBitsTriple

/-- All components of the protocol are computable in polynomial time. -/
def IsPoly (Q : AltProtocol) : Prop :=
  Turing.MultiTapeTM.ComputableInPolyTime Q.rounds
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary ∧
  Turing.MultiTapeTM.ComputableInPolyTime Q.coinsA
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary ∧
  Turing.MultiTapeTM.ComputableInPolyTime Q.coinsB
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary ∧
  Turing.MultiTapeTM.ComputableInPolyTime
    (fun p => Q.msgA p.1 p.2.1 p.2.2.1 p.2.2.2) encPartyIn Turing.MultiTapeTM.encBool ∧
  Turing.MultiTapeTM.ComputableInPolyTime
    (fun p => Q.msgB p.1 p.2.1 p.2.2.1 p.2.2.2) encPartyIn Turing.MultiTapeTM.encBool ∧
  Turing.MultiTapeTM.ComputableInPolyTime
    (fun p => Q.outA p.1 p.2.1 p.2.2.1 p.2.2.2) encPartyIn Turing.MultiTapeTM.encBits ∧
  Turing.MultiTapeTM.ComputableInPolyTime
    (fun p => Q.outB p.1 p.2.1 p.2.2.1 p.2.2.2) encPartyIn Turing.MultiTapeTM.encBits

/-- Both keys have length `L κ` on coins of the prescribed lengths. -/
def KeyLength (Q : AltProtocol) (L : ℕ → ℕ) : Prop :=
  ∀ κ rA rB, rA.length = Q.coinsA κ → rB.length = Q.coinsB κ →
    (Q.run κ [] [] rA rB).2.1.length = L κ ∧ (Q.run κ [] [] rA rB).2.2.length = L κ

/-- Both keys are single bits. -/
abbrev OneBit (Q : AltProtocol) : Prop := Q.KeyLength (fun _ => 1)

/-- The transcript has exactly `rounds κ` bits. -/
theorem length_transcript (Q : AltProtocol) (κ : ℕ) (xA xB rA rB : List Bool) :
    (Q.transcript κ xA xB rA rB).length = Q.rounds κ := by
  let f : List Bool → ℕ → List Bool := fun t i =>
    t ++ [if i % 2 = 0 then Q.msgA κ xA rA t else Q.msgB κ xB rB t]
  have hfold (l : List ℕ) (t : List Bool) :
      (l.foldl f t).length = t.length + l.length := by
    induction l generalizing t with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [f, List.length_append, Nat.add_assoc]
      omega
  simpa [AltProtocol.transcript, f, List.length_range] using
    (hfold (List.range (Q.rounds κ)) [])

/-- A polynomial-time alternating protocol can be run in polynomial time. -/
theorem computableInPolyTime_run {Q : AltProtocol} (hQ : Q.IsPoly) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        Q.run p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Cslib.Crypto.encBitsTriple))
      Cslib.Crypto.encBitsTriple := by
  rcases hQ with ⟨hrounds, _hcoinsA, _hcoinsB, hmsgA, hmsgB, houtA, houtB⟩
  let γ := ℕ × (List Bool × (List Bool × (List Bool × List Bool)))
  let encInput : γ ↪ List Bool :=
    Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Cslib.Crypto.encBitsTriple)
  let transcriptAt (p : γ) :=
    Q.transcript p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hrounds' : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => Q.rounds p.1)
      encInput Turing.MultiTapeTM.encUnary := by
    exact hrounds.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _)
  have hlist : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ =>
        List.range (Q.rounds p.1)) encInput
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.range.comp hrounds'
  let step (p : γ)
      (t : List Bool) (i : ℕ) : List Bool :=
    t ++ [if i % 2 = 0 then Q.msgA p.1 p.2.1 p.2.2.2.1 t
      else Q.msgB p.1 p.2.2.1 p.2.2.2.2 t]
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((γ × List Bool) × ℕ) =>
        step q.1.1 q.1.2 q.2)
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits := by
    have hargA : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          (q.1.1.1, (q.1.1.2.1, (q.1.1.2.2.2.1, q.1.2))))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Cslib.Crypto.AltProtocol.encPartyIn := by
      fun_prop
    have hargB : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          (q.1.1.1, (q.1.1.2.2.1, (q.1.1.2.2.2.2, q.1.2))))
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Cslib.Crypto.AltProtocol.encPartyIn := by
      fun_prop
    have hmsgA' := hmsgA.comp hargA
    have hmsgB' := hmsgB.comp hargB
    have hindex : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          q.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := by
      fun_prop
    have hmod := Turing.MultiTapeTM.ComputableInPolyTime.unary_mod' hindex
      (Turing.MultiTapeTM.ComputableInPolyTime.const 2)
    have hzero : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) => 0)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary :=
      Turing.MultiTapeTM.ComputableInPolyTime.const 0
    have heven : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          q.2 % 2 == 0)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_beq hmod hzero
    have hmsg : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          if q.2 % 2 = 0 then Q.msgA q.1.1.1 q.1.1.2.1 q.1.1.2.2.2.1 q.1.2
            else Q.msgB q.1.1.1 q.1.1.2.2.1 q.1.1.2.2.2.2 q.1.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBool := by
      simpa only [Nat.beq_eq_true_eq, Function.comp_apply] using
        heven.ite' hmsgA' hmsgB'
    have htail : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          [if q.2 % 2 = 0 then Q.msgA q.1.1.1 q.1.1.2.1 q.1.1.2.2.2.1 q.1.2
            else Q.msgB q.1.1.1 q.1.1.2.2.1 q.1.1.2.2.2.2 q.1.2])
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.bitsCons hmsg
        (Turing.MultiTapeTM.ComputableInPolyTime.const [])
    have hacc : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (((ℕ × (List Bool × (List Bool × (List Bool × List Bool)))) × List Bool) × ℕ) =>
          q.1.2)
        (Turing.MultiTapeTM.encProd
          (Turing.MultiTapeTM.encProd encInput Turing.MultiTapeTM.encBits)
          Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encBits := by
      fun_prop
    simpa only [step] using
      Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend hacc htail
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ => p)
      encInput encInput := Turing.MultiTapeTM.ComputableInPolyTime.id'
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : γ => ([] : List Bool))
      encInput Turing.MultiTapeTM.encBits := Turing.MultiTapeTM.ComputableInPolyTime.const []
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := fun p : γ => p)
    (list := fun p => List.range (Q.rounds p.1)) (init := fun _ => []) (step := step)
    hpar hlist hinit hstep
    (fun _ consumed state => state.length = consumed.length)
    (by intro p; rfl)
    (by
      intro p consumed state value _hprefix hinv
      simp [step, hinv])
    (size := fun p : γ => Q.rounds p.1)
    hrounds'.polyBounded
    (by
      intro p consumed state hprefix hinv
      dsimp at hinv ⊢
      rw [hinv]
      exact hprefix.length_le.trans (by simp))
  have htranscript : Turing.MultiTapeTM.ComputableInPolyTime
      transcriptAt encInput Turing.MultiTapeTM.encBits := by
    simpa only [transcriptAt, AltProtocol.transcript, step] using hfold.1
  have hκ : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) => p.1)
      encInput Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst _ _
  have hxA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) => p.2.1)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hxB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) => p.2.2.1)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hrA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) => p.2.2.2.1)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hrB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) => p.2.2.2.2)
      encInput Turing.MultiTapeTM.encBits := by fun_prop
  have hrATranscript : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.2.2.2.1, transcriptAt p)) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair (enc₁ := Turing.MultiTapeTM.encBits)
      (enc₂ := Turing.MultiTapeTM.encBits) hrA htranscript
  have hrBTranscript : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.2.2.2.2, transcriptAt p)) encInput
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair (enc₁ := Turing.MultiTapeTM.encBits)
      (enc₂ := Turing.MultiTapeTM.encBits) hrB htranscript
  have hinnerA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.2.1, (p.2.2.2.1, transcriptAt p))) encInput Cslib.Crypto.encBitsTriple :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair (enc₁ := Turing.MultiTapeTM.encBits)
      (enc₂ := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      hxA hrATranscript
  have hinnerB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.2.2.1, (p.2.2.2.2, transcriptAt p))) encInput Cslib.Crypto.encBitsTriple :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair (enc₁ := Turing.MultiTapeTM.encBits)
      (enc₂ := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      hxB hrBTranscript
  have hargA : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.1, (p.2.1, (p.2.2.2.1, transcriptAt p))))
      encInput Cslib.Crypto.AltProtocol.encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hκ
      hinnerA
  have hargB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.1, (p.2.2.1, (p.2.2.2.2, transcriptAt p))))
      encInput Cslib.Crypto.AltProtocol.encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hκ
      hinnerB
  have houtA' := houtA.comp hargA
  have houtB' := houtB.comp hargB
  have houtputs : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (Q.outA p.1 p.2.1 p.2.2.2.1 (transcriptAt p),
         Q.outB p.1 p.2.2.1 p.2.2.2.2 (transcriptAt p)))
      encInput (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair (enc₁ := Turing.MultiTapeTM.encBits)
      (enc₂ := Turing.MultiTapeTM.encBits) houtA' houtB'
  have hresult : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (transcriptAt p,
          (Q.outA p.1 p.2.1 p.2.2.2.1 (transcriptAt p),
           Q.outB p.1 p.2.2.1 p.2.2.2.2 (transcriptAt p))))
      encInput Cslib.Crypto.encBitsTriple := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair (enc₁ := Turing.MultiTapeTM.encBits)
      (enc₂ := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      htranscript houtputs
  simpa only [transcriptAt, AltProtocol.run] using hresult

end AltProtocol

end Cslib.Crypto
