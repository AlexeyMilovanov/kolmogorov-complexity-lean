/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.UniformNat
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Crypto.Computational.Pseudoentropy.DenseMask
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Masking
public import KolmogorovFrontier.Shared.Protocols
public import KolmogorovFrontier.KeyAgreementAmp.Operations
public import KolmogorovFrontier.KeyAgreementAmp.GhostCalculus
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.PolyTime
import KolmogorovFrontier.Shared.IoPromise
import KolmogorovFrontier.KeyAgreementHardness.Normalization

/-!
# Amplification of weak key agreement

Let `Q` be a polynomial-time alternating protocol whose keys disagree with probability at most
`κ^{-α}` and whose key no polynomial-time eavesdropper guesses with probability above
`1 - κ^{-β}`, for `0 < β < α`. Then key agreement exists.

For a one-bit protocol `Q`, the amplified protocol runs `N κ = κ · 4^(s κ) · r κ` independent
copies of `Q` and then the information-theoretic phase on the two lists of key bits. The pair
whose observation is `(d, π)` (`d` = "the two key bits differ", `π` the transcript) and whose
label is Alice's bit has a prediction gap by the weak security of `Q`; a key guesser against the
amplified protocol becomes a test on `N κ` labelled samples, which accepts real samples with the
success probability of the guesser and masked samples with probability at most `2 · 2^{-κ}`,
because masked copies are flip-symmetric cells. The uniform hard-core lemma in its dense-mask form
then rules out every guesser with non-negligible success. Keys of any length are first reduced to
one bit by a Goldreich–Levin step, and machine-level protocols are translated to alternating
ones and back.

## Main definitions

* `Cslib.Crypto.KAAmp.AmpSchedule`: the parameters of the amplification.
* `Cslib.Crypto.KAAmp.amp`: the amplified protocol.
* `Cslib.Crypto.KAAmp.ampPair`: the samplable pair.
* `Cslib.Crypto.KAAmp.ampTest`: the sequence test built from a key guesser.
* `Cslib.Crypto.KAAmp.maskedCellLaw`: the cell law of a masked sample.

## Main results

* `Cslib.Crypto.KAAmp.ampPair_hasGap`, `Cslib.Crypto.KAAmp.realTest_eq`,
  `Cslib.Crypto.KAAmp.maskedTest_le`, `Cslib.Crypto.KAAmp.disagreement_amp_le`,
  `Cslib.Crypto.KAAmp.anonKESecure_amp`.
* `Cslib.Crypto.AltProtocol.exists_strong_of_weakBit`: one-bit amplification.
* `Cslib.Crypto.AltProtocol.keyAgreementExists_of_weak`, `Cslib.Crypto.keyAgreementExists_of_weak`:
  weak key agreement suffices.
* `Cslib.Crypto.keyAgreementExists_iff_weak`,
  `Cslib.Crypto.not_guessBound_of_not_keyAgreementExists`.

## References

* T. Holenstein, *Key agreement from weak bit agreement*, STOC 2005 (ECCC TR04-102),
  Lemma 2.5.
* M. Ball, Y. Liu, N. Mazor, R. Pass, *Kolmogorov Comes to Cryptomania: On Interactive
  Kolmogorov Complexity and Key-Agreement*, FOCS 2023 (ECCC TR24-055), Lemmas 2.12–2.13.
* B. Bauwens, B. Loff, *Key-agreement exists if and only if the "interactive vs non
  interactive Kolmogorov problem" is not in ioBPP: a short proof*, arXiv 2504.16311v1
  (22 April 2025), Theorem D.2.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace Cslib.Crypto.KAAmp

/-- A schedule of the amplification: two rationals `a/b < c/b` with a common positive
denominator. -/
structure AmpSchedule where
  /-- The numerator of the density exponent. -/
  a : ℕ
  /-- The numerator of the XOR-width exponent. -/
  c : ℕ
  /-- The common denominator. -/
  b : ℕ
  hb : 0 < b
  hac : a < c

namespace AmpSchedule

/-- The density bound `⌈κ^{a/b}⌉₊`. -/
noncomputable def D (p : AmpSchedule) (κ : ℕ) : ℕ := ⌈(κ : ℝ) ^ ((p.a : ℝ) / p.b)⌉₊

/-- The XOR width `⌈κ^{c/b}⌉₊`. -/
noncomputable def r (p : AmpSchedule) (κ : ℕ) : ℕ := ⌈(κ : ℝ) ^ ((p.c : ℝ) / p.b)⌉₊

/-- The number of levels `log₂ κ + 2`. -/
def s (κ : ℕ) : ℕ := Nat.log 2 κ + 2

/-- The number of level-0 values `κ · 4^(s κ)`. -/
def W (κ : ℕ) : ℕ := κ * 4 ^ s κ

/-- The number of copies `W κ · r κ`. -/
noncomputable def N (p : AmpSchedule) (κ : ℕ) : ℕ := W κ * p.r κ

/-- The density bound is polynomial-time. -/
theorem computableInPolyTime_D (p : AmpSchedule) :
    Turing.MultiTapeTM.ComputableInPolyTime p.D
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_ceil_rpow p.a p.b p.hb.ne'

/-- The XOR width is polynomial-time. -/
theorem computableInPolyTime_r (p : AmpSchedule) :
    Turing.MultiTapeTM.ComputableInPolyTime p.r
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_ceil_rpow p.c p.b p.hb.ne'

/-- The number of levels is polynomial-time. -/
theorem computableInPolyTime_s :
    Turing.MultiTapeTM.ComputableInPolyTime s
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  change Turing.MultiTapeTM.ComputableInPolyTime (fun κ => Nat.log 2 κ + 2)
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two.prod
      (Turing.MultiTapeTM.ComputableInPolyTime.const (encIn := Turing.MultiTapeTM.encUnary)
        (encOut := Turing.MultiTapeTM.encUnary) 2))

/-- `κ ↦ 4^(s κ)` is polynomial-time. -/
theorem computableInPolyTime_four_pow_s :
    Turing.MultiTapeTM.ComputableInPolyTime (fun κ => 4 ^ s κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  have hmul := (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const (encIn := Turing.MultiTapeTM.encUnary)
      (encOut := Turing.MultiTapeTM.encUnary) 4)
    ComputableInPolyTime.unary_dyadicSize).unary_mul'
      ComputableInPolyTime.unary_dyadicSize
  convert hmul using 1
  funext κ
  simp only [s, Cslib.Probability.dyadicSize]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

/-- The number of copies is polynomial-time. -/
theorem computableInPolyTime_N (p : AmpSchedule) :
    Turing.MultiTapeTM.ComputableInPolyTime p.N
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  unfold N W
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' ComputableInPolyTime.id'
      computableInPolyTime_four_pow_s)
    (computableInPolyTime_r p)

/-- `2 κ < 2^(s κ)`. -/
theorem two_mul_lt_two_pow_s (κ : ℕ) : 2 * κ < 2 ^ s κ := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) κ
  simp only [s, pow_succ] at h ⊢
  omega

/-- For `κ ≥ 1`, `κ^{a/b} ≤ D κ ≤ κ^{a/b} + 1`. -/
theorem D_bounds (p : AmpSchedule) {κ : ℕ} (hκ : 1 ≤ κ) :
    (κ : ℝ) ^ ((p.a : ℝ) / p.b) ≤ p.D κ ∧ (p.D κ : ℝ) ≤ (κ : ℝ) ^ ((p.a : ℝ) / p.b) + 1 := by
  constructor
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (κ : ℝ) ^ ((p.a : ℝ) / p.b))).le

/-- For `κ ≥ 1`, `κ^{c/b} ≤ r κ ≤ κ^{c/b} + 1`. -/
theorem r_bounds (p : AmpSchedule) {κ : ℕ} (hκ : 1 ≤ κ) :
    (κ : ℝ) ^ ((p.c : ℝ) / p.b) ≤ p.r κ ∧ (p.r κ : ℝ) ≤ (κ : ℝ) ^ ((p.c : ℝ) / p.b) + 1 := by
  constructor
  · exact Nat.le_ceil _
  · exact (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (κ : ℝ) ^ ((p.c : ℝ) / p.b))).le

/-- For `κ ≥ 1`, the hard-core density `1 / dyadicSize (D κ)` lies between `κ^{-a/b} / 6` and
`κ^{-a/b}`. -/
theorem density_bounds (p : AmpSchedule) {κ : ℕ} (hκ : 1 ≤ κ) :
    (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 6 ≤ 1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ) ∧
      1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ) ≤ (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) := by
  let x : ℝ := (κ : ℝ) ^ ((p.a : ℝ) / p.b)
  have hκR : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hexp : 0 ≤ (p.a : ℝ) / p.b := by positivity
  have hxone : 1 ≤ x := by
    dsimp [x]
    exact Real.one_le_rpow hκR hexp
  have hxpos : 0 < x := by linarith
  have hpow : (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) = x⁻¹ := by
    dsimp [x]
    rw [Real.rpow_neg (by positivity)]
  have hD := p.D_bounds hκ
  have hD_lower : x ≤ (p.D κ : ℝ) := by simpa [x] using hD.1
  have hD_upper : (p.D κ : ℝ) ≤ x + 1 := by simpa [x] using hD.2
  have hsize_gt : x < (Cslib.Probability.dyadicSize (p.D κ) : ℝ) := by
    calc
      x ≤ (p.D κ : ℝ) := hD_lower
      _ < (Cslib.Probability.dyadicSize (p.D κ) : ℝ) := by
        exact_mod_cast Cslib.Probability.lt_dyadicSize (p.D κ)
  have hsize_pos : 0 < (Cslib.Probability.dyadicSize (p.D κ) : ℝ) :=
    lt_of_lt_of_le hxpos hsize_gt.le
  have hsize_upper : (Cslib.Probability.dyadicSize (p.D κ) : ℝ) ≤
      2 * ((p.D κ : ℝ) + 1) := by
    exact_mod_cast Cslib.Probability.dyadicSize_le (p.D κ)
  have hsize_le : (Cslib.Probability.dyadicSize (p.D κ) : ℝ) ≤ 6 * x := by
    nlinarith [hsize_upper, hD_upper, hxone]
  constructor
  · calc
      (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 6 = x⁻¹ / 6 := by rw [hpow]
      _ = 1 / (6 * x) := by field_simp
      _ ≤ 1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ) :=
        one_div_le_one_div_of_le hsize_pos hsize_le
  · calc
      1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ) ≤ 1 / x :=
        one_div_le_one_div_of_le hxpos hsize_gt.le
      _ = (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) := by simpa only [one_div] using hpow.symm

end AmpSchedule

/-- For `ε > 0` and every real `C`, eventually `C ≤ κ^ε`. -/
theorem eventually_le_rpow {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ κ : ℕ in Filter.atTop, C ≤ (κ : ℝ) ^ ε := by
  have hpow := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  exact hpow.eventually_ge_atTop C

/-- The amplified protocol: `N κ` sequential independent copies of `Q`, then the
information-theoretic phase with `κ` blocks. -/
noncomputable def amp (Q : AltProtocol) (p : AmpSchedule) : AltProtocol :=
  (Q.power p.N).seq (itPhase p.r AmpSchedule.s id)

/-- The amplified protocol of a polynomial-time protocol is polynomial-time. -/
theorem isPoly_amp {Q : AltProtocol} (hQ : Q.IsPoly) (p : AmpSchedule) : (amp Q p).IsPoly := by
  unfold amp
  exact AltProtocol.isPoly_seq
    (AltProtocol.isPoly_power hQ (AmpSchedule.computableInPolyTime_N p))
    (isPoly_itPhase (AmpSchedule.computableInPolyTime_r p)
      AmpSchedule.computableInPolyTime_s ComputableInPolyTime.id'
      AmpSchedule.computableInPolyTime_four_pow_s)

/-- For one-bit `Q`, the execution of the amplified protocol is the image of `N κ` independent
executions of `Q`: the phase runs on the lists of key bits of the copies. -/
theorem execute_amp {Q : AltProtocol} (hbit : Q.OneBit) (p : AmpSchedule) (κ : ℕ) :
    (amp Q p).toKeyExchange.execute κ =
      (Cslib.Probability.PMF.iid (Q.toKeyExchange.execute κ) (p.N κ)).map fun os =>
        let xs := (List.ofFn os).map fun o => o.aliceKey.headD false
        let ys := (List.ofFn os).map fun o => o.bobKey.headD false
        let o := (itPhase p.r AmpSchedule.s id).run κ xs ys [] []
        ⟨(List.ofFn os).flatMap (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false)
            ++ o.1, o.2.1, o.2.2⟩ := by
  classical
  let R := itPhase p.r AmpSchedule.s id
  let n := p.N κ
  have hpowerRounds : (Q.power p.N).rounds κ =
      p.N κ * (Q.rounds κ + Q.rounds κ % 2) := by
    have hlen := AltProtocol.length_transcript (Q.power p.N) κ [] [] [] []
    change ((Q.power p.N).run κ [] [] [] []).1.length = _ at hlen
    rw [AltProtocol.run_power] at hlen
    simp [AltProtocol.run, List.length_flatMap, List.length_append,
      List.length_replicate, AltProtocol.length_transcript] at hlen
    exact hlen.symm
  have hpowerEven : 2 ∣ (Q.power p.N).rounds κ := by
    have heven : 2 ∣ Q.rounds κ + Q.rounds κ % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (Q.rounds κ) with h | h <;> omega
    rw [hpowerRounds]
    exact dvd_mul_of_dvd_right heven _
  have hpowerMod : (Q.power p.N).rounds κ % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hpowerEven
  have hseq :
      (amp Q p).toKeyExchange.execute κ =
        ((Q.power p.N).toKeyExchange.execute κ).map fun q =>
          let o := R.run κ q.aliceKey q.bobKey [] []
          ⟨q.transcript ++ o.1, o.2.1, o.2.2⟩ := by
    rw [amp, Cslib.Crypto.AltProtocol.execute_seq]
    rw [show (itPhase p.r AmpSchedule.s id).coinsA κ = 0 from rfl,
      show (itPhase p.r AmpSchedule.s id).coinsB κ = 0 from rfl]
    simp only [Cslib.BitString.uniformList_zero, PMF.pure_bind, hpowerMod,
      List.replicate_zero, List.append_nil]
    simp only [Cslib.Crypto.AltProtocol.toKeyExchange,
      Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    rfl
  rw [hseq, Cslib.Crypto.AltProtocol.execute_power, PMF.map_comp]
  apply Cslib.Probability.PMF.map_congr_on_support
  intro os hos
  have hos' : ∀ i : Fin n, os i ∈ (Q.toKeyExchange.execute κ).support :=
    (Cslib.Probability.PMF.mem_support_iid_iff (Q.toKeyExchange.execute κ) os).mp hos
  have hkeys (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool))
      (ho : o ∈ (Q.toKeyExchange.execute κ).support) :
      o.aliceKey.length = 1 ∧ o.bobKey.length = 1 := by
    change o ∈ ((Cslib.BitString.uniformList (Q.coinsA κ)).bind fun rA =>
      (Cslib.BitString.uniformList (Q.coinsB κ)).bind fun rB =>
        PMF.pure ⟨(Q.run κ [] [] rA rB).1,
          (Q.run κ [] [] rA rB).2.1, (Q.run κ [] [] rA rB).2.2⟩).support at ho
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    rcases ho with ⟨rA, hrA, rB, hrB, rfl⟩
    exact hbit κ rA rB
      (Cslib.BitString.length_of_mem_support_uniformList hrA)
      (Cslib.BitString.length_of_mem_support_uniformList hrB)
  have hsingleton (l : List Bool) (hl : l.length = 1) : l = [l.headD false] := by
    cases l with
    | nil => simp at hl
    | cons b bs =>
      have hbs : bs = [] := by simpa using hl
      subst bs
      rfl
  have hflatA : (List.ofFn os).flatMap (fun o => o.aliceKey) =
      (List.ofFn os).map (fun o => o.aliceKey.headD false) := by
    have haux (l : List (Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)))
        (hl : ∀ o ∈ l, o.aliceKey.length = 1) :
        l.flatMap (fun o => o.aliceKey) = l.map (fun o => o.aliceKey.headD false) := by
      induction l with
      | nil => simp
      | cons o l ih =>
        have ho := hl o (List.mem_cons_self ..)
        have htail : ∀ o' ∈ l, o'.aliceKey.length = 1 := by
          intro o' ho'
          exact hl o' (List.mem_cons_of_mem _ ho')
        calc
          (o :: l).flatMap (fun o => o.aliceKey) =
              o.aliceKey ++ l.flatMap (fun o => o.aliceKey) := rfl
          _ = [o.aliceKey.headD false] ++ l.flatMap (fun o => o.aliceKey) := by
            congr 1
            exact hsingleton _ ho
          _ = [o.aliceKey.headD false] ++ l.map (fun o => o.aliceKey.headD false) := by
            rw [ih htail]
          _ = (o :: l).map (fun o => o.aliceKey.headD false) := by simp
    apply haux
    intro o ho
    rcases List.mem_ofFn.mp ho with ⟨i, hi⟩
    rw [← hi]
    exact (hkeys (os i) (hos' i)).1
  have hflatB : (List.ofFn os).flatMap (fun o => o.bobKey) =
      (List.ofFn os).map (fun o => o.bobKey.headD false) := by
    have haux (l : List (Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)))
        (hl : ∀ o ∈ l, o.bobKey.length = 1) :
        l.flatMap (fun o => o.bobKey) = l.map (fun o => o.bobKey.headD false) := by
      induction l with
      | nil => simp
      | cons o l ih =>
        have ho := hl o (List.mem_cons_self ..)
        have htail : ∀ o' ∈ l, o'.bobKey.length = 1 := by
          intro o' ho'
          exact hl o' (List.mem_cons_of_mem _ ho')
        calc
          (o :: l).flatMap (fun o => o.bobKey) =
              o.bobKey ++ l.flatMap (fun o => o.bobKey) := rfl
          _ = [o.bobKey.headD false] ++ l.flatMap (fun o => o.bobKey) := by
            congr 1
            exact hsingleton _ ho
          _ = [o.bobKey.headD false] ++ l.map (fun o => o.bobKey.headD false) := by
            rw [ih htail]
          _ = (o :: l).map (fun o => o.bobKey.headD false) := by simp
    apply haux
    intro o ho
    rcases List.mem_ofFn.mp ho with ⟨i, hi⟩
    rw [← hi]
    exact (hkeys (os i) (hos' i)).2
  simp only [Function.comp_apply]
  dsimp [R]
  rw [hflatA, hflatB]

/-- The label of the pair: Alice's key bit when `Q` runs on the coin word `w`. -/
def ampLabel (Q : AltProtocol) (κ : ℕ) (w : List Bool) : Bool :=
  (Q.run κ [] [] (w.take (Q.coinsA κ)) (w.drop (Q.coinsA κ))).2.1.headD false

/-- The observation word of the pair: the bit "the two key bits differ" followed by the
transcript, when `Q` runs on the coin word `w`. -/
def ampWord (Q : AltProtocol) (κ : ℕ) (w : List Bool) : List Bool :=
  let o := Q.run κ [] [] (w.take (Q.coinsA κ)) (w.drop (Q.coinsA κ))
  (o.2.1.headD false != o.2.2.headD false) :: o.1

/-- The observation word has `Q.rounds κ + 1` bits. -/
theorem length_ampWord (Q : AltProtocol) (κ : ℕ) (w : List Bool) :
    (ampWord Q κ w).length = Q.rounds κ + 1 := by
  simp only [ampWord, List.length_cons, AltProtocol.run, AltProtocol.transcript]
  have hfold (rA rB : List Bool) (l : List ℕ) (t : List Bool) :
      (l.foldl (fun t i =>
        t ++ [if i % 2 = 0 then Q.msgA κ [] rA t else Q.msgB κ [] rB t]) t).length =
        t.length + l.length := by
    induction l generalizing t with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [List.length_append, Nat.add_assoc]
      omega
  have h := hfold (w.take (Q.coinsA κ)) (w.drop (Q.coinsA κ))
    (List.range (Q.rounds κ)) []
  simp only [List.length_range, List.length_nil, Nat.zero_add] at h
  omega

private theorem isPPTOn_ampSample_run_poly {Q : AltProtocol} (hQ : Q.IsPoly) :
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
      (fun p : γ => List.range (Q.rounds p.1))
      encInput (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.range.comp hrounds'
  let step (p : γ) (t : List Bool) (i : ℕ) : List Bool :=
    t ++ [if i % 2 = 0 then Q.msgA p.1 p.2.1 p.2.2.2.1 t
      else Q.msgB p.1 p.2.2.1 p.2.2.2.2 t]
  have hstep : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ((γ × List Bool) × ℕ) => step q.1.1 q.1.2 q.2)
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
  have hpar : Turing.MultiTapeTM.ComputableInPolyTime (fun p : γ => p)
      encInput encInput := Turing.MultiTapeTM.ComputableInPolyTime.id'
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : γ => ([] : List Bool)) encInput Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.const []
  have hfold := Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec
    (par := fun p : γ => p) (list := fun p => List.range (Q.rounds p.1))
    (init := fun _ => []) (step := step) hpar hlist hinit hstep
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
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hκ hinnerA
  have hargB : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × (List Bool × (List Bool × (List Bool × List Bool))) =>
        (p.1, (p.2.2.1, (p.2.2.2.2, transcriptAt p))))
      encInput Cslib.Crypto.AltProtocol.encPartyIn := by
    exact Turing.MultiTapeTM.ComputableInPolyTime.pair hκ hinnerB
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

/-- The sampler of the pair is strict probabilistic polynomial-time. -/
theorem isPPTOn_ampSample {Q : AltProtocol} (hQ : Q.IsPoly) :
    Cslib.Probability.IsPPTOn Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool)
      (fun κ => (fun w => (ampWord Q κ w, ampLabel Q κ w)) <$>
        Cslib.BitString.sampleList (Q.coinsA κ + Q.coinsB κ)) := by
  have hcount : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => Q.coinsA κ + Q.coinsB κ)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hQ.2.1.prod hQ.2.2.1)
  have hf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => (ampWord Q p.1 p.2, ampLabel Q p.1 p.2))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool) := by
    let encInput := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encBits
    have hκ : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        encInput Turing.MultiTapeTM.encUnary := by fun_prop
    have hw : Turing.MultiTapeTM.ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        encInput Turing.MultiTapeTM.encBits := by fun_prop
    have hcoinsA := hQ.2.1.comp hκ
    have htake := Turing.MultiTapeTM.ComputableInPolyTime.bitsTakeWithInput hw hcoinsA
    have hdrop := Turing.MultiTapeTM.ComputableInPolyTime.bitsDropWithInput hw hcoinsA
    have hempty : Turing.MultiTapeTM.ComputableInPolyTime
        (fun _ : ℕ × List Bool => ([] : List Bool)) encInput Turing.MultiTapeTM.encBits :=
      Turing.MultiTapeTM.ComputableInPolyTime.const
        (encIn := encInput) (encOut := Turing.MultiTapeTM.encBits) []
    have hcoinPair := Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      htake hdrop
    have hlast := Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      hempty hcoinPair
    have hmiddle := Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits
          (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))
      hempty hlast
    have hrunInput := Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Cslib.Crypto.encBitsTriple))
      hκ hmiddle
    have hrun := (isPPTOn_ampSample_run_poly hQ).comp hrunInput
    have htranscript : Turing.MultiTapeTM.ComputableInPolyTime
        (fun o : List Bool × (List Bool × List Bool) => o.1)
        Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits := by fun_prop
    have halice : Turing.MultiTapeTM.ComputableInPolyTime
        (fun o : List Bool × (List Bool × List Bool) => o.2.1)
        Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits := by fun_prop
    have hbob : Turing.MultiTapeTM.ComputableInPolyTime
        (fun o : List Bool × (List Bool × List Bool) => o.2.2)
        Cslib.Crypto.encBitsTriple Turing.MultiTapeTM.encBits := by fun_prop
    have hhead : Turing.MultiTapeTM.ComputableInPolyTime
        (fun w : List Bool => w.headD false)
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool := by
      exact ((Turing.MultiTapeTM.ComputableInPolyTime.bitsGetD false).comp
        (Turing.MultiTapeTM.ComputableInPolyTime.id'.prod
          (Turing.MultiTapeTM.ComputableInPolyTime.const 0))).of_enc_eq fun w => by
            simp only [List.headD_eq_getD, Function.comp_apply]
    have haliceHead := hhead.comp halice
    have hbobHead := hhead.comp hbob
    have hdiff := Turing.MultiTapeTM.ComputableInPolyTime.bne haliceHead hbobHead
    have hword := Turing.MultiTapeTM.ComputableInPolyTime.bitsCons hdiff htranscript
    have hpost := Turing.MultiTapeTM.ComputableInPolyTime.pair
      (enc := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool)
      hword haliceHead
    exact (hpost.comp hrun).of_enc_eq fun p => by simp [ampWord, ampLabel]
  exact Cslib.Probability.IsPPTOn.of_seeded hcount hf

/-- The sampler of the pair is exact. -/
theorem eval_ampSample (Q : AltProtocol) (κ : ℕ) :
    Cslib.ProbComp.eval ((fun w => (ampWord Q κ w, ampLabel Q κ w)) <$>
        Cslib.BitString.sampleList (Q.coinsA κ + Q.coinsB κ)) =
      ((Cslib.BitString.uniformList (Q.coinsA κ + Q.coinsB κ)).map fun w =>
        ((⟨ampWord Q κ w, length_ampWord Q κ w⟩ : List.Vector Bool (Q.rounds κ + 1)),
          ampLabel Q κ w)).map fun z => (z.1.val, z.2) := by
  rw [Cslib.ProbComp.eval_map, Cslib.BitString.eval_sampleList, PMF.map_comp]
  rfl

/-- The samplable pair of `Q`: observation `(d, π)` as a word of length `Q.rounds κ + 1`, label
Alice's key bit, sampled from uniform coins of `Q`. -/
noncomputable def ampPair (Q : AltProtocol) (hQ : Q.IsPoly) :
    Cslib.Crypto.Pseudoentropy.SamplablePair where
  Observation κ := List.Vector Bool (Q.rounds κ + 1)
  encode _ := ⟨Subtype.val, Subtype.val_injective⟩
  joint κ := (Cslib.BitString.uniformList (Q.coinsA κ + Q.coinsB κ)).map fun w =>
    (⟨ampWord Q κ w, length_ampWord Q κ w⟩, ampLabel Q κ w)
  sample κ := (fun w => (ampWord Q κ w, ampLabel Q κ w)) <$>
    Cslib.BitString.sampleList (Q.coinsA κ + Q.coinsB κ)
  efficient := isPPTOn_ampSample hQ
  eval_sample κ := eval_ampSample Q κ

/-- Read on words, the joint law of the pair is the image of the execution of `Q`. -/
theorem map_joint_ampPair (Q : AltProtocol) (hQ : Q.IsPoly) (κ : ℕ) :
    ((ampPair Q hQ).joint κ).map (fun z => (z.1.val, z.2)) =
      (Q.toKeyExchange.execute κ).map fun o =>
        ((o.aliceKey.headD false != o.bobKey.headD false) :: o.transcript,
         o.aliceKey.headD false) := by
  dsimp only [ampPair]
  rw [PMF.map_comp]
  change (Cslib.BitString.uniformList (Q.coinsA κ + Q.coinsB κ)).map
      (fun w =>
        let o := Q.run κ [] [] (w.take (Q.coinsA κ)) (w.drop (Q.coinsA κ))
        ((o.2.1.headD false != o.2.2.headD false) :: o.1, o.2.1.headD false)) = _
  rw [Cslib.BitString.uniformList_map_split (Q.coinsA κ) (Q.coinsB κ)
    (fun rA rB =>
      let o := Q.run κ [] [] rA rB
      ((o.2.1.headD false != o.2.2.headD false) :: o.1, o.2.1.headD false))]
  simp [Cslib.Crypto.AltProtocol.toKeyExchange, Cslib.Crypto.AltProtocol.run,
    PMF.map_bind]
  rfl

/-- An advised word predictor gives a PPT key guesser by prefixing the disagreement bit and
returning the predicted bit as a singleton key. -/
private theorem amp_pair_has_gap_predictor_is_ppt
    {adv : (ℕ × List Bool) × List Bool → Cslib.ProbComp Bool}
    (hadv : Cslib.Probability.IsPPTOn Cslib.Crypto.encAdvisedInput
      Turing.MultiTapeTM.encBool adv) :
    Cslib.Crypto.KeyExchange.KeyGuesser.IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits)
      (fun κ π => (fun b => [b]) <$> adv ((κ, []), false :: π)) := by
  let prep : ℕ × List Bool → (ℕ × List Bool) × List Bool :=
    fun z => ((z.1, []), false :: z.2)
  have hprep : Turing.MultiTapeTM.ComputableInPolyTime prep
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Cslib.Crypto.encAdvisedInput := by
    dsimp [prep, Cslib.Crypto.encAdvisedInput,
      Cslib.Crypto.encAdvisedInputWith]
    polytime
  have hpost : Turing.MultiTapeTM.ComputableInPolyTime
      (fun b : Bool => Turing.MultiTapeTM.encBits [b])
      Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBits := by
    polytime
  change Cslib.Probability.IsPPTOn
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Turing.MultiTapeTM.encBits
    (fun z => Turing.MultiTapeTM.encBits <$> ((fun b => [b]) <$> adv ((z.1, []), false :: z.2)))
  simpa only [Functor.map_map, Function.comp_def] using
    (hadv.preprocess hprep).map hpost

/-- The pair predictor's experiment is bounded by the key guesser's success probability plus the
probability that the protocol keys disagree. -/
private theorem amp_pair_has_gap_predictor_bound
    {Q : AltProtocol} (hQ : Q.IsPoly) (hbit : Q.OneBit)
    (adv : (ℕ × List Bool) × List Bool → Cslib.ProbComp Bool) (κ : ℕ) :
    (Cslib.ProbComp.eval
      (Cslib.Crypto.Pseudoentropy.predictionGame (ampPair Q hQ).sample
        (fun n w => adv ((n, []), w)) κ) true).toReal ≤
      (Game.succProbability (Q.toKeyExchange.anonKEGame
        (fun n π => (fun b => [b]) <$> adv ((n, []), false :: π)) κ) : ℝ) +
        (Q.toKeyExchange.disagreement κ).toReal := by
  classical
  let ρ := Q.toKeyExchange.execute κ
  let predKernel (o : KeyExchange.Outcome (List Bool) (fun _ => List Bool)) : PMF Bool :=
    (ProbComp.eval (adv ((κ, []),
      (o.aliceKey.headD false != o.bobKey.headD false) :: o.transcript))).map
        (fun b => b == o.aliceKey.headD false)
  let guessKernel (o : KeyExchange.Outcome (List Bool) (fun _ => List Bool)) : PMF Bool :=
    (ProbComp.eval (adv ((κ, []), false :: o.transcript))).map
      (fun b => decide ([b] = o.aliceKey))
  let bad : Set (KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :=
    {o | o.aliceKey ≠ o.bobKey}
  have hpredEval : ProbComp.eval
      (Cslib.Crypto.Pseudoentropy.predictionGame (ampPair Q hQ).sample
        (fun n w => adv ((n, []), w)) κ) = ρ.bind predKernel := by
    simp only [Cslib.Crypto.Pseudoentropy.predictionGame,
      Cslib.Crypto.predictionExperiment,
      Cslib.ProbComp.eval_bind]
    rw [(ampPair Q hQ).eval_sample κ]
    change (((ampPair Q hQ).joint κ).map (fun z => (z.1.val, z.2))).bind _ = _
    rw [map_joint_ampPair]
    rw [PMF.bind_map]
    rfl
  have hgame : Q.toKeyExchange.anonKEGame
      (fun n π => (fun b => [b]) <$> adv ((n, []), false :: π)) κ = ρ.bind guessKernel := by
    simp [KeyExchange.anonKEGame, Game.withSetup, ρ, guessKernel,
      Cslib.ProbComp.eval_map]
  have hkey (o : KeyExchange.Outcome (List Bool) (fun _ => List Bool))
      (ho : o ∈ ρ.support) : o.aliceKey.length = 1 ∧ o.bobKey.length = 1 := by
    change o ∈ ((Cslib.BitString.uniformList (Q.coinsA κ)).bind fun rA =>
      (Cslib.BitString.uniformList (Q.coinsB κ)).bind fun rB =>
        PMF.pure ⟨(Q.run κ [] [] rA rB).1,
          (Q.run κ [] [] rA rB).2.1, (Q.run κ [] [] rA rB).2.2⟩).support at ho
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    rcases ho with ⟨rA, hrA, rB, hrB, rfl⟩
    exact hbit κ rA rB
      (Cslib.BitString.length_of_mem_support_uniformList hrA)
      (Cslib.BitString.length_of_mem_support_uniformList hrB)
  have hstep : ∀ o ∈ ρ.support, o ∉ bad →
      (predKernel o).toOuterMeasure {true} ≤ (guessKernel o).toOuterMeasure {true} + 0 := by
    intro o ho hgood
    have hkeys := hkey o ho
    have hAlice : o.aliceKey = [o.aliceKey.headD false] := by
      rcases List.length_eq_one_iff.mp hkeys.1 with ⟨b, hb⟩
      rw [hb]
      rfl
    have heq : o.aliceKey = o.bobKey := by simpa [bad] using hgood
    have hd : (o.aliceKey.headD false != o.bobKey.headD false) = false := by
      simp [heq]
    have hk : predKernel o = guessKernel o := by
      dsimp [predKernel, guessKernel]
      rw [hd]
      congr 1
      funext b
      rw [hAlice]
      cases b <;> cases o.aliceKey.headD false <;> rfl
    rw [hk]
    simp
  have hmass := Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le
    ρ predKernel guessKernel {true} {true} bad 0 hstep
  have hmass' : (ρ.bind predKernel).toOuterMeasure {true} ≤
      (ρ.bind guessKernel).toOuterMeasure {true} + ρ.toOuterMeasure bad := by
    simpa using hmass
  have hreal := ENNReal.toReal_le_add hmass'
    (Cslib.Probability.PMF.toOuterMeasure_ne_top (ρ.bind guessKernel) {true})
    (Cslib.Probability.PMF.toOuterMeasure_ne_top ρ bad)
  have hleft : (ProbComp.eval
      (Cslib.Crypto.Pseudoentropy.predictionGame (ampPair Q hQ).sample
        (fun n w => adv ((n, []), w)) κ) true).toReal =
      ((ρ.bind predKernel).toOuterMeasure {true}).toReal := by
    rw [hpredEval]
    simp
  have hright : (Game.succProbability
      (Q.toKeyExchange.anonKEGame
        (fun n π => (fun b => [b]) <$> adv ((n, []), false :: π)) κ) : ℝ) =
      ((ρ.bind guessKernel).toOuterMeasure {true}).toReal := by
    rw [hgame]
    simp only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
      ENNReal.coe_toNNReal_eq_toReal]
  have hdis : (Q.toKeyExchange.disagreement κ).toReal = (ρ.toOuterMeasure bad).toReal := rfl
  rw [hleft, hright, hdis]
  exact hreal

/-- If `Q` is one-bit with disagreement eventually at most `κ^{-α}` and guessing bound
`1 - κ^{-β}`, and eventually `δ κ / 2 + κ^{-α} ≤ κ^{-β}`, then the pair has the prediction gap
`δ κ - H(label | observation)` against uniform predictors. -/
theorem ampPair_hasGap {Q : Cslib.Crypto.AltProtocol} (hQ : Q.IsPoly)
    (hbit : Q.OneBit) {α β : ℝ}
    (hagree : ∀ᶠ κ : ℕ in Filter.atTop,
      Q.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)))
    (hguess : Q.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β)))
    {δ : ℕ → ℝ} (hδ : ∀ᶠ κ : ℕ in Filter.atTop, δ κ / 2 + (κ : ℝ) ^ (-α) ≤ (κ : ℝ) ^ (-β)) :
    (Cslib.Crypto.KAAmp.ampPair Q hQ).HasGapWithAdvice
      (fun κ => δ κ -
        Cslib.Probability.PMF.conditionalEntropy ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ))
      (fun _ => []) := by
  rw [Cslib.Crypto.Pseudoentropy.SamplablePair.hasGapWithAdvice_iff_word]
  intro adv hadv
  let G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool) :=
    fun κ π => (fun b => [b]) <$> adv ((κ, []), false :: π)
  have hG : KeyExchange.KeyGuesser.IsPPT Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) G := by
    simpa [G] using amp_pair_has_gap_predictor_is_ppt hadv
  have hbound := hguess G hG
  filter_upwards [hbound, hagree, hδ] with κ hboundκ hagreeκ hδκ
  have hdis : (Q.toKeyExchange.disagreement κ).toReal ≤ (κ : ℝ) ^ (-α) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (by positivity) _) hagreeκ
  have hcompare := amp_pair_has_gap_predictor_bound hQ hbit adv κ
  have hpred : (Cslib.ProbComp.eval
      (Cslib.Crypto.Pseudoentropy.predictionGame (ampPair Q hQ).sample
        (fun n w => adv ((n, []), w)) κ) true).toReal ≤
      1 - (κ : ℝ) ^ (-β) + (κ : ℝ) ^ (-α) := by
    calc
      _ ≤ (Game.succProbability (Q.toKeyExchange.anonKEGame G κ) : ℝ) +
            (Q.toKeyExchange.disagreement κ).toReal := by
          simpa [G] using hcompare
      _ ≤ 1 - (κ : ℝ) ^ (-β) + (κ : ℝ) ^ (-α) := by linarith
  have hsuccess : (Cslib.ProbComp.eval
      (Cslib.Crypto.Pseudoentropy.predictionGame (ampPair Q hQ).sample
        (fun n w => adv ((n, []), w)) κ) true).toReal ≤ 1 - δ κ / 2 := by
    linarith
  calc
    _ ≤ 1 - δ κ := by linarith
    _ = 1 - Cslib.Probability.PMF.conditionalEntropy ((ampPair Q hQ).joint κ) -
        (δ κ - Cslib.Probability.PMF.conditionalEntropy ((ampPair Q hQ).joint κ)) := by ring

/-- The sequence test of a key guesser: from labelled samples `(w_i, ℓ_i)` set `X_i := ℓ_i`,
`Y_i := ℓ_i xor w_i[0]`, run the phase on `(X, Y)`, assemble the transcript of the amplified
protocol, and accept iff the guesser outputs Alice's key of the phase. -/
noncomputable def ampTest (Q : AltProtocol) (p : AmpSchedule)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) :
    ℕ × List Bool → List (List Bool × Bool) → Cslib.ProbComp Bool :=
  fun a samples =>
    let κ := a.1
    let xs := samples.map Prod.snd
    let ys := samples.map fun z => Bool.xor z.2 (z.1.headD false)
    let o := (itPhase p.r AmpSchedule.s id).run κ xs ys [] []
    (fun k => decide (k = o.2.1)) <$>
      G κ (samples.flatMap (fun z => z.1.tail ++ List.replicate (Q.rounds κ % 2) false) ++ o.1)

/-- The sequence test of a probabilistic polynomial-time guesser is probabilistic
polynomial-time. -/
theorem isPPTOn_ampTest {Q : AltProtocol} (hQ : Q.IsPoly) (p : AmpSchedule)
    {G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)}
    (hG : G.IsPPT Turing.MultiTapeTM.encBits (fun _ => Turing.MultiTapeTM.encBits)) :
    Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encProd
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
        Cslib.Crypto.Pseudoentropy.encLabeledSamples)
      Turing.MultiTapeTM.encBool (fun input => ampTest Q p G input.1 input.2) := by
  let inputEnc := Turing.MultiTapeTM.encProd
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
    Cslib.Crypto.Pseudoentropy.encLabeledSamples
  let phase := itPhase p.r AmpSchedule.s id
  let xs (input : (ℕ × List Bool) × List (List Bool × Bool)) := input.2.map Prod.snd
  let ys (input : (ℕ × List Bool) × List (List Bool × Bool)) :=
    input.2.map fun z => Bool.xor z.2 (z.1.headD false)
  let phaseRun (input : (ℕ × List Bool) × List (List Bool × Bool)) :=
    phase.run input.1.1 (xs input) (ys input) [] []
  let key (input : (ℕ × List Bool) × List (List Bool × Bool)) := (phaseRun input).2.1
  let prep (input : (ℕ × List Bool) × List (List Bool × Bool)) : ℕ × List Bool :=
    (input.1.1,
      (input.2.map (fun z => z.1.tail ++
        List.replicate (Q.rounds input.1.1 % 2) false)).flatten ++ (phaseRun input).1)
  have hphase : phase.IsPoly := by
    dsimp [phase]
    exact isPoly_itPhase (AmpSchedule.computableInPolyTime_r p)
      AmpSchedule.computableInPolyTime_s
      Turing.MultiTapeTM.ComputableInPolyTime.id' AmpSchedule.computableInPolyTime_four_pow_s
  have hrun := AltProtocol.computableInPolyTime_run hphase
  have htrans : Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × List (List Bool × Bool) =>
        (q.2.map fun z => z.1.tail ++ List.replicate (Q.rounds q.1 % 2) false).flatten)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        Cslib.Crypto.Pseudoentropy.encLabeledSamples) Turing.MultiTapeTM.encBits := by
    have hrounds := hQ.1
    polytime
  have harg : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : (ℕ × List Bool) × List (List Bool × Bool) => (input.1.1, input.2))
      inputEnc (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        Cslib.Crypto.Pseudoentropy.encLabeledSamples) := by
    dsimp [inputEnc]
    fun_prop
  have htrans' := htrans.comp harg
  have hprep : Turing.MultiTapeTM.ComputableInPolyTime prep inputEnc
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits) := by
    dsimp only [prep]
    dsimp [prep, phaseRun, phase, xs, ys, inputEnc]
    polytime
  have hkey : Turing.MultiTapeTM.ComputableInPolyTime key inputEnc Turing.MultiTapeTM.encBits := by
    dsimp [key, phaseRun, phase, xs, ys, inputEnc]
    polytime
  have hpost : Turing.MultiTapeTM.ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool =>
        decide (pair.2 = key pair.1))
      (Turing.MultiTapeTM.encProd inputEnc Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool := by
    dsimp [key, phaseRun, phase, xs, ys, inputEnc]
    polytime
  have hG' : Cslib.Probability.IsPPTOn
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits (fun z => Turing.MultiTapeTM.encBits <$> G z.1 z.2) := by
    simpa [KeyExchange.KeyGuesser.IsPPT] using hG
  have hguess := hG'.preprocess hprep
  have htest := hguess.map_with (input := inputEnc) (left := Turing.MultiTapeTM.encBits)
    (right := Turing.MultiTapeTM.encBool) (f := fun input k => decide (k = key input)) hpost
  simpa [ampTest, prep, key, phaseRun, phase, xs, ys, inputEnc,
    Turing.MultiTapeTM.encBits, List.flatMap_def] using htest

/-- On `N κ` independent real samples the test accepts with exactly the success probability of
the guesser against the amplified protocol. -/
theorem realTest_eq {Q : Cslib.Crypto.AltProtocol} (hQ : Q.IsPoly)
    (hbit : Q.OneBit) (p : Cslib.Crypto.KAAmp.AmpSchedule)
    (G : Cslib.Crypto.KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ) :
    ((Cslib.ProbComp.eval (Cslib.OracleComp.replicate (p.N κ)
        ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) >>=
          Cslib.Crypto.KAAmp.ampTest Q p G (κ, []))) true).toReal =
      (Cslib.Crypto.Game.succProbability
        ((Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.anonKEGame G κ) : ℝ) := by
  classical
  let n := p.N κ
  let ρ := Q.toKeyExchange.execute κ
  let sampleOf (o : Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      List Bool × Bool :=
    ((o.aliceKey.headD false != o.bobKey.headD false) :: o.transcript,
      o.aliceKey.headD false)
  let outOf (os : Fin n → Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool) :=
    let xs := (List.ofFn os).map fun o => o.aliceKey.headD false
    let ys := (List.ofFn os).map fun o => o.bobKey.headD false
    let o := (Cslib.Crypto.KAAmp.itPhase p.r Cslib.Crypto.KAAmp.AmpSchedule.s id).run κ xs ys [] []
    ⟨(List.ofFn os).flatMap
        (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false) ++ o.1,
      o.2.1, o.2.2⟩
  have hsample : Cslib.ProbComp.eval ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) =
      ρ.map sampleOf := by
    rw [(Cslib.Crypto.KAAmp.ampPair Q hQ).eval_sample κ]
    change ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ).map
      (fun z => (z.1.val, z.2)) = _
    rw [Cslib.Crypto.KAAmp.map_joint_ampPair Q hQ κ]
  have hleft :
      Cslib.ProbComp.eval (Cslib.OracleComp.replicate n
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) >>=
          Cslib.Crypto.KAAmp.ampTest Q p G (κ, [])) =
        (Cslib.Probability.PMF.iid ρ n).bind fun os =>
          Cslib.ProbComp.eval (Cslib.Crypto.KAAmp.ampTest Q p G (κ, [])
            (List.ofFn fun i => sampleOf (os i))) := by
    rw [Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_replicate_iid, hsample,
      Cslib.Probability.PMF.iid_map, PMF.map_comp, PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro os _
    rfl
  have hgame :
      (Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.anonKEGame G κ =
        (Cslib.Probability.PMF.iid ρ n).bind fun os =>
          Cslib.ProbComp.eval
            ((fun guess => decide (guess = (outOf os).aliceKey)) <$>
              G κ (outOf os).transcript) := by
    simp only [Cslib.Crypto.KeyExchange.anonKEGame, Cslib.Crypto.Game.withSetup,
      Cslib.Crypto.KAAmp.execute_amp hbit p κ, outOf, Cslib.ProbComp.eval_bind,
      Cslib.ProbComp.eval_map, Cslib.ProbComp.eval_pure, PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro os _
    exact PMF.bind_pure_comp _ _
  have htest (os : Fin n → Cslib.Crypto.KeyExchange.Outcome (List Bool) (fun _ => List Bool)) :
      Cslib.ProbComp.eval (Cslib.Crypto.KAAmp.ampTest Q p G (κ, [])
        (List.ofFn fun i => sampleOf (os i))) =
        Cslib.ProbComp.eval
          ((fun guess => decide (guess = (outOf os).aliceKey)) <$>
            G κ (outOf os).transcript) := by
    have hxor (a b : Bool) : Bool.xor a (a != b) = b := by
      cases a <;> cases b <;> rfl
    have hxs : (List.ofFn fun i => sampleOf (os i)).map Prod.snd =
        (List.ofFn os).map fun o => o.aliceKey.headD false := by
      rw [List.map_ofFn, List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      rfl
    have hys : (List.ofFn fun i => sampleOf (os i)).map
        (fun z => Bool.xor z.2 (z.1.headD false)) =
        (List.ofFn os).map fun o => o.bobKey.headD false := by
      rw [List.map_ofFn, List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      exact hxor _ _
    have htrans :
        (List.ofFn fun i => sampleOf (os i)).flatMap
          (fun z => z.1.tail ++ List.replicate (Q.rounds κ % 2) false) =
        (List.ofFn os).flatMap
          (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false) := by
      have hmap : (List.ofFn fun i => sampleOf (os i)).map
            (fun z => z.1.tail ++ List.replicate (Q.rounds κ % 2) false) =
          (List.ofFn os).map
            (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false) := by
        rw [List.map_ofFn, List.map_ofFn]
        apply congrArg List.ofFn
        funext i
        rfl
      change List.flatten ((List.ofFn fun i => sampleOf (os i)).map
          (fun z => z.1.tail ++ List.replicate (Q.rounds κ % 2) false)) =
        List.flatten ((List.ofFn os).map
          (fun o => o.transcript ++ List.replicate (Q.rounds κ % 2) false))
      rw [hmap]
    simp only [Cslib.Crypto.KAAmp.ampTest, Cslib.ProbComp.eval_map]
    rw [hxs, hys, htrans]
  have hdist :
      Cslib.ProbComp.eval (Cslib.OracleComp.replicate n
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) >>=
          Cslib.Crypto.KAAmp.ampTest Q p G (κ, [])) =
        (Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.anonKEGame G κ := by
    rw [hleft, hgame]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro os _
    exact htest os
  change (Cslib.ProbComp.eval (Cslib.OracleComp.replicate n
      ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) >>=
      Cslib.Crypto.KAAmp.ampTest Q p G (κ, [])) true).toReal =
    ((Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.anonKEGame G κ true).toNNReal
  rw [← hdist]
  exact (ENNReal.coe_toNNReal_eq_toReal _).symm

/-- The unflagged cell read by the test from one labelled sample. -/
def ampSampleCell (Q : AltProtocol) (κ : ℕ) (z : List Bool × Bool) : Cell :=
  ⟨z.2, Bool.xor z.2 (z.1.headD false), z.1.tail ++ List.replicate (Q.rounds κ % 2) false, [],
    false⟩

/-- The cell with its flag cleared. -/
def Cell.unghost (c : Cell) : Cell := { c with g := false }

/-- The cell law of one masked sample: draw a latent value, a mask coin, and the label (a fair
bit if the mask fired, the true label otherwise); the cell has bits `ℓ` and `ℓ xor d`, the
padded transcript as public part, and is flagged iff the mask fired and the keys agree. -/
noncomputable def maskedCellLaw (Q : AltProtocol) (hQ : Q.IsPoly) (κ : ℕ)
    (mask : (ampPair Q hQ).Observation κ × Bool → Cslib.ProbComp Bool) : PMF Cell :=
  ((ampPair Q hQ).joint κ).bind fun z =>
    (Cslib.ProbComp.eval (mask z)).bind fun fired =>
      (if fired then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2).map fun ℓ =>
        ⟨ℓ, Bool.xor ℓ (z.1.val.headD false),
         z.1.val.tail ++ List.replicate (Q.rounds κ % 2) false, [],
         fired && !(z.1.val.headD false)⟩

/-- The masked cell law is flip-symmetric. -/
theorem flipSym_maskedCellLaw (Q : AltProtocol) (hQ : Q.IsPoly) (κ : ℕ) (mask) :
    FlipSym (maskedCellLaw Q hQ κ mask) := by
  classical
  let μ := (ampPair Q hQ).joint κ
  let ν : (ampPair Q hQ).Observation κ × Bool → PMF (Bool × Bool) := fun z =>
    (Cslib.ProbComp.eval (mask z)).bind fun fired =>
      (if fired then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2).map
        fun ℓ => (fired, ℓ)
  let ρ : PMF (((ampPair Q hQ).Observation κ × Bool) × Bool × Bool) :=
    μ.bind fun z => (ν z).map fun p => (z, p)
  let f : ((ampPair Q hQ).Observation κ × Bool) × Bool × Bool → Cell := fun ω =>
    ⟨ω.2.2, Bool.xor ω.2.2 (ω.1.1.val.headD false),
      ω.1.1.val.tail ++ List.replicate (Q.rounds κ % 2) false, [],
      ω.2.1 && !(ω.1.1.val.headD false)⟩
  let Φ : ((ampPair Q hQ).Observation κ × Bool) × Bool × Bool →
      ((ampPair Q hQ).Observation κ × Bool) × Bool × Bool :=
    fun ω => (ω.1, ω.2.1, !ω.2.2)
  have hrepr : maskedCellLaw Q hQ κ mask = ρ.map f := by
    simp only [maskedCellLaw, μ, ρ, ν, f, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have happly (z : (ampPair Q hQ).Observation κ × Bool) (fired ℓ : Bool) :
      ρ (z, fired, ℓ) = μ z * (Cslib.ProbComp.eval (mask z)) fired *
        (if fired then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2) ℓ := by
    change (μ.bind fun z => (ν z).map fun p => (z, p)) (z, (fired, ℓ)) = _
    rw [Cslib.Probability.PMF.bind_map_prodMk_apply]
    change μ z * ((Cslib.ProbComp.eval (mask z)).bind fun fired =>
      (if fired then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2).map
        fun ℓ => (fired, ℓ)) (fired, ℓ) = _
    rw [Cslib.Probability.PMF.bind_map_prodMk_apply]
    simp only [mul_assoc]
  rw [hrepr]
  apply (Cslib.Crypto.KAAmp.flipSym_map ρ f Φ ?_ ?_ ?_)
  · intro ω _
    rcases ω with ⟨z, fired, ℓ⟩
    simp [Φ]
  · intro ω hflag
    rcases ω with ⟨z, fired, ℓ⟩
    change fired && !(z.1.val.headD false) = true at hflag
    have hparts := Bool.and_eq_true_iff.mp hflag
    have hfired : fired = true := hparts.1
    subst fired
    change ρ (z, true, !ℓ) = ρ (z, true, ℓ)
    rw [happly, happly]
    simp only [ite_true, Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro ω hflag
    rcases ω with ⟨z, fired, ℓ⟩
    change fired && !(z.1.val.headD false) = true at hflag
    have hparts := Bool.and_eq_true_iff.mp hflag
    have hfired : fired = true := hparts.1
    subst fired
    change f (z, true, !ℓ) = (f (z, true, ℓ)).flip
    simp only [f, Cell.flip]
    cases hz : z.1.val.headD false <;> cases ℓ <;> rfl

/-- On every supported execution, both protocol keys are single bits. -/
private theorem supported_keys_length_eq_one {Q : AltProtocol}
    (hbit : Q.OneBit) (κ : ℕ)
    (o : KeyExchange.Outcome (List Bool) (fun _ => List Bool))
    (ho : o ∈ (Q.toKeyExchange.execute κ).support) :
    o.aliceKey.length = 1 ∧ o.bobKey.length = 1 := by
  simp only [Cslib.Crypto.AltProtocol.toKeyExchange,
    Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure] at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨rA, hrA, ho⟩
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨rB, hrB, ho⟩
  rw [PMF.mem_support_pure_iff] at ho
  subst o
  exact hbit κ rA rB (Cslib.BitString.length_of_mem_support_uniformList hrA)
    (Cslib.BitString.length_of_mem_support_uniformList hrB)

private theorem disagree_map_eq_head_disagree {Q : AltProtocol}
    (hbit : Q.OneBit) (κ : ℕ) :
    (Q.toKeyExchange.execute κ).map (fun o => decide (o.aliceKey ≠ o.bobKey)) =
      (Q.toKeyExchange.execute κ).map
        (fun o => (o.aliceKey.headD false != o.bobKey.headD false)) := by
  apply PMF.ext
  intro b
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro o
  by_cases ho : o ∈ (Q.toKeyExchange.execute κ).support
  · have hlen := supported_keys_length_eq_one hbit κ o ho
    cases hA : o.aliceKey with
    | nil => simp [hA] at hlen
    | cons a as =>
      cases hB : o.bobKey with
      | nil => simp [hB] at hlen
      | cons b bs =>
        simp only [hA, hB] at hlen
        cases as with
        | nil =>
          cases bs with
          | nil => cases a <;> cases b <;> rfl
          | cons b' bs' => simp at hlen
        | cons a' as' => simp at hlen
  · have hz := (PMF.apply_eq_zero_iff _ _).2 ho
    simp [hz]

private theorem masked_cell_law_disagree_marginal {Q : AltProtocol}
    (hQ : Q.IsPoly) (κ : ℕ) (mask) :
    (maskedCellLaw Q hQ κ mask).map (fun c : Cell => decide (c.x ≠ c.y)) =
      ((ampPair Q hQ).joint κ).map (fun z => z.1.val.headD false) := by
  unfold maskedCellLaw
  simp only [PMF.map_bind]
  congr 1
  funext z
  let d : Bool := z.1.val.headD false
  change ((mask z).eval.bind fun a =>
    PMF.map (fun c : Cell => decide (c.x ≠ c.y))
      (PMF.map (fun ℓ => ⟨ℓ, Bool.xor ℓ d,
        z.1.val.tail ++ List.replicate (Q.rounds κ % 2) false, [], a && !d⟩)
        (if a then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2))) =
      PMF.pure d
  rw [← PMF.bind_const ((mask z).eval) (PMF.pure d)]
  congr 1
  funext fired
  rw [PMF.map_comp]
  change PMF.map (fun ℓ : Bool => decide (ℓ ≠ Bool.xor ℓ d)) _ = _
  have hf : (fun ℓ : Bool => decide (ℓ ≠ Bool.xor ℓ d)) = Function.const Bool d := by
    funext ℓ
    cases d <;> cases ℓ <;> rfl
  rw [hf, PMF.map_const]

/-- The masked cell law has the same disagreement mass as the protocol execution. -/
theorem disagreeMass_maskedCellLaw {Q : AltProtocol} (hQ : Q.IsPoly) (hbit : Q.OneBit)
    (κ : ℕ) (mask) :
    disagreeMass (maskedCellLaw Q hQ κ mask) = (Q.toKeyExchange.disagreement κ).toReal := by
  have hjoint : ((ampPair Q hQ).joint κ).map (fun z => z.1.val.headD false) =
      (Q.toKeyExchange.execute κ).map
        (fun o => o.aliceKey.headD false != o.bobKey.headD false) := by
    calc
      _ = (((ampPair Q hQ).joint κ).map (fun z => (z.1.val, z.2))).map
          (fun p => p.1.headD false) := by rw [PMF.map_comp]; rfl
      _ = ((Q.toKeyExchange.execute κ).map
          (fun o => ((o.aliceKey.headD false != o.bobKey.headD false) :: o.transcript,
            o.aliceKey.headD false))).map (fun p => p.1.headD false) := by
          rw [map_joint_ampPair]
      _ = _ := by rw [PMF.map_comp]; rfl
  have hjoint' : ((ampPair Q hQ).joint κ).map (fun z => z.1.val.headD false) =
      (Q.toKeyExchange.execute κ).map (fun o => decide (o.aliceKey ≠ o.bobKey)) :=
    hjoint.trans (disagree_map_eq_head_disagree hbit κ).symm
  have hpre : (fun o : KeyExchange.Outcome (List Bool) (fun _ => List Bool) =>
      decide (o.aliceKey ≠ o.bobKey)) ⁻¹' ({true} : Set Bool) =
      {o | o.aliceKey ≠ o.bobKey} := by
    ext o
    simp
  have hcell : (maskedCellLaw Q hQ κ mask).toOuterMeasure {c | c.x ≠ c.y} =
      PMF.toOuterMeasure
        ((maskedCellLaw Q hQ κ mask).map (fun c : Cell => decide (c.x ≠ c.y))) {true} := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext c
    simp
  calc
    disagreeMass (maskedCellLaw Q hQ κ mask) =
        (PMF.toOuterMeasure
          ((maskedCellLaw Q hQ κ mask).map (fun c : Cell => decide (c.x ≠ c.y)))
          {true}).toReal := by
        unfold disagreeMass
        rw [hcell]
    _ = (PMF.toOuterMeasure
          (((ampPair Q hQ).joint κ).map (fun z => z.1.val.headD false)) {true}).toReal := by
        rw [masked_cell_law_disagree_marginal hQ κ mask]
    _ = (PMF.toOuterMeasure (Q.toKeyExchange.execute κ)
          {o | o.aliceKey ≠ o.bobKey}).toReal := by
        rw [hjoint', PMF.toOuterMeasure_map_apply, hpre]
    _ = (Q.toKeyExchange.disagreement κ).toReal := rfl

/-- The masked cell law is unflagged with probability at most one minus the density of the mask
plus the disagreement probability of `Q`. -/
theorem openMass_maskedCellLaw_le {Q : AltProtocol} (hQ : Q.IsPoly) (hbit : Q.OneBit)
    (κ : ℕ) (mask) :
    openMass (maskedCellLaw Q hQ κ mask) ≤
      1 - ((Cslib.ProbComp.eval ((ampPair Q hQ).latentSample κ >>= mask)) true).toReal +
        (Q.toKeyExchange.disagreement κ).toReal := by
  classical
  let μ := (ampPair Q hQ).joint κ
  let ν : (ampPair Q hQ).Observation κ × Bool → PMF (Bool × Bool) := fun z =>
    (Cslib.ProbComp.eval (mask z)).bind fun fired =>
      (if fired then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2).map
        fun ℓ => (fired, ℓ)
  let ρ : PMF (((ampPair Q hQ).Observation κ × Bool) × Bool × Bool) :=
    μ.bind fun z => (ν z).map fun p => (z, p)
  let f : ((ampPair Q hQ).Observation κ × Bool) × Bool × Bool → Cell := fun ω =>
    ⟨ω.2.2, Bool.xor ω.2.2 (ω.1.1.val.headD false),
      ω.1.1.val.tail ++ List.replicate (Q.rounds κ % 2) false, [],
      ω.2.1 && !(ω.1.1.val.headD false)⟩
  have hrepr : maskedCellLaw Q hQ κ mask = ρ.map f := by
    simp only [maskedCellLaw, μ, ρ, ν, f, PMF.map_bind, PMF.map_comp, Function.comp_def]
  let fireOf : ((ampPair Q hQ).Observation κ × Bool) × Bool × Bool → Bool :=
    fun ω => ω.2.1
  let disagreeOf : ((ampPair Q hQ).Observation κ × Bool) × Bool × Bool → Bool :=
    fun ω => ω.1.1.val.headD false
  have hpre : f ⁻¹' {c : Cell | c.g = false} =
      {ω | fireOf ω = false ∨ disagreeOf ω = true} := by
    ext ω
    rcases ω with ⟨z, fired, ℓ⟩
    cases fired <;> cases hz : z.1.val.headD false <;>
      simp [f, fireOf, disagreeOf]
  have hcover : ∀ ω ∈ f ⁻¹' {c : Cell | c.g = false},
      ω ∈ {ω | fireOf ω = false} ∨ ω ∈ {ω | disagreeOf ω = true} := by
    intro ω hω
    rw [hpre] at hω
    exact hω
  have hopen : openMass (maskedCellLaw Q hQ κ mask) ≤
      (ρ.toOuterMeasure {ω | fireOf ω = false}).toReal +
        (ρ.toOuterMeasure {ω | disagreeOf ω = true}).toReal := by
    unfold openMass
    rw [hrepr, PMF.toOuterMeasure_map_apply]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_add ρ hcover
  have hfirst : ρ.map Prod.fst = μ := by
    dsimp [ρ]
    exact Cslib.Probability.PMF.map_fst_bind_pair μ ν
  have hsecond : ρ.map Prod.snd = μ.bind ν := by
    dsimp [ρ]
    rw [PMF.map_bind]
    congr 1
    funext z
    rw [PMF.map_comp]
    exact PMF.map_id _
  have hν (z : (ampPair Q hQ).Observation κ × Bool) :
      (ν z).map Prod.fst = Cslib.ProbComp.eval (mask z) := by
    exact Cslib.Probability.PMF.map_fst_bind_pair (Cslib.ProbComp.eval (mask z))
      (fun fired =>
        if fired then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure z.2)
  have hfirelaw : ρ.map fireOf = μ.bind fun z => Cslib.ProbComp.eval (mask z) := by
    calc
      ρ.map fireOf = (ρ.map Prod.snd).map Prod.fst := by
        rw [PMF.map_comp]
        rfl
      _ = (μ.bind ν).map Prod.fst := by rw [hsecond]
      _ = μ.bind fun z => (ν z).map Prod.fst := by rw [PMF.map_bind]
      _ = _ := by congr 1; funext z; exact hν z
  have hdislaw : ρ.map disagreeOf = μ.map (fun z => z.1.val.headD false) := by
    calc
      ρ.map disagreeOf = (ρ.map Prod.fst).map (fun z => z.1.val.headD false) := by
        rw [PMF.map_comp]
        rfl
      _ = _ := by rw [hfirst]
  have hdislaw' : ρ.map disagreeOf =
      (maskedCellLaw Q hQ κ mask).map (fun c : Cell => decide (c.x ≠ c.y)) := by
    calc
      _ = μ.map (fun z => z.1.val.headD false) := hdislaw
      _ = _ := (masked_cell_law_disagree_marginal hQ κ mask).symm
  have hpreCell : (fun c : Cell => decide (c.x ≠ c.y)) ⁻¹' ({true} : Set Bool) =
      {c : Cell | c.x ≠ c.y} := by
    ext c
    simp
  have hdisagree : (ρ.toOuterMeasure {ω | disagreeOf ω = true}).toReal =
      (Q.toKeyExchange.disagreement κ).toReal := by
    calc
      _ = (PMF.toOuterMeasure (ρ.map disagreeOf) {true}).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      _ = (PMF.toOuterMeasure
          ((maskedCellLaw Q hQ κ mask).map
            (fun c : Cell => decide (c.x ≠ c.y))) {true}).toReal := by
        rw [hdislaw']
      _ = ((maskedCellLaw Q hQ κ mask).toOuterMeasure {c : Cell | c.x ≠ c.y}).toReal := by
        rw [PMF.toOuterMeasure_map_apply, hpreCell]
      _ = (Q.toKeyExchange.disagreement κ).toReal := by
        rw [← disagreeMass_maskedCellLaw hQ hbit κ mask]
        rfl
  have hmaskLaw : μ.bind (fun z => Cslib.ProbComp.eval (mask z)) =
      Cslib.ProbComp.eval ((ampPair Q hQ).latentSample κ >>= mask) := by
    rw [Cslib.ProbComp.eval_bind, (ampPair Q hQ).eval_latentSample]
  have hfire : (ρ.toOuterMeasure {ω | fireOf ω = false}).toReal =
      1 - ((Cslib.ProbComp.eval ((ampPair Q hQ).latentSample κ >>= mask)) true).toReal := by
    calc
      _ = ((μ.bind fun z => Cslib.ProbComp.eval (mask z)).toOuterMeasure {false}).toReal := by
        rw [← hfirelaw, PMF.toOuterMeasure_map_apply]
        rfl
      _ = 1 - ((Cslib.ProbComp.eval ((ampPair Q hQ).latentSample κ >>= mask)) true).toReal := by
        rw [hmaskLaw]
        have hfalse : ({true} : Set Bool)ᶜ = {false} := by
          ext b
          cases b <;> simp
        have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (Cslib.ProbComp.eval ((ampPair Q hQ).latentSample κ >>= mask)) ({true} : Set Bool)
        rw [hfalse, PMF.toOuterMeasure_apply_singleton,
          PMF.toOuterMeasure_apply_singleton] at hsum
        rw [PMF.toOuterMeasure_apply_singleton]
        linarith
  rw [hfire, hdisagree] at hopen
  exact hopen

/-- The masked sampler, read through `ampSampleCell`, is the masked cell law with the flag
cleared. -/
theorem eval_maskedSample_map_cell (Q : AltProtocol) (hQ : Q.IsPoly) (κ : ℕ) (mask) :
    (Cslib.ProbComp.eval (Cslib.Crypto.Pseudoentropy.maskedSample
        ((ampPair Q hQ).latentSample κ) (fun v => (ampPair Q hQ).encode κ v.1) Prod.snd
        mask)).map (ampSampleCell Q κ) =
      (maskedCellLaw Q hQ κ mask).map Cell.unghost := by
  rw [Cslib.Crypto.Pseudoentropy.eval_maskedSample]
  simp_rw [Cslib.Crypto.Pseudoentropy.eval_maskBit]
  rw [Cslib.Crypto.Pseudoentropy.SamplablePair.eval_latentSample]
  simp only [maskedCellLaw, PMF.map_comp, PMF.map_bind]
  congr 1

/-- The test on a fixed sample list is the guess made from the top cells of its associated cells.
It uses the top cells' key bits and public view. -/
private theorem amp_test_eq_top_cells {Q : AltProtocol}
    (p : AmpSchedule) (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool))
    (κ : ℕ) (samples : List (List Bool × Bool)) (hlen : samples.length = p.N κ) :
    ampTest Q p G (κ, []) samples =
      (fun k : List Bool => decide (k =
          (topCells (p.r κ) (AmpSchedule.s κ) κ
            (samples.map (ampSampleCell Q κ))).map Cell.x)) <$>
        G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ
            (samples.map (ampSampleCell Q κ))).flatMap Cell.lp ++
          gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
            (topCells (p.r κ) (AmpSchedule.s κ) κ
              (samples.map (ampSampleCell Q κ)))) := by
  classical
  let cs := samples.map (ampSampleCell Q κ)
  have hxs : samples.map Prod.snd = cs.map Cell.x := by
    simp [cs, ampSampleCell]
  have hys : samples.map (fun z => Bool.xor z.2 (z.1.headD false)) =
      cs.map Cell.y := by
    simp [cs, ampSampleCell]
  have hlp : samples.flatMap
      (fun z => z.1.tail ++ List.replicate (Q.rounds κ % 2) false) =
      cs.flatMap Cell.lp := by
    simp only [cs, List.flatMap_map, ampSampleCell]
  have hx : (cs.map Cell.x).length = κ * 4 ^ AmpSchedule.s κ * p.r κ := by
    simp only [cs, List.length_map]
    rw [hlen]
    rfl
  have hy : (cs.map Cell.y).length = κ * 4 ^ AmpSchedule.s κ * p.r κ := by
    simp only [cs, List.length_map]
    rw [hlen]
    rfl
  have hgl : ∀ c ∈ cs, c.gl = [] := by
    intro c hc
    change c ∈ samples.map (ampSampleCell Q κ) at hc
    rcases List.mem_map.mp hc with ⟨z, _, rfl⟩
    rfl
  have hcslen : cs.length = κ * 4 ^ AmpSchedule.s κ * p.r κ := by
    simpa only [List.length_map] using hx
  have hspec := levelCells_spec (p.r κ) (AmpSchedule.s κ) κ cs
    hcslen hgl (AmpSchedule.s κ) (Nat.le_refl _)
  have htopForget : topCells (p.r κ) (AmpSchedule.s κ) κ (cs.map Cell.forget) =
      (topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.forget := by
    simpa only [topCells] using hspec.2.2.2.2.2.2.2
  have hlpTop : cs.flatMap Cell.lp =
      (topCells (p.r κ) (AmpSchedule.s κ) κ cs).flatMap Cell.lp := by
    simpa only [topCells] using hspec.2.2.2.2.2.2.1.symm
  have hbit : bitCells (cs.map Cell.x) (cs.map Cell.y) = cs.map Cell.forget := by
    revert hgl
    induction cs with
    | nil =>
        intro hgl
        rfl
    | cons c cs ih =>
        intro hgl
        have hc : c.gl = [] := hgl c (by simp)
        have htail : ∀ d ∈ cs, d.gl = [] := by
          intro d hd
          exact hgl d (by simp [hd])
        have htailBit : List.zipWith
            (fun x y => (⟨x, y, [], [], false⟩ : Cell))
            (cs.map Cell.x) (cs.map Cell.y) = cs.map Cell.forget := by
          simpa only [bitCells] using ih htail
        simp only [bitCells, List.map_cons, List.zipWith_cons_cons]
        rw [htailBit]
        simp [Cell.forget, hc]
  have hview : gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
        ((topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.forget) =
      gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
        (topCells (p.r κ) (AmpSchedule.s κ) κ cs) := by
    simp [gateView, Cell.forget, List.flatMap_map]
  have hviewRun : gateView (κ * 4 ^ AmpSchedule.s κ) (AmpSchedule.s κ)
        ((topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.forget) =
      gateView (κ * 4 ^ AmpSchedule.s κ) (AmpSchedule.s κ)
        (topCells (p.r κ) (AmpSchedule.s κ) κ cs) := by
    simpa [AmpSchedule.W] using hview
  have htopX : ((topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.forget).map Cell.x =
      (topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.x := by
    simp [Cell.forget, List.map_map, Function.comp_def]
  have htopY : ((topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.forget).map Cell.y =
      (topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.y := by
    simp [Cell.forget, List.map_map, Function.comp_def]
  have hphase : (itPhase p.r AmpSchedule.s id).run κ (cs.map Cell.x)
      (cs.map Cell.y) [] [] =
        (gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
            (topCells (p.r κ) (AmpSchedule.s κ) κ cs),
          (topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.x,
          (topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.y) := by
    have hrun := run_itPhase p.r AmpSchedule.s id κ (cs.map Cell.x) (cs.map Cell.y)
      [] [] hx hy
    rw [hbit] at hrun
    simp only [id] at hrun
    rw [htopForget] at hrun
    rw [hviewRun, htopX, htopY] at hrun
    simpa [AmpSchedule.W] using hrun
  change (fun k : List Bool => decide (k =
      ((itPhase p.r AmpSchedule.s id).run κ (samples.map Prod.snd)
        (samples.map fun z => Bool.xor z.2 (z.1.headD false)) [] []).2.1)) <$>
      G κ (samples.flatMap
        (fun z => z.1.tail ++ List.replicate (Q.rounds κ % 2) false) ++
        ((itPhase p.r AmpSchedule.s id).run κ (samples.map Prod.snd)
          (samples.map fun z => Bool.xor z.2 (z.1.headD false)) [] []).1) = _
  rw [hxs, hys, hlp, hphase, hlpTop]

/-- Repeated masked samples have the law of independent cells of `maskedCellLaw`, with flags
cleared by the sampler. -/
private theorem masked_test_iid_cells_eq {Q : AltProtocol}
    (hQ : Q.IsPoly) (p : AmpSchedule)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ)
    (mask : (ampPair Q hQ).Observation κ × Bool → Cslib.ProbComp Bool) :
    ((Cslib.ProbComp.eval (Cslib.OracleComp.replicate (p.N κ)
        (Cslib.Crypto.Pseudoentropy.maskedSample
          ((ampPair Q hQ).latentSample κ)
          (fun v => (ampPair Q hQ).encode κ v.1) Prod.snd mask) >>=
        ampTest Q p G (κ, []))) true).toReal =
      (((Cslib.Probability.PMF.iid (maskedCellLaw Q hQ κ mask) (p.N κ)).bind
        fun ω => Cslib.ProbComp.eval
          ((fun k : List Bool => decide (k =
              (topCells (p.r κ) (AmpSchedule.s κ) κ
                ((List.ofFn ω).map Cell.unghost)).map Cell.x)) <$>
            G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ
                ((List.ofFn ω).map Cell.unghost)).flatMap Cell.lp ++
              gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
                (topCells (p.r κ) (AmpSchedule.s κ) κ
                  ((List.ofFn ω).map Cell.unghost))))) true).toReal := by
  let sample : Cslib.ProbComp (List Bool × Bool) :=
    Cslib.Crypto.Pseudoentropy.maskedSample
      ((ampPair Q hQ).latentSample κ)
      (fun v => (ampPair Q hQ).encode κ v.1) Prod.snd mask
  let ν := Cslib.ProbComp.eval sample
  let μ := maskedCellLaw Q hQ κ mask
  let n := p.N κ
  let testCell (cs : List Cell) : PMF Bool :=
    Cslib.ProbComp.eval
      ((fun k : List Bool => decide (k =
          (topCells (p.r κ) (AmpSchedule.s κ) κ cs).map Cell.x)) <$>
        G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ cs).flatMap Cell.lp ++
          gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
            (topCells (p.r κ) (AmpSchedule.s κ) κ cs)))
  have hcell : ν.map (ampSampleCell Q κ) = μ.map Cell.unghost := by
    dsimp [ν, sample, μ]
    exact eval_maskedSample_map_cell Q hQ κ mask
  have hdist :
      Cslib.ProbComp.eval
          (Cslib.OracleComp.replicate n sample >>= ampTest Q p G (κ, [])) =
        (Cslib.Probability.PMF.iid μ n).bind
          (fun ω => testCell ((List.ofFn ω).map Cell.unghost)) := by
    rw [Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_replicate_iid,
      PMF.bind_map]
    change (Cslib.Probability.PMF.iid ν n).bind
        (fun xs => Cslib.ProbComp.eval
          (ampTest Q p G (κ, []) (List.ofFn xs))) = _
    calc
      _ = (Cslib.Probability.PMF.iid ν n).bind
          (fun xs => testCell ((List.ofFn xs).map (ampSampleCell Q κ))) := by
        apply Cslib.Probability.PMF.bind_congr_on_support _ _ _
        intro xs hxs
        have hstep := amp_test_eq_top_cells
          (Q := Q) p G κ (List.ofFn xs) (by simp [n])
        rw [hstep]
      _ = (Cslib.Probability.PMF.iid (ν.map (ampSampleCell Q κ)) n).bind
          (fun cs => testCell (List.ofFn cs)) := by
        rw [Cslib.Probability.PMF.iid_map, PMF.bind_map]
        congr 1
        funext xs
        change testCell ((List.ofFn xs).map (ampSampleCell Q κ)) =
          testCell (List.ofFn (fun i => ampSampleCell Q κ (xs i)))
        exact congrArg testCell (List.ofFn_comp' xs (ampSampleCell Q κ)).symm
      _ = (Cslib.Probability.PMF.iid (μ.map Cell.unghost) n).bind
          (fun cs => testCell (List.ofFn cs)) := by rw [hcell]
      _ = (Cslib.Probability.PMF.iid μ n).bind
          (fun ω => testCell ((List.ofFn ω).map Cell.unghost)) := by
        rw [Cslib.Probability.PMF.iid_map, PMF.bind_map]
        congr 1
        funext ω
        change testCell (List.ofFn (fun i => Cell.unghost (ω i))) =
          testCell ((List.ofFn ω).map Cell.unghost)
        exact congrArg testCell (List.ofFn_comp' ω Cell.unghost)
  rw [hdist]

private theorem unghost_chunks_map {α β : Type*}
    (m n : ℕ) (l : List α) (f : α → β) :
    chunks m n (l.map f) = (chunks m n l).map (List.map f) := by
  simp [chunks, ← List.map_drop, ← List.map_take]

private theorem unghost_lp_flat_map (cs : List Cell) :
    (cs.map Cell.unghost).flatMap Cell.lp = cs.flatMap Cell.lp := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [Cell.unghost, ih]

private theorem unghost_xor_node (cs : List Cell) :
    Cell.unghost (xorNode cs) = xorNode (cs.map Cell.unghost) := by
  simp [Cell.unghost, xorNode, List.foldr_map, List.map_map, Function.comp_def,
    unghost_lp_flat_map]

private theorem unghost_rec_node (a b : Cell) :
    Cell.unghost (recNode a b) = recNode (Cell.unghost a) (Cell.unghost b) := by
  simp [Cell.unghost, recNode]

private theorem unghost_gl_flat_map (cs : List Cell) (t : ℕ) :
    (cs.map Cell.unghost).flatMap (fun c => c.gl.getD t []) =
      cs.flatMap (fun c => c.gl.getD t []) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (Cell.unghost c).gl.getD t [] ++
        (cs.map Cell.unghost).flatMap (fun c => c.gl.getD t []) =
      c.gl.getD t [] ++ cs.flatMap (fun c => c.gl.getD t [])
    rw [ih]
    rfl

private theorem unghost_gate_view (W s : ℕ)
    (tops : List Cell) :
    gateView W s (tops.map Cell.unghost) = gateView W s tops := by
  unfold gateView
  apply List.flatMap_congr
  intro t ht
  dsimp only
  rw [unghost_gl_flat_map]

private theorem unghost_get_d_map (cs : List Cell) (i : ℕ) :
    (cs.map Cell.unghost).getD i default = Cell.unghost (cs.getD i default) := by
  induction cs generalizing i with
  | nil =>
    change (⟨false, false, [], [], false⟩ : Cell) =
      Cell.unghost (⟨false, false, [], [], false⟩ : Cell)
    rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [Cell.unghost] using ih i

private theorem unghost_rec_level (cs : List Cell) :
    recLevel (cs.map Cell.unghost) = (recLevel cs).map Cell.unghost := by
  unfold recLevel
  rw [show (cs.map Cell.unghost).length = cs.length by simp]
  rw [unghost_chunks_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def]
  rw [unghost_get_d_map, unghost_get_d_map, ← unghost_rec_node]

private theorem unghost_xor_level (cs : List Cell) :
    xorLevel (cs.map Cell.unghost) = (xorLevel cs).map Cell.unghost := by
  unfold xorLevel
  rw [show (cs.map Cell.unghost).length = cs.length by simp]
  rw [unghost_chunks_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def]
  exact (unghost_xor_node p).symm

private theorem unghost_level_up (cs : List Cell) :
    levelUp (cs.map Cell.unghost) = (levelUp cs).map Cell.unghost := by
  rw [levelUp, levelUp, unghost_rec_level, unghost_xor_level]

private theorem unghost_level_zero (r W : ℕ)
    (leaves : List Cell) :
    level0 r W (leaves.map Cell.unghost) = (level0 r W leaves).map Cell.unghost := by
  unfold level0
  rw [unghost_chunks_map]
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def]
  exact (unghost_xor_node p).symm

private theorem unghost_iterate
    (r s K : ℕ) (leaves : List Cell) (t : ℕ) :
    levelUp^[t] (level0 r (K * 4 ^ s) (leaves.map Cell.unghost)) =
      (levelUp^[t] (level0 r (K * 4 ^ s) leaves)).map Cell.unghost := by
  induction t with
  | zero => exact unghost_level_zero r _ leaves
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      unghost_level_up]

private theorem unghost_top_cells
    (r s K : ℕ) (leaves : List Cell) :
    topCells r s K (leaves.map Cell.unghost) = (topCells r s K leaves).map Cell.unghost := by
  exact unghost_iterate r s K leaves s

/-- Clearing the leaf flags does not change the test's top-cell view or key. -/
private theorem masked_test_unghost_invariant {μ : PMF Cell} (p : AmpSchedule)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ) :
    (((Cslib.Probability.PMF.iid μ (p.N κ)).bind fun ω => Cslib.ProbComp.eval
      ((fun k : List Bool => decide (k =
          (topCells (p.r κ) (AmpSchedule.s κ) κ
            ((List.ofFn ω).map Cell.unghost)).map Cell.x)) <$>
        G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ
            ((List.ofFn ω).map Cell.unghost)).flatMap Cell.lp ++
          gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
            (topCells (p.r κ) (AmpSchedule.s κ) κ
              ((List.ofFn ω).map Cell.unghost))))) true).toReal =
    (((Cslib.Probability.PMF.iid μ (p.N κ)).bind fun ω => Cslib.ProbComp.eval
      ((fun k : List Bool => decide (k =
          (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)).map Cell.x)) <$>
        G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)).flatMap Cell.lp ++
          gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
              (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω))))) true).toReal := by
  have hkernel :
      (fun ω : Fin (p.N κ) → Cell => Cslib.ProbComp.eval
        ((fun k : List Bool => decide (k =
            (topCells (p.r κ) (AmpSchedule.s κ) κ
              ((List.ofFn ω).map Cell.unghost)).map Cell.x)) <$>
          G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ
              ((List.ofFn ω).map Cell.unghost)).flatMap Cell.lp ++
            gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
              (topCells (p.r κ) (AmpSchedule.s κ) κ
                ((List.ofFn ω).map Cell.unghost))))) =
      (fun ω : Fin (p.N κ) → Cell => Cslib.ProbComp.eval
        ((fun k : List Bool => decide (k =
            (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)).map Cell.x)) <$>
          G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)).flatMap Cell.lp ++
            gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
              (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω))))) := by
    funext ω
    rw [unghost_top_cells]
    let tops := topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)
    have hkey : (tops.map Cell.unghost).map Cell.x = tops.map Cell.x := by
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      rfl
    rw [hkey, unghost_lp_flat_map, unghost_gate_view]
  rw [hkernel]

/-- The flip-symmetric guessing bound controls acceptance by the top-cell open mass plus `2⁻κ`.
The bound applies to the iid law of masked cells. -/
private theorem masked_test_iid_accept_bound {μ : PMF Cell}
    (hμ : FlipSym μ) (p : AmpSchedule)
    (G : KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ) :
    (((Cslib.Probability.PMF.iid μ (p.N κ)).bind fun ω => Cslib.ProbComp.eval
      ((fun k : List Bool => decide (k =
          (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)).map Cell.x)) <$>
        G κ ((topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω)).flatMap Cell.lp ++
          gateView (AmpSchedule.W κ) (AmpSchedule.s κ)
            (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω))))) true).toReal ≤
      (κ : ℝ) * openMass (levelLaw μ (p.r κ) (AmpSchedule.s κ)) +
        (1 / 2 : ℝ) ^ κ := by
  classical
  let view (v : Fin κ → List Bool × List (List Bool)) : List Bool :=
    (List.ofFn v).flatMap Prod.fst ++
      (List.range (AmpSchedule.s κ)).flatMap fun t =>
        let seg := (List.ofFn v).flatMap fun q => q.2.getD t []
        seg ++ List.replicate (AmpSchedule.W κ - seg.length) false
  let guess (v : Fin κ → List Bool × List (List Bool)) : PMF (List Bool) :=
    Cslib.ProbComp.eval (G κ (view v))
  let accept (tops : List Cell) : PMF Bool :=
    Cslib.ProbComp.eval ((fun k : List Bool => decide (k = tops.map Cell.x)) <$>
      G κ (tops.flatMap Cell.lp ++
        gateView (AmpSchedule.W κ) (AmpSchedule.s κ) tops))
  have hview (ψ : Fin κ → Cell) :
      view (fun j => ((ψ j).lp, (ψ j).gl)) =
        (List.ofFn ψ).flatMap Cell.lp ++
          gateView (AmpSchedule.W κ) (AmpSchedule.s κ) (List.ofFn ψ) := by
    have hmap : List.ofFn (fun j => ((ψ j).lp, (ψ j).gl)) =
        (List.ofFn ψ).map (fun c => (c.lp, c.gl)) := by
      rw [List.map_ofFn]
      congr 1
    dsimp [view, gateView]
    rw [hmap]
    simp only [List.flatMap_map]
  have hkey (ψ : Fin κ → Cell) :
      (List.ofFn ψ).map Cell.x = List.ofFn (fun j => (ψ j).x) := by
    rw [List.map_ofFn]
    congr 1
  have haccept (ψ : Fin κ → Cell) :
      accept (List.ofFn ψ) =
        (guess (fun j => ((ψ j).lp, (ψ j).gl))).map
          (fun k => decide (k = List.ofFn (fun j => (ψ j).x))) := by
    dsimp [accept, guess]
    rw [Cslib.ProbComp.eval_map, hview, hkey]
  have hprob :
      (Cslib.Probability.PMF.iid μ (p.N κ)).bind
          (fun ω => accept (topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω))) =
        (Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) (AmpSchedule.s κ)) κ).bind
          (fun ψ =>
            (guess (fun j => ((ψ j).lp, (ψ j).gl))).map
              (fun k => decide (k = List.ofFn (fun j => (ψ j).x)))) := by
    calc
      _ = ((Cslib.Probability.PMF.iid μ (p.N κ)).map
          (fun ω => topCells (p.r κ) (AmpSchedule.s κ) κ (List.ofFn ω))).bind accept := by
            simp only [PMF.bind_map, Function.comp_def]
      _ = ((Cslib.Probability.PMF.iid
          (levelLaw μ (p.r κ) (AmpSchedule.s κ)) κ).map List.ofFn).bind accept := by
            congr 1
            simpa [AmpSchedule.N, AmpSchedule.W] using
              (law_topCells μ (p.r κ) (AmpSchedule.s κ) κ)
      _ = _ := by
            rw [PMF.bind_map]
            congr 1
            funext ψ
            exact haccept ψ
  have hbound := iid_guess_le
    (flipSym_levelLaw hμ (p.r κ) (AmpSchedule.s κ)) κ guess
  rw [hprob]
  exact hbound

/-- If the masked cell law satisfies `r e ≤ 1/32` and `u^r ≤ 1/32`, the test accepts `N κ`
independent masked samples with probability at most `2 · 2^{-κ}`. -/
theorem maskedTest_le {Q : Cslib.Crypto.AltProtocol} (hQ : Q.IsPoly)
    (p : Cslib.Crypto.KAAmp.AmpSchedule)
    (G : Cslib.Crypto.KeyExchange.KeyGuesser (List Bool) (fun _ => List Bool)) (κ : ℕ)
    (mask : (Cslib.Crypto.KAAmp.ampPair Q hQ).Observation κ × Bool → Cslib.ProbComp Bool)
    (h0 : (p.r κ : ℝ) * Cslib.Crypto.KAAmp.disagreeMass
      (Cslib.Crypto.KAAmp.maskedCellLaw Q hQ κ mask) ≤ 1 / 32)
    (h1 : Cslib.Crypto.KAAmp.openMass (Cslib.Crypto.KAAmp.maskedCellLaw Q hQ κ mask) ^ p.r κ
      ≤ 1 / 32) :
    ((Cslib.ProbComp.eval (Cslib.OracleComp.replicate (p.N κ)
        (Cslib.Crypto.Pseudoentropy.maskedSample
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).latentSample κ)
          (fun v => (Cslib.Crypto.KAAmp.ampPair Q hQ).encode κ v.1) Prod.snd mask) >>=
        Cslib.Crypto.KAAmp.ampTest Q p G (κ, []))) true).toReal ≤ 2 * (1 / 2 : ℝ) ^ κ := by
  let μ := maskedCellLaw Q hQ κ mask
  rw [masked_test_iid_cells_eq hQ p G κ mask, masked_test_unghost_invariant p G κ]
  have hμ : FlipSym μ := flipSym_maskedCellLaw Q hQ κ mask
  have h0' : (p.r κ : ℝ) * disagreeMass μ ≤ 1 / 32 := by
    simpa [μ] using h0
  have h1' : openMass μ ^ p.r κ ≤ 1 / 32 := by
    simpa [μ] using h1
  have hguess := masked_test_iid_accept_bound hμ p G κ
  have hlevel := openMass_levelLaw_le μ (p.r κ) h0' h1' (AmpSchedule.s κ)
  have hs : 2 * κ < 2 ^ AmpSchedule.s κ :=
    AmpSchedule.two_mul_lt_two_pow_s κ
  have hpow : (1 / 2 : ℝ) ^ (2 ^ AmpSchedule.s κ) ≤
      (1 / 2 : ℝ) ^ (2 * κ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hs)
  have hκnat : κ ≤ 2 ^ κ := (Nat.lt_two_pow_self (n := κ)).le
  have hx : 0 ≤ (1 / 2 : ℝ) ^ κ := pow_nonneg (by norm_num) _
  have hκpow : (κ : ℝ) * (1 / 2 : ℝ) ^ κ ≤ 1 := by
    have hpowpos : 0 < (2 : ℝ) ^ κ := by positivity
    calc
      (κ : ℝ) * (1 / 2 : ℝ) ^ κ = (κ : ℝ) / (2 : ℝ) ^ κ := by
        rw [one_div_pow]
        ring
      _ ≤ 1 := (div_le_one hpowpos).2 (by exact_mod_cast hκnat)
  have htail : (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ)) / 16 ≤
      (1 / 2 : ℝ) ^ κ := by
    have hprod : (κ : ℝ) * ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) ≤
        (1 / 2 : ℝ) ^ κ := by
      calc
        (κ : ℝ) * ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) ≤
            1 * ((1 / 2 : ℝ) ^ κ) := mul_le_mul_of_nonneg_right hκpow hx
        _ = (1 / 2 : ℝ) ^ κ := one_mul _
    have hpower : (1 / 2 : ℝ) ^ (2 * κ) =
        ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) := by
      rw [Nat.mul_comm, pow_mul]
      rw [pow_two]
    rw [hpower]
    calc
      (κ : ℝ) * ((1 / 2 : ℝ) ^ κ * (1 / 2 : ℝ) ^ κ) / 16 ≤
          (κ : ℝ) * ((1 / 2 : ℝ) ^ κ * (1 / 2 : ℝ) ^ κ) :=
        div_le_self (mul_nonneg (Nat.cast_nonneg κ) (mul_nonneg hx hx))
          (by norm_num : (1 : ℝ) ≤ 16)
      _ ≤ (1 / 2 : ℝ) ^ κ := by nlinarith [hprod]
  calc
    _ ≤ (κ : ℝ) * openMass (levelLaw μ (p.r κ) (AmpSchedule.s κ)) +
          (1 / 2 : ℝ) ^ κ := hguess
    _ ≤ (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 ^ AmpSchedule.s κ) / 16) +
          (1 / 2 : ℝ) ^ κ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hlevel (Nat.cast_nonneg _)) le_rfl
    _ ≤ 2 * (1 / 2 : ℝ) ^ κ := by
        calc
          _ ≤ (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ) / 16) +
              (1 / 2 : ℝ) ^ κ := by
                gcongr
          _ = (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ)) / 16 +
              (1 / 2 : ℝ) ^ κ := by ring
          _ ≤ 2 * (1 / 2 : ℝ) ^ κ := by linarith [htail]

/-- For one-bit `Q`, if `r κ` times the disagreement of `Q` is at most `1/32`, the amplified
protocol disagrees with probability at most `2^{-κ}`. -/
theorem disagreement_amp_le {Q : Cslib.Crypto.AltProtocol}
    (hbit : Q.OneBit) (p : Cslib.Crypto.KAAmp.AmpSchedule) (κ : ℕ)
    (h0 : (p.r κ : ℝ) * (Q.toKeyExchange.disagreement κ).toReal ≤ 1 / 32) :
    ((Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.disagreement κ).toReal ≤ (1 / 2 : ℝ) ^ κ := by
  let ρ := Q.toKeyExchange.execute κ
  let cellOf : KeyExchange.Outcome (List Bool) (fun _ => List Bool) → Cell := fun o =>
    (⟨o.aliceKey.headD false, o.bobKey.headD false, [], [], false⟩ : Cell)
  let μ := ρ.map cellOf
  have hμ : (p.r κ : ℝ) * disagreeMass μ ≤ 1 / 32 := by
    have hmass : disagreeMass μ ≤ (Q.toKeyExchange.disagreement κ).toReal := by
      change ((ρ.map cellOf).toOuterMeasure {c : Cell | c.x ≠ c.y}).toReal ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      apply Cslib.Probability.PMF.toOuterMeasure_toReal_mono ρ
      intro o ho
      change o.aliceKey.headD false ≠ o.bobKey.headD false at ho
      intro heq
      exact ho (congrArg (fun k : List Bool => k.headD false) heq)
    have hr : 0 ≤ (p.r κ : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left hmass hr) h0
  let s := AmpSchedule.s κ
  let phaseKey : (Fin (p.N κ) → KeyExchange.Outcome (List Bool) (fun _ => List Bool)) →
      List Bool × List Bool := fun os =>
    let xs := (List.ofFn os).map fun o => o.aliceKey.headD false
    let ys := (List.ofFn os).map fun o => o.bobKey.headD false
    let o := (itPhase p.r AmpSchedule.s id).run κ xs ys [] []
    (o.2.1, o.2.2)
  let keyOf : KeyExchange.Outcome (List Bool) (fun _ => List Bool) → List Bool × List Bool :=
    fun o => (o.aliceKey, o.bobKey)
  have hexecKeys :
      ((amp Q p).toKeyExchange.execute κ).map keyOf =
        (Cslib.Probability.PMF.iid ρ (p.N κ)).map phaseKey := by
    rw [execute_amp hbit p κ, PMF.map_comp]
    rfl
  let pairOfCells : List Cell → List Bool × List Bool := fun cs =>
    (cs.map Cell.x, cs.map Cell.y)
  let topPair : (Fin κ → Cell) → List Bool × List Bool := fun ω =>
    pairOfCells (List.ofFn ω)
  have hphaseTop :
      (Cslib.Probability.PMF.iid ρ (p.N κ)).map phaseKey =
        (Cslib.Probability.PMF.iid ρ (p.N κ)).map
          (fun os => pairOfCells
            (topCells (p.r κ) s κ (List.ofFn (fun i => cellOf (os i))))) := by
    congr 1
    funext os
    dsimp [phaseKey, pairOfCells]
    let xs := (List.ofFn os).map fun o => o.aliceKey.headD false
    let ys := (List.ofFn os).map fun o => o.bobKey.headD false
    have hxs : xs.length = κ * 4 ^ AmpSchedule.s κ * p.r κ := by
      simp [xs, AmpSchedule.N, AmpSchedule.W]
    have hys : ys.length = κ * 4 ^ AmpSchedule.s κ * p.r κ := by
      simp [ys, AmpSchedule.N, AmpSchedule.W]
    have hcells : Cslib.Crypto.KAAmp.bitCells xs ys =
        List.ofFn (fun i => cellOf (os i)) := by
      apply List.ext_getElem
      · simp [xs, ys, Cslib.Crypto.KAAmp.bitCells]
      · intro n hn₁ hn₂
        simp [Cslib.Crypto.KAAmp.bitCells, cellOf, xs, ys]
    rw [run_itPhase p.r AmpSchedule.s id κ xs ys [] [] hxs hys, hcells]
    rfl
  have htop :
      (Cslib.Probability.PMF.iid ρ (p.N κ)).map
          (fun os => pairOfCells
            (topCells (p.r κ) s κ (List.ofFn (fun i => cellOf (os i))))) =
        (Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).map topPair := by
    calc
      _ = (Cslib.Probability.PMF.iid μ (p.N κ)).map
          (fun cs => pairOfCells (topCells (p.r κ) s κ (List.ofFn cs))) := by
            rw [show μ = ρ.map cellOf by rfl,
              Cslib.Probability.PMF.iid_map ρ cellOf (p.N κ), PMF.map_comp]
            congr 1
      _ = ((Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).map List.ofFn).map
          pairOfCells := by
            have h := congrArg
              (fun law : PMF (List Cell) => law.map pairOfCells)
              (law_topCells μ (p.r κ) s κ)
            simpa [PMF.map_comp, Function.comp_def, AmpSchedule.N, AmpSchedule.W, s] using h
      _ = (Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).map topPair := by
            rw [PMF.map_comp]
            rfl
  have hfinal :
      ((amp Q p).toKeyExchange.execute κ).map keyOf =
        (Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).map topPair :=
    hexecKeys.trans (hphaseTop.trans htop)
  have hkeySet : {o | o.aliceKey ≠ o.bobKey} =
      keyOf ⁻¹' {z : List Bool × List Bool | z.1 ≠ z.2} := by
    ext o
    rfl
  have hRealEq :
      (((amp Q p).toKeyExchange.execute κ).toOuterMeasure
        {o | o.aliceKey ≠ o.bobKey}).toReal =
      ((Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).toOuterMeasure
        {ω | (topPair ω).1 ≠ (topPair ω).2}).toReal := by
    rw [hkeySet, ← PMF.toOuterMeasure_map_apply, hfinal,
      PMF.toOuterMeasure_map_apply]
    rfl
  have hsubset :
      {ω : Fin κ → Cell | (topPair ω).1 ≠ (topPair ω).2} ⊆
        {ω | ∃ i, ω i ∈ {c : Cell | c.x ≠ c.y}} := by
    intro ω hω
    by_contra hn
    have hcoord : ∀ i : Fin κ, (ω i).x = (ω i).y := by
      intro i
      by_contra hne
      exact hn ⟨i, hne⟩
    have hlist : (List.ofFn ω).map Cell.x = (List.ofFn ω).map Cell.y := by
      rw [← List.ofFn_comp' ω Cell.x, ← List.ofFn_comp' ω Cell.y]
      congr 1
      funext i
      exact hcoord i
    exact hω (by simpa [topPair, pairOfCells] using hlist)
  have hprob :
      ((Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).toOuterMeasure
        {ω | (topPair ω).1 ≠ (topPair ω).2}).toReal ≤
      (κ : ℝ) * disagreeMass (levelLaw μ (p.r κ) s) := by
    calc
      _ ≤ ((Cslib.Probability.PMF.iid (levelLaw μ (p.r κ) s) κ).toOuterMeasure
          {ω | ∃ i, ω i ∈ {c : Cell | c.x ≠ c.y}}).toReal :=
            Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsubset
      _ ≤ (κ : ℝ) * disagreeMass (levelLaw μ (p.r κ) s) := by
            have hmeasure := Cslib.Probability.PMF.iid_toOuterMeasure_exists_le
              (levelLaw μ (p.r κ) s) κ {c : Cell | c.x ≠ c.y}
            have hne : (κ : ENNReal) *
                (levelLaw μ (p.r κ) s).toOuterMeasure {c : Cell | c.x ≠ c.y} ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.natCast_ne_top κ)
                (Cslib.Probability.PMF.toOuterMeasure_ne_top
                  (levelLaw μ (p.r κ) s) {c : Cell | c.x ≠ c.y})
            have hreal := ENNReal.toReal_mono hne hmeasure
            simpa [disagreeMass, ENNReal.toReal_mul] using hreal
  have hlevel := disagreeMass_levelLaw_le μ (p.r κ) hμ s
  have hs : 2 * κ < 2 ^ s := by
    simpa [s] using AmpSchedule.two_mul_lt_two_pow_s κ
  have hpow : (1 / 2 : ℝ) ^ (2 ^ s) ≤ (1 / 2 : ℝ) ^ (2 * κ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hs)
  have hκnat : κ ≤ 2 ^ κ := (Nat.lt_two_pow_self (n := κ)).le
  have hx : 0 ≤ (1 / 2 : ℝ) ^ κ := pow_nonneg (by norm_num) _
  have hκpow : (κ : ℝ) * (1 / 2 : ℝ) ^ κ ≤ 1 := by
    have hpowpos : 0 < (2 : ℝ) ^ κ := by positivity
    calc
      (κ : ℝ) * (1 / 2 : ℝ) ^ κ = (κ : ℝ) / (2 : ℝ) ^ κ := by
        rw [one_div_pow]
        ring
      _ ≤ 1 := (div_le_one hpowpos).2 (by exact_mod_cast hκnat)
  have htail : (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ)) / 16 ≤
      (1 / 2 : ℝ) ^ κ := by
    have hprod : (κ : ℝ) * ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) ≤
        (1 / 2 : ℝ) ^ κ := by
      calc
        (κ : ℝ) * ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) ≤
            1 * ((1 / 2 : ℝ) ^ κ) := mul_le_mul_of_nonneg_right hκpow hx
        _ = (1 / 2 : ℝ) ^ κ := one_mul _
    have hpower : (1 / 2 : ℝ) ^ (2 * κ) =
        ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) := by
      rw [Nat.mul_comm, pow_mul]
      rw [pow_two]
    rw [hpower]
    calc
      (κ : ℝ) * ((1 / 2 : ℝ) ^ κ * (1 / 2 : ℝ) ^ κ) / 16 ≤
          (κ : ℝ) * ((1 / 2 : ℝ) ^ κ * (1 / 2 : ℝ) ^ κ) :=
      div_le_self (mul_nonneg (Nat.cast_nonneg κ) (mul_nonneg hx hx))
          (by norm_num : (1 : ℝ) ≤ 16)
      _ ≤ (1 / 2 : ℝ) ^ κ := by nlinarith [hprod]
  change (((amp Q p).toKeyExchange.execute κ).toOuterMeasure
    {o | o.aliceKey ≠ o.bobKey}).toReal ≤ (1 / 2 : ℝ) ^ κ
  rw [hRealEq]
  calc
    _ ≤ (κ : ℝ) * disagreeMass (levelLaw μ (p.r κ) s) := hprob
    _ ≤ (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 ^ s) / 16) :=
      mul_le_mul_of_nonneg_left hlevel (Nat.cast_nonneg _)
    _ ≤ (1 / 2 : ℝ) ^ κ := by
      calc
        _ ≤ (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ) / 16) := by
          calc
            (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 ^ s) / 16) =
                ((κ : ℝ) * (1 / 2 : ℝ) ^ (2 ^ s)) / 16 := by ring
            _ ≤ ((κ : ℝ) * (1 / 2 : ℝ) ^ (2 * κ)) / 16 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
                (by norm_num : (0 : ℝ) ≤ 16)
            _ = (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ) / 16) := by ring
        _ = (κ : ℝ) * ((1 / 2 : ℝ) ^ (2 * κ)) / 16 := by ring
        _ ≤ (1 / 2 : ℝ) ^ κ := htail

/-- The schedule's hard-core density and disagreement bound leave enough prediction gap for the
pair. -/
private theorem anon_ke_secure_gap_transfer {α β : ℝ} (hβα : β < α)
    (p : Cslib.Crypto.KAAmp.AmpSchedule) (hpa : β < (p.a : ℝ) / p.b) :
    ∀ᶠ κ : ℕ in Filter.atTop,
      (1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ)) / 2 + (κ : ℝ) ^ (-α) ≤
        (κ : ℝ) ^ (-β) := by
  have hlarge := Cslib.Crypto.KAAmp.eventually_le_rpow (sub_pos.mpr hβα) 2
  filter_upwards [hlarge, Filter.eventually_ge_atTop 1] with κ hlarge hκ
  have hκnat : 1 ≤ κ := hκ
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hρmono : (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) ≤ (κ : ℝ) ^ (-β) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hκnat)
    linarith
  have hden := (Cslib.Crypto.KAAmp.AmpSchedule.density_bounds p hκnat).2.trans hρmono
  have hpow : (κ : ℝ) ^ (-α) ≤ (κ : ℝ) ^ (-β) / 2 := by
    have hprod : 2 * (κ : ℝ) ^ β ≤ (κ : ℝ) ^ α := by
      calc
        2 * (κ : ℝ) ^ β ≤ (κ : ℝ) ^ (α - β) * (κ : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hlarge (by positivity)
        _ = (κ : ℝ) ^ α := by
          rw [← Real.rpow_add hκpos]
          congr 1
          ring
    have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hκpos _)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hκpos _))).2 hprod
    rw [Real.rpow_neg hκpos.le α, Real.rpow_neg hκpos.le β]
    calc
      ((κ : ℝ) ^ α)⁻¹ ≤ (2 * (κ : ℝ) ^ β)⁻¹ := hinv
      _ = ((κ : ℝ) ^ β)⁻¹ / 2 := by field_simp
  calc
    (1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ)) / 2 + (κ : ℝ) ^ (-α) ≤
        ((κ : ℝ) ^ (-β)) / 2 + (κ : ℝ) ^ (-β) / 2 := by
          have hdenHalf :
              (1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ)) / 2 ≤
                (κ : ℝ) ^ (-β) / 2 := by
            calc
              _ = (1 / 2 : ℝ) * (1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ)) := by ring
              _ ≤ (1 / 2 : ℝ) * (κ : ℝ) ^ (-β) :=
                mul_le_mul_of_nonneg_left hden (by norm_num)
              _ = _ := by ring
          exact add_le_add hdenHalf hpow
    _ = (κ : ℝ) ^ (-β) := by ring

/-- At large parameters, the schedule exponents bound disagreement, open mass, and the dyadic tail.
These bounds follow from the strict gaps between the schedule exponents and `α`. -/
private theorem anon_ke_secure_asymptotic_bounds {α : ℝ}
    (p : Cslib.Crypto.KAAmp.AmpSchedule) (hpc : (p.c : ℝ) / p.b < α) (k : ℕ) :
    ∀ᶠ κ : ℕ in Filter.atTop,
      4 ≤ κ ∧
      (p.r κ : ℝ) * (κ : ℝ) ^ (-α) ≤ 1 / 32 ∧
      (κ : ℝ) ^ (-α) ≤ (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 12 ∧
      (p.r κ : ℝ) * ((κ : ℝ) ^ (-((p.a : ℝ) / p.b))) / 12 ≥ 31 ∧
      2 * (1 / 2 : ℝ) ^ κ ≤ 1 / (4 * (κ : ℝ) ^ k) := by
  let ρ₁ : ℝ := (p.a : ℝ) / p.b
  let ρ₂ : ℝ := (p.c : ℝ) / p.b
  have haR : (p.a : ℝ) < p.c := by exact_mod_cast p.hac
  have hbR : (0 : ℝ) < p.b := by exact_mod_cast p.hb
  have hρ : ρ₁ < ρ₂ := by
    dsimp [ρ₁, ρ₂]
    exact div_lt_div_of_pos_right haR hbR
  have hρ₁nonneg : 0 ≤ ρ₁ := by
    dsimp [ρ₁]
    exact div_nonneg (by positivity) hbR.le
  have hρ₂pos : 0 < ρ₂ := hρ₁nonneg.trans_lt hρ
  have hε₁ : 0 < α - ρ₂ := sub_pos.mpr hpc
  have hε₂ : 0 < α - ρ₁ := sub_pos.mpr (lt_trans hρ hpc)
  have hε₃ : 0 < ρ₂ - ρ₁ := sub_pos.mpr hρ
  have hlarge₁ := Cslib.Crypto.KAAmp.eventually_le_rpow hε₁ 64
  have hlarge₂ := Cslib.Crypto.KAAmp.eventually_le_rpow hε₂ 12
  have hlarge₃ := Cslib.Crypto.KAAmp.eventually_le_rpow hε₃ 372
  have hnegl : Cslib.Crypto.Negligible (fun n => ((2 : NNReal) ^ n)⁻¹) :=
    Cslib.Crypto.negligible_inv_two_pow
  have hsmallEvent :=
    (Cslib.Crypto.negligible_iff_eventually_le_inv_pow.mp hnegl (k + 1))
  filter_upwards [hlarge₁, hlarge₂, hlarge₃, hsmallEvent,
      Filter.eventually_ge_atTop 8] with κ hlarge₁ hlarge₂ hlarge₃ hsmall hκ
  have hκnat : 1 ≤ κ := by omega
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hrBounds := p.r_bounds hκnat
  have hone : 1 ≤ (κ : ℝ) ^ ρ₂ :=
    Real.one_le_rpow (by exact_mod_cast hκnat) (le_of_lt hρ₂pos)
  have hrUpper : (p.r κ : ℝ) ≤ 2 * (κ : ℝ) ^ ρ₂ := by nlinarith [hrBounds.2]
  have hpow₁ : 64 * (κ : ℝ) ^ ρ₂ ≤ (κ : ℝ) ^ α := by
    calc
      64 * (κ : ℝ) ^ ρ₂ ≤ (κ : ℝ) ^ (α - ρ₂) * (κ : ℝ) ^ ρ₂ :=
        mul_le_mul_of_nonneg_right hlarge₁ (by positivity)
      _ = (κ : ℝ) ^ α := by
        rw [← Real.rpow_add hκpos]
        congr 1
        dsimp [ρ₂]
        ring
  have hfrac : (κ : ℝ) ^ ρ₂ / (κ : ℝ) ^ α ≤ 1 / 64 :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hκpos _)).2 (by nlinarith [hpow₁])
  have hnegα : (κ : ℝ) ^ (-α) = ((κ : ℝ) ^ α)⁻¹ := Real.rpow_neg hκpos.le α
  have hbound₁ : (p.r κ : ℝ) * (κ : ℝ) ^ (-α) ≤ 1 / 32 := by
    calc
      (p.r κ : ℝ) * (κ : ℝ) ^ (-α) ≤
          2 * (κ : ℝ) ^ ρ₂ * (κ : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_right hrUpper (by positivity)
      _ = 2 * ((κ : ℝ) ^ ρ₂ / (κ : ℝ) ^ α) := by rw [hnegα]; ring
      _ ≤ 1 / 32 := by nlinarith
  have hpow₂ : 12 * (κ : ℝ) ^ ρ₁ ≤ (κ : ℝ) ^ α := by
    calc
      12 * (κ : ℝ) ^ ρ₁ ≤ (κ : ℝ) ^ (α - ρ₁) * (κ : ℝ) ^ ρ₁ :=
        mul_le_mul_of_nonneg_right hlarge₂ (by positivity)
      _ = (κ : ℝ) ^ α := by
        rw [← Real.rpow_add hκpos]
        congr 1
        ring
  have hinv₂ := (inv_le_inv₀ (Real.rpow_pos_of_pos hκpos α)
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hκpos ρ₁))).2 hpow₂
  have hbound₂ : (κ : ℝ) ^ (-α) ≤ (κ : ℝ) ^ (-ρ₁) / 12 := by
    rw [Real.rpow_neg hκpos.le α, Real.rpow_neg hκpos.le ρ₁]
    calc
      ((κ : ℝ) ^ α)⁻¹ ≤ (12 * (κ : ℝ) ^ ρ₁)⁻¹ := hinv₂
      _ = ((κ : ℝ) ^ ρ₁)⁻¹ / 12 := by field_simp
  have hpow₃ : (κ : ℝ) ^ ρ₂ * (κ : ℝ) ^ (-ρ₁) = (κ : ℝ) ^ (ρ₂ - ρ₁) := by
    rw [← Real.rpow_add hκpos]
    congr 1
  have hbound₃ : (p.r κ : ℝ) * ((κ : ℝ) ^ (-ρ₁)) / 12 ≥ 31 := by
    calc
      31 ≤ (κ : ℝ) ^ (ρ₂ - ρ₁) / 12 := by nlinarith [hlarge₃]
      _ = (κ : ℝ) ^ ρ₂ * (κ : ℝ) ^ (-ρ₁) / 12 := by rw [hpow₃]
      _ ≤ (p.r κ : ℝ) * ((κ : ℝ) ^ (-ρ₁)) / 12 := by
        apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 12)
        exact mul_le_mul_of_nonneg_right hrBounds.1 (Real.rpow_nonneg (le_of_lt hκpos) _)
  have hsmallR : (1 / 2 : ℝ) ^ κ ≤ 1 / (κ : ℝ) ^ (k + 1) := by
    have hsmall' : ((2 : ℝ) ^ κ)⁻¹ ≤ 1 / (κ : ℝ) ^ (k + 1) := by exact_mod_cast hsmall
    simpa [one_div] using hsmall'
  have hκR : 8 ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hpowK : 8 * (κ : ℝ) ^ k ≤ (κ : ℝ) ^ (k + 1) := by
    calc
      8 * (κ : ℝ) ^ k ≤ κ * (κ : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hκR (pow_nonneg (Nat.cast_nonneg κ) k)
      _ = (κ : ℝ) ^ k * κ := by ring
      _ = (κ : ℝ) ^ (k + 1) := by rw [pow_succ]
  have hsmallR' : 2 * (1 / 2 : ℝ) ^ κ ≤ 2 / (κ : ℝ) ^ (k + 1) := by
    calc
      2 * (1 / 2 : ℝ) ^ κ ≤ 2 * (1 / (κ : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hsmallR (by norm_num)
      _ = 2 / (κ : ℝ) ^ (k + 1) := by ring
  have hsmallFinal : 2 / (κ : ℝ) ^ (k + 1) ≤ 1 / (4 * (κ : ℝ) ^ k) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [hpowK]
  refine ⟨by omega, hbound₁, hbound₂, hbound₃, hsmallR'.trans hsmallFinal⟩

/-- If `u ≤ 1 - x` and `r * x ≥ 31`, then Bernoulli's inequality bounds `u ^ r` by `1 / 32`. -/
private theorem bernoulli_open_mass_bound {u x : ℝ} {r : ℕ}
    (hu : 0 ≤ u) (hux : u ≤ 1 - x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : 31 ≤ (r : ℝ) * x) : u ^ r ≤ 1 / 32 := by
  have hbase : 0 ≤ 1 - x := by linarith
  have huPow : u ^ r ≤ (1 - x) ^ r := pow_le_pow_left₀ hu hux r
  have hbern : 32 ≤ (1 + x) ^ r := by
    have h := one_add_mul_le_pow (a := x) (by linarith) r
    nlinarith
  have hprod : (1 - x) ^ r * (1 + x) ^ r ≤ 1 := by
    calc
      (1 - x) ^ r * (1 + x) ^ r = ((1 - x) * (1 + x)) ^ r := by rw [← mul_pow]
      _ = (1 - x ^ 2) ^ r := by congr 1; ring
      _ ≤ 1 := by
        have hxSq : x ^ 2 ≤ 1 := by
          calc
            x ^ 2 = x * x := by ring
            _ ≤ 1 * 1 := mul_le_mul hx1 hx1 hx0 (by norm_num)
            _ = 1 := by norm_num
        exact pow_le_one₀ (by linarith) (by nlinarith [sq_nonneg x])
  have hnonneg : 0 ≤ (1 - x) ^ r := pow_nonneg hbase r
  have hprod' : 32 * (1 - x) ^ r ≤ 1 := by
    have hmul := mul_nonneg hnonneg (sub_nonneg.mpr hbern)
    nlinarith
  exact huPow.trans (by nlinarith)

/-- For one-bit polynomial-time `Q` with disagreement eventually at most `κ^{-α}` and guessing
bound `1 - κ^{-β}`, `β > 0`, and a schedule with `β < a/b` and `c/b < α`, the amplified protocol
is secure against polynomial-time key guessers. -/
theorem anonKESecure_amp {Q : Cslib.Crypto.AltProtocol} (hQ : Q.IsPoly)
    (hbit : Q.OneBit) {α β : ℝ} (hβ : 0 < β)
    (hagree : ∀ᶠ κ : ℕ in Filter.atTop,
      Q.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)))
    (hguess : Q.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β)))
    (p : Cslib.Crypto.KAAmp.AmpSchedule) (hpa : β < (p.a : ℝ) / p.b)
    (hpc : (p.c : ℝ) / p.b < α) :
    (Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) := by
  classical
  refine ⟨⟨fun _ _ => pure [], by
    simpa [Cslib.Crypto.KeyExchange.KeyGuesser.IsPPT] using
      (ComputableInPolyTime.const (Turing.MultiTapeTM.encBits [])).isPPTOn⟩, ?_⟩
  intro G hG
  let success : ℕ → NNReal := fun κ =>
    Cslib.Crypto.Game.succProbability ((Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.anonKEGame G κ)
  by_contra hnot
  have hnot' : ¬ ∀ k : ℕ, ∀ᶠ κ : ℕ in Filter.atTop,
      success κ ≤ 1 / (κ : NNReal) ^ k := by
    simpa only [success, Cslib.Crypto.negligible_iff_eventually_le_inv_pow] using hnot
  push Not at hnot'
  obtain ⟨k, hk⟩ := hnot'
  have hfrequently : ∃ᶠ κ : ℕ in Filter.atTop,
      (1 : NNReal) / (κ : NNReal) ^ k < success κ := by
    simpa using hk
  have hacR : (p.a : ℝ) < p.c := by exact_mod_cast p.hac
  have hbR : (0 : ℝ) < p.b := by exact_mod_cast p.hb
  have hρ : (p.a : ℝ) / p.b < (p.c : ℝ) / p.b :=
    div_lt_div_of_pos_right hacR hbR
  have hβα : β < α := lt_trans (lt_trans hpa hρ) hpc
  let density : ℕ → ℝ := fun κ => 1 / (Cslib.Probability.dyadicSize (p.D κ) : ℝ)
  have hdensityGap := anon_ke_secure_gap_transfer hβα p hpa
  have hpair : (Cslib.Crypto.KAAmp.ampPair Q hQ).HasGapWithAdvice
      (fun κ => density κ - Cslib.Probability.PMF.conditionalEntropy
        ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ)) (fun _ => []) := by
    exact Cslib.Crypto.KAAmp.ampPair_hasGap hQ hbit hagree hguess hdensityGap
  have hparams := anon_ke_secure_asymptotic_bounds p hpc k
  have hinverseGap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => 4 * Cslib.Probability.dyadicSize (p.N κ) * (κ + 1) ^ k)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    exact ((ComputableInPolyTime.const 4).unary_mul'
      (ComputableInPolyTime.unary_dyadicSize.comp
        (Cslib.Crypto.KAAmp.AmpSchedule.computableInPolyTime_N p))).unary_mul'
        ((ComputableInPolyTime.unary_pow k).comp
          (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 1)))
  have hgapPos : ∀ κ, 0 < 4 * Cslib.Probability.dyadicSize (p.N κ) * (κ + 1) ^ k := by
    intro κ
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Cslib.Probability.dyadicSize_pos _))
      (Nat.pow_pos (Nat.succ_pos κ))
  have hmaskEventual := hpair.eventually_exists_mask
    (test := Cslib.Crypto.KAAmp.ampTest Q p G)
    (htest := Cslib.Crypto.KAAmp.isPPTOn_ampTest hQ p hG)
    (count := p.N) (numerator := fun _ => 1) (densityBound := p.D)
    (inverseGap := fun κ => 4 * Cslib.Probability.dyadicSize (p.N κ) * (κ + 1) ^ k)
    (Cslib.Crypto.KAAmp.AmpSchedule.computableInPolyTime_N p) (.const 1)
    (Cslib.Crypto.KAAmp.AmpSchedule.computableInPolyTime_D p) hinverseGap hgapPos
  have htail := hdensityGap.and (hparams.and (hagree.and hmaskEventual))
  have hgood := hfrequently.and_eventually htail
  obtain ⟨κ, hgood⟩ := hgood.exists
  rcases hgood with ⟨hsucc, hrest⟩
  rcases hrest with ⟨hgapκ, hrest⟩
  rcases hrest with ⟨hparamsκ, hagreeκ, hmaskExists⟩
  rcases hparamsκ with ⟨hκ, hrerr, herrDensity, hrDensity, htailBound⟩
  have hκnat : 1 ≤ κ := by omega
  have hden : 1 ≤ Cslib.Probability.dyadicSize (p.D κ) :=
    Nat.succ_le_of_lt (Cslib.Probability.dyadicSize_pos _)
  have hthreshold : (↑(1 : ℕ) : ℝ) / Cslib.Probability.dyadicSize (p.D κ) ≤
      Cslib.Probability.PMF.conditionalEntropy
        ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ) +
        (density κ - Cslib.Probability.PMF.conditionalEntropy
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ)) := by
    dsimp [density]
    have heq : Cslib.Probability.PMF.conditionalEntropy
        ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ) +
          ((1 : ℝ) / Cslib.Probability.dyadicSize (p.D κ) -
            Cslib.Probability.PMF.conditionalEntropy
              ((Cslib.Crypto.KAAmp.ampPair Q hQ).joint κ)) =
        (1 : ℝ) / Cslib.Probability.dyadicSize (p.D κ) := by ring
    rw [heq]
    norm_num
  obtain ⟨mask, hmaskDensity, hmaskMin, hadv⟩ :=
    hmaskExists (by norm_num) hden (by simpa only [Nat.cast_one] using hthreshold)
  have hdis : (Q.toKeyExchange.disagreement κ).toReal ≤ (κ : ℝ) ^ (-α) :=
    ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (by positivity) _) hagreeκ
  let μ := Cslib.Crypto.KAAmp.maskedCellLaw Q hQ κ mask
  have h0 : (p.r κ : ℝ) * Cslib.Crypto.KAAmp.disagreeMass μ ≤ 1 / 32 := by
    rw [Cslib.Crypto.KAAmp.disagreeMass_maskedCellLaw hQ hbit κ mask]
    exact (mul_le_mul_of_nonneg_left hdis (by positivity)).trans hrerr
  have hopen : Cslib.Crypto.KAAmp.openMass μ ≤
      1 - (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 12 := by
    have hopen' := Cslib.Crypto.KAAmp.openMass_maskedCellLaw_le hQ hbit κ mask
    have hdensity := (Cslib.Crypto.KAAmp.AmpSchedule.density_bounds p hκnat).1
    have hdis' : (Q.toKeyExchange.disagreement κ).toReal ≤
        (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 12 := hdis.trans herrDensity
    have hprob : (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 6 ≤
        ((Cslib.ProbComp.eval
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).latentSample κ >>= mask)) true).toReal := by
      calc
        _ ≤ (1 : ℝ) / Cslib.Probability.dyadicSize (p.D κ) := hdensity
        _ = (↑(1 : ℕ) : ℝ) / Cslib.Probability.dyadicSize (p.D κ) := by norm_num
        _ ≤ _ := hmaskDensity
    linarith
  have hx0 : 0 ≤ (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 12 := by positivity
  have hx1 : (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 12 ≤ 1 := by
    have hρpos : 0 < (p.a : ℝ) / p.b := lt_trans (by linarith : 0 < β) hpa
    have hbase : 1 ≤ (κ : ℝ) := by exact_mod_cast hκnat
    have hp : (κ : ℝ) ^ (-((p.a : ℝ) / p.b)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ κ) ((p.a : ℝ) / p.b)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase (le_of_lt hρpos))
    nlinarith
  have hrx : 31 ≤ (p.r κ : ℝ) * ((κ : ℝ) ^ (-((p.a : ℝ) / p.b)) / 12) := by
    convert hrDensity using 1; ring
  have h1 : Cslib.Crypto.KAAmp.openMass μ ^ p.r κ ≤ 1 / 32 := by
    exact bernoulli_open_mass_bound
      (by exact ENNReal.toReal_nonneg) hopen hx0 hx1 hrx
  have hmasked := Cslib.Crypto.KAAmp.maskedTest_le hQ p G κ mask h0 h1
  have hreal := Cslib.Crypto.KAAmp.realTest_eq hQ hbit p G κ
  have hsuccR : 1 / (κ : ℝ) ^ k < (success κ : ℝ) := by exact_mod_cast hsucc
  let maskedSuccess : ℝ := ((Cslib.ProbComp.eval
      (Cslib.OracleComp.replicate (p.N κ)
        (Cslib.Crypto.Pseudoentropy.maskedSample
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).latentSample κ)
          (fun v => (Cslib.Crypto.KAAmp.ampPair Q hQ).encode κ v.1) Prod.snd mask) >>=
        Cslib.Crypto.KAAmp.ampTest Q p G (κ, []))) true).toReal
  have hmaskBound : maskedSuccess ≤
      1 / (4 * (κ : ℝ) ^ k) := hmasked.trans htailBound
  let realGame := Cslib.ProbComp.eval (Cslib.OracleComp.replicate (p.N κ)
        ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) >>= Cslib.Crypto.KAAmp.ampTest Q p G (κ, []))
  let maskedGame := Cslib.ProbComp.eval (Cslib.OracleComp.replicate (p.N κ)
        (Cslib.Crypto.Pseudoentropy.maskedSample
          ((Cslib.Crypto.KAAmp.ampPair Q hQ).latentSample κ)
          (fun v => (Cslib.Crypto.KAAmp.ampPair Q hQ).encode κ v.1) Prod.snd mask) >>=
        Cslib.Crypto.KAAmp.ampTest Q p G (κ, []))
  have hrealR : (Cslib.Crypto.Game.succProbability
      ((Cslib.Crypto.KAAmp.amp Q p).toKeyExchange.anonKEGame G κ) : ℝ) = success κ := by
    rfl
  have hreal' : ((Cslib.ProbComp.eval (Cslib.OracleComp.replicate (p.N κ)
      ((Cslib.Crypto.KAAmp.ampPair Q hQ).sample κ) >>=
      Cslib.Crypto.KAAmp.ampTest Q p G (κ, []))) true).toReal =
      success κ := by rw [hreal, hrealR]
  have hadvEq : (Cslib.Crypto.Game.advantage realGame maskedGame : ℝ) =
      |success κ - maskedSuccess| := by
    rw [Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability,
      Cslib.Crypto.Game.coe_succProbability]
    change |((realGame true).toReal) - ((maskedGame true).toReal)| = _
    rw [hreal', ← show maskedSuccess = (maskedGame true).toReal by rfl]
  have hadvSmall : |success κ - maskedSuccess| <
      1 / (4 * ((κ + 1 : ℝ) ^ k)) := by
    have hDpos : (0 : ℝ) < Cslib.Probability.dyadicSize (p.N κ) := by
      exact_mod_cast Cslib.Probability.dyadicSize_pos (p.N κ)
    have hadvCast := hadv
    change (Cslib.Crypto.Game.advantage realGame maskedGame : ℝ) <
      (Cslib.Probability.dyadicSize (p.N κ) : ℝ) /
        (↑(4 * Cslib.Probability.dyadicSize (p.N κ) * (κ + 1) ^ k) : ℝ) at hadvCast
    have hdenCast :
        (↑(4 * Cslib.Probability.dyadicSize (p.N κ) * (κ + 1) ^ k) : ℝ) =
          4 * (Cslib.Probability.dyadicSize (p.N κ) : ℝ) * ((κ + 1 : ℝ) ^ k) := by
      push_cast
      ring
    rw [hdenCast] at hadvCast
    calc
      |success κ - maskedSuccess| = (Cslib.Crypto.Game.advantage realGame maskedGame : ℝ) :=
        hadvEq.symm
      _ < (Cslib.Probability.dyadicSize (p.N κ) : ℝ) /
          (4 * (Cslib.Probability.dyadicSize (p.N κ) : ℝ) * ((κ + 1 : ℝ) ^ k)) := by
        exact hadvCast
      _ = 1 / (4 * ((κ + 1 : ℝ) ^ k)) := by field_simp
  have hdenpos : 0 < (κ : ℝ) ^ k := by positivity
  have hplus : 1 / (4 * ((κ + 1 : ℝ) ^ k)) ≤ 1 / (4 * (κ : ℝ) ^ k) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hk : (κ : ℝ) ≤ κ + 1 := by exact_mod_cast Nat.le_succ κ
    nlinarith [pow_le_pow_left₀ (by positivity) hk k]
  have hdiff : 1 / (κ : ℝ) ^ k - 1 / (4 * (κ : ℝ) ^ k) <
      success κ - maskedSuccess := by
    linarith
  have hdiffLower : 1 / (4 * (κ : ℝ) ^ k) < success κ - maskedSuccess := by
    have hinv : 0 < 1 / (κ : ℝ) ^ k := by positivity
    have hfactor : 1 / (4 * (κ : ℝ) ^ k) ≤
        1 / (κ : ℝ) ^ k - 1 / (4 * (κ : ℝ) ^ k) := by
      field_simp
      nlinarith
    exact hfactor.trans_lt hdiff
  have hdiffAbs : success κ - maskedSuccess ≤ |success κ - maskedSuccess| := le_abs_self _
  have hsmall : |success κ - maskedSuccess| < 1 / (4 * (κ : ℝ) ^ k) :=
    hadvSmall.trans_le hplus
  linarith

end Cslib.Crypto.KAAmp

namespace Cslib.Crypto

/-- One-bit amplification: a polynomial-time one-bit protocol with disagreement eventually at
most `κ^{-α}` and guessing bound `1 - κ^{-β}`, `0 < β < α`, yields a polynomial-time protocol
with negligible disagreement that is secure against polynomial-time key guessers. -/
theorem AltProtocol.exists_strong_of_weakBit
    {Q : Cslib.Crypto.AltProtocol} (hQ : Q.IsPoly) (hbit : Q.OneBit) {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hagree : ∀ᶠ κ : ℕ in Filter.atTop,
      Q.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)))
    (hguess : Q.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β))) :
    ∃ Q' : Cslib.Crypto.AltProtocol, Q'.IsPoly ∧
      Cslib.Crypto.Negligible (fun κ => (Q'.toKeyExchange.disagreement κ).toNNReal) ∧
      Q'.toKeyExchange.AnonKESecure Turing.MultiTapeTM.encBits
        (fun _ => Turing.MultiTapeTM.encBits) := by
  obtain ⟨q₁, hβq₁, hq₁q₂'⟩ := exists_rat_btwn hβα
  obtain ⟨q₂, hq₁q₂, hq₂α⟩ := exists_rat_btwn hq₁q₂'
  have hq₁pos : (0 : ℝ) < q₁ := lt_trans (by exact_mod_cast hβ) hβq₁
  have hq₂pos : (0 : ℝ) < q₂ := lt_trans hq₁pos hq₁q₂
  have hq₁pos' : (0 : ℚ) < q₁ := by exact_mod_cast hq₁pos
  have hq₂pos' : (0 : ℚ) < q₂ := by exact_mod_cast hq₂pos
  let a : ℕ := q₁.num.toNat * q₂.den
  let c : ℕ := q₂.num.toNat * q₁.den
  let b : ℕ := q₁.den * q₂.den
  have hnum₁ : (q₁.num.toNat : ℝ) = q₁.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq₁pos'.le)
  have hnum₂ : (q₂.num.toNat : ℝ) = q₂.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq₂pos'.le)
  have hratio₁ : (a : ℝ) / b = q₁ := by
    dsimp [a, b]
    rw [Nat.cast_mul, Nat.cast_mul, hnum₁]
    calc
      ((q₁.num : ℝ) * q₂.den) / ((q₁.den : ℝ) * q₂.den) =
          (q₁.num : ℝ) / (q₁.den : ℝ) := by
        field_simp [q₁.den_ne_zero, q₂.den_ne_zero]
      _ = q₁ := by exact_mod_cast Rat.num_div_den q₁
  have hratio₂ : (c : ℝ) / b = q₂ := by
    dsimp [c, b]
    rw [Nat.cast_mul, Nat.cast_mul, hnum₂]
    calc
      ((q₂.num : ℝ) * q₁.den) / ((q₁.den : ℝ) * q₂.den) =
          (q₂.num : ℝ) / (q₂.den : ℝ) := by
        field_simp [q₁.den_ne_zero, q₂.den_ne_zero]
      _ = q₂ := by exact_mod_cast Rat.num_div_den q₂
  have hb : 0 < b := Nat.mul_pos q₁.den_pos q₂.den_pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hacR : (a : ℝ) < c := by
    have hdiv : (a : ℝ) / b < (c : ℝ) / b := by
      rw [hratio₁, hratio₂]
      exact hq₁q₂
    calc
      (a : ℝ) = ((a : ℝ) / b) * b := by field_simp [ne_of_gt hbR]
      _ < ((c : ℝ) / b) * b := mul_lt_mul_of_pos_right hdiv hbR
      _ = c := by field_simp [ne_of_gt hbR]
  have hac : a < c := by exact_mod_cast hacR
  let p : Cslib.Crypto.KAAmp.AmpSchedule := ⟨a, c, b, hb, hac⟩
  have hpa : (p.a : ℝ) / p.b = q₁ := by simpa [p, a, b] using hratio₁
  have hpc : (p.c : ℝ) / p.b = q₂ := by simpa [p, c, b] using hratio₂
  let Q' : Cslib.Crypto.AltProtocol := Cslib.Crypto.KAAmp.amp Q p
  have hgood : ∀ᶠ κ : ℕ in Filter.atTop,
      (p.r κ : ℝ) * (Q.toKeyExchange.disagreement κ).toReal ≤ 1 / 32 := by
    have hlarge := Cslib.Crypto.KAAmp.eventually_le_rpow (sub_pos.mpr hq₂α) 64
    filter_upwards [hagree, hlarge, Filter.eventually_ge_atTop 1] with κ hκdis hκlarge hκ
    have hdis : (Q.toKeyExchange.disagreement κ).toReal ≤ (κ : ℝ) ^ (-α) :=
      ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (by positivity) _) hκdis
    have hr := (p.r_bounds hκ).2
    rw [hpc] at hr
    have hone : 1 ≤ (κ : ℝ) ^ (q₂ : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hκ) (le_of_lt hq₂pos)
    have hr' : (p.r κ : ℝ) ≤ 2 * (κ : ℝ) ^ (q₂ : ℝ) := by
      nlinarith
    have hκpos : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
    have hpow : 64 * (κ : ℝ) ^ (q₂ : ℝ) ≤ (κ : ℝ) ^ α := by
      calc
        64 * (κ : ℝ) ^ (q₂ : ℝ) ≤ (κ : ℝ) ^ (α - (q₂ : ℝ)) * (κ : ℝ) ^ (q₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hκlarge (by positivity)
        _ = (κ : ℝ) ^ α := by
          rw [← Real.rpow_add hκpos]
          congr 1
          ring
    have hfrac : (κ : ℝ) ^ (q₂ : ℝ) / (κ : ℝ) ^ α ≤ 1 / 64 :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hκpos _)).2
        (by nlinarith)
    have hneg : (κ : ℝ) ^ (-α) = ((κ : ℝ) ^ α)⁻¹ :=
      Real.rpow_neg hκpos.le α
    calc
      (p.r κ : ℝ) * (Q.toKeyExchange.disagreement κ).toReal ≤
          (p.r κ : ℝ) * (κ : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_left hdis (by positivity)
      _ ≤ (2 * (κ : ℝ) ^ (q₂ : ℝ)) * (κ : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_right hr' (by positivity)
      _ = 2 * ((κ : ℝ) ^ (q₂ : ℝ) / (κ : ℝ) ^ α) := by rw [hneg]; ring
      _ ≤ 1 / 32 := by nlinarith
  refine ⟨Q', ?_, ?_, ?_⟩
  · simpa [Q'] using Cslib.Crypto.KAAmp.isPoly_amp hQ p
  · have hB : Cslib.Crypto.Negligible
        (fun κ => (((1 / 2 : ℝ) ^ κ).toNNReal)) := by
      have heq : (fun κ : ℕ => (((1 / 2 : ℝ) ^ κ).toNNReal)) =
          (fun κ : ℕ => ((2 : NNReal) ^ κ)⁻¹) := by
        funext κ
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_inv, NNReal.coe_pow]
        simp [one_div, inv_pow]
      rw [heq]
      exact Cslib.Crypto.negligible_inv_two_pow
    refine Cslib.Crypto.negligible_of_eventually_coe_le hB ?_
    filter_upwards [hgood] with κ hκ
    rw [ENNReal.coe_toNNReal_eq_toReal]
    have hdis := Cslib.Crypto.KAAmp.disagreement_amp_le hbit p κ hκ
    simpa [Q'] using hdis
  · exact Cslib.Crypto.KAAmp.anonKESecure_amp hQ hbit hβ hagree hguess p
      (by rw [hpa]; exact hβq₁) (by rw [hpc]; exact hq₂α)

/-- Weak key agreement on alternating protocols suffices: a polynomial-time alternating protocol
with keys of a polynomial-time length, disagreement eventually at most `κ^{-α}` and guessing
bound `1 - κ^{-β}`, `0 < β < α`, gives key agreement. -/
theorem AltProtocol.keyAgreementExists_of_weak
    {Q : Cslib.Crypto.AltProtocol} (hQ : Q.IsPoly) {L : ℕ → ℕ}
    (hlen : Q.KeyLength L)
    (hL : Turing.MultiTapeTM.ComputableInPolyTime L
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hagree : ∀ᶠ κ : ℕ in Filter.atTop,
      Q.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)))
    (hguess : Q.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β))) :
    Cslib.Crypto.KeyAgreementExists := by
  let Q₁ := Q.glBit L
  have hQ₁ : Q₁.IsPoly := by
    exact Cslib.Crypto.AltProtocol.isPoly_glBit hQ hL
  have hbit : Q₁.OneBit := by
    exact Cslib.Crypto.AltProtocol.oneBit_glBit Q L
  have hagree₁ : ∀ᶠ κ : ℕ in Filter.atTop,
      Q₁.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)) := by
    filter_upwards [hagree] with κ hκ
    exact (Cslib.Crypto.AltProtocol.disagreement_glBit_le Q L κ).trans hκ
  let β₁ : ℝ := (β + α) / 2
  have hββ₁ : β < β₁ := by
    dsimp [β₁]
    linarith
  have hβ₁α : β₁ < α := by
    dsimp [β₁]
    linarith
  have hβ₁ : 0 < β₁ := lt_trans hβ hββ₁
  have hbound : ∀ᶠ κ : ℕ in Filter.atTop,
      1 - (κ : ℝ) ^ (-β) / 10 ≤ 1 - (κ : ℝ) ^ (-β₁) := by
    have hlarge := Cslib.Crypto.KAAmp.eventually_le_rpow (sub_pos.mpr hββ₁) 10
    filter_upwards [hlarge, Filter.eventually_ge_atTop 1] with κ hlarge hκ
    have hκnat : 0 < κ := by omega
    have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκnat
    have hpow : 10 * (κ : ℝ) ^ (-β₁) ≤ (κ : ℝ) ^ (-β) := by
      have hiden : (κ : ℝ) ^ (-β) =
          (κ : ℝ) ^ (β₁ - β) * (κ : ℝ) ^ (-β₁) := by
        rw [← Real.rpow_add hκpos]
        congr 1
        ring
      rw [hiden]
      exact mul_le_mul_of_nonneg_right hlarge
        (Real.rpow_nonneg (le_of_lt hκpos) (-β₁))
    have hpow' : (κ : ℝ) ^ (-β₁) ≤ (κ : ℝ) ^ (-β) / 10 := by
      nlinarith
    linarith
  have hguess₁ : Q₁.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β₁)) := by
    apply Cslib.Crypto.KeyExchange.GuessBound.mono_eventually
      (Cslib.Crypto.AltProtocol.guessBound_glBit hQ hlen hL hguess)
    exact hbound
  obtain ⟨Q', hQ', hnegl, hsec⟩ :=
    Cslib.Crypto.AltProtocol.exists_strong_of_weakBit hQ₁ hbit hβ₁ hβ₁α
      hagree₁ hguess₁
  obtain ⟨M, hM, hEq⟩ := Cslib.Crypto.AltProtocol.exists_machineProtocol hQ'
  exact ⟨M, hM, by simpa [hEq] using hnegl, by simpa [hEq] using hsec⟩

/-- Weak key agreement suffices: a polynomial-time machine-level protocol with disagreement
eventually at most `κ^{-α}` and guessing bound `1 - κ^{-β}`, `0 < β < α`, gives key
agreement. -/
theorem keyAgreementExists_of_weak
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hagree : ∀ᶠ κ : ℕ in Filter.atTop,
      P.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)))
    (hguess : P.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β))) :
    Cslib.Crypto.KeyAgreementExists := by
  obtain ⟨D, C, hT⟩ := Cslib.exists_le_pow_add_of_polynomiallyBounded hP.1
  let Q : Cslib.Crypto.AltProtocol := P.toAlt D C
  have hQ : Q.IsPoly := by
    simpa [Q] using Cslib.Crypto.MachineProtocol.isPoly_toAlt hP D C
  have hlen : Q.KeyLength (fun κ => κ ^ D + C + 1) := by
    simpa [Q] using Cslib.Crypto.MachineProtocol.keyLength_toAlt P hT
  have hagreeQ : ∀ᶠ κ : ℕ in Filter.atTop,
      Q.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α)) := by
    filter_upwards [hagree] with κ hκ
    simpa [Q, Cslib.Crypto.MachineProtocol.disagreement_toAlt P hT] using hκ
  have hguessQ : Q.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β)) := by
    exact Cslib.Crypto.MachineProtocol.guessBound_toAlt hP hT hguess
  have hL : Turing.MultiTapeTM.ComputableInPolyTime
      (fun κ => κ ^ D + C + 1)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
    have hLbase : Turing.MultiTapeTM.ComputableInPolyTime
        (fun κ => κ ^ D + C)
        Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
      exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.unary_pow D).prod
          (Turing.MultiTapeTM.ComputableInPolyTime.const C))
    exact Turing.MultiTapeTM.ComputableInPolyTime.unary_add.comp
      (hLbase.prod (Turing.MultiTapeTM.ComputableInPolyTime.const 1))
  exact Cslib.Crypto.AltProtocol.keyAgreementExists_of_weak
    hQ hlen hL hβ hβα hagreeQ hguessQ

/-- Key agreement exists iff some polynomial-time machine-level protocol has disagreement
eventually at most `κ^{-α}` and guessing bound `1 - κ^{-β}` for some `0 < β < α`. -/
theorem keyAgreementExists_iff_weak :
    Cslib.Crypto.KeyAgreementExists ↔
      ∃ (P : Cslib.Crypto.MachineProtocol) (α β : ℝ), P.IsPoly ∧ 0 < β ∧ β < α ∧
        (∀ᶠ κ : ℕ in Filter.atTop,
          P.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α))) ∧
        P.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
          (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β)) := by
  constructor
  · rintro ⟨P, hP, hnegl, hsec⟩
    refine ⟨P, 2, 1, hP, by norm_num, by norm_num, ?_, ?_⟩
    · have hsmall :=
        (Cslib.Crypto.negligible_iff_eventually_le_inv_pow.mp hnegl) 2
      filter_upwards [hsmall, Filter.eventually_ge_atTop 1] with κ hκ hκpos
      have hdisNe : P.toKeyExchange.disagreement κ ≠ ⊤ :=
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      have hκR : ((P.toKeyExchange.disagreement κ).toNNReal : ℝ) ≤
          1 / (κ : ℝ) ^ 2 := by
        exact_mod_cast hκ
      have hpow : (κ : ℝ) ^ (-2 : ℝ) = 1 / (κ : ℝ) ^ 2 := by
        have hnat : (κ : ℝ) ^ (2 : ℝ) = (κ : ℝ) ^ 2 :=
          Real.rpow_natCast _ _
        rw [Real.rpow_neg (by positivity), hnat, one_div]
      rw [← ENNReal.coe_toNNReal hdisNe]
      calc
        _ = ENNReal.ofReal ((P.toKeyExchange.disagreement κ).toNNReal : ℝ) := by
          rw [← ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal (1 / (κ : ℝ) ^ 2) :=
          ENNReal.ofReal_le_ofReal hκR
        _ = ENNReal.ofReal ((κ : ℝ) ^ (-2 : ℝ)) := by rw [hpow]
    · have hbase := Cslib.Crypto.KeyExchange.AnonKESecure.guessBound hsec (c := 1)
      apply Cslib.Crypto.KeyExchange.GuessBound.mono_eventually hbase
      filter_upwards [Filter.eventually_ge_atTop 2] with κ hκ
      have hk : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
      have hplus : (2 : ℝ) ≤ (κ : ℝ) + 1 := by linarith
      have hfirst : 1 / ((κ : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hplus
      have hsecond : 1 / (κ : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk
      have hsum : 1 / ((κ : ℝ) + 1) + 1 / (κ : ℝ) ≤ 1 := by linarith
      have hpow : (κ : ℝ) ^ (-1 : ℝ) = 1 / (κ : ℝ) := by
        rw [Real.rpow_neg_one, inv_eq_one_div]
      have hbound :
          ((κ + 1 : ℝ) ^ 1)⁻¹ ≤ 1 - (κ : ℝ) ^ (-1 : ℝ) := by
        rw [pow_one, inv_eq_one_div, hpow]
        linarith
      exact hbound
  · rintro ⟨P, α, β, hP, hβ, hβα, hagree, hguess⟩
    exact keyAgreementExists_of_weak hP hβ hβα hagree hguess

/-- If key agreement does not exist, no polynomial-time machine-level protocol with disagreement
eventually at most `κ^{-α}` has guessing bound `1 - κ^{-β}`, for any `0 < β < α`. -/
theorem not_guessBound_of_not_keyAgreementExists
    (hKA : ¬ Cslib.Crypto.KeyAgreementExists)
    {P : Cslib.Crypto.MachineProtocol} (hP : P.IsPoly) {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α)
    (hagree : ∀ᶠ κ : ℕ in Filter.atTop,
      P.toKeyExchange.disagreement κ ≤ ENNReal.ofReal ((κ : ℝ) ^ (-α))) :
    ¬ P.toKeyExchange.GuessBound Turing.MultiTapeTM.encBits
      (fun _ => Turing.MultiTapeTM.encBits) (fun κ => 1 - (κ : ℝ) ^ (-β)) :=
  fun hguess => hKA (keyAgreementExists_of_weak hP hβ hβα hagree hguess)

end Cslib.Crypto
